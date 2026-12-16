module SubscriptionRouting {
  import RequestIds as ids from "../../common/RequestIds"
  import SetFunctions as sets from "../../common/SetFunctions"

  type SubscriptionPhase = Idle | Pending | Active | Cancelled | Closed
  type TrackAlias = NoAlias | Alias (int)
  type RegisteredRequest = NoRequest | RequestId (int)
  type AliasOwner = NoOwner | OwnedBy (int)
  type Delivery = NoDelivery
    | NewDelivery ({ origin: int, recipient: AliasOwner })
    | BoundDelivery ({ track: int, phase: SubscriptionPhase })
  type AliasCollision = NoCollision | DuplicateAlias ({ alias: int, owner: int })
  type CloseReason = NoClose | DuplicateTrackAlias

  const AllowAliasCollision: bool
  const ReuseWithPendingHeader: bool
  const StartRequestId: int

  pure val Assumptions = and {
    StartRequestId.in(ids::StartIds),
    AllowAliasCollision.in(Bool),
    ReuseWithPendingHeader.in(Bool)
  }
  assume ValidAssumptions = Assumptions

  pure val Tracks = Set(1, 2)

  pure val Aliases = Set(11, 12)

  type TrackState = { phase: SubscriptionPhase, alias: TrackAlias, requestId: RegisteredRequest, bound: bool }

  var state: {
    nextRequestId: int, tracks: int -> TrackState, aliasOwner: int -> AliasOwner,
    lastDelivery: Delivery, inFlight: Set[int], duplicate: AliasCollision, closeReason: CloseReason
  }

  def OwnerFor(alias) = match alias {
    | NoAlias => NoOwner
    | Alias (id) => state.aliasOwner.get(id)
  }

  def ClearOwner(alias) = match alias {
    | NoAlias => state.aliasOwner
    | Alias (id) => state.aliasOwner.set(id, NoOwner)
  }

  action init = state' = {
    nextRequestId: StartRequestId,
    tracks: Tracks.mapBy(t => { phase: Idle, alias: NoAlias, requestId: NoRequest, bound: false }),
    aliasOwner: Aliases.mapBy(a => NoOwner),
    lastDelivery: NoDelivery,
    inFlight: Set(),
    duplicate: NoCollision,
    closeReason: NoClose
  }

  // GetNextRequestID increments the session counter by two. Open is the
  // subscription request path that stores the handler by request ID.
  action Open(t) = {
    val track = state.tracks.get(t)
    all {
      t.in(Tracks),
      track.phase == Idle,
      state.nextRequestId <= 3,
      state' = { ...state,
        tracks: state.tracks.set(t, { ...track, phase: Pending, requestId: RequestId(state.nextRequestId) }),
        nextRequestId: ids::advance(state.nextRequestId, 1) }
    }
  }

  // SUBSCRIBE_OK updates the handler and assigns the alias map entry. With a
  // conflicting alias, the source overwrites the owner. The control receives
  // the same response and records closure before changing the routing map.
  action Confirm(t, a) = {
    val track = state.tracks.get(t)
    val owner = state.aliasOwner.get(a)
    val collision = owner != NoOwner
    val reject = collision and not(AllowAliasCollision)
    all {
      t.in(Tracks),
      a.in(Aliases),
      track.phase == Pending,
      (collision or ReuseWithPendingHeader) or not(state.inFlight.exists(old => state.tracks.get(old).alias == Alias(a))),
      state' = { ...state,
        duplicate: match owner {
          | NoOwner => state.duplicate
          | OwnedBy (existing) => DuplicateAlias({ alias: a, owner: existing })
        },
        closeReason: if (reject) DuplicateTrackAlias else state.closeReason,
        tracks: if (reject) state.tracks else state.tracks.set(t, { ...track, phase: Active, alias: Alias(a) }),
        aliasOwner: if (reject) state.aliasOwner else state.aliasOwner.set(a, OwnedBy(t)) }
    }
  }

  // A subgroup stream binds its handler once, using the current alias map.
  action Bind(t) = {
    val track = state.tracks.get(t)
    all {
      t.in(Tracks),
      track.phase == Active,
      track.alias != NoAlias,
      OwnerFor(track.alias) == OwnedBy(t),
      not(track.bound),
      state' = { ...state, tracks: state.tracks.set(t, { ...track, bound: true }) }
    }
  }

  // UnsubscribeTrack calls RemoveSubscribeTrack with remove_handler = true. It
  // clears both map entries and marks the handler inactive.
  action Cancel(t) = {
    val track = state.tracks.get(t)
    all {
      t.in(Tracks),
      track.phase == Active,
      state' = { ...state,
        tracks: state.tracks.set(t, { ...track, phase: Cancelled, requestId: NoRequest }),
        aliasOwner: ClearOwner(track.alias) }
    }
  }

  // Closing the stream removes the linked request and its alias. If local
  // cancellation already removed the record, the later close cannot erase an
  // alias that now belongs to another request.
  action CloseRequest(t) = {
    val track = state.tracks.get(t)
    all {
      t.in(Tracks),
      track.phase.in(Set(Pending, Active, Cancelled)),
      state' = { ...state,
        tracks: state.tracks.set(t, { ...track, phase: Closed, requestId: NoRequest }),
        aliasOwner: if (track.requestId == NoRequest) state.aliasOwner else ClearOwner(track.alias) }
    }
  }

  action CloseBound(t) = {
    val track = state.tracks.get(t)
    all {
      t.in(Tracks),
      track.bound,
      state' = { ...state, tracks: state.tracks.set(t, { ...track, bound: false }) }
    }
  }

  // At most one unbound subgroup header per track is in flight. The origin is
  // ghost state. The wire header carries only its alias, which does not change
  // when the local request is cancelled or closed.
  action SendNew(t) = all {
    t.in(Tracks),
    state.tracks.get(t).phase == Active,
    not(t.in(state.inFlight)),
    state' = { ...state, inFlight: state.inFlight.union(Set(t)) }
  }

  action ReceiveNew(t) = {
    val recipient = OwnerFor(state.tracks.get(t).alias)
    all {
      t.in(state.inFlight),
      state' = { ...state, inFlight: state.inFlight.exclude(Set(t)),
        lastDelivery: NewDelivery({ origin: t, recipient: recipient }) }
    }
  }

  // OnRecvStream retains the already-bound handler and calls ObjectReceived
  // without consulting the handler's current subscription status.
  action ReceiveBound(t) = {
    val track = state.tracks.get(t)
    all {
      t.in(Tracks),
      track.bound,
      state' = { ...state, lastDelivery: BoundDelivery({ track: t, phase: track.phase }) }
    }
  }

  action step = all {
    state.closeReason == NoClose,
    {
      nondet t = Tracks.oneOf()
      any {
        Open(t),
        {
          nondet a = Aliases.oneOf()
          Confirm(t, a)
        },
        Bind(t),
        Cancel(t),
        CloseRequest(t),
        CloseBound(t),
        SendNew(t),
        ReceiveNew(t),
        ReceiveBound(t)
      }
    }
  }

  pure val RequestIds = Set(NoRequest).union(0.to(3).map(id => RequestId(id)))
  pure val TrackAliases = Set(NoAlias).union(Aliases.map(id => Alias(id)))
  pure val Owners = Set(NoOwner).union(Tracks.map(track => OwnedBy(track)))

  val TypeOK = and {
    state.tracks.keys() == Tracks,
    Tracks.forall(t => {
      val track = state.tracks.get(t)
      and { track.requestId.in(RequestIds), track.alias.in(TrackAliases), track.bound.in(Bool) }
    }),
    state.nextRequestId.in(0.to(5)),
    state.aliasOwner.keys() == Aliases,
    Aliases.forall(a => state.aliasOwner.get(a).in(Owners)),
    match state.lastDelivery {
      | NoDelivery => true
      | NewDelivery (details) => details.origin.in(Tracks) and details.recipient.in(Owners)
      | BoundDelivery (details) => details.track.in(Tracks)
    },
    state.inFlight.subseteq(Tracks),
    state.inFlight.forall(t => state.tracks.get(t).alias != NoAlias),
    match state.duplicate {
      | NoCollision => true
      | DuplicateAlias (details) => details.alias.in(Aliases) and details.owner.in(Tracks)
    }
  }

  val UniqueRequestIds = Tracks.filter(t => state.tracks.get(t).requestId != NoRequest)
    .sets::isInjective(t => state.tracks.get(t).requestId)

  val RequestIdParity = Tracks.forall(t =>
    match state.tracks.get(t).requestId {
      | NoRequest => true
      | RequestId (id) => id % 2 == StartRequestId
    }
  )

  val NoCrossTrackRouting = match state.lastDelivery {
    | NewDelivery (details) => details.recipient.in(Set(NoOwner, OwnedBy(details.origin)))
    | _ => true
  }

  val AliasCollisionCloses = match state.duplicate {
    | NoCollision => true
    | DuplicateAlias (details) => state.closeReason == DuplicateTrackAlias and state.aliasOwner.get(details.alias) == OwnedBy(details.owner)
  }

  val ActiveAliasResolves = Tracks.forall(t => {
    val track = state.tracks.get(t)
    track.phase == Active implies OwnerFor(track.alias) == OwnedBy(t)
  })

  val NoCallbackAfterStop = match state.lastDelivery {
    | BoundDelivery (details) => not(details.phase.in(Set(Cancelled, Closed)))
    | _ => true
  }
}
