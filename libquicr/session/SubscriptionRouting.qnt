module SubscriptionRouting {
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
    StartRequestId.in(Set(0, 1)),
    AllowAliasCollision.in(Bool),
    ReuseWithPendingHeader.in(Bool)
  }
  assume ValidAssumptions = Assumptions

  pure val Tracks = Set(1, 2)

  pure val Aliases = Set(11, 12)

  var nextRequestId: int
  var bound: int -> bool
  var phase: int -> SubscriptionPhase
  var aliasOf: int -> TrackAlias
  var aliasOwner: int -> AliasOwner
  var registeredRequestId: int -> RegisteredRequest

  var lastDelivery: Delivery

  var inFlight: Set[int]
  var closeReason: CloseReason
  var duplicate: AliasCollision

  def OwnerFor(alias) = match alias {
    | NoAlias => NoOwner
    | Alias (id) => aliasOwner.get(id)
  }

  def ClearOwner(alias) = match alias {
    | NoAlias => aliasOwner
    | Alias (id) => aliasOwner.set(id, NoOwner)
  }

  action init = all {
    phase' = Tracks.mapBy(t => Idle),
    registeredRequestId' = Tracks.mapBy(t => NoRequest),
    nextRequestId' = StartRequestId,
    aliasOf' = Tracks.mapBy(t => NoAlias),
    aliasOwner' = Aliases.mapBy(a => NoOwner),
    bound' = Tracks.mapBy(t => false),
    lastDelivery' = NoDelivery,
    inFlight' = Set(),
    duplicate' = NoCollision,
    closeReason' = NoClose
  }

  // GetNextRequestID increments the session counter by two. Open is the
  // subscription request path that stores the handler by request ID.
  action Open(t) = all {
    t.in(Tracks),
    phase.get(t) == Idle,
    nextRequestId <= 3,
    phase' = phase.set(t, Pending),
    registeredRequestId' = registeredRequestId.set(t, RequestId(nextRequestId)),
    nextRequestId' = nextRequestId + 2,
    aliasOf' = aliasOf,
    aliasOwner' = aliasOwner,
    bound' = bound,
    lastDelivery' = lastDelivery,
    inFlight' = inFlight,
    duplicate' = duplicate,
    closeReason' = closeReason
  }

  // SUBSCRIBE_OK updates the handler and assigns the alias map entry. With a
  // conflicting alias, the source overwrites the owner. The control receives
  // the same response and records closure before changing the routing map.
  action Confirm(t, a) = all {
    t.in(Tracks),
    a.in(Aliases),
    phase.get(t) == Pending,
    {
      val owner = aliasOwner.get(a)
      val collision = owner != NoOwner
      val reject = collision and not(AllowAliasCollision)
      all {
        (collision or ReuseWithPendingHeader) or not(inFlight.exists(old => aliasOf.get(old) == Alias(a))),
        duplicate' = match owner {
          | NoOwner => duplicate
          | OwnedBy (track) => DuplicateAlias({ alias: a, owner: track })
        },
        closeReason' = (if (reject) DuplicateTrackAlias else closeReason),
        phase' = (if (reject) phase else phase.set(t, Active)),
        aliasOf' = (if (reject) aliasOf else aliasOf.set(t, Alias(a))),
        aliasOwner' = (if (reject) aliasOwner else aliasOwner.set(a, OwnedBy(t)))
      }
    },
    registeredRequestId' = registeredRequestId,
    nextRequestId' = nextRequestId,
    bound' = bound,
    lastDelivery' = lastDelivery,
    inFlight' = inFlight
  }

  // A subgroup stream binds its handler once, using the current alias map.
  action Bind(t) = all {
    t.in(Tracks),
    phase.get(t) == Active,
    aliasOf.get(t) != NoAlias,
    OwnerFor(aliasOf.get(t)) == OwnedBy(t),
    not(bound.get(t)),
    bound' = bound.set(t, true),
    phase' = phase,
    registeredRequestId' = registeredRequestId,
    nextRequestId' = nextRequestId,
    aliasOf' = aliasOf,
    aliasOwner' = aliasOwner,
    lastDelivery' = lastDelivery,
    inFlight' = inFlight,
    duplicate' = duplicate,
    closeReason' = closeReason
  }

  // UnsubscribeTrack calls RemoveSubscribeTrack with remove_handler = true. It
  // clears both map entries and marks the handler inactive.
  action Cancel(t) = all {
    t.in(Tracks),
    phase.get(t) == Active,
    phase' = phase.set(t, Cancelled),
    registeredRequestId' = registeredRequestId.set(t, NoRequest),
    aliasOwner' = ClearOwner(aliasOf.get(t)),
    nextRequestId' = nextRequestId,
    aliasOf' = aliasOf,
    bound' = bound,
    lastDelivery' = lastDelivery,
    inFlight' = inFlight,
    duplicate' = duplicate,
    closeReason' = closeReason
  }

  // Closing the stream removes the linked request and its alias. If local
  // cancellation already removed the record, the later close cannot erase an
  // alias that now belongs to another request.
  action CloseRequest(t) = all {
    t.in(Tracks),
    phase.get(t).in(Set(Pending, Active, Cancelled)),
    phase' = phase.set(t, Closed),
    registeredRequestId' = registeredRequestId.set(t, NoRequest),
    aliasOwner' = (if (registeredRequestId.get(t) == NoRequest)
      aliasOwner
    else
      ClearOwner(aliasOf.get(t))),
    nextRequestId' = nextRequestId,
    aliasOf' = aliasOf,
    bound' = bound,
    lastDelivery' = lastDelivery,
    inFlight' = inFlight,
    duplicate' = duplicate,
    closeReason' = closeReason
  }

  action CloseBound(t) = all {
    t.in(Tracks),
    bound.get(t),
    bound' = bound.set(t, false),
    phase' = phase,
    registeredRequestId' = registeredRequestId,
    nextRequestId' = nextRequestId,
    aliasOf' = aliasOf,
    aliasOwner' = aliasOwner,
    lastDelivery' = lastDelivery,
    inFlight' = inFlight,
    duplicate' = duplicate,
    closeReason' = closeReason
  }

  // At most one unbound subgroup header per track is in flight. The origin is
  // ghost state. The wire header carries only its alias, which does not change
  // when the local request is cancelled or closed.
  action SendNew(t) = all {
    t.in(Tracks),
    phase.get(t) == Active,
    not(t.in(inFlight)),
    inFlight' = inFlight.union(Set(t)),
    phase' = phase,
    registeredRequestId' = registeredRequestId,
    nextRequestId' = nextRequestId,
    aliasOf' = aliasOf,
    aliasOwner' = aliasOwner,
    bound' = bound,
    lastDelivery' = lastDelivery,
    duplicate' = duplicate,
    closeReason' = closeReason
  }

  action ReceiveNew(t) = {
    val recipient = OwnerFor(aliasOf.get(t))
    all {
      t.in(inFlight),
      inFlight' = inFlight.exclude(Set(t)),
      lastDelivery' = NewDelivery({ origin: t, recipient: recipient }),
      phase' = phase,
      registeredRequestId' = registeredRequestId,
      nextRequestId' = nextRequestId,
      aliasOf' = aliasOf,
      aliasOwner' = aliasOwner,
      bound' = bound,
      duplicate' = duplicate,
      closeReason' = closeReason
    }
  }

  // OnRecvStream retains the already-bound handler and calls ObjectReceived
  // without consulting the handler's current subscription status.
  action ReceiveBound(t) = all {
    t.in(Tracks),
    bound.get(t),
    lastDelivery' = BoundDelivery({ track: t, phase: phase.get(t) }),
    phase' = phase,
    registeredRequestId' = registeredRequestId,
    nextRequestId' = nextRequestId,
    aliasOf' = aliasOf,
    aliasOwner' = aliasOwner,
    bound' = bound,
    inFlight' = inFlight,
    duplicate' = duplicate,
    closeReason' = closeReason
  }

  action step = all {
    closeReason == NoClose,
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
    phase.keys() == Tracks,
    and {
      registeredRequestId.keys() == Tracks,
      Tracks.forall(i => registeredRequestId.get(i).in(RequestIds))
    },
    nextRequestId.in(0.to(5)),
    and {
      aliasOf.keys() == Tracks,
      Tracks.forall(i => aliasOf.get(i).in(TrackAliases))
    },
    and {
      aliasOwner.keys() == Aliases,
      Aliases.forall(i => aliasOwner.get(i).in(Owners))
    },
    and {
      bound.keys() == Tracks,
      Tracks.forall(i => bound.get(i).in(Bool))
    },
    match lastDelivery {
      | NoDelivery => true
      | NewDelivery (details) => details.origin.in(Tracks) and details.recipient.in(Owners)
      | BoundDelivery (details) => details.track.in(Tracks)
    },
    inFlight.subseteq(Tracks),
    inFlight.forall(t => aliasOf.get(t) != NoAlias),
    match duplicate {
      | NoCollision => true
      | DuplicateAlias (details) => details.alias.in(Aliases) and details.owner.in(Tracks)
    }
  }

  val UniqueRequestIds = Tracks.forall(first =>
    Tracks.forall(second =>
      and {
        first != second and registeredRequestId.get(first) != NoRequest,
        registeredRequestId.get(second) != NoRequest
      } implies registeredRequestId.get(first) != registeredRequestId.get(second)
    )
  )

  val RequestIdParity = Tracks.forall(t =>
    match registeredRequestId.get(t) {
      | NoRequest => true
      | RequestId (id) => id % 2 == StartRequestId
    }
  )

  val NoCrossTrackRouting = match lastDelivery {
    | NewDelivery (details) => details.recipient.in(Set(NoOwner, OwnedBy(details.origin)))
    | _ => true
  }

  val AliasCollisionCloses = match duplicate {
    | NoCollision => true
    | DuplicateAlias (details) => closeReason == DuplicateTrackAlias and aliasOwner.get(details.alias) == OwnedBy(details.owner)
  }

  val ActiveAliasResolves = Tracks.forall(t => phase.get(t) == Active implies OwnerFor(aliasOf.get(t)) == OwnedBy(t))

  val NoCallbackAfterStop = match lastDelivery {
    | BoundDelivery (details) => not(details.phase.in(Set(Cancelled, Closed)))
    | _ => true
  }
}
