module SubscriptionStreams {
  import RequestIds as ids from "../../common/RequestIds"

  const GuardAliasCollision: bool

  type Subscription = Unused | Pending | Active (int) | Rejected | Cancelled
  type Session = Open | DuplicateTrackAlias
  type PendingDatagram = NoDatagram | Buffered (int)
  type Delivery = NoDelivery | Routed ({ alias: int, streams: Set[int] })
  type State = {
    session: Session, subscriptions: int -> Subscription,
    pendingDatagram: PendingDatagram, delivery: Delivery,
  }

  // Each request stream subscribes to a different track.
  pure val First = ids::ClientStart
  pure val Second = ids::advance(First, 1)
  pure val Streams = Set(First, Second)
  pure val Aliases = Set(0, 1)

  var state: State

  action init = state' = {
    session: Open, subscriptions: Streams.mapBy(_ => Unused),
    pendingDatagram: NoDatagram, delivery: NoDelivery,
  }

  def Receivers(alias: int): Set[int] =
    Streams.filter(stream => state.subscriptions.get(stream) == Active(alias))

  def WithSubscription(stream: int, subscription: Subscription): State =
    { ...state, subscriptions: state.subscriptions.set(stream, subscription), delivery: NoDelivery }

  action Subscribe(stream) = all {
    state.session == Open,
    state.subscriptions.get(stream) == Unused,
    state' = WithSubscription(stream, Pending),
  }

  action Accept(stream, alias) = all {
    state.session == Open,
    state.subscriptions.get(stream) == Pending,
    state' = if (GuardAliasCollision and Receivers(alias).size() > 0)
      { ...state, session: DuplicateTrackAlias, pendingDatagram: NoDatagram, delivery: NoDelivery }
    else WithSubscription(stream, Active(alias)),
  }

  action Reject(stream) = all {
    state.session == Open,
    state.subscriptions.get(stream) == Pending,
    state' = WithSubscription(stream, Rejected),
  }

  action Cancel(stream) = all {
    state.session == Open,
    Aliases.exists(alias => state.subscriptions.get(stream) == Active(alias)),
    state' = WithSubscription(stream, Cancelled),
  }

  action Receive(alias, bufferUnknown) = all {
    state.session == Open,
    val receivers = Receivers(alias)
    state' = if (receivers.size() > 0)
      { ...state, delivery: Routed({ alias: alias, streams: receivers }) }
    else {
      ...state,
      pendingDatagram: if (bufferUnknown and state.pendingDatagram == NoDatagram)
        Buffered(alias)
      else state.pendingDatagram,
      delivery: NoDelivery,
    },
  }

  action ReleaseBuffered(alias) = all {
    state.session == Open,
    state.pendingDatagram == Buffered(alias),
    {
      val receivers = Receivers(alias)
      all {
        receivers.size() > 0,
        state' = { ...state, pendingDatagram: NoDatagram, delivery: Routed({ alias: alias, streams: receivers }) },
      }
    },
  }

  action ExpireBuffered = all {
    state.pendingDatagram != NoDatagram,
    state' = { ...state, pendingDatagram: NoDatagram, delivery: NoDelivery },
  }

  action step = any {
    {
      nondet stream = Streams.oneOf()
      any {
        Subscribe(stream),
        {
          nondet alias = Aliases.oneOf()
          Accept(stream, alias)
        },
        Reject(stream),
        Cancel(stream),
      }
    },
    {
      nondet alias = Aliases.oneOf()
      any {
        {
          nondet bufferUnknown = Bool.oneOf()
          Receive(alias, bufferUnknown)
        },
        ReleaseBuffered(alias),
      }
    },
    ExpireBuffered,
  }

  val NoCrossTrackAlias = Aliases.forall(alias => Receivers(alias).size() <= 1)

  val DeliveredOnlyToMatchingStream = match state.delivery {
    | NoDelivery => true
    | Routed (event) => and {
      state.session == Open,
      event.streams.size() == 1,
      event.streams.forall(stream => state.subscriptions.get(stream) == Active(event.alias)),
    }
  }
}
