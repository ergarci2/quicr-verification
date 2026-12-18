module FetchDelivery {
  const Descending: bool
  const CheckRange: bool
  const WaitForOk: bool
  const ReleaseOnCancel: bool
  const ReverseObjects: bool

  type Phase = Waiting | Accepted | FinSent | Cancelled | Reset

  // Each group has three objects. The requested range crosses a group boundary.
  pure val Available = 0.to(5)
  pure val Requested = 1.to(4)
  pure def Group(id) = id / 3
  pure def Object(id) = id % 3

  pure def First(id, remaining) = remaining.forall(other =>
    if (Group(id) == Group(other))
      if (ReverseObjects) Object(id) >= Object(other) else Object(id) <= Object(other)
    else
      if (Descending) Group(id) > Group(other) else Group(id) < Group(other)
  )

  pure def OutOfOrder(previous, current) =
    if (Group(previous) == Group(current)) Object(previous) >= Object(current)
    else if (Descending) Group(previous) < Group(current) else Group(previous) > Group(current)

  var state: {
    phase: Phase, requestLive: bool, dataLive: bool, sent: Set[int], arrived: Set[int],
    delivered: Set[int], premature: bool, orderBad: bool, last: int
  }

  action init = state' = {
    phase: Waiting, requestLive: true, dataLive: true, sent: Set(), arrived: Set(),
    delivered: Set(), premature: false, orderBad: false, last: -1
  }

  action Send(id) = {
    val allowed = if (CheckRange) Requested else Available
    val remaining = allowed.exclude(state.sent)
    all {
      state.dataLive, state.phase.in(Set(Waiting, Accepted)),
      id.in(remaining), First(id, remaining),
      state' = { ...state, sent: state.sent.union(Set(id)) }
    }
  }

  action Receive(id) = all {
    state.dataLive, id.in(state.sent.exclude(state.arrived)), First(id, state.sent.exclude(state.arrived)),
    state' = { ...state, arrived: state.arrived.union(Set(id)) }
  }

  action Accept = all {
    state.phase == Waiting,
    state' = { ...state, phase: Accepted }
  }

  action Deliver(id) = all {
    state.dataLive, state.phase == Accepted or (not(WaitForOk) and state.phase == Waiting),
    id.in(state.arrived.exclude(state.delivered)), First(id, state.arrived.exclude(state.delivered)),
    state' = { ...state, last: id, delivered: state.delivered.union(Set(id)),
      premature: state.premature or state.phase != Accepted,
      orderBad: state.orderBad or (state.last != -1 and OutOfOrder(state.last, id)) }
  }

  val ReleasedOwnership = { ...state, requestLive: false, dataLive: false }

  action Finish = all {
    state.phase == Accepted, state.sent == Requested, state.arrived == state.sent,
    state.delivered == state.arrived,
    state' = { ...ReleasedOwnership, phase: FinSent }
  }

  action Cancel = all {
    state.phase.in(Set(Waiting, Accepted)),
    state' = { ...state, phase: Cancelled, requestLive: false,
      dataLive: state.dataLive and not(ReleaseOnCancel) }
  }

  action ReceiveReset = all {
    state.phase.in(Set(Waiting, Accepted)),
    state' = { ...ReleasedOwnership, phase: Reset }
  }

  action step = any {
    Accept, Finish, Cancel, ReceiveReset,
    {
      nondet id = Available.oneOf()
      any { Send(id), Receive(id), Deliver(id) }
    }
  }

  val FetchStaysInRange = state.sent.subseteq(Requested)
  // This callback policy is separate from the wire rule, which permits early data.
  val NoCallbackBeforeFetchOk = not(state.premature)
  val DeliveryOrder = not(state.orderBad)
  val CancelReleasesFetch = state.phase.in(Set(Cancelled, Reset)) implies
    (not(state.requestLive) and not(state.dataLive))
  val FinAfterAllObjects = state.phase == FinSent implies state.delivered == Requested

  temporal FairSpecFairness = and {
    Accept.weakFair(state), Finish.weakFair(state),
    Available.forall(id => Send(id).weakFair(state) and Receive(id).weakFair(state) and Deliver(id).weakFair(state))
  }
  temporal AcceptedFetchCompletes = leadsTo(state.phase == Accepted, state.phase.in(Set(Cancelled, Reset, FinSent)))
}
