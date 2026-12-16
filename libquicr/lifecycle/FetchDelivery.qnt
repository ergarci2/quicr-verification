module FetchDelivery {
  const Descending: bool
  const CheckRange: bool
  const WaitForOk: bool
  const ReleaseOnCancel: bool

  pure val Available = Set(0, 1, 2, 3)
  pure val Requested = Set(1, 2)
  pure def First(id, remaining) =
    remaining.forall(other => if (Descending) id >= other else id <= other)

  var state: {
    phase: str, requestLive: bool, dataLive: bool, sent: Set[int], arrived: Set[int],
    delivered: Set[int], fin: bool, premature: bool, orderBad: bool, last: int
  }

  action init = state' = {
    phase: "waiting", requestLive: true, dataLive: true, sent: Set(), arrived: Set(),
    delivered: Set(), fin: false, premature: false, orderBad: false, last: -1
  }

  action Send(id) = {
    val allowed = if (CheckRange) Requested else Available
    val remaining = allowed.exclude(state.sent)
    all {
      state.dataLive, state.phase.in(Set("waiting", "ok")), not(state.fin),
      id.in(remaining), First(id, remaining),
      state' = { ...state, sent: state.sent.union(Set(id)) }
    }
  }

  action Receive(id) = all {
    state.dataLive, id.in(state.sent.exclude(state.arrived)), First(id, state.sent.exclude(state.arrived)),
    state' = { ...state, arrived: state.arrived.union(Set(id)) }
  }

  action Accept = all {
    state.phase == "waiting",
    state' = { ...state, phase: "ok" }
  }

  action Deliver(id) = all {
    state.dataLive, state.phase == "ok" or (not(WaitForOk) and state.phase == "waiting"),
    id.in(state.arrived.exclude(state.delivered)), First(id, state.arrived.exclude(state.delivered)),
    state' = { ...state, last: id, delivered: state.delivered.union(Set(id)),
      premature: state.premature or state.phase != "ok",
      orderBad: state.orderBad or (state.last != -1 and not(First(state.last, Set(id)))) }
  }

  val ReleasedOwnership = { ...state, requestLive: false, dataLive: false }

  action Finish = all {
    state.phase == "ok", state.sent == Requested, state.arrived == state.sent,
    state.delivered == state.arrived, not(state.fin),
    state' = { ...ReleasedOwnership, fin: true, phase: "done" }
  }

  action Cancel = all {
    state.phase.in(Set("waiting", "ok")),
    state' = { ...state, phase: "cancelled", requestLive: false,
      dataLive: state.dataLive and not(ReleaseOnCancel) }
  }

  action ReceiveReset = all {
    state.phase.in(Set("waiting", "ok")),
    state' = { ...ReleasedOwnership, phase: "reset" }
  }

  action step = any {
    Accept, Finish, Cancel, ReceiveReset,
    {
      nondet id = Available.oneOf()
      any { Send(id), Receive(id), Deliver(id) }
    }
  }

  val FetchStaysInRange = state.sent.subseteq(Requested)
  val NoCallbackBeforeFetchOk = not(state.premature)
  val DeliveryOrder = not(state.orderBad)
  val CancelReleasesFetch = state.phase.in(Set("cancelled", "reset")) implies
    (not(state.requestLive) and not(state.dataLive))
  val FinAfterAllObjects = state.fin implies state.delivered == Requested

  temporal FairSpecFairness = and {
    Accept.weakFair(state), Finish.weakFair(state),
    Available.forall(id => Send(id).weakFair(state) and Receive(id).weakFair(state) and Deliver(id).weakFair(state))
  }
  temporal AcceptedFetchCompletes = leadsTo(state.phase == "ok", state.phase.in(Set("cancelled", "reset", "done")))
}
