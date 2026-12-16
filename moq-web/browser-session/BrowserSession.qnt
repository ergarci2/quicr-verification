module BrowserSession {
  import RequestIds as ids from "../../common/RequestIds"

  const DetachWorkerHandlers: bool
  const IsolateTransportEvents: bool
  const RemoveCancelledAlias: bool

  type State = {
    phase: str,
    generation: int,
    handlers: int,
    request: str,
    nextRequestId: int,
    aliasBound: bool,
    deliveries: int,
    faults: Set[str],
  }

  var state: State

  action init = state' = {
    phase: "setup",
    generation: 0,
    handlers: 1,
    request: "none",
    nextRequestId: ids::ClientStart,
    aliasBound: false,
    deliveries: 0,
    faults: Set(),
  }

  action SetupOk = all {
    state.phase == "setup",
    state' = { ...state, phase: "ready" },
  }

  action Subscribe = all {
    state.phase == "ready",
    state.request == "none",
    state.nextRequestId <= 2,
    state' = {
      ...state,
      request: "pending",
      nextRequestId: ids::advance(state.nextRequestId, 1),
      aliasBound: false,
    },
  }

  action SubscribeOk = all {
    state.request == "pending",
    val duplicate =
    if (state.handlers > 1) Set("duplicate-response") else Set()
    state' = {
      ...state,
      request: "active",
      aliasBound: true,
      faults: state.faults.union(duplicate),
    },
  }

  action SubscribeError = all {
    state.request == "pending",
    state' = { ...state, request: "none" },
  }

  action StartCancel = all {
    state.request == "active",
    state' = { ...state, request: "cancelling" },
  }

  action FinishCancel = all {
    state.request == "cancelling",
    state' = { ...state, request: "none", aliasBound: not(RemoveCancelledAlias) },
  }

  action GoAway = all {
    state.phase == "ready",
    state.generation == 0,
    state' = { ...state, phase: "closing" },
  }

  action Close = all {
    state.phase == "closing",
    state' = {
      ...state,
      phase: "down",
      handlers: if (DetachWorkerHandlers) 0 else state.handlers,
      request: "none",
      aliasBound: false,
    },
  }

  action Reconnect = all {
    state.phase == "down",
    state' = {
      ...state,
      phase: "setup",
      generation: 1,
      handlers: state.handlers + 1,
      nextRequestId: ids::ClientStart,
    },
  }

  // Arrival means a single worker event reached the session. Its generation is
  // visible to the model even when the worker event carries only bytes.
  action Datagram(generation: int, aliasMatches: bool): bool = all {
    generation <= state.generation,
    val fromCurrentTransport = generation == state.generation
    val routable = aliasMatches and state.aliasBound and
    (fromCurrentTransport or not(IsolateTransportEvents))
    val count = if (routable) state.handlers else 0
    val duplicate = if (count > 1) Set("duplicate") else Set()
    val stale = if (count > 0 and not(fromCurrentTransport)) Set("stale") else Set()
    val inactive =
    if (count > 0 and state.request != "active" and state.request != "cancelling")
      Set("inactive")
    else Set()
    state' = {
      ...state,
      deliveries: count,
      faults: state.faults.union(duplicate).union(stale).union(inactive),
    },
  }

  action step = any {
    SetupOk,
    Subscribe,
    SubscribeOk,
    SubscribeError,
    StartCancel,
    FinishCancel,
    GoAway,
    Close,
    Reconnect,
    {
      nondet generation = Set(0, 1).oneOf()
      nondet aliasMatches = Bool.oneOf()
      Datagram(generation, aliasMatches)
    },
  }

  val NoDuplicateRequestResponse = not(state.faults.contains("duplicate-response"))
  val NoDuplicateWorkerDelivery = not(state.faults.contains("duplicate"))
  val NoStaleTransportDelivery = not(state.faults.contains("stale"))
  val NoInactiveSubscriptionDelivery = not(state.faults.contains("inactive"))
  val NoRoutingOutsideSetupSession =
    state.aliasBound implies (state.phase == "ready" or state.phase == "closing")
}
