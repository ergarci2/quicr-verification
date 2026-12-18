module NotifierShutdown {
  const JoinBeforeClose: bool
  const RejectLateSubmission: bool
  const RejectLateExecution: bool

  var state: {
    shuttingDown: bool, callbackReturned: bool, joined: bool,
    originalOpen: bool, networkLive: bool, reconnect: str,
    wokeStoppedNetwork: bool, reconnectedDuringShutdown: bool
  }

  // Start with a GOAWAY callback already running, as in the native shutdown regression.
  action init = state' = {
    shuttingDown: false, callbackReturned: false, joined: false,
    originalOpen: true, networkLive: true, reconnect: "idle",
    wokeStoppedNetwork: false, reconnectedDuringShutdown: false
  }

  action BeginShutdown = all {
    not(state.shuttingDown),
    state' = { ...state, shuttingDown: true }
  }

  action SubmitReconnect = {
    val blocked = RejectLateSubmission and state.shuttingDown
    all {
      not(state.callbackReturned), state.reconnect == "idle",
      state' = { ...state,
        reconnect: if (blocked or not(state.networkLive)) "rejected" else "queued",
        wokeStoppedNetwork: not(blocked) and not(state.networkLive) }
    }
  }

  // A reconnect submitted before shutdown can still be waiting on the packet loop.
  action RunReconnect = {
    val blocked = RejectLateExecution and state.shuttingDown
    all {
      state.networkLive, state.reconnect == "queued",
      state' = { ...state, reconnect: if (blocked) "rejected" else "connected",
        reconnectedDuringShutdown: state.shuttingDown and not(blocked) }
    }
  }

  action ReturnCallback = all {
    not(state.callbackReturned), state.reconnect.in(Set("rejected", "connected")),
    state' = { ...state, callbackReturned: true }
  }

  action JoinNotifier = all {
    state.shuttingDown, state.callbackReturned, not(state.joined),
    state' = { ...state, joined: true }
  }

  action CloseOriginal = all {
    state.shuttingDown, state.originalOpen, not(JoinBeforeClose) or state.joined,
    state' = { ...state, originalOpen: false }
  }

  action StopNetwork = all {
    state.shuttingDown, not(state.originalOpen), state.networkLive,
    state' = { ...state, networkLive: false }
  }

  action step = any {
    BeginShutdown, SubmitReconnect, RunReconnect, ReturnCallback, JoinNotifier, CloseOriginal, StopNetwork
  }

  val OriginalStaysOpenDuringCallback = not(state.callbackReturned) implies state.originalOpen
  val NoWakeAfterNetworkStop = not(state.wokeStoppedNetwork)
  val NoReconnectDuringShutdown = not(state.reconnectedDuringShutdown)

  temporal FairSpecFairness = and {
    SubmitReconnect.weakFair(state), RunReconnect.weakFair(state), ReturnCallback.weakFair(state),
    JoinNotifier.weakFair(state), CloseOriginal.weakFair(state), StopNetwork.weakFair(state)
  }

  temporal ShutdownCompletes = leadsTo(state.shuttingDown, state.joined and not(state.networkLive))
}
