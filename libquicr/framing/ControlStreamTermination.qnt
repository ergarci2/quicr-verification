module ControlStreamTermination {
  const PeerEnds: Set[str]
  const CheckControlClose: bool

  var state: { controlEnd: str, sessionClose: str, dataReset: bool, requestReplied: bool }

  // SETUP has established the peer's unidirectional control stream.
  action init = state' = {
    controlEnd: "live", sessionClose: "open", dataReset: false, requestReplied: false
  }

  action PeerControlEnds(event) = all {
    state.controlEnd == "live",
    state.sessionClose == "open",
    event.in(PeerEnds),
    state' = { ...state, controlEnd: event,
      sessionClose: if (CheckControlClose) "PROTOCOL_VIOLATION" else "open" }
  }

  action ResetDataStream = all {
    state.sessionClose == "open",
    not(state.dataReset),
    state' = { ...state, dataReset: true }
  }

  action ReplyOnOtherRequest = all {
    state.sessionClose == "open",
    state.dataReset and not(state.requestReplied),
    state' = { ...state, requestReplied: true }
  }

  action step = any {
    {
      nondet event = PeerEnds.oneOf()
      PeerControlEnds(event)
    },
    ResetDataStream, ReplyOnOtherRequest
  }

  // Draft 18 §3.3 requires a session error on closure of the established control stream.
  val ControlCloseUsesProtocolViolation =
    state.controlEnd != "live" implies state.sessionClose == "PROTOCOL_VIOLATION"
  val IsolatedDataResetLeavesSessionOpen =
    (state.dataReset and state.controlEnd == "live") implies state.sessionClose == "open"
}
