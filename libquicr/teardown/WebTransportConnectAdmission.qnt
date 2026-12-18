module WebTransportConnectAdmission {
  // Pinned picoquic does not advertise session-level flow control.
  const ExcessResponse: str

  var state: { firstOpen: bool, secondResponse: str, firstUsedAfterRefusal: bool }

  action init = state' = {
    firstOpen: false, secondResponse: "none", firstUsedAfterRefusal: false
  }

  action AcceptFirst = all {
    not(state.firstOpen),
    state' = { ...state, firstOpen: true }
  }

  action RefuseSecond = all {
    state.firstOpen, state.secondResponse == "none",
    state' = { ...state, secondResponse: ExcessResponse }
  }

  action UseFirstAfterRefusal = all {
    state.firstOpen, state.secondResponse != "none", not(state.firstUsedAfterRefusal),
    state' = { ...state, firstUsedAfterRefusal: true }
  }

  action step = any { AcceptFirst, RefuseSecond, UseFirstAfterRefusal }

  // WT HTTP/3 drafts 16 and 17, Section 5.1.
  val ExcessConnectReset = state.secondResponse != "none" implies state.secondResponse == "H3_REQUEST_REJECTED"

  temporal FairSpecFairness = UseFirstAfterRefusal.weakFair(state)
  temporal OriginalSessionRemainsUsable = leadsTo(state.secondResponse != "none", state.firstUsedAfterRefusal)
}
