module WebTransportEndpointShutdown {
  const ClientDrains: bool
  const WaitForAbortAcks: bool
  const RejectAfterEnd: bool
  const Signals: Set[str]

  pure val Work = Set("stream", "datagram")
  pure val Directions = Set(
    "bidi-send", "bidi-receive", "local-uni-send", "peer-uni-receive"
  )

  var state: {
    endpoint: str, signal: str, sent: Set[(str, str)], acked: Set[str],
    connectResponse: str, quicClosed: bool, attempts: Set[str], lateWork: Set[str]
  }

  action init = {
    nondet endpoint = Set("client", "server").oneOf()
    state' = {
      endpoint: endpoint, signal: "open", sent: Set(), acked: Set(),
      connectResponse: "none", quicClosed: false, attempts: Set(), lateWork: Set()
    }
  }

  val Ended = state.signal.in(Signals)
  val Drains = state.endpoint == "server" or ClientDrains
  val RequiredAborts = Directions.map(direction => (direction, "WT_SESSION_GONE"))

  action Terminate(signal) = all {
    not(Ended),
    signal.in(Signals),
    state' = { ...state, signal: signal }
  }

  action SendAbort(direction) = {
    val abort = (direction, "WT_SESSION_GONE")
    all {
      Ended, Drains, not(state.quicClosed), not(abort.in(state.sent)),
      state' = { ...state, sent: state.sent.union(Set(abort)) }
    }
  }

  action AckAbort(direction) = all {
    (direction, "WT_SESSION_GONE").in(state.sent), not(state.quicClosed), not(direction.in(state.acked)),
    state' = { ...state, acked: state.acked.union(Set(direction)) }
  }

  // The local drain policy waits for acknowledgements before the reciprocal CONNECT signal.
  action RespondOnConnect = all {
    Ended, Drains, state.connectResponse == "none", state.sent == RequiredAborts,
    not(WaitForAbortAcks) or state.acked == Directions,
    state' = { ...state, connectResponse: if (state.signal == "reset") "reset" else "fin" }
  }

  // On receipt of a close capsule or CONNECT FIN, the combined client bypasses the drain path.
  action CloseQuic = all {
    Ended, not(state.quicClosed), not(Drains) or state.connectResponse != "none",
    state' = { ...state, quicClosed: true }
  }

  action TryNewWork(kind) = all {
    Ended, not(state.quicClosed), not(kind.in(state.attempts)),
    state' = {
      ...state,
      attempts: state.attempts.union(Set(kind)),
      lateWork: if (RejectAfterEnd) state.lateWork else state.lateWork.union(Set(kind))
    }
  }

  action step = any {
    {
      nondet signal = Signals.oneOf()
      Terminate(signal)
    },
    {
      nondet direction = Directions.oneOf()
      any { SendAbort(direction), AckAbort(direction) }
    },
    {
      nondet kind = Work.oneOf()
      TryNewWork(kind)
    },
    RespondOnConnect, CloseQuic
  }

  // WT HTTP/3 drafts 16 and 17, Section 6.
  val SessionGoneAbortsBeforeClose = state.quicClosed implies state.sent == RequiredAborts
  val NoNewWorkAfterEnd = state.lateWork == Set()
  val CapsuleGetsConnectReply = (state.signal == "capsule" and state.quicClosed) implies
    state.connectResponse.in(Set("fin", "reset"))

  val ConnectReplyWaitsForAbortAcks = state.connectResponse != "none" implies state.acked == Directions

  temporal FairSpecFairness = and {
    Directions.forall(direction => SendAbort(direction).weakFair(state) and AckAbort(direction).weakFair(state)),
    RespondOnConnect.weakFair(state), CloseQuic.weakFair(state)
  }

  temporal TeardownSettles = leadsTo(Ended, state.quicClosed)
}
