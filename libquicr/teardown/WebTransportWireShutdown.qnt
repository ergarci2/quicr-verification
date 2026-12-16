module WebTransportWireShutdown {
  const CloseBeforeAborts: bool
  const AbortCode: str
  const RejectAfterEnd: bool

  pure val Streams = Set(1, 2)
  pure val Aborts = Set((1, "send"), (1, "receive"), (2, "send"), (2, "receive"))

  var state: {
    termination: str, dataReset: bool, newWork: Set[str],
    sentAborts: Set[(int, str)], receivedAborts: Set[(int, str)], lostAborts: Set[(int, str)],
    wrongCode: bool, quicClosed: bool,
    receivePending: bool, received: bool, closeNotices: int, admittedAfterEnd: bool
  }

  action init = state' = {
    termination: "live", dataReset: false, newWork: Set(),
    sentAborts: Set(), receivedAborts: Set(), lostAborts: Set(), wrongCode: false, quicClosed: false,
    receivePending: true, received: false, closeNotices: 0, admittedAfterEnd: false
  }

  action Terminate(signal) = all {
    state.termination == "live", not("stream".in(state.newWork)),
    state' = { ...state, termination: signal }
  }

  val RequiredAborts = if (state.dataReset) Aborts.exclude(Set((1, "receive"))) else Aborts

  action EmitAbort(abort) = all {
    state.termination != "live", not(state.quicClosed), abort.in(RequiredAborts.exclude(state.sentAborts)),
    state' = { ...state, sentAborts: state.sentAborts.union(Set(abort)),
      wrongCode: state.wrongCode or AbortCode != "WT_SESSION_GONE" }
  }

  action LoseAbort(abort) = all {
    not(state.quicClosed), abort.in(state.sentAborts.exclude(state.receivedAborts.union(state.lostAborts))),
    state' = { ...state, sentAborts: state.sentAborts.exclude(Set(abort)),
      lostAborts: state.lostAborts.union(Set(abort)) }
  }

  action AcknowledgeAbort(abort) = all {
    not(state.quicClosed), abort.in(state.sentAborts.exclude(state.receivedAborts)),
    state' = { ...state, receivedAborts: state.receivedAborts.union(Set(abort)) }
  }

  action CloseQuic = all {
    state.termination != "live", not(state.quicClosed),
    CloseBeforeAborts or state.receivedAborts == RequiredAborts,
    state' = { ...state, quicClosed: true }
  }

  action ResetDataStream = all {
    state.termination == "live", not(state.dataReset),
    state' = { ...state, dataReset: true }
  }

  action TryNewWork(kind) = {
    // One isolated reset still permits a replacement. A terminal session rejects work.
    val ended = state.termination != "live"
    val accept = not(ended) or not(RejectAfterEnd)
    all {
      state.dataReset or ended, not(kind.in(state.newWork)),
      state' = { ...state, newWork: if (accept) state.newWork.union(Set(kind)) else state.newWork,
        admittedAfterEnd: state.admittedAfterEnd or (ended and accept) }
    }
  }

  action DeliverReceive = all {
    state.receivePending,
    state' = { ...state, receivePending: false, received: true }
  }

  action DeliverClose = all {
    state.termination != "live", not(state.receivePending), state.closeNotices == 0,
    state' = { ...state, closeNotices: 1 }
  }

  action step = any {
    Terminate("fin"), Terminate("reset"), ResetDataStream, TryNewWork("stream"), TryNewWork("datagram"),
    {
      nondet abort = Aborts.oneOf()
      any { EmitAbort(abort), LoseAbort(abort), AcknowledgeAbort(abort) }
    },
    CloseQuic, DeliverReceive, DeliverClose
  }

  val WireAbortsBeforeQuicClose = state.quicClosed implies state.receivedAborts == RequiredAborts
  val NoNewWorkAfterEnd = not(state.admittedAfterEnd)
  val WireAbortCodeCorrect = not(state.wrongCode)
  val IsolatedDataReset = state.termination == "live" implies
    (state.sentAborts == Set() and not(state.quicClosed) and state.closeNotices == 0)

  temporal FairSpecFairness = and {
    Aborts.forall(abort => EmitAbort(abort).weakFair(state) and AcknowledgeAbort(abort).weakFair(state)),
    CloseQuic.weakFair(state), DeliverReceive.weakFair(state), DeliverClose.weakFair(state)
  }
  temporal TerminationSettles = leadsTo(state.termination != "live", and {
    state.quicClosed, state.received, state.closeNotices == 1
  })
}
