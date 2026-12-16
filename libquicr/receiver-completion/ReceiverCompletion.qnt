module ReceiverCompletion {
  type StoredCount = NoReport | Report (int)

  const MaxStreams: int
  const ServerDoneMessageCallback: bool
  const ReportedCount: int

  const RequireHeaderBeforeDone: bool
  const GuardDuplicate: bool

  pure val Assumptions = and {
    MaxStreams >= 0,
    MaxStreams <= 2,
    ReportedCount >= 0,
    ServerDoneMessageCallback.in(Bool),
    GuardDuplicate.in(Bool),
    RequireHeaderBeforeDone.in(Bool)
  }
  assume ValidAssumptions = Assumptions

  pure val DataStreams = 1.to(MaxStreams)
  var state: {
    requestOpen: bool,
    reportedCount: StoredCount,
    doneSeen: bool,
    doneCallbacks: int,
    ended: Set[int],
    closeCallbacks: int,
    opened: Set[int],
  }

  action init = state' = {
    requestOpen: true,
    doneSeen: false,
    reportedCount: NoReport,
    opened: Set(),
    ended: Set(),
    doneCallbacks: 0,
    closeCallbacks: 0,
  }

  // A subgroup header may arrive after PUBLISH_DONE because data and request
  // streams have independent delivery order. A new header cannot bind after
  // OnRemoteRequestClose removes the subscription's alias entry.
  action DataHeader(s) = all {
    state.requestOpen,
    s.in(DataStreams.exclude(state.opened)),
    state' = { ...state, opened: state.opened.union(Set(s)) },
  }

  // A previously bound subgroup stream can finish after the request stream.
  action DataEnd(s) = all {
    s.in(state.opened.exclude(state.ended)),
    state' = { ...state, ended: state.ended.union(Set(s)) },
  }

  // PUBLISH_DONE stores the advertised count on the handler. In server mode
  // this path also invokes PublishDoneReceived, but leaves the request handler.
  action ReceiveDone = all {
    state.requestOpen,
    not(state.doneSeen),
    not(RequireHeaderBeforeDone) or state.opened != Set(),
    state' = {
      ...state,
      doneSeen: true,
      reportedCount: Report(ReportedCount),
      doneCallbacks: state.doneCallbacks + (if (ServerDoneMessageCallback) 1 else 0),
    },
  }

  // FIN and RESET share the same request-close path. The mapping and handler
  // are removed before the terminal callback. The stored count, including zero,
  // suppresses closure notification in either role.
  action CloseRequest = all {
    state.requestOpen,
    state' = {
      ...state,
      requestOpen: false,
      closeCallbacks: state.closeCallbacks + (if (not(GuardDuplicate) or state.reportedCount == NoReport) 1 else 0),
    },
  }

  action step = any {
    {
      nondet s = DataStreams.oneOf()
      any {
        DataHeader(s),
        DataEnd(s)
      }
    },
    ReceiveDone,
    CloseRequest
  }

  val TypeOK = and {
    state.requestOpen.in(Bool),
    state.doneSeen.in(Bool),
    state.reportedCount.in(Set(NoReport, Report(ReportedCount))),
    state.opened.subseteq(DataStreams),
    state.ended.subseteq(state.opened),
    state.doneCallbacks.in(0.to(1)),
    state.closeCallbacks.in(0.to(1))
  }

  val ReportStoredExactly = state.doneSeen implies state.reportedCount == Report(ReportedCount)

  val NoReportBeforeDone = not(state.doneSeen) implies state.reportedCount == NoReport

  val DoneCallbackFollowsMessage = state.doneCallbacks > 0 implies state.doneSeen

  val CloseCallbackFollowsClosure = state.closeCallbacks > 0 implies not(state.requestOpen)

  val NoDoneMessageCallbackInClientMode = not(ServerDoneMessageCallback) implies state.doneCallbacks == 0

  val CloseWithoutReportNotifies = (not(state.requestOpen) and state.reportedCount == NoReport) implies state.closeCallbacks == 1

  // This is checked for one incoming PUBLISH_DONE and ordinary request close.
  val TerminalCallbackAtMostOnce = state.doneCallbacks + state.closeCallbacks <= 1

  // Optional application completion contract. The source invokes the callback
  // on PUBLISH_DONE without waiting for subgroup stream endings, so this is
  // expected to fail; the API has not specified that the callback means every
  // data stream is complete.
  val DoneCallbackAfterDataEnd = state.doneCallbacks > 0 implies state.ended == DataStreams
}
