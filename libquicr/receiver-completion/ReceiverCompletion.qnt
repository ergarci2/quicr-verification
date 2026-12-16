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
  var requestOpen: bool
  var reportedCount: StoredCount
  var doneSeen: bool

  var doneCallbacks: int
  var ended: Set[int]
  var closeCallbacks: int
  var opened: Set[int]

  action init = all {
    requestOpen' = true,
    doneSeen' = false,
    reportedCount' = NoReport,
    opened' = Set(),
    ended' = Set(),
    doneCallbacks' = 0,
    closeCallbacks' = 0
  }

  // A subgroup header may arrive after PUBLISH_DONE because data and request
  // streams have independent delivery order. A new header cannot bind after
  // OnRemoteRequestClose removes the subscription's alias entry.
  action DataHeader(s) = all {
    requestOpen,
    s.in(DataStreams.exclude(opened)),
    opened' = opened.union(Set(s)),
    doneSeen' = doneSeen,
    reportedCount' = reportedCount,
    ended' = ended,
    doneCallbacks' = doneCallbacks,
    closeCallbacks' = closeCallbacks,
    requestOpen' = requestOpen
  }

  // A previously bound subgroup stream can finish after the request stream.
  action DataEnd(s) = all {
    s.in(opened.exclude(ended)),
    ended' = ended.union(Set(s)),
    requestOpen' = requestOpen,
    doneSeen' = doneSeen,
    reportedCount' = reportedCount,
    opened' = opened,
    doneCallbacks' = doneCallbacks,
    closeCallbacks' = closeCallbacks
  }

  // PUBLISH_DONE stores the advertised count on the handler. In server mode
  // this path also invokes PublishDoneReceived, but leaves the request handler.
  action ReceiveDone = all {
    requestOpen,
    not(doneSeen),
    not(RequireHeaderBeforeDone) or opened != Set(),
    doneSeen' = true,
    reportedCount' = Report(ReportedCount),
    doneCallbacks' = doneCallbacks + (if (ServerDoneMessageCallback) 1 else 0),
    requestOpen' = requestOpen,
    opened' = opened,
    ended' = ended,
    closeCallbacks' = closeCallbacks
  }

  // FIN and RESET share the same request-close path. The mapping and handler
  // are removed before the terminal callback. The stored count, including zero,
  // suppresses closure notification in either role.
  action CloseRequest = all {
    requestOpen,
    requestOpen' = false,
    closeCallbacks' = closeCallbacks + (if (not(GuardDuplicate) or reportedCount == NoReport) 1 else 0),
    doneSeen' = doneSeen,
    reportedCount' = reportedCount,
    opened' = opened,
    ended' = ended,
    doneCallbacks' = doneCallbacks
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
    requestOpen.in(Bool),
    doneSeen.in(Bool),
    reportedCount.in(Set(NoReport, Report(ReportedCount))),
    opened.subseteq(DataStreams),
    ended.subseteq(opened),
    doneCallbacks.in(0.to(1)),
    closeCallbacks.in(0.to(1))
  }

  val ReportStoredExactly = doneSeen implies reportedCount == Report(ReportedCount)

  val NoReportBeforeDone = not(doneSeen) implies reportedCount == NoReport

  val DoneCallbackFollowsMessage = doneCallbacks > 0 implies doneSeen

  val CloseCallbackFollowsClosure = closeCallbacks > 0 implies not(requestOpen)

  val NoDoneMessageCallbackInClientMode = not(ServerDoneMessageCallback) implies doneCallbacks == 0

  val CloseWithoutReportNotifies = (not(requestOpen) and reportedCount == NoReport) implies closeCallbacks == 1

  // This is checked for one incoming PUBLISH_DONE and ordinary request close.
  val TerminalCallbackAtMostOnce = doneCallbacks + closeCallbacks <= 1

  // Optional application completion contract. The source invokes the callback
  // on PUBLISH_DONE without waiting for subgroup stream endings, so this is
  // expected to fail; the API has not specified that the callback means every
  // data stream is complete.
  val DoneCallbackAfterDataEnd = doneCallbacks > 0 implies ended == DataStreams
}
