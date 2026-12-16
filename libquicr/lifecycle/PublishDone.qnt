module PublishDone {
  type CountPolicy = ReportExact | ReportZero | ReportUnknown
  type StreamCount = NotReported | Known (int) | Unknown
  type PublishPhase = Publishing | Closing | Done

  const CountMode: CountPolicy
  const MaxStreams: int
  const CloseBeforeDone: bool

  pure val Assumptions = and {
    MaxStreams >= 0,
    CloseBeforeDone.in(Bool),
    CountMode.in(Set(ReportExact, ReportZero, ReportUnknown))
  }
  assume ValidAssumptions = Assumptions

  var reportedCount: StreamCount
  var closeRequested: bool
  var opened: int
  var open: int
  var phase: PublishPhase

  action init = all {
    phase' = Publishing,
    opened' = 0,
    open' = 0,
    reportedCount' = NotReported,
    closeRequested' = false
  }

  action OpenSubgroup = all {
    phase == Publishing and opened < MaxStreams,
    opened' = opened + 1,
    open' = open + 1,
    phase' = phase,
    reportedCount' = reportedCount,
    closeRequested' = closeRequested
  }

  action CloseSubgroup = all {
    phase == Publishing and open > 0,
    open' = open - 1,
    phase' = phase,
    opened' = opened,
    reportedCount' = reportedCount,
    closeRequested' = closeRequested
  }

  // EndAllSubgroupsInternal requests terminal operations for all subgroup
  // streams. In current UnpublishTrack it precedes SendPublishDone. The old
  // order is retained as a control configuration.
  action EndSubgroups = all {
    (if (CloseBeforeDone) phase == Publishing else phase == Done),
    not(closeRequested),
    phase' = (if (CloseBeforeDone) Closing else Done),
    closeRequested' = true,
    open' = 0,
    opened' = opened,
    reportedCount' = reportedCount
  }

  // The current source reports the exact count. The unknown-count control
  // uses the draft-18 sentinel when streams opened but the count is unavailable.
  action SendDone = all {
    phase == (if (CloseBeforeDone) Closing else Publishing),
    phase' = Done,
    reportedCount' = match CountMode {
      | ReportExact => Known(opened)
      | ReportZero => Known(0)
      | ReportUnknown => if (opened > 0) Unknown else Known(0)
    },
    opened' = opened,
    open' = open,
    closeRequested' = closeRequested
  }

  action step = any {
    OpenSubgroup,
    CloseSubgroup,
    EndSubgroups,
    SendDone
  }

  val TypeOK = and {
    opened.in(0.to(MaxStreams)),
    open.in(0.to(MaxStreams)),
    open <= opened,
    match reportedCount {
      | Known (count) => count.in(0.to(MaxStreams))
      | _ => true
    },
    closeRequested.in(Bool)
  }

  // This is source-level call order: a terminal operation has been requested
  // for each subgroup before PUBLISH_DONE is enqueued. QUIC delivery ordering
  // between streams is outside the model.
  val DoneAfterCloseRequests = phase == Done implies closeRequested and open == 0

  val ReportedCountValid = phase == Done implies reportedCount == Known(opened) or opened > 0 and reportedCount == Unknown

  val UnknownCountWhenOpened = phase == Done and opened > 0 implies reportedCount == Unknown
}
