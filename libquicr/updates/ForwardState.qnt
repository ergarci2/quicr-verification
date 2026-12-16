module ForwardState {
  type EndpointRole = Client | Server
  type ForwardStatus = Ok | Paused | NewGroupRequested

  // Two updates to the same established publication. Either can set the
  // forward state; the second can also request a new group.
  const FirstForward: bool
  const SecondForward: bool
  const Mode: EndpointRole
  const SecondForwardPresent: bool

  const PreservePause: bool
  const SecondNewGroup: bool

  pure val Assumptions = and {
    Mode.in(Set(Client, Server)),
    FirstForward.in(Bool),
    SecondForwardPresent.in(Bool),
    SecondForward.in(Bool),
    SecondNewGroup.in(Bool),
    PreservePause.in(Bool)
  }
  assume ValidAssumptions = Assumptions

  var desiredForward: bool
  var applied: int
  var attempted: bool
  var status: ForwardStatus
  var objectPublished: bool

  val stateVars = (applied, desiredForward, status, attempted, objectPublished)

  action init = all {
    applied' = 0,
    desiredForward' = true,
    status' = Ok,
    attempted' = false,
    objectPublished' = false
  }

  action ApplyFirst = all {
    applied == 0,
    applied' = 1,
    desiredForward' = FirstForward,
    status' = (if (FirstForward) Ok else Paused),
    attempted' = attempted,
    objectPublished' = objectPublished
  }

  // Client mode matches PublishTrackHandler::RequestUpdateReceived: FORWARD
  // first changes status, then NEW_GROUP_REQUEST can overwrite it. Server mode
  // resolves omitted FORWARD from existing state, then selects status using
  // NEW_GROUP_REQUEST. PreservePause is a control for the client-mode path.
  val SecondDesiredForward = (if (SecondForwardPresent) SecondForward else desiredForward)

  action ApplySecond = all {
    applied == 1,
    applied' = 2,
    desiredForward' = SecondDesiredForward,
    status' = (if (Mode == Server)
      (if (SecondForwardPresent or SecondNewGroup)
        (if (not(SecondDesiredForward))
          Paused
        else
          (if (SecondNewGroup) NewGroupRequested else Ok))
      else
        status)
    else
      (if (SecondNewGroup and (not(PreservePause) or SecondDesiredForward))
        NewGroupRequested
      else
        (if (SecondForwardPresent) (if (SecondForward) Ok else Paused) else status))),
    attempted' = attempted,
    objectPublished' = objectPublished
  }

  // Both PublishObject paths return kPaused in that state. The
  // kNewGroupRequested path is allowed to continue to the send path.
  action AttemptPublish = all {
    applied == 2,
    not(attempted),
    attempted' = true,
    objectPublished' = status != Paused,
    status' = (if (status == NewGroupRequested) Ok else status),
    applied' = applied,
    desiredForward' = desiredForward
  }

  action step = any {
    ApplyFirst,
    ApplySecond,
    AttemptPublish
  }

  temporal SpecFairness = and {
    ApplyFirst.weakFair(stateVars),
    ApplySecond.weakFair(stateVars),
    AttemptPublish.weakFair(stateVars)
  }

  val TypeOK = and {
    applied.in(0.to(2)),
    desiredForward.in(Bool),
    attempted.in(Bool),
    objectPublished.in(Bool)
  }

  val PausedStatus = (applied == 2 and not(desiredForward)) and not(attempted) implies status == Paused

  val NoPublishWhenForwardFalse = not(desiredForward) implies not(objectPublished)

  temporal EventuallyAttempted = eventually(attempted)
}
