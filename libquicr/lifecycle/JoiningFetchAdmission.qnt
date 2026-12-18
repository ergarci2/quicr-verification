module JoiningFetchAdmission {
  type Parent = Absent | Pending | Established
  type Join = Idle | Buffered | Accepted | InvalidRange | TimedOut
  type Update = NoUpdate | Pause | Resume
  type Fault = Correct | EvaluatePending | SkipUpdate | AllowInvalidRange | UseLiveEdge | DropOnPause

  const FaultMode: Fault

  var state: {
    parent: Parent,
    join: Join,
    forward: bool,
    hasObjects: bool,
    update: Update,
    largestGroup: int,
    joiningGroup: int,
    relative: bool,
    evaluatedEarly: bool,
    evaluatedWithUpdate: bool,
    acceptedOutOfRange: bool,
    accepted: bool,
    startGroup: int,
    joiningGroupAtAcceptance: int,
    endGroup: int,
    endObject: int,
  }

  action init = state' = {
    parent: Absent, join: Idle, forward: false, hasObjects: false, update: NoUpdate,
    largestGroup: 2, joiningGroup: 0, relative: false, evaluatedEarly: false,
    evaluatedWithUpdate: false, acceptedOutOfRange: false, accepted: false,
    startGroup: 0, joiningGroupAtAcceptance: 0, endGroup: 0, endObject: 0,
  }

  action OpenParent(hasObjects) = all {
    state.parent == Absent,
    state' = { ...state, parent: Pending, hasObjects: hasObjects },
  }

  action Establish = all {
    state.parent == Pending,
    state' = { ...state, parent: Established },
  }

  action AdvanceLargest = all {
    state.hasObjects and state.largestGroup == 2,
    state' = { ...state, largestGroup: 3 },
  }

  action QueueUpdate(update) = all {
    state.parent != Absent and state.update == NoUpdate,
    update.in(Set(Pause, Resume)),
    (update == Resume) != state.forward,
    state' = { ...state, update: update },
  }

  action ApplyUpdate = all {
    state.parent == Established and state.update != NoUpdate,
    state' = {
      ...state,
      forward: state.update == Resume,
      update: NoUpdate,
      joiningGroup: if (state.update == Resume) state.largestGroup else state.joiningGroup,
      join: if (FaultMode == DropOnPause and state.update == Pause and state.accepted) InvalidRange else state.join,
    },
  }

  action Receive(relative) = all {
    state.parent != Absent and state.join == Idle,
    state' = { ...state, join: Buffered, relative: relative },
  }

  action Evaluate = {
    val group = if (FaultMode == UseLiveEdge) state.largestGroup else state.joiningGroup
    val invalid = not(state.forward and state.hasObjects)
    val accept = not(invalid) or FaultMode == AllowInvalidRange
    all {
      state.join == Buffered,
      state.parent == Established or FaultMode == EvaluatePending,
      state.update == NoUpdate or FaultMode == SkipUpdate,
      state' = {
        ...state,
        join: if (accept) Accepted else InvalidRange,
        evaluatedEarly: state.parent != Established,
        evaluatedWithUpdate: state.update != NoUpdate,
        acceptedOutOfRange: accept and invalid,
        accepted: accept,
        startGroup: if (state.relative) group - 1 else 1,
        joiningGroupAtAcceptance: state.joiningGroup,
        endGroup: group,
        endObject: 3,
      },
    }
  }

  action Timeout = all {
    state.join == Buffered and state.parent == Pending,
    state' = { ...state, join: TimedOut },
  }

  action step = any {
    {
      nondet hasObjects = Bool.oneOf()
      OpenParent(hasObjects)
    },
    Establish,
    AdvanceLargest,
    {
      nondet update = Set(Pause, Resume).oneOf()
      QueueUpdate(update)
    },
    ApplyUpdate,
    {
      nondet relative = Bool.oneOf()
      Receive(relative)
    },
    Evaluate,
    Timeout,
  }

  val WaitsForParent = not(state.evaluatedEarly)
  val AppliesUpdateBeforeJoining = not(state.evaluatedWithUpdate)
  val RejectsPausedOrEmptyTrack = not(state.acceptedOutOfRange)

  val UsesSavedJoiningLocation = state.accepted implies and {
    state.endGroup == state.joiningGroupAtAcceptance,
    state.endObject == 3,
    state.startGroup == (if (state.relative) state.joiningGroupAtAcceptance - 1 else 1),
  }

  val NoAcceptedJoinCancelledByPause = state.accepted implies state.join == Accepted
}
