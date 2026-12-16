module MigrationDelivery {
  type DeliveryMode = StreamMode | DatagramMode
  type ResumeCursor = NoCursor | AtLocation (int)
  type MigrationPhase = OldPath | Requested | ReplacementActive | Complete

  // Two published locations, represented by separate groups. Either can reach
  // the subscriber first over an old connection. A replacement SUBSCRIBE uses
  // the handler's latest delivered location as its lower bound.
  const Mode: DeliveryMode
  const InclusiveResume: bool
  const AllowLateOld: bool
  const FirstOld: int

  pure val Objects = Set(1, 2)

  pure val Assumptions = and {
    Mode.in(Set(StreamMode, DatagramMode)),
    FirstOld.in(Objects),
    InclusiveResume.in(Bool),
    AllowLateOld.in(Bool)
  }
  assume ValidAssumptions = Assumptions

  type State = {
    oldOpen: bool,
    oldSent: Set[int],
    phase: MigrationPhase,
    newOpen: bool,
    newSent: Set[int],
    callbackCount: int -> int,
    start: int,
    latest: ResumeCursor,
  }

  var state: State

  action init = state' = {
    phase: OldPath,
    oldOpen: true,
    newOpen: false,
    oldSent: Set(),
    newSent: Set(),
    callbackCount: Objects.mapBy(i => 0),
    latest: NoCursor,
    start: 1,
  }

  // RecvSubgroupObject calls ObjectReceived, then records the location.
  // DgramDataRecv calls ObjectReceived without updating that cursor.
  def withDelivery(delivery: State, i: int): State = {
    ...delivery,
    callbackCount: delivery.callbackCount.set(i, delivery.callbackCount.get(i) + 1),
    latest: if (Mode == StreamMode) AtLocation(i) else delivery.latest,
  }

  action OldDeliverFirst = all {
    state.phase == OldPath,
    state.oldOpen,
    state.oldSent == Set(),
    state' = withDelivery({ ...state, oldSent: Set(FirstOld) }, FirstOld),
  }

  // StartMigrationRequests snapshots the cursor when it builds the request.
  // InclusiveResume=TRUE models the current source. FALSE is a control that
  // requests the next location after the last stream callback.
  action StartMigration = all {
    state.phase == OldPath,
    state.oldSent != Set(),
    state' = {
      ...state,
      phase: Requested,
      start: if (Mode == StreamMode) match state.latest {
        | NoCursor => 1
        | AtLocation (id) => if (InclusiveResume) id else id + 1
      } else 1,
    },
  }

  // The replacement request succeeds and its data path becomes available.
  action AcceptReplacement = all {
    state.phase == Requested,
    state' = {
      ...state,
      phase: ReplacementActive,
      newOpen: true,
    },
  }

  // Old subgroup streams may have been bound to the handler before cutover.
  action OldDeliverLate(i) = all {
    AllowLateOld,
    state.phase.in(Set(Requested, ReplacementActive)),
    state.oldOpen,
    i.in(Objects.exclude(state.oldSent)),
    state' = withDelivery({ ...state, oldSent: state.oldSent.union(Set(i)) }, i),
  }

  // A publisher can replay any published location that passes the filter.
  // Each connection sends each location at most once in this model.
  action NewDeliver(i) = all {
    state.phase == ReplacementActive,
    state.newOpen,
    i.in(Objects.exclude(state.newSent)),
    i >= state.start,
    state' = withDelivery({ ...state, newSent: state.newSent.union(Set(i)) }, i),
  }

  action CloseOld = all {
    state.phase.in(Set(Requested, ReplacementActive)),
    state.oldOpen,
    state' = { ...state, oldOpen: false },
  }

  // The replacement source finishes after offering every published location
  // allowed by its filter. This is an explicit environment assumption.
  action CloseNew = all {
    state.phase == ReplacementActive,
    state.newOpen,
    Objects.forall(i => i >= state.start implies i.in(state.newSent)),
    state' = { ...state, newOpen: false },
  }

  action Finish = all {
    state.phase == ReplacementActive,
    not(state.oldOpen),
    not(state.newOpen),
    state' = { ...state, phase: Complete },
  }

  action step = any {
    OldDeliverFirst,
    StartMigration,
    AcceptReplacement,
    {
      nondet i = Objects.oneOf()
      OldDeliverLate(i)
    },
    {
      nondet i = Objects.oneOf()
      NewDeliver(i)
    },
    CloseOld,
    CloseNew,
    Finish
  }

  val TypeOK = and {
    state.oldOpen.in(Bool),
    state.newOpen.in(Bool),
    state.oldSent.subseteq(Objects),
    state.newSent.subseteq(Objects),
    and {
      state.callbackCount.keys() == Objects,
      Objects.forall(i => state.callbackCount.get(i).in(0.to(2)))
    },
    match state.latest {
      | NoCursor => true
      | AtLocation (id) => id.in(Objects)
    },
    state.start.in(1.to(3))
  }

  val CountMatches = Objects.forall(i => state.callbackCount.get(i) == (if (i.in(state.oldSent)) 1 else 0) + (if (i.in(state.newSent)) 1 else 0))

  val NewRespectsFilter = state.newSent.forall(i => i >= state.start)

  val DatagramCursorEmpty = Mode == DatagramMode implies state.latest == NoCursor

  // Candidate callback policies. Source profiles below deliberately check
  // these even though the API's replay contract needs to be defined.
  val NoDuplicateCallback = Objects.forall(i => state.callbackCount.get(i) <= 1)

  val NoDuplicateBeyondStart = state.phase.in(Set(Requested, ReplacementActive, Complete)) implies Objects.forall(i => i > state.start implies state.callbackCount.get(i) <= 1)

  val NoGapWhenComplete = state.phase == Complete implies Objects.forall(i => state.callbackCount.get(i) > 0)
}
