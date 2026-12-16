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

  var oldOpen: bool
  var oldSent: Set[int]
  var phase: MigrationPhase
  var newOpen: bool
  var newSent: Set[int]

  var callbackCount: int -> int
  var start: int
  var latest: ResumeCursor

  action init = all {
    phase' = OldPath,
    oldOpen' = true,
    newOpen' = false,
    oldSent' = Set(),
    newSent' = Set(),
    callbackCount' = Objects.mapBy(i => 0),
    latest' = NoCursor,
    start' = 1
  }

  // RecvSubgroupObject calls ObjectReceived, then records the location.
  // DgramDataRecv calls ObjectReceived without updating that cursor.
  action OldDeliverFirst = all {
    phase == OldPath,
    oldOpen,
    oldSent == Set(),
    oldSent' = Set(FirstOld),
    callbackCount' = callbackCount.set(FirstOld, callbackCount.get(FirstOld) + 1),
    latest' = (if (Mode == StreamMode) AtLocation(FirstOld) else latest),
    phase' = phase,
    oldOpen' = oldOpen,
    newOpen' = newOpen,
    newSent' = newSent,
    start' = start
  }

  // StartMigrationRequests snapshots the cursor when it builds the request.
  // InclusiveResume=TRUE models the current source. FALSE is a control that
  // requests the next location after the last stream callback.
  action StartMigration = all {
    phase == OldPath,
    oldSent != Set(),
    phase' = Requested,
    start' = if (Mode == StreamMode) match latest {
      | NoCursor => 1
      | AtLocation (id) => if (InclusiveResume) id else id + 1
    } else 1,
    oldOpen' = oldOpen,
    newOpen' = newOpen,
    oldSent' = oldSent,
    newSent' = newSent,
    callbackCount' = callbackCount,
    latest' = latest
  }

  // The replacement request succeeds and its data path becomes available.
  action AcceptReplacement = all {
    phase == Requested,
    phase' = ReplacementActive,
    newOpen' = true,
    oldOpen' = oldOpen,
    oldSent' = oldSent,
    newSent' = newSent,
    callbackCount' = callbackCount,
    latest' = latest,
    start' = start
  }

  // Old subgroup streams may have been bound to the handler before cutover.
  action OldDeliverLate(i) = all {
    AllowLateOld,
    phase.in(Set(Requested, ReplacementActive)),
    oldOpen,
    i.in(Objects.exclude(oldSent)),
    oldSent' = oldSent.union(Set(i)),
    callbackCount' = callbackCount.set(i, callbackCount.get(i) + 1),
    latest' = (if (Mode == StreamMode) AtLocation(i) else latest),
    phase' = phase,
    oldOpen' = oldOpen,
    newOpen' = newOpen,
    newSent' = newSent,
    start' = start
  }

  // A publisher can replay any published location that passes the filter.
  // Each connection sends each location at most once in this model.
  action NewDeliver(i) = all {
    phase == ReplacementActive,
    newOpen,
    i.in(Objects.exclude(newSent)),
    i >= start,
    newSent' = newSent.union(Set(i)),
    callbackCount' = callbackCount.set(i, callbackCount.get(i) + 1),
    latest' = (if (Mode == StreamMode) AtLocation(i) else latest),
    phase' = phase,
    oldOpen' = oldOpen,
    newOpen' = newOpen,
    oldSent' = oldSent,
    start' = start
  }

  action CloseOld = all {
    phase.in(Set(Requested, ReplacementActive)),
    oldOpen,
    oldOpen' = false,
    phase' = phase,
    newOpen' = newOpen,
    oldSent' = oldSent,
    newSent' = newSent,
    callbackCount' = callbackCount,
    latest' = latest,
    start' = start
  }

  // The replacement source finishes after offering every published location
  // allowed by its filter. This is an explicit environment assumption.
  action CloseNew = all {
    phase == ReplacementActive,
    newOpen,
    Objects.forall(i => i >= start implies i.in(newSent)),
    newOpen' = false,
    phase' = phase,
    oldOpen' = oldOpen,
    oldSent' = oldSent,
    newSent' = newSent,
    callbackCount' = callbackCount,
    latest' = latest,
    start' = start
  }

  action Finish = all {
    phase == ReplacementActive,
    not(oldOpen),
    not(newOpen),
    phase' = Complete,
    oldOpen' = oldOpen,
    newOpen' = newOpen,
    oldSent' = oldSent,
    newSent' = newSent,
    callbackCount' = callbackCount,
    latest' = latest,
    start' = start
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
    oldOpen.in(Bool),
    newOpen.in(Bool),
    oldSent.subseteq(Objects),
    newSent.subseteq(Objects),
    and {
      callbackCount.keys() == Objects,
      Objects.forall(i => callbackCount.get(i).in(0.to(2)))
    },
    match latest {
      | NoCursor => true
      | AtLocation (id) => id.in(Objects)
    },
    start.in(1.to(3))
  }

  val CountMatches = Objects.forall(i => callbackCount.get(i) == (if (i.in(oldSent)) 1 else 0) + (if (i.in(newSent)) 1 else 0))

  val NewRespectsFilter = newSent.forall(i => i >= start)

  val DatagramCursorEmpty = Mode == DatagramMode implies latest == NoCursor

  // Candidate callback policies. Source profiles below deliberately check
  // these even though the API's replay contract needs to be defined.
  val NoDuplicateCallback = Objects.forall(i => callbackCount.get(i) <= 1)

  val NoDuplicateBeyondStart = phase.in(Set(Requested, ReplacementActive, Complete)) implies Objects.forall(i => i > start implies callbackCount.get(i) <= 1)

  val NoGapWhenComplete = phase == Complete implies Objects.forall(i => callbackCount.get(i) > 0)
}
