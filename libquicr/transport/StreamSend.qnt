module StreamSend {
  type Cursor = Idle | Writing ({ id: int, offset: int })

  const MaxCapacity: int
  const ObjectBytes: int
  const UseNonemptyRetireGuard: bool

  pure val Assumptions = and {
    ObjectBytes > 0,
    MaxCapacity > 0,
    UseNonemptyRetireGuard.in(Bool)
  }
  assume ValidAssumptions = Assumptions

  pure val Objects = Set(1, 2)

  var finAfter: Set[int]
  var current: Cursor
  var enqueueOrder: List[int]
  var enqueued: Set[int]
  var queue: List[int]

  var retired: Set[int]
  var active: bool
  var markPending: bool
  var wakePending: bool
  var copied: int -> int
  var retireOrder: List[int]
  var closed: bool
  var closeOnEmpty: bool

  val stateVars = (queue, enqueued, enqueueOrder, finAfter, current, copied, retired, retireOrder, markPending, wakePending, active, closeOnEmpty, closed)

  action init = all {
    queue' = [],
    enqueued' = Set(),
    enqueueOrder' = [],
    finAfter' = Set(),
    current' = Idle,
    copied' = Objects.mapBy(id => 0),
    retired' = Set(),
    retireOrder' = [],
    markPending' = false,
    wakePending' = false,
    active' = false,
    closeOnEmpty' = false,
    closed' = false
  }

  // Enqueue tests whether both the queue and current TX object are empty while
  // holding tx_mutex. The application thread then queues a mark for the network
  // thread. A new mark wakes that thread when its mark queue was empty.
  action Enqueue(id, finish) = all {
    id.in(Objects.exclude(enqueued)),
    finish.in(Bool),
    not(closed),
    markPending' = (markPending or queue == [] and current == Idle),
    wakePending' = (wakePending or (queue == [] and current == Idle) and not(markPending)),
    queue' = queue.append(id),
    enqueued' = enqueued.union(Set(id)),
    enqueueOrder' = enqueueOrder.append(id),
    finAfter' = (if (finish) finAfter.union(Set(id)) else finAfter),
    current' = current,
    copied' = copied,
    retired' = retired,
    retireOrder' = retireOrder,
    active' = active,
    closeOnEmpty' = closeOnEmpty,
    closed' = closed
  }

  action ProcessMark = all {
    markPending,
    markPending' = false,
    wakePending' = false,
    active' = not(closed),
    queue' = queue,
    enqueued' = enqueued,
    enqueueOrder' = enqueueOrder,
    finAfter' = finAfter,
    current' = current,
    copied' = copied,
    retired' = retired,
    retireOrder' = retireOrder,
    closeOnEmpty' = closeOnEmpty,
    closed' = closed
  }

  // A valid picoquic callback supplies a buffer for any length <= capacity.
  // The pinned source retires an object whenever nextOffset is zero. The
  // guard control additionally requires a nonempty write.
  action PrepareOne(capacity, id, afterQueue) = all {
    not(closed) and active,
    capacity.in(0.to(MaxCapacity)),
    {
      val sent = if (ObjectBytes > capacity) capacity else ObjectBytes
      val nextOffset = if (ObjectBytes > capacity) capacity else 0
      val shouldRetire = nextOffset == 0 and (not(UseNonemptyRetireGuard) or sent > 0)
      val afterCurrent = if (shouldRetire) Idle else Writing({ id: id, offset: nextOffset })
      val wantsFin = closeOnEmpty or id.in(finAfter)
      val finishNow = (wantsFin and afterQueue == []) and afterCurrent == Idle
      all {
        queue' = afterQueue,
        current' = afterCurrent,
        copied' = copied.set(id, copied.get(id) + sent),
        retired' = (if (shouldRetire) retired.union(Set(id)) else retired),
        retireOrder' = (if (shouldRetire) retireOrder.append(id) else retireOrder),
        closeOnEmpty' = wantsFin,
        closed' = finishNow,
        active' = (afterQueue != [] or afterCurrent != Idle)
      }
    },
    enqueued' = enqueued,
    enqueueOrder' = enqueueOrder,
    finAfter' = finAfter,
    markPending' = markPending,
    wakePending' = wakePending
  }

  action PrepareQueued(capacity) = all {
    current == Idle,
    queue != [],
    PrepareOne(capacity, queue.head(), queue.tail())
  }

  action PrepareCurrentPartial(capacity, progress) = all {
    not(closed) and active,
    capacity.in(0.to(MaxCapacity)),
    capacity < ObjectBytes - progress.offset,
    queue' = queue,
    current' = Writing({ ...progress, offset: progress.offset + capacity }),
    copied' = copied.set(progress.id, copied.get(progress.id) + capacity),
    retired' = retired,
    retireOrder' = retireOrder,
    closed' = false,
    active' = true,
    enqueued' = enqueued,
    enqueueOrder' = enqueueOrder,
    finAfter' = finAfter,
    markPending' = markPending,
    wakePending' = wakePending,
    closeOnEmpty' = closeOnEmpty
  }

  action PrepareCurrentComplete(capacity, progress) = all {
    not(closed) and active,
    capacity.in(0.to(MaxCapacity)),
    capacity >= ObjectBytes - progress.offset,
    queue' = queue,
    current' = Idle,
    copied' = copied.set(progress.id, copied.get(progress.id) + (ObjectBytes - progress.offset)),
    retired' = retired.union(Set(progress.id)),
    retireOrder' = retireOrder.append(progress.id),
    closed' = (closeOnEmpty and queue == []),
    active' = queue != [],
    enqueued' = enqueued,
    enqueueOrder' = enqueueOrder,
    finAfter' = finAfter,
    markPending' = markPending,
    wakePending' = wakePending,
    closeOnEmpty' = closeOnEmpty
  }

  val CurrentTransfer = match current {
    | Idle => Set()
    | Writing (progress) => Set(progress)
  }

  action PrepareCurrent(capacity) = {
    nondet progress = CurrentTransfer.oneOf()
    any {
      PrepareCurrentPartial(capacity, progress),
      PrepareCurrentComplete(capacity, progress)
    }
  }

  action Prepare(capacity) = any {
    PrepareQueued(capacity),
    PrepareCurrent(capacity)
  }

  // External reset, STOP_SENDING, and queued-object expiry all terminate the
  // send direction and discard remaining work in this abstraction.
  action Reset = all {
    not(closed),
    closed' = true,
    queue' = [],
    current' = Idle,
    markPending' = false,
    wakePending' = false,
    active' = false,
    enqueued' = enqueued,
    enqueueOrder' = enqueueOrder,
    finAfter' = finAfter,
    copied' = copied,
    retired' = retired,
    retireOrder' = retireOrder,
    closeOnEmpty' = closeOnEmpty
  }

  action PreparePositive = {
    nondet capacity = 1.to(MaxCapacity).oneOf()
    Prepare(capacity)
  }

  action step = any {
    {
      nondet id = Objects.oneOf()
      {
        nondet finish = Bool.oneOf()
        Enqueue(id, finish)
      }
    },
    ProcessMark,
    {
      nondet capacity = 0.to(MaxCapacity).oneOf()
      Prepare(capacity)
    },
    Reset
  }

  temporal FairSpecFairness = and {
    ProcessMark.weakFair(stateVars),
    PreparePositive.weakFair(stateVars)
  }

  val TypeOK = and {
    queue.indices().forall(i => queue[i].in(Objects)),
    enqueued.subseteq(Objects),
    enqueueOrder.indices().forall(i => enqueueOrder[i].in(Objects)),
    finAfter.subseteq(Objects),
    match current {
      | Idle => true
      | Writing (progress) => progress.id.in(Objects) and progress.offset.in(0.to(ObjectBytes))
    },
    and {
      copied.keys() == Objects,
      Objects.forall(i => copied.get(i).in(0.to(ObjectBytes)))
    },
    retired.subseteq(Objects),
    retireOrder.indices().forall(i => retireOrder[i].in(Objects)),
    markPending.in(Bool),
    wakePending.in(Bool),
    active.in(Bool),
    closeOnEmpty.in(Bool),
    closed.in(Bool)
  }

  val NoPrematureRetirement = retired.forall(id => copied.get(id) == ObjectBytes)

  val NoStrandedWork = not(closed) and (queue != [] or current != Idle) implies active or markPending

  val MarkHasWake = markPending implies wakePending

  val ClosedHasNoWork = closed implies (queue == [] and current == Idle) and not(active)

  val RetirementPreservesOrder = retireOrder == (if (retireOrder.length() == 0) [] else enqueueOrder.slice(0, retireOrder.length()))

  val NoForeignRetirement = retired.subseteq(enqueued)

  temporal EveryEnqueuedEventuallyResolves = Objects.forall(id => always(id.in(enqueued) implies eventually(id.in(retired) or closed)))
}
