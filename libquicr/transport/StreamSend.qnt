module StreamSend {
  import StreamTransfer.* from "../../common/StreamTransfer"
  import Lists as lists from "../../common/Lists"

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

  var state: {
    queue: List[int], enqueued: Set[int], enqueueOrder: List[int], finAfter: Set[int],
    current: Cursor, copied: int -> int, retired: Set[int], retireOrder: List[int],
    markPending: bool, wakePending: bool, active: bool, closeOnEmpty: bool, closed: bool
  }

  action init = state' = {
    queue: [],
    enqueued: Set(),
    enqueueOrder: [],
    finAfter: Set(),
    current: Idle,
    copied: Objects.mapBy(id => 0),
    retired: Set(),
    retireOrder: [],
    markPending: false,
    wakePending: false,
    active: false,
    closeOnEmpty: false,
    closed: false
  }

  // Enqueue tests whether both the queue and current TX object are empty while
  // holding tx_mutex. The application thread then queues a mark for the network
  // thread. A new mark wakes that thread when its mark queue was empty.
  action Enqueue(id, finish) = {
    val needsMark = not(hasSendWork(state.queue, state.current))
    all {
      id.in(Objects.exclude(state.enqueued)),
      finish.in(Bool),
      not(state.closed),
      state' = {
        ...state,
        markPending: (state.markPending or needsMark),
        wakePending: (state.wakePending or needsMark and not(state.markPending)),
        queue: state.queue.append(id),
        enqueued: state.enqueued.union(Set(id)),
        enqueueOrder: state.enqueueOrder.append(id),
        finAfter: (if (finish) state.finAfter.union(Set(id)) else state.finAfter)
      }
    }
  }

  action ProcessMark = all {
    state.markPending,
    state' = {
      ...state,
      markPending: false,
      wakePending: false,
      active: not(state.closed)
    }
  }

  // A valid picoquic callback supplies a buffer for any length <= capacity.
  // The pinned source retires an object whenever nextOffset is zero. The
  // guard control additionally requires a nonempty write.
  action PrepareOne(capacity, id, afterQueue) = all {
    not(state.closed) and state.active,
    capacity.in(0.to(MaxCapacity)),
    {
      val written = copyRemaining({ id: id, offset: 0 }, ObjectBytes, capacity)
      val shouldRetire = written.cursor == Idle or (capacity == 0 and not(UseNonemptyRetireGuard))
      val afterCurrent = if (shouldRetire) Idle else written.cursor
      val wantsFin = state.closeOnEmpty or id.in(state.finAfter)
      val workRemains = hasSendWork(afterQueue, afterCurrent)
      state' = {
        ...state,
        queue: afterQueue,
        current: afterCurrent,
        copied: state.copied.set(id, state.copied.get(id) + written.bytes),
        retired: (if (shouldRetire) state.retired.union(Set(id)) else state.retired),
        retireOrder: (if (shouldRetire) state.retireOrder.append(id) else state.retireOrder),
        closeOnEmpty: wantsFin,
        closed: (wantsFin and not(workRemains)),
        active: workRemains
      }
    }
  }

  action PrepareQueued(capacity) = all {
    state.current == Idle,
    state.queue != [],
    PrepareOne(capacity, state.queue.head(), state.queue.tail())
  }

  action PrepareCurrent(capacity) = {
    nondet progress = inFlight(state.current).oneOf()
    val written = copyRemaining(progress, ObjectBytes, capacity)
    val complete = written.cursor == Idle
    all {
      not(state.closed) and state.active,
      capacity.in(0.to(MaxCapacity)),
      state' = {
        ...state,
        current: written.cursor,
        copied: state.copied.set(progress.id, state.copied.get(progress.id) + written.bytes),
        retired: (if (complete) state.retired.union(Set(progress.id)) else state.retired),
        retireOrder: (if (complete) state.retireOrder.append(progress.id) else state.retireOrder),
        closed: (complete and state.closeOnEmpty and state.queue == []),
        active: hasSendWork(state.queue, written.cursor)
      }
    }
  }

  action Prepare(capacity) = any {
    PrepareQueued(capacity),
    PrepareCurrent(capacity)
  }

  // External reset, STOP_SENDING, and queued-object expiry all terminate the
  // send direction and discard remaining work in this abstraction.
  action Reset = all {
    not(state.closed),
    state' = {
      ...state,
      closed: true,
      queue: [],
      current: Idle,
      markPending: false,
      wakePending: false,
      active: false
    }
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
    ProcessMark.weakFair(state),
    PreparePositive.weakFair(state)
  }

  val TypeOK = and {
    state.queue.indices().forall(i => state.queue[i].in(Objects)),
    state.enqueued.subseteq(Objects),
    state.enqueueOrder.indices().forall(i => state.enqueueOrder[i].in(Objects)),
    state.finAfter.subseteq(Objects),
    match state.current {
      | Idle => true
      | Writing (progress) => progress.id.in(Objects) and progress.offset.in(0.to(ObjectBytes))
    },
    and {
      state.copied.keys() == Objects,
      Objects.forall(i => state.copied.get(i).in(0.to(ObjectBytes)))
    },
    state.retired.subseteq(Objects),
    state.retireOrder.indices().forall(i => state.retireOrder[i].in(Objects)),
    state.markPending.in(Bool),
    state.wakePending.in(Bool),
    state.active.in(Bool),
    state.closeOnEmpty.in(Bool),
    state.closed.in(Bool)
  }

  val NoPrematureRetirement = state.retired.forall(id => state.copied.get(id) == ObjectBytes)

  val NoStrandedWork = not(state.closed) and (state.queue != [] or state.current != Idle) implies state.active or state.markPending

  val MarkHasWake = state.markPending implies state.wakePending

  val ClosedHasNoWork = state.closed implies (state.queue == [] and state.current == Idle) and not(state.active)

  val RetirementPreservesOrder = lists::hasPrefix(state.enqueueOrder, state.retireOrder)

  val NoForeignRetirement = state.retired.subseteq(state.enqueued)

  temporal EveryEnqueuedEventuallyResolves = Objects.forall(id => always(id.in(state.enqueued) implies eventually(id.in(state.retired) or state.closed)))
}
