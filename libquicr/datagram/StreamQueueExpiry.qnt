module StreamQueueExpiry {
  import StreamTransfer.* from "../../common/StreamTransfer"
  import Lists as lists from "../../common/Lists"

  type LastStart = NoStart | Started ({ id: int, at: int })

  const MaxTime: int
  const CheckQueuedExpiry: bool

  pure val Assumptions = and {
    MaxTime >= 0,
    MaxTime >= 3,
    CheckQueuedExpiry.in(Bool)
  }
  assume ValidAssumptions = Assumptions

  pure val Objects = Set(1, 2)

  pure val ObjectBytes = 2

  pure def Ttl(id) = (if (id == 1) 1 else 3)

  var state: {
    now: int, queue: List[int], enqueued: Set[int], born: int -> int,
    markPending: bool, active: bool, current: Cursor, supplied: int -> int,
    retired: Set[int], discarded: Set[int], expired: Set[int], reset: bool,
    lastStarted: LastStart, sawLiveDiscard: bool
  }

  action init = state' = {
    now: 0,
    queue: [],
    enqueued: Set(),
    born: Objects.mapBy(id => 0),
    markPending: false,
    active: false,
    current: Idle,
    supplied: Objects.mapBy(id => 0),
    retired: Set(),
    discarded: Set(),
    expired: Set(),
    reset: false,
    lastStarted: NoStart,
    sawLiveDiscard: false
  }

  val QueuedSet = lists::elements(state.queue).intersect(Objects)

  val CurrentSet = match state.current {
    | Idle => Set()
    | Writing (progress) => Set(progress.id)
  }

  def IsExpired(id) = state.now >= state.born.get(id) + Ttl(id)

  val HeadExpired = state.queue != [] and IsExpired(state.queue.head())

  val LiveQueued = QueuedSet.filter(id => not(IsExpired(id)))

  action Enqueue(id) = all {
    id.in(Objects.exclude(state.enqueued)),
    not(state.reset),
    state' = {
      ...state,
      queue: state.queue.append(id),
      enqueued: state.enqueued.union(Set(id)),
      born: state.born.set(id, state.now),
      markPending: (state.markPending or not(hasSendWork(state.queue, state.current)))
    }
  }

  action ProcessMark = all {
    state.markPending and not(state.reset),
    state' = { ...state, markPending: false, active: true }
  }

  action Tick = all {
    state.now < MaxTime,
    state' = { ...state, now: state.now + 1 }
  }

  // timeq::pop_front reports an expired queued head. SendStreamBytes resets
  // the stream and clears every later queued object rather than skipping a
  // missing object on an ordered stream.
  action ExpireQueued = all {
    ((state.active and not(state.reset)) and state.current == Idle) and state.queue != [],
    CheckQueuedExpiry and HeadExpired,
    state' = {
      ...state,
      queue: [],
      current: Idle,
      active: false,
      markPending: false,
      expired: state.expired.union(QueuedSet.filter(IsExpired)),
      discarded: state.discarded.union(state.enqueued.exclude(state.retired)),
      reset: true,
      sawLiveDiscard: (state.sawLiveDiscard or LiveQueued != Set())
    }
  }

  // Only positive callback capacity is modeled here. The zero-capacity
  // source defect is covered by the separate StreamSend model.
  action StartQueued(capacity) = all {
    ((state.active and not(state.reset)) and state.current == Idle) and state.queue != [],
    capacity.in(1.to(ObjectBytes)),
    not(CheckQueuedExpiry) or not(HeadExpired),
    {
      val id = state.queue.head()
      val remainingQueue = state.queue.tail()
      val written = copyRemaining({ id: id, offset: 0 }, ObjectBytes, capacity)
      val complete = written.cursor == Idle
      state' = {
        ...state,
        queue: remainingQueue,
        current: written.cursor,
        supplied: state.supplied.set(id, state.supplied.get(id) + written.bytes),
        retired: (if (complete) state.retired.union(Set(id)) else state.retired),
        active: hasSendWork(remainingQueue, written.cursor),
        lastStarted: Started({ id: id, at: state.now })
      }
    }
  }

  action ContinueCurrent(capacity, progress) = all {
    state.active and not(state.reset),
    capacity.in(1.to(ObjectBytes)),
    {
      val written = copyRemaining(progress, ObjectBytes, capacity)
      state' = {
        ...state,
        current: written.cursor,
        supplied: state.supplied.set(progress.id, state.supplied.get(progress.id) + written.bytes),
        retired: if (written.cursor == Idle) state.retired.union(Set(progress.id)) else state.retired,
        active: hasSendWork(state.queue, written.cursor)
      }
    }
  }

  action Progress = any {
    ExpireQueued,
    {
      nondet capacity = 1.to(ObjectBytes).oneOf()
      any {
        StartQueued(capacity),
        {
          nondet progress = inFlight(state.current).oneOf()
          ContinueCurrent(capacity, progress)
        }
      }
    }
  }

  action step = any {
    {
      nondet id = Objects.oneOf()
      Enqueue(id)
    },
    ProcessMark,
    Tick,
    Progress
  }

  temporal FairSpecFairness = and {
    ProcessMark.weakFair(state),
    Progress.weakFair(state)
  }

  val TypeOK = and {
    state.now.in(0.to(MaxTime)),
    state.queue.indices().forall(i => state.queue[i].in(Objects)),
    state.enqueued.subseteq(Objects),
    and {
      state.born.keys() == Objects,
      Objects.forall(i => state.born.get(i).in(0.to(MaxTime)))
    },
    state.markPending.in(Bool) and state.active.in(Bool),
    match state.current {
      | Idle => true
      | Writing (progress) => progress.id.in(Objects) and progress.offset.in(0.to(ObjectBytes))
    },
    and {
      state.supplied.keys() == Objects,
      Objects.forall(i => state.supplied.get(i).in(0.to(ObjectBytes)))
    },
    state.retired.subseteq(Objects),
    state.discarded.subseteq(Objects),
    state.expired.subseteq(Objects),
    state.reset.in(Bool),
    match state.lastStarted {
      | NoStart => true
      | Started (details) => details.id.in(Objects) and details.at.in(0.to(MaxTime))
    },
    state.sawLiveDiscard.in(Bool)
  }

  val NoSilentLoss = state.enqueued == QueuedSet.union(CurrentSet).union(state.retired).union(state.discarded)

  val NoDoubleResolution = state.retired.intersect(state.discarded) == Set()

  val CompleteBeforeRetire = state.retired.forall(id => state.supplied.get(id) == ObjectBytes)

  val NoExpiredStart = match state.lastStarted {
    | NoStart => true
    | Started (details) => details.at < state.born.get(details.id) + Ttl(details.id)
  }

  val ResetHasExpiredHead = state.reset implies state.expired != Set()

  val ResetDiscardsPending = state.reset implies (state.queue == [] and state.current == Idle) and state.discarded == state.enqueued.exclude(state.retired)

  val MarkCoversWork = not(state.reset) and (state.queue != [] or state.current != Idle) implies state.active or state.markPending

  // An intentionally false expectation: resetting an ordered stream after an
  // expired head also discards later live objects.
  val NoLiveTailDiscard = not(state.sawLiveDiscard)

  temporal EventuallyResolved = Objects.forall(id => always(id.in(state.enqueued) implies eventually(id.in(state.retired.union(state.discarded)))))
}
