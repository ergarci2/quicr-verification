module StreamQueueExpiry {
  type Cursor = Idle | Writing ({ id: int, offset: int })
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

  var born: int -> int
  var now: int
  var active: bool
  var current: Cursor
  var markPending: bool
  var enqueued: Set[int]
  var queue: List[int]

  var expired: Set[int]
  var retired: Set[int]
  var supplied: int -> int
  var reset: bool
  var discarded: Set[int]
  var lastStarted: LastStart

  var sawLiveDiscard: bool

  val stateVars = (now, queue, enqueued, born, markPending, active, current, supplied, retired, discarded, expired, reset, lastStarted, sawLiveDiscard)

  action init = all {
    now' = 0,
    queue' = [],
    enqueued' = Set(),
    born' = Objects.mapBy(id => 0),
    markPending' = false,
    active' = false,
    current' = Idle,
    supplied' = Objects.mapBy(id => 0),
    retired' = Set(),
    discarded' = Set(),
    expired' = Set(),
    reset' = false,
    lastStarted' = NoStart,
    sawLiveDiscard' = false
  }

  val QueuedSet = Objects.filter(id => 1.to(queue.length()).exists(index => queue[index - 1] == id))

  val CurrentSet = match current {
    | Idle => Set()
    | Writing (progress) => Set(progress.id)
  }

  val HeadExpired = queue != [] and now >= born.get(queue.head()) + Ttl(queue.head())

  val LiveQueued = QueuedSet.filter(id => now < born.get(id) + Ttl(id))

  action Enqueue(id) = all {
    id.in(Objects.exclude(enqueued)),
    not(reset),
    queue' = queue.append(id),
    enqueued' = enqueued.union(Set(id)),
    born' = born.set(id, now),
    markPending' = (markPending or queue == [] and current == Idle),
    now' = now,
    active' = active,
    current' = current,
    supplied' = supplied,
    retired' = retired,
    discarded' = discarded,
    expired' = expired,
    reset' = reset,
    lastStarted' = lastStarted,
    sawLiveDiscard' = sawLiveDiscard
  }

  action ProcessMark = all {
    markPending and not(reset),
    markPending' = false,
    active' = true,
    now' = now,
    queue' = queue,
    enqueued' = enqueued,
    born' = born,
    current' = current,
    supplied' = supplied,
    retired' = retired,
    discarded' = discarded,
    expired' = expired,
    reset' = reset,
    lastStarted' = lastStarted,
    sawLiveDiscard' = sawLiveDiscard
  }

  action Tick = all {
    now < MaxTime,
    now' = now + 1,
    queue' = queue,
    enqueued' = enqueued,
    born' = born,
    markPending' = markPending,
    active' = active,
    current' = current,
    supplied' = supplied,
    retired' = retired,
    discarded' = discarded,
    expired' = expired,
    reset' = reset,
    lastStarted' = lastStarted,
    sawLiveDiscard' = sawLiveDiscard
  }

  // timeq::pop_front reports an expired queued head. SendStreamBytes resets
  // the stream and clears every later queued object rather than skipping a
  // missing object on an ordered stream.
  action ExpireQueued = all {
    ((active and not(reset)) and current == Idle) and queue != [],
    CheckQueuedExpiry and HeadExpired,
    queue' = [],
    current' = Idle,
    active' = false,
    markPending' = false,
    expired' = expired.union(QueuedSet.filter(id => now >= born.get(id) + Ttl(id))),
    discarded' = discarded.union(enqueued.exclude(retired)),
    reset' = true,
    sawLiveDiscard' = (sawLiveDiscard or LiveQueued != Set()),
    now' = now,
    enqueued' = enqueued,
    born' = born,
    supplied' = supplied,
    retired' = retired,
    lastStarted' = lastStarted
  }

  // Only positive callback capacity is modeled here. The zero-capacity
  // source defect is covered by the separate StreamSend model.
  action StartQueued(capacity) = all {
    ((active and not(reset)) and current == Idle) and queue != [],
    capacity.in(1.to(ObjectBytes)),
    not(CheckQueuedExpiry) or not(HeadExpired),
    {
      val id = queue.head()
      val remainingQueue = queue.tail()
      val complete = capacity == ObjectBytes
      all {
        queue' = remainingQueue,
        current' = if (complete) Idle else Writing({ id: id, offset: capacity }),
        supplied' = supplied.set(id, supplied.get(id) + capacity),
        retired' = (if (complete) retired.union(Set(id)) else retired),
        active' = (remainingQueue != [] or not(complete)),
        lastStarted' = Started({ id: id, at: now })
      }
    },
    now' = now,
    enqueued' = enqueued,
    born' = born,
    markPending' = markPending,
    discarded' = discarded,
    expired' = expired,
    reset' = reset,
    sawLiveDiscard' = sawLiveDiscard
  }

  val CurrentTransfer = match current {
    | Idle => Set()
    | Writing (progress) => Set(progress)
  }

  action ContinueCurrent(capacity, progress) = all {
    active and not(reset),
    capacity.in(1.to(ObjectBytes)),
    {
      val remaining = ObjectBytes - progress.offset
      val copied = (if (remaining < capacity) remaining else capacity)
      val complete = copied == remaining
      all {
        current' = if (complete) Idle else Writing({ ...progress, offset: progress.offset + copied }),
        supplied' = supplied.set(progress.id, supplied.get(progress.id) + copied),
        retired' = if (complete) retired.union(Set(progress.id)) else retired,
        active' = (queue != [] or not(complete))
      }
    },
    now' = now,
    queue' = queue,
    enqueued' = enqueued,
    born' = born,
    markPending' = markPending,
    discarded' = discarded,
    expired' = expired,
    reset' = reset,
    lastStarted' = lastStarted,
    sawLiveDiscard' = sawLiveDiscard
  }

  action Progress = any {
    ExpireQueued,
    {
      nondet capacity = 1.to(ObjectBytes).oneOf()
      any {
        StartQueued(capacity),
        {
          nondet progress = CurrentTransfer.oneOf()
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
    ProcessMark.weakFair(stateVars),
    Progress.weakFair(stateVars)
  }

  val TypeOK = and {
    now.in(0.to(MaxTime)),
    queue.indices().forall(i => queue[i].in(Objects)),
    enqueued.subseteq(Objects),
    and {
      born.keys() == Objects,
      Objects.forall(i => born.get(i).in(0.to(MaxTime)))
    },
    markPending.in(Bool) and active.in(Bool),
    match current {
      | Idle => true
      | Writing (progress) => progress.id.in(Objects) and progress.offset.in(0.to(ObjectBytes))
    },
    and {
      supplied.keys() == Objects,
      Objects.forall(i => supplied.get(i).in(0.to(ObjectBytes)))
    },
    retired.subseteq(Objects),
    discarded.subseteq(Objects),
    expired.subseteq(Objects),
    reset.in(Bool),
    match lastStarted {
      | NoStart => true
      | Started (details) => details.id.in(Objects) and details.at.in(0.to(MaxTime))
    },
    sawLiveDiscard.in(Bool)
  }

  val NoSilentLoss = enqueued == QueuedSet.union(CurrentSet).union(retired).union(discarded)

  val NoDoubleResolution = retired.intersect(discarded) == Set()

  val CompleteBeforeRetire = retired.forall(id => supplied.get(id) == ObjectBytes)

  val NoExpiredStart = match lastStarted {
    | NoStart => true
    | Started (details) => details.at < born.get(details.id) + Ttl(details.id)
  }

  val ResetHasExpiredHead = reset implies expired != Set()

  val ResetDiscardsPending = reset implies (queue == [] and current == Idle) and discarded == enqueued.exclude(retired)

  val MarkCoversWork = not(reset) and (queue != [] or current != Idle) implies active or markPending

  // An intentionally false expectation: resetting an ordered stream after an
  // expired head also discards later live objects.
  val NoLiveTailDiscard = not(sawLiveDiscard)

  temporal EventuallyResolved = Objects.forall(id => always(id.in(enqueued) implies eventually(id.in(retired.union(discarded)))))
}
