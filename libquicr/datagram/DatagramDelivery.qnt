module DatagramDelivery {
  import Lists as lists from "../../common/Lists"

  type SendDetails = { id: int, at: int, capacity: int, eligible: Set[int] }
  type CallbackResult = NoSend | Sent (SendDetails)

  const UseExpiryGuard: bool
  const DropOversize: bool
  const TiePriorities: bool
  const ReverseFifo: bool
  const MaxTime: int
  const MaxPacket: int

  pure val Assumptions = and {
    MaxTime > 0,
    MaxPacket >= 0,
    MaxPacket >= 2,
    UseExpiryGuard.in(Bool),
    DropOversize.in(Bool),
    TiePriorities.in(Bool),
    ReverseFifo.in(Bool),
    TiePriorities implies TiedObjects.size() == 2
  }
  assume ValidAssumptions = Assumptions

  pure val Objects = Set(1, 2, 3)

  pure val NoObject = 0

  // Lower numeric priority is selected first. Object 2 is the largest packet;
  // object 3 has a short TTL so the same model exercises expiry.
  pure def Priority(id) = if (id == 1) 2 else if (id == 2 or TiePriorities) 0 else 1

  pure val TiePriority = Priority(2)

  // For a two-object tie, remembering the first enqueue determines their order.
  pure val TiedObjects = Objects.filter(id => Priority(id) == TiePriority)

  pure val Priorities = Objects.map(id => Priority(id))

  pure def Bytes(id) = (if (id == 2) 2 else 1)

  pure def Ttl(id) = (if (id == 1) 4 else if (id == 2) 3 else 1)

  var state: {
    now: int, queued: int -> List[int], enqueued: Set[int], sent: Set[int], expired: Set[int],
    insertedAt: int -> int, firstTiedEnqueue: int, markPending: bool, ready: bool, lastCallback: CallbackResult
  }

  val QueuedIds = Priorities.fold(Set(), (ids, priority) => {
    val bucket = state.queued.get(priority)
    ids.union(lists::elements(bucket))
  })

  action init = state' = {
    now: 0,
    queued: Priorities.mapBy(priority => []),
    enqueued: Set(),
    sent: Set(),
    expired: Set(),
    insertedAt: Objects.mapBy(id => 0),
    firstTiedEnqueue: NoObject,
    markPending: false,
    ready: false,
    lastCallback: NoSend
  }

  action Enqueue(id) = all {
    id.in(Objects.exclude(state.enqueued)),
    state' = {
      ...state,
      queued: state.queued.set(Priority(id), state.queued.get(Priority(id)).append(id)),
      enqueued: state.enqueued.union(Set(id)),
      insertedAt: state.insertedAt.set(id, state.now),
      // Record the first tied enqueue independently of the queue's ordering.
      firstTiedEnqueue: if (TiePriorities and id.in(TiedObjects) and state.firstTiedEnqueue == NoObject)
        id
      else state.firstTiedEnqueue,
      markPending: (state.markPending or QueuedIds == Set())
    }
  }

  action ProcessMark = all {
    state.markPending,
    state' = { ...state, markPending: false, ready: true }
  }

  action Tick = all {
    state.now < MaxTime,
    state' = { ...state, now: state.now + 1 }
  }

  // EnqueueDatagram uses one group for all datagrams. Each priority bucket
  // retains insertion order. A callback removes expired objects, selects the
  // first live bucket, and retries its head if the packet is too small.
  action Callback(capacity) = all {
    state.ready,
    capacity.in(0.to(MaxPacket)),
    {
      val dead = if (UseExpiryGuard)
        QueuedIds.filter(id => state.now >= state.insertedAt.get(id) + Ttl(id))
      else Set()
      val eligible = QueuedIds.exclude(dead)
      val live = Priorities.mapBy(priority => state.queued.get(priority).select(id => not(id.in(dead))))
      val bestBucket = if (eligible == Set()) [] else {
        val priorities = eligible.map(id => Priority(id))
        val bestPriority = priorities.filter(p => priorities.forall(other => p <= other)).chooseSome()
        live.get(bestPriority)
      }
      val selected = if (bestBucket == []) NoObject
      else if (ReverseFifo) bestBucket[bestBucket.length() - 1]
      else bestBucket.head()
      val tooLarge = selected != NoObject and Bytes(selected) > capacity
      val lose = tooLarge and DropOversize
      val transmit = selected != NoObject and not(tooLarge)
      state' = {
        ...state,
        queued: if (transmit or lose)
          live.set(Priority(selected), bestBucket.select(id => id != selected))
        else live,
        expired: state.expired.union(dead),
        sent: (if (transmit) state.sent.union(Set(selected)) else state.sent),
        ready: eligible != Set(),
        lastCallback: if (transmit)
          Sent({ id: selected, at: state.now, capacity: capacity, eligible: eligible })
        else NoSend
      }
    }
  }

  action SendAtMax = Callback(MaxPacket)

  action step = any {
    {
      nondet id = Objects.oneOf()
      Enqueue(id)
    },
    ProcessMark,
    Tick,
    {
      nondet capacity = 0.to(MaxPacket).oneOf()
      Callback(capacity)
    }
  }

  temporal FairSpecFairness = and {
    ProcessMark.weakFair(state),
    SendAtMax.weakFair(state)
  }

  val TypeOK = and {
    state.now.in(0.to(MaxTime)),
    state.queued.keys() == Priorities,
    Priorities.forall(priority => {
      val bucket = state.queued.get(priority)
      val ids = lists::elements(bucket)
      and {
        ids.subseteq(Objects),
        ids.size() == bucket.length(),
        ids.forall(id => Priority(id) == priority)
      }
    }),
    state.enqueued.subseteq(Objects),
    state.sent.subseteq(Objects),
    state.expired.subseteq(Objects),
    state.firstTiedEnqueue.in(TiedObjects.union(Set(NoObject))),
    and {
      state.insertedAt.keys() == Objects,
      Objects.forall(i => state.insertedAt.get(i).in(0.to(MaxTime)))
    },
    state.markPending.in(Bool),
    state.ready.in(Bool),
    match state.lastCallback {
      | NoSend => true
      | Sent (details) => and {
        details.id.in(Objects),
        details.at.in(0.to(MaxTime)),
        details.capacity.in(0.to(MaxPacket)),
        details.eligible.subseteq(Objects),
        details.id.in(details.eligible)
      }
    }
  }

  val NoSilentLoss = state.enqueued == QueuedIds.union(state.sent).union(state.expired)

  val NoDoubleResolution = state.sent.intersect(state.expired) == Set()

  val NoExpiredSend = match state.lastCallback {
    | NoSend => true
    | Sent (details) => details.at < state.insertedAt.get(details.id) + Ttl(details.id)
  }

  val FitsPacket = match state.lastCallback {
    | NoSend => true
    | Sent (details) => Bytes(details.id) <= details.capacity
  }

  val PriorityOrder = match state.lastCallback {
    | NoSend => true
    | Sent (details) => details.eligible.forall(id => Priority(details.id) <= Priority(id))
  }

  val FifoWithinPriority = if (TiePriorities) and {
    {
      val bucket = state.queued.get(TiePriority)
      if (bucket.length() < 2) true else bucket.head() == state.firstTiedEnqueue
    },
    match state.lastCallback {
      | NoSend => true
      | Sent (details) =>
      (details.id.in(TiedObjects) and state.firstTiedEnqueue.in(details.eligible)) implies details.id == state.firstTiedEnqueue
    }
  } else true

  val MarkCoversQueued = QueuedIds != Set() implies state.ready or state.markPending

  temporal EventuallyResolved = Objects.forall(id => always(id.in(state.enqueued) implies eventually(id.in(state.sent.union(state.expired)))))
}
