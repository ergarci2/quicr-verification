module DatagramDelivery {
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

  var insertedAt: int -> int
  var now: int
  var expired: Set[int]
  var queued: int -> List[int]
  var sent: Set[int]
  var enqueued: Set[int]

  var firstTiedEnqueue: int
  var lastCallback: CallbackResult
  var markPending: bool
  var ready: bool

  val stateVars = (now, queued, enqueued, sent, expired, insertedAt, firstTiedEnqueue, markPending, ready, lastCallback)

  val QueuedIds = Priorities.fold(Set(), (ids, priority) => {
    val bucket = queued.get(priority)
    ids.union(bucket.indices().map(i => bucket[i]))
  })

  action init = all {
    now' = 0,
    queued' = Priorities.mapBy(priority => []),
    enqueued' = Set(),
    sent' = Set(),
    expired' = Set(),
    insertedAt' = Objects.mapBy(id => 0),
    firstTiedEnqueue' = NoObject,
    markPending' = false,
    ready' = false,
    lastCallback' = NoSend
  }

  action Enqueue(id) = all {
    id.in(Objects.exclude(enqueued)),
    queued' = queued.set(Priority(id), queued.get(Priority(id)).append(id)),
    enqueued' = enqueued.union(Set(id)),
    insertedAt' = insertedAt.set(id, now),
    // Record the first tied enqueue independently of the queue's ordering.
    firstTiedEnqueue' = if (TiePriorities and id.in(TiedObjects) and firstTiedEnqueue == NoObject)
      id
    else firstTiedEnqueue,
    markPending' = (markPending or QueuedIds == Set()),
    now' = now,
    sent' = sent,
    expired' = expired,
    ready' = ready,
    lastCallback' = lastCallback
  }

  action ProcessMark = all {
    markPending,
    markPending' = false,
    ready' = true,
    now' = now,
    queued' = queued,
    enqueued' = enqueued,
    sent' = sent,
    expired' = expired,
    insertedAt' = insertedAt,
    firstTiedEnqueue' = firstTiedEnqueue,
    lastCallback' = lastCallback
  }

  action Tick = all {
    now < MaxTime,
    now' = now + 1,
    queued' = queued,
    enqueued' = enqueued,
    sent' = sent,
    expired' = expired,
    insertedAt' = insertedAt,
    firstTiedEnqueue' = firstTiedEnqueue,
    markPending' = markPending,
    ready' = ready,
    lastCallback' = lastCallback
  }

  // EnqueueDatagram uses one group for all datagrams. Each priority bucket
  // retains insertion order. A callback removes expired objects, selects the
  // first live bucket, and retries its head if the packet is too small.
  action Callback(capacity) = all {
    ready,
    capacity.in(0.to(MaxPacket)),
    {
      val dead = if (UseExpiryGuard)
        QueuedIds.filter(id => now >= insertedAt.get(id) + Ttl(id))
      else Set()
      val eligible = QueuedIds.exclude(dead)
      val live = Priorities.mapBy(priority => queued.get(priority).select(id => not(id.in(dead))))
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
      all {
        queued' = if (transmit or lose)
          live.set(Priority(selected), bestBucket.select(id => id != selected))
        else live,
        expired' = expired.union(dead),
        sent' = (if (transmit) sent.union(Set(selected)) else sent),
        ready' = eligible != Set(),
        lastCallback' = if (transmit)
          Sent({ id: selected, at: now, capacity: capacity, eligible: eligible })
        else NoSend
      }
    },
    now' = now,
    enqueued' = enqueued,
    insertedAt' = insertedAt,
    firstTiedEnqueue' = firstTiedEnqueue,
    markPending' = markPending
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
    ProcessMark.weakFair(stateVars),
    SendAtMax.weakFair(stateVars)
  }

  val TypeOK = and {
    now.in(0.to(MaxTime)),
    queued.keys() == Priorities,
    Priorities.forall(priority => {
      val bucket = queued.get(priority)
      val ids = bucket.indices().map(i => bucket[i])
      and {
        ids.subseteq(Objects),
        ids.size() == bucket.length(),
        ids.forall(id => Priority(id) == priority)
      }
    }),
    enqueued.subseteq(Objects),
    sent.subseteq(Objects),
    expired.subseteq(Objects),
    firstTiedEnqueue.in(TiedObjects.union(Set(NoObject))),
    and {
      insertedAt.keys() == Objects,
      Objects.forall(i => insertedAt.get(i).in(0.to(MaxTime)))
    },
    markPending.in(Bool),
    ready.in(Bool),
    match lastCallback {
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

  val NoSilentLoss = enqueued == QueuedIds.union(sent).union(expired)

  val NoDoubleResolution = sent.intersect(expired) == Set()

  val NoExpiredSend = match lastCallback {
    | NoSend => true
    | Sent (details) => details.at < insertedAt.get(details.id) + Ttl(details.id)
  }

  val FitsPacket = match lastCallback {
    | NoSend => true
    | Sent (details) => Bytes(details.id) <= details.capacity
  }

  val PriorityOrder = match lastCallback {
    | NoSend => true
    | Sent (details) => details.eligible.forall(id => Priority(details.id) <= Priority(id))
  }

  val FifoWithinPriority = if (TiePriorities) and {
    {
      val bucket = queued.get(TiePriority)
      if (bucket.length() < 2) true else bucket.head() == firstTiedEnqueue
    },
    match lastCallback {
      | NoSend => true
      | Sent (details) =>
      (details.id.in(TiedObjects) and firstTiedEnqueue.in(details.eligible)) implies details.id == firstTiedEnqueue
    }
  } else true

  val MarkCoversQueued = QueuedIds != Set() implies ready or markPending

  temporal EventuallyResolved = Objects.forall(id => always(id.in(enqueued) implies eventually(id.in(sent.union(expired)))))
}
