module TimeQueueOrder {
  type ReadResult = NoRead | Empty | Returned (int)

  const SecondTtl: int
  const SecondDelay: int
  const MaxTime: int
  const FirstDelay: int
  const FirstTtl: int

  pure val Assumptions = and {
    MaxTime >= 0,
    FirstTtl > 0,
    SecondTtl > 0,
    FirstDelay >= 0,
    SecondDelay >= 0
  }
  assume ValidAssumptions = Assumptions

  pure val Items = Set(1, 2)

  var now: int
  var lastRead: ReadResult
  var expiry: int -> int
  var pushed: Set[int]
  var ready: int -> int
  var cursor: int
  var queue: List[int]
  var popped: List[int]

  action init = all {
    now' = 0,
    queue' = [],
    cursor' = 1,
    expiry' = Items.mapBy(queuedItem => 0),
    ready' = Items.mapBy(queuedItem => 0),
    pushed' = Set(),
    popped' = [],
    lastRead' = NoRead
  }

  val ValidIndices = (if (cursor > queue.length())
    Set()
  else
    cursor.to(queue.length()).filter(i => now < expiry.get(queue[i - 1])))

  val HeadIndex = (if (ValidIndices == Set())
    queue.length() + 1
  else
    ValidIndices.filter(i => ValidIndices.forall(j => i <= j)).chooseSome())

  val Eligible = (if (HeadIndex > queue.length())
    Empty
  else
    (if (now >= ready.get(queue[HeadIndex - 1])) Returned(queue[HeadIndex - 1]) else Empty))

  action Tick = all {
    now < MaxTime,
    now' = now + 1,
    lastRead' = NoRead,
    queue' = queue,
    cursor' = cursor,
    expiry' = expiry,
    ready' = ready,
    pushed' = pushed,
    popped' = popped
  }

  action PushFirst = all {
    not(1.in(pushed)),
    queue' = queue.append(1),
    expiry' = expiry.set(1, now + FirstTtl),
    ready' = ready.set(1, now + FirstDelay),
    pushed' = pushed.union(Set(1)),
    lastRead' = NoRead,
    now' = now,
    cursor' = cursor,
    popped' = popped
  }

  action PushSecond = all {
    1.in(pushed),
    not(2.in(pushed)),
    queue' = queue.append(2),
    expiry' = expiry.set(2, now + SecondTtl),
    ready' = ready.set(2, now + SecondDelay),
    pushed' = pushed.union(Set(2)),
    lastRead' = NoRead,
    now' = now,
    cursor' = cursor,
    popped' = popped
  }

  // front skips expired entries, then stops at the first live entry even if
  // that entry's delay has not elapsed. A later entry cannot pass it.
  action Front = all {
    cursor' = HeadIndex,
    lastRead' = Eligible,
    now' = now,
    queue' = queue,
    expiry' = expiry,
    ready' = ready,
    pushed' = pushed,
    popped' = popped
  }

  action PopFront = all {
    cursor' = (if (Eligible == Empty) HeadIndex else HeadIndex + 1),
    popped' = match Eligible {
      | Returned (id) => popped.append(id)
      | _ => popped
    },
    lastRead' = Eligible,
    now' = now,
    queue' = queue,
    expiry' = expiry,
    ready' = ready,
    pushed' = pushed
  }

  action step = any {
    Tick,
    PushFirst,
    PushSecond,
    Front,
    PopFront
  }

  val TypeOK = and {
    now.in(0.to(MaxTime)),
    queue.indices().forall(i => queue[i].in(Items)),
    cursor.in(1.to(queue.length() + 1)),
    and {
      expiry.keys() == Items,
      Items.forall(i => expiry.get(i).in(0.to(MaxTime + FirstTtl + SecondTtl)))
    },
    and {
      ready.keys() == Items,
      Items.forall(i => ready.get(i).in(0.to(MaxTime + FirstDelay + SecondDelay)))
    },
    pushed.subseteq(Items),
    popped.indices().forall(i => popped[i].in(Items)),
    match lastRead {
      | Returned (id) => id.in(Items)
      | _ => true
    }
  }

  val ReturnWithinWindow = match lastRead {
    | Returned (id) => ready.get(id) <= now and now < expiry.get(id)
    | _ => true
  }

  val NoOvertake = lastRead == Returned(2) implies (if (popped.length() > 0) popped[0] == 1 else false) or now >= expiry.get(1)

  val NoDuplicatePop = popped.length() <= 2 and (if (popped.length() == 2) popped[0] != popped[1] else true)
}
