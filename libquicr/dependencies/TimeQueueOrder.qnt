module TimeQueueOrder {
  import SetFunctions as sets from "../../common/SetFunctions"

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

  var state: {
    now: int,
    lastRead: ReadResult,
    expiry: int -> int,
    pushed: Set[int],
    ready: int -> int,
    cursor: int,
    queue: List[int],
    popped: List[int]
  }

  action init = state' = {
    now: 0,
    queue: [],
    cursor: 1,
    expiry: Items.mapBy(queuedItem => 0),
    ready: Items.mapBy(queuedItem => 0),
    pushed: Set(),
    popped: [],
    lastRead: NoRead
  }

  val ValidIndices = (if (state.cursor > state.queue.length())
    Set()
  else
    state.cursor.to(state.queue.length()).filter(i => state.now < state.expiry.get(state.queue[i - 1])))

  val HeadIndex = (if (ValidIndices == Set())
    state.queue.length() + 1
  else
    ValidIndices.filter(i => ValidIndices.forall(j => i <= j)).chooseSome())

  val Eligible = (if (HeadIndex > state.queue.length())
    Empty
  else
    (if (state.now >= state.ready.get(state.queue[HeadIndex - 1])) Returned(state.queue[HeadIndex - 1]) else Empty))

  action Tick = all {
    state.now < MaxTime,
    state' = { ...state, now: state.now + 1, lastRead: NoRead }
  }

  action Push(id, ttl, delay) = all {
    not(id.in(state.pushed)),
    state' = {
      ...state,
      queue: state.queue.append(id),
      expiry: state.expiry.set(id, state.now + ttl),
      ready: state.ready.set(id, state.now + delay),
      pushed: state.pushed.union(Set(id)),
      lastRead: NoRead
    }
  }

  action PushFirst = Push(1, FirstTtl, FirstDelay)

  action PushSecond = all {
    1.in(state.pushed),
    Push(2, SecondTtl, SecondDelay)
  }

  // front skips expired entries, then stops at the first live entry even if
  // that entry's delay has not elapsed. A later entry cannot pass it.
  action Front = state' = { ...state, cursor: HeadIndex, lastRead: Eligible }

  action PopFront = {
    val result = Eligible
    state' = {
      ...state,
      cursor: if (result == Empty) HeadIndex else HeadIndex + 1,
      popped: match result {
        | Returned (id) => state.popped.append(id)
        | _ => state.popped
      },
      lastRead: result
    }
  }

  action step = any {
    Tick,
    PushFirst,
    PushSecond,
    Front,
    PopFront
  }

  val TypeOK = and {
    state.now.in(0.to(MaxTime)),
    state.queue.indices().forall(i => state.queue[i].in(Items)),
    state.cursor.in(1.to(state.queue.length() + 1)),
    and {
      state.expiry.keys() == Items,
      Items.forall(i => state.expiry.get(i).in(0.to(MaxTime + FirstTtl + SecondTtl)))
    },
    and {
      state.ready.keys() == Items,
      Items.forall(i => state.ready.get(i).in(0.to(MaxTime + FirstDelay + SecondDelay)))
    },
    state.pushed.subseteq(Items),
    state.popped.indices().forall(i => state.popped[i].in(Items)),
    match state.lastRead {
      | Returned (id) => id.in(Items)
      | _ => true
    }
  }

  val ReturnWithinWindow = match state.lastRead {
    | Returned (id) => state.ready.get(id) <= state.now and state.now < state.expiry.get(id)
    | _ => true
  }

  val NoOvertake =
    state.lastRead == Returned(2) implies
    (if (state.popped.length() > 0) state.popped[0] == 1 else false) or state.now >= state.expiry.get(1)

  val NoDuplicatePop = state.popped.length() <= 2 and sets::isInjective(state.popped.indices(), i => state.popped[i])
}
