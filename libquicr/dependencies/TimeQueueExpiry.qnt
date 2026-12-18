module TimeQueueExpiry {
  import ExpiryRing as ring from "../../common/ExpiryRing"

  type ReadResult = NoRead | Empty | Returned
  type Insertion = NotInserted | InsertedAt (int)

  // Follow one element from insertion through lazy expiry. TimeQueueOrder
  // covers successful pops and ordering between elements.
  const Ttl: int
  const Duration: int
  const Interval: int
  const MaxTime: int
  const Delay: int

  pure val Assumptions = and {
    ring::validGeometry(Duration, Interval),
    Ttl.in(1.to(Duration)),
    Delay.in(0.to(Duration)),
    MaxTime >= 0
  }
  assume ValidAssumptions = Assumptions

  pure val BucketCount = Duration / Interval + 1

  pure val Slots = ring::slots(BucketCount)

  var state: {
    now: int,
    anchor: int,
    bucketIndex: int,
    insertion: Insertion,
    resident: bool,
    assignedBucket: int,
    lastRead: ReadResult
  }

  action init = state' = {
    now: 0,
    anchor: 0,
    bucketIndex: 0,
    insertion: NotInserted,
    resident: false,
    assignedBucket: 0,
    lastRead: NoRead
  }

  val Inserted = state.insertion != NotInserted

  val Expiry = match state.insertion {
    | NotInserted => 0
    | InsertedAt (tick) => tick + Ttl
  }

  val Ready = match state.insertion {
    | NotInserted => 0
    | InsertedAt (tick) => tick + Delay
  }

  val ElapsedBuckets = (state.now - state.anchor) / Interval

  val AdvancedRing = ring::advance(state.bucketIndex, ElapsedBuckets, BucketCount)

  val AdvancedAnchor = if (ElapsedBuckets == 0) state.anchor else state.now

  val AdvancedResident = state.resident and not(state.assignedBucket.in(AdvancedRing.cleared))

  val CanReturn = AdvancedResident and state.now >= Ready and state.now < Expiry

  val ClearExpiredHead = Inserted and state.now >= Expiry

  action Tick = all {
    state.now < MaxTime,
    state' = { ...state, now: state.now + 1, lastRead: NoRead }
  }

  // time_queue::internal_push advances the ring and rounds the expiry into its spare bucket.
  action Push = {
    val ticksUntilExpiry = state.now + Ttl - AdvancedAnchor
    val intervalsUntilClear = ring::roundedIntervals(ticksUntilExpiry, Interval)
    all {
      not(Inserted),
      state' = {
        ...state,
        insertion: InsertedAt(state.now),
        assignedBucket: ring::expirySlot(AdvancedRing.index, intervalsUntilClear, BucketCount),
        anchor: AdvancedAnchor,
        bucketIndex: AdvancedRing.index,
        resident: true,
        lastRead: NoRead
      }
    }
  }

  // front advances buckets, checks absolute expiry, then pop-wait time.
  action Front = state' = {
    ...state,
    anchor: if (ClearExpiredHead) state.now else AdvancedAnchor,
    bucketIndex: if (ClearExpiredHead) 0 else AdvancedRing.index,
    resident: not(ClearExpiredHead) and AdvancedResident,
    lastRead: if (CanReturn) Returned else Empty
  }

  action step = any {
    Tick,
    Push,
    Front
  }

  val TypeOK = and {
    state.now.in(0.to(MaxTime)),
    state.anchor.in(0.to(MaxTime)),
    state.bucketIndex.in(Slots),
    state.assignedBucket.in(Slots),
    match state.insertion {
      | NotInserted => true
      | InsertedAt (tick) => tick.in(0.to(MaxTime))
    }
  }

  val NoEarlyEviction = Inserted and state.now < Expiry implies state.resident

  val ReturnWithinWindow = state.lastRead == Returned implies Ready <= state.now and state.now < Expiry

  val ExpiredResidencyBound =
    (state.lastRead != NoRead and Inserted) and state.now >= Expiry + Interval implies not(state.resident)
}
