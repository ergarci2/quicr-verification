module TimeQueueExpiry {
  type ReadResult = NoRead | Empty | Returned

  // Follow one element from insertion through lazy expiry. TimeQueueOrder
  // covers successful pops and ordering between elements.
  const Ttl: int
  const Duration: int
  const Interval: int
  const MaxTime: int
  const Delay: int

  pure val Assumptions = and {
    Interval > 0,
    Duration >= 0,
    Duration > Interval,
    Duration % Interval == 0,
    Ttl.in(1.to(Duration)),
    Delay.in(0.to(Duration)),
    MaxTime >= 0
  }
  assume ValidAssumptions = Assumptions

  pure val BucketCount = Duration / Interval + 1

  pure val Slots = 0.to(BucketCount - 1)

  var now: int
  var bucketIndex: int
  var inserted: bool
  var resident: bool
  var anchor: int

  var lastRead: ReadResult
  var expiry: int
  var ready: int
  var assignedBucket: int

  action init = all {
    now' = 0,
    anchor' = 0,
    bucketIndex' = 0,
    inserted' = false,
    resident' = false,
    expiry' = 0,
    ready' = 0,
    assignedBucket' = 0,
    lastRead' = NoRead
  }

  val ElapsedBuckets = (now - anchor) / Interval

  val ClearedSlots = (if (ElapsedBuckets == 0)
    Set()
  else
    (if (ElapsedBuckets >= BucketCount)
      Slots
    else
      0.to(ElapsedBuckets - 1).map(step => (bucketIndex + step) % BucketCount)))

  val AdvancedIndex = (if (ElapsedBuckets >= BucketCount) 0 else (bucketIndex + ElapsedBuckets) % BucketCount)

  val AdvancedAnchor = (if (ElapsedBuckets == 0) anchor else now)

  val AdvancedResident = resident and not(assignedBucket.in(ClearedSlots))

  val CanReturn = (AdvancedResident and now >= ready) and now < expiry

  val ClearExpiredHead = inserted and now >= expiry

  val FrontAnchor = (if (ClearExpiredHead) now else AdvancedAnchor)

  val FrontIndex = (if (ClearExpiredHead) 0 else AdvancedIndex)

  val FrontResident = (if (ClearExpiredHead) false else AdvancedResident)

  action Tick = all {
    now < MaxTime,
    now' = now + 1,
    lastRead' = NoRead,
    anchor' = anchor,
    bucketIndex' = bucketIndex,
    inserted' = inserted,
    resident' = resident,
    expiry' = expiry,
    ready' = ready,
    assignedBucket' = assignedBucket
  }

  // time_queue::internal_push calls advance, rounds the expiry into the
  // spare-bucket ring, and stores the absolute expiry and pop-wait ticks.
  action Push = all {
    not(inserted),
    {
      val expiryTick = now + Ttl
      val ticksUntilExpiry = expiryTick - AdvancedAnchor
      val intervalsUntilClear = (ticksUntilExpiry + (Interval - 1)) / Interval
      all {
        expiry' = expiryTick,
        assignedBucket' = (AdvancedIndex + (intervalsUntilClear - 1)) % BucketCount
      }
    },
    ready' = now + Delay,
    anchor' = AdvancedAnchor,
    bucketIndex' = AdvancedIndex,
    inserted' = true,
    resident' = true,
    lastRead' = NoRead,
    now' = now
  }

  // front advances buckets, checks absolute expiry, then pop-wait time.
  action Front = all {
    anchor' = FrontAnchor,
    bucketIndex' = FrontIndex,
    resident' = FrontResident,
    lastRead' = if (CanReturn) Returned else Empty,
    now' = now,
    inserted' = inserted,
    expiry' = expiry,
    ready' = ready,
    assignedBucket' = assignedBucket
  }

  action step = any {
    Tick,
    Push,
    Front
  }

  val TypeOK = and {
    now.in(0.to(MaxTime)),
    anchor.in(0.to(MaxTime)),
    bucketIndex.in(Slots),
    inserted.in(Bool),
    resident.in(Bool),
    expiry.in(0.to(MaxTime + Ttl)),
    ready.in(0.to(MaxTime + Delay)),
    assignedBucket.in(Slots)
  }

  val NoEarlyEviction = inserted and now < expiry implies resident

  val ReturnWithinWindow = lastRead == Returned implies ready <= now and now < expiry

  val ExpiredResidencyBound = (lastRead != NoRead and inserted) and now >= expiry + Interval implies not(resident)
}
