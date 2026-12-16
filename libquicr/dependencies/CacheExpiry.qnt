module CacheExpiry {
  import ExpiryRing as ring from "../../common/ExpiryRing"

  type Registration = NoRegistration | Inserted ({ generation: int, at: int })

  const Ttl: int
  const AllowOverwrite: bool
  const Duration: int
  const CurrentAlgorithm: bool
  const Interval: int
  const MaxTime: int

  pure val Assumptions = and {
    ring::validGeometry(Duration, Interval),
    Ttl >= 0,
    Ttl >= Interval,
    Ttl <= Duration,
    Ttl % Interval == 0,
    MaxTime >= 0,
    AllowOverwrite.in(Bool),
    CurrentAlgorithm.in(Bool)
  }
  assume ValidAssumptions = Assumptions

  pure val BucketCount = Duration / Interval + (if (CurrentAlgorithm) 1 else 0)

  pure val Slots = ring::slots(BucketCount)

  pure val Generations = Set(1, 2)

  var entries: int -> Set[int]
  var now: int
  var bucketIndex: int
  var registration: Registration
  var present: bool
  var anchor: int

  var lastRead: bool

  action init = all {
    now' = 1,
    anchor' = 0,
    bucketIndex' = 0,
    entries' = Slots.mapBy(slot => Set()),
    present' = false,
    registration' = NoRegistration,
    lastRead' = false
  }

  // Current Advance retains the last full bucket boundary. The old-algorithm
  // control instead samples the clock on every access, even without advancing.
  // Each bucket stores the generations that placed the same key in it.
  val Delta = (if (CurrentAlgorithm)
    (now - anchor) / Interval
  else
    (if (anchor == 0) 0 else (now - anchor) / Interval))

  val AdvancedAnchor = (if (CurrentAlgorithm) anchor + Delta * Interval else now)

  val AdvancedRing = ring::advance(bucketIndex, Delta, BucketCount)

  val AdvancedEntries = Slots.mapBy(slot => (if (slot.in(AdvancedRing.cleared)) Set() else entries.get(slot)))

  // Expiry erases by key, so an older generation's bucket can erase the current value.
  val AdvancedPresent = present and not(AdvancedRing.cleared.exists(slot => entries.get(slot) != Set()))

  action Tick = all {
    now < MaxTime,
    now' = now + 1,
    lastRead' = false,
    anchor' = anchor,
    bucketIndex' = bucketIndex,
    entries' = entries,
    present' = present,
    registration' = registration
  }

  action Read = all {
    anchor' = AdvancedAnchor,
    bucketIndex' = AdvancedRing.index,
    entries' = AdvancedEntries,
    present' = AdvancedPresent,
    lastRead' = true,
    now' = now,
    registration' = registration
  }

  action Insert(valueGeneration) = all {
    valueGeneration.in(Generations),
    match registration {
      | NoRegistration => valueGeneration == 1
      | Inserted (previous) => valueGeneration == 2 and previous.generation == 1 and AllowOverwrite
    },
    {
      val intervalsUntilClear = (if (CurrentAlgorithm)
        ring::roundedIntervals(now - AdvancedAnchor + Ttl, Interval)
      else
        Ttl / Interval)
      val destination = ring::expirySlot(AdvancedRing.index, intervalsUntilClear, BucketCount)
      all {
        entries' = AdvancedEntries.set(destination, AdvancedEntries.get(destination).union(Set(valueGeneration)))
      }
    },
    now' = now,
    anchor' = AdvancedAnchor,
    bucketIndex' = AdvancedRing.index,
    present' = true,
    registration' = Inserted({ generation: valueGeneration, at: now }),
    lastRead' = false
  }

  action step = any {
    Tick,
    Read,
    Insert(1),
    Insert(2)
  }

  val TypeOK = and {
    now.in(1.to(MaxTime)),
    anchor.in(0.to(MaxTime)),
    bucketIndex.in(Slots),
    and {
      entries.keys() == Slots,
      Slots.forall(i => entries.get(i).subseteq(Generations))
    },
    present.in(Bool),
    match registration {
      | NoRegistration => true
      | Inserted (entry) => entry.generation.in(Generations) and entry.at.in(0.to(MaxTime))
    },
    lastRead.in(Bool)
  }

  // Allow one whole bucket interval for coarse expiry boundaries.
  val ExpiredAbsentAfterHorizon = match registration {
    | NoRegistration => true
    | Inserted (entry) => lastRead and now - entry.at >= Duration + Interval implies not(present)
  }

  // A prior registration must not erase the newer one before its own TTL.
  val LatestSurvivesBeforeTtl = match registration {
    | NoRegistration => true
    | Inserted (entry) => lastRead and entry.generation == 2 and now - entry.at < Ttl implies present
  }
}
