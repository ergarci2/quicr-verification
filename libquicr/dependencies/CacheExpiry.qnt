module CacheExpiry {
  type Registration = NoRegistration | Inserted ({ generation: int, at: int })

  const Ttl: int
  const AllowOverwrite: bool
  const Duration: int
  const CurrentAlgorithm: bool
  const Interval: int
  const MaxTime: int

  pure val Assumptions = and {
    Interval > 0,
    Duration >= 0,
    Duration > Interval,
    Duration % Interval == 0,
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

  pure val Slots = 0.to(BucketCount - 1)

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

  val Cleared = (if (Delta == 0)
    Set()
  else
    (if (Delta >= BucketCount)
      Slots
    else
      0.to(Delta - 1).map(step => (bucketIndex + step) % BucketCount)))

  val AdvancedEntries = Slots.mapBy(slot => (if (slot.in(Cleared)) Set() else entries.get(slot)))

  // Expiry erases by key, so an older generation's bucket can erase the current value.
  val AdvancedPresent = present and not(Cleared.exists(slot => entries.get(slot) != Set()))

  val AdvancedIndex = (if (Delta >= BucketCount) 0 else (bucketIndex + Delta) % BucketCount)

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
    bucketIndex' = AdvancedIndex,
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
        (now - AdvancedAnchor + Ttl + (Interval - 1)) / Interval
      else
        Ttl / Interval)
      val destination = (AdvancedIndex + (intervalsUntilClear - 1)) % BucketCount
      all {
        entries' = AdvancedEntries.set(destination, AdvancedEntries.get(destination).union(Set(valueGeneration)))
      }
    },
    now' = now,
    anchor' = AdvancedAnchor,
    bucketIndex' = AdvancedIndex,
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
