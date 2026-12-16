module ExpiryRing {
  pure def validGeometry(duration: int, interval: int): bool =
    if (interval <= 0) false else duration > interval and duration % interval == 0

  pure def slots(bucketCount: int): Set[int] = 0.to(bucketCount - 1)

  pure def advance(index: int, elapsed: int, bucketCount: int): { index: int, cleared: Set[int] } =
    if (elapsed >= bucketCount) {
      index: 0,
      cleared: slots(bucketCount)
    } else {
      index: (index + elapsed) % bucketCount,
      cleared: if (elapsed == 0) Set() else 0.to(elapsed - 1).map(step => (index + step) % bucketCount)
    }

  pure def roundedIntervals(ticks: int, interval: int): int =
    (ticks + interval - 1) / interval

  pure def expirySlot(index: int, intervalsUntilClear: int, bucketCount: int): int =
    (index + intervalsUntilClear - 1) % bucketCount
}
