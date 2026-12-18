module CachedFetchBounds {
  const StopAtRequestedEnd: bool
  const ReportTrackEnd: bool
  const WaitForGapStatus: bool

  // The start group is cached and the requested end group is absent. A later group is cached.
  // Wire End Location (group, 0) denotes the whole group.
  pure val CachedGroups = Set(2, 4)
  pure val StartGroup = 2
  pure val EndGroup = 3

  var result: { sent: Set[int], endLocation: (int, int), replied: bool, endGroupAbsent: bool }

  action init = result' = { sent: Set(), endLocation: (0, 0), replied: false, endGroupAbsent: false }

  action ConfirmEndGroupAbsent = all {
    not(result.endGroupAbsent),
    result' = { ...result, endGroupAbsent: true }
  }

  action ReadCache = all {
    not(result.replied),
    result.endGroupAbsent or not(WaitForGapStatus),
    result' = {
      ...result,
      sent: CachedGroups.filter(group => group >= StartGroup and (not(StopAtRequestedEnd) or group <= EndGroup)),
      endLocation: if (ReportTrackEnd) (4, 0) else (EndGroup, 0),
      replied: true
    }
  }

  action step = any { ConfirmEndGroupAbsent, ReadCache }

  invariant CachedObjectsStayInRange = result.sent.subseteq(Set(2, 3))

  invariant CacheGapIsKnownBeforeCompletion = result.replied implies result.endGroupAbsent

  invariant EndLocationMatchesCoveredRange = result.replied implies result.endLocation == (3, 0)
}
