module CachedFetchBoundsTest {
  import CachedFetchBounds(StopAtRequestedEnd = true, ReportTrackEnd = false, WaitForGapStatus = true)
    as relay from "./CachedFetchBounds"

  run sparseCacheHonorsConfirmedEndGroupTest = relay::init
    .then(relay::ConfirmEndGroupAbsent)
    .then(relay::ReadCache)
    .expect(relay::result.sent == Set(2) and relay::result.endLocation == (3, 0))
}
