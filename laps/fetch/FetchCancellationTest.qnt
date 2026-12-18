module FetchCancellationTest {
  import FetchCancellation(ColdCache = true, ResetOnStop = true, StopWorker = true, StopUpstream = true)
    as relay from "./FetchCancellation"

  run stopsOwnedUpstreamAndDownstreamStreamsTest = relay::init
    .then(relay::OnRequestStopSending)
    .expect(relay::state.upstreamStopped and not(relay::state.workerRunning))
    .expect(relay::state.requestReset and relay::state.dataReset)
}
