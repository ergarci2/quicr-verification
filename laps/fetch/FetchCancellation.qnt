module FetchCancellation {
  const ColdCache: bool
  const ResetOnStop: bool
  const StopWorker: bool
  const StopUpstream: bool

  var state: {
    cancelled: bool,
    requestReset: bool,
    dataReset: bool,
    workerRunning: bool,
    upstreamStopped: bool,
    wroteAfterCancel: bool
  }

  // The downstream has an accepted FETCH and an open data stream. A cold cache owns
  // one upstream FETCH, with no other downstream request still needing it.
  action init = state' = {
    cancelled: false, requestReset: false, dataReset: false, workerRunning: true,
    upstreamStopped: false, wroteAfterCancel: false
  }

  action OnRequestStopSending = all {
    not(state.cancelled),
    state' = {
      ...state,
      cancelled: true,
      requestReset: ResetOnStop,
      dataReset: ResetOnStop,
      workerRunning: not(StopWorker),
      upstreamStopped: ColdCache and StopUpstream
    }
  }

  // This action is a worker turn after observing cancellation, not in-flight bytes.
  action ForwardAnotherObject = all {
    state.cancelled,
    state.workerRunning,
    not(state.dataReset),
    state' = { ...state, wroteAfterCancel: true }
  }

  action step = any { OnRequestStopSending, ForwardAnotherObject }

  invariant CancellationResetsBothStreams = state.cancelled implies (state.requestReset and state.dataReset)

  invariant CancelStopsCacheWorker = state.cancelled implies not(state.workerRunning)

  invariant NoNewObjectsAfterCancellation = not(state.wroteAfterCancel)

  // Upstream cancellation is a resource policy for the single-owner exercise.
  invariant CancelStopsOwnedUpstream = (state.cancelled and ColdCache) implies state.upstreamStopped
}
