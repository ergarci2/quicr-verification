module RequestUpdateTermination {
  type Request = Fetch | PublishNamespace | SubscribeNamespace
  type Phase = Idle | Updating | Rejected | Finished
  type Fault = Correct | SkipFetchReset | KeepNamespaceOpen

  const FaultMode: Fault

  var state: {
    request: Request, phase: Phase, errorSent: bool,
    fetchDataReset: bool, bidiClosed: bool,
  }

  action init = state' = {
    request: Fetch, phase: Idle, errorSent: false,
    fetchDataReset: false, bidiClosed: false,
  }

  action Begin(request) = all {
    state.phase == Idle,
    state' = { ...state, request: request, phase: Updating },
  }

  action RejectUpdate = all {
    state.phase == Updating,
    state' = { ...state, phase: Rejected, errorSent: true },
  }

  // This fixture starts with an open FETCH data stream or a live namespace
  // bidirectional request stream.
  action Terminate = all {
    state.phase == Rejected,
    state' = {
      ...state,
      phase: Finished,
      fetchDataReset: state.request == Fetch and FaultMode != SkipFetchReset,
      bidiClosed: state.request != Fetch and FaultMode != KeepNamespaceOpen,
    },
  }

  action step = any {
    {
      nondet request = Set(Fetch, PublishNamespace, SubscribeNamespace).oneOf()
      Begin(request)
    },
    RejectUpdate,
    Terminate,
  }

  val FailedFetchResetsDataStream = state.phase == Finished and state.request == Fetch implies
    state.errorSent and state.fetchDataReset

  val FailedPublishNamespaceClosesRequest = state.phase == Finished and state.request == PublishNamespace implies
    state.errorSent and state.bidiClosed

  val FailedSubscribeNamespaceClosesRequest = state.phase == Finished and state.request == SubscribeNamespace implies
    state.errorSent and state.bidiClosed
}
