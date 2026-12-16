module DeferredFetchReply {
  const CheckRequestStream: bool

  var state: {
    phase: str,
    currentStream: bool,
    dispatch: str,
    staleDispatch: bool,
  }

  action init = state' = {
    phase: "idle", currentStream: false, dispatch: "none", staleDispatch: false
  }

  action DeferFetch = all {
    state.phase == "idle",
    state' = { ...state, phase: "deferred", currentStream: true },
  }

  action CloseRequestStream = all {
    state.currentStream,
    // Ending the request removes its stream registration. The worker can still complete.
    state' = { ...state, currentStream: false },
  }

  action CompleteFetch(result) = {
    val dispatch = state.currentStream or not(CheckRequestStream)
    all {
      state.phase == "deferred",
      state' = {
        ...state,
        phase: "completed",
        dispatch: if (dispatch) result else "none",
        staleDispatch: dispatch and not(state.currentStream),
      },
    }
  }

  action step = any {
    DeferFetch,
    CloseRequestStream,
    CompleteFetch("ok"),
    CompleteFetch("error"),
  }

  val NoStaleFetchReplyDispatch = not(state.staleDispatch)
}
