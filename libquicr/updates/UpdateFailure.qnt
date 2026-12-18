module UpdateFailure {
  type FailurePath = ClientPublish | ServerUnknown
  type TerminationOrder = ErrorFin | ErrorDoneFin | DoneErrorFin
  type WireEvent = ErrorReply | UpdateFailedDone | Fin
  type FailurePhase = Pending | Rejected | Queued

  // An application rejects an update to an established PUBLISH, or the server
  // receives an update for which there is no live subscription.
  const ClientTermination: TerminationOrder
  const Path: FailurePath

  pure val Assumptions = and {
    Path.in(Set(ClientPublish, ServerUnknown)),
    ClientTermination.in(Set(ErrorFin, ErrorDoneFin, DoneErrorFin))
  }
  assume ValidAssumptions = Assumptions

  var state: { phase: FailurePhase, queued: List[WireEvent], wire: List[WireEvent], streamClosed: bool }

  action init = state' = {
    phase: Pending,
    queued: [],
    wire: [],
    streamClosed: false
  }

  action RejectUpdate = all {
    Path == ClientPublish,
    state.phase == Pending,
    state' = { ...state, phase: Rejected }
  }

  // The source enqueues REQUEST_ERROR with the close flag. The repair control
  // attaches FIN to PUBLISH_DONE, which is the final message on this stream.
  action EnqueueClientError = all {
    state.phase == Rejected,
    state' = { ...state,
      phase: Queued,
      queued: match ClientTermination {
        | ErrorFin => [ErrorReply, Fin]
        | ErrorDoneFin => [ErrorReply, UpdateFailedDone, Fin]
        | DoneErrorFin => [UpdateFailedDone, ErrorReply, Fin]
      }
    }
  }

  action EnqueueUnknownError = all {
    Path == ServerUnknown,
    state.phase == Pending,
    state' = { ...state, phase: Queued, queued: [ErrorReply] }
  }

  action WriteQueued(fin: bool): bool = all {
    not(state.streamClosed),
    state.queued != [],
    (state.queued.head() == Fin) == fin,
    state' = { ...state,
      queued: state.queued.tail(),
      streamClosed: fin,
      wire: if (fin) state.wire else state.wire.append(state.queued.head())
    }
  }

  action WriteMessage = WriteQueued(false)

  action WriteFin = WriteQueued(true)

  action step = any {
    RejectUpdate,
    EnqueueClientError,
    EnqueueUnknownError,
    WriteMessage,
    WriteFin
  }

  temporal SpecFairness = and {
    RejectUpdate.weakFair(state),
    EnqueueClientError.weakFair(state),
    EnqueueUnknownError.weakFair(state),
    WriteMessage.weakFair(state),
    WriteFin.weakFair(state)
  }

  val TypeOK = and {
    state.wire.indices().forall(i => state.wire[i].in(Set(ErrorReply, UpdateFailedDone))),
    state.streamClosed.in(Bool)
  }

  val Finished = state.phase == Queued and state.queued == []

  val OneErrorResponse = {
    val n = state.wire.select(event => event == ErrorReply).length()
    n <= 1 and (Finished implies n == 1)
  }

  val UnknownRequestKeepsStreamOpen = Path == ServerUnknown implies and {
    not(state.streamClosed),
    Finished implies state.wire == [ErrorReply]
  }

  val FailedUpdateHasPublishDone = Path == ClientPublish and state.streamClosed implies state.wire == [ErrorReply, UpdateFailedDone]

  temporal EventuallyFinished = eventually(Finished and (Path == ClientPublish implies state.streamClosed))
}
