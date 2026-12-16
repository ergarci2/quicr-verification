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

  var wire: List[WireEvent]
  var queued: List[WireEvent]
  var phase: FailurePhase
  var streamClosed: bool

  val stateVars = (phase, queued, wire, streamClosed)

  action init = all {
    phase' = Pending,
    queued' = [],
    wire' = [],
    streamClosed' = false
  }

  action RejectUpdate = all {
    Path == ClientPublish,
    phase == Pending,
    phase' = Rejected,
    queued' = queued,
    wire' = wire,
    streamClosed' = streamClosed
  }

  // The source enqueues REQUEST_ERROR with the close flag. The repair control
  // attaches FIN to PUBLISH_DONE, which is the final message on this stream.
  action EnqueueClientError = all {
    phase == Rejected,
    phase' = Queued,
    queued' = (if (ClientTermination == ErrorFin) [ErrorReply, Fin] else if (ClientTermination == ErrorDoneFin) [ErrorReply, UpdateFailedDone, Fin] else [UpdateFailedDone, ErrorReply, Fin]),
    wire' = wire,
    streamClosed' = streamClosed
  }

  action EnqueueUnknownError = all {
    Path == ServerUnknown,
    phase == Pending,
    phase' = Queued,
    queued' = [ErrorReply],
    wire' = wire,
    streamClosed' = streamClosed
  }

  action WriteQueued(fin: bool): bool = all {
    not(streamClosed),
    queued != [],
    (queued.head() == Fin) == fin,
    queued' = queued.tail(),
    streamClosed' = fin,
    wire' = if (fin) wire else wire.append(queued.head()),
    phase' = phase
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
    RejectUpdate.weakFair(stateVars),
    EnqueueClientError.weakFair(stateVars),
    EnqueueUnknownError.weakFair(stateVars),
    WriteMessage.weakFair(stateVars),
    WriteFin.weakFair(stateVars)
  }

  val TypeOK = and {
    wire.indices().forall(i => wire[i].in(Set(ErrorReply, UpdateFailedDone))),
    streamClosed.in(Bool)
  }

  val Finished = phase == Queued and queued == []

  val OneErrorResponse = {
    val n = wire.select(event => event == ErrorReply).length()
    n <= 1 and (Finished implies n == 1)
  }

  val UnknownRequestKeepsStreamOpen = Path == ServerUnknown implies and {
    and {
      not(streamClosed)
    },
    Finished implies wire == [ErrorReply]
  }

  val FailedUpdateHasPublishDone = Path == ClientPublish and streamClosed implies wire == [ErrorReply, UpdateFailedDone]

  temporal EventuallyFinished = eventually(Finished and (Path == ClientPublish implies streamClosed))
}
