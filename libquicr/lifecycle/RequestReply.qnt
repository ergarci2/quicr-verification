module RequestReplyInputs {
  type RequestKind = Subscribe | Fetch
  type ReplyOutcome = Success | Failure
}

module RequestReply {
  import RequestReplyInputs as inputs

  type RequestPhase = Idle | Pending | ResolvedLive | ResolvedAfterClose
  type ReplyKind = Ok | Error
  type ReplyTarget = RequestStream | ControlStream
  type ReplyDetails = { kind: ReplyKind, target: ReplyTarget, live: bool, open: bool }
  type Reply = NoReply | SentReply (ReplyDetails)

  const GuardLateErrors: bool
  const DropSuccessReply: bool
  const Kind: inputs::RequestKind
  const Outcome: inputs::ReplyOutcome

  // TLC configurations bind these local names to the request and result variants.
  pure val Subscribe = inputs::Subscribe
  pure val Fetch = inputs::Fetch
  pure val Success = inputs::Success
  pure val Failure = inputs::Failure

  pure val Assumptions = and {
    Kind.in(Set(Subscribe, Fetch)),
    Outcome.in(Set(Success, Failure)),
    GuardLateErrors.in(Bool),
    DropSuccessReply.in(Bool)
  }
  assume ValidAssumptions = Assumptions

  var phase: RequestPhase
  var reply: Reply
  var requestLive: bool

  var controlFinAttempted: bool

  action init = all {
    phase' = Idle,
    requestLive' = false,
    reply' = NoReply,
    controlFinAttempted' = false
  }

  // The parser attaches a request record to the stream before invoking the
  // application callback.
  action ReceiveRequest = all {
    phase == Idle,
    phase' = Pending,
    requestLive' = true,
    reply' = reply,
    controlFinAttempted' = controlFinAttempted
  }

  // Ordinary closure removes the request and closes its stream together.
  action CloseRequestStream = all {
    phase != Idle and requestLive,
    requestLive' = false,
    phase' = phase,
    reply' = reply,
    controlFinAttempted' = controlFinAttempted
  }

  // Record liveness at resolution so later closure cannot hide a missing reply.
  val ResolutionPhase = if (requestLive) ResolvedLive else ResolvedAfterClose

  // Deferred replies check the stream's live request before sending on it.
  // The drop control skips the successful reply.
  action ResolveSuccess = all {
    phase == Pending and Outcome == Success,
    phase' = ResolutionPhase,
    reply' = if (requestLive and not(DropSuccessReply))
      SentReply({ kind: Ok, target: RequestStream, live: requestLive, open: requestLive })
    else NoReply,
    requestLive' = requestLive,
    controlFinAttempted' = controlFinAttempted
  }

  // Current error continuations call IsCurrentRequestStream before sending.
  // GuardLateErrors=FALSE is an old-behavior control. In that control the
  // SUBSCRIBE path can fall back to the control stream after request removal;
  // FETCH can attempt a send on its captured, closed request stream.
  action ResolveError = all {
    phase == Pending and Outcome == Failure,
    {
      val emit = requestLive or not(GuardLateErrors)
      val usesControl = emit and Kind == Subscribe and not(requestLive)
      val target = if (usesControl) ControlStream else RequestStream
      all {
        reply' = if (emit)
          SentReply({ kind: Error, target: target, live: requestLive, open: usesControl or requestLive })
        else NoReply,
        controlFinAttempted' = usesControl
      }
    },
    phase' = ResolutionPhase,
    requestLive' = requestLive
  }

  action step = any {
    ReceiveRequest,
    CloseRequestStream,
    ResolveSuccess,
    ResolveError
  }

  val TypeOK = and {
    requestLive.in(Bool),
    controlFinAttempted.in(Bool)
  }

  val LiveSuccessSendsOk = phase == ResolvedLive and Outcome == Success implies
    reply == SentReply({ kind: Ok, target: RequestStream, live: true, open: true })

  pure def whenSent(reply: Reply, check: (ReplyDetails) => bool): bool = match reply {
    | NoReply => true
    | SentReply (details) => check(details)
  }

  val NoReplyAfterClose = whenSent(reply, details => details.live)

  val ReplyOnRequestStream = whenSent(reply, details => details.target == RequestStream)

  val NoSendOnClosedStream = whenSent(reply, details => details.open)

  val NoControlFinFromRequestError = not(controlFinAttempted)
}
