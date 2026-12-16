module NewGroupCallback {
  type Outcome = Success | Failure
  type CallbackResult = Pending | CallbackFinished (Outcome)
  type Reply = NoReply | Accepted | Rejected
  type CallbackPhase = Start | CallbackPending | AwaitingResult | Resolved | Finished

  // Server-mode REQUEST_UPDATE with NEW_GROUP_REQUEST. Treating the callback's
  // result as authoritative is an explicit application-policy assumption.
  const WaitForCallback: bool
  const CallbackOutcome: Outcome

  pure val Assumptions = CallbackOutcome.in(Set(Success, Failure)) and WaitForCallback.in(Bool)
  assume ValidAssumptions = Assumptions

  var wireReply: Reply
  var callbackResult: CallbackResult
  var phase: CallbackPhase

  val stateVars = (phase, callbackResult, wireReply)

  action init = all {
    phase' = Start,
    callbackResult' = Pending,
    wireReply' = NoReply
  }

  action Receive = all {
    phase == Start,
    phase' = CallbackPending,
    callbackResult' = callbackResult,
    wireReply' = wireReply
  }

  // Pinned server-mode code sends REQUEST_OK without waiting for a deferred
  // NewGroupRequested callback.
  action SendEarlyOk = all {
    not(WaitForCallback),
    phase == CallbackPending,
    phase' = AwaitingResult,
    wireReply' = Accepted,
    callbackResult' = callbackResult
  }

  action ResolveCallback = all {
    (if (WaitForCallback) phase == CallbackPending else phase == AwaitingResult),
    callbackResult == Pending,
    callbackResult' = CallbackFinished(CallbackOutcome),
    phase' = Resolved,
    wireReply' = wireReply
  }

  // The source callback only logs an error. A guarded reply is a policy
  // control; it is not code at the pinned commit.
  action FinishSource = all {
    not(WaitForCallback),
    phase == Resolved,
    phase' = Finished,
    callbackResult' = callbackResult,
    wireReply' = wireReply
  }

  action FinishGuarded = all {
    WaitForCallback,
    phase == Resolved,
    phase' = Finished,
    wireReply' = (if (callbackResult == CallbackFinished(Success)) Accepted else Rejected),
    callbackResult' = callbackResult
  }

  action step = any {
    Receive,
    SendEarlyOk,
    ResolveCallback,
    FinishSource,
    FinishGuarded
  }

  temporal SpecFairness = and {
    Receive.weakFair(stateVars),
    SendEarlyOk.weakFair(stateVars),
    ResolveCallback.weakFair(stateVars),
    FinishSource.weakFair(stateVars),
    FinishGuarded.weakFair(stateVars)
  }

  val NoOkForRejectedNewGroup = callbackResult == CallbackFinished(Failure) implies wireReply != Accepted

  temporal EventuallyFinished = eventually(phase == Finished)
}
