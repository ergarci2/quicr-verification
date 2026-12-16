module JoiningFetch {
  type Rejection = InvalidJoiningRequestId | DoesNotExist
  type JoinPhase = Idle | Pending | Rejected (Rejection) | Resolved | Closed

  const SendJoiningError: bool

  var parentOpen: bool
  var acceptedWithParent: bool
  var joinPhase: JoinPhase
  var fetchRegistered: bool

  var fetchOk: bool
  var successSentWhileOpen: bool

  val stateVars = (parentOpen, joinPhase, fetchRegistered, acceptedWithParent, fetchOk, successSentWhileOpen)

  action init = all {
    parentOpen' = false,
    joinPhase' = Idle,
    fetchRegistered' = false,
    acceptedWithParent' = false,
    fetchOk' = false,
    successSentWhileOpen' = false
  }

  action OpenSubscription = all {
    not(parentOpen) and joinPhase == Idle,
    parentOpen' = true,
    joinPhase' = joinPhase,
    fetchRegistered' = fetchRegistered,
    acceptedWithParent' = acceptedWithParent,
    fetchOk' = fetchOk,
    successSentWhileOpen' = successSentWhileOpen
  }

  // An open parent represents an established, forward-enabled subscription.
  // The joining FETCH parser looks up a SUBSCRIBE on this connection before
  // registering the FETCH on its own request stream.
  action ReceiveJoiningFetch = all {
    joinPhase == Idle,
    joinPhase' = if (parentOpen) Pending else Rejected(if (SendJoiningError) InvalidJoiningRequestId else DoesNotExist),
    fetchRegistered' = parentOpen,
    acceptedWithParent' = parentOpen,
    parentOpen' = parentOpen,
    fetchOk' = fetchOk,
    successSentWhileOpen' = successSentWhileOpen
  }

  action CloseSubscription = all {
    parentOpen,
    parentOpen' = false,
    joinPhase' = joinPhase,
    fetchRegistered' = fetchRegistered,
    acceptedWithParent' = acceptedWithParent,
    fetchOk' = fetchOk,
    successSentWhileOpen' = successSentWhileOpen
  }

  // Resolution checks the FETCH's own request and stream.
  action ResolveJoiningFetch = all {
    joinPhase == Pending and fetchRegistered,
    joinPhase' = Resolved,
    fetchOk' = true,
    successSentWhileOpen' = fetchRegistered,
    parentOpen' = parentOpen,
    fetchRegistered' = fetchRegistered,
    acceptedWithParent' = acceptedWithParent
  }

  action CloseFetchStream = all {
    joinPhase.in(Set(Pending, Resolved)) and fetchRegistered,
    joinPhase' = Closed,
    fetchRegistered' = false,
    parentOpen' = parentOpen,
    acceptedWithParent' = acceptedWithParent,
    fetchOk' = fetchOk,
    successSentWhileOpen' = successSentWhileOpen
  }

  action step = any {
    OpenSubscription,
    ReceiveJoiningFetch,
    CloseSubscription,
    ResolveJoiningFetch,
    CloseFetchStream
  }

  temporal FairSpecFairness = ResolveJoiningFetch.weakFair(stateVars)

  val TypeOK = and {
    parentOpen.in(Bool),
    fetchRegistered.in(Bool),
    acceptedWithParent.in(Bool),
    fetchOk.in(Bool),
    successSentWhileOpen.in(Bool)
  }

  val JoinRequiresParentAtAcceptance = joinPhase.in(Set(Pending, Resolved, Closed)) implies acceptedWithParent

  val InvalidReferenceUsesJoiningError = joinPhase != Rejected(DoesNotExist)

  val ResolvedRequiresFetchOk = joinPhase == Resolved implies fetchOk

  val SuccessRequiresLiveFetch = fetchOk implies successSentWhileOpen

  temporal AcceptedJoinEventuallyEnds = always(joinPhase == Pending and not(parentOpen) implies eventually(joinPhase.in(Set(Resolved, Closed))))
}
