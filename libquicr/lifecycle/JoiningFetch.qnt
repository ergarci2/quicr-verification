module JoiningFetch {
  type Rejection = InvalidJoiningRequestId | DoesNotExist
  type JoinPhase = Idle | Pending | Rejected (Rejection) | Resolved | Closed

  const SendJoiningError: bool

  var state: {
    parentOpen: bool,
    acceptedWithParent: bool,
    joinPhase: JoinPhase,
    fetchRegistered: bool,
    fetchOk: bool,
    successSentWhileOpen: bool,
  }

  action init = state' = {
    parentOpen: false,
    joinPhase: Idle,
    fetchRegistered: false,
    acceptedWithParent: false,
    fetchOk: false,
    successSentWhileOpen: false,
  }

  action OpenSubscription = all {
    not(state.parentOpen) and state.joinPhase == Idle,
    state' = { ...state, parentOpen: true },
  }

  // An open parent represents an established, forward-enabled subscription.
  // The joining FETCH parser looks up a SUBSCRIBE on this connection before
  // registering the FETCH on its own request stream.
  action ReceiveJoiningFetch = all {
    state.joinPhase == Idle,
    state' = {
      ...state,
      joinPhase: if (state.parentOpen) Pending else Rejected(if (SendJoiningError) InvalidJoiningRequestId else DoesNotExist),
      fetchRegistered: state.parentOpen,
      acceptedWithParent: state.parentOpen,
    },
  }

  action CloseSubscription = all {
    state.parentOpen,
    state' = { ...state, parentOpen: false },
  }

  // Resolution checks the FETCH's own request and stream.
  action ResolveJoiningFetch = all {
    state.joinPhase == Pending and state.fetchRegistered,
    state' = {
      ...state,
      joinPhase: Resolved,
      fetchOk: true,
      successSentWhileOpen: state.fetchRegistered,
    },
  }

  action CloseFetchStream = all {
    state.joinPhase.in(Set(Pending, Resolved)) and state.fetchRegistered,
    state' = {
      ...state,
      joinPhase: Closed,
      fetchRegistered: false,
    },
  }

  action step = any {
    OpenSubscription,
    ReceiveJoiningFetch,
    CloseSubscription,
    ResolveJoiningFetch,
    CloseFetchStream
  }

  temporal FairSpecFairness = ResolveJoiningFetch.weakFair(state)

  val TypeOK = and {
    state.parentOpen.in(Bool),
    state.fetchRegistered.in(Bool),
    state.acceptedWithParent.in(Bool),
    state.fetchOk.in(Bool),
    state.successSentWhileOpen.in(Bool)
  }

  val JoinRequiresParentAtAcceptance = state.joinPhase.in(Set(Pending, Resolved, Closed)) implies state.acceptedWithParent

  val InvalidReferenceUsesJoiningError = state.joinPhase != Rejected(DoesNotExist)

  val ResolvedRequiresFetchOk = state.joinPhase == Resolved implies state.fetchOk

  val SuccessRequiresLiveFetch = state.fetchOk implies state.successSentWhileOpen

  temporal AcceptedJoinEventuallyEnds = always(state.joinPhase == Pending and not(state.parentOpen) implies eventually(state.joinPhase.in(Set(Resolved, Closed))))
}
