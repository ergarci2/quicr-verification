module SetupLifecycle {
  type SetupStatus = Connecting | Pending | Ready | SetupError | Disconnected

  var state: {
    duplicateSeen: bool,
    localSetup: bool,
    status: SetupStatus,
    peerSetup: bool,
    activeRequests: int,
  }

  action init = state' = {
    status: Connecting,
    localSetup: false,
    peerSetup: false,
    activeRequests: 0,
    duplicateSeen: false,
  }

  action TransportReady = all {
    state.status == Connecting,
    state' = { ...state, status: Pending },
  }

  // OnConnectionStatus(kReady) sends local SETUP and then calls CheckReady.
  action SendLocalSetup = all {
    state.status == Pending and not(state.localSetup),
    state' = {
      ...state,
      localSetup: true,
      status: (if (state.peerSetup) Ready else Pending),
    },
  }

  // ProcessCtrlMessage(kSetup) calls CheckReady after the callback accepts.
  action AcceptPeerSetup = all {
    state.status == Pending and not(state.peerSetup),
    state' = {
      ...state,
      peerSetup: true,
      status: (if (state.localSetup) Ready else Pending),
    },
  }

  action RejectPeerSetup = all {
    state.status == Pending and not(state.peerSetup),
    state' = { ...state, status: SetupError },
  }

  action DuplicatePeerSetup = all {
    state.peerSetup and state.status.in(Set(Pending, Ready)),
    state' = {
      ...state,
      status: SetupError,
      duplicateSeen: true,
    },
  }

  action OpenRequest = all {
    state.status == Ready and state.activeRequests < 2,
    state' = { ...state, activeRequests: state.activeRequests + 1 },
  }

  action CloseRequest = all {
    state.activeRequests > 0,
    state' = { ...state, activeRequests: state.activeRequests - 1 },
  }

  // The connection-close callback removes registered tracks and requests.
  action ConnectionClosed = all {
    state.status.in(Set(Pending, Ready, SetupError)),
    state' = {
      ...state,
      status: Disconnected,
      activeRequests: 0,
    },
  }

  action step = any {
    TransportReady,
    SendLocalSetup,
    AcceptPeerSetup,
    RejectPeerSetup,
    DuplicatePeerSetup,
    OpenRequest,
    CloseRequest,
    ConnectionClosed
  }

  val TypeOK = and {
    state.localSetup.in(Bool) and state.peerSetup.in(Bool),
    state.activeRequests.in(0.to(2)) and state.duplicateSeen.in(Bool)
  }

  val ReadyRequiresBoth = state.status == Ready implies state.localSetup and state.peerSetup

  val DuplicateRejected = state.duplicateSeen implies state.status.in(Set(SetupError, Disconnected))

  val ClosedHasNoRequests = state.status == Disconnected implies state.activeRequests == 0
}
