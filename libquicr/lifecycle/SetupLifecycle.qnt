module SetupLifecycle {
  type SetupStatus = Connecting | Pending | Ready | SetupError | Disconnected

  var duplicateSeen: bool
  var localSetup: bool
  var status: SetupStatus
  var peerSetup: bool
  var activeRequests: int

  action init = all {
    status' = Connecting,
    localSetup' = false,
    peerSetup' = false,
    activeRequests' = 0,
    duplicateSeen' = false
  }

  action TransportReady = all {
    status == Connecting,
    status' = Pending,
    localSetup' = localSetup,
    peerSetup' = peerSetup,
    activeRequests' = activeRequests,
    duplicateSeen' = duplicateSeen
  }

  // OnConnectionStatus(kReady) sends local SETUP and then calls CheckReady.
  action SendLocalSetup = all {
    status == Pending and not(localSetup),
    localSetup' = true,
    status' = (if (peerSetup) Ready else Pending),
    peerSetup' = peerSetup,
    activeRequests' = activeRequests,
    duplicateSeen' = duplicateSeen
  }

  // ProcessCtrlMessage(kSetup) calls CheckReady after the callback accepts.
  action AcceptPeerSetup = all {
    status == Pending and not(peerSetup),
    peerSetup' = true,
    status' = (if (localSetup) Ready else Pending),
    localSetup' = localSetup,
    activeRequests' = activeRequests,
    duplicateSeen' = duplicateSeen
  }

  action RejectPeerSetup = all {
    status == Pending and not(peerSetup),
    status' = SetupError,
    localSetup' = localSetup,
    peerSetup' = peerSetup,
    activeRequests' = activeRequests,
    duplicateSeen' = duplicateSeen
  }

  action DuplicatePeerSetup = all {
    peerSetup and status.in(Set(Pending, Ready)),
    status' = SetupError,
    duplicateSeen' = true,
    localSetup' = localSetup,
    peerSetup' = peerSetup,
    activeRequests' = activeRequests
  }

  action OpenRequest = all {
    status == Ready and activeRequests < 2,
    activeRequests' = activeRequests + 1,
    status' = status,
    localSetup' = localSetup,
    peerSetup' = peerSetup,
    duplicateSeen' = duplicateSeen
  }

  action CloseRequest = all {
    activeRequests > 0,
    activeRequests' = activeRequests - 1,
    status' = status,
    localSetup' = localSetup,
    peerSetup' = peerSetup,
    duplicateSeen' = duplicateSeen
  }

  // The connection-close callback removes registered tracks and requests.
  action ConnectionClosed = all {
    status.in(Set(Pending, Ready, SetupError)),
    status' = Disconnected,
    activeRequests' = 0,
    localSetup' = localSetup,
    peerSetup' = peerSetup,
    duplicateSeen' = duplicateSeen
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
    localSetup.in(Bool) and peerSetup.in(Bool),
    activeRequests.in(0.to(2)) and duplicateSeen.in(Bool)
  }

  val ReadyRequiresBoth = status == Ready implies localSetup and peerSetup

  val DuplicateRejected = duplicateSeen implies status.in(Set(SetupError, Disconnected))

  val ClosedHasNoRequests = status == Disconnected implies activeRequests == 0
}
