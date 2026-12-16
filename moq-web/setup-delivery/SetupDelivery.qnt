module SetupDelivery {
  const BufferBeforeListener: bool

  // Connecting lasts until the caller resumes after await transport.connect().
  type Phase = Connecting | Connected | Listening | Waiting | Ready | TimedOut
  type PeerSetup = Unseen | Buffered | Delivered | Dropped
  type State = { phase: Phase, peerSetup: PeerSetup }
  var state: State

  action init = state' = { phase: Connecting, peerSetup: Unseen }

  action ConnectReturned = all {
    state.phase == Connecting,
    state' = { ...state, phase: Connected },
  }

  action RegisterListener = all {
    state.phase == Connected,
    state' = {
      phase: Listening,
      peerSetup: if (state.peerSetup == Buffered) Delivered else state.peerSetup,
    },
  }

  action SendLocalSetup = all {
    state.phase == Listening,
    state' = {
      ...state,
      phase: if (state.peerSetup == Delivered) Ready else Waiting,
    },
  }

  action ReceivePeerSetup = all {
    state.phase != TimedOut,
    state.peerSetup == Unseen,
    val deliver = state.phase == Listening or state.phase == Waiting
    state' = {
      phase: if (state.phase == Waiting) Ready else state.phase,
      peerSetup: if (deliver) Delivered else if (BufferBeforeListener) Buffered else Dropped,
    },
  }

  action Deadline = all {
    state.phase == Waiting,
    state' = { ...state, phase: TimedOut },
  }

  action step = any {
    ConnectReturned,
    RegisterListener,
    SendLocalSetup,
    ReceivePeerSetup,
    Deadline,
  }

  val ReceivedSetupDoesNotTimeOut =
    state.phase == TimedOut implies state.peerSetup == Unseen
}
