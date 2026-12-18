module WorkerTransportGeneration {
  const GuardGeneration: bool
  const AllowLateTransportClose: bool
  const AllowLateStreamClose: bool

  type Event = NoClose | TransportClosed (int) | StreamClosed (int)

  var state: { generation: int, connected: bool, streamId: int, streamOpen: bool, event: Event }

  action init = state' = {
    generation: 0, connected: true, streamId: 0, streamOpen: true, event: NoClose,
  }

  action DisconnectOriginal = all {
    state.generation == 0,
    state.connected,
    state' = { ...state, connected: false, streamOpen: false },
  }

  action ConnectReplacement = all {
    state.generation == 0,
    not(state.connected),
    state' = { ...state, generation: 1, connected: true },
  }

  // The worker resets its stream ID allocator during disconnect.
  action OpenReplacementStream = all {
    state.generation == 1,
    state.connected,
    not(state.streamOpen),
    state.event == NoClose,
    state' = { ...state, streamId: 0, streamOpen: true },
  }

  action ReceiveTransportClose(generation) = all {
    state.generation == 1,
    state.connected,
    state.streamOpen,
    state.event == NoClose,
    generation == state.generation or AllowLateTransportClose,
    val ignore = GuardGeneration and generation != state.generation
    state' = {
      ...state, connected: ignore, streamOpen: ignore, event: TransportClosed(generation),
    },
  }

  action ReceiveStreamClose(generation, streamId) = all {
    state.generation == 1,
    state.connected,
    state.streamOpen,
    streamId == state.streamId,
    state.event == NoClose,
    generation == state.generation or AllowLateStreamClose,
    val ignore = GuardGeneration and generation != state.generation
    state' = { ...state, streamOpen: ignore, event: StreamClosed(generation) },
  }

  action step = any {
    DisconnectOriginal,
    ConnectReplacement,
    OpenReplacementStream,
    {
      nondet generation = Set(0, 1).oneOf()
      any {
        ReceiveTransportClose(generation),
        ReceiveStreamClose(generation, 0),
      }
    },
  }

  val LateTransportClosePreservesReplacement =
    state.event == TransportClosed(0) implies (state.connected and state.streamOpen)

  val LateStreamClosePreservesReplacementStream =
    state.event == StreamClosed(0) implies state.streamOpen
}
