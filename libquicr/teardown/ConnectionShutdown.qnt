module ConnectionShutdown {
  // Focused two-stream check of CloseInternal's per-stream raw-context loop.
  // One receive callback owns its stream; a weak mark is queued for the other.
  const SkippedStream: str
  const CallbackStream: str
  const SkipUnlink: bool
  const Streams: Set[str]

  pure val Assumptions = and {
    Streams.isFinite(),
    Streams.size() == 2,
    CallbackStream.in(Streams),
    SkippedStream.in(Streams),
    SkipUnlink.in(Bool)
  }
  assume ValidAssumptions = Assumptions

  type Stream = { recvPending: bool, open: bool, markPending: bool, registered: bool, raw: bool }
  var state: { streams: str -> Stream, badMark: bool, connOpen: bool, connRef: bool }

  action init = state' = {
    streams: Streams.mapBy(s => {
      recvPending: s == CallbackStream,
      open: true,
      markPending: s != CallbackStream,
      registered: true,
      raw: true
    }),
    connOpen: true,
    connRef: false,
    badMark: false
  }

  def Alive(s) = {
    val stream = state.streams.get(s)
    stream.registered or stream.recvPending
  }

  action ProcessWeakMark(s) = {
    val stream = state.streams.get(s)
    all {
      stream.markPending and state.connOpen,
      state' = {
        ...state,
        streams: state.streams.set(s, { ...stream, markPending: false, raw: stream.open or stream.raw }),
        badMark: state.badMark or (stream.open and not(stream.registered))
      }
    }
  }

  // ProcessMarkActive drains pending marks before the loop. The loop unlinks
  // every raw context before MarkClosed and the connection registry removal.
  action CloseConnection = all {
    state.connOpen,
    state' = {
      ...state,
      streams: Streams.mapBy(s => {
        val stream = state.streams.get(s)
        { ...stream, raw: SkipUnlink and s == SkippedStream and stream.raw, markPending: false, open: false }
      }),
      connOpen: false,
      connRef: true
    }
  }

  action DeliverReceive(s) = all {
    state.streams.get(s).recvPending,
    state' = { ...state, streams: state.streams.setBy(s, stream => { ...stream, recvPending: false }) }
  }

  action DropConnectionRef = all {
    not(state.connOpen) and state.connRef,
    Streams.forall(s => not(state.streams.get(s).recvPending)),
    state' = {
      ...state,
      streams: Streams.mapBy(s => { ...state.streams.get(s), registered: false }),
      connRef: false
    }
  }

  action step = any {
    {
      nondet s = Streams.oneOf()
      any { ProcessWeakMark(s), DeliverReceive(s) }
    },
    CloseConnection,
    DropConnectionRef
  }

  val TypeOK = state.streams.keys() == Streams

  val NoRawDangling = Streams.forall(s => state.streams.get(s).raw implies Alive(s))

  val NoMarkAfterRemoval = not(state.badMark)

  val OpenImpliesRegistered = Streams.forall(s => {
    val stream = state.streams.get(s)
    stream.open implies stream.registered
  })

  temporal SpecFairness = and {
    Streams.forall(s => DeliverReceive(s).weakFair(state)),
    DropConnectionRef.weakFair(state)
  }

  temporal EventualShutdownCleanup = leadsTo(not(state.connOpen), Streams.forall(s => not(state.streams.get(s).registered)))
}
