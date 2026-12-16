module RawStreamTeardown {
  // Raw-QUIC teardown at the revisions in source-lock.json.
  // Each stream is bidirectional. All actions on the picoquic/network thread
  // are atomic at a source-level call boundary; the callback worker may run
  // between those calls. The map, temporary erase handle, and queued callback
  // handles are deliberately separate owners of the stream object.
  const HoldCallbacks: bool
  const GuardNotify: bool
  const Streams: Set[str]
  const GuardMark: bool

  const DeferClose: bool
  const EarlyErase: bool
  const UnlinkOnErase: bool

  pure val Assumptions = and {
    Streams != Set(),
    Streams.isFinite(),
    HoldCallbacks.in(Bool),
    GuardNotify.in(Bool),
    GuardMark.in(Bool),
    UnlinkOnErase.in(Bool),
    EarlyErase.in(Bool),
    DeferClose.in(Bool)
  }
  assume ValidAssumptions = Assumptions

  var connRef: bool
  var st: str -> {
    registered: bool,
    open: bool,
    raw: bool,
    retired: bool,
    txClosed: bool,
    rxClosed: bool,
    rxActive: bool,
    rxReleased: bool,
    dataSeen: bool,
    peerStopSeen: bool,
    recvPending: bool,
    recvDelivering: bool,
    closePending: int,
    closeDelivered: int,
    needsErase: bool,
    eraseHold: bool,
    markPending: bool,
    markQueuedEver: bool,
    badCallback: bool,
    badMark: bool,
    badCloseOrder: bool
  }
  var connOpen: bool

  val stateVars = (st, connOpen, connRef)

  pure val InitialStream = {
    registered: true,
    open: true,
    raw: false,
    retired: false,
    txClosed: false,
    rxClosed: false,
    rxActive: false,
    rxReleased: false,
    dataSeen: false,
    peerStopSeen: false,
    recvPending: false,
    recvDelivering: false,
    closePending: 0,
    closeDelivered: 0,
    needsErase: false,
    eraseHold: false,
    markPending: false,
    markQueuedEver: false,
    badCallback: false,
    badMark: false,
    badCloseOrder: false
  }

  action init = all {
    st' = Streams.mapBy(s => InitialStream),
    connOpen' = true,
    connRef' = false
  }

  def FullClosed(s) = st.get(s).txClosed and st.get(s).rxClosed

  // An event handler calls EraseStreamState before the network thread can
  // process another picoquic event, mark, sweep, or connection close.
  val NetworkReady = Streams.forall(s => not(st.get(s).needsErase) and not(st.get(s).eraseHold))

  // A weak mark-queue entry is not an owner. Both callback lambdas capture
  // shared_ptr<PicoQuicStream>; dropping either capture is a negative control.
  def Alive(s) = or {
    st.get(s).registered or st.get(s).eraseHold,
    and {
      HoldCallbacks,
      (st.get(s).recvPending or st.get(s).recvDelivering) or st.get(s).closePending > 0
    }
  }

  // The network thread receives bytes, adopts the stream if necessary, and
  // queues one deduplicated receive notification.
  action PeerData(s) = all {
    ((NetworkReady and connOpen) and st.get(s).registered) and st.get(s).open,
    not(st.get(s).dataSeen) and not(st.get(s).rxClosed),
    st' = st.setBy(s, old => {
      ...old,
      dataSeen: true,
      rxActive: true,
      raw: true,
      recvPending: true
    }),
    connOpen' = connOpen,
    connRef' = connRef
  }

  // A FIN carrying data queues the receive callback before clearing picoquic's
  // context, marking RX closed, and queuing the close callback.
  action PeerFin(s) = all {
    ((NetworkReady and connOpen) and st.get(s).registered) and st.get(s).open,
    not(st.get(s).rxClosed),
    st' = st.setBy(s, old => {
      ...old,
      rxActive: true,
      recvPending: true,
      raw: false,
      rxClosed: true,
      closePending: old.closePending + 1,
      needsErase: st.get(s).txClosed
    }),
    connOpen' = connOpen,
    connRef' = connRef
  }

  // OnRecvStreamBytes returns on empty payload. An already registered stream
  // still receives FIN closure, without creating a new receive notification.
  action PeerFinEmpty(s) = all {
    ((NetworkReady and connOpen) and st.get(s).registered) and st.get(s).open,
    not(st.get(s).rxClosed),
    st' = st.setBy(s, old => {
      ...old,
      raw: false,
      rxClosed: true,
      closePending: old.closePending + 1,
      needsErase: st.get(s).txClosed
    }),
    connOpen' = connOpen,
    connRef' = connRef
  }

  // RESET only clears the raw context when both directions have closed.
  action PeerReset(s) = all {
    ((NetworkReady and connOpen) and st.get(s).registered) and st.get(s).open,
    not(st.get(s).rxClosed),
    st' = st.setBy(s, old => {
      ...old,
      rxClosed: true,
      raw: (if (st.get(s).txClosed) false else old.raw),
      closePending: old.closePending + 1,
      needsErase: st.get(s).txClosed
    }),
    connOpen' = connOpen,
    connRef' = connRef
  }

  // STOP_SENDING closes TX and queues a close callback, but leaves RX alone.
  action PeerStopSending(s) = all {
    ((NetworkReady and connOpen) and st.get(s).registered) and st.get(s).open,
    not(st.get(s).peerStopSeen),
    st' = st.setBy(s, old => {
      ...old,
      peerStopSeen: true,
      txClosed: true,
      closePending: old.closePending + 1,
      needsErase: st.get(s).rxClosed
    }),
    connOpen' = connOpen,
    connRef' = connRef
  }

  action LocalFin(s) = all {
    ((NetworkReady and connOpen) and st.get(s).registered) and st.get(s).open,
    not(st.get(s).txClosed),
    st' = st.setBy(s, old => {
      ...old,
      txClosed: true,
      needsErase: st.get(s).rxClosed
    }),
    connOpen' = connOpen,
    connRef' = connRef
  }

  // Local reset and cancel both clear the raw context and close TX.
  // In libquicr, cancel also sends STOP_SENDING before the reset.
  action LocalReset(s) = all {
    ((NetworkReady and connOpen) and st.get(s).registered) and st.get(s).open,
    not(st.get(s).txClosed),
    st' = st.setBy(s, old => {
      ...old,
      txClosed: true,
      raw: false,
      needsErase: st.get(s).rxClosed
    }),
    connOpen' = connOpen,
    connRef' = connRef
  }

  // Picoquic's stream_released callback promises it has retired the raw
  // context before RemoveStream. It can precede closure of both directions.
  action PicoquicReleased(s) = all {
    ((NetworkReady and connOpen) and st.get(s).registered) and st.get(s).raw,
    not(st.get(s).needsErase),
    st' = st.setBy(s, old => {
      ...old,
      retired: true,
      raw: false,
      registered: false,
      open: false
    }),
    connOpen' = connOpen,
    connRef' = connRef
  }

  // RemoveStream marks open=false while its returned shared_ptr is still held.
  // In the source this is called synchronously from the full-close handler.
  action BeginErase(s) = all {
    connOpen and st.get(s).registered,
    Streams.forall(t => not(st.get(t).eraseHold)),
    st.get(s).needsErase or (NetworkReady and EarlyErase) and st.get(s).rxClosed,
    st' = st.setBy(s, old => {
      ...old,
      registered: false,
      open: false,
      needsErase: false,
      eraseHold: true
    }),
    connOpen' = connOpen,
    connRef' = connRef
  }

  action UnlinkErase(s) = all {
    (st.get(s).eraseHold and st.get(s).raw) and UnlinkOnErase,
    st' = st.setBy(s, old => { ...old, raw: false }),
    connOpen' = connOpen,
    connRef' = connRef
  }

  action DropEraseHandle(s) = all {
    st.get(s).eraseHold,
    not(UnlinkOnErase) or not(st.get(s).raw),
    st' = st.setBy(s, old => { ...old, eraseHold: false }),
    connOpen' = connOpen,
    connRef' = connRef
  }

  // The callback worker transfers the receive reference from queued to
  // delivering without a gap; it may requeue while delivering in the source.
  // This finite model permits one pre-FIN data event and one FIN event, but
  // omits an unbounded delegate-triggered requeue loop.
  action BeginReceiveCallback(s) = all {
    st.get(s).recvPending and not(st.get(s).recvDelivering),
    st' = st.setBy(s, old => {
      ...old,
      recvPending: false,
      recvDelivering: true,
      badCallback: old.badCallback or not(Alive(s))
    }),
    connOpen' = connOpen,
    connRef' = connRef
  }

  action FinishReceiveCallback(s) = all {
    st.get(s).recvDelivering,
    st' = st.setBy(s, old => { ...old, recvDelivering: false }),
    connOpen' = connOpen,
    connRef' = connRef
  }

  // OnStreamClosed requeues itself behind a pending read. The single callback
  // worker also cannot deliver another queued callback during a receive call.
  action DeliverCloseCallback(s) = all {
    st.get(s).closePending > 0,
    (if (DeferClose) not(st.get(s).recvPending) and not(st.get(s).recvDelivering) else true),
    st' = st.setBy(s, old => {
      ...old,
      closePending: old.closePending - 1,
      closeDelivered: old.closeDelivered + 1,
      badCallback: old.badCallback or not(Alive(s)),
      badCloseOrder: (old.badCloseOrder or st.get(s).recvPending) or st.get(s).recvDelivering
    }),
    connOpen' = connOpen,
    connRef' = connRef
  }

  // RemoveClosedStreams only clears RX bytes on a still-sending stream once
  // both receive-notification flags are clear. Full closure calls Erase first
  // on the same network thread, so the reachable sweep branch is RX release.
  action SweepClosedRx(s) = all {
    (NetworkReady and connOpen) and st.get(s).registered,
    st.get(s).rxActive and st.get(s).rxClosed,
    not(st.get(s).needsErase) and not(st.get(s).txClosed),
    (if (GuardNotify) not(st.get(s).recvPending) and not(st.get(s).recvDelivering) else true),
    st' = st.setBy(s, old => {
      ...old,
      rxActive: false,
      rxReleased: true
    }),
    connOpen' = connOpen,
    connRef' = connRef
  }

  action QueueMark(s) = all {
    (connOpen and st.get(s).registered) and st.get(s).open,
    not(st.get(s).markQueuedEver),
    st' = st.setBy(s, old => {
      ...old,
      markPending: true,
      markQueuedEver: true
    }),
    connOpen' = connOpen,
    connRef' = connRef
  }

  // ProcessMarkActive's queue contains weak references. A surviving callback
  // handle can make a removed stream lockable; IsOpen must still be checked.
  action ProcessMark(s) = all {
    (NetworkReady and connOpen) and st.get(s).markPending,
    st' = st.setBy(s, old => {
      ...old,
      markPending: false,
      raw: (if (Alive(s) and (st.get(s).open or not(GuardMark))) true else old.raw),
      badMark: old.badMark or (Alive(s) and not(GuardMark)) and not(st.get(s).open)
    }),
    connOpen' = connOpen,
    connRef' = connRef
  }

  // CloseInternal drains pending marks, unlinks every mapped raw context,
  // marks mapped streams closed, then removes the connection from the registry.
  // It cannot interleave with EraseStreamState on the same network thread.
  def CloseStreamRecord(s) = { ...st.get(s), markPending: false, raw: (if (st.get(s).registered) false else st.get(s).raw), open: (if (st.get(s).registered) false else st.get(s).open), needsErase: false }

  action CloseConnection = all {
    NetworkReady and connOpen,
    st' = Streams.mapBy(s => CloseStreamRecord(s)),
    connOpen' = false,
    connRef' = true
  }

  // The connection's last owning handle may go away after queued callbacks.
  // This is the explicit environment assumption used by the liveness check.
  action DropConnectionRef = all {
    not(connOpen) and connRef,
    Streams.forall(s =>
      and {
        (not(st.get(s).recvPending) and not(st.get(s).recvDelivering)) and st.get(s).closePending == 0,
        not(st.get(s).eraseHold)
      }
    ),
    st' = Streams.mapBy(s => { ...st.get(s), registered: false, open: false }),
    connRef' = false,
    connOpen' = connOpen
  }

  action step = any {
    {
      nondet s = Streams.oneOf()
      any {
        PeerData(s),
        PeerFin(s),
        PeerFinEmpty(s),
        PeerReset(s),
        PeerStopSending(s),
        LocalFin(s),
        LocalReset(s),
        PicoquicReleased(s),
        BeginErase(s),
        UnlinkErase(s),
        DropEraseHandle(s),
        BeginReceiveCallback(s),
        FinishReceiveCallback(s),
        DeliverCloseCallback(s),
        SweepClosedRx(s),
        QueueMark(s),
        ProcessMark(s)
      }
    },
    CloseConnection,
    DropConnectionRef
  }

  val TypeOK = and {
    st.keys() == Streams,
    Streams.forall(s => {
      val stream = st.get(s)
      stream.closePending.in(0.to(2)) and stream.closeDelivered.in(0.to(2))
    })
  }

  val NoRawDangling = Streams.forall(s => st.get(s).raw implies Alive(s))

  val NoPrematureRemoval = Streams.forall(s =>
    not(st.get(s).registered) implies (FullClosed(s) or st.get(s).retired) or not(connOpen)
  )

  val NoMarkAfterRemoval = Streams.forall(s => not(st.get(s).badMark))

  val NoCallbackAfterFree = Streams.forall(s => not(st.get(s).badCallback))

  val NoRxBufferClearInFlight = Streams.forall(s =>
    st.get(s).rxReleased implies not(st.get(s).recvPending) and not(st.get(s).recvDelivering)
  )

  val NoCloseBeforeRecv = Streams.forall(s => not(st.get(s).badCloseOrder))

  val OpenImpliesRegistered = Streams.forall(s => st.get(s).open implies st.get(s).registered)

  // All external close events are optional. Once both directions have closed,
  // or connection shutdown has started, fair local work eventually drops the
  // map entry. Fair callback draining and final connection-ref release are
  // explicit assumptions, not guarantees from a stopped callback worker.
  temporal FairWork = and {
    Streams.forall(s => and {
      BeginErase(s).weakFair(stateVars),
      UnlinkErase(s).weakFair(stateVars),
      DropEraseHandle(s).weakFair(stateVars),
      BeginReceiveCallback(s).weakFair(stateVars),
      FinishReceiveCallback(s).weakFair(stateVars),
      DeliverCloseCallback(s).weakFair(stateVars)
    }),
    DropConnectionRef.weakFair(stateVars)
  }

  temporal SpecFairness = FairWork

  temporal EventualFullCloseCleanup = Streams.forall(s => leadsTo(FullClosed(s), not(st.get(s).registered)))

  temporal EventualConnectionCleanup = leadsTo(not(connOpen), Streams.forall(s => not(st.get(s).registered)))
}
