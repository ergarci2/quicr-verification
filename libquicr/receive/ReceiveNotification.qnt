module ReceiveNotification {
  type Notification = ReceiveReady | StreamClosed

  const MaxBytes: int
  const MaxChunk: int
  const DeferClose: bool

  pure val Assumptions = and {
    MaxBytes > 0,
    MaxChunk.in(1.to(MaxBytes)),
    DeferClose.in(Bool)
  }
  assume ValidAssumptions = Assumptions

  var state: {
    pending: bool,
    buffered: int,
    delivering: bool,
    arrived: int,
    queue: List[Notification],
    delivered: int,
    turnRead: bool,
    closeDelivered: bool,
    closed: bool,
    released: bool,
  }

  action init = state' = {
    arrived: 0,
    buffered: 0,
    delivered: 0,
    queue: [],
    pending: false,
    delivering: false,
    turnRead: false,
    closed: false,
    closeDelivered: false,
    released: false,
  }

  // The network callback appends bytes, then queues one receive notification.
  action Arrive(count) = all {
    not(state.closed) and not(state.released),
    count.in(1.to(MaxChunk)),
    state.arrived + count <= MaxBytes,
    state' = {
      ...state,
      arrived: state.arrived + count,
      buffered: state.buffered + count,
      queue: (if (state.pending) state.queue else state.queue.append(ReceiveReady)),
      pending: true,
    },
  }

  action StartRecv = all {
    (state.queue.length() > 0 and state.queue.head() == ReceiveReady) and not(state.delivering),
    state' = {
      ...state,
      queue: state.queue.tail(),
      delivering: true,
      pending: false,
      turnRead: false,
    },
  }

  // One byte stands for one complete unit of work in the bounded delegate turn.
  action ConsumeOne = all {
    (state.delivering and not(state.turnRead)) and state.buffered > 0,
    state' = {
      ...state,
      buffered: state.buffered - 1,
      delivered: state.delivered + 1,
      turnRead: true,
    },
  }

  // The delegate requeues itself before the delivering flag is cleared.
  action FinishRecv = all {
    state.delivering and (state.turnRead or state.buffered == 0),
    state' = {
      ...state,
      queue: (if (state.buffered > 0 and not(state.pending)) state.queue.append(ReceiveReady) else state.queue),
      pending: (if (state.buffered > 0) true else state.pending),
      delivering: false,
      turnRead: false,
    },
  }

  action ReceiveFin = all {
    not(state.closed),
    state' = {
      ...state,
      closed: true,
      queue: state.queue.append(StreamClosed),
    },
  }

  // The single callback executor puts close behind a pending receive turn.
  action ProcessClose = all {
    (state.queue.length() > 0 and state.queue.head() == StreamClosed) and not(state.delivering),
    state' = {
      ...state,
      queue: (if (state.pending and DeferClose) state.queue.tail().append(StreamClosed) else state.queue.tail()),
      closeDelivered: (if (state.pending and DeferClose) state.closeDelivered else true),
    },
  }

  // The network sweep can run independently of callback delivery.
  action Sweep = all {
    ((state.closed and not(state.pending)) and not(state.delivering)) and not(state.released),
    state' = {
      ...state,
      released: true,
      buffered: 0,
    },
  }

  action step = any {
    {
      nondet count = 1.to(MaxChunk).oneOf()
      Arrive(count)
    },
    StartRecv,
    ConsumeOne,
    FinishRecv,
    ReceiveFin,
    ProcessClose,
    Sweep
  }

  temporal SpecFairness = and {
    StartRecv.weakFair(state),
    ConsumeOne.weakFair(state),
    FinishRecv.weakFair(state),
    ProcessClose.weakFair(state)
  }

  val TypeOK = and {
    state.arrived.in(0.to(MaxBytes)),
    state.buffered.in(0.to(MaxBytes)),
    state.delivered.in(0.to(MaxBytes)),
    state.pending.in(Bool) and state.delivering.in(Bool),
    state.turnRead.in(Bool) and state.closed.in(Bool),
    state.closeDelivered.in(Bool) and state.released.in(Bool)
  }

  val RecvCount = state.queue.select(notification => notification == ReceiveReady).length()

  val ByteAccounting = state.arrived == state.delivered + state.buffered

  val NotificationCoverage = state.buffered > 0 and not(state.delivering) implies state.pending

  val AtMostOnePending = RecvCount <= 1 and (state.pending iff RecvCount > 0)

  val SafeReclaim = state.released implies ((state.closed and not(state.pending)) and not(state.delivering)) and state.buffered == 0

  val CloseAfterData = state.closeDelivered implies state.delivered == state.arrived

  temporal EventualClose = always(state.closed implies eventually(state.closeDelivered))
}
