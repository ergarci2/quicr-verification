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

  var pending: bool
  var buffered: int
  var delivering: bool
  var arrived: int
  var queue: List[Notification]
  var delivered: int

  var turnRead: bool
  var closeDelivered: bool
  var closed: bool
  var released: bool

  val stateVars = (arrived, buffered, delivered, queue, pending, delivering, turnRead, closed, closeDelivered, released)

  action init = all {
    arrived' = 0,
    buffered' = 0,
    delivered' = 0,
    queue' = [],
    pending' = false,
    delivering' = false,
    turnRead' = false,
    closed' = false,
    closeDelivered' = false,
    released' = false
  }

  // The network callback appends bytes, then queues one receive notification.
  action Arrive(count) = all {
    not(closed) and not(released),
    count.in(1.to(MaxChunk)),
    arrived + count <= MaxBytes,
    arrived' = arrived + count,
    buffered' = buffered + count,
    queue' = (if (pending) queue else queue.append(ReceiveReady)),
    pending' = true,
    delivered' = delivered,
    delivering' = delivering,
    turnRead' = turnRead,
    closed' = closed,
    closeDelivered' = closeDelivered,
    released' = released
  }

  action StartRecv = all {
    (queue.length() > 0 and queue.head() == ReceiveReady) and not(delivering),
    queue' = queue.tail(),
    delivering' = true,
    pending' = false,
    turnRead' = false,
    arrived' = arrived,
    buffered' = buffered,
    delivered' = delivered,
    closed' = closed,
    closeDelivered' = closeDelivered,
    released' = released
  }

  // One byte stands for one complete unit of work in the bounded delegate turn.
  action ConsumeOne = all {
    (delivering and not(turnRead)) and buffered > 0,
    buffered' = buffered - 1,
    delivered' = delivered + 1,
    turnRead' = true,
    arrived' = arrived,
    queue' = queue,
    pending' = pending,
    delivering' = delivering,
    closed' = closed,
    closeDelivered' = closeDelivered,
    released' = released
  }

  // The delegate requeues itself before the delivering flag is cleared.
  action FinishRecv = all {
    delivering and (turnRead or buffered == 0),
    queue' = (if (buffered > 0 and not(pending)) queue.append(ReceiveReady) else queue),
    pending' = (if (buffered > 0) true else pending),
    delivering' = false,
    turnRead' = false,
    arrived' = arrived,
    buffered' = buffered,
    delivered' = delivered,
    closed' = closed,
    closeDelivered' = closeDelivered,
    released' = released
  }

  action ReceiveFin = all {
    not(closed),
    closed' = true,
    queue' = queue.append(StreamClosed),
    arrived' = arrived,
    buffered' = buffered,
    delivered' = delivered,
    pending' = pending,
    delivering' = delivering,
    turnRead' = turnRead,
    closeDelivered' = closeDelivered,
    released' = released
  }

  // The single callback executor puts close behind a pending receive turn.
  action ProcessClose = all {
    (queue.length() > 0 and queue.head() == StreamClosed) and not(delivering),
    queue' = (if (pending and DeferClose) queue.tail().append(StreamClosed) else queue.tail()),
    closeDelivered' = (if (pending and DeferClose) closeDelivered else true),
    arrived' = arrived,
    buffered' = buffered,
    delivered' = delivered,
    pending' = pending,
    delivering' = delivering,
    turnRead' = turnRead,
    closed' = closed,
    released' = released
  }

  // The network sweep can run independently of callback delivery.
  action Sweep = all {
    ((closed and not(pending)) and not(delivering)) and not(released),
    released' = true,
    buffered' = 0,
    arrived' = arrived,
    delivered' = delivered,
    queue' = queue,
    pending' = pending,
    delivering' = delivering,
    turnRead' = turnRead,
    closeDelivered' = closeDelivered,
    closed' = closed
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
    StartRecv.weakFair(stateVars),
    ConsumeOne.weakFair(stateVars),
    FinishRecv.weakFair(stateVars),
    ProcessClose.weakFair(stateVars)
  }

  val TypeOK = and {
    arrived.in(0.to(MaxBytes)),
    buffered.in(0.to(MaxBytes)),
    delivered.in(0.to(MaxBytes)),
    pending.in(Bool) and delivering.in(Bool),
    turnRead.in(Bool) and closed.in(Bool),
    closeDelivered.in(Bool) and released.in(Bool)
  }

  val RecvQueued = 1.to(queue.length()).exists(i => queue[i - 1] == ReceiveReady)

  val RecvCount = 1.to(queue.length()).filter(i => queue[i - 1] == ReceiveReady).size()

  val ByteAccounting = arrived == delivered + buffered

  val NotificationCoverage = buffered > 0 and not(delivering) implies pending

  val AtMostOnePending = RecvCount <= 1 and (pending iff RecvQueued)

  val SafeReclaim = released implies ((closed and not(pending)) and not(delivering)) and buffered == 0

  val CloseAfterData = closeDelivered implies delivered == arrived

  temporal EventualClose = always(closed implies eventually(closeDelivered))
}
