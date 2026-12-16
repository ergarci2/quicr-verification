module CreateStreamTimeout {
  type CallState = Idle | Waiting | Failed | Returned

  const AllowTimeout: bool
  const CancelQueuedOnTimeout: bool

  pure val Assumptions = AllowTimeout.in(Bool) and CancelQueuedOnTimeout.in(Bool)
  assume ValidAssumptions = Assumptions

  var owned: bool
  var queued: bool
  var call: CallState
  var registered: bool

  action init = all {
    call' = Idle,
    queued' = false,
    registered' = false,
    owned' = false
  }

  // An off-thread caller queues its closure and waits up to 100 ms.
  action Start = all {
    call == Idle,
    call' = Waiting,
    queued' = true,
    registered' = registered,
    owned' = owned
  }

  // The condition-variable wait may expire before the network thread runs.
  action Timeout = all {
    AllowTimeout,
    call == Waiting,
    not(registered),
    call' = Failed,
    queued' = (if (CancelQueuedOnTimeout) false else queued),
    registered' = registered,
    owned' = owned
  }

  // PqRunner invokes the closure, which inserts the stream in the connection.
  action RunQueued = all {
    queued,
    queued' = false,
    registered' = true,
    call' = call,
    owned' = owned
  }

  // The caller receives the stream only if it has not already thrown.
  action Return = all {
    call == Waiting,
    registered,
    call' = Returned,
    owned' = true,
    queued' = queued,
    registered' = registered
  }

  action step = any {
    Start,
    Timeout,
    RunQueued,
    Return
  }

  val TypeOK = and {
    queued.in(Bool),
    registered.in(Bool),
    owned.in(Bool)
  }

  val NoFalseReturn = call == Returned implies registered and owned

  // A registered stream must either still be awaited or have reached its caller.
  val NoOrphanedStream = registered implies call == Waiting or call == Returned and owned

  // A failed caller can leave a closure for the runner to drain.
  val Terminal = call.in(Set(Failed, Returned)) and not(queued)
  temporal NoUnexpectedDeadlock = always(Terminal or enabled(step))

  // A counterexample witnesses a successful return through step.
  val ReturnUnreachable = call != Returned
}
