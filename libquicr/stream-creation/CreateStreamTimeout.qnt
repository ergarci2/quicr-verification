module CreateStreamTimeout {
  type CallState = Idle | Waiting | Failed | Returned
  type WorkState = NoWork | Queued | Registered
  type TimeoutPolicy = NoTimeout | KeepQueued | CancelQueued

  const OnTimeout: TimeoutPolicy
  pure val Assumptions = OnTimeout.in(Set(NoTimeout, KeepQueued, CancelQueued))
  assume ValidAssumptions = Assumptions

  var owned: bool
  var work: WorkState
  var call: CallState

  action init = all {
    call' = Idle,
    work' = NoWork,
    owned' = false
  }

  // An off-thread caller queues its closure and waits up to 100 ms.
  action Start = all {
    call == Idle,
    call' = Waiting,
    work' = Queued,
    owned' = owned
  }

  // The condition-variable wait may expire before the network thread runs.
  action Timeout = all {
    OnTimeout != NoTimeout,
    call == Waiting,
    work == Queued,
    call' = Failed,
    work' = if (OnTimeout == CancelQueued) NoWork else Queued,
    owned' = owned
  }

  // PqRunner invokes the closure, which inserts the stream in the connection.
  action RunQueued = all {
    work == Queued,
    work' = Registered,
    call' = call,
    owned' = owned
  }

  // The caller receives the stream only if it has not already thrown.
  action Return = all {
    call == Waiting,
    work == Registered,
    call' = Returned,
    owned' = true,
    work' = work
  }

  action step = any {
    Start,
    Timeout,
    RunQueued,
    Return
  }

  val TypeOK = and {
    work.in(Set(NoWork, Queued, Registered)),
    owned.in(Bool)
  }

  val NoFalseReturn = call == Returned implies work == Registered and owned

  // A registered stream must either still be awaited or have reached its caller.
  val NoOrphanedStream = work == Registered implies call == Waiting or (call == Returned and owned)

  // A failed caller can leave a closure for the runner to drain.
  val Terminal = call.in(Set(Failed, Returned)) and work != Queued
  temporal NoUnexpectedDeadlock = always(Terminal or enabled(step))

  // A counterexample witnesses a successful return through step.
  val ReturnUnreachable = call != Returned
}
