module StreamCreationShutdown {
  type Caller = Idle | Waiting | TimedOut | Returned

  const CancelOnTimeout: bool
  const RejectAfterClose: bool

  var state: { open: bool, queued: bool, registered: bool, caller: Caller }

  action init = state' = { open: true, queued: false, registered: false, caller: Idle }

  action Submit = all {
    state.open,
    state.caller == Idle,
    state' = { ...state, queued: true, caller: Waiting }
  }

  action Timeout = all {
    state.caller == Waiting,
    state' = { ...state, caller: TimedOut }
  }

  // The connection can close on the network thread while a create is queued.
  action Close = all {
    state.open,
    state' = { ...state, open: false, registered: false }
  }

  action RunCreate = {
    val cancelled = CancelOnTimeout and state.caller == TimedOut
    val closed = RejectAfterClose and not(state.open)
    val created = not(cancelled or closed)
    all {
      state.queued,
      state' = {
        ...state,
        queued: false,
        registered: created,
        caller: if (created and state.caller == Waiting) Returned else state.caller
      }
    }
  }

  action step = any { Submit, Timeout, Close, RunCreate }

  val NoRegistrationAfterClose = state.registered implies state.open
  val NoOrphanedStream = state.registered implies state.caller == Returned

  temporal FairSpecFairness = RunCreate.weakFair(state) and Timeout.weakFair(state)
  temporal ShutdownSettles = leadsTo(not(state.open), and {
    not(state.queued), not(state.registered), state.caller != Waiting
  })
}
