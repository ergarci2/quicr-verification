module TransportShutdown {
  const GuardCreate: bool
  const DrainBeforeStop: bool

  pure val Connections = Set(1, 2)
  var state: {
    open: Set[int], shutdown: bool, slot: str, overflowClose: Set[int],
    create: str, receivePending: bool, notified: Set[int],
    runnerStopped: bool, notifierStopped: bool, contextFreed: bool,
    lateCreate: bool, orphanedCreate: bool
  }

  action init = state' = {
    open: Connections, shutdown: false, slot: "empty", overflowClose: Set(),
    create: "idle", receivePending: true, notified: Set(),
    runnerStopped: false, notifierStopped: false, contextFreed: false,
    lateCreate: false, orphanedCreate: false
  }

  action QueueMark = all {
    not(state.shutdown), state.slot == "empty", state.create == "idle",
    state' = { ...state, slot: "mark" }
  }

  action SubmitCreate = {
    val admitted = state.slot == "empty"
    all {
      not(state.shutdown), state.create == "idle", 1.in(state.open),
      state' = { ...state, slot: if (admitted) "create" else state.slot,
        create: if (admitted) "waiting" else "rejected" }
    }
  }

  action BeginShutdown = all {
    not(state.shutdown),
    state' = { ...state, shutdown: true, overflowClose: state.open }
  }

  action TimeoutCreate = all {
    state.create == "waiting",
    state' = { ...state, create: "timed-out" }
  }

  action RecoverClose(conn) = all {
    not(state.runnerStopped), conn.in(state.overflowClose),
    state' = { ...state, open: state.open.exclude(Set(conn)), overflowClose: state.overflowClose.exclude(Set(conn)) }
  }

  action RunSlot = {
    val closedCreate = state.slot == "create" and not(1.in(state.open))
    val timedOutCreate = state.slot == "create" and state.create == "timed-out"
    all {
      not(state.runnerStopped), state.slot != "empty", state.overflowClose == Set(),
      state' = { ...state, slot: "empty",
        create: if (state.slot == "mark" or timedOutCreate) state.create else
          if (closedCreate and GuardCreate) "closed" else "returned",
        lateCreate: state.lateCreate or (closedCreate and not(GuardCreate)),
        orphanedCreate: state.orphanedCreate or (timedOutCreate and not(GuardCreate)) }
    }
  }

  action DeliverReceive = all {
    not(state.notifierStopped), state.receivePending,
    state' = { ...state, receivePending: false }
  }

  action NotifyClose(conn) = all {
    not(state.notifierStopped), not(conn.in(state.open)), not(conn.in(state.notified)),
    conn != 2 or not(state.receivePending),
    state' = { ...state, notified: state.notified.union(Set(conn)) }
  }

  action StopRunner = all {
    state.shutdown, not(state.runnerStopped),
    not(DrainBeforeStop) or (state.open == Set() and state.slot == "empty"),
    state' = { ...state, runnerStopped: true }
  }

  action StopNotifier = all {
    state.runnerStopped, not(state.notifierStopped),
    not(DrainBeforeStop) or (state.notified == Connections and not(state.receivePending)),
    state' = { ...state, notifierStopped: true }
  }

  action FreeContext = all {
    state.notifierStopped, not(state.contextFreed),
    state' = { ...state, contextFreed: true }
  }

  action step = any {
    QueueMark, SubmitCreate, BeginShutdown, TimeoutCreate,
    {
      nondet conn = Connections.oneOf()
      any { RecoverClose(conn), NotifyClose(conn) }
    },
    RunSlot, DeliverReceive, StopRunner, StopNotifier, FreeContext
  }

  val NoCreateAfterShutdownClose = not(state.lateCreate)
  val NoOrphanedCreateAfterTimeout = not(state.orphanedCreate)
  val ContextOutlivesWork = state.contextFreed implies and {
    state.open == Set(), state.slot == "empty", state.create != "waiting",
    not(state.receivePending), state.notified == Connections
  }

  temporal FairSpecFairness = and {
    Connections.forall(c => RecoverClose(c).weakFair(state) and NotifyClose(c).weakFair(state)),
    RunSlot.weakFair(state), DeliverReceive.weakFair(state), StopRunner.weakFair(state),
    StopNotifier.weakFair(state), FreeContext.weakFair(state)
  }
  temporal ShutdownSettles = leadsTo(state.shutdown, state.contextFreed)
}
