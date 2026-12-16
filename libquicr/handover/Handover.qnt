module Handover {
  type RedirectScope = SessionScope | RequestScope
  type RequestState = Idle | Waiting
  type Connection = OldConnection | NewConnection | NoConnection

  // Two established request handlers start on one ready source connection.
  // A GOAWAY opens one candidate. Request results can arrive in either order.
  const IgnoreScope: bool
  const Scope: RedirectScope
  const DropRejectedSource: bool
  const BindBeforeReply: bool
  const Target: int

  const PreservePendingOnSourceClose: bool

  pure val Handlers = Set(1, 2)

  pure val Assumptions = and {
    Scope.in(Set(SessionScope, RequestScope)),
    Target.in(Handlers),
    IgnoreScope.in(Bool),
    BindBeforeReply.in(Bool),
    DropRejectedSource.in(Bool),
    PreservePendingOnSourceClose.in(Bool)
  }
  assume ValidAssumptions = Assumptions

  pure val Targets = (if (Scope == SessionScope or IgnoreScope) Handlers else Set(Target))

  var state: {
    oldOpen: bool,
    candidateOpen: bool,
    started: bool,
    migrating: bool,
    candidateReady: bool,
    pending: int -> RequestState,
    defaultConn: Connection,
    rejected: int -> bool,
    accepted: int -> bool,
    binding: int -> Connection,
  }

  action init = state' = {
    started: false,
    migrating: false,
    oldOpen: true,
    candidateOpen: false,
    candidateReady: false,
    pending: Handlers.mapBy(h => Idle),
    binding: Handlers.mapBy(h => OldConnection),
    accepted: Handlers.mapBy(h => false),
    rejected: Handlers.mapBy(h => false),
    defaultConn: OldConnection,
  }

  action ReceiveGoaway = all {
    not(state.started) and state.oldOpen,
    state' = {
      ...state,
      started: true,
      migrating: true,
      candidateOpen: true,
      candidateReady: false,
    },
  }

  // CheckReady starts the selected requests only after SETUP completes.
  action CandidateSetup = all {
    (state.migrating and state.candidateOpen) and not(state.candidateReady),
    state' = {
      ...state,
      candidateReady: true,
      pending: Handlers.mapBy(h => (if (h.in(Targets) and state.binding.get(h) == OldConnection) Waiting else Idle)),
      binding: (if (BindBeforeReply)
        Handlers.mapBy(h => (if (h.in(Targets) and state.binding.get(h) == OldConnection) NewConnection else state.binding.get(h)))
      else
        state.binding),
    },
  }

  // CompleteMigration rebinds the one matching handler. For a session-wide
  // move, the last completed handler switches the default and closes the old
  // connection. Request-scoped moves leave the default on the source.
  action Approve(h) = {
    val binding = state.binding.set(h, NewConnection)
    val pending = state.pending.set(h, Idle)
    val waiting = Handlers.exists(k => pending.get(k) == Waiting)
    val oldBound = Handlers.exists(k => binding.get(k) == OldConnection)
    val switchDefault = Scope == SessionScope and not(oldBound)
    all {
      (h.in(Handlers) and state.pending.get(h) == Waiting) and state.candidateReady,
      state.binding.get(h).in(Set(OldConnection, NewConnection)),
      state' = {
        ...state,
        binding: binding,
        pending: pending,
        migrating: waiting,
        oldOpen: if (switchDefault) false else state.oldOpen,
        defaultConn: if (switchDefault) NewConnection else state.defaultConn,
        accepted: state.accepted.set(h, true),
      },
    }
  }

  action RecordFailedReply(h, provisionalBinding, finalBinding) = {
    val pending = state.pending.set(h, Idle)
    val waiting = Handlers.exists(k => pending.get(k) == Waiting)
    val newBound = Handlers.exists(k => provisionalBinding.get(k) == NewConnection)
    val keep = waiting or newBound
    state' = {
      ...state,
      binding: finalBinding,
      pending: pending,
      migrating: waiting,
      candidateOpen: keep,
      candidateReady: keep,
      rejected: state.rejected.set(h, true),
    }
  }

  // FailMigration removes the failed pending request. It closes the candidate
  // only when no request is pending and no handler has moved there.
  action Reject(h) = {
    val binding = if (DropRejectedSource) state.binding.set(h, NoConnection) else state.binding
    all {
      (h.in(Handlers) and state.pending.get(h) == Waiting) and state.candidateReady,
      RecordFailedReply(h, binding, if (state.oldOpen) binding else binding.set(h, NoConnection)),
    }
  }

  // Candidate connection failure removes its pending requests and any
  // handlers already bound to it. Ready source handlers remain registered.
  action CandidateDisconnect = all {
    state.migrating and state.candidateOpen,
    state' = {
      ...state,
      candidateOpen: false,
      candidateReady: false,
      migrating: false,
      pending: Handlers.mapBy(h => Idle),
      binding: Handlers.mapBy(h => (if (state.binding.get(h) == NewConnection or not(state.oldOpen)) NoConnection else state.binding.get(h))),
      rejected: Handlers.mapBy(h => state.rejected.get(h) or state.pending.get(h) == Waiting),
      defaultConn: (if (state.oldOpen) OldConnection else NoConnection),
    },
  }

  // When the source closes, RemoveTracksForConnectionClose preserves handlers
  // whose request IDs are still pending migration. Other handlers are removed.
  // The false setting is a deliberate guard-removal control.
  action SourceDisconnect = all {
    (state.migrating and state.candidateReady) and state.oldOpen,
    state' = {
      ...state,
      oldOpen: false,
      binding: Handlers.mapBy(h =>
        (if (state.binding.get(h) == OldConnection and (not(PreservePendingOnSourceClose) or state.pending.get(h) != Waiting))
          NoConnection
        else
          state.binding.get(h))
      ),
      defaultConn: NewConnection,
    },
  }

  action ReplyWithoutHandler(h) = all {
    h.in(Handlers) and state.pending.get(h) == Waiting,
    state.binding.get(h) == NoConnection and state.candidateReady,
    RecordFailedReply(h, state.binding, state.binding),
  }

  action Resolve(h) = any {
    Approve(h),
    Reject(h),
    ReplyWithoutHandler(h)
  }

  action step = any {
    ReceiveGoaway,
    CandidateSetup,
    CandidateDisconnect,
    SourceDisconnect,
    {
      nondet h = Handlers.oneOf()
      Resolve(h)
    }
  }

  // The liveness check assumes SETUP and request resolution eventually run
  // when their respective actions stay enabled.
  temporal SpecFairness = and {
    CandidateSetup.weakFair(state),
    Handlers.forall(h => Resolve(h).weakFair(state))
  }

  val TypeOK = and {
    state.started.in(Bool) and state.migrating.in(Bool),
    state.oldOpen.in(Bool) and state.candidateOpen.in(Bool),
    state.candidateReady.in(Bool),
    state.pending.keys() == Handlers,
    state.binding.keys() == Handlers,
    and {
      state.accepted.keys() == Handlers,
      Handlers.forall(i => state.accepted.get(i).in(Bool))
    },
    and {
      state.rejected.keys() == Handlers,
      Handlers.forall(i => state.rejected.get(i).in(Bool))
    }
  }

  val NoPrematureBinding = Handlers.forall(h => state.binding.get(h) == NewConnection implies state.accepted.get(h))

  val ScopedIsolation = Scope == RequestScope and state.oldOpen implies Handlers.exclude(Set(Target)).forall(h => state.binding.get(h) == OldConnection)

  val FailedRequestRetainsReadySource = Handlers.forall(h =>
    (state.rejected.get(h) and state.oldOpen) and not(state.accepted.get(h)) implies state.binding.get(h) == OldConnection
  )

  val NoOrphanCandidate = not(state.migrating) and state.candidateOpen implies Handlers.exists(h => state.binding.get(h) == NewConnection)

  val NoBindingToClosedConnection = Handlers.forall(h =>
    and {
      state.binding.get(h) == OldConnection implies state.oldOpen or state.pending.get(h) == Waiting,
      state.binding.get(h) == NewConnection implies state.candidateOpen
    }
  )

  val PendingHandlerRetained = Handlers.forall(h => not(state.oldOpen) and state.pending.get(h) == Waiting implies state.binding.get(h) == OldConnection)

  val DefaultAfterHandover = state.defaultConn == NewConnection implies Handlers.forall(h => state.binding.get(h) != OldConnection or state.pending.get(h) == Waiting)

  temporal EventuallySettles = leadsTo(state.started, not(state.migrating))
}
