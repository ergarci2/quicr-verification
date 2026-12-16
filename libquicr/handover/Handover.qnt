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

  var oldOpen: bool
  var candidateOpen: bool
  var started: bool
  var migrating: bool
  var candidateReady: bool

  var pending: int -> RequestState
  var defaultConn: Connection
  var rejected: int -> bool
  var accepted: int -> bool
  var binding: int -> Connection

  val stateVars = (started, migrating, oldOpen, candidateOpen, candidateReady, pending, binding, accepted, rejected, defaultConn)

  action init = all {
    started' = false,
    migrating' = false,
    oldOpen' = true,
    candidateOpen' = false,
    candidateReady' = false,
    pending' = Handlers.mapBy(h => Idle),
    binding' = Handlers.mapBy(h => OldConnection),
    accepted' = Handlers.mapBy(h => false),
    rejected' = Handlers.mapBy(h => false),
    defaultConn' = OldConnection
  }

  action ReceiveGoaway = all {
    not(started) and oldOpen,
    started' = true,
    migrating' = true,
    candidateOpen' = true,
    candidateReady' = false,
    oldOpen' = oldOpen,
    pending' = pending,
    binding' = binding,
    accepted' = accepted,
    rejected' = rejected,
    defaultConn' = defaultConn
  }

  // CheckReady starts the selected requests only after SETUP completes.
  action CandidateSetup = all {
    (migrating and candidateOpen) and not(candidateReady),
    candidateReady' = true,
    pending' = Handlers.mapBy(h => (if (h.in(Targets) and binding.get(h) == OldConnection) Waiting else Idle)),
    binding' = (if (BindBeforeReply)
      Handlers.mapBy(h => (if (h.in(Targets) and binding.get(h) == OldConnection) NewConnection else binding.get(h)))
    else
      binding),
    started' = started,
    migrating' = migrating,
    oldOpen' = oldOpen,
    candidateOpen' = candidateOpen,
    accepted' = accepted,
    rejected' = rejected,
    defaultConn' = defaultConn
  }

  // CompleteMigration rebinds the one matching handler. For a session-wide
  // move, the last completed handler switches the default and closes the old
  // connection. Request-scoped moves leave the default on the source.
  action Approve(h) = all {
    (h.in(Handlers) and pending.get(h) == Waiting) and candidateReady,
    binding.get(h).in(Set(OldConnection, NewConnection)),
    {
      val b = binding.set(h, NewConnection)
      val p = pending.set(h, Idle)
      val waiting = Handlers.exists(k => p.get(k) == Waiting)
      val oldBound = Handlers.exists(k => b.get(k) == OldConnection)
      all {
        binding' = b,
        pending' = p,
        migrating' = waiting,
        oldOpen' = (if (Scope == SessionScope and not(oldBound)) false else oldOpen),
        defaultConn' = (if (Scope == SessionScope and not(oldBound)) NewConnection else defaultConn)
      }
    },
    accepted' = accepted.set(h, true),
    started' = started,
    candidateOpen' = candidateOpen,
    candidateReady' = candidateReady,
    rejected' = rejected
  }

  // FailMigration removes the failed pending request. It closes the candidate
  // only when no request is pending and no handler has moved there.
  action Reject(h) = all {
    (h.in(Handlers) and pending.get(h) == Waiting) and candidateReady,
    {
      val b = (if (DropRejectedSource) binding.set(h, NoConnection) else binding)
      val p = pending.set(h, Idle)
      val waiting = Handlers.exists(k => p.get(k) == Waiting)
      val newBound = Handlers.exists(k => b.get(k) == NewConnection)
      val keep = waiting or newBound
      all {
        binding' = (if (oldOpen) b else b.set(h, NoConnection)),
        pending' = p,
        migrating' = waiting,
        candidateOpen' = keep,
        candidateReady' = keep
      }
    },
    rejected' = rejected.set(h, true),
    started' = started,
    oldOpen' = oldOpen,
    accepted' = accepted,
    defaultConn' = defaultConn
  }

  // Candidate connection failure removes its pending requests and any
  // handlers already bound to it. Ready source handlers remain registered.
  action CandidateDisconnect = all {
    migrating and candidateOpen,
    candidateOpen' = false,
    candidateReady' = false,
    migrating' = false,
    pending' = Handlers.mapBy(h => Idle),
    binding' = Handlers.mapBy(h => (if (binding.get(h) == NewConnection or not(oldOpen)) NoConnection else binding.get(h))),
    rejected' = Handlers.mapBy(h => rejected.get(h) or pending.get(h) == Waiting),
    defaultConn' = (if (oldOpen) OldConnection else NoConnection),
    started' = started,
    oldOpen' = oldOpen,
    accepted' = accepted
  }

  // When the source closes, RemoveTracksForConnectionClose preserves handlers
  // whose request IDs are still pending migration. Other handlers are removed.
  // The false setting is a deliberate guard-removal control.
  action SourceDisconnect = all {
    (migrating and candidateReady) and oldOpen,
    oldOpen' = false,
    binding' = Handlers.mapBy(h =>
      (if (binding.get(h) == OldConnection and (not(PreservePendingOnSourceClose) or pending.get(h) != Waiting))
        NoConnection
      else
        binding.get(h))
    ),
    defaultConn' = NewConnection,
    started' = started,
    migrating' = migrating,
    candidateOpen' = candidateOpen,
    candidateReady' = candidateReady,
    pending' = pending,
    accepted' = accepted,
    rejected' = rejected
  }

  action ReplyWithoutHandler(h) = all {
    h.in(Handlers) and pending.get(h) == Waiting,
    binding.get(h) == NoConnection and candidateReady,
    {
      val p = pending.set(h, Idle)
      val waiting = Handlers.exists(k => p.get(k) == Waiting)
      val newBound = Handlers.exists(k => binding.get(k) == NewConnection)
      val keep = waiting or newBound
      all {
        pending' = p,
        migrating' = waiting,
        candidateOpen' = keep,
        candidateReady' = keep
      }
    },
    rejected' = rejected.set(h, true),
    started' = started,
    oldOpen' = oldOpen,
    binding' = binding,
    accepted' = accepted,
    defaultConn' = defaultConn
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
    CandidateSetup.weakFair(stateVars),
    Handlers.forall(h => Resolve(h).weakFair(stateVars))
  }

  val TypeOK = and {
    started.in(Bool) and migrating.in(Bool),
    oldOpen.in(Bool) and candidateOpen.in(Bool),
    candidateReady.in(Bool),
    pending.keys() == Handlers,
    binding.keys() == Handlers,
    and {
      accepted.keys() == Handlers,
      Handlers.forall(i => accepted.get(i).in(Bool))
    },
    and {
      rejected.keys() == Handlers,
      Handlers.forall(i => rejected.get(i).in(Bool))
    }
  }

  val NoPrematureBinding = Handlers.forall(h => binding.get(h) == NewConnection implies accepted.get(h))

  val ScopedIsolation = Scope == RequestScope and oldOpen implies Handlers.exclude(Set(Target)).forall(h => binding.get(h) == OldConnection)

  val FailedRequestRetainsReadySource = Handlers.forall(h =>
    (rejected.get(h) and oldOpen) and not(accepted.get(h)) implies binding.get(h) == OldConnection
  )

  val NoOrphanCandidate = not(migrating) and candidateOpen implies Handlers.exists(h => binding.get(h) == NewConnection)

  val NoBindingToClosedConnection = Handlers.forall(h =>
    and {
      binding.get(h) == OldConnection implies oldOpen or pending.get(h) == Waiting,
      binding.get(h) == NewConnection implies candidateOpen
    }
  )

  val PendingHandlerRetained = Handlers.forall(h => not(oldOpen) and pending.get(h) == Waiting implies binding.get(h) == OldConnection)

  val DefaultAfterHandover = defaultConn == NewConnection implies Handlers.forall(h => binding.get(h) != OldConnection or pending.get(h) == Waiting)

  temporal EventuallySettles = leadsTo(started, not(migrating))
}
