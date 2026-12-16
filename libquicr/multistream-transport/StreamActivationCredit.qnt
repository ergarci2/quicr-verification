module StreamActivationCredit {
  const RecoverOverflow: bool
  const AllowHighCreditGrant: bool

  pure val Streams = Set(1, 2)

  var state: {
    submitted: Set[int], marked: Set[int], recovery: Set[int],
    active: Set[int], sent: Set[int], credited: Set[int], connLimit: int
  }

  action init = state' = {
    submitted: Set(), marked: Set(), recovery: Set(), active: Set(), sent: Set(),
    credited: Set(2), connLimit: 1
  }

  // One mark fits. The source evicts the old mark. The proposal keeps it and
  // records the new stream for the pending-work scan.
  action Enqueue(s) = {
    val keepMark = RecoverOverflow and state.marked != Set()
    all {
      s.in(Streams.exclude(state.submitted)),
      state' = {
        ...state,
        submitted: state.submitted.union(Set(s)),
        marked: if (keepMark) state.marked else Set(s),
        recovery: if (keepMark) state.recovery.union(Set(s)) else state.recovery
      }
    }
  }

  action DrainMark = all {
    state.marked != Set(),
    state' = { ...state, active: state.active.union(state.marked), marked: Set() }
  }

  action RecoverMarks = all {
    state.recovery != Set(),
    state' = { ...state, active: state.active.union(state.recovery), recovery: Set() }
  }

  action GrantHighCredit = all {
    AllowHighCreditGrant,
    not(1.in(state.credited)),
    state' = { ...state, credited: state.credited.union(Set(1)) }
  }

  action GrantConnectionCredit = all {
    state.connLimit == 1,
    state' = { ...state, connLimit: 2 }
  }

  val Eligible = state.active.intersect(state.credited)

  action Send = {
    val chosen = if (1.in(Eligible)) 1 else 2
    all {
      chosen.in(Eligible),
      state.sent.size() < state.connLimit,
      state' = { ...state, active: state.active.exclude(Set(chosen)), sent: state.sent.union(Set(chosen)) }
    }
  }

  action step = any {
    Enqueue(1), Enqueue(2), DrainMark, RecoverMarks, GrantHighCredit, GrantConnectionCredit, Send
  }

  val PendingWorkReachable = state.submitted.exclude(state.sent).subseteq(
    state.marked.union(state.recovery).union(state.active)
  )
  val NoCreditOverspend = state.sent.size() <= state.connLimit and state.sent.subseteq(state.credited)

  temporal FairSpecFairness = and {
    Enqueue(1).weakFair(state), Enqueue(2).weakFair(state),
    DrainMark.weakFair(state), RecoverMarks.weakFair(state),
    GrantHighCredit.weakFair(state), GrantConnectionCredit.weakFair(state), Send.weakFair(state)
  }
  temporal BothEventuallySent = eventually(state.sent == Streams)
  temporal LowEventuallySent = eventually(2.in(state.sent))
}
