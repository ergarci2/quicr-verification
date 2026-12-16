module GoawayDeadline {
  const Scope: str
  const TimerOwner: str
  const CloseDelay: int
  pure val Requests = Set(1, 2)
  pure val Affected = if (Scope == "session") Requests else Set(1)

  var state: {
    sent: bool, now: int, open: Set[int], forced: Set[int], checked: bool, reason: str
  }

  action init = state' = { sent: false, now: 0, open: Requests, forced: Set(), checked: false, reason: "none" }

  action Send = all {
    not(state.sent),
    state' = { ...state, sent: true }
  }

  action AdvanceClock = all {
    state.sent, CloseDelay > 0, state.now < CloseDelay,
    state' = { ...state, now: state.now + 1 }
  }

  action Finish(id) = all {
    id.in(state.open),
    state' = { ...state, open: state.open.exclude(Set(id)) }
  }

  action EvaluateDeadline = {
    val forced = if (TimerOwner == "none") Set() else state.open.intersect(Affected)
    all {
      state.sent, CloseDelay > 0, state.now == CloseDelay, not(state.checked),
      state' = { ...state, open: state.open.exclude(forced), forced: forced, checked: true,
        reason: if (forced == Set()) "none" else if (Scope == "session") "GOAWAY_TIMEOUT" else "GOING_AWAY" }
    }
  }

  action step = any {
    Send, AdvanceClock, EvaluateDeadline,
    {
      nondet id = Requests.oneOf()
      Finish(id)
    }
  }

  val DeadlineClosesOutstanding = state.checked implies state.open.intersect(Affected) == Set()
  val ScopedTimer = state.forced.subseteq(Affected)
  val TimerReasonMatchesScope = state.forced != Set() implies
    state.reason == (if (Scope == "session") "GOAWAY_TIMEOUT" else "GOING_AWAY")
  val ZeroTimeoutHasNoDeadline = CloseDelay == 0 implies (not(state.checked) and state.forced == Set())

  temporal FairSpecFairness = AdvanceClock.weakFair(state) and EvaluateDeadline.weakFair(state)
  temporal DeadlineEventuallyChecked = leadsTo(state.sent and CloseDelay > 0, state.checked)
}
