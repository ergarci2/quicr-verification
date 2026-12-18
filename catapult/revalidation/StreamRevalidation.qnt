module StreamRevalidation {
  const Control: str

  type Phase = Pending | Rejected | Active | Ended
  var state: {
    phase: Phase, now: int, interval: int, capable: bool,
    lastCheck: int, failed: bool, checks: int, admissionWrites: int,
  }

  pure val minimum = 2
  pure val maximumTime = 4

  action init = {
    nondet interval = Set(-1, 0, 1, 2).oneOf()
    nondet capable = Bool.oneOf()
    state' = {
      phase: Pending, now: 0, interval: interval, capable: capable,
      lastCheck: 0, failed: false, checks: 0, admissionWrites: 0,
    }
  }

  action admit = {
    val allowed = state.interval <= 0 or (state.capable and state.interval >= minimum)
    or Control == "accept-unsupported"
    all {
      state.phase == Pending,
      state' = {
        ...state, phase: if (allowed) Active else Rejected,
        admissionWrites: if (allowed) 1 else 0,
      },
    }
  }

  action advance(acceptable: bool): bool = {
    val now = state.now + 1
    val due = state.interval > 0 and now - state.lastCheck >= state.interval
    val check = (due and Control != "skip-due") or
    (state.interval <= 0 and Control == "revalidate-without-claim")
    all {
      state.phase == Active,
      state.now < maximumTime,
      state' = {
        ...state,
        now: now,
        lastCheck: if (check) now else state.lastCheck,
        checks: state.checks + (if (check) 1 else 0),
        failed: state.failed or (check and not(acceptable)),
        phase: if (check and not(acceptable) and Control != "continue-on-failure") Ended else Active,
        admissionWrites: state.admissionWrites + (if (check and Control == "recommit-proof") 1 else 0),
      },
    }
  }

  action step = any {
    admit,
    {
      nondet acceptable = Bool.oneOf()
      advance(acceptable)
    },
  }

  val UnsupportedIntervalRejected =
    state.phase.in(Set(Active, Ended)) and state.interval > 0 implies
    (state.capable and state.interval >= minimum)

  val NoRevalidationWithoutPositiveClaim = state.interval <= 0 implies state.checks == 0

  val RevalidatesByDeadline = state.phase == Active and state.interval > 0 implies
    state.now - state.lastCheck < state.interval

  val FailedRevalidationEndsStream = state.failed implies state.phase == Ended

  val RevalidationDoesNotReadmit = state.phase.in(Set(Active, Ended)) implies state.admissionWrites == 1
}
