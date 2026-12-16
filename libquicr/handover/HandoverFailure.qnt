module HandoverFailure {
  const KeepBeforeSetup: bool
  const CheckCandidate: bool
  const DeduplicateReplay: bool
  const FillMissingLocations: bool

  pure val Candidates = Set(1, 2)
  pure val Locations = Set(0, 1)
  var state: {
    sourceOpen: bool, candidate: int, open: Set[int], ready: Set[int], waiting: Set[int],
    binding: int, status: str, delivered: Set[int], replaySeen: Set[int],
    badReply: bool, lostIntent: bool, duplicate: bool, resumeFrom: int, deliveryComplete: bool
  }

  action init = state' = {
    sourceOpen: true, candidate: 0, open: Set(), ready: Set(), waiting: Set(),
    binding: 0, status: "source", delivered: Set(), replaySeen: Set(),
    badReply: false, lostIntent: false, duplicate: false, resumeFrom: 0, deliveryComplete: false
  }

  action Redirect = {
    val candidateId = state.candidate + 1
    val serving = state.open.intersect(Set(state.binding))
    all {
      state.candidate < 2, state.status != "failed",
      state' = { ...state, candidate: candidateId, open: serving.union(Set(candidateId)),
        ready: serving.intersect(state.ready), status: "pending", replaySeen: Set(),
        resumeFrom: if (1.in(state.delivered)) 1 else 0, deliveryComplete: false }
    }
  }

  action Setup = all {
    state.status == "pending", state.candidate.in(state.open), not(state.candidate.in(state.ready)),
    state' = { ...state, ready: state.ready.union(Set(state.candidate)),
      waiting: state.waiting.union(Set(state.candidate)) }
  }

  action SourceDisconnect = {
    val lost = state.binding == 0 and state.status == "pending" and
    not(state.candidate.in(state.ready)) and not(KeepBeforeSetup)
    all {
      state.sourceOpen,
      state' = { ...state, sourceOpen: false, lostIntent: state.lostIntent or lost,
        binding: if (state.binding == 0) -1 else state.binding,
        status: if (lost or state.status == "source") "failed" else state.status }
    }
  }

  action CandidateDisconnect = {
    val serving = state.binding != state.candidate and
    ((state.sourceOpen and state.binding == 0) or state.binding.in(state.open))
    all {
      state.candidate.in(state.open),
      state' = { ...state, open: state.open.exclude(Set(state.candidate)),
        ready: state.ready.exclude(Set(state.candidate)), binding: if (serving) state.binding else -1,
        status: if (serving and state.binding == 0) "source" else if (serving) "active" else "failed" }
    }
  }

  action EarlierConnectionDisconnect = all {
    state.binding.in(state.open), state.binding != state.candidate,
    state' = { ...state, open: state.open.exclude(Set(state.binding)),
      ready: state.ready.exclude(Set(state.binding)), binding: -1,
      status: if (state.status == "pending") "pending" else "failed" }
  }

  action Reply(id) = {
    val valid = id == state.candidate and id.in(state.open) and id.in(state.ready) and state.status == "pending"
    val bind = valid or not(CheckCandidate)
    all {
      id.in(state.waiting),
      state' = { ...state, waiting: state.waiting.exclude(Set(id)),
        binding: if (bind) id else state.binding, status: if (bind) "active" else state.status,
        open: if (valid) Set(id) else state.open, ready: if (valid) Set(id) else state.ready,
        badReply: state.badReply or (bind and not(valid)) }
    }
  }

  action DeliverSource(location) = all {
    state.binding == 0 and state.sourceOpen, not(location.in(state.delivered)),
    state' = { ...state, delivered: state.delivered.union(Set(location)) }
  }

  val ReplayRange = Locations.filter(id => FillMissingLocations or id >= state.resumeFrom)

  action DeliverReplacement(location) = all {
    state.status == "active", state.binding.in(state.open), not(location.in(state.replaySeen)),
    location.in(ReplayRange),
    // The replay case assumes the publisher can resend an already delivered location.
    state' = { ...state, replaySeen: state.replaySeen.union(Set(location)),
      delivered: state.delivered.union(Set(location)),
      duplicate: state.duplicate or (location.in(state.delivered) and not(DeduplicateReplay)) }
  }

  action CompleteReplacementDelivery = all {
    state.status == "active", state.binding == state.candidate,
    ReplayRange.subseteq(state.replaySeen), not(state.deliveryComplete),
    state' = { ...state, deliveryComplete: true }
  }

  action step = any {
    Redirect, Setup, SourceDisconnect, CandidateDisconnect, EarlierConnectionDisconnect, CompleteReplacementDelivery,
    {
      nondet id = Candidates.oneOf()
      Reply(id)
    },
    {
      nondet id = Locations.oneOf()
      any { DeliverSource(id), DeliverReplacement(id) }
    }
  }

  val RetainIntentBeforeSetup = not(state.lostIntent)
  val OnlyCurrentCandidateRebinds = not(state.badReply)
  val BindingIsLive = (state.binding == -1) or (state.binding == 0 and state.sourceOpen) or
    state.binding.in(state.open)
  val NoDuplicateReplay = not(state.duplicate)
  val NoGapOnCompletedReplay = state.deliveryComplete implies Locations.subseteq(state.delivered)

  temporal FairSpecFairness = and {
    Setup.weakFair(state),
    Candidates.forall(id => Reply(id).weakFair(state))
  }
  temporal HandoverSettles = leadsTo(state.status == "pending", state.status != "pending")
}
