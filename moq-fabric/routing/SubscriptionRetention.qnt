module SubscriptionRetention {
  import SubscribeSequence as seq from "./SubscribeSequence"

  type Scenario = Restart | RetainedEpoch | HalfRange | ExpiredEpoch | Tie
  type Route = Direct | Alternate
  type Phase = Initial | Interrupted | Advertised

  const Schedule: Scenario
  const ApplyPinnedRules: bool

  var state: { phase: Phase, markSaved: bool, markRetained: bool, subscribed: bool, route: Route, epoch: int, sequence: int }

  action init = state' = {
    phase: Initial, markSaved: true, markRetained: true, subscribed: true,
    route: Alternate, epoch: 7, sequence: seq::Modulus - 1,
  }

  action Interrupt = all {
    state.phase == Initial,
    state' = { ...state, phase: Interrupted,
      markSaved: Schedule != Restart or ApplyPinnedRules,
      markRetained: Schedule != ExpiredEpoch,
      subscribed: Schedule == Tie },
  }

  action Advertise = {
    val stored = if (state.markSaved) state.sequence else 0
    val incomingSequence = if (Schedule == Restart) (stored + 1) % seq::Modulus
    else if (Schedule == HalfRange) (stored + seq::HalfRange) % seq::Modulus
    else 0
    val incomingEpoch = if (Schedule.in(Set(RetainedEpoch, ExpiredEpoch))) state.epoch + 1 else state.epoch
    val sameEpoch = incomingEpoch == state.epoch
    val newer = seq::Newer(incomingSequence, state.sequence)
    val accepts = not(state.markRetained)
    or (sameEpoch and (newer or (Schedule == HalfRange and not(ApplyPinnedRules))))
    or (not(sameEpoch) and Schedule == RetainedEpoch and not(ApplyPinnedRules))
    all {
      state.phase == Interrupted, Schedule != Tie,
      state' = { ...state, phase: Advertised,
        subscribed: accepts,
        sequence: if (accepts) incomingSequence else state.sequence,
        epoch: if (accepts) incomingEpoch else state.epoch },
    }
  }

  // Equal cost, hop count and SRTT should keep the current route.
  action ReceiveEqualRoute = all {
    state.phase == Interrupted, Schedule == Tie,
    state' = { ...state, phase: Advertised, route: if (ApplyPinnedRules) state.route else Direct },
  }

  action step = any { Interrupt, Advertise, ReceiveEqualRoute }

  val RestartContinuesSavedCounter = (Schedule == Restart and state.phase == Advertised) implies
    state.epoch == 7 and state.sequence == 0 and state.subscribed

  val RetainedEpochRejectsNewEpoch = (Schedule == RetainedEpoch and state.phase == Advertised) implies
    state.epoch == 7 and not(state.subscribed)

  val HalfRangeIsNotNewer = (Schedule == HalfRange and state.phase == Advertised) implies not(state.subscribed)

  val NewEpochAcceptedAfterExpiry = (Schedule == ExpiredEpoch and state.phase == Advertised) implies
    state.epoch == 8 and state.subscribed

  val EqualRouteKeepsCurrentSession = (Schedule == Tie and state.phase == Advertised) implies state.route == Alternate
}
