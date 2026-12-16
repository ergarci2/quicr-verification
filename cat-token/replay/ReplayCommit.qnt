module ReplayCommit {
  import SetFunctions as sets from "../../common/SetFunctions"

  type Phase = Idle | AtJti | AtCti | PrecommitRejected | JtiRejected | CtiFailed | CtiReplayRejected | Accepted | ReuseReported
  type Attempt = { proof: int, phase: Phase }
  type ReplayState = { attempts: int -> Attempt, proofs: Set[int], ctiWriter: int }

  const ReplayMode: str
  const Behavior: str

  var state: ReplayState

  pure val Requests = Set(1, 2)
  pure val Proofs = Set(1, 2)
  pure val AcceptedPhases = Set(Accepted, ReuseReported)
  pure val ProofAcceptedPhases = AcceptedPhases.union(Set(AtCti, CtiFailed, CtiReplayRejected))

  action init = state' = {
    attempts: Requests.mapBy(_ => { proof: 0, phase: Idle }),
    proofs: Set(),
    ctiWriter: 0
  }

  action Begin(id: int, proof: int, precommitValid: bool): bool = all {
    state.attempts.get(id).phase == Idle,
    val phase = if (precommitValid) AtJti else PrecommitRejected
    state' = { ...state, attempts: state.attempts.set(id, { proof: proof, phase: phase }) }
  }

  action RecordJti(id: int, backendAvailable: bool): bool = {
    val attempt = state.attempts.get(id)
    val recorded = backendAvailable and not(attempt.proof.in(state.proofs))
    val admitted = backendAvailable and (recorded or Behavior == "ignoreDuplicateJti")
    all {
      attempt.phase == AtJti,
      state' = {
        ...state,
        attempts: state.attempts.set(id, { ...attempt, phase: if (admitted) AtCti else JtiRejected }),
        proofs: if (recorded) state.proofs.union(Set(attempt.proof)) else state.proofs
      }
    }
  }

  action RecordCti(id: int, backendAvailable: bool): bool = {
    val attempt = state.attempts.get(id)
    val duplicate = state.ctiWriter != 0
    val phase =
    if (not(backendAvailable)) CtiFailed
    else if (not(duplicate)) Accepted
    else if (Behavior == "ignoreDuplicateCti") Accepted
    else if (ReplayMode == "prohibited") CtiReplayRejected
    else ReuseReported

    // A second-store failure leaves the proof recorded.
    all {
      attempt.phase == AtCti,
      state' = {
        attempts: state.attempts.set(id, { ...attempt, phase: phase }),
        proofs: if (phase == CtiFailed and Behavior == "rollBackJti") state.proofs.exclude(Set(attempt.proof)) else state.proofs,
        ctiWriter: if (backendAvailable and not(duplicate)) id else state.ctiWriter
      }
    }
  }

  action step = {
    nondet id = Requests.oneOf()
    any {
      {
        nondet proof = Proofs.oneOf()
        nondet precommitValid = Set(false, true).oneOf()
        Begin(id, proof, precommitValid)
      },
      {
        nondet backendAvailable = Set(false, true).oneOf()
        RecordJti(id, backendAvailable)
      },
      {
        nondet backendAvailable = Set(false, true).oneOf()
        RecordCti(id, backendAvailable)
      }
    }
  }

  val ProofRecordedBeforeCti = Requests.forall(id => {
    val attempt = state.attempts.get(id)
    attempt.phase.in(Set(AtCti, CtiReplayRejected, Accepted, ReuseReported)) implies attempt.proof.in(state.proofs)
  })
  val CommittedProofSurvivesCtiFailure = Requests.forall(id => {
    val attempt = state.attempts.get(id)
    (attempt.phase == CtiFailed) implies attempt.proof.in(state.proofs)
  })
  val AcceptedProofsAreUnique = {
    val accepted = Requests.filter(id => state.attempts.get(id).phase.in(ProofAcceptedPhases))
    sets::isInjective(accepted, id => state.attempts.get(id).proof)
  }
  val ProhibitedCtiAcceptedOnce = (ReplayMode == "prohibited") implies
    Requests.filter(id => state.attempts.get(id).phase.in(AcceptedPhases)).size() <= 1
  val DuplicateCtiAcceptanceReportsReuse = Requests.forall(id => {
    val phase = state.attempts.get(id).phase
    phase.in(AcceptedPhases) implies (phase == ReuseReported iff id != state.ctiWriter)
  })
  val CtiWrittenByAuthorizedAttempt = (state.ctiWriter != 0) implies state.attempts.get(state.ctiWriter).phase == Accepted
}
