module ReplayAdmission {
  import SetFunctions as sets from "../../common/SetFunctions"

  const UsageMode: str
  const ProofScope: str
  const SharedUsage: bool
  const AtomicUsage: bool
  const PrefixBinding: bool
  const FailOpen: bool

  type Connection = (int, int)
  type Usage = Fresh | Bound (Connection) | Used | Revoked
  type Attempt = { phase: str, issue: str, snapshot: Usage }

  // Attempts 1 and 2 share a proof and a relay-local connection ID.
  // Attempt 3 repeats on connection 1, and attempt 4 reconnects to relay 1.
  pure val Connections = Map(1 -> (1, 1), 2 -> (2, 1), 3 -> (1, 1), 4 -> (1, 2))
  pure val Requests = Connections.keys()
  pure val Relays = Set(1, 2)

  var state: { attempts: int -> Attempt, usage: int -> Usage, proofs: Set[(int, int)] }

  pure def Relay(id) = Connections.get(id)._1
  pure def Proof(id) = if (id == 2) 1 else id
  pure def ProofKey(id) = (if (ProofScope == "fleet") 1 else Relay(id), Proof(id))
  pure def UsageSlot(relay) = if (SharedUsage) 1 else relay
  pure def Binding(id) =
    (if (PrefixBinding) Relay(id) else 0, Connections.get(id)._2)

  pure val Issues = Set("none", "bad-claims")
    .union(if (ProofScope == "none") Set() else Set("missing-proof-validator", "proof-unavailable"))
    .union(if (UsageMode == "none") Set() else Set("missing-usage-hook", "usage-unavailable"))

  action init = state' = {
    attempts: Requests.mapBy(id => { phase: "idle", issue: "none", snapshot: Fresh }),
    usage: Relays.mapBy(relay => Fresh),
    proofs: Set()
  }

  action Prepare(id, issue) = {
    val rejects = issue.in(Set("bad-claims", "missing-proof-validator", "missing-usage-hook"))
    val snapshot = if (AtomicUsage or rejects) Fresh else state.usage.get(UsageSlot(Relay(id)))
    all {
      state.attempts.get(id).phase == "idle",
      state' = { ...state, attempts: state.attempts.set(id,
        { phase: if (rejects) "precheck-rejected" else "ready", issue: issue, snapshot: snapshot }
      ) }
    }
  }

  action CommitProof(id) = {
    val attempt = state.attempts.get(id)
    val key = ProofKey(id)
    val phase = if (attempt.issue == "proof-unavailable") "proof-unavailable"
    else if (key.in(state.proofs)) "proof-replayed"
    else "proof-accepted"
    all {
      ProofScope != "none", attempt.phase == "ready",
      state' = { ...state,
        attempts: state.attempts.set(id, { ...attempt, phase: phase }),
        proofs: if (phase == "proof-accepted") state.proofs.union(Set(key)) else state.proofs
      }
    }
  }

  action CommitUsage(id) = {
    val attempt = state.attempts.get(id)
    val slot = UsageSlot(Relay(id))
    val live = state.usage.get(slot)
    val current = if (AtomicUsage) live else attempt.snapshot
    val result = if (UsageMode == "none") { phase: "admitted", entry: live }
    else if (attempt.issue == "usage-unavailable") {
      phase: if (FailOpen) "admitted" else "usage-unavailable", entry: live
    }
    else match current {
      | Fresh => { phase: "admitted", entry: if (UsageMode == "connection") Bound(Binding(id)) else Used }
      | Bound (owner) => { phase: if (owner == Binding(id)) "admitted" else "usage-replayed", entry: live }
      | Used => { phase: "usage-revoked", entry: Revoked }
      | Revoked => { phase: "usage-revoked", entry: live }
    }
    all {
      attempt.phase == (if (ProofScope == "none") "ready" else "proof-accepted"),
      state' = { ...state,
        attempts: state.attempts.set(id, { ...attempt, phase: result.phase }),
        usage: state.usage.set(slot, result.entry)
      }
    }
  }

  action step = {
    nondet id = Requests.oneOf()
    any {
      {
        nondet issue = Issues.oneOf()
        Prepare(id, issue)
      },
      CommitProof(id),
      CommitUsage(id)
    }
  }

  def SeesRevocation(relay) = state.usage.get(UsageSlot(relay)) == Revoked

  val Admitted = Requests.filter(id => state.attempts.get(id).phase == "admitted")
  val ProofAccepted = Requests.filter(id => state.attempts.get(id).phase.in(
    Set("proof-accepted", "admitted", "usage-unavailable", "usage-replayed", "usage-revoked")
  ))

  val OnlyBoundConnectionAdmitted = Admitted.map(id => Connections.get(id)).size() <= 1
  val OneFleetUse = Admitted.size() <= 1
  val OneUsePerRelay = Relays.forall(relay => Admitted.filter(id => Relay(id) == relay).size() <= 1)
  val OneFleetUsePerProof = sets::isInjective(ProofAccepted, Proof)
  val OneRelayUsePerProof = sets::isInjective(ProofAccepted, id => (Relay(id), Proof(id)))
  val FailClosed = Admitted.forall(id => state.attempts.get(id).issue == "none")
  val RevocationVisibleFleetWide =
    Requests.exists(id => state.attempts.get(id).phase == "usage-revoked")
    implies Relays.forall(SeesRevocation)
}
