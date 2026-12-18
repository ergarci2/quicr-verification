module ReplayLifetime {
  const Control: str

  type BearerAttempt = Untried | Tried ({ connection: int, cti: bool, exp: bool, accepted: bool })
  type ProofAttempt = Unchecked | Checked ({ at: int, previous: int, accepted: bool })
  var state: {
    now: int, owner: int, firstOwner: int, closed: bool, bearer: BearerAttempt,
    proofStored: bool, acceptedProofs: int, proof: ProofAttempt,
  }

  pure val expires = 3
  pure val expiryLeeway = 2
  pure val proofWindow = 2
  pure val admissibleUntil = expires + expiryLeeway

  action init = state' = {
    now: 0, owner: 0, firstOwner: 0, closed: false, bearer: Untried,
    proofStored: false, acceptedProofs: 0, proof: Unchecked,
  }

  action bindBearer(connection: int, cti: bool, exp: bool): bool = {
    val requirements = (cti and exp) or Control == "missing-replay-claims"
    val accepted = requirements and state.now < admissibleUntil and
    (state.owner == 0 or (state.owner == connection and not(state.closed)))
    all {
      connection != 1 or not(state.closed),
      state' = {
        ...state,
        bearer: Tried({ connection: connection, cti: cti, exp: exp, accepted: accepted }),
        owner: if (accepted) connection else state.owner,
        firstOwner: if (accepted and state.firstOwner == 0) connection else state.firstOwner,
      },
    }
  }

  action close = all {
    state.owner == 1,
    not(state.closed),
    state' = { ...state, closed: true, owner: if (Control == "evict-on-close") 0 else state.owner },
  }

  action acceptProof = {
    val fresh = state.now <= proofWindow or Control == "accept-stale-proof"
    val accepted = fresh and not(state.proofStored)
    all {
      state' = {
        ...state, proofStored: state.proofStored or accepted,
        acceptedProofs: state.acceptedProofs + (if (accepted) 1 else 0),
        proof: Checked({ at: state.now, previous: state.acceptedProofs, accepted: accepted }),
      },
    }
  }

  action tick = {
    val now = state.now + 1
    all {
      state.now < admissibleUntil + 1,
      state' = {
        ...state,
        now: now,
        owner: if (now >= (if (Control == "ignore-expiry-leeway") expires else admissibleUntil)) 0 else state.owner,
        proofStored: state.proofStored and now <= (if (Control == "evict-proof-early") 1 else proofWindow),
      },
    }
  }

  action step = any {
    {
      nondet connection = Set(1, 2).oneOf()
      nondet cti = Bool.oneOf()
      nondet exp = Bool.oneOf()
      bindBearer(connection, cti, exp)
    },
    close,
    acceptProof,
    tick,
  }

  val ModeOneRequiresCtiAndExpiry = match state.bearer {
    | Untried => true
    | Tried (attempt) => attempt.accepted implies (attempt.cti and attempt.exp)
  }

  val BindingRetainedWhileAdmissible =
    state.firstOwner != 0 and state.now < admissibleUntil implies state.owner == state.firstOwner

  val OnlyOriginalConnectionAccepted = match state.bearer {
    | Untried => true
    | Tried (attempt) => attempt.accepted implies attempt.connection == state.firstOwner
  }

  val FreshProofAcceptedOnce = match state.proof {
    | Unchecked => true
    | Checked (attempt) => attempt.accepted implies (attempt.at <= proofWindow and attempt.previous == 0)
  }
}
