module BoundProofAdmission {
  import AdmissionChecks.* from "../authorization/AdmissionChecks"

  const Profile: int
  const OmitCheck: str

  type Decision = Pending | Decided ({ fixture: str, permitted: bool })
  var decision: Decision
  var proofs: Set[int]
  var usages: Set[int]

  pure val relay: Relay = { profile: Profile, issuer: 1, audience: "relay", leeway: 1, proofWindow: 2 }
  pure val request: Request = { operation: 4, target: Track({ namespace: [[1]], name: [2] }) }
  pure val token: Token = { id: 1, issuer: 1, signingIssuer: 1, audience: Set("relay"),
    notBefore: 5, expires: 10, verified: true, holder: 1 }
  pure val fixtures = Set("valid", "valid-cwt", "not-before-boundary", "expiry-before",
    "wrong-issuer", "wrong-issuer-key", "wrong-audience", "bad-token-signature", "before-not-before", "at-expiry",
    "missing-proof", "other-proof-encoding", "bad-proof-signature", "other-key", "other-token",
    "expired-proof", "future-proof", "other-protocol", "other-action", "other-namespace", "other-track")
  pure val admitted = Set("valid", "valid-cwt", "not-before-boundary", "expiry-before")

  pure def requestTime(fixture: str): int =
    if (fixture == "before-not-before") 3
    else if (fixture == "not-before-boundary") 4
    else if (fixture == "expiry-before") 10
    else if (fixture == "at-expiry") 11
    else 6

  pure def presentedToken(fixture: str): Token =
    if (fixture == "wrong-issuer") { ...token, issuer: 2, signingIssuer: 2 }
    else if (fixture == "wrong-issuer-key") { ...token, signingIssuer: 2 }
    else if (fixture == "wrong-audience") { ...token, audience: Set("other-relay") }
    else if (fixture == "bad-token-signature") { ...token, verified: false }
    else token

  pure def presentedProof(fixture: str, now: int): ProofInput = {
    val encoding = if (Profile == 1) (if (fixture == "valid-cwt") 2 else 1) else 3
    val proof: Proof = { encoding: encoding, signed: true, holder: 1, tokenHash: 1, issuedAt: now - 2,
      protocol: "moqt", request: request }
    if (fixture == "missing-proof") NoProof
    else Presented(
      if (fixture == "other-proof-encoding") { ...proof, encoding: if (Profile == 1) 3 else 1 }
      else if (fixture == "bad-proof-signature") { ...proof, signed: false }
      else if (fixture == "other-key") { ...proof, holder: 2 }
      else if (fixture == "other-token") { ...proof, tokenHash: 2 }
      else if (fixture == "expired-proof") { ...proof, issuedAt: now - 3 }
      else if (fixture == "future-proof") { ...proof, issuedAt: now + 1 }
      else if (fixture == "other-protocol") { ...proof, protocol: "http" }
      else if (fixture == "other-action") { ...proof, request: { ...request, operation: 7 } }
      else if (fixture == "other-namespace") { ...proof, request: { ...request, target: Track({ namespace: [[2]], name: [2] }) } }
      else if (fixture == "other-track") { ...proof, request: { ...request, target: Track({ namespace: [[1]], name: [3] }) } }
      else proof
    )
  }

  action init = all { decision' = Pending, proofs' = Set(), usages' = Set() }

  // ReplayCommit covers the ordering and failures of the two writes.
  // Here a token or proof check must pass before either write can happen.
  action step = {
    nondet fixture = fixtures.oneOf()
    val now = requestTime(fixture)
    val presented = presentedToken(fixture)
    val failures = claimsFailures(presented, relay, now)
    .union(proofFailures(presented, presentedProof(fixture, now), request, relay, now))
    val permitted = failures.exclude(Set(OmitCheck)) == Set()
    all {
      decision == Pending,
      decision' = Decided({ fixture: fixture, permitted: permitted }),
      proofs' = if (permitted) Set(1) else proofs,
      usages' = if (permitted) Set(presented.id) else usages
    }
  }

  val AdmissionMatchesFixture = match decision {
    | Pending => true
    | Decided (result) => result.permitted == result.fixture.in(admitted)
  }

  val InvalidAdmissionLeavesReplayUnchanged = match decision {
    | Pending => true
    | Decided (result) => not(result.fixture.in(admitted)) implies (proofs == Set() and usages == Set())
  }

  val ValidAdmissionCommits = match decision {
    | Pending => true
    | Decided (result) => result.fixture.in(admitted) implies (proofs == Set(1) and usages == Set(1))
  }
}
