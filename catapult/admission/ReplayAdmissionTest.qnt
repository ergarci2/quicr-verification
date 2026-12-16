module ReplayAdmissionTest {
  import ReplayAdmission(
    UsageMode = "connection", ProofScope = "none",
    SharedUsage = true, AtomicUsage = true, PrefixBinding = true, FailOpen = false
  ) as connection from "./ReplayAdmission"

  import ReplayAdmission(
    UsageMode = "single", ProofScope = "fleet",
    SharedUsage = true, AtomicUsage = true, PrefixBinding = true, FailOpen = false
  ) as layered from "./ReplayAdmission"

  import ReplayAdmission(
    UsageMode = "single", ProofScope = "none",
    SharedUsage = true, AtomicUsage = true, PrefixBinding = true, FailOpen = false
  ) as single from "./ReplayAdmission"

  run connectionBindingSurvivesReuseAndRejectsReconnectTest = connection::init
    .then(connection::Prepare(1, "none"))
    .then(connection::CommitUsage(1))
    .then(connection::Prepare(2, "none"))
    .then(connection::CommitUsage(2))
    .then(connection::Prepare(3, "none"))
    .then(connection::CommitUsage(3))
    .then(connection::Prepare(4, "none"))
    .then(connection::CommitUsage(4))
    .expect(connection::Admitted == Set(1, 3))

  run secondUseRevokesOnBothRelaysTest = single::init
    .then(single::Prepare(1, "none"))
    .then(single::CommitUsage(1))
    .expect(single::Admitted == Set(1) and not(single::SeesRevocation(2)))
    .then(single::Prepare(2, "none"))
    .then(single::CommitUsage(2))
    .expect(single::SeesRevocation(1) and single::SeesRevocation(2))
    .then(single::Prepare(3, "none"))
    .then(single::CommitUsage(3))
    .expect(single::state.attempts.get(3).phase == "usage-revoked" and single::Admitted == Set(1))

  run failedUsageDoesNotRefundAcceptedProofTest = layered::init
    .then(layered::Prepare(1, "usage-unavailable"))
    .then(layered::CommitProof(1))
    .then(layered::CommitUsage(1))
    .expect(layered::state.attempts.get(1).phase == "usage-unavailable")
    .then(layered::Prepare(2, "none"))
    .then(layered::CommitProof(2))
    .expect(layered::state.attempts.get(2).phase == "proof-replayed" and layered::Admitted == Set())

  run missingUsageHookLeavesProofUnspentTest = layered::init
    .then(layered::Prepare(1, "missing-usage-hook"))
    .expect(layered::state.attempts.get(1).phase == "precheck-rejected" and layered::state.proofs == Set())
    .then(layered::Prepare(2, "none"))
    .then(layered::CommitProof(2))
    .then(layered::CommitUsage(2))
    .expect(layered::Admitted == Set(2))
}
