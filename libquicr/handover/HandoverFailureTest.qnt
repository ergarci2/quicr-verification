module HandoverFailureTest {
  import HandoverFailure(
    KeepBeforeSetup = true,
    CheckCandidate = true,
    DeduplicateReplay = true,
    FillMissingLocations = true
  ) as handover from "./HandoverFailure"

  run sourceLossThenCandidateFailureTest = handover::init
    .then(handover::Redirect)
    .then(handover::SourceDisconnect)
    .expect(handover::state.status == "pending")
    .then(handover::Setup)
    .then(handover::Reply(1))
    .expect(handover::state.binding == 1)
    .then(handover::CandidateDisconnect)
    .expect(handover::BindingIsLive and handover::state.binding == -1 and handover::state.status == "failed")
}
