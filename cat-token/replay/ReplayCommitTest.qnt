module ReplayCommitTest {
  import ReplayCommit(ReplayMode = "reuseDetection", Behavior = "source") as replay from "./ReplayCommit"

  run freshProofWithDuplicateCtiReportsReuseTest = replay::init
    .then(replay::Begin(1, 1, true))
    .then(replay::Begin(2, 2, true))
    .then(replay::RecordJti(2, true))
    .then(replay::RecordJti(1, true))
    .then(replay::RecordCti(1, true))
    .then(replay::RecordCti(2, true))
    .expect(replay::state.attempts.get(2).phase == replay::ReuseReported)

  run ctiFaultDoesNotRollBackProofTest = replay::init
    .then(replay::Begin(1, 1, true))
    .then(replay::RecordJti(1, true))
    .then(replay::RecordCti(1, false))
    .expect(replay::state.attempts.get(1).phase == replay::CtiFailed and replay::state.ctiWriter == 0)
    .then(replay::Begin(2, 1, true))
    .then(replay::RecordJti(2, true))
    .expect(replay::state.attempts.get(2).phase == replay::JtiRejected and replay::state.ctiWriter == 0)

  run ctiFaultAllowsFreshProofTest = replay::init
    .then(replay::Begin(1, 1, true))
    .then(replay::RecordJti(1, true))
    .then(replay::RecordCti(1, false))
    .then(replay::Begin(2, 2, true))
    .then(replay::RecordJti(2, true))
    .then(replay::RecordCti(2, true))
    .expect(replay::state.attempts.get(2).phase == replay::Accepted and replay::state.ctiWriter == 2)
}
