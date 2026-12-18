module ControlStreamTerminationTest {
  import ControlStreamTermination(PeerEnds = Set("fin", "reset"), CheckControlClose = true)
    as control from "./ControlStreamTermination"

  run isolatedDataResetKeepsRequestsLiveTest = control::init
    .then(control::ResetDataStream)
    .then(control::ReplyOnOtherRequest)
    .expect(control::IsolatedDataResetLeavesSessionOpen and control::state.requestReplied)
}
