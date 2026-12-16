module ControlFrameAdmissionTest {
  import ControlFrameAdmission(GuardProtocol = true, LimitBuffer = true) as framing from "./ControlFrameAdmission"

  run setupThenSubscribeDispatchesTest = framing::init
    .then(framing::Begin("setup", "control", 1, 1, true))
    .then(framing::ReceiveByte)
    .then(framing::Dispatch)
    .expect(framing::state.ready and framing::state.closure == framing::Open)
    .then(framing::Begin("subscribe", "request", 1, 1, true))
    .then(framing::ReceiveByte)
    .then(framing::Dispatch)
    .expect(not(framing::state.active) and framing::state.closure == framing::Open)
}
