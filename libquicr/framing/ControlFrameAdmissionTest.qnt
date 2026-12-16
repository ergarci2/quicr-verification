module ControlFrameAdmissionTest {
  import ControlFrameAdmission(GuardProtocol = true, LimitBuffer = true) as framing from "./ControlFrameAdmission"

  action DispatchOneByte(kind: str, role: str): bool = framing::Begin(kind, role, 1, 1, true)
    .then(framing::ReceiveByte)
    .then(framing::Dispatch)

  run setupThenSubscribeDispatchesTest = framing::init
    .then(DispatchOneByte("setup", "control"))
    .expect(framing::state.ready and framing::state.closure == framing::Open)
    .then(DispatchOneByte("subscribe", "request"))
    .expect(not(framing::state.active) and framing::state.closure == framing::Open)
}
