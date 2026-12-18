module ProtocolNegotiationTest {
  import ProtocolNegotiation(
    RequireSelectedProtocol = true,
    CheckSelectedProtocol = true
  ) as strict from "./ProtocolNegotiation"

  import ProtocolNegotiation(
    RequireSelectedProtocol = false,
    CheckSelectedProtocol = true
  ) as optional from "./ProtocolNegotiation"

  run strictNegotiationGatesSetupTest =
    strict::init
    .then(strict::ReceiveResponse(strict::Moqt18))
    .then(strict::BeginSetup)
    .expect(strict::state.phase == strict::SetupStarted)
    .then(strict::init)
    .then(strict::ReceiveResponse(strict::Absent))
    .then(strict::BeginSetup)
    .expect(strict::state.phase == strict::Rejected)
    .then(strict::init)
    .then(strict::ReceiveResponse(strict::Malformed))
    .then(strict::BeginSetup)
    .expect(strict::state.phase == strict::Rejected)

  run optionalNegotiationStillRejectsUnofferedProtocolTest =
    optional::init
    .then(optional::ReceiveResponse(optional::Absent))
    .then(optional::BeginSetup)
    .expect(optional::state.phase == optional::SetupStarted)
    .then(optional::init)
    .then(optional::ReceiveResponse(optional::Unoffered))
    .expect(optional::state.phase == optional::Rejected)
}
