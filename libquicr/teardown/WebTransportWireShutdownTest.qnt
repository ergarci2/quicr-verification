module WebTransportWireShutdownTest {
  import WebTransportWireShutdown(
    CloseBeforeAborts = false,
    AbortCode = "WT_SESSION_GONE",
    RejectAfterEnd = true
  ) as wire from "./WebTransportWireShutdown"

  run isolatedDataResetKeepsSessionUsableTest = wire::init
    .then(wire::ResetDataStream)
    .then(wire::TryNewWork("stream"))
    .then(wire::TryNewWork("datagram"))
    .expect(wire::IsolatedDataReset and wire::state.newWork == Set("stream", "datagram"))
}
