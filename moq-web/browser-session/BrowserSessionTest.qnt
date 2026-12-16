module BrowserSessionTest {
  import BrowserSession(
    DetachWorkerHandlers = true,
    IsolateTransportEvents = true,
    RemoveCancelledAlias = true
  ) as browser from "./BrowserSession"

  run cancelStopsDatagramDeliveryTest = browser::init
    .then(browser::SetupOk)
    .then(browser::Subscribe)
    .then(browser::Datagram(0, true))
    .expect(browser::state.deliveries == 0)
    .then(browser::SubscribeOk)
    .then(browser::Datagram(0, false))
    .expect(browser::state.deliveries == 0)
    .then(browser::StartCancel)
    .then(browser::Datagram(0, true))
    .expect(browser::state.deliveries == 1)
    .then(browser::FinishCancel)
    .then(browser::Datagram(0, true))
    .expect(browser::state.deliveries == 0)

  run migrationRequiresResubscribeTest = browser::init
    .then(browser::SetupOk)
    .then(browser::Subscribe)
    .then(browser::SubscribeOk)
    .then(browser::GoAway)
    .then(browser::Close)
    .then(browser::Reconnect)
    .then(browser::SetupOk)
    .then(browser::Datagram(1, true))
    .expect(browser::state.nextRequestId == 0 and browser::state.deliveries == 0)
    .then(browser::Subscribe)
    .then(browser::SubscribeOk)
    .then(browser::Datagram(0, true))
    .expect(browser::state.deliveries == 0)
    .then(browser::Datagram(1, true))
    .expect(browser::state.deliveries == 1)
}
