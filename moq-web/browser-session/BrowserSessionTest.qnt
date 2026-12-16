module BrowserSessionTest {
  import BrowserSession(
    DetachWorkerHandlers = true,
    IsolateTransportEvents = true,
    RemoveCancelledAlias = true
  ) as browser from "./BrowserSession"

  action BeginInitialSubscription = browser::init
    .then(browser::SetupOk)
    .then(browser::Subscribe)

  action ExpectDatagramDelivery(generation, matches, count) =
    browser::Datagram(generation, matches)
    .expect(browser::state.deliveries == count)

  run cancelStopsDatagramDeliveryTest = BeginInitialSubscription
    .then(ExpectDatagramDelivery(0, true, 0))
    .then(browser::SubscribeOk)
    .then(ExpectDatagramDelivery(0, false, 0))
    .then(browser::StartCancel)
    .then(ExpectDatagramDelivery(0, true, 1))
    .then(browser::FinishCancel)
    .then(ExpectDatagramDelivery(0, true, 0))

  run migrationRequiresResubscribeTest = BeginInitialSubscription
    .then(browser::SubscribeOk)
    .then(browser::GoAway)
    .then(browser::Close)
    .then(browser::Reconnect)
    .then(browser::SetupOk)
    .then(browser::Datagram(1, true))
    .expect(browser::state.nextRequestId == 0 and browser::state.deliveries == 0)
    .then(browser::Subscribe)
    .then(browser::SubscribeOk)
    .then(ExpectDatagramDelivery(0, true, 0))
    .then(ExpectDatagramDelivery(1, true, 1))
}
