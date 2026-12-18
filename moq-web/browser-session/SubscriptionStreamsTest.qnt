module SubscriptionStreamsTest {
  import SubscriptionStreams(GuardAliasCollision = true) as browser from "./SubscriptionStreams"

  action StartBoth = browser::init
    .then(browser::Subscribe(browser::First))
    .then(browser::Subscribe(browser::Second))

  action Deliver(alias, stream) =
    browser::Receive(alias, false)
    .expect(browser::state.delivery == browser::Routed({ alias: alias, streams: Set(stream) }))

  run earlyDatagramsWaitForAliasTest = StartBoth
    .then(browser::Receive(0, false))
    .expect(browser::state.delivery == browser::NoDelivery and browser::state.pendingDatagram == browser::NoDatagram)
    .then(browser::Receive(0, true))
    .expect(browser::state.delivery == browser::NoDelivery and browser::state.pendingDatagram == browser::Buffered(0))
    .then(browser::Accept(browser::First, 0))
    .then(browser::ReleaseBuffered(0))
    .expect(browser::state.delivery == browser::Routed({ alias: 0, streams: Set(browser::First) }))

  run requestErrorAndCancelPreserveOtherDeliveryTest = StartBoth
    .then(browser::Accept(browser::Second, 1))
    .then(browser::Reject(browser::First))
    .then(Deliver(1, browser::Second))
    .then(StartBoth)
    .then(browser::Accept(browser::First, 0))
    .then(browser::Accept(browser::Second, 1))
    .then(browser::Cancel(browser::First))
    .then(browser::Receive(0, false))
    .expect(browser::state.delivery == browser::NoDelivery)
    .then(Deliver(1, browser::Second))

  run conflictingTrackAliasClosesSessionTest = StartBoth
    .then(browser::Accept(browser::First, 0))
    .then(browser::Accept(browser::Second, 0))
    .expect(browser::state.session == browser::DuplicateTrackAlias)
}
