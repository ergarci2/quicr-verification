module RelayFailoverTest {
  import RelayFailover(
    ReselectPath = true,
    CheckSequence = true,
    MatchScope = true
  ) as relay from "./RelayFailover"

  action ExpectEgress(kind, scope, path) = relay::SendFresh(kind, scope)
    .expect(relay::state.lastSend.egress == path)

  run freshObjectsSwitchToViaTest = relay::init
    .then(ExpectEgress(relay::Datagram, relay::SubscribedScope, relay::Direct))
    .then(relay::Disconnect(relay::Direct))
    .then(ExpectEgress(relay::Datagram, relay::SubscribedScope, relay::Via))
    .then(ExpectEgress(relay::NewSubgroup, relay::SubscribedScope, relay::Via))

  run routeLossAllowsSameSequenceReplayTest = relay::init
    .then(relay::Disconnect(relay::Via))
    .then(ExpectEgress(relay::Datagram, relay::SubscribedScope, relay::Direct))
    .then(relay::Disconnect(relay::Direct))
    .expect(not(relay::state.subscribed) and relay::state.egress == relay::NoPath)
    .then(relay::Restore(relay::Via))
    .then(relay::ReplaySubscribe)
    .expect(relay::state.subscribed and relay::state.egress == relay::Via)

  run withdrawalBlocksOldSubscribeTest = relay::init
    .then(relay::ReceiveWithdrawal)
    .expect(relay::state.sequence == 0 and not(relay::state.subscribed))
    .then(relay::Disconnect(relay::Direct))
    .then(relay::ReplaySubscribe)
    .then(relay::SendFresh(relay::Datagram, relay::SubscribedScope))
    .expect(relay::state.egress == relay::NoPath and relay::state.lastSend.egress == relay::NoPath)

  run sameTrackNameDoesNotCrossScopesTest = relay::init
    .then(relay::Disconnect(relay::Direct))
    .then(ExpectEgress(relay::Datagram, relay::OtherScope, relay::NoPath))
    .then(ExpectEgress(relay::NewSubgroup, relay::OtherScope, relay::NoPath))
}
