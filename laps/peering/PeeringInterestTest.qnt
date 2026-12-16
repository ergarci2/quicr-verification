module PeeringInterestTest {
  import PeeringInterest(
    AggregateSubscribe = true,
    UnsubscribeEarly = false,
    KeepInterestForRemotePeers = false,
  ) as interest from "./PeeringInterest"

  run localInterestCanRestartWithRemoteDemandTest = interest::InitWithRemoteDemand(true)
    .then(interest::Subscribe(1))
    .then(interest::Subscribe(2))
    .expect(interest::state.notified and interest::AtMostOneFabricSubscribePerInterest)
    .then(interest::Unsubscribe(1))
    .expect(interest::state.notified and interest::state.localClients == Set(2))
    .then(interest::Unsubscribe(2))
    .expect(interest::state.remoteDemand and not(interest::state.notified))
    .then(interest::Subscribe(1))
    .expect(interest::state.notified and interest::AtMostOneFabricSubscribePerInterest)
}
