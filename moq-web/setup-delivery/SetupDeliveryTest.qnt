module SetupDeliveryTest {
  import SetupDelivery(BufferBeforeListener = true) as setup from "./SetupDelivery"

  run earlyPeerSetupReachesReadyTest = setup::init
    .then(setup::ReceivePeerSetup)
    .expect(setup::state.peerSetup == setup::Buffered)
    .then(setup::ConnectReturned)
    .then(setup::RegisterListener)
    .then(setup::SendLocalSetup)
    .expect(setup::state.phase == setup::Ready and setup::state.peerSetup == setup::Delivered)
}
