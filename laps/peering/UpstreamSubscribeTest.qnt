module UpstreamSubscribeTest {
  import UpstreamSubscribe(AcknowledgePendingUpstream = false) as relay from "./UpstreamSubscribe"

  run acceptsAfterUpstreamEstablishedTest = relay::init
    .then(relay::ReceiveUpstream(relay::Established))
    .then(relay::Respond)
    .expect(relay::state.downstream == relay::Accepted)
}
