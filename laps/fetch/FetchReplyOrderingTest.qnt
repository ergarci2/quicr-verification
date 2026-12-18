module FetchReplyOrderingTest {
  import FetchReplyOrdering(TreatDataFinAsReplyReady = false) as relay from "./FetchReplyOrdering"

  run earlyDataFinStillAllowsSuccessfulFetchTest = relay::init
    .then(relay::ReceiveObject)
    .then(relay::ReceiveDataFin)
    .expect(relay::state.downstreamReply == relay::Pending)
    .then(relay::ReceiveReply(relay::Ok))
    .then(relay::Respond)
    .expect(relay::state.downstreamReply == relay::Ok)
}
