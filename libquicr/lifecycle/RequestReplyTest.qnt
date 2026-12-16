module RequestReplyTest {
  import RequestReplyInputs as inputs from "./RequestReply"

  import RequestReply(
    Kind = inputs::Subscribe,
    Outcome = inputs::Success,
    GuardLateErrors = false,
    DropSuccessReply = false
  ) as subscribe from "./RequestReply"

  import RequestReply(
    Kind = inputs::Fetch,
    Outcome = inputs::Success,
    GuardLateErrors = false,
    DropSuccessReply = false
  ) as fetch from "./RequestReply"

  run liveSubscribeSendsOkTest = subscribe::init
    .then(subscribe::ReceiveRequest)
    .then(subscribe::ResolveSuccess)
    .expect(subscribe::phase == subscribe::ResolvedLive and subscribe::LiveSuccessSendsOk)

  run liveFetchSendsOkTest = fetch::init
    .then(fetch::ReceiveRequest)
    .then(fetch::ResolveSuccess)
    .expect(fetch::phase == fetch::ResolvedLive and fetch::LiveSuccessSendsOk)
}
