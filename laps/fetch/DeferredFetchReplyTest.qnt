module DeferredFetchReplyTest {
  import DeferredFetchReply(CheckRequestStream = true) as fetch from "./DeferredFetchReply"

  run fetchCompletionWhileCurrentTest = fetch::init
    .then(fetch::DeferFetch)
    .then(fetch::CompleteFetch("ok"))
    .expect(fetch::state.dispatch == "ok" and fetch::NoStaleFetchReplyDispatch)

  run fetchErrorAfterCloseTest = fetch::init
    .then(fetch::DeferFetch)
    .then(fetch::CloseRequestStream)
    .then(fetch::CompleteFetch("error"))
    .expect(fetch::state.phase == "completed" and fetch::state.dispatch == "none")
}
