module JoiningFetchTest {
  import JoiningFetch(SendJoiningError = false) as joining from "./JoiningFetch"

  run joiningFetchSendsOkAfterParentClosesTest = joining::init
    .then(joining::OpenSubscription)
    .then(joining::ReceiveJoiningFetch)
    .then(joining::CloseSubscription)
    .expect(not(joining::state.parentOpen) and joining::state.joinPhase == joining::Pending and joining::state.fetchRegistered)
    .then(joining::ResolveJoiningFetch)
    .expect(joining::state.joinPhase == joining::Resolved and joining::state.fetchOk and joining::SuccessRequiresLiveFetch)
}
