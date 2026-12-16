module JoiningFetchTest {
  import JoiningFetch(SendJoiningError = false) as joining from "./JoiningFetch"

  run joiningFetchSendsOkAfterParentClosesTest = joining::init
    .then(joining::OpenSubscription)
    .then(joining::ReceiveJoiningFetch)
    .then(joining::CloseSubscription)
    .expect(not(joining::parentOpen) and joining::joinPhase == joining::Pending and joining::fetchRegistered)
    .then(joining::ResolveJoiningFetch)
    .expect(joining::joinPhase == joining::Resolved and joining::fetchOk and joining::SuccessRequiresLiveFetch)
}
