module NamespaceAdmissionTest {
  import NamespaceAdmission(EnforcePrefixOverlap = true, DirectionalPublisherMatch = true) as relay from "./NamespaceAdmission"

  run acceptsOverlappingPrefixOnAnotherSessionTest = relay::InitWithEstablished(relay::Namespace)
    .then(relay::ReceiveRequest({ session: 2, kind: relay::Namespace, prefix: relay::Child }))
    .expect(relay::state.result == relay::Accepted)

  run acceptsOverlappingPrefixForDifferentRequestKindTest = relay::InitWithEstablished(relay::Namespace)
    .then(relay::ReceiveRequest({ session: 1, kind: relay::Tracks, prefix: relay::Child }))
    .expect(relay::state.result == relay::Accepted)
}
