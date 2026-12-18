module RoomTokenPolicyTest {
  import RoomTokenPolicy as issuer from "./RoomTokenPolicy"

  pure def mintsMatching(request: issuer::Request, matches: (issuer::Token) => bool): bool =
    match issuer::evaluate(request, false) {
      | Pending => false
      | Denied => false
      | Minted (token) => matches(token)
    }

  pure val anonymousRequest: issuer::Request = {
    identity: issuer::Anonymous,
    visibility: issuer::Public,
    membership: issuer::Nonmember,
    role: issuer::DefaultRole,
    roomScopes: issuer::Legacy,
    lifetime: issuer::unspecifiedLifetime,
    profile: issuer::ProfileDefault,
    relay: issuer::DefaultRelay,
    revalSecs: issuer::unspecifiedReval,
  }

  run anonymousPublicRoomMintsPubSubTest =
    assert(mintsMatching(anonymousRequest, token => token == {
      role: issuer::PubSub,
      setup: true,
      grants: Set(
        ("room", "PUBLISH_NAMESPACE"),
        ("room", "PUBLISH"),
        ("room", "SUBSCRIBE_NAMESPACE"),
        ("room", "SUBSCRIBE"),
        ("room", "FETCH"),
      ),
      lifetime: 30,
      profile: issuer::C4m01,
      audience: "relay-01",
      revalSecs: -1,
    }))

  pure val publisherRequest: issuer::Request = {
    identity: issuer::SignedIn,
    visibility: issuer::Private,
    membership: issuer::Publisher,
    role: issuer::PubSub,
    roomScopes: issuer::Mixed,
    lifetime: 60,
    profile: issuer::ProfileRequested(issuer::C4m02),
    relay: issuer::DefaultRelay,
    revalSecs: 15,
  }

  run publisherCanRequestBothRolesTest =
    assert(mintsMatching(publisherRequest, token => and {
      token.setup,
      token.grants.contains(("camera", "PUBLISH")),
      token.grants.contains(("slides", "FETCH")),
      token.grants.contains(("slides", "SUBSCRIBE_TRACKS")),
      not(token.grants.contains(("slides", "PUBLISH"))),
      token.lifetime == 30,
      token.profile == issuer::C4m02,
      token.audience == "relay-02",
      token.revalSecs == 15,
    }))

  pure val setupOnlyRequest: issuer::Request = {
    ...publisherRequest,
    role: issuer::PublishOnly,
    roomScopes: issuer::SubscribeOnlyScope,
    profile: issuer::ProfileDefault,
    relay: issuer::Relay01,
    revalSecs: issuer::unspecifiedReval,
  }

  run disjointRoleAndScopeMintSetupOnlyTest =
    assert(mintsMatching(setupOnlyRequest, token => token.setup and token.grants == Set()))

  run explicitRelayProfileMismatchIsRejectedTest = assert(issuer::evaluate({
    ...publisherRequest, relay: issuer::Relay01
  }, false) == issuer::Denied)

  run zeroRevalidationIntervalRemainsExplicitTest = assert(mintsMatching({
    ...publisherRequest, relay: issuer::Relay02, revalSecs: 0
  }, token => token.profile == issuer::C4m02 and token.audience == "relay-02" and token.revalSecs == 0))
}
