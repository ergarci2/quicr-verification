module RoomTokenPolicyTest {
  import RoomTokenPolicy as issuer from "./RoomTokenPolicy"

  pure val anonymousRequest: issuer::Request = {
    identity: issuer::Anonymous,
    visibility: issuer::Public,
    membership: issuer::Nonmember,
    role: issuer::DefaultRole,
    roomScopes: issuer::Legacy,
    lifetime: issuer::unspecifiedLifetime,
    profile: issuer::C4m01,
    compatibleRelay: true,
    reval: false,
  }

  run anonymousPublicRoomMintsPubSubTest =
    assert(match issuer::evaluate(anonymousRequest, false) {
      | Pending => false
      | Denied => false
      | Minted (token) => token == {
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
        reval: false,
      }
    })

  pure val publisherRequest: issuer::Request = {
    identity: issuer::SignedIn,
    visibility: issuer::Private,
    membership: issuer::Publisher,
    role: issuer::PubSub,
    roomScopes: issuer::Mixed,
    lifetime: 60,
    profile: issuer::C4m02,
    compatibleRelay: true,
    reval: true,
  }

  run publisherCanRequestBothRolesTest =
    assert(match issuer::evaluate(publisherRequest, false) {
      | Pending => false
      | Denied => false
      | Minted (token) => and {
        token.setup,
        token.grants.contains(("camera", "PUBLISH")),
        token.grants.contains(("slides", "FETCH")),
        token.grants.contains(("slides", "SUBSCRIBE_TRACKS")),
        not(token.grants.contains(("slides", "PUBLISH"))),
        token.lifetime == 30,
        token.reval,
      }
    })

  pure val setupOnlyRequest: issuer::Request = {
    ...publisherRequest,
    role: issuer::PublishOnly,
    roomScopes: issuer::SubscribeOnlyScope,
    profile: issuer::C4m01,
    reval: false,
  }

  run disjointRoleAndScopeMintSetupOnlyTest =
    assert(match issuer::evaluate(setupOnlyRequest, false) {
      | Pending => false
      | Denied => false
      | Minted (token) => token.setup and token.grants == Set()
    })
}
