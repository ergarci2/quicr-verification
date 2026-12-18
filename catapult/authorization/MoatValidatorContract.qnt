module MoatValidatorContract {
  import AdmissionChecks.* from "../../cat-token/authorization/AdmissionChecks"
  import RoomTokenPolicy(IgnoreScopeAccess = false, IssuerBehavior = "source") as issuer from "../../moat/issuance/RoomTokenPolicy"

  const OmitCheck: str
  const RejectPlaintextSubject: bool

  type Decision = Pending | Decided ({ expected: bool, allowed: bool })
  var decision: Decision

  pure val grantIds = Map(
    "PUBLISH_NAMESPACE" -> 2, "SUBSCRIBE_NAMESPACE" -> 3, "SUBSCRIBE" -> 4,
    "REQUEST_UPDATE" -> 5, "PUBLISH" -> 6, "FETCH" -> 7, "TRACK_STATUS" -> 8, "SUBSCRIBE_TRACKS" -> 9,
  )
  pure val namespaceIds = Map("camera" -> [1], "slides" -> [2], "shared" -> [3])

  pure def audience(profile: int): str = if (profile == 1) "relay-01" else "relay-02"
  pure def shape(profile: int): Set[int] = if (profile == 1) Set() else Set(0)

  pure def issuanceRequest(profile: int): issuer::Request = {
    identity: issuer::SignedIn,
    visibility: issuer::Private,
    membership: issuer::Publisher,
    role: issuer::PubSub,
    roomScopes: issuer::Mixed,
    lifetime: 15,
    profile: issuer::ProfileDefault,
    relay: if (profile == 1) issuer::Relay01 else issuer::Relay02,
    revalSecs: issuer::unspecifiedReval,
  }

  pure def projectedScopes(token: issuer::Token, profile: int): Set[Scope] = {
    val publish = token.grants.filter(grant => grant._1.in(namespaceIds.keys()) and grant._2.in(grantIds.keys()))
    .map(grant => { actions: Set(grantIds.get(grant._2)), namespace: [Field(Exact(namespaceIds.get(grant._1)))], track: AllTracks })
    if (token.setup)
      publish.union(Set({ actions: Set(if (profile == 1) 0 else 1), namespace: [], track: AllTracks }))
    else publish
  }

  pure def admitted(sourceProfile: int, relayProfile: int, rightAudience: bool, operation: int, ns: int, now: int): bool = {
    val request: Request = { operation: operation,
      target: if (operation.in(Set(0, 1))) Session
      else if (operation.in(Set(2, 3, 9))) Namespace([[ns]])
      else Track({ namespace: [[ns]], name: [42] }) }
    match issuer::evaluate(issuanceRequest(sourceProfile), OmitCheck == "widen-issuer-grants") {
      | Pending => false
      | Denied => false
      | Minted (minted) => {
        val tokenProfile = if (minted.profile == issuer::C4m01) 1 else 2
        val claims: Token = { id: 1, issuer: 1, signingIssuer: 1, audience: Set(minted.audience),
          notBefore: 0, expires: minted.lifetime, verified: true, holder: 0 }
        val relay: Relay = { profile: relayProfile, issuer: 1,
          audience: if (rightAudience) audience(sourceProfile) else "other-relay",
          leeway: 0, proofWindow: 0 }
        val decodedProfile = if (OmitCheck == "ignore-wire-profile") relayProfile else tokenProfile
        val envelope: Envelope = { profile: decodedProfile, fields: shape(decodedProfile),
          scopes: projectedScopes(minted, tokenProfile) }
        val failures = claimsFailures(claims, relay, now)
        failures.exclude(if (OmitCheck == "ignore-audience") Set("audience") else Set()) == Set()
        // The pinned Moat issuer puts sub in a signed token. The default
        // Rust Draft 01 validator checks subject privacy before evaluating scope.
        and not(RejectPlaintextSubject and relayProfile == 1)
        and allows(envelope, request, relayProfile, relayProfile == 2)
      }
    }
  }

  pure def expected(sourceProfile: int, relayProfile: int, rightAudience: bool, operation: int, ns: int, now: int): bool =
    sourceProfile == relayProfile and rightAudience and now < 15 and (
      operation == (if (sourceProfile == 1) 0 else 1) or
      (operation.in(Set(2, 6)) and ns.in(Set(1, 3))) or
      (operation.in(if (sourceProfile == 1) Set(3, 4, 7) else Set(3, 4, 5, 7, 8, 9)) and ns.in(Set(2, 3)))
    )

  action init = decision' = Pending

  action step = {
    nondet sourceProfile = Set(1, 2).oneOf()
    nondet relayProfile = Set(1, 2).oneOf()
    nondet rightAudience = Bool.oneOf()
    nondet operation = 0.to(9).oneOf()
    nondet ns = Set(1, 2, 3, 4).oneOf()
    nondet now = Set(0, 14, 15).oneOf()
    all {
      decision == Pending,
      decision' = Decided({
        expected: expected(sourceProfile, relayProfile, rightAudience, operation, ns, now),
        allowed: admitted(sourceProfile, relayProfile, rightAudience, operation, ns, now),
      }),
    }
  }

  val MintedAuthorityIsPreserved = match decision {
    | Pending => true
    | Decided (result) => result.expected == result.allowed
  }
}
