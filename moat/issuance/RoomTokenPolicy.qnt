module RoomTokenPolicy {
  const IgnoreScopeAccess: bool
  const IssuerBehavior: str

  type Identity = Anonymous | GuestSession | SignedIn
  type Visibility = Public | Authenticated | Private
  type Membership = Nonmember | Admin | Publisher | Subscriber
  type Role = DefaultRole | PublishOnly | SubscribeOnly | PubSub
  type RoomScopes = Legacy | Mixed | SubscribeOnlyScope
  type Profile = C4m01 | C4m02
  type ProfileSelection = ProfileDefault | ProfileRequested (Profile)
  type RelaySelection = DefaultRelay | Relay01 | Relay02 | UnknownRelay
  type Relay = { profile: Profile, audience: str }
  type RelayLookup = RelayMissing | RelaySelected (Relay)

  type Request = {
    identity: Identity,
    visibility: Visibility,
    membership: Membership,
    role: Role,
    roomScopes: RoomScopes,
    lifetime: int,
    profile: ProfileSelection,
    relay: RelaySelection,
    revalSecs: int,
  }

  type Token = {
    role: Role, setup: bool, grants: Set[(str, str)], lifetime: int,
    profile: Profile, audience: str, revalSecs: int
  }
  type Outcome = Pending | Denied | Minted (Token)

  var request: Request
  var outcome: Outcome

  // A small configured lifetime stands in for the server's default.
  pure val defaultLifetime = 30
  pure val unspecifiedLifetime = -1
  pure val unspecifiedReval = -1

  pure val relays = Map(
    Relay01 -> { profile: C4m01, audience: "relay-01" },
    Relay02 -> { profile: C4m02, audience: "relay-02" },
  )

  pure def selectRelay(selection: RelaySelection, profile: ProfileSelection): RelayLookup = {
    val name = if (selection == DefaultRelay and profile == ProfileRequested(C4m02))
      Relay02
    else if (selection == DefaultRelay) Relay01
    else selection
    if (not(name.in(relays.keys()))) RelayMissing
    else {
      val relay = relays.get(name)
      if (profile == ProfileDefault or profile == ProfileRequested(relay.profile))
        RelaySelected(relay)
      else RelayMissing
    }
  }

  pure def canEnter(req: Request): bool =
    if (req.identity == Anonymous)
      req.visibility == Public
    else
      req.membership != Nonmember
    or req.visibility == Public
    or (req.visibility == Authenticated and req.identity == SignedIn)

  pure def resolveRole(req: Request): Role =
    if (req.role != DefaultRole) req.role
    else if (req.membership == Publisher) PublishOnly
    else if (req.membership == Subscriber) SubscribeOnly
    else PubSub

  // Publisher membership allows an explicit PubSub request in Moat.
  pure def roleAllowed(role: Role, membership: Membership): bool =
    (membership != Publisher or role != SubscribeOnly)
    and (membership != Subscriber or role == SubscribeOnly)

  pure def scopeAccess(scopes: RoomScopes): { publish: Set[str], subscribe: Set[str] } = match scopes {
    | Legacy => { publish: Set("room"), subscribe: Set("room") }
    | Mixed => { publish: Set("camera", "shared"), subscribe: Set("slides", "shared") }
    | SubscribeOnlyScope => { publish: Set(), subscribe: Set("slides") }
  }

  pure val publishActions = Set("PUBLISH_NAMESPACE", "PUBLISH")
  pure val baseSubscribeActions = Set("SUBSCRIBE_NAMESPACE", "SUBSCRIBE", "FETCH")
  pure val extendedSubscribeActions = Set("REQUEST_UPDATE", "TRACK_STATUS", "SUBSCRIBE_TRACKS")

  pure def scopeActions(prefixes: Set[str], actions: Set[str]): Set[(str, str)] =
    tuples(prefixes, actions)

  pure def mint(req: Request, relay: Relay, role: Role, ignoreScopeAccess: bool): Token = {
    val access = scopeAccess(req.roomScopes)
    val publishGrants =
    if (role == SubscribeOnly) Set()
    else scopeActions(if (ignoreScopeAccess) access.publish.union(access.subscribe) else access.publish, publishActions)
    val subscribeActions =
    if (relay.profile == C4m02) baseSubscribeActions.union(extendedSubscribeActions)
    else baseSubscribeActions
    val subscribeGrants =
    if (role == PublishOnly) Set() else scopeActions(access.subscribe, subscribeActions)
    {
      role: role,
      setup: true,
      grants: publishGrants.union(subscribeGrants),
      lifetime: if (req.lifetime == unspecifiedLifetime or req.lifetime > defaultLifetime)
        defaultLifetime else req.lifetime,
      profile: relay.profile,
      audience: relay.audience,
      revalSecs: req.revalSecs,
    }
  }

  pure def evaluate(req: Request, ignoreScopeAccess: bool): Outcome = {
    val role = resolveRole(req)
    match selectRelay(req.relay, req.profile) {
      | RelayMissing => Denied
      | RelaySelected (relay) =>
      // Both drafts define revalidation. The pinned issuer only provides it on its 02 minter.
      if (canEnter(req)
        and roleAllowed(role, req.membership)
        and (req.lifetime == unspecifiedLifetime or req.lifetime >= 10)
        and (req.revalSecs == unspecifiedReval or relay.profile == C4m02))
        Minted(mint(req, relay, role, ignoreScopeAccess))
      else Denied
    }
  }

  action init = {
    nondet identity = oneOf(Set(Anonymous, GuestSession, SignedIn))
    nondet visibility = oneOf(Set(Public, Authenticated, Private))
    nondet membership = oneOf(if (identity == Anonymous) Set(Nonmember) else Set(Nonmember, Admin, Publisher, Subscriber))
    nondet role = oneOf(Set(DefaultRole, PublishOnly, SubscribeOnly, PubSub))
    nondet roomScopes = oneOf(Set(Legacy, Mixed, SubscribeOnlyScope))
    nondet profile = oneOf(Set(ProfileDefault, ProfileRequested(C4m01), ProfileRequested(C4m02)))
    nondet relay = oneOf(Set(DefaultRelay, Relay01, Relay02, UnknownRelay))
    nondet lifetime = oneOf(if (identity == Anonymous) Set(unspecifiedLifetime) else Set(unspecifiedLifetime, 9, 10, 15, 60))
    nondet revalSecs = oneOf(if (identity == Anonymous) Set(unspecifiedReval) else Set(unspecifiedReval, 0, 15))
    all {
      request' = {
        identity: identity,
        visibility: visibility,
        membership: membership,
        role: role,
        roomScopes: roomScopes,
        lifetime: lifetime,
        profile: profile,
        relay: relay,
        revalSecs: revalSecs,
      },
      outcome' = Pending,
    }
  }

  action step = {
    val decision = evaluate(request, IgnoreScopeAccess)
    all {
      outcome == Pending,
      request' = request,
      outcome' = match decision {
        | Pending => Pending
        | Denied => Denied
        | Minted (token) =>
        if (IssuerBehavior == "denyPublicGuest" and request.identity == GuestSession and request.visibility == Public)
          Denied
        else if (IssuerBehavior == "wrongAudience")
          Minted({ ...token, audience: "relay-01" })
        else Minted(token)
      },
    }
  }

  // Check the known two-relay fixture independently of the route's selection logic.
  pure def expectedProfile(req: Request): Profile =
    if (req.relay == Relay02 or (req.relay == DefaultRelay and req.profile == ProfileRequested(C4m02)))
      C4m02
    else C4m01

  pure def shouldIssue(req: Request): bool = {
    val profile = expectedProfile(req)
    and {
      match req.visibility {
        | Public => true
        | Authenticated => req.identity == SignedIn or (req.identity == GuestSession and req.membership != Nonmember)
        | Private => req.identity != Anonymous and req.membership != Nonmember
      },
      match req.membership {
        | Nonmember => true
        | Admin => true
        | Publisher => req.role.in(Set(DefaultRole, PublishOnly, PubSub))
        | Subscriber => req.role.in(Set(DefaultRole, SubscribeOnly))
      },
      req.lifetime != 9,
      req.relay != UnknownRelay,
      req.profile != ProfileRequested(if (profile == C4m01) C4m02 else C4m01),
      profile == C4m02 or req.revalSecs == unspecifiedReval,
    }
  }

  val IssuanceMatchesPolicy = match outcome {
    | Pending => true
    | Denied => not(shouldIssue(request))
    | Minted (_) => shouldIssue(request)
  }

  pure def whenMinted(result: Outcome, satisfies: (Token) => bool): bool = match result {
    | Pending => true
    | Denied => true
    | Minted (token) => satisfies(token)
  }

  val EntryAndRolePolicy = whenMinted(outcome, token => and {
    request.identity == Anonymous implies request.visibility == Public,
    request.visibility == Private implies request.membership != Nonmember,
    request.visibility == Authenticated and request.membership == Nonmember
    implies request.identity == SignedIn,
    request.membership == Subscriber implies token.role == SubscribeOnly,
    request.membership == Publisher implies token.role != SubscribeOnly,
    request.role != DefaultRole implies token.role == request.role,
    request.role == DefaultRole implies match request.membership {
      | Subscriber => token.role == SubscribeOnly
      | Publisher => token.role == PublishOnly
      | Admin => token.role == PubSub
      | Nonmember => token.role == PubSub
    },
  })

  val PublishWithinRoomScope = whenMinted(outcome, token =>
    token.grants.filter(grant => publishActions.contains(grant._2))
    .forall(grant => scopeAccess(request.roomScopes).publish.contains(grant._1)))

  val SubscriptionWithinRoomScope = whenMinted(outcome, token =>
    token.grants.filter(grant => not(publishActions.contains(grant._2)))
    .forall(grant => scopeAccess(request.roomScopes).subscribe.contains(grant._1)))

  val ProfileAndLifetime = whenMinted(outcome, token => and {
    token.profile == expectedProfile(request),
    token.revalSecs == request.revalSecs,
    token.revalSecs != unspecifiedReval implies token.profile == C4m02,
    token.lifetime >= 10 and token.lifetime <= defaultLifetime,
    request.lifetime.in(Set(10, 15)) implies token.lifetime == request.lifetime,
    request.lifetime.in(Set(unspecifiedLifetime, 60)) implies token.lifetime == defaultLifetime,
    not(request.lifetime == 9),
  })

  val SelectedRelayAudience = whenMinted(outcome, token =>
    token.audience == (if (expectedProfile(request) == C4m01) "relay-01" else "relay-02"))

  // Keep the allowed action names independent of the minting bundles.
  val GrantActionsAreAllowed = whenMinted(outcome, token => {
    val allowed = Set(
      "PUBLISH_NAMESPACE", "PUBLISH",
      "SUBSCRIBE_NAMESPACE", "SUBSCRIBE", "FETCH",
      "REQUEST_UPDATE", "TRACK_STATUS", "SUBSCRIBE_TRACKS",
    )
    token.grants.forall(grant => grant._2.in(allowed))
  })

  pure def includesGrants(grants: Set[(str, str)], prefixes: Set[str], actions: Set[str]): bool =
    prefixes.forall(prefix => actions.forall(operation => grants.contains((prefix, operation))))

  // Check which operations survive the intersection, including setup-only tokens.
  val RoleAndProfileActions = whenMinted(outcome, token => and {
    token.setup,
    token.role == SubscribeOnly implies
    token.grants.forall(grant => not(publishActions.contains(grant._2))),
    token.role == PublishOnly implies token.grants.forall(grant => publishActions.contains(grant._2)),
    token.role != SubscribeOnly implies
    includesGrants(token.grants, scopeAccess(request.roomScopes).publish, publishActions),
    token.role != PublishOnly implies
    includesGrants(token.grants, scopeAccess(request.roomScopes).subscribe, baseSubscribeActions),
    token.profile == C4m01 implies
    token.grants.forall(grant => not(extendedSubscribeActions.contains(grant._2))),
    token.profile == C4m02 and token.role != PublishOnly implies
    includesGrants(token.grants, scopeAccess(request.roomScopes).subscribe, extendedSubscribeActions),
  })
}
