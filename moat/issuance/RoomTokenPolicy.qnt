module RoomTokenPolicy {
  const IgnoreScopeAccess: bool

  type Identity = Anonymous | GuestSession | SignedIn
  type Visibility = Public | Authenticated | Private
  type Membership = Nonmember | Admin | Publisher | Subscriber
  type Role = DefaultRole | PublishOnly | SubscribeOnly | PubSub
  type RoomScopes = Legacy | Mixed | SubscribeOnlyScope
  type Profile = C4m01 | C4m02

  type Request = {
    identity: Identity,
    visibility: Visibility,
    membership: Membership,
    role: Role,
    roomScopes: RoomScopes,
    lifetime: int,
    profile: Profile,
    compatibleRelay: bool,
    reval: bool,
  }

  type Token = { role: Role, setup: bool, grants: Set[(str, str)], lifetime: int, reval: bool }
  type Outcome = Pending | Denied | Minted (Token)

  var request: Request
  var outcome: Outcome

  pure val defaultLifetime = 30
  pure val unspecifiedLifetime = -1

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

  pure def publishPrefixes(scopes: RoomScopes): Set[str] = match scopes {
    | Legacy => Set("room")
    | Mixed => Set("camera", "shared")
    | SubscribeOnlyScope => Set()
  }

  pure def subscribePrefixes(scopes: RoomScopes): Set[str] = match scopes {
    | Legacy => Set("room")
    | Mixed => Set("slides", "shared")
    | SubscribeOnlyScope => Set("slides")
  }

  pure val publishActions = Set("PUBLISH_NAMESPACE", "PUBLISH")
  pure val baseSubscribeActions = Set("SUBSCRIBE_NAMESPACE", "SUBSCRIBE", "FETCH")
  pure val extendedSubscribeActions = Set("REQUEST_UPDATE", "TRACK_STATUS", "SUBSCRIBE_TRACKS")

  pure def scopeActions(prefixes: Set[str], actions: Set[str]): Set[(str, str)] =
    tuples(prefixes, actions)

  pure def mint(req: Request, role: Role, ignoreScopeAccess: bool): Token = {
    val publish = publishPrefixes(req.roomScopes)
    val subscribe = subscribePrefixes(req.roomScopes)
    val publishGrants =
    if (role == SubscribeOnly) Set()
    else scopeActions(if (ignoreScopeAccess) publish.union(subscribe) else publish, publishActions)
    val subscribeActions =
    if (req.profile == C4m02) baseSubscribeActions.union(extendedSubscribeActions)
    else baseSubscribeActions
    val subscribeGrants =
    if (role == PublishOnly) Set() else scopeActions(subscribe, subscribeActions)
    {
      role: role,
      setup: true,
      grants: publishGrants.union(subscribeGrants),
      lifetime: if (req.lifetime == unspecifiedLifetime or req.lifetime > defaultLifetime)
        defaultLifetime else req.lifetime,
      reval: req.reval,
    }
  }

  pure def evaluate(req: Request, ignoreScopeAccess: bool): Outcome = {
    val role = resolveRole(req)
    if (canEnter(req)
      and roleAllowed(role, req.membership)
      and (req.lifetime == unspecifiedLifetime or req.lifetime >= 10)
      and req.compatibleRelay
      and (not(req.reval) or req.profile == C4m02))
      Minted(mint(req, role, ignoreScopeAccess))
    else Denied
  }

  action init = {
    nondet identity = oneOf(Set(Anonymous, GuestSession, SignedIn))
    nondet visibility = oneOf(Set(Public, Authenticated, Private))
    nondet membership = oneOf(if (identity == Anonymous) Set(Nonmember) else Set(Nonmember, Admin, Publisher, Subscriber))
    nondet role = oneOf(Set(DefaultRole, PublishOnly, SubscribeOnly, PubSub))
    nondet roomScopes = oneOf(Set(Legacy, Mixed, SubscribeOnlyScope))
    nondet profile = oneOf(Set(C4m01, C4m02))
    nondet compatibleRelay = oneOf(Bool)
    nondet lifetime = oneOf(if (identity == Anonymous) Set(unspecifiedLifetime) else Set(unspecifiedLifetime, 9, 10, 15, 60))
    nondet reval = oneOf(if (identity == Anonymous) Set(false) else Bool)
    all {
      request' = {
        identity: identity,
        visibility: visibility,
        membership: membership,
        role: role,
        roomScopes: roomScopes,
        lifetime: lifetime,
        profile: profile,
        compatibleRelay: compatibleRelay,
        reval: reval,
      },
      outcome' = Pending,
    }
  }

  action step = all {
    outcome == Pending,
    request' = request,
    outcome' = evaluate(request, IgnoreScopeAccess),
  }

  val EntryAndRolePolicy = match outcome {
    | Pending => true
    | Denied => true
    | Minted (token) => and {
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
    }
  }

  val PublishWithinRoomScope = match outcome {
    | Pending => true
    | Denied => true
    | Minted (token) =>
    token.grants.filter(grant => publishActions.contains(grant._2))
    .forall(grant => publishPrefixes(request.roomScopes).contains(grant._1))
  }

  val SubscriptionWithinRoomScope = match outcome {
    | Pending => true
    | Denied => true
    | Minted (token) =>
    token.grants.filter(grant => not(publishActions.contains(grant._2)))
    .forall(grant => subscribePrefixes(request.roomScopes).contains(grant._1))
  }

  val ProfileAndLifetime = match outcome {
    | Pending => true
    | Denied => true
    | Minted (token) => and {
      request.compatibleRelay,
      token.reval == request.reval,
      token.reval implies request.profile == C4m02,
      token.lifetime >= 10 and token.lifetime <= defaultLifetime,
      request.lifetime.in(Set(10, 15)) implies token.lifetime == request.lifetime,
      request.lifetime.in(Set(unspecifiedLifetime, 60)) implies token.lifetime == defaultLifetime,
      not(request.lifetime == 9),
    }
  }

  // Keep the allowed action names independent of the minting bundles.
  val GrantActionsAreAllowed = match outcome {
    | Pending => true
    | Denied => true
    | Minted (token) => {
      val allowed = Set(
        "PUBLISH_NAMESPACE", "PUBLISH",
        "SUBSCRIBE_NAMESPACE", "SUBSCRIBE", "FETCH",
        "REQUEST_UPDATE", "TRACK_STATUS", "SUBSCRIBE_TRACKS",
      )
      token.grants.forall(grant => grant._2.in(allowed))
    }
  }

  // Check which operations survive the intersection, including setup-only tokens.
  val RoleAndProfileActions = match outcome {
    | Pending => true
    | Denied => true
    | Minted (token) => and {
      token.setup,
      token.role == SubscribeOnly implies
      token.grants.forall(grant => not(publishActions.contains(grant._2))),
      token.role == PublishOnly implies token.grants.forall(grant => publishActions.contains(grant._2)),
      token.role != SubscribeOnly implies
      publishPrefixes(request.roomScopes).forall(prefix =>
        publishActions.forall(operation => token.grants.contains((prefix, operation)))),
      token.role != PublishOnly implies
      subscribePrefixes(request.roomScopes).forall(prefix =>
        baseSubscribeActions.forall(operation => token.grants.contains((prefix, operation)))),
      request.profile == C4m01 implies
      token.grants.forall(grant => not(extendedSubscribeActions.contains(grant._2))),
      request.profile == C4m02 and token.role != PublishOnly implies
      subscribePrefixes(request.roomScopes).forall(prefix =>
        extendedSubscribeActions.forall(operation => token.grants.contains((prefix, operation)))),
    }
  }
}
