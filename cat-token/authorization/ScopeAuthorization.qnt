module ScopeAuthorization {
  type MoqtAction = Publish | Subscribe | ClientSetup | Fetch
  type NamespaceMatch = Element (str) | Absent
  type TrackMatch = AnyTrack | ExactTrack (List[int]) | PrefixTrack (List[int])
  type Method = Missing | Connect | Get | LowercaseConnect
  type Scope = { operation: MoqtAction, namespace: List[NamespaceMatch], track: TrackMatch }
  type Request = {
    operation: MoqtAction,
    namespace: List[str],
    track: List[int],
    method: Method,
    methodRestricted: bool
  }

  const Behavior: str

  pure val Scopes: Set[Scope] = Set(
    { operation: Publish, namespace: List(Element("team")), track: ExactTrack(List(1)) },
    { operation: Subscribe, namespace: List(Element("public"), Absent), track: AnyTrack },
    { operation: ClientSetup, namespace: List(), track: AnyTrack },
    { operation: Fetch, namespace: List(Element("team")), track: PrefixTrack(List()) }
  )
  pure val Operations = Set(Publish, Subscribe, ClientSetup, Fetch)
  pure val Namespaces = Set(List(), List("team"), List("team", "east"), List("public"), List("public", "east"))
  pure val Tracks = Set(List(), List(1), List(1, 2), List(2))
  pure val Methods = Set(Missing, Connect, Get, LowercaseConnect)

  var decision: { request: Request, checked: bool, allowed: bool }

  pure def namespaceMatches(scope: Scope, request: Request, ignoreAbsent: bool): bool =
    scope.namespace.indices().forall(i =>
      match scope.namespace[i] {
        | Element (pattern) => if (i < request.namespace.length()) request.namespace[i] == pattern else false
        | Absent => ignoreAbsent or i >= request.namespace.length()
      }
    )

  pure def trackMatches(scope: Scope, request: Request, allowEmptyPrefix: bool): bool =
    match scope.track {
      | AnyTrack => true
      | ExactTrack (pattern) => request.track == pattern
      | PrefixTrack (pattern) =>
      if (pattern.length() == 0) allowEmptyPrefix
      else if (pattern.length() > request.track.length()) false
      else request.track.slice(0, pattern.length()) == pattern
    }

  def scopeAllows(request: Request): bool =
    if (Behavior == "mergeScopes") and {
      Scopes.exists(scope => scope.operation == request.operation),
      Scopes.exists(scope => namespaceMatches(scope, request, false) and trackMatches(scope, request, false))
    } else
      Scopes.exists(scope => and {
        scope.operation == request.operation,
        namespaceMatches(scope, request, Behavior == "ignoreAbsent"),
        trackMatches(scope, request, Behavior == "allowEmptyPrefix")
      })

  def methodAllows(request: Request): bool =
    or {
      not(request.methodRestricted),
      request.method == Connect,
      Behavior == "skipMissingMethod" and request.method == Missing,
    }

  action init = decision' = {
    request: { operation: ClientSetup, namespace: List(), track: List(), method: Missing, methodRestricted: false },
    checked: false,
    allowed: false
  }

  action step = {
    nondet operation = Operations.oneOf()
    nondet namespace = Namespaces.oneOf()
    nondet track = Tracks.oneOf()
    nondet method = Methods.oneOf()
    nondet methodRestricted = Set(false, true).oneOf()
    val request = { operation: operation, namespace: namespace, track: track, method: method, methodRestricted: methodRestricted }
    all {
      not(decision.checked),
      decision' = { request: request, checked: true, allowed: scopeAllows(request) and methodAllows(request) }
    }
  }

  // The expected outcomes for this fixture also require valid requests to succeed.
  pure def fixtureAllows(request: Request): bool = and {
    not(request.methodRestricted) or request.method == Connect,
    match request.operation {
      | Publish => request.namespace.in(Set(List("team"), List("team", "east"))) and request.track == List(1)
      | Subscribe => request.namespace == List("public")
      | ClientSetup => true
      | Fetch => false
    }
  }

  val DecisionsMatchProfile = decision.checked implies (decision.allowed == fixtureAllows(decision.request))
  val OneScopeGrantsRequest = decision.allowed implies
    Scopes.exists(scope => and {
      scope.operation == decision.request.operation,
      namespaceMatches(scope, decision.request, false),
      trackMatches(scope, decision.request, false)
    })
  val RequiredMethodContext = (decision.allowed and decision.request.methodRestricted) implies decision.request.method == Connect
  val NilRequiresAbsentElement = (decision.allowed and decision.request.operation == Subscribe) implies
    decision.request.namespace == List("public")
  val EmptyPrefixDeniesTrack = decision.allowed implies decision.request.operation != Fetch
}
