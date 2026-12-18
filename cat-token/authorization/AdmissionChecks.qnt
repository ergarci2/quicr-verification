module AdmissionChecks {
  import Lists as lists from "../../common/Lists"

  type ByteMatch = Exact (List[int]) | Prefix (List[int]) | Suffix (List[int])
  type NamespaceMatch = Field (ByteMatch) | End
  type TrackMatch = AllTracks | MatchTrack (ByteMatch)
  type Scope = { actions: Set[int], namespace: List[NamespaceMatch], track: TrackMatch }
  type Target = Session | Namespace (List[List[int]]) | Track ({ namespace: List[List[int]], name: List[int] })
  type Request = { operation: int, target: Target }
  type Envelope = { profile: int, fields: Set[int], scopes: Set[Scope] }

  pure def byteMatches(rule: ByteMatch, value: List[int]): bool = match rule {
    | Exact (pattern) => value == pattern
    | Prefix (pattern) => lists::hasPrefix(value, pattern)
    | Suffix (pattern) => if (pattern.length() <= value.length())
      value.slice(value.length() - pattern.length(), value.length()) == pattern
    else false
  }

  pure def shapeMatches(operation: int, profile: int, target: Target): bool = match target {
    | Session => operation == 1 or (profile == 1 and operation == 0)
    | Namespace (_) => operation.in(Set(2, 3)) or (profile == 2 and operation == 9)
    | Track (_) => operation.in(Set(4, 5, 6, 7, 8))
  }

  pure def scopeWellFormed(scope: Scope): bool =
    scope.actions != Set() and scope.namespace.indices().forall(i =>
      scope.namespace[i] != End or i == scope.namespace.length() - 1)

  pure def namespaceMatches(rules: List[NamespaceMatch], namespace: List[List[int]]): bool =
    rules.indices().forall(i => match rules[i] {
      | Field (rule) => if (i < namespace.length()) byteMatches(rule, namespace[i]) else false
      | End => i == namespace.length()
    })

  pure def scopeAllows(scope: Scope, request: Request, strictNamespace: bool): bool =
    request.operation.in(scope.actions) and (match request.target {
      | Session => true
      | Namespace (namespace) => namespaceMatches(scope.namespace, namespace) and
      (not(strictNamespace) or (scope.track == AllTracks and
        (request.operation == 2 or not(scope.namespace.indices().exists(i => scope.namespace[i] == End)))))
      | Track (track) => namespaceMatches(scope.namespace, track.namespace) and (match scope.track {
        | AllTracks => true
        | MatchTrack (rule) => byteMatches(rule, track.name)
      })
    })

  pure def allows(envelope: Envelope, request: Request, profile: int, strictNamespace: bool): bool =
    envelope.profile == profile and
    (if (profile == 1) envelope.fields == Set() else envelope.fields == Set(0)) and
    envelope.scopes.forall(scopeWellFormed) and
    shapeMatches(request.operation, profile, request.target) and
    envelope.scopes.exists(scope => scopeAllows(scope, request, strictNamespace))

  type Token = {
    id: int, issuer: int, signingIssuer: int, audience: Set[str],
    notBefore: int, expires: int, verified: bool, holder: int
  }
  type Proof = {
    encoding: int, signed: bool, holder: int, tokenHash: int, issuedAt: int,
    protocol: str, request: Request
  }
  type ProofInput = NoProof | Presented (Proof)
  type Relay = { profile: int, issuer: int, audience: str, leeway: int, proofWindow: int }

  pure def claimsFailures(token: Token, relay: Relay, now: int): Set[str] =
    (if (token.verified and token.signingIssuer == token.issuer) Set() else Set("token-signature"))
    .union(if (token.issuer == relay.issuer) Set() else Set("issuer"))
    .union(if (relay.audience.in(token.audience)) Set() else Set("audience"))
    .union(if (now >= token.notBefore - relay.leeway) Set() else Set("not-before"))
    .union(if (now < token.expires + relay.leeway) Set() else Set("expiry"))

  // Encodings 1 and 2 stand for generic JWT and CWT proofs. Encoding 3
  // stands for the C4M 02 COSE_Sign1 proof with the kccs header.
  pure def proofFailures(token: Token, proofInput: ProofInput, request: Request, relay: Relay, now: int): Set[str] =
    match proofInput {
      | NoProof => Set("proof-present")
      | Presented (proof) =>
      (if (if (relay.profile == 1) proof.encoding.in(Set(1, 2)) else proof.encoding == 3)
        Set() else Set("proof-encoding"))
      .union(if (proof.signed) Set() else Set("proof-signature"))
      .union(if (proof.holder == token.holder) Set() else Set("key-binding"))
      .union(if (proof.tokenHash == token.id) Set() else Set("token-binding"))
      .union(if (now >= proof.issuedAt and now - proof.issuedAt <= relay.proofWindow)
        Set() else Set("proof-time"))
      .union(if (proof.protocol == "moqt" and proof.request == request)
        Set() else Set("request-binding"))
    }
}
