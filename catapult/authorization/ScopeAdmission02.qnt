module ScopeAdmission02 {
  import AdmissionChecks.* from "../../cat-token/authorization/AdmissionChecks"

  const StrictNamespace: bool
  const OmitCheck: str

  type Fixture = { claims: Set[Envelope], request: Request, draft: bool, strict: bool }
  type Decision = Pending | Decided ({ expected: bool, allowed: bool })
  var decision: Decision

  pure val unrestricted: Scope = { actions: Set(1, 2, 3, 4, 5, 6, 7, 8, 9), namespace: [], track: AllTracks }
  pure val limited: Scope = { actions: Set(2, 3, 4, 5, 6, 7, 8, 9),
    namespace: [Field(Prefix([1])), Field(Suffix([2])), End],
    track: MatchTrack(Suffix([3])) }

  pure def envelope(scopes: Set[Scope]): Envelope = { profile: 2, fields: Set(0), scopes: scopes }
  pure def sample(scopes: Set[Scope], request: Request, draft: bool, strict: bool): Fixture =
    { claims: Set(envelope(scopes)), request: request, draft: draft, strict: strict }

  pure val ns = [[1, 4], [4, 2]]
  pure val otherNs = [[1, 4], [2, 4]]
  pure def trackRequest(operation: int, namespace: List[List[int]], name: List[int]): Request =
    { operation: operation, target: Track({ namespace: namespace, name: name }) }
  pure def namespaceRequest(operation: int): Request = { operation: operation, target: Namespace(ns) }

  pure val fixtures = Set(
    sample(Set(unrestricted), { operation: 1, target: Session }, true, true),
    sample(Set(unrestricted), { operation: 0, target: Session }, false, false),
    sample(Set(unrestricted), namespaceRequest(9), true, true),
    sample(Set(limited), namespaceRequest(2), true, false),
    sample(Set(limited), namespaceRequest(3), true, false),
    sample(Set(limited), namespaceRequest(9), true, false),
    sample(Set({ ...limited, track: AllTracks }), namespaceRequest(9), true, false),
    sample(Set({ ...limited, track: AllTracks }), namespaceRequest(2), true, true),
    sample(Set(limited), trackRequest(4, ns, [4, 3]), true, true),
    sample(Set(limited), trackRequest(5, ns, [4, 3]), true, true),
    sample(Set(limited), trackRequest(6, ns, [4, 3]), true, true),
    sample(Set(limited), trackRequest(7, ns, [4, 3]), true, true),
    sample(Set(limited), trackRequest(8, ns, [4, 3]), true, true),
    sample(Set(limited), trackRequest(4, otherNs, [4, 3]), false, false),
    sample(Set(limited), trackRequest(4, ns, [3, 4]), false, false),
    sample(Set(limited), trackRequest(4, ns.append([5]), [4, 3]), false, false),
    sample(Set({ ...limited, namespace: [Field(Prefix([1])), Field(Suffix([2]))] }),
      trackRequest(4, ns.append([5]), [4, 3]), true, true),
    sample(Set({ ...unrestricted, actions: Set(99) }), trackRequest(99, ns, [4, 3]), false, false),
    sample(Set(unrestricted, { ...unrestricted, actions: Set(4), namespace: [End, Field(Exact([2]))] }),
      trackRequest(4, ns, [4, 3]), false, false),
    sample(Set({ ...limited, actions: Set(4) }, { ...unrestricted, actions: Set(6) }),
      trackRequest(4, otherNs, [4, 3]), false, false),
    { claims: Set({ ...envelope(Set(unrestricted)), profile: 1, fields: Set() }),
      request: trackRequest(4, ns, [4, 3]), draft: false, strict: false },
    { claims: Set({ ...envelope(Set(unrestricted)), fields: Set(0, 1) }),
      request: trackRequest(4, ns, [4, 3]), draft: false, strict: false },
    // A well-formed alternative can authorize independently of an unknown-key claim set.
    { claims: Set({ ...envelope(Set(unrestricted)), fields: Set(0, 1) }, envelope(Set(limited))),
      request: trackRequest(4, ns, [4, 3]), draft: true, strict: true }
  )

  pure def allowsFixture(fixture: Fixture, strictNamespace: bool, omitCheck: str): bool =
    fixture.claims.exists(claim => {
      val parsed = if (omitCheck == "unknown-key") { ...claim, fields: Set(0) } else claim
      val requested = fixture.request
      if (omitCheck == "same-scope")
        claim.scopes.exists(scope => requested.operation.in(scope.actions))
      and allows({ ...parsed, scopes: parsed.scopes.map(scope =>
        { ...scope, actions: scope.actions.union(Set(requested.operation)) }) }, requested, 2, strictNamespace)
      else allows(parsed, requested, 2, strictNamespace)
    })

  action init = decision' = Pending

  action step = {
    nondet fixture = fixtures.oneOf()
    all {
      decision == Pending,
      decision' = Decided({
        expected: if (StrictNamespace) fixture.strict else fixture.draft,
        allowed: allowsFixture(fixture, StrictNamespace, OmitCheck),
      }),
    }
  }

  val ScopeAdmissionMatchesPolicy = match decision {
    | Pending => true
    | Decided (result) => result.allowed == result.expected
  }
}
