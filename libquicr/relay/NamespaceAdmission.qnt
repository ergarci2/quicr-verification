module NamespaceAdmission {
  import Lists as lists from "../../common/Lists"

  type Kind = SubscribeNamespace | SubscribeTracks
  type Policy = DraftRules | DelegateOverlapToApplication | SkipAuthorization
  type Decision = Pending | Accepted | PrefixOverlap | Unauthorized
  type Request = { session: int, kind: Kind, prefix: List[str] }

  const AdmissionPolicy: Policy
  const IncumbentKind: Kind

  pure val Established: Request = { session: 1, kind: IncumbentKind, prefix: ["room", "main"] }
  pure val Root = { ...Established, prefix: [] }
  pure val Ancestor = { ...Established, prefix: ["room"] }
  pure val Descendant = { ...Established, prefix: ["room", "main", "camera"] }
  pure val OtherKind = {
    ...Established, kind: if (IncumbentKind == SubscribeNamespace) SubscribeTracks else SubscribeNamespace
  }
  pure val OtherSession = { ...Established, session: 2 }
  pure val Unrelated = { ...Established, prefix: ["somewhere"] }
  pure val Denied = { ...Established, prefix: ["restricted"] }
  pure val Conflicts = Set(Established, Root, Ancestor, Descendant)
  pure val Candidates = Conflicts.union(Set(OtherKind, OtherSession, Unrelated, Denied))

  var state: {
    live: Set[Request], cancelled: bool, attempted: Request, decision: Decision
  }

  action init = state' = { live: Set(Established), cancelled: false, attempted: Established, decision: Pending }

  action Cancel = all {
    state.decision == Pending, not(state.cancelled),
    state' = { ...state, live: Set(), cancelled: true }
  }

  pure def Overlaps(a: Request, b: Request): bool =
    a.session == b.session and a.kind == b.kind and
    (lists::hasPrefix(a.prefix, b.prefix) or lists::hasPrefix(b.prefix, a.prefix))

  action Attempt(request) = {
    // f625f685 delegates this decision to the application. A permissive app is a source-derived control.
    val decision = if (AdmissionPolicy != DelegateOverlapToApplication
      and state.live.exists(existing => Overlaps(request, existing)))
      PrefixOverlap
    else if (request == Denied and AdmissionPolicy != SkipAuthorization) Unauthorized
    else Accepted
    all {
      state.decision == Pending,
      state' = { ...state, attempted: request, decision: decision,
        live: if (decision == Accepted) state.live.union(Set(request)) else state.live }
    }
  }

  action step = any {
    Cancel,
    {
      nondet request = Candidates.oneOf()
      Attempt(request)
    }
  }

  // Literal fixture groups independently encode which requests should be refused.
  val SameKindSessionOverlapRejected = state.decision != Pending and not(state.cancelled) and
    Conflicts.contains(state.attempted) implies state.decision == PrefixOverlap and state.live == Set(Established)

  val IndependentRequestsAccepted = state.decision != Pending and state.attempted != Denied and
    (state.cancelled or Set(OtherKind, OtherSession, Unrelated).contains(state.attempted)) implies
    state.decision == Accepted and state.live.contains(state.attempted)

  val AuthorizationDenialIsIndependent = state.decision != Pending and state.attempted == Denied implies
    state.decision == Unauthorized and not(state.live.contains(Denied))
}
