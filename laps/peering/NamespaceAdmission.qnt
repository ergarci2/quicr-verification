module NamespaceAdmission {
  import Lists as lists from "../../common/Lists"

  const EnforcePrefixOverlap: bool
  const DirectionalPublisherMatch: bool

  type Kind = Namespace | Tracks
  type Admission = NoRequest | Accepted | PrefixOverlap | DuplicateSubscription

  pure val Parent = ["a"]
  pure val Child = ["a", "b"]
  pure val Disjoint = ["b"]
  pure val Clients = Set(1, 2)
  pure val Kinds = Set(Namespace, Tracks)
  pure val Prefixes = Set(Parent, Child, Disjoint)
  pure val TrackNamespaces = Prefixes.union(Set(["a", "b", "c"]))

  type Request = { session: int, kind: Kind, prefix: List[str] }

  var state: {
    established: Set[Request],
    result: Admission,
    requiredOverlap: bool,
    forwarded: bool,
    wrongDirection: bool
  }

  action InitWithEstablished(kind: Kind): bool = state' = {
    established: Set({ session: 1, kind: kind, prefix: Parent }),
    result: NoRequest, requiredOverlap: false, forwarded: false, wrongDirection: false
  }

  action init = {
    nondet kind = Kinds.oneOf()
    InitWithEstablished(kind)
  }

  pure def Overlaps(a, b) = lists::hasPrefix(a, b) or lists::hasPrefix(b, a)

  action ReceiveRequest(request: Request): bool = {
    val overlap = state.established.exists(old =>
      old.session == request.session and old.kind == request.kind and Overlaps(old.prefix, request.prefix))
    val exactNamespace = request.kind == Namespace and request.in(state.established)
    val result = if (EnforcePrefixOverlap and overlap) PrefixOverlap
    else if (exactNamespace) DuplicateSubscription else Accepted
    all {
      state.result == NoRequest,
      state' = {
        ...state,
        established: if (result == Accepted) state.established.union(Set(request)) else state.established,
        result: result,
        requiredOverlap: overlap
      }
    }
  }

  // A publisher announced Child. Direction matters when choosing recipients for SUBSCRIBE.
  action ForwardSubscribe(prefix: List[str]): bool = {
    val matches = if (DirectionalPublisherMatch) lists::hasPrefix(prefix, Child) else Overlaps(prefix, Child)
    all {
      not(state.forwarded),
      matches,
      state' = { ...state, forwarded: true, wrongDirection: prefix == Parent }
    }
  }

  action step = any {
    {
      nondet session = Clients.oneOf()
      nondet kind = Kinds.oneOf()
      nondet prefix = Prefixes.oneOf()
      ReceiveRequest({ session: session, kind: kind, prefix: prefix })
    },
    {
      nondet prefix = TrackNamespaces.oneOf()
      ForwardSubscribe(prefix)
    }
  }

  invariant RejectOverlappingRequest = state.requiredOverlap implies state.result == PrefixOverlap

  invariant KeepIndependentRequests = (state.result != NoRequest and not(state.requiredOverlap)) implies
    state.result == Accepted

  invariant PublisherPrefixIsDirectional = not(state.wrongDirection)
}
