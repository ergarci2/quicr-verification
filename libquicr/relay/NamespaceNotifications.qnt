module NamespaceNotifications {
  import Lists as lists from "../../common/Lists"

  type Phase = Unannounced | Announced | Withdrawn
  type Delivery = (int, int, List[str])

  pure val PublishedNamespace = ["a", "b"]

  // Overlapping discovery prefixes belong to different MoQT sessions.
  pure val Requests = Set(
    { session: 1, stream: 0, prefix: ["a"], discovery: true },
    { session: 2, stream: 0, prefix: ["a", "b"], discovery: true },
    { session: 1, stream: 4, prefix: ["a"], discovery: false },
    { session: 3, stream: 0, prefix: ["a", "c"], discovery: true }
  )

  pure val Deliveries = Requests.filter(request =>
    request.discovery and lists::hasPrefix(PublishedNamespace, request.prefix)
  ).map(request =>
    (request.session, request.stream, PublishedNamespace.slice(request.prefix.length(), PublishedNamespace.length()))
  )

  pure val ExpectedDeliveries = Set((1, 0, ["b"]), (2, 0, []))

  var phase: Phase
  var announcedTo: Set[Delivery]
  var withdrawnFrom: Set[Delivery]

  val stateVars = (phase, announcedTo, withdrawnFrom)

  action init = all {
    phase' = Unannounced,
    announcedTo' = Set(),
    withdrawnFrom' = Set()
  }

  // The relay invokes the per-session send API on each modeled session.
  // Each round abstracts successful writes and delivery on the open streams.
  action SendNamespace = all {
    phase == Unannounced,
    phase' = Announced,
    announcedTo' = Deliveries,
    withdrawnFrom' = withdrawnFrom
  }

  action SendNamespaceDone = all {
    phase == Announced,
    phase' = Withdrawn,
    announcedTo' = announcedTo,
    withdrawnFrom' = Deliveries
  }

  action step = any {
    SendNamespace,
    SendNamespaceDone
  }

  temporal FairSpecFairness = and {
    SendNamespace.weakFair(stateVars),
    SendNamespaceDone.weakFair(stateVars)
  }

  invariant NamespaceReachesAllMatches = phase != Unannounced implies announcedTo == ExpectedDeliveries

  invariant NamespaceDoneReachesAllMatches = NamespaceWithdrawn implies withdrawnFrom == ExpectedDeliveries

  observation NamespaceWithdrawn = phase == Withdrawn

  temporal EventuallyWithdrawn = eventually(NamespaceWithdrawn)
}
