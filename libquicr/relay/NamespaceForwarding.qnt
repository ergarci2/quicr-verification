module NamespaceForwarding {
  type RequestKind = Publication | Discovery

  const Kind: RequestKind
  const AcceptUnmatched: bool
  const AutoForward: bool

  pure val Prefix = ["a", "b"]
  pure val Offered = Set(["a"], ["a", "b"], ["a", "b", "c"], ["x", "y", "z"])

  pure def WithinPrefix(namespace) =
    if (namespace.length() < Prefix.length()) false
    else namespace.slice(0, Prefix.length()) == Prefix

  pure val SentSuffixes = Offered.filter(namespace =>
    WithinPrefix(namespace) or (AcceptUnmatched and namespace.length() >= Prefix.length())
  ).map(namespace => namespace.slice(Prefix.length(), namespace.length()))

  var replied: bool
  var suffixes: Set[List[str]]
  var forwardedOnSubscription: bool

  action init = all {
    replied' = false,
    suffixes' = Set(),
    forwardedOnSubscription' = false
  }

  // The application supplies namespaces for discovery. Publication acceptance
  // sends its acknowledgement and leaves forwarding to the application.
  action Resolve = all {
    not(replied),
    replied' = true,
    suffixes' = if (Kind == Discovery) SentSuffixes else Set(),
    forwardedOnSubscription' = (Kind == Publication and AutoForward)
  }

  action step = Resolve

  temporal FairSpecFairness = Resolve.weakFair((replied, suffixes, forwardedOnSubscription))

  val NoAutomaticForward = not(forwardedOnSubscription)

  val MatchingSuffixes = (Kind == Discovery and replied) implies suffixes == Set([], ["c"])

  temporal EventuallyReplied = eventually(replied)
}
