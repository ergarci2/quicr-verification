module SetFunctions {
  pure def isInjective(domain: Set[a], key: (a) => b): bool =
    domain.map(key).size() == domain.size()
}
