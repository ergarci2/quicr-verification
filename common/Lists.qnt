module Lists {
  pure def hasPrefix(items: List[a], prefix: List[a]): bool =
    if (prefix == []) true
    else if (prefix.length() > items.length()) false
    else items.slice(0, prefix.length()) == prefix

  pure def elements(items: List[a]): Set[a] = items.indices().map(i => items[i])
}
