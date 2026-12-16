module RequestIds {
  // MoQT clients start at zero, servers at one, and each advances by two.
  pure val ClientStart = 0
  pure val StartIds = Set(ClientStart, 1)

  pure def advance(id: int, count: int): int = id + 2 * count

  pure def hasParity(id: int, parity: int): bool = id % 2 == parity
}
