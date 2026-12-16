module StreamTransfer {
  type WriteProgress = { id: int, offset: int }
  type Cursor = Idle | Writing (WriteProgress)

  pure def inFlight(cursor: Cursor): Set[WriteProgress] = match cursor {
    | Idle => Set()
    | Writing (progress) => Set(progress)
  }

  pure def copyRemaining(progress: WriteProgress, objectBytes: int, capacity: int): { bytes: int, cursor: Cursor } = {
    val remaining = objectBytes - progress.offset
    if (capacity < remaining)
      { bytes: capacity, cursor: Writing({ ...progress, offset: progress.offset + capacity }) }
    else
      { bytes: remaining, cursor: Idle }
  }

  pure def hasSendWork(queue: List[int], cursor: Cursor): bool =
    queue != [] or cursor != Idle
}
