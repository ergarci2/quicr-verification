module SubgroupContinuity {
  type Input = AtMaximum | Overflow | MatchingFin | ConflictingFin | ResetPrefix | Adjacent | SameSource | ProvenGap | UnknownGap
  type Outcome = Pending | Decoded (int) | ProtocolViolation | Complete | Malformed | Partial | Appended | ResetAndReopen
  type Fault = Correct | WrapDelta | AcceptAllFin | ResetIsFin | AppendUnknownGap

  const FaultMode: Fault

  // Small word size exercises the same final-value and first-overflow edges
  // as the wire's unsigned 64-bit Object ID.
  pure val MaximumObjectId = 7

  var state: { input: Input, outcome: Outcome }

  action init = state' = { input: AtMaximum, outcome: Pending }

  pure def decode(delta: int): Outcome = {
    val id = MaximumObjectId - 1 + delta + 1
    if (id > MaximumObjectId and FaultMode != WrapDelta)
      ProtocolViolation
    else
      Decoded(id % (MaximumObjectId + 1))
  }

  pure def end(fin: bool, lastObject: int): Outcome =
    if (not(fin))
      if (FaultMode == ResetIsFin) Complete else Partial
    else
      if (lastObject == 2 or FaultMode == AcceptAllFin) Complete else Malformed

  pure def forward(adjacent: bool, sameUpstream: bool, gapKnown: bool): Outcome =
    if (adjacent or sameUpstream or gapKnown or FaultMode == AppendUnknownGap)
      Appended
    else
      ResetAndReopen

  pure def receive(input: Input): Outcome = match input {
    | AtMaximum => decode(0)
    | Overflow => decode(1)
    | MatchingFin => end(true, 2)
    | ConflictingFin => end(true, 3)
    | ResetPrefix => end(false, 1)
    | Adjacent => forward(true, false, false)
    | SameSource => forward(false, true, false)
    | ProvenGap => forward(false, false, true)
    | UnknownGap => forward(false, false, false)
  }

  action step = {
    nondet input = Set(AtMaximum, Overflow, MatchingFin, ConflictingFin, ResetPrefix, Adjacent, SameSource, ProvenGap, UnknownGap).oneOf()
    all {
      state.outcome == Pending,
      state' = { input: input, outcome: receive(input) },
    }
  }

  val MaximumObjectDecodes = state.input == AtMaximum and state.outcome != Pending implies
    state.outcome == Decoded(MaximumObjectId)

  val OverflowClosesSession = state.input == Overflow implies state.outcome == ProtocolViolation

  val ConsistentFinCompletes = state.input == MatchingFin implies state.outcome == Complete

  val ConflictingFinIsMalformed = state.input == ConflictingFin implies state.outcome == Malformed

  val ResetDoesNotClaimCompleteness = state.input == ResetPrefix implies state.outcome == Partial

  val ProvenNextObjectAppends = state.input.in(Set(Adjacent, SameSource, ProvenGap)) implies state.outcome == Appended

  val UnknownGapResetsBeforeForwarding = state.input == UnknownGap implies state.outcome == ResetAndReopen
}
