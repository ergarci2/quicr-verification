module FramingModeGuard {
  type Framing = Explicit | Zero
  type FramingOverride = Omitted | Override (Framing)
  type AttemptResult = NotAttempted | Accepted | Rejected
  type Phase = New | Open | Decided

  // One open subgroup stream has already sent a header and first object.
  // RequestedType stands for a per-object StreamHeaderProperties::GetType()
  // override; omitted means reuse the stored framing without an override.
  const RejectChangedFraming: bool
  const RequestedType: FramingOverride

  pure val HeaderFraming = Explicit
  pure val ExplicitOverride = Override(Explicit)
  pure val ZeroOverride = Override(Zero)

  pure val Assumptions = RequestedType.in(Set(Omitted, ExplicitOverride, ZeroOverride)) and RejectChangedFraming.in(Bool)
  assume ValidAssumptions = Assumptions

  var attemptResult: AttemptResult
  var objectTypes: List[Framing]
  var phase: Phase

  val stateVars = (phase, objectTypes, attemptResult)

  action init = all {
    phase' = New,
    objectTypes' = [],
    attemptResult' = NotAttempted
  }

  action OpenSubgroup = all {
    phase == New,
    phase' = Open,
    objectTypes' = [HeaderFraming],
    attemptResult' = attemptResult
  }

  // PublishObject checks a supplied override against StreamInfo.properties.
  // An accepted object still uses the stored properties for serialization.
  pure val FramingChanged = match RequestedType {
    | Omitted => false
    | Override (framing) => framing != HeaderFraming
  }

  action AttemptSecondObject = {
    val reject = RejectChangedFraming and FramingChanged
    all {
      phase == Open,
      phase' = Decided,
      attemptResult' = if (reject) Rejected else Accepted,
      objectTypes' = if (reject) objectTypes else objectTypes.append(HeaderFraming)
    }
  }

  action step = any {
    OpenSubgroup,
    AttemptSecondObject
  }

  temporal SpecFairness = and {
    OpenSubgroup.weakFair(stateVars),
    AttemptSecondObject.weakFair(stateVars)
  }

  val NoAcceptedFramingChange = phase == Decided and FramingChanged implies attemptResult == Rejected

  val SameOrOmittedModeAccepted = phase == Decided and not(FramingChanged) implies attemptResult == Accepted

  val ObjectsUseHeaderFraming = 1.to(objectTypes.length()).forall(i => objectTypes[i - 1] == HeaderFraming)

  val RejectedAttemptAddsNoObject = attemptResult == Rejected implies objectTypes.length() == 1

  temporal EventuallyDecided = eventually(phase == Decided)
}
