module FetchEndLocation {
  type FetchEnd = EntireGroup | ThroughObject (int)
  type Phase = Choosing | Chosen | Encoded | Decoded

  const WordModulus: int
  const MaximumEnd: int

  pure val Assumptions = WordModulus > 0 and MaximumEnd.in(0.to(WordModulus - 1))
  assume ValidAssumptions = Assumptions

  pure val EndValues = Set(EntireGroup).union(0.to(MaximumEnd).map(id => ThroughObject(id)))

  var decodedValue: FetchEnd
  var wireValue: int
  var endValue: FetchEnd
  var phase: Phase

  action init = all {
    phase' = Choosing,
    endValue' = EntireGroup,
    wireValue' = 0,
    decodedValue' = EntireGroup
  }

  action ChooseEnd(value) = all {
    phase == Choosing,
    value.in(EndValues),
    phase' = Chosen,
    endValue' = value,
    wireValue' = wireValue,
    decodedValue' = decodedValue
  }

  // SendFetch maps an inclusive end object to the exclusive wire end.
  // An absent object means the whole end group and uses wire object zero.
  action Encode = all {
    phase == Chosen,
    phase' = Encoded,
    wireValue' = match endValue {
      | EntireGroup => 0
      | ThroughObject (id) => (id + 1) % WordModulus
    },
    endValue' = endValue,
    decodedValue' = decodedValue
  }

  // ProcessRequestMessage(kFetch) maps wire object zero to nullopt.
  action Decode = all {
    phase == Encoded,
    phase' = Decoded,
    decodedValue' = if (wireValue == 0) EntireGroup else ThroughObject(wireValue - 1),
    endValue' = endValue,
    wireValue' = wireValue
  }

  action step = any {
    {
      nondet value = EndValues.oneOf()
      ChooseEnd(value)
    },
    Encode,
    Decode
  }

  val TypeOK = and {
    endValue.in(EndValues),
    wireValue.in(0.to(WordModulus - 1)),
    match decodedValue {
      | EntireGroup => true
      | ThroughObject (id) => id.in(0.to(WordModulus - 2))
    }
  }

  val FiniteEndHasNonzeroWire = phase.in(Set(Encoded, Decoded)) and endValue != EntireGroup implies wireValue != 0

  val RoundTrip = phase == Decoded implies decodedValue == endValue
}
