module LengthPrefixedReceive {
  const SecondLength: int
  const FirstLength: int
  const SecondPrefix: int
  const FirstPrefix: int

  const EagerHeaderPop: bool
  const MaxChunk: int

  pure val Assumptions = and {
    FirstLength >= 0,
    SecondLength >= 0,
    FirstPrefix.in(Set(1, 2)),
    SecondPrefix.in(Set(1, 2)),
    MaxChunk > 0,
    EagerHeaderPop.in(Bool)
  }
  assume ValidAssumptions = Assumptions

  pure val FirstSize = FirstPrefix + FirstLength

  pure val SecondSize = SecondPrefix + SecondLength

  pure val WireSize = FirstSize + SecondSize

  var completed: int
  var received: int
  var consumed: int
  var outputs: List[int]

  val stateVars = (received, consumed, completed, outputs)

  action init = all {
    received' = 0,
    consumed' = 0,
    completed' = 0,
    outputs' = []
  }

  // QUIC delivers stream bytes in order, with arbitrary callback boundaries.
  action ReceiveChunk(count) = all {
    count.in(1.to(MaxChunk)),
    received + count <= WireSize,
    received' = received + count,
    consumed' = consumed,
    completed' = completed,
    outputs' = outputs
  }

  val CurrentSize = (if (completed == 0) FirstSize else SecondSize)

  val CurrentPrefix = (if (completed == 0) FirstPrefix else SecondPrefix)

  val Available = received - consumed

  val CanComplete = Available >= CurrentSize

  val CanReadPrefix = Available >= CurrentPrefix

  // DecodeBytes checks the complete length-prefixed value before popping any
  // bytes. EagerHeaderPop is a negative control that removes this guard.
  action TryDecode = all {
    completed < 2,
    received > consumed,
    any {
      all {
        CanComplete,
        consumed' = consumed + CurrentSize,
        completed' = completed + 1,
        outputs' = outputs.append(completed + 1)
      },
      all {
        (not(CanComplete) and EagerHeaderPop) and CanReadPrefix,
        consumed' = consumed + CurrentPrefix,
        completed' = completed,
        outputs' = outputs
      },
      all {
        not(CanComplete) and (not(EagerHeaderPop) or not(CanReadPrefix)),
        consumed' = consumed,
        completed' = completed,
        outputs' = outputs
      }
    },
    received' = received
  }

  action step = any {
    {
      nondet count = 1.to(MaxChunk).oneOf()
      ReceiveChunk(count)
    },
    TryDecode
  }

  temporal SpecFairness = TryDecode.weakFair(stateVars)

  val TypeOK = and {
    received.in(0.to(WireSize)),
    consumed.in(0.to(WireSize)),
    completed.in(0.to(2)),
    outputs.indices().forall(i => outputs[i].in(Set(1, 2)))
  }

  val NoOverread = consumed <= received

  // A failed attempt must leave the current frame, including its prefix,
  // available for a later call when more bytes have arrived.
  val NoEarlyConsumption = consumed == (if (completed == 0) 0 else (if (completed == 1) FirstSize else WireSize))

  val OutputOrder = outputs == [1, 2].slice(0, completed)

  temporal EventuallyParsed = always(received == WireSize implies eventually(completed == 2))
}
