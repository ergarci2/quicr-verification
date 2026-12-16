module LengthOverflow {
  const WordModulus: int
  const PrefixBytes: int
  const PayloadLength: int
  const MaxBuffered: int
  const GuardLength: bool

  pure val Assumptions = and {
    WordModulus > 0,
    PrefixBytes.in(1.to(9)),
    PayloadLength.in(0.to(WordModulus - 1)),
    MaxBuffered >= 0
  }
  assume ValidAssumptions = Assumptions

  var buffered: int
  var accepted: bool

  action init = all {
    buffered' = 0,
    accepted' = false
  }

  action ReceiveByte = all {
    buffered < MaxBuffered,
    buffered' = buffered + 1,
    accepted' = accepted
  }

  // The source's uv_len + uint64_t(len) wraps modulo its unsigned word size.
  pure val WrappedRequired = (PrefixBytes + PayloadLength) % WordModulus

  action TryDecode = all {
    buffered >= PrefixBytes,
    not(accepted),
    accepted' = if (GuardLength) PayloadLength <= buffered - PrefixBytes else buffered >= WrappedRequired,
    buffered' = buffered
  }

  action step = any {
    ReceiveByte,
    TryDecode
  }

  val TypeOK = buffered.in(0.to(MaxBuffered)) and accepted.in(Bool)

  // A decoder may accept only when every declared payload byte is present.
  val NoTruncatedAcceptance = accepted implies buffered >= PrefixBytes + PayloadLength
}
