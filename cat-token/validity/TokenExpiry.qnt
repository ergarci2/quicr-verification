module TokenExpiry {
  type Decision = Unchecked | Checked ({ now: int, passesExpiryCheck: bool })

  const ExclusiveExpiry: bool

  var decision: Decision

  pure val Expiry = 10

  action init = decision' = Unchecked

  action step = {
    nondet now = Set(Expiry - 1, Expiry, Expiry + 1).oneOf()
    val passes = if (ExclusiveExpiry) now < Expiry else now <= Expiry
    decision' = Checked({ now: now, passesExpiryCheck: passes })
  }

  val ExpirationIsExclusive = match decision {
    | Unchecked => true
    | Checked (result) => result.passesExpiryCheck == (result.now < Expiry)
  }
}
