module InviteRedemption {
  const RecheckLimit: bool
  const ChargeOnConflict: bool

  type Redemption = { invite: int, user: int }

  var second: Redemption
  var waiting: Set[int]
  var checked: Set[int]
  var members: Set[int]
  var uses: int -> int

  def redemption(id: int): Redemption =
    if (id == 1) { invite: 1, user: 1 } else second

  // Both requests pass the route-level use check on a fresh invite.
  action init = {
    nondet secondInvite = oneOf(Set(1, 2))
    nondet secondUser = oneOf(Set(1, 2))
    all {
      second' = { invite: secondInvite, user: secondUser },
      waiting' = Set(1, 2),
      checked' = Set(),
      members' = Set(),
      uses' = Map(1 -> 0, 2 -> 0),
    }
  }

  action check(id: int): bool = {
    val attempt = redemption(id)
    val mayInsert =
    not(members.contains(attempt.user))
    and (not(RecheckLimit) or uses.get(attempt.invite) == 0)
    all {
      waiting.contains(id),
      checked.forall(other => redemption(other).invite != attempt.invite),
      second' = second,
      waiting' = waiting.exclude(Set(id)),
      checked' = if (mayInsert) checked.union(Set(id)) else checked,
      members' = members,
      uses' = uses,
    }
  }

  // Different invites lock different rows. The membership insert can lose to
  // another transaction after this transaction checked for an existing row.
  action commit(id: int): bool = {
    val attempt = redemption(id)
    val inserted = not(members.contains(attempt.user))
    all {
      checked.contains(id),
      second' = second,
      waiting' = waiting,
      checked' = checked.exclude(Set(id)),
      members' = members.union(Set(attempt.user)),
      uses' = if (inserted or ChargeOnConflict)
        uses.set(attempt.invite, uses.get(attempt.invite) + 1) else uses,
    }
  }

  action step = {
    nondet id = oneOf(Set(1, 2))
    any {
      check(id),
      commit(id),
    }
  }

  val InviteUseLimitRespected = uses.get(1) <= 1 and uses.get(2) <= 1

  val OnlyNewMembersConsumeUse = uses.get(1) + uses.get(2) == members.size()
}
