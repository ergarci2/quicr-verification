module InviteRedemption {
  const RecheckLimit: bool
  const ChargeOnConflict: bool

  type Redemption = { invite: int, user: int }

  pure val Invites = Set(1, 2)
  pure val Users = Set(1, 2)
  pure val Attempts = Set(1, 2)

  var second: Redemption
  var waiting: Set[int]
  var checked: Set[int]
  var members: Set[int]
  var uses: int -> int

  def redemption(id: int): Redemption =
    if (id == 1) { invite: 1, user: 1 } else second

  // Both requests pass the route-level use check on a fresh invite.
  action init = {
    nondet secondInvite = Invites.oneOf()
    nondet secondUser = Users.oneOf()
    all {
      second' = { invite: secondInvite, user: secondUser },
      waiting' = Attempts,
      checked' = Set(),
      members' = Set(),
      uses' = Invites.mapBy(_ => 0),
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
    nondet id = Attempts.oneOf()
    any {
      check(id),
      commit(id),
    }
  }

  val InviteUseLimitRespected = Invites.forall(invite => uses.get(invite) <= 1)

  val OnlyNewMembersConsumeUse = Invites.fold(0, (sum, invite) => sum + uses.get(invite)) == members.size()
}
