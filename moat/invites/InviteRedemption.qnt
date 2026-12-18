module InviteRedemption {
  const RecheckLimit: bool
  const ChargeOnConflict: bool
  const RecheckExpiry: bool
  const ReportExhausted: bool

  type Redemption = { invite: int, user: int }
  type Reply = Joined | AlreadyMember | Exhausted | Expired
  type ReplyDetails = { reply: Reply, inserted: bool, lockedAt: int, exhaustedAtLock: bool }
  type Stage = Waiting | Checked (int) | Responded (ReplyDetails)

  pure val Invites = Set(1, 2)
  pure val Users = Set(1, 2)
  pure val Attempts = Set(1, 2)
  pure val ExpiresAt = 0

  var state: {
    second: Redemption,
    attempts: int -> Stage,
    members: Set[int],
    uses: int -> int,
    now: int
  }

  def redemption(id: int): Redemption =
    if (id == 1) { invite: 1, user: 1 } else state.second

  // Both requests pass the route-level check before they acquire the invite lock.
  action init = {
    nondet secondInvite = Invites.oneOf()
    nondet secondUser = Users.oneOf()
    state' = {
      second: { invite: secondInvite, user: secondUser },
      attempts: Attempts.mapBy(_ => Waiting),
      members: Set(),
      uses: Invites.mapBy(_ => 0),
      now: ExpiresAt
    }
  }

  pure def lockedAt(stage: Stage): int = match stage {
    | Waiting => -1
    | Checked (at) => at
    | Responded (_) => -1
  }

  action check(id: int): bool = {
    val attempt = redemption(id)
    val exhausted = RecheckLimit and state.uses.get(attempt.invite) >= 1
    val priorMember = attempt.user.in(state.members)
    val decision = if (RecheckExpiry and state.now > ExpiresAt)
      Responded({ reply: Expired, inserted: false, lockedAt: state.now, exhaustedAtLock: false })
    else if (exhausted or priorMember)
      Responded({
        reply: if (exhausted and ReportExhausted) Exhausted else AlreadyMember,
        inserted: false, lockedAt: state.now, exhaustedAtLock: exhausted
      })
    else Checked(state.now)
    all {
      state.attempts.get(id) == Waiting,
      Attempts.forall(other =>
        redemption(other).invite != attempt.invite or lockedAt(state.attempts.get(other)) == -1),
      state' = { ...state, attempts: state.attempts.set(id, decision) }
    }
  }

  // Different invites lock different rows; the insert can lose after the membership check.
  action commit(id: int): bool = {
    val attempt = redemption(id)
    val checkedAt = lockedAt(state.attempts.get(id))
    val inserted = not(attempt.user.in(state.members))
    val reportsSuccess = inserted or ChargeOnConflict
    all {
      checkedAt >= 0,
      state' = {
        ...state,
        attempts: state.attempts.set(id, Responded({
          reply: if (reportsSuccess) Joined else AlreadyMember,
          inserted: inserted, lockedAt: checkedAt, exhaustedAtLock: false
        })),
        members: state.members.union(Set(attempt.user)),
        uses: if (reportsSuccess) state.uses.set(attempt.invite, state.uses.get(attempt.invite) + 1) else state.uses
      }
    }
  }

  action Tick = all {
    state.now == ExpiresAt,
    state' = { ...state, now: state.now + 1 }
  }

  action step = any {
    Tick,
    {
      nondet id = Attempts.oneOf()
      any { check(id), commit(id) }
    }
  }

  val InviteUseLimitRespected = Invites.forall(invite => state.uses.get(invite) <= 1)

  val OnlyNewMembersConsumeUse =
    Invites.fold(0, (sum, invite) => sum + state.uses.get(invite)) == state.members.size()

  pure def eachReply(attempts: int -> Stage, property: (ReplyDetails) => bool): bool =
    Attempts.forall(id => match attempts.get(id) {
      | Waiting => true
      | Checked (_) => true
      | Responded (details) => property(details)
    })

  val JoinedReportsInsert =
    eachReply(state.attempts, details => details.reply == Joined implies details.inserted)

  val ExhaustionHasDistinctReply =
    eachReply(state.attempts, details => details.exhaustedAtLock implies details.reply == Exhausted)

  val JoinedWhileInviteLive =
    eachReply(state.attempts, details => details.reply == Joined implies details.lockedAt <= ExpiresAt)
}
