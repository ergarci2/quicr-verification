module PrivateRoomMembership {
  import RoomTokenPolicy as issuer from "./RoomTokenPolicy"

  const RequireRoomAdmin: bool

  type Actor = Unauthenticated | RoomAdmin | Applicant
  type MembershipWrite = NoWrite | InviteJoin | ExplicitChange ({ actor: Actor, priorRole: issuer::Membership })

  type MintObservation = NotMinted | MintedUsing (MembershipWrite)

  pure val Roles = Set(issuer::Nonmember, issuer::Admin, issuer::Publisher, issuer::Subscriber)
  pure val Actors = Set(Unauthenticated, RoomAdmin, Applicant)

  var state: {
    membership: issuer::Membership,
    lastWrite: MembershipWrite,
    inviteUsed: bool,
    membershipAtMint: MintObservation
  }

  action init = state' = {
    membership: issuer::Nonmember,
    lastWrite: NoWrite,
    inviteUsed: false,
    membershipAtMint: NotMinted
  }

  // Nonmember as the target role deletes the applicant's membership.
  action ChangeMembership(actor, role) = {
    val callerRole =
    if (actor == RoomAdmin) issuer::Admin
    else if (actor == Applicant) state.membership
    else issuer::Nonmember
    all {
      role != state.membership,
      not(RequireRoomAdmin) or callerRole == issuer::Admin,
      state' = {
        ...state,
        membership: role,
        lastWrite: ExplicitChange({ actor: actor, priorRole: callerRole })
      }
    }
  }

  action RedeemInvite = all {
    not(state.inviteUsed),
    state.membership == issuer::Nonmember,
    state' = { ...state, membership: issuer::Publisher, lastWrite: InviteJoin, inviteUsed: true }
  }

  action MintPrivate = {
    val request = {
      identity: issuer::SignedIn, visibility: issuer::Private,
      membership: state.membership, role: issuer::DefaultRole, roomScopes: issuer::Legacy,
      lifetime: issuer::unspecifiedLifetime, profile: issuer::ProfileDefault,
      relay: issuer::DefaultRelay, revalSecs: issuer::unspecifiedReval
    }
    val canMint = match issuer::evaluate(request, false) {
      | Pending => false
      | Denied => false
      | Minted (_) => true
    }
    all {
      canMint,
      state' = { ...state, membershipAtMint: MintedUsing(state.lastWrite) }
    }
  }

  action step = any {
    {
      nondet actor = Actors.oneOf()
      nondet role = Roles.oneOf()
      ChangeMembership(actor, role)
    },
    RedeemInvite,
    MintPrivate
  }

  pure def authorized(write: MembershipWrite): bool = match write {
    | NoWrite => true
    | InviteJoin => true
    | ExplicitChange (change) => change.actor != Unauthenticated and change.priorRole == issuer::Admin
  }

  val MembershipWritesAuthorized = authorized(state.lastWrite)

  // Inspect the membership provenance recorded at issuance even if it changes later.
  val PrivateMintHasAuthorizedMembership = match state.membershipAtMint {
    | NotMinted => true
    | MintedUsing (write) => write != NoWrite and authorized(write)
  }
}
