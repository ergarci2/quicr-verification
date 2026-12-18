module ControlStreamCredit {
  const ReserveForControl: bool
  const PreferControl: bool

  pure val Roles = Set("control", "subgroup")

  var state: {
    streamLimit: int, open: Set[str], streamCredit: Set[str], connLimit: int, sent: Set[str],
    aliasKnown: bool, subgroupReceived: bool, subgroupConsumed: bool, dataOvertookControl: bool
  }

  action init = state' = {
    streamLimit: 0, open: Set(), streamCredit: Set(), connLimit: 0, sent: Set(),
    aliasKnown: false, subgroupReceived: false, subgroupConsumed: false, dataOvertookControl: false
  }

  action GrantStreamSlot = all {
    state.streamLimit < 2,
    state' = { ...state, streamLimit: state.streamLimit + 1 }
  }

  action OpenStream(role) = all {
    role.in(Roles.exclude(state.open)), state.open.size() < state.streamLimit,
    state' = { ...state, open: state.open.union(Set(role)) }
  }

  action GrantStreamByte(role) = all {
    role.in(state.open.exclude(state.streamCredit)),
    state' = { ...state, streamCredit: state.streamCredit.union(Set(role)) }
  }

  action GrantInitialConnectionBytes(bytes) = all {
    state.connLimit == 0, bytes.in(1.to(2)),
    state' = { ...state, connLimit: bytes }
  }

  // A receiver waiting for the alias cannot release connection credit for the buffered subgroup.
  action ReplenishConnectionByte = all {
    state.connLimit == 1, state.aliasKnown,
    state' = { ...state, connLimit: 2 }
  }

  val ConnectionBytes = state.connLimit - state.sent.size()

  def CanSend(role) = role.in(state.streamCredit.exclude(state.sent)) and ConnectionBytes > 0

  val ControlPending = not("control".in(state.sent))

  action SendControl = all {
    CanSend("control"),
    state' = { ...state, sent: state.sent.union(Set("control")) }
  }

  action SendSubgroup = all {
    CanSend("subgroup"),
    not(ReserveForControl and ControlPending) or ConnectionBytes > 1,
    not(PreferControl and CanSend("control")),
    state' = { ...state, sent: state.sent.union(Set("subgroup")), dataOvertookControl: CanSend("control") }
  }

  // The different QUIC streams can reach the receiver out of order.
  action DeliverAlias = all {
    "control".in(state.sent), not(state.aliasKnown),
    state' = { ...state, aliasKnown: true }
  }

  action ReceiveSubgroup = all {
    "subgroup".in(state.sent), not(state.subgroupReceived),
    state' = { ...state, subgroupReceived: true }
  }

  action ConsumeSubgroup = all {
    state.aliasKnown, state.subgroupReceived, not(state.subgroupConsumed),
    state' = { ...state, subgroupConsumed: true }
  }

  action step = any {
    GrantStreamSlot, GrantInitialConnectionBytes(1), GrantInitialConnectionBytes(2), ReplenishConnectionByte,
    {
      nondet role = Roles.oneOf()
      any { OpenStream(role), GrantStreamByte(role) }
    },
    SendControl, SendSubgroup, DeliverAlias, ReceiveSubgroup, ConsumeSubgroup
  }

  val IndependentCreditRespected = and {
    state.open.size() <= state.streamLimit, state.streamCredit.subseteq(state.open),
    state.sent.subseteq(state.streamCredit), ConnectionBytes >= 0
  }

  // Draft 18 §11.4.2 preserves shared credit for the control stream that supplies the alias.
  val NoAliasCreditDeadlock = state.subgroupReceived and ControlPending implies ConnectionBytes > 0

  // Preference when both can send follows the scheduling recommendation in Draft 18 §7.2.
  val ControlWinsWhenBothEligible = not(state.dataOvertookControl)
  val ConsumedSubgroupHasAlias = state.subgroupConsumed implies state.aliasKnown

  temporal FairSpecFairness = and {
    GrantStreamSlot.weakFair(state), GrantInitialConnectionBytes(1).weakFair(state),
    ReplenishConnectionByte.weakFair(state),
    Roles.forall(role => OpenStream(role).weakFair(state) and GrantStreamByte(role).weakFair(state)),
    SendControl.weakFair(state), SendSubgroup.weakFair(state), DeliverAlias.weakFair(state),
    ReceiveSubgroup.weakFair(state), ConsumeSubgroup.weakFair(state)
  }

  temporal SubgroupEventuallyConsumed = eventually(state.subgroupConsumed)
}
