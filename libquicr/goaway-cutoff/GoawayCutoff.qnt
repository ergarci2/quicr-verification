module GoawayCutoff {
  import RequestIds as ids from "../../common/RequestIds"

  type GoawayMode = Sender | Receiver
  type CloseReason = NoClose | InvalidRequestId
  type OutboundGoaway = NotSent | WithoutCutoff | WithCutoff (int)
  type ReceivedCutoff = NoCutoffReceived | CutoffReceived (int)

  const Mode: GoawayMode
  const IncludeCutoff: bool
  const IdParity: int
  const ValidateParity: bool
  const GuardPostSend: bool
  const IncomingCutoffs: Set[int]

  pure val Assumptions = and {
    Mode.in(Set(Sender, Receiver)),
    IdParity.in(ids::StartIds),
    IncomingCutoffs.subseteq(Nat),
    IncludeCutoff.in(Bool),
    GuardPostSend.in(Bool),
    ValidateParity.in(Bool)
  }
  assume ValidAssumptions = Assumptions

  // IDs have peer parity on the sending path and local parity on receipt.
  pure val RequestIds = Set(IdParity, ids::advance(IdParity, 1))

  // The extra ID provides a cutoff after both modeled requests are processed.
  pure val CutoffIds = RequestIds.union(Set(ids::advance(IdParity, 2)))

  var state: {
    outgoing: OutboundGoaway,
    afterSend: Set[int],
    peerNotified: bool,
    issued: Set[int],
    arrived: Set[int],
    rejected: Set[int],
    accepted: Set[int],
    closeReason: CloseReason,
    migrating: bool,
    processed: Set[int],
    receivedCutoff: ReceivedCutoff,
  }

  action init = state' = {
    outgoing: NotSent,
    issued: Set(),
    peerNotified: false,
    arrived: Set(),
    afterSend: Set(),
    accepted: Set(),
    rejected: Set(),
    processed: Set(),
    receivedCutoff: NoCutoffReceived,
    closeReason: NoClose,
    migrating: false,
  }

  val FirstUnprocessed = CutoffIds.exclude(state.processed).filter(id => CutoffIds.forall(lower => lower < id implies lower.in(state.processed))).chooseSome()

  val AdvertisedIds = match state.outgoing {
    | WithCutoff (id) => Set(id)
    | _ => Set()
  }

  // Assume the caller supplies a truthful cutoff when it supplies the field.
  // The pinned source also allows sending the control message without it.
  action SendGoaway = all {
    Mode == Sender,
    state.outgoing == NotSent,
    state' = { ...state, outgoing: if (IncludeCutoff) WithCutoff(FirstUnprocessed) else WithoutCutoff },
  }

  action ReceiveNotice = all {
    state.outgoing != NotSent,
    not(state.peerNotified),
    state' = { ...state, peerNotified: true },
  }

  action IssueRequest = {
    val id = ids::advance(IdParity, state.issued.size())
    all {
      Mode == Sender,
      not(state.peerNotified),
      id.in(RequestIds),
      state' = { ...state, issued: state.issued.union(Set(id)) },
    }
  }

  // Each issued ID can arrive once. Duplicate requests are a separate path.
  // A request can arrive after the local send even if the peer has yet to see it.
  action RequestArrives(id) = {
    val sent = state.outgoing != NotSent
    val reject = sent and (GuardPostSend or AdvertisedIds.exists(cutoff => id >= cutoff))
    all {
      id.in(state.issued.exclude(state.arrived)),
      state' = {
        ...state,
        accepted: if (reject) state.accepted else state.accepted.union(Set(id)),
        rejected: if (reject) state.rejected.union(Set(id)) else state.rejected,
        arrived: state.arrived.union(Set(id)),
        afterSend: if (sent) state.afterSend.union(Set(id)) else state.afterSend,
      },
    }
  }

  // Only processing before the send contributes to its advertised cutoff.
  action ProcessBeforeGoaway(id) = all {
    state.outgoing == NotSent,
    id.in(state.accepted.exclude(state.processed)),
    state' = { ...state, processed: state.processed.union(Set(id)) },
  }

  action ReceivePeerGoaway(id) = all {
    Mode == Receiver,
    state.receivedCutoff == NoCutoffReceived,
    id.in(IncomingCutoffs),
    state' = {
      ...state,
      receivedCutoff: CutoffReceived(id),
      closeReason: (if (ValidateParity and not(ids::hasParity(id, IdParity))) InvalidRequestId else NoClose),
    },
  }

  action StartMigration = all {
    state.receivedCutoff != NoCutoffReceived,
    state.closeReason == NoClose,
    not(state.migrating),
    state' = { ...state, migrating: true },
  }

  action ReceiveAnyGoaway = {
    nondet id = IncomingCutoffs.oneOf()
    ReceivePeerGoaway(id)
  }

  action step = any {
    SendGoaway,
    ReceiveNotice,
    IssueRequest,
    {
      nondet id = RequestIds.oneOf()
      any {
        RequestArrives(id),
        ProcessBeforeGoaway(id)
      }
    },
    ReceiveAnyGoaway,
    StartMigration
  }

  temporal ReceiverSpecFairness = and {
    ReceiveAnyGoaway.weakFair(state),
    StartMigration.weakFair(state)
  }

  val TypeOK = and {
    AdvertisedIds.subseteq(CutoffIds),
    state.issued.subseteq(RequestIds),
    state.peerNotified.in(Bool),
    state.arrived.subseteq(state.issued),
    state.afterSend.subseteq(state.arrived),
    state.accepted.subseteq(state.arrived),
    state.rejected.subseteq(state.arrived),
    state.processed.subseteq(state.accepted.exclude(state.afterSend)),
    match state.receivedCutoff {
      | NoCutoffReceived => true
      | CutoffReceived (id) => id.in(IncomingCutoffs)
    },
    state.migrating.in(Bool)
  }

  val ExactlyOneOutcome = state.arrived == state.accepted.union(state.rejected) and state.accepted.intersect(state.rejected) == Set()

  val ControlGoawayHasRequestId = state.outgoing != WithoutCutoff

  val CutoffReflectsHistory = AdvertisedIds.forall(cutoff =>
    not(cutoff.in(state.processed)) and RequestIds.forall(id => id < cutoff implies id.in(state.processed))
  )

  val NoNewArrivalBelowCutoff = AdvertisedIds.forall(cutoff => state.afterSend.forall(id => id >= cutoff))

  val CutoffRangeRejected = AdvertisedIds.forall(cutoff => state.afterSend.forall(id => id >= cutoff implies id.in(state.rejected)))

  val RejectAllPostGoaway = state.afterSend.subseteq(state.rejected)

  val BadReceivedCutoff = match state.receivedCutoff {
    | NoCutoffReceived => false
    | CutoffReceived (id) => id % 2 != IdParity
  }

  val InvalidParityCloses = BadReceivedCutoff implies state.closeReason == InvalidRequestId

  val NoMigrationOnInvalidCutoff = BadReceivedCutoff implies not(state.migrating)

  temporal ValidCutoffEventuallyMigrates = leadsTo(state.receivedCutoff != NoCutoffReceived and not(BadReceivedCutoff), state.migrating)
}
