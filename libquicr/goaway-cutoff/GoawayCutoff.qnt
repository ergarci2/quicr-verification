module GoawayCutoff {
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
    IdParity.in(Set(0, 1)),
    IncomingCutoffs.subseteq(Nat),
    IncludeCutoff.in(Bool),
    GuardPostSend.in(Bool),
    ValidateParity.in(Bool)
  }
  assume ValidAssumptions = Assumptions

  // IDs have peer parity on the sending path and local parity on receipt.
  pure val RequestIds = Set(IdParity, IdParity + 2)

  // The extra ID provides a cutoff after both modeled requests are processed.
  pure val CutoffIds = RequestIds.union(Set(IdParity + 4))

  var outgoing: OutboundGoaway
  var afterSend: Set[int]
  var peerNotified: bool
  var issued: Set[int]
  var arrived: Set[int]

  var rejected: Set[int]
  var accepted: Set[int]
  var closeReason: CloseReason
  var migrating: bool
  var processed: Set[int]
  var receivedCutoff: ReceivedCutoff

  val stateVars = (outgoing, issued, peerNotified, arrived, afterSend, accepted, rejected, processed, receivedCutoff, closeReason, migrating)

  action init = all {
    outgoing' = NotSent,
    issued' = Set(),
    peerNotified' = false,
    arrived' = Set(),
    afterSend' = Set(),
    accepted' = Set(),
    rejected' = Set(),
    processed' = Set(),
    receivedCutoff' = NoCutoffReceived,
    closeReason' = NoClose,
    migrating' = false
  }

  val FirstUnprocessed = CutoffIds.exclude(processed).filter(id => CutoffIds.forall(lower => lower < id implies lower.in(processed))).chooseSome()

  val AdvertisedIds = match outgoing {
    | WithCutoff (id) => Set(id)
    | _ => Set()
  }

  // Assume the caller supplies a truthful cutoff when it supplies the field.
  // The pinned source also allows sending the control message without it.
  action SendGoaway = all {
    Mode == Sender,
    outgoing == NotSent,
    outgoing' = if (IncludeCutoff) WithCutoff(FirstUnprocessed) else WithoutCutoff,
    issued' = issued,
    peerNotified' = peerNotified,
    arrived' = arrived,
    afterSend' = afterSend,
    accepted' = accepted,
    rejected' = rejected,
    processed' = processed,
    receivedCutoff' = receivedCutoff,
    closeReason' = closeReason,
    migrating' = migrating
  }

  action ReceiveNotice = all {
    outgoing != NotSent,
    not(peerNotified),
    peerNotified' = true,
    outgoing' = outgoing,
    issued' = issued,
    arrived' = arrived,
    afterSend' = afterSend,
    accepted' = accepted,
    rejected' = rejected,
    processed' = processed,
    receivedCutoff' = receivedCutoff,
    closeReason' = closeReason,
    migrating' = migrating
  }

  action IssueRequest = all {
    Mode == Sender,
    not(peerNotified),
    {
      val id = IdParity + 2 * issued.size()
      all {
        id.in(RequestIds),
        issued' = issued.union(Set(id))
      }
    },
    outgoing' = outgoing,
    peerNotified' = peerNotified,
    arrived' = arrived,
    afterSend' = afterSend,
    accepted' = accepted,
    rejected' = rejected,
    processed' = processed,
    receivedCutoff' = receivedCutoff,
    closeReason' = closeReason,
    migrating' = migrating
  }

  // Each issued ID can arrive once. Duplicate requests are a separate path.
  // A request can arrive after the local send even if the peer has yet to see it.
  action RequestArrives(id) = all {
    id.in(issued.exclude(arrived)),
    {
      val reject = outgoing != NotSent and (GuardPostSend or AdvertisedIds.exists(cutoff => id >= cutoff))
      all {
        accepted' = (if (reject) accepted else accepted.union(Set(id))),
        rejected' = (if (reject) rejected.union(Set(id)) else rejected)
      }
    },
    arrived' = arrived.union(Set(id)),
    afterSend' = (if (outgoing != NotSent) afterSend.union(Set(id)) else afterSend),
    outgoing' = outgoing,
    issued' = issued,
    peerNotified' = peerNotified,
    processed' = processed,
    receivedCutoff' = receivedCutoff,
    closeReason' = closeReason,
    migrating' = migrating
  }

  // Only processing before the send contributes to its advertised cutoff.
  action ProcessBeforeGoaway(id) = all {
    outgoing == NotSent,
    id.in(accepted.exclude(processed)),
    processed' = processed.union(Set(id)),
    outgoing' = outgoing,
    issued' = issued,
    peerNotified' = peerNotified,
    arrived' = arrived,
    afterSend' = afterSend,
    accepted' = accepted,
    rejected' = rejected,
    receivedCutoff' = receivedCutoff,
    closeReason' = closeReason,
    migrating' = migrating
  }

  pure def WrongParity(id) = id % 2 != IdParity

  action ReceivePeerGoaway(id) = all {
    Mode == Receiver,
    receivedCutoff == NoCutoffReceived,
    id.in(IncomingCutoffs),
    receivedCutoff' = CutoffReceived(id),
    closeReason' = (if (ValidateParity and WrongParity(id)) InvalidRequestId else NoClose),
    outgoing' = outgoing,
    issued' = issued,
    peerNotified' = peerNotified,
    arrived' = arrived,
    afterSend' = afterSend,
    accepted' = accepted,
    rejected' = rejected,
    processed' = processed,
    migrating' = migrating
  }

  action StartMigration = all {
    receivedCutoff != NoCutoffReceived,
    closeReason == NoClose,
    not(migrating),
    migrating' = true,
    outgoing' = outgoing,
    issued' = issued,
    peerNotified' = peerNotified,
    arrived' = arrived,
    afterSend' = afterSend,
    accepted' = accepted,
    rejected' = rejected,
    processed' = processed,
    receivedCutoff' = receivedCutoff,
    closeReason' = closeReason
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
    ReceiveAnyGoaway.weakFair(stateVars),
    StartMigration.weakFair(stateVars)
  }

  val TypeOK = and {
    AdvertisedIds.subseteq(CutoffIds),
    issued.subseteq(RequestIds),
    peerNotified.in(Bool),
    arrived.subseteq(issued),
    afterSend.subseteq(arrived),
    accepted.subseteq(arrived),
    rejected.subseteq(arrived),
    processed.subseteq(accepted.exclude(afterSend)),
    match receivedCutoff {
      | NoCutoffReceived => true
      | CutoffReceived (id) => id.in(IncomingCutoffs)
    },
    migrating.in(Bool)
  }

  val ExactlyOneOutcome = arrived == accepted.union(rejected) and accepted.intersect(rejected) == Set()

  val ControlGoawayHasRequestId = outgoing != WithoutCutoff

  val CutoffReflectsHistory = AdvertisedIds.forall(cutoff =>
    not(cutoff.in(processed)) and RequestIds.forall(id => id < cutoff implies id.in(processed))
  )

  val NoNewArrivalBelowCutoff = AdvertisedIds.forall(cutoff => afterSend.forall(id => id >= cutoff))

  val CutoffRangeRejected = AdvertisedIds.forall(cutoff => afterSend.forall(id => id >= cutoff implies id.in(rejected)))

  val RejectAllPostGoaway = afterSend.subseteq(rejected)

  val BadReceivedCutoff = match receivedCutoff {
    | NoCutoffReceived => false
    | CutoffReceived (id) => WrongParity(id)
  }

  val InvalidParityCloses = BadReceivedCutoff implies closeReason == InvalidRequestId

  val NoMigrationOnInvalidCutoff = BadReceivedCutoff implies not(migrating)

  temporal ValidCutoffEventuallyMigrates = leadsTo(receivedCutoff != NoCutoffReceived and not(BadReceivedCutoff), migrating)
}
