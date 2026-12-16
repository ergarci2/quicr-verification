module SubgroupStreams {
  type SenderPhase = SenderNew | SenderOpen | SenderFinQueued | SenderFin | SenderResetQueued | SenderReset
  type ReceiverPhase = ReceiverOpen | ReceiverFin | ReceiverReset

  const MaxPerStream: int
  const MaxObjectId: int
  const SharedReceiveCursor: bool
  const AllowNonMonotonic: bool

  pure val Assumptions = and {
    MaxObjectId.in(1.to(4)),
    MaxPerStream.in(1.to(3)),
    AllowNonMonotonic.in(Bool),
    SharedReceiveCursor.in(Bool)
  }
  assume ValidAssumptions = Assumptions

  pure val Streams = Set(1, 2)

  pure val ObjectIds = 0.to(MaxObjectId)

  pure val MaxDecoded = (MaxObjectId + 2) * MaxPerStream * Streams.size()

  pure def Group(s) = s

  pure def Subgroup(s) = s - 1

  pure def Last(seq) = seq[seq.length() - 1]

  pure def WireMessage(value) = and {
    value.sourceId.in(ObjectIds),
    value.group.in(Streams),
    value.subgroup.in(Set(0, 1)),
    value.delta.in(ObjectIds)
  }

  var senderPhase: int -> SenderPhase
  var wire: int -> List[{ sourceId: int, group: int, subgroup: int, delta: int }]
  var receiverPhase: int -> ReceiverPhase
  var receivedIds: int -> List[int]
  var sentIds: int -> List[int]

  var globalNext: int
  var receivedSubgroup: int -> int
  var closeCount: int -> int
  var receivedGroup: int -> int
  var endCount: int -> int

  var receiveDuringResetPending: bool

  val stateVars = (senderPhase, receiverPhase, sentIds, wire, receivedIds, receivedGroup, receivedSubgroup, closeCount, endCount, globalNext, receiveDuringResetPending)

  action init = all {
    senderPhase' = Streams.mapBy(s => SenderNew),
    receiverPhase' = Streams.mapBy(s => ReceiverOpen),
    sentIds' = Streams.mapBy(s => []),
    wire' = Streams.mapBy(s => []),
    receivedIds' = Streams.mapBy(s => []),
    receivedGroup' = Streams.mapBy(s => -1),
    receivedSubgroup' = Streams.mapBy(s => -1),
    closeCount' = Streams.mapBy(s => -1),
    endCount' = Streams.mapBy(s => -1),
    globalNext' = -1,
    receiveDuringResetPending' = false
  }

  // PublishObject opens one stream for a previously unseen group/subgroup.
  // Its first delta is the absolute Object ID. Later deltas are the gap
  // between the prior and current Object IDs, minus one when nonzero.
  def RawDelta(s, id) = (if (sentIds.get(s).length() == 0)
    id + 1
  else
    (if (Last(sentIds.get(s)) > id) id else id - Last(sentIds.get(s))))

  def EncodedDelta(s, id) = (if (RawDelta(s, id) > 0) RawDelta(s, id) - 1 else 0)

  def ValidOrder(s, id) = (if (sentIds.get(s).length() == 0) true else id > Last(sentIds.get(s)))

  action Publish(s, id) = all {
    s.in(Streams),
    id.in(ObjectIds),
    senderPhase.get(s).in(Set(SenderNew, SenderOpen)),
    sentIds.get(s).length() < MaxPerStream,
    AllowNonMonotonic or ValidOrder(s, id),
    senderPhase' = senderPhase.set(s, SenderOpen),
    sentIds' = sentIds.set(s, sentIds.get(s).append(id)),
    wire' = wire.set(s, wire.get(s).append({
      sourceId: id,
      group: Group(s),
      subgroup: Subgroup(s),
      delta: EncodedDelta(s, id)
    })),
    receiverPhase' = receiverPhase,
    receivedIds' = receivedIds,
    receivedGroup' = receivedGroup,
    receivedSubgroup' = receivedSubgroup,
    closeCount' = closeCount,
    endCount' = endCount,
    globalNext' = globalNext,
    receiveDuringResetPending' = receiveDuringResetPending
  }

  // The receiver keeps its next Object ID in each stream's RxParseState.
  // SharedReceiveCursor is a negative-control mutation of that design.
  def DecodedId(s) = (if (SharedReceiveCursor)
    (if (globalNext == -1) wire.get(s).head().delta else globalNext + wire.get(s).head().delta)
  else
    (if (receivedIds.get(s).length() == 0)
      wire.get(s).head().delta
    else
      Last(receivedIds.get(s)) + 1 + wire.get(s).head().delta))

  action Receive(s) = all {
    s.in(Streams),
    receiverPhase.get(s) == ReceiverOpen,
    wire.get(s) != [],
    {
      val decoded = DecodedId(s)
      all {
        receivedIds' = receivedIds.set(s, receivedIds.get(s).append(decoded)),
        globalNext' = (if (SharedReceiveCursor) decoded + 1 else globalNext)
      }
    },
    receivedGroup' = (if (receivedIds.get(s).length() == 0)
      receivedGroup.set(s, wire.get(s).head().group)
    else
      receivedGroup),
    receivedSubgroup' = (if (receivedIds.get(s).length() == 0)
      receivedSubgroup.set(s, wire.get(s).head().subgroup)
    else
      receivedSubgroup),
    wire' = wire.set(s, wire.get(s).tail()),
    receiveDuringResetPending' = (receiveDuringResetPending or senderPhase.get(s) == SenderResetQueued),
    senderPhase' = senderPhase,
    receiverPhase' = receiverPhase,
    sentIds' = sentIds,
    closeCount' = closeCount,
    endCount' = endCount
  }

  // EndSubgroup(completed=true) queues FIN behind already enqueued objects.
  action QueueFin(s) = all {
    s.in(Streams),
    senderPhase.get(s) == SenderOpen,
    senderPhase' = senderPhase.set(s, SenderFinQueued),
    endCount' = endCount.set(s, sentIds.get(s).length()),
    receiverPhase' = receiverPhase,
    sentIds' = sentIds,
    wire' = wire,
    receivedIds' = receivedIds,
    receivedGroup' = receivedGroup,
    receivedSubgroup' = receivedSubgroup,
    closeCount' = closeCount,
    globalNext' = globalNext,
    receiveDuringResetPending' = receiveDuringResetPending
  }

  action DeliverFin(s) = all {
    s.in(Streams),
    senderPhase.get(s) == SenderFinQueued,
    receiverPhase.get(s) == ReceiverOpen,
    wire.get(s) == [],
    senderPhase' = senderPhase.set(s, SenderFin),
    receiverPhase' = receiverPhase.set(s, ReceiverFin),
    closeCount' = closeCount.set(s, receivedIds.get(s).length()),
    sentIds' = sentIds,
    wire' = wire,
    receivedIds' = receivedIds,
    receivedGroup' = receivedGroup,
    receivedSubgroup' = receivedSubgroup,
    endCount' = endCount,
    globalNext' = globalNext,
    receiveDuringResetPending' = receiveDuringResetPending
  }

  // The publisher requests an incomplete subgroup reset. The receiver may
  // still consume queued bytes before the reset notification reaches it.
  action QueueReset(s) = all {
    s.in(Streams),
    senderPhase.get(s) == SenderOpen,
    senderPhase' = senderPhase.set(s, SenderResetQueued),
    endCount' = endCount.set(s, sentIds.get(s).length()),
    receiverPhase' = receiverPhase,
    sentIds' = sentIds,
    wire' = wire,
    receivedIds' = receivedIds,
    receivedGroup' = receivedGroup,
    receivedSubgroup' = receivedSubgroup,
    closeCount' = closeCount,
    globalNext' = globalNext,
    receiveDuringResetPending' = receiveDuringResetPending
  }

  // The remote reset notification closes the receiver's stream. Bytes not
  // delivered by then are discarded, while the received prefix remains.
  action DeliverReset(s) = all {
    s.in(Streams),
    senderPhase.get(s) == SenderResetQueued,
    receiverPhase.get(s) == ReceiverOpen,
    senderPhase' = senderPhase.set(s, SenderReset),
    receiverPhase' = receiverPhase.set(s, ReceiverReset),
    wire' = wire.set(s, []),
    closeCount' = closeCount.set(s, receivedIds.get(s).length()),
    sentIds' = sentIds,
    receivedIds' = receivedIds,
    receivedGroup' = receivedGroup,
    receivedSubgroup' = receivedSubgroup,
    globalNext' = globalNext,
    endCount' = endCount,
    receiveDuringResetPending' = receiveDuringResetPending
  }

  action step = any {
    {
      nondet s = Streams.oneOf()
      {
        nondet id = ObjectIds.oneOf()
        Publish(s, id)
      }
    },
    {
      nondet s = Streams.oneOf()
      Receive(s)
    },
    {
      nondet s = Streams.oneOf()
      QueueFin(s)
    },
    {
      nondet s = Streams.oneOf()
      DeliverFin(s)
    },
    {
      nondet s = Streams.oneOf()
      QueueReset(s)
    },
    {
      nondet s = Streams.oneOf()
      DeliverReset(s)
    }
  }

  temporal FairSpecFairness = and {
    Streams.forall(s => Receive(s).weakFair(stateVars)),
    Streams.forall(s => DeliverFin(s).weakFair(stateVars)),
    Streams.forall(s => DeliverReset(s).weakFair(stateVars))
  }

  val TypeOK = and {
    senderPhase.keys() == Streams,
    receiverPhase.keys() == Streams,
    and {
      sentIds.keys() == Streams,
      Streams.forall(i => sentIds.get(i).indices().forall(i1 => sentIds.get(i)[i1].in(ObjectIds)))
    },
    and {
      wire.keys() == Streams,
      Streams.forall(i => wire.get(i).indices().forall(i1 => WireMessage(wire.get(i)[i1])))
    },
    and {
      receivedIds.keys() == Streams,
      Streams.forall(i => receivedIds.get(i).indices().forall(i1 => receivedIds.get(i)[i1].in(0.to(MaxDecoded))))
    },
    and {
      receivedGroup.keys() == Streams,
      Streams.forall(i => receivedGroup.get(i).in(Set(-1).union(Streams)))
    },
    and {
      receivedSubgroup.keys() == Streams,
      Streams.forall(i => receivedSubgroup.get(i).in(Set(-1, 0, 1)))
    },
    and {
      closeCount.keys() == Streams,
      Streams.forall(i => closeCount.get(i).in((-1).to(MaxPerStream)))
    },
    and {
      endCount.keys() == Streams,
      Streams.forall(i => endCount.get(i).in((-1).to(MaxPerStream)))
    },
    globalNext.in(Set(-1).union(0.to(MaxDecoded + 1))),
    receiveDuringResetPending.in(Bool)
  }

  val RoundTripObjectIds = Streams.forall(s =>
    1.to(receivedIds.get(s).length()).forall(i => receivedIds.get(s)[i - 1] == sentIds.get(s)[i - 1])
  )

  val NoCrossStreamHeader = Streams.forall(s =>
    receivedIds.get(s).length() > 0 implies receivedGroup.get(s) == Group(s) and receivedSubgroup.get(s) == Subgroup(s)
  )

  val NoPostCloseDelivery = Streams.forall(s =>
    receiverPhase.get(s) != ReceiverOpen implies receivedIds.get(s).length() == closeCount.get(s)
  )

  val NoPostResetDelivery = Streams.forall(s =>
    receiverPhase.get(s) == ReceiverReset implies receivedIds.get(s).length() == closeCount.get(s)
  )

  val FinDrainsStream = Streams.forall(s =>
    receiverPhase.get(s) == ReceiverFin implies wire.get(s) == [] and receivedIds.get(s).length() == sentIds.get(s).length()
  )

  val NoPublishAfterEnd = Streams.forall(s =>
    senderPhase.get(s).in(Set(SenderFinQueued, SenderFin, SenderResetQueued, SenderReset)) implies sentIds.get(s).length() == endCount.get(s)
  )

  // A deliberate witness check: its violation shows receive can race with
  // a queued but not yet observed reset.
  val NoReceiveDuringQueuedReset = not(receiveDuringResetPending)

  temporal EveryPublishedObjectResolves = Streams.forall(s =>
    always(sentIds.get(s).length() > receivedIds.get(s).length() implies eventually(sentIds.get(s).length() == receivedIds.get(s).length() or receiverPhase.get(s) == ReceiverReset))
  )

  temporal EveryFinResolves = Streams.forall(s =>
    always(senderPhase.get(s) == SenderFinQueued implies eventually(receiverPhase.get(s) == ReceiverFin))
  )

  temporal EveryResetResolves = Streams.forall(s =>
    always(senderPhase.get(s) == SenderResetQueued implies eventually(receiverPhase.get(s) == ReceiverReset))
  )
}
