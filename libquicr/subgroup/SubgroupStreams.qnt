module SubgroupStreams {
  import Lists as lists from "../../common/Lists"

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

  type WireObject = { sourceId: int, group: int, subgroup: int, delta: int }

  pure def WireMessage(value: WireObject): bool = and {
    value.sourceId.in(ObjectIds),
    value.group.in(Streams),
    value.subgroup.in(Set(0, 1)),
    value.delta.in(ObjectIds)
  }

  type Stream = {
    senderPhase: SenderPhase, receiverPhase: ReceiverPhase, wire: List[WireObject],
    sentIds: List[int], receivedIds: List[int], receivedGroup: int, receivedSubgroup: int,
    closeCount: int, endCount: int
  }
  var state: { streams: int -> Stream, globalNext: int, receiveDuringResetPending: bool }

  action init = state' = {
    streams: Streams.mapBy(s => {
      senderPhase: SenderNew, receiverPhase: ReceiverOpen, wire: [], sentIds: [], receivedIds: [],
      receivedGroup: -1, receivedSubgroup: -1, closeCount: -1, endCount: -1
    }),
    globalNext: -1,
    receiveDuringResetPending: false
  }

  def StreamAt(s) = state.streams.get(s)

  // PublishObject opens one stream for a previously unseen group/subgroup.
  // Its first delta is the absolute Object ID. Later deltas are the gap
  // between the prior and current Object IDs, minus one when nonzero.
  pure def RawDelta(sentIds, id) = if (sentIds == [])
    id + 1
  else
    if (Last(sentIds) > id) id else id - Last(sentIds)

  pure def EncodedDelta(sentIds, id) = {
    val delta = RawDelta(sentIds, id)
    if (delta > 0) delta - 1 else 0
  }

  pure def ValidOrder(sentIds, id) = if (sentIds == []) true else id > Last(sentIds)

  action Publish(s, id) = all {
    s.in(Streams),
    id.in(ObjectIds),
    StreamAt(s).senderPhase.in(Set(SenderNew, SenderOpen)),
    StreamAt(s).sentIds.length() < MaxPerStream,
    AllowNonMonotonic or ValidOrder(StreamAt(s).sentIds, id),
    state' = {
      ...state,
      streams: state.streams.setBy(s, stream => {
        ...stream,
        senderPhase: SenderOpen,
        sentIds: stream.sentIds.append(id),
        wire: stream.wire.append({
          sourceId: id, group: Group(s), subgroup: Subgroup(s), delta: EncodedDelta(stream.sentIds, id)
        })
      })
    }
  }

  // The receiver keeps its next Object ID in each stream's RxParseState.
  // SharedReceiveCursor is a negative-control mutation of that design.
  def DecodedId(stream, delta) = if (SharedReceiveCursor)
    (if (state.globalNext == -1) delta else state.globalNext + delta)
  else
    (if (stream.receivedIds == []) delta else Last(stream.receivedIds) + 1 + delta)

  action Receive(s) = all {
    s.in(Streams),
    StreamAt(s).receiverPhase == ReceiverOpen,
    StreamAt(s).wire != [],
    {
      val stream = StreamAt(s)
      val message = stream.wire.head()
      val decoded = DecodedId(stream, message.delta)
      val first = stream.receivedIds == []
      state' = {
        ...state,
        streams: state.streams.set(s, {
          ...stream,
          receivedIds: stream.receivedIds.append(decoded),
          receivedGroup: if (first) message.group else stream.receivedGroup,
          receivedSubgroup: if (first) message.subgroup else stream.receivedSubgroup,
          wire: stream.wire.tail()
        }),
        globalNext: if (SharedReceiveCursor) decoded + 1 else state.globalNext,
        receiveDuringResetPending: state.receiveDuringResetPending or stream.senderPhase == SenderResetQueued
      }
    }
  }

  action QueueEnd(s, queuedPhase) = all {
    s.in(Streams),
    StreamAt(s).senderPhase == SenderOpen,
    state' = { ...state, streams: state.streams.setBy(s, stream => {
      ...stream, senderPhase: queuedPhase, endCount: stream.sentIds.length()
    }) }
  }

  action CloseStream(s, senderPhase, receiverPhase) = state' = {
    ...state,
    streams: state.streams.setBy(s, stream => {
      ...stream, senderPhase: senderPhase, receiverPhase: receiverPhase,
      wire: [], closeCount: stream.receivedIds.length()
    })
  }

  // EndSubgroup(completed=true) queues FIN behind already enqueued objects.
  action QueueFin(s) = QueueEnd(s, SenderFinQueued)

  action DeliverFin(s) = all {
    s.in(Streams),
    StreamAt(s).senderPhase == SenderFinQueued,
    StreamAt(s).receiverPhase == ReceiverOpen,
    StreamAt(s).wire == [],
    CloseStream(s, SenderFin, ReceiverFin)
  }

  // The publisher requests an incomplete subgroup reset. The receiver may
  // still consume queued bytes before the reset notification reaches it.
  action QueueReset(s) = QueueEnd(s, SenderResetQueued)

  // The remote reset notification closes the receiver's stream. Bytes not
  // delivered by then are discarded, while the received prefix remains.
  action DeliverReset(s) = all {
    s.in(Streams),
    StreamAt(s).senderPhase == SenderResetQueued,
    StreamAt(s).receiverPhase == ReceiverOpen,
    CloseStream(s, SenderReset, ReceiverReset)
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
    Streams.forall(s => Receive(s).weakFair(state)),
    Streams.forall(s => DeliverFin(s).weakFair(state)),
    Streams.forall(s => DeliverReset(s).weakFair(state))
  }

  val TypeOK = and {
    state.streams.keys() == Streams,
    Streams.forall(s => {
      val stream = StreamAt(s)
      and {
        lists::elements(stream.sentIds).subseteq(ObjectIds),
        stream.wire.indices().forall(i => WireMessage(stream.wire[i])),
        lists::elements(stream.receivedIds).subseteq(0.to(MaxDecoded)),
        stream.receivedGroup.in(Set(-1).union(Streams)),
        stream.receivedSubgroup.in(Set(-1, 0, 1)),
        stream.closeCount.in((-1).to(MaxPerStream)),
        stream.endCount.in((-1).to(MaxPerStream))
      }
    }),
    state.globalNext.in(Set(-1).union(0.to(MaxDecoded + 1))),
    state.receiveDuringResetPending.in(Bool)
  }

  val RoundTripObjectIds = Streams.forall(s => {
    val stream = StreamAt(s)
    lists::hasPrefix(stream.sentIds, stream.receivedIds)
  })

  val NoCrossStreamHeader = Streams.forall(s => {
    val stream = StreamAt(s)
    stream.receivedIds.length() > 0 implies stream.receivedGroup == Group(s) and stream.receivedSubgroup == Subgroup(s)
  })

  val NoPostCloseDelivery = Streams.forall(s => {
    val stream = StreamAt(s)
    stream.receiverPhase != ReceiverOpen implies stream.receivedIds.length() == stream.closeCount
  })

  val FinDrainsStream = Streams.forall(s => {
    val stream = StreamAt(s)
    stream.receiverPhase == ReceiverFin implies stream.wire == [] and stream.receivedIds.length() == stream.sentIds.length()
  })

  val NoPublishAfterEnd = Streams.forall(s => {
    val stream = StreamAt(s)
    stream.senderPhase.in(Set(SenderFinQueued, SenderFin, SenderResetQueued, SenderReset)) implies stream.sentIds.length() == stream.endCount
  })

  // A deliberate witness check: its violation shows receive can race with
  // a queued but not yet observed reset.
  val NoReceiveDuringQueuedReset = not(state.receiveDuringResetPending)

  temporal EveryPublishedObjectResolves = Streams.forall(s =>
    always(StreamAt(s).sentIds.length() > StreamAt(s).receivedIds.length() implies
      eventually(StreamAt(s).sentIds.length() == StreamAt(s).receivedIds.length() or StreamAt(s).receiverPhase == ReceiverReset))
  )

  temporal EveryFinResolves = Streams.forall(s =>
    always(StreamAt(s).senderPhase == SenderFinQueued implies eventually(StreamAt(s).receiverPhase == ReceiverFin))
  )

  temporal EveryResetResolves = Streams.forall(s =>
    always(StreamAt(s).senderPhase == SenderResetQueued implies eventually(StreamAt(s).receiverPhase == ReceiverReset))
  )
}
