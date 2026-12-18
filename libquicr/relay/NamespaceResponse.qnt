module NamespaceResponse {
  type Frame = Ack | ErrorReply | Namespace (str) | NamespaceDone (str) | Fin | Reset
  type Phase = AwaitingReply | Active | AwaitingFin | Ended
  type EndReason = NoEnd | EndedByFin | EndedByReset
  type Scenario = Ordered | InitialError | BeforeAck | EarlyDone | WrongStream
  type Policy = DraftRules | DeliverEarlyDone | SkipFirstReply | ShareSuffixHistory

  const ScenarioToCheck: Scenario
  const ReceivePolicy: Policy

  pure val Streams = Set(0, 4)
  pure val Script = match ScenarioToCheck {
    | Ordered => [
      (0, Ack), (4, Ack), (0, Namespace("a")), (0, Namespace("b")),
      (4, Namespace("a")), (0, NamespaceDone("b")), (0, Fin), (4, Reset)
    ]
    | InitialError => [(0, ErrorReply), (0, Fin)]
    | BeforeAck => [(0, Namespace("a"))]
    | EarlyDone => [(0, Ack), (0, NamespaceDone("a")), (0, Namespace("a"))]
    | WrongStream => [(0, Ack), (0, Namespace("a")), (4, Ack), (4, NamespaceDone("a"))]
  }

  type StreamState = { phase: Phase, active: Set[str], endedBy: EndReason }
  var state: {
    next: int, streams: int -> StreamState, notices: List[(int, Frame)], protocolViolation: bool
  }

  action init = state' = {
    next: 0,
    streams: Streams.mapBy(_ => { phase: AwaitingReply, active: Set(), endedBy: NoEnd }),
    notices: [],
    protocolViolation: false
  }

  def RecordNotice(streamId, frame, nextStream) = {
    ...state,
    streams: state.streams.set(streamId, nextStream),
    notices: state.notices.append((streamId, frame))
  }

  def Receive(streamId, frame) = {
    val stream = state.streams.get(streamId)
    val received = match frame {
      | Ack => { ...state, streams: state.streams.set(streamId, { ...stream, phase: Active }) }
      | ErrorReply => { ...state, streams: state.streams.set(streamId, { ...stream, phase: AwaitingFin }) }
      | Namespace (suffix) => {
        if (stream.phase == Active or ReceivePolicy == SkipFirstReply)
          RecordNotice(streamId, frame, { ...stream, active: stream.active.union(Set(suffix)) })
        else { ...state, protocolViolation: true }
      }
      | NamespaceDone (suffix) => {
        // f625f685 delivers DONE to the handler on this stream without checking its suffix history.
        val known = stream.active.contains(suffix) or
        (ReceivePolicy == ShareSuffixHistory and Streams.exists(s => state.streams.get(s).active.contains(suffix)))
        if (stream.phase == Active and (known or ReceivePolicy == DeliverEarlyDone))
          RecordNotice(streamId, frame, { ...stream, active: stream.active.exclude(Set(suffix)) })
        else { ...state, protocolViolation: true }
      }
      // Draft 18 says FIN and reset should retire the active namespaces on their response stream.
      | Fin => { ...state, streams: state.streams.set(streamId, { phase: Ended, active: Set(), endedBy: EndedByFin }) }
      | Reset => { ...state, streams: state.streams.set(streamId, { phase: Ended, active: Set(), endedBy: EndedByReset }) }
    }
    { ...received, next: state.next + 1 }
  }

  action step = all {
    not(state.protocolViolation),
    state.next < Script.length(),
    {
      val (streamId, frame) = Script[state.next]
      state' = Receive(streamId, frame)
    }
  }

  val FirstReplyRequired = ScenarioToCheck == BeforeAck and state.next >= 1 implies
    state.protocolViolation and state.notices == []

  val DoneRequiresOwnAnnouncement = ScenarioToCheck == EarlyDone and state.next >= 2 implies
    state.protocolViolation and state.notices == []

  val OtherStreamCannotSupplyAnnouncement = ScenarioToCheck == WrongStream and state.next >= 4 implies
    state.protocolViolation and state.notices == [(0, Namespace("a"))]

  val OrderedNotices = ScenarioToCheck == Ordered implies and {
    not(state.protocolViolation),
    state.next >= 6 implies state.notices == [
      (0, Namespace("a")), (0, Namespace("b")), (4, Namespace("a")), (0, NamespaceDone("b"))
    ]
  }

  val ClosureClearsOwnStream = ScenarioToCheck == Ordered implies and {
    state.next == 6 implies
    state.streams.get(0).active == Set("a") and state.streams.get(4).active == Set("a"),
    state.next == 7 implies
    state.streams.get(0).endedBy == EndedByFin and state.streams.get(0).active == Set()
    and state.streams.get(4).active == Set("a"),
    state.next == 8 implies
    state.streams.get(4).endedBy == EndedByReset and state.streams.get(4).active == Set()
  }

  val ErrorFollowedByFin = ScenarioToCheck == InitialError implies and {
    not(state.protocolViolation),
    state.notices == [],
    state.next == 1 implies state.streams.get(0).phase == AwaitingFin,
    state.next == 2 implies state.streams.get(0).endedBy == EndedByFin
  }
}
