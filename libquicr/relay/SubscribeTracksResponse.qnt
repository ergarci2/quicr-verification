module SubscribeTracksResponse {
  type Message = RequestOk | PublishNamespace | Publish (int)
  type ResponsePhase = Pending | Accepted | Complete

  const EmitLegacyNamespace: bool
  const FanOutTracks: bool

  pure val Assumptions = FanOutTracks.in(Bool) and EmitLegacyNamespace.in(Bool)
  assume ValidAssumptions = Assumptions

  pure val Tracks = 1.to(3)

  pure val Prefix = ["a"]

  pure val TrackNamespace = [["a"], ["a", "b"], ["x"]]

  pure val MatchingTracks = Tracks.filter(t => TrackNamespace[t - 1].slice(0, Prefix.length()) == Prefix)

  // Each track has a distinct, initially unused bidirectional stream slot.
  pure val Response = 0

  pure val Streams = Set(Response).union(Tracks)

  var messages: int -> List[Message]
  var phase: ResponsePhase

  val stateVars = (phase, messages)

  action init = all {
    phase' = Pending,
    messages' = Streams.mapBy(s => [])
  }

  action SendRequestOk = all {
    phase == Pending,
    phase' = Accepted,
    messages' = messages.set(Response, [RequestOk])
  }

  // The library finishes after REQUEST_OK. The historical control also writes
  // a PUBLISH_NAMESPACE on the response stream.
  action FinishLibraryResponse = all {
    phase == Accepted,
    not(FanOutTracks),
    phase' = Complete,
    messages' = if (EmitLegacyNamespace)
      messages.set(Response, messages.get(Response).append(PublishNamespace))
    else messages
  }

  action SendTrack(t) = all {
    phase != Complete,
    FanOutTracks,
    t.in(MatchingTracks),
    messages.get(t) == [],
    messages' = messages.set(t, [Publish(t)]),
    phase' = phase
  }

  def Contents(s) = 1.to(messages.get(s).length()).map(i => messages.get(s)[i - 1])

  val PublishedTracks = Tracks.filter(t => Streams.exists(s => Publish(t).in(Contents(s))))

  action FinishFanout = all {
    phase == Accepted,
    FanOutTracks,
    MatchingTracks.subseteq(PublishedTracks),
    phase' = Complete,
    messages' = messages
  }

  action step = any {
    SendRequestOk,
    FinishLibraryResponse,
    {
      nondet t = Tracks.oneOf()
      SendTrack(t)
    },
    FinishFanout
  }

  temporal SpecFairness = and {
    SendRequestOk.weakFair(stateVars),
    FinishLibraryResponse.weakFair(stateVars),
    Tracks.forall(t => SendTrack(t).weakFair(stateVars)),
    FinishFanout.weakFair(stateVars)
  }

  val TypeOK = and {
    messages.keys() == Streams,
    Streams.forall(s => Contents(s).forall(message => match message {
      | Publish (track) => track.in(Tracks)
      | _ => true
    }))
  }

  val NoPublishNamespaceOnTracksResponse = not(PublishNamespace.in(Contents(Response)))

  val AcceptedResponseStartsWithOk = phase != Pending implies messages.get(Response) != [] and messages.get(Response).head() == RequestOk

  val EachTrackPublicationUsesOwnStream = and {
    Streams.forall(s =>
      1.to(messages.get(s).length()).forall(i =>
        match messages.get(s)[i - 1] {
          | Publish (_) => s != Response and i == 1
          | _ => true
        }
      )
    ),
    Tracks.forall(t => Streams.filter(s => Publish(t).in(Contents(s))).size() <= 1)
  }

  val MatchingTracksPublished = phase == Complete implies PublishedTracks == MatchingTracks

  temporal EventuallyPublished = eventually(phase == Complete)
}
