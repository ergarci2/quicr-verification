module TwoStreamCredit {
  type StreamState = Active | Sent | Closed
  type Selection = NoSelection | Selected (int)

  const LowCredit: int
  const InitialConnCredit: int
  const HighCredit: int

  const AllowReset: bool
  const AllowExpiry: bool
  const AllowConnGrant: bool
  const AllowStreamGrant: bool

  const SkipBlockedStreams: bool

  pure val Assumptions = and {
    InitialConnCredit.in(0.to(2)),
    HighCredit.in(0.to(1)),
    LowCredit.in(0.to(1)),
    AllowConnGrant.in(Bool),
    AllowStreamGrant.in(Bool),
    AllowReset.in(Bool),
    AllowExpiry.in(Bool),
    SkipBlockedStreams.in(Bool)
  }
  assume ValidAssumptions = Assumptions

  pure val Streams = Set(1, 2)

  pure def Priority(s) = (if (s == 1) 0 else 2)

  // One byte of queued data on each already-created, marked-active stream.
  // Mark-queue retention and the zero-capacity callback are checked elsewhere.
  var state: int -> StreamState
  var usedConn: int
  var expired: int -> bool
  var streamLimit: int -> int
  var connLimit: int

  var usedStream: int -> int
  var selected: Selection

  val stateVars = (state, expired, connLimit, streamLimit, usedConn, usedStream, selected)

  action init = all {
    state' = Streams.mapBy(s => Active),
    expired' = Streams.mapBy(s => false),
    connLimit' = InitialConnCredit,
    streamLimit' = Streams.mapBy(s => (if (s == 1) HighCredit else LowCredit)),
    usedConn' = 0,
    usedStream' = Streams.mapBy(s => 0),
    selected' = NoSelection
  }

  def Eligible(s) = and {
    state.get(s) == Active,
    usedConn < connLimit,
    usedStream.get(s) < streamLimit.get(s)
  }

  // The source searches streams in priority order, skipping a stream whose
  // per-stream credit is exhausted. The control disables that eligibility test.
  // Select and callback form one network-thread packet operation: peer grants,
  // expiry marks, and resets cannot interleave between these two model steps.
  val Pool = Streams.filter(s => state.get(s) == Active and (if (SkipBlockedStreams) Eligible(s) else true))

  action Select(s) = all {
    selected == NoSelection,
    s.in(Pool),
    Pool.forall(t => Priority(s) <= Priority(t)),
    selected' = Selected(s),
    state' = state,
    expired' = expired,
    connLimit' = connLimit,
    streamLimit' = streamLimit,
    usedConn' = usedConn,
    usedStream' = usedStream
  }

  // The callback supplies one byte after picoquic caps the offer by packet,
  // stream, and connection space. A positive packet slot is assumed here.
  action Send(s) = all {
    s.in(Streams),
    Eligible(s),
    not(expired.get(s)),
    state' = state.set(s, Sent),
    usedConn' = usedConn + 1,
    usedStream' = usedStream.set(s, usedStream.get(s) + 1),
    selected' = NoSelection,
    expired' = expired,
    connLimit' = connLimit,
    streamLimit' = streamLimit
  }

  // timeq expiry is observed when SendStreamBytes pops the queued object on a
  // callback. The source then resets only this stream and clears its TX queue.
  action ExpireOnCallback(s) = all {
    s.in(Streams),
    Eligible(s),
    expired.get(s),
    state' = state.set(s, Closed),
    selected' = NoSelection,
    expired' = expired,
    connLimit' = connLimit,
    streamLimit' = streamLimit,
    usedConn' = usedConn,
    usedStream' = usedStream
  }

  action Tick(s) = all {
    AllowExpiry,
    selected == NoSelection,
    s.in(Streams),
    state.get(s) == Active,
    not(expired.get(s)),
    expired' = expired.set(s, true),
    state' = state,
    connLimit' = connLimit,
    streamLimit' = streamLimit,
    usedConn' = usedConn,
    usedStream' = usedStream,
    selected' = selected
  }

  action Reset(s) = all {
    AllowReset,
    selected == NoSelection,
    s.in(Streams),
    state.get(s) == Active,
    state' = state.set(s, Closed),
    selected' = selected,
    expired' = expired,
    connLimit' = connLimit,
    streamLimit' = streamLimit,
    usedConn' = usedConn,
    usedStream' = usedStream
  }

  action GrantConnection = all {
    AllowConnGrant,
    selected == NoSelection,
    connLimit < 2,
    connLimit' = connLimit + 1,
    state' = state,
    expired' = expired,
    streamLimit' = streamLimit,
    usedConn' = usedConn,
    usedStream' = usedStream,
    selected' = selected
  }

  action GrantStream(s) = all {
    AllowStreamGrant,
    selected == NoSelection,
    s.in(Streams),
    streamLimit.get(s) == 0,
    streamLimit' = streamLimit.set(s, 1),
    state' = state,
    expired' = expired,
    connLimit' = connLimit,
    usedConn' = usedConn,
    usedStream' = usedStream,
    selected' = selected
  }

  action SelectAny = {
    nondet s = Streams.oneOf()
    Select(s)
  }

  val SelectedStream = match selected {
    | NoSelection => Set()
    | Selected (s) => Set(s)
  }

  action Resolve = {
    nondet s = SelectedStream.oneOf()
    any {
      Send(s),
      ExpireOnCallback(s)
    }
  }

  action step = any {
    SelectAny,
    Resolve,
    GrantConnection,
    {
      nondet s = Streams.oneOf()
      any {
        GrantStream(s),
        Tick(s),
        Reset(s)
      }
    }
  }

  // Fairness assumptions are external peer credit grants and repeated packet
  // scheduling. They are used only in the no-reset, no-expiry progress cases.
  temporal FairSpecFairness = and {
    SelectAny.weakFair(stateVars),
    Resolve.weakFair(stateVars),
    GrantConnection.weakFair(stateVars),
    Streams.forall(s => GrantStream(s).weakFair(stateVars))
  }

  val TypeOK = and {
    state.keys() == Streams,
    and {
      expired.keys() == Streams,
      Streams.forall(i => expired.get(i).in(Bool))
    },
    connLimit.in(0.to(2)),
    and {
      streamLimit.keys() == Streams,
      Streams.forall(i => streamLimit.get(i).in(0.to(1)))
    },
    usedConn.in(0.to(2)),
    and {
      usedStream.keys() == Streams,
      Streams.forall(i => usedStream.get(i).in(0.to(1)))
    },
    SelectedStream.subseteq(Streams)
  }

  val NoCreditOverspend = and {
    usedConn <= connLimit,
    Streams.forall(s => usedStream.get(s) <= streamLimit.get(s)),
    usedConn == Streams.filter(s => state.get(s) == Sent).size()
  }

  val SelectedHasCredit = SelectedStream.forall(s => Eligible(s))

  val HighestEligibleSelected = SelectedStream.forall(chosen => Streams.forall(s => Eligible(s) implies Priority(chosen) <= Priority(s)))

  val OnlySentUsesCredit = Streams.forall(s => usedStream.get(s) == 1 iff state.get(s) == Sent)

  temporal BothEventuallySent = eventually(state.get(1) == Sent and state.get(2) == Sent)

  temporal LowEventuallySent = eventually(state.get(2) == Sent)
}
