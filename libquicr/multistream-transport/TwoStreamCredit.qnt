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
  type Stream = { phase: StreamState, expired: bool, limit: int, used: int }
  var state: { streams: int -> Stream, connLimit: int, usedConn: int, selected: Selection }

  action init = state' = {
    streams: Streams.mapBy(s => {
      phase: Active, expired: false, limit: if (s == 1) HighCredit else LowCredit, used: 0
    }),
    connLimit: InitialConnCredit,
    usedConn: 0,
    selected: NoSelection
  }

  def Eligible(s) = {
    val stream = state.streams.get(s)
    and {
      stream.phase == Active,
      state.usedConn < state.connLimit,
      stream.used < stream.limit
    }
  }

  // The source searches streams in priority order, skipping a stream whose
  // per-stream credit is exhausted. The control disables that eligibility test.
  // Select and callback form one network-thread packet operation: peer grants,
  // expiry marks, and resets cannot interleave between these two model steps.
  val Pool = Streams.filter(s =>
    state.streams.get(s).phase == Active and (if (SkipBlockedStreams) Eligible(s) else true))

  action Select(s) = all {
    state.selected == NoSelection,
    s.in(Pool),
    Pool.forall(t => Priority(s) <= Priority(t)),
    state' = { ...state, selected: Selected(s) }
  }

  // The callback supplies one byte after picoquic caps the offer by packet,
  // stream, and connection space. A positive packet slot is assumed here.
  action Send(s) = all {
    s.in(Streams),
    Eligible(s),
    not(state.streams.get(s).expired),
    state' = {
      ...state,
      streams: state.streams.setBy(s, stream => { ...stream, phase: Sent, used: stream.used + 1 }),
      usedConn: state.usedConn + 1,
      selected: NoSelection
    }
  }

  action CloseStream(s) = state' = {
    ...state, streams: state.streams.setBy(s, stream => { ...stream, phase: Closed }), selected: NoSelection
  }

  // timeq expiry is observed when SendStreamBytes pops the queued object on a
  // callback. The source then resets only this stream and clears its TX queue.
  action ExpireOnCallback(s) = all {
    s.in(Streams),
    Eligible(s),
    state.streams.get(s).expired,
    CloseStream(s)
  }

  action Tick(s) = all {
    AllowExpiry,
    state.selected == NoSelection,
    s.in(Streams),
    state.streams.get(s).phase == Active,
    not(state.streams.get(s).expired),
    state' = { ...state, streams: state.streams.setBy(s, stream => { ...stream, expired: true }) }
  }

  action Reset(s) = all {
    AllowReset,
    state.selected == NoSelection,
    s.in(Streams),
    state.streams.get(s).phase == Active,
    CloseStream(s)
  }

  action GrantConnection = all {
    AllowConnGrant,
    state.selected == NoSelection,
    state.connLimit < 2,
    state' = { ...state, connLimit: state.connLimit + 1 }
  }

  action GrantStream(s) = all {
    AllowStreamGrant,
    state.selected == NoSelection,
    s.in(Streams),
    state.streams.get(s).limit == 0,
    state' = { ...state, streams: state.streams.setBy(s, stream => { ...stream, limit: 1 }) }
  }

  action SelectAny = {
    nondet s = Streams.oneOf()
    Select(s)
  }

  val SelectedStream = match state.selected {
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
    SelectAny.weakFair(state),
    Resolve.weakFair(state),
    GrantConnection.weakFair(state),
    Streams.forall(s => GrantStream(s).weakFair(state))
  }

  val TypeOK = and {
    state.streams.keys() == Streams,
    Streams.forall(s => {
      val stream = state.streams.get(s)
      and {
        stream.expired.in(Bool),
        stream.limit.in(0.to(1)),
        stream.used.in(0.to(1))
      }
    }),
    state.connLimit.in(0.to(2)),
    state.usedConn.in(0.to(2)),
    SelectedStream.subseteq(Streams)
  }

  val NoCreditOverspend = and {
    state.usedConn <= state.connLimit,
    Streams.forall(s => state.streams.get(s).used <= state.streams.get(s).limit),
    state.usedConn == Streams.filter(s => state.streams.get(s).phase == Sent).size()
  }

  val SelectedHasCredit = SelectedStream.forall(s => Eligible(s))

  val HighestEligibleSelected = SelectedStream.forall(chosen => Streams.forall(s => Eligible(s) implies Priority(chosen) <= Priority(s)))

  val OnlySentUsesCredit = Streams.forall(s => state.streams.get(s).used == 1 iff state.streams.get(s).phase == Sent)

  temporal BothEventuallySent = eventually(state.streams.get(1).phase == Sent and state.streams.get(2).phase == Sent)

  temporal LowEventuallySent = eventually(state.streams.get(2).phase == Sent)
}
