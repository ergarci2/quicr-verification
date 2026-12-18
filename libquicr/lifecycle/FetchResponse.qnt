module FetchResponse {
  type Scenario = WithinTrack | BeyondTrack | EmptyRange | EmptyTrack | PastLargest | CachedThenError | MalformedOk
  type Reply = Pending | FetchOk | InvalidRange | UpstreamError
  type Fault = Correct | UnencodedEnd | SkipEmptyHeader | AcceptMalformedOk
  type Location = { group: int, object: int }

  const FaultMode: Fault

  pure def at(group: int, object: int): Location = { group: group, object: object }

  pure def less(left: Location, right: Location): bool =
    left.group < right.group or (left.group == right.group and left.object < right.object)

  pure def request(scenario: Scenario): { start: Location, end: Location, largest: Location, hasTrack: bool } =
    match scenario {
      | WithinTrack => { start: at(1, 1), end: at(1, 3), largest: at(1, 4), hasTrack: true }
      | BeyondTrack => { start: at(1, 1), end: at(3, 0), largest: at(2, 5), hasTrack: true }
      | EmptyRange => { start: at(1, 1), end: at(1, 3), largest: at(2, 5), hasTrack: true }
      | EmptyTrack => { start: at(1, 1), end: at(1, 3), largest: at(0, 0), hasTrack: false }
      | PastLargest => { start: at(2, 1), end: at(2, 3), largest: at(1, 4), hasTrack: true }
      | CachedThenError => { start: at(1, 1), end: at(1, 3), largest: at(2, 5), hasTrack: true }
      | MalformedOk => { start: at(2, 1), end: at(2, 3), largest: at(2, 5), hasTrack: true }
    }

  var state: {
    started: bool,
    scenario: Scenario,
    reply: Reply,
    end: Location,
    header: bool,
    data: bool,
    earlyData: bool,
    fin: bool,
    reset: bool,
    badOkReceived: bool,
    protocolViolation: bool,
  }

  action init = state' = {
    started: false, scenario: WithinTrack, reply: Pending, end: at(0, 0),
    header: false, data: false, earlyData: false, fin: false, reset: false, badOkReceived: false, protocolViolation: false,
  }

  action Begin(scenario) = all {
    not(state.started),
    state' = { ...state, started: true, scenario: scenario },
  }

  val Request = request(state.scenario)

  action SendData = all {
    state.started and state.scenario.in(Set(WithinTrack, BeyondTrack, CachedThenError)),
    state.reply.in(Set(Pending, FetchOk)),
    not(state.data),
    state' = { ...state, header: true, data: true, earlyData: state.reply == Pending },
  }

  action Respond = {
    val requestedEnd = Request.end
    val largest = Request.largest
    val beyondLargest = requestedEnd.group > largest.group or (
      requestedEnd.group == largest.group and (requestedEnd.object == 0 or requestedEnd.object > largest.object + 1)
    )
    val cappedEnd = at(largest.group, if (FaultMode == UnencodedEnd) largest.object else largest.object + 1)
    all {
      state.started and state.reply == Pending,
      not(state.scenario.in(Set(CachedThenError, MalformedOk))),
      state' = if (not(Request.hasTrack) or less(largest, Request.start))
        { ...state, reply: InvalidRange }
      else
        { ...state, reply: FetchOk, end: if (beyondLargest) cappedEnd else requestedEnd },
    }
  }

  action Finish = all {
    state.reply == FetchOk and not(state.fin),
    state.data or state.scenario == EmptyRange,
    state' = { ...state, header: state.header or FaultMode != SkipEmptyHeader, fin: true },
  }

  action FailUpstream = all {
    state.scenario == CachedThenError and state.reply == Pending and state.data,
    state' = { ...state, reply: UpstreamError, reset: true },
  }

  action ReceiveMalformedOk = all {
    state.scenario == MalformedOk and not(state.badOkReceived) and state.reply == Pending,
    state' = if (FaultMode == AcceptMalformedOk)
      { ...state, reply: FetchOk, end: at(1, 3), badOkReceived: true }
    else
      { ...state, badOkReceived: true, protocolViolation: less(at(1, 3), Request.start) },
  }

  action step = any {
    {
      nondet scenario = Set(WithinTrack, BeyondTrack, EmptyRange, EmptyTrack, PastLargest, CachedThenError, MalformedOk).oneOf()
      Begin(scenario)
    },
    SendData,
    Respond,
    Finish,
    FailUpstream,
    ReceiveMalformedOk,
  }

  val SuccessfulEndIsExclusive = state.reply == FetchOk and state.scenario != MalformedOk implies
    state.end == (if (state.scenario == BeyondTrack) at(2, 6) else at(1, 3))

  val WrongEndClosesSession = state.badOkReceived implies state.protocolViolation and state.reply != FetchOk

  val UnavailableRangeRejected = state.scenario.in(Set(EmptyTrack, PastLargest)) implies
    state.reply.in(Set(Pending, InvalidRange))

  val EmptyRangeFinHasHeader = state.scenario == EmptyRange and state.fin implies state.header and not(state.data)

  val UpstreamErrorResetsOpenData = state.reply == UpstreamError implies state.header and state.earlyData and state.reset

  // A witness that cached data may precede a request error on the bidi stream.
  val NoDataBeforeRequestError = state.reply == UpstreamError implies not(state.earlyData)
}
