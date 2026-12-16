module SubscriberCallbackContract {
  const SuppressBufferedOnCancel: bool
  const WaitForDataEnd: bool

  pure val Streams = Set(1, 2)
  pure val Channels = Set(0, 1, 2) // Channel 0 represents a datagram.
  var state: {
    cancelled: bool, requestClosed: bool, pending: Set[int], arrivals: Set[int], ended: Set[int],
    report: int, terminalCount: int, callbackAfterCancel: bool, terminalBeforeDataEnd: bool
  }

  action init = state' = {
    cancelled: false, requestClosed: false, pending: Set(), arrivals: Set(), ended: Set(),
    report: -2, terminalCount: 0, callbackAfterCancel: false, terminalBeforeDataEnd: false
  }

  action Receive(channel) = all {
    not(state.cancelled), not(channel.in(state.arrivals.union(state.ended))),
    state' = { ...state, arrivals: state.arrivals.union(Set(channel)),
      pending: state.pending.union(Set(channel)) }
  }

  action Cancel = all {
    not(state.cancelled),
    state' = { ...state, cancelled: true, requestClosed: true,
      pending: if (SuppressBufferedOnCancel) Set() else state.pending }
  }

  action Deliver(channel) = all {
    channel.in(state.pending),
    state' = { ...state, pending: state.pending.exclude(Set(channel)),
      callbackAfterCancel: state.callbackAfterCancel or state.cancelled }
  }

  action EndStream(id) = all {
    not(id.in(state.ended)),
    state' = { ...state, ended: state.ended.union(Set(id)) }
  }

  action PublishDone(count) = all {
    not(state.cancelled), not(state.requestClosed), state.report == -2,
    state' = { ...state, report: count }
  }

  action CloseRequest = all {
    not(state.requestClosed),
    state' = { ...state, requestClosed: true }
  }

  val DataDrained = state.ended == Streams and state.pending == Set()
  action NotifyTerminal = all {
    state.terminalCount == 0, state.report != -2 or state.requestClosed,
    not(WaitForDataEnd) or DataDrained,
    state' = { ...state, terminalCount: 1, terminalBeforeDataEnd: not(DataDrained) }
  }

  action step = any {
    Cancel, CloseRequest, PublishDone(2), PublishDone(-1), NotifyTerminal,
    {
      nondet channel = Channels.oneOf()
      any { Receive(channel), Deliver(channel) }
    },
    {
      nondet id = Streams.oneOf()
      EndStream(id)
    }
  }

  val SilentAfterCancel = not(state.callbackAfterCancel)
  val TerminalAfterDataEnd = not(state.terminalBeforeDataEnd)
  val OneTerminalCallback = state.terminalCount <= 1

  temporal FairSpecFairness = and {
    Channels.forall(channel => Deliver(channel).weakFair(state)),
    Streams.forall(id => EndStream(id).weakFair(state)),
    NotifyTerminal.weakFair(state)
  }
  temporal TerminalEventuallyDelivered = leadsTo(
    state.requestClosed or state.report != -2,
    state.terminalCount == 1
  )
}
