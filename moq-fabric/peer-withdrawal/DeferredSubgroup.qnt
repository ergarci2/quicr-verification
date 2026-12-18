module DeferredSubgroup {
  const PeerEnd: End
  const KeepTerminal: bool

  type End = Open | Fin | Reset

  pure val Recipients = Set("local", "onward")

  var state: {
    announced: bool, received: bool, ingress: End, pendingEnd: End,
    delivered: Set[str], fin: Set[str], reset: Set[str], closes: int,
  }

  action init = state' = {
    announced: false, received: false, ingress: Open, pendingEnd: Open,
    delivered: Set(), fin: Set(), reset: Set(), closes: 0,
  }

  action ReceiveBytes = all {
    not(state.received), state.ingress == Open,
    state' = {
      ...state, received: true,
      delivered: if (state.announced) Recipients else Set(),
    },
  }

  action ReceiveEnd = all {
    state.received, state.ingress == Open,
    state' = {
      ...state, ingress: PeerEnd,
      pendingEnd: if (not(state.announced) and KeepTerminal) PeerEnd else Open,
      fin: if (state.announced and PeerEnd == Fin) Recipients else state.fin,
      reset: if (state.announced and PeerEnd == Reset) Recipients else state.reset,
      closes: if (state.announced) 2 else state.closes,
    },
  }

  // The ingress stream can finish before the subscriber node set arrives.
  // Replay the accepted bytes and the saved termination when the route is known.
  action Announce = all {
    not(state.announced),
    state' = {
      ...state, announced: true, pendingEnd: Open,
      delivered: if (state.received) Recipients else Set(),
      fin: if (state.pendingEnd == Fin) Recipients else state.fin,
      reset: if (state.pendingEnd == Reset) Recipients else state.reset,
      closes: if (state.pendingEnd != Open) state.closes + 2 else state.closes,
    },
  }

  action step = any { ReceiveBytes, ReceiveEnd, Announce }

  val BytesWaitForAnnouncement = state.delivered != Set() implies state.announced

  val CloseFollowsBytes = state.fin.union(state.reset).subseteq(state.delivered)

  val OneTerminalPerRecipient = state.closes <= Recipients.size()
    and state.fin.intersect(state.reset) == Set()

  val AnnouncedStreamKeepsTerminal = (state.announced and state.ingress != Open) implies
    (if (state.ingress == Fin) state.fin == Recipients else state.reset == Recipients)
}
