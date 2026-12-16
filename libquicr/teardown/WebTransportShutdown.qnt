module WebTransportShutdown {
  const RetainReceiveHandle: bool
  const GuardRepeatedClose: bool
  const ForwardConnectFin: bool
  const DeregisterOnConnectReset: bool

  var state: {
    registered: bool, mapped: bool, streamAlive: bool, receivePending: bool,
    closeEvents: Set[str], closeQueued: int, closeDelivered: int
  }

  action init = state' = {
    registered: true, mapped: true, streamAlive: true, receivePending: true,
    closeEvents: Set(), closeQueued: 0, closeDelivered: 0
  }

  action Close(reason) = {
    // The dependency can skip FIN delivery, and libquicr can handle a reset without deregistering.
    val startTeardown = (reason != "fin" or ForwardConnectFin) and
    (reason != "reset" or DeregisterOnConnectReset)
    val notify = startTeardown and (state.registered or not(GuardRepeatedClose))
    all {
      not(reason.in(state.closeEvents)),
      state' = {
        ...state,
        registered: state.registered and not(startTeardown),
        mapped: state.mapped and not(state.registered and startTeardown and reason != "local"),
        closeEvents: state.closeEvents.union(Set(reason)),
        closeQueued: state.closeQueued + (if (notify) 1 else 0)
      }
    }
  }

  action ReceiveConnectTermination(reason) = all {
    state.registered,
    state.receivePending,
    Close(reason)
  }

  action DeliverReceive = all {
    state.receivePending,
    state' = { ...state, receivePending: false }
  }

  action DeliverClose = all {
    state.closeDelivered < state.closeQueued,
    state' = { ...state, closeDelivered: state.closeDelivered + 1 }
  }

  action ReleaseStream = all {
    not(state.registered), state.streamAlive,
    not(state.receivePending and RetainReceiveHandle), state.closeDelivered == state.closeQueued,
    state' = { ...state, mapped: false, streamAlive: false }
  }

  action step = any {
    Close("peer"), Close("local"), ReceiveConnectTermination("fin"), ReceiveConnectTermination("reset"),
    DeliverReceive, DeliverClose, ReleaseStream
  }

  val ReceiveTargetAlive = state.receivePending implies state.streamAlive
  val SingleCloseNotification = state.closeQueued <= 1
  val SessionRetiredWithCloseNotice = and {
    not(state.registered), not(state.mapped), state.closeQueued == 1
  }
  val ConnectFinRetiresSession = "fin".in(state.closeEvents) implies SessionRetiredWithCloseNotice
  val ConnectResetRetiresSession = "reset".in(state.closeEvents) implies SessionRetiredWithCloseNotice

  temporal FairSpecFairness = and {
    DeliverReceive.weakFair(state), DeliverClose.weakFair(state), ReleaseStream.weakFair(state)
  }
  temporal ShutdownDrains = leadsTo(not(state.registered), and {
    not(state.mapped), not(state.streamAlive), not(state.receivePending), state.closeDelivered == state.closeQueued
  })
}
