module RelayFailover {
  const ReselectPath: bool
  const CheckSequence: bool
  const MatchScope: bool

  type Path = Direct | Via | NoPath
  type Scope = SubscribedScope | OtherScope
  type DataKind = Datagram | NewSubgroup

  pure val SequenceModulus = 65536
  pure val AdvertisedSequence = SequenceModulus - 1
  pure val WithdrawnSequence = 0
  pure val Paths = Set(Direct, Via)

  var state: {
    available: Set[Path],
    subscribed: bool,
    egress: Path,
    sequence: int,
    withdrawn: bool,
    receivedWithdrawal: bool,
    lastSend: { kind: DataKind, scope: Scope, egress: Path }
  }

  pure def BestPath(available) =
    if (Direct.in(available)) Direct else if (Via.in(available)) Via else NoPath

  // The initial topology has converged, with the direct session preferred over the Via.
  action init = state' = {
    available: Paths,
    subscribed: true,
    egress: Direct,
    sequence: AdvertisedSequence,
    withdrawn: false,
    receivedWithdrawal: false,
    lastSend: { kind: Datagram, scope: SubscribedScope, egress: NoPath }
  }

  action ChangePaths(available) = {
    val subscribed = state.subscribed and available != Set()
    val keepOld = not(ReselectPath) and state.egress != NoPath and not(state.egress.in(available))
    val egress = if (not(subscribed)) NoPath else if (keepOld) state.egress else BestPath(available)
    state' = { ...state, available: available, subscribed: subscribed, egress: egress }
  }

  action Disconnect(path) = all {
    path.in(state.available),
    ChangePaths(state.available.exclude(Set(path)))
  }

  action Restore(path) = all {
    not(path.in(state.available)),
    ChangePaths(state.available.union(Set(path)))
  }

  pure def SequenceIsNewer(received, stored) = {
    val distance = (received - stored + SequenceModulus) % SequenceModulus
    distance > 0 and distance < SequenceModulus / 2
  }

  action ReceiveWithdrawal = all {
    state.subscribed and SequenceIsNewer(WithdrawnSequence, state.sequence),
    state' = { ...state, subscribed: false, egress: NoPath, sequence: WithdrawnSequence,
      withdrawn: true, receivedWithdrawal: true }
  }

  action ReplaySubscribe = {
    // A route-loss purge keeps the advertisement resumable while its sequence is retained.
    val resume = AdvertisedSequence == state.sequence and not(state.withdrawn) and not(state.subscribed)
    val accept = not(CheckSequence) or SequenceIsNewer(AdvertisedSequence, state.sequence) or resume
    all {
      state.available != Set(),
      state' = (if (accept) {
        ...state, subscribed: true, egress: BestPath(state.available),
        sequence: AdvertisedSequence, withdrawn: false
      } else state)
    }
  }

  action SendFresh(kind, scope) = {
    // Both scopes use the same full track name and hash. Only one has a subscription.
    val egress = if (scope == SubscribedScope or not(MatchScope)) state.egress else NoPath
    state' = { ...state, lastSend: { kind: kind, scope: scope, egress: egress } }
  }

  action step = any {
    nondet path = Paths.oneOf()
    any {
      Disconnect(path),
      Restore(path)
    },
    ReceiveWithdrawal,
    ReplaySubscribe,
    nondet kind = Set(Datagram, NewSubgroup).oneOf()
    nondet scope = Set(SubscribedScope, OtherScope).oneOf()
    SendFresh(kind, scope)
  }

  val SelectedPathUsed = if (state.subscribed) all {
    state.egress.in(state.available),
    Direct.in(state.available) implies state.egress == Direct
  } else state.egress == NoPath

  val WithdrawalSurvivesReplay = state.receivedWithdrawal implies not(state.subscribed)

  val ScopeIsolation = state.lastSend.egress != NoPath implies state.lastSend.scope == SubscribedScope
}
