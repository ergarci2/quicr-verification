module PeeringInterest {
  const AggregateSubscribe: bool
  const UnsubscribeEarly: bool
  const KeepInterestForRemotePeers: bool

  pure val LocalClients = Set(1, 2)

  var state: {
    localClients: Set[int],
    remoteDemand: bool,
    notified: bool,
    duplicateNotice: bool,
  }

  action InitWithRemoteDemand(demand) = state' = {
    localClients: Set(), remoteDemand: demand, notified: false, duplicateNotice: false
  }

  action init = {
    nondet demand = Set(false, true).oneOf()
    InitWithRemoteDemand(demand)
  }

  action Subscribe(client) = {
    val notify = not(state.notified) or not(AggregateSubscribe)
    all {
      not(client.in(state.localClients)),
      state' = {
        ...state,
        localClients: state.localClients.union(Set(client)),
        notified: state.notified or notify,
        duplicateNotice: state.duplicateNotice or (state.notified and notify),
      },
    }
  }

  action Unsubscribe(client) = {
    val remaining = state.localClients.exclude(Set(client))
    // Remote forwarding demand is distinct from this relay's own upstream interest.
    val withdraw = (UnsubscribeEarly or remaining == Set()) and
    not(KeepInterestForRemotePeers and state.remoteDemand)
    all {
      client.in(state.localClients),
      state' = { ...state, localClients: remaining, notified: state.notified and not(withdraw) },
    }
  }

  action step = {
    nondet client = LocalClients.oneOf()
    any { Subscribe(client), Unsubscribe(client) }
  }

  val AtMostOneFabricSubscribePerInterest = not(state.duplicateNotice)
  val RetainInterestWhileLocalsRemain = state.localClients != Set() implies state.notified
  val WithdrawInterestAfterLastLocal = state.localClients == Set() implies not(state.notified)
}
