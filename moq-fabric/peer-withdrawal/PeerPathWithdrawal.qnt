module PeerPathWithdrawal {
  const MoveEgressOnWithdrawal: bool

  type Via = PreferredVia | AlternateVia
  type SendResult = Pending | Sent (Via)

  var state: {
    bestRoute: Via,
    freshEgress: Via,
    publish: SendResult
  }

  // Both Via connections remain up. Only the preferred Via's route to the subscriber is lost.
  action init = state' = {
    bestRoute: PreferredVia,
    freshEgress: PreferredVia,
    publish: Pending
  }

  action ReceiveNodeWithdrawal = all {
    state.bestRoute == PreferredVia,
    state' = {
      ...state,
      bestRoute: AlternateVia,
      freshEgress: (if (MoveEgressOnWithdrawal) AlternateVia else state.freshEgress)
    }
  }

  action PublishAfterWithdrawal = all {
    state.bestRoute == AlternateVia,
    state.publish == Pending,
    state' = { ...state, publish: Sent(state.freshEgress) }
  }

  action step = any {
    ReceiveNodeWithdrawal,
    PublishAfterWithdrawal
  }

  val FreshDataFollowsRemainingRoute = state.publish == Pending or state.publish == Sent(AlternateVia)
}
