module SubscribeOkCallback {
  type Phase = AwaitingReply | InCallback | Returned

  const RegisterBeforeCallback: bool

  var state: { phase: Phase, cancelled: bool, routed: bool }

  action init = state' = { phase: AwaitingReply, cancelled: false, routed: false }

  action ReceiveOk = all {
    state.phase == AwaitingReply,
    state' = { ...state, phase: InCallback, routed: RegisterBeforeCallback }
  }

  action Cancel = all {
    state.phase == InCallback, not(state.cancelled),
    state' = { ...state, cancelled: true, routed: false }
  }

  action ReturnFromCallback = all {
    state.phase == InCallback,
    state' = { ...state, phase: Returned, routed: state.routed or not(RegisterBeforeCallback) }
  }

  action step = any { ReceiveOk, Cancel, ReturnFromCallback }

  val AliasMatchesSubscription = state.phase == Returned implies (state.routed == not(state.cancelled))
}
