module UpstreamSubscribe {
  const AcknowledgePendingUpstream: bool

  type Upstream = Pending | Established | Rejected
  type Downstream = Waiting | Accepted | Failed | Cancelled

  var state: { upstream: Upstream, downstream: Downstream }

  // A fresh upstream request has been issued. No existing subscription can satisfy the relay.
  action init = state' = { upstream: Pending, downstream: Waiting }

  action ReceiveUpstream(result: Upstream): bool = all {
    state.upstream == Pending,
    result != Pending,
    state' = { ...state, upstream: result }
  }

  action Respond = all {
    state.downstream == Waiting,
    state.upstream != Pending or AcknowledgePendingUpstream,
    state' = { ...state, downstream: if (state.upstream == Rejected) Failed else Accepted }
  }

  action CancelDownstream = all {
    state.downstream == Waiting,
    state' = { ...state, downstream: Cancelled }
  }

  action step = any {
    ReceiveUpstream(Established),
    ReceiveUpstream(Rejected),
    Respond,
    CancelDownstream
  }

  invariant SuccessRequiresEstablishedUpstream = state.downstream == Accepted implies state.upstream == Established
}
