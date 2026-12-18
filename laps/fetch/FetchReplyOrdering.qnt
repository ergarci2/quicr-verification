module FetchReplyOrdering {
  const TreatDataFinAsReplyReady: bool

  type Reply = Pending | Ok | Error
  type Data = NoObject | ObjectReceived | Finished

  var state: { upstreamReply: Reply, upstreamData: Data, downstreamReply: Reply }

  action init = state' = { upstreamReply: Pending, upstreamData: NoObject, downstreamReply: Pending }

  // The request stream carries the response and its End Location. The data stream may finish first.
  action ReceiveReply(reply: Reply): bool = all {
    state.upstreamReply == Pending,
    reply != Pending,
    state' = { ...state, upstreamReply: reply }
  }

  action ReceiveObject = all {
    state.upstreamData == NoObject,
    state' = { ...state, upstreamData: ObjectReceived }
  }

  action ReceiveDataFin = all {
    state.upstreamData == ObjectReceived,
    state' = { ...state, upstreamData: Finished }
  }

  action Respond = all {
    state.downstreamReply == Pending,
    state.upstreamReply != Pending or (TreatDataFinAsReplyReady and state.upstreamData == Finished),
    state' = { ...state, downstreamReply: if (state.upstreamReply == Ok) Ok else Error }
  }

  action step = any { ReceiveReply(Ok), ReceiveReply(Error), ReceiveObject, ReceiveDataFin, Respond }

  invariant RelayWaitsForFetchReply = state.downstreamReply != Pending implies
    (state.upstreamReply != Pending and state.downstreamReply == state.upstreamReply)
}
