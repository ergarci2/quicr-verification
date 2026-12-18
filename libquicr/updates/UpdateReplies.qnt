module UpdateReplies {
  import SetFunctions as sets from "../../common/SetFunctions"

  type HandlerState = Live | ClosedAt (int)
  type ReplyMode = Immediate | DeferredCompletionOrder | DeferredRequestOrder

  // The update IDs are ghost labels. REQUEST_OK and REQUEST_ERROR do not carry
  // them; a peer can associate replies only by their order on the request stream.
  const Mode: ReplyMode
  const AllowClose: bool

  pure val Assumptions = and {
    Mode.in(Set(Immediate, DeferredCompletionOrder, DeferredRequestOrder)),
    AllowClose.in(Bool)
  }
  assume ValidAssumptions = Assumptions

  pure val UpdateIds = 1.to(2)

  var state: {
    received: int, resolved: Set[int], pendingWire: List[int], wireReplies: List[int], handler: HandlerState
  }

  action init = state' = {
    received: 0,
    resolved: Set(),
    pendingWire: [],
    wireReplies: [],
    handler: Live
  }

  // Built-in handlers return immediately. A deferred override can
  // leave update 1 outstanding while update 2 arrives.
  action Receive = all {
    state.handler == Live,
    state.received < 2,
    Mode != Immediate or state.received == state.wireReplies.length(),
    state' = { ...state, received: state.received + 1 }
  }

  action Resolve = {
    nondet id = UpdateIds.oneOf()
    all {
      id <= state.received,
      not(id.in(state.resolved)),
      state' = { ...state,
        resolved: state.resolved.union(Set(id)),
        pendingWire: if (state.handler == Live and Mode != DeferredRequestOrder) state.pendingWire.append(id) else state.pendingWire }
    }
  }

  // A guard implementation holds an early result until every preceding update
  // has a response ready. This is the deferred request-order control.
  action FlushInOrder = {
    val nextId = state.wireReplies.length() + state.pendingWire.length() + 1
    all {
      Mode == DeferredRequestOrder,
      state.handler == Live,
      nextId <= state.received,
      nextId.in(state.resolved),
      state' = { ...state, pendingWire: state.pendingWire.append(nextId) }
    }
  }

  action SendReply = all {
    state.handler == Live,
    state.pendingWire.length() > 0,
    state' = { ...state,
      wireReplies: state.wireReplies.append(state.pendingWire.head()),
      pendingWire: state.pendingWire.tail() }
  }

  // The continuation at session.cpp:4955-4969 drops a result after its parent
  // handler disappears or its request stream changes or closes. Model closure
  // only before a queued send.
  action CloseHandler = all {
    AllowClose,
    state.handler == Live,
    state.received > 0,
    state.pendingWire.length() == 0,
    state' = { ...state, handler: ClosedAt(state.wireReplies.length()) }
  }

  action step = any {
    Receive,
    Resolve,
    FlushInOrder,
    SendReply,
    CloseHandler
  }

  temporal SpecFairness = and {
    Receive.weakFair(state),
    Resolve.weakFair(state),
    FlushInOrder.weakFair(state),
    SendReply.weakFair(state)
  }

  val TypeOK = and {
    state.received.in(0.to(2)),
    state.resolved.subseteq(UpdateIds),
    state.pendingWire.indices().forall(i => state.pendingWire[i].in(UpdateIds)),
    state.wireReplies.indices().forall(i => state.wireReplies[i].in(UpdateIds)),
    match state.handler {
      | Live => true
      | ClosedAt (count) => count.in(0.to(2))
    }
  }

  val NoDuplicateReply = state.wireReplies.indices().sets::isInjective(i => state.wireReplies[i])

  val NoReplyAfterClose = match state.handler {
    | Live => true
    | ClosedAt (count) => state.wireReplies.length() == count
  }

  // This checks FIFO pairing, assuming no coalescing and two distinct replies.
  // It is intentionally a conditional interoperability property, not a claim
  // that the wire carries an explicit update ID.
  val WireRepliesInRequestOrder = state.wireReplies.indices().forall(i => state.wireReplies[i] == i + 1)

  val Quiescent = state.handler != Live or state.received == 2 and state.wireReplies.length() == 2

  temporal EventuallyQuiescent = eventually(Quiescent)
}
