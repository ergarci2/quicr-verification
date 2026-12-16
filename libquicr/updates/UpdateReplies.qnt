module UpdateReplies {
  type HandlerState = Live | ClosedAt (int)

  // The update IDs are ghost labels. REQUEST_OK and REQUEST_ERROR do not carry
  // them; a peer can associate replies only by their order on the request stream.
  const OrderedReplies: bool
  const AllowClose: bool
  const DeferredReplies: bool

  pure val Assumptions = and {
    DeferredReplies.in(Bool),
    OrderedReplies.in(Bool),
    AllowClose.in(Bool)
  }
  assume ValidAssumptions = Assumptions

  pure val UpdateIds = 1.to(2)

  var pendingWire: List[int]
  var received: int
  var handler: HandlerState
  var wireReplies: List[int]
  var resolved: Set[int]

  val stateVars = (received, resolved, pendingWire, wireReplies, handler)

  action init = all {
    received' = 0,
    resolved' = Set(),
    pendingWire' = [],
    wireReplies' = [],
    handler' = Live
  }

  // Built-in handlers return immediately. A deferred override can
  // leave update 1 outstanding while update 2 arrives.
  action Receive = all {
    handler == Live,
    received < 2,
    DeferredReplies or received == wireReplies.length(),
    received' = received + 1,
    resolved' = resolved,
    pendingWire' = pendingWire,
    wireReplies' = wireReplies,
    handler' = handler
  }

  action Resolve = {
    nondet id = UpdateIds.oneOf()
    all {
      id <= received,
      not(id.in(resolved)),
      resolved' = resolved.union(Set(id)),
      pendingWire' = (if (handler == Live and not(OrderedReplies)) pendingWire.append(id) else pendingWire),
      received' = received,
      wireReplies' = wireReplies,
      handler' = handler
    }
  }

  // A guard implementation holds an early result until every preceding update
  // has a response ready. This is a negative control, not pinned source code.
  action FlushInOrder = all {
    OrderedReplies,
    handler == Live,
    wireReplies.length() + pendingWire.length() < received,
    (wireReplies.length() + pendingWire.length() + 1).in(resolved),
    pendingWire' = pendingWire.append(wireReplies.length() + pendingWire.length() + 1),
    received' = received,
    resolved' = resolved,
    wireReplies' = wireReplies,
    handler' = handler
  }

  action SendReply = all {
    handler == Live,
    pendingWire.length() > 0,
    wireReplies' = wireReplies.append(pendingWire.head()),
    pendingWire' = pendingWire.tail(),
    received' = received,
    resolved' = resolved,
    handler' = handler
  }

  // The continuation at session.cpp:4955-4969 drops a result after its parent
  // handler disappears or its request stream changes or closes. Model closure
  // only before a queued send.
  action CloseHandler = all {
    AllowClose,
    handler == Live,
    received > 0,
    pendingWire.length() == 0,
    handler' = ClosedAt(wireReplies.length()),
    received' = received,
    resolved' = resolved,
    pendingWire' = pendingWire,
    wireReplies' = wireReplies
  }

  action step = any {
    Receive,
    Resolve,
    FlushInOrder,
    SendReply,
    CloseHandler
  }

  temporal SpecFairness = and {
    Receive.weakFair(stateVars),
    Resolve.weakFair(stateVars),
    FlushInOrder.weakFair(stateVars),
    SendReply.weakFair(stateVars)
  }

  val TypeOK = and {
    received.in(0.to(2)),
    resolved.subseteq(UpdateIds),
    pendingWire.indices().forall(i => pendingWire[i].in(UpdateIds)),
    wireReplies.indices().forall(i => wireReplies[i].in(UpdateIds)),
    match handler {
      | Live => true
      | ClosedAt (count) => count.in(0.to(2))
    }
  }

  val NoDuplicateReply = 1.to(wireReplies.length()).forall(i =>
    1.to(wireReplies.length()).forall(j => i != j implies wireReplies[i - 1] != wireReplies[j - 1])
  )

  val NoReplyAfterClose = match handler {
    | Live => true
    | ClosedAt (count) => wireReplies.length() == count
  }

  // This checks FIFO pairing, assuming no coalescing and two distinct replies.
  // It is intentionally a conditional interoperability property, not a claim
  // that the wire carries an explicit update ID.
  val WireRepliesInRequestOrder = 1.to(wireReplies.length()).forall(i => wireReplies[i - 1] == i)

  val Quiescent = handler != Live or received == 2 and wireReplies.length() == 2

  temporal EventuallyQuiescent = eventually(Quiescent)
}
