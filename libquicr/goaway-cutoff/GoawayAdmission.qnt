module GoawayAdmission {
  import Lists as lists from "../../common/Lists"

  type Scope = Control | Request (int)
  type Reply = NoReply | RequestOk | GoingAway
  type Closure = Open | ProtocolViolation

  const Scenarios: Set[str]
  const RejectQueuedAtCutoff: bool
  const RequireControlCutoff: bool
  const RejectRepeatedScope: bool

  pure val Cutoff = 2

  var state: {
    scenario: str, queuedId: int, queued: bool, sent: bool, reply: Reply,
    received: List[Scope], missingCutoff: bool, closure: Closure
  }

  action init = {
    nondet scenario = Scenarios.oneOf()
    nondet queuedId = Set(2, 4).oneOf()
    state' = { scenario: scenario, queuedId: queuedId, queued: false, sent: false, reply: NoReply,
      received: [], missingCutoff: false, closure: Open }
  }

  // The request passed admission before the application sent GOAWAY. The
  // source checks the cutoff on incoming messages, before a reply is queued.
  action QueueRequest = all {
    state.scenario == "queued", not(state.queued),
    state' = { ...state, queued: true }
  }

  action SendGoaway = all {
    state.queued, not(state.sent),
    state' = { ...state, sent: true }
  }

  action ResolveQueued = all {
    state.sent, state.reply == NoReply,
    state' = { ...state, reply: if (RejectQueuedAtCutoff and state.queuedId >= Cutoff) GoingAway else RequestOk }
  }

  // Draft 18 §10.4 includes a cutoff on control GOAWAY only and permits one
  // GOAWAY per stream. The pinned control parser reads an optional cutoff.
  action Receive(scope: Scope, hasCutoff: bool): bool = {
    val missing = scope == Control and not(hasCutoff)
    val repeated = scope.in(lists::elements(state.received))
    all {
      state.closure == Open,
      state' = { ...state, received: state.received.append(scope), missingCutoff: state.missingCutoff or missing,
        closure: if ((missing and RequireControlCutoff) or (repeated and RejectRepeatedScope)) ProtocolViolation else Open }
    }
  }

  action ReceiveFirst = all {
    state.scenario != "queued", state.received == [],
    if (state.scenario == "request-repeat") Receive(Request(1), false)
    else Receive(Control, state.scenario != "missing")
  }

  action ReceiveSecond = all {
    state.received.length() == 1, state.scenario.in(Set("control-repeat", "request-repeat", "distinct")),
    if (state.scenario == "control-repeat") Receive(Control, true)
    else Receive(Request(1), false)
  }

  action step = any { QueueRequest, SendGoaway, ResolveQueued, ReceiveFirst, ReceiveSecond }

  val QueuedAtCutoffRejected = state.sent and state.reply != NoReply implies state.reply == GoingAway
  val ControlReceiptRequiresCutoff = state.missingCutoff implies state.closure == ProtocolViolation
  val RepeatedScopeCloses = state.received.length() == 2 and state.received[0] == state.received[1] implies
    state.closure == ProtocolViolation
  val LegalNoticesRemainOpen = (state.scenario == "distinct" or
    (state.scenario.in(Set("control-repeat", "request-repeat")) and state.received.length() == 1)) implies state.closure == Open
}
