module ControlFrameAdmission {
  const GuardProtocol: bool
  const LimitBuffer: bool
  type Closure = Open | RequestReset | ProtocolClose | PolicyAbort

  pure val Limit = 4
  pure val Types = Set("setup", "subscribe", "reply", "unknown")
  pure val Roles = Set("control", "request")

  var state: {
    ready: bool, expectedReply: bool, closure: Closure, active: bool, kind: str, role: str,
    declared: int, actual: int, buffered: int, parametersValid: bool, badDispatch: bool
  }

  action init = state' = {
    ready: false, expectedReply: false, closure: Open, active: false, kind: "none", role: "control",
    declared: 0, actual: 0, buffered: 0, parametersValid: true, badDispatch: false
  }

  action Begin(kind, role, declared, actual, parametersValid) = all {
    state.closure == Open, not(state.active),
    state' = { ...state, active: true, kind: kind, role: role, declared: declared,
      actual: actual, buffered: 0, parametersValid: parametersValid }
  }

  action ReceiveByte = {
    val over = state.buffered == Limit and LimitBuffer
    all {
      state.active, state.buffered < state.actual,
      state' = { ...state, closure: if (over) PolicyAbort else Open, active: not(over), buffered: if (over) 0 else state.buffered + 1 }
    }
  }

  val ValidFrame = and {
    state.declared == state.actual, state.parametersValid,
    or {
      state.kind == "setup" and state.role == "control" and not(state.ready),
      state.kind == "subscribe" and state.role == "request",
      state.kind == "reply" and state.role == "request" and state.ready and state.expectedReply
    }
  }

  val EarlyRequest = ValidFrame and state.kind == "subscribe" and not(state.ready)
  val CanDispatch = ValidFrame and not(EarlyRequest)

  action Dispatch = {
    val accept = CanDispatch or not(GuardProtocol)
    val closure = if (accept) Open else if (EarlyRequest) RequestReset else ProtocolClose
    all {
      state.active, state.buffered == state.actual,
      state' = { ...state, active: false, buffered: 0, closure: closure,
        ready: state.ready or (accept and state.kind == "setup"),
        expectedReply: state.expectedReply and state.kind != "reply",
        badDispatch: state.badDispatch or (accept and not(CanDispatch)) }
    }
  }

  action AbortPartial = all {
    state.active and state.buffered < state.actual,
    state' = { ...state, closure: PolicyAbort, buffered: 0, active: false }
  }

  action OpenRequest = all {
    state.ready, state.closure == Open, not(state.expectedReply),
    state' = { ...state, expectedReply: true }
  }

  action step = any {
    {
      nondet kind = Types.oneOf()
      nondet role = Roles.oneOf()
      nondet declared = 1.to(5).oneOf()
      nondet actual = Set(declared, declared - 1).oneOf()
      nondet valid = Bool.oneOf()
      Begin(kind, role, declared, actual, valid)
    },
    ReceiveByte, Dispatch, AbortPartial, OpenRequest
  }

  val NoIllegalDispatch = not(state.badDispatch)
  val BoundedReceiveStorage = state.buffered <= Limit
  val ClosedDiscardsFrame = state.closure != Open implies (state.buffered == 0 and not(state.active))
  val EarlyRequestDoesNotCloseSession = EarlyRequest implies state.closure != ProtocolClose

  temporal FairSpecFairness = and {
    AbortPartial.weakFair(state), Dispatch.weakFair(state)
  }
  temporal FrameEventuallyReleased = leadsTo(state.active, not(state.active))
}
