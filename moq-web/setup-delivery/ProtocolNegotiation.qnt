module ProtocolNegotiation {
  const RequireSelectedProtocol: bool
  const CheckSelectedProtocol: bool

  type Selection = Moqt18 | Absent | Malformed | Unoffered
  type Phase = Connecting | Ready | Rejected | SetupStarted

  var state: { phase: Phase, selection: Selection }

  action init = state' = { phase: Connecting, selection: Absent }

  // A browser can report readiness with no selection, but an unoffered
  // protocol fails the WebTransport negotiation itself.
  action ReceiveResponse(selection) = all {
    state.phase == Connecting,
    state' = {
      phase: if (selection == Unoffered) Rejected else Ready,
      selection: selection,
    },
  }

  action BeginSetup = all {
    state.phase == Ready,
    val allowed = not(RequireSelectedProtocol and CheckSelectedProtocol) or state.selection == Moqt18
    state' = { ...state, phase: if (allowed) SetupStarted else Rejected },
  }

  action step = any {
    {
      nondet selection = Set(Moqt18, Absent, Malformed, Unoffered).oneOf()
      ReceiveResponse(selection)
    },
    BeginSetup,
  }

  val SetupRequiresSelectedProtocol =
    (RequireSelectedProtocol and state.phase == SetupStarted) implies state.selection == Moqt18

  val UnofferedProtocolIsRejected =
    state.selection == Unoffered implies state.phase == Rejected
}
