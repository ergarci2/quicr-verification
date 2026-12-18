module RequestIdAdmission {
  import RequestIds as ids from "../../common/RequestIds"

  type Stage = Initial | Opened | Ready | Probed
  type Reply = NoReply | RequestOk | SessionError (int)
  type WireRequest = { conn: int, stream: int, id: int, update: bool }

  const Scenarios: Set[str]
  const PeerStarts: Set[int]
  const ValidateIds: bool

  var state: {
    scenario: str, peerStart: int, stage: Stage,
    live: Set[(int, int)], seen: Set[(int, int)], reply: Reply
  }

  action init = {
    nondet scenario = Scenarios.oneOf()
    nondet peerStart = PeerStarts.oneOf()
    state' = { scenario: scenario, peerStart: peerStart, stage: Initial,
      live: Set(), seen: Set(), reply: NoReply }
  }

  val Original = { conn: 1, stream: 4, id: state.peerStart, update: false }
  val NextId = ids::advance(state.peerStart, 1)
  val Update = { ...Original, id: NextId, update: true }

  // Draft 18 §10.1 scopes IDs to the session, including UPDATE on an existing
  // bidi stream. The pinned registry detects a live duplicate opener, whose
  // native QUIC close uses 0x5. Its UPDATE path does not enter that registry.
  action Receive(request: WireRequest, stage: Stage): bool = {
    val key = (request.conn, request.id)
    val invalid = not(ids::hasParity(request.id, state.peerStart)) or key.in(state.seen)
    val reply = if (ValidateIds and invalid) SessionError(4)
    else if (not(request.update) and key.in(state.live)) SessionError(5)
    else RequestOk
    all {
      not(request.update) or (request.conn == Original.conn and request.stream == Original.stream
        and (Original.conn, Original.id).in(state.live)),
      state' = { ...state, stage: stage, reply: reply,
        live: if (reply == RequestOk and not(request.update)) state.live.union(Set(key)) else state.live,
        seen: if (reply == RequestOk and (ValidateIds or not(request.update))) state.seen.union(Set(key)) else state.seen }
    }
  }

  action OpenOriginal = all { state.stage == Initial, Receive(Original, Opened) }

  action Prepare = all {
    state.stage == Opened,
    if (state.scenario.in(Set("update-reuse", "update-parity")))
      Receive(if (state.scenario == "update-parity") { ...Update, id: 1 - state.peerStart } else Update,
        if (state.scenario == "update-parity") Probed else Ready)
    else state' = { ...state, stage: Ready,
      live: if (state.scenario == "retired") state.live.exclude(Set((Original.conn, Original.id))) else state.live }
  }

  action Probe = all {
    state.stage == Ready,
    Receive({ ...Original, conn: if (state.scenario == "cross-session") 2 else Original.conn,
      stream: 8,
      id: if (state.scenario == "parity") 1 - state.peerStart
      else if (state.scenario == "update-reuse") NextId else Original.id }, Probed)
  }

  action step = any { OpenOriginal, Prepare, Probe }

  val ValidSetupAccepted = state.stage.in(Set(Opened, Ready)) implies state.reply == RequestOk
  val WrongParityCloses = state.stage == Probed and state.scenario == "parity" implies state.reply == SessionError(4)
  val LiveDuplicateClosesWithInvalidRequestId = state.stage == Probed and state.scenario == "live" implies state.reply == SessionError(4)
  val RetiredDuplicateCloses = state.stage == Probed and state.scenario == "retired" implies state.reply == SessionError(4)
  val UpdateIdCannotBeReused = state.stage == Probed and state.scenario == "update-reuse" implies state.reply == SessionError(4)
  val WrongParityUpdateCloses = state.stage == Probed and state.scenario == "update-parity" implies state.reply == SessionError(4)
  val IdCanRepeatOnDifferentSessions = state.stage == Probed and state.scenario == "cross-session" implies state.reply == RequestOk
}
