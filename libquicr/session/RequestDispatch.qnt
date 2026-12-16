module RequestDispatch {
  import RequestIds as ids from "../../common/RequestIds"

  const ValidateIncomingId: bool
  const RejectLiveDuplicate: bool
  const MatchReplyConnection: bool
  const RetainStatusReplyOnFin: bool

  type Request = { conn: int, stream: int, id: int, kind: str }
  pure val Old = { conn: 1, stream: 4, id: 0, kind: "subscribe" }
  pure val New = { conn: 2, stream: 4, id: 0, kind: "fetch" }
  pure val Status = { conn: 1, stream: 8, id: 2, kind: "track-status" }
  pure val OtherKind = { ...Old, stream: 12, kind: "publish" }
  pure val ReusedId = { ...Old, stream: 16 }
  pure val BadParity = { ...Old, id: 1 }
  pure val Inputs = Set(Old, New, Status, OtherKind, ReusedId, BadParity)

  var state: {
    seen: Set[(int, int)], attempts: Set[Request], active: Set[Request],
    closedConnections: Set[int], errored: Set[int], invalidIdErrors: Set[int], invalidSeen: Set[int], statusFin: bool,
    invalidAccepted: bool, deferred: bool, wrongReply: bool, statusOrphaned: bool
  }

  action init = state' = {
    seen: Set(), attempts: Set(), active: Set(), closedConnections: Set(), errored: Set(), invalidIdErrors: Set(), invalidSeen: Set(),
    statusFin: false, invalidAccepted: false, deferred: false, wrongReply: false, statusOrphaned: false
  }

  action Receive(r) = {
    val identity = (r.conn, r.id)
    val reused = identity.in(state.seen)
    val invalid = r.id % 2 != 0 or reused
    val invalidIdError = ValidateIncomingId and (not(ids::hasParity(r.id, ids::ClientStart)) or reused)
    val liveDuplicate = state.active.exists(a => (a.conn, a.id) == identity)
    val accept = not(invalidIdError or (RejectLiveDuplicate and liveDuplicate))
    all {
      not(r.in(state.attempts)),
      not(r.conn.in(state.closedConnections.union(state.errored))),
      state' = { ...state, attempts: state.attempts.union(Set(r)), seen: state.seen.union(Set(identity)),
        active: if (accept) state.active.union(Set(r)) else state.active.filter(a => a.conn != r.conn),
        errored: if (accept) state.errored else state.errored.union(Set(r.conn)),
        invalidIdErrors: if (invalidIdError) state.invalidIdErrors.union(Set(r.conn)) else state.invalidIdErrors,
        invalidSeen: if (invalid) state.invalidSeen.union(Set(r.conn)) else state.invalidSeen,
        invalidAccepted: state.invalidAccepted or (invalid and accept),
        deferred: state.deferred or (accept and r == Old) }
    }
  }

  action EndRequest(r) = all {
    r.in(state.active),
    state' = { ...state, active: state.active.exclude(Set(r)) }
  }

  action TrackStatusFin = all {
    Status.in(state.active), not(state.statusFin),
    // The requestor's send-side FIN leaves the response side live.
    state' = { ...state, statusFin: true, statusOrphaned: not(RetainStatusReplyOnFin),
      active: if (RetainStatusReplyOnFin) state.active else state.active.exclude(Set(Status)) }
  }

  action CloseOld = all {
    Old.in(state.attempts), not(1.in(state.closedConnections)),
    state' = { ...state, closedConnections: state.closedConnections.union(Set(1)),
      active: state.active.filter(r => r.conn != 1) }
  }

  action ResolveOld = {
    val candidates = state.active.filter(r => r.stream == Old.stream and r.id == Old.id)
    val wrong = not(MatchReplyConnection) and not(Old.in(state.active)) and New.in(candidates)
    all {
      state.deferred,
      state' = { ...state, deferred: false, wrongReply: state.wrongReply or wrong }
    }
  }

  action step = any {
    {
      nondet r = Inputs.oneOf()
      any { Receive(r), EndRequest(r) }
    },
    TrackStatusFin, CloseOld, ResolveOld
  }

  val InvalidPeerIdRejected = not(state.invalidAccepted) and state.invalidSeen.subseteq(state.invalidIdErrors)
  val LateReplyMatchesConnection = not(state.wrongReply)
  val TrackStatusFinKeepsResponse = not(state.statusOrphaned)
}
