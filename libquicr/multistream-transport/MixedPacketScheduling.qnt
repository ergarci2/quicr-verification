module MixedPacketScheduling {
  const PreserveZeroOffer: bool
  const PrioritizeControl: bool
  const GuardStreamCredit: bool
  const HonorPriorityUpdate: bool

  var state: {
    clock: int, controlQueued: bool, controlSent: bool, datagram: str, streamLeft: int,
    streamSent: int, streamExpired: int, connectionCredit: int, streamCredit: int,
    streamSlots: int, invalidSend: bool, priorityInversion: bool, zeroDropped: bool,
    datagramRaised: bool, dataPriorityInversion: bool
  }

  action init = state' = {
    clock: 0, controlQueued: true, controlSent: false, datagram: "queued", streamLeft: 2,
    streamSent: 0, streamExpired: 0, connectionCredit: 0, streamCredit: 0, streamSlots: 0,
    invalidSend: false, priorityInversion: false, zeroDropped: false,
    datagramRaised: false, dataPriorityInversion: false
  }

  action GrantConnectionCredit = all {
    state.connectionCredit == 0,
    state' = { ...state, connectionCredit: 1 }
  }

  action GrantStreamCredit = all {
    state.streamCredit == 0 or state.streamSlots == 0,
    state' = { ...state, streamCredit: 1, streamSlots: 1 }
  }

  action Tick = {
    val newTime = state.clock + 1
    val expireStream = newTime == 3
    all {
      state.clock < 3,
      state' = { ...state, clock: newTime,
        datagram: if (newTime >= 2 and state.datagram == "queued") "expired" else state.datagram,
        streamLeft: if (expireStream) 0 else state.streamLeft,
        streamExpired: state.streamExpired + (if (expireStream) state.streamLeft else 0) }
    }
  }

  action ZeroOffer = all {
    not(PreserveZeroOffer), state.datagram == "queued",
    state' = { ...state, datagram: "discarded", zeroDropped: true }
  }

  action SendControl(offer) = all {
    state.controlQueued, offer > 0,
    state' = { ...state, controlQueued: false, controlSent: true }
  }

  action SendDatagram(offer) = all {
    state.datagram == "queued", state.clock < 2, offer >= 2,
    not(PrioritizeControl) or not(state.controlQueued),
    state' = { ...state, datagram: "sent", priorityInversion: state.priorityInversion or state.controlQueued }
  }

  action RaiseDatagramPriority = all {
    state.datagram == "queued", not(state.datagramRaised),
    state' = { ...state, datagramRaised: true }
  }

  def RaisedDatagramFits(offer) = state.datagramRaised and state.datagram == "queued" and offer >= 2

  action SendStream(offer) = all {
    state.streamLeft > 0, offer > 0,
    not(GuardStreamCredit) or (state.streamSlots == 1 and state.streamCredit > 0 and state.connectionCredit > 0),
    not(PrioritizeControl) or not(state.controlQueued),
    not(HonorPriorityUpdate) or not(RaisedDatagramFits(offer)),
    state' = { ...state, streamLeft: state.streamLeft - 1, streamSent: state.streamSent + 1,
      streamCredit: if (state.streamCredit > 0) state.streamCredit - 1 else 0,
      connectionCredit: if (state.connectionCredit > 0) state.connectionCredit - 1 else 0,
      priorityInversion: state.priorityInversion or state.controlQueued,
      dataPriorityInversion: state.dataPriorityInversion or RaisedDatagramFits(offer),
      invalidSend: state.streamCredit <= 0 or state.connectionCredit <= 0 or state.streamSlots == 0 }
  }

  action step = any {
    GrantConnectionCredit, GrantStreamCredit, Tick, ZeroOffer, RaiseDatagramPriority,
    {
      nondet offer = 0.to(2).oneOf()
      any { SendControl(offer), SendDatagram(offer), SendStream(offer) }
    }
  }

  val CreditRespected = not(state.invalidSend)
  val PayloadAccounted = state.streamLeft + state.streamSent + state.streamExpired == 2
  val PendingSurvivesZeroOffer = not(state.zeroDropped)
  val ControlWinsWhenEligible = not(state.priorityInversion)
  val RaisedPriorityIsRespected = not(state.dataPriorityInversion)

  temporal FairSpecFairness = Tick.weakFair(state) and SendControl(1).weakFair(state)
  temporal WorkSettles = eventually(state.controlSent and state.datagram != "queued" and state.streamLeft == 0)
}
