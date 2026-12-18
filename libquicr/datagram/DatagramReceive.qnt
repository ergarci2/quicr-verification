module DatagramReceive {
  type Packet = Canonical | NonminimalType | ReservedType | EmptyProperties | StatusProperties | NormalStatusProperties | UnknownAlias
  type Outcome = Pending | Delivered | Dropped | Buffered | ProtocolViolation
  type Fault = Correct | FirstByteDispatch | DropInvalidType | IgnorePropertiesRules

  const FaultMode: Fault

  pure def wire(packet: Packet): { decodedType: int, extraTypeByte: bool, propertiesLength: int, status: int } =
    match packet {
      | NonminimalType => { decodedType: 0x00, extraTypeByte: true, propertiesLength: 0, status: 0 }
      | ReservedType => { decodedType: 0x22, extraTypeByte: false, propertiesLength: 0, status: 3 }
      | EmptyProperties => { decodedType: 0x01, extraTypeByte: false, propertiesLength: 0, status: 0 }
      | StatusProperties => { decodedType: 0x21, extraTypeByte: false, propertiesLength: 2, status: 3 }
      | NormalStatusProperties => { decodedType: 0x21, extraTypeByte: false, propertiesLength: 2, status: 0 }
      | _ => { decodedType: 0x00, extraTypeByte: false, propertiesLength: 0, status: 0 }
    }

  var state: { packet: Packet, outcome: Outcome }

  action init = state' = { packet: Canonical, outcome: Pending }

  action Receive(packet, bufferUnknown) = {
    val decoded = wire(packet)
    val propertiesPresent = decoded.decodedType % 2 == 1
    val isStatus = decoded.decodedType >= 0x20
    val endOfGroup = (decoded.decodedType / 2) % 2 == 1
    val invalidProperties = propertiesPresent and (
      decoded.propertiesLength == 0 or (isStatus and decoded.status != 0)
    )
    val outcome =
    if (FaultMode == FirstByteDispatch and decoded.extraTypeByte) Dropped
    else if (isStatus and endOfGroup)
      if (FaultMode == DropInvalidType) Dropped else ProtocolViolation
    else if (invalidProperties and FaultMode != IgnorePropertiesRules) ProtocolViolation
    else if (packet == UnknownAlias)
      if (bufferUnknown) Buffered else Dropped

    else Delivered
    all {
      state.outcome == Pending,
      state' = { packet: packet, outcome: outcome },
    }
  }

  action step = {
    nondet packet = Set(Canonical, NonminimalType, ReservedType, EmptyProperties, StatusProperties, NormalStatusProperties, UnknownAlias).oneOf()
    nondet bufferUnknown = Bool.oneOf()
    Receive(packet, bufferUnknown)
  }

  val ValidTypeEncodingsDeliver = state.outcome != Pending and
    state.packet.in(Set(Canonical, NonminimalType, NormalStatusProperties)) implies state.outcome == Delivered

  val ReservedTypeClosesSession = state.outcome != Pending and state.packet == ReservedType implies
    state.outcome == ProtocolViolation

  val EmptyPropertiesClosesSession = state.outcome != Pending and state.packet == EmptyProperties implies
    state.outcome == ProtocolViolation

  val InvalidStatusPropertiesCloseSession = state.outcome != Pending and state.packet == StatusProperties implies
    state.outcome == ProtocolViolation

  // A receiver can drop a datagram with an unknown alias. It cannot deliver it
  // to another subscription or treat the unknown alias as a session error.
  val UnknownAliasDoesNotDeliver = state.outcome != Pending and state.packet == UnknownAlias implies state.outcome.in(Set(Dropped, Buffered))
}
