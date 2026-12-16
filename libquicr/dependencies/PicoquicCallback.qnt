module PicoquicCallback {
  type CallbackPhase = PacketReady | AwaitingProvide | BufferProvided

  const StreamCredit: int
  const HeaderBytes: int
  const ConnectionCredit: int
  const PacketBytes: int

  pure val Assumptions = and {
    PacketBytes >= 0,
    PacketBytes > 8,
    HeaderBytes.in(1.to(PacketBytes)),
    StreamCredit >= 0,
    ConnectionCredit >= 0
  }
  assume ValidAssumptions = Assumptions

  pure def Min(a, b) = (if (a < b) a else b)

  pure val OfferedSpace = Min(PacketBytes - HeaderBytes, Min(StreamCredit, ConnectionCredit))

  var capacity: int
  var bufferGranted: bool
  var phase: CallbackPhase
  var requested: int

  action init = all {
    phase' = PacketReady,
    capacity' = 0,
    requested' = 0,
    bufferGranted' = false
  }

  // A stream header can consume the available packet space before picoquic
  // invokes prepare_to_send. Flow-control credit further caps the offer.
  action Prepare = all {
    phase == PacketReady,
    phase' = AwaitingProvide,
    capacity' = OfferedSpace,
    requested' = requested,
    bufferGranted' = bufferGranted
  }

  // picoquic_provide_stream_data_buffer accepts a request when its length is
  // at most allowed_space. A zero-byte request can return a valid pointer.
  action Provide(requestedLength) = all {
    phase == AwaitingProvide,
    requestedLength.in(0.to(capacity + 1)),
    phase' = BufferProvided,
    requested' = requestedLength,
    bufferGranted' = requestedLength <= capacity,
    capacity' = capacity
  }

  action step = any {
    Prepare,
    {
      nondet requestedLength = 0.to(capacity + 1).oneOf()
      Provide(requestedLength)
    }
  }

  val TypeOK = and {
    capacity.in(0.to(PacketBytes)),
    requested.in(0.to(PacketBytes + 1)),
    bufferGranted.in(Bool)
  }

  val GrantMatchesAllowedSpace = phase == BufferProvided implies (bufferGranted iff requested <= capacity)

  // Deliberately false for the nine-byte packet/header configuration.
  val NeverOffersZeroCapacity = phase == AwaitingProvide implies capacity > 0
}
