module DeliveryTimeoutTest {
  import DeliveryTimeout(IsDatagram = false, HonorTimeouts = true, StartAtEnqueue = false) as stream from "./DeliveryTimeout"
  import DeliveryTimeout(IsDatagram = true, HonorTimeouts = true, StartAtEnqueue = false) as datagram from "./DeliveryTimeout"

  run firstByteAgesBeforeEnqueueTest = stream::Begin(2, 1, 0, 0)
    .then(stream::ReceiveFirstByte)
    .then(stream::Tick)
    .then(stream::Tick)
    .then(stream::Enqueue)
    .then(stream::TryHandoff)
    .expect(stream::state.object == stream::Reset(2))

  run smallerSubgroupLimitExpiresDatagramTest = datagram::Begin(2, 0, 0, 1)
    .then(datagram::ReceiveFirstByte)
    .then(datagram::Enqueue)
    .then(datagram::Tick)
    .then(datagram::Tick)
    .then(datagram::TryHandoff)
    .expect(datagram::state.object == datagram::Dropped)

  run subgroupTimerWaitsForCommitmentTest = stream::Begin(0, 0, 2, 1)
    .then(stream::ReceiveFirstByte)
    .then(stream::Enqueue)
    .then(stream::TryHandoff)
    .then(stream::PublicationComplete)
    .then(stream::Tick)
    .expect(stream::state.subgroup == stream::SubgroupReset)

  run timelyCommitPreventsResetTest = stream::Begin(0, 0, 2, 1)
    .then(stream::ReceiveFirstByte)
    .then(stream::Enqueue)
    .then(stream::PublicationComplete)
    .then(stream::TryHandoff)
    .then(stream::AllDataCommitted)
    .then(stream::Tick)
    .expect(stream::state.subgroup == stream::Committed)

  run zeroDeadlinesPermitLateHandoffTest = stream::Begin(0, 0, 0, 0)
    .then(stream::ReceiveFirstByte)
    .then(stream::PublicationComplete)
    .then(stream::Tick)
    .then(stream::Tick)
    .then(stream::Enqueue)
    .then(stream::TryHandoff)
    .then(stream::AllDataCommitted)
    .expect(stream::state.subgroup == stream::Committed)
}
