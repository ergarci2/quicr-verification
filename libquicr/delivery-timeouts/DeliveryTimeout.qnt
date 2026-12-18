module DeliveryTimeout {
  type ObjectPhase = Missing | Arrived | Queued | PrefixHandedOff | HandedOff | Dropped | Reset (int)
  type SubgroupPhase = Publishing | AwaitingCommit | Committed | SubgroupReset

  const IsDatagram: bool
  const HonorTimeouts: bool
  const StartAtEnqueue: bool

  pure val DeliveryTimeoutCode = 2
  pure val SplitFragments = false
  pure val TwoFragments = true

  var state: {
    now: int, firstByteAt: int, queuedAt: int, attemptedAt: int, prefixHandedOffAt: int, completedAt: int,
    publisherObject: int, subscriberObject: int, publisherSubgroup: int, subscriberSubgroup: int,
    object: ObjectPhase, subgroup: SubgroupPhase
  }

  action Begin(publisherObject, subscriberObject, publisherSubgroup, subscriberSubgroup) = state' = {
    now: 0, firstByteAt: 0, queuedAt: 0, attemptedAt: -1, prefixHandedOffAt: -1, completedAt: 0,
    publisherObject: publisherObject, subscriberObject: subscriberObject,
    publisherSubgroup: publisherSubgroup, subscriberSubgroup: subscriberSubgroup,
    object: Missing, subgroup: Publishing
  }

  action init = {
    nondet publisherObject = 0.to(2).oneOf()
    nondet subscriberObject = 0.to(2).oneOf()
    nondet publisherSubgroup = 0.to(2).oneOf()
    nondet subscriberSubgroup = 0.to(2).oneOf()
    Begin(publisherObject, subscriberObject, publisherSubgroup, subscriberSubgroup)
  }

  pure def MinEnabled(a, b) = if (a == 0 or (b > 0 and b < a)) b else a

  val SubgroupTimeout = MinEnabled(state.publisherSubgroup, state.subscriberSubgroup)

  val ObjectTimeout = {
    val timeout = MinEnabled(state.publisherObject, state.subscriberObject)
    if (IsDatagram) MinEnabled(timeout, SubgroupTimeout) else timeout
  }

  action ReceiveFirstByte = all {
    state.object == Missing,
    state' = { ...state, firstByteAt: state.now, object: Arrived }
  }

  action Enqueue = all {
    state.object == Arrived, state.subgroup != SubgroupReset,
    state' = { ...state, queuedAt: state.now, object: Queued }
  }

  // Local queue delay may start after the first upstream or application payload byte.
  action TryHandoff = {
    val startedAt = if (StartAtEnqueue) state.queuedAt else state.firstByteAt
    val expired = HonorTimeouts and ObjectTimeout > 0 and state.now - startedAt > ObjectTimeout
    val outcome =
    if (expired) if (IsDatagram) Dropped else Reset(DeliveryTimeoutCode)
    else if (SplitFragments and not(IsDatagram) and state.object == Queued) PrefixHandedOff
    else HandedOff
    all {
      state.object == Queued or state.object == PrefixHandedOff,
      state.subgroup != SubgroupReset,
      state' = {
        ...state, attemptedAt: state.now, object: outcome,
        prefixHandedOffAt: if (outcome == PrefixHandedOff) state.now else state.prefixHandedOffAt,
      }
    }
  }

  action PublicationComplete = all {
    not(IsDatagram), state.object != Missing, state.object != Reset(DeliveryTimeoutCode),
    state.subgroup == Publishing,
    state' = { ...state, completedAt: state.now, subgroup: AwaitingCommit }
  }

  // Handing bytes to QUIC and knowing that all bytes have been acknowledged are separate events.
  action AllDataCommitted = all {
    state.subgroup == AwaitingCommit, state.object == HandedOff,
    state' = { ...state, subgroup: Committed }
  }

  action Tick = {
    val nextTime = state.now + 1
    val reset = HonorTimeouts and state.subgroup == AwaitingCommit and state.object != Reset(DeliveryTimeoutCode) and
    SubgroupTimeout > 0 and nextTime - state.completedAt >= SubgroupTimeout
    all {
      state.now < 3,
      state' = { ...state, now: nextTime, subgroup: if (reset) SubgroupReset else state.subgroup }
    }
  }

  action step = any {
    ReceiveFirstByte, Enqueue, TryHandoff, PublicationComplete, AllDataCommitted, Tick
  }

  // Check each original limit independently of the model's minimum calculation.
  val SubgroupLimits = Set(state.publisherSubgroup, state.subscriberSubgroup)
  val ObjectLimits = {
    val limits = Set(state.publisherObject, state.subscriberObject)
    if (IsDatagram) limits.union(SubgroupLimits) else limits
  }
  val ObjectAttemptExpired = ObjectLimits.exists(limit => limit > 0 and state.attemptedAt - state.firstByteAt > limit)
  val SubgroupDeadlineReached = SubgroupLimits.exists(limit => limit > 0 and state.now - state.completedAt >= limit)

  val ExpiredStreamObjectResets = (not(IsDatagram) and ObjectAttemptExpired) implies state.object == Reset(DeliveryTimeoutCode)
  val ExpiredDatagramDrops = (IsDatagram and ObjectAttemptExpired) implies state.object == Dropped
  val TimelyObjectHandedOff = (state.attemptedAt >= 0 and not(ObjectAttemptExpired)) implies
    state.object.in(Set(PrefixHandedOff, HandedOff))
  // A prefix can be timely even if the remaining bytes miss the original object's deadline.
  // A timer restarted at prefix handoff would still allow this attempt.
  val NoResetAfterTimelyPrefix = (
    state.prefixHandedOffAt >= 0 and state.subgroup == Publishing and ObjectAttemptExpired and
    ObjectLimits.forall(limit => limit == 0 or state.attemptedAt - state.prefixHandedOffAt <= limit)
  ) implies state.object != Reset(DeliveryTimeoutCode)
  val UncommittedSubgroupResets = (state.subgroup == AwaitingCommit and state.object != Reset(DeliveryTimeoutCode)) implies
    not(SubgroupDeadlineReached)
  val HandedOffSubgroupTimesOut = state.object == HandedOff implies UncommittedSubgroupResets
  val SubgroupResetHasTimedOut = state.subgroup == SubgroupReset implies SubgroupDeadlineReached
}
