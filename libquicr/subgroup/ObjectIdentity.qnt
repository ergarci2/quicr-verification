module ObjectIdentity {
  type Input = IdenticalCopy | ChangedPayload | ChangedProperties | ChangedPriority | ChangedSubgroup | ChangedPreference | OtherTrack | OtherGroup | OtherObject
  type Outcome = Waiting | FirstCached | Delivered | SameObject | Malformed
  type Fault = Correct | IgnoreConflicts | OmitTrackKey

  const FaultMode: Fault

  type Object = {
    track: int, group: int, id: int, subgroup: int, priority: int,
    datagram: bool, payload: int, immutableProperties: int,
  }

  pure val Original: Object = {
    track: 1, group: 2, id: 3, subgroup: 0, priority: 5,
    datagram: false, payload: 1, immutableProperties: 7,
  }

  pure def second(input: Input): Object = match input {
    | IdenticalCopy => Original
    | ChangedPayload => { ...Original, payload: 2 }
    | ChangedProperties => { ...Original, immutableProperties: 8 }
    | ChangedPriority => { ...Original, priority: 6 }
    | ChangedSubgroup => { ...Original, subgroup: 1 }
    | ChangedPreference => { ...Original, datagram: true }
    | OtherTrack => { ...Original, track: 2, payload: 2 }
    | OtherGroup => { ...Original, group: 3, payload: 2 }
    | OtherObject => { ...Original, id: 4, payload: 2 }
  }

  var state: { input: Input, outcome: Outcome }

  action init = state' = { input: IdenticalCopy, outcome: Waiting }

  action ReceiveFirst = all {
    state.outcome == Waiting,
    state' = { ...state, outcome: FirstCached },
  }

  action ReceiveSecond(input) = {
    val object = second(input)
    val sameKey = (FaultMode == OmitTrackKey or object.track == Original.track) and
    object.group == Original.group and object.id == Original.id
    val conflict = object.payload != Original.payload or object.immutableProperties != Original.immutableProperties or
    object.priority != Original.priority or object.subgroup != Original.subgroup or object.datagram != Original.datagram
    val outcome =
    if (not(sameKey)) Delivered
    else if (conflict and FaultMode != IgnoreConflicts) Malformed
    else SameObject
    all {
      state.outcome == FirstCached,
      state' = { ...state, input: input, outcome: outcome },
    }
  }

  action step = any {
    ReceiveFirst,
    {
      nondet input = Set(IdenticalCopy, ChangedPayload, ChangedProperties, ChangedPriority, ChangedSubgroup, ChangedPreference, OtherTrack, OtherGroup, OtherObject).oneOf()
      ReceiveSecond(input)
    },
  }

  val RepeatIsNotMalformed = state.input == IdenticalCopy implies state.outcome != Malformed

  val ConflictingObjectIsMalformed =
    state.input.in(Set(ChangedPayload, ChangedProperties, ChangedPriority, ChangedSubgroup, ChangedPreference)) implies
    state.outcome == Malformed

  val ScopeIncludesTrackAndLocation = state.input.in(Set(OtherTrack, OtherGroup, OtherObject)) implies
    state.outcome == Delivered
}
