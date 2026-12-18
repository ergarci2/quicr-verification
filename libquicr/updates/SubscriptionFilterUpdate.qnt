module SubscriptionFilterUpdate {
  type Change = NoUpdate | Narrow | Widen | Omitted
  type Channel = Subgroup | Datagram
  type Fault = Correct | IgnoreRange | ClearOmittedFilter | OmitLargest
  type Filter = { first: int, last: int }
  type Object = { location: int, channel: Channel }

  const FaultMode: Fault

  pure val Original: Filter = { first: 2, last: 3 }
  pure val Largest = 4

  pure def includes(bounds: Filter, location: int): bool =
    bounds.first <= location and location <= bounds.last

  pure def updated(change: Change): Filter = match change {
    | Narrow => { first: 3, last: 3 }
    | Widen => { first: 2, last: 4 }
    | _ => Original
  }

  var state: {
    change: Change,
    active: Filter,
    responseLargest: int,
    inFlightBefore: Set[Object],
    sentAfter: Set[Object],
    lateOutOfRange: Set[Channel],
  }

  action init = state' = {
    change: NoUpdate, active: Original, responseLargest: 0,
    inFlightBefore: Set(), sentAfter: Set(), lateOutOfRange: Set(),
  }

  action Send(object) = all {
    includes(state.active, object.location),
    if (state.change == NoUpdate) all {
      state.inFlightBefore == Set(),
      state' = { ...state, inFlightBefore: Set(object) },
    } else all {
      state.sentAfter == Set(),
      state' = { ...state, sentAfter: Set(object) },
    },
  }

  action Apply(update) = {
    val bounds =
    if (FaultMode == IgnoreRange) Original
    else if (FaultMode == ClearOmittedFilter and update == Omitted) { first: 1, last: 4 }
    else updated(update)
    all {
      state.change == NoUpdate,
      state' = {
        ...state,
        change: update,
        active: bounds,
        responseLargest: if (FaultMode == OmitLargest) 0 else Largest,
      },
    }
  }

  action ReceivePrevious(object) = all {
    state.change != NoUpdate,
    object.in(state.inFlightBefore),
    state' = {
      ...state,
      inFlightBefore: Set(),
      lateOutOfRange: if (includes(updated(state.change), object.location))
        state.lateOutOfRange
      else
        state.lateOutOfRange.union(Set(object.channel)),
    },
  }

  action step = any {
    {
      nondet location = 1.to(Largest).oneOf()
      nondet channel = Set(Subgroup, Datagram).oneOf()
      val object = { location: location, channel: channel }
      any {
        Send(object),
        ReceivePrevious(object),
      }
    },
    {
      nondet update = Set(Narrow, Widen, Omitted).oneOf()
      Apply(update)
    },
  }

  val NarrowedRangeAppliesToNewSends = state.change == Narrow implies
    state.sentAfter.forall(object => object.location == 3)

  val WidenedRangeIsInstalled = state.change == Widen implies state.active == { first: 2, last: 4 }

  val OmittedFilterRemains = state.change == Omitted implies state.active == Original

  val UpdateReportsLargest = state.change != NoUpdate implies state.responseLargest == Largest

  // A widened filter can admit new sends that the original range excluded.
  val NoNewLocationAfterWidening = state.change == Widen implies
    state.sentAfter.forall(object => object.location != 4)

  // An old subgroup or datagram may still arrive after a narrowing update.
  val NoOldSubgroupOutsideNewRange = not(Subgroup.in(state.lateOutOfRange))
  val NoOldDatagramOutsideNewRange = not(Datagram.in(state.lateOutOfRange))
}
