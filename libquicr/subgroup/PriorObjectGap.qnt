module PriorObjectGap {
  type Fault = Correct | IgnoreContradiction | IgnoreInvalidProperty

  const FaultMode: Fault

  pure val ReportingObject = 3
  pure val PriorObjects = 0.to(ReportingObject - 1)

  var state: {
    received: Set[int],
    absent: Set[int],
    reported: bool,
    malformed: bool,
    gapCoveredReceivedObject: bool,
    objectArrivedInsideGap: bool,
    gapExceedsObjectId: bool,
    propertyRepeated: bool,
  }

  action init = state' = {
    received: Set(), absent: Set(), reported: false, malformed: false,
    gapCoveredReceivedObject: false, objectArrivedInsideGap: false,
    gapExceedsObjectId: false, propertyRepeated: false,
  }

  action ReceivePriorObject(id) = {
    val contradictsGap = id.in(state.absent)
    all {
      not(state.malformed) and not(id.in(state.received)),
      state' = {
        ...state,
        received: state.received.union(Set(id)),
        objectArrivedInsideGap: state.objectArrivedInsideGap or contradictsGap,
        malformed: contradictsGap and FaultMode != IgnoreContradiction,
      },
    }
  }

  action ReceiveGap(count, repeated) = {
    val absent = PriorObjects.filter(id => id >= ReportingObject - count)
    val contradictsObject = absent.intersect(state.received) != Set()
    val invalidProperty = count > ReportingObject or repeated
    all {
      not(state.reported or state.malformed),
      state' = {
        ...state,
        absent: absent,
        reported: true,
        gapCoveredReceivedObject: contradictsObject,
        gapExceedsObjectId: count > ReportingObject,
        propertyRepeated: repeated,
        malformed: (contradictsObject and FaultMode != IgnoreContradiction) or
        (invalidProperty and FaultMode != IgnoreInvalidProperty),
      },
    }
  }

  action step = any {
    {
      nondet id = PriorObjects.oneOf()
      ReceivePriorObject(id)
    },
    {
      nondet count = 0.to(ReportingObject + 1).oneOf()
      nondet repeated = Bool.oneOf()
      ReceiveGap(count, repeated)
    },
  }

  val GapCannotCoverReceivedObject = state.gapCoveredReceivedObject implies state.malformed
  val ObjectCannotArriveInsideGap = state.objectArrivedInsideGap implies state.malformed
  val GapCannotExceedObjectId = state.gapExceedsObjectId implies state.malformed
  val GapPropertyCannotRepeat = state.propertyRepeated implies state.malformed
}
