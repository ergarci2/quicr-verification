module PublisherRegistry {
  const AllowSecondPublisher: bool
  const EndWithRemaining: bool
  const AccumulateUnboundStreams: bool

  pure val Publishers = Set(1, 2)

  var state: { bound: Set[int], opened: int -> int, unboundStreams: int, totalOpened: int, reported: int }

  action init = state' = {
    bound: Set(), opened: Publishers.mapBy(p => 0), unboundStreams: 0, totalOpened: 0, reported: -1
  }

  val publishDone = state.reported >= 0

  action Bind(publisher) = all {
    publisher.in(Publishers.exclude(state.bound)),
    state.bound == Set() or AllowSecondPublisher,
    not(publishDone),
    state' = { ...state, bound: state.bound.union(Set(publisher)), opened: state.opened.set(publisher, 0) }
  }

  // Count each new stream once in the subscription history, even after unbind.
  action OpenStream(publisher) = all {
    publisher.in(state.bound),
    not(publishDone),
    state.opened.get(publisher) == 0,
    state.totalOpened < 4,
    state' = { ...state, opened: state.opened.set(publisher, 1), totalOpened: state.totalOpened + 1 }
  }

  action Unbind(publisher) = {
    val remaining = state.bound.exclude(Set(publisher))
    val count = state.opened.get(publisher)
    val accumulated = state.unboundStreams + count
    all {
      publisher.in(state.bound),
      not(publishDone),
      state' = {
        ...state,
        bound: remaining,
        unboundStreams: if (AccumulateUnboundStreams) accumulated else 0,
        reported: if (remaining == Set() or EndWithRemaining)
          (if (AccumulateUnboundStreams) accumulated else count)
        else state.reported
      }
    }
  }

  action step = {
    nondet publisher = Publishers.oneOf()
    any { Bind(publisher), OpenStream(publisher), Unbind(publisher) }
  }

  val NoPrematurePublishDone = publishDone implies state.bound == Set()
  val ReportedStreamCountExact = publishDone implies state.reported == state.totalOpened

  // The expected counterexample witnesses the last unbind ending the request.
  val PublishDoneUnreachable = not(publishDone)
}
