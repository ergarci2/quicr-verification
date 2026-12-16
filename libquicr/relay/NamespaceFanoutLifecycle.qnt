module NamespaceFanoutLifecycle {
  const WithdrawOnAnyPublisher: bool
  const DeliverAfterCancel: bool

  pure val Publishers = Set(1, 2)
  pure val Subscribers = Set(1, 2, 3)
  pure val Matching = Set(1, 2)
  var state: {
    publishers: Set[int], started: Set[int], subscriptions: Set[int], blocked: bool,
    pendingNamespace: Set[int], advertised: Set[int], pendingDone: Set[int], sentDone: Set[int],
    prematureDone: bool, staleDelivery: bool, wrongDelivery: bool
  }

  action init = state' = {
    publishers: Set(), started: Set(), subscriptions: Subscribers, blocked: true,
    pendingNamespace: Set(), advertised: Set(), pendingDone: Set(), sentDone: Set(),
    prematureDone: false, staleDelivery: false, wrongDelivery: false
  }

  val MatchingSubscribers = state.subscriptions.intersect(Matching)

  def DeliveryUnblocked(sub) = sub != 2 or not(state.blocked)

  // The literal fixture provides an independent check of the relay's match set.
  def RecordDelivery(sub) = {
    ...state,
    staleDelivery: state.staleDelivery or not(sub.in(state.subscriptions)),
    wrongDelivery: state.wrongDelivery or not(sub.in(Set(1, 2)))
  }

  action Publish(pub) = {
    val first = state.publishers == Set()
    all {
      not(pub.in(state.started)), state.started == Set() or state.publishers != Set(),
      state' = { ...state, publishers: state.publishers.union(Set(pub)), started: state.started.union(Set(pub)),
        pendingNamespace: if (first) MatchingSubscribers else state.pendingNamespace }
    }
  }

  action Withdraw(pub) = {
    val remaining = state.publishers.exclude(Set(pub))
    val sendDone = remaining == Set() or WithdrawOnAnyPublisher
    all {
      pub.in(state.publishers),
      state' = { ...state, publishers: remaining,
        pendingDone: if (sendDone) MatchingSubscribers.exclude(state.sentDone)
        else state.pendingDone }
    }
  }

  action Cancel(sub) = all {
    sub.in(state.subscriptions),
    state' = { ...state, subscriptions: state.subscriptions.exclude(Set(sub)),
      pendingNamespace: if (DeliverAfterCancel) state.pendingNamespace else state.pendingNamespace.exclude(Set(sub)),
      pendingDone: if (DeliverAfterCancel) state.pendingDone else state.pendingDone.exclude(Set(sub)) }
  }

  action Unblock = all {
    state.blocked,
    state' = { ...state, blocked: false }
  }

  action NotifyNamespace(sub) = all {
    sub.in(state.pendingNamespace), DeliveryUnblocked(sub),
    state' = { ...RecordDelivery(sub), pendingNamespace: state.pendingNamespace.exclude(Set(sub)),
      advertised: state.advertised.union(Set(sub)) }
  }

  action NotifyDone(sub) = all {
    sub.in(state.pendingDone), sub.in(state.advertised), DeliveryUnblocked(sub),
    state' = { ...RecordDelivery(sub), pendingDone: state.pendingDone.exclude(Set(sub)),
      sentDone: state.sentDone.union(Set(sub)), prematureDone: state.prematureDone or state.publishers != Set() }
  }

  action step = any {
    Unblock,
    {
      nondet pub = Publishers.oneOf()
      any { Publish(pub), Withdraw(pub) }
    },
    {
      nondet sub = Subscribers.oneOf()
      any { Cancel(sub), NotifyNamespace(sub), NotifyDone(sub) }
    }
  }

  val LastPublisherWithdrawsNamespace = not(state.prematureDone)
  val OnlyLiveMatchingSubscribersReceive = not(state.staleDelivery or state.wrongDelivery)
  val NamespaceBeforeDone = state.sentDone.subseteq(state.advertised)

  temporal FairSpecFairness = and {
    Unblock.weakFair(state),
    Subscribers.forall(s => NotifyNamespace(s).weakFair(state) and NotifyDone(s).weakFair(state))
  }
  temporal LiveFanoutDrains = leadsTo(state.publishers == Set() and state.started != Set(),
    state.pendingNamespace == Set() and state.pendingDone == Set())
}
