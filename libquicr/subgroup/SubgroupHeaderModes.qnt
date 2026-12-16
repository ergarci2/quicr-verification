module SubgroupHeaderModes {
  type HeaderMode = Explicit | Zero | FromFirstObject
  type HeaderPhase = New | HeaderSent | HeaderParsed | Delivered
  type SubgroupReference = NoSubgroupId | SubgroupId (int)

  const Mode: HeaderMode
  const FirstObjectId: int
  const PublisherSubgroupId: int

  pure val Assumptions = and {
    Mode.in(Set(Explicit, Zero, FromFirstObject)),
    PublisherSubgroupId.in(0.to(3)),
    FirstObjectId.in(0.to(3))
  }
  assume ValidAssumptions = Assumptions

  var wireSubgroupId: SubgroupReference
  var phase: HeaderPhase
  var receiverSubgroupId: SubgroupReference

  action init = all {
    phase' = New,
    wireSubgroupId' = NoSubgroupId,
    receiverSubgroupId' = NoSubgroupId
  }

  // PublishObject writes the subgroup ID only in explicit mode.
  action PublishHeader = all {
    phase == New,
    phase' = HeaderSent,
    wireSubgroupId' = (if (Mode == Explicit) SubgroupId(PublisherSubgroupId) else NoSubgroupId),
    receiverSubgroupId' = receiverSubgroupId
  }

  // The header parser uses the explicit ID or zero; from-first remains unset.
  action ReceiveHeader = all {
    phase == HeaderSent,
    phase' = HeaderParsed,
    receiverSubgroupId' = match Mode {
      | Explicit => wireSubgroupId
      | Zero => SubgroupId(0)
      | FromFirstObject => NoSubgroupId
    },
    wireSubgroupId' = wireSubgroupId
  }

  // RecvSubgroupObject fills an omitted subgroup ID from the first Object ID.
  action ReceiveFirstObject = all {
    phase == HeaderParsed,
    phase' = Delivered,
    receiverSubgroupId' = (if (Mode == FromFirstObject) SubgroupId(FirstObjectId) else receiverSubgroupId),
    wireSubgroupId' = wireSubgroupId
  }

  action step = any {
    PublishHeader,
    ReceiveHeader,
    ReceiveFirstObject
  }

  pure def ValidId(reference) = match reference {
    | NoSubgroupId => true
    | SubgroupId (id) => id.in(0.to(3))
  }

  val TypeOK = ValidId(wireSubgroupId) and ValidId(receiverSubgroupId)

  val PublisherReceiverAgree = phase == Delivered implies receiverSubgroupId == SubgroupId(PublisherSubgroupId)
}
