module ControlStreamCreditTest {
  import ControlStreamCredit(ReserveForControl = true, PreferControl = true)
    as credit from "./ControlStreamCredit"

  run earlySubgroupWaitsForAliasTest = credit::init
    .then(credit::GrantStreamSlot)
    .then(credit::OpenStream("control"))
    .then(credit::GrantStreamSlot)
    .then(credit::OpenStream("subgroup"))
    .then(credit::GrantStreamByte("control"))
    .then(credit::GrantStreamByte("subgroup"))
    .then(credit::GrantInitialConnectionBytes(2))
    .then(credit::SendControl)
    .then(credit::SendSubgroup)
    .then(credit::ReceiveSubgroup)
    .expect(credit::state.subgroupReceived and not(credit::state.subgroupConsumed) and not(credit::state.aliasKnown))
    .then(credit::DeliverAlias)
    .then(credit::ConsumeSubgroup)
    .expect(credit::state.subgroupConsumed)
}
