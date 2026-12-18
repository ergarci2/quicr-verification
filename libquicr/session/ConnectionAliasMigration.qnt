module ConnectionAliasMigration {
  type MigrationPhase = OnOldConnection | Migrated | Registered | ReceivedOldHeader | Done
  type Route = NoHandler | MigratedHandler | SecondHandler
  type AliasKey = Global (int) | Scoped ((int, int))

  // One subscriber migrates from connection 1 to connection 2. A second
  // subscriber then uses the old numeric alias on connection 2. Late data
  // from connection 1 must not be routed to that second subscriber.
  const ConnectionScoped: bool

  pure val Assumptions = ConnectionScoped.in(Bool)
  assume ValidAssumptions = Assumptions

  pure val OldConnection = 1
  pure val NewConnection = 2
  pure val OldAlias = 11
  pure val NewAlias = 12

  pure def Key(connection: int, alias: int): AliasKey =
    if (ConnectionScoped) Scoped((connection, alias)) else Global(alias)

  pure val Keys = Set(Key(OldConnection, OldAlias), Key(NewConnection, OldAlias), Key(NewConnection, NewAlias))

  var state: {
    lastRecipient: Route,
    owners: AliasKey -> Route,
    phase: MigrationPhase,
  }

  action init = state' = {
    phase: OnOldConnection,
    owners: Keys.mapBy(key => if (key == Key(OldConnection, OldAlias)) MigratedHandler else NoHandler),
    lastRecipient: NoHandler,
  }

  // CompleteMigration removes the old connection/alias entry and registers
  // the new connection/alias entry for the same subscriber.
  action Migrate = all {
    state.phase == OnOldConnection,
    state' = {
      ...state,
      phase: Migrated,
      owners: state.owners
      .set(Key(OldConnection, OldAlias), NoHandler)
      .set(Key(NewConnection, NewAlias), MigratedHandler),
    },
  }

  // A separate subscriber may use the numeric old alias on the new connection.
  action RegisterSecond = all {
    state.phase == Migrated,
    state' = {
      ...state,
      phase: Registered,
      owners: state.owners.set(Key(NewConnection, OldAlias), SecondHandler),
    },
  }

  def Lookup(connection: int, alias: int): Route = state.owners.get(Key(connection, alias))

  action ReceiveLateOld = all {
    state.phase == Registered,
    state' = {
      ...state,
      phase: ReceivedOldHeader,
      lastRecipient: Lookup(OldConnection, OldAlias),
    },
  }

  action ReceiveCurrent = all {
    state.phase == ReceivedOldHeader,
    state' = {
      ...state,
      phase: Done,
      lastRecipient: Lookup(NewConnection, NewAlias),
    },
  }

  action step = any {
    Migrate,
    RegisterSecond,
    ReceiveLateOld,
    ReceiveCurrent
  }

  temporal SpecFairness = and {
    Migrate.weakFair(state),
    RegisterSecond.weakFair(state),
    ReceiveLateOld.weakFair(state),
    ReceiveCurrent.weakFair(state)
  }

  val TypeOK = state.owners.keys() == Keys

  val ReceivedHeader = state.phase == ReceivedOldHeader or state.phase == Done

  val NoCrossTrackDelivery = ReceivedHeader implies state.lastRecipient != SecondHandler

  val OldAliasDropped = state.phase == ReceivedOldHeader implies state.lastRecipient == NoHandler

  val CurrentAliasRoutes = state.phase == Done implies state.lastRecipient == MigratedHandler

  temporal EventuallyDone = eventually(state.phase == Done)
}
