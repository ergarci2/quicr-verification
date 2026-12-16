module ConnectionAliasMigration {
  type MigrationPhase = OnOldConnection | Migrated | Registered | ReceivedOldHeader | Done
  type Route = NoHandler | MigratedHandler | SecondHandler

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

  pure val Aliases = Set(OldAlias, NewAlias)

  pure val Keys = Set([OldConnection, OldAlias], [NewConnection, OldAlias], [NewConnection, NewAlias])

  var lastRecipient: Route
  var globalOwner: int -> Route
  var scopedOwner: List[int] -> Route
  var phase: MigrationPhase
  var lastOrigin: Route

  var lateReceived: bool
  var currentReceived: bool

  val stateVars = (phase, scopedOwner, globalOwner, lastOrigin, lastRecipient, lateReceived, currentReceived)

  action init = all {
    phase' = OnOldConnection,
    scopedOwner' = Keys.mapBy(k => (if (k == [OldConnection, OldAlias]) MigratedHandler else NoHandler)),
    globalOwner' = Aliases.mapBy(a => (if (a == OldAlias) MigratedHandler else NoHandler)),
    lastOrigin' = NoHandler,
    lastRecipient' = NoHandler,
    lateReceived' = false,
    currentReceived' = false
  }

  // CompleteMigration removes the old connection/alias entry and registers
  // the new connection/alias entry for the same subscriber.
  action Migrate = all {
    phase == OnOldConnection,
    phase' = Migrated,
    scopedOwner' = scopedOwner.set([OldConnection, OldAlias], NoHandler).set([NewConnection, NewAlias], MigratedHandler),
    globalOwner' = globalOwner.set(OldAlias, NoHandler).set(NewAlias, MigratedHandler),
    lastOrigin' = lastOrigin,
    lastRecipient' = lastRecipient,
    lateReceived' = lateReceived,
    currentReceived' = currentReceived
  }

  // A separate subscriber may use the numeric old alias on the new connection.
  action RegisterSecond = all {
    phase == Migrated,
    phase' = Registered,
    scopedOwner' = scopedOwner.set([NewConnection, OldAlias], SecondHandler),
    globalOwner' = globalOwner.set(OldAlias, SecondHandler),
    lastOrigin' = lastOrigin,
    lastRecipient' = lastRecipient,
    lateReceived' = lateReceived,
    currentReceived' = currentReceived
  }

  action ReceiveLateOld = all {
    phase == Registered,
    phase' = ReceivedOldHeader,
    lastOrigin' = MigratedHandler,
    lastRecipient' = (if (ConnectionScoped)
      scopedOwner.get([OldConnection, OldAlias])
    else
      globalOwner.get(OldAlias)),
    lateReceived' = true,
    scopedOwner' = scopedOwner,
    globalOwner' = globalOwner,
    currentReceived' = currentReceived
  }

  action ReceiveCurrent = all {
    phase == ReceivedOldHeader,
    phase' = Done,
    lastOrigin' = MigratedHandler,
    lastRecipient' = (if (ConnectionScoped)
      scopedOwner.get([NewConnection, NewAlias])
    else
      globalOwner.get(NewAlias)),
    currentReceived' = true,
    scopedOwner' = scopedOwner,
    globalOwner' = globalOwner,
    lateReceived' = lateReceived
  }

  action step = any {
    Migrate,
    RegisterSecond,
    ReceiveLateOld,
    ReceiveCurrent
  }

  temporal SpecFairness = and {
    Migrate.weakFair(stateVars),
    RegisterSecond.weakFair(stateVars),
    ReceiveLateOld.weakFair(stateVars),
    ReceiveCurrent.weakFair(stateVars)
  }

  val TypeOK = and {
    scopedOwner.keys() == Keys,
    globalOwner.keys() == Aliases,
    lastOrigin != SecondHandler,
    lateReceived.in(Bool),
    currentReceived.in(Bool)
  }

  val NoCrossTrackDelivery = lastOrigin == MigratedHandler implies lastRecipient != SecondHandler

  val OldAliasDropped = lateReceived and not(currentReceived) implies lastRecipient == NoHandler

  val CurrentAliasRoutes = currentReceived implies lastRecipient == MigratedHandler

  temporal EventuallyDone = eventually(phase == Done)
}
