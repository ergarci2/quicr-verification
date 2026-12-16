module WebTransportShutdownTest {
  import WebTransportShutdown(
    RetainReceiveHandle = true,
    GuardRepeatedClose = true,
    ForwardConnectFin = true,
    DeregisterOnConnectReset = true
  ) as wt from "./WebTransportShutdown"

  action DrainPendingReceive(reason) = wt::init
    .then(wt::ReceiveConnectTermination(reason))
    .expect(and {
      wt::SessionRetiredWithCloseNotice,
      wt::state.receivePending,
      wt::ReceiveTargetAlive
    })
    .then(wt::Close("local"))
    .then(wt::DeliverReceive)
    .then(wt::DeliverClose)
    .expect(not(wt::state.receivePending) and wt::state.closeDelivered == 1 and wt::SingleCloseNotification)

  run connectFinDrainsPendingReceiveTest = DrainPendingReceive("fin")
  run connectResetDrainsPendingReceiveTest = DrainPendingReceive("reset")
}
