module StreamSendTest {
  import StreamSend(MaxCapacity = 2, ObjectBytes = 2, UseNonemptyRetireGuard = true) as send from "./StreamSend"

  action SendOnlyObject(fin) = send::init
    .then(send::Enqueue(1, fin))
    .then(send::ProcessMark)
    .then(send::Prepare(2))
    .expect(send::state.copied.get(1) == 2 and 1.in(send::state.retired) and not(send::state.active))

  run singleWriteRetiresObjectTest = SendOnlyObject(false)
    .expect(not(send::state.closed))

  run singleWriteFinClosesStreamTest = SendOnlyObject(true)
    .expect(send::state.closed)
    .then(send::Enqueue(2, false).fail())
}
