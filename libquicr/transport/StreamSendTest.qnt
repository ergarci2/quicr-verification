module StreamSendTest {
  import StreamSend(MaxCapacity = 2, ObjectBytes = 2, UseNonemptyRetireGuard = true) as send from "./StreamSend"

  run singleWriteRetiresObjectTest = send::init
    .then(send::Enqueue(1, false))
    .then(send::ProcessMark)
    .then(send::Prepare(2))
    .expect(send::copied.get(1) == 2 and 1.in(send::retired) and not(send::active) and not(send::closed))

  run singleWriteFinClosesStreamTest = send::init
    .then(send::Enqueue(1, true))
    .then(send::ProcessMark)
    .then(send::Prepare(2))
    .expect(send::copied.get(1) == 2 and 1.in(send::retired) and not(send::active) and send::closed)
    .then(send::Enqueue(2, false).fail())
}
