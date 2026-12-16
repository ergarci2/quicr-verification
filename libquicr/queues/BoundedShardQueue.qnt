module BoundedShardQueue {
  import Lists as lists from "../../common/Lists"

  type WorkKind = StreamMark | DatagramMark | RunnerClose

  const QueueCapacity: int
  const Kind: WorkKind

  pure val Assumptions = QueueCapacity > 0 and Kind.in(Set(StreamMark, DatagramMark, RunnerClose))
  assume ValidAssumptions = Assumptions

  pure val Items = Set(1, 2)

  var processed: Set[int]
  var wakePending: bool
  var pendingCount: int -> int
  var queue: List[int]
  var requested: Set[int]

  var postDropAppend: Set[int]

  val stateVars = (queue, requested, processed, wakePending, pendingCount, postDropAppend)

  action init = all {
    queue' = [],
    requested' = Set(),
    processed' = Set(),
    wakePending' = false,
    pendingCount' = Items.mapBy(id => 0),
    postDropAppend' = Set()
  }

  val QueueIds = lists::elements(queue)

  // First enqueue to a stream/datagram queue or a one-shot close request.
  // Off-thread callers ask SafeQueue to append the corresponding mark/closure.
  // Push discards the oldest item at the limit and still appends the new one.
  action EnqueueFirst(id) = all {
    id.in(Items.exclude(requested)),
    {
      val room = queue.length() < QueueCapacity
      val afterDrop = (if (room) queue else queue.tail())
      queue' = afterDrop.append(id)
    },
    requested' = requested.union(Set(id)),
    wakePending' = (wakePending or queue == []),
    pendingCount' = (if (Kind == RunnerClose) pendingCount else pendingCount.set(id, 1)),
    processed' = processed,
    postDropAppend' = postDropAppend
  }

  // EnqueueStream/EnqueueDatagram checks whether its TX queue was empty.
  // With an earlier object still queued, it adds data without a new mark.
  action AppendMore(id) = all {
    Kind.in(Set(StreamMark, DatagramMark)),
    id.in(requested.exclude(processed)),
    pendingCount.get(id) == 1,
    pendingCount' = pendingCount.set(id, 2),
    postDropAppend' = (if (id.in(QueueIds)) postDropAppend else postDropAppend.union(Set(id))),
    queue' = queue,
    requested' = requested,
    processed' = processed,
    wakePending' = wakePending
  }

  // The network-thread loop drains marks or queued picoquic functions.
  // Processing a mark calls MarkStreamActive/MarkDgramReady; processing a
  // runner closure invokes its stream-close operation.
  action ProcessHead = all {
    queue != [],
    wakePending,
    processed' = processed.union(Set(queue.head())),
    queue' = queue.tail(),
    wakePending' = queue.tail() != [],
    requested' = requested,
    pendingCount' = pendingCount,
    postDropAppend' = postDropAppend
  }

  action step = any {
    {
      nondet id = Items.oneOf()
      any {
        EnqueueFirst(id),
        AppendMore(id)
      }
    },
    ProcessHead
  }

  temporal FairSpecFairness = ProcessHead.weakFair(stateVars)

  val TypeOK = and {
    queue.indices().forall(i => queue[i].in(Items)),
    requested.subseteq(Items),
    processed.subseteq(Items),
    wakePending.in(Bool),
    and {
      pendingCount.keys() == Items,
      Items.forall(i => pendingCount.get(i).in(0.to(2)))
    },
    postDropAppend.subseteq(Items)
  }

  val QueueCapacityRespected = queue.length() <= QueueCapacity

  val NoDuplicateQueue = QueueIds.size() == queue.length()

  val QueueHasWake = queue != [] implies wakePending

  val NoSpuriousProcessing = processed.subseteq(requested)

  // Work accepted by the API must remain queued or reach the corresponding
  // picoquic call. Neither Enqueue nor Push installs a retry after eviction.
  val ReachableWork = processed.union(QueueIds)

  val WorkReachable = requested.subseteq(ReachableWork)

  val SecondEnqueueRecoverable = Items.filter(id => pendingCount.get(id) == 2).subseteq(ReachableWork)

  val PostDropAppendRecovered = postDropAppend.subseteq(ReachableWork)

  temporal EventuallyProcessed = Items.forall(id => always(id.in(requested) implies eventually(id.in(processed))))
}
