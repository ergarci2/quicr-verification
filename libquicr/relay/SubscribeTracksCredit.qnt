module SubscribeTracksCredit {
  type Response = RequestOk | PublishBlocked

  const ReportBlocked: bool
  const AllowLatePublish: bool

  var state: {
    response: List[Response], credit: bool, attempted: bool,
    automaticPublish: bool, explicitSubscribe: bool, directReply: bool
  }

  action init = state' = {
    response: [], credit: false, attempted: false,
    automaticPublish: false, explicitSubscribe: false, directReply: false
  }

  action Accept = all {
    state.response == [],
    state' = { ...state, response: [RequestOk] }
  }

  // One matching track loses the stream-credit race. PUBLISH_BLOCKED belongs
  // to the original request's response stream and is final for that track.
  action TryPublish = all {
    state.response == [RequestOk], not(state.attempted),
    state' = { ...state, attempted: true,
      response: if (ReportBlocked) state.response.append(PublishBlocked) else state.response }
  }

  action GrantCredit = all {
    state.attempted, not(state.credit),
    state' = { ...state, credit: true }
  }

  action ResumeFanout = all {
    AllowLatePublish, state.response == [RequestOk, PublishBlocked], state.credit, not(state.automaticPublish),
    state' = { ...state, automaticPublish: true }
  }

  action SubscribeDirect = all {
    state.response == [RequestOk, PublishBlocked], state.credit, not(state.explicitSubscribe),
    state' = { ...state, explicitSubscribe: true }
  }

  action ReplyDirect = all {
    state.explicitSubscribe, not(state.directReply),
    state' = { ...state, directReply: true }
  }

  action step = any { Accept, TryPublish, GrantCredit, ResumeFanout, SubscribeDirect, ReplyDirect }

  val ExhaustedCreditReportsBlocked = state.attempted implies state.response == [RequestOk, PublishBlocked]
  val NoAutomaticPublishAfterBlocked = state.response == [RequestOk, PublishBlocked] implies not(state.automaticPublish)
  val DirectSubscribeOwnsReply = state.directReply implies state.explicitSubscribe
  temporal FairSpecFairness = and {
    Accept.weakFair(state), TryPublish.weakFair(state), GrantCredit.weakFair(state),
    SubscribeDirect.weakFair(state), ReplyDirect.weakFair(state)
  }
  temporal FallbackCompletes = eventually(state.directReply)
}
