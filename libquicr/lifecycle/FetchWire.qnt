module FetchWire {
  type FetchKind = Standalone | RelativeJoining | AbsoluteJoining | Unknown
  type Phase = Idle | Waiting | Accepted | Cancelled | Finished | SessionClosed
  type Fault = Correct | LocalCancelOnly | UnknownAsRequestError | LeaveDataOpen

  const FaultMode: Fault

  var state: {
    phase: Phase,
    kind: FetchKind,
    dataOpen: bool,
    requestStop: bool,
    dataWasOpen: bool,
    requestReset: bool,
    dataReset: bool,
    protocolViolation: bool,
  }

  action init = state' = {
    phase: Idle,
    kind: Standalone,
    dataOpen: false,
    requestStop: false,
    dataWasOpen: false,
    requestReset: false,
    dataReset: false,
    protocolViolation: false,
  }

  action ReceiveRequest(kind) = all {
    state.phase == Idle,
    state' = {
      ...state,
      kind: kind,
      phase: if (kind != Unknown) Waiting else if (FaultMode == UnknownAsRequestError) Finished else SessionClosed,
      protocolViolation: kind == Unknown and FaultMode != UnknownAsRequestError,
    },
  }

  action OpenData = all {
    state.phase.in(Set(Waiting, Accepted)),
    not(state.dataWasOpen),
    state' = { ...state, dataOpen: true, dataWasOpen: true },
  }

  action SendOk = all {
    state.phase == Waiting,
    state' = { ...state, phase: Accepted },
  }

  action Cancel = all {
    state.phase.in(Set(Waiting, Accepted)),
    state' = { ...state, phase: Cancelled, requestStop: FaultMode != LocalCancelOnly },
  }

  // The data-stream STOP_SENDING is optional. Request-stream STOP_SENDING
  // alone must make the publisher reset both streams if the data stream exists.
  action ReceiveRequestStop = all {
    state.phase == Cancelled and state.requestStop,
    state' = {
      ...state,
      phase: Finished,
      requestReset: true,
      dataReset: state.dataOpen and FaultMode != LeaveDataOpen,
      dataOpen: state.dataOpen and FaultMode == LeaveDataOpen,
    },
  }

  action step = any {
    {
      nondet kind = Set(Standalone, RelativeJoining, AbsoluteJoining, Unknown).oneOf()
      ReceiveRequest(kind)
    },
    OpenData,
    SendOk,
    Cancel,
    ReceiveRequestStop,
  }

  val UnknownFetchTypeCloses = state.kind == Unknown implies state.phase == SessionClosed and state.protocolViolation

  val CancelSendsRequestStop = state.phase == Cancelled implies state.requestStop

  val StopResetsFetchStreams = state.phase == Finished and state.requestStop implies and {
    state.requestReset,
    not(state.dataWasOpen) or (state.dataReset and not(state.dataOpen)),
  }
}
