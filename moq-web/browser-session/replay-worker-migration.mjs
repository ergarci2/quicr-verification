import assert from 'node:assert/strict';
import { resolve } from 'node:path';
import { pathToFileURL } from 'node:url';

const [root, ...args] = process.argv.slice(2);
if (!root || args.some((arg) => arg !== '--expect-retention') || args.length > 1) {
  throw new Error('Usage: node replay-worker-migration.mjs MOQ_WEB_CHECKOUT [--expect-retention]');
}
const expectedAfterMigration = args.length ? 2 : 1;
const {
  Draft18MessageCodec,
  Draft18StreamCodec,
  MessageTypeDraft18,
  SessionErrorCodeDraft18,
  StreamResetErrorCodeDraft18,
} =
  await import(pathToFileURL(resolve(root, 'packages/core/dist/index.js')));
const { MOQTSession } =
  await import(pathToFileURL(resolve(root, 'packages/session/dist/session.js')));

const alias = 7n;
const originalUri = 'https://127.0.0.1:8443/moq';
const replacementUri = 'https://127.0.0.1:8444/moq';
const connectedUris = [];
const requestIds = [];
const abortCodes = [];
const disconnects = [];
const delivered = [];
let streamId = 0;

const worker = {
  onmessage: null,
  onerror: null,
  postMessage(message) {
    switch (message.type) {
      case 'connect':
        assert.equal(message.config.draft, 'draft-18');
        connectedUris.push(message.config.url);
        respond({ type: 'connected' });
        break;
      case 'send-control':
        respond({
          type: 'setup-message',
          data: Draft18MessageCodec.encodeSetupStream({ type: MessageTypeDraft18.CLIENT_SETUP }),
        });
        break;
      case 'create-bidi-stream':
        respond({ type: 'bidi-stream-created', id: message.id, streamId: ++streamId });
        break;
      case 'write-stream': {
        const [request] = Draft18MessageCodec.decode(message.data);
        assert.equal(request.type, MessageTypeDraft18.SUBSCRIBE);
        requestIds.push(request.requestId);
        respond({
          type: 'bidi-stream-data',
          streamId: message.streamId,
          data: Draft18MessageCodec.encode({
            type: MessageTypeDraft18.SUBSCRIBE_OK,
            requestId: request.requestId,
            trackAlias: alias,
          }),
        });
        break;
      }
      case 'abort-stream':
        abortCodes.push(message.code);
        break;
      case 'disconnect':
        disconnects.push(message);
        break;
      default:
        throw new Error(`Unexpected worker command ${message.type}`);
    }
  },
};

function receive(data) {
  worker.onmessage({ data });
}

function respond(data) {
  queueMicrotask(() => receive(data));
}

function sendDatagram(marker) {
  receive({
    type: 'datagram',
    data: Draft18StreamCodec.encodeObjectDatagram({
      trackAlias: alias,
      groupId: 3n,
      objectId: BigInt(marker),
      publisherPriority: 128,
      payload: Uint8Array.of(marker),
    }),
  });
}

const session = new MOQTSession({ worker, url: originalUri, draft: 'draft-18' });
const subscribe = () => session.subscribe(['test'], 'track', undefined, (bytes) => delivered.push(bytes[0]));

try {
  await session.connect(originalUri);
  await session.setup();
  sendDatagram(1);
  assert.deepEqual(delivered, []);

  const original = await subscribe();
  sendDatagram(2);
  assert.deepEqual(delivered, [2]);

  await session.unsubscribe(original);
  sendDatagram(3);
  assert.deepEqual(delivered, [2]);
  assert.deepEqual(abortCodes, [StreamResetErrorCodeDraft18.CANCELLED]);

  receive({
    type: 'setup-message',
    data: Draft18MessageCodec.encode({
      type: MessageTypeDraft18.GOAWAY,
      newSessionUri: replacementUri,
      timeout: 0n,
      requestId: 2n,
    }),
  });
  assert.equal(session.pendingMigrationUri, replacementUri);
  await session.migrate();
  assert.deepEqual(connectedUris, [originalUri, replacementUri]);
  sendDatagram(4);
  assert.deepEqual(delivered, [2]);

  await subscribe();
  assert.deepEqual(requestIds, [0n, 0n]);
  sendDatagram(5);
  const actual = delivered.filter((marker) => marker === 5).length;
  assert.equal(actual, expectedAfterMigration, `Callbacks from one new worker Datagram event: ${actual}`);
  await new Promise(setImmediate);
  const violation = disconnects.find((message) => message.code === SessionErrorCodeDraft18.PROTOCOL_VIOLATION);
  if (expectedAfterMigration === 2) {
    assert.match(violation?.reason ?? '', /Message type 4 is not allowed on request 0/);
  } else {
    assert.equal(violation, undefined);
  }
  console.log(`Worker replay passed: one new worker Datagram event triggered ${actual} callback(s) after migration.`);
  console.log(`A single SUBSCRIBE_OK worker event triggered a protocol violation: ${Boolean(violation)}.`);
} finally {
  await session.close();
}
