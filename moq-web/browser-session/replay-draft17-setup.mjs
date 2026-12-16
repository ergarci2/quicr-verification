import assert from 'node:assert/strict';
import { resolve } from 'node:path';
import { pathToFileURL } from 'node:url';

const [root] = process.argv.slice(2);
if (!root) {
  throw new Error('Usage: node replay-draft17-setup.mjs MOQ_WEB_CHECKOUT');
}

const { alpnProtocolFor } =
  await import(pathToFileURL(resolve(root, 'packages/core/dist/index.js')));
const { MOQTSession } =
  await import(pathToFileURL(resolve(root, 'packages/session/dist/session.js')));

const url = 'https://127.0.0.1:8443/moq';
const draft = 'draft-17';
let controlWrites = 0;
const worker = {
  onmessage: null,
  onerror: null,
  postMessage(message) {
    if (message.type === 'connect') {
      assert.equal(message.config.draft, draft);
      queueMicrotask(() => this.onmessage({ data: { type: 'connected' } }));
    } else if (message.type === 'send-control') {
      controlWrites += 1;
      throw new Error('Unexpected control bytes');
    }
  },
};

assert.equal(alpnProtocolFor(draft), 'moqt-17');
const session = new MOQTSession({ worker, url, draft });
await session.connect(url);
await assert.rejects(() => session.setup(), {
  name: 'Draft18CodecError',
  message: 'Unknown message type: 32',
});
assert.equal(controlWrites, 0);
console.log('Draft 17 selector reproduced the legacy SETUP encoder error before a control write.');
