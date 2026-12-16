import { createServer } from 'node:http';
import { readFile } from 'node:fs/promises';
import { createHash, X509Certificate } from 'node:crypto';
import { spawn } from 'node:child_process';
import { once } from 'node:events';
import { mkdirSync } from 'node:fs';
import { dirname, join } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [moqSource, playwrightRoot, chromePath] = process.argv.slice(2);
if (!moqSource || !playwrightRoot || !chromePath) {
  throw new Error('Usage: node wire.mjs MOQ_WEB_SOURCE PLAYWRIGHT_INSTALL CHROME_BINARY');
}

const here = dirname(fileURLToPath(import.meta.url));
const { chromium } = await import(pathToFileURL(join(playwrightRoot, 'index.mjs')));
const certificate = new X509Certificate(await readFile(join(here, 'server-cert.pem')));
const hash = [...createHash('sha256').update(certificate.raw).digest()];
const webTransportPort = Number(process.env.WT_PORT ?? 45678);
const importMap = {
  imports: Object.fromEntries(['core', 'cat', 'session'].map(
    (pkg) => ['@moq-web/' + pkg, '/' + pkg + '/index.js'],
  )),
};
const earlyPublish = process.env.PUBLISH_EARLY === '1';
const server = createServer(async (request, response) => {
  const path = request.url;
  if (path === '/') {
    response.writeHead(200, { 'content-type': 'text/html' });
    response.end('<!doctype html><meta charset=utf-8><link rel=icon href=data:,>'
      + '<script type=importmap>' + JSON.stringify(importMap) + '</script>');
    return;
  }
  if (path === '/publish' && request.method === 'POST' && !earlyPublish) {
    native.stdin.write('\n');
    response.writeHead(204).end();
    return;
  }
  const match = path.match(/^\/(core|session|cat)\/([\w/-]+\.js)$/);
  if (!match) {
    response.writeHead(404).end();
    return;
  }
  try {
    const js = await readFile(join(moqSource, 'packages', match[1], 'dist', match[2]));
    response.writeHead(200, { 'content-type': 'text/javascript' });
    response.end(js);
  } catch {
    response.writeHead(404).end();
  }
});
server.listen(0, '127.0.0.1');
await once(server, 'listening');
mkdirSync(join(here, 'qlog'), { recursive: true });
const nativeArgs = [String(webTransportPort)];
if (earlyPublish) {
  nativeArgs.push('early');
}
const native = spawn(join(here, 'server'), nativeArgs, { cwd: here, stdio: ['pipe', 'pipe', 'inherit'] });
native.stdout.pipe(process.stdout, { end: false });
const nativeExit = once(native, 'exit');
let browser;

try {
  await Promise.race([
    new Promise((resolve) => {
      function seeReady(output) {
        if (output.toString().includes('LISTENING')) {
          native.stdout.off('data', seeReady);
          resolve();
        }
      }
      native.stdout.on('data', seeReady);
    }),
    nativeExit.then(([code]) => { throw new Error('Native listener exited ' + code); }),
  ]);
  browser = await chromium.launch({
    executablePath: chromePath,
    headless: true,
    args: ['--disable-background-networking', '--log-net-log=' + join(here, 'net-log.json')],
  });
  const page = await browser.newPage();
  page.on('console', (message) => console.log('CHROME', message.type(), message.text()));
  page.on('pageerror', (error) => console.error('PAGE', error));
  await page.goto('http://127.0.0.1:' + server.address().port + '/');
  const verdict = await page.evaluate(async ({ hash, url, delayReads, earlyPublish }) => {
    function deadline(promise, stage) {
      let timer;
      return Promise.race([
        promise,
        new Promise((_, reject) => {
          timer = setTimeout(() => reject(new Error(stage + ' timed out')), 7500);
        }),
      ]).finally(() => clearTimeout(timer));
    }
    const { MOQTransport, Logger, LogLevel } = await import('/core/index.js');
    Logger.setLevel(LogLevel.DEBUG);
    const { MOQTSession } = await import('/session/index.js');
    const transport = new MOQTransport({
      draft: 'draft-18',
      connectionTimeout: 6500,
      serverCertificateHashes: [Uint8Array.from(hash).buffer],
    });
    transport.on('setup-message', (bytes) => console.log('TRANSPORT SETUP event bytes', bytes.length));
    const startStreamListener = transport.startStreamListener.bind(transport);
    if (delayReads) {
      transport.startStreamListener = () => {};
    }
    await deadline(transport.connect(url), 'WebTransport');
    console.log('BROWSER WEBTRANSPORT ready');
    const session = new MOQTSession(transport);
    const setup = session.setup();
    if (delayReads) {
      void startStreamListener();
    }
    await deadline(setup, 'Draft 18 SETUP');
    console.log('BROWSER SETUP complete');
    const received = Promise.withResolvers();
    const accepted = Promise.withResolvers();
    session.on('subscribe-ok', accepted.resolve);
    const subscriptionId = await deadline(session.subscribe(['loopback'], 'probe', {}, (data, groupId, objectId) => {
      received.resolve({ bytes: [...data], groupId: Number(groupId), objectId: Number(objectId) });
    }), 'SUBSCRIBE send');
    await deadline(accepted.promise, 'SUBSCRIBE_OK');
    console.log('BROWSER SUBSCRIBE_OK received');
    if (!earlyPublish) {
      const response = await fetch('/publish', { method: 'POST' });
      if (!response.ok) {
        throw new Error('Native publish signal returned ' + response.status);
      }
    }
    const object = await deadline(received.promise, 'OBJECT receive');
    if (object.groupId !== 1 || object.objectId !== 0 || object.bytes.join(',') !== '81,85,73,67,82') {
      throw new Error('Unexpected object ' + JSON.stringify(object));
    }
    await session.close();
    return { subscriptionId, ...object };
  }, { hash, url: 'https://127.0.0.1:' + webTransportPort + '/relay', delayReads: process.env.DELAY_READS === '1', earlyPublish });
  console.log('BROWSER OBJECT VERIFIED', JSON.stringify(verdict));
  const [code] = await nativeExit;
  if (code !== 0) {
    throw new Error('Native fixture exited ' + code);
  }
} finally {
  await browser?.close();
  native.kill();
  server.close();
}
