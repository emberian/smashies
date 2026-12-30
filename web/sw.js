// SPDX-License-Identifier: AGPL-3.0-only
const prefix='smashies-static-'+self.registration.scope+'-';
const revision='splf-action-specs';
const cacheName=prefix+revision;
const files=['index.html','styles.css','mark.svg','pig.svg','src/constants.js','src/action-specs.js','ui/app.js','src/bytes.js','ui/devnet-wallet.js','ui/vault.js','src/markets.js','src/private-sync.js','src/base58.js','src/tee-verify.js','src/tee-cert.js','src/tee-nitro.js','ui/studio.js','src/solana-tx.js','src/smashies-prover.js','src/spliff-worker.js','src/spliff-task.js','src/spliff-field.js','wasm/turbo.js','wasm/turbo-module.js','src/webgpu.js','src/spliff-cone.js','src/spliff-wire.js','README.md'];
const urls=files.map(f=>new URL(f,self.registration.scope).href);
self.addEventListener('install',e=>e.waitUntil(caches.open(cacheName).then(c=>c.addAll(urls))));
self.addEventListener('activate',e=>e.waitUntil((async()=>{
  for (const name of await caches.keys()) if (name.startsWith(prefix)&&name!==cacheName) await caches.delete(name);
  await self.clients.claim();
})()));
self.addEventListener('fetch',e=>{
  if(e.request.method!=='GET') return;
  const u=new URL(e.request.url);u.hash='';u.search='';
  const clean=u.href===self.registration.scope?urls[0]:u.href;
  if (urls.includes(clean)) e.respondWith(caches.open(cacheName).then(async c=>(await c.match(clean))||fetch(e.request)));
});
