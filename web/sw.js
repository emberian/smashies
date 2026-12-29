// SPDX-License-Identifier: AGPL-3.0-only
const prefix='smashies-static-'+self.registration.scope+'-';
const revision='splf-wallet1';
const cacheName=prefix+revision;
const files=['index.html','styles.css','mark.svg','pig.svg','constants.js','app.js','bytes.js','devnet-wallet.js',
  'vault.js','markets.js','private-sync.js','studio.js','solana-tx.js','smashies-prover.js','spliff-worker.js','spliff-lane.js','spliff-field.js',
  'turbo.js','turbo-module.js','webgpu.js','spliff-cone.js','spliff-wire.js','README.md'];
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
