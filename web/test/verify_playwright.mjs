// SPDX-License-Identifier: AGPL-3.0-only
// Real page, module workers, WebCrypto, browser downloads and offline reload.
import {createServer} from 'node:http';
import {createRequire} from 'node:module';
import {readFile,mkdir} from 'node:fs/promises';
import {join} from 'node:path';
import {execFileSync} from 'node:child_process';
import {fileURLToPath} from 'node:url';
import {once} from 'node:events';
import assert from 'node:assert/strict';
import {verifyRelay} from '../src/smashies-prover.js';
import {STAGE1_ROWS,STAGE2_PARTS,SPLIFF_M,WIRE_SIZE,SCRATCH_LEN,FEED,PYTH_DISC,PYTH_LEN,PRICE,CONF,EXP,PUBLISHED,CLOCK_TIME} from '../src/constants.js';

const require=createRequire(import.meta.url);
const {chromium}=require(process.env.PLAYWRIGHT_PATH || 'playwright');
const dir=fileURLToPath(new URL('..',import.meta.url));
const screenshots=process.env.SCREENSHOT_DIR || join(dir,'../target/web_screenshots');
await mkdir(screenshots,{recursive:true});
const elf=await readFile(join(dir,'../target/deploy/smashies.so'));
const account=(owner,bytes)=>({owner,executable:false,data:[bytes.toString('base64'),'base64']});
function dump(edited=false) {
  const pd=Buffer.concat([Buffer.alloc(45),elf,Buffer.alloc(20)]);
  pd[0]=3;
  if (edited) pd[50]^=1;
  return {result:{value:account('BPFLoaderUpgradeab1e11111111111111111111111',pd)}};
}
function observation() {
  const clock=Buffer.alloc(40),feed=Buffer.alloc(PYTH_LEN),time=BigInt(Math.floor(Date.now()/1000));
  clock.writeBigUInt64LE(410000000n);
  clock.writeBigInt64LE(time,CLOCK_TIME);
  feed.writeBigUInt64LE(PYTH_DISC);
  feed[FEED-1]=1;
  Buffer.from('ef0d8b6fda2ceba41da15d4095d1da392a0d2f8ed0c6c7bc0f4cfac8c280b56d','hex').copy(feed,FEED);
  feed.writeBigInt64LE(164200000n,PRICE);feed.writeBigUInt64LE(110000n,CONF);
  feed.writeInt32LE(-6,EXP);feed.writeBigInt64LE(time,PUBLISHED);
  return {result:{value:[account('Sysvar1111111111111111111111111111111111111',clock),
    account('rec5EKMGg6MxZYaMdyBfgwp4d5rB9T1VQH5pJv5LtFJ',feed)]}};
}
const types={html:'text/html',js:'text/javascript',mjs:'text/javascript',css:'text/css',svg:'image/svg+xml',md:'text/plain'};
const errors=[];
const server=createServer(async(req,res)=>{
  try {
    if (req.method==='POST' && req.url==='/rpc') {
      let payload='';
      for await (const chunk of req) payload+=chunk;
      const {method}=JSON.parse(payload);
      assert(['getMultipleAccounts','getAccountInfo'].includes(method));
      res.writeHead(200,{'Content-Type':'application/json'});
      return res.end(JSON.stringify(method==='getAccountInfo'?dump():observation()));
    }
    const path=req.url.split('?')[0];
    const name=path==='/smashies/'?'index.html':path.split('/smashies/')[1];
    const mime=types[name?.split('.').at(-1)];
    if (!mime||!/^(?:(?:src|ui|wasm|test)\/)?[-\w]+\.\w+$/.test(name)) {res.writeHead(404);return res.end();}
    const data=await readFile(join(dir,name));
    res.writeHead(200,{'Content-Type':mime+'; charset=utf-8','Cache-Control':'no-cache'});
    res.end(data);
  } catch(e) {errors.push(e.message);res.writeHead(500);res.end();}
});
let browser;
try {
  server.listen(0,'127.0.0.1');
  await once(server,'listening');
  const origin='http://127.0.0.1:'+server.address().port;
  browser=await chromium.launch({headless:true,
    args:['--enable-unsafe-webgpu','--use-angle=metal','--enable-features=Vulkan,WebGPU']});
  const context=await browser.newContext({acceptDownloads:true,viewport:{width:1440,height:960}});
  const page=await context.newPage();
  page.setDefaultTimeout(15000);
  const workers=[];
  page.on('worker',worker=>workers.push(worker.url()));
  page.on('console',msg=>{if (msg.type()==='error') {errors.push(msg.text());console.error(msg.text());}});
  page.on('pageerror',e=>errors.push(e.message));
  context.on('request',req=>{
    if (/^https?:/.test(req.url()) && new URL(req.url()).origin!==origin) errors.push('External request '+req.url());
  });
  const el=id=>page.locator('#'+id);
  const click=id=>el(id).click();
  const tab=name=>page.locator('nav a[href="#'+name+'"]').click();
  const see=(id,s,timeout=15000)=>el(id).filter({hasText:s}).waitFor({state:'visible',timeout});
  const shot=async name=>{
    await page.screenshot({path:join(screenshots,name+'.png'),fullPage:true,animations:'disabled'});
    assert(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth),'Horizontal overflow on '+name);
  };
  const download=async id=>{
    const [item]=await Promise.all([page.waitForEvent('download'),click(id)]);
    assert.equal(await item.failure(),null);
    return {name:item.suggestedFilename(),path:await item.path(),buffer:await readFile(await item.path()),mimeType:'application/json'};
  };
  const prove=async kind=>{
    await page.locator('[data-kind="'+kind+'"]').click();
    await click('prove');
    await see('proofState','SPLF transcript verified',60000);
    console.log(kind,await el('time').textContent(),await el('stats').textContent());
    await click('tamper');await see('verdict','Edited proof rejected');
    await click('verify');await see('verdict','Original proof accepted');
  };
  const input=({name,buffer,mimeType})=>({name,buffer,mimeType});
  const cli=join(dir,'../lean/.lake/build/bin/smashies-cli');
  await page.goto(origin+'/smashies/');
  await see('count','5');
  assert(await page.evaluate(()=>window.isSecureContext && !!crypto.subtle && typeof Worker==='function'));
  const anchor=await el('anchor').textContent();
  await shot('01-vault');
  await click('hide');await see('total','•••');await click('hide');
  await click('backupOpen');await el('password').fill('temporary test passphrase');
  const backup=await download('backup');
  assert.equal(JSON.parse(backup.buffer).version,'smashies.vault.splf.1');
  assert(!backup.buffer.toString().includes(anchor));
  await page.locator('#backupDialog .close').click();
  await page.locator('#balances button').first().click();
  await see('splitResult','Path verified');
  assert.equal(await page.locator('#path details').count(),16);
  await click('split');await see('spentCount','1');
  assert.notEqual(await el('anchor').textContent(),anchor);
  await tab('studio');
  await see('workerState','Lean vector matched',60000);
  console.log(await el('workerState').textContent());
  const compute=await page.evaluate(async requireGpu=>{
    const {verifyWebGpu}=await import('./test/verify_webgpu.mjs');
    return verifyWebGpu({requireGpu,sizes:[4096]});
  },process.env.SMASHIES_REQUIRE_WEBGPU==='1');
  assert.equal(compute.limit.sha256,'32ea7081a978e3e5765c19503ba46913c48cc1c35ffb7452a54d95c0dbc10246');
  assert.equal(compute.scans[0].count,4096);
  assert.deepEqual(compute.scans[0].verified,[0,173,4095]);
  assert.equal(compute.scans[0].gpuMs!==null,compute.gpu);
  assert.equal((await el('computeTier').textContent()).includes('WebGPU'),compute.gpu);
  console.log(compute.gpu?'Live WebGPU':'No WebGPU adapter · CPU fallback',compute);
  // Optional byte comparisons use local public CLI vectors from the iOS bundler.
  const vectors=process.env.SMASHIES_LEAN_VECTORS;
  if (vectors) {
    const names=JSON.parse(await readFile(join(dir,'../ios/Tests/SmashiesTests/Vectors/fixtures.json'),'utf8'));
    assert(names.length>=25);
    for (const {name} of names) {
      const folder=join(vectors,name==='limit'?'vectors':'fixtures/'+name);
      const input=await Promise.all(['statement','witness','seed','proof'].map(async part=>
        (await readFile(join(folder,part+'.bin'))).toString('base64')));
      const matches=await page.evaluate(async input=>{
        const {proveSpliffAsync,verifySpliff}=await import('./src/smashies-prover.js');
        const {un64}=await import('./src/bytes.js');
        const [s,w,seed,expected]=input.map(un64);
        const proof=await proveSpliffAsync(s,w,seed);
        return proof.length===expected.length && proof.every((x,i)=>x===expected[i]) && verifySpliff(s,proof);
      },input);
      assert(matches,'Browser transcript mismatch for '+name);
    }
    console.log('Browser matches all',names.length,'Lean proof files');
  }
  assert.equal(await page.locator('#matrix button').count(),256);
  await page.locator('#matrix button.current').click();
  await click('prove');await see('verdict','blocks');
  await click('reset');await click('volatile');await see('enabled','192');
  await el('lo').fill('164.200001');await click('prove');await see('verdict','outside');
  await el('lo').fill('164.2');
  await shot('02-studio');
  await prove('limit');
  const warm=[];
  for (let i=0;i<10;i++) {
    await click('prove');
    await see('proofState','SPLF transcript verified',60000);
    const ms=parseFloat(await el('time').textContent());
    assert(Number.isFinite(ms));
    warm.push(ms);
  }
  const sorted=warm.toSorted((a,b)=>a-b);
  console.log('Chromium warm Limit',warm,'median ms',(sorted[4]+sorted[5])/2,
    'under 160 ms',warm.filter(x=>x<160).length+'/10');
  const relay=await download('relay');
  assert.match(relay.name,/\.smashrelay$/);
  const data=JSON.parse(relay.buffer);
  assert(verifyRelay(data));
  assert.deepEqual(Object.keys(data).sort(),['proof','statement','version']);
  assert.match(execFileSync(cli,['verify-proof-relay',relay.path],{encoding:'utf8'}),/verified/i);
  await el('relayFile').setInputFiles(input(relay));await click('checkRelay');await see('relayResult','verified');
  await click('delegate');
  assert(await el('export').isDisabled());
  const challenge=await el('quoteNonce').inputValue();
  assert.match(challenge,/^[0-9a-f]{64}$/);
  await click('renewQuote');
  assert.notEqual(await el('quoteNonce').inputValue(),challenge);
  await click('verifyQuote');
  assert(await el('export').isDisabled());
  await el('delegateDialog').locator('.close').click();
  const file=JSON.parse((await download('packets')).buffer);
  assert(file.unsigned && file.simulation && !('growth' in file));
  assert.equal(file.writes.length,11);
  assert.equal(file.continueStage1.length,Math.ceil(SPLIFF_M/STAGE1_ROWS));
  assert.equal(file.continueStage2.length+1,STAGE2_PARTS);
  assert.equal(data.proof.length/2,WIRE_SIZE);
  assert.equal(WIRE_SIZE,40520);
  const packets=[file.createScratch,...file.writes,file.seal,file.stage1,...file.continueStage1,
    file.stage2,...file.continueStage2,file.settlement];
  const create=Buffer.from(file.createScratch,'base64'),settle=Buffer.from(file.settlement,'base64');
  assert.equal(create[1],2);
  assert.equal(create.readBigUInt64LE(create.length-128-40),BigInt(SCRATCH_LEN));
  assert.equal(settle.subarray(-96,-64).toString('hex'),file.routing.newState);
  assert(settle.includes(Buffer.from(file.routing.venue,'hex')));
  assert(packets.every(p=>Buffer.from(p,'base64').length<=4096));
  console.log('Chromium → Lean',data.proof.length/2,'proof bytes,',packets.length,'packets');
  await prove('oco');await shot('03-oco');
  await page.locator('[data-branch="1"]').click();await click('prove');await see('verdict','outside');
  await prove('dca');await shot('04-dca');
  await click('feedOpen');await el('feedRpc').fill(origin+'/rpc');await el('feed').fill('1'.repeat(32));
  await click('watch');await see('spot','Pyth');
  await click('feedOpen');await click('offline');await see('spot','Sample');
  await tab('venues');
  await click('exchange');await see('poolResult','Received');
  await click('mint');await see('claimResult','minted');
  await click('redeem');await see('claimResult','redeemed');await shot('05-venues');
  await see('impactResult','Window split = single');
  const ref=await download('defaultCone');
  assert.equal(ref.name,'reference.smsh');
  await el('coneFile').setInputFiles(input(ref));await click('pinCone');await see('pinStatus','Pinned SHA-256');
  assert.equal((await download('configSave')).buffer.length,56);
  const curve=join(screenshots,'prop-curve.smsh');
  const compiled=execFileSync(join(dir,'../lean/.lake/build/bin/smashc'),
    ['compile','prop-curve','-o',curve],{encoding:'utf8'});
  assert.notEqual((await readFile(curve)).length,ref.buffer.length);
  await el('coneFile').setInputFiles(curve);
  assert(await el('configSave').isDisabled());
  await click('pinCone');await see('pinStatus','Pinned SHA-256');
  const config=(await download('configSave')).buffer;
  assert.equal(config.length,56);
  assert(compiled.includes('sha256='+config.subarray(24).toString('hex')));
  await el('peak').fill('12000');await see('riskResult','refused');await shot('09-prop');
  await tab('perps');
  await page.locator('[data-side="hedged"]').click();await click('openPerp');
  await see('perpResult','open · branch 0',60000);
  await el('mark').fill('170');await click('rollPerp');await see('perpResult','heartbeat · branch 1',60000);
  const heartbeat=await download('perpRelay');
  assert(verifyRelay(JSON.parse(heartbeat.buffer)));
  assert.match(execFileSync(cli,['verify-proof-relay',heartbeat.path],{encoding:'utf8'}),/verified/i);
  await shot('10-heartbeat');
  await click('cashPerp');await see('perpResult','Shielded cash',60000);
  await tab('privacy');await click('addressGen');await click('stealthSeal');await click('stealthEdit');
  await see('deliveryResult','rejected');await click('stealthOpen');await see('deliveryResult','Recovered');
  await click('badSync');await see('syncResult','Local abort');await click('sync');await see('syncResult','Verified');
  await click('benchmark');
  await see('benchmarkResult','Shard 173 verified',60000);
  const summary=await el('benchmarkResult').textContent();
  assert.match(summary,/3 test deliveries verified/);
  if (compute.gpu) assert.match(summary,/All 16,384 candidates match byte for byte/);
  console.log(summary);
  await click('covMake');await see('covResult','Permitted');
  await click('covProve');await see('covResult','transcript verified',60000);
  await shot('11-privacy');
  await tab('elf');
  await el('elfFile').setInputFiles({name:'smashies.so',mimeType:'application/octet-stream',buffer:elf});
  await page.locator('#elf summary').click();
  await el('rpc').fill(origin+'/rpc');await el('program').fill('1'.repeat(32));
  await click('compare');await see('elfResult','RPC matches');
  for (const edit of [true,false]) {
    await el('dump').setInputFiles({name:'getAccountInfo.json',mimeType:'application/json',buffer:Buffer.from(JSON.stringify(dump(edit)))});
    await click('compare');await see('elfResult',edit?'ELF mismatch':'Dump matches');
  }
  await shot('06-elf');
  await tab('vault');await click('backupOpen');await el('restoreFile').setInputFiles(input(backup));
  await el('password').fill('wrong test passphrase');await click('restore');await see('backupStatus','Check the passphrase');
  await el('password').fill('temporary test passphrase');await click('restore');await see('notice','Vault restored');
  assert.equal(await el('anchor').textContent(),anchor);
  await page.setViewportSize({width:390,height:844});
  await shot('07-mobile-wallet');
  await tab('privacy');await shot('12-mobile-privacy');
  await tab('perps');await shot('13-mobile-perps');
  await tab('venues');await shot('14-mobile-prop');
  await tab('studio');await shot('08-mobile-studio');
  await page.waitForFunction(()=>!!navigator.serviceWorker.controller);
  await page.evaluate(()=>history.replaceState(null,'','?reload=1#studio'));
  await context.setOffline(true);
  await page.reload();await see('proofState','Ready to prove');
  await see('workerState','Lean vector matched',60000);await prove('limit');
  assert(workers.filter(u=>u.endsWith('/spliff-worker.js')).length>=2);
  assert.deepEqual(errors,[]);
  console.log('PASS · 0 console/page errors · '+workers.length+' workers · '+screenshots);
} catch (e) {
  console.error(errors);
  throw e;
} finally {
  try {await browser?.close();}
  finally {
    if (server.listening) {
      server.closeAllConnections();
      await new Promise(resolve=>server.close(resolve));
    }
  }
}
