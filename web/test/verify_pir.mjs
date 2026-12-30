// SPDX-License-Identifier: AGPL-3.0-only
// Live keeper and Chromium. Only the finalized account provider is simulated.
import assert from 'node:assert/strict';
import {spawn} from 'node:child_process';
import {once} from 'node:events';
import {mkdtemp,readFile,writeFile,rm} from 'node:fs/promises';
import {createServer} from 'node:http';
import {createRequire} from 'node:module';
import {fileURLToPath} from 'node:url';
import {programAddress} from '../ui/devnet-wallet.js';
import {base58} from '../src/base58.js';
import {concat,hex,le,sha,utf8} from '../src/bytes.js';
import {merkleTree} from '../src/spliff-wire.js';
import * as C from '../src/constants.js';

const {chromium}=createRequire(import.meta.url)(process.env.PLAYWRIGHT_PATH || 'playwright');
const files=fileURLToPath(new URL('../',import.meta.url));
const dir=await mkdtemp(files+'../target/pir-browser-');
const program=base58(sha([91])),vault=base58(sha([92])),sealed=base58(sha([93]));
const leaves=Array.from({length:512},(_,i)=>sha(le(i))),tree=merkleTree(leaves);
await writeFile(dir+'/leaves',concat(...leaves));
await writeFile(dir+'/page',concat(...leaves.slice(256).map((leaf,i)=>concat(leaf,...tree.path(256+i)))));
const data=new Uint8Array(C.V_HISTORY+32*C.SPLIFF_ROOT_HISTORY);
data.set(utf8('SPLFVLT1'));data.set(tree.anchor,C.V_OFF_MERKLE_ROOT);data.set(tree.anchor,C.V_HISTORY);
data.set(le(512,8),C.V_OFF_LEAF_COUNT);
const historical=concat(utf8('SPLFEPC1'),sha([92]),le(3,8),tree.anchor);
const gapKey=base58(programAddress(sha([91]),'smash-tc',sha([92]),[5]));
const gapData=new Uint8Array(C.TACHYON_LEN),nf=le(5,32);
await writeFile(dir+'/spent',nf);
gapData.set(utf8('SPLFTCH1'));gapData.set(sha([92]),8);gapData[C.T_SHARD]=5;gapData[C.T_DEPTH]=1;
const gap=(a,b)=>sha([C.TAG_TACHYON],le(a,33),le(b,33)),pair=(a,b)=>sha([C.TAG_TACHYON,1],a,b);
const left=gap(0,6),right=gap(6,(1n<<256n)+1n);
gapData.set(pair(pair(left,right),sha([C.TAG_TACHYON])),C.T_ACTIVE);
const server=createServer(async(req,res)=>{
  if (req.url==='/rpc') {
    let s='';
    for await (const b of req) s+=b;
    const {method,params}=JSON.parse(s);
    assert.equal(method,'getAccountInfo');
    assert.equal(params[1].commitment,'finalized');
    const bytes=params[0]===vault?data:params[0]===gapKey?gapData:historical;
    res.end(JSON.stringify({jsonrpc:'2.0',id:1,result:{value:{owner:program,executable:false,
      lamports:1,data:[Buffer.from(bytes).toString('base64'),'base64']}}}));
  } else {
    const url=new URL(req.url,'http://127.0.0.1');
    const path=url.pathname==='/'?'index.html':url.pathname.slice(1);
    try {
      const bytes=await readFile(files+path);
      res.setHeader('Content-Type',path.endsWith('html')?'text/html':path.endsWith('css')?'text/css':'text/javascript');
      res.end(bytes);
    } catch {res.writeHead(404);res.end();}
  }
});
server.listen(0,'127.0.0.1');
await once(server,'listening');
const origin='http://127.0.0.1:'+server.address().port,rpc=origin+'/rpc';
const cli=spawn(process.env.KEEPER || files+'../target/debug/smashies-keeper',
  ['serve','--bind','127.0.0.1:0','--inbox',dir+'/inbox',
    '--notes','0','256',program,vault,vault,dir+'/leaves',rpc,
    '--gaps','0','5',program,vault,gapKey,dir+'/spent',rpc,
    '--page','3','256',program,vault,sealed,dir+'/page',rpc],{stdio:['ignore','pipe','inherit']});
let browser;
try {
  const ready=await Promise.race([once(cli.stdout,'data'),once(cli,'exit').then(()=>{throw Error('Keeper stopped');})]);
  const keeper='http://'+String(ready[0]).trim().split(' ').at(-1);
  browser=await chromium.launch({headless:true,args:['--enable-unsafe-webgpu','--use-angle=metal','--enable-features=Vulkan,WebGPU']});
  const page=await browser.newPage({serviceWorkers:'block'});
  const requests=[];
  page.on('pageerror',err=>console.error(err));
  page.on('request',r=>{if (r.url().startsWith(keeper) && r.method()==='POST') requests.push(r.postDataBuffer().length);});
  await page.goto(origin+'/#privacy');
  await page.selectOption('#shardSet','live');
  for (const [name,value] of Object.entries({pirKeeper:keeper,pirRpc:rpc,pirProgram:program,pirVault:vault,
    pirPage:'256',shard:'173'})) await page.fill('#'+name,value);
  async function read(edited=false,expected=leaves[429]) {
    await page.click(edited?'#badSync':'#sync');
    await page.waitForFunction(()=>!document.querySelector('#sync').disabled && !document.querySelector('#badSync').disabled);
    const result=await page.textContent('#syncResult');
    console.log(result);
    assert(result.includes(edited?'Local abort':hex(expected)));
  }
  await read();await read(true);
  assert.deepEqual(requests,[17,1041,1041]);
  await page.fill('#pirAccount',sealed);await page.fill('#pirId','3');
  await read();
  assert.deepEqual(requests,[17,1041,1041,17,1041]);
  const gpu=await page.evaluate(async()=> (await import('/src/webgpu.js')).webGpuStatus());
  assert(gpu.active && gpu.submissions.epoch>=3,'WebGPU required');
  console.log('PIR submissions',gpu.submissions.epoch);
  await page.selectOption('#pirMode','packed');
  await read();
  assert.equal(requests.at(-1),262193);
  await page.selectOption('#shardSet','liveGaps');
  await page.fill('#pirAccount',gapKey);await page.fill('#pirPage','5');
  await page.fill('#pirId','0');await page.fill('#shard','1');
  await read(false,right);
  if (process.argv.includes('--swift')) {
    const swift=spawn('swift',['test','-c','release','--filter','TransportTests.testKeeperPIRResponse'],
      {cwd:files+'../ios',stdio:'inherit',env:{...process.env,PIR_LOOPBACK_RPC:rpc,
        PIR_LOOPBACK_KEEPER:keeper,PIR_LOOPBACK_GAPS:gapKey}});
    const [status]=await once(swift,'exit');
    assert.equal(status,0);
  }
  gapData[C.T_ACTIVE]^=1;
  const count=requests.length;
  await page.click('#sync');
  await page.waitForFunction(()=>document.querySelector('#syncResult').textContent.includes('Gap anchor mismatch'));
  assert.equal(requests.length,count);
} finally {
  await browser?.close();
  cli.kill();
  server.close();
  await rm(dir,{recursive:true,force:true});
}
