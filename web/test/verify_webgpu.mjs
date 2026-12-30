// SPDX-License-Identifier: AGPL-3.0-only
// Shared checks for the local Node fallback and a secure Chromium page.
import {P_LS as P,SPLIFF_K as K,SPLIFF_M as M,SPLIFF_TAU as TAU,TEST_STATEMENT,TEST_WITNESS,TEST_SEED} from '../src/constants.js';
import {check,hex,sha,un64} from '../src/bytes.js';
import {blockCommit,prepareBlock,proveSpliff,proveSpliffAsync,verifySpliff} from '../src/smashies-prover.js';
import {benchmarkStealth,recordBytes,syncEpoch} from '../src/private-sync.js';
import {fold} from '../src/spliff-cone.js';
import {computeWGSL,gpuFold,initWebGpu,webGpuStatus,gpuArithmeticCheck,gpuBlockCommitBatch,
  gpuScanStealthBatch,gpuEpochPirInnerProducts,gpuEpochPirQuery} from '../src/webgpu.js';

const digest='32ea7081a978e3e5765c19503ba46913c48cc1c35ffb7452a54d95c0dbc10246';
const same=(xs,ys,msg)=>check(xs.length===ys.length && xs.every((x,i)=>x===ys[i]),msg);
async function rejects(run,msg) {
  try {await run();} catch (e) {if (e.message.includes(msg)) return;throw e;}
  throw Error('Expected rejection for '+msg);
}

// Node has no WGSL compiler. Evaluate the actual integer helper bodies
// with unsigned shifts and scalar vector constructors. The browser path
// compiles the complete module and executes the same vectors on the GPU.
async function modelArithmetic(triples) {
  const {runInNewContext}=await import('node:vm');
  const code=computeWGSL.split('@group')[0].replace(/fn residue[^}]+}/,'')
    .replace(/fn (\w+)\(([^)]*)\) -> [^{]+{/g,'function $1($2) {')
    .replace(/: (vec[23]<u32>|u32)/g,'').replace(/<u32>/g,'')
    .replace(/\b(0x[0-9a-f]+|\d+)u\b/g,'$1').replaceAll('>>','>>>');
  const f=runInNewContext(code+'\n({mul62,reduce62,accumulate,finish})',{
    select:(x,y,b)=>b?y:x,vec2:(x,y)=>({x,y}),vec3:(x,y,z)=>({x,y,z})
  });
  const out=[];
  for (let i=0;i<triples.length;i+=3) {
    const a=triples[i],b=triples[i+1],p=f.mul62(a,b);
    let acc={x:0,y:0,z:0};
    for (let j=0;j<triples[i+2];j++) acc=f.accumulate(acc,p);
    out.push(p.x,p.y,f.reduce62(p.x,p.y),f.finish(acc),f.reduce62(a,b));
  }
  return out;
}

async function arithmetic(gpu) {
  const boundary=[0,1,2,398,399,400,32767,32768,65535,65536,65537,0x3fffff,0x400000,
    0x3fffffff,0x40000000,P-2,P-1,P,0x7fffffff];
  const triples=[],expected=[];
  function vector(a,b,n) {
    const x=BigInt(a),y=BigInt(b),p=x*y,q=BigInt(P);
    triples.push(a,b,n);
    expected.push(Number(p&0x7fffffffn),Number(p>>31n),Number(p%q),
      Number((p*BigInt(n))%q),Number((x+(y<<31n))%q));
  }
  for (const a of boundary) for (const b of boundary) vector(a,b,(a^b)&31);
  for (const n of [0,1,2,255,256,512,8191,8192]) vector(P-1,P-1,n);
  vector(0x7fffffff,0x7fffffff,8192);
  let seed=47;
  const next=()=>seed=(Math.imul(seed,1664525)+1013904223)&0x7fffffff;
  for (let i=0;i<1024;i++) vector(next(),next(),i%37);
  const input=Uint32Array.from(triples);
  const result=gpu?await gpuArithmeticCheck(input):await modelArithmetic(input);
  check(result,webGpuStatus().problem || 'Arithmetic dispatch failed');
  same(result,expected,'Product limbs, reduction or accumulation disagree with BigInt');
  return triples.length/3;
}

async function blocks(gpu) {
  // Include the maximum batch, empty public payloads, partial final rings,
  // a completely full data region, and distinct blinding seeds.
  const lengths=[0,1,255,256,257,32768,63999,64000];
  const jobs=Array.from({length:66},(_,i)=>({
    values:Int8Array.from({length:lengths[i]??0},(_,j)=>(j*11+i)%15-7),seed:sha([i])
  }));
  const blocks=jobs.map(({values,seed})=>prepareBlock(values,seed));
  // Poison only a scheduled gap. Neither pass should read these words.
  blocks[4].data.fill(5,512,64000);
  const before=webGpuStatus().submissions.blocks;
  const roots=await gpuBlockCommitBatch(blocks);
  check(roots.length===66);
  for (const [i,{values,seed}] of jobs.entries()) {
    check(roots[i] instanceof Int32Array && roots[i].length===1792);
    same(roots[i],blockCommit(values,seed),'Block mismatch at '+i);
  }
  if (gpu) check(webGpuStatus().submissions.blocks===before+1,'Expected one GPU batch');
  await rejects(()=>gpuBlockCommitBatch([{...blocks[0],endRing:251}]),'padding interval');
  await rejects(()=>gpuBlockCommitBatch([...jobs,jobs[0]]),'block count');
}

async function proof(gpu) {
  const [s,w,k]=[TEST_STATEMENT,TEST_WITNESS,TEST_SEED].map(un64);
  const reference=proveSpliff(s,w,k),before=webGpuStatus().submissions.blocks;
  const result=await proveSpliffAsync(s,w,k);
  same(result,reference,'Async transcript differs from the synchronous prover');
  check(result.length===40520 && verifySpliff(s,result) && hex(sha(result))===digest,'Limit fixture mismatch');
  if (gpu) check(webGpuStatus().submissions.blocks===before+3,'Expected witness, metadata and folded root submissions');
  return {bytes:result.length,sha256:hex(sha(result))};
}

async function scanEdges() {
  const cipher=new Uint8Array(3088),data=new DataView(cipher.buffer),edge=P>>>2;
  const values=[0,edge-1,edge,edge+1,P-edge-1,P-edge,P-edge+1,P-1];
  for (let i=0;i<256;i++) data.setUint32(2048+i*4,values[i%8],true);
  const pair=[new Int32Array(256),new Int32Array(256)];
  const [hit]=await gpuScanStealthBatch(pair,[cipher]);
  same(hit.m,new Uint8Array(32).fill(24),'Stealth threshold or bit order');
  same(hit.d,sha(hit.m).subarray(0,16),'Diversifier mask');
  data.setUint32(1024,P,true);
  await rejects(()=>gpuScanStealthBatch(pair,[cipher]),'Noncanonical');
}

async function epoch(gpu) {
  check(recordBytes===1568);
  const matrix=Int32Array.from({length:recordBytes*256},(_,i)=>i<256?P-1:(Math.imul(i,2027011)%P));
  const vector=Int32Array.from({length:256},(_,i)=>i%3===0?1-P:P-1-i);
  const before=webGpuStatus().submissions.epoch;
  const answer=await gpuEpochPirInnerProducts(matrix,vector);
  const q=BigInt(P);
  for (let j=0;j<recordBytes;j++) {
    let sum=0n;
    for (let k=0;k<256;k++) sum+=BigInt(matrix[j*256+k])*BigInt(vector[k]);
    check(answer[j]===Number((sum%q+q)%q),'PIR dot mismatch at '+j);
  }
  const leaves=Array.from({length:256},(_,i)=>sha([i])),db=syncEpoch(leaves);
  for (const i of [0,173,255]) same(await gpuEpochPirQuery(db,i),leaves[i],'Incorrect shard');
  check(await gpuEpochPirQuery(db,173,db.root,true)===null,'Edited reply accepted');
  check(await gpuEpochPirQuery(db,173,new Uint8Array(32))===null,'Wrong root accepted');
  check(db.rotations===5);
  if (gpu) check(webGpuStatus().submissions.epoch===before+11,'Expected GPU online and hint products');
}

export async function verifyWebGpu({requireGpu=false,sizes=[4096,16384]}={}) {
  const gpu=await initWebGpu(),status=webGpuStatus();
  check(!status.problem,status.problem);
  check(!requireGpu || gpu,'A live WebGPU adapter is required');
  if (!globalThis.navigator?.gpu) check(!gpu,'Expected CPU fallback');
  const vectors=gpu || typeof process!=='undefined' ? await arithmetic(gpu) : 0;
  await blocks(gpu);
  const words=Array.from({length:K>>>5},(_,i)=>Uint32Array.from({length:M},(_,j)=>Math.imul(4*j+i,0x9e3779b9)));
  const alpha=Int8Array.from({length:K*TAU},(_,i)=>(i*13)%255-127);
  same(await gpuFold(words,alpha,K),fold(words,alpha,K),'Full-width fold mismatch');
  const limit=await proof(gpu);
  if (gpu) check(webGpuStatus().submissions.fold>=2,'Expected GPU folds');
  await scanEdges();
  const scans=[];
  for (const size of sizes) {
    const result=await benchmarkStealth(size);
    same(result.verified,[0,173,4095],'Missing planted delivery');
    check((result.gpuMs!==null)===gpu,'Scan silently changed device');
    scans.push(result);
  }
  await epoch(gpu);
  const end=webGpuStatus();
  check(!end.problem && end.active===gpu,end.problem || 'Device changed during test');
  return {gpu,vectors,limit,scans,submissions:end.submissions};
}

// Optional standalone live check using the same locally installed Playwright
// as the Studio tests. Fulfill static module requests without a listening socket.
async function chromiumCheck() {
  const {createRequire}=await import('node:module');
  const {readFile}=await import('node:fs/promises');
  const {chromium}=createRequire(import.meta.url)(process.env.PLAYWRIGHT_PATH || 'playwright');
  const browser=await chromium.launch({headless:true,
    args:['--enable-unsafe-webgpu','--use-angle=metal','--enable-features=Vulkan,WebGPU']});
  try {
    const page=await browser.newPage();
    await page.route('**/*',async route=>{
      const {origin,pathname}=new URL(route.request().url());
      if (origin!=='http://127.0.0.1') return route.abort();
      if (pathname==='/') return route.fulfill({contentType:'text/html',body:'<!doctype html><title>Compute check</title>'});
      if (!/^\/(?:(?:src|ui|wasm|test)\/)?[\w-]+\.m?js$/.test(pathname)) return route.abort();
      const body=await readFile(new URL('..'+pathname,import.meta.url));
      return route.fulfill({contentType:'text/javascript',body});
    });
    await page.goto('http://127.0.0.1/');
    return await page.evaluate(async()=> (await import('/test/verify_webgpu.mjs')).verifyWebGpu({requireGpu:true}));
  } finally {await browser.close();}
}

if (typeof process!=='undefined' && process.versions?.node && (import.meta.main ?? process.argv[1]?.endsWith('verify_webgpu.mjs'))) {
  const result=process.argv.includes('--browser')?await chromiumCheck():await verifyWebGpu();
  console.log(result.gpu?'WebGPU compiled and executed':'CPU fallback and WGSL arithmetic model',result);
}
