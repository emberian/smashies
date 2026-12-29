// SPDX-License-Identifier: AGPL-3.0-only
import {test} from 'node:test';
import assert from 'node:assert/strict';
import {execFileSync,spawnSync} from 'node:child_process';
import {mkdtemp,readFile,writeFile,rm} from 'node:fs/promises';
import {fileURLToPath} from 'node:url';
import {tmpdir,availableParallelism} from 'node:os';
import {join} from 'node:path';
import {Worker} from 'node:worker_threads';
import {once} from 'node:events';
import vm from 'node:vm';
import * as C from './constants.js';
import {sha,random,hex,unhex,hash,concat,le,un64,b64} from './bytes.js';
import {m61,fpAdd,fpSub,fpMul,mul,matVec,ntt,digits,normOK,sampleLevel9,entropyBytes,
  baseDraw,acceptShift,expNeg192} from './spliff-field.js';
import {matcherDigest,parseCone,buildTrace,evaluateCone,gram,fold,packColumns} from './spliff-cone.js';
import {decimalE6,formatE6,regimeIndex,encodeDelegate,decodeStatement,encodeStatement,
  permits,checkWitness,noteCommit,decodeWitness,encodeWitness,balanced,merkleTree,pathRoot,ownerPk,nullifier} from './spliff-wire.js';
import {createPool,prepare,verificationKey,proveSpliff,verifySpliff,proofRelay,verifyRelay,offsets,stream,runJob} from './smashies-prover.js';
import {marketRoute,sealMatcher,verifyStage1,packetPlan,compareElf,packet,settlement} from './solana-tx.js';
import * as V from './vault.js';
import {payoff,impact,propQuote,propRisk} from './markets.js';
import {stealthAddress,stealthSeal,stealthOpen,rotatedHints,verifyShard,syncEpoch,packedEpoch,gapShards} from './private-sync.js';
import {turboEnabled} from './turbo.js';

const path=rel=>fileURLToPath(new URL(rel,import.meta.url));
const cli=path('../lean/.lake/build/bin/smashies-cli');
const run=(...args)=>execFileSync(cli,args,{encoding:'utf8',stdio:'pipe'});
function reject(...args) {
  const r=spawnSync(cli,args,{encoding:'utf8'});
  assert.ifError(r.error);assert.equal(r.status,1);
  assert.match(r.stderr,/rejected|invalid|denied|mismatch|unexpected|expected|hexadecimal/i);
}
const bytes=async p=>new Uint8Array(await readFile(p));
const duration=(label,fn)=>{
  const start=performance.now(),result=fn();
  console.log(label,(performance.now()-start).toFixed(2),'ms');
  return result;
};
const policy=(v,kind=0)=>({kind,lower:160000000n,upper:170000000n,altLower:160000000n,altUpper:180000000n,
  maxConfBps:15n,slipBps:50n,locked:1000000n,minOut:40000000n,expiry:400216000n,
  slice:kind===2?250000n:0n,interval:kind===2?9000n:0n,inbox:hex(ownerPk(unhex(v.secret))),
  allow:'ff'.repeat(32),alternative:(kind===1?'ff':'00').repeat(32)});
const {P_LS:P,P61,SPLIFF_M:M,SPLIFF_K:K,SPLIFF_TAU:TAU}=C;
const same=(a,b)=>assert.equal(Buffer.compare(a,b),0,'bytes differ');
const edited=(input,i)=>{const b=Uint8Array.from(input);b[i]^=1;return b;};

test('Lean parameter emitter, public matrices and cone bytes',async t=>{
  const dir=await mkdtemp(join(tmpdir(),'spliff-params-'));
  t.after(()=>rm(dir,{recursive:true,force:true}));
  same(execFileSync(path('../lean/.lake/build/bin/smashies-web-params'),[],{maxBuffer:2000000}),
    await readFile(path('constants.js')));
  run('emit-spliff-artifacts',dir);
  duration('Worker setup (keys and DAG)',prepare);
  same(verificationKey(),await bytes(join(dir,'spliff_vk.bin')));
  same(un64(C.CONE_BASE64),await bytes(join(dir,'spliff_cone.bin')));
});

test('M61 / Fp3, eight degree-32 slots, negacyclic product and balanced radix 15',()=>{
  const x=[0n,1n,0n],a=[P61-7n,23n,19n],b=[5n,99n,123n];
  assert.deepEqual(fpMul(fpMul(x,x),x),[5n,0n,0n]);
  assert.deepEqual(fpSub(fpAdd(a,b),b),a);
  assert.deepEqual(fpMul(a,b),[5n*(-7n+23n*123n+19n*99n),-7n*99n+23n*5n+5n*19n*123n,
    -7n*123n+23n*99n+19n*5n]);
  for (const n of [-P61-1n,-1n,0n,P61,P61**4n+3n]) assert.equal(m61(n),(n%P61+P61)%P61);
  const p=BigInt(P),xs=new Uint32Array(stream(Uint8Array.of(8),65536).buffer);
  for (let i=1;i<xs.length;i++) {
    const a=xs[i-1]%P,b=xs[i]%P;
    assert.equal(mul(a,b),Number(BigInt(a)*BigInt(b)%p));
  }
  assert.equal(mul(P-1,P-1),1);
  const coefficients=Int32Array.from(xs.slice(0,256),x=>x%P);
  const f=ntt(coefficients);
  assert.deepEqual(ntt(f,true),coefficients);
  assert.equal(P,2147483249);
  assert.equal(C.ZETA16,2056890868);
  for (let slot=0;slot<8;slot++) {
    const root=BigInt(C.ZETA16)**BigInt(2*slot+1)%p;
    assert.equal(root**8n%p,p-1n);
    for (let k=0;k<32;k++) {
      let y=0n;
      for (let j=7;j>=0;j--) y=(y*root+BigInt(coefficients[32*j+k]))%p;
      assert.equal(f[32*slot+k],Number(y));
    }
  }
  const t=Int32Array.from(xs.slice(256,512),x=>x%P);
  const prod=ntt(matVec(f,ntt(t)),true);
  for (let i=0;i<256;i++) {
    let y=0n;
    for (let j=0;j<256;j++)
      y+=BigInt(coefficients[j])*BigInt(t[(i-j)&255])*(j<=i?1n:-1n);
    assert.equal(prod[i],Number((y%p+p)%p));
  }
  // Force all three limb accumulators close to their maxima.
  const full=new Int32Array(256*256).fill(P-1);
  const result=matVec(full,full);
  for (let i=0;i<256;i++) {
    const k=BigInt(i%32),root=BigInt(C.ZETA16)**BigInt(2*(i>>>5)+1)%p;
    assert.equal(result[i],Number(256n*(k+1n+root*(31n-k))%p));
  }
  full.fill(0,17*256,250*256);
  assert.deepEqual(matVec(full,full),matVec(full,full,17*256,250*256));
  assert.deepEqual(matVec(full,full),matVec(full,full,17*256,250*256,false));
  console.log('WebAssembly SIMD enabled',turboEnabled);
  for (const a of [-(P>>>1),-8128,-8,-7,0,7,8,8128,P>>>1,P-1]) {
    const d=digits(a,Math.abs(a)<=8128?4:8);
    assert(d.every(x=>Math.abs(x)<=7));
    assert.equal(d.reduceRight((x,y)=>x*15+y,0),a>P/2?a-P:a);
  }
});

test('CDT strict boundaries, entropy order, Q192 rejection and both response norms',()=>{
  const cuts=C.CDT128,upper=1n<<128n;
  for (const cut of cuts) for (const u of [cut-1n,cut,cut+1n]) if (u>=0n && u<upper)
    assert.equal(baseDraw(new DataView(le(u,16).buffer),0),cuts.findIndex(t=>t>u)-112);
  const raw=stream(Uint8Array.of(4),entropyBytes);
  const out=duration('CDT 40,960 base draws (entropy supplied)',()=>sampleLevel9(raw));
  const view=new DataView(raw.buffer);
  for (let i=0;i<out.length;i++) {
    let x=0;
    for (let j=0;j<=9;j++) {
      const pos=(10*i+j)*16,u=view.getBigUint64(pos,true)+(view.getBigUint64(pos+8,true)<<64n);
      x=3*x+cuts.findIndex(t=>u<t)-112;
    }
    assert.equal(x,out[i]);
  }
  assert(normOK(out));
  const bound=expNeg192(1n,1n)>>64n;
  assert(acceptShift(out,out,bound-1n));assert(!acceptShift(out,out,bound));
  const big=new Int32Array(4096);
  big[0]=-C.SPLIFF_RESP_LINF_MAX;assert(normOK(big));big[0]--;assert(!normOK(big));
  big.fill(200000);assert(!normOK(big));assert(!normOK(big.subarray(1)));
});

test('4-ary depth-7 SHA tree, asset conservation, local changes and authenticated restore',async()=>{
  for (const n of [0,32,55,56,64,104,119,120,129,4096]) {
    const b=random(n);same(sha(b),await hash(b));
  }
  const leaves=Array.from({length:257},()=>random(32));
  const tree=merkleTree(leaves);
  for (const i of [0,1,2,3,4,15,16,255,256]) {
    const p=tree.path(i);
    assert.equal(p.length,21);same(pathRoot(leaves[i],i,p),tree.anchor);
    assert.notDeepEqual(pathRoot(leaves[i],i^1,p),tree.anchor);
  }
  assert.throws(()=>merkleTree(Array(C.SPLIFF_TREE_CAPACITY+1).fill(leaves[0])));
  const v=V.newVault(),initial=V.balance(v,0);
  assert.equal(new Set(v.notes.map(n=>n.nf)).size,v.notes.length);
  assert(!balanced([{asset:0,value:1n}],[{asset:1,value:1n}]));
  V.splitNote(v,v.notes[0],12n);assert.equal(V.balance(v,0),initial);
  assert.throws(()=>V.splitNote(v,v.notes[0],2n));
  const before=V.balance(v,1);
  const out=V.swap(v,0,100n,1n);assert.equal(V.balance(v,1),before+out);
  const collateral=V.balance(v,0);
  V.outcome(v,500n,false);assert.equal(V.balance(v,0),collateral-500n);
  V.outcome(v,500n,true);assert.equal(V.balance(v,0),collateral);assert.equal(V.balance(v,1),before+out);
  const password='test only passphrase';
  const backup=await V.backup(v,password);
  assert(!JSON.stringify(backup).includes(v.secret));
  assert.deepEqual(await V.restore(backup,password),v);
  await assert.rejects(V.restore(backup,password+'x'));
  await assert.rejects(V.restore({...backup,ciphertext:b64(edited(un64(backup.ciphertext),0))},password));
});

test('Decimal u64, 2D regimes, OCO selection, DCA schedule and denial checks',()=>{
  const max='18446744073709.551615';
  assert.equal(formatE6(decimalE6(max)),max);
  for (const invalid of ['18446744073709.551616','-1','1.1234567','1e4','NaN']) assert.throws(()=>decimalE6(invalid));
  for (let i=0;i<256;i++) assert.equal(regimeIndex({priceE6:10000n,confE6:BigInt(i%16),slot:BigInt(i>>4)*9000n}),i);
  const v=V.newVault(),p=policy(v);
  for (const patch of [{lower:164200001n},{maxConfBps:6n},{expiry:12n},{minOut:164200001n},
    {allow:'00'.repeat(32)},{slipBps:10001n},{kind:2,slice:3n,interval:2n}])
    assert.throws(()=>V.draftFill(v,{...p,...patch},V.fixture));
  for (const [kind,branch] of [[0,0],[1,1],[2,0]]) {
    const {statement,witness,venue,newState}=V.draftFill(v,policy(v,kind),V.fixture,branch);
    const opening=decodeWitness(witness);
    assert.equal(witness.length,2653);
    assert.deepEqual(opening.reserves,v.pool.map(BigInt));
    same(opening.context.slice(80,112),venue);
    same(opening.context.slice(144),newState);
    assert.equal(opening.received,V.quote(v,0,opening.sold));
    assert.throws(()=>proveSpliff(statement,edited(witness,2637)),/reserve/);
    assert.throws(()=>proveSpliff(statement,witness.subarray(0,2637)));
    assert.throws(()=>proveSpliff(statement,edited(witness,2461+112)));
    for (const replacement of [new Uint8Array(32),opening.context.slice(112,144)]) {
      const stale=decodeWitness(witness.slice());
      stale.context.set(replacement,144);
      const altered=encodeStatement({...decodeStatement(statement),domain:sha(stale.pool,stale.context)});
      assert.throws(()=>proveSpliff(altered,encodeWitness(stale)),/funded AMM/);
    }
    const s=decodeStatement(statement);
    assert.equal(s.branch,kind===2?128:branch);
    same(encodeStatement(s),statement);same(encodeWitness(decodeWitness(witness)),witness);
    assert.throws(()=>proveSpliff(statement,edited(witness,2221)));
  }
});

test('64-column cone trace, Gram, INT8 fold and Bin1 against scalar dot products',()=>{
  const v=V.newVault(),{statement,witness}=V.draftFill(v,policy(v),V.fixture);
  const cone=parseCone(un64(C.CONE_BASE64));
  const weights=Int8Array.from(stream(Uint8Array.of(8),K*TAU),x=>x%255-127);
  const {g,z,trace}=duration('Full cone + Gram + fold',()=>{
    const trace=buildTrace(cone,decodeStatement(statement),decodeWitness(witness));
    return {g:gram(trace.v,trace.scheduled),z:fold(trace.w,weights,trace.scheduled),trace};
  });
  assert.equal(trace.used,45);
  assert.equal(trace.scheduled,51);
  assert.deepEqual(evaluateCone(cone,trace.w,trace.used),trace.v);
  assert.deepEqual(g,gram(trace.v));
  assert.deepEqual(z,fold(trace.w,weights));
  for (const plane of [trace.w,trace.v]) assert(plane.hi32.every(x=>(x>>>(trace.used-32))===0));
  const bit=(v,i,j)=>((j<32?v.lo32:v.hi32)[i]>>>j)&1;
  for (let i=0;i<K;i++) for (const j of [0,31,32,63,i]) {
    let n=0;
    for (let k=0;k<M;k++) n+=bit(trace.v,k,i)*bit(trace.v,k,j);
    assert.equal(g[i*K+j],n);
  }
  for (let i=0;i<M;i+=73) for (let j=0;j<TAU;j++) {
    let n=0;
    for (let k=0;k<K;k++) n+=bit(trace.w,i,k)*weights[k*TAU+j];
    assert.equal(z[i*TAU+j],n);
  }
  // Read the original pairs of little-endian 64-bit words directly.
  // Check both sides of a job boundary and the final projection row.
  const packed=packColumns(trace.w),seed=sha(statement);
  for (const start of [0,127,C.SPLIFF_BIN1_ROWS-2]) {
    const job={kind:'bin1',seed,start,count:2,packed,scheduled:trace.scheduled};
    const {y}=runJob(job);
    assert.deepEqual(y,runJob({...job,scheduled:K}).y);
    const raw=stream(seed,2*M/4,start*M/128);
    for (let r=0;r<2;r++) for (let c=0;c<K;c++) {
      let sum=0;
      for (let i=0;i<M;i++) {
        const off=r*M/4+16*(i>>>6)+((i>>>3)&7),shift=i&7;
        const x=(raw[off]>>>shift)&1,d=(raw[off+8]>>>shift)&1;
        sum+=(x-d)*bit(trace.w,i,c);
      }
      assert.equal(y[2*c+r],sum);
    }
  }
});

// Supply the browser Worker API over actual Node threads. No database,
// network or browser is required for this parity and timing check.
class ModuleWorker {
  constructor(url) {
    const bootstrap=`
      import {parentPort} from 'node:worker_threads';
      globalThis.self={postMessage:(x,transfer)=>parentPort.postMessage(x,transfer)};
      await import(${JSON.stringify(url.href)});
      parentPort.on('message',data=>self.onmessage({data}));`;
    this.thread=new Worker(new URL('data:text/javascript,'+encodeURIComponent(bootstrap)));
    this.thread.on('message',data=>this.onmessage({data}));
    this.thread.on('error',err=>this.onerror(err));
  }
  postMessage(data,transfers) {this.thread.postMessage(data,transfers);}
  terminate() {return this.thread.terminate();}
}
async function checkParallel(s,w,seed,proof) {
  const saved=globalThis.Worker;
  globalThis.Worker=ModuleWorker;
  const lanes=Math.min(8,Math.max(2,availableParallelism()-1));
  const pool=createPool(lanes);
  try {
    await pool.ready;
    const start=performance.now();
    const first=await pool.prove(s,w,seed);
    console.log(lanes+'-lane first prove after key setup',(performance.now()-start).toFixed(2),'ms');
    same(first,proof);
    const timings=[],checks=[];
    for (let i=0;i<10;i++) {
      const t=performance.now();
      const fresh=await pool.prove(s,w);
      const split=performance.now();
      assert(verifySpliff(s,fresh));
      checks.push(performance.now()-split);
      timings.push(split-t);
      assert.notEqual(Buffer.compare(proof,fresh),0);
    }
    console.log('Fresh parallel proofs in ms',timings.map(x=>x.toFixed(2)).join(', '));
    const median=a=>{a.sort((x,y)=>x-y);return ((a[4]+a[5])/2).toFixed(2);};
    console.log('Parallel medians',median(timings),'ms prove,',median(checks),'ms verify');
  } finally {
    pool.close();
    if (saved) globalThis.Worker=saved;
    else delete globalThis.Worker;
  }
}

test('Lean fixture → JS, deterministic bytes, fresh JS → Lean, mutations and private keeper policy',async t=>{
  const dir=await mkdtemp(join(tmpdir(),'spliff-proof-'));
  t.after(()=>rm(dir,{recursive:true,force:true}));
  const file=name=>join(dir,name);
  const read=name=>bytes(file(name+'.bin'));
  console.log(run('fixture-spliff',dir,'limit').trim());
  const [s,w,seed,proof]=await Promise.all(['statement','witness','seed','proof'].map(read));
  assert(verifySpliff(s,proof));
  const local=duration('Node same-seed prove',()=>proveSpliff(s,w,seed));
  same(local,proof);
  assert.equal(local.length,32928);
  assert.equal(hex(sha(local)),'5ea318a8a42ccb259b8b3a5c63129afe06ed55f63aab5f1683e4eb9c38cee1ae');
  console.log('Matched limit',local.length,hex(sha(local)));
  await checkParallel(s,w,seed,proof);
  assert(duration('Node verify',()=>verifySpliff(s,local)));
  assert.equal(hex(sha(local)),hex(sha(proof)));
  const v=V.newVault(),p=policy(v),{statement,witness,bundle}=V.draftFill(v,p,V.fixture);
  const js=duration('Node fresh fill prove',()=>proveSpliff(statement,witness));
  const stmt=file('browser.bin'),body=file('browser.splf'),relay=file('public.smashrelay');
  await writeFile(stmt,statement);await writeFile(body,js);
  assert.match(run('verify-spliff',stmt,body),/verified/i);
  const exported=proofRelay(statement,js);
  assert.deepEqual(Object.keys(exported).sort(),['proof','statement','version']);
  assert.deepEqual(exported,{version:1,statement:hex(statement),proof:hex(js)});
  assert(!statement.subarray(C.S_IN,C.S_PRICE).some(Boolean) && !statement.subarray(272).some(Boolean));
  assert(verifyRelay(exported));
  await writeFile(relay,JSON.stringify(exported));
  assert.match(run('verify-proof-relay',relay),/verified/i);
  const native=file('lean.smashrelay');
  run('export-proof-relay',stmt,body,native);
  assert.deepEqual(JSON.parse(await readFile(native)),exported);
  for (const [key,mutated] of [
    ['proof',edited(js,offsets.u1)],['proof',edited(js,offsets.rounds+24)],
    ['proof',edited(js,offsets.zOff)],['proof',edited(js,offsets.seedOff)],
    ['proof',edited(js,offsets.leaf0)],['proof',edited(js,offsets.u2)],
    ['proof',edited(js,offsets.mask)],['proof',edited(js,offsets.pair)],
    ['statement',edited(statement,C.S_PRICE)],['proof',concat(js,[0])]]) {
    const candidate={...exported,[key]:hex(mutated)};
    assert(!verifyRelay(candidate));
    await writeFile(relay,JSON.stringify(candidate));
    reject('verify-proof-relay',relay);
  }
  assert(!verifyRelay({...exported,witness:''}));
  assert(!verifyRelay({...exported,version:2}));
  assert.equal(C.SPLIFF_PROOF_VERSION,2);
  assert.equal(C.WIRE_SIZE,32928);
  assert.deepEqual(Object.values(offsets),[8,6952,13896,14616,14664,14688,21632,21664]);
  for (const off of [offsets.u1,offsets.u2,offsets.leaf0]) {
    const invalid=js.slice();
    invalid.set(le(P),off);
    assert(!verifySpliff(statement,invalid));
  }
  assert(!verifySpliff(statement,edited(js,7)));
  assert(!verifySpliff(statement,edited(js,4)));
  assert(!verifySpliff(statement,js.subarray(0,js.length-1)));
  const mini=file('private.minismash'),snap=file('snapshot.json');
  await writeFile(mini,encodeDelegate(bundle));
  await writeFile(file('test-key'),unhex(v.secret),{mode:0o600});
  run('export-minismash',file('test-key'),mini,file('roundtrip.minismash'));
  const tick={priceE6:164200000,confE6:110000,slot:400000000,earliestSlot:0,unixTimestamp:100,
    publishTime:99,remainingLocked:1000000,swapIn:1000000,swapOut:164200000,
    inbox:p.inbox,policyCommit:bundle.policyCommit,spent:false};
  await writeFile(snap,JSON.stringify(tick));assert.match(run('keeper-check',mini,snap),/eligible/);
  await writeFile(snap,JSON.stringify({...tick,priceE6:159999999}));reject('keeper-check',mini,snap);
  for (const field of ['nf0','cm1','domain','terms']) {
    const altered=decodeStatement(statement);altered[field]=edited(altered[field],0);
    assert.throws(()=>proveSpliff(encodeStatement(altered),witness,seed));
  }
  const changed=decodeStatement(statement);changed.priceE6=159999999n;
  assert.throws(()=>proveSpliff(encodeStatement(changed),witness,seed),/outside/);
  checkPackets(statement,js,decodeWitness(witness));
});

function instruction(p,signers=1) {
  assert(p.length<=C.PACKET && p[0]===C.VERSION && p[1]===signers);
  const data=new DataView(p.buffer,p.byteOffset,p.length);
  assert.equal(data.getUint32(4,true),C.RESOURCE_MASK);
  assert.equal(p[40],1);
  const config=42+p[41]*32;
  assert.equal(data.getUint32(config,true),C.CU_LIMIT);
  assert.equal(data.getUint32(config+4,true),C.LOADED_DATA_LIMIT);
  const start=config+12+p[config+9];
  const len=data.getUint16(config+10,true);
  assert.equal(start+len+64*signers,p.length);
  return p.slice(start,start+len);
}

test('Other cash, order, cross and venue fixtures reproduce Lean bytes and fit settlement packets',async t=>{
  const dir=await mkdtemp(join(tmpdir(),'spliff-actions-'));
  t.after(()=>rm(dir,{recursive:true,force:true}));
  const route=Object.fromEntries(['program','blockhash','payer','vault','receipt','scratch','nf0','nf1',
    'wallet','reserve','mint','authority','token','order','feed','payer2','receipt2','scratch2',
    'nf20','nf21','order2','lot','venue','newState'].map(k=>[k,random(32)]));
  const cone=parseCone(un64(C.CONE_BASE64));
  const scheduledByAction=[0,64,64,64,62,51,63,64,64,63,64,52,54,54,54];
  const propSchedule={'prop-mint':63,'prop-fill':53,'prop-redeem':51};
  const actions=['deposit','transfer','withdraw','create','oco0','oco1','dca','cancel','cross','cross1',
    'amm','mint','redeem','perp-lp','perp-redeem','perp-open-long','perp-open-short','perp-open-hedged',
    'perp-heartbeat','perp-close','perp-expire','prop-mint','prop-fill','prop-redeem'];
  for (const action of actions) {
    run('fixture-spliff',dir,action);
    const [s,w,seed,proof]=await Promise.all(['statement','witness','seed','proof'].map(k=>bytes(join(dir,k+'.bin'))));
    assert(verifySpliff(s,proof),action);
    assert.equal(Buffer.compare(proveSpliff(s,w,seed),proof),0,action);
    console.log('Matched',action,proof.length,hex(sha(proof)));
    const decoded=decodeStatement(s),opening=decodeWitness(w);
    const trace=buildTrace(cone,decoded,opening);
    assert.equal(trace.scheduled,propSchedule[action]??scheduledByAction[decoded.action],action);
    assert(trace.used<=trace.scheduled && trace.scheduled<=K,action);
    same(encodeWitness(opening),w);same(encodeStatement(decoded),s);
    if (decoded.action>=C.ACT_PERP_LP) {
      const r={...route,...marketRoute(s,opening.context),vk:random(32),cone:random(32),scratchLamports:12000000000n};
      const plan=packetPlan(s,proof,r);
      assert.equal(Object.values(plan).flat().length,25);
      const open=decoded.action===C.ACT_PERP_OPEN;
      const ix=instruction(plan.settlement,r.initialize||open?2:1);
      same(ix,concat([C.IX_SETTLE_BASE+decoded.action],r.newState,open?r.beneficiary:[],
        r.lease?le(r.nextMaturity,8):[],r.initialize&&r.propConfig?r.propConfig:[]));
      const keys=plan.settlement,at=54+keys[41]*32;
      const accounts=[r.payer,r.vault,r.receipt,r.scratch,r.nf0,r.nf1,new Uint8Array(32),r.venue,r.feed];
      if (r.lease) accounts.push(r.lease);
      assert.equal(keys[at-3],accounts.length);
      accounts.forEach((a,i)=>same(keys.slice(42+32*keys[at+i],74+32*keys[at+i]),a));
      assert.throws(()=>proveSpliff(s,edited(w,2461+opening.context.length),seed));
      if (action==='prop-fill') {
        assert(opening.covenants[0]);
        assert.throws(()=>proveSpliff(s,w.slice(0,-196),seed));
        assert.throws(()=>proveSpliff(s,edited(w,w.length-196),seed));
        const custom=encodeStatement({...decoded,terms:sha(un64(C.CONE_BASE64))});
        for (const preallocatedReceipt of [true,false]) {
          const p=verifyStage1(custom,{...r,preallocatedReceipt});
          const config=42+p[41]*32;
          assert.equal(p[config+9],preallocatedReceipt?5:6);
          same(instruction(p,preallocatedReceipt?2:1),concat([C.IX_STAGE1],custom));
          const off=42+p[config+16]*32;
          same(p.slice(off,off+32),r.venue);
        }
        same(instruction(sealMatcher(r)),Uint8Array.of(C.IX_SEAL,1));
      }
      continue;
    }
    const p=settlement(s,{...route,initialize:action==='mint',strike:2000000n,maturity:400000000n});
    const signers=['mint','create','cross','cross1'].includes(action)?2:1;
    const ix=instruction(p,signers);
    assert.equal(ix[0],C.IX_SETTLE_BASE+decodeStatement(s).action,action);
    assert.equal(ix.length,action==='mint'?49:['oco0','oco1','dca','cross','cross1','amm','redeem'].includes(action)?33:1);
    if (action==='mint'||action==='redeem') {
      const wrong=decodeStatement(s);wrong.asset=C.ASSET_MINT_B;
      assert.throws(()=>proveSpliff(encodeStatement(wrong),w,seed));
    }
  }
});

function checkPackets(statement,proof,w) {
  const r=Object.fromEntries(['program','blockhash','payer','vault','scratch','receipt','vk','cone',
    'order','feed','nf0','nf1'].map(k=>[k,random(32)]));
  r.venue=w.context.slice(80,112);
  r.newState=w.context.slice(144,176);
  r.scratchLamports=12000000000n;
  const plan=packetPlan(statement,proof,r);
  const all=Object.values(plan).flat();
  assert.equal(all.length,25);
  assert.equal(all.reduce((n,p)=>n+p.length,0),40385);
  assert.equal(Math.max(...all.map(p=>p.length)),4023);
  assert.equal(plan.continueStage1.length,Math.ceil(C.SPLIFF_M/C.STAGE1_ROWS));
  assert.equal(plan.continueStage2.length+1,C.STAGE2_PARTS);
  assert.equal(plan.writes.length,9);
  assert(!('growth' in plan));
  const create=plan.createScratch;
  same(instruction(create,2),concat(le(0),le(r.scratchLamports,8),le(C.SCRATCH_LEN,8),r.program));
  same(create.slice(42,42+96),concat(r.payer,r.scratch,new Uint8Array(32)));
  const keys=(p,index)=>p.slice(42+32*index,74+32*index);
  const accounts=(p,program,expected)=>{
    const config=42+p[41]*32;
    same(keys(p,p[config+8]),program);
    assert.equal(p[config+9],expected.length);
    expected.forEach((key,i)=>same(keys(p,p[config+12+i]),key));
  };
  const system=new Uint8Array(32);
  accounts(create,system,[r.payer,r.scratch]);
  const transfer={...decodeStatement(statement),action:C.ACT_SHIELD_TRANSFER,branch:0,terms:system};
  const base=[r.payer,r.vault,r.receipt,r.scratch,r.nf0,r.nf1,system];
  accounts(settlement(encodeStatement(transfer),r),r.program,[...base,r.feed]);
  accounts(settlement(encodeStatement({...transfer,priceE6:0n,confE6:0n}),r),r.program,base);
  assert.throws(()=>settlement(statement,{...r,venue:undefined}));
  assert.throws(()=>settlement(statement,{...r,initialize:true}));
  assert.throws(()=>settlement(statement,{...r,newState:system}));
  let pos=0;
  for (const p of plan.writes) {
    accounts(p,r.program,[r.payer,r.scratch,system]);
    const ix=instruction(p,pos===0 ? 2 : 1),v=new DataView(ix.buffer);
    assert.deepEqual([...ix.slice(0,2)],[C.IX_WRITE_PAGE,3]);
    assert.equal(v.getUint32(2,true),pos);assert.equal(v.getUint32(6,true),proof.length);
    same(ix.slice(10),proof.subarray(pos,pos+ix.length-10));
    pos+=ix.length-10;
  }
  assert.equal(pos,proof.length);
  same(instruction(plan.seal),Uint8Array.of(C.IX_SEAL));
  same(instruction(plan.stage1),concat([C.IX_STAGE1],statement));
  for (const part of plan.continueStage1) same(instruction(part),Uint8Array.of(C.IX_STAGE1));
  same(instruction(plan.stage2),Uint8Array.of(C.IX_STAGE2));
  for (const part of plan.continueStage2) same(instruction(part),Uint8Array.of(C.IX_STAGE2));
  accounts(plan.settlement,r.program,[r.payer,r.vault,r.receipt,r.scratch,r.nf0,r.nf1,system,r.order,r.feed,r.venue]);
  assert.equal(plan.settlement[3],3); // System, feed and program are read-only
  same(instruction(plan.settlement),concat([C.IX_SETTLE_BASE+C.ACT_FILL_ORDER],r.newState));
  const args={...r,accounts:[{key:r.payer,signer:true,write:true}],data:Uint8Array.of(1)};
  const sig=random(64);same(packet({...args,signatures:[sig]}).slice(-64),sig);
  assert.throws(()=>packet({...args,data:new Uint8Array(4096)}));
  console.log('v1 packets',all.length,'maximum',Math.max(...all.map(x=>x.length)),'bytes including signatures');
}

for (const mode of ['single','nested']) test(mode+' module worker proves and verifies a relay with no seed API',async t=>{
  const url=new URL('spliff-worker.js',import.meta.url);
  const worker=new Worker(new URL('data:text/javascript,'+encodeURIComponent(`
    import {parentPort,Worker} from 'node:worker_threads';
    if (${mode==='nested'}) {
      Object.defineProperty(globalThis,'navigator',{value:{hardwareConcurrency:9}});
      globalThis.Worker=(${ModuleWorker.toString()});
    }
    globalThis.self={postMessage:(x,transfer)=>parentPort.postMessage(x,transfer)};
    await import(${JSON.stringify(url.href)});
    parentPort.on('message',data=>self.onmessage({data}));`)));
  t.after(()=>worker.terminate());
  const [ready]=await once(worker,'message');
  assert(ready.ready,ready.error);
  assert.equal(ready.version,2);
  assert.equal(ready.lanes,mode==='nested'?8:1);
  console.log(mode+' worker setup including Lean vector',ready.setupMs.toFixed(2),'ms');
  const v=V.newVault(),proves=[],checks=[],totals=[];
  const count=mode==='nested'?10:1;
  let bundle;
  for (let id=1;id<=count;id++) {
    const {statement,witness}=V.draftFill(v,policy(v,id%3),V.fixture);
    const start=performance.now();
    worker.postMessage({id,op:'prove',statement,witness},[witness.buffer]);
    const [result]=await once(worker,'message');
    totals.push(performance.now()-start);
    assert(!result.error,result.error);
    assert.equal(result.id,id);
    assert(!('seed' in result) && !('witness' in result));
    proves.push(result.proveMs);checks.push(result.verifyMs);
    bundle=proofRelay(statement,result.proof);
  }
  const median=a=>{
    const b=a.toSorted((x,y)=>x-y);
    return ((b[(count-1)>>1]+b[count>>1])/2).toFixed(2);
  };
  console.log(mode+' worker proofs in ms',proves.map(x=>x.toFixed(2)).join(', '));
  console.log(mode+' medians',median(proves),'ms prove,',median(checks),'ms verify,',median(totals),
    'ms round trip,',proves.filter(x=>x<160).length+'/'+count,'under 160 ms');
  worker.postMessage({id:count+1,op:'relay',bundle});
  assert((await once(worker,'message'))[0].valid);
  const dir=await mkdtemp(join(tmpdir(),'spliff-worker-'));
  t.after(()=>rm(dir,{recursive:true,force:true}));
  const file=join(dir,'worker.smashrelay');
  await writeFile(file,JSON.stringify(bundle));
  assert.match(run('verify-proof-relay',file),/verified/i);
});

test('Offline service worker cache normalizes the scope, query string and fragment',async()=>{
  const events={},scope='https://local.invalid/smashies/',cached=new Set();
  const cache={addAll:urls=>urls.forEach(u=>cached.add(u)),match:async url=>cached.has(url)?url:null};
  const self={registration:{scope},clients:{claim:()=>{}},addEventListener:(event,cb)=>events[event]=cb};
  vm.runInNewContext(await readFile(path('sw.js'),'utf8'),{URL,self,caches:{open:async()=>cache,keys:async()=>[]}});
  await events.install({waitUntil:p=>p});await events.activate({waitUntil:p=>p});
  for (const url of cached) assert((await readFile(path(url.slice(scope.length)))).length>0);
  for (const name of ['','index.html','spliff-worker.js','spliff-lane.js','spliff-cone.js','spliff-field.js','spliff-wire.js']) {
    let reply;
    events.fetch({request:{url:scope+name+'?offline=1#studio',method:'GET'},respondWith:x=>reply=x});
    assert.equal(await reply,scope+(name||'index.html'));
  }
});

test('compareElf accepts emitted bytes with zero padding and detects mismatches',async()=>{
  const elf=await bytes(path('../target/deploy/smashies.so'));
  const header=new Uint8Array(C.PROGRAMDATA);header[0]=3;
  const dump=b=>({result:{value:{executable:false,owner:'BPFLoaderUpgradeab1e11111111111111111111111',
    data:[b64(b),'base64']}}});
  const source=concat(header,elf,new Uint8Array(12));
  assert((await compareElf(elf,dump(source))).matches);
  for (const i of [C.PROGRAMDATA+100,source.length-1]) assert(!(await compareElf(elf,dump(edited(source,i)))).matches);
});

test('Perp fork handles adverse marks, maintenance, expiry and shielded cash',()=>{
  const vault=V.newVault(),anchor=vault.roots.at(-1);
  const obs=(n,price=2000000n)=>({slot:400000000n+n,priceE6:price,confE6:1n});
  for (const side of ['long','short','hedged']) for (const leverage of [1n,5n,20n]) {
    const entry=V.entryPosition(1000000n,2000000n,side,leverage,2000000n);
    const opened=V.draftPerp(vault,null,'open',obs(0n),entry);
    for (const price of [1n,2000000n,10000000000n]) {
      const {equity,back}=payoff(opened.position,opened.market,price);
      assert.equal(equity+back,3000000n);
      assert(equity>=0n && back>=0n);
    }
    if (side==='long') {
      const rollLow=()=>V.draftPerp(vault,opened,'heartbeat',obs(1n,2n));
      // At 1× both remaining equity and gross marked exposure are one atom.
      if (leverage===1n) assert.equal(rollLow().position.cash,1n);
      else assert.throws(rollLow,/maintenance/);
    }
    const roll=V.draftPerp(vault,opened,'heartbeat',obs(60n));
    assert.equal(roll.position.maturity,obs(120n).slot);
    assert.equal(roll.market.reserved,opened.market.reserved);
    assert.throws(()=>V.draftPerp(vault,roll,'expire',obs(120n)));
    assert.throws(()=>V.draftPerp(vault,roll,'heartbeat',obs(121n)));
    for (const [op,slot] of [['close',61n],['expire',121n]]) {
      const cash=V.draftPerp(vault,roll,op,obs(slot));
      assert.equal(cash.out0.asset,0);assert.equal(cash.market.reserved,0n);
      same(cash.out0.pk,ownerPk(unhex(vault.secret)));
      assert.equal(cash.out0.value+cash.market.total,roll.market.total);
    }
  }
  assert.equal(vault.roots.at(-1),anchor);
  const dust={long:1n,short:1n,cash:2n,gain:1n,entryL:10n,entryS:10n,snapL:-1n,snapS:1n};
  assert.equal(payoff(dust,{fundL:-1n,fundS:1n},11n).pnl,-1n);
});

test('Priced transfers reserve the same work for zero, one or two covenants',()=>{
  const cone=parseCone(un64(C.CONE_BASE64)),v=V.newVault();
  const c={cap:10n,minSlot:1n,maxSlot:400000000n,mask:4n,conf:10n,lut:new Uint8Array(32).fill(255),salt:random(32)};
  for (const [left,right] of [[null,null],[c,null],[null,c],[c,c]]) {
    const {statement,witness}=V.draftCovenant(v,left,10n,V.fixture);
    const s=decodeStatement(statement),w=decodeWitness(witness);
    w.covenants=[left,right];
    const {note,sk,idx}=w.right;
    note.pk=ownerPk(sk,right);
    s.nf1=nullifier(sha(w.pool),sk,noteCommit(sha(w.pool),note),idx,true);
    assert(checkWitness(s,w));
    const trace=buildTrace(cone,s,w);
    assert.equal(trace.used,58+3*w.covenants.filter(Boolean).length);
    assert.equal(trace.scheduled,64);
    const unpriced={...s,priceE6:0n,confE6:0n};
    if (left || right) assert.throws(()=>checkWitness(unpriced,w));
    else {
      assert(checkWitness(unpriced,w));
      assert.equal(buildTrace(cone,unpriced,w).scheduled,58);
    }
  }
});

test('Covenant commitment, window impact, maker protection and custom .cone pin',async t=>{
  assert.deepEqual(V.assets,['A','B','YES','NO','AMM-LP','PERP-POS','PERP-LP','PROP-LP']);
  const c={cap:10n,minSlot:1n,maxSlot:400000000n,mask:4n,conf:10n,lut:new Uint8Array(32).fill(255),salt:random(32)};
  const v=V.newVault(),{statement,witness}=V.draftCovenant(v,c,10n,V.fixture);
  const s=decodeStatement(statement);
  same(encodeWitness(decodeWitness(witness)),witness);
  assert(checkWitness(s,decodeWitness(witness)));
  for (const patch of [{cap:9n},{minSlot:400000001n,maxSlot:400000002n},{maxSlot:2n},
    {mask:8n},{conf:0n},{lut:new Uint8Array(32)}]) assert(!permits({...c,...patch},s,10n));
  for (const f of [0n,15n,2n**64n-1n]) for (const q of [0n,25n,2n**64n-1n])
    assert.equal(impact(f,q)+impact(f+q,99n),impact(f,q+99n));
  const quote=age=>propQuote({flow:3n,qty:10n,anchor:5n,skew:3n,heavy:true,price:2000000n,
    conf:100n,stale:20n,age,rate:1n,unitOut:1000000n,unitIn:2000000n});
  assert.equal(quote(25n).spread-quote(2n).spread,460n);
  assert.throws(()=>quote(31n));
  assert(!propRisk(500n,1000n,1200n,1000n,1000n,100n,100n).allowed);
  assert(!propRisk(500n,1000n,1000n,1000n,1020n,120n,100n).allowed);
  const cone=un64(C.CONE_BASE64),dag=parseCone(cone),digest=matcherDigest(cone);
  same(digest,sha(cone));
  const dir=await mkdtemp(join(tmpdir(),'cone-check-'));
  t.after(()=>rm(dir,{recursive:true,force:true}));
  const file=join(dir,'test.cone');
  await writeFile(file,cone);
  assert(run('verify-cone',file).includes(hex(digest)));
  const bad=cone.slice(),first=dag.rows.findIndex(n=>n>0)-1;
  bad[8+first+3]=0;
  assert.throws(()=>matcherDigest(bad));await writeFile(file,bad);reject('verify-cone',file);
});

test('Diversified stealth address and delivery match the Lean files',async t=>{
  const dir=await mkdtemp(join(tmpdir(),'stealth-'));
  t.after(()=>rm(dir,{recursive:true,force:true}));
  const [key,d,m,address,cipher,out,div]=['key','div','m','addr','ct','out','d'].map(f=>join(dir,f));
  const seed=sha([11]),id=sha([12]).slice(0,16),message=sha([13]);
  await Promise.all([writeFile(key,seed),writeFile(d,id),writeFile(m,message)]);
  const a=stealthAddress(seed,id),ct=stealthSeal(a,message);
  assert.equal(a.length,2096);assert.equal(ct.length,3088);
  run('stealth-address',key,d,address);same(a,await bytes(address));
  run('stealth-seal',address,m,cipher);same(ct,await bytes(cipher));
  run('stealth-open',key,cipher,out,div);same(message,await bytes(out));same(id,await bytes(div));
  const opened=stealthOpen(seed,ct);
  same(opened.m,message);same(opened.d,id);
  assert.throws(()=>stealthOpen(edited(seed,0),ct));
  for (const i of [0,2048,3072]) assert.throws(()=>stealthOpen(seed,edited(ct,i)));
  const bad=ct.slice();bad.fill(255,0,4);assert.throws(()=>stealthOpen(seed,bad),/Noncanonical/);
});

test('EpochPIR encrypted batch, rotated adjoint, located 4-ary delivery and local abort',()=>{
  const row=Int32Array.from({length:256},(_,i)=>i+1),secret=row.map(x=>x%7-3);
  const hints=rotatedHints(row,secret);
  for (let k=0;k<256;k++) {
    const expected=row.reduce((s,x,i)=>s+x*secret[(i-k)&255]*(i>=k?1:-1),0);
    assert.equal(hints[k],(expected+P)%P);
  }
  const d=sha(new TextEncoder().encode('epoch'));
  const leaves=Array.from({length:256},(_,i)=>noteCommit(d,{asset:0,value:i+1,
    pk:ownerPk(sha(le(i))),salt:sha(le(256+i))}));
  const tree=merkleTree(leaves),epoch=syncEpoch(leaves);
  const packed=concat(...leaves.map((x,i)=>concat(x,...tree.path(i))));
  assert.equal(packed.length,180224);
  assert.throws(()=>packedEpoch(packed.subarray(1),tree.anchor));
  const imported=packedEpoch(packed,tree.anchor);
  same(imported.retrieve(173,imported.root),leaves[173]);
  const corrupt=packedEpoch(edited(packed,704*173+100),tree.anchor);
  assert.equal(corrupt.retrieve(173,corrupt.root),null);
  const record=concat(leaves[6],...tree.path(6));
  assert.equal(verifyShard(record,7,tree.anchor),null);
  assert.equal(verifyShard(edited(record,32),6,tree.anchor),null);
  same(epoch.root,tree.anchor);
  for (let i=0;i<256;i++) same(epoch.retrieve(i,tree.anchor),leaves[i]);
  assert.throws(()=>epoch.retrieve(1,tree.anchor));
  assert(run('pir-sync','173').includes(hex(leaves[173])));
  const gaps=gapShards([hex(sha([8]))]),server=syncEpoch(gaps);
  same(server.retrieve(0,server.root),gaps[0]);
  assert.equal(server.retrieve(1,server.root,true),null);
  assert.equal(server.retrieve(2,edited(server.root,1)),null);
});
