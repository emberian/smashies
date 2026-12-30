// SPDX-License-Identifier: AGPL-3.0-only
import {test} from 'node:test';
import assert from 'node:assert/strict';
import {execFileSync,spawnSync} from 'node:child_process';
import {mkdtemp,readFile,writeFile,rm} from 'node:fs/promises';
import {linkSync,mkdtempSync,rmSync} from 'node:fs';
import {fileURLToPath} from 'node:url';
import {tmpdir,availableParallelism} from 'node:os';
import {join} from 'node:path';
import {Worker} from 'node:worker_threads';
import {once} from 'node:events';
import vm from 'node:vm';
import * as C from '../src/constants.js';
import {ACTION_SPECS,getActionSpec,covenantBudgetFor,omitRightPathFor} from '../src/action-specs.js';
import {sha,random,hex,unhex,hash,concat,le,un64,b64} from '../src/bytes.js';
import {m61,fpAdd,fpSub,fpMul,mul,matVec,ntt,digits,normOK,sampleLevel9,entropyBytes,
  baseDraw,acceptShift,expNeg192} from '../src/spliff-field.js';
import {matcherDigest,parseCone,buildTrace,evaluateCone,gram,fold,packColumns} from '../src/spliff-cone.js';
import {witnessPrefixBytes,spendBytes,decimalE6,formatE6,regimeIndex,encodeDelegate,decodeStatement,encodeStatement,
  RULE_FLAG_RECURSIVE_CHANGE,RULE_FLAG_ASSET_PRESERVING,checkCovenant,noteDomains,
  permits,checkWitness,noteCommit,decodeWitness,encodeWitness,balanced,merkleTree,pathRoot,ownerPk,nullifier} from '../src/spliff-wire.js';
import {createPool,prepare,verificationKey,proveSpliff,verifySpliff,proofRelay,verifyRelay,offsets,stream,runJob} from '../src/smashies-prover.js';
import {marketRoute,sealMatcher,verifyStage1,packetPlan,compareElf,packet,settlement} from '../src/solana-tx.js';
import * as V from '../ui/vault.js';
import * as D from '../ui/devnet-wallet.js';
import {payoff,impact,propQuote,propRisk,propTransition} from '../src/markets.js';
import {stealthAddress,stealthSeal,stealthOpen,rotatedHints,verifyShard,syncEpoch,packedEpoch,gapShards,recordBytes,packPirReply,unpackPirReply,encodeSwitched,liftSwitched} from '../src/private-sync.js';
import {turboEnabled} from '../wasm/turbo.js';

const webRoot=new URL('../',import.meta.url);
const path=rel=>fileURLToPath(new URL(rel,webRoot));
// Keep the same executable throughout the cross-language checks while Lake relinks.
const cliDir=mkdtempSync(path('../target/node-cli-')),cli=join(cliDir,'smashies-cli');
process.once('exit',()=>rmSync(cliDir,{recursive:true,force:true}));
linkSync(path('../lean/.lake/build/bin/smashies-cli'),cli);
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
    await readFile(path('src/constants.js')));
  run('emit-spliff-artifacts',dir);
  duration('Worker setup (keys and DAG)',prepare);
  same(verificationKey(),await bytes(join(dir,'spliff_vk.bin')));
  same(un64(C.SMSH_BASE64),await bytes(join(dir,'kernel.smsh')));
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
  for (const a of [-(P>>>1),-C.SPLIFF_Z_MAX,-8,-7,0,7,8,C.SPLIFF_Z_MAX,P>>>1,P-1]) {
    const d=digits(a,Math.abs(a)<=C.SPLIFF_Z_MAX?4:8);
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

test('4-ary depth-16 SHA tree, asset conservation, local changes and authenticated restore',async()=>{
  for (const n of [0,32,55,56,64,104,119,120,129,4096]) {
    const b=random(n);same(sha(b),await hash(b));
  }
  const leaves=Array.from({length:257},()=>random(32));
  const tree=merkleTree(leaves);
  for (const i of [0,1,2,3,4,15,16,255,256]) {
    const p=tree.path(i);
    assert.equal(p.length,48);same(pathRoot(leaves[i],i,p),tree.anchor);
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
    assert.equal(spendBytes,2157);
    assert.equal(witness.length,witnessPrefixBytes+192);
    assert.deepEqual(opening.reserves,v.pool.map(BigInt));
    same(opening.context.slice(80,112),venue);
    same(opening.context.slice(144),newState);
    assert.equal(opening.received,V.quote(v,0,opening.sold));
    assert.throws(()=>proveSpliff(statement,edited(witness,witnessPrefixBytes+176)),/reserve/);
    assert.throws(()=>proveSpliff(statement,witness.subarray(0,witnessPrefixBytes+176)));
    assert.throws(()=>proveSpliff(statement,edited(witness,witnessPrefixBytes+112)));
    for (const replacement of [new Uint8Array(32),opening.context.slice(112,144)]) {
      const stale=decodeWitness(witness.slice());
      stale.context.set(replacement,144);
      const altered=encodeStatement({...decodeStatement(statement),domain:sha(stale.pool,stale.context)});
      assert.throws(()=>proveSpliff(altered,encodeWitness(stale)),/funded AMM/);
    }
    const s=decodeStatement(statement);
    assert.equal(s.branch,kind===2?128:branch);
    same(encodeStatement(s),statement);same(encodeWitness(decodeWitness(witness)),witness);
    assert.throws(()=>proveSpliff(statement,edited(witness,witnessPrefixBytes-240)));
  }
});

test('128-column cone trace, Gram, INT8 fold and Bin1 against scalar dot products',()=>{
  const v=V.newVault(),{statement,witness}=V.draftFill(v,policy(v),V.fixture);
  const cone=parseCone(un64(C.SMSH_BASE64));
  const weights=Int8Array.from(stream(Uint8Array.of(8),K*TAU),x=>x%255-127);
  const {g,z,trace}=duration('Full cone + Gram + fold',()=>{
    const trace=buildTrace(cone,decodeStatement(statement),decodeWitness(witness));
    return {g:gram(trace.v,trace.scheduled),z:fold(trace.w,weights,trace.scheduled),trace};
  });
  assert.equal(trace.used,72);
  assert.equal(trace.scheduled,78);
  assert.deepEqual(evaluateCone(cone,trace.w,trace.used),trace.v);
  assert.deepEqual(g,gram(trace.v));
  assert.deepEqual(z,fold(trace.w,weights));
  const bit=(v,i,j)=>(v[j>>>5][i]>>>(j&31))&1;
  for (const rows of [trace.w,trace.v]) for (let i=0;i<rows.length;i++) {
    const used=Math.max(0,Math.min(32,trace.used-32*i));
    assert(rows[i].every(x=>x<2**used));
  }
  for (let i=0;i<K;i++) for (const j of [0,31,32,63,64,95,96,127,i]) {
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

test('All four column words contribute through the signed fold endpoints',()=>{
  assert.equal(K,128);
  const rows=Array.from({length:K>>>5},()=>new Uint32Array(M).fill(0xffffffff));
  const alpha=Int8Array.from({length:K*TAU},(_,i)=>i%2?-127:127);
  for (const scheduled of [0,32,65,97,K]) {
    const z=fold(rows,alpha,scheduled);
    assert(z.every((x,i)=>x===scheduled*alpha[i%TAU]));
  }
  const path=Array.from({length:C.SPLIFF_TREE_DEPTH*3},(_,i)=>sha([i]));
  assert.notDeepEqual(pathRoot(sha([9]),0xffffffff,path),pathRoot(sha([9]),0x7fffffff,path));
  assert.throws(()=>pathRoot(sha([9]),2**32,path));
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
  const workers=Math.min(8,Math.max(2,availableParallelism()-1));
  const pool=createPool(workers);
  try {
    await pool.ready;
    const start=performance.now();
    const first=await pool.prove(s,w,seed);
    console.log(workers+'-worker first prove after key setup',(performance.now()-start).toFixed(2),'ms');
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

test('Outer commitment, rounds, post evaluations and leaf match the Lean Limit vector',()=>{
  const statement=un64(C.TEST_STATEMENT);
  const proof=proveSpliff(statement,un64(C.TEST_WITNESS),un64(C.TEST_SEED));
  const {u3,outer,post,leaf0,seedOff,zOff}=offsets;
  for (const [start,end,digest] of [
    [u3,outer,'d12aa2d2a2a29901655911566b1fe5ba5baa108fba967f12f575fe7021c3c8be'],
    [outer,post,'6d403fac84546f8f10b1ca8c82670897d8f6644e8e2a67f092d22292dca3e654'],
    [post,leaf0,'2d674e979be89c6fbd26072f71954bc92ddc13212fed31a2303929da325791c4'],
    [leaf0,seedOff,'291b58c1a4fb55998381cb4ec7e3d1c7e59c640bce88e0cae51560f8ba03d0e5']
  ]) assert.equal(hex(sha(proof.subarray(start,end))),digest);
  assert.equal(hex(proof.subarray(seedOff,zOff)),'81805e2b1ea8606f312ba98a84d28a265b71475245c6b16ed21f787a67662bc6');
  assert(verifySpliff(statement,proof));
  for (let pos=outer;pos<leaf0;pos+=8) {
    const bad=proof.slice();
    bad.set(le(P61,8),pos);
    assert(!verifySpliff(statement,bad),'Noncanonical cubic limb at '+pos);
  }
});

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
  assert.equal(local.length,40520);
  assert.equal(hex(sha(local)),'32ea7081a978e3e5765c19503ba46913c48cc1c35ffb7452a54d95c0dbc10246');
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
    ['proof',edited(js,offsets.u3)],['proof',edited(js,offsets.outer)],['proof',edited(js,offsets.post)],
    ['proof',edited(js,offsets.mask)],['proof',edited(js,offsets.pair)],
    ['statement',edited(statement,C.S_PRICE)],['proof',concat(js,[0])]]) {
    const candidate={...exported,[key]:hex(mutated)};
    assert(!verifyRelay(candidate));
    await writeFile(relay,JSON.stringify(candidate));
    reject('verify-proof-relay',relay);
  }
  assert(!verifyRelay({...exported,witness:''}));
  assert(!verifyRelay({...exported,version:2}));
  same(js.slice(0,5),concat(le(C.SPLIFF_PROOF_MAGIC_U32),[0]));
  same(statement.slice(0,5),js.slice(0,5));
  assert.throws(()=>decodeStatement(edited(statement,4)));
  assert.equal(C.WIRE_SIZE,40520);
  assert.deepEqual(Object.values(offsets),[8,6952,13896,14616,14664,14688,21632,22208,22280,29224,29256]);
  for (const off of [offsets.u1,offsets.u2,offsets.u3,offsets.leaf0]) {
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

test('All action flags and exceptional covenant and path schedules',()=>{
  assert(Object.isFrozen(ACTION_SPECS));
  const template=decodeStatement(un64(C.TEST_STATEMENT));
  for (const m of ACTION_SPECS) {
    assert(Object.isFrozen(m) && Object.isFrozen(m.allowedBranches) && Object.isFrozen(m.contexts));
    assert.equal(getActionSpec(m.id),m);
    const s={...template,action:m.id,amountIn:BigInt(m.publicAmountIn),amountOut:BigInt(m.publicAmountOut)};
    for (const branch of [0,1,2,127,128,129,255]) {
      const encode=()=>encodeStatement({...s,branch});
      if (m.allowedBranches.includes(branch)) assert.equal(decodeStatement(encode()).branch,branch);
      else assert.throws(encode);
    }
    assert.throws(()=>encodeStatement({...s,amountIn:1n-s.amountIn}));
    assert.throws(()=>encodeStatement({...s,amountOut:1n-s.amountOut}));
    if (m.requiresPositivePrice) assert.throws(()=>encodeStatement({...s,priceE6:0n}));
    if (m.requiresPolicyCommit) assert.throws(()=>encodeStatement({...s,terms:new Uint8Array(32)}));
  }
  for (const action of [0,ACTION_SPECS.length+1,255]) assert.throws(()=>encodeStatement({...template,action}));
  const withdraw={action:C.ACT_SHIELD_WITHDRAW};
  assert.equal(covenantBudgetFor(withdraw,72),1);
  assert.equal(covenantBudgetFor(withdraw,32),2);
  const prop={action:C.ACT_PROP_AMM,asset:0,branch:0};
  assert.equal(covenantBudgetFor(prop),0);
  assert(!omitRightPathFor(prop));
  for (const trade of [{...prop,branch:1},{...prop,asset:C.ASSET_PROP_LP}]) {
    assert.equal(covenantBudgetFor(trade),2);
    assert(omitRightPathFor(trade));
  }
});

test('Crossed orders retain the order branch and use the market curve at column 3',async t=>{
  const dir=await mkdtemp(join(tmpdir(),'spliff-cross-'));
  t.after(()=>rm(dir,{recursive:true,force:true}));
  for (const [name,branch] of [['cross-mini-prop',0],['cross-mini-prop-dca',128]]) {
    run('fixture-spliff',dir,name);
    const [s,w,k,p]=await Promise.all(['statement','witness','seed','proof'].map(x=>bytes(join(dir,x+'.bin'))));
    const statement=decodeStatement(s),opening=decodeWitness(w);
    assert.equal(statement.action,C.ACT_CROSS_MINI_PROP);
    assert.equal(statement.branch,branch);
    assert(omitRightPathFor(statement));
    assert.notEqual(opening.terms.allow,hex(opening.tail.subarray(152,184)));
    same(encodeWitness(opening),w);
    same(proveSpliff(s,w,k),p);
    assert(verifySpliff(s,p));
    assert.throws(()=>checkWitness({...statement,branch:128-branch},opening));
  }
});

test('External router and delegated refund contexts match the Lean prover',async t=>{
  const dir=await mkdtemp(join(tmpdir(),'spliff-orders-'));
  t.after(()=>rm(dir,{recursive:true,force:true}));
  for (const name of ['external','create-delegated','cancel-delegated']) {
    run('fixture-spliff',dir,name);
    const [s,w,k,p]=await Promise.all(['statement','witness','seed','proof'].map(x=>bytes(join(dir,x+'.bin'))));
    same(proveSpliff(s,w,k),p);
    const opening=decodeWitness(w),ctx=opening.context;
    same(encodeWitness(opening),w);
    const r=Object.fromEntries(['payer','blockhash','receipt','scratch','nf0','nf1','feed','authority','token',
      'sellReserve','buyReserve','sellDestination','buyInventory'].map(x=>[x,random(32)]));
    Object.assign(r,{program:opening.pool.slice(0,32),vault:opening.pool.slice(32),order:ctx.slice(0,32),
      orderContext:ctx,capability:sha(sha(opening.pool),[18]),lotSalt:opening.right.note.salt,routerData:Uint8Array.of(1)});
    const ix=instruction(settlement(s,r),name==='create-delegated'?2:1);
    if (name==='external') {
      same(ctx.slice(176,178),Uint8Array.of(9,6));
      same(ix,concat([C.IX_FILL_EXTERNAL_DEX],ctx.slice(144),r.lotSalt,r.routerData));
      assert.throws(()=>settlement(s,{...r,lotSalt:random(32)}),/Lot mismatch/);
      for (const offset of [112,144,152,160,168,176,178]) {
        const context=edited(ctx,offset);
        if (offset===176) context[offset]=19;
        assert.throws(()=>checkWitness({...decodeStatement(s),domain:sha(opening.pool,context)},{...opening,context}));
      }
    } else if (name==='create-delegated') same(ix,concat([C.IX_SETTLE_BASE+4],ctx.slice(32)));
    else {
      same(ix,concat([C.IX_DELEGATED_CANCEL],r.capability));
      assert.throws(()=>settlement(s,{...r,capability:random(32)}),/capability/);
    }
  }
});

test('Other cash, order, cross and venue fixtures reproduce Lean bytes and fit settlement packets',async t=>{
  const dir=await mkdtemp(join(tmpdir(),'spliff-actions-'));
  t.after(()=>rm(dir,{recursive:true,force:true}));
  const route=Object.fromEntries(['program','blockhash','payer','vault','receipt','scratch','nf0','nf1',
    'wallet','reserve','mint','authority','token','order','feed','payer2','receipt2','scratch2',
    'nf20','nf21','order2','lot','venue','newState'].map(k=>[k,random(32)]));
  const cone=parseCone(un64(C.SMSH_BASE64));
  const scheduledByAction=[0,118,118,118,116,78,117,118,118,117,118,79,81,81,81];
  const propSchedule={'prop-mint':117,'prop-fill':80,'prop-redeem':78};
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
      const r={...route,...marketRoute(s,opening.context),vk:random(32),smsh:random(32),scratchLamports:D.solanaRentExemptLamports(C.SCRATCH_LEN)};
      const plan=packetPlan(s,proof,r);
      assert.equal(Object.values(plan).flat().length,27);
      const open=decoded.action===C.ACT_PERP_OPEN;
      const ix=instruction(plan.settlement,r.initialize||open?2:1);
      same(ix,concat([C.IX_SETTLE_BASE+decoded.action],r.newState,open?r.beneficiary:[],
        r.lease?le(r.nextMaturity,8):[],r.initialize&&r.propConfig?r.propConfig:[]));
      const keys=plan.settlement,at=54+keys[41]*32;
      const accounts=[r.payer,r.vault,r.receipt,r.scratch,r.nf0,r.nf1,new Uint8Array(32),r.venue,r.feed];
      if (r.lease) accounts.push(r.lease);
      assert.equal(keys[at-3],accounts.length);
      accounts.forEach((a,i)=>same(keys.slice(42+32*keys[at+i],74+32*keys[at+i]),a));
      assert.throws(()=>proveSpliff(s,edited(w,witnessPrefixBytes+opening.context.length),seed));
      if (action==='prop-redeem') {
        const ticket=random(32);
        same(instruction(settlement(s,{...r,ticket,exit:'request'})),concat([C.IX_REQUEST_EXIT],r.newState));
        same(instruction(settlement(s,{...r,ticket,exit:'force',age:1})),concat([C.IX_FORCE_EXIT],r.newState,le(1,8)));
      }
      if (action==='prop-mint') {
        // A second mint authenticates both inventory states, even on the
        // two-input branch. Keep the same contribution and LP share ratio.
        const next=decodeWitness(w.slice());
        next.tail.set(concat(le(10000,8),le(20000,8),le(10000,8),le(40000000000n,16)));
        next.context.set(sha(propTransition(decoded,next).messages[0]),32);
        next.context.set(sha(propTransition(decoded,next).messages[1]),64);
        const repeat={...decoded,domain:sha(next.pool,next.context)};
        assert(checkWitness(repeat,next));
        assert.equal(buildTrace(cone,repeat,next).used,120);
      }
      if (action==='prop-fill') {
        assert(opening.covenants[0]);
        same(w.slice(-196,-192),new TextEncoder().encode('RULE'));
        assert.throws(()=>proveSpliff(s,w.slice(0,-196),seed));
        assert.throws(()=>proveSpliff(s,edited(w,w.length-196),seed));
        const custom=encodeStatement({...decoded,terms:sha(un64(C.SMSH_BASE64))});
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
  const r=Object.fromEntries(['program','blockhash','payer','vault','scratch','receipt','vk','smsh',
    'order','feed','nf0','nf1'].map(k=>[k,random(32)]));
  r.venue=w.context.slice(80,112);
  r.newState=w.context.slice(144,176);
  r.scratchLamports=D.solanaRentExemptLamports(C.SCRATCH_LEN);
  const plan=packetPlan(statement,proof,r);
  const all=Object.values(plan).flat();
  assert.equal(all.length,27);
  assert.equal(all.reduce((n,p)=>n+p.length,0),48495);
  assert.equal(Math.max(...all.map(p=>p.length)),4023);
  assert.equal(plan.continueStage1.length,Math.ceil(C.SPLIFF_M/C.STAGE1_ROWS));
  assert.equal(plan.continueStage2.length+1,C.STAGE2_PARTS);
  assert.equal(plan.writes.length,11);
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
  const url=new URL('../src/spliff-worker.js',import.meta.url);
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
  assert(!('version' in ready));
  assert.equal(ready.workers,mode==='nested'?8:1);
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
  assert(cached.has(scope+'ui/devnet-wallet.js'));
  assert(cached.has(scope+'src/action-specs.js'));
  for (const name of ['','index.html','src/spliff-worker.js','src/spliff-task.js','src/spliff-cone.js','src/spliff-field.js','src/spliff-wire.js']) {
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

test('Recursive change stays bound to the same key and asset, including at the cap',()=>{
  const c={cap:250n,minSlot:1n,maxSlot:400000000n,mask:4n|RULE_FLAG_RECURSIVE_CHANGE|RULE_FLAG_ASSET_PRESERVING,
    conf:10n,lut:new Uint8Array(32).fill(255),salt:random(32)};
  const v=V.newVault(),draft=amount=>V.draftCovenant(v,c,10000n,V.fixture,amount);
  const {statement,witness}=draft(200n),s=decodeStatement(statement),w=decodeWitness(witness);
  assert.equal(w.covenants[0].mask,c.mask);
  assert(checkWitness(s,w));
  assert.equal(w.out1.value,9800n);
  same(w.left.note.pk,w.out1.pk);
  assert.doesNotThrow(()=>draft(250n));
  assert.throws(()=>draft(251n),/Covenant refused/);
  const spend=(change,stmt=s,rule=c,n=w.left.note)=>checkCovenant(rule,stmt,n,w.out0,change);
  assert(!spend({...w.out1,asset:1}));
  assert(!spend({...w.out1,pk:w.out0.pk}));
  assert(!spend(w.out1,s,{...c,mask:4n}));
  assert(!spend(w.out1,{...s,amountOut:1n,action:3},{...c,mask:c.mask|8n}));
  assert(!spend(w.out1,{...s,action:30}));
  assert(!checkCovenant(c,s,w.left.note,{...w.out0,asset:8},w.out1));
  const max=(1n<<64n)-1n;
  assert(spend({...w.out1,value:max},s,c,{...w.left.note,value:max}));
  assert(spend({...w.out1,value:0n},s,c,{...w.left.note,value:250n}));
  assert(!spend({...w.out1,value:0n,pk:w.out0.pk},s,c,{...w.left.note,value:250n}));
  for (const patch of [{pk:w.out0.pk},{value:9749n}]) {
    const out1={...w.out1,...patch},out0={...w.out0,value:10000n-out1.value},d=sha(w.pool);
    assert.throws(()=>checkWitness({...s,cm0:noteCommit(d,out0),cm1:noteCommit(d,out1)},
      {...w,out0,out1}),/Covenant refused/);
  }
});

function treasuryInput(tree,idx,note,sk) {
  const siblings=tree.path(idx),path=[];
  for (let level=0;level<C.SPLIFF_TREE_DEPTH;level++) {
    const quad=siblings.slice(3*level,3*level+3);
    quad.splice((idx>>>(2*level))&3,0,new Uint8Array(32));
    path.push(quad);
  }
  return {note,sk,idx,path};
}

test('Two funded treasury inputs cannot count the same change twice',()=>{
  const c={cap:250n,minSlot:1n,maxSlot:400000000n,mask:4n|RULE_FLAG_RECURSIVE_CHANGE,
    conf:10n,lut:new Uint8Array(32).fill(255),salt:random(32)};
  const draft=V.draftCovenant(V.newVault(),c,10000n,V.fixture,200n);
  const w=decodeWitness(draft.witness),s=decodeStatement(draft.statement),d=sha(w.pool);
  const {note,sk}=w.left,other={...note,salt:random(32)};
  const leaves=[noteCommit(d,note),noteCommit(d,other)],tree=merkleTree(leaves);
  const left=treasuryInput(tree,0,note,sk),right=treasuryInput(tree,1,other,sk);
  const pay=value=>{
    const out0={...w.out0,value},out1={...w.out1,value:20000n-value};
    return checkWitness({...s,anchor:tree.anchor,nf0:nullifier(d,sk,leaves[0],0,false),
      nf1:nullifier(d,sk,leaves[1],1,false),cm0:noteCommit(d,out0),cm1:noteCommit(d,out1)},
      {...w,left,right,out0,out1,covenants:[c,c]});
  };
  assert(pay(500n));
  assert.throws(()=>pay(501n),/Insufficient combined change/);
});

test('A second checked transfer spends the previous treasury change on the right',async t=>{
  const c={cap:250n,minSlot:1n,maxSlot:400000000n,mask:4n|RULE_FLAG_RECURSIVE_CHANGE|RULE_FLAG_ASSET_PRESERVING,
    conf:10n,lut:new Uint8Array(32).fill(255),salt:random(32)};
  const first=V.draftCovenant(V.newVault(),c,10000n,V.fixture,200n);
  const w=decodeWitness(first.witness),s=decodeStatement(first.statement),d=sha(w.pool);
  const idx=first.leaves.length-1,tree=merkleTree(first.leaves);
  const right=treasuryInput(tree,idx,w.out1,w.left.sk);
  const left={...w.right,note:{...w.right.note,salt:random(32)}};
  const out0={...w.out0,value:250n,salt:random(32)},out1={...right.note,value:9550n,salt:random(32)};
  const next={...w,left,right,out0,out1,covenants:[null,c],sold:250n,received:250n};
  const nextS={...s,anchor:tree.anchor,nf0:nullifier(d,left.sk,noteCommit(d,left.note),left.idx,true),
    nf1:nullifier(d,right.sk,s.cm1,idx,false),cm0:noteCommit(d,out0),cm1:noteCommit(d,out1)};
  assert(checkWitness(nextS,next));
  assert.equal(s.amountOut+nextS.amountOut,0n);
  const dir=await mkdtemp(join(tmpdir(),'treasury-'));
  t.after(()=>rm(dir,{recursive:true,force:true}));
  const statement=encodeStatement(nextS),witness=encodeWitness(next);
  const stmt=join(dir,'statement'),input=join(dir,'witness'),proof=join(dir,'proof');
  await writeFile(stmt,statement);await writeFile(input,witness);
  run('prove-spliff',input,stmt,proof);
  assert(verifySpliff(statement,await bytes(proof)));
  await writeFile(stmt,first.statement);await writeFile(proof,proveSpliff(first.statement,first.witness));
  assert.match(run('verify-spliff',stmt,proof),/verified/i);
});

test('Registered venue LP notes bind the venue even when the matcher digest is shared',()=>{
  const pool=random(64),context=random(160);
  const s={action:C.ACT_PROP_AMM,asset:0,branch:0};
  const minted=noteDomains(s,{pool,context});
  same(minted.left,sha(pool));
  const burn={...s,asset:C.ASSET_PROP_LP};
  same(minted.out0,noteDomains(burn,{pool,context}).left);
  context[0]^=1;
  assert.notDeepEqual(minted.out0,noteDomains(burn,{pool,context}).left);
  context.fill(0,120,152);
  same(noteDomains(burn,{pool,context}).left,sha(pool));
});

test('Priced transfers reserve the same work for zero, one or two covenants',()=>{
  const cone=parseCone(un64(C.SMSH_BASE64)),v=V.newVault();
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
    assert.equal(trace.used,112+3*w.covenants.filter(Boolean).length);
    assert.equal(trace.scheduled,118);
    const unpriced={...s,priceE6:0n,confE6:0n};
    if (left || right) assert.throws(()=>checkWitness(unpriced,w));
    else {
      assert(checkWitness(unpriced,w));
      assert.equal(buildTrace(cone,unpriced,w).scheduled,112);
    }
  }
});

test('Covenant commitment, window impact, maker protection and custom .smsh pin',async t=>{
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
  const cone=un64(C.SMSH_BASE64),dag=parseCone(cone),digest=matcherDigest(cone);
  same(digest,sha(cone));
  const dir=await mkdtemp(join(tmpdir(),'cone-check-'));
  t.after(()=>rm(dir,{recursive:true,force:true}));
  const file=join(dir,'test.smsh');
  await writeFile(file,cone);
  assert(run('verify-smsh',file).includes(hex(digest)));
  const compiler=path('../lean/.lake/build/bin/smashc');
  for (const target of ['kernel','prop-curve','dark-batch-auction','risk-cone-margin']) {
    const output=execFileSync(compiler,['compile',target,'-o',file],{encoding:'utf8'});
    const program=await bytes(file);
    assert(output.includes('sha256='+hex(matcherDigest(program))));
    if (target==='kernel') same(program,cone);
    else assert.notEqual(program.length,cone.length);
  }
  const bad=cone.slice(),first=dag.rows.findIndex(n=>n>0)-1;
  const index=new DataView(cone.buffer,cone.byteOffset,cone.length);
  bad[index.getUint32(8+first*4,true)+3]=0;
  for (const byte of [0,4,6,8,12,8+4*C.SPLIFF_M]) {
    const corrupt=cone.slice();corrupt[byte]^=1;
    assert.throws(()=>matcherDigest(corrupt));
  }
  assert.throws(()=>matcherDigest(bad));await writeFile(file,bad);reject('verify-smsh',file);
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

test('EpochPIR ten-bit cells, wraparound, framing and hint precision',()=>{
  const p=BigInt(P);
  const centers=Int32Array.from({length:recordBytes},(_,i)=>Number((BigInt(i%1024)*p+512n)/1024n));
  const reply=packPirReply(centers);
  assert.equal(reply.length,1965);
  assert.equal(hex(reply.subarray(0,10)),'4550515200000420c000');
  assert.deepEqual(unpackPirReply(reply),centers);
  assert.throws(()=>unpackPirReply(reply.subarray(1)));
  assert.throws(()=>unpackPirReply(edited(reply,4)));
  assert.throws(()=>unpackPirReply(concat(reply,[0])));
  for (const bits of [10,14,19]) {
    const levels=1n<<BigInt(bits);
    const cells=[0n,1n,levels/2n-1n,levels/2n,levels-2n,levels-1n];
    const edge=Int32Array.from(cells.flatMap(i=>{
      const x=Number(((2n*i+1n)*p)/(2n*levels));
      return [0,x,x+1,P-1];
    }));
    const packed=encodeSwitched(edge,bits),lifted=liftSwitched(packed,bits);
    for (const [i,x] of edge.entries()) {
      const y=((levels*BigInt(x)+p/2n)/p)%levels;
      assert.equal(lifted[i],Number((p*y+levels/2n)/levels));
    }
    edge[0]=P;
    assert.throws(()=>encodeSwitched(edge,bits));
  }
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
  assert.equal(recordBytes,1568);
  assert.equal(packed.length,401408);
  assert.throws(()=>packedEpoch(packed.subarray(1),tree.anchor));
  const imported=packedEpoch(packed,tree.anchor);
  same(imported.retrieve(173,imported.root),leaves[173]);
  const corrupt=packedEpoch(edited(packed,recordBytes*173+100),tree.anchor);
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

test('Compact scratch ABI and measured virtual-wire frontier',()=>{
  assert.equal(C.WORKSPACE_LEN,2048);
  assert.equal(C.SCRATCH_LEN,42664);
  const cost=D.solanaRentExemptLamports(C.SCRATCH_LEN);
  assert.equal(cost,297832320n);
  assert.equal((Number(cost)/1e9).toFixed(4),'0.2978');
  assert.equal(C.SCRATCH_LEN,C.SCRATCH_HEADER_LEN+C.WIRE_SIZE+C.WORKSPACE_LEN);
  assert(382n*cost<10n*D.solanaRentExemptLamports(1638680));
  const {rows,wires}=parseCone(un64(C.SMSH_BASE64)),live=new Set();
  let peak=0;
  for (let i=M-1;i>=0;i--) {
    live.delete(i);
    for (let j=rows[i];j<rows[i+1];j++) {
      if (wires[j]>=M && wires[j]!==65535) live.add(wires[j]-M);
    }
    peak=Math.max(peak,live.size);
    if ([0,27648,29840,30869,32651].includes(i)) assert.equal(live.size,0);
  }
  assert.equal(peak,1856);
});

test('SMDR v1 delivery, optional Inbox envelope, URL fragment and rejection',()=>{
  const address=stealthAddress(sha([6]),new Uint8Array(16));
  const payload=D.sealDrop(address,sha([7]),new Uint8Array(48));
  const frame=D.encodeSmashdrop(payload);
  assert.equal(hex(frame.slice(0,12)),'534d445201020100400c0000');
  assert.equal(hex(sha(frame)),'c9665f3f6d4f608408f2dfa23287d95d59dab006e38858a4c04c690556a0212c');
  for (const inboxMemo48 of [null,payload.inboxMemo48]) {
    const drop={...payload,inboxMemo48};
    const url=D.encodeSmashdropLink(drop,'https://local.invalid/studio/?private=1#vault');
    assert.match(url,/^https:\/\/local\.invalid\/studio\/#smashdrop=[A-Za-z0-9_-]+$/);
    assert.deepEqual(D.decodeSmashdropLink(url),drop);
    assert.equal(D.encodeSmashdropLink(drop),'smashies://drop?data='+url.split('=')[1]);
    assert.deepEqual(D.decodeSmashdropLink(D.encodeSmashdropLink(drop)),drop);
    assert.throws(()=>D.decodeSmashdropLink(url+'='));
    assert.throws(()=>D.decodeSmashdropLink(url.slice(0,-1)));
    const last=url.endsWith('A')?'B':'A';
    assert.throws(()=>D.decodeSmashdropLink(url.slice(0,-1)+last),/checksum/);
  }
  for (const i of [0,4,5,6,7,8,12,3099,3111,3155]) assert.throws(()=>D.decodeSmashdrop(edited(frame,i)));
  assert.throws(()=>D.encodeSmashdrop({...payload,inboxMemo48:new Uint8Array(47)}));
  const malformed=frame.slice();
  malformed.set(le(C.P_LS),12);
  malformed.set(sha(malformed.slice(0,-8)).slice(0,8),3148);
  assert.throws(()=>D.decodeSmashdrop(malformed),/Noncanonical/);
});

function paymentFixture() {
  const vault={secret:hex(sha([40]))},salt=sha([41]),sk=unhex(vault.secret);
  const program=sha([42]),address=sha([43]),asset=0,value='5000000';
  const cm=noteCommit(sha(program,address),{asset,value,salt,pk:ownerPk(sk)});
  const tree=merkleTree([sha([44]),cm]);
  const opening={program:D.base58(program),vault:D.base58(address),index:1,asset,value,
    siblings:tree.path(1).map(hex),anchor:hex(tree.anchor)};
  const payload=D.sealDrop(stealthAddress(D.viewingKey(vault),sha([45]).slice(0,16)),salt);
  const link=D.encodeSmashdropLink(payload);
  return {vault,link,opening,payload,program,address,cm};
}
test('A delivery needs the right vault and authenticated note path before a withdrawal',()=>{
  const {vault,link,opening,payload,cm}=paymentFixture();
  const synced=structuredClone(vault);
  assert.throws(()=>D.rememberOpening(synced,{...opening,cm:hex(sha([99]))}),/path/);
  D.rememberOpening(synced,{...opening,cm:hex(cm)});
  same(D.openDelivery(synced,D.claimSmashdrop(synced,link)).cm,cm);
  assert.deepEqual(synced.pendingPayments,{});
  assert.throws(()=>D.claimSmashdrop({secret:hex(sha([7]))},link),/rejected/);
  assert.throws(()=>D.claimSmashdrop(vault,D.encodeSmashdropLink({
    ...payload,ciphertext:edited(payload.ciphertext,3072)})),/rejected/);
  const record=D.claimSmashdrop(vault,link);
  assert.throws(()=>D.openDelivery(vault,record),/opening/);
  for (const change of [{index:0},{asset:1},{value:'5000001'},{anchor:hex(sha([99]))}])
    assert.throws(()=>D.claimSmashdrop(vault,link,{...opening,...change}),/path/);
  assert.equal(record.cm,undefined);
  assert.equal(D.claimSmashdrop(vault,link,opening),record);
  assert.equal(vault.deliveries.length,1);
  same(D.openDelivery(vault,record).cm,cm);
  const quote={recipientAta:D.base58(sha([1])),relayerFeeAta:D.base58(sha([2])),fee:55n};
  assert.throws(()=>D.draftWithdrawal(vault,record,{...quote,fee:5000000n}),/fee/);
  const {statement,witness}=D.draftWithdrawal(vault,record,quote);
  const w=decodeWitness(witness),s=decodeStatement(statement);
  same(w.context,concat(sha([1]),sha([2]),le(55n,8)));
  assert.equal(s.amountOut,5000000n);
  assert(checkWitness(s,w));
  assert(verifySpliff(statement,proveSpliff(statement,witness,un64(C.TEST_SEED))));
});

test('Injected wallets, zero-balance RPC and non-exportable Ed25519 scratch signing',async()=>{
  // Independently derived with solana find-program-derived-address.
  assert.equal(D.base58(D.programAddress(sha([42]),'smash-va',sha([43]))),
    'BAd9qj3CC6t2Eqj5HAChG3y6NqwojjyBU3NyL6qWdHbc');
  assert.equal(D.base58(D.programAddress(sha([42]),'spl-rcpt',sha([65]),sha([66]))),
    'FDdLuUxkEWVTewWXT1jmYAzee3FzmZyUQPxEyt7shAaW');
  const pair=await D.scratchKeypair(),pub=D.base58(pair.publicKey);
  same(D.publicKey(pub),pair.publicKey);
  same(D.publicKey('1'.repeat(32)),new Uint8Array(32));
  assert.throws(()=>D.publicKey('1'.repeat(33)));
  assert.throws(()=>D.solanaRpc('http://untrusted.invalid'));
  const message=concat(le(C.VERSION),sha([90]),sha([91]));
  const sig=await pair.sign(message);
  same(await pair.sign(message),sig);
  const key=await crypto.subtle.importKey('raw',pair.publicKey,'Ed25519',false,['verify']);
  assert(await crypto.subtle.verify('Ed25519',key,sig,message));
  assert(!await crypto.subtle.verify('Ed25519',key,sig,edited(message,0)));
  let disconnected=0;
  const adapter={publicKey:pub,connect:async()=>({publicKey:pub}),disconnect:()=>disconnected++};
  for (const host of [{phantom:{solana:adapter}},{solflare:adapter},{backpack:adapter},{solana:adapter}]) {
    const wallet=await D.connectInjectedWallet('',host);
    assert.equal(wallet.address,pub);
    assert.equal(await D.walletBalance(wallet,async()=>({value:0})),0n);
    await D.disconnectWallet(wallet);
  }
  assert.equal(disconnected,4);
});

test('Devnet RPC simulation verifies 27 v1 signatures, distinct continuations and proof-only handoff',async t=>{
  const {vault,link,opening,program,address}=paymentFixture();
  const record=D.claimSmashdrop(vault,link,opening);
  const payer=await D.scratchKeypair(),pub=D.base58(payer.publicKey);
  const provider={publicKey:pub,connect:async()=>({publicKey:pub}),signAllTransactions:async txs=>{
    for (const tx of txs) tx.signatures[0]=await payer.sign(tx.message.serialize());
    return txs;
  }};
  const wallet=await D.connectInjectedWallet('Phantom',{phantom:{solana:provider}});
  const {statement,witness}=D.draftWithdrawal(vault,record,{payer:pub});
  const proof=proveSpliff(statement,witness,un64(C.TEST_SEED));
  const route={program:opening.program,vault:opening.vault,smsh:D.base58(sha([61])),
    vk:D.base58(sha([62])),wallet:D.base58(sha([63]))};
  const data=new Uint8Array(C.V_HISTORY+32*C.SPLIFF_ROOT_HISTORY);
  data.set(Buffer.from('SPLFVLT1'));
  data.set(D.programAddress(program,'smash-va',address),8);
  data.set(sha([64]),160);data.set(sha([65]),72);
  data.set(unhex(opening.anchor),C.V_HISTORY);
  const token=new Uint8Array(165);
  token.set(sha([64]));token.set(payer.publicKey,32);token[108]=1;
  const account=(a,owner=route.program)=>({owner,executable:false,data:[b64(a),'base64']});
  const page=kind=>{
    const b=new Uint8Array(96);
    b.set(Buffer.from('SPLFPAG1'));b[48]=kind;b[56]=1;
    return account(b);
  };
  const signatures=new Set(),events=[];
  let block=0,confirmed=0,relayCount=0,failNext=false,sponsored;
  const original=globalThis.fetch;
  t.after(()=>{globalThis.fetch=original;});
  globalThis.fetch=async(url,options)=>{
    assert.equal(options.credentials,'omit');assert.equal(options.redirect,'error');
    const body=JSON.parse(options.body);
    if (url.pathname==='/relay') {
      relayCount++;
      const expected=sponsored??{statement,proof};
      assert.deepEqual(body,proofRelay(expected.statement,expected.proof));
      return Response.json({id:hex(sha(expected.statement,expected.proof))},{status:202});
    }
    const {method,params,id}=body;
    const rpc=result=>Response.json({result,id,jsonrpc:'2.0'});
    switch (method) {
      case 'getGenesisHash': return rpc('EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG');
      case 'getMinimumBalanceForRentExemption': return rpc(params[0]*2000+256000);
      case 'getBalance': return rpc({value:5000000000});
      case 'getMultipleAccounts': {
        const ata=account(token,'TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA');
        return rpc({value:[{executable:true},account(data),null,null,...(sponsored?[ata,ata]:[page(1),page(2),ata])]});
      }
      case 'getAccountInfo': {
        const scratch=new Uint8Array(96);
        scratch.set(Buffer.from('SPLFPAG1'));scratch.set(payer.publicKey,8);scratch[56]=2;
        return rpc({value:account(scratch)});
      }
      case 'getLatestBlockhash': return rpc({value:{blockhash:D.base58(sha([++block])),lastValidBlockHeight:300}});
      case 'getBlockHeight': return rpc(200);
      case 'sendTransaction': {
        assert.equal(confirmed,signatures.size);
        const raw=un64(params[0]),count=signatures.size<2?2:1,msg=raw.subarray(0,-count*64);
        const ix=instruction(raw,count);
        if (!signatures.size) {
          const d=new DataView(ix.buffer,ix.byteOffset);
          assert.equal(d.getBigUint64(4,true),BigInt(C.SCRATCH_LEN*2000+256000));
          assert.equal(d.getBigUint64(12,true),BigInt(C.SCRATCH_LEN));
        }
        for (let i=0;i<count;i++) {
          const key=await crypto.subtle.importKey('raw',raw.slice(42+32*i,74+32*i),'Ed25519',false,['verify']);
          assert(await crypto.subtle.verify('Ed25519',key,raw.slice(msg.length+64*i,msg.length+64*i+64),msg));
        }
        const sig=D.base58(raw.slice(msg.length,msg.length+64));
        assert(!signatures.has(sig));signatures.add(sig);
        return rpc(sig);
      }
      case 'getSignatureStatuses':
        assert(signatures.has(params[0][0]));confirmed++;
        if (failNext) {
          failNext=false;
          return rpc({value:[{err:{InstructionError:[0,'InvalidArgument']}}]});
        }
        return rpc({value:[{err:null,confirmationStatus:'confirmed'}]});
      default: assert.fail(method);
    }
  };
  const relay='https://keeper.invalid/relay';
  await D.submitRelay(relay,statement,proof);
  await assert.rejects(D.submitRelay(relay,statement,edited(proof,8)),/Invalid/);
  assert.equal(relayCount,1);
  const result=await D.submitStagedSettlement({wallet,statement,proof,route,onProgress:e=>events.push(e)});
  assert.equal(confirmed,27);
  assert.deepEqual(result.signatures,[...signatures]);
  assert.deepEqual(events.filter(x=>x.state==='confirmed').map(x=>x.step),Array.from({length:27},(_,i)=>i+1));
  assert(block>=8);
  provider.signAllTransactions=async txs=>txs.map(tx=>edited(tx.serialize(),8));
  await assert.rejects(D.submitStagedSettlement({wallet,statement,proof,route}),/changed the transaction/);
  assert.equal(signatures.size,27);
  delete provider.signAllTransactions;
  let recovery,sendCount=0;
  provider.signAndSendTransaction=async tx=>{
    const msg=tx.message.serialize();
    if (++sendCount===13) failNext=true;
    if (sendCount===14) assert.deepEqual(instruction(tx.serialize()),Uint8Array.of(C.IX_ABORT));
    const signature=D.base58(await payer.sign(msg));
    signatures.add(signature);
    return {signature};
  };
  await assert.rejects(D.submitStagedSettlement({wallet,statement,proof,route,onRecovery:r=>recovery=r}),
    /Transaction failed/);
  assert.equal(sendCount,13);
  assert(await recovery.recover());
  assert.equal(sendCount,14);
  const quote={recipientOwner:pub,recipientAta:route.wallet,relayerFeeAta:D.base58(sha([68])),fee:123n};
  const draft=D.draftWithdrawal(vault,record,quote);
  sponsored={statement:draft.statement,proof:proveSpliff(draft.statement,draft.witness,un64(C.TEST_SEED))};
  const submission={...sponsored,route,quote,relayUrl:relay};
  await assert.rejects(D.submitSponsoredWithdrawal({...submission,quote:{...quote,fee:124n}}),/Quote/);
  await assert.rejects(D.submitSponsoredWithdrawal({...submission,quote:{...quote,recipientOwner:route.wallet}}),/owner/);
  assert.equal(relayCount,1);
  assert.equal(await D.submitSponsoredWithdrawal(submission),hex(sha(sponsored.statement,sponsored.proof)));
  assert.equal(relayCount,2);
});

test('Enclave quotes bind registry, challenge, image, endpoint and recipient',async()=>{
  const {verifyKeeperAttestationBundle:verify,enclaveChallenge}=await import('../src/tee-verify.js');
  const {cases,address,now}=JSON.parse(await readFile(path('../ios/Tests/SmashiesTests/Vectors/tee.json')));
  for (const v of cases) {
    const {platform}=v,trust={[platform]:[v.root]};
    const input={platform,node:un64(v.node),address:un64(address),endpoint:new TextEncoder().encode('test endpoint'),
      image:new Uint8Array(48).fill(3),nonce:new Uint8Array(32).fill(4),now,maxAgeMs:5000,skewMs:200,
      floor:platform===1?Uint8Array.of(1,2,3,8):new Uint8Array(16).fill(5),
      quote:un64(v.quote),certificates:v.certificates.map(un64)};
    assert(await verify(input,trust));
    const file=un64(v.encrypted),{m}=stealthOpen(new Uint8Array(32).fill(1),file.slice(8,3096));
    const key=await crypto.subtle.importKey('raw',m,'AES-GCM',false,['decrypt']);
    const params={name:'AES-GCM',iv:file.slice(3096,3108),additionalData:input.node.slice(C.K_BINDING,C.K_ENDPOINT)};
    assert.equal(new TextDecoder().decode(await crypto.subtle.decrypt(params,key,file.slice(3108))),'private job');
    await assert.rejects(crypto.subtle.decrypt({...params,additionalData:input.nonce},key,file.slice(3108)));
    await assert.rejects(verify(input),/Untrusted/);
    for (const change of [{node:edited(input.node,C.K_BINDING)},{node:edited(input.node,C.K_STATUS)},
      {address:edited(input.address,0)},{image:edited(input.image,0)},{nonce:edited(input.nonce,0)},
      {endpoint:new Uint8Array(1)},{quote:input.quote.slice(0,-1)},{now:2e12},
      ...v.reject.map(x=>({quote:un64(x)}))]) await assert.rejects(verify({...input,...change},trust));
    const offsets=platform===1?[10,48,52,80,112,144,416,672,720,744]:
      platform===2?[4,input.quote.length-1]:[168,184,376,568,600,632,636,700,764,770,1090,1154,1218,1220,1224];
    for (const i of offsets) await assert.rejects(verify({...input,quote:edited(input.quote,i)},trust));
    if (platform===2) {
      assert(await verify({...input,quote:concat([210],input.quote)},trust));
      for (const t of [now+5001,now-201]) await assert.rejects(verify({...input,now:t},trust));
    } else await assert.rejects(verify({...input,floor:input.floor.map(x=>x+1)},trust));
    const challenge=enclaveChallenge();
    await assert.rejects(challenge.verify(input));
    await assert.rejects(challenge.verify(input),/already used/);
  }
});

test('Published hardware endorsements and signed messages',async()=>{
  const {verifyHardwareChain}=await import('../src/tee-verify.js');
  const {verifyEC}=await import('../src/tee-cert.js');
  const cases=JSON.parse(await readFile(path('../ios/Tests/SmashiesTests/Vectors/tee-paths.json')));
  for (const v of cases) {
    const chain=v.path.map(un64),msg=un64(v.message);
    const {spki}=await verifyHardwareChain(v.platform,chain,v.now);
    await verifyEC(spki,v.platform===3?256:384,msg,un64(v.signature));
    if (v.platform===3) {
      const key=un64(v.key);
      same(msg.subarray(320,352),sha(key,un64(v.auth)));
      await verifyEC(key,256,un64(v.body),un64(v.bodySignature),true);
    }
    const broken=chain.map((der,i)=>i===0?edited(der,der.length-1):der);
    await assert.rejects(verifyHardwareChain(v.platform,broken,v.now),/signature/);
    [chain[0],chain[1]]=[chain[1],chain[0]];
    await assert.rejects(verifyHardwareChain(v.platform,chain,v.now));
  }
});
