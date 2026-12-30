// SPDX-License-Identifier: AGPL-3.0-only
// Local research clients. No network, persistent viewing key or spend permission.
import {P_LS as P,TAG_STEALTH,TAG_TACHYON,TAG_EPOCH_PIR,SPLIFF_TREE_DEPTH} from './constants.js';
import {sha,concat,check,le,hex,random,utf8} from './bytes.js';
import {ntt,matVec,add,sub} from './spliff-field.js';
import {asKey,ownerPk,merkleTree,pathRoot} from './spliff-wire.js';

const poly=f=>Int32Array.from({length:256},(_,x)=>f(x));
const block=(seed,label,i)=>sha([TAG_STEALTH,label],seed,[i]);
const weight=x=>(x&1)+((x>>>1)&1)+((x>>>2)&1);
function sample(seed,label) {
  return poly(i=>{
    const x=block(seed,label,i)[0];
    return weight(x)-weight(x>>>3);
  });
}
const pair=(seed,label)=>[sample(seed,label),sample(seed,label+1)];
function uniform(rho,label,tag=TAG_STEALTH) {
  return poly(i=>{
    const bytes=sha([tag,label],rho,[i]);
    let x=0;
    for (let j=31;j>=0;j--) x=(256*x+bytes[j])%P;
    return x;
  });
}
const matrix=rho=>[1,2,3,4].map(i=>uniform(rho,i));
const product=(a,b)=>ntt(matVec(ntt(a),ntt(b)),true);
const plus=(a,b)=>poly(i=>add(a[i],b[i]+((b[i]>>31)&P)));
const dot=([x,y],[a,b])=>plus(product(x,a),product(y,b));
function pack(a) {
  const bytes=new Uint8Array(1024),v=new DataView(bytes.buffer);
  a.forEach((x,i)=>v.setUint32(i*4,x,true));
  return bytes;
}
function read(bytes,offset) {
  const v=new DataView(bytes.buffer,bytes.byteOffset+offset,1024);
  const p=new Int32Array(256);
  for (let i=0;i<256;i++) {
    const x=v.getUint32(i*4,true);
    check(x<P,'Noncanonical ring word');
    p[i]=x;
  }
  return p;
}
function mask(d,m) {
  const h=sha(m);
  return Uint8Array.from(d,(x,i)=>x^h[i]);
}
export const stealthSecret=viewKey=>pair(asKey(viewKey),5);
export function stealthAddress(viewKey,d) {
  check(d instanceof Uint8Array && d.length===16,'Expected 16-byte diversifier');
  const secret=stealthSecret(viewKey);
  const packed=secret.map(p=>Uint8Array.from(p,x=>x+3));
  const derive=i=>sha([TAG_STEALTH,i],...packed,d);
  const rho=ownerPk(derive(7)),[a,b,c,f]=matrix(rho),[e,g]=pair(derive(8),9);
  return concat(d,rho,pack(plus(dot(secret,[a,b]),e)),pack(plus(dot(secret,[c,f]),g)));
}
const half=(P-1)/2;
export function stealthSeal(address,m) {
  check(address instanceof Uint8Array && address.length===2096,'Invalid stealth address');
  const seed=sha(asKey(m),sha(address)),r=pair(seed,11),[e,g]=pair(seed,13),h=sample(seed,15);
  const [a,b,c,f]=matrix(address.subarray(16,48));
  const u=plus(dot(r,[a,c]),e),w=plus(dot(r,[b,f]),g);
  const encoded=poly(i=>half*((m[i>>>3]>>>(i&7))&1));
  const v=plus(plus(dot([read(address,48),read(address,1072)],r),h),encoded);
  return concat(pack(u),pack(w),pack(v),mask(address.subarray(0,16),m));
}
// Trial decoding always yields a candidate. Only a full re-encryption
// comparison in stealthOpen accepts a delivery.
export function stealthCandidate(cipher,m) {
  return {m,d:mask(cipher.subarray(3072),m)};
}
function decodePhase(cipher,phase) {
  const v=read(cipher,2048),m=new Uint8Array(32);
  for (let i=0;i<256;i++) {
    const x=sub(v[i],phase[i]);
    m[i>>>3]|=Number(x>(half>>>1) && x<P-(half>>>1))<<(i&7);
  }
  return stealthCandidate(cipher,m);
}
export function stealthOpen(viewKey,cipher) {
  check(cipher instanceof Uint8Array && cipher.length===3088,'Invalid ciphertext');
  const phase=dot(stealthSecret(viewKey),[read(cipher,0),read(cipher,1024)]);
  const {m,d}=decodePhase(cipher,phase);
  const expected=stealthSeal(stealthAddress(viewKey,d),m);
  let diff=0;
  for (let i=0;i<cipher.length;i++) diff|=expected[i]^cipher[i];
  check(!diff,'Delivery rejected');
  return {m,d};
}

export async function cpuScanStealthBatch(secret,ciphers) {
  const key=new Int32Array(512),rhs=new Int32Array(512),out=[];
  key.set(ntt(secret[0]));key.set(ntt(secret[1]),256);
  try {
    for (const cipher of ciphers) {
      check(cipher instanceof Uint8Array && cipher.length===3088,'Invalid ciphertext');
      rhs.set(ntt(read(cipher,0)));rhs.set(ntt(read(cipher,1024)),256);
      out.push(decodePhase(cipher,ntt(matVec(key,rhs),true)));
      if (globalThis.document && out.length%256===0) await new Promise(resolve=>setTimeout(resolve,0));
    }
    return out;
  } finally {key.fill(0);}
}

// Synthetic canonical noise plus three distinct, fully sealed deliveries.
// Keep generation and the re-encryption checks outside both timers.
export async function benchmarkStealth(count=16384,progress=()=>{}) {
  check(count===4096 || count===16384,'Unexpected benchmark size');
  const {initWebGpu,gpuScanStealthBatch,webGpuStatus}=await import('./webgpu.js');
  await initWebGpu();
  const key=random(32),secret=stealthSecret(key);
  const bytes=random(count*3088),words=new Uint32Array(bytes.buffer);
  for (let i=0;i<words.length;i++) words[i]=(words[i]&0x7fffffff)%P;
  const ciphers=Array.from({length:count},(_,i)=>bytes.subarray(i*3088,(i+1)*3088));
  const planted=[0,173,4095].map(index=>{
    const d=random(16),m=random(32);
    ciphers[index]=stealthSeal(stealthAddress(key,d),m);
    return {index,m,d};
  });
  const before=webGpuStatus().submissions.scan;
  progress('Scanning announcements…');
  const start=performance.now();
  const candidates=await gpuScanStealthBatch(secret,ciphers);
  const elapsed=performance.now()-start;
  const gpu=webGpuStatus().submissions.scan>before;
  const equal=(a,b)=>a.m.every((x,i)=>x===b.m[i]) && a.d.every((x,i)=>x===b.d[i]);
  let cpuMs=elapsed;
  if (gpu) {
    progress('Checking every message and diversifier against the CPU…');
    const t=performance.now(),reference=await cpuScanStealthBatch(secret,ciphers);
    cpuMs=performance.now()-t;
    for (let i=0;i<count;i++) check(equal(reference[i],candidates[i]),'Scan mismatch at '+i);
  }
  for (const hit of planted) {
    check(equal(hit,candidates[hit.index]) && equal(hit,stealthOpen(key,ciphers[hit.index])),
      'Delivery mismatch at '+hit.index);
  }
  return {count,cpuMs,gpuMs:gpu?elapsed:null,verified:planted.map(hit=>hit.index)};
}

// The k-th coefficient of row * conjugate(s) is the inner product
// with X^k s. Conjugation reverses and negates all but coefficient 0.
export function rotatedHints(row,secret) {
  return product(row,conjugate(secret));
}
const delta=Math.floor(P/256),radius=Math.floor(delta/2);
export function verifyShard(record,index,root) {
  if (!(record instanceof Uint8Array) || record.length!==32*(1+3*SPLIFF_TREE_DEPTH)) return null;
  const path=[];
  for (let i=32;i<record.length;i+=32) path.push(record.subarray(i,i+32));
  const shard=record.slice(0,32);
  return hex(pathRoot(shard,index,path))===hex(asKey(root))?shard:null;
}

function conjugate(p) {
  return poly(i=>i===0?p[0]:-p[256-i]);
}
function small(seed,label) {
  return poly(i=>{
    const b=sha([TAG_EPOCH_PIR,label],seed,[i]);
    return (b[0]&3)-(b[1]&3);
  });
}

// Binary Tachyon leaf digests packaged as records in a separate 4-ary
// retrieval tree. The latter authenticates delivery only.
export function gapShards(spent) {
  const cuts=[...new Set(spent)].map(h=>BigInt('0x'+h)+1n).sort((a,b)=>a<b?-1:a>b?1:0);
  check(cuts.length<256,'Gap window full');
  const ends=[0n,...cuts,(1n<<256n)+1n];
  return Array.from({length:256},(_,i)=>i<ends.length-1?
    sha([TAG_TACHYON],le(ends[i],33),le(ends[i+1],33)):sha([TAG_TACHYON]));
}

// The server receives the database and the encrypted adjoint (a,b).
// The full response polynomial u is independent of the rotation.
function setupServer(records,a,b) {
  const rows=new Int32Array(epochBytes),u=new Int32Array(epochBytes),v=new Int32Array(epochBytes);
  for (let j=0;j<recordBytes;j++) {
    const row=poly(i=>records[i][j]);
    rows.set(row,j*256);
    u.set(product(row,a),j*256);
    v.set(product(row,b),j*256);
  }
  return {rows,u,v};
}

// Local EpochPir.sync rehearsal with a fresh query error per rotation.
export function syncEpoch(leaves) {
  check(leaves.length===256,'Expected one 256-record epoch');
  const tree=merkleTree(leaves),records=leaves.map((leaf,i)=>concat(leaf,...tree.path(i)));
  return syncRecords(records,tree.anchor);
}

// Match the packed database accepted by smashies-cli pir-sync INDEX ROOT32 EPOCH.
// The expected root is supplied independently, never read from the records.
export const recordBytes=32*(1+3*SPLIFF_TREE_DEPTH);
export const epochBytes=256*recordBytes;
export function packedEpoch(bytes,root) {
  check(bytes instanceof Uint8Array && bytes.length===epochBytes,'Expected 256 complete records');
  return syncRecords(Array.from({length:256},(_,i)=>bytes.subarray(i*recordBytes,(i+1)*recordBytes)),asKey(root));
}

function syncRecords(records,anchor) {
  const seed=random(32),z=small(seed,1),a=uniform(seed,2,TAG_EPOCH_PIR);
  const publicA=uniform(utf8('smashies-epoch-public'),3,TAG_EPOCH_PIR);
  const masked=product(small(seed,4),publicA);
  const b=plus(plus(product(z,a),conjugate(masked)),small(seed,5));
  const {rows,u,v}=setupServer(records,a,b);
  let k=0;
  function request(index) {
    check(k<256,'Start a new epoch');
    check(Number.isInteger(index) && index>=0 && index<256,'Choose a record from 0 to 255');
    const rotation=k++,noise=small(sha(seed,[rotation]),6);
    const query=poly(i=>{
      const x=i<rotation?-masked[256+i-rotation]:masked[i-rotation];
      return (2*P+x+noise[i]+(i===index?delta:0))%P;
    });
    // Coefficient k of z*u as a dot with each unrotated response row.
    const weights=poly(i=>z[(rotation-i)&255]*(i<=rotation?1:-1));
    return {rotation,query,weights};
  }
  function recover(index,root,edit,rotation,online,hint) {
    if (edit) online[0]=add(online[0],delta);
    const record=new Uint8Array(recordBytes);
    for (let j=0;j<recordBytes;j++) {
      const phase=add(sub(online[j],v[j*256+rotation]),hint[j]);
      const x=Math.floor(((phase+radius)%P)/delta);
      if (x>255) return null;
      record[j]=x;
    }
    return verifyShard(record,index,root);
  }
  // One operand is always small (bytes or signed noise), so even
  // 256 * 255 * (P-1) < 2^47. Keep the synchronous API for callers.
  function smallDots(matrix,vector) {
    const out=new Int32Array(recordBytes);
    for (let j=0;j<recordBytes;j++) {
      let x=0;
      for (let i=0;i<256;i++) x+=matrix[j*256+i]*vector[i];
      out[j]=(x%P+P)%P;
    }
    return out;
  }
  function retrieve(index,root,edit=false) {
    const {rotation,query,weights}=request(index);
    return recover(index,root,edit,rotation,smallDots(rows,query),smallDots(u,weights));
  }
  async function retrieveAsync(index,root,edit=false) {
    const {rotation,query,weights}=request(index);
    const {gpuEpochPirInnerProducts}=await import('./webgpu.js');
    const [online,hint]=await Promise.all([gpuEpochPirInnerProducts(rows,query),gpuEpochPirInnerProducts(u,weights)]);
    return recover(index,root,edit,rotation,online,hint);
  }
  return {root:anchor.slice(),retrieve,retrieveAsync,get rotations(){return k;}};
}
