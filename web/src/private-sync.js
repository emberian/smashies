// SPDX-License-Identifier: AGPL-3.0-only
// Only an explicit keeper request performs network I/O.
import * as C from './constants.js';
import {publicKey} from './base58.js';
import {P_LS as P,TAG_STEALTH,TAG_TACHYON,TAG_EPOCH_PIR,SPLIFF_TREE_DEPTH} from './constants.js';
import {sha,concat,check,le,hex,random,utf8,un64} from './bytes.js';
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
  if (!(record instanceof Uint8Array) || record.length!==recordBytes) return null;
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

export const recordBytes=32*(1+3*SPLIFF_TREE_DEPTH);
export const epochBytes=256*recordBytes;
export const replyBytes=recordBytes*10/8;
const variableBytes=32+4*96,packedRows=variableBytes*256*19/8;
const hintBytes=packedRows+recordBytes-variableBytes;
const tag=name=>concat(utf8(name),[0]);
const equal=(a,b)=>a.length===b.length && a.every((x,i)=>x===b[i]);
const seedA=root=>sha([TAG_EPOCH_PIR,7],root);
const prefix=(name,id,first)=>concat(tag(name),le(id,8),le(first,4));
const u64=(b,pos)=>new DataView(b.buffer,b.byteOffset,b.length).getBigUint64(pos,true);

export function encodeSwitched(words,bits) {
  check([10,14,19].includes(bits) && words.length*bits%8===0,'Invalid packed size');
  const out=new Uint8Array(words.length*bits/8),levels=2**bits;
  let acc=0,n=0,pos=0;
  for (const x of words) {
    check(Number.isInteger(x) && x>=0 && x<P,'Noncanonical residue');
    const y=Math.floor((x*levels+half)/P)%levels;
    acc|=y<<n;n+=bits;
    while (n>=8) {out[pos++]=acc&255;acc>>>=8;n-=8;}
  }
  return out;
}
export function liftSwitched(bytes,bits) {
  check([10,14,19].includes(bits) && bytes.length*8%bits===0,'Invalid packed size');
  const out=new Int32Array(bytes.length*8/bits),levels=2**bits;
  let acc=0,n=0,pos=0;
  for (let i=0;i<out.length;i++) {
    while (n<bits) {acc|=bytes[pos++]<<n;n+=8;}
    out[i]=Math.floor((P*(acc&(levels-1))+levels/2)/levels);
    acc>>>=bits;n-=bits;
  }
  return out;
}
export function packPirReply(words) {
  check(words.length===recordBytes,'Invalid row count');
  return concat(tag('EPQR'),encodeSwitched(words,10));
}
export function unpackPirReply(raw) {
  check(raw.length===5+replyBytes && equal(raw.subarray(0,5),tag('EPQR')),'Invalid PIR reply');
  return liftSwitched(raw.subarray(5),10);
}

function validIndex(index) {
  check(Number.isInteger(index) && index>=0 && index<256,'Choose a record from 0 to 255');
}
function request(root,index) {
  validIndex(index);
  const seed=random(32),k=sha(seed)[0],z=small(seed,1),a=uniform(seedA(root),2,TAG_EPOCH_PIR);
  const mask=product(small(seed,4),uniform(utf8('smashies-epoch-public'),3,TAG_EPOCH_PIR));
  const b=plus(plus(product(z,a),conjugate(mask)),small(seed,5)),e=small(seed,6);
  const weights=poly(i=>z[(k-i)&255]*(i<=k?1:-1));
  // Fold (D*b)[k] into the dot product. Sample a fresh key per query.
  const query=poly(i=>{
    const shift=i<k?-mask[256+i-k]:mask[i-k];
    const adjoint=i<=k?b[k-i]:-b[256+k-i];
    return (3*P+shift+e[i]+(i===index?delta:0)-adjoint)%P;
  });
  return {weights,query};
}
function recover(reply,hint,index,root) {
  const w=unpackPirReply(reply),record=new Uint8Array(recordBytes);
  for (let i=0;i<record.length;i++) {
    const x=Math.floor(((add(w[i],hint[i])+radius)%P)/delta);
    if (x>255) return null;
    record[i]=x;
  }
  return verifyShard(record,index,root);
}

// One operand is small, so the signed sum fits in 47 bits.
function smallDots(matrix,vector) {
  const out=new Int32Array(recordBytes);
  for (let j=0;j<recordBytes;j++) {
    let x=0;
    for (let i=0;i<256;i++) x+=matrix[j*256+i]*vector[i];
    out[j]=(x%P+P)%P;
  }
  return out;
}
export function pirServer(records,root) {
  check(records.length===epochBytes,'Invalid epoch');
  const rows=new Int32Array(epochBytes);
  for (let j=0;j<recordBytes;j++) for (let i=0;i<256;i++) rows[j*256+i]=records[i*recordBytes+j];
  function hint() {
    const a=uniform(seedA(root),2,TAG_EPOCH_PIR),u=new Int32Array(variableBytes*256);
    for (let j=0;j<u.length;j+=256) u.set(product(rows.subarray(j,j+256),a),j);
    const common=records.subarray(variableBytes,recordBytes);
    for (let i=1;i<256;i++)
      check(equal(common,records.subarray(i*recordBytes+variableBytes,(i+1)*recordBytes)),'Inconsistent upper path');
    return concat(encodeSwitched(u,19),common);
  }
  function respond(raw) {
    check(raw.length===1041 && equal(raw.subarray(0,5),tag('EPQQ')) &&
      (raw[13]===0 || (raw[13]===1 && !raw[15] && !raw[16])),'Invalid query');
    return packPirReply(smallDots(rows,read(raw,17)));
  }
  return {rows,hint,respond};
}
// Each upper sibling byte d represents a constant row. Its hint is
// d times the product of a and the all-ones polynomial, rounded as usual.
function expandHint(payload,root) {
  const u=new Int32Array(epochBytes);
  u.set(liftSwitched(payload.subarray(0,packedRows),19));
  const unit=product(poly(()=>1),uniform(seedA(root),2,TAG_EPOCH_PIR));
  const byByte=new Map();
  for (const [j,d] of payload.subarray(packedRows).entries()) {
    if (!byByte.has(d)) {
      const row=unit.map(x=>d*x%P);
      byByte.set(d,liftSwitched(encodeSwitched(row,19),19));
    }
    u.set(byByte.get(d),(variableBytes+j)*256);
  }
  return u;
}
export function syncEpoch(leaves) {
  check(leaves.length===256,'Expected one 256-record epoch');
  const tree=merkleTree(leaves);
  return packedEpoch(concat(...leaves.map((leaf,i)=>concat(leaf,...tree.path(i)))),tree.anchor);
}
export function packedEpoch(bytes,root) {
  const server=pirServer(bytes,asKey(root)),u=expandHint(server.hint(),root);
  let count=0;
  function next(index) {
    check(count<256,'Start a new epoch');
    const req=request(root,index);
    count++;
    return req;
  }
  function retrieve(index,anchor,edit=false) {
    const {query,weights}=next(index);
    const reply=server.respond(concat(prefix('EPQQ',0,0),pack(query)));
    if (edit) reply[5]^=4;
    return recover(reply,smallDots(u,weights),index,anchor);
  }
  async function retrieveAsync(index,anchor,edit=false) {
    const {query,weights}=next(index);
    const {gpuEpochPirReply,gpuEpochPirInnerProducts}=await import('./webgpu.js');
    const [reply,hint]=await Promise.all([gpuEpochPirReply(server.rows,query),gpuEpochPirInnerProducts(u,weights)]);
    if (edit) reply[5]^=4;
    return recover(reply,hint,index,anchor);
  }
  return {root:root.slice(),retrieve,retrieveAsync,get rotations(){return count;}};
}

function gapAnchor(witness,data) {
  let pos=0;
  const leaves=[],parent=(l,r)=>sha([TAG_TACHYON,1],l,r);
  function walk(depth) {
    check(depth<256 && pos<witness.length,'Invalid gap tree');
    const kind=witness[pos++];
    if (kind===1) return parent(walk(depth+1),walk(depth+1));
    check(kind===0 && pos+32<=witness.length && leaves.length<256,'Invalid gap leaf');
    const leaf=witness.subarray(pos,pos+32);
    pos+=32;
    leaves.push(leaf);
    return leaf;
  }
  const pad=sha([TAG_TACHYON]);
  let root=walk(0),empty=pad;
  for (let d=0;d<data[C.T_DEPTH];d++) {root=parent(root,empty);empty=parent(empty,empty);}
  check(pos===witness.length && equal(data.subarray(C.T_ACTIVE,C.T_UNION),root),'Gap anchor mismatch');
  while (leaves.length<256) leaves.push(pad);
  return merkleTree(leaves).anchor;
}
function endpoint(address) {
  const url=new URL(address);
  check(!url.username && !url.password && !url.hash &&
    (url.protocol==='https:' || (url.protocol==='http:' && url.hostname==='127.0.0.1')),'Use HTTPS or loopback');
  return url;
}
const options={method:'POST',cache:'no-store',credentials:'omit',redirect:'error',referrerPolicy:'no-referrer'};
async function finalized(cfg) {
  const {program,vault,account=vault,epoch,first=0,shard}=cfg;
  publicKey(program);publicKey(account);
  const key=publicKey(vault);
  const res=await fetch(endpoint(cfg.rpc),{...options,headers:{'Content-Type':'application/json'},
    body:JSON.stringify({jsonrpc:'2.0',id:1,method:'getAccountInfo',params:[account,{commitment:'finalized',encoding:'base64'}]})});
  check(res.ok,'Finalized RPC failed');
  const env=await res.json(),a=env.result?.value;
  check(env.jsonrpc==='2.0' && env.id===1 && !env.error && a?.owner===program && a.executable===false &&
    a.data?.[1]==='base64','Wrong finalized account');
  const data=un64(a.data[0]),id=BigInt(epoch);
  if (shard!=null) {
    check(first===0 && data.length===C.TACHYON_LEN && u64(data,0)===C.MAGIC_TACHYON &&
      equal(key,data.subarray(8,C.T_SHARD)) && data[C.T_SHARD]===shard && u64(data,C.T_WINDOW)===id &&
      data[C.T_DEPTH]>=1 && data[C.T_DEPTH]<=24,'Wrong gap window');
    return witness=>gapAnchor(witness,data);
  }
  if (account!==vault) {
    check(data.length===C.EPOCH_ROOT_LEN && u64(data,0)===C.MAGIC_EPOCH_ROOT &&
      equal(key,data.subarray(C.E_VAULT,C.E_EPOCH)) && u64(data,C.E_EPOCH)===id,'Wrong sealed epoch');
    return ()=>data.slice(C.E_ROOT);
  }
  check(data.length===C.V_HISTORY+32*C.SPLIFF_ROOT_HISTORY && equal(data.subarray(0,8),utf8('SPLFVLT1')) &&
    (u64(data,C.V_OFF_LEAF_COUNT)>>34n)===id,'Wrong vault epoch');
  return (_,root=data.slice(C.V_OFF_MERKLE_ROOT,C.V_OFF_MERKLE_ROOT+32))=>{
    for (let i=C.V_HISTORY;i<data.length;i+=32) if (equal(root,data.subarray(i,i+32))) return root;
    throw Error('Root missing from finalized history');
  };
}
async function post(keeper,path,body,max) {
  const res=await fetch(keeper.href.replace(/\/$/,'')+'/pir/'+path,{...options,body,
    headers:{'Content-Type':'application/octet-stream'}});
  check(res.ok && Number(res.headers.get('content-length'))<=max,'Keeper request failed');
  const reader=res.body.getReader(),bytes=new Uint8Array(max);
  let offset=0;
  for (;;) {
    const {value,done}=await reader.read();
    if (done) return bytes.subarray(0,offset);
    if (offset+value.length>max) {
      await reader.cancel();
      throw Error('Oversized response');
    }
    bytes.set(value,offset);
    offset+=value.length;
  }
}

// The returned handle caches only the public hint. Refresh the independent
// finalized account on every retrieval. No failure path sends another query.
export function networkEpoch(config) {
  const cfg={...config},keeper=endpoint(cfg.keeper),{epoch,first=0}=cfg;
  check(!keeper.search && keeper.origin!==endpoint(cfg.rpc).origin,'Choose an independent RPC origin');
  check(Number.isInteger(first) && first>=0 && first<2**32 && first%256===0,'Invalid page start');
  if (cfg.shard!=null) validIndex(cfg.shard);
  const selector=cfg.shard==null?first:1+256*cfg.shard;
  const setup=prefix('EPIR',epoch,selector);
  let cache;
  return async function retrieve(index,edit=false) {
    validIndex(index);
    const anchor=await finalized(cfg);
    if (cfg.stateless) {
      check(cfg.shard==null,'Gap pages require a cached hint');
      const root=anchor();
      check(root.some(Boolean),'Empty root');
      return packedRequest(keeper,epoch,first,index,root,edit);
    }
    if (!cache) {
      const start=81+hintBytes;
      const raw=await post(keeper,'epoch',setup,start+(cfg.shard==null?0:8703));
      const root=raw.slice(17,49);
      check(raw.length>=start && equal(raw.subarray(0,17),prefix('EPQH',epoch,selector)) &&
        equal(raw.subarray(49,81),seedA(root)) && root.some(Boolean),'Invalid epoch hint');
      cache={root,witness:raw.slice(start),u:expandHint(raw.subarray(81,start),root)};
    }
    const {root,witness,u}=cache;
    check(equal(root,anchor(witness,root)),'Finalized root mismatch');
    const {query,weights}=request(root,index);
    const {gpuEpochPirInnerProducts}=await import('./webgpu.js');
    const reply=await post(keeper,'query',concat(prefix('EPQQ',epoch,selector),pack(query)),5+replyBytes);
    if (edit) reply[5]^=4;
    const leaf=recover(reply,await gpuEpochPirInnerProducts(u,weights),first+index,root);
    check(leaf,'Local abort · no retry sent');
    return {leaf,root,bytes:reply.length};
  };
}

// Independent encrypted selectors pack nibbles across rows. The key and
// all errors come from private randomness independent of the public seed.
async function packedRequest(keeper,epoch,first,index,root,edit) {
  const seed=random(32),privateSeed=random(32),z=small(privateSeed,1),ct=[];
  const unit=Math.floor(P/16);
  for (let i=0;i<256;i++) {
    const a=uniform(seed,i,TAG_EPOCH_PIR);
    const b=plus(product(z,a),small(sha(privateSeed,[i]),5));
    b[0]=add(b[0],i===index?unit:0);
    ct.push(pack(b));
  }
  const raw=await post(keeper,'query',concat(prefix('EPQS',epoch,first),seed,...ct),4229);
  check(raw.length===4229 && equal(raw.subarray(0,5),tag('EPQP')),'Invalid packed response');
  if (edit) raw[1797]^=64;
  const u=liftSwitched(raw.subarray(5,1797),14),v=liftSwitched(raw.subarray(1797,3077),10);
  const record=new Uint8Array(recordBytes);
  for (let block=0;block<4;block++) {
    const mask=product(z,u.subarray(256*block,256*(block+1)));
    for (let j=0;j<256;j++) {
      const pos=256*block+j;
      const x=Math.floor(add(sub(v[pos],mask[j]),Math.floor(unit/2))/unit);
      check(x<16 && (pos<832 || x===0),'Invalid digit');
      if (pos<832) record[pos>>1]|=x<<(4*(pos&1));
    }
  }
  record.set(raw.subarray(3077),variableBytes);
  const leaf=verifyShard(record,first+index,root);
  check(leaf,'Local abort · no retry sent');
  return {leaf,root,bytes:raw.length};
}
