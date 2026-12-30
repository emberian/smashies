// SPDX-License-Identifier: AGPL-3.0-only
// SPLF research transcript. The bridge checks one full ring projection. It
// does not establish the full private relation or authorize spending.
import * as C from './constants.js';
import {turboEnabled,scratch} from '../wasm/turbo.js';
import {initial,roundK,concat,hex,unhex,le,sha,shortHash,random,check,utf8,un64} from './bytes.js';
import {magic,checkProofFrame,decodeStatement,asKey,decodeWitness,checkWitness} from './spliff-wire.js';
import {ntt,commitDigits,matVec,mul,add,sub,m61,fpEq,fpAdd,fpMul,fpSub,normOK,digits,
  sampleLevel9,entropyBytes,acceptShift} from './spliff-field.js';
import {parseCone,buildTrace,gram,fold,packColumns,popcount32} from './spliff-cone.js';

const {P_LS:P,SPLIFF_SLOT_DEG:D,P61,SPLIFF_RING_DEG:N,SPLIFF_NSIS:R,SPLIFF_LEAF_SCALARS:S,SPLIFF_LEAF_RINGS:L,
  SPLIFF_BLK_RINGS:BLOCK,SPLIFF_K:K,SPLIFF_TAU:TAU,SPLIFF_M:M,
  SPLIFF_Z_MAX:ZMAX,SPLIFF_DIGIT_BOUND:BOUND,SPLIFF_RADIX:RADIX}=C;
const {WIRE_U1:u1,WIRE_U2:u2,WIRE_ROUNDS:rounds,WIRE_TERMINAL:pair,
  WIRE_MASK:mask,WIRE_U3:u3,WIRE_OUTER:outer,WIRE_POST:post,WIRE_LEAF0:leaf0,WIRE_CHALLENGE:seedOff,
  WIRE_RESPONSE:zOff}=C;
export const PROOF_BYTES=C.WIRE_SIZE;
export const offsets=Object.freeze({u1,u2,rounds,pair,mask,u3,outer,post,leaf0,seedOff,zOff});
const view=b=>new DataView(b.buffer,b.byteOffset,b.length);
const zero3=[0n,0n,0n];

export function stream(seed,length,start=0) {
  if (turboEnabled && seed instanceof Uint8Array && seed.length===32 &&
      length>=128 && length<=2**21 && length%128===0) {
    return scratch(320+length,({counters},put,bytes,base)=>{
      counters(put(seed),put(initial),put(roundK),start,length/32,base+320);
      return bytes.slice(base+320,base+320+length);
    });
  }
  const input=concat(seed,[0,0,0,0]),data=view(input);
  const output=new Uint8Array((length+31)&~31);
  for (let i=0;i<length;i+=32) {
    data.setUint32(seed.length,start+(i>>>5),true);
    shortHash(input,output,i);
  }
  return output.subarray(0,length);
}
function deriveKey(name,width) {
  const key=new Int32Array(R*width);
  const label=utf8('Smashies/SPLIFF/'+name);
  const input=concat(label,[0,0,0,0]),data=view(input);
  const buf=new Uint8Array(32),words=view(buf);
  for (let i=0,k=0;k<key.length;i++) {
    data.setUint32(label.length,i,true);
    shortHash(input,buf);
    for (let j=0;j<32 && k<key.length;j+=4) {
      const x=words.getUint32(j,true);
      if (x<2*P) key[k++]=x>=P ? x-P : x;
    }
  }
  return key;
}
let blockKey,leafKey,cone;
export function blockKeyCopy() {
  return (blockKey??=deriveKey('A_blk',BLOCK)).slice();
}
export function prepare() {
  leafKey??=deriveKey('A_leaf',L);
  blockKey??=deriveKey('A_blk',BLOCK);
  cone??=parseCone(un64(C.CONE_BASE64));
}
export function verificationKey() {
  prepare();
  return concat(encodePLS(blockKey),encodePLS(leafKey));
}
function encodePLS(xs) {
  const bytes=new Uint8Array(4*xs.length),data=view(bytes);
  for (let i=0;i<xs.length;i++) data.setUint32(4*i,xs[i],true);
  return bytes;
}

// Little-bit-first. A reservoir holds at most width+7 <= 38 bits.
// Every shift count, loop bound and byte address depends only on width
// and index. Arithmetic shifts extend the sign of a decoded i22.
function packFixed(bytes,off,xs,width) {
  const mask=2**width-1;
  let bits=0,acc=0;
  for (const x of xs) {
    acc+=(x&mask)*(1<<bits);
    bits+=width;
    while (bits>=8) {
      bytes[off++]=acc&255;
      acc=Math.floor(acc/256);
      bits-=8;
    }
  }
  check(bits===0 && off<=bytes.length,'Invalid packed length');
}
function unpackFixed(bytes,off,count,width,signed) {
  const out=new Int32Array(count),mask=2**width-1,base=2**width;
  let bits=0,acc=0;
  for (let i=0;i<count;i++) {
    while (bits<width) {
      acc+=bytes[off++]*2**bits;
      bits+=8;
    }
    const x=acc&mask;
    out[i]=signed ? (x<<(32-width))>>(32-width) : x;
    acc=Math.floor(acc/base);
    bits-=width;
  }
  check(bits===0 && off<=bytes.length,'Invalid packed length');
  return out;
}
function readRoot(proof,pos) {
  const xs=unpackFixed(proof,pos,R,C.SPLIFF_ROOT_BITS,false);
  check(xs.every(x=>x<P),'Noncanonical ring element');
  return xs;
}
function writeFp(data,off,x) {
  for (let i=0;i<3;i++) data.setBigUint64(off+8*i,x[i],true);
}
function readFp(data,off) {
  const a=data.getBigUint64(off,true), b=data.getBigUint64(off+8,true),c=data.getBigUint64(off+16,true);
  check(a<P61 && b<P61 && c<P61,'Noncanonical Fp3');
  return [a,b,c];
}
function nttAll(coefficients) {
  const out=new Int32Array(coefficients.length);
  for (let i=0;i<out.length;i+=N) out.set(ntt(coefficients.subarray(i,i+N)),i);
  return out;
}
function challenge(seed) {
  const c=new Int32Array(N);
  for (let i=0,count=0;count<C.SPLIFF_CHAL_WEIGHT;i++) {
    check(i<16,'Too few challenge positions');
    const buf=sha(seed,[0],le(i));
    for (let j=0;j<32 && count<C.SPLIFF_CHAL_WEIGHT;j+=2) {
      const pos=buf[j];
      if (c[pos]===0) {c[pos]=buf[j+1]&1 ? -1 : 1; count++;}
    }
  }
  return c;
}
function alpha(seed) {
  return randomSmall(concat([C.TAG_FS_ALPHA],seed),K*TAU,2*C.SPLIFF_ALPHA_MAX+1);
}
function firstChallenge(statement,proof) {
  const t=sha([C.TAG_FS_U1],statement,proof.subarray(0,u2));
  return sha([C.TAG_FS_U2],t,proof.subarray(u2,rounds));
}
function roundChallenge(seed,round) {
  const next=sha([C.TAG_FS_SUMCHECK],seed,round),v=view(next);
  return {next,r:[0,8,16].map(i=>m61(v.getBigUint64(i,true)&P61))};
}
function bridge(statement,proof,data) {
  const h=sha([C.TAG_FS_CASCADE],statement,proof.subarray(0,leaf0));
  const a=readRoot(proof,u1),b=readRoot(proof,u2),d=readRoot(proof,u3);
  const targets=Int32Array.from({length:C.SPLIFF_SLOT_COUNT},(_,j)=>{
    const terminal=readFp(data,pair+(j%2)*24);
    let x=BigInt(a[h[j]]+b[h[8+j]]+d[h[16+j]]+view(h).getUint32(4*j,true));
    for (let i=0;i<3;i++) x+=terminal[i]*BigInt(RADIX)**BigInt(i);
    return Number(x%BigInt(P));
  });
  return {h,targets};
}
function evaluateBridge(values) {
  const out=new Int32Array(N);
  for (let i=L-1;i>=0;i--) for (let k=0;k<N;k++)
    out[k]=add(mul(out[k],RADIX),values[i*N+k]);
  return out;
}
function gaussianSeed(statement,proof,t,d) {
  const words=encodePLS(t);
  let acc=new Uint8Array(32);
  for (const start of [0,1024,3072,5120])
    acc=sha(acc,words.subarray(start,start+(start===0?1024:2048)));
  return sha([C.TAG_FS_GAUSS],statement,proof.subarray(0,seedOff),acc,encodePLS(d));
}

const one3=[1n,0n,0n];
const batch3=(beta,x,y,m)=>fpAdd(x,fpMul(beta,fpAdd(y,fpMul(beta,m))));
const outerSeed=(s,p)=>sha([C.TAG_FS_U3],s,p.subarray(0,outer));
function verifyRounds(statement,proof,data) {
  function replay(seed,claim,start,end) {
    const rs=[];
    for (let pos=start;pos<end;pos+=48) {
      const a=readFp(data,pos),c=readFp(data,pos+24);
      const b=fpSub(fpSub(claim,fpAdd(a,a)),c);
      const {next,r}=roundChallenge(seed,proof.subarray(pos,pos+48));
      claim=fpAdd(a,fpMul(r,fpAdd(b,fpMul(c,r))));
      seed=next;
      rs.push(r);
    }
    return {claim,rs};
  }
  const first=replay(firstChallenge(statement,proof),zero3,rounds,pair);
  const final=fpMul(readFp(data,pair),readFp(data,pair+24));
  check(fpEq(first.claim,fpAdd(final,readFp(data,mask))),'Inconsistent terminal evaluation');
  const seed=outerSeed(statement,proof),beta=fpChallenge(seed);
  const batch=pos=>batch3(beta,readFp(data,pos),readFp(data,pos+24),readFp(data,pos+48));
  const second=replay(seed,batch(pair),outer,post);
  let eq=one3;
  for (const [i,t] of second.rs.entries()) {
    const r=first.rs[i];
    eq=fpMul(eq,fpAdd(fpMul(t,r),fpMul(fpSub(one3,t),fpSub(one3,r))));
  }
  check(fpEq(second.claim,fpMul(eq,batch(post))),'Inconsistent outer evaluation');
}
function verifyTerminal(statement,proof,data) {
  const seed=proof.subarray(seedOff,zOff);
  const z=unpackFixed(proof,zOff,S,C.SPLIFF_RESPONSE_BITS,true);
  check(normOK(z),'Response outside bounds');
  const {targets}=bridge(statement,proof,data);
  const leaf=readRoot(proof,leaf0),c=ntt(challenge(seed)),Z=nttAll(z);
  const b=evaluateBridge(Z);
  const d=b.map((x,i)=>sub(x,mul(c[i],targets[i>>>5])));
  leafKey??=deriveKey('A_leaf',L);
  const t=matVec(leafKey,Z),product=matVec(leaf,c);
  for (let i=0;i<R;i++) t[i]=sub(t[i],product[i]);
  const expected=gaussianSeed(statement,proof,t,d);
  check(seed.every((x,i)=>x===expected[i]),'Challenge mismatch');
}
export function verifySpliff(statement,proof) {
  try {
    decodeStatement(statement);
    checkProofFrame(proof);
    const data=view(proof);
    verifyRounds(statement,proof,data);
    verifyTerminal(statement,proof,data);
    return true;
  } catch {return false;}
}
// Relay is an independent JSON envelope wrapping raw SPLF statement and proof bytes.
const relayVersion=1;
export function proofRelay(statement,proof) {
  check(verifySpliff(statement,proof),'Invalid SPLF transcript');
  return {version:relayVersion,statement:hex(statement),proof:hex(proof)};
}
export function verifyRelay(bundle) {
  try {
    return bundle.version===relayVersion && Object.keys(bundle).sort().join(',')==='proof,statement,version' &&
      verifySpliff(unhex(bundle.statement,C.SPLIFF_STATEMENT_BYTES),unhex(bundle.proof,PROOF_BYTES));
  } catch {return false;}
}

function randomSmall(seed,count,base) {
  const out=new Int8Array(count),limit=256-256%base;
  for (let i=0,k=0;k<count;i++) {
    check(i<Math.max(128,count),'Small sampler exhausted');
    const bytes=sha(seed,le(i));
    for (let j=0;j<32 && k<count;j++) {
      const x=bytes[j];
      if (x<limit) out[k++]=x%base-(base>>1);
    }
  }
  return out;
}
export function prepareBlock(values,seed) {
  const data=new Int32Array(BLOCK*N),offset=C.SPLIFF_BLK_DATA_RINGS*N;
  check(values.length<=offset);
  data.set(values);
  data.set(randomSmall(seed,data.length-offset,C.SPLIFF_RADIX),offset);
  // A 128-ring payload skips 128..249. Full blocks need ALL 250
  // data rings. Always transform partial rings and the six blinders.
  return {data,beginRing:Math.ceil(values.length/N),endRing:C.SPLIFF_BLK_DATA_RINGS};
}
export function blockCommit(values,seed) {
  const {data,beginRing,endRing}=prepareBlock(values,seed);
  blockKey??=deriveKey('A_blk',BLOCK);
  return commitDigits(blockKey,data,beginRing*N,endRing*N);
}
function foldStripes(stripes,{h,targets},seed) {
  const n=S,coeff=new Int32Array(S);
  coeff.set(randomSmall(concat(seed,[0]),6*N,RADIX),S-6*N);
  const weights=randomSmall(concat(h,[0]),Math.ceil(stripes.length/n),3);
  for (let k=0;k<weights.length;k++) {
    const weight=weights[k];
    if (!weight) continue;
    const start=n*k,count=Math.min(n,stripes.length-start);
    for (let i=0;i<count;i++) coeff[i]+=weight*stripes[start+i];
  }
  // Apply the public ring target before signing the leaf.
  const current=evaluateBridge(nttAll(coeff.subarray(0,n))),delta=new Int32Array(N);
  for (let j=0;j<targets.length;j++) for (let k=0;k<D;k++)
    delta[j*D+k]=sub(k===0 ? targets[j] : 0,current[j*D+k]);
  const corrections=ntt(delta,true);
  for (let k=0;k<N;k++) {
    const ds=digits(corrections[k]);
    for (let i=0;i<ds.length;i++) coeff[i*N+k]+=ds[i];
  }

  return coeff;
}
// Add v*c in Z[X]/(X^256+1), independently for each of the 16 rings.
function shiftBy(z,v,c) {
  for (let k=0;k<N;k++) {
    const sign=c[k];
    if (!sign) continue;
    for (let i=0;i<S;i+=N) {
      for (let j=i;j<i+N-k;j++) z[j+k]+=sign*v[j];
      for (let j=i+N-k;j<i+N;j++) z[j+k-N]-=sign*v[j];
    }
  }
}
function openLeaf(statement,proof,stripes,master,noise) {
  const constraints=bridge(statement,proof,view(proof));
  const coeff=foldStripes(stripes,constraints,sha(master,[3]));
  const values=nttAll(coeff),b=evaluateBridge(values);
  for (let j=0;j<constraints.targets.length;j++) for (let k=0;k<D;k++)
    check(b[D*j+k]===(k===0 ? constraints.targets[j] : 0),'Bridge correction mismatch');
  packFixed(proof,leaf0,matVec(leafKey,values),C.SPLIFF_ROOT_BITS);
  for (let attempt=0;attempt<128;attempt++) {
    const y=noise[attempt]??sampleLevel9(stream(sha(master,[4],le(attempt)),entropyBytes));
    const maskValues=nttAll(y),d=evaluateBridge(maskValues);
    const challengeBytes=gaussianSeed(statement,proof,matVec(leafKey,maskValues),d),z=y.slice();
    shiftBy(z,coeff,challenge(challengeBytes));
    const u=view(sha(master,[5],le(attempt)));
    if (!acceptShift(y,z,u.getBigUint64(0,true)+(u.getBigUint64(8,true)<<64n))) continue;
    proof.set(challengeBytes,seedOff);
    packFixed(proof,zOff,z,C.SPLIFF_RESPONSE_BITS);
    return;
  }
  throw new Error('Terminal rejection limit reached');
}

function pushDigits(out,pos,x,count) {
  for (let j=0;j<count;j++) {
    // Normalize the signed remainder first. The division is exact even
    // for negative coefficients and representatives close to P/2.
    const r=((x+BOUND)|0)%RADIX;
    const d=(r+((r>>31)&RADIX))-BOUND;
    out[pos++]=d;
    x=((x-d)/RADIX)|0;
  }
  return pos;
}
function pushFp(out,pos,x) {
  for (let limb of x) for (let j=0;j<16;j++) {
    const v=limb+7n;
    out[pos++]=Number(v%15n)-7;
    limb=v/15n;
  }
  return pos;
}
function* commitLayer(values,seed,layers,used=values.length) {
  // Preserve every block (including its blinders) and every counter.
  // Only drop the suffix beyond the public compression schedule.
  const size=N*C.SPLIFF_BLK_DATA_RINGS;
  const out=new Int8Array(Math.ceil(values.length/size)*R*8);
  const jobs=[];
  for (let i=0;i*size<values.length;i++)
    jobs.push({kind:'block',values:values.slice(i*size,Math.min(used,(i+1)*size)),seed:concat(seed,le(i))});
  // Only the length is needed to schedule the next layer. The device
  // fills its digit prefix before transforming it, preserving the suffix.
  if (layers) {layers.push(jobs);return out;}
  const roots=yield jobs;
  let pos=0;
  for (const root of roots) for (const x of root) pos=pushDigits(out,pos,x-((((P>>>1)-x)>>31)&P),8);
  return out;
}
function packedWitness(columns) {
  const packed=new Int8Array(Math.ceil(K*M/3));
  let triplet=0,n=0,k=0;
  for (const word of columns) for (let i=0;i<32;i++) {
    triplet=triplet*2+((word>>>i)&1);
    if (++n===3) {packed[k++]=triplet;triplet=0;n=0;}
  }
  if (n) packed[k]=triplet;
  return packed;
}
function* columnRoot(packed,bank,seed,used,batch) {
  const layers=batch?[]:null;
  const a=yield* commitLayer(packed,concat(seed,[0]),layers,used);
  const b=yield* commitLayer(a,concat(seed,[1]),layers);
  const c=yield* commitLayer(b,concat(seed,[2]),layers);
  const merged=new Int8Array(c.length+bank.length);
  merged.set(c);merged.set(bank,c.length);
  return yield* finishRoot(merged,concat(seed,[3]),layers);
}
function* finishRoot(merged,finalSeed,layers) {
  if (!layers) return blockCommit(merged,finalSeed);
  layers.push([{values:merged,seed:finalSeed}]);
  return (yield {layers})[0];
}
function fpChallenge(bytes) {
  const v=view(bytes);
  return [0,8,16].map(i=>m61(v.getBigUint64(i,true)&P61));
}
function bin1(seed,start,count) {
  // Each adjacent pair of LE64 words encodes 64 differences of two bits.
  const buf=stream(seed,count*M/4,start*M/128),v=view(buf);
  const out=new Uint32Array(buf.length/4);
  for (let i=0;i<out.length;i+=4) {
    out[i]=v.getUint32(4*i,true); out[i+1]=v.getUint32(4*i+8,true);
    out[i+2]=v.getUint32(4*i+4,true); out[i+3]=v.getUint32(4*i+12,true);
  }
  return out;
}
function projection(j,packed,count,scheduled) {
  // J stores pairs X, D. Each dot is popcount(X & v) - popcount(D & v).
  const y=new Int16Array(K*count);
  if (turboEnabled && packed instanceof Uint32Array && packed.length===K*1024 &&
      j.length===count*2048 && Number.isInteger(scheduled) && scheduled>=0 && scheduled<=K) {
    const size=packed.byteLength+j.byteLength;
    return scratch(size+4*y.length,({project},put,bytes,base)=>{
      project(put(packed),put(j),base+size,scheduled,count);
      const wide=new Int32Array(bytes.buffer,base+size,scheduled*count);
      for (let i=0;i<wide.length;i++) check(Math.abs(wide[i])<=1687,'Bin1 digit overflow');
      y.set(wide);
      return y;
    });
  }
  for (let col=0;col<scheduled;col++) {
    for (let r=0;r<count;r++) {
      let x=0;
      for (let k=0,p=r*2048;k<1024;k++,p+=2) {
        const bits=packed[col*1024+k];
        x+=popcount32(bits&j[p])-popcount32(bits&j[p+1]);
      }
      check(Math.abs(x)<=1687,'Bin1 digit overflow');
      y[col*count+r]=x;
    }
  }
  return y;
}
function* bin1Projection(seed,packed,workerCount,scheduled) {
  const rows=C.SPLIFF_BIN1_ROWS;
  const count=Math.ceil(rows/workerCount);
  const jobs=[];
  for (let start=0;start<rows;start+=count)
    jobs.push({kind:'bin1',seed,packed,scheduled,start,count:Math.min(count,rows-start)});
  const parts=yield jobs;
  const j=new Uint32Array(rows*2048),y=new Int16Array(K*rows);
  for (const part of parts) {
    j.set(part.j,part.start*2048);
    for (let col=0;col<K;col++)
      y.set(part.y.subarray(col*part.count,(col+1)*part.count),col*rows+part.start);
  }
  for (let col=0;col<K;col++) {
    let sq=0;
    for (let r=0;r<rows;r++) sq+=y[col*rows+r]**2;
    check(sq<=C.B_PROJ**2,'Bin1 norm overflow');
  }
  return {j,y};
}
function projectionTie(j,left,y,u) {
  // Batch eight witness rows. Signed subset sums fit in Int32 because
  // 8 * K * TAU * 127^2 < 2^31.
  const sums=new Int32Array((M>>>3)*256);
  for (let i=0;i<M;i+=8) {
    const start=i*32;
    for (let b=1;b<256;b++) {
      const prev=b&(b-1);
      sums[start+b]=sums[start+prev]+left[i+31-Math.clz32(prev^b)];
    }
  }
  for (let r=0;r<256;r++) {
    let value=0;
    for (let i=0;i<K;i++) value-=y[256*i+r]*u[i];
    for (let k=0,p=2048*r;k<1024;k++,p+=2) {
      let a=j[p],b=j[p+1];
      for (let s=0;s<4;s++,a>>>=8,b>>>=8) {
        const base=k*1024+s*256;
        value+=sums[base+(a&255)]-sums[base+(b&255)];
      }
    }
    check(value===0,'Projection mismatch');
  }
}
function metadata(g,y,trace,challenge) {
  const out=new Int8Array(5*K*(K+1)/2+3*y.length+K*48);
  let pos=0;
  for (let i=0;i<K;i++) for (let j=i;j<K;j++) pos=pushDigits(out,pos,g[K*i+j],5);
  for (const x of y) pos=pushDigits(out,pos,x,3);
  // Evaluate the 256-bit digest polynomial via precomputed powers. The
  // corresponding chaining values were checked while building the trace.
  const powers=Array(256);
  powers[255]=[1n,0n,0n];
  for (let i=254;i>=0;i--) powers[i]=fpMul(powers[i+1],challenge);
  for (let col=0;col<trace.scheduled;col++) {
    const src=trace.v[col>>>5];
    let a=0n,b=0n,c=0n;
    for (let i=0;i<256;i++) {
      const bit=BigInt((src[C.PORT_DIGEST[i]-M]>>>(col&31))&1);
      a+=powers[i][0]*bit;b+=powers[i][1]*bit;c+=powers[i][2]*bit;
    }
    pos=pushFp(out,pos,[m61(a),m61(b),m61(c)]);
  }
  return out;
}
function combine(z,coeff) {
  const out=new Int32Array(z.length/TAU);
  for (let i=0,p=0;i<out.length;i++) {
    let x=0;
    for (let j=0;j<TAU;j++) x+=z[p++]*coeff[j];
    out[i]=x;
  }
  return out;
}
function gramClaim(g,u,v,lambda) {
  let total=0n;
  for (let i=0;i<K;i++) {
    // This inner sum is bounded by M * (K*TAU*127^2 + 127).
    let inner=lambda*g[i*K+i];
    for (let j=0;j<K;j++) inner+=g[i*K+j]*v[j];
    total+=BigInt(inner)*BigInt(u[i]);
  }
  return total;
}
function evaluateLinear(w,one) {
  const {rows,wires,scales}=cone,v=new Int32Array(M);
  for (let i=0;i<M;i++) {
    let x=rows[i]===rows[i+1]?w[i]:0;
    for (let k=rows[i];k<rows[i+1];k++) {
      const j=wires[k];
      x+=scales[k]*(j===65535 ? one : j<M ? w[j] : v[j-M]);
    }
    v[i]=x;
  }
  return v;
}
// Contract the first five variables as a 32 x 32 matrix of integer
// dot products. For each block, |x| and |y| <= K*TAU*127^2 + 127, so
// accumulating 8 products stays below 2^53. Merge blocks with BigInt.
// Folding this matrix is exactly the same bilinear polynomial as folding
// both full columns at each round. No field element becomes a JS Number.
const TILE=32;
function tileDots(xs,ys) {
  const sums=Array(TILE*TILE).fill(0n),part=Array(TILE*TILE).fill(0);
  const max=K*TAU*C.SPLIFF_ALPHA_MAX**2+C.SPLIFF_ALPHA_MAX;
  for (let i=0;i<M;i++) check(Math.abs(xs[i])<=max && Math.abs(ys[i])<=max);
  if (turboEnabled && M===32768 && max<=28903295) {
    const size=xs.byteLength+ys.byteLength;
    return scratch(size+8192,({tiles},put,bytes,base)=>{
      tiles(put(xs),put(ys),base+size);
      return Array.from(new BigInt64Array(bytes.buffer,base+size,1024),x=>[m61(x),0n,0n]);
    });
  }
  for (let start=0;start<M;start+=8*TILE) {
    part.fill(0);
    for (let k=start;k<start+8*TILE;k+=TILE) for (let i=0;i<TILE;i++) {
      const x=xs[k+i];
      for (let j=0;j<TILE;j++) part[i*TILE+j]+=x*ys[k+j];
    }
    for (let i=0;i<part.length;i++) sums[i]+=BigInt(part[i]);
  }
  return sums.map(x=>[m61(x),0n,0n]);
}
function foldTiles(mat,width,r) {
  const rr=fpMul(r,r),cross=fpSub(r,rr);
  const diag=fpSub(fpSub([1n,0n,0n],r),cross);
  const out=[];
  for (let i=0;i<width;i+=2) for (let j=0;j<width;j+=2) {
    const k=i*width+j;
    out.push(fpAdd(fpMul(diag,mat[k]),fpAdd(fpMul(cross,fpAdd(mat[k+1],mat[k+width])),
      fpMul(rr,mat[k+width+1]))));
  }
  return out;
}
function collapseTiles(xs,weights) {
  const out=[];
  if (turboEnabled && M===32768 && P61===(1n<<61n)-1n && K*TAU*C.SPLIFF_ALPHA_MAX**2+C.SPLIFF_ALPHA_MAX<=28903295) {
    const basis=BigUint64Array.from(weights.flat()),size=xs.byteLength+basis.byteLength;
    return scratch(size+24576,({collapse},put,bytes,base)=>{
      collapse(put(xs),put(basis),base+size);
      const values=new BigUint64Array(bytes.buffer,base+size,3072);
      for (let i=0;i<values.length;i+=3) out.push([values[i],values[i+1],values[i+2]]);
      return out;
    });
  }
  for (let i=0;i<M;i+=TILE) {
    let a=0n,b=0n,c=0n;
    for (let j=0;j<TILE;j++) {
      const x=BigInt(xs[i+j]),t=weights[j];
      a+=t[0]*x; b+=t[1]*x; c+=t[2]*x;
    }
    out.push([m61(a),m61(b),m61(c)]);
  }
  return out;
}
function proveRounds(proof,seed,z,weights,g,y,j,masks,used) {
  const data=view(proof),rs=[];
  const rho=randomSmall(concat(seed,[0]),TAU,255),sigma=randomSmall(concat(seed,[1]),TAU,255);
  const lambda=randomSmall(concat(seed,[2]),1,255)[0];
  const u=combine(weights,rho), v=combine(weights,sigma);
  const left=combine(z,rho),right=combine(z,sigma);
  projectionTie(j,left,y,u);
  const claim=gramClaim(g,u,v,lambda);
  // Only real compressions have an affine unit. i and used are in [0,K].
  let leftOne=0,rightOne=0;
  for (let i=0;i<K;i++) {
    const mask=(i-used)>>31;
    leftOne+=u[i]&mask;
    rightOne+=v[i]&mask;
  }
  const xs=evaluateLinear(left,leftOne);
  const ys=evaluateLinear(right,rightOne);
  for (let i=0;i<M;i++) ys[i]+=lambda;
  let mat=tileDots(xs,ys),width=TILE,basis=[[1n,0n,0n]],x,ry;
  let expected=zero3,correction=[m61(-claim),0n,0n];
  const one=[1n,0n,0n],half=[(P61+1n)>>1n,0n,0n];
  for (let round=0,size=M;round<15;round++,size>>>=1) {
    const m=masks[2*round],n=masks[2*round+1];
    const carry=fpMul(correction,half);
    let a=fpSub(carry,m),b=fpSub(fpAdd(m,m),n),c=n;
    if (width>1) {
      for (let i=0;i<width;i+=2) {
        const k=i*width+i,ll=mat[k],hh=mat[k+width+1],cross=fpAdd(mat[k+1],mat[k+width]);
        a=fpAdd(a,ll);
        b=fpAdd(b,fpSub(cross,fpAdd(ll,ll)));
        c=fpAdd(c,fpSub(fpAdd(ll,hh),cross));
      }
    } else for (let i=0;i<size;i+=2) {
      const x0=x[i],y0=ry[i],dx=fpSub(x[i+1],x0),dy=fpSub(ry[i+1],y0);
      a=fpAdd(a,fpMul(x0,y0));
      b=fpAdd(b,fpAdd(fpMul(dx,y0),fpMul(x0,dy)));
      c=fpAdd(c,fpMul(dx,dy));
      x[i+1]=dx; ry[i+1]=dy;
    }
    check(fpEq(fpAdd(fpAdd(a,a),fpAdd(b,c)),expected),'Gram sumcheck mismatch');
    const pos=rounds+round*48;
    writeFp(data,pos,a);writeFp(data,pos+24,c);
    const {next,r}=roundChallenge(seed,proof.subarray(pos,pos+48));
    seed=next;rs.push(r);
    expected=fpAdd(a,fpMul(r,fpAdd(b,fpMul(c,r))));
    correction=fpAdd(carry,fpAdd(fpMul(m,fpSub(fpAdd(r,r),one)),fpMul(n,fpSub(fpMul(r,r),r))));
    if (width>1) {
      mat=foldTiles(mat,width,r);width>>>=1;
      basis=basis.map(v=>fpMul(v,fpSub(one,r))).concat(basis.map(v=>fpMul(v,r)));
      if (width===1) {
        x=collapseTiles(xs,basis);ry=collapseTiles(ys,basis);
      }
    } else for (let i=0;i<size;i+=2) {
      x[i>>>1]=fpAdd(x[i],fpMul(x[i+1],r));
      ry[i>>>1]=fpAdd(ry[i],fpMul(ry[i+1],r));
    }
  }
  check(fpEq(fpAdd(fpMul(x[0],ry[0]),correction),expected),'Terminal sumcheck mismatch');
  const xEnd=fpAdd(x[0],masks[30]),yEnd=fpAdd(ry[0],masks[31]);
  writeFp(data,pair,xEnd);writeFp(data,pair+24,yEnd);
  writeFp(data,mask,fpSub(expected,fpMul(xEnd,yEnd)));
  return {rs,xs,ys,correction,u,claim};
}

function foldedDigits(z,y,{u,claim},pads) {
  const stripes=new Int8Array(z.length*4+3*257+48*pads.length);
  if (turboEnabled && M===32768 && TAU===14 && RADIX===15 && ZMAX<=25312) {
    scratch(z.byteLength+4*z.length,(kernel,put,bytes,base)=>{
      const off=base+z.byteLength;
      check(!kernel.stripes(put(z),off,ZMAX),'Folded coefficient out of bounds');
      stripes.set(new Int8Array(bytes.buffer,off,4*z.length));
    });
  } else for (let i=0,p=0;i<M;i++) for (let k=0;k<TAU;k++) {
    const x=z[p++];
    check(Math.abs(x)<=ZMAX,'Folded coefficient out of bounds');
    pushDigits(stripes,4*(k*M+i),x,4);
  }

  let pos=4*z.length;
  for (let i=0;i<256;i++) {
    let dot=0;
    for (let k=0;k<K;k++) dot+=y[k*256+i]*u[k];
    pos=pushDigits(stripes,pos,Math.floor(dot/P),3);
  }
  pos=pushDigits(stripes,pos,Number((claim-m61(claim))/P61),3);
  for (const pad of pads) pos=pushFp(stripes,pos,pad);
  check(pos===stripes.length);
  return stripes;
}

function proveOuter(statement,proof,{rs,xs,ys,correction},masks,pads) {
  const data=view(proof),l=masks[30],r=masks[31];
  let seed=outerSeed(statement,proof);
  const beta=fpChallenge(seed);
  let expected=batch3(beta,readFp(data,pair),readFp(data,pair+24),readFp(data,mask));
  function weights(point) {
    let w=[one3];
    for (const t of point) {
      const high=w.map(x=>fpMul(x,t));
      w=w.map((x,i)=>fpSub(x,high[i])).concat(high);
    }
    return w;
  }
  const count=C.SPLIFF_OUTER_ROUNDS;
  function pad(offset) {
    let w=[zero3];
    for (let j=0;j<count;j++) {
      const a=pads[offset+j],b=fpMul(a,rs[j]);
      w=w.map(x=>fpSub(x,b));
      w=w.concat(w.map(x=>fpAdd(x,a)));
    }
    return w;
  }
  const high=weights(rs.slice(count)),w=weights(rs.slice(0,count));
  const x=pad(0),y=pad(count),m=pad(2*count),f=[];
  for (let i=0;i<S;i++) {
    let u=zero3,v=zero3;
    for (let k=0;k<high.length;k++) {
      const index=k*S+i;
      u=fpAdd(u,high[k].map(t=>m61(t*BigInt(xs[index]))));
      v=fpAdd(v,high[k].map(t=>m61(t*BigInt(ys[index]))));
    }
    x[i]=fpAdd(x[i],fpAdd(u,l));
    y[i]=fpAdd(y[i],fpAdd(v,r));
    m[i]=fpSub(fpAdd(m[i],correction),fpAdd(fpMul(l,v),fpAdd(fpMul(r,u),fpMul(l,r))));
    f.push(batch3(beta,x[i],y[i],m[i]));
  }
  for (let pos=outer,n=S;pos<post;pos+=48,n>>>=1) {
    let a=zero3,b=zero3,c=zero3;
    for (let i=0;i<n;i+=2) {
      const du=fpSub(w[i+1],w[i]),dv=fpSub(f[i+1],f[i]);
      a=fpAdd(a,fpMul(w[i],f[i]));
      b=fpAdd(b,fpAdd(fpMul(du,f[i]),fpMul(w[i],dv)));
      c=fpAdd(c,fpMul(du,dv));
    }
    check(fpEq(fpAdd(fpAdd(a,a),fpAdd(b,c)),expected),'Outer endpoint mismatch');
    writeFp(data,pos,a);writeFp(data,pos+24,c);
    const {next,r:t}=roundChallenge(seed,proof.subarray(pos,pos+48));
    seed=next;
    expected=fpAdd(a,fpMul(t,fpAdd(b,fpMul(c,t))));
    for (const col of [x,y,m,w,f]) for (let i=0;i<n;i+=2)
      col[i>>>1]=fpAdd(col[i],fpMul(t,fpSub(col[i+1],col[i])));
  }
  check(fpEq(fpMul(w[0],batch3(beta,x[0],y[0],m[0])),expected),'Outer terminal mismatch');
  writeFp(data,post,x[0]);writeFp(data,post+24,y[0]);writeFp(data,post+48,m[0]);
}

// An explicit seed is for reproducible compatibility tests only. The
// browser worker never takes a seed from a request or returns one.
function* transcript(statement,witness,seed,workerCount,batch=false) {
  asKey(seed);
  const s=decodeStatement(statement),w=decodeWitness(witness);
  checkWitness(s,w);
  prepare();
  const proof=new Uint8Array(PROOF_BYTES);
  proof.set(magic);
  const trace=buildTrace(cone,s,w),packed=packColumns(trace.w);
  const masks=Array.from({length:32},(_,i)=>fpChallenge(sha(seed,[1],le(i))));
  const bank=new Int8Array(32*48);
  masks.forEach((x,i)=>pushFp(bank,i*48,x));
  const bits=packedWitness(packed);
  packFixed(proof,u1,yield* columnRoot(bits,bank,sha(seed,[0]),Math.ceil(trace.scheduled*M/3),batch),C.SPLIFF_ROOT_BITS);
  const t=sha([C.TAG_FS_U1],statement,proof.subarray(0,u2));
  const g=gram(trace.v,trace.scheduled),{j,y}=yield* bin1Projection(t,packed,workerCount,trace.scheduled);
  const meta=metadata(g,y,trace,fpChallenge(sha(t,[1])));
  const layers=batch?[]:null;
  const child=yield* commitLayer(meta,sha(seed,[6]),layers);
  const root=yield* finishRoot(child,sha(seed,[7]),layers);
  packFixed(proof,u2,root,C.SPLIFF_ROOT_BITS);
  const h=firstChallenge(statement,proof),weights=alpha(h);
  const z=batch ? yield {rows:trace.w,weights,scheduled:trace.scheduled} : fold(trace.w,weights,trace.scheduled);
  const first=proveRounds(proof,h,z,weights,g,y,j,masks,trace.used);
  const pads=Array.from({length:36},(_,i)=>fpChallenge(sha(seed,[8],le(i))));
  const digits=foldedDigits(z,y,first,pads);
  const third=yield* columnRoot(digits,new Int8Array(0),sha(seed,[9]),digits.length,batch);
  packFixed(proof,u3,third,C.SPLIFF_ROOT_BITS);
  proveOuter(statement,proof,first,masks,pads);
  const stripes=new Int8Array(digits.length+meta.length+bank.length+bits.length);
  let pos=0;
  for (const values of [digits,meta,bank,bits]) {stripes.set(values,pos);pos+=values.length;}
  const noise=yield [];
  openLeaf(statement,proof,stripes,seed,noise);
  return proof;
}

// The synchronous Node path and browser pool execute one transcript in
// the same order. Parallel tasks have disjoint output ranges. All hash
// counters are absolute, so the result is independent of the worker count.
export function runJob(job) {
  switch (job.kind) {
    case 'init':
      blockKey=job.key;
      return true;
    case 'block':
      return blockCommit(job.values,job.seed);
    case 'bin1': {
      const j=bin1(job.seed,job.start,job.count);
      return {j,y:projection(j,job.packed,job.count,job.scheduled),start:job.start,count:job.count};
    }
    case 'noise':
      return sampleLevel9(stream(job.seed,entropyBytes));
    default: throw new Error('Unknown proof task');
  }
}
export function proveSpliff(statement,witness,seed=random(32)) {
  const steps=transcript(statement,witness,seed,1);
  let step=steps.next();
  while (!step.done) step=steps.next(step.value.map(runJob));
  return step.value;
}

async function proveAsync(statement,witness,seed,workerCount,send) {
  const {initWebGpu,gpuBlockCommitBatch,gpuFold}=await import('./webgpu.js');
  // Keep the parallel CPU schedule when a pool has no device. A single
  // caller can also run the complete batch schedule using local SIMD/JS.
  const batch=!send || await initWebGpu();
  const steps=transcript(statement,witness,seed,workerCount,batch);
  let step=steps.next(),noise=[];
  while (!step.done) {
    const jobs=step.value;
    if (jobs.rows) {
      step=steps.next(await gpuFold(jobs.rows,jobs.weights,jobs.scheduled));
    } else if (jobs.layers) {
      const [blocks,...parents]=jobs.layers;
      step=steps.next(await gpuBlockCommitBatch(blocks,parents));
    } else if (!jobs.length) step=steps.next(await Promise.all(noise));
    else {
      const parts=send ? await Promise.all(jobs.map(send)) : jobs.map(runJob);
      // Gaussian masks are independent of the sumcheck transcript.
      // Prefetch in attempt order, and always use the first acceptance.
      if (send && jobs[0].kind==='bin1')
        noise=Array.from({length:Math.min(workerCount,4)},(_,i)=>send({kind:'noise',seed:sha(seed,[4],le(i))},i));
      step=steps.next(parts);
    }
  }
  return step.value;
}
export async function proveSpliffAsync(statement,witness,seed=random(32)) {
  return proveAsync(statement,witness,seed,1);
}

export function createPool(workerCount) {
  check(Number.isInteger(workerCount) && workerCount>=1 && workerCount<=8,'Invalid worker count');
  prepare();
  let serial=0;
  const pending=new Map();
  const workers=Array.from({length:workerCount},()=>{
    const worker=new Worker(new URL('./spliff-task.js',import.meta.url),{type:'module'});
    worker.onmessage=({data:{id,value,error}})=>{
      const job=pending.get(id);
      if (!job) return;
      pending.delete(id);
      if (error) job.reject(new Error(error)); else job.resolve(value);
    };
    worker.onerror=()=>{
      for (const job of pending.values()) job.reject(new Error('Parallel worker unavailable'));
      pending.clear();
    };
    return worker;
  });
  function send(job,i) {
    const worker=workers[i%workerCount],id=++serial;
    return new Promise((resolve,reject)=>{
      pending.set(id,{resolve,reject});
      worker.postMessage({job,id},job.kind==='block'?[job.values.buffer]:[]);
    });
  }
  const ready=Promise.all(workers.map((_,i)=>send({kind:'init',key:blockKey},i)));
  async function prove(statement,witness,seed=random(32)) {
    await ready;
    return proveAsync(statement,witness,seed,workerCount,send);
  }
  return {prove,ready,close:()=>workers.forEach(w=>w.terminate())};
}
