// SPDX-License-Identifier: AGPL-3.0-only
import {turboEnabled,scratch} from '../wasm/turbo.js';
import {check} from './bytes.js';
import {P61,FP3_NONRESIDUE,P_LS as P,ZETA16,SPLIFF_SLOT_DEG as D,SPLIFF_SLOT_COUNT as SLOTS,
  CDT128,SPLIFF_CDT_VAR,SPLIFF_CDT_LEVEL,SPLIFF_RING_DEG as N,SPLIFF_RADIX as RADIX,
  SPLIFF_DIGIT_BOUND as BOUND,SPLIFF_PB_DIGITS,SPLIFF_LEAF_SCALARS as SCALARS,
  SPLIFF_RESP_LINF_MAX as LINF,SPLIFF_RESP_L2_SQ_MAX as L2} from './constants.js';

export function m61(x) {
  if (x<0n) return (x%P61+P61)%P61;
  while (x>P61) x=(x&P61)+(x>>61n);
  return x===P61 ? 0n : x;
}
const nr=BigInt(FP3_NONRESIDUE);
export const fpAdd=([a,b,c],[d,e,f])=>[m61(a+d),m61(b+e),m61(c+f)];
export const fpSub=([a,b,c],[d,e,f])=>[m61(a+P61-d),m61(b+P61-e),m61(c+P61-f)];
export const fpMul=([a,b,c],[d,e,f])=>[
  m61(a*d+nr*(b*f+c*e)),m61(a*e+b*d+nr*c*f),m61(a*f+b*e+c*d)];
export const fpEq=(x,y)=>x[0]===y[0] && x[1]===y[1] && x[2]===y[2];

export function digits(x,count=SPLIFF_PB_DIGITS) {
  check(Number.isSafeInteger(x) && Math.abs(x)<P);
  x-=P & (((P>>>1)-x)>>31) & ~(x>>31);
  const out=new Int8Array(count);
  for (let i=0;i<count;i++) {
    const d=((x+BOUND)%RADIX+RADIX)%RADIX-BOUND;
    out[i]=d;
    x=(x-d)/RADIX;
  }
  check(x===0,'Digit overflow');
  return out;
}

// Canonical 31-bit residues. Split each factor at bit 16 and accumulate
// lo + 2^16 mid + 2^32 hi. Even for a full 256-ring row (8192 products),
// lo, mid < 2^45 and hi < 2^43. Fold twice using 2^31 = 399 mod P.
// The first fold is below 2^53, the second below 2P. All operations
// on Number are exact integers, including division by powers of two.
const FOLD=2**31-P;
function reduce(lo,mid,hi) {
  const x=lo+(mid&32767)*65536+FOLD*(Math.floor(mid/32768)+2*hi);
  const t=((x&0x7fffffff)+FOLD*Math.floor(x/2147483648)-P)|0;
  return (t+((t>>31)&P))|0;
}
export function mul(x,y) {
  const a=x&65535,b=x>>>16,c=y&65535,d=y>>>16;
  return reduce(a*c,a*d+b*c,b*d);
}
export function add(x,y) { const t=(x-P+y)|0; return (t+((t>>31)&P))|0; }
export function sub(x,y) { const t=(x-y)|0; return (t+((t>>31)&P))|0; }
function pow(x,e) {
  let y=1;
  while (e) {
    if (e&1) y=mul(y,x);
    x=mul(x,x); e>>>=1;
  }
  return y;
}
const zetas=Int32Array.from({length:SLOTS},(_,s)=>pow(ZETA16,2*s+1));
function twiddles(inverse) {
  const psi=inverse ? pow(ZETA16,P-2) : ZETA16;
  const roots=new Int32Array(SLOTS),twist=new Int32Array(SLOTS);
  for (let i=0;i<SLOTS;i++) {
    roots[i]=pow(psi,2*i);
    twist[i]=mul(pow(psi,i),inverse ? pow(SLOTS,P-2) : 1);
  }
  return {roots,twist};
}
const forward=twiddles(false),backward=twiddles(true);
const reverse=Uint8Array.of(0,4,2,6,1,5,3,7);
export function forwardTables() {
  return Int32Array.of(...forward.twist,...forward.roots,...zetas);
}

// Three radix-2 layers on the eight blocks, leaving X^0..X^31
// untouched within each block. Output slot s uses ZETA16^(2*s+1).
export function ntt(coefficients,inverse=false) {
  check(coefficients.length===N,'Wrong ring size');
  const a=new Int32Array(N);
  const {roots,twist}=inverse ? backward : forward;
  for (let i=0;i<SLOTS;i++) for (let j=0;j<D;j++) {
    const x=coefficients[i*D+j];
    check(Number.isInteger(x) && x>-P && x<P);
    const z=x+((x>>31)&P);
    a[reverse[i]*D+j]=inverse ? z : mul(z,twist[i]);
  }
  for (let half=1;half<SLOTS;half*=2) {
    const step=SLOTS/(2*half);
    for (let i=0;i<SLOTS;i+=2*half) for (let j=0;j<half;j++) {
      const w=roots[j*step];
      for (let k=(i+j)*D;k<(i+j+1)*D;k++) {
        const x=a[k],y=mul(a[k+half*D],w);
        a[k]=add(x,y); a[k+half*D]=sub(x,y);
      }
    }
  }
  if (inverse) for (let i=0;i<N;i++) a[i]=mul(a[i],twist[i>>>5]);
  return a;
}

function turboMatrix(key,v,out,width,start,end,transform=false) {
  const inputs=key.byteLength+v.byteLength;
  const extra=transform?96+width*8:0;
  return scratch(inputs+extra+out.byteLength,(kernel,put,bytes,base)=>{
    const a=put(key),b=put(v),c=base+inputs+extra;
    const rhs=transform?base+inputs+96:b;
    if (transform) kernel.transform(b,rhs,put(forward.twist),put(forward.roots),put(zetas),width,start,end);
    kernel.matrix(a,rhs,c,out.length/N,width,start,end);
    out.set(new Int32Array(bytes.buffer,c,out.length));
    return out;
  });
}

// Block data and blinders are signed small digits. Partial rings have
// already been zero-extended and are transformed like any active ring.
export function commitDigits(key,data,start,end) {
  check(data instanceof Int32Array && key instanceof Int32Array && data.length>0 &&
    data.length<=256*N && key.length%data.length===0 && start%N===0 && end%N===0 &&
    start>=0 && start<=end && end<=data.length);
  if (turboEnabled) return turboMatrix(key,data,new Int32Array(key.length/data.length*N),
    data.length,start,end,true);
  const values=new Int32Array(data.length);
  for (let i=0;i<data.length;i+=N) {
    if (i>=start && i<end) continue;
    values.set(ntt(data.subarray(i,i+N)),i);
  }
  return matVec(key,values,start,end);
}

// Matrix in (row, ring, slot, degree) order. Pad is a PUBLIC interval
// of zero rings before the blinders. Never scan a witness for zeros.
// Double each right-hand slot so a cyclic window implements X^32=zeta.
export function matVec(key,v,padStart=v.length,padEnd=v.length,turbo=true) {
  check(v.length>0 && v.length<=256*N && v.length%N===0 && key.length%v.length===0);
  check(padStart%N===0 && padEnd%N===0 && 0<=padStart && padStart<=padEnd && padEnd<=v.length);
  const rows=key.length/v.length,out=new Int32Array(rows*N);
  const rhs=new Int32Array(v.length*2);
  for (let i=0;i<v.length;i+=D) {
    if (i>=padStart && i<padEnd) continue;
    const zeta=zetas[(i%N)/D];
    for (let j=0;j<D;j++) {
      rhs[2*i+j]=mul(v[i+j],zeta);
      rhs[2*i+D+j]=v[i+j];
    }
  }
  if (turbo && turboEnabled && key instanceof Int32Array) return turboMatrix(key,rhs,out,v.length,padStart,padEnd);
  for (let row=0;row<rows;row++) for (let slot=0;slot<N;slot+=D) {
    for (let k=0;k<D;k++) {
      let lo=0,mid=0,hi=0;
      for (let col=0;col<v.length;col+=N) {
        if (col>=padStart && col<padEnd) continue;
        const left=row*v.length+col+slot,right=2*(col+slot)+D+k;
        for (let j=0;j<D;j++) {
          const x=key[left+j],y=rhs[right-j];
          const a=x&65535,b=x>>>16,c=y&65535,d=y>>>16;
          lo+=a*c; mid+=a*d+b*c; hi+=b*d;
        }
      }
      out[row*N+slot+k]=reduce(lo,mid,hi);
    }
  }
  return out;
}

export function normOK(z) {
  if (z.length!==SCALARS) return false;
  // Exit on the first excessive partial sum. L2 + LINF^2 < 2^53.
  let sum=0;
  for (let i=0;i<SCALARS;i++) {
    const x=z[i];
    if (!Number.isInteger(x) || Math.abs(x)>LINF || (sum+=x*x)>L2) return false;
  }
  return true;
}

// Compute the lower bound for each top byte, then expand to a 16-bit
// direct index. Of 65,536 buckets, just 68 contain a boundary and need
// binary search. The last cut at 2^128 lies outside the draw space.
export function makeCDT(cuts,low) {
  const prefix=new Uint16Array(256), direct=new Int16Array(65536), ranges=[];
  const words=new Uint32Array(cuts.length*4);
  let pos=0;
  for (let i=0;i<cuts.length;i++) {
    check(i===0 || cuts[i]>=cuts[i-1]);
    for (let j=0;j<4;j++) words[i*4+j]=Number((cuts[i]>>BigInt(32*j))&0xffffffffn);
  }
  for (let i=0;i<256;i++) {
    prefix[i]=pos;
    while (pos<cuts.length && Number(cuts[pos]>>120n)===i) pos++;
  }
  for (let i=0;i<256;i++) {
    const start=i<<8;
    pos=prefix[i];
    const stop=i<255 ? prefix[i+1] : cuts.length;
    if (pos===stop) { direct.fill(pos,start,start+256); continue; }
    for (let j=start;j<start+256;j++) {
      const from=pos;
      while (pos<stop && Number(cuts[pos]>>112n)===j) pos++;
      if (from===pos) direct[j]=pos;
      else {direct[j]=~ranges.length; ranges.push(from,pos);}
    }
  }
  function draw(view,i) {
    const result=direct[view.getUint16(i+14,true)];
    if (result>=0) return low+result;
    let l=ranges[~result],r=ranges[(~result)+1];
    while (l<r) {
      const mid=(l+r)>>>1;
      let delta=0;
      for (let j=3;j>=0 && delta===0;j--) delta=view.getUint32(i+j*4,true)-words[mid*4+j];
      if (delta>=0) l=mid+1; else r=mid;
    }
    return low+l;
  }
  return draw;
}

export const baseDraw=makeCDT(CDT128,-(CDT128.length>>>1));
export const entropyBytes=SCALARS*(SPLIFF_CDT_LEVEL+1)*16;
export function sampleLevel9(bytes) {
  const step=(SPLIFF_CDT_LEVEL+1)*16;
  check(bytes instanceof Uint8Array && bytes.length%step===0);
  const view=new DataView(bytes.buffer,bytes.byteOffset,bytes.length);
  const out=new Int32Array(bytes.length/step);
  for (let i=0,pos=0;i<out.length;i++) {
    let x=0;
    for (let j=0;j<=SPLIFF_CDT_LEVEL;j++,pos+=16) x=3*x+baseDraw(view,pos);
    out[i]=x;
  }
  return out;
}
export function expNeg192(num,den) {
  check(num>=0n && den>0n);
  if (num>=96n*den) return 0n;
  let t=1n<<192n,s=t;
  for (let i=1n;i<=48n;i++) {
    t=t*num/(den*256n*i);
    s+=(i&1n) ? -t : t;
  }
  for (let i=0;i<8;i++) s=(s*s)>>192n;
  return s;
}
export function acceptShift(y,z,u) {
  if (!normOK(z) || y.length!==SCALARS || u<0n || u>=(1n<<128n)) return false;
  const d=2n*BigInt(SPLIFF_CDT_VAR);
  let num=d;
  for (let i=0;i<SCALARS;i++) num+=BigInt(z[i])**2n-BigInt(y[i])**2n;
  return u<(expNeg192(num<0n?0n:num,d)>>64n);
}
