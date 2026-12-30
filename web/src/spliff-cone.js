// SPDX-License-Identifier: AGPL-3.0-only
import {turboEnabled,scratch} from '../wasm/turbo.js';
import {check} from './bytes.js';
import {SPLIFF_K as K,SPLIFF_M as M,SPLIFF_TAU as TAU,SPLIFF_ALPHA_MAX,SPLIFF_MAX_CONE_L1} from './constants.js';

export function popcount32(x) {
  x-=(x>>>1)&0x55555555;
  x=(x&0x33333333)+((x>>>2)&0x33333333);
  return Math.imul((x+(x>>>4))&0x0f0f0f0f,0x01010101)>>>24;
}

// Transpose each 32-row tile before computing the upper triangle. A word
// then holds one column across 32 rows, so AND/popcount is an exact dot.
const wordCount=K>>>5;
function checkRows(words) {
  check(words.length===wordCount && words.every(x=>x instanceof Uint32Array && x.length===M));
}
export function packColumns(words) {
  checkRows(words);
  const stride=M>>>5, columns=new Uint32Array(stride*K);
  for (let group=0;group<wordCount;group++) {
    const src=words[group].slice();
    for (let i=0;i<M;i+=32) {
      let mask=0x0000ffff;
      for (let shift=16;shift>0;shift>>=1) {
        for (let j=i;j<i+32;j+=2*shift) for (let k=j;k<j+shift;k++) {
          const swap=((src[k]>>>shift)^src[k+shift])&mask;
          src[k]^=swap<<shift;
          src[k+shift]^=swap;
        }
        mask^=mask<<(shift>>1);
      }
      for (let j=0;j<32;j++) columns[(group*32+j)*stride+(i>>>5)]=src[i+j];
    }
  }
  return columns;
}
export function gram(bits,scheduled=K) {
  const columns=packColumns(bits),stride=M>>>5;
  const g=new Uint32Array(K*K);
  for (let i=0;i<scheduled;i++) for (let j=i;j<scheduled;j++) {
    let s=0;
    for (let r=0;r<stride;r++) s+=popcount32(columns[i*stride+r]&columns[j*stride+r]);
    g[i*K+j]=g[j*K+i]=s;
  }
  return g;
}

// Only the public compression schedule determines which columns run.
// A witness bit selects a mask, never a table address or loop bound.
export function fold(words,alpha,scheduled=K) {
  checkRows(words);
  check(alpha instanceof Int8Array &&
    alpha.length===K*TAU && alpha.every(x=>Math.abs(x)<=SPLIFF_ALPHA_MAX));
  const z=new Int16Array(M*TAU);
  check(Number.isInteger(scheduled) && scheduled>=0 && scheduled<=K);
  if (turboEnabled && M===32768 && K<=128 && TAU===14) {
    const offset=wordCount*M*4+alpha.byteLength+16;
    return scratch(offset+z.byteLength+4,({fold14},put,bytes,base)=>{
      for (const group of words) put(group);
      fold14(base,put(alpha),base+offset,scheduled);
      z.set(new Int16Array(bytes.buffer,base+offset,z.length));
      return z;
    });
  }
  for (let row=0;row<M;row++) {
    const start=row*TAU;
    for (let col=0;col<scheduled;col++) {
      const mask=-((words[col>>>5][row]>>>(col&31))&1);
      for (let k=0;k<TAU;k++) z[start+k]+=alpha[col*TAU+k]&mask;
    }
  }
  return z;
}

// Compiled sparse affine rows. Wire 65535 is one, 0..M-1 are W,
// M..65534 refer to earlier rows of V. An empty row copies W[i].
export function parseCone(bytes) {
  const view=new DataView(bytes.buffer,bytes.byteOffset,bytes.length);
  check(view.getUint32(0)===0x434f4e45 && view.getUint16(4,true)===1 &&
    view.getUint16(6,true)===M,'Invalid cone header');
  const rows=new Uint32Array(M+1);
  const wires=[],scales=[];
  let offset=8;
  for (let i=0;i<M;i++) {
    const n=view.getUint8(offset++);
    let weight=0;
    for (let j=0;j<n;j++,offset+=3) {
      const wire=view.getUint16(offset,true),scale=view.getInt8(offset+2);
      check(wire===65535 || wire<M+i,'Non-topological cone wire');
      weight+=Math.abs(scale);
      check(weight<=SPLIFF_MAX_CONE_L1,'Cone weight out of range');
      wires.push(wire); scales.push(scale);
    }
    rows[i+1]=wires.length;
  }
  check(offset===bytes.length,'Trailing cone data');
  return {rows,wires:Uint16Array.from(wires),scales:Int8Array.from(scales)};
}

// Signed bit-sliced addition mod 32. The L1 bound is at most 14 so
// checking all four high bits for zero is equivalent to V in {0,1}.
function evaluateGroup({rows,wires,scales},w,one) {
  check(w instanceof Uint32Array && w.length===M);
  const v=new Uint32Array(M);
  for (let i=0;i<M;i++) {
    const end=rows[i+1];
    if (rows[i]===end) {v[i]=w[i];continue;}
    let a=0,b=0,c=0,d=0,e=0;
    for (let k=rows[i];k<end;k++) {
      const j=wires[k],s=scales[k], x=j===65535 ? one : j<M ? w[j] : v[j-M];
      let u=(s&1) ? x : 0;
      let carry=a&u; a^=u;
      u=(s&2) ? x : 0;
      let next=(b&u)|((b^u)&carry); b^=u^carry; carry=next;
      u=(s&4) ? x : 0;
      next=(c&u)|((c^u)&carry); c^=u^carry; carry=next;
      u=(s&8) ? x : 0;
      next=(d&u)|((d^u)&carry); d^=u^carry;
      e^=((s&16) ? x : 0)^next;
    }
    check((b|c|d|e)===0,'Non-Boolean cone evaluation');
    v[i]=a;
  }
  return v;
}
function columnMask(used) {
  return 2**Math.min(32,Math.max(0,used))-1;
}
export function evaluateCone(cone,words,used=K) {
  checkRows(words);
  return words.map((group,i)=>evaluateGroup(cone,group,columnMask(used-32*i)));
}

// Compute the honest carry witness of Spliff.Cone.trace. For wide rows,
// W[i-1] is reserved for the low carry and W[i] receives the high carry.
// The only negative input term is a complemented bit in a Choose gate.
function traceGroup({rows,wires,scales},input,one) {
  check(input instanceof Uint32Array && input.length===M);
  const w=input.map(x=>x&one),v=new Uint32Array(M);
  for (let i=0;i<M;i++) {
    const start=rows[i],end=rows[i+1];
    if (start===end) {v[i]=w[i];continue;}
    const wide=scales[start]===-4;
    check(wires[start]===i && (wide || scales[start]===-2));
    let a=0,b=0,c=0;
    for (let k=start+(wide?2:1);k<end;k++) {
      const j=wires[k];
      const x=j===65535 ? one : j<M ? w[j] : v[j-M];
      if (scales[k]===-1) {
        const borrow=~a&x;
        c^=~b&borrow; b^=borrow; a^=x;
      } else {
        check(scales[k]===1);
        const carry=a&x;
        c^=b&carry; b^=carry; a^=x;
      }
    }
    if (wide) w[i-1]=v[i-1]=b;
    else check(c===0);
    w[i]=wide ? c : b; v[i]=a;
  }
  return {w,v};
}
export function traceCone(cone,words,used=K) {
  checkRows(words);
  const groups=words.map((group,i)=>traceGroup(cone,group,columnMask(used-32*i)));
  return {w:groups.map(x=>x.w),v:groups.map(x=>x.v)};
}

import * as C from './constants.js';
import {isPerp,perpTrace,propTransition} from './markets.js';
import {sha,concat,unhex,shortHash,un64} from './bytes.js';
import {encodeCovenant,encodeTerms,regimeIndex,noteMessage,nfMessage,spendNodes,venueState,lotMessage} from './spliff-wire.js';

// Each tagged owner and spec adds three blocks to the public schedule.
function covenantBudget({action,branch,asset},ctxLen=0) {
  if (action===C.ACT_CREATE_ORDER || action===C.ACT_CANCEL_ORDER || action===C.ACT_CROSS_PAIR ||
      (action===C.ACT_PROP_AMM && branch===0 && asset===0)) return 0;
  return (action>=C.ACT_AMM_SWAP && action<=C.ACT_PARTITION_REDEEM) ||
    (action===C.ACT_SHIELD_WITHDRAW && ctxLen===72) ? 1 : 2;
}
function messages(s,w,perp,prop) {
  const domain=sha(w.pool),ms=[];
  let budget=covenantBudget(s,w.context.length);
  for (const [side,spend] of [w.left,w.right].entries()) {
    const {sk,note,idx}=spend,pre=noteMessage(domain,note);
    const cov=budget && w.covenants?.[side];
    if (cov) {
      const spec=concat([C.TAG_COV_SPEC],encodeCovenant(cov));
      ms.push(concat([C.TAG_COVENANT],sk,sha(spec)),spec);
      budget--;
    } else ms.push(concat([C.TAG_OWNER_PK],sk));
    ms.push(pre,nfMessage(domain,sk,sha(pre),idx,note.value===0n));
    const dummy=s.action===C.ACT_FILL_ORDER || s.action===C.ACT_CROSS_MINI_PROP || perp || (prop && (s.branch===1 || s.asset===C.ASSET_PROP_LP));
    if (!dummy || side===0) ms.push(...spendNodes(domain,spend).nodes);
  }
  ms.push(noteMessage(domain,w.out0),noteMessage(domain,w.out1));
  if (s.action===C.ACT_CROSS_MINI_PROP || (s.action>=C.ACT_CREATE_ORDER && s.action<=C.ACT_CROSS_PAIR))
    ms.push(concat([C.TAG_ORDER_POL],w.opening,encodeTerms(w.terms)));
  if (s.action===C.ACT_CROSS_PAIR || (s.action===C.ACT_FILL_ORDER && w.context.length===184))
    ms.push(lotMessage(s,w));
  else if (s.action===C.ACT_FILL_ORDER || (s.action>=C.ACT_AMM_SWAP && s.action<=C.ACT_PARTITION_REDEEM))
    ms.push(...venueState(s,w).messages);
  if (perp) ms.push(...perp.messages);
  if (prop) {
    if (!prop.fresh) ms.push(prop.messages[0]);
    ms.push(prop.messages[1]);
    if (s.branch===1 || s.action===C.ACT_CROSS_MINI_PROP) ms.push(prop.curve);
  }
  ms.push(concat(w.pool,w.context));
  return {ms,remaining:budget};
}
const writeWord=(group,offset,word,mask)=>{
  for (let i=0;i<32;i++) group[offset+i]|=-((word>>>i)&1)&mask;
};
function putBig(group,offset,size,x,mask) {
  for (let i=0;i<size;i++) group[offset+i]|=-Number((x>>BigInt(i))&1n)&mask;
}
function readPorts(trace,col,ports,start,size) {
  const w=trace.w[col>>>5];
  const v=trace.v[col>>>5];
  let result=0n;
  for (let i=start+size-1;i>=start;i--) {
    const port=ports[i],word=port<M ? w[port] : v[port-M];
    result=(result<<1n)+BigInt((word>>>(col&31))&1);
  }
  return result;
}

// Materialize the very same SHA block inputs and arithmetic tiles as
// SpliffTrace.column. Reuse the SHA compression loop for chaining values.
export function buildTrace(cone,s,w) {
  const words=Array.from({length:wordCount},()=>new Uint32Array(M)),first=words[0];
  const idx=s.priceE6 ? regimeIndex(s) : Number(s.slot/9000n%16n)*16;
  const cross=s.action===C.ACT_CROSS_MINI_PROP;
  const prop=cross?propTransition({...s,branch:1},{...w,context:w.context.subarray(112)}):
    s.action===C.ACT_PROP_AMM?propTransition(s,w):null;
  const table=prop && s.branch===1 ? prop.curve.subarray(24,56) :
    unhex(s.branch===1?w.terms.alternative:w.terms.allow);
  const tables=[table,w.covenants?.[0]?.lut??table,w.covenants?.[1]?.lut??table];
  if (cross) tables.push(prop.curve.subarray(24,56));
  const perp=isPerp(s.action)?perpTrace(s,w):null;
  const sums=perp?.sums??[[w.left.note.value,w.right.note.value],[w.out0.value,w.out1.value],
    [w.sold,w.out1.value],[w.earliest,w.terms.interval]];
  // The frozen cone has nine sum tiles, including five legacy assets.
  if (!perp) for (let i=0;i<5;i++)
    sums.push([w.left,w.right].map(sp=>sp.note.asset===i ? sp.note.value : 0n));
  putBig(first,29840,8,BigInt(idx),-1);
  for (let i=0;i<32;i++) putBig(first,29848+8*i,8,BigInt(table[i]),-1);
  for (let i=0;i<sums.length;i++) {
    putBig(first,30869+198*i,66,sums[i][0],-1);
    putBig(first,30935+198*i,66,sums[i][1],-1);
  }
  for (let i=1;i<wordCount;i++) words[i].set(first);
  for (let k=1;k<tables.length;k++) for (let bit=0;bit<256;bit++) {
    const value=(tables[k][bit>>>3]>>>(bit&7))&1;
    first[29848+bit]=(first[29848+bit]&~(1<<k))|(value<<k);
  }
  const digests=[];
  let col=0;
  const {ms,remaining}=messages(s,w,perp,prop);
  for (const msg of ms) {
    const digest=shortHash(msg,undefined,0,(state,bytes,pos)=>{
      check(col<K,'Witness exceeds compression grid');
      const group=words[col>>>5],mask=1<<(col&31);
      for (let i=0;i<8;i++) writeWord(group,32*i,state[i],mask);
      for (let i=0;i<16;i++) writeWord(group,256+32*i,bytes.getUint32(pos+4*i),mask);
      col++;
    });
    digests.push([col-1,new DataView(digest.buffer)]);
  }
  // A tagged owner adds one SHA block and its spec adds two. Reserve
  // their zero columns even when the priced witness leaves a slot empty.
  const used=col,scheduled=used+(s.priceE6>0n?3*remaining:0);
  check(scheduled<=K,'Schedule exceeds compression grid');
  const products=prop ? [[prop.m.a,s.priceE6],[prop.n.a,s.priceE6],
    [2n*(s.asset===0?prop.sell:prop.buy)+w.received,w.received],
    [w.sold,prop.m.supply],[w.received,prop.m.supply],[prop.shares,prop.m.a],
    [prop.shares,prop.m.b],[s.confE6,10000n]] : perp?.products??[[s.priceE6,w.sold],[s.confE6,10000n],[s.priceE6,w.terms.maxConfBps],[w.received,1000000n]];
  if (cross) products.push([w.sold,s.priceE6],[s.priceE6,w.terms.maxConfBps],[w.received,1000000n]);
  if (s.action===C.ACT_FILL_ORDER) {
    const externalPair=s.asset ? [0n,w.sold] : [w.sold,0n];
    products.push(w.reserves,w.context.length===184 ? externalPair : venueState(s,w).pair);
  }
  if (s.action===C.ACT_AMM_SWAP) products.push([w.terms.lower,w.terms.upper],venueState(s,w).pair);
  const expected=[];
  for (let i=0;i<scheduled;i++) {
    const [x,y]=products[i>>>2]??(prop?[w.sold,s.priceE6]:perp?[0n,0n]:[w.terms.slice,BigInt(i>>>2)]);
    const shift=BigInt(16*(i%4)),acc=(x% (1n<<shift)*y)>>shift;
    const group=words[i>>>5];
    putBig(group,27648,16,x>>shift,1<<(i&31));
    putBig(group,27664,64,y,1<<(i&31));
    putBig(group,27728,64,acc,1<<(i&31));
    expected.push((acc+((x>>shift)&65535n)*y)*BigInt((i-used)>>>31));
  }
  const trace=traceCone(cone,words,used);
  for (const [i,output] of digests) for (let j=0;j<8;j++)
    check(readPorts(trace,i,C.PORT_DIGEST,32*j,32)===BigInt(output.getUint32(4*j)),'SHA routing failed');
  for (let i=0;i<scheduled;i++) check(readPorts(trace,i,C.PORT_PRODUCT,0,80)===expected[i],'Product routing failed');
  for (let i=0;i<sums.length;i++) check(readPorts(trace,0,C.PORT_SUMS,66*i,66)===sums[i][0]+sums[i][1],'Sum routing failed');
  for (const [k,lut] of tables.entries())
    check(readPorts(trace,k,C.PORT_SELECTED,0,1)===BigInt((lut[idx>>3]>>(idx&7))&1),'LUT routing failed');
  return {...trace,used,scheduled};
}

// Match Cone.decodeMatcher, including the immutable guest row offsets.
// A successful pin authenticates bytes only, never the maker's economics.
export function matcherDigest(bytes) {
  const template=parseCone(un64(C.CONE_BASE64)),dag=parseCone(bytes);
  check(dag.rows.every((off,i)=>off===template.rows[i]),'Matcher row layout differs from the guest');
  check(dag.scales.every(a=>[-4,-2,-1,1].includes(a)),'Unsupported matcher coefficient');
  return sha(bytes);
}
