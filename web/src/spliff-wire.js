// SPDX-License-Identifier: AGPL-3.0-only
import * as C from './constants.js';
import {isPerp,checkPerp,checkProp} from './markets.js';
import {check,concat,le,hex,unhex,random,sha,utf8} from './bytes.js';

export const asKey=k=>{
  check(k instanceof Uint8Array && k.length===32,'Expected a 32-byte field');
  return k;
};
export const zero=new Uint8Array(32);
export const u64=x=>le(x,8);
export function unsigned(value) {
  check(typeof value==='bigint' || Number.isSafeInteger(value) ||
    (typeof value==='string' && /^[0-9]{1,20}$/.test(value)),'Expected an unsigned integer');
  const n=BigInt(value);
  check(n>=0n && n<1n<<64n,'Value outside u64 range');
  return n;
}
export function decimalE6(text) {
  check(/^\d{1,14}(?:\.\d{1,6})?$/.test(text),'Use a decimal with up to six fractional digits');
  const [whole,fraction='']=text.split('.');
  return unsigned(BigInt(whole)*1000000n+BigInt(fraction.padEnd(6,'0')));
}
export function formatE6(value) {
  const n=unsigned(value);
  return (String(n/1000000n)+'.'+String(n%1000000n).padStart(6,'0')).replace(/\.?0+$/,'');
}
export const magic=concat(le(C.SPLIFF_PROOF_MAGIC_U32),[0]);
export function checkProofFrame(proof) {
  check(proof instanceof Uint8Array && proof.length===C.WIRE_SIZE &&
    magic.every((x,i)=>x===proof[i]) && !(proof[5]|proof[6]|proof[7]),'Invalid SPLF frame');
}
const fields=['domain','anchor','nf0','nf1','cm0','cm1','terms'];
const values=['amountIn','amountOut','priceE6','confE6','slot','remaining','nextSlot'];
export function encodeStatement(s) {
  const flags=[s.action,s.asset,s.branch??0];
  check(flags.every(x=>Number.isInteger(x) && x>=0 && x<256),'Invalid statement flags');
  const bytes=concat(magic,flags,...fields.map(k=>asKey(s[k])),
    ...values.map(k=>u64(unsigned(s[k]??0n))));
  decodeStatement(bytes);
  return bytes;
}
export function decodeStatement(bytes) {
  check(bytes instanceof Uint8Array && bytes.length===C.SPLIFF_STATEMENT_BYTES &&
    magic.every((x,i)=>x===bytes[i]),'Invalid SPLF statement');
  const view=new DataView(bytes.buffer,bytes.byteOffset,bytes.length);
  const s={action:bytes[C.S_ACTION],asset:bytes[C.S_ASSET],branch:bytes[C.S_BRANCH]};
  for (const [i,k] of fields.entries()) s[k]=bytes.slice(C.S_DOMAIN+32*i,C.S_DOMAIN+32*(i+1));
  for (const [i,k] of values.entries()) s[k]=view.getBigUint64(C.S_IN+8*i,true);
  check(s.action>=C.ACT_SHIELD_DEPOSIT && s.action<=C.ACT_CROSS_MINI_PROP && s.asset<C.NUM_SHIELDED_ASSETS);
  check(s.branch===0 || (s.action===C.ACT_CROSS_MINI_PROP && s.branch===128) || (s.action===C.ACT_FILL_ORDER && [1,128].includes(s.branch)) ||
    (s.branch===1 && [C.ACT_PERP_SETTLE,C.ACT_PROP_AMM].includes(s.action)));
  check((s.amountIn>0n)===(s.action===C.ACT_SHIELD_DEPOSIT) &&
    (s.amountOut>0n)===(s.action===C.ACT_SHIELD_WITHDRAW) &&
    !s.remaining && !s.nextSlot,'Unexpected public amount or schedule');
  check([s.domain,s.nf0,s.nf1,s.cm0,s.cm1].every(x=>x.some(Boolean)) &&
    hex(s.nf0)!==hex(s.nf1) && hex(s.cm0)!==hex(s.cm1),'Invalid commitments or nullifiers');
  if ([C.ACT_FILL_ORDER,C.ACT_CROSS_PAIR,C.ACT_CROSS_MINI_PROP].includes(s.action)) check(s.priceE6>0n);
  if (s.action>=C.ACT_CREATE_ORDER && s.action<=C.ACT_CROSS_PAIR) check(s.terms.some(Boolean));
  return s;
}

export function merkleParent4(children) {
  check(children.length===C.SPLIFF_TREE_ARITY);
  return sha([C.TAG_MERKLE_NODE],...children.map(asKey));
}
const empty=[zero];
for (let i=0;i<C.SPLIFF_TREE_DEPTH;i++) empty.push(merkleParent4(Array(4).fill(empty[i])));
export function merkleTree(leaves) {
  check(leaves.length<=C.SPLIFF_TREE_CAPACITY,'Tree full');
  const layers=[leaves.map(asKey)];
  for (let level=0;level<C.SPLIFF_TREE_DEPTH;level++) {
    const row=layers[level],next=[];
    for (let i=0;i<row.length;i+=4)
      next.push(merkleParent4(Array.from({length:4},(_,j)=>row[i+j]??empty[level])));
    layers.push(next);
  }
  const anchor=layers.at(-1)[0]??empty.at(-1);
  function path(index) {
    check(Number.isInteger(index) && index>=0 && index<leaves.length,'Missing leaf');
    const siblings=[];
    for (let level=0;level<C.SPLIFF_TREE_DEPTH;level++,index>>>=2) {
      const row=layers[level];
      for (let j=0;j<4;j++) if (j!==(index&3)) siblings.push(row[index-(index&3)+j]??empty[level]);
    }
    return siblings;
  }
  return {anchor,path};
}
export function pathRoot(cm,index,path) {
  check(Number.isInteger(index) && index>=0 && index<C.SPLIFF_TREE_CAPACITY &&
    path.length===C.SPLIFF_TREE_DEPTH*3,'Invalid Merkle path');
  let node=asKey(cm);
  for (let i=0;i<path.length;i+=3,index>>>=2) {
    const children=path.slice(i,i+3);
    children.splice(index&3,0,node);
    node=merkleParent4(children);
  }
  return node;
}
export function regimeIndex({slot,confE6,priceE6}) {
  const price=unsigned(priceE6);
  check(price>0n,'Price must be positive');
  const bps=(unsigned(confE6)*10000n+price-1n)/price;
  return Number((unsigned(slot)/9000n)%16n)*16+Number(bps>15n?15n:bps);
}
export function packTable(bits) {
  check(bits.length===256 && bits.every(x=>x===0 || x===1),'Expected 256 regime cells');
  const out=new Uint8Array(32);
  for (let i=0;i<256;i++) out[i>>>3]|=bits[i]<<(i&7);
  return hex(out);
}
const policyFields=['lower','upper','altLower','altUpper','maxConfBps','slipBps','locked','minOut','expiry','slice','interval'];
export function encodeTerms(p) {
  return concat([p.kind],...policyFields.map(k=>u64(unsigned(p[k]))),
    unhex(p.inbox),unhex(p.allow),unhex(p.alternative));
}
function checkTerms(p) {
  check([0,1,2].includes(p.kind) && p.lower<=p.upper && p.altLower<=p.altUpper &&
    p.maxConfBps<=10000n && p.slipBps<=10000n && p.minOut>0n && p.locked>0n &&
    p.expiry>0n && unhex(p.allow).some(Boolean) && unhex(p.inbox).some(Boolean) &&
    (p.kind===1)===unhex(p.alternative).some(Boolean),'Invalid strategy, empty table or price range');
  if (p.kind===2) check(p.slice>0n && p.slice<p.locked && p.locked%p.slice===0n && p.interval>0n,
    'Use two or more equal slices and a positive interval');
  else check(!p.slice && !p.interval,'Only DCA orders have slices');
}
export function policyCommit(p,opening) {
  checkTerms(p);
  return sha([C.TAG_ORDER_POL],asKey(opening),encodeTerms(p));
}
export function delegate(policy,key) {
  const salt=random(32),opening=sha([C.TAG_FILL_SALT],asKey(key),salt,sha(encodeTerms(policy)));
  return {version:1,policy,salt:hex(salt),opening:hex(opening),policyCommit:hex(policyCommit(policy,opening))};
}
// Preserve all 64 bits in JSON integer tokens, including in older engines
// without JSON.rawJSON. Only the specified numeric fields bypass quoting.
export function encodeDelegate(bundle) {
  const {policy,version,salt,opening,policyCommit:commit}=bundle;
  check(version===1 && hex(policyCommit(policy,unhex(opening)))===commit);
  unhex(salt);
  const values=policyFields.map(k=>JSON.stringify(k)+':'+unsigned(policy[k]));
  const meta=JSON.stringify({kind:policy.kind,inbox:policy.inbox,allow:policy.allow,alternative:policy.alternative});
  const header=JSON.stringify({version,salt,opening,policyCommit:commit});
  return header.slice(0,-1)+',"policy":'+meta.slice(0,-1)+','+values.join(',')+'}}';
}

export function encodeCovenant(c) {
  check(c.minSlot<=c.maxSlot && c.conf<=10000n && asKey(c.salt).some(Boolean),'Invalid covenant');
  return concat(u64(c.cap),u64(c.minSlot),u64(c.maxSlot),le(c.mask),le(c.conf),asKey(c.lut),c.salt);
}
export const covenantCommit=c=>sha([C.TAG_COV_SPEC],encodeCovenant(c));
export const ownerPk=(sk,c)=>c?sha([C.TAG_COVENANT],asKey(sk),covenantCommit(c)):sha([C.TAG_OWNER_PK],asKey(sk));
export function permits(c,s,value) {
  encodeCovenant(c);
  const i=regimeIndex(s);
  return s.action>=1 && s.action<=C.ACT_CROSS_MINI_PROP && !!(c.mask & (1n<<BigInt(s.action))) &&
    unsigned(value)<=c.cap && s.slot>=c.minSlot && s.slot<=c.maxSlot &&
    s.confE6*10000n<=s.priceE6*c.conf && !!(c.lut[i>>>3]&(1<<(i&7)));
}
const covMagic=utf8('COV1');
function covenantSuffix([left,right]=[]) {
  const record=c=>c?encodeCovenant(c):new Uint8Array(96);
  return left||right?concat(covMagic,record(left),record(right)):new Uint8Array();
}
export function noteMessage(domain,{asset,value,pk,salt}) {
  check(Number.isInteger(asset) && asset>=0 && asset<C.NUM_SHIELDED_ASSETS,'Unknown asset');
  return concat([C.TAG_NOTE_COMMIT],asKey(domain),[asset],u64(unsigned(value)),asKey(pk),asKey(salt));
}
export const noteCommit=(domain,note)=>sha(noteMessage(domain,note));
export const nfMessage=(domain,sk,cm,index,dummy=false)=>concat([dummy?C.TAG_DUMMY_NF:C.TAG_NULLIFIER],
  asKey(domain),asKey(sk),asKey(cm),le(index));
export const nullifier=(...args)=>sha(nfMessage(...args));
export function balanced(inputs,outputs) {
  const sums=Array(C.NUM_SHIELDED_ASSETS).fill(0n);
  for (const [notes,sign] of [[inputs,1n],[outputs,-1n]]) for (const n of notes) {
    check(Number.isInteger(n.asset) && n.asset>=0 && n.asset<sums.length,'Invalid asset');
    sums[n.asset]+=unsigned(n.value)*sign;
  }
  return sums.every(x=>x===0n);
}

export function checkOrder(p,obs,received,branch=0,remaining=p.locked,nextSlot=0n,asset=0,decA=0,decB=0) {
  check([decA,decB].every(x=>Number.isInteger(x) && x>=0 && x<=18) && Math.abs(decA-decB)<=12,
    'Invalid mint decimals');
  const scaleA=10n**BigInt(Math.max(0,decB-decA)),scaleB=10n**BigInt(Math.max(0,decA-decB));
  const {priceE6:price,confE6:conf,slot}=obs;
  const index=regimeIndex(obs);
  for (const k of policyFields) unsigned(p[k]);
  checkTerms(p);
  check((branch===0 || (p.kind===1 && branch===1)),'Invalid order branch');
  check(price>0n && p.maxConfBps<=10000n && conf*10000n<=price*p.maxConfBps,'Confidence exceeds maximum');
  check(slot<=p.expiry && slot>=nextSlot,'Outside the execution window');
  check(p.lower<=p.upper && p.altLower<=p.altUpper,'Inverted price band');
  const [lo,hi,table]=branch ? [p.altLower,p.altUpper,p.alternative] : [p.lower,p.upper,p.allow];
  check(price>=lo && price<=hi,'Price outside the selected band');
  check((unhex(table)[index>>>3]>>(index&7))&1,'The selected cell blocks this fill');
  if (asset===1 && obs.action!==C.ACT_CROSS_MINI_PROP) {
    check(remaining===p.locked && received>=p.minOut &&
      remaining*scaleB*1000000n*(10000n-p.slipBps)<=received*scaleA*price*10000n,'Reverse fill outside limits');
    return {index,sold:remaining,remaining:0n,nextSlot:0n};
  }
  const sold=p.kind===2 ? p.slice : p.locked;
  check(sold>0n && sold<=remaining && remaining<=p.locked,'Invalid amount or slice');
  check(remaining%sold===0n,'Invalid remaining amount');
  check(p.minOut>0n && unsigned(received)>=p.minOut,'Output below minimum');
  check(p.slipBps<=10000n && (asset===1 ?
    sold*scaleB*1000000n*(10000n-p.slipBps)<=received*scaleA*price*10000n :
    sold*scaleA*price*(10000n-p.slipBps)<=received*scaleB*10000000000n),
    'Output exceeds slippage tolerance');
  return {index,sold,remaining:remaining-sold,nextSlot:remaining>sold?unsigned(slot+p.interval):0n};
}

// The witness wire stays local to the page and worker. It is deliberately
// separate from both export formats. Quad paths carry all four children.
export function encodeWitness(w) {
  const note=n=>concat([n.asset],u64(n.value),asKey(n.pk),asKey(n.salt));
  const spend=s=>concat(note(s.note),asKey(s.sk),le(s.idx),...s.path.flat().map(asKey));
  return concat(w.pool,spend(w.left),spend(w.right),note(w.out0),note(w.out1),
    encodeTerms(w.terms),asKey(w.opening),u64(w.sold),u64(w.received),u64(w.earliest),w.context,
    ...(w.reserves??[]).map(u64),w.tail??[],covenantSuffix(w.covenants));
}
export const spendBytes=73+32+4+C.SPLIFF_TREE_DEPTH*128;
export const witnessPrefixBytes=64+2*spendBytes+2*73+185+32+3*8;
export function decodeWitness(bytes) {
  const sizes=[0,32,72,80,104,112,128,176+16,184+16,160+256,272+256,96+368,208+368].map(n=>witnessPrefixBytes+n);
  const base=sizes.includes(bytes.length)?bytes.length:bytes.length-196;
  check(bytes instanceof Uint8Array && sizes.includes(base),'Invalid witness length');
  const v=new DataView(bytes.buffer,bytes.byteOffset,bytes.length);
  let pos=0;
  const take=n=>bytes.subarray(pos,(pos+=n));
  const word=()=>v.getBigUint64((pos+=8)-8,true);
  const note=()=>({asset:bytes[pos++],value:word(),pk:take(32),salt:take(32)});
  const spend=()=>({note:note(),sk:take(32),idx:v.getUint32((pos+=4)-4,true),
    path:Array.from({length:C.SPLIFF_TREE_DEPTH},()=>Array.from({length:4},()=>take(32)))});
  const pool=take(64),left=spend(),right=spend(),out0=note(),out1=note();
  const terms={kind:bytes[pos++]};
  for (const k of policyFields) terms[k]=word();
  for (const key of ['inbox','allow','alternative']) terms[key]=hex(take(32));
  const opening=take(32),sold=word(),received=word(),earliest=word();
  const extra=base-pos,fill=extra===176+16 || extra===184+16;
  const tailSize=extra===160+256 || extra===272+256?256:extra===96+368 || extra===208+368?368:0;
  const context=take(fill?extra-16:extra-tailSize);
  const reserves=fill?[word(),word()]:undefined,tail=take(tailSize);
  let covenants;
  if (base!==bytes.length) {
    check(hex(take(4))===hex(covMagic),'Invalid covenant marker');
    covenants=Array.from({length:2},()=>{
      if (!bytes.subarray(pos,pos+96).some(Boolean)) {take(96);return null;}
      const small=()=>BigInt(v.getUint32((pos+=4)-4,true));
      return {cap:word(),minSlot:word(),maxSlot:word(),mask:small(),conf:small(),lut:take(32),salt:take(32)};
    });
    check(covenants.some(Boolean),'Empty covenant extension');
  }
  return {pool,left,right,out0,out1,terms,opening,sold,received,earliest,context,reserves,tail,covenants};
}
export function spendNodes(d,spend) {
  let at=spend.idx,node=noteCommit(d,spend.note);
  const nodes=[];
  for (const quad of spend.path) {
    const children=quad.slice();
    children[at&3]=node;
    nodes.push(concat([C.TAG_MERKLE_NODE],...children));
    node=merkleParent4(children);
    at>>>=2;
  }
  return {root:node,nodes};
}
export function checkWitness(s,w) {
  const d=sha(w.pool);
  const same=(x,y)=>check(hex(x)===hex(y),'Opening mismatch');
  const expectedCtx=[0,32,0,32,32,176,80,112,104,104,104,96,208,208,208,160,272][s.action];
  const cross=s.action===C.ACT_CROSS_MINI_PROP;
  const external=s.action===C.ACT_FILL_ORDER && w.context.length===184;
  const delegated=s.action===C.ACT_CANCEL_ORDER && w.context.length===112;
  check(w.context.length===expectedCtx || external || delegated ||
    (s.action===C.ACT_CREATE_ORDER && w.context.length===128) ||
    (s.action===C.ACT_SHIELD_WITHDRAW && w.context.length===72),'Invalid domain context');
  check((s.action===C.ACT_FILL_ORDER)===!!w.reserves,'Missing or unexpected pool opening');
  check((w.tail?.length??0)===(isPerp(s.action)?368:cross || s.action===C.ACT_PROP_AMM?256:0),'Wrong private tail');
  check(isPerp(s.action) || [w.left.note,w.right.note,w.out0,w.out1].every(n=>n.asset!==C.ASSET_PERP_POS),
    'Positions require a lease transition');
  same(s.domain,sha(w.pool,w.context));
  if ([C.ACT_FILL_ORDER,C.ACT_CANCEL_ORDER,C.ACT_CROSS_PAIR].includes(s.action))
    same(w.context.subarray(32,64),noteCommit(d,w.left.note));
  for (const [spend,nf,c] of [[w.left,s.nf0,w.covenants?.[0]],[w.right,s.nf1,w.covenants?.[1]]]) {
    const {sk,note,idx}=spend;
    check(idx<C.SPLIFF_TREE_CAPACITY);
    same(ownerPk(sk,c),note.pk);
    if (c) check(permits(c,s,note.value),'Covenant refused this spend');
    same(nullifier(d,sk,noteCommit(d,note),idx,note.value===0n),nf);
    if (note.value) same(spendNodes(d,spend).root,s.anchor);
  }
  same(noteCommit(d,w.out0),s.cm0);
  same(noteCommit(d,w.out1),s.cm1);
  const a=s.asset,t=w.terms,inputs=[w.left.note,w.right.note],outputs=[w.out0,w.out1];
  const primary=inputs[0].asset===a && !inputs[1].value;
  const before=inputs[0].value;
  if (cross) {
    same(w.context.subarray(32,64),policyCommit(t,w.opening));
    same(w.context.subarray(64,96),noteCommit(d,w.left.note));
    if (s.branch===128) same(w.out1.pk,w.left.note.pk);
    checkProp({...s,branch:1},{...w,context:w.context.subarray(112)},regimeIndex(s));
  }
  if (cross || [C.ACT_FILL_ORDER,C.ACT_CROSS_PAIR,C.ACT_CANCEL_ORDER].includes(s.action)) {
    const ctx=new DataView(w.context.buffer,w.context.byteOffset+(cross?32:0));
    const generation=ctx.getBigUint64(64,true),last=ctx.getBigUint64(72,true);
    if (t.kind===2) check(generation*t.slice+before===t.locked &&
      (generation===0n ? last===0n : last+t.interval<=w.earliest),'Invalid DCA generation');
    else check(before===t.locked && !generation);
  }
  if (s.action===C.ACT_CROSS_PAIR) same(w.context.subarray(80,112),sha(lotMessage(s,w)));
  if (isPerp(s.action)) {checkPerp(s,w,noteCommit(d,w.left.note));return true;}
  if (s.action===C.ACT_PROP_AMM) {checkProp(s,w,regimeIndex(s));return true;}
  const venue=!cross && s.action>=C.ACT_AMM_SWAP ? venueState(s,w) : null;
  const flow=(asset,value)=>({asset,value});
  const conserve=(credits=[],debits=[])=>check(balanced([...inputs,...credits],[...outputs,...debits]),'Unbalanced notes');
  if (s.action>=C.ACT_CREATE_ORDER && s.action<=C.ACT_CROSS_PAIR) same(policyCommit(t,w.opening),s.terms);
  switch (s.action) {
    case C.ACT_SHIELD_DEPOSIT:
      check(a<=1 && inputs.every(n=>!n.value)); conserve([flow(a,s.amountIn)]); break;
    case C.ACT_SHIELD_TRANSFER:
      check(inputs.some(n=>n.value)); conserve(); break;
    case C.ACT_SHIELD_WITHDRAW:
      check(a<=1); conserve([],[flow(a,s.amountOut)]); break;
    case C.ACT_CREATE_ORDER:
      check(w.out1.asset===a && w.out1.value===t.locked); conserve(); break;
    case C.ACT_CROSS_MINI_PROP:
    case C.ACT_FILL_ORDER:
    case C.ACT_CROSS_PAIR: {
      check(primary && a<=1 && hex(w.out0.pk)===t.inbox && w.out0.asset===1-a &&
        w.out0.value===w.received && w.out1.asset===a && w.out1.value+w.sold===before);
      if (external) {
        const ctx=w.context,v=new DataView(ctx.buffer,ctx.byteOffset,ctx.length);
        check(w.sold>0n && w.received>0n && w.right.note.salt.some(Boolean) &&
          ctx.subarray(80,112).some(Boolean) && !ctx.subarray(178).some(Boolean) &&
          v.getBigUint64(152,true)===w.sold && v.getBigUint64(160,true)===w.received &&
          v.getBigUint64(168,true)===t.expiry && w.reserves.every(x=>x===0n),'Invalid external fill');
        same(ctx.subarray(112,144),sha(lotMessage(s,w)));
        same(ctx.subarray(144,152),utf8('SPLFDEX1'));
      }
      const fill=checkOrder(t,s,w.received,s.branch%128,before,w.earliest,a,external?w.context[176]:0,external?w.context[177]:0);
      check(fill.sold===w.sold && (fill.remaining>0n)===(s.branch===128),'Invalid fill schedule');
      if (s.action===C.ACT_FILL_ORDER && !external) venueState(s,w);
      if (s.action===C.ACT_CROSS_PAIR) check(a===0 ? w.sold*s.priceE6===w.received*1000000n : w.sold*1000000n===w.received*s.priceE6);
      conserve([flow(1-a,w.received)],[flow(a,w.sold)]);
      break;
    }
    case C.ACT_CANCEL_ORDER:
      check(primary && before>0n);
      if (delegated) check(w.out0.asset===a && hex(w.out0.pk)===t.inbox &&
        w.out0.value===before && !w.out1.value,'Invalid delegated refund');
      conserve(); break;
    case C.ACT_AMM_SWAP:
      check((venue.fresh || primary) && a<=1 && w.sold>0n && w.received>0n);
      if (venue.fresh) conserve([],[flow(0,w.sold),flow(1,w.received)]);
      else conserve([flow(1-a,w.received)],[flow(a,w.sold)]);
      break;
    case C.ACT_PARTITION_MINT:
      check(a===C.ASSET_MINT_A && w.sold>0n);
      conserve([flow(2,w.sold),flow(3,w.sold)],[flow(a,w.sold)]); break;
    case C.ACT_PARTITION_REDEEM:
      check(w.sold>0n && a===C.ASSET_MINT_A && [2,3].includes(inputs[0].asset) &&
        new DataView(w.context.buffer,w.context.byteOffset).getBigUint64(96,true)===BigInt(inputs[0].asset));
      conserve([flow(a,w.sold)],[flow(inputs[0].asset,w.sold)]); break;
    default: throw new Error('Unsupported action');
  }
  return true;
}

export function lotMessage(s,w) {
  const [a,b]=s.asset?[w.received,w.sold]:[w.sold,w.received];
  return concat([C.TAG_CROSS_LOT],u64(a),u64(b),w.right.note.salt);
}
export const stateMessage=(vault,a,b)=>concat([C.TAG_AMM_STATE],u64(a),u64(b),asKey(vault));
export function venueState(s,w) {
  const fill=s.action===C.ACT_FILL_ORDER;
  const [x,y]=fill ? w.reserves : [w.terms.lower,w.terms.upper];
  const ctx=fill ? w.context.subarray(80) : w.context;
  const old=ctx.subarray(32,64),successor=ctx.subarray(64,96),fresh=!old.some(Boolean);
  const msg=(a,b)=>stateMessage(w.pool.subarray(32),a,b);
  if (fill) check(!fresh && ctx.subarray(0,32).some(Boolean) && successor.some(Boolean) &&
    hex(old)!==hex(successor) && x>0n && y>0n &&
    w.sold>0n && w.received>0n,'Fill requires an existing funded AMM');
  let a=x,b=y;
  if (fill || s.action===C.ACT_AMM_SWAP) {
    if (fresh) {a=w.sold;b=w.received;}
    else if (s.asset===0) {a+=w.sold;b-=w.received;}
    else {a-=w.received;b+=w.sold;}
  } else if (s.action===C.ACT_PARTITION_MINT) {a+=w.sold;b+=w.sold;}
  else if (w.left.note.asset===2) a-=w.sold;
  else b-=w.sold;
  if (fill) check(a>0n && b>0n && a*b>=x*y,'Invalid funded fill reserves');
  const next=msg(a,b);
  check(s.asset<=1 && hex(sha(next))===hex(successor) &&
    (fresh ? x===0n && y===0n : hex(sha(msg(x,y)))===hex(old)),'Invalid reserve commitment');
  if (s.action!==C.ACT_PARTITION_REDEEM) check(!ctx.subarray(96).some(Boolean));
  if (s.action===C.ACT_PARTITION_MINT) check(x===y);
  if (s.action===C.ACT_AMM_SWAP) {
    if (fresh) check(s.asset===0 && w.left.note.asset===0 && w.right.note.asset===1 &&
      w.left.note.value===w.sold && w.right.note.value===w.received);
    else {
      const [src,dst]=s.asset?[y,x]:[x,y];
      check(src>0n && dst>0n && w.received===dst*w.sold/(src+w.sold) && x*y<=a*b,'Invalid constant product');
    }
  }
  return {fresh,pair:[a,b],messages:fresh?[next]:[msg(x,y),next]};
}
