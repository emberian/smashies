// SPDX-License-Identifier: AGPL-3.0-only
// Local note ledger. Balances are derived from unspent openings. The
// browser never sends a key, order or transaction to a network endpoint.
import {concat,b64,un64,hex,unhex,check,random,utf8,sha} from '../src/bytes.js';
import * as C from '../src/constants.js';
import {marketBytes,marketHash,positionBytes,positionNote,payoff} from '../src/markets.js';
import {ACT_FILL_ORDER,SPLIFF_TREE_CAPACITY,SPLIFF_ROOT_HISTORY} from '../src/constants.js';
import {zero,RULE_FLAG_RECURSIVE_CHANGE,checkWitness,encodeStatement,encodeWitness,delegate,checkOrder,u64,unsigned,ownerPk,noteCommit,nullifier,merkleTree,merkleParent4,pathRoot,balanced,stateMessage} from '../src/spliff-wire.js';

export const assets=['A','B','YES','NO','AMM-LP','PERP-POS','PERP-LP','PROP-LP'];
export const fixture={slot:400000000n,priceE6:164200000n,confE6:110000n};
const id=()=>hex(random(32));
export const domain=v=>sha(unhex(v.program),unhex(v.address));
export const tree=v=>merkleTree(v.notes.map(n=>unhex(n.cm)));
export const noteOf=(v,n)=>({asset:n.asset,value:unsigned(n.value),salt:unhex(n.salt),pk:ownerPk(unhex(v.secret))});
export const unspent=v=>v.notes.filter(n=>n.value!=='0' && !v.spent.includes(n.nf));
export const balance=(v,asset)=>unspent(v).reduce((sum,n)=>n.asset===asset?sum+BigInt(n.value):sum,0n);

function derive(v,n,index) {
  const d=domain(v),note=noteOf(v,n);
  const cm=noteCommit(d,note);
  const nf=nullifier(d,unhex(v.secret),cm,index,note.value===0n);
  return {...n,index,cm:hex(cm),nf:hex(nf)};
}
function appendPair(v,left,right) {
  check(v.notes.length+2<=SPLIFF_TREE_CAPACITY,'Epoch tree full');
  const notes=[left,right].map(({asset,value},i)=>
    derive(v,{asset,value:String(unsigned(value)),salt:id()},v.notes.length+i));
  v.notes.push(...notes);
  v.roots.push(hex(tree(v).anchor));
  if (v.roots.length>SPLIFF_ROOT_HISTORY) v.roots.shift();
}
export function newVault() {
  const v={program:id(),address:id(),secret:id(),notes:[],spent:[],roots:[],pool:['1000000000','164200000000']};
  const amounts=[26500000n,8420000000n,20000000n,20000000n,750000n,0n];
  for (let i=0;i<6;i+=2) appendPair(v,{asset:i,value:amounts[i]},{asset:(i+1)%5,value:amounts[i+1]});
  return v;
}
export function authenticate(v,n) {
  const {anchor,path}=tree(v);
  const path32=path(n.index);
  const {cm,nf}=derive(v,n,n.index);
  check(cm===n.cm && nf===n.nf && !v.spent.includes(nf) &&
    hex(pathRoot(unhex(cm),n.index,path32))===hex(anchor) &&
    hex(anchor)===v.roots.at(-1),'Stale or invalid opening');
  return path32;
}
export function splitNote(v,n,amount) {
  authenticate(v,n);
  check(n.asset!==C.ASSET_PERP_POS,'Position requires a lease');
  check(unsigned(amount)>0n && amount<BigInt(n.value),'Enter less than the note value');
  const left={asset:n.asset,value:amount},right={asset:n.asset,value:BigInt(n.value)-amount};
  check(balanced([n],[left,right]),'Conservation failed');
  appendPair(v,left,right);
  v.spent.push(n.nf);
}

// Explicit local venue simulation, separate from the SPLF proof worker.
export function quote(v,asset,amount) {
  check(asset===0 || asset===1);
  const x=unsigned(v.pool[asset]), y=unsigned(v.pool[1-asset]);
  return unsigned(amount)*y/(x+amount);
}
export function swap(v,asset,amount,minOut) {
  const n=unspent(v).find(n=>n.asset===asset && BigInt(n.value)>=amount);
  check(n && amount>0n,'Choose an amount covered by one note');
  authenticate(v,n);
  const out=quote(v,asset,amount);
  check(out>0n && out>=unsigned(minOut),'Below minimum output');
  const next=[...v.pool];
  next[asset]=String(unsigned(BigInt(next[asset])+amount));
  next[1-asset]=String(BigInt(next[1-asset])-out);
  check(BigInt(next[0])*BigInt(next[1])>=BigInt(v.pool[0])*BigInt(v.pool[1]));
  appendPair(v,{asset,value:BigInt(n.value)-amount},{asset:1-asset,value:out});
  v.spent.push(n.nf);
  v.pool=next;
  return out;
}

async function backupKey(pass,salt) {
  check(pass.length>=12,'Use at least 12 characters');
  const key=await crypto.subtle.importKey('raw',utf8(pass),'PBKDF2',false,['deriveKey']);
  return crypto.subtle.deriveKey({name:'PBKDF2',salt,iterations:600000,hash:'SHA-256'},key,
    {name:'AES-GCM',length:256},false,['encrypt','decrypt']);
}
const backupVersion='smashies.vault.splf.1';
export async function backup(v,pass) {
  const salt=random(16),iv=random(12);
  const key=await backupKey(pass,salt);
  const bytes=await crypto.subtle.encrypt({name:'AES-GCM',iv,additionalData:utf8(backupVersion)},key,utf8(JSON.stringify(v)));
  return {version:backupVersion,salt:b64(salt),iv:b64(iv),ciphertext:b64(new Uint8Array(bytes))};
}
export async function restore(file,pass) {
  check(file.version===backupVersion,'Unsupported backup');
  const key=await backupKey(pass,un64(file.salt));
  const clear=await crypto.subtle.decrypt({name:'AES-GCM',iv:un64(file.iv),additionalData:utf8(file.version)},key,un64(file.ciphertext));
  const v=JSON.parse(new TextDecoder().decode(clear));
  unhex(v.address); unhex(v.program); unhex(v.secret);
  check(v.notes.length>0 && v.notes.length%2===0 && v.notes.length<=SPLIFF_TREE_CAPACITY);
  check(v.pool.length===2 && v.pool.every(x=>unsigned(x)>0n));
  const nullifiers=new Set();
  for (const [i,n] of v.notes.entries()) {
    check(n.index===i && typeof n.value==='string' && String(unsigned(n.value))===n.value);
    const {cm,nf}=derive(v,n,i);
    check(n.cm===cm && n.nf===nf && !nullifiers.has(nf),'Invalid note in backup');
    nullifiers.add(nf);
  }
  for (const nf of v.spent) check(nullifiers.delete(nf),'Unknown or repeated nullifier');
  check(v.roots.length<=SPLIFF_ROOT_HISTORY && v.roots.at(-1)===hex(tree(v).anchor),'Invalid anchor');
  return v;
}

// Prepare a private fill on a local fork of the ledger. Funding the
// escrow uses one real, authenticated note. Previewing or exporting a
// proof never marks a wallet note spent on the basis of a local check.
export function draftFill(v,policy,observation,branch=0) {
  const sold=policy.kind===2?policy.slice:policy.locked;
  const received=quote(v,0,sold);
  const fill=checkOrder(policy,observation,received,branch);
  const fund=unspent(v).find(n=>n.asset===0 && BigInt(n.value)>=policy.locked);
  check(fund,'Insufficient A in a single note');
  authenticate(v,fund);
  const fork=structuredClone(v);
  appendPair(fork,{asset:0,value:BigInt(fund.value)-policy.locked},{asset:0,value:policy.locked});
  fork.spent.push(fund.nf);
  const escrow=fork.notes.at(-1);
  const key=unhex(v.secret),pk=ownerPk(key);
  const spend=n=>{
    const siblings=tree(fork).path(n.index);
    let at=n.index,cm=unhex(n.cm);
    const path=[];
    for (let i=0;i<siblings.length;i+=3) {
      const quad=siblings.slice(i,i+3);
      quad.splice(at&3,0,cm);
      path.push(quad);
      cm=merkleParent4(quad); at>>>=2;
    }
    return {sk:key,idx:n.index,note:noteOf(v,n),path};
  };
  const bundle=delegate(policy,key),order=random(32);
  const pool=concat(unhex(v.program),unhex(v.address));
  const venue=random(32),reserves=v.pool.map(unsigned),[x,y]=reserves;
  const state=(a,b)=>sha(stateMessage(unhex(v.address),a,b));
  const newState=state(x+sold,y-received);
  const context=concat(order,unhex(escrow.cm),u64(0),u64(0),venue,state(x,y),newState);
  const left=spend(escrow);
  const dummy=derive(v,{asset:0,value:'0',salt:id()},0);
  const right=spend(dummy);
  const out0={asset:1,value:received,pk:unhex(policy.inbox),salt:random(32)};
  const out1={asset:0,value:fill.remaining,pk,salt:random(32)};
  const statement=encodeStatement({...observation,action:ACT_FILL_ORDER,asset:0,
    branch:fill.remaining?128:branch,domain:sha(pool,context),anchor:unhex(fork.roots.at(-1)),
    nf0:unhex(escrow.nf),nf1:unhex(dummy.nf),cm0:noteCommit(domain(v),out0),
    cm1:noteCommit(domain(v),out1),terms:unhex(bundle.policyCommit)});
  const witness=encodeWitness({pool,context,reserves,left,right,out0,out1,terms:policy,
    opening:unhex(bundle.opening),sold,received,earliest:0n});
  return {statement,witness,bundle,order:hex(order),escrow:escrow.cm,venue,newState};
}

// Local collateral simulation. Keep exact change and all spent leaves
// in the same tree, including when a redemption needs two change notes.
export function outcome(v,amount,redeem) {
  check(unsigned(amount)>0n,'Enter a positive quantity');
  const selected=(redeem?[2,3]:[0]).map(asset=>{
    const n=unspent(v).find(n=>n.asset===asset && BigInt(n.value)>=amount);
    check(n,'Insufficient '+assets[asset]+' in one note');
    authenticate(v,n);
    return n;
  });
  const outputs=selected.map(n=>({asset:n.asset,value:BigInt(n.value)-amount}));
  for (const asset of redeem?[0]:[2,3]) outputs.push({asset,value:amount});
  outputs.push({asset:0,value:0n});
  check(v.notes.length+4<=SPLIFF_TREE_CAPACITY,'Epoch tree full');
  appendPair(v,outputs[0],outputs[1]); appendPair(v,outputs[2],outputs[3]);
  v.spent.push(...selected.map(n=>n.nf));
}

// A local fork has its own leaf history. No research proof can consume
// notes on the main tab. Each rollover spends the previous position CM.
const emptyTerms=pk=>({kind:0,lower:0n,upper:0n,altLower:0n,altUpper:0n,maxConfBps:0n,slipBps:0n,
  locked:0n,minOut:0n,expiry:0n,slice:0n,interval:0n,inbox:hex(pk),allow:hex(zero),alternative:hex(zero)});
function localTransition(v,{observation,action,asset=0,branch=0,leaves,idx,input,key,context,tail,out0,
                             covenants,authKey=unhex(v.secret),change}) {
  const pool=concat(unhex(v.program),unhex(v.address)),d=sha(pool),pk=ownerPk(unhex(v.secret));
  const dummy=sk=>({asset:0,value:0n,salt:random(32),pk:ownerPk(sk)});
  const tree=merkleTree(leaves),out1=change??dummy(authKey);
  function spend(note,sk,idx) {
    const path=[],siblings=tree.path(idx);
    let cm=noteCommit(d,note),at=idx;
    for (let i=0;i<siblings.length;i+=3) {
      const quad=siblings.slice(i,i+3);
      quad.splice(at&3,0,cm);path.push(quad);
      cm=merkleParent4(quad);at>>>=2;
    }
    return {note,sk,idx,path};
  }
  const left=spend(input,key,idx),right=spend(dummy(authKey),authKey,0);
  const nf=sp=>nullifier(d,sp.sk,noteCommit(d,sp.note),sp.idx,!sp.note.value);
  const w={pool,left,right,out0,out1,terms:emptyTerms(pk),opening:random(32),sold:input.value,
    received:out0.value,earliest:0n,context,tail,covenants};
  const s={...observation,action,asset,branch,amountOut:0n,domain:sha(pool,context),anchor:tree.anchor,
    nf0:nf(left),nf1:nf(right),cm0:noteCommit(d,out0),cm1:noteCommit(d,out1),terms:zero};
  checkWitness(s,w);
  check(leaves.length+2<=C.SPLIFF_TREE_CAPACITY,'Epoch tree full');
  return {statement:encodeStatement(s),witness:encodeWitness(w),context,
    leaves:[...leaves,s.cm0,s.cm1],idx:leaves.length,out0};
}

export function entryPosition(cash,gain,side,leverage,price) {
  check(['long','short','hedged'].includes(side) && leverage>=1n && leverage<=20n &&
    cash>0n && gain>0n && price>0n,'Choose 1–20× and positive amounts');
  const target=cash*leverage*1000000n;
  const size=(target+(leverage===1n?price-1n:0n))/price;
  const long=side==='long'?size:side==='hedged'?size/2n:0n;
  check(size>0n && (side!=='hedged' || long>0n),'Size is below one exposure unit per leg');
  return {long,short:size-long,cash,gain,entryL:price,entryS:price,snapL:0n,snapS:0n};
}

export function draftPerp(v,desk,op,observation,entry) {
  const open=op==='open',roll=op==='heartbeat',expire=op==='expire';
  check(['open','heartbeat','expire','close'].includes(op) && open===!desk,'Invalid lease operation');
  const {slot,priceE6:price}=observation,sk=unhex(v.secret),pk=ownerPk(sk);
  const {lease=random(32),venue=random(32),position:p,market:m={total:1000000000n,reserved:0n,
    supply:1000000000n,slot:slot-1n,fundL:0n,fundS:0n,salt:random(32)}}=desk??{};
  let leaves,idx,input,q;
  const n={...m,slot,salt:random(32)};
  const mark={entryL:price,entryS:price,snapL:n.fundL,snapS:n.fundS,
    maturity:slot+BigInt(C.PERP_LEASE_SLOTS),salt:random(32)};
  if (open) {
    const fork=structuredClone(v);
    let fund=unspent(fork).find(note=>note.asset===0 && BigInt(note.value)>=entry.cash);
    check(fund,'Collateral must fit in one A note');
    authenticate(fork,fund);
    if (BigInt(fund.value)>entry.cash) {
      splitNote(fork,fund,entry.cash);
      fund=fork.notes.at(-2);
    }
    leaves=fork.notes.map(note=>unhex(note.cm));idx=fund.index;input=noteOf(v,fund);
    q={...entry,...mark};
    n.total+=q.cash;n.reserved+=q.cash+q.gain;
  } else {
    ({leaves,idx,out0:input}=desk);
    check(slot>m.slot && (expire?slot>p.maturity:slot<=p.maturity),'Choose a slot inside the requested window');
    const {equity,back,maintenance}=payoff(p,n,price);
    if (roll) {
      check(maintenance,'Equity is below maintenance. Close before expiry.');
      q={...p,...mark,cash:equity,gain:back};
    } else {
      n.total-=equity;n.reserved-=p.cash+p.gain;
    }
  }
  const out0=q?positionNote(lease,q):{asset:0,value:m.total-n.total,pk,salt:random(32)};
  const state=a=>marketHash(unhex(v.address),a);
  const context=concat(venue,state(m),state(n),lease,open?zero:leaves[idx],pk,u64(p?.maturity??0),u64(q?.maturity??0));
  const tail=concat(marketBytes(m),marketBytes(n),positionBytes(p),positionBytes(q));
  const action=open?C.ACT_PERP_OPEN:expire?C.ACT_PERP_EXPIRE:C.ACT_PERP_SETTLE;
  const proof=localTransition(v,{observation,action,branch:+roll,leaves,idx,input,key:open?sk:lease,context,tail,
    out0,authKey:expire?random(32):sk});
  return {...proof,position:q,market:n,venue,lease};
}

// Issue a synthetic covenant-bound note on a fresh fork. Exercise the
// actual transfer predicate and private RULE suffix without exporting it.
export function draftCovenant(v,c,value,observation,spend=value) {
  const sk=unhex(v.secret),input={asset:0,value,pk:ownerPk(sk,c),salt:random(32)};
  const out0={...input,value:spend,pk:ownerPk(sk),salt:random(32)};
  const change=c && (c.mask & RULE_FLAG_RECURSIVE_CHANGE)
    ? {...input,value:value-spend,salt:random(32)} : undefined;
  const leaves=v.notes.map(n=>unhex(n.cm)),idx=leaves.length;
  leaves.push(noteCommit(domain(v),input),zero);
  return localTransition(v,{observation,action:C.ACT_SHIELD_TRANSFER,leaves,idx,input,key:sk,
    context:new Uint8Array(),out0,change,covenants:[c,null]});
}
