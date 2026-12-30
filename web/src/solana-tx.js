// SPDX-License-Identifier: AGPL-3.0-only
import {concat,le,hex,check,hash,un64,sha,utf8} from './bytes.js';
import {isPerp,marketHash,marketBytes} from './markets.js';
import {asKey as key,zero,checkProofFrame,decodeStatement,unsigned} from './spliff-wire.js';
import {verifySpliff} from './smashies-prover.js';
import * as C from './constants.js';
import {PACKET,VERSION,PROGRAMDATA,CLOCK_TIME,IX_WRITE_PAGE,IX_SEAL,IX_ABORT,
  IX_STAGE1,IX_STAGE2,IX_SETTLE_BASE,MAX_ACCOUNTS,
  UPLOAD_CHUNK,RESOURCE_MASK,CU_LIMIT,LOADED_DATA_LIMIT,
  FEED,PRICE,CONF,EXP,PUBLISHED,PYTH_LEN,PYTH_DISC} from './constants.js';

// SIMD-0385 v1 (solana-message 4.6). Version, legacy header, config mask,
// blockhash, counts, addresses, config words, instruction headers, bodies, signatures.
// The first account is the writable fee payer. Zero slots are unsigned.
export function packet({program,blockhash,accounts,data,signatures}) {
  check(accounts.length<=MAX_ACCOUNTS && accounts[0]?.signer && accounts[0].write && data instanceof Uint8Array);
  const rank = a => (a.signer ? 0 : 2)+(a.write ? 0 : 1);
  const sorted=[...accounts,{key:program}].sort((a,b)=>rank(a)-rank(b));
  const keys=sorted.map(a=>key(a.key));
  check(keys.length<=64 && new Set(keys.map(hex)).size===keys.length,'Duplicate account');
  const num=sorted.filter(a=>a.signer).length;
  check(num<=12);
  const ro=type=>sorted.filter(a=>rank(a)===type).length;
  const indices=accounts.map(a=>sorted.indexOf(a));
  const limits=[le(CU_LIMIT),le(LOADED_DATA_LIMIT)];
  const msg=concat([VERSION,num,ro(1),ro(3)],le(RESOURCE_MASK),key(blockhash),[1,keys.length],...keys,...limits,
    [keys.length-1,indices.length],le(data.length,2),indices,data);
  check(msg.length+num*64<=PACKET,'v1 packet above 4 KiB');
  if (signatures) {
    check(signatures.length===num && signatures.every(s=>s instanceof Uint8Array && s.length===64));
    return concat(msg,...signatures);
  }
  return concat(msg,new Uint8Array(num*64));
}

const rw=key=>({key,write:true}),ro=key=>({key});
const payer=key=>({key,write:true,signer:true});
const system=ro(zero);
function tx(route,others,data) {
  return packet({program:route.program,blockhash:route.blockhash,
    accounts:[payer(route.payer),...others],data});
}

// SystemInstruction::CreateAccount = u32(0), lamports, space, owner.
// The caller supplies rent in lamports and a fresh scratch keypair.
// Both payer and scratch must sign creation and first write.
export function createScratch(route) {
  const lamports=unsigned(route.scratchLamports);
  check(lamports>0n,'Missing scratch rent');
  return packet({program:zero,blockhash:route.blockhash,
    accounts:[payer(route.payer),payer(route.scratch)],
    data:concat(le(0),le(lamports,8),le(C.SCRATCH_LEN,8),key(route.program))});
}
export function stage(proof,route) {
  checkProofFrame(proof);
  const writes=[];
  for (let offset=0;offset<proof.length;offset+=UPLOAD_CHUNK) {
    const bytes=proof.subarray(offset,offset+UPLOAD_CHUNK);
    const data=concat([IX_WRITE_PAGE,3],le(offset),le(proof.length),bytes);
    writes.push(tx(route,[offset===0 ? payer(route.scratch) : rw(route.scratch),system],data));
  }
  return writes;
}
export const sealMatcher=route=>tx(route,[rw(route.smsh)],Uint8Array.of(IX_SEAL,1));
export const seal=route=>tx(route,[rw(route.scratch)],Uint8Array.of(IX_SEAL));
export const abort=(route,started=false)=>tx(route,[rw(route.scratch),...(started?[rw(route.receipt)]:[])],
  Uint8Array.of(IX_ABORT));
function usesMatcher(statement) {
  const s=decodeStatement(statement);
  return [C.ACT_PROP_AMM,C.ACT_CROSS_MINI_PROP].includes(s.action) && s.terms.some(Boolean);
}
export function verifyStage1(statement,route) {
  const custom=usesMatcher(statement);
  const receipt=route.preallocatedReceipt?payer(route.receipt):rw(route.receipt);
  const accounts=[rw(route.scratch),ro(route.smsh),receipt];
  if (custom) accounts.push(ro(route.venue));
  if (!route.preallocatedReceipt) accounts.push(system);
  return tx(route,accounts,concat([IX_STAGE1],statement));
}
export const verifyStage2=route=>tx(route,[rw(route.scratch),ro(route.vk),rw(route.receipt)],Uint8Array.of(IX_STAGE2));
export function settlement(statement,route) {
  const {action,asset,branch,slot,terms,priceE6,domain}=decodeStatement(statement);
  const r=route;
  let opcode=IX_SETTLE_BASE+action;
  const accounts=[rw(r.vault),rw(r.receipt)];
  const ctx=r.orderContext;
  if (ctx) {
    check(ctx instanceof Uint8Array && hex(sha(key(r.program),key(r.vault),ctx))===hex(domain) &&
      hex(ctx.subarray(0,32))===hex(key(r.order)),'Order context mismatch');
    check((action===C.ACT_CREATE_ORDER && ctx.length===128) ||
      (action===C.ACT_FILL_ORDER && ctx.length===184) ||
      (action===C.ACT_CROSS_MINI_PROP && ctx.length===272) ||
      (action===C.ACT_CANCEL_ORDER && ctx.length===112),'Unexpected order extension');
  }
  if (r.exit) {
    check(action===C.ACT_PROP_AMM && !branch && asset===C.ASSET_PROP_LP && !r.initialize &&
      key(r.newState).some(Boolean),'Exit requires a PropVault redemption');
    accounts.push(rw(r.scratch));
    if (r.exit==='request') {
      accounts.push(ro(r.venue),ro(r.feed),rw(r.ticket),system);
      opcode=C.IX_REQUEST_EXIT;
    } else {
      check(r.exit==='force','Unknown exit instruction');
      accounts.push(rw(r.nf0),rw(r.nf1),system,rw(r.venue),ro(r.ticket));
      opcode=C.IX_FORCE_EXIT;
    }
    if (r.epochRoot) accounts.push(ro(r.epochRoot));
    const inner=concat([opcode],r.newState,r.exit==='force'?le(unsigned(r.age),8):[]);
    return tx(r,accounts,r.exit==='force'?wrapSettlement(inner,r.openings):inner);
  }
  if (action===C.ACT_SHIELD_DEPOSIT || action===C.ACT_SHIELD_WITHDRAW)
    accounts.push(rw(r.wallet),rw(r.reserve),ro(r.mint),ro(r.authority),ro(r.token));
  accounts.push(rw(r.scratch),rw(r.nf0),rw(r.nf1),system);
  let payload=zero.subarray(0,0);
  if (action>=C.ACT_CREATE_ORDER && action<=C.ACT_CROSS_PAIR) {
    accounts.push({...rw(r.order),signer:action===C.ACT_CREATE_ORDER});
    if (action===C.ACT_FILL_ORDER || action===C.ACT_CROSS_PAIR) accounts.push(ro(r.feed));
    if (ctx && action===C.ACT_CREATE_ORDER) {
      for (const i of [32,64,96]) check(ctx.subarray(i,i+32).some(Boolean),'Missing refund binding');
      payload=ctx.subarray(32);
    } else if (ctx && action===C.ACT_CANCEL_ORDER) {
      opcode=C.IX_DELEGATED_CANCEL;
      payload=key(r.capability);
      check(payload.some(Boolean) && hex(sha([C.TAG_CANCEL_PK],payload,r.order))===hex(ctx.subarray(80)),
        'Cancellation capability mismatch');
    } else if (ctx && action===C.ACT_FILL_ORDER) {
      opcode=C.IX_FILL_EXTERNAL_DEX;
      check(!r.epochRoot && r.routerData instanceof Uint8Array && r.routerData.length>0 &&
        hex(ctx.subarray(144,152))===hex(utf8('SPLFDEX1')),'Invalid router payload');
      const sold=ctx.subarray(152,160),received=ctx.subarray(160,168);
      const lot=sha([C.TAG_CROSS_LOT],asset?received:sold,asset?sold:received,key(r.lotSalt));
      check(hex(lot)===hex(ctx.subarray(112,144)),'Lot mismatch');
      accounts.push(rw(r.sellReserve),rw(r.buyReserve),ro(r.authority),ro(r.token),
        rw(r.sellDestination),rw(r.buyInventory),ro(ctx.subarray(80,112)));
      payload=concat(ctx.subarray(144),r.lotSalt,r.routerData);
    } else if (action===C.ACT_FILL_ORDER) {
      check(!r.initialize && key(r.newState).some(Boolean),'A fill requires an existing AMM and a new state');
      accounts.push(rw(r.venue));
      payload=key(r.newState);
    }
    if (action===C.ACT_CROSS_PAIR) {
      accounts.push(payer(r.payer2),rw(r.receipt2),rw(r.scratch2),rw(r.nf20),rw(r.nf21),rw(r.order2));
      payload=key(r.lot);
    }
  }
  if (action===C.ACT_CROSS_MINI_PROP) {
    check(!r.initialize && key(r.newState).some(Boolean),'Missing PropVault successor');
    if (ctx) check(hex(ctx.subarray(112,144))===hex(key(r.venue)) &&
      hex(ctx.subarray(176,208))===hex(key(r.newState)),'Wrong PropVault snapshot');
    opcode=C.IX_CROSS_MINI_PROP;
    accounts.push(rw(r.order),ro(r.feed),rw(r.venue));
    payload=r.newState;
  }
  if (action>=C.ACT_AMM_SWAP && action<=C.ACT_PARTITION_REDEEM) {
    accounts.push({...rw(r.venue),signer:!!r.initialize});
    if (action===C.ACT_PARTITION_REDEEM) accounts.push(ro(r.feed));
    payload=key(r.newState);
    if (action===C.ACT_PARTITION_MINT && r.initialize)
      payload=concat(payload,le(r.strike,8),le(r.maturity,8));
  }
  if (isPerp(action) || action===C.ACT_PROP_AMM) {
    const open=action===C.ACT_PERP_OPEN,prop=action===C.ACT_PROP_AMM;
    check(!r.initialize || (asset===0 && !branch && (prop || action===C.ACT_PERP_LP)),
      'Only a liquidity deposit initializes a venue');
    accounts.push({...rw(r.venue),signer:!!r.initialize},ro(r.feed));
    check(key(r.newState).some(Boolean),'Missing successor');
    payload=r.newState;
    if (prop && r.initialize) {
      check(!terms.some(Boolean) && r.propConfig instanceof Uint8Array && r.propConfig.length===56);
      const v=new DataView(r.propConfig.buffer,r.propConfig.byteOffset,56);
      check(v.getBigUint64(0,true)<10000n && v.getBigUint64(8,true)<10000n && v.getBigUint64(16,true)<=10000n);
      payload=concat(payload,r.propConfig);
    } else if (isPerp(action) && action!==C.ACT_PERP_LP) {
      accounts.push({...rw(r.lease),signer:open});
      const next=open || branch===1?slot+BigInt(C.PERP_LEASE_SLOTS):0n;
      check(unsigned(r.nextMaturity)===next,'Invalid lease successor');
      payload=concat(payload,open?key(r.beneficiary):[],le(next,8));
    }
  }
  if (r.aggregates) {
    const n=r.aggregates;
    check(isPerp(action) && !r.initialize && n.salt.length===32 && !n.salt.some(Boolean) &&
      n.reserved<=n.total && n.slot===slot && hex(marketHash(key(r.vault),n))===hex(key(r.newState)),
      'Invalid public market successor');
    payload=concat(payload,marketBytes(n).subarray(0,48));
  }
  // Priced covenant spends on otherwise unpriced paths bind a live
  // observation. The presence of the price is public in the statement.
  if (priceE6 && [C.ACT_SHIELD_TRANSFER,C.ACT_SHIELD_WITHDRAW,C.ACT_CREATE_ORDER,
    C.ACT_CANCEL_ORDER,C.ACT_AMM_SWAP,C.ACT_PARTITION_MINT].includes(action)) accounts.push(ro(r.feed));
  if (r.epochRoot) accounts.push(ro(r.epochRoot));
  return tx(route,accounts,wrapSettlement(concat([opcode],payload),r.openings));
}
// Extract only public routing fields. The private tail never enters a packet.
export function marketRoute(statement,ctx) {
  const {action}=decodeStatement(statement);
  if (action===C.ACT_CROSS_MINI_PROP) {
    check(ctx.length===272);
    return {order:ctx.slice(0,32),orderContext:ctx,venue:ctx.slice(112,144),newState:ctx.slice(176,208)};
  }
  check(isPerp(action) || action===C.ACT_PROP_AMM);
  check(ctx.length===(action===C.ACT_PERP_LP?96:action===C.ACT_PROP_AMM?160:208));
  const route={venue:ctx.slice(0,32),initialize:!ctx.subarray(32,64).some(Boolean),newState:ctx.slice(64,96)};
  if (action===C.ACT_PROP_AMM) route.propConfig=ctx.slice(96,152);
  else if (action!==C.ACT_PERP_LP) {
    route.lease=ctx.slice(96,128);
    route.beneficiary=ctx.slice(160,192);
    route.nextMaturity=new DataView(ctx.buffer,ctx.byteOffset).getBigUint64(200,true);
  }
  return route;
}
export function continueStage1(route) {
  return tx(route,[rw(route.scratch),ro(route.smsh),rw(route.receipt)],Uint8Array.of(IX_STAGE1));
}
export function packetPlan(statement,proof,route) {
  check(verifySpliff(statement,proof),'Refusing invalid proof');
  const writes=stage(proof,route);
  return {createScratch:createScratch(route),writes,seal:seal(route),
    stage1:verifyStage1(statement,route),
    continueStage1:Array.from({length:C.SPLIFF_M/(usesMatcher(statement)?C.CUSTOM_STAGE1_ROWS:C.STAGE1_ROWS)},()=>continueStage1(route)),
    stage2:verifyStage2(route),continueStage2:Array.from({length:C.STAGE2_PARTS-1},()=>verifyStage2(route)),
    settlement:settlement(statement,route)};
}
const loader='BPFLoaderUpgradeab1e11111111111111111111111';
export async function compareElf(elf,dump) {
  const header=new DataView(elf.buffer,elf.byteOffset,elf.length);
  check(elf.length>=120 && header.getUint32(0)===0x7f454c46 && elf[4]===2 && elf[5]===1 &&
    header.getUint16(16,true)===3 && header.getUint16(18,true)===247 &&
    header.getUint32(48,true)===3,'Select an sBPFv3 ELF64 file');
  const info=dump?.result?.value;
  check(info?.owner===loader && info.executable===false && info.data?.[1]==='base64',
    'Expected a base64 ProgramData account');
  const raw=un64(info.data[0]);
  check(raw.length>=PROGRAMDATA && new DataView(raw.buffer).getUint32(0,true)===3 &&
    raw[12]<=1,'Invalid ProgramData header');
  const body=raw.subarray(PROGRAMDATA);
  // Upgradeable deployments can reserve zero-filled space beyond the ELF.
  const local=hex(await hash(elf)), remote=hex(await hash(body.subarray(0,elf.length)));
  const matches=local===remote && body.length>=elf.length && !body.subarray(elf.length).some(Boolean);
  return {local,remote,matches,upgradeable:!!raw[12]};
}
export async function rpc(url,method,params) {
  const endpoint=new URL(url);
  check(endpoint.protocol==='https:' || (endpoint.protocol==='http:' && endpoint.hostname==='127.0.0.1'),
    'Use an HTTPS RPC or local loopback');
  const response=await fetch(endpoint,{method:'POST',headers:{'Content-Type':'application/json'},
    body:JSON.stringify({jsonrpc:'2.0',id:1,method,params}),credentials:'omit',
    signal:AbortSignal.timeout(8000),cache:'no-store',referrerPolicy:'no-referrer'});
  check(response.ok,'RPC unavailable');
  const data=await response.json();
  check(!data.error && data.result?.value,'No account returned by RPC');
  return data;
}
const address=a=>{check(/^[1-9A-HJ-NP-Za-km-z]{32,44}$/.test(a),'Invalid account address');return a;};
export const programData=(url,account)=>rpc(url,'getAccountInfo',[address(account),{encoding:'base64',commitment:'finalized'}]);
const clockKey='SysvarC1ock11111111111111111111111111111111';
const solFeed='ef0d8b6fda2ceba41da15d4095d1da392a0d2f8ed0c6c7bc0f4cfac8c280b56d';
export async function snapshot(url,pyth) {
  const {result}=await rpc(url,'getMultipleAccounts',[[clockKey,address(pyth)],{encoding:'base64',commitment:'confirmed'}]);
  const [clock,update]=result.value;
  check(clock?.data?.[1]==='base64' && update?.data?.[1]==='base64' &&
    update.owner==='rec5EKMGg6MxZYaMdyBfgwp4d5rB9T1VQH5pJv5LtFJ','Wrong receiver account');
  const cv=new DataView(un64(clock.data[0]).buffer), raw=un64(update.data[0]), pv=new DataView(raw.buffer);
  check(raw.length===PYTH_LEN && pv.getBigUint64(0,true)===PYTH_DISC && raw[FEED-1]===1 &&
    hex(raw.subarray(FEED,PRICE))===solFeed,'Expected a fully verified SOL/USD update');
  const time=Number(cv.getBigInt64(CLOCK_TIME,true)),pub=Number(pv.getBigInt64(PUBLISHED,true));
  const slot=Number(cv.getBigUint64(0,true)),exp=pv.getInt32(EXP,true);
  const price=pv.getBigInt64(PRICE,true), conf=pv.getBigUint64(CONF,true);
  check(time>=pub && time-pub<=30 && Math.abs(Date.now()/1000-time)<60 && Number.isSafeInteger(slot),
    'Stale Pyth or Clock data');
  check([-8,-6].includes(exp) && price>0n && 100n*conf<=price,'Pyth confidence outside bounds');
  const scale=exp===-8 ? 100n : 1n;
  const priceE6=price/scale;
  check(priceE6>0n,'Price rounds to zero');
  return {slot:BigInt(slot),clock:time,priceE6,confE6:(conf+price%scale+scale-1n)/scale};
}

export function initTachyonShard(r,shard,depth) {
  check(Number.isInteger(shard) && shard>=0 && shard<256 && Number.isInteger(depth) && depth>=1 && depth<=24);
  return tx(r,[ro(r.vault),rw(r.shard),system],Uint8Array.of(C.IX_INIT_TACHYON_SHARD,shard,depth));
}
export const rolloverTachyonShard=r=>tx(r,[ro(r.vault),rw(r.shard)],Uint8Array.of(C.IX_ROLLOVER_TACHYON_SHARD));
export const initServerlessPerp=r=>tx(r,[rw(r.vault),payer(r.venue)],Uint8Array.of(C.IX_INIT_SERVERLESS_PERP));

export function wrapSettlement(inner,openings) {
  if (!openings) return inner;
  check(openings.length===(inner[0]===C.IX_SETTLE_BASE+C.ACT_CROSS_PAIR?4:2),'Missing shard openings');
  const data=concat([C.IX_TACHYON_BURN_AND_SETTLE],le(inner.length,2),inner,...openings);
  check(data.length<=PACKET,'Shard paths exceed packet limit');
  return data;
}
