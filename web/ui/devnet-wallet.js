// SPDX-License-Identifier: AGPL-3.0-only
// No network calls, wallet prompts or spending on import or link open.
import * as C from '../src/constants.js';
import {b64,check,concat,hex,le,random,sha,un64,unhex,utf8} from '../src/bytes.js';
import {asKey,checkWitness,decodeStatement,encodeStatement,encodeWitness,merkleParent4,
  noteCommit,nullifier,ownerPk,pathRoot,unsigned,zero} from '../src/spliff-wire.js';
import {stealthAddress,stealthOpen,stealthSeal} from '../src/private-sync.js';
import {proofRelay,verifyRelay} from '../src/smashies-prover.js';
import {abort,packetPlan} from '../src/solana-tx.js';

export const DEVNET='https://api.devnet.solana.com';
export const LOCAL='http://127.0.0.1:8899';
const devnetGenesis='EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG';
const tokenProgram='TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA';
const commitment='confirmed';
export const COMPACT_WORKSPACE_LEN=8192;
export const COMPACT_SCRATCH_LEN=Math.ceil((C.SCRATCH_HEADER_LEN+C.WIRE_SIZE)/8)*8+COMPACT_WORKSPACE_LEN;
export const solanaRentExemptLamports=bytes=>(unsigned(bytes)+128n)*6960n;
const bytesOf=(x,n)=>x instanceof Uint8Array && x.length===n;
const equal=(a,b)=>a.length===b.length && a.every((x,i)=>b[i]===x);
const view=a=>new DataView(a.buffer,a.byteOffset,a.byteLength);
const base64url=a=>b64(a).replaceAll('+','-').replaceAll('/','_').replace(/=+$/,'');

// iOS SMDR v1, kind 2. The truncated checksum detects corruption.
// Recipient validation requires the full re-encryption check in stealthOpen.
const magic=utf8('SMDR');
function canonical(ciphertext) {
  check(bytesOf(ciphertext,3088),'Expected a 3,088-byte delivery');
  const v=view(ciphertext);
  for (let i=0;i<3072;i+=4) check(v.getUint32(i,true)<C.P_LS,'Noncanonical ring word');
}
export function encodeSmashdrop({ciphertext,inboxMemo48=null}) {
  canonical(ciphertext);
  check(inboxMemo48===null || bytesOf(inboxMemo48,48),'Expected a 48-byte Inbox memo');
  const body=concat(ciphertext,inboxMemo48??[]);
  const frame=concat(magic,[1,2,Number(!!inboxMemo48),0],le(body.length),body);
  return concat(frame,sha(frame).subarray(0,8));
}
export function decodeSmashdrop(bytes) {
  check(bytesOf(bytes,3108) || bytesOf(bytes,3156),'Invalid .smashdrop length');
  check(equal(bytes.subarray(0,4),magic) && bytes[4]===1 && bytes[5]===2 &&
    view(bytes).getUint16(6,true)===Number(bytes.length===3156) &&
    view(bytes).getUint32(8,true)===bytes.length-20,'Invalid .smashdrop delivery header');
  check(equal(sha(bytes.subarray(0,-8)).subarray(0,8),bytes.subarray(-8)),'Invalid .smashdrop checksum');
  const ciphertext=bytes.slice(12,3100);
  canonical(ciphertext);
  return {ciphertext,inboxMemo48:bytes[6]?bytes.slice(3100,3148):null};
}
export function encodeSmashdropLink(payload,base='') {
  const fragment='#smashdrop='+base64url(encodeSmashdrop(payload));
  if (!base) return fragment;
  const url=new URL(base);
  check(['http:','https:'].includes(url.protocol),'Expected an HTTP(S) Studio URL');
  return url.origin+url.pathname+fragment;
}
export function decodeSmashdropLink(link) {
  const s=link.trim(),prefix='smashies://drop/v1/';
  const encoded=s.startsWith(prefix)?s.slice(prefix.length):s.slice(s.indexOf('#')).match(/^#smashdrop=(.*)$/)?.[1];
  check(encoded && [4144,4208].includes(encoded.length) && /^[a-zA-Z0-9_-]+$/.test(encoded),
    'Expected a .smashdrop delivery link');
  return decodeSmashdrop(un64(encoded.replaceAll('-','+').replaceAll('_','/')));
}
export const viewingKey=v=>sha([C.TAG_STEALTH],unhex(v.secret),utf8('view'));
export const receiveAddress=v=>stealthAddress(viewingKey(v),random(16));
export function sealDrop(address,salt,inboxMemo48=null) {
  return {ciphertext:stealthSeal(address,asKey(salt)),inboxMemo48};
}

// A delivery transports a secret, never an assertion of credit. In the
// Studio payment convention the 32 bytes are a note salt. The sender
// commits to the recipient's separately supplied owner hash. A synced
// opening supplies program, vault, index, value and 21 siblings. The memo
// remains opaque. Neither it nor a link can change the simulated ledger.
function normalizeOpening({program,vault,index,asset,value,siblings,anchor}) {
  publicKey(program);publicKey(vault);unhex(anchor);
  check(Number.isInteger(asset) && (asset===0 || asset===1) && unsigned(value)>0n,'Expected a positive A or B note');
  check(Number.isInteger(index) && index>=0 && index<C.SPLIFF_TREE_CAPACITY,'Invalid note index');
  check(Array.isArray(siblings) && siblings.length===3*C.SPLIFF_TREE_DEPTH,'Expected 21 sibling digests');
  for (const x of siblings) unhex(x);
  return {program,vault,index,asset,value:String(unsigned(value)),siblings:[...siblings],anchor};
}
export function rememberOpening(vault,input) {
  const opening=normalizeOpening(input);
  const root=pathRoot(unhex(input.cm),opening.index,opening.siblings.map(x=>unhex(x)));
  check(hex(root)===opening.anchor,'Invalid commitment path');
  (vault.pendingPayments??={})[input.cm]=opening;
}
export function claimSmashdrop(vault,link,opening) {
  const payload=decodeSmashdropLink(link);
  const {m}=stealthOpen(viewingKey(vault),payload.ciphertext);
  const id=hex(sha(payload.ciphertext));
  const inbox=vault.deliveries??=[];
  const found=inbox.find(x=>x.id===id);
  if (!opening && vault.pendingPayments) {
    const pk=ownerPk(unhex(vault.secret));
    for (const [cm,o] of Object.entries(vault.pendingPayments)) {
      const domain=sha(publicKey(o.program),publicKey(o.vault));
      if (hex(noteCommit(domain,{asset:o.asset,value:o.value,pk,salt:m}))===cm) {
        opening=o;
        break;
      }
    }
  }
  if (opening) {
    opening=normalizeOpening(opening);
    const note=openedNote(vault,m,opening);
    check(!inbox.some(x=>x.id!==id && x.cm===hex(note.cm)),'Already imported this note');
    const record={id,link:encodeSmashdropLink(payload),cm:hex(note.cm),opening};
    delete vault.pendingPayments?.[record.cm];
    if (found) return Object.assign(found,record);
    inbox.push(record);
    return record;
  }
  if (found) return found;
  const record={id,link:encodeSmashdropLink(payload)};
  inbox.push(record);
  return record;
}
export function openDelivery(vault,record) {
  const {ciphertext}=decodeSmashdropLink(record.link);
  const {m}=stealthOpen(viewingKey(vault),ciphertext);
  check(record.opening,'Supply the matching note opening and Merkle path');
  const note=openedNote(vault,m,normalizeOpening(record.opening));
  check(hex(note.cm)===record.cm,'Changed note commitment');
  return note;
}
function openedNote(vault,salt,{program,vault:address,index,asset,value,siblings,anchor}) {
  const pool=concat(publicKey(program),publicKey(address)),sk=unhex(vault.secret);
  const note={asset,value:unsigned(value),pk:ownerPk(sk),salt};
  const cm=noteCommit(sha(pool),note);
  const path=siblings.map(x=>unhex(x));
  check(equal(pathRoot(cm,index,path),unhex(anchor)),'Delivery does not match this opening and path');
  return {...note,index,cm,path,pool,anchor:unhex(anchor)};
}

// Construct the ordinary or sponsored withdrawal witness locally. The 72
// bytes in the latter bind both token destinations and the raw fee.
export function draftWithdrawal(vault,record,{payer,recipientAta,relayerFeeAta,fee}) {
  const {index,cm,path,pool,anchor,...note}=openDelivery(vault,record);
  const sk=unhex(vault.secret),domain=sha(pool),asset=note.asset;
  const context=payer?publicKey(payer):concat(publicKey(recipientAta),publicKey(relayerFeeAta),le(unsigned(fee),8));
  if (!payer) check(unsigned(fee)<note.value && recipientAta!==relayerFeeAta,'Check the fee and token accounts');
  const dummy=()=>({asset,value:0n,pk:note.pk,salt:random(32)});
  const spend=(input,idx,siblings)=>{
    let at=idx,node=noteCommit(domain,input);
    const levels=[];
    for (let i=0;i<siblings.length;i+=3) {
      const children=siblings.slice(i,i+3);
      children.splice(at&3,0,node);
      levels.push(children);
      node=merkleParent4(children);at>>>=2;
    }
    return {sk,idx,note:input,path:levels};
  };
  const left=spend(note,index,path),right=spend(dummy(),0,path.map(()=>zero)),out0=dummy(),out1=dummy();
  const terms={kind:0,lower:0n,upper:0n,altLower:0n,altUpper:0n,maxConfBps:0n,slipBps:0n,
    locked:0n,minOut:0n,expiry:0n,slice:0n,interval:0n,inbox:hex(note.pk),allow:hex(zero),alternative:hex(zero)};
  const w={pool,context,left,right,out0,out1,terms,opening:random(32),sold:0n,received:0n,earliest:0n};
  const statement=encodeStatement({action:C.ACT_SHIELD_WITHDRAW,asset,amountOut:note.value,
    domain:sha(pool,context),anchor,nf0:nullifier(domain,sk,cm,index),
    nf1:nullifier(domain,sk,noteCommit(domain,right.note),0,true),
    cm0:noteCommit(domain,out0),cm1:noteCommit(domain,out1),terms:zero});
  checkWitness(decodeStatement(statement),w);
  return {statement,witness:encodeWitness(w)};
}

const alphabet='123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz';
export function base58(bytes) {
  let n=0n,out='';
  for (const x of bytes) n=n*256n+BigInt(x);
  for (;n;n/=58n) out=alphabet[Number(n%58n)]+out;
  for (const x of bytes) {if (x) break; out='1'+out;}
  return out;
}
function decode58(address,width) {
  check(typeof address==='string' && address.length>=width && address.length<=Math.ceil(width*1.37),
    'Expected a base58 Solana address or signature');
  let n=0n;
  for (const c of address) {
    const i=alphabet.indexOf(c);
    check(i>=0,'Invalid base58 address');
    n=58n*n+BigInt(i);
  }
  const bytes=le(n,width).reverse();
  check(base58(bytes)===address,'Wrong Solana address length');
  return bytes;
}
export const publicKey=address=>decode58(address,32);

// Solana's public program-address derivation rejects decompressible Edwards
// encodings. Only public addresses enter this test. No protocol keys use it.
function onCurve(bytes) {
  const p=(1n<<255n)-19n;
  const d=37095705934669439343138083508754565189542113879843219016388785533085940283555n;
  const y=BigInt('0x'+hex(bytes.slice().reverse()))&((1n<<255n)-1n);
  const yy=y*y%p;
  let x=(yy+p-1n)*(d*yy+1n)%p,r=1n;
  for (let k=(p-1n)/2n;k;k>>=1n) {
    if (k&1n) r=r*x%p;
    x=x*x%p;
  }
  return r===0n || r===1n;
}
export function programAddress(program,label,...seeds) {
  for (let bump=255;bump>0;bump--) {
    const candidate=sha(utf8(label),...seeds,[bump],program,utf8('ProgramDerivedAddress'));
    if (!onCurve(candidate)) return candidate;
  }
  throw new Error('Could not derive program address');
}

function endpoint(url) {
  check(url && (url instanceof URL || /^(https?:\/\/|\/(?!\/))/.test(url)),'Enter an RPC or keeper URL');
  const u=new URL(url,globalThis.location?.href);
  check(!u.username && !u.password && !u.hash && (u.protocol==='https:' ||
    (u.protocol==='http:' && u.hostname==='127.0.0.1')),'Use HTTPS or http://127.0.0.1');
  return u;
}
async function post(url,body) {
  const response=await fetch(endpoint(url),{method:'POST',headers:{'Content-Type':'application/json'},
    body:JSON.stringify(body),credentials:'omit',cache:'no-store',redirect:'error',
    referrerPolicy:'no-referrer',signal:AbortSignal.timeout(20000)});
  check(response.ok,'Request failed (HTTP '+response.status+')');
  return {status:response.status,data:await response.json()};
}
export function solanaRpc(url=DEVNET) {
  const dest=endpoint(url);
  let serial=0;
  return async(method,params=[])=>{
    const id=++serial;
    const {data}=await post(dest,{jsonrpc:'2.0',id,method,params});
    check(data.id===id && !data.error && data.result!=null,
      method+' failed · '+String(data.error?.message??'Invalid RPC response').slice(0,180));
    return data.result;
  };
}
export async function submitRelay(url,statement,proof) {
  check(url,'Enter a keeper URL');
  const target=endpoint(url);
  if (target.pathname==='/') target.pathname='/relay';
  check(target.pathname.endsWith('/relay'),'Expected a /relay endpoint');
  const body=proofRelay(statement,proof);
  const {data,status}=await post(target,body);
  check(status===202 && data.id===hex(sha(statement,proof)),'Keeper did not acknowledge this proof');
  return data.id;
}
export function parseRelay(bundle) {
  check(verifyRelay(bundle),'Invalid proof-only relay');
  return {statement:unhex(bundle.statement,C.SPLIFF_STATEMENT_BYTES),proof:unhex(bundle.proof,C.WIRE_SIZE)};
}

// Prefer the Wallet Standard byte interface when the extension advertises
// transaction v1. Discovery is local and does not request account access.
const standardWallets=new Map();
if (globalThis.window?.addEventListener) {
  const api={register(...wallets) {
    for (const wallet of wallets) {
      const signer=wallet.features?.['solana:signTransaction'];
      if (signer?.supportedTransactionVersions?.includes(1) && wallet.features['standard:connect'])
        standardWallets.set(wallet.name,wallet);
    }
    return ()=>wallets.forEach(w=>standardWallets.delete(w.name));
  }};
  window.addEventListener('wallet-standard:register-wallet',e=>e.detail(api));
  window.dispatchEvent(new CustomEvent('wallet-standard:app-ready',{detail:api}));
}
function standardProvider(wallet) {
  const f=wallet.features;
  let account;
  return {
    get publicKey() {return wallet.accounts.find(a=>a.address===account?.address)?.address;},
    async connect() {
      const result=await f['standard:connect'].connect();
      account=result.accounts.find(a=>a.chains.includes('solana:devnet'));
      check(account,'Choose a Devnet-enabled account');
      return {publicKey:account.address};
    },
    disconnect:()=>f['standard:disconnect']?.disconnect(),
    async signAllTransactions(txs) {
      const signed=await f['solana:signTransaction'].signTransaction(
        ...txs.map(tx=>({transaction:tx.serialize(),account,chain:'solana:devnet'})));
      return signed.map(item=>item.signedTransaction);
    }
  };
}
export function injectedWallets(host=globalThis.window) {
  const options={Phantom:host?.phantom?.solana,Solflare:host?.solflare,
    Backpack:host?.backpack?.solana??host?.backpack,Solana:host?.solana};
  const found=new Map();
  for (const [name,provider] of Object.entries(options))
    if (typeof provider?.connect==='function' && ![...found.values()].includes(provider)) found.set(name,provider);
  if (host===globalThis.window)
    for (const [name,wallet] of standardWallets) found.set(name,standardProvider(wallet));
  return found;
}
export async function connectInjectedWallet(name,host=globalThis.window) {
  const providers=injectedWallets(host),provider=name?providers.get(name):providers.values().next().value;
  check(provider,'Unlock an installed Solana wallet and reload the page');
  const result=await provider.connect();
  const address=(result?.publicKey??provider.publicKey)?.toString();
  return {provider,address,payer:publicKey(address)};
}
export async function disconnectWallet(wallet) {
  await wallet?.provider.disconnect?.();
}
export async function walletBalance(wallet,rpc) {
  return unsigned((await rpc('getBalance',[wallet.address,{commitment}])).value);
}
export async function scratchKeypair() {
  const keys=await crypto.subtle.generateKey('Ed25519',false,['sign','verify']);
  return {publicKey:new Uint8Array(await crypto.subtle.exportKey('raw',keys.publicKey)),
    sign:async message=>new Uint8Array(await crypto.subtle.sign('Ed25519',keys.privateKey,message))};
}

const vaultSize=C.V_HISTORY+32*C.SPLIFF_ROOT_HISTORY;
async function checkNetwork(rpc,url) {
  const genesis=await rpc('getGenesisHash');
  const local=endpoint(url).hostname==='127.0.0.1';
  check(genesis===devnetGenesis || (local && genesis!=='5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d'),
    'Choose a Devnet RPC or a local test validator');
  return genesis;
}
function accountData(account,owner) {
  check(account && !account.executable && account.owner===base58(owner) && account.data?.[1]==='base64',
    'Missing account or unexpected owner');
  return un64(account.data[0]);
}
function addresses(route,s) {
  const keys={};
  for (const key of ['program','vault','vk','cone','feed','order','venue','newState','lease','wallet'])
    if (route[key]) keys[key]=publicKey(route[key]);
  check(keys.program && keys.vault,'Supply the deployed program and vault addresses');
  for (const name of ['nf0','nf1']) keys[name]=programAddress(keys.program,'spent',keys.vault,s[name]);
  keys.token=publicKey(tokenProgram);
  keys.authority=programAddress(keys.program,'smash-va',keys.vault);
  return keys;
}
async function checkAccounts(rpc,r,s,sponsor) {
  const names=['program','vault','nf0','nf1'];
  if (!sponsor) names.push('vk','cone');
  if (s.action===C.ACT_SHIELD_WITHDRAW || s.action===C.ACT_SHIELD_DEPOSIT) names.push('wallet');
  if (sponsor) names.push('relayerFeeAta');
  for (const k of names) check(r[k],'Missing '+k+' address');
  const accounts=await rpc('getMultipleAccounts',[names.map(k=>base58(r[k])),
    {commitment,encoding:'base64',dataSlice:{offset:0,length:vaultSize}}]);
  const a=Object.fromEntries(names.map((key,i)=>[key,accounts.value[i]]));
  check(a.program?.executable && a.nf0===null && a.nf1===null,'Check the deployment or already spent nullifiers');
  const vault=accountData(a.vault,r.program);
  check(vault.length===vaultSize && equal(vault.slice(0,8),utf8('SPLFVLT1')) &&
    equal(vault.slice(8,40),r.authority),'Invalid vault');
  check(s.anchor.some(Boolean) && Array.from({length:C.SPLIFF_ROOT_HISTORY},(_,i)=>C.V_HISTORY+i*32)
    .some(offset=>equal(vault.subarray(offset,offset+32),s.anchor)),'Anchor absent from this vault’s root history');
  if (!sponsor) for (const [name,kind] of [['vk',1],['cone',2]]) {
    const page=accountData(a[name],r.program);
    check(page.length>=C.SCRATCH_HEADER_LEN && equal(page.slice(0,8),utf8('SPLFPAG1')) &&
      view(page).getBigUint64(48,true)===BigInt(kind) && view(page).getBigUint64(56,true)===1n,
      'Missing sealed '+name+' page');
  }
  if (names.includes('wallet')) {
    check(s.asset<=1,'Invalid cash asset');
    r.mint=vault.slice(160+32*s.asset,192+32*s.asset);
    r.reserve=s.asset?vault.slice(224,256):vault.slice(72,104);
    const tokenOwner=account=>{
      const data=accountData(account,r.token);
      check(data.length===165 && data[108]===1 && !view(data).getUint32(109,true) &&
        equal(data.slice(0,32),r.mint),'Check destination mint and state');
      return data.slice(32,64);
    };
    check(equal(tokenOwner(a.wallet),r.recipientOwner??r.payer),'Destination owner mismatch');
    if (sponsor) tokenOwner(a.relayerFeeAta);
  }
  if (r.payer && s.action<=C.ACT_SHIELD_WITHDRAW)
    check(equal(s.domain,sha(r.program,r.vault,s.action===C.ACT_SHIELD_TRANSFER?[]:r.payer)),
      'Proof does not bind this vault and payer');
}

// The keeper accepts the proof-only envelope. The operator must have the
// matching public quote and route. An HTTP 202 acknowledges storage only.
export async function submitSponsoredWithdrawal({statement,proof,quote,route,rpcUrl=DEVNET,relayUrl}) {
  const s=decodeStatement(statement);
  check(s.action===C.ACT_SHIELD_WITHDRAW && unsigned(quote.fee)<s.amountOut &&
    quote.recipientAta!==quote.relayerFeeAta,'Invalid Paymaster quote');
  const r=addresses({...route,wallet:quote.recipientAta},s);
  r.recipientOwner=publicKey(quote.recipientOwner);
  r.relayerFeeAta=publicKey(quote.relayerFeeAta);
  check(equal(s.domain,sha(r.program,r.vault,r.wallet,r.relayerFeeAta,le(quote.fee,8))),
    'Quote does not match the withdrawal proof');
  const rpc=solanaRpc(rpcUrl);
  await checkNetwork(rpc,rpcUrl);
  await checkAccounts(rpc,r,s,true);
  return submitRelay(relayUrl,statement,proof);
}

// Version 1 puts signatures AFTER the message. A signer must preserve the
// signed bytes exactly, including any existing scratch signature.
function signable(bytes) {
  const end=bytes.length-64*bytes[1];
  const message=bytes.slice(0,end);
  const signatures=Array.from({length:bytes[1]},(_,i)=>bytes.slice(end+i*64,end+(i+1)*64));
  return {version:1,message:{version:1,serialize:()=>message.slice()},signatures,
    serialize:()=>concat(message,...signatures)};
}
const wait=ms=>new Promise(resolve=>setTimeout(resolve,ms));
async function latest(rpc) {
  const {value}=await rpc('getLatestBlockhash',[{commitment}]);
  check(Number.isSafeInteger(value.lastValidBlockHeight) && publicKey(value.blockhash).some(Boolean),
    'Invalid recent blockhash');
  return value;
}
async function prepareBatch(rpc,steps,scratch,seen) {
  // Repeated Stage 1/2 instructions would otherwise get identical signatures.
  const batch=[];
  let recent=await latest(rpc);
  for (const step of steps) {
    const bytes=step.bytes.slice(),end=bytes.length-64*bytes[1];
    let id;
    for (let attempt=0;attempt<30;attempt++) {
      bytes.set(publicKey(recent.blockhash),8);
      id=hex(sha(bytes.subarray(0,end)));
      if (!seen.has(id)) break;
      await wait(250);
      recent=await latest(rpc);
    }
    check(!seen.has(id),'RPC did not advance the blockhash');
    seen.add(id);
    if (bytes[1]===2) {
      check(equal(bytes.subarray(74,106),scratch.publicKey),'Unexpected second signer');
      bytes.set(await scratch.sign(bytes.subarray(0,end)),end+64);
    }
    batch.push({...step,bytes,end,expiry:recent.lastValidBlockHeight});
  }
  return batch;
}
async function signedBytes(item,signed,key) {
  const raw=signed instanceof Uint8Array?signed:signed?.serialize?.();
  const {bytes,end}=item;
  check(bytesOf(raw,bytes.length) && equal(raw.subarray(0,end),bytes.subarray(0,end)) &&
    equal(raw.subarray(end+64),bytes.subarray(end+64)),'Wallet changed the v1 transaction');
  check(await crypto.subtle.verify('Ed25519',key,raw.subarray(end,end+64),raw.subarray(0,end)),
    'Invalid fee-payer signature');
  return raw.slice();
}
async function confirm(rpc,signature,expiry) {
  for (let i=0;i<120;i++) {
    const {value}=await rpc('getSignatureStatuses',[[signature],{searchTransactionHistory:true}]);
    const status=value[0];
    check(!status?.err,'Transaction failed · '+signature+' · '+JSON.stringify(status.err));
    if (['confirmed','finalized'].includes(status?.confirmationStatus)) return;
    if (!status && i%5===0) check(await rpc('getBlockHeight',[{commitment}])<=expiry,
      'Blockhash expired · Check '+signature);
    await wait(500);
  }
  throw new Error('Confirmation timed out · Check '+signature);
}
function walletConnected(wallet) {
  check(wallet.provider.publicKey?.toString()===wallet.address,'Wallet account changed or disconnected');
}
async function execute(rpc,wallet,scratch,steps,onProgress,beforeSend=()=>{}) {
  const provider=wallet.provider;
  const key=await crypto.subtle.importKey('raw',wallet.payer,'Ed25519',false,['verify']);
  const canBatch=typeof provider.signAllTransactions==='function';
  check(canBatch || provider.signTransaction || provider.signAndSendTransaction,'Wallet cannot sign transactions');
  const total=steps.length,signatures=[],seen=new Set();
  for (let start=0;start<total;) {
    walletConnected(wallet);
    const batch=await prepareBatch(rpc,steps.slice(start,canBatch?total:start+1),scratch,seen);
    const inputs=batch.map(item=>signable(item.bytes));
    const signed=canBatch?await provider.signAllTransactions(inputs):
      provider.signTransaction?[await provider.signTransaction(inputs[0])]:null;
    if (canBatch || provider.signTransaction) {
      check(signed?.length===batch.length,'Incomplete wallet signature batch');
      // Validate the whole batch before locking any rent.
      for (const [i,item] of batch.entries()) item.raw=await signedBytes(item,signed[i],key);
    }
    let sent=0;
    for (const item of batch) {
      walletConnected(wallet);
      const height=await rpc('getBlockHeight',[{commitment}]);
      if (height+4>=item.expiry) {
        check(sent,'Blockhash expired during approval. Retry with a fresh batch.');
        break;
      }
      const step=start+1;
      if (!start) beforeSend();
      onProgress({step,total,phase:item.name,state:'sending'});
      let signature;
      if (item.raw) {
        const expected=base58(item.raw.slice(item.end,item.end+64));
        signature=await rpc('sendTransaction',[b64(item.raw),{encoding:'base64',preflightCommitment:commitment,
          skipPreflight:false,maxRetries:4}]);
        check(signature===expected,'RPC returned a different transaction signature');
      } else {
        const result=await provider.signAndSendTransaction(inputs[0],{preflightCommitment:commitment,skipPreflight:false});
        signature=result.signature??result;
        check(await crypto.subtle.verify('Ed25519',key,decode58(signature,64),item.bytes.subarray(0,item.end)),
          'Wallet submitted a different transaction');
      }
      onProgress({step,total,phase:item.name,state:'submitted',signature});
      await confirm(rpc,signature,item.expiry);
      signatures.push(signature);
      onProgress({step,total,phase:item.name,state:'confirmed',signature});
      start++;sent++;
    }
  }
  return signatures;
}
export async function submitStagedSettlement({wallet,route,statement,proof,rpcUrl=DEVNET,
  onProgress=()=>{},onRecovery=()=>{},approveRent}) {
  check(wallet,'Connect a wallet first');
  walletConnected(wallet);
  const s=decodeStatement(statement),rpc=solanaRpc(rpcUrl);
  const r=addresses(route,s),scratch=await scratchKeypair();
  r.payer=wallet.payer;
  r.scratch=scratch.publicKey;
  r.receipt=programAddress(r.program,'spl-rcpt',r.payer,r.scratch);
  r.blockhash=zero;
  const genesis=await checkNetwork(rpc,rpcUrl);
  check(genesis===devnetGenesis || wallet.provider.signAllTransactions || wallet.provider.signTransaction,
    'For a local validator, choose a wallet that can sign without broadcasting');
  await checkAccounts(rpc,r,s,false);
  const rent=async size=>unsigned(await rpc('getMinimumBalanceForRentExemption',[size,{commitment}]));
  const [scratchRent,receiptRent,spentRent,balance]=await Promise.all([
    rent(C.SCRATCH_LEN),rent(C.RECEIPT_LEN),rent(48),walletBalance(wallet,rpc)]);
  r.scratchLamports=scratchRent;
  const plan=packetPlan(statement,proof,r);
  const steps=Object.entries(plan).flatMap(([name,part])=>
    (Array.isArray(part)?part:[part]).map(bytes=>({name,bytes})));
  check(steps.every(({bytes},i)=>bytes[0]===C.VERSION && bytes[1]===(i<2?2:1)),
    'Settlement requires an additional signer');
  check(balance>=scratchRent+receiptRent+2n*spentRent,'Insufficient SOL for scratch, receipt and nullifier accounts');
  if (approveRent) check(await approveRent({scratchRent,receiptRent,spentRent,total:steps.length,
    program:route.program,vault:route.vault,scratch:base58(r.scratch),action:s.action,
    tokenAccount:route.wallet,amount:s.amountIn||s.amountOut,asset:s.asset}),'Settlement cancelled');
  // Keep recovery in memory across failures. Abort is owner-authorized only
  // after the first write, so prepare that write if creation alone landed.
  const recover=async()=>{
    check(await checkNetwork(rpc,rpcUrl)===genesis,'RPC changed networks');
    const {value}=await rpc('getAccountInfo',[base58(r.scratch),{commitment,encoding:'base64',
      dataSlice:{offset:0,length:C.SCRATCH_HEADER_LEN}}]);
    if (!value) return false;
    const header=accountData(value,r.program);
    const recovery=[];
    if (!header.some(Boolean)) recovery.push(steps[1]);
    else check(equal(header.subarray(8,40),wallet.payer),'Wrong scratch owner');
    recovery.push({name:'abort',bytes:abort(r,view(header).getBigUint64(56,true)===2n)});
    await execute(rpc,wallet,scratch,recovery,onProgress);
    return true;
  };
  const signatures=await execute(rpc,wallet,scratch,steps,onProgress,
    ()=>onRecovery({address:base58(r.scratch),recover}));
  onRecovery(null);
  return {signatures,scratch:base58(r.scratch)};
}
