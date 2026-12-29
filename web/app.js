// SPDX-License-Identifier: AGPL-3.0-only
import {compareElf,programData,snapshot,packetPlan} from './solana-tx.js';
import {check,unhex,b64,hex,random} from './bytes.js';
import {decimalE6,formatE6,unsigned,regimeIndex,packTable,ownerPk,encodeDelegate,zero} from './spliff-wire.js';
import {UPLOAD_CHUNK} from './constants.js';
import {proofRelay} from './smashies-prover.js';
import {initWebGpu,webGpuStatus,onWebGpuChange,gpuEpochPirQuery} from './webgpu.js';
import {benchmarkStealth,syncEpoch} from './private-sync.js';
import {turboEnabled} from './turbo.js';
import {mountStudio} from './studio.js';
import * as V from './vault.js';

const $=id=>document.getElementById(id);
const text=(id,s)=>{$(id).textContent=s;};
const val=id=>$(id).value.trim();
const amount=id=>decimalE6(val(id));
const short=s=>s.slice(0,7)+'…'+s.slice(-6);
const icons={
  vault:'M3 4h18v16H3z M3 9h18M7 13v3M12 13h5',
  tune:'M4 7h9m4 0h3M4 17h3m4 0h9M13 4h4v6h-4zM7 14h4v6H7z',
  radar:'M19 5a10 10 0 1 0 3 7M16 8a6 6 0 1 0 2 4m-6 0 9-9',
  market:'M3 21V10h4v11zM10 21V3h4v18zM17 21V7h4v14z',
  shield:'M12 2 4 5v6q0 7 8 11 8-4 8-11V5zM8 12l3 3 5-6',
  key:'M13 12a6 6 0 1 0-1-4L2 18v4h5v-3h3v-3zM17 7h.1',
  plus:'M5 12h14M12 5v14',eye:'M2 12q10-16 20 0-10 16-20 0zm13 0a3 3 0 1 1-6 0 3 3 0 1 1 6 0',
  lock:'M5 10h14v11H5zM8 10V7a4 4 0 0 1 8 0v3M12 14v3',
  pulse:'M2 12h5l3-9 4 18 3-9h5',inbox:'M2 14 6 4h12l4 10v6H2zM2 14h6l2 3h4l2-3h6',
  down:'M12 3v12m-5-5 5 5 5-5M4 16v4h16v-4',spark:'m12 2 3 7 7 3-7 3-3 7-3-7-7-3 7-3z'
};
for (const el of document.querySelectorAll('[data-icon]')) {
  el.innerHTML='<svg viewBox="0 0 24 24" aria-hidden="true" fill="none" stroke="currentColor" stroke-width="1.7" stroke-linecap="round" stroke-linejoin="round"><path d="'+icons[el.dataset.icon]+'"/></svg>';
}
function node(tag,content,cls) {
  const el=document.createElement(tag);
  if (content!=null) el.textContent=content;
  if (cls) el.className=cls;
  return el;
}
let timeout;
function toast(message,error=false) {
  const el=$('notice');
  el.hidden=false; el.classList.toggle('error',error);
  text('notice',message); clearTimeout(timeout);
  timeout=setTimeout(()=>el.hidden=true,4500);
}
function bind(id,fn,out) {
  $(id).onclick=async()=>{
    const el=$(id);
    el.disabled=true;
    if (out) {text(out,'');$(out).classList.remove('error');}
    try {await fn();}
    catch(e) {
      if (out) {text(out,e.message||'Action failed');$(out).classList.add('error');}
      else toast(e.message,true);
    } finally {el.disabled=false; render();}
  };
}
async function jsonFile(file,max=100000) {
  check(file && file.size<=max,'Choose a valid file');
  return JSON.parse(await file.text());
}
function download(name,data) {
  const a=node('a');
  const binary=data instanceof Uint8Array;
  a.href=URL.createObjectURL(new Blob([binary || typeof data==='string'?data:JSON.stringify(data,null,2)],
    {type:binary?'application/octet-stream':'application/json'}));
  a.download=name; document.body.append(a); a.click(); a.remove();
  setTimeout(()=>URL.revokeObjectURL(a.href),2000);
}

let vault=V.newVault(),obs=V.fixture,hidden=false,kind=0,branch=0,selected,last,revision=0;
const tables=[new Uint8Array(256).fill(1),new Uint8Array(256).fill(1)];
const kinds=['limit','oco','dca'];
const cpuTier=turboEnabled?'Wasm SIMD':'JS fallback';
function showAcceleration() {
  const gpu=webGpuStatus().active;
  const tier=gpu?(turboEnabled?'WebGPU + Wasm SIMD':'WebGPU + JS'):cpuTier;
  text('computeTier',tier);
  text('scanTier',tier);
}
onWebGpuChange(showAcceleration);
bind('benchmark',async()=>{
  const progress=s=>text('benchmarkResult',s);
  progress('Preparing local test messages…');
  await new Promise(resolve=>setTimeout(resolve,0));
  const {gpuMs,cpuMs,verified}=await benchmarkStealth(16384,progress);
  progress('Verifying a test shard…');
  const leaves=Array.from({length:256},()=>random(32)),epoch=syncEpoch(leaves);
  const t=performance.now(),shard=await gpuEpochPirQuery(epoch,173);
  const pirMs=performance.now()-t;
  check(shard && hex(shard)===hex(leaves[173]),'Shard mismatch');
  const scan=gpuMs===null?'':('WebGPU '+gpuMs.toFixed(1)+' ms · ');
  progress(scan+cpuTier+' '+cpuMs.toFixed(1)+' ms\n'+
    (gpuMs===null?'CPU scan complete':'All 16,384 candidates match byte for byte')+
    ' · '+verified.length+' test deliveries verified\nEpochPIR '+pirMs.toFixed(1)+' ms · Shard 173 verified');
},'benchmarkResult');
function route() {
  const name=location.hash.slice(1);
  const id=['vault','studio','venues','perps','privacy','elf'].includes(name)?name:'vault';
  if (id==='studio' || id==='privacy') initWebGpu().then(showAcceleration);
  for (const el of document.querySelectorAll('main > section')) el.hidden=el.id!==id;
  for (const el of document.querySelectorAll('nav a')) {
    if (el.hash==='#'+id) el.setAttribute('aria-current','page'); else el.removeAttribute('aria-current');
  }
  window.scrollTo(0,0);
}
window.addEventListener('hashchange',route);
for (const el of document.querySelectorAll('.close')) el.onclick=()=>el.closest('dialog').close();
for (const [id,target] of [['backupOpen','backupDialog'],['feedOpen','feedDialog'],['delegate','delegateDialog']])
  $(id).onclick=()=>$(target).showModal();

let worker,serial=0;
const pending=new Map();
function startWorker() {
  worker=new Worker(new URL('./spliff-worker.js',import.meta.url),{type:'module'});
  worker.onmessage=({data})=>{
    if ('ready' in data) {
      text('workerState',data.ready?'Lean vector matched · '+data.setupMs.toFixed(0)+' ms setup':data.error);
      $('workerState').classList.toggle('error',!data.ready);
      return;
    }
    const job=pending.get(data.id);
    if (!job) return;
    pending.delete(data.id);
    if (data.error) job.reject(new Error(data.error)); else job.resolve(data);
  };
  worker.onerror=()=>{
    text('workerState','Worker unavailable');
    worker.terminate();worker=null;
    for (const job of pending.values()) job.reject(new Error('Worker unavailable. Reload this page.'));
    pending.clear();
  };
}
function compute(op,args) {
  if (!worker) startWorker();
  const id=++serial;
  return new Promise((resolve,reject)=>{
    pending.set(id,{resolve,reject});
    worker.postMessage({op,id,...args},args.witness?[args.witness.buffer]:[]);
  });
}
function invalidate() {
  revision++;last=null;
  $('exports').hidden=true;
  text('time','');text('proofState','Ready to prove');text('verdict','');
  text('stats','Uses a local copy of your notes. No funds move.');
}

function treeGraphic() {
  const group=$('branches');
  group.replaceChildren();
  function svg(tag,attrs,active) {
    const el=document.createElementNS('http://www.w3.org/2000/svg',tag);
    for (const [k,v] of Object.entries(attrs)) el.setAttribute(k,v);
    if (active) el.setAttribute('class','active');
    group.append(el);
  }
  for (let i=0;i<4;i++) {
    const x=43+86*i;
    svg('path',{d:'M'+x+' 53v19m-30 0h60'});
    for (let j=0;j<4;j++) {
      const cx=x-30+20*j;
      svg('path',{d:'M'+cx+' 72v18'});
      svg('circle',{cx,cy:90,r:4},i*4+j<vault.notes.length);
    }
    svg('rect',{x:x-5,y:48,width:10,height:10,rx:2},i*4<vault.notes.length);
  }
}
function inspect(n) {
  const siblings=V.authenticate(vault,n);
  selected=n;
  text('noteTitle','Leaf '+n.index+' · '+formatE6(n.value)+' '+V.assets[n.asset]);
  $('noteInfo').replaceChildren('Commitment ',node('code',n.cm),node('br'),'Nullifier ',node('code',n.nf));
  $('path').replaceChildren();
  for (let i=0;i<7;i++) {
    const line=node('details');
    line.append(node('summary','Level '+(i+1)+' · 3 siblings'),node('code',siblings.slice(i*3,i*3+3).map(hex).join(' ')));
    $('path').append(line);
  }
  text('splitResult','Path verified against current anchor');
  $('noteDialog').showModal();
}
function wallet() {
  const available=V.unspent(vault);
  text('identity',short(vault.address));
  text('total',hidden?'••••••':formatE6(V.balance(vault,0))+' A');
  text('count',available.length);
  text('anchor',hidden?'••••••':vault.roots.at(-1));
  text('leafCount',vault.notes.length.toLocaleString('en-US')+' / 16,384');
  text('spentCount',vault.spent.length);
  $('hide').setAttribute('aria-label',hidden?'Show balances':'Hide balances');
  $('balances').replaceChildren();
  for (const n of available) {
    const label=V.assets[n.asset],row=node('tr');
    const coin=node('div',null,'coin');
    coin.append(node('span',label,'token '+label),node('span',['Mint A','Mint B','Outcome YES','Outcome NO','Liquidity','Position','Perp shares','Prop shares'][n.asset]));
    const first=node('td');
    first.append(coin);
    const open=node('button','Inspect','quiet');
    open.disabled=hidden;
    open.onclick=()=>inspect(n);
    const lastCell=node('td');lastCell.append(open);
    row.append(first,...[formatE6(n.value),short(n.cm),short(n.nf),'#'+n.index].map(v=>node('td',hidden?'••••':v)),lastCell);
    $('balances').append(row);
  }
  treeGraphic();
}
bind('hide',()=>{hidden=!hidden;});
bind('split',()=>{
  V.splitNote(vault,selected,amount('splitAmount'));
  invalidate();$('noteDialog').close();toast('New pair appended');
},'splitResult');
$('backupDialog').onclose=()=>{$('password').value='';$('restoreFile').value='';text('backupStatus','');};
bind('backup',async()=>{
  download('smashies.vault.json',await V.backup(vault,$('password').value));
  text('backupStatus','Encrypted backup created');
},'backupStatus');
bind('restore',async()=>{
  const file=await jsonFile($('restoreFile').files[0],16000000);
  try {vault=await V.restore(file,$('password').value);}
  catch {throw new Error('Check the passphrase and backup file');}
  resetStudio();invalidate();$('backupDialog').close();toast('Vault restored');
},'backupStatus');

const cells=[];
for (let row=-1;row<16;row++) for (let col=-1;col<16;col++) {
  if (row<0 || col<0) {
    $('matrix').append(node('span',row===col?'':String(Math.max(row,col))));
    continue;
  }
  const i=row*16+col,cell=node('button');
  cell.title='Time '+row+' · Volatility '+col;
  cell.setAttribute('aria-label',cell.title);
  cell.onclick=()=>{tables[branch][i]^=1;invalidate();matrix();};
  cells.push(cell);$('matrix').append(cell);
}
function matrix() {
  const index=regimeIndex(obs),table=tables[branch];
  for (const [i,cell] of cells.entries()) {
    cell.setAttribute('aria-pressed',String(!!table[i]));
    cell.classList.toggle('current',i===index);
  }
  text('enabled',table.reduce((a,b)=>a+b)+' / 256 allowed');
  text('selected','T'+(index>>4)+' · V'+(index&15));
}
function estimate() {
  try {
    const qty=amount(kind===2?'slice':'locked');
    text('estimate',formatE6(V.quote(vault,0,qty))+' B');
  } catch {text('estimate','—');}
}
function studio() {
  text('spot',(obs===V.fixture?'Sample':'Pyth')+' · $'+formatE6(obs.priceE6)+' ↗');
  text('obs','Slot '+obs.slot+' · $'+formatE6(obs.priceE6)+' ± '+formatE6(obs.confE6));
  $('schedule').hidden=kind!==2;
  $('alternate').hidden=$('branchesOco').hidden=kind!==1;
  for (const b of document.querySelectorAll('[data-kind]')) b.setAttribute('aria-pressed',String(b.dataset.kind===kinds[kind]));
  for (const b of document.querySelectorAll('[data-branch]')) b.setAttribute('aria-pressed',String(+b.dataset.branch===branch));
  matrix();estimate();
}
for (const b of document.querySelectorAll('[data-kind]')) b.onclick=()=>{
  kind=kinds.indexOf(b.dataset.kind);branch=0;invalidate();studio();
};
for (const b of document.querySelectorAll('[data-branch]')) b.onclick=()=>{
  branch=+b.dataset.branch;invalidate();studio();
};
for (const id of ['reset','block','volatile']) $(id).onclick=()=>{
  const bits=tables[branch];
  for (let i=0;i<256;i++) bits[i]=+(id==='reset'||(id==='volatile' && i%16<12));
  invalidate();matrix();
};
$('order').oninput=()=>{invalidate();estimate();};
function observation(value) {
  obs=value;$('expiry').value=String(obs.slot+216000n);
  $('feedDialog').close();invalidate();
}
bind('watch',async()=>observation(await snapshot(val('feedRpc'),val('feed'))),'feedResult');
bind('offline',()=>observation(V.fixture));

function policy() {
  return {kind,lower:amount('lo'),upper:amount('hi'),altLower:kind===1?amount('altLo'):0n,
    altUpper:kind===1?amount('altHi'):0n,locked:amount('locked'),minOut:amount('minOut'),
    maxConfBps:unsigned(val('maxConf')),slipBps:unsigned(val('slip')),expiry:unsigned(val('expiry')),
    interval:kind===2?unsigned(val('interval')):0n,slice:kind===2?amount('slice'):0n,
    inbox:hex(ownerPk(unhex(vault.secret))),allow:packTable(tables[0]),
    alternative:kind===1?packTable(tables[1]):hex(zero)};
}
$('order').onsubmit=async event=>{
  event.preventDefault();
  if ($('prove').disabled) return;
  invalidate();
  const current=revision;
  $('prove').disabled=true;$('verdict').classList.remove('error');
  try {
    const {statement,witness,bundle,order,escrow,venue,newState}=V.draftFill(vault,policy(),obs,branch);
    text('proofState','Proving in worker…');
    const {proof,proveMs,verifyMs}=await compute('prove',{statement,witness});
    if (current!==revision) return;
    last={statement,proof,bundle,order,escrow,venue,newState};
    text('proofState','SPLF transcript verified');
    text('time',proveMs.toFixed(1)+' ms');
    text('stats',proof.length.toLocaleString('en-US')+' proof bytes · '+Math.ceil(proof.length/UPLOAD_CHUNK)+' uploads · '+verifyMs.toFixed(1)+' ms verification');
    text('orderId','Order '+short(order)+' · Policy '+short(bundle.policyCommit)+' · Local routing only');
    $('exports').hidden=false;
    $('exports').scrollIntoView({block:'nearest'});
  } catch(e) {
    if (current!==revision) return;
    text('proofState','Cannot prove fill');text('verdict',e.message);$('verdict').classList.add('error');
  } finally {$('prove').disabled=false;}
};
for (const id of ['verify','tamper']) bind(id,async()=>{
  const current=last,proof=current.proof.slice();
  if (id==='tamper') proof[8]^=1;
  const {valid}=await compute('verify',{statement:current.statement,proof});
  if (current!==last) return;
  check(valid===(id==='verify'),'Unexpected verification result');
  text('verdict',valid?'Original proof accepted':'Edited proof rejected');
},'verdict');
bind('relay',()=>download('proof.smashrelay',proofRelay(last.statement,last.proof)));
bind('export',()=>{
  download('private.minismash',encodeDelegate(last.bundle));
  $('delegateDialog').close();
});
bind('checkRelay',async()=>{
  const bundle=await jsonFile($('relayFile').files[0]);
  const {valid}=await compute('relay',{bundle});
  check(valid,'Invalid proof-only relay');
  text('relayResult','SPLF transcript verified');
},'relayResult');
bind('packets',()=>{
  const route={program:unhex(vault.program),vault:unhex(vault.address),order:unhex(last.order),
    venue:last.venue,newState:last.newState};
  for (const k of ['payer','blockhash','scratch','receipt','cone','vk','nf0','nf1','feed']) route[k]=random(32);
  // Sample rent only. This offline preview never requests a bank quote.
  const scratchLamports='12000000000';
  const plan=packetPlan(last.statement,last.proof,{...route,scratchLamports});
  const file={unsigned:true,simulation:true,scratchLamports,order:last.order,escrow:last.escrow,
    routing:Object.fromEntries(Object.entries(route).map(([k,v])=>[k,hex(v)]))};
  for (const [k,packet] of Object.entries(plan)) file[k]=Array.isArray(packet)?packet.map(b64):b64(packet);
  download('local-v1-packets.json',file);
});

function updateQuote() {
  try {
    const asset=+val('direction');
    text('quote',formatE6(V.quote(vault,asset,amount('pay')))+' '+V.assets[1-asset]);
  } catch {text('quote','—');}
}
$('pay').oninput=$('direction').onchange=updateQuote;
bind('exchange',()=>{
  const asset=+val('direction');
  const value=V.swap(vault,asset,amount('pay'),amount('minimum'));
  invalidate();text('poolResult','Received '+formatE6(value)+' '+V.assets[1-asset]);
},'poolResult');
for (const id of ['mint','redeem']) bind(id,()=>{
  V.outcome(vault,amount('pairs'),id==='redeem');
  invalidate();text('claimResult',id==='mint'?'Pairs minted locally':'Pairs redeemed locally');
},'claimResult');
bind('compare',async()=>{
  const file=$('elfFile').files[0],dump=$('dump').files[0];
  check(file && file.size<=16000000,'Choose a local ELF');
  const account=dump?await jsonFile(dump,24000000):await programData(val('rpc'),val('program'));
  const result=await compareElf(new Uint8Array(await file.arrayBuffer()),account);
  const status=result.matches?(dump?'Dump matches':'RPC matches'):'ELF mismatch';
  text('elfResult',status+' · '+(result.upgradeable?'Upgradeable':'Immutable')+'\nLocal '+result.local+'\nAccount '+result.remote);
  $('elfResult').classList.toggle('error',!result.matches);
},'elfResult');
function render() {
  wallet();studio();updateQuote();
  text('reserves',formatE6(vault.pool[0])+' A · '+formatE6(vault.pool[1])+' B in reserve');
  text('outcomes',[0,2,3].map(i=>formatE6(V.balance(vault,i))+' '+V.assets[i]).join(' · '));
}
const resetStudio=mountStudio({vault:()=>vault,observation:()=>obs,table:()=>tables[0],compute,bind,download});
route();render();startWorker();
if ('serviceWorker' in navigator) navigator.serviceWorker.register('./sw.js').catch(()=>toast('Offline cache unavailable',true));
