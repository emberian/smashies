// SPDX-License-Identifier: AGPL-3.0-only
import * as C from '../src/constants.js';
import {solanaRentExemptLamports} from './devnet-wallet.js';
import * as V from './vault.js';
import {sha,hex,unhex,un64,random,check,concat,le,b64} from '../src/bytes.js';
import {unsigned,decimalE6,formatE6,ownerPk,packTable,permits,covenantCommit,zero} from '../src/spliff-wire.js';
import {impact,payoff,propQuote,propRisk} from '../src/markets.js';
import {matcherDigest} from '../src/spliff-cone.js';
import {stealthAddress,stealthSeal,stealthOpen,syncEpoch,packedEpoch,epochBytes,gapShards} from '../src/private-sync.js';
import {marketRoute,packetPlan} from '../src/solana-tx.js';
import {proofRelay} from '../src/smashies-prover.js';

const $=id=>document.getElementById(id);
const show=(id,x)=>$(id).textContent=x;
const read=id=>unsigned($(id).value.trim());
const amount=id=>decimalE6($(id).value.trim());
const brief=x=>hex(x).slice(0,16)+'…';
const e6=1000000n;
const money=x=>formatE6(x)+' A';

function propPreview() {
  try {
    const [flow,q,r,rate,age,stale,peak,nav,dd,fair]=
      ['flow','q1','q2','rate','age','stale','peak','currentNav','dd','fair'].map(read);
    check(q && r && dd<10000n && fair<10000n,'Use positive outputs and risk limits below 10,000 bps');
    const naive=rate*(q*q+r*r),single=rate*impact(flow,q+r),split=rate*(impact(flow,q)+impact(flow+q,r));
    const meter=(name,id,x)=>{
      $(name).max=Number(single||1n);
      $(name).value=Number(x);
      show(id,String(x));
    };
    meter('naiveBar','naive',naive);meter('splitBar','windowSplit',split);meter('singleBar','single',single);
    show('impactResult','Window split = single · '+split+'\nNaive split saves '+(rate*2n*q*r)+' vs naive single');
    const {spread,cost}=propQuote({flow,qty:q+r,anchor:5n,skew:3n,heavy:true,price:e6,
      conf:700n,stale,age,rate,unitOut:e6,unitIn:e6});
    const out=(q+r)*e6,after=nav*e6+cost-out;
    const {floor,allowed}=propRisk(fair,dd,peak*e6,nav*e6,after,cost,out);
    show('riskResult',(allowed?'Within risk limits':'Risk check refused')+' · '+Number(spread)/100+' bps spread\n'+
      'Input '+formatE6(cost)+' · Output '+String(q+r)+'\nNAV after '+formatE6(after)+' · Floor '+formatE6(floor));
    $('riskResult').classList.toggle('error',!allowed);
  } catch(e) {
    show('riskResult',e.message);
    show('impactResult','');
    for (const id of ['naive','windowSplit','single']) show(id,'—');
    for (const id of ['naiveBar','splitBar','singleBar']) $(id).value=0;
  }
}

export function mountStudio({networkEpoch,vault,observation,table,compute,bind,download}) {
  let desk,last,side='long',busy=false,version=0;
  const mark=()=>({slot:read('perpSlot'),priceE6:amount('mark'),confE6:0n});
  const entry=price=>V.entryPosition(amount('collateral'),amount('cap'),side,read('leverage'),price);
  function preview() {
    $('entry').disabled=!!desk || busy;
    $('openPerp').hidden=!!desk;$('liveActions').hidden=!desk;
    show('leverageLabel',read('leverage')+'×');
    show('leaseStatus',desk?'Live · through slot '+desk.position.maturity:'No live lease');
    try {
      const {priceE6:price,slot}=mark();
      check(price>0n,'Enter a positive mark');
      const p=desk?.position??entry(price),m=desk?.market??{fundL:0n,fundS:0n};
      const y=payoff(p,m,price),claim=p.cash+p.gain;
      show('equity',money(y.equity));show('lpBack',money(y.back));
      show('identityLine',formatE6(y.equity)+' + '+formatE6(y.back)+' = '+money(claim)+' reserved');
      show('perpDetails','Long '+formatE6(p.long)+' · Short '+formatE6(p.short)+'\n'+
        'Entry '+formatE6(p.entryL)+' · '+(y.maintenance?'Maintenance met':'Below maintenance')+
        (desk && slot>p.maturity?' · Expired':''));
      const end=price>p.entryL*2n?price:p.entryL*2n;
      const xy=(i,n)=>(18+414*i).toFixed(2)+' '+(200-180*Number(n)/Number(claim)).toFixed(2);
      const points=Array.from({length:161},(_,i)=>payoff(p,m,end*BigInt(i)/160n));
      for (const [id,key] of [['traderLine','equity'],['lpLine','back']])
        $(id).setAttribute('d','M'+points.map((v,i)=>xy(i/160,v[key])).join('L'));
      $('markLine').setAttribute('d','M'+xy(Number(price)/Number(end),claim)+'V200');
      show('axisMid',formatE6(end/2n));show('axisEnd',formatE6(end));
    } catch(e) {
      show('perpDetails',e.message);
      for (const id of ['identityLine','equity','lpBack','axisMid','axisEnd']) show(id,'—');
      for (const id of ['traderLine','lpLine','markLine']) $(id).removeAttribute('d');
    }
  }
  for (const el of document.querySelectorAll('[data-side]')) el.onclick=()=>{
    side=el.dataset.side;
    for (const b of document.querySelectorAll('[data-side]')) b.setAttribute('aria-pressed',String(side===b.dataset.side));
    preview();
  };
  for (const el of document.querySelectorAll('#perps input')) el.oninput=preview;
  for (const [id,op] of [['openPerp','open'],['rollPerp','heartbeat'],['cashPerp','close'],['expirePerp','expire']])
    bind(id,async()=>{
      check(!busy,'Wait for the current proof');
      const obs=mark(),current=version;
      const draft=V.draftPerp(vault(),desk,op,obs,desk?null:entry(obs.priceE6));
      busy=true;preview();show('perpResult','Proving '+op+' in the local worker…');
      $('mark').disabled=$('perpSlot').disabled=true;
      try {
        const {statement,witness,context}=draft;
        const {proof,proveMs}=await compute('prove',{statement,witness});
        if (current!==version) return;
        desk=draft.position?draft:null;
        last={proof,statement,context};
        $('perpExports').hidden=false;
        $('perpSlot').value=String(obs.slot+1n);
        const result=desk?'Position '+brief(statement.subarray(C.S_CM0,C.S_CM0+32))+' · maturity '+draft.position.maturity:
          'Shielded cash '+money(draft.out0.value)+' · local fork';
        show('perpResult',op+' · branch '+statement[C.S_BRANCH]+' · verified · '+proveMs.toFixed(1)+' ms proving time\n'+result);
      } finally {
        busy=false;$('mark').disabled=$('perpSlot').disabled=false;preview();
      }
    },'perpResult');
  bind('perpRelay',()=>download('perp.smashrelay',proofRelay(last.statement,last.proof)));
  bind('perpPackets',()=>{
    const route={...marketRoute(last.statement,last.context),program:unhex(vault().program),
      vault:unhex(vault().address),scratchLamports:solanaRentExemptLamports(C.SCRATCH_LEN)};
    for (const k of ['payer','blockhash','scratch','receipt','cone','vk','nf0','nf1','feed']) route[k]=random(32);
    const plan=packetPlan(last.statement,last.proof,route);
    const file={unsigned:true,simulation:true};
    for (const [key,value] of Object.entries(plan)) file[key]=Array.isArray(value)?value.map(b64):b64(value);
    download('perp-v1-packets.json',file);
  });

  let pinned;
  for (const id of ['flow','rate','q1','q2','age','stale','peak','currentNav','fair','dd']) $(id).oninput=propPreview;
  const clearPin=()=>{pinned=null;$('configSave').disabled=true;show('pinStatus','');};
  $('coneFile').onchange=clearPin;
  bind('pinCone',async()=>{
    clearPin();
    const file=$('coneFile').files[0];
    check(file && file.size===un64(C.CONE_BASE64).length,'Choose a matcher with the reference byte length');
    const bytes=new Uint8Array(await file.arrayBuffer());
    if (file!==$('coneFile').files[0]) return;
    pinned=matcherDigest(bytes);
    show('pinStatus','Pinned SHA-256\n'+hex(pinned));$('configSave').disabled=false;
  },'pinStatus');
  bind('defaultCone',()=>download('reference.cone',un64(C.CONE_BASE64)));
  bind('configSave',()=>{
    const f=read('fair'),d=read('dd'),s=read('stale');
    check(pinned && f<10000n && d<10000n && s<=10000n,'Invalid risk limits');
    download('prop-config.bin',concat(le(f,8),le(d,8),le(s,8),pinned));
  });

  const viewing=random(32);
  let address,cipher,epoch,epochKey;
  bind('addressGen',()=>{
    address=stealthAddress(viewing,random(16));cipher=null;
    $('addressSave').disabled=$('stealthSeal').disabled=false;
    $('stealthOpen').disabled=$('stealthEdit').disabled=true;
    show('stealthStatus','Address '+brief(sha(address))+' · '+address.length+' bytes\nDiversifier '+hex(address.subarray(0,16)));
    show('deliveryResult','');
  },'stealthStatus');
  bind('addressSave',()=>download('recipient.address',address));
  bind('stealthSeal',()=>{
    const m=random(32);
    cipher=stealthSeal(address,m);
    $('stealthOpen').disabled=$('stealthEdit').disabled=false;
    show('deliveryResult','Sealed '+cipher.length+' bytes · message digest '+brief(sha(m)));
  },'deliveryResult');
  for (const id of ['stealthOpen','stealthEdit']) bind(id,()=>{
    const input=cipher.slice();
    if (id==='stealthEdit') input[3072]^=1;
    const {d,m}=stealthOpen(viewing,input);
    show('deliveryResult','Recovered '+brief(sha(m))+'\nDiversifier '+hex(d));
  },'deliveryResult');

  function resetSync() {
    epoch=null;
    const set=$('shardSet').value;
    $('externalEpoch').hidden=set!=='file';
    $('keeperEpoch').hidden=!set.startsWith('live');
    $('pirModeLabel').hidden=set==='liveGaps';
    show('pageLabel',set==='liveGaps'?'Gap shard · 0–255':'First leaf · multiple of 256');
    show('syncResult','');
  }
  $('keeperEpoch').oninput=resetSync;
  $('shardSet').onchange=$('epochFile').onchange=$('epochRoot').oninput=resetSync;
  $('shard').oninput=()=>show('syncResult','');
  for (const id of ['sync','badSync']) bind(id,async()=>{
    const v=vault(),set=$('shardSet').value,notes=set==='notes',index=Number(read('shard'));
    check(index<256,'Choose an index from 0 to 255');
    if (set.startsWith('live')) {
      const value=id=>$(id).value.trim(),gaps=set==='liveGaps',page=Number(read('pirPage'));
      if (!epoch) epoch=networkEpoch({keeper:value('pirKeeper'),rpc:value('pirRpc'),program:value('pirProgram'),
        vault:value('pirVault'),account:value('pirAccount')||value('pirVault'),epoch:read('pirId'),
        first:gaps?0:page,shard:gaps?page:null,stateless:!gaps && value('pirMode')==='packed'});
      const retrieve=epoch;
      show('syncResult','Checking finalized account and requesting page…');
      const {leaf,root,bytes}=await retrieve(index,id==='badSync');
      if (retrieve===epoch && index===Number(read('shard')))
        show('syncResult','Verified · '+bytes+' B reply · root '+brief(root)+'\nShard '+hex(leaf));
      return;
    }
    const external=set==='file',key=external?$('epochFile').files[0]:v.roots.at(-1)+notes;
    if (!epoch || epochKey!==key || epoch.rotations===256) {
      if (external) {
        check(key && key.size===epochBytes,'Choose a '+epochBytes.toLocaleString('en-US')+'-byte epoch');
        const expected=$('epochRoot').value.trim(),root=unhex(expected,32);
        const bytes=new Uint8Array(await key.arrayBuffer());
        if (key!==$('epochFile').files[0] || $('epochRoot').value.trim()!==expected ||
          set!==$('shardSet').value || index!==Number(read('shard')) || v!==vault()) return;
        epoch=packedEpoch(bytes,root);
      } else {
        const leaves=notes?Array.from({length:256},(_,i)=>v.notes[i]?unhex(v.notes[i].cm):zero):gapShards(v.spent);
        epoch=syncEpoch(leaves);
      }
      epochKey=key;
    }
    const record=epoch.retrieve(index,epoch.root,id==='badSync');
    show('syncResult',record?'Verified · 1,960 B payload · root '+brief(epoch.root)+'\nShard '+hex(record):
      'Local abort · no retry sent');
  },'syncResult');

  const names=['Deposit','Transfer','Withdraw','Create order','Fill order','Cancel','Cross','AMM swap',
    'Issue pair','Redeem','Perp liquidity','Open','Settle','Expire','PropVault'];
  names.forEach((name,i)=>{
    const option=document.createElement('option');
    option.value=String(i+1);option.textContent=(i+1)+' · '+name;
    if (i===1) option.setAttribute('selected','');
    $('covAction').append(option);
  });
  let built;
  function covenant() {
    const action=Number(read('covAction')),obs={...observation(),action},value=amount('covValue');
    const c={cap:amount('covCap'),minSlot:read('covFirst'),maxSlot:read('covLast'),mask:1n<<BigInt(action),
      conf:read('covConf'),lut:unhex(packTable(table())),salt:built?.salt??random(32)};
    return {obs,value,c};
  }
  bind('covMake',()=>{
    built=null;
    const {obs,value,c}=covenant(),ok=permits(c,obs,value);
    built=c;
    show('covResult',(ok?'Permitted':'Denied')+' at slot '+obs.slot+' · spec '+brief(covenantCommit(c))+
      '\nOwner commitment '+hex(ownerPk(unhex(vault().secret),c)));
  },'covResult');
  bind('covProve',async()=>{
    const {obs,value,c}=covenant();
    check(built && hex(covenantCommit(built))===hex(covenantCommit(c)),'Build the current rule first');
    check(obs.action===C.ACT_SHIELD_TRANSFER,'The test transfer requires action 2');
    const {statement,witness}=V.draftCovenant(vault(),c,value,obs);
    const current=version;
    const {proof}=await compute('prove',{statement,witness});
    if (version===current) show('covResult','Host rule permitted transfer · '+proof.length+'-byte transcript verified');
  },'covResult');
  preview();propPreview();
  return ()=>{version++;desk=last=built=epoch=null;$('perpExports').hidden=true;
    for (const id of ['covResult','perpResult','syncResult']) show(id,'');
    preview();
  };
}
