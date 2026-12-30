// SPDX-License-Identifier: AGPL-3.0-only
// Host predicates and trace inputs. Only the context and statement are public.
import * as C from './constants.js';
import {check,concat,le,hex,sha} from './bytes.js';

const E=1000000n,word=x=>le(x,8),words=(...ns)=>concat(...ns.map(word));
const eq=(x,y)=>hex(x)===hex(y),present=x=>x.some(Boolean),abs=x=>x<0n?-x:x;
const max=(x,y)=>x>y?x:y,min=(x,y)=>x<y?x:y;
const view=b=>new DataView(b.buffer,b.byteOffset,b.length);
const part=(b,i)=>b.subarray(i,i+32);
const u=(b,i)=>view(b).getBigUint64(i,true),signed=(b,i)=>view(b).getBigInt64(i,true);
function i64(x) {
  check(BigInt.asIntN(64,x)===x,'Funding out of range');
  return word(BigInt.asUintN(64,x));
}
export const isPerp=a=>a>=C.ACT_PERP_LP && a<=C.ACT_PERP_EXPIRE;
export const marketBytes=m=>concat(words(m.total,m.reserved,m.supply),i64(m.fundL),i64(m.fundS),word(m.slot),m.salt);
export const positionBytes=p=>p?concat(words(p.long,p.short,p.cash,p.gain,p.entryL,p.entryS),
  i64(p.snapL),i64(p.snapS),word(p.maturity),p.salt):new Uint8Array(104);
export const marketHash=(vault,m)=>sha([C.TAG_PERP_STATE],vault,marketBytes(m));
export function publicPerpState(data,vault=data.slice(8,40)) {
  check(data.length===C.PUBLIC_PERP_LEN && u(data,0)===C.MAGIC_PERP && eq(vault,part(data,8)) &&
    u(data,C.P_PUBLIC)===1n,'Invalid public market header');
  const i=C.P_AGGREGATES;
  const m={total:u(data,i),reserved:u(data,i+8),supply:u(data,i+16),fundL:signed(data,i+24),
    fundS:signed(data,i+32),slot:u(data,i+40),salt:new Uint8Array(32)};
  check(m.reserved<=m.total && eq(part(data,40),marketHash(vault,m)),'Invalid public market state');
  return m;
}

export function crossMiniPropContext(order,venueKey,prop,next,age) {
  check(order.length===256 && u(order,8)===1n && prop.length===C.PROP_LEN && u(prop,0)===C.MAGIC_PROP &&
    eq(part(order,16),part(prop,8)) && venueKey.length===32 && next.length===32 && present(next) &&
    present(part(prop,40)) && !eq(next,part(prop,40)) && age<=30n,'Invalid order or PropVault snapshot');
  return concat(order.subarray(48,160),venueKey,part(prop,40),next,prop.subarray(C.PROP_FAIRNESS),word(age));
}

export const positionNote=(id,p)=>({asset:C.ASSET_PERP_POS,value:p.cash+p.gain,
  pk:sha([C.TAG_OWNER_PK],id),salt:sha([C.TAG_PERP_POS],positionBytes(p))});

// Lean Int.ediv floors negative numerators, unlike BigInt division.
const floorE6=x=>(x-(x<0n?E-1n:0n))/E;
export function payoff(p,m,price) {
  const funding=floorE6(p.long*(m.fundL-p.snapL)+p.short*(m.fundS-p.snapS));
  const pnl=floorE6(p.long*(price-p.entryL))+floorE6(p.short*(p.entryS-price))-funding;
  const claim=p.cash+p.gain,equity=min(claim,max(0n,p.cash+pnl));
  const gross=((p.long+p.short)*price+E-1n)/E;
  return {pnl,funding,equity,back:claim-equity,gross,maintenance:equity*10000n>=gross*BigInt(C.PERP_MM_BPS)};
}

export function perpTrace(s,w) {
  const t=w.tail;
  const state=i=>({total:u(t,i),reserved:u(t,i+8),supply:u(t,i+16),fundL:signed(t,i+24),
    fundS:signed(t,i+32),slot:u(t,i+40),salt:part(t,i+48)});
  const pos=i=>({long:u(t,i),short:u(t,i+8),cash:u(t,i+16),gain:u(t,i+24),entryL:u(t,i+32),
    entryS:u(t,i+40),snapL:signed(t,i+48),snapS:signed(t,i+56),maturity:u(t,i+64),salt:part(t,i+72)});
  const m=state(0),n=state(80),p=pos(160),q=pos(264),price=s.priceE6,x=w.left.note.value,y=w.out0.value;
  return {m,n,p,q,
    messages:[...[m,n].map(a=>concat([C.TAG_PERP_STATE],w.pool.subarray(32),marketBytes(a))),
      ...[p,q].map(a=>concat([C.TAG_PERP_POS],positionBytes(a)))],
    sums:[[p.cash,p.gain],[q.cash,q.gain],[p.long,p.short],[q.long,q.short],[m.total,x],
      [m.reserved,y],[n.total,y],[n.reserved,x],[m.supply,y]],
    products:[[p.long,price],[p.short,price],[p.long,p.entryL],[p.short,p.entryS],[q.long,price],
      [q.short,price],[x,m.supply],[x,m.total],[y,10000n],[p.cash,20n],[q.cash,20n],[y,m.total]]};
}

export function checkPerp(s,w,cm) {
  const {m,n,p,q,messages}=perpTrace(s,w);
  const {action,asset,slot,priceE6:price}=s,ctx=w.context,prior=part(ctx,32),after=part(ctx,64);
  const x=w.left.note,auth=w.right.note,y=w.out0,z=w.out1,lp=action===C.ACT_PERP_LP;
  check(!present(s.terms) && x.value===w.sold && y.value===w.received && price>s.confE6 &&
    !auth.value && !auth.asset && !z.value && !z.asset,'Invalid market notes or observation');
  const publicPair=present(prior) && !present(m.salt) && !present(n.salt);
  check(present(part(ctx,0)) && m.reserved<=m.total && n.reserved<=n.total && n.slot===slot &&
    (publicPair || (present(n.salt) && !eq(n.salt,m.salt))) && present(after) && !eq(after,prior) && eq(after,sha(messages[1])),
    'Invalid market state');
  if (present(prior)) {
    const step=BigInt(C.PERP_MAX_FUND_STEP)*(slot-m.slot);
    check((publicPair || present(m.salt)) && eq(prior,sha(messages[0])) && abs(n.fundL-m.fundL)<=step &&
      abs(n.fundS-m.fundS)<=step,'Invalid prior state or funding step');
  } else check(lp && !present(marketBytes(m)) && !n.fundL && !n.fundS,'Invalid market initialization');
  if (lp) {
    check(!present(positionBytes(p)) && !present(positionBytes(q)) && m.reserved===n.reserved &&
      x.value && y.value && eq(x.pk,y.pk) && asset===x.asset,'Invalid liquidity notes');
    if (asset===C.ASSET_MINT_A) check(y.asset===C.ASSET_PERP_LP &&
      (m.supply ? m.total && y.value===x.value*m.supply/m.total : !m.total && y.value===x.value) &&
      n.total===m.total+x.value && n.supply===m.supply+y.value,'Invalid share mint');
    else check(asset===C.ASSET_PERP_LP && !y.asset && n.supply+x.value===m.supply &&
      y.value===x.value*m.total/m.supply && n.total+y.value===m.total,'Invalid share burn');
    return;
  }
  const id=part(ctx,96),oldCm=part(ctx,128),pk=part(ctx,160),maturity=u(ctx,192),next=u(ctx,200);
  check(!asset && present(id) && present(pk) && m.supply===n.supply && m.supply>0n,'Invalid lease');
  function matches(pos,note) {
    const expected=positionNote(id,pos);
    return note.asset===expected.asset && note.value===expected.value && note.value>0n &&
      eq(note.pk,expected.pk) && eq(note.salt,expected.salt) && present(pos.salt);
  }
  if (action===C.ACT_PERP_OPEN || s.branch===1)
    check(q.entryL===price && q.entryS===price && q.snapL===n.fundL && q.snapS===n.fundS &&
      q.maturity===next && next===slot+BigInt(C.PERP_LEASE_SLOTS) && matches(q,y) &&
      !eq(q.salt,p.salt),'Invalid new position');
  if (action===C.ACT_PERP_OPEN) {
    const notional=(q.long+q.short)*price;
    check(!present(positionBytes(p)) && !present(oldCm) && !maturity && !x.asset && eq(x.pk,pk) &&
      x.value===q.cash && q.cash && q.gain && q.cash*E<=notional && notional<=q.cash*20n*E &&
      n.total===m.total+q.cash && n.reserved===m.reserved+q.cash+q.gain,'Invalid leverage or reserve');
    return;
  }
  check(matches(p,x) && eq(cm,oldCm) && maturity===p.maturity && x.value<=m.reserved,'Lease opening mismatch');
  check(action===C.ACT_PERP_EXPIRE ? slot>maturity && !s.branch : slot<=maturity && eq(auth.pk,pk),
    'Outside lease window or wrong beneficiary');
  const {equity,back,maintenance}=payoff(p,n,price);
  if (s.branch) check(maintenance && q.long===p.long && q.short===p.short && q.cash===equity &&
    q.gain===back && n.total===m.total && n.reserved===m.reserved,'Maintenance margin or rollover failed');
  else check(!present(positionBytes(q)) && !next && !y.asset && eq(y.pk,pk) && y.value===equity &&
    n.total+equity===m.total && n.reserved+x.value===m.reserved,'Invalid cash settlement');
}

export const impact=(flow,qty)=>(2n*flow+qty)*qty;
const nav=(a,b,price)=>a*price+b*E;
const ceil=(n,d)=>(n+d-1n)/d;
export const propBytes=m=>concat(words(m.a,m.b,m.supply),le(m.peak,16),words(m.slot,m.buy,m.sell),m.curve,m.salt);
const propMessage=m=>concat([C.TAG_PROP_STATE],propBytes(m));

export function propQuote({flow,qty,anchor,skew,heavy,price,conf,stale,age,rate,unitOut,unitIn}) {
  check(price>conf && age<=30n && stale<=10000n && qty>0n,'Invalid price, age or quantity');
  const spread=100n*(anchor+ceil(conf*10000n,price)+(heavy?skew:0n))+stale*age;
  const cost=qty*(E+spread)+100n*rate*impact(flow,qty);
  return {spread,cost,minIn:ceil(unitOut*cost,E*unitIn)};
}
export function propRisk(fair,dd,peak,before,after,input,output) {
  const floor=ceil((10000n-dd)*max(peak,before),10000n);
  return {floor,allowed:fair<10000n && dd<10000n && after>=floor && abs(output-input)*10000n<=fair*output};
}

export function propTransition(s,w) {
  const ctx=w.context,t=w.tail,{asset,branch,slot,priceE6:price,confE6:conf}=s;
  const m={a:u(t,0),b:u(t,8),supply:u(t,16),peak:u(t,24)+(u(t,32)<<64n),slot:u(t,40),
    buy:u(t,48),sell:u(t,56),curve:part(t,64),salt:part(t,96)};
  const curve=t.subarray(128,216),salt=part(t,216),shares=u(t,248);
  const fair=u(ctx,96),dd=u(ctx,104),stale=u(ctx,112),age=u(ctx,152),digest=part(ctx,120);
  const prior=part(ctx,32),fresh=!present(prior);
  const x=w.sold,y=w.received,burn=asset===C.ASSET_PROP_LP;
  const buy=slot===m.slot?m.buy:0n,sell=slot===m.slot?m.sell:0n;
  const a=m.a+(branch?(asset?-y:x):burn?-x:x);
  const b=m.b+(branch?(asset?x:-y):burn?-y:y);
  const supply=m.supply+(branch?0n:burn?-shares:shares);
  const before=nav(m.a,m.b,price),after=nav(a,b,price),peak=max(m.peak,before);
  const n={a,b,supply,slot,salt,curve:m.curve,buy:buy+(branch && asset?y:0n),
    sell:sell+(branch && !asset?y:0n),peak:branch?peak:m.supply?max(after,ceil(peak*supply,m.supply)):after};
  return {m,n,curve,shares,fair,dd,stale,age,digest,fresh,prior,buy,sell,before,after,
    messages:[propMessage(m),propMessage(n),curve]};
}

export function checkProp(s,w,index) {
  const {asset,branch,slot,priceE6:price,confE6:conf}=s;
  const {m,n,curve,shares,fair,dd,stale,age,digest,fresh,prior,buy,sell,before,after,messages}=propTransition(s,w);
  const x=w.sold,y=w.received,curveSalt=part(curve,56);
  const left=w.left.note,right=w.right.note,out=w.out0,change=w.out1;
  const valid=m=>m.supply?m.a>0n && m.b>0n && m.peak>0n:!m.a && !m.b && !m.peak;
  check(price>conf && fair<10000n && dd<10000n && stale<=10000n && age<=30n && slot>=m.slot &&
    present(part(w.context,0)) && eq(sha(curve),m.curve) && valid(m) && valid(n) &&
    [m.salt,n.salt,curveSalt].every(present) && new Set([m.salt,n.salt,curveSalt].map(hex)).size===3,
    'Invalid PropVault state, curve or limits');
  check(present(part(w.context,64)) && !eq(prior,part(w.context,64)) &&
    (fresh ? !branch && !m.supply && !m.peak && !m.slot && !m.buy && !m.sell && !present(s.terms) :
    eq(prior,sha(messages[0])) && eq(digest,s.terms)) && eq(part(w.context,64),sha(messages[1])),
    'Invalid PropVault commitments');
  if (asset!==C.ASSET_PROP_LP) check(x>0n && y>0n,'Empty trade');
  if (branch) {
    const [unitIn,unitOut]=asset?[E,price]:[price,E],input=x*unitIn,output=y*unitOut;
    const heavy=asset?m.b*E>=m.a*price:m.a*price>=m.b*E;
    const {minIn}=propQuote({flow:asset?buy:sell,qty:y,anchor:u(curve,0),rate:u(curve,8),skew:u(curve,16),
      heavy,price,conf,stale,age,unitOut,unitIn});
    check(asset<=1 && !shares && m.supply && left.asset===asset && !right.value &&
      out.asset===1-asset && out.value===y && change.asset===asset && change.value+x===left.value &&
      ((curve[24+(index>>>3)]>>>(index&7))&1) && x>=minIn &&
      propRisk(fair,dd,m.peak,before,after,input,output).allowed,'PropVault quote or risk check failed');
  } else if (asset===C.ASSET_PROP_LP) {
    check(m.supply && shares>0n && shares<=m.supply && x===shares*m.a/m.supply && y===shares*m.b/m.supply &&
      left.asset===asset && left.value===shares && !right.value && !out.asset && out.value===x &&
      change.asset===1 && change.value===y,'Invalid PropVault redemption');
  } else check(!asset && !left.asset && left.value===x && right.asset===1 && right.value===y &&
    out.asset===C.ASSET_PROP_LP && !change.value && out.value===shares && shares>0n &&
    shares===(m.supply?min(x*m.supply/m.a,y*m.supply/m.b):min(x,y)),'Invalid PropVault mint');
}

// The live index follows insertion order. The tagged empty subtree on
// each padding level is implicit in the settlement packet.
const top=(1n<<256n)+1n;
const gap=(l,r)=>({hash:sha([C.TAG_TACHYON],le(l,33),le(r,33))});
const pair=(l,r)=>sha([C.TAG_TACHYON,1],l,r);
const fork=(x,l,r)=>({x,l,r,hash:pair(l.hash,r.hash)});
function split(tree,x) {
  let l=0n,r=top,t=tree;
  const frames=[];
  while (t.x!==undefined) {
    check(t.x!==x,'Already spent');
    check(frames.length<255,'Shard opening too long');
    frames.push(t);
    if (x<t.x) {r=t.x;t=t.l;} else {l=t.x;t=t.r;}
  }
  const path=[le(l,33),le(r,33),[frames.length]];
  t=fork(x,gap(l,x),gap(x,r));
  for (const f of frames.reverse()) {
    const right=x>f.x;
    path.push([Number(right)],right?f.l.hash:f.r.hash);
    t=right?fork(f.x,f.l,t):fork(f.x,t,f.r);
  }
  return [t,concat(...path)];
}

export function tachyonShard(shard,depth) {
  check(Number.isInteger(shard) && shard>=0 && shard<256 && Number.isInteger(depth) && depth>=1 && depth<=24);
  return {shard,depth,window:0n,active:gap(0n,top),union:gap(0n,top)};
}
export function tachyonRollover(state) {
  check(state.window<0xffffffffffffffffn);
  return {...state,window:state.window+1n,active:gap(0n,top)};
}
export function tachyonBurn(state,nf) {
  check(nf.length===32 && present(nf) && nf[0]===state.shard,'Wrong shard');
  let x=0n;
  for (let i=31;i>=0;i--) x=x*256n+BigInt(nf[i]);
  const [active,a]=split(state.active,x+1n),[union,b]=split(state.union,x+1n);
  return {state:{...state,active,union},opening:concat(a,b)};
}
export function tachyonRoots({active,union,depth}) {
  let a=active.hash,b=union.hash,empty=sha([C.TAG_TACHYON]);
  for (let i=0;i<depth;i++) {
    a=pair(a,empty);b=pair(b,empty);empty=pair(empty,empty);
  }
  return concat(a,b);
}
export function checkTachyonShard(state,vault,data) {
  check(data.length===C.TACHYON_LEN && u(data,0)===C.MAGIC_TACHYON && eq(part(data,8),vault) &&
    u(data,C.T_SHARD)===BigInt(state.shard+256*state.depth) && u(data,C.T_WINDOW)===state.window &&
    eq(tachyonRoots(state),data.subarray(C.T_ACTIVE)),'Wrong shard or outdated openings');
}
