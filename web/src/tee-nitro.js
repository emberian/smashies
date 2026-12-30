// SPDX-License-Identifier: AGPL-3.0-only
import {check,concat,hex,utf8} from './bytes.js';
import {verifyChain,verifyEC} from './tee-cert.js';

const invalid='Invalid Nitro document';
const bytes=b=>b instanceof Uint8Array;
function decode(b,pos=0) {
  const take=n=>{
    check(Number.isSafeInteger(n) && n<=b.length-pos,invalid);
    const out=b.subarray(pos,pos+n);
    pos+=n;
    return out;
  };
  function read(depth) {
    check(depth>0,invalid);
    const h=take(1)[0],major=h>>5,arg=h&31;
    check(arg<28,invalid);
    let n=arg;
    if (arg>=24) {
      const width=1<<(arg-24);
      n=take(width).reduce((a,x)=>256*a+x,0);
      check(Number.isSafeInteger(n) && n>=(width===1?24:2**(4*width)),invalid);
    }
    if (major===0) return n;
    if (major===2) return take(n);
    if (major===3) return new TextDecoder('utf-8',{fatal:true,ignoreBOM:true}).decode(take(n));
    if (h===246) return null;
    check(n<=32,invalid);
    if (major===4) return Array.from({length:n},()=>read(depth-1));
    check(major===5,invalid);
    const map=new Map();
    for (let i=0;i<n;i++) {
      const k=read(depth-1);
      check((typeof k==='string'||typeof k==='number') && !map.has(k),invalid);
      map.set(k,read(depth-1));
    }
    return map;
  }
  const item=read(4);
  check(pos===b.length,invalid);
  return item;
}
function bstr(b) {
  const n=b.length;
  return concat(n<24?[64+n]:n<256?[88,n]:[89,n>>8,n&255],b);
}
export async function nitro(b,image,data,pins,{now,maxAgeMs,skewMs}) {
  const items=decode(b,b[0]===210?1:0);
  check(Array.isArray(items) && items.length===4,invalid);
  const [prot,headers,payload,sig]=items;
  check(bytes(prot) && hex(prot)==='a1013822' && headers instanceof Map && !headers.size &&
    bytes(payload) && bytes(sig) && sig.length===96,'Expected COSE ES384');
  const doc=decode(payload);
  check(doc instanceof Map,invalid);
  const module=doc.get('module_id'),ts=doc.get('timestamp'),pcrs=doc.get('pcrs'),user=doc.get('user_data');
  check(typeof module==='string' && module.length && doc.get('digest')==='SHA384' &&
    bytes(user) && hex(user)===hex(data) && pcrs instanceof Map,invalid);
  check(Number.isSafeInteger(ts) && ts>0 && ts>=now-maxAgeMs && ts<=now+skewMs,'Stale Nitro document');
  for (const [i,v] of pcrs) check(Number.isInteger(i) && i<32 && bytes(v) && v.length===48,invalid);
  check([0,1,2].every(i=>pcrs.get(i)?.some(Boolean)) && hex(pcrs.get(0))===hex(image),'Debug or unexpected Nitro image');
  const bundle=doc.get('cabundle');
  check(Array.isArray(bundle),invalid);
  const {spki}=await verifyChain([doc.get('certificate'),...bundle.reverse()],pins,now);
  await verifyEC(spki,384,concat([132,106],utf8('Signature1'),bstr(prot),[64],bstr(payload)),sig);
}
