// SPDX-License-Identifier: AGPL-3.0-only
// Bounded DER for the ordered hardware certificate paths. No OS trust
// store, issuer discovery or network requests based on untrusted evidence.
import {check,concat,hash,hex} from './bytes.js';

const invalid='Malformed hardware certificate';
const equal=(a,b)=>a.length===b.length && a.every((x,i)=>x===b[i]);
const sha256='300a06082a8648ce3d040302',sha384='300a06082a8648ce3d040303';
const pss='a00f300d06096086480165030402020500a11c301a06092a864886f70d010108300d06096086480165030402020500a203020130';
const rsaAlgorithms=['304606092a864886f70d01010a3039'+pss+'a303020101','304106092a864886f70d01010a3034'+pss];

class DER {
  constructor(bytes) { this.bytes=bytes; this.pos=0; }
  done() { check(this.pos===this.bytes.length,invalid); }
  more() { return this.pos<this.bytes.length; }
  next(tag) {
    const start=this.pos,b=this.bytes;
    check(this.pos+2<=b.length && b[this.pos++]===tag,invalid);
    let n=b[this.pos++];
    if (n>=128) {
      const w=n-128;
      check(w>=1 && w<=2 && this.pos+w<=b.length && b[this.pos]!==0,invalid);
      n=b[this.pos++];
      if (w===2) n=n*256+b[this.pos++];
      check(n>=128,invalid);
    }
    const off=this.pos;
    this.pos+=n;
    check(this.pos<=b.length,invalid);
    return {value:b.subarray(off,this.pos),raw:b.subarray(start,this.pos)};
  }
  seq() { return new DER(this.next(48).value); }
  integer() {
    const b=this.next(2).value;
    check(b.length && b[0]<128 && (b.length===1 || b[0] || b[1]>=128),invalid);
    return b[0]===0 ? b.subarray(1) : b;
  }
  time() {
    const tag=this.bytes[this.pos];
    check(tag===23 || tag===24,invalid);
    let text=String.fromCharCode(...this.next(tag).value);
    check(text.length===(tag===23?13:15) && /^\d+Z$/.test(text),invalid);
    if (tag===23) text=(Number(text.slice(0,2))<50?'20':'19')+text;
    const t=Date.UTC(+text.slice(0,4),+text.slice(4,6)-1,+text.slice(6,8),+text.slice(8,10),+text.slice(10,12),+text.slice(12,14));
    check(new Date(t).toISOString().replace(/[-:T]|\.000/g,'')===text,invalid);
    return t;
  }
}
function sequence(bytes) {
  const reader=new DER(bytes),inner=reader.seq();
  reader.done();
  return inner;
}
function parse(der,depth,now) {
  check(der instanceof Uint8Array && der.length<=8192,invalid);
  const cert=sequence(der),tbs=cert.next(48),alg=hex(cert.next(48).raw),bits=cert.next(3).value;
  cert.done();
  const c=new DER(tbs.value);
  check(hex(c.next(160).value)==='020102' && bits[0]===0,invalid);
  c.integer();
  check(hex(c.next(48).raw)===alg,invalid);
  const issuer=c.next(48).raw,validity=c.seq();
  check(validity.time()<=now && now<=validity.time(),'Certificate outside validity period');
  validity.done();
  const subject=c.next(48).raw,spki=c.next(48).raw;
  const extensions=new Map();
  if (c.more()) {
    const exts=sequence(c.next(163).value);
    while (exts.more()) {
      const e=exts.seq(),oid=hex(e.next(6).value);
      check(!extensions.has(oid),invalid);
      if (e.bytes[e.pos]===1) {
        check(hex(e.next(1).value)==='ff' && ['551d13','551d0f'].includes(oid),'Unsupported critical extension');
      }
      extensions.set(oid,e.next(4).value);
      e.done();
    }
  }
  c.done();
  // A VCEK may omit both extensions. Only an explicit CA can issue.
  let ca=false;
  if (extensions.has('551d13')) {
    const basic=sequence(extensions.get('551d13'));
    if (basic.more()) {
      check(hex(basic.next(1).value)==='ff',invalid);
      ca=true;
      if (basic.more()) {
        const n=basic.integer();
        check(n.length<=1 && depth-1<=(n[0]??0),'Certificate path too long');
      }
    }
    basic.done();
  }
  check(ca===(depth>0),'Incorrect certificate role');
  if (extensions.has('551d0f')) {
    const ku=new DER(extensions.get('551d0f')),u=ku.next(3).value;
    ku.done();
    check(u.length>=2 && u[0]<8 && (ca ? u[1]&4 : (u[1]&132)===128),'Wrong key usage');
  }
  return {msg:tbs.raw,alg,sig:bits.subarray(1),issuer,subject,spki,extensions};
}
function rawSignature(sig,size) {
  const reader=sequence(sig),out=new Uint8Array(2*size);
  for (const end of [size,2*size]) {
    const n=reader.integer();
    check(n.length && n.length<=size,invalid);
    out.set(n,end-n.length);
  }
  reader.done();
  return out;
}
export async function verifyEC(spki,bits,msg,sig,raw=false) {
  const alg={name:'ECDSA',namedCurve:'P-'+bits};
  const key=await crypto.subtle.importKey(raw?'raw':'spki',raw?concat([4],spki):spki,alg,false,['verify']);
  check(sig.length===bits/4 && await crypto.subtle.verify({name:'ECDSA',hash:'SHA-'+bits},key,sig,msg),
    'Invalid attestation signature');
}
export async function verifyChain(ders,pins,now) {
  check(ders.length>=2 && ders.length<=8,'Incorrect certificate count');
  const path=ders.map((der,i)=>parse(der,i,now)),root=path.at(-1);
  check(pins.includes(hex(await hash(root.spki))),'Untrusted hardware root');
  check(new Set(path.map(c=>hex(c.spki))).size===path.length,'Duplicate key in chain');
  for (const [i,{issuer,alg,msg,sig}] of path.entries()) {
    const {subject,spki}=path[i+1]??root;
    check(equal(subject,issuer),'Certificate issuer mismatch');
    if (rsaAlgorithms.includes(alg)) {
      const key=await crypto.subtle.importKey('spki',spki,{name:'RSA-PSS',hash:'SHA-384'},false,['verify']);
      check(key.algorithm.modulusLength>=3072 && await crypto.subtle.verify({name:'RSA-PSS',saltLength:48},key,sig,msg),
        'Invalid endorsement signature');
    } else {
      check(alg===sha256 || alg===sha384,'Unsupported certificate algorithm');
      const bits=alg===sha256?256:384;
      await verifyEC(spki,bits,msg,rawSignature(sig,bits/8));
    }
  }
  return path[0];
}
