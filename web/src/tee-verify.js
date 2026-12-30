// SPDX-License-Identifier: AGPL-3.0-only
import * as C from './constants.js';
import {check,concat,hash,hex,le,random,un64,utf8} from './bytes.js';
import {verifyChain,verifyEC} from './tee-cert.js';
import {nitro} from './tee-nitro.js';
import {stealthSeal} from './private-sync.js';

const roots=[
  [],
  ['9f056bee44377e29308cb5ffa895bdfb62d18881fa6bed8d6f075b0204089cb9',
   '429a69c9422aa258ee4d8db5fcda9c6470ef15f8cd5a9cebd6cbc7d90b863831'],
  ['f2caf5ecc6190b4a8399b78bc58a2bbcd0382375db8a1bfd78a82743874fd225'],
  ['a0af031289f5d5d4132f9186068a7fc13628633ba235777472e29b6b6c67a49e']
];
const view=b=>new DataView(b.buffer,b.byteOffset,b.length);
const u16=(b,i)=>view(b).getUint16(i,true);
const u32=(b,i)=>view(b).getUint32(i,true);
const u64=(b,i)=>view(b).getBigUint64(i,true);
const matches=(b,i,x)=>hex(b.subarray(i,i+x.length))===hex(x);
const nonzero=b=>b.some(Boolean);

async function snp(b,chain,image,data,pins,{now,floor}) {
  check(b.length===1184 && u32(b,0)>=2 && !(u32(b,8)&0xc0000) && !u32(b,48) && u32(b,52)===1 &&
    !(b[72]&28) && matches(b,80,data) && matches(b,144,image) &&
    !nonzero(b.subarray(720,744)) && !nonzero(b.subarray(792)),'Invalid SNP report or policy');
  check(chain.length===3 && floor.length===4,'Expected VCEK, ASK, ARK and four TCB components');
  const {spki,extensions}=await verifyChain(chain,pins,now);
  const amd='2b060104019c7801',chip=extensions.get(amd+'04');
  check(chip?.length===64 && nonzero(chip) && matches(b,416,chip),'VCEK chip mismatch');
  for (const [i,k] of [0,1,6,7].entries()) {
    const n=b[384+k],value=extensions.get(amd+'030'+[1,2,3,8][i]);
    check(b[56+k]>=floor[i] && n>=floor[i] && value &&
      hex(value)===hex(n<128?[2,1,n]:[2,2,0,n]),'SNP TCB mismatch');
  }
  await verifyEC(spki,384,b.subarray(0,672),concat(b.slice(672,720).reverse(),b.slice(744,792).reverse()));
}

function pckPath(b) {
  let pem=new TextDecoder('utf-8',{fatal:true}).decode(b).replace(/\0$/,'').trim();
  const chain=[];
  for (let i=0;i<3;i++) {
    const part=/^-----BEGIN CERTIFICATE-----([A-Za-z0-9+/=\s]+)-----END CERTIFICATE-----/.exec(pem);
    check(part,'Missing PCK certificate');
    chain.push(un64(part[1]));
    pem=pem.slice(part[0].length).trim();
  }
  check(!pem,'Trailing PCK data');
  return chain;
}
async function tdx(b,image,data,pins,{now,floor}) {
  check(b.length>1226 && u16(b,0)===4 && u16(b,2)===2 && u32(b,4)===129 &&
    hex(b.subarray(12,28))==='939a7233f79c4ca9940a0db3957f0607' &&
    floor.length===16 && floor.every((x,i)=>b[48+i]>=x) && (u32(b,168)&0x10000001)===0x10000000 &&
    matches(b,184,image) && matches(b,568,data) && u32(b,632)===b.length-636 &&
    u16(b,764)===6 && u32(b,766)===b.length-770,'Invalid TDX report or policy');
  const end=1220+u16(b,1218),key=b.subarray(700,764),qe=b.subarray(770,1154);
  check(end+6<b.length && u16(b,end)===5 && u32(b,end+2)===b.length-end-6,'Invalid QE data');
  check(!u32(qe,16) && (u64(qe,48)&~4n)===17n && u16(qe,256)===2 && u16(qe,258)>=4 &&
    hex(qe.subarray(128,160))==='dc9e2a7c6f948f17474e34a7fc43ed030f7c1563f1babddf6340c82e0e54a8c5' &&
    matches(qe,320,await hash(key,b.subarray(1220,end))) && !nonzero(qe.subarray(352)),'Invalid QE identity or key');
  const {spki,extensions}=await verifyChain(pckPath(b.subarray(end+6)),pins,now);
  check(extensions.has('2a864886f84d010d01'),'Missing SGX extension');
  await verifyEC(spki,256,qe,b.subarray(1154,1218));
  await verifyEC(key,256,b.subarray(0,632),b.subarray(636,700),true);
}

async function validate(input,trust) {
  const {platform,now,maxAgeMs,skewMs}=input;
  const copy=(b,max)=>{
    check(b instanceof Uint8Array && b.length<=max,'Invalid evidence size');
    return Uint8Array.from(b);
  };
  const node=copy(input.node,C.KEEPER_NODE_LEN),address=copy(input.address,2096),endpoint=copy(input.endpoint,4096);
  const nonce=copy(input.nonce,32),image=copy(input.image,48),quote=copy(input.quote,65536);
  const floor=copy(input.floor,16),pins=trust[platform];
  const certificates=input.certificates??[];
  check([1,2,3].includes(platform) && [now,maxAgeMs,skewMs].every(n=>Number.isSafeInteger(n)&&n>=0) &&
    Array.isArray(certificates) && certificates.length===(platform===1?3:0),'Invalid attestation policy or chain');
  const path=certificates.map(c=>copy(c,8192));
  check(node.length===C.KEEPER_NODE_LEN && u64(node,0)===C.MAGIC_KEEPER_NODE && u64(node,C.K_STATUS)===1n &&
    u64(node,C.K_BONDED)>=BigInt(C.MIN_KEEPER_BOND_DREGG) && u64(node,C.K_MIN_PARK)>0n &&
    u64(node,C.K_PLATFORM)===BigInt(platform) && image.length===48 && nonzero(image) &&
    matches(node,C.K_MEASUREMENT,image),'Inactive keeper or unexpected image');
  check(endpoint.length && address.length===2096 && nonce.length===32 && nonzero(nonce),'Invalid endpoint, address or challenge');
  for (let i=48;i<2096;i+=4) check(u32(address,i)<C.P_LS,'Noncanonical address');
  const binding=await hash([C.TAG_TEE_ATTEST],le(platform,8),image,address);
  check(matches(node,C.K_BINDING,binding) && matches(node,C.K_ENDPOINT,await hash(endpoint)),'Registry binding mismatch');
  const data=concat(binding,nonce),policy={now,maxAgeMs,skewMs,floor};
  if (platform===1) await snp(quote,path,image,data,pins,policy);
  if (platform===2) await nitro(quote,image,data,pins,policy);
  if (platform===3) await tdx(quote,image,data,pins,policy);
  return {address,binding};
}

// Standalone diagnostics accept independent test roots. No release authority.
export async function verifyKeeperAttestationBundle(input,trust=roots) {
  await validate(input,trust);
  return true;
}

// One challenge per opening. Only the production path constructs the sealing
// closure. Keep the checked delivery address private across asynchronous calls.
export function enclaveChallenge() {
  const nonce=random(32),issued=performance.now(),start=Date.now();
  let used=false;
  const fresh=()=>{
    const age=Date.now()-start;
    check(age>=0 && age<120000 && performance.now()-issued<120000,'Request a fresh enclave quote');
  };
  return {nonce:hex(nonce),async verify(input) {
    fresh();
    check(!used,'Challenge already used');
    used=true;
    const {address,binding}=await validate({...input,nonce,now:Date.now(),maxAgeMs:120000,skewMs:5000},roots);
    fresh();
    let sealed=false;
    return async opening=>{
      fresh();
      check(!sealed && opening instanceof Uint8Array && opening.length>0 && opening.length<=65536,'Invalid or reused opening');
      sealed=true;
      const secret=random(32),iv=random(12);
      try {
        const delivery=stealthSeal(address,secret);
        const key=await crypto.subtle.importKey('raw',secret,'AES-GCM',false,['encrypt']);
        const encrypted=await crypto.subtle.encrypt({name:'AES-GCM',iv,additionalData:binding},key,opening);
        fresh();
        return concat(utf8('SPLFMIN1'),delivery,iv,new Uint8Array(encrypted));
      } finally {secret.fill(0);}
    };
  }};
}

// An endorsement path alone cannot authorize a release.
export function verifyHardwareChain(platform,ders,now) {
  check([1,2,3].includes(platform) && (platform===2 || ders.length===3),'Invalid hardware path');
  return verifyChain(ders,roots[platform],now);
}
