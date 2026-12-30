// SPDX-License-Identifier: AGPL-3.0-only
// Only the public key, transform tables and pipelines survive a submission.
import {SPLIFF_K as K,SPLIFF_M as M,SPLIFF_TAU as TAU,SPLIFF_ALPHA_MAX,
  P_LS as P,SPLIFF_RING_DEG as N,SPLIFF_NSIS as R,SPLIFF_BLK_RINGS as BLOCK,
  SPLIFF_BLK_DATA_RINGS as DATA,SPLIFF_SLOT_DEG,SPLIFF_RADIX,SPLIFF_PB_DIGITS} from './constants.js';
import {fold} from './spliff-cone.js';
import {check} from './bytes.js';
import {commitDigits,forwardTables,digits,add,mul} from './spliff-field.js';
import {blockKeyCopy,prepareBlock} from './smashies-prover.js';
import {packPirReply,stealthSecret,cpuScanStealthBatch,stealthCandidate} from './private-sync.js';

export const computeWGSL=`
const P_LS = 2147483249u;
const MASK31 = 0x7fffffffu;

fn canonical(x: u32) -> u32 {
  return select(x, x - P_LS, x >= P_LS);
}
fn residue(word: u32) -> u32 {
  let x = bitcast<i32>(word);
  return u32(x + select(0, i32(P_LS), x < 0));
}
fn mod_pls_add(a: u32, b: u32) -> u32 { return canonical(a + b); }
fn mod_pls_sub(a: u32, b: u32) -> u32 { return canonical(a + P_LS - b); }

// Split each factor into 16 + 15 bits. The cross sum fits in 32 bits.
// Carry bit 31 of the low product separately from the carry of s.
fn mul62(a: u32, b: u32) -> vec2<u32> {
  let alo = a & 65535u;
  let ahi = a >> 16u;
  let blo = b & 65535u;
  let bhi = b >> 16u;
  let lo = alo * blo;
  let mid = alo * bhi + ahi * blo;
  let s = (lo & MASK31) + ((mid & 32767u) << 16u);
  let hi = ((ahi * bhi) << 1u) + (mid >> 15u) + (lo >> 31u) + (s >> 31u);
  return vec2<u32>(s & MASK31, hi);
}
fn reduce62(lo: u32, hi: u32) -> u32 {
  // 399 * hi = low + high * 2^22. Split high at bit 9 so its
  // upper part multiplies 2^31. All three contributions are below P.
  let low = 399u * (hi & 0x3fffffu);
  let high = 399u * (hi >> 22u);
  return mod_pls_add(mod_pls_add(canonical(lo), low),
                     mod_pls_add((high & 511u) << 22u, 399u * (high >> 9u)));
}
fn times(a: u32, b: u32) -> u32 {
  let p = mul62(a, b);
  return reduce62(p.x, p.y);
}
fn accumulate(acc: vec3<u32>, p: vec2<u32>) -> vec3<u32> {
  let s0 = acc.x + p.x;
  let s1 = acc.y + p.y + (s0 >> 31u);
  return vec3<u32>(s0 & MASK31, s1 & MASK31, acc.z + (s1 >> 31u));
}
fn finish(acc: vec3<u32>) -> u32 {
  // At most 8192 terms, so acc.z < 8192 and 399^2 * acc.z < P.
  return mod_pls_add(reduce62(acc.x, acc.y), 159201u * acc.z);
}

@group(0) @binding(0) var<storage, read> src: array<u32>;
@group(0) @binding(1) var<storage, read> aux: array<u32>;
@group(0) @binding(2) var<storage, read_write> dst: array<u32>;
@group(0) @binding(3) var<storage, read> gaps: array<vec2<u32>>;

// One thread transforms a fixed degree across all eight slots.
@compute @workgroup_size(64)
fn transform_batch(@builtin(global_invocation_id) id: vec3<u32>) {
  let ring = id.x >> 5u;
  let gap = gaps[id.y];
  if (ring >= gap.x && ring < gap.y) { return; }
  let base = (id.y * 256u + ring) * 256u;
  let k = id.x & 31u;
  var a: array<u32, 8>;
  for (var i = 0u; i < 8u; i++) {
    a[reverseBits(i) >> 29u] = times(residue(src[base + i*32u + k]), aux[i]);
  }
  for (var stride = 1u; stride < 8u; stride *= 2u) {
    for (var i = 0u; i < 8u; i += 2u*stride) {
      for (var j = 0u; j < stride; j++) {
        let x = a[i+j];
        let y = times(a[i+j+stride], aux[8u + j*4u/stride]);
        a[i+j] = mod_pls_add(x, y);
        a[i+j+stride] = mod_pls_sub(x, y);
      }
    }
  }
  for (var i = 0u; i < 8u; i++) {
    let pos = 2u*base + i*64u + k;
    dst[pos] = times(a[i], aux[16u+i]);
    dst[pos+32u] = a[i];
  }
}

@compute @workgroup_size(64)
fn matvec_batch(@builtin(global_invocation_id) id: vec3<u32>) {
  let row = id.x >> 8u;
  let slot = id.x & 224u;
  let k = id.x & 31u;
  let gap = gaps[id.y];
  var acc = vec3<u32>(0u);
  for (var r = 0u; r < 256u; r++) {
    if (r >= gap.x && r < gap.y) { continue; }
    let left = row*65536u + r*256u + slot;
    let right = id.y*131072u + r*512u + slot*2u + 32u + k;
    for (var j = 0u; j < 32u; j++) {
      acc = accumulate(acc, mul62(aux[left+j], src[right-j]));
    }
  }
  dst[id.y*1792u + id.x] = finish(acc);
}

// Repack child roots into the next layer with exactly eight balanced
// digits each. Skip the six blinding rings between data blocks.
@compute @workgroup_size(64)
fn pack_roots(@builtin(global_invocation_id) id: vec3<u32>) {
  let word = i32(src[id.x]);
  var x = word - select(0, i32(P_LS), word > i32(P_LS >> 1u));
  let digit = id.x * ${SPLIFF_PB_DIGITS}u;
  let pos = (digit / ${DATA*N}u)*${BLOCK*N}u + digit % ${DATA*N}u;
  for (var j = 0u; j < 8u; j++) {
    let d = ((x + 7) % 15 + 15) % 15 - 7;
    dst[pos+j] = bitcast<u32>(d);
    x = (x-d)/15;
  }
}

// Column groups are consecutive arrays of M words. Only the publicly
// scheduled weights are uploaded, including every reserved covenant slot.
@compute @workgroup_size(64)
fn fold_rows(@builtin(global_invocation_id) id: vec3<u32>) {
  var sums: array<i32, ${TAU}>;
  let scheduled = arrayLength(&aux) / ${TAU}u;
  for (var col = 0u; col < scheduled; col++) {
    let bits = src[(col >> 5u) * ${M}u + id.x];
    let mask = -i32((bits >> (col & 31u)) & 1u);
    for (var j = 0u; j < ${TAU}u; j++) {
      sums[j] += bitcast<i32>(aux[col * ${TAU}u + j]) & mask;
    }
  }
  for (var j = 0u; j < ${TAU}u; j++) {
    dst[id.x * ${TAU}u + j] = bitcast<u32>(sums[j]);
  }
}

var<workgroup> coeffs: array<vec2<u32>, 512>;
var<workgroup> secret: array<vec2<u32>, 256>;
var<workgroup> bits: array<u32, 256>;

@compute @workgroup_size(256)
fn stealth_batch(@builtin(workgroup_id) group: vec3<u32>, @builtin(local_invocation_index) k: u32) {
  let base = group.x * 772u;
  let u = vec2<u32>(src[base+k], src[base+256u+k]);
  coeffs[k] = vec2<u32>(mod_pls_sub(0u,u.x), mod_pls_sub(0u,u.y));
  coeffs[k+256u] = u;
  secret[k] = vec2<u32>(residue(aux[k]), residue(aux[k+256u]));
  workgroupBarrier();
  var acc = vec3<u32>(0u);
  for (var j = 0u; j < 256u; j++) {
    let v = coeffs[256u+k-j];
    let s = secret[j];
    acc = accumulate(acc, mul62(s.x, v.x));
    acc = accumulate(acc, mul62(s.y, v.y));
  }
  let x = mod_pls_sub(src[base+512u+k], finish(acc));
  let edge = P_LS >> 2u;
  bits[k] = select(0u, 1u, x > edge && x < P_LS-edge);
  workgroupBarrier();
  if (k < 8u) {
    var word = 0u;
    for (var i = 0u; i < 32u; i++) { word |= bits[32u*k+i] << i; }
    dst[8u*group.x+k] = word;
  }
}

@compute @workgroup_size(64)
fn epoch_inner(@builtin(global_invocation_id) id: vec3<u32>) {
  if (id.x >= arrayLength(&dst)) { return; }
  var acc = vec3<u32>(0u);
  for (var j = 0u; j < 256u; j++) {
    acc = accumulate(acc, mul62(residue(src[id.x*256u+j]), residue(aux[j])));
  }
  dst[id.x] = finish(acc);
}

// Exercise the same instructions independently of the transform.
@compute @workgroup_size(1)
fn arithmetic_check(@builtin(global_invocation_id) id: vec3<u32>) {
  let i = 3u * id.x;
  let p = mul62(src[i], src[i+1u]);
  var acc = vec3<u32>(0u);
  for (var j = 0u; j < src[i+2u]; j++) { acc = accumulate(acc,p); }
  dst[5u*id.x] = p.x;
  dst[5u*id.x+1u] = p.y;
  dst[5u*id.x+2u] = reduce62(p.x, p.y);
  dst[5u*id.x+3u] = finish(acc);
  dst[5u*id.x+4u] = reduce62(src[i], src[i+1u]);
}
`;

let startup,engine,problem='';
const submissions={blocks:0,fold:0,scan:0,epoch:0,arithmetic:0};
const changes=new EventTarget();
export function webGpuStatus() {
  return {active:!!engine,problem,submissions:{...submissions}};
}
export function onWebGpuChange(fn) {
  changes.addEventListener('change',fn);
  return ()=>changes.removeEventListener('change',fn);
}
function disable(error) {
  const previous=engine;
  engine=null;
  problem=error?.message || 'WebGPU unavailable';
  previous?.device.destroy();
  changes.dispatchEvent(new Event('change'));
}

function storage(device,words,initial) {
  const usage=GPUBufferUsage.STORAGE | GPUBufferUsage.COPY_SRC;
  const buffer=device.createBuffer({size:words*4,usage,mappedAtCreation:!!initial});
  if (initial) {
    const view=new Uint8Array(buffer.getMappedRange());
    view.set(new Uint8Array(initial.buffer,initial.byteOffset,initial.byteLength));
    buffer.unmap();
  }
  return buffer;
}

async function initialize() {
  const gpu=globalThis.navigator?.gpu;
  if (!gpu) return;
  check(P===2147483249 && N===256 && BLOCK===256 && DATA===250 && R===1792 &&
    SPLIFF_SLOT_DEG===32 && SPLIFF_RADIX===15 && SPLIFF_PB_DIGITS===8 &&
    new Uint8Array(Uint32Array.of(1).buffer)[0]===1,'Unsupported compute parameters');
  const adapter=await gpu.requestAdapter();
  if (!adapter) return;
  const device=await adapter.requestDevice();
  try {
    const module=device.createShaderModule({label:'SPLF and private sync',code:computeWGSL});
    if (module.getCompilationInfo) {
      const {messages}=await module.getCompilationInfo();
      const errors=messages.filter(m=>m.type==='error');
      check(!errors.length,errors.map(m=>m.lineNum+' '+m.message).join('\n'));
    }
    const names=['transform_batch','matvec_batch','pack_roots','fold_rows','stealth_batch','epoch_inner','arithmetic_check'];
    const pipelines={};
    await Promise.all(names.map(async entryPoint=>{
      pipelines[entryPoint]=await device.createComputePipelineAsync({
        label:entryPoint,layout:'auto',compute:{module,entryPoint}});
    }));
    const key=blockKeyCopy(),tables=forwardTables();
    check(key.length===R*BLOCK && tables.length===24);
    engine={device,pipelines,key:storage(device,key.length,key),tables:storage(device,tables.length,tables)};
    device.lost.then(info=>{
      if (engine?.device===device) disable(new Error(info.message || 'WebGPU device lost'));
    });
    changes.dispatchEvent(new Event('change'));
  } catch (e) {
    device.destroy();
    throw e;
  }
}

export async function initWebGpu() {
  startup??=initialize().catch(disable);
  await startup;
  return !!engine;
}

// Scopes cover synchronous recording only. Pop before yielding so concurrent
// requests cannot capture each other's errors. Read back just the final result.
async function submit(kind,record) {
  await initWebGpu();
  if (!engine) return null;
  const state=engine,{device,pipelines}=state,temporary=[];
  function allocate(data) {
    const buffer=typeof data==='number'?storage(device,data):storage(device,data.length,data);
    temporary.push(buffer);
    return buffer;
  }
  try {
    const scopes=['internal','out-of-memory','validation'];
    for (const scope of scopes) device.pushErrorScope(scope);
    let staging,errors;
    try {
      const encoder=device.createCommandEncoder();
      function dispatch(name,x,y,src,aux,dst,gaps) {
        const pipeline=pipelines[name];
        const entries=[];
        for (const [binding,buffer] of [src,aux,dst,gaps].entries())
          if (buffer) entries.push({binding,resource:{buffer}});
        const group=device.createBindGroup({layout:pipeline.getBindGroupLayout(0),entries});
        const pass=encoder.beginComputePass();
        pass.setPipeline(pipeline);
        pass.setBindGroup(0,group);
        pass.dispatchWorkgroups(x,y);
        pass.end();
      }
      const result=record(allocate,dispatch,state);
      staging=device.createBuffer({size:result.size,usage:GPUBufferUsage.MAP_READ | GPUBufferUsage.COPY_DST});
      temporary.push(staging);
      encoder.copyBufferToBuffer(result,0,staging,0,result.size);
      device.queue.submit([encoder.finish()]);
    } finally {
      errors=Promise.all(scopes.map(()=>device.popErrorScope()));
    }
    const [issues]=await Promise.all([errors,staging.mapAsync(GPUMapMode.READ)]);
    const error=issues.find(Boolean);
    if (error) throw error;
    if (engine!==state) return null;
    const words=new Int32Array(staging.getMappedRange()).slice();
    staging.unmap();
    submissions[kind]++;
    return words;
  } catch (e) {
    if (state===engine) disable(e);
    return null;
  } finally {
    for (const buffer of temporary) buffer.destroy();
  }
}

// A layer holds independent blocks. A parent layer starts with room for
// all child digits, followed by any extra data (the final mask bank).
const width=BLOCK*N,capacity=DATA*N;
function layerInputs(blocks,childCount) {
  check(Array.isArray(blocks) && blocks.length>=1 && blocks.length<=66,'Invalid block count');
  const data=new Int32Array(blocks.length*width),gaps=new Uint32Array(blocks.length*2);
  for (let i=0;i<blocks.length;i++) {
    const job=blocks[i];
    const block=job.data===undefined ? prepareBlock(job.values,job.seed) : job;
    const {data:words,beginRing,endRing}=block;
    check(words instanceof Int32Array && words.length===width &&
      Number.isInteger(beginRing) && Number.isInteger(endRing) &&
      beginRing>=0 && beginRing<=endRing && endRing<=DATA,'Invalid block or padding interval');
    data.set(words,i*width);
    gaps.set([beginRing,endRing],2*i);
  }
  check(childCount*R*SPLIFF_PB_DIGITS<=blocks.length*capacity,'Missing parent block');
  return {data,gaps,count:blocks.length};
}
function cpuLayers(layers) {
  const key=blockKeyCopy();
  let roots=[];
  for (const {data,gaps,count} of layers) {
    let pos=0;
    for (const root of roots) for (const word of root) {
      data.set(digits(word),Math.floor(pos/capacity)*width+pos%capacity);
      pos+=SPLIFF_PB_DIGITS;
    }
    roots=Array.from({length:count},(_,i)=>commitDigits(key,data.subarray(i*width,(i+1)*width),
      gaps[2*i]*N,gaps[2*i+1]*N));
  }
  return roots;
}
export async function gpuBlockCommitBatch(blocks,parents=[]) {
  const groups=[blocks,...parents];
  const layers=groups.map((jobs,i)=>layerInputs(jobs,i?groups[i-1].length:0));
  try {
    const output=await submit('blocks',(alloc,dispatch,{key,tables})=>{
      let roots;
      for (const {data,gaps,count} of layers) {
        const input=alloc(data),skip=alloc(gaps),expanded=alloc(2*data.length);
        if (roots) dispatch('pack_roots',roots.size/4/64,1,roots,null,input);
        roots=alloc(count*R);
        dispatch('transform_batch',BLOCK*32/64,count,input,tables,expanded,skip);
        dispatch('matvec_batch',R/64,count,expanded,key,roots,skip);
      }
      return roots;
    });
    if (!output) return cpuLayers(layers);
    return Array.from({length:output.length/R},(_,i)=>output.slice(i*R,(i+1)*R));
  } finally {
    for (const {data} of layers) data.fill(0);
  }
}

export async function gpuFold(words,alpha,scheduled) {
  check(Number.isInteger(scheduled) && scheduled>=0 && scheduled<=K &&
    words.length===(K>>>5) && words.every(x=>x instanceof Uint32Array && x.length===M) &&
    alpha instanceof Int8Array && alpha.length===K*TAU && alpha.every(x=>Math.abs(x)<=SPLIFF_ALPHA_MAX));
  if (scheduled && await initWebGpu()) {
    const rows=new Uint32Array(words.length*M);
    words.forEach((group,i)=>rows.set(group,i*M));
    const weights=Int32Array.from(alpha.subarray(0,scheduled*TAU));
    try {
      const output=await submit('fold',(alloc,dispatch)=>{
        const dst=alloc(M*TAU);
        dispatch('fold_rows',M/64,1,alloc(rows),alloc(weights),dst);
        return dst;
      });
      if (output) return Int16Array.from(output);
    } finally {rows.fill(0);}
  }
  return fold(words,alpha,scheduled);
}

export async function gpuArithmeticCheck(triples) {
  check(triples instanceof Uint32Array && triples.length>0 && triples.length%3===0 &&
    triples.every((x,i)=>x<=(i%3===2?8192:0x7fffffff)),'Invalid arithmetic vector');
  return submit('arithmetic',(alloc,dispatch)=>{
    const n=triples.length/3,out=alloc(n*5);
    dispatch('arithmetic_check',n,1,alloc(triples),null,out);
    return out;
  });
}

function fieldWords(words,length) {
  check((words instanceof Int32Array || words instanceof Uint32Array) && words.length===length,
    'Invalid coefficient array');
  for (const x of words) check(x>-P && x<P,'Invalid coefficient');
}

// The GPU recovers only message bits. Unmasking uses the same local
// SHA-256 as single-note decoding. A candidate is never a delivery verdict.
export async function gpuScanStealthBatch(viewingSecretVec,ciphertextsBatch) {
  const pair=viewingSecretVec instanceof Uint8Array ? stealthSecret(viewingSecretVec) : viewingSecretVec;
  check(pair.length===2,'Expected two secret polynomials');
  for (const polynomial of pair) fieldWords(polynomial,N);
  const count=ciphertextsBatch.length;
  check(Array.isArray(ciphertextsBatch) && count<=16384,'Invalid announcement count');
  if (!count) return [];
  if (await initWebGpu()) {
    const secret=new Int32Array(2*N),packed=new Uint32Array(count*772);
    const bytes=new Uint8Array(packed.buffer);
    for (let i=0;i<count;i++) {
      const cipher=ciphertextsBatch[i];
      check(cipher instanceof Uint8Array && cipher.length===3088,'Invalid ciphertext');
      bytes.set(cipher,i*3088);
      for (let j=0;j<768;j++) check(packed[772*i+j]<P,'Noncanonical ring word');
    }
    secret.set(pair[0]);secret.set(pair[1],N);
    try {
      const output=await submit('scan',(alloc,dispatch)=>{
        const result=alloc(count*8);
        dispatch('stealth_batch',count,1,alloc(packed),alloc(secret),result);
        return result;
      });
      if (output) {
        const messages=new Uint8Array(output.buffer);
        const candidates=Array.from({length:count},(_,i)=>stealthCandidate(
          bytes.subarray(i*3088,(i+1)*3088),messages.slice(i*32,(i+1)*32)));
        messages.fill(0);
        return candidates;
      }
    } finally {
      secret.fill(0);
    }
  }
  return cpuScanStealthBatch(pair,ciphertextsBatch);
}

// Row-major 256-coefficient dot products. Signed weights encode the
// negacyclic rotation on the client side of the response.
export async function gpuEpochPirInnerProducts(rows,vector) {
  fieldWords(vector,N);
  if (Array.isArray(rows)) {
    const packed=new Int32Array(rows.length*N);
    rows.forEach((row,i)=>{fieldWords(row,N);packed.set(row,i*N);});
    rows=packed;
  }
  const count=rows.length/N;
  check(Number.isInteger(count) && count>=1 && count<=16384,'Invalid row count');
  fieldWords(rows,count*N);
  const output=await submit('epoch',(alloc,dispatch)=>{
    const result=alloc(count);
    dispatch('epoch_inner',Math.ceil(count/64),1,alloc(rows),alloc(vector),result);
    return result;
  });
  if (output) return output;
  const answer=new Int32Array(count);
  for (let j=0;j<count;j++) {
    let x=0;
    for (let i=0;i<N;i++) {
      const a=rows[j*N+i],b=vector[i];
      x=add(x,mul(a+((a>>31)&P),b+((b>>31)&P)));
    }
    answer[j]=x;
  }
  return answer;
}

export async function gpuEpochPirReply(rows,query) {
  return packPirReply(await gpuEpochPirInnerProducts(rows,query));
}

export async function gpuEpochPirQuery(epoch,index,root=epoch.root,edit=false) {
  return epoch.retrieveAsync(index,root,edit);
}
