// SPDX-License-Identifier: AGPL-3.0-only
import {modulus,binary} from './turbo-module.js';
import {un64} from '../src/bytes.js';
import {P_LS,SPLIFF_K,SPLIFF_Z_MAX,SPLIFF_RING_DEG,SPLIFF_SLOT_DEG} from '../src/constants.js';

// One private memory per worker. Engines without SIMD use the JS paths.
// Calls are synchronous and return copies, never views of scratch memory.
let kernel;
try {
  if (modulus===P_LS && SPLIFF_K%32===0 && SPLIFF_K<=128 && SPLIFF_Z_MAX<=25312 && SPLIFF_RING_DEG===256 && SPLIFF_SLOT_DEG===32 &&
      new Uint8Array(new Uint32Array([1]).buffer)[0]===1)
    kernel=new WebAssembly.Instance(new WebAssembly.Module(un64(binary))).exports;
} catch { /* SIMD or dynamic Wasm disabled */ }
export const turboEnabled=!!kernel;
export function scratch(size,run) {
  const {memory,__heap_base}=kernel;
  const base=__heap_base.value,end=base+size;
  if (end>memory.buffer.byteLength) memory.grow(Math.ceil((end-memory.buffer.byteLength)/65536));
  const bytes=new Uint8Array(memory.buffer);
  let at=base;
  function put(xs) {
    const start=at;
    at+=xs.byteLength;
    if (at>end) throw Error('Kernel buffer too small');
    bytes.set(new Uint8Array(xs.buffer,xs.byteOffset,xs.byteLength),start);
    return start;
  }
  try {return run(kernel,put,bytes,base);}
  finally {bytes.fill(0,base,end);}
}
