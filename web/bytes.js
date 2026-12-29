// SPDX-License-Identifier: AGPL-3.0-only
export const utf8 = s => new TextEncoder().encode(s);
export const hex = a => Array.from(a, b => b.toString(16).padStart(2, '0')).join('');
export function check(ok, message = 'Invalid proof') {
  if (!ok) throw new Error(message);
}
export function unhex(s, bytes = 32) {
  check(typeof s === 'string' && s.length === bytes*2 && /^[0-9a-f]+$/.test(s), 'Invalid hex data');
  const out = new Uint8Array(bytes);
  for (let i=0;i<bytes;i++) out[i] = parseInt(s.slice(2*i,2*i+2),16);
  return out;
}
export function concat(...parts) {
  const out = new Uint8Array(parts.reduce((n, v) => n + v.length, 0));
  let pos = 0;
  for (const part of parts) { out.set(part, pos); pos += part.length; }
  return out;
}
export function le(n, bytes = 4) {
  check(typeof n !== "number" || Number.isSafeInteger(n), "Unsafe integer");
  const a = new Uint8Array(bytes);
  let x = BigInt(n);
  check(x >= 0n && x < (1n << BigInt(bytes * 8)), 'Integer out of range');
  for (let i = 0; i < bytes; i++, x >>= 8n) a[i] = Number(x & 255n);
  return a;
}
export function random(n) {
  const out=new Uint8Array(n);
  for (let i=0;i<n;i+=65536) crypto.getRandomValues(out.subarray(i,i+65536));
  return out;
}
export const hash = async (...parts) => new Uint8Array(await crypto.subtle.digest('SHA-256', concat(...parts)));
export const b64 = a => btoa(Array.from(a, b => String.fromCharCode(b)).join(''));
export const un64 = s => Uint8Array.from(atob(s), c => c.charCodeAt(0));

// FIPS 180-4 SHA-256 for Merkle nodes and worker transcripts. A synchronous
// compression loop avoids thousands of separate browser/crypto IPC round trips.
export const roundK = Uint32Array.of(
  0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
  0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
  0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
  0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
  0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
  0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
  0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
  0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2);
export const initial = Uint32Array.of(0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19);
const rot = (x,n) => (x >>> n) | (x << (32-n));
const w = new Uint32Array(64), state = new Uint32Array(8);
const scratch = new Uint8Array(512), scratchView = new DataView(scratch.buffer);
export function shortHash(input, out=new Uint8Array(32), offset=0, onBlock) {
  check(input.length < 0x20000000);
  const bytes = (input.length + 72) & ~63;
  const block = bytes <= scratch.length ? scratch : new Uint8Array(bytes);
  const view = block === scratch ? scratchView : new DataView(block.buffer);
  block.set(input);
  block.fill(0, input.length, bytes);
  block[input.length] = 128;
  view.setUint32(bytes - 4, input.length * 8);
  state.set(initial);
  for (let off = 0; off < bytes; off += 64) {
    if (onBlock) onBlock(state,view,off);
    for (let i = 0; i < 16; i++) w[i] = view.getUint32(off + i * 4);
    for (let i = 16; i < 64; i++) {
      const a = w[i-15], b = w[i-2];
      w[i] = w[i-16] + (rot(a,7)^rot(a,18)^(a>>>3)) + w[i-7] + (rot(b,17)^rot(b,19)^(b>>>10));
    }
    let a=state[0], b=state[1], c=state[2], d=state[3], e=state[4], f=state[5], g=state[6], h=state[7];
    for (let i = 0; i < 64; i++) {
      const t = h + (rot(e,6)^rot(e,11)^rot(e,25)) + ((e&f)^(~e&g)) + roundK[i] + w[i];
      const v = (rot(a,2)^rot(a,13)^rot(a,22)) + ((a&b)^(a&c)^(b&c));
      h=g; g=f; f=e; e=(d+t)|0; d=c; c=b; b=a; a=(t+v)|0;
    }
    state[0]+=a; state[1]+=b; state[2]+=c; state[3]+=d;
    state[4]+=e; state[5]+=f; state[6]+=g; state[7]+=h;
  }
  for (let i = 0; i < 8; i++) view.setUint32(i*4,state[i]);
  out.set(scratch===block ? digest : block.subarray(0,32),offset);
  return out;
}
const digest=scratch.subarray(0,32);
export const sha=(...parts)=>shortHash(concat(...parts));
