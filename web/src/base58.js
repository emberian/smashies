// SPDX-License-Identifier: AGPL-3.0-only
import {check,le} from './bytes.js';

const alphabet='123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz';
export function base58(bytes) {
  let n=0n,out='';
  for (const x of bytes) n=n*256n+BigInt(x);
  for (;n;n/=58n) out=alphabet[Number(n%58n)]+out;
  for (const x of bytes) {if (x) break; out='1'+out;}
  return out;
}
export function decode58(address,width) {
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
