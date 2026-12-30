// SPDX-License-Identifier: AGPL-3.0-only
// Standalone smoke test for engines without WebAssembly SIMD.
import assert from 'node:assert/strict';
import {TEST_STATEMENT,TEST_WITNESS,TEST_SEED} from '../src/constants.js';
import {un64,sha,hex} from '../src/bytes.js';

globalThis.WebAssembly=undefined;
const {proveSpliff,verifySpliff}=await import('../src/smashies-prover.js');
const {turboEnabled}=await import('../wasm/turbo.js');
assert(!turboEnabled);
const [s,w,k]=[TEST_STATEMENT,TEST_WITNESS,TEST_SEED].map(x=>un64(x));
const proof=proveSpliff(s,w,k);
assert.equal(proof.length,40520);
assert.equal(hex(sha(proof)),'32ea7081a978e3e5765c19503ba46913c48cc1c35ffb7452a54d95c0dbc10246');
assert(verifySpliff(s,proof));
console.log('JS fallback verified',proof.length,hex(sha(proof)));
