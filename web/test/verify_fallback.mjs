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
assert.equal(proof.length,32928);
assert.equal(hex(sha(proof)),'f00843df54eb99820cef5274dfa8f25ddf9dab625e88a1baa8ab582dd3d89f07');
assert(verifySpliff(s,proof));
console.log('JS fallback verified',proof.length,hex(sha(proof)));
