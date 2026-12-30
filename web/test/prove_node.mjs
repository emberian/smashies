// SPDX-License-Identifier: AGPL-3.0-only
// Optional LiteSVM harness adapter. Uses the same public entry points as
// the worker, with fresh randomness and no output beyond the proof.
import {readFile,writeFile} from 'node:fs/promises';
import {proveSpliff,verifySpliff} from '../src/smashies-prover.js';
import {check} from '../src/bytes.js';
const [input,publicFile,output]=process.argv.slice(2);
check(process.argv.length===5,'Expected witness, statement and output paths');
const [witness,statement]=await Promise.all([readFile(input),readFile(publicFile)]);
const proof=proveSpliff(statement,witness);
check(verifySpliff(statement,proof),'Self-verification failed');
await writeFile(output,proof,{mode:0o600,flag:'wx'});
