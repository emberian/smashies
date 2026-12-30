// SPDX-License-Identifier: AGPL-3.0-only
// Run from ios/ after regenerating web constants. Only public parameters and
// public test inputs are bundled. The app has no JS or CLI dependency.
import {sha} from '../../web/src/bytes.js';
import {marketRoute,packetPlan,settlement} from '../../web/src/solana-tx.js';
import {decodeWitness} from '../../web/src/spliff-wire.js';
import * as C from '../../web/src/constants.js';
import {deflateRawSync} from 'node:zlib';
import {readFileSync,writeFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {execFileSync} from 'node:child_process';

const dir='Sources/SmashiesMetal/Resources/';
const smsh=Buffer.from(C.SMSH_BASE64,'base64');
const ports=Buffer.from(new Uint16Array([...C.PORT_DIGEST,...C.PORT_PRODUCT,...C.PORT_SELECTED,...C.PORT_SUMS]).buffer);
const cuts=C.CDT128.filter(x=>x<2n**128n).map(x=>{
  const bytes=Buffer.alloc(16);
  bytes.writeBigUInt64LE(BigInt.asUintN(64,x));
  bytes.writeBigUInt64LE(x>>64n,8);
  return bytes;
});
const params=Buffer.concat([smsh,ports,...cuts]);
console.log(params.length,createHash('sha256').update(params).digest('hex'));
writeFileSync(dir+'program.deflate',deflateRawSync(params));
writeFileSync(dir+'limit.bin',Buffer.concat([C.TEST_STATEMENT,C.TEST_WITNESS].map(x=>Buffer.from(x,'base64'))));
const path='.build/fixtures/transfer';
if (!process.argv.includes('--reuse')) execFileSync('../lean/.lake/build/bin/smashies-cli',['fixture-spliff',path,'transfer']);
writeFileSync(dir+'transfer.bin',Buffer.concat(['statement','witness'].map(k=>readFileSync(path+'/'+k+'.bin'))));

if (process.argv.includes('--tests')) {
  const vectors = [];
  for (const name of ['limit','deposit','transfer','withdraw','create','oco0','oco1','dca','cancel','cross','cross1',
    'amm','mint','redeem','perp-lp','perp-redeem','perp-open-long','perp-open-short','perp-open-hedged',
    'perp-heartbeat','perp-close','perp-expire','prop-mint','prop-fill','prop-redeem',
    'external','create-delegated','cancel-delegated']) {
    const folder = name === 'limit' ? '.build/vectors' : '.build/fixtures/'+name;
    if (!process.argv.includes('--reuse') && name !== 'transfer')
      execFileSync('../lean/.lake/build/bin/smashies-cli',['fixture-spliff',folder,name]);
    const read = k => readFileSync(folder+'/'+k+'.bin');
    const statement = read('statement'), witness = read('witness'), proof = read('proof');
    const keys = ['program','payer','vault','scratch','receipt','vk','smsh','nf0','nf1','wallet','reserve',
      'mint','authority','token','order','feed','venue','newState','payer2','receipt2','scratch2','nf20',
      'nf21','order2','lot','lease','beneficiary','sellReserve','buyReserve','sellDestination','buyInventory','ticket'];
    const route = Object.fromEntries(keys.map((key,i)=>[key,new Uint8Array(32).fill(i+1)]));
    route.blockhash = new Uint8Array(32).fill(60);
    route.scratchLamports = (BigInt(C.SCRATCH_LEN)+128n)*6960n;
    const w=decodeWitness(new Uint8Array(witness));
    if (statement[5] >= 11) Object.assign(route,marketRoute(statement,w.context));
    if (name==='external' || name.endsWith('-delegated')) {
      route.program=w.pool.slice(0,32);
      route.vault=w.pool.slice(32);
      route.order=w.context.slice(0,32);
      route.orderContext=w.context;
      route.capability=sha(sha(w.pool),[18]);
      route.lotSalt=w.right.note.salt;
      route.routerData=Uint8Array.of(1);
    }
    const exitDigests=name==='prop-redeem' ? ['request','force'].map(exit=>
      createHash('sha256').update(settlement(statement,{...route,exit,age:1})).digest('hex')) : undefined;
    const packets = Object.values(packetPlan(statement,proof,route)).flat();
    const planDigest = createHash('sha256').update(Buffer.concat(packets)).digest('hex');
    vectors.push({name,planDigest,exitDigests,statement:statement.toString('base64'),witness:witness.toString('base64'),
      digest:createHash('sha256').update(proof).digest('hex')});
    if (name === 'limit') writeFileSync('Tests/SmashiesTests/Vectors/limit.proof',proof);
  }
  writeFileSync('Tests/SmashiesTests/Vectors/fixtures.json',JSON.stringify(vectors,null,2)+'\n');
}
