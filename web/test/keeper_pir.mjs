// SPDX-License-Identifier: AGPL-3.0-only
// Run from the keeper integration test against a real loopback listener.
import assert from 'node:assert/strict';
import {readFileSync,writeFileSync} from 'node:fs';
import {join} from 'node:path';
import {base58} from '../src/base58.js';
import * as C from '../src/constants.js';
import {sha,b64,utf8} from '../src/bytes.js';
import {networkEpoch,pirServer} from '../src/private-sync.js';
const [dir,keeper]=process.argv.slice(2),file=name=>join(dir,name);
const root=readFileSync(file('anchor')),server=pirServer(readFileSync(file('records')),root);
const program=base58(sha([91])),vault=base58(sha([92])),rpc='https://rpc.invalid/';
const data=new Uint8Array(C.V_HISTORY+32*C.SPLIFF_ROOT_HISTORY);
data.set(utf8('SPLFVLT1'));data.set(root,C.V_OFF_MERKLE_ROOT);data.set(root,C.V_HISTORY+96);
const live=fetch;
let setups=0,queries=0,pins=0;
globalThis.fetch=async(url,init)=>{
  if (String(url)===rpc) {
    pins++;
    const body=JSON.parse(init.body);
    assert.deepEqual(body.params,[vault,{commitment:'finalized',encoding:'base64'}]);
    assert.equal(body.method,'getAccountInfo');
    return Response.json({jsonrpc:'2.0',id:1,result:{value:{owner:program,executable:false,data:[b64(data),'base64']}}});
  }
  const res=await live(url,init),raw=new Uint8Array(await res.clone().arrayBuffer());
  assert.equal(res.status,200);
  if (url.endsWith('/epoch')) {
    setups++;
    assert.equal(raw.length,254161);
    assert.deepEqual(raw.subarray(81),server.hint());
  } else {
    queries++;
    if (init.body.length===1041) {
      assert.deepEqual(raw,server.respond(init.body));
      writeFileSync(file('request'),init.body);
      writeFileSync(file('reply'),raw);
    } else assert.equal(init.body.length,262193);
  }
  return res;
};
const cfg={program,vault,rpc,keeper,epoch:0},retrieve=networkEpoch(cfg);
for (const index of [0,173,255]) {
  const result=await retrieve(index);
  assert.equal(result.bytes,1965);
  assert.deepEqual(result.leaf,sha([index]));
}
await assert.rejects(retrieve(173,true),/Local abort/);
assert.deepEqual([setups,queries,pins],[1,4,4]);
const packed=await networkEpoch({...cfg,stateless:true})(173);
assert.equal(packed.bytes,4229);
assert.deepEqual(packed.leaf,sha([173]));
data[C.V_HISTORY+96]^=1;
await assert.rejects(retrieve(173),/history/);
assert.deepEqual([setups,queries,pins],[1,5,6]);
