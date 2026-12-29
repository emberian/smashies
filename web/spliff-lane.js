// SPDX-License-Identifier: AGPL-3.0-only
import {runJob} from './smashies-prover.js';

self.onmessage=({data:{id,job}})=>{
  try {
    const value=runJob(job);
    const transfer=value.j?[value.j.buffer,value.y.buffer]:value.buffer?[value.buffer]:[];
    self.postMessage({id,value},transfer);
  } catch (e) {
    self.postMessage({id,error:e.message});
  }
};
