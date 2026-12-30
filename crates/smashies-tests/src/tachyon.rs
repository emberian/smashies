// SPDX-License-Identifier: AGPL-3.0-only
use super::*;
use smashies_keeper::settlement::{init_shard, roll_shard, shard_address, wrap, Shard};

#[test]
fn tachyon_spend_and_rollover() {
    let mut h = Harness::with_store(false, true);
    h.artifacts(false);
    let mut shards = BTreeMap::new();
    for action in [1, 2] {
        let p = h.prove(Request {
            action,
            kind: if action == 2 { 31 } else { 0 },
            before: if action == 2 { 100 } else { 0 },
            sold: if action == 1 { 100 } else { 0 },
            context: if action == 1 {
                h.p().to_bytes().to_vec()
            } else {
                vec![]
            },
            ..Default::default()
        });
        h.verify(&p, None);
        let inner = Instruction {
            program_id: h.program,
            accounts: h.accounts(&p),
            data: vec![IX_SETTLE_BASE as u8 + action as u8],
        };
        h.reject(inner.accounts.clone(), inner.data.clone(), &[], 108);
        let mut burns = vec![];
        let mut funded = BTreeMap::new();
        for off in [S_NF0, S_NF1] {
            let nf: [u8; 32] = p.statement[off..off + 32].try_into().unwrap();
            let shard = nf[0];
            let key = shard_address(h.program, h.v(), shard);
            let state = shards.entry(shard).or_insert_with(|| {
                let init = init_shard(h.program, h.p(), h.v(), shard, 4).unwrap();
                h.ok(init.accounts, init.data, &[]);
                let empty = Shard::new(shard, 4).unwrap();
                empty.verify(h.v(), &h.data(key)).unwrap();
                empty
            });
            funded.insert(key, h.bank.get_balance(&key).unwrap());
            let (new, proof) = state.propose(nf).unwrap();
            *state = new;
            burns.push((nf, proof));
        }
        let ix = wrap(inner, &burns).unwrap();
        let mut bad = ix.data.clone();
        bad[4] ^= 1;
        h.reject(ix.accounts.clone(), bad, &[], 108);
        if action == 2 {
            assert_eq!(funded.len(), 1);
            let mut corrupt = ix.data.clone();
            *corrupt.last_mut().unwrap() ^= 1;
            h.reject(ix.accounts.clone(), corrupt, &[], 108);
        }
        let funds = [h.p(), h.page(h.p(), 3), h.receipt(h.p())]
            .map(|k| h.bank.get_balance(&k).unwrap())
            .iter()
            .sum::<u64>();
        let m = h.ok(ix.accounts.clone(), ix.data.clone(), &[]);
        assert_eq!(h.bank.get_balance(&h.p()).unwrap() + m.fee, funds);
        for (key, amount) in funded {
            assert_eq!(h.bank.get_balance(&key), Some(amount));
        }
        for (nf, _) in &burns {
            let key = shard_address(h.program, h.v(), nf[0]);
            shards[&nf[0]].verify(h.v(), &h.data(key)).unwrap();
        }
        for off in [S_NF0, S_NF1] {
            assert!(h.bank.get_account(&h.spent(&p, off)).is_none());
        }
        for off in [S_CM0, S_CM1] {
            h.leaves
                .push(p.statement[off..off + 32].try_into().unwrap());
        }
        h.check_root();
        if action == 2 {
            h.verify(&p, None);
            // Verification allocates fresh scratch and a new receipt. Exercise
            // the same burn against that receipt after the first was closed.
            let ix = wrap(
                Instruction {
                    program_id: h.program,
                    accounts: h.accounts(&p),
                    data: vec![IX_SETTLE_BASE as u8 + action as u8],
                },
                &burns,
            )
            .unwrap();
            h.reject(ix.accounts.clone(), ix.data.clone(), &[], 108);
            let shard = burns[0].0[0];
            let roll = roll_shard(h.program, h.p(), h.v(), shard);
            let key = roll.accounts[2].pubkey;
            let mut state = shards[&shard].clone();
            for _ in 0..2 {
                h.ok(roll.accounts.clone(), roll.data.clone(), &[]);
                state = state.rollover().unwrap();
                state.verify(h.v(), &h.data(key)).unwrap();
                assert!(state.propose(burns[0].0).is_err());
                // Supply a valid empty active opening. Only history can reject it.
                let mut replay = ix.data.clone();
                let (_, fresh) = Shard::new(shard, 4).unwrap().propose(burns[0].0).unwrap();
                replay.splice(4..4 + burns[0].1.len(), fresh);
                h.reject(ix.accounts.clone(), replay, &[], 108);
            }
            h.abort_verified();
        }
    }
}
