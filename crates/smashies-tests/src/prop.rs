// SPDX-License-Identifier: AGPL-3.0-only
use super::*;

const PROP: u64 = ACT_PROP_AMM as u64;

fn check_cone_cli(h: &Harness, bytes: &[u8], bad: &[u8], hash: &[u8; 32]) {
    let path = workspace()
        .join("target")
        .join(format!("matcher-{}.smsh", h.v()));
    let verify = |data: &[u8]| {
        fs::write(&path, data).unwrap();
        run_lean(|| {
            command("smashies-cli")
                .arg("verify-smsh")
                .arg(&path)
                .output()
        })
    };
    let out = verify(bytes);
    let digest: String = hash.iter().map(|x| format!("{x:02x}")).collect();
    assert!(out.status.success() && String::from_utf8(out.stdout).unwrap().contains(&digest));
    assert!(!verify(bad).status.success());
    fs::remove_file(path).unwrap();
}

// Spell out the first identity. Every later row moves by three bytes,
// while the affine map and its reference adjoint are unchanged.
fn register_cone(h: &mut Harness) -> (Address, [u8; 32]) {
    let pinned = h.data(h.page(h.p(), 2));
    let mut bytes = pinned[SCRATCH_HEADER_LEN..].to_vec();
    let first = u32::from_le_bytes(bytes[8..12].try_into().unwrap()) as usize;
    assert_eq!(bytes[first], 0);
    for offset in bytes[12..first].chunks_exact_mut(4) {
        let value = u32::from_le_bytes(offset.try_into().unwrap()) + 3;
        offset.copy_from_slice(&value.to_le_bytes());
    }
    bytes.splice(first..first + 1, [1, 0, 0, 1]);
    let hash: [u8; 32] = Sha256::digest(&bytes).into();
    assert_ne!(hash, pinned[PAGE_HASH..PAGE_HASH + 32]);
    let mut bad = bytes.clone();
    bad[12] ^= 1;
    check_cone_cli(h, &bytes, &bad, &hash);
    let writer = Keypair::new();
    h.bank.airdrop(&writer.pubkey(), LAMPORTS_PER_SOL).unwrap();
    let page = h.upload(2, &bad, Some(&writer));
    let accounts = vec![sign(writer.pubkey()), rw(page)];
    let seal = vec![IX_SEAL as u8, 1];
    h.reject(accounts.clone(), seal.clone(), &[&writer], 203);
    h.ok(accounts.clone(), vec![IX_ABORT as u8], &[&writer]);
    assert_eq!(h.upload(2, &bytes, Some(&writer)), page);
    h.reject(accounts.clone(), vec![IX_SEAL as u8], &[&writer], 203);
    for _ in 0..64 {
        h.ok(accounts.clone(), seal.clone(), &[&writer]);
    }
    assert_eq!(h.word(page, PAGE_SEALED), 1);
    assert_eq!(hash, h.data(page)[PAGE_HASH..PAGE_HASH + 32]);
    (page, hash)
}

// Stress the final seal, which validates 512 full rows and hashes the
// largest legal payload in the same transaction.
#[test]
fn seal_full_weight_smsh() {
    let mut h = Harness::new();
    let mut bytes = b"SMSH".to_vec();
    bytes.extend(0u16.to_le_bytes());
    let rows = smashies_keeper::abi::SPLIFF_M;
    let weight = smashies_keeper::abi::SPLIFF_MAX_CONE_L1;
    bytes.extend((rows as u16).to_le_bytes());
    let first = 8 + 4 * (rows + 1);
    for i in 0..=rows {
        bytes.extend(((first + i * (1 + weight * 3)) as u32).to_le_bytes());
    }
    for i in 0..rows {
        bytes.push(weight as u8);
        for _ in 0..weight {
            bytes.extend((i as u16).to_le_bytes());
            bytes.push(255);
        }
    }
    let pin = smashies_keeper::crank::validate_matcher(&bytes).unwrap();
    let page = h.upload(2, &bytes, None);
    for start in (0..rows).step_by(512) {
        assert_eq!(h.word(page, PAGE_HASH), start as u64);
        h.ok(vec![sign(h.p()), rw(page)], vec![IX_SEAL as u8, 1], &[]);
    }
    assert_eq!(h.word(page, PAGE_SEALED), 1);
    assert_eq!(&h.data(page)[PAGE_HASH..PAGE_HASH + 32], &pin);
}

fn curve() -> Vec<u8> {
    let mut curve = Vec::new();
    for n in [5u64, 1, 3] {
        curve.extend(n.to_le_bytes());
    }
    curve.extend([255; 32]);
    curve.extend([87; 32]);
    curve
}

#[derive(Clone, Copy)]
struct Pool {
    a: u64,
    b: u64,
    supply: u64,
    hw: u128,
    sell: u64,
    slot: u64,
    salt: u8,
}

impl Pool {
    fn encode(self) -> Vec<u8> {
        let mut b = Vec::new();
        for x in [self.a, self.b, self.supply] {
            b.extend(x.to_le_bytes());
        }
        b.extend(self.hw.to_le_bytes());
        for x in [if self.salt == 1 { 0 } else { self.slot }, 0, self.sell] {
            b.extend(x.to_le_bytes());
        }
        b.extend(Sha256::digest(curve()));
        b.extend([self.salt; 32]);
        b
    }
    fn hash(self) -> [u8; 32] {
        if self.salt == 1 {
            return [0; 32];
        }
        Sha256::digest([&[0x38][..], &self.encode()].concat()).into()
    }
    fn fill(self, paid: u64, received: u64) -> Self {
        Self {
            a: self.a + paid,
            b: self.b - received,
            sell: self.sell + received,
            hw: self.hw.max((self.a * PRICE + self.b * 1_000_000) as u128),
            salt: self.salt + 1,
            ..self
        }
    }
}

struct Market {
    key: Keypair,
    smsh: Address,
    digest: [u8; 32],
}

impl Market {
    fn config(&self) -> Vec<u8> {
        let mut cfg = Vec::new();
        for n in [500u64, 1000, 10] {
            cfg.extend(n.to_le_bytes());
        }
        cfg.extend(self.digest);
        cfg
    }

    fn request(&self, old: Pool, new: Pool, input: usize, before: u64) -> Request {
        let init = old.salt == 1;
        let burn = new.supply == 0;
        let fill = !init && !burn;
        let mut ctx = self.key.pubkey().to_bytes().to_vec();
        ctx.extend(old.hash());
        ctx.extend(new.hash());
        ctx.extend(self.config());
        ctx.extend(0u64.to_le_bytes());
        ctx.extend(old.encode());
        ctx.extend(curve());
        ctx.extend([new.salt; 32]);
        ctx.extend(new.supply.abs_diff(old.supply).to_le_bytes());
        Request {
            action: PROP,
            price: PRICE,
            kind: if fill { PROP } else { 0 },
            asset: if burn { ASSET_PROP_LP as u64 } else { 0 },
            branch: fill as u64,
            before,
            input,
            sold: old.a.abs_diff(new.a),
            received: old.b.abs_diff(new.b),
            context: ctx,
            ..Default::default()
        }
    }

    // Exercise the four/five account start using a preallocated signing receipt.
    fn start_and_abort(&self, h: &mut Harness, proof: &Proof, custom: bool) {
        let (scratch, start) = h.seal_proof(proof, None);
        let r = h.blank(RECEIPT_LEN);
        let smsh = if custom { self.smsh } else { h.page(h.p(), 2) };
        let mut accounts = vec![sign(h.p()), rw(scratch), ro(smsh), sign(r.pubkey())];
        if custom {
            accounts.push(ro(self.key.pubkey()));
        }
        h.ok(accounts, start, &[&r]);
        assert_eq!(
            &h.data(r.pubkey())[RC_LINEAR..RC_LINEAR + 32],
            &h.data(smsh)[PAGE_HASH..PAGE_HASH + 32]
        );
        h.ok(
            vec![sign(h.p()), rw(scratch), rw(r.pubkey())],
            vec![IX_ABORT as u8],
            &[],
        );
    }

    fn verify_custom(&self, h: &mut Harness, p: &Proof) {
        let (_, start) = h.seal_proof(p, None);
        let mut accounts = h.stage_accounts(h.p(), 2);
        accounts.push(ro(SYSTEM));
        h.reject(accounts.clone(), start.clone(), &[], 203);
        accounts.insert(4, ro(self.key.pubkey()));
        h.reject(accounts.clone(), start.clone(), &[], 203);
        accounts[2] = ro(self.smsh);
        accounts[4] = rw(self.key.pubkey());
        h.reject(accounts.clone(), start.clone(), &[], 203);
        accounts[4] = ro(self.key.pubkey());
        h.ok(accounts, start, &[]);
        let mut crank = h.stage_accounts(h.p(), 2);
        h.reject(crank.clone(), vec![IX_STAGE1 as u8], &[], 203);
        crank[2] = ro(self.smsh);
        for _ in 0..32768 / CUSTOM_STAGE1_ROWS {
            h.ok(crank.clone(), vec![IX_STAGE1 as u8], &[]);
        }
        fs::write(
            p.dir.join("matcher.smsh"),
            &h.data(self.smsh)[SCRATCH_HEADER_LEN..],
        )
        .unwrap();
        h.first_terminal(p, None);
        h.terminal(None);
    }
}

// Keep a second funded venue with the same opening balances and state
// commitment. Only the registration key and the program digest differ.
fn open_default(h: &mut Harness, empty: Pool, start: Pool) -> (Address, usize, Vec<u8>) {
    let market = Market {
        key: h.blank(PROP_LEN),
        smsh: h.page(h.p(), 2),
        digest: [0; 32],
    };
    let key = market.key.pubkey();
    let funding = h.deposit(0, start.a);
    assert_eq!(h.deposit(1, start.b), funding + 2);
    let shares = h.leaves.len();
    let mint = h.prove(market.request(empty, start, funding, start.a));
    h.verify(&mint, None);
    let mut payload = start.hash().to_vec();
    payload.extend(market.config());
    h.settle(&mint, &[sign(key), ro(h.feed)], &payload, &[&market.key]);
    assert_eq!(&h.data(h.v())[V_PROP..V_PROP + 32], key.as_ref());
    (key, shares, h.data(key))
}

#[test]
fn prop_amm_and_custom_covenants() {
    let mut h = Harness::connected();
    let (smsh, digest) = register_cone(&mut h);
    let market = Market {
        key: h.blank(PROP_LEN),
        smsh,
        digest,
    };
    let key = market.key.pubkey();
    let empty = Pool {
        a: 0,
        b: 0,
        supply: 0,
        hw: 0,
        sell: 0,
        slot: START,
        salt: 1,
    };
    let start = Pool {
        a: 10000,
        b: 20000,
        supply: 10000,
        hw: 40_000_000_000,
        sell: 0,
        slot: START,
        salt: 2,
    };
    let (default_key, default_lp, snapshot) = open_default(&mut h, empty, start);
    let opening_balance = h.word(h.v(), V_OFF_POOL_BAL);
    let funding = h.deposit(0, start.a);
    assert_eq!(h.deposit(1, start.b), funding + 2);
    let lp = h.leaves.len();
    let mint = h.prove(market.request(empty, start, funding, start.a));
    market.start_and_abort(&mut h, &mint, false);
    h.verify(&mint, None);
    let mut payload = start.hash().to_vec();
    payload.extend(market.config());
    h.settle(&mint, &[sign(key), ro(h.feed)], &payload, &[&market.key]);
    assert_eq!(&h.data(h.v())[V_PROP..V_PROP + 32], default_key.as_ref());
    assert_eq!(h.data(default_key), snapshot);
    assert_eq!(h.word(key, 0), MAGIC_PROP as u64);
    assert_eq!(&h.data(key)[PROP_SMSH..], &digest);

    let agent = h.leaves.len();
    let deposit = h.prove(Request {
        action: 1,
        kind: PROP,
        sold: 104,
        context: h.p().to_bytes().to_vec(),
        ..Default::default()
    });
    h.verify(&deposit, None);
    h.settle(&deposit, &[], &[], &[]);
    // The same committed note, real membership path, valid cash flow and
    // valid observation. Only the action bit is missing for this withdrawal.
    let withdraw = h.prepare(&Request {
        action: 3,
        kind: PROP,
        before: 104,
        input: agent,
        sold: 104,
        price: PRICE,
        context: h.p().to_bytes().to_vec(),
        ..Default::default()
    });
    assert!(!withdraw.invoke(true));
    assert!(!h
        .prepare(&market.request(start, start.fill(52, 500), agent, 104))
        .invoke(true));
    let middle = start.fill(52, 100);
    let first = h.prove(market.request(start, middle, agent, 104));
    market.start_and_abort(&mut h, &first, true);
    market.verify_custom(&mut h, &first);
    let mut wrong = h.accounts(&first);
    wrong.extend([rw(default_key), ro(h.feed)]);
    let mut data = vec![(IX_SETTLE_BASE + ACT_PROP_AMM) as u8];
    data.extend(middle.hash());
    h.reject(wrong.clone(), data.clone(), &[], 203);
    wrong[7] = rw(key);
    h.time(START, 1_800_000_001);
    h.reject(wrong, data, &[], 208);
    h.time(START, 1_800_000_000);
    let change = h.leaves.len() + 1;
    h.settle(&first, &[rw(key), ro(h.feed)], &middle.hash(), &[]);
    assert_eq!(&h.data(key)[VENUE_STATE..PROP_FAIRNESS], &middle.hash());

    // A fresh-window quote of 51 for 100 fails at cumulative flow 100.
    assert!(!h
        .prepare(&market.request(middle, middle.fill(51, 100), change, 52))
        .invoke(true));
    let last = middle.fill(52, 100);
    let second = h.prove(market.request(middle, last, change, 52));
    market.verify_custom(&mut h, &second);
    h.settle(&second, &[rw(key), ro(h.feed)], &last.hash(), &[]);
    let closed = Pool {
        sell: 200,
        salt: 5,
        ..empty
    };
    // Equal-valued shares minted by the default venue cannot fund this exit.
    assert!(!h
        .prepare(&market.request(last, closed, default_lp, 10000))
        .invoke(true));
    let burn = h.prove(market.request(last, closed, lp, 10000));
    market.verify_custom(&mut h, &burn);
    let redeemed = h.leaves.len();
    let digest = Sha256::digest(&burn.statement);
    let ticket = Address::find_program_address(&[b"spl-exit", key.as_ref(), &digest], &h.program).0;
    let post = vec![
        sign(h.p()),
        rw(h.v()),
        rw(h.receipt(h.p())),
        rw(h.page(h.p(), 3)),
        ro(key),
        ro(h.feed),
        rw(ticket),
        ro(SYSTEM),
    ];
    use smashies_keeper::crank::{Key, Venue};
    let request = settlement::planned(
        &h,
        &burn,
        Venue::RequestExit { market: Key(key) },
        true,
        &closed.hash(),
    );
    assert_eq!(post, request.accounts);
    assert_eq!(request.data[0], IX_REQUEST_EXIT as u8);
    h.ok(request.accounts, request.data, &[]);
    let record = h.data(ticket);
    assert_eq!(record.len(), EXIT_LEN);
    assert_eq!(&record[..8], b"SPLFEXT1");
    assert_eq!(&record[X_STATE..X_REQUESTER], &last.hash());
    assert_eq!(&record[X_REQUESTER..X_ID], digest.as_slice());
    assert_eq!(h.word(ticket, X_DEADLINE), START + EXIT_GRACE as u64);
    let mut force = h.accounts(&burn);
    force.extend([rw(key), ro(ticket)]);
    let payload = [
        &[IX_FORCE_EXIT as u8][..],
        &closed.hash(),
        &0u64.to_le_bytes(),
    ]
    .concat();
    h.time(START + EXIT_GRACE as u64, 1_800_000_060);
    h.reject(force.clone(), payload.clone(), &[], 117);
    h.time(START + EXIT_GRACE as u64 + 1, 1_800_000_061);
    let mut wrong = payload.clone();
    wrong[1] ^= 1;
    h.reject(force.clone(), wrong, &[], 208);
    let exit = settlement::planned(
        &h,
        &burn,
        Venue::ForceExit { market: Key(key) },
        false,
        &payload[1..],
    );
    assert_eq!(force, exit.accounts);
    assert_eq!(payload, exit.data);
    h.ok(exit.accounts, exit.data, &[]);
    h.remember(&burn, h.p());
    assert_eq!(h.data(ticket), record);
    assert_eq!(&h.data(key)[VENUE_STATE..PROP_FAIRNESS], &closed.hash());
    // A marked spend on a normally unpriced action also needs a live
    // observation. The guest cannot tell which notes have a covenant.
    let cash = h.prove(Request {
        action: 3,
        before: last.a,
        input: redeemed,
        sold: last.a,
        price: PRICE,
        context: h.p().to_bytes().to_vec(),
        ..Default::default()
    });
    h.verify(&cash, None);
    let mut accounts = h.accounts(&cash);
    let ix = vec![(IX_SETTLE_BASE + 3) as u8];
    h.reject(accounts.clone(), ix.clone(), &[], 110);
    accounts.push(ro(h.feed));
    h.update(PRICE + 1);
    h.reject(accounts, ix, &[], 101);
    h.update(PRICE);
    h.settle(&cash, &[ro(h.feed)], &[], &[]);
    assert_eq!(h.word(h.v(), V_OFF_POOL_BAL), opening_balance);
    assert_eq!(h.data(default_key), snapshot);
    assert_eq!(&h.data(h.v())[V_PROP..V_PROP + 32], default_key.as_ref());
    h.check_root();
}

#[test]
fn cross_mini_prop_limit_and_dca() {
    let mut h = Harness::connected();
    let (smsh, digest) = register_cone(&mut h);
    let market = Market {
        key: h.blank(PROP_LEN),
        smsh,
        digest,
    };
    let key = market.key.pubkey();
    let empty = Pool {
        a: 0,
        b: 0,
        supply: 0,
        hw: 0,
        sell: 0,
        slot: START,
        salt: 1,
    };
    let mut pool = Pool {
        a: 10000,
        b: 20000,
        supply: 10000,
        hw: 40_000_000_000,
        salt: 2,
        ..empty
    };
    let (default_key, _, snapshot) = open_default(&mut h, empty, pool);
    let funding = h.deposit(0, pool.a);
    h.deposit(1, pool.b);
    let mut charter = market.config();
    // 10 atoms at 2 with one atom of rounding needs 1/19 of headroom.
    charter[..8].copy_from_slice(&600u64.to_le_bytes());
    let mut mint = market.request(empty, pool, funding, pool.a);
    mint.context[96..152].copy_from_slice(&charter);
    let p = h.prove(mint);
    h.verify(&p, None);
    let payload = [pool.hash().as_slice(), &charter].concat();
    h.settle(&p, &[sign(key), ro(h.feed)], &payload, &[&market.key]);
    for (kind, locked) in [(0, 52), (2, 20)] {
        let mut order = h.create(0, kind, locked);
        let mut generation = 0;
        loop {
            let branch = if kind == 2 && generation == 0 { 128 } else { 0 };
            let mut q = h.leg(&order, ACT_CROSS_MINI_PROP as u64, branch);
            q.received = if kind == 2 { 19 } else { 100 };
            let mut next = pool.fill(q.sold, q.received);
            if generation > 0 {
                next.slot += 5;
                next.sell = q.received;
                h.time(next.slot, 1_800_000_000);
            }
            let context = |after: Pool| {
                let mut ctx = h.data(order.key)[O_ID..O_LAST_SLOT + 8].to_vec();
                ctx.extend(market.request(pool, after, order.input, q.before).context);
                ctx[208..264].copy_from_slice(&charter);
                ctx
            };
            q.context = context(next);
            let mut toxic = q.clone();
            toxic.received = q.sold * 2;
            toxic.context = context(pool.fill(q.sold, toxic.received));
            assert!(!h.prepare(&toxic).invoke(true));
            let proof = h.prove(q);
            market.verify_custom(&mut h, &proof);
            let extra = [rw(order.key), ro(h.feed), rw(key)];
            let mut all = h.accounts(&proof);
            all.extend_from_slice(&extra);
            let mut wrong = vec![IX_CROSS_MINI_PROP as u8];
            wrong.extend(next.hash());
            wrong[1] ^= 1;
            h.reject(all.clone(), wrong.clone(), &[], 208);
            wrong[1] ^= 1;
            h.time(next.slot + 21, 1_800_000_000);
            h.reject(all, wrong, &[], 117);
            h.time(next.slot, 1_800_000_000);
            let reserves = h.reserves.map(|k| h.word(k, SPL_OFF_AMOUNT));
            h.settle(&proof, &extra, &next.hash(), &[]);
            assert_eq!(reserves, h.reserves.map(|k| h.word(k, SPL_OFF_AMOUNT)));
            assert_eq!(&h.data(key)[VENUE_STATE..PROP_FAIRNESS], &next.hash());
            assert_eq!(h.data(default_key), snapshot);
            pool = next;
            generation += 1;
            assert_eq!(h.word(order.key, O_GENERATION), generation);
            if branch == 0 {
                assert_eq!(h.word(order.key, O_OFF_STATUS), ORDER_STATUS_SMASHED as u64);
                break;
            }
            order.input = h.leaves.len() - 1;
            assert_eq!(h.word(order.key, O_OFF_STATUS), ORDER_STATUS_ACTIVE as u64);
            assert_eq!(
                &h.data(order.key)[O_ESCROW..O_GENERATION],
                &h.leaves[order.input]
            );
        }
    }
}
