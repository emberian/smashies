// SPDX-License-Identifier: AGPL-3.0-only
use super::*;
use smashies_keeper::{
    attestation_stealth_binding,
    crank::Step,
    dregg::{authority, sealed_job_digest, DreggKeeperLease, KeeperNode, MINT},
    stealth,
};

const UNIT: u64 = 1_000_000;
const BOND: u64 = 1_000 * UNIT;
const PARK: u64 = 500 * UNIT;
const RATE: u64 = 10 * UNIT;

fn reject(h: &mut Harness, ix: &Instruction, extra: &[&Keypair], code: u32) {
    assert_eq!(ix.program_id, h.program);
    h.reject(ix.accounts.clone(), ix.data.clone(), extra, code);
}

fn commit(h: &mut Harness, step: Step, extra: &[&Keypair]) {
    assert_eq!(step.instruction.program_id, h.program);
    h.checked_submit(extra, &[step.instruction]).unwrap();
}

struct Registry {
    operator: Keypair,
    node: Address,
    terms: KeeperNode,
    operator_wallet: Address,
    owner_wallet: Address,
    job: [u8; 32],
}

impl Registry {
    fn register(h: &mut Harness, min_rate: u64) -> Self {
        assert_eq!(
            MINT.to_string(),
            "XkeTXo1125vz5H9svJpGiw4JvLbN8VmMu9cmMvspump"
        );
        assert_eq!(BOND, MIN_KEEPER_BOND_DREGG as u64);
        // The fixed mint cannot sign a local System CreateAccount. Install
        // just the mint, with the test payer as its MintTo authority.
        let mut data = vec![0; 82];
        data[..4].copy_from_slice(&1u32.to_le_bytes());
        data[4..36].copy_from_slice(h.p().as_ref());
        data[44] = 6;
        data[45] = 1;
        h.bank
            .set_account(
                MINT,
                Account {
                    lamports: h.bank.minimum_balance_for_rent_exemption(82),
                    data,
                    owner: token(),
                    ..Account::default()
                },
            )
            .unwrap();
        let owner = h.p();
        let operator = Keypair::new();
        h.bank
            .airdrop(&operator.pubkey(), LAMPORTS_PER_SOL)
            .unwrap();
        let key = h.blank(KEEPER_NODE_LEN);
        let node = key.pubkey();
        let auth = authority(h.program, node);
        let operator_wallet = h.token_account(MINT, operator.pubkey(), BOND);
        let owner_wallet = h.token_account(MINT, owner, PARK + 2 * RATE);
        let address = stealth::address(&[8; 32], &[9; 16]);
        let ciphertext = stealth::encapsulate(&address, &[5; 32]).unwrap();
        assert_eq!((address.len(), ciphertext.len()), (2096, 3088));
        let job = sealed_job_digest(&ciphertext).unwrap();
        let measurement = sha2::Sha384::digest(b"test SEV-SNP keeper image").into();
        let terms = KeeperNode {
            operator: operator.pubkey(),
            bond_ata: h.token_account(MINT, auth, 0),
            bonded_dregg: BOND,
            min_park_dregg: PARK,
            min_bounty_per_exec: min_rate,
            tee_platform: 1,
            measurement,
            stealth_binding: attestation_stealth_binding(1, &measurement, &address).unwrap(),
            endpoint_digest: Sha256::digest(b"https://keeper.invalid").into(),
            status: 1,
        };
        let register = terms.register(h.program, node, operator_wallet).unwrap();
        let ix = &register.instruction;
        let signers = [&operator, &key];
        assert_eq!(ix.data.len(), 146);
        // A fully consistent classic SPL mint, wallet and empty PDA account.
        // Only the hard pin distinguishes these accounts from the real ones.
        let wrong = h.mints[0];
        let mut spoof = ix.clone();
        spoof.accounts[2] = rw(h.token_account(wrong, operator.pubkey(), BOND));
        spoof.accounts[3] = rw(h.token_account(wrong, auth, 0));
        spoof.accounts[4] = ro(wrong);
        reject(h, &spoof, &signers, 112);
        for (start, end) in [(2, 10), (10, 18), (26, 34), (34, 82), (82, 114), (114, 146)] {
            let mut invalid = ix.clone();
            invalid.data[start..end].fill(0);
            reject(h, &invalid, &signers, 100);
        }
        let mut wrong_pda = ix.clone();
        wrong_pda.accounts[3] = rw(h.token_account(MINT, h.auth, 0));
        wrong_pda.accounts[5] = ro(h.auth);
        reject(h, &wrong_pda, &signers, 115);
        commit(h, register, &signers);
        assert_eq!(h.word(operator_wallet, SPL_OFF_AMOUNT), 0);
        assert_eq!(h.word(terms.bond_ata, SPL_OFF_AMOUNT), BOND);
        assert_eq!(h.data(node), terms.encode().unwrap());
        assert_eq!(KeeperNode::decode(&h.data(node)).unwrap(), terms);
        Self {
            operator,
            node,
            terms,
            operator_wallet,
            owner_wallet,
            job,
        }
    }

    fn lease(
        &self,
        h: &mut Harness,
        target: Address,
        pool: u64,
        rate: u64,
    ) -> (Keypair, DreggKeeperLease) {
        let key = h.blank(DREGG_LEASE_LEN);
        let escrow = h.token_account(MINT, authority(h.program, key.pubkey()), 0);
        let lease = DreggKeeperLease {
            owner: h.p(),
            keeper_node: self.node,
            escrow_ata: escrow,
            target_account: target,
            sealed_job_digest: self.job,
            parked_principal: PARK,
            bounty_remaining: pool,
            bounty_per_exec: rate,
            last_progress: 0,
            status: 1,
        };
        (key, lease)
    }

    fn retire(&self, h: &mut Harness) {
        let before = h.word(self.operator_wallet, SPL_OFF_AMOUNT);
        let step = self
            .terms
            .retire(h.program, self.node, self.operator_wallet)
            .unwrap();
        assert_eq!(step.instruction.data, [22, 1]);
        commit(h, step, &[&self.operator]);
        assert_eq!(h.word(self.operator_wallet, SPL_OFF_AMOUNT), before + BOND);
        assert_eq!(h.word(self.terms.bond_ata, SPL_OFF_AMOUNT), 0);
        let node = KeeperNode::decode(&h.data(self.node)).unwrap();
        assert_eq!((node.status, node.bonded_dregg), (2, 0));
    }
}

#[test]
fn dregg_keeper_lease_and_attested_tee_lifecycle() {
    let mut h = Harness::connected();
    let r = Registry::register(&mut h, RATE);
    let mut pool = FillPool::funded(&mut h);
    let mut dca = h.create(0, 2, 20);
    let (key, mut lease) = r.lease(&mut h, dca.key, 2 * RATE, RATE);
    let id = key.pubkey();
    let open = lease.open(h.program, id, r.owner_wallet, &r.terms).unwrap();
    assert_eq!(open.instruction.data.len(), 57);
    for (at, value, code) in [(1, PARK - 1, 100), (9, u64::MAX, 106), (17, RATE - 1, 100)] {
        let mut invalid = open.instruction.clone();
        invalid.data[at..at + 8].copy_from_slice(&value.to_le_bytes());
        reject(&mut h, &invalid, &[&key], code);
    }
    let mut invalid = open.instruction.clone();
    invalid.data[25..].fill(0);
    reject(&mut h, &invalid, &[&key], 100);
    commit(&mut h, open, &[&key]);
    assert_eq!(h.data(id), lease.encode().unwrap());
    assert_eq!(h.word(r.owner_wallet, SPL_OFF_AMOUNT), 0);
    assert_eq!(h.word(lease.escrow_ata, SPL_OFF_AMOUNT), PARK + 2 * RATE);
    let step = lease
        .claim(h.program, id, r.operator_wallet, &r.terms)
        .unwrap();
    let ix = step.instruction.clone();
    reject(&mut h, &ix, &[&r.operator], 100);
    let fill = h.prove(pool.request(&h, &dca, 128));
    assert_eq!(fill.statement[S_BRANCH], 128);
    h.verify(&fill, None);
    pool.apply(&mut h, &dca, &fill);
    dca.input = h.leaves.len() - 1;
    assert_eq!(h.word(dca.key, O_OFF_STATUS), ORDER_STATUS_ACTIVE as u64);
    assert_eq!(h.word(dca.key, O_GENERATION), 1);
    let mut wrong = ix.clone();
    wrong.accounts[0] = sign(h.p());
    wrong.accounts[4] = rw(r.owner_wallet);
    reject(&mut h, &wrong, &[], 112);
    let mut wrong = ix.clone();
    wrong.accounts[3] = ro(pool.key);
    reject(&mut h, &wrong, &[&r.operator], 112);
    commit(&mut h, step, &[&r.operator]);
    assert_eq!(h.word(r.operator_wallet, SPL_OFF_AMOUNT), RATE);
    assert_eq!(h.word(lease.escrow_ata, SPL_OFF_AMOUNT), PARK + RATE);
    lease.last_progress = 1;
    lease.bounty_remaining = RATE;
    assert_eq!(DreggKeeperLease::decode(&h.data(id)).unwrap(), lease);
    reject(&mut h, &ix, &[&r.operator], 100);

    let cancel = h.prove(h.leg(&dca, 6, 0));
    h.verify(&cancel, None);
    h.settle(&cancel, &[rw(dca.key)], &[], &[]);
    assert_eq!(h.word(dca.key, O_OFF_STATUS), ORDER_STATUS_CANCELLED as u64);
    assert_eq!(h.word(dca.key, O_GENERATION), 2);
    reject(&mut h, &ix, &[&r.operator], 102);
    let close = lease.close(h.program, id, r.owner_wallet).unwrap();
    let mut wrong = close.instruction.clone();
    wrong.accounts[0] = sign(r.operator.pubkey());
    wrong.accounts[2] = rw(r.operator_wallet);
    reject(&mut h, &wrong, &[&r.operator], 112);
    let retry = close.instruction.clone();
    commit(&mut h, close, &[]);
    assert_eq!(h.word(r.owner_wallet, SPL_OFF_AMOUNT), 510 * UNIT);
    assert_eq!(h.word(lease.escrow_ata, SPL_OFF_AMOUNT), 0);
    let closed = DreggKeeperLease::decode(&h.data(id)).unwrap();
    assert_eq!(
        (
            closed.parked_principal,
            closed.bounty_remaining,
            closed.status
        ),
        (0, 0, 2)
    );
    reject(&mut h, &retry, &[], 100);
    reject(&mut h, &ix, &[&r.operator], 100);
    r.retire(&mut h);
    assert_eq!(h.word(r.operator_wallet, SPL_OFF_AMOUNT), BOND + RATE);
}

// Arithmetic boundary tests use synthetic program-owned target snapshots.
// The lifecycle above obtains every order transition through proof settlement.
fn target_snapshot(h: &mut Harness, key: Address, status: u64, counter: u64) {
    let mut a = h.bank.get_account(&key).unwrap();
    let (magic, state, progress) = match a.data.len() {
        ORDER_DATA_LEN => (MAGIC_ORDER_U64, O_OFF_STATUS, O_GENERATION),
        LEASE_LEN => (MAGIC_LEASE, L_STATUS, L_MATURITY),
        _ => panic!("expected order or perp lease"),
    };
    for (at, n) in [(0, magic as u64), (state, status), (progress, counter)] {
        a.data[at..at + 8].copy_from_slice(&n.to_le_bytes());
    }
    h.bank.set_account(key, a).unwrap();
}

#[test]
fn dregg_keeper_lease_progress_boundaries() {
    let mut h = Harness::new();
    let r = Registry::register(&mut h, 0);
    let order = h.blank(ORDER_DATA_LEN).pubkey();

    // A missed generation must not wrap the product before the pool cap.
    target_snapshot(&mut h, order, 1, 7);
    let (k, l) = r.lease(&mut h, order, RATE, u64::MAX);
    let open = l
        .open(h.program, k.pubkey(), r.owner_wallet, &r.terms)
        .unwrap();
    commit(&mut h, open, &[&k]);
    assert_eq!(h.word(k.pubkey(), D_PROGRESS), 7);
    target_snapshot(&mut h, order, 2, 9);
    let claim = l
        .claim(h.program, k.pubkey(), r.operator_wallet, &r.terms)
        .unwrap();
    reject(&mut h, &claim.instruction, &[&r.operator], 106);
    let close = l.close(h.program, k.pubkey(), r.owner_wallet).unwrap();
    commit(&mut h, close, &[]);

    // Pure parking survives retirement. Neither the retired node nor
    // the now cancelled target is required in the close instruction.
    target_snapshot(&mut h, order, 1, 10);
    let (k, l) = r.lease(&mut h, order, 0, 0);
    let open = l
        .open(h.program, k.pubkey(), r.owner_wallet, &r.terms)
        .unwrap();
    commit(&mut h, open, &[&k]);
    let (other, terms) = r.lease(&mut h, order, 0, 0);
    let stale = terms
        .open(h.program, other.pubkey(), r.owner_wallet, &r.terms)
        .unwrap();
    r.retire(&mut h);
    reject(&mut h, &stale.instruction, &[&other], 100);
    assert_eq!(h.word(l.escrow_ata, SPL_OFF_AMOUNT), PARK);
    target_snapshot(&mut h, order, 3, 11);
    let close = l.close(h.program, k.pubkey(), r.owner_wallet).unwrap();
    commit(&mut h, close, &[]);
    assert_eq!(h.word(r.owner_wallet, SPL_OFF_AMOUNT), PARK + 2 * RATE);
}

#[test]
fn dregg_keeper_lease_perp_heartbeat_and_close() {
    let mut h = Harness::connected();
    let r = Registry::register(&mut h, 0);
    let (market, mut pool, _) = funded_perp(&mut h);
    let (position_key, position, input) = open_perp(&mut h, &market, &mut pool, 0);
    let perp = position_key.pubkey();
    // A multi-slot maturity change earns one bounty. Closing earns at
    // most the residual pool even when the nominal rate is larger.

    let (k, l) = r.lease(&mut h, perp, RATE + 1, RATE);
    let id = k.pubkey();
    let open = l.open(h.program, id, r.owner_wallet, &r.terms).unwrap();
    let good = h.bank.get_account(&l.escrow_ata).unwrap();
    for flag in [72, 129] {
        let mut bad = good.clone();
        bad.data[flag] = 1;
        bad.data[flag + 4..flag + 36].copy_from_slice(r.operator.pubkey().as_ref());
        h.bank.set_account(l.escrow_ata, bad).unwrap();
        reject(&mut h, &open.instruction, &[&k], 112);
    }
    h.bank.set_account(l.escrow_ata, good).unwrap();
    commit(&mut h, open, &[&k]);
    assert_eq!(h.word(id, D_PROGRESS), position.maturity);
    let claim = || l.claim(h.program, id, r.operator_wallet, &r.terms).unwrap();
    let first = claim();
    let last = claim();
    let retry = claim().instruction;
    reject(&mut h, &retry, &[&r.operator], 100);
    let rolled = Long {
        collateral: 15_000,
        gain: 15_000,
        entry: 2_100_000,
        maturity: position.maturity + 5,
        salt: 30,
    };
    let input = PerpTurn {
        action: ACT_PERP_SETTLE,
        price: rolled.entry,
        lease: Some(&position_key),
        input,
        sold: 30_000,
        received: 30_000,
        before: position,
        after: rolled,
        next: PerpPool {
            slot: pool.slot + 5,
            salt: pool.salt + 1,
            ..pool
        },
    }
    .apply(&mut h, &market, &mut pool);
    commit(&mut h, first, &[&r.operator]);
    assert_eq!(h.word(id, D_REMAINING), 1);
    assert_eq!(h.word(id, D_PROGRESS), rolled.maturity);
    reject(&mut h, &retry, &[&r.operator], 100);
    let prior = h.bank.get_account(&perp).unwrap();
    target_snapshot(&mut h, perp, 2, u64::MAX);
    reject(&mut h, &retry, &[&r.operator], 106);
    h.bank.set_account(perp, prior).unwrap();
    PerpTurn {
        action: ACT_PERP_SETTLE,
        price: 2_200_000,
        lease: Some(&position_key),
        input,
        sold: 30_000,
        received: 20_000,
        before: rolled,
        after: Long::default(),
        next: PerpPool {
            total: pool.total - 20_000,
            reserved: 0,
            slot: pool.slot + 1,
            salt: pool.salt + 1,
            ..pool
        },
    }
    .apply(&mut h, &market, &mut pool);
    commit(&mut h, last, &[&r.operator]);
    assert_eq!(h.word(id, D_PROGRESS), rolled.maturity + 1);
    assert_eq!(h.word(id, D_REMAINING), 0);
    assert_eq!(h.word(l.escrow_ata, SPL_OFF_AMOUNT), PARK);
    let close = l.close(h.program, id, r.owner_wallet).unwrap();
    commit(&mut h, close, &[]);
    assert_eq!(h.word(r.operator_wallet, SPL_OFF_AMOUNT), RATE + 1);
}
