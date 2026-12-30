// SPDX-License-Identifier: AGPL-3.0-only
use super::*;
use smashies_keeper::{
    crank::{Crank, Key, Route, Venue},
    hex, Relay,
};

pub(super) fn planned(
    h: &Harness,
    p: &Proof,
    venue: Venue,
    feed: bool,
    tail: &[u8],
) -> Instruction {
    let relay = Relay::new(&p.statement, p.bytes.clone()).unwrap();
    let route = Route {
        program: Key(h.program),
        payer: Key(h.p()),
        vault: Key(h.v()),
        scratch: Key(h.page(h.p(), 3)),
        vk: Key(h.page(h.p(), 1)),
        smsh: Key(h.page(h.p(), 2)),
        signing_receipt: None,
        pyth: feed.then_some(Key(h.feed)),
        venue,
        payload: hex(tail),
    };
    Crank::new(&route, &relay)
        .unwrap()
        .initial_plan(297_832_320)
        .unwrap()
        .pop()
        .unwrap()
        .instruction
}

fn hash(parts: &[&[u8]]) -> [u8; 32] {
    Sha256::digest(parts.concat()).into()
}

#[test]
fn decimal_and_epoch_limits() {
    // Reuse the harness mint and reserve bindings with a fresh vault header.
    for (a, b) in [(19, 18), (18, 19), (13, 0), (0, 13), (8, 6), (6, 18)] {
        let mut h = Harness::new();
        let mut vault = h.bank.get_account(&h.v()).unwrap();
        vault.data.fill(0);
        h.bank.set_account(h.v(), vault).unwrap();
        for (m, d) in h.mints.into_iter().zip([a, b]) {
            let mut mint = h.bank.get_account(&m).unwrap();
            mint.data[44] = d;
            h.bank.set_account(m, mint).unwrap();
        }
        let accounts = vec![
            sign(h.p()),
            sign(h.v()),
            ro(h.auth),
            ro(h.mints[0]),
            ro(h.reserves[0]),
            ro(h.mints[1]),
            ro(h.reserves[1]),
        ];
        let data = [&[IX_INIT_VAULT as u8][..], &[7; 32]].concat();
        let signer = h.vault.insecure_clone();
        if a > 18 || b > 18 || a.abs_diff(b) > 12 {
            h.reject(accounts, data, &[&signer], 100);
            continue;
        }
        h.ok(accounts, data, &[&signer]);
        let mut vault = h.bank.get_account(&h.v()).unwrap();
        assert_eq!(&vault.data[V_DECIMALS_A..=V_DECIMALS_B], &[a, b]);
        let word = (0x3fffffff_u64 << 34) | SPLIFF_TREE_CAPACITY as u64;
        vault.data[V_OFF_LEAF_COUNT..V_OFF_LEAF_COUNT + 8].copy_from_slice(&word.to_le_bytes());
        h.bank.set_account(h.v(), vault).unwrap();
        h.reject(
            vec![
                sign(h.p()),
                rw(h.v()),
                rw(Address::new_unique()),
                ro(SYSTEM),
            ],
            vec![IX_ROLLOVER_TREE as u8],
            &[],
            106,
        );
    }
}

#[test]
fn native_sol_counterparty_cpi_and_staging_window() {
    let mut h = Harness::with_mints(true);
    let v = h.data(h.v());
    assert_eq!((v[V_DECIMALS_A], v[V_DECIMALS_B]), (9, 6));
    h.artifacts(false);
    let o = h.create(0, 0, 10_000);
    let router = Address::new_unique();
    let path = workspace()
        .join("target")
        .join(format!("router-{router}.so"));
    assert!(run_lean(|| command("smashies-emit")
        .arg("router-fixture")
        .arg(&path)
        .status())
    .success());
    h.bank.add_program_from_file(router, &path).unwrap();
    fs::remove_file(path).unwrap();

    // Install the router's existing native SPL account at its signing PDA.
    let treasury = Address::find_program_address(&[b"test-dex"], &router).0;
    let mut token_state = h.bank.get_account(&h.reserves[0]).unwrap();
    token_state.data[SPL_OFF_OWNER..SPL_OFF_AMOUNT].copy_from_slice(treasury.as_ref());
    h.bank.set_account(treasury, token_state).unwrap();
    let inventory = h.token_account(h.mints[1], treasury, 100);
    let salt = hash(&[&[0xa3], h.program.as_ref(), h.v().as_ref()]);
    let mut q = h.leg(&o, ACT_FILL_ORDER as u64, 0);
    q.received = 20;
    let mut header = b"SPLFDEX1".to_vec();
    header.extend(q.sold.to_le_bytes());
    header.extend(q.received.to_le_bytes());
    header.extend(500_000_000u64.to_le_bytes());
    header.extend([9, 6, 0, 0, 0, 0, 0, 0]);
    q.context.extend(router.as_ref());
    q.context.extend(hash(&[&[0x34], &header[8..24], &salt]));
    q.context.extend(&header);
    q.context.extend([0; 16]);
    let p = h.prove(q);
    h.verify(&p, None);
    let mut accounts = h.accounts(&p);
    accounts.extend([
        rw(o.key),
        ro(h.feed),
        rw(h.reserves[0]),
        rw(h.reserves[1]),
        ro(h.auth),
        ro(token()),
        rw(treasury),
        rw(inventory),
        ro(router),
    ]);
    let payload = |n: u64| {
        [
            &[IX_FILL_EXTERNAL_DEX as u8][..],
            &header,
            &salt,
            &n.to_le_bytes(),
        ]
        .concat()
    };
    h.time(START - 1, 1_800_000_000);
    h.reject(accounts.clone(), payload(20), &[], 117);
    h.time(START + MAX_STAGING_SLOTS as u64 + 1, 1_800_000_000);
    h.reject(accounts.clone(), payload(20), &[], 117);
    h.time(START + MAX_STAGING_SLOTS as u64, 1_800_000_000);
    let mut wrong = payload(20);
    wrong[9] ^= 1;
    h.reject(accounts.clone(), wrong, &[], 208);
    for n in [19, 21] {
        h.reject(accounts.clone(), payload(n), &[], 105);
    }
    let ix = planned(
        &h,
        &p,
        Venue::ExternalDex {
            order: Key(o.key),
            reserve_sell: Key(h.reserves[0]),
            reserve_buy: Key(h.reserves[1]),
            treasury: Key(treasury),
            inventory: Key(inventory),
            router: Key(router),
        },
        true,
        &payload(20)[1..],
    );
    assert_eq!(accounts, ix.accounts);
    h.ok(ix.accounts, ix.data, &[]);
    h.remember(&p, h.p());
    assert_eq!(h.word(o.key, O_OFF_STATUS), ORDER_STATUS_SMASHED as u64);
    assert_eq!(h.word(inventory, SPL_OFF_AMOUNT), 80);
    assert_eq!(h.word(treasury, SPL_OFF_AMOUNT), 20_000);
    for (i, expected) in [0, 20].into_iter().enumerate() {
        assert_eq!(h.word(h.v(), V_OFF_POOL_BAL + 8 * i), expected);
        assert_eq!(h.word(h.reserves[i], SPL_OFF_AMOUNT), expected);
    }
    h.check_root();
}

#[test]
fn bearer_cancel_preserves_both_refund_commitments() {
    let mut h = Harness::connected();
    let input = h.deposit(0, 200);
    let key = h.blank(ORDER_DATA_LEN);
    let order = key.pubkey();
    let pool = [h.program.as_ref(), h.v().as_ref()].concat();
    let owner = hash(&[&[0x21], &hash(&[&[0xa0], &pool])]);
    let cap = hash(&[&[TAG_CANCEL_PK as u8], &[42; 32], &owner]);
    let auth = hash(&[&[TAG_CANCEL_PK as u8], &cap, order.as_ref()]);
    let refund = |i: u64, value: u64| {
        hash(&[
            &[0x20],
            &hash(&[&pool]),
            &[0],
            &value.to_le_bytes(),
            &owner,
            &hash(&[&[0xa1], &pool, &i.to_le_bytes()]),
        ])
    };
    let locked = [auth, refund(4, 200), refund(5, 0)].concat();
    let create = h.prove(Request {
        action: ACT_CREATE_ORDER as u64,
        input,
        before: 200,
        locked: 200,
        context: [order.as_ref(), &locked].concat(),
        ..Default::default()
    });
    h.verify(&create, None);
    h.settle(&create, &[sign(order)], &locked, &[&key]);
    let o = Order {
        key: order,
        input: 3,
        asset: 0,
        kind: 0,
        locked: 200,
    };
    let mut q = h.leg(&o, ACT_CANCEL_ORDER as u64, 0);
    q.context.extend(auth);
    let payload = [&[IX_DELEGATED_CANCEL as u8][..], &cap].concat();
    // A second valid proof for the same input has different output salts.
    q.second = true;
    let wrong = h.prove(q.clone());
    h.verify(&wrong, None);
    let mut accounts = h.accounts(&wrong);
    accounts.push(rw(order));
    h.reject(accounts, payload.clone(), &[], 104);
    h.abort_verified();
    q.second = false;
    let cancel = h.prove(q);
    h.verify(&cancel, None);
    let mut accounts = h.accounts(&cancel);
    accounts.push(rw(order));
    let mut bad = payload.clone();
    bad[2] ^= 1;
    h.reject(accounts.clone(), bad, &[], 111);
    h.reject(
        accounts.clone(),
        vec![(IX_SETTLE_BASE + ACT_CANCEL_ORDER) as u8],
        &[],
        208,
    );
    let ix = planned(
        &h,
        &cancel,
        Venue::DelegatedCancel { order: Key(order) },
        false,
        &cap,
    );
    assert_eq!(accounts, ix.accounts);
    h.ok(ix.accounts, ix.data, &[]);
    h.remember(&cancel, h.p());
    assert_eq!(h.word(order, O_OFF_STATUS), ORDER_STATUS_CANCELLED as u64);
    assert_eq!(&h.leaves[4..], &[refund(4, 200), refund(5, 0)]);
    h.check_root();
}
