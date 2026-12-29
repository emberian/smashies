// SPDX-License-Identifier: AGPL-3.0-only
use smashies_keeper::{
    abi::*,
    crank::spent_address,
    external_dex::*,
    sha,
    transport::{Account, Snapshot},
    triggers::{Observation, PYTH_OWNER},
    Relay, Result,
};
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};

#[test]
fn decimal_lots_and_quotes() -> Result<()> {
    for (a, b, p, scales, lot) in [
        (9, 6, 165_000_000, (1, 1000), [200, 33]),
        (8, 6, 95_000_000_000, (1, 100), [1, 950]),
        (5, 9, 2, (10_000, 1), [50, 1]),
        (6, 6, 1_000_000, (1, 1), [1, 1]),
    ] {
        let d = DecimalNormalizer::new(a, b)?;
        assert_eq!(d.scales(), scales);
        assert_eq!(d.exact_lot(p)?, lot);
        assert_eq!(d.quote(Side::SellA, lot[0], p)?, lot[1]);
        assert_eq!(d.quote(Side::BuyA, lot[1], p)?, lot[0]);
        assert!(d.slippage(Side::BuyA, lot[1], lot[0], p, 0)?);
        assert!(!d.slippage(Side::BuyA, lot[1], lot[0] - 1, p, 0)?);
    }
    let sol = DecimalNormalizer::new(9, 6)?;
    assert_eq!(
        sol.quote(Side::SellA, 1_000_000_000, 165_000_000)?,
        165_000_000
    );
    assert!(sol.slippage(Side::SellA, 1_000_000_000, 163_350_000, 165_000_000, 100)?);
    assert!(!sol.slippage(Side::SellA, 1_000_000_000, 163_349_999, 165_000_000, 100)?);
    assert!(!sol.slippage(Side::SellA, u64::MAX, u64::MAX, (1 << 40) - 1, 0)?);
    Ok(())
}

#[test]
fn decimal_rejections() -> Result<()> {
    for (a, b) in [(19, 18), (0, 13), (17, 4), (0, 255)] {
        assert!(DecimalNormalizer::new(a, b).is_err());
    }
    let d = DecimalNormalizer::new(6, 18)?;
    assert!(d.exact_lot(0).is_err());
    assert!(d.quote(Side::SellA, u64::MAX, u64::MAX).is_err());
    assert!(d.quote(Side::SellA, u64::MAX, 1_000_000).is_err());
    assert!(d.slippage(Side::BuyA, 1, 1, 1, 10_001).is_err());
    let equal = DecimalNormalizer::new(9, 9)?;
    assert!(equal
        .slippage(Side::SellA, u64::MAX, 1, u64::MAX, 0)
        .is_err());
    Ok(())
}

#[test]
fn clock_and_rebuild() -> Result<()> {
    for (s, t, p, n, valid) in [
        (2, 22, 1, 31, true),
        (2, 23, 1, 31, false),
        (2, 1, 1, 1, false),
        (2, 2, 1, 32, false),
        (2, 2, 2, 1, false),
        (u64::MAX - 1, u64::MAX, 0, 30, true),
        (2, 2, i64::MIN, i64::MAX, false),
    ] {
        assert_eq!(StagingWindowPolicy::valid(s, t, p, n), valid);
    }
    let obs = Observation {
        slot: 100,
        price_e6: 5,
        conf_e6: 1,
        publish_time: 5,
    };
    let mut job = StagingJob {
        observation: obs,
        payload: 100,
        submitted: false,
    };
    for i in 0..25 {
        let current = Observation {
            slot: 100 + i * 20 / 24,
            ..obs
        };
        assert!(!StagingWindowPolicy::refresh(
            &mut job,
            current,
            35,
            |_| panic!()
        )?);
    }
    let fresh = Observation {
        slot: 121,
        publish_time: 30,
        ..obs
    };
    assert!(StagingWindowPolicy::refresh(&mut job, fresh, 35, |_| Err("failed".into())).is_err());
    assert_eq!(job.observation, obs);
    assert!(StagingWindowPolicy::refresh(&mut job, fresh, 35, |o| Ok(
        o.slot
    ))?);
    assert_eq!(job.payload, 121);
    job.submitted = true;
    assert!(StagingWindowPolicy::refresh(
        &mut job,
        Observation { slot: 142, ..fresh },
        35,
        |_| panic!()
    )
    .is_err());
    assert_eq!(job.observation, fresh);
    Ok(())
}

fn key(id: u8) -> Address {
    Address::new_from_array([id; 32])
}
fn put<const N: usize>(data: &mut [u8], off: usize, value: [u8; N]) {
    data[off..off + N].copy_from_slice(&value);
}
fn set(data: &mut [u8], off: usize, value: u64) {
    put(data, off, value.to_le_bytes());
}

fn account(s: &mut Snapshot, k: Address, owner: Address, size: usize, magic: usize) -> &mut [u8] {
    let mut data = vec![0; size];
    set(&mut data, 0, magic as u64);
    s.insert(
        k,
        Account {
            owner,
            lamports: 1,
            data,
        },
    );
    &mut s.get_mut(&k).unwrap().data
}

fn market() -> BatchNetResidualPlanner {
    BatchNetResidualPlanner {
        program: key(1),
        vault: key(2),
        pyth: key(3),
        decimals: DecimalNormalizer::new(9, 6).unwrap(),
    }
}

fn snapshot() -> Snapshot {
    let mut s = Snapshot::new();
    let m = market();
    let owner = Address::find_program_address(&[b"smash-va", m.vault.as_ref()], &m.program).0;
    let v = account(&mut s, m.vault, m.program, VAULT_DATA_LEN, MAGIC_VAULT_U64);
    put(v, V_OFF_AUTHORITY, owner.to_bytes());
    put(v, V_OFF_PYTH_FEED, [7; 32]);
    for (offset, k) in [
        (V_MINT_A, 4),
        (V_MINT_B, 5),
        (V_OFF_RESERVE_ATA, 6),
        (V_RESERVE_B, 7),
    ] {
        put(v, offset, [k; 32]);
    }
    set(v, V_OFF_POOL_BAL, 2000);
    set(v, V_OFF_POOL_BAL + 8, 2000);
    put(v, V_HISTORY, [8; 32]);
    for (i, d) in [(4, 9), (5, 6)] {
        let token = Address::new_from_array(TOKEN_PROGRAM);
        let mint = account(&mut s, key(i), token, 82, 0);
        mint[44] = d;
        mint[45] = 1;
        let r = account(&mut s, key(i + 2), token, SPL_TOKEN_DATA_LEN, 0);
        put(r, SPL_OFF_OWNER, owner.to_bytes());
        put(r, SPL_OFF_MINT, [i; 32]);
        r[SPL_OFF_STATE] = 1;
        set(r, SPL_OFF_AMOUNT, 2500);
    }
    let p = account(
        &mut s,
        m.pyth,
        PYTH_OWNER,
        PYTH_DATA_LEN,
        PYTH_DISCRIMINATOR,
    );
    p[PYTH_FEED - 1] = 1;
    put(p, PYTH_FEED, [7; 32]);
    set(p, PYTH_PRICE, 165_000_000);
    set(p, PYTH_CONF, 1);
    put(p, PYTH_EXP, (-6i32).to_le_bytes());
    set(p, PYTH_TIME, 100);
    s
}

/// Structural receipt fixture, with no claim of a verified proof.
fn stage(s: &mut Snapshot, id: u8, asset: u8, lots: u64) -> Result<Relay> {
    let m = market();
    let o = account(s, key(id), m.program, ORDER_DATA_LEN, MAGIC_ORDER_U64);
    set(o, O_OFF_STATUS, ORDER_STATUS_ACTIVE as u64);
    put(o, O_ID, [id; 32]);
    put(o, O_OFF_VAULT, m.vault.to_bytes());
    put(o, O_OFF_POLICY_ROOT, [9; 32]);
    put(o, O_ESCROW, [id + 1; 32]);
    let mut st = vec![0; SPLIFF_STATEMENT_BYTES];
    put(&mut st, 0, SPLIFF_PROOF_MAGIC_U32.to_le_bytes());
    st[4] = SPLIFF_PROOF_VERSION;
    st[S_ACTION] = 5;
    st[S_ASSET] = asset;
    put(
        &mut st,
        S_DOMAIN,
        sha(&[
            m.program.as_ref(),
            m.vault.as_ref(),
            key(id).as_ref(),
            &o[O_ESCROW..O_LAST_SLOT + 8],
            &sha(&[
                &[0x34],
                &(lots * 200).to_le_bytes(),
                &(lots * 33).to_le_bytes(),
                &[id + 4; 32],
            ]),
        ]),
    );
    for (off, val) in [
        (S_ANCHOR, 8),
        (S_NF0, id),
        (S_NF1, id + 1),
        (S_CM0, id + 2),
        (S_CM1, id + 3),
        (S_POLICY, 9),
    ] {
        put(&mut st, off, [val; 32]);
    }
    set(&mut st, S_PRICE, 165_000_000);
    set(&mut st, S_CONF, 1);
    set(&mut st, S_SLOT, 500);
    let mut proof = vec![0; PROOF_LEN];
    proof[..5].copy_from_slice(&st[..5]);
    let ph = sha(&[&proof]);
    let page = account(s, key(id + 2), m.program, SCRATCH_LEN, MAGIC_SCRATCH_U64);
    set(page, PAGE_SEALED, 2);
    put(page, PAGE_HASH, ph);
    put(page, 8, [id + 3; 32]);
    let rc = account(s, key(id + 1), m.program, RECEIPT_LEN, MAGIC_RECEIPT);
    set(rc, RC_CURSOR, SPLIFF_KAPPA as u64);
    set(rc, RC_STATUS, 2);
    put(rc, RC_DIGEST, sha(&[&st]));
    put(rc, RC_PROOF_HASH, ph);
    put(rc, RC_SCRATCH, [id + 2; 32]);
    rc[RC_STATEMENT..RC_TRANSCRIPT].copy_from_slice(&st);
    Relay::new(&st, proof)
}

fn ready(relay: &Relay, id: u8, n: u64) -> ReadyOrder<'_> {
    let (sold, received) = if relay.statement()[S_ASSET] == 0 {
        (200 * n, 33 * n)
    } else {
        (33 * n, 200 * n)
    };
    ReadyOrder {
        relay,
        order: key(id),
        payer: key(id + 3),
        scratch: key(id + 2),
        receipt: key(id + 1),
        sold,
        received,
        min_out: received,
        slip_bps: 0,
        lot_salt: [id + 4; 32],
    }
}

#[test]
fn partial_cross_and_single_sell_residual() -> Result<()> {
    let mut s = snapshot();
    let a = stage(&mut s, 20, 0, 5)?;
    let b = stage(&mut s, 30, 1, 2)?;
    let c = stage(&mut s, 40, 1, 1)?;
    let p = market().plan(
        &s,
        &[ready(&a, 20, 5), ready(&b, 30, 2), ready(&c, 40, 1)],
        520,
        130,
    )?;
    assert_eq!(
        p.crosses(),
        &[
            Cross {
                buyer: key(30),
                seller: key(20),
                amount_a: 400,
                amount_b: 66
            },
            Cross {
                buyer: key(40),
                seller: key(20),
                amount_a: 200,
                amount_b: 33
            }
        ]
    );
    let q = p.quote_request().unwrap();
    assert_eq!(
        q,
        QuoteRequest {
            side: Side::SellA,
            input_mint: key(4),
            output_mint: key(5),
            max_vault_debit: 400,
            min_vault_credit: 66
        }
    );
    let pre = p.balances(&s)?;
    assert!(q.verify_post_swap(pre, [2099, 9999]).is_err());
    assert!(q.verify_post_swap(pre, [2100, 2565]).is_err());
    assert_eq!(
        q.verify_post_swap(pre, [2500, 2570])?,
        SwapEffects {
            liabilities: [1600, 2066],
            unused_input: 400,
            surplus: 4
        }
    );
    let mut after = snapshot();
    set(
        &mut after.get_mut(&key(6)).unwrap().data,
        SPL_OFF_AMOUNT,
        2100,
    );
    set(
        &mut after.get_mut(&key(7)).unwrap().data,
        SPL_OFF_AMOUNT,
        2567,
    );
    assert!(p.verify_settlement(&s, &after).is_err());
    let v = &mut after.get_mut(&key(2)).unwrap().data;
    set(v, V_OFF_POOL_BAL, 1600);
    set(v, V_OFF_POOL_BAL + 8, 2066);
    assert_eq!(p.verify_settlement(&s, &after)?.surplus, 1);
    after.get_mut(&key(6)).unwrap().data[72] = 1;
    assert!(p.verify_settlement(&s, &after).is_err());
    Ok(())
}

#[test]
fn internal_only_and_buy_residual() -> Result<()> {
    let mut s = snapshot();
    let a = stage(&mut s, 20, 0, 1)?;
    let b = stage(&mut s, 30, 1, 1)?;
    let p = market().plan(&s, &[ready(&b, 30, 1), ready(&a, 20, 1)], 500, 100)?;
    assert_eq!(p.quote_request(), None);
    assert_eq!(p.verify_settlement(&s, &s)?.liabilities, [2000, 2000]);
    assert_eq!(
        p.settlement_instruction(None)?.instruction.program_id,
        key(1)
    );
    let b = stage(&mut s, 30, 1, 3)?;
    let p = market().plan(&s, &[ready(&b, 30, 3), ready(&a, 20, 1)], 500, 100)?;
    assert!(p.settlement_instruction(None).is_err());
    let q = p.quote_request().unwrap();
    assert_eq!(q.side, Side::BuyA);
    assert_eq!((q.max_vault_debit, q.min_vault_credit), (66, 400));
    assert_eq!(
        q.verify_post_swap(p.balances(&s)?, [2900, 2434])?
            .liabilities,
        [2400, 1934]
    );
    assert!(q
        .verify_post_swap(
            VaultBalances {
                reserves: [u64::MAX, 500],
                liabilities: [0, 400]
            },
            [u64::MAX, 500]
        )
        .is_err());
    Ok(())
}

#[test]
fn reject_replays_bad_receipts_and_nonintegral_orders() -> Result<()> {
    let mut s = snapshot();
    let a = stage(&mut s, 20, 0, 1)?;
    let row = || ready(&a, 20, 1);
    let m = market();
    for (slot, now) in [(499, 100), (521, 100), (500, 131), (500, 99)] {
        assert!(m.plan(&s, &[row()], slot, now).is_err());
    }
    assert!(m.plan(&s, &[row(), row()], 500, 100).is_err());
    for bad in [
        ready(&a, 20, 2),
        ReadyOrder {
            lot_salt: [0; 32],
            ..row()
        },
        ReadyOrder { sold: 201, ..row() },
        ReadyOrder {
            min_out: 34,
            ..row()
        },
        ReadyOrder {
            received: 32,
            ..row()
        },
        ReadyOrder {
            slip_bps: 10001,
            ..row()
        },
    ] {
        assert!(m.plan(&s, &[bad], 500, 100).is_err());
    }
    for (k, offset) in [
        (4, 44),
        (3, PYTH_FEED),
        (20, O_OFF_STATUS),
        (20, O_GENERATION),
        (20, O_ESCROW),
        (21, RC_STATUS),
        (21, RC_DIGEST),
        (21, RC_SCRATCH),
        (22, PAGE_HASH),
    ] {
        s.get_mut(&key(k)).unwrap().data[offset] ^= 1;
        assert!(m.plan(&s, &[row()], 500, 100).is_err());
        s.get_mut(&key(k)).unwrap().data[offset] ^= 1;
    }
    let spent = spent_address(m.program, m.vault, &a.nullifiers()[0]);
    account(
        &mut s,
        spent,
        m.program,
        NULLIFIER_DATA_LEN,
        MAGIC_NULLIFIER_U64,
    );
    assert!(m.plan(&s, &[row()], 500, 100).is_err());
    Ok(())
}

#[test]
fn route_binds_program_threshold_and_inner_privileges() -> Result<()> {
    let mut s = snapshot();
    let a = stage(&mut s, 20, 0, 1)?;
    let plan = market().plan(&s, &[ready(&a, 20, 1)], 500, 100)?;
    let q = plan.quote_request().unwrap();
    let program = Address::from_str_const("JUP6LkbZbjS1jKKwapdHNy74zcZ3tLUZoi5QNyVTaV4");
    let source = key(60);
    let auth = plan.swap_authority();
    let jup = |floor| JupiterQuoteRoute {
        input_mint: key(4),
        output_mint: key(5),
        in_amount: 200,
        other_amount_threshold: floor,
        swap: Instruction {
            program_id: program,
            accounts: vec![
                AccountMeta::new_readonly(auth, true),
                AccountMeta::new(source, false),
                AccountMeta::new(key(7), false),
            ],
            data: vec![8, 9],
        },
    };
    assert!(jup(32).bind(q).is_err());
    let mut wrong = jup(33);
    wrong.input_mint = key(8);
    assert!(wrong.bind(q).is_err());
    let route = jup(33).bind(q)?;
    let pre = plan.balances(&s)?;
    let better = jup(36).bind(q)?;
    assert!(better.verify_post_swap(q, pre, [2300, 2535]).is_err());
    assert_eq!(better.verify_post_swap(q, pre, [2300, 2536])?.surplus, 3);
    let mut fronted = route.clone();
    fronted.max_vault_debit = 0;
    assert!(fronted.verify_post_swap(q, pre, [2499, 2533]).is_err());
    assert_eq!(
        fronted.verify_post_swap(q, pre, [2500, 2533])?.unused_input,
        200
    );
    let build = |r: &ExternalDexRoute| {
        plan.settlement_instruction(Some(RouterCpi {
            route: r,
            source,
            expected_program: program,
        }))
    };
    let step = build(&route)?;
    assert_eq!(step.instruction.program_id, market().program);
    assert!(step.instruction.data.starts_with(b"SPLFDEX1"));
    assert!(step.instruction.data.ends_with(&[8, 9]));
    assert!(step
        .instruction
        .accounts
        .iter()
        .all(|a| !a.is_signer || a.pubkey == key(23)));
    for meta in [
        AccountMeta::new(key(2), false),
        AccountMeta::new(key(6), false),
        AccountMeta::new(key(7), false),
        AccountMeta::new(key(23), true),
        AccountMeta::new_readonly(key(88), true),
        AccountMeta::new(key(20), false),
    ] {
        let mut bad = route.clone();
        bad.accounts.push(meta);
        assert!(build(&bad).is_err());
    }
    let mut bad = route.clone();
    bad.program_id = key(12);
    assert!(build(&bad).is_err());
    bad = route.clone();
    bad.max_vault_debit += 1;
    assert!(build(&bad).is_err());
    bad = route.clone();
    bad.min_vault_credit -= 1;
    assert!(build(&bad).is_err());
    bad = route.clone();
    bad.data = vec![1; V1_PACKET_BYTES];
    assert!(build(&bad).is_err());
    Ok(())
}

#[test]
fn native_reserve_requires_synchronized_lamports() -> Result<()> {
    let mut s = snapshot();
    let mint = Address::from_str_const("So11111111111111111111111111111111111111112");
    let native = s.remove(&key(4)).unwrap();
    s.insert(mint, native);
    put(
        &mut s.get_mut(&key(2)).unwrap().data,
        V_MINT_A,
        mint.to_bytes(),
    );
    let reserve = &mut s.get_mut(&key(6)).unwrap().data;
    put(reserve, SPL_OFF_MINT, mint.to_bytes());
    put(reserve, 109, 1u32.to_le_bytes());
    set(reserve, 113, 2_039_280);
    let a = stage(&mut s, 20, 0, 1)?;
    let run = |s: &Snapshot| market().plan(s, &[ready(&a, 20, 1)], 500, 100);
    assert!(run(&s).is_err());
    s.get_mut(&key(6)).unwrap().lamports = 2_039_280 + 2500;
    let plan = run(&s)?;
    assert_eq!(plan.quote_request().unwrap().input_mint, mint);
    s.get_mut(&key(6)).unwrap().lamports += 1;
    assert!(run(&s).is_err());
    Ok(())
}
