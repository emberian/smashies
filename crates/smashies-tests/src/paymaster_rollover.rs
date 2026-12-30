// SPDX-License-Identifier: AGPL-3.0-only
use super::*;

fn prove_with_leaves(
    h: &Harness,
    leaves: &[[u8; 32]],
    expected_anchor: &[u8; 32],
    q: &Request,
) -> Proof {
    h.prepare_at(q, leaves, expected_anchor).generate(q.action)
}

fn deposit_from_wallet(
    h: &mut Harness,
    depositor: &Keypair,
    depositor_ata: Address,
    asset: usize,
    amount: u64,
) -> usize {
    let idx = h.leaves.len();
    let proof = h.prove(Request {
        action: 1,
        asset: asset as u64,
        sold: amount,
        context: depositor.pubkey().to_bytes().to_vec(),
        ..Default::default()
    });
    h.verify(&proof, Some(depositor));
    let accounts = vec![
        sign(depositor.pubkey()),
        rw(h.v()),
        rw(h.receipt(depositor.pubkey())),
        rw(depositor_ata),
        rw(h.reserves[asset]),
        ro(h.mints[asset]),
        ro(h.auth),
        ro(token()),
        rw(h.page(depositor.pubkey(), 3)),
        rw(h.spent(&proof, S_NF0)),
        rw(h.spent(&proof, S_NF1)),
        ro(SYSTEM),
    ];
    h.ok(accounts, vec![(IX_SETTLE_BASE + 1) as u8], &[depositor]);
    h.remember(&proof, depositor.pubkey());
    idx
}

#[test]
fn zero_sol_virgin_wallet_paymaster_unboarding_and_refusals() {
    let mut h = Harness::connected();

    // 1. Alice has her own wallet and SPL token account (distinct from Harness payer,
    //    relayer, and virgin recipient).
    let alice = Keypair::new();
    h.bank
        .airdrop(&alice.pubkey(), 5 * LAMPORTS_PER_SOL)
        .unwrap();
    let alice_ata = h.token_account(h.mints[0], alice.pubkey(), 1_000);
    let deposit_idx = deposit_from_wallet(&mut h, &alice, alice_ata, 0, 1_000);
    assert_eq!(h.word(alice_ata, SPL_OFF_AMOUNT), 0);
    assert_eq!(h.word(h.reserves[0], SPL_OFF_AMOUNT), 1_000);
    assert_eq!(h.word(h.v(), V_OFF_POOL_BAL), 1_000);

    // 2. Mix via a shielded transfer before unboarding.
    let mix = h.prove(Request {
        action: 2,
        asset: 0,
        input: deposit_idx,
        before: 1_000,
        ..Default::default()
    });
    h.verify(&mix, Some(&alice));
    let mix_accounts = vec![
        sign(alice.pubkey()),
        rw(h.v()),
        rw(h.receipt(alice.pubkey())),
        rw(h.page(alice.pubkey(), 3)),
        rw(h.spent(&mix, S_NF0)),
        rw(h.spent(&mix, S_NF1)),
        ro(SYSTEM),
    ];
    h.ok(mix_accounts, vec![(IX_SETTLE_BASE + 2) as u8], &[&alice]);
    h.remember(&mix, alice.pubkey());
    let mixed_idx = h.leaves.len() - 2;

    // 3. Separate relayer (acct 0, paying SOL gas & fronting scratch/receipt/nullifier rent)
    //    and completely virgin recipient wallet (0 lamports, 0 signatures).
    let relayer = Keypair::new();
    h.bank
        .airdrop(&relayer.pubkey(), 5 * LAMPORTS_PER_SOL)
        .unwrap();
    let virgin_wallet = Keypair::new();
    assert_eq!(h.bank.get_balance(&virgin_wallet.pubkey()).unwrap_or(0), 0);

    let virgin_ata = h.token_account(h.mints[0], virgin_wallet.pubkey(), 0);
    let relayer_ata = h.token_account(h.mints[0], relayer.pubkey(), 0);
    let attacker_ata = h.token_account(h.mints[0], relayer.pubkey(), 0);

    let amount_out = 1_000u64;
    let relayer_fee = 15u64;
    let mut sponsored_ctx = Vec::with_capacity(72);
    sponsored_ctx.extend_from_slice(virgin_ata.as_ref());
    sponsored_ctx.extend_from_slice(relayer_ata.as_ref());
    sponsored_ctx.extend_from_slice(&relayer_fee.to_le_bytes());
    assert_eq!(sponsored_ctx.len(), 72);

    let unboard = h.prove(Request {
        action: 3,
        asset: 0,
        input: mixed_idx,
        before: amount_out,
        sold: amount_out,
        context: sponsored_ctx,
        ..Default::default()
    });

    // Relayer stages and verifies the SPLF proof on-chain; neither Alice nor virgin_wallet signs.
    h.verify(&unboard, Some(&relayer));

    let withdraw_opcode = (IX_SETTLE_BASE + 3) as u8;
    let mut honest_ix = vec![withdraw_opcode];
    honest_ix.extend_from_slice(&relayer_fee.to_le_bytes());
    assert_eq!(honest_ix.len(), 9);

    let honest_accounts = vec![
        sign(relayer.pubkey()),
        rw(h.v()),
        rw(h.receipt(relayer.pubkey())),
        rw(virgin_ata),
        rw(h.reserves[0]),
        ro(h.mints[0]),
        ro(h.auth),
        ro(token()),
        rw(h.page(relayer.pubkey(), 3)),
        rw(h.spent(&unboard, S_NF0)),
        rw(h.spent(&unboard, S_NF1)),
        ro(SYSTEM),
        rw(relayer_ata),
    ];

    // 4. Malicious relayer attempts to swap virgin_ata -> attacker_ata: fails closed with 208!
    let mut swapped_recipient = honest_accounts.clone();
    swapped_recipient[3] = rw(attacker_ata);
    h.reject(swapped_recipient, honest_ix.clone(), &[&relayer], 208);

    // 5. Malicious relayer attempts to bump relayerFee from 15 -> 16: fails closed with 208!
    let mut bumped_fee_ix = vec![withdraw_opcode];
    bumped_fee_ix.extend_from_slice(&16u64.to_le_bytes());
    h.reject(honest_accounts.clone(), bumped_fee_ix, &[&relayer], 208);

    // 6. Malicious relayer attempts to redirect fee ATA to attacker_ata: fails closed with 208!
    let mut swapped_fee = honest_accounts.clone();
    swapped_fee[12] = rw(attacker_ata);
    h.reject(swapped_fee, honest_ix.clone(), &[&relayer], 208);

    // 7. Honest serverless paymaster settlement succeeds with ONLY relayer signing
    //    (in a pure relayer-paid transaction, 0 signatures from Alice or virgin_wallet!).
    h.census.extend(honest_accounts.iter().map(|m| m.pubkey));
    let tx_ix = Instruction {
        program_id: h.program,
        accounts: honest_accounts,
        data: honest_ix,
    };
    submit(&mut h.bank, &relayer, &[], &[tx_ix]).unwrap();
    h.remember(&unboard, relayer.pubkey());

    assert_eq!(h.bank.get_balance(&virgin_wallet.pubkey()).unwrap_or(0), 0);
    assert_eq!(
        &h.data(virgin_ata)[SPL_OFF_OWNER..SPL_OFF_OWNER + 32],
        virgin_wallet.pubkey().as_ref()
    );
    assert_eq!(h.word(virgin_ata, SPL_OFF_AMOUNT), 985);
    assert_eq!(h.word(relayer_ata, SPL_OFF_AMOUNT), 15);
    assert_eq!(h.word(attacker_ata, SPL_OFF_AMOUNT), 0);
    assert_eq!(h.word(h.reserves[0], SPL_OFF_AMOUNT), 0);
    assert_eq!(h.word(h.v(), V_OFF_POOL_BAL), 0);
}

fn empty_tree_root() -> [u8; 32] {
    let mut node = [0u8; 32];
    for _ in 0..SPLIFF_TREE_DEPTH {
        let mut hash = Sha256::new();
        hash.update([0x11]);
        for _ in 0..4 {
            hash.update(node);
        }
        node = hash.finalize().into();
    }
    node
}

#[test]
fn permissionless_epoch_tree_rollover_and_historical_spend() {
    let mut h = Harness::connected();

    // 1. Deposit two real notes in Epoch 0 (`idx = 0` and `idx = 2`) so we can test
    //    both pre-rollover verified settlement and post-rollover proof generation.
    let idx0 = h.deposit(0, 600);
    let idx2 = h.deposit(0, 400);
    assert_eq!((idx0, idx2), (0, 2));
    assert_eq!(h.word(h.v(), V_OFF_LEAF_COUNT), 4);

    let epoch0_leaves = h.leaves.clone();
    let sealed_epoch0_root: [u8; 32] = h.data(h.v())[V_OFF_MERKLE_ROOT..V_OFF_MERKLE_ROOT + 32]
        .try_into()
        .unwrap();

    // Prove & verify withdrawal of `idx0` (600 tokens) against `sealed_epoch0_root`.
    let wd_pre = h.prove(Request {
        action: 3,
        asset: 0,
        input: idx0,
        before: 600,
        sold: 600,
        context: h.p().to_bytes().to_vec(),
        ..Default::default()
    });
    h.verify(&wd_pre, None);

    // Premature rollover before activeLeafCount reaches 4,294,967,296 must fail closed with 100.
    let (epoch0_pda, _) = Address::find_program_address(
        &[b"smash-ep", h.v().as_ref(), &0u64.to_le_bytes()],
        &h.program,
    );
    h.reject(
        vec![sign(h.p()), rw(h.v()), rw(epoch0_pda), ro(SYSTEM)],
        vec![IX_ROLLOVER_TREE as u8],
        &[],
        100,
    );

    // 2. Advance the Vault's active leaf count to full tree capacity `4,294,967,296`
    //    (matching `epoch0_leaves` padded with zero leaves to 4,294,967,296, whose 16-level
    //    4-ary Merkle root is `sealed_epoch0_root`).
    let mut vault_acct = h.bank.get_account(&h.v()).unwrap();
    vault_acct.data[V_OFF_LEAF_COUNT..V_OFF_LEAF_COUNT + 8]
        .copy_from_slice(&(SPLIFF_TREE_CAPACITY as u64).to_le_bytes());
    vault_acct.data[V_HISTORY..V_HISTORY + 32].copy_from_slice(&sealed_epoch0_root);
    h.bank.set_account(h.v(), vault_acct).unwrap();

    // 3. Before rollover, settling `wd_pre` fails closed with `106` (tree full)!
    let base_wd_accounts = h.accounts(&wd_pre);
    h.reject(
        base_wd_accounts.clone(),
        vec![(IX_SETTLE_BASE + 3) as u8],
        &[],
        106,
    );

    // Wrong PDA address on rollover fails closed with `115` (`ERR_INVALID_PDA_SEEDS`)!
    let (wrong_epoch_pda, _) = Address::find_program_address(
        &[b"smash-ep", h.v().as_ref(), &1u64.to_le_bytes()],
        &h.program,
    );
    h.reject(
        vec![sign(h.p()), rw(h.v()), rw(wrong_epoch_pda), ro(SYSTEM)],
        vec![IX_ROLLOVER_TREE as u8],
        &[],
        115,
    );

    // 4. Unprivileged third-party keeper executes permissionless `IX_ROLLOVER_TREE` (opcode 26).
    let keeper = Keypair::new();
    h.bank
        .airdrop(&keeper.pubkey(), 2 * LAMPORTS_PER_SOL)
        .unwrap();
    h.ok(
        vec![sign(keeper.pubkey()), rw(h.v()), rw(epoch0_pda), ro(SYSTEM)],
        vec![IX_ROLLOVER_TREE as u8],
        &[&keeper],
    );

    // Verify immutable `SPLFEPC1` `VaultEpochRoot(epoch = 0)` account contents!
    let ep_data = h.data(epoch0_pda);
    assert_eq!(ep_data.len(), EPOCH_ROOT_LEN);
    assert_eq!(h.word(epoch0_pda, 0), MAGIC_EPOCH_ROOT as u64);
    assert_eq!(&ep_data[E_VAULT..E_VAULT + 32], h.v().as_ref());
    assert_eq!(h.word(epoch0_pda, E_EPOCH), 0);
    assert_eq!(&ep_data[E_ROOT..E_ROOT + 32], &sealed_epoch0_root);

    // Verify Vault transitioned to Epoch 1 (`(1 << 34) | 0 = 17179869184`) with clean empty root!
    assert_eq!(h.word(h.v(), V_OFF_LEAF_COUNT), 1u64 << 34);
    let empty_root = empty_tree_root();
    assert_eq!(
        &h.data(h.v())[V_OFF_MERKLE_ROOT..V_OFF_MERKLE_ROOT + 32],
        &empty_root
    );
    assert_eq!(&h.data(h.v())[V_HISTORY..V_HISTORY + 32], &empty_root);
    assert!(h.data(h.v())[V_FRONTIER..V_HISTORY].iter().all(|b| *b == 0));

    // Immediate second rollover on empty Epoch 1 fails closed with `100`!
    h.reject(
        vec![
            sign(keeper.pubkey()),
            rw(h.v()),
            rw(wrong_epoch_pda),
            ro(SYSTEM),
        ],
        vec![IX_ROLLOVER_TREE as u8],
        &[&keeper],
        100,
    );

    // Reset harness active-epoch leaf mirror to Epoch 1 (`leaves = []`).
    h.leaves.clear();

    // 5. Without passing `VaultEpochRoot(0)`, settling `wd_pre` in Epoch 1 fails with `209`!
    h.reject(
        base_wd_accounts.clone(),
        vec![(IX_SETTLE_BASE + 3) as u8],
        &[],
        209,
    );

    // Cross-vault `SPLFEPC1` spoofing fails closed with `116` (`ERR_CROSS_VAULT_MISMATCH`)!
    let fake_ep = h.blank(EPOCH_ROOT_LEN);
    let mut fake_acct = h.bank.get_account(&fake_ep.pubkey()).unwrap();
    fake_acct.data[0..8].copy_from_slice(&(MAGIC_EPOCH_ROOT as u64).to_le_bytes());
    fake_acct.data[E_VAULT..E_VAULT + 32].copy_from_slice(&[0xAB; 32]);
    fake_acct.data[E_EPOCH..E_EPOCH + 8].copy_from_slice(&0u64.to_le_bytes());
    fake_acct.data[E_ROOT..E_ROOT + 32].copy_from_slice(&sealed_epoch0_root);
    h.bank.set_account(fake_ep.pubkey(), fake_acct).unwrap();
    let mut spoof_accounts = base_wd_accounts.clone();
    spoof_accounts.push(ro(fake_ep.pubkey()));
    h.reject(spoof_accounts, vec![(IX_SETTLE_BASE + 3) as u8], &[], 116);

    // 6. Appending read-only `VaultEpochRoot(0)` succeeds in Epoch 1 and advances Epoch 1 leaves `0 -> 2`!
    let wallet_before = h.word(h.wallets[0], SPL_OFF_AMOUNT);
    let mut epoch_wd_accounts = base_wd_accounts;
    epoch_wd_accounts.push(ro(epoch0_pda));
    h.ok(epoch_wd_accounts, vec![(IX_SETTLE_BASE + 3) as u8], &[]);
    h.remember(&wd_pre, h.p());
    assert_eq!(h.word(h.wallets[0], SPL_OFF_AMOUNT), wallet_before + 600);
    assert_eq!(h.word(h.v(), V_OFF_LEAF_COUNT), (1u64 << 34) | 2);
    assert_eq!(h.word(h.v(), V_OFF_POOL_BAL), 400);

    // 7. Even AFTER Epoch 1 has accumulated new settlements, a brand-new proof generated
    //    for the second Epoch-0 note (`idx2 = 2`, 400 tokens) unboards cleanly to a
    //    0-SOL virgin wallet via Serverless Paymaster + `VaultEpochRoot(0)`!
    let virgin = Keypair::new();
    let virgin_ata = h.token_account(h.mints[0], virgin.pubkey(), 0);
    let relayer = Keypair::new();
    h.bank
        .airdrop(&relayer.pubkey(), 3 * LAMPORTS_PER_SOL)
        .unwrap();
    let relayer_ata = h.token_account(h.mints[0], relayer.pubkey(), 0);
    let fee = 10u64;
    let mut ctx = Vec::with_capacity(72);
    ctx.extend_from_slice(virgin_ata.as_ref());
    ctx.extend_from_slice(relayer_ata.as_ref());
    ctx.extend_from_slice(&fee.to_le_bytes());

    let wd_post = prove_with_leaves(
        &h,
        &epoch0_leaves,
        &sealed_epoch0_root,
        &Request {
            action: 3,
            asset: 0,
            input: idx2,
            before: 400,
            sold: 400,
            context: ctx,
            ..Default::default()
        },
    );
    h.verify(&wd_post, Some(&relayer));
    let mut ix_data = vec![(IX_SETTLE_BASE + 3) as u8];
    ix_data.extend_from_slice(&fee.to_le_bytes());
    let combined_accounts = vec![
        sign(relayer.pubkey()),
        rw(h.v()),
        rw(h.receipt(relayer.pubkey())),
        rw(virgin_ata),
        rw(h.reserves[0]),
        ro(h.mints[0]),
        ro(h.auth),
        ro(token()),
        rw(h.page(relayer.pubkey(), 3)),
        rw(h.spent(&wd_post, S_NF0)),
        rw(h.spent(&wd_post, S_NF1)),
        ro(SYSTEM),
        rw(relayer_ata),
        ro(epoch0_pda),
    ];
    h.ok(combined_accounts, ix_data, &[&relayer]);
    h.remember(&wd_post, relayer.pubkey());

    assert_eq!(h.bank.get_balance(&virgin.pubkey()).unwrap_or(0), 0);
    assert_eq!(h.word(virgin_ata, SPL_OFF_AMOUNT), 390);
    assert_eq!(h.word(relayer_ata, SPL_OFF_AMOUNT), 10);
    assert_eq!(h.word(h.v(), V_OFF_LEAF_COUNT), (1u64 << 34) | 4);
    assert_eq!(h.word(h.v(), V_OFF_POOL_BAL), 0);
    assert_eq!(h.word(h.reserves[0], SPL_OFF_AMOUNT), 0);
}
