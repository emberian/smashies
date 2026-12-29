// SPDX-License-Identifier: AGPL-3.0-only
mod support;
use litesvm::LiteSVM;
use smashies_keeper::{abi::*, crank::*, hex, pir_server::Epoch, sha, transport::*, Relay, Result};
use solana_account::Account as BankAccount;
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_signer::Signer;
use solana_system_interface::instruction::create_account;
use solana_transaction::versioned::VersionedTransaction;
use spl_token_interface::{id as token, instruction as spl};
use support::{root, Run};

struct Bank {
    vm: LiteSVM,
    payer: Keypair,
    scratch: Keypair,
    confirmed: Vec<Phase>,
    stop: Option<usize>,
    fees: u64,
}

impl ChainTransport for Bank {
    fn accounts(&mut self, keys: &[Address]) -> Result<Snapshot> {
        Ok(keys
            .iter()
            .filter_map(|&key| {
                self.vm.get_account(&key).map(|a| {
                    (
                        key,
                        Account {
                            owner: a.owner,
                            lamports: a.lamports,
                            data: a.data,
                        },
                    )
                })
            })
            .collect())
    }
    fn rent(&mut self, bytes: usize) -> Result<u64> {
        Ok(self.vm.minimum_balance_for_rent_exemption(bytes))
    }
    fn execute(&mut self, payer: Address, remaining: &[Step]) -> Result<Dispatch> {
        let step = &remaining[0];
        self.vm.expire_blockhash();
        let hash = self.vm.latest_blockhash();
        let msg = message(payer, step, hash)?;
        let mut signers = vec![&self.payer];
        if msg.header().num_required_signatures == 2 {
            signers.push(&self.scratch);
        }
        let tx = VersionedTransaction::try_new(msg, &signers)?;
        let mut wire = unsigned_packet(payer, step, hash)?;
        let size = wire.len();
        let signed = wincode::serialize(&tx)?;
        let end = size - 64 * signers.len();
        wire[end..].copy_from_slice(&signed[end..]);
        assert_eq!(wire, signed);
        let meta = self
            .vm
            .send_transaction(tx)
            .map_err(|e| format!("{:?} {:?} {:?}", step.phase, e.err, e.meta.logs))?;
        println!(
            "{:?} {size} bytes, {} CU",
            step.phase, meta.compute_units_consumed
        );
        assert!(meta.compute_units_consumed <= MAX_CU as u64);
        self.fees += meta.fee;
        self.confirmed.push(step.phase);
        // Lose the acknowledgment after the bank has committed, before a
        // caller could persist any local checkpoint.
        if self.stop == Some(self.confirmed.len()) {
            return Err("simulated crash".into());
        }
        Ok(Dispatch::ConfirmedFirst)
    }
}

fn setup_tx(vm: &mut LiteSVM, payer: &Keypair, keys: &[&Keypair], ixs: &[Instruction]) {
    use solana_message::{
        v1::{Message, TransactionConfig},
        VersionedMessage,
    };
    vm.expire_blockhash();
    let config = TransactionConfig::empty()
        .with_compute_unit_limit(MAX_CU as u32)
        .with_loaded_accounts_data_size_limit(LOADED_DATA_LIMIT);
    let msg = Message::try_compile_with_config(&payer.pubkey(), ixs, vm.latest_blockhash(), config)
        .unwrap();
    let mut signers = vec![payer];
    signers.extend_from_slice(keys);
    let tx = VersionedTransaction::try_new(VersionedMessage::V1(msg), &signers).unwrap();
    vm.send_transaction(tx).unwrap();
}

fn shared(vm: &mut LiteSVM, program: Address, payer: Address, kind: u8, payload: Vec<u8>) -> Key {
    let key = page_address(program, payer, kind);
    let mut data = vec![0; SCRATCH_HEADER_LEN];
    data[..8].copy_from_slice(&MAGIC_SCRATCH_U64.to_le_bytes());
    data[8..40].copy_from_slice(payer.as_ref());
    for i in [40, 44] {
        data[i..i + 4].copy_from_slice(&(payload.len() as u32).to_le_bytes());
    }
    data[PAGE_KIND] = kind;
    data[PAGE_SEALED] = 1;
    data[PAGE_HASH..].copy_from_slice(&sha(&[&payload]));
    data.extend(payload);
    vm.set_account(
        key,
        BankAccount {
            owner: program,
            lamports: vm.minimum_balance_for_rent_exemption(data.len()),
            data,
            ..Default::default()
        },
    )
    .unwrap();
    Key(key)
}

fn funded(run: &Run) -> (Bank, Route, Relay) {
    let mut vm = LiteSVM::new();
    let program = Address::new_from_array([83; 32]);
    vm.add_program_from_file(program, root().join("target/deploy/smashies.so"))
        .unwrap();
    let payer = Keypair::new_from_array([41; 32]);
    let p = payer.pubkey();
    vm.airdrop(&p, 100_000_000_000).unwrap();
    let vault = Keypair::new_from_array([42; 32]);
    let v = vault.pubkey();
    let auth = Address::find_program_address(&[b"smash-va", v.as_ref()], &program).0;
    let mut accounts = vec![
        AccountMeta::new(p, true),
        AccountMeta::new(v, true),
        AccountMeta::new_readonly(auth, false),
    ];
    let mut cash = Vec::new();
    for _ in 0..2 {
        let mint = Keypair::new();
        let wallet = Keypair::new();
        let reserve = Keypair::new();
        let (m, w, r) = (mint.pubkey(), wallet.pubkey(), reserve.pubkey());
        let alloc = |addr: &Address, n| {
            create_account(
                &p,
                addr,
                vm.minimum_balance_for_rent_exemption(n),
                n as u64,
                &token(),
            )
        };
        let ixs = [
            alloc(&m, 82),
            spl::initialize_mint2(&token(), &m, &p, None, 6).unwrap(),
            alloc(&w, SPL_TOKEN_DATA_LEN),
            spl::initialize_account3(&token(), &w, &m, &p).unwrap(),
            alloc(&r, SPL_TOKEN_DATA_LEN),
            spl::initialize_account3(&token(), &r, &m, &auth).unwrap(),
            spl::mint_to(&token(), &m, &w, &p, &[], 1_000_000).unwrap(),
        ];
        setup_tx(&mut vm, &payer, &[&mint, &wallet, &reserve], &ixs);
        accounts.extend([
            AccountMeta::new_readonly(m, false),
            AccountMeta::new_readonly(r, false),
        ]);
        cash.push(Venue::Cash {
            wallet: Key(w),
            reserve: Key(r),
            mint: Key(m),
        });
    }
    let alloc = create_account(
        &p,
        &v,
        vm.minimum_balance_for_rent_exemption(VAULT_DATA_LEN),
        VAULT_DATA_LEN as u64,
        &program,
    );
    setup_tx(
        &mut vm,
        &payer,
        &[&vault],
        &[
            alloc,
            Instruction {
                program_id: program,
                accounts,
                data: [&[IX_INIT_VAULT as u8][..], &[7; 32]].concat(),
            },
        ],
    );
    run.cli(&["emit-spliff-artifacts", "."]);
    let vk = shared(&mut vm, program, p, 1, run.read("spliff_vk.bin"));
    let cone = shared(&mut vm, program, p, 2, run.read("spliff_cone.bin"));
    let scratch = Keypair::new();
    let route = Route {
        program: Key(program),
        payer: Key(p),
        vault: Key(v),
        scratch: Key(scratch.pubkey()),
        vk,
        cone,
        signing_receipt: None,
        pyth: None,
        venue: cash.remove(0),
        payload: String::new(),
    };
    let domain = hex(&[program.as_ref(), v.as_ref(), p.as_ref()].concat());
    let anchor = Epoch::build(&[[0; 32]; 256]).unwrap().root();
    // Reuse only the public proof input. Every test still executes all 25
    // signed transactions on a new bank with fresh scratch and token keys.
    let fingerprint = sha(&[
        b"deposit 0 0 0",
        &run.cli_hash(),
        domain.as_bytes(),
        &anchor,
    ]);
    let cache = root()
        .join("target")
        .join(format!("keeper-deposit-{}.smashrelay", hex(&fingerprint)));
    let raw = match std::fs::read(&cache) {
        Ok(bytes) => bytes,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            println!(
                "{}",
                run.cli(&[
                    "fixture-spliff",
                    ".",
                    "deposit",
                    &domain,
                    &hex(&anchor),
                    "0",
                    "0",
                    "0"
                ])
            );
            run.cli(&[
                "export-proof-relay",
                "statement.bin",
                "proof.bin",
                "deposit.smashrelay",
            ]);
            let raw = run.read("deposit.smashrelay");
            std::fs::write(cache, &raw).unwrap();
            raw
        }
        Err(e) => panic!("{e}"),
    };
    let relay = Relay::parse(&raw).unwrap();
    (
        Bank {
            vm,
            payer,
            scratch,
            confirmed: Vec::new(),
            stop: None,
            fees: 0,
        },
        route,
        relay,
    )
}

#[test]
fn crash_resume_deposit() -> Result<()> {
    let run = Run::new();
    let (mut bank, route, relay) = funded(&run);
    let payer = route.payer.0;
    let initial = bank.vm.get_balance(&payer).unwrap();
    let expected = Crank::new(&route, &relay)?.initial_plan(bank.rent(SCRATCH_LEN)?)?;
    assert_eq!(expected.len(), 25);
    for (stop, phase) in [
        (6, Phase::WriteProof(4 * UPLOAD_CHUNK)),
        (16, Phase::Continue(20480)),
        (22, Phase::Terminal(2)),
    ] {
        bank.stop = Some(stop);
        let err = resume_crank(&mut bank, &Crank::new(&route, &relay)?).unwrap_err();
        assert_eq!(err.to_string(), "simulated crash");
        assert_eq!(bank.confirmed.last(), Some(&phase));
        let mut state = bank.accounts(&[route.scratch.0, route.receipt()])?;
        let job = Crank::new(&route, &relay)?;
        let abort = job.close_scratch(&state)?;
        assert_eq!(abort.instruction.data, [IX_ABORT as u8]);
        assert_eq!(
            abort.instruction.accounts.len(),
            if stop == 6 { 2 } else { 3 }
        );
        state.get_mut(&route.scratch.0).unwrap().data[SCRATCH_HEADER_LEN + 10] ^= 1;
        assert!(job.close_scratch(&state).is_err());
    }
    bank.stop = None;
    for _ in 0..2 {
        assert_eq!(
            resume_crank(&mut bank, &Crank::new(&route, &relay)?)?,
            Outcome::Spent
        );
    }
    assert_eq!(
        bank.confirmed,
        expected.iter().map(|s| s.phase).collect::<Vec<_>>()
    );
    for k in [route.receipt(), route.scratch.0] {
        assert!(bank.vm.get_account(&k).is_none());
    }
    let rents: u64 = route
        .spent(&relay)
        .iter()
        .map(|k| bank.vm.get_balance(k).unwrap())
        .sum();
    assert_eq!(
        bank.vm.get_balance(&payer).unwrap() + rents + bank.fees,
        initial
    );
    let read = |k, off: usize| {
        u64::from_le_bytes(
            bank.vm.get_account(&k).unwrap().data[off..off + 8]
                .try_into()
                .unwrap(),
        )
    };
    assert_eq!(read(route.vault.0, V_OFF_LEAF_COUNT), 2);
    if let Venue::Cash {
        wallet, reserve, ..
    } = route.venue
    {
        assert_eq!(read(wallet.0, SPL_OFF_AMOUNT), 0);
        assert_eq!(read(reserve.0, SPL_OFF_AMOUNT), 1_000_000);
    }
    let mut leaves = [[0; 32]; 256];
    leaves[0].copy_from_slice(&relay.statement()[S_CM0..S_CM1]);
    leaves[1].copy_from_slice(&relay.statement()[S_CM1..S_POLICY]);
    let vault = bank.vm.get_account(&route.vault.0).unwrap();
    assert_eq!(
        &vault.data[V_OFF_MERKLE_ROOT..V_OFF_LEAF_COUNT],
        &Epoch::build(&leaves)?.root()
    );
    Ok(())
}
