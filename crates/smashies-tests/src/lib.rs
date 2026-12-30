// SPDX-License-Identifier: AGPL-3.0-only
//! Integration tests for the Lean-emitted executable. No native processor.
#![cfg(test)]
use litesvm::{
    types::{FailedTransactionMetadata, TransactionMetadata},
    LiteSVM,
};
use sha2::{Digest, Sha256};
use solana_account::Account;
use solana_address::Address;
use solana_clock::Clock;
use solana_compute_budget::compute_budget_limits::MAX_LOADED_ACCOUNTS_DATA_SIZE_BYTES;
use solana_instruction::{AccountMeta, Instruction};
use solana_instruction_error::InstructionError;
use solana_keypair::Keypair;
use solana_message::{
    v1::{Message, TransactionConfig},
    VersionedMessage,
};
use solana_native_token::LAMPORTS_PER_SOL;
use solana_signer::Signer;
use solana_system_interface::{instruction::create_account, program::ID as SYSTEM};
use solana_transaction::versioned::VersionedTransaction;
use solana_transaction_error::TransactionError;
use spl_token_interface::{id as token, instruction as spl};
use std::{
    collections::{BTreeMap, BTreeSet},
    path::PathBuf,
    str::FromStr,
};

#[allow(dead_code)]
mod abi {
    include!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../target/deploy/abi.rs"
    ));
}
use abi::*;
use solana_system_interface::instruction::transfer;
use std::{fs, process::Command};

type TransactionResult = Result<TransactionMetadata, Box<FailedTransactionMetadata>>;

// Lake briefly unlinks the binary while relinking in a shared build.
// Only retry a missing executable. Never retry a failed command.
fn run_lean<T>(mut launch: impl FnMut() -> std::io::Result<T>) -> T {
    for _ in 0..30 {
        match launch() {
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                std::thread::sleep(std::time::Duration::from_millis(100))
            }
            result => return result.unwrap(),
        }
    }
    launch().expect("build the Lean tools with lake build")
}

fn workspace() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}
fn ro(a: Address) -> AccountMeta {
    AccountMeta::new_readonly(a, false)
}
fn rw(a: Address) -> AccountMeta {
    AccountMeta::new(a, false)
}
fn sign(a: Address) -> AccountMeta {
    AccountMeta::new(a, true)
}
fn submit(
    bank: &mut LiteSVM,
    payer: &Keypair,
    extra: &[&Keypair],
    ixs: &[Instruction],
) -> TransactionResult {
    bank.expire_blockhash();
    let config = TransactionConfig::empty()
        .with_compute_unit_limit(MAX_CU as u32)
        .with_loaded_accounts_data_size_limit(MAX_LOADED_ACCOUNTS_DATA_SIZE_BYTES.get());
    let msg =
        Message::try_compile_with_config(&payer.pubkey(), ixs, bank.latest_blockhash(), config)
            .unwrap();
    let mut keys = vec![payer];
    keys.extend_from_slice(extra);
    let tx = VersionedTransaction::try_new(VersionedMessage::V1(msg), &keys).unwrap();
    let size = wincode::serialize(&tx).unwrap().len();
    assert!(size <= V1_PACKET_BYTES, "{size} > v1 packet limit");
    let result = bank.send_transaction(tx).map_err(Box::new);
    let meta = match &result {
        Ok(meta) => meta,
        Err(e) => &e.meta,
    };
    assert!(meta.compute_units_consumed <= MAX_CU as u64);
    let ix = ixs.last().unwrap();
    let op = if ix.program_id == SYSTEM || ix.program_id == token() {
        if ix.program_id == SYSTEM
            && ix.data.len() == 52
            && ix.data[12..20] == (SCRATCH_LEN as u64).to_le_bytes()
        {
            "scratch-create".to_string()
        } else {
            "setup".to_string()
        }
    } else {
        match ix.data[0] {
            2 => format!("page-{}", ix.data[1]),
            5 if ix.data.len() == 1 => "adjoint".into(),
            n => format!("ix-{n}"),
        }
    };
    if op == "page-3" {
        assert!(size <= 4050, "proof upload is {size} bytes");
    }
    if matches!(op.as_str(), "adjoint" | "ix-5" | "ix-6") && result.is_ok() {
        assert!(
            meta.compute_units_consumed < 1_300_000,
            "{op}: {}",
            meta.compute_units_consumed
        );
    }
    println!(
        "MEASURE {op} {size} {} {}",
        meta.compute_units_consumed,
        if result.is_ok() { "ok" } else { "refuse" }
    );
    result
}

struct Harness {
    bank: LiteSVM,
    program: Address,
    payer: Keypair,
    vault: Keypair,
    auth: Address,
    leaves: Vec<[u8; 32]>,
    mints: [Address; 2],
    wallets: [Address; 2],
    reserves: [Address; 2],
    feed: Address,
    census: BTreeSet<Address>,
    scratches: BTreeMap<Address, Address>,
}

impl Harness {
    fn p(&self) -> Address {
        self.payer.pubkey()
    }
    fn v(&self) -> Address {
        self.vault.pubkey()
    }
    fn send(
        &mut self,
        accounts: Vec<AccountMeta>,
        data: Vec<u8>,
        extra: &[&Keypair],
    ) -> TransactionResult {
        let ix = Instruction {
            program_id: self.program,
            accounts,
            data,
        };
        if ix.data[0] > IX_SETTLE_BASE as u8 {
            self.checked_submit(extra, &[ix])
        } else {
            submit(&mut self.bank, &self.payer, extra, &[ix])
        }
    }

    // Send raw account states to Lean. The only diagnosis Rust makes here is
    // whether the Lean checker accepts the pair of actual account maps.
    fn checked_submit(&mut self, extra: &[&Keypair], ixs: &[Instruction]) -> TransactionResult {
        fn append_account(data: &mut Vec<u8>, account: Option<Account>) {
            let a = account.unwrap_or_default();
            data.extend(a.owner.as_ref());
            data.extend(a.lamports.to_le_bytes());
            data.push(a.executable as u8);
            data.extend((a.data.len() as u64).to_le_bytes());
            data.extend(a.data);
        }
        for ix in ixs.iter().filter(|ix| ix.program_id == self.program) {
            self.census.extend(ix.accounts.iter().map(|m| m.pubkey));
        }
        let before: Vec<_> = self
            .census
            .iter()
            .map(|k| (*k, self.bank.get_account(k)))
            .collect();
        let fill = ixs
            .iter()
            .find(|ix| {
                ix.program_id == self.program
                    && ix.data.first() == Some(&(IX_FILL_EXTERNAL_DEX as u8))
            })
            .map(|ix| {
                let side = self.data(ix.accounts[2].pubkey)[RC_STATEMENT + S_ASSET];
                let sold = u64::from_le_bytes(ix.data[9..17].try_into().unwrap());
                let received = u64::from_le_bytes(ix.data[17..25].try_into().unwrap());
                [side.to_string(), sold.to_string(), received.to_string()]
            });
        let result = submit(&mut self.bank, &self.payer, extra, ixs)?;
        let mut snapshot = Vec::new();
        for k in [self.program, self.v(), self.auth] {
            snapshot.extend(k.as_ref());
        }
        snapshot.extend((before.len() as u64).to_le_bytes());
        for (k, a) in before {
            snapshot.extend(k.as_ref());
            append_account(&mut snapshot, a);
            append_account(&mut snapshot, self.bank.get_account(&k));
        }
        let path = workspace()
            .join("target")
            .join(format!("turn-{}.bin", Keypair::new().pubkey()));
        fs::write(&path, snapshot).unwrap();
        let status = run_lean(|| {
            let mut checker = command("smashies-emit");
            if let Some(args) = &fill {
                checker.arg("check-fill").arg(&path).args(args);
            } else {
                checker.arg("check-turn").arg(&path);
            }
            checker.status()
        });
        assert!(
            status.success(),
            "Lean rejected snapshot {}",
            path.display()
        );
        fs::remove_file(path).unwrap();
        Ok(result)
    }
    fn ok(
        &mut self,
        accounts: Vec<AccountMeta>,
        data: Vec<u8>,
        extra: &[&Keypair],
    ) -> TransactionMetadata {
        self.send(accounts, data, extra).unwrap()
    }
    // Verify the exact program refusal, plus rollback of each non-payer account.
    fn reject(&mut self, accounts: Vec<AccountMeta>, data: Vec<u8>, extra: &[&Keypair], code: u32) {
        let before: Vec<_> = accounts
            .iter()
            .filter(|m| m.pubkey != self.p())
            .map(|m| (m.pubkey, self.bank.get_account(&m.pubkey)))
            .collect();
        let error = self.send(accounts, data, extra).unwrap_err();
        assert_eq!(
            error.err,
            TransactionError::InstructionError(0, InstructionError::Custom(code)),
            "{:?}",
            error.meta.logs
        );
        for (k, a) in before {
            assert_eq!(self.bank.get_account(&k), a);
        }
    }
    fn new() -> Self {
        Self::with_mints(false)
    }
    fn with_mints(wrapped_sol: bool) -> Self {
        Self::with_store(wrapped_sol, false)
    }
    fn with_store(wrapped_sol: bool, sharded: bool) -> Self {
        let mut bank = LiteSVM::new();
        let program = Address::new_unique();
        bank.add_program_from_file(program, workspace().join("target/deploy/smashies.so"))
            .unwrap();
        let payer = Keypair::new();
        bank.airdrop(&payer.pubkey(), 100 * LAMPORTS_PER_SOL)
            .unwrap();
        let vault = Keypair::new();
        let auth =
            Address::find_program_address(&[b"smash-va", vault.pubkey().as_ref()], &program).0;
        let mut h = Self {
            bank,
            program,
            payer,
            vault,
            auth,
            leaves: Vec::new(),
            mints: [SYSTEM; 2],
            wallets: [SYSTEM; 2],
            reserves: [SYSTEM; 2],
            feed: Address::new_unique(),
            census: BTreeSet::new(),
            scratches: BTreeMap::new(),
        };
        h.time(400_000_000, 1_800_000_000);
        h.update(2_000_000);
        for j in 0..2 {
            let mint = Keypair::new();
            let wallet = Keypair::new();
            let reserve = Keypair::new();
            let native = wrapped_sol && j == 0;
            let m = if native {
                spl_token_interface::native_mint::id()
            } else {
                mint.pubkey()
            };
            let w = wallet.pubkey();
            let r = reserve.pubkey();
            let mut ixs = Vec::new();
            let mut signers = vec![&wallet, &reserve];
            if native {
                if h.bank.get_account(&m).is_none() {
                    let mut data = vec![0; 82];
                    data[44] = 9;
                    data[45] = 1;
                    h.bank
                        .set_account(
                            m,
                            Account {
                                lamports: h.bank.minimum_balance_for_rent_exemption(82),
                                owner: token(),
                                data,
                                ..Account::default()
                            },
                        )
                        .unwrap();
                }
            } else {
                signers.push(&mint);
                ixs.extend([
                    h.alloc(&mint, 82, token()),
                    spl::initialize_mint2(&token(), &m, &h.p(), None, 6).unwrap(),
                ]);
            }
            ixs.extend([
                h.alloc(&wallet, SPL_TOKEN_DATA_LEN, token()),
                spl::initialize_account3(&token(), &w, &m, &h.p()).unwrap(),
                h.alloc(&reserve, SPL_TOKEN_DATA_LEN, token()),
                spl::initialize_account3(&token(), &r, &m, &h.auth).unwrap(),
            ]);
            if native {
                ixs.extend([
                    transfer(&h.p(), &w, 1_000_000),
                    spl::sync_native(&token(), &w).unwrap(),
                ]);
            } else {
                ixs.push(spl::mint_to(&token(), &m, &w, &h.p(), &[], 1_000_000).unwrap());
            }
            submit(&mut h.bank, &h.payer, &signers, &ixs).unwrap();
            h.mints[j] = m;
            h.wallets[j] = w;
            h.reserves[j] = r;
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
        let ixs = [
            h.alloc(&h.vault, VAULT_DATA_LEN, program),
            Instruction {
                program_id: program,
                accounts,
                data: [&[1][..], &[7; 32], if sharded { &[1] } else { &[] }].concat(),
            },
        ];
        h.checked_submit(&[&h.vault.insecure_clone()], &ixs)
            .unwrap();
        h
    }
    fn time(&mut self, slot: u64, t: i64) {
        let mut c: Clock = self.bank.get_sysvar();
        c.slot = slot;
        c.unix_timestamp = t;
        self.bank.set_sysvar(&c);
    }
    // The external Pyth publisher is simulated. All custody accounts use
    // System and Token instructions, including mint and reserve creation.
    fn update(&mut self, price: u64) {
        let c: Clock = self.bank.get_sysvar();
        let mut data = vec![0u8; PYTH_DATA_LEN];
        data[..8].copy_from_slice(&PYTH_DISCRIMINATOR.to_le_bytes());
        data[PYTH_FEED - 1] = 1;
        data[PYTH_FEED..PYTH_PRICE].fill(7);
        data[PYTH_PRICE..PYTH_CONF].copy_from_slice(&price.to_le_bytes());
        data[PYTH_CONF..PYTH_EXP].copy_from_slice(&100u64.to_le_bytes());
        data[PYTH_EXP..PYTH_TIME].copy_from_slice(&(-6i32).to_le_bytes());
        data[PYTH_TIME..PYTH_TIME + 8].copy_from_slice(&c.unix_timestamp.to_le_bytes());
        self.bank
            .set_account(
                self.feed,
                Account {
                    data,
                    lamports: self.bank.minimum_balance_for_rent_exemption(PYTH_DATA_LEN),
                    owner: Address::from_str("rec5EKMGg6MxZYaMdyBfgwp4d5rB9T1VQH5pJv5LtFJ")
                        .unwrap(),
                    ..Account::default()
                },
            )
            .unwrap();
    }
    fn alloc(&self, key: &Keypair, len: usize, owner: Address) -> Instruction {
        create_account(
            &self.p(),
            &key.pubkey(),
            self.bank.minimum_balance_for_rent_exemption(len),
            len as u64,
            &owner,
        )
    }
    fn blank(&mut self, len: usize) -> Keypair {
        let key = Keypair::new();
        let ix = self.alloc(&key, len, self.program);
        submit(&mut self.bank, &self.payer, &[&key], &[ix]).unwrap();
        key
    }
    fn data(&self, key: Address) -> Vec<u8> {
        self.bank.get_account(&key).unwrap().data
    }
    fn word(&self, key: Address, off: usize) -> u64 {
        u64::from_le_bytes(self.data(key)[off..off + 8].try_into().unwrap())
    }
    fn page(&self, payer: Address, kind: u8) -> Address {
        if kind == 3 {
            return self.scratches[&payer];
        }
        Address::find_program_address(&[b"spl-page", payer.as_ref(), &[kind]], &self.program).0
    }
    fn receipt(&self, payer: Address) -> Address {
        Address::find_program_address(
            &[b"spl-rcpt", payer.as_ref(), self.page(payer, 3).as_ref()],
            &self.program,
        )
        .0
    }
    fn prepare_page(
        &mut self,
        payer: Address,
        kind: u8,
        size: usize,
    ) -> (Address, usize, Option<Keypair>) {
        if kind == 3 {
            assert_eq!(size, PROOF_LEN);
            let key = self.blank(SCRATCH_LEN);
            self.scratches.insert(payer, key.pubkey());
            assert_eq!(self.data(key.pubkey()).len(), SCRATCH_LEN);
            return (key.pubkey(), SCRATCH_LEN, Some(key));
        }
        let page = self.page(payer, kind);
        let len = SCRATCH_HEADER_LEN + size;
        let rent = self.bank.minimum_balance_for_rent_exemption(len);
        submit(
            &mut self.bank,
            &self.payer,
            &[],
            &[transfer(&self.payer.pubkey(), &page, rent)],
        )
        .unwrap();
        (page, len, None)
    }
    fn upload(&mut self, kind: u8, bytes: &[u8], other: Option<&Keypair>) -> Address {
        let payer = other.map_or(self.p(), |k| k.pubkey());
        let extra = other.into_iter().collect::<Vec<_>>();
        let (page, len, scratch) = self.prepare_page(payer, kind, bytes.len());
        let write = |offset: usize, chunk: &[u8]| {
            let mut data = vec![IX_WRITE_PAGE as u8, kind];
            data.extend((offset as u32).to_le_bytes());
            data.extend((bytes.len() as u32).to_le_bytes());
            data.extend(chunk);
            Instruction {
                program_id: self.program,
                accounts: vec![
                    sign(payer),
                    if offset == 0 && scratch.is_some() {
                        sign(page)
                    } else {
                        rw(page)
                    },
                    ro(SYSTEM),
                ],
                data,
            }
        };
        let mut offset = 0;
        let mut packets = 0;
        while offset < bytes.len() {
            let mut keys = extra.clone();
            if let Some(key) = scratch.as_ref().filter(|_| offset == 0) {
                keys.push(key);
            }
            // Paired settlement adds a second payer and its signature.
            let chunk = match (other.is_some(), offset == 0) {
                (true, true) => 3600,
                (true, false) => 3695,
                (false, _) => 3700,
            };
            let end = (offset + chunk).min(bytes.len());
            submit(
                &mut self.bank,
                &self.payer,
                &keys,
                &[write(offset, &bytes[offset..end])],
            )
            .unwrap();
            offset = end;
            packets += 1;
        }
        if kind == 3 {
            assert_eq!(packets, 11);
        }
        let data = self.data(page);
        assert_eq!(data.len(), len);
        assert_eq!(
            &data[SCRATCH_HEADER_LEN..SCRATCH_HEADER_LEN + bytes.len()],
            bytes
        );
        page
    }
    fn artifacts(&mut self, tamper: bool) {
        let path = workspace()
            .join("target")
            .join(format!("spliff-{}", self.v()));
        let status = run_lean(|| {
            Command::new(workspace().join("lean/.lake/build/bin/smashies-cli"))
                .arg("emit-spliff-artifacts")
                .arg(&path)
                .status()
        });
        assert!(status.success());
        for (kind, name) in [(1, "spliff_vk.bin"), (2, "spliff_cone.bin")] {
            let mut b = fs::read(path.join(name)).unwrap();
            if tamper {
                b[15] ^= 1;
                let page = self.upload(kind, &b, None);
                let accounts = vec![sign(self.p()), rw(page)];
                self.reject(accounts.clone(), vec![IX_SEAL as u8], &[], 203);
                self.ok(accounts, vec![IX_ABORT as u8], &[]);
                b[15] ^= 1;
            }
            let page = self.upload(kind, &b, None);
            self.ok(vec![sign(self.p()), rw(page)], vec![IX_SEAL as u8], &[]);
            assert_eq!(
                &self.data(page)[PAGE_HASH..PAGE_HASH + 32],
                Sha256::digest(&b).as_slice()
            );
            fs::remove_file(path.join(name)).unwrap();
        }
        fs::remove_dir(path).unwrap();
    }
}

#[test]
fn artifact_pages_and_scratch() {
    let mut h = Harness::new();
    assert_eq!(SCRATCH_LEN, 42_664);
    assert_eq!((SCRATCH_LEN + 128) * 6960, 297_832_320);
    h.artifacts(true);
    let scratch = h.upload(3, &vec![0; PROOF_LEN], None);
    let accounts = vec![sign(h.p()), rw(scratch)];
    h.ok(accounts.clone(), vec![IX_SEAL as u8], &[]);
    h.reject(accounts.clone(), vec![IX_SEAL as u8], &[], 113);
    h.ok(accounts, vec![IX_ABORT as u8], &[]);
    assert!(h.bank.get_account(&scratch).is_none());
}

const START: u64 = 400_000_000;
const PRICE: u64 = 2_000_000;
#[derive(Default, Clone)]
struct Request {
    action: u64,
    asset: u64,
    kind: u64,
    branch: u64,
    before: u64,
    input: usize,
    sold: u64,
    received: u64,
    price: u64,
    locked: u64,
    context: Vec<u8>,
    second: bool,
}
struct Proof {
    dir: PathBuf,
    statement: Vec<u8>,
    bytes: Vec<u8>,
}
fn command(name: &str) -> Command {
    Command::new(workspace().join("lean/.lake/build/bin").join(name))
}
impl Proof {
    fn generate(mut self, action: u64) -> Self {
        assert!(self.invoke(true), "action {action} proof generation");
        assert!(self.invoke(false));
        self.bytes = fs::read(self.dir.join("proof.bin")).unwrap();
        assert_eq!(self.bytes.len(), PROOF_LEN);
        self
    }
    fn invoke(&self, prove: bool) -> bool {
        let output = run_lean(|| {
            if prove && std::env::var("SMASHIES_JS_PROVER").as_deref() == Ok("1") {
                return Command::new("node")
                    .arg(workspace().join("web/test/prove_node.mjs"))
                    .args(["witness.bin", "statement.bin", "proof.bin"])
                    .current_dir(&self.dir)
                    .output();
            }
            let mut c = command("smashies-cli");
            c.current_dir(&self.dir);
            if prove {
                c.args(["prove-spliff", "witness.bin", "statement.bin", "proof.bin"]);
            } else {
                c.args(["verify-spliff", "statement.bin", "proof.bin"]);
            }
            c.output()
        });
        if !output.status.success() {
            eprintln!("{}", String::from_utf8_lossy(&output.stderr));
        }
        output.status.success()
    }
}
impl Drop for Proof {
    fn drop(&mut self) {
        for file in [
            "witness.bin",
            "request.bin",
            "statement.bin",
            "proof.bin",
            "leaves.bin",
            "linear.bin",
            "matcher.bin",
            "operator.bin",
        ] {
            let _ = fs::remove_file(self.dir.join(file));
        }
        let _ = fs::remove_dir(&self.dir);
    }
}
impl Harness {
    fn connected() -> Self {
        let mut h = Self::new();
        h.artifacts(false);
        h
    }
    fn token_account(&mut self, mint: Address, owner: Address, amount: u64) -> Address {
        let account = Keypair::new();
        let key = account.pubkey();
        let mut ixs = vec![
            self.alloc(&account, SPL_TOKEN_DATA_LEN, token()),
            spl::initialize_account3(&token(), &key, &mint, &owner).unwrap(),
        ];
        if amount > 0 {
            ixs.push(spl::mint_to(&token(), &mint, &key, &self.p(), &[], amount).unwrap());
        }
        submit(&mut self.bank, &self.payer, &[&account], &ixs).unwrap();
        key
    }

    fn prepare(&self, q: &Request) -> Proof {
        let vault = self.data(self.v());
        self.prepare_at(
            q,
            &self.leaves,
            &vault[V_OFF_MERKLE_ROOT..V_OFF_MERKLE_ROOT + 32],
        )
    }
    // The spend path may come from a sealed epoch. New outputs still use
    // the current vault's leaf count when choosing their indices.
    fn prepare_at(&self, q: &Request, leaves: &[[u8; 32]], expected_anchor: &[u8]) -> Proof {
        let dir = workspace()
            .join("target")
            .join(format!("turn-proof-{}", Keypair::new().pubkey()));
        fs::create_dir(&dir).unwrap();
        let c: Clock = self.bank.get_sysvar();
        let mut req = Vec::new();
        for n in [
            q.action,
            q.asset,
            q.kind,
            q.branch,
            q.before,
            q.input as u64,
            q.sold,
            q.received,
            q.price,
            if q.price == 0 { 0 } else { c.slot },
            ((self.word(self.v(), V_OFF_LEAF_COUNT) >> 34) * SPLIFF_TREE_CAPACITY as u64)
                + self.leaves.len() as u64
                + if q.second { 2 } else { 0 },
            q.locked,
        ] {
            req.extend(n.to_le_bytes());
        }
        req.extend(self.program.as_ref());
        req.extend(self.v().as_ref());
        req.extend(&q.context);
        fs::write(dir.join("request.bin"), req).unwrap();
        fs::write(dir.join("leaves.bin"), leaves.concat()).unwrap();
        assert!(run_lean(|| command("smashies-emit")
            .arg("prepare-turn")
            .arg(&dir)
            .status())
        .success());
        let statement = fs::read(dir.join("statement.bin")).unwrap();
        assert_eq!(&statement[S_ANCHOR..S_ANCHOR + 32], expected_anchor);
        Proof {
            dir,
            statement,
            bytes: vec![],
        }
    }
    fn prove(&self, q: Request) -> Proof {
        self.prepare(&q).generate(q.action)
    }
    fn stage_accounts(&self, payer: Address, kind: u8) -> Vec<AccountMeta> {
        vec![
            sign(payer),
            rw(self.page(payer, 3)),
            ro(self.page(self.p(), kind)),
            rw(self.receipt(payer)),
        ]
    }
    fn seal_proof(&mut self, proof: &Proof, other: Option<&Keypair>) -> (Address, Vec<u8>) {
        let payer = other.map_or(self.p(), |k| k.pubkey());
        let extra = other.into_iter().collect::<Vec<_>>();
        let s = self.upload(3, &proof.bytes, other);
        self.ok(vec![sign(payer), rw(s)], vec![IX_SEAL as u8], &extra);
        let mut data = vec![IX_STAGE1 as u8];
        data.extend(&proof.statement);
        (s, data)
    }
    fn start_proof(&mut self, proof: &Proof, other: Option<&Keypair>, fail: Option<u32>) {
        let payer = other.map_or(self.p(), |k| k.pubkey());
        let extra = other.into_iter().collect::<Vec<_>>();
        let (s, data) = self.seal_proof(proof, other);
        let mut accounts = self.stage_accounts(payer, 2);
        accounts.push(ro(SYSTEM));
        if let Some(code) = fail {
            self.reject(accounts, data, &extra, code);
            self.ok(vec![sign(payer), rw(s)], vec![IX_ABORT as u8], &extra);
        } else {
            let m = self.ok(accounts, data, &extra);
            assert!(m.compute_units_consumed < 950000);
            assert_eq!(self.word(self.receipt(payer), RC_STATUS), 0);
        }
    }
    fn continue_proof(&mut self, other: Option<&Keypair>) {
        let payer = other.map_or(self.p(), |k| k.pubkey());
        let extra = other.into_iter().collect::<Vec<_>>();
        let rc = self.receipt(payer);
        let mut cursor = self.word(rc, RC_CURSOR);
        assert_eq!(cursor, 32768);
        while cursor != 0 {
            let m = self.ok(self.stage_accounts(payer, 2), vec![IX_STAGE1 as u8], &extra);
            assert!(m.compute_units_consumed <= 1_280_000);
            let next = self.word(rc, RC_CURSOR);
            assert_eq!(cursor - next, STAGE1_ROWS as u64);
            cursor = next;
        }
        assert_eq!(self.word(rc, RC_STATUS), 1);
    }
    // Stage 2 seals the operator digest before reusing the workspace.
    fn first_terminal(&mut self, proof: &Proof, other: Option<&Keypair>) {
        let payer = other.map_or(self.p(), |k| k.pubkey());
        let extra = other.into_iter().collect::<Vec<_>>();
        let rc = self.receipt(payer);
        let expected = &self.data(rc)[RC_LINEAR..RC_LINEAR + 32];
        let matcher = self.page(self.p(), 2);
        let scratch = self.data(self.page(payer, 3));
        let work = &scratch[SCRATCH_HEADER_LEN + PROOF_LEN..];
        fs::write(proof.dir.join("operator.bin"), work).unwrap();
        let data = self.data(matcher);
        if &data[PAGE_HASH..PAGE_HASH + 32] == expected {
            fs::write(proof.dir.join("matcher.bin"), &data[SCRATCH_HEADER_LEN..]).unwrap();
        }
        self.ok(self.stage_accounts(payer, 1), vec![IX_STAGE2 as u8], &extra);
        assert_eq!(self.word(rc, RC_CURSOR), 1);
        fs::write(
            proof.dir.join("linear.bin"),
            &self.data(rc)[RC_LINEAR..RC_LINEAR + 32],
        )
        .unwrap();
        assert!(run_lean(|| command("smashies-emit")
            .arg("check-adjoint")
            .arg(&proof.dir)
            .status())
        .success());
    }
    fn verify(&mut self, proof: &Proof, other: Option<&Keypair>) {
        self.start_proof(proof, other, None);
        self.continue_proof(other);
        self.first_terminal(proof, other);
        self.terminal(other);
    }
    fn terminal(&mut self, other: Option<&Keypair>) {
        let payer = other.map_or(self.p(), |k| k.pubkey());
        let extra = other.into_iter().collect::<Vec<_>>();
        for part in 1..STAGE2_PARTS {
            assert_eq!(
                self.word(self.receipt(payer), RC_CURSOR),
                (2 * part - 1) as u64
            );
            assert_eq!(self.word(self.receipt(payer), RC_STATUS), 1);
            self.ok(self.stage_accounts(payer, 1), vec![IX_STAGE2 as u8], &extra);
        }
        assert_eq!(self.word(self.receipt(payer), RC_STATUS), 2);
        assert_eq!(self.word(self.receipt(payer), RC_CURSOR), 7);
    }
    fn spent(&self, p: &Proof, off: usize) -> Address {
        Address::find_program_address(
            &[b"spent", self.v().as_ref(), &p.statement[off..off + 32]],
            &self.program,
        )
        .0
    }
    fn accounts(&self, p: &Proof) -> Vec<AccountMeta> {
        let mut a = vec![sign(self.p()), rw(self.v()), rw(self.receipt(self.p()))];
        if matches!(p.statement[S_ACTION], 1 | 3) {
            let i = p.statement[S_ASSET] as usize;
            a.extend([
                rw(self.wallets[i]),
                rw(self.reserves[i]),
                ro(self.mints[i]),
                ro(self.auth),
                ro(token()),
            ]);
        }
        a.extend([
            rw(self.page(self.p(), 3)),
            rw(self.spent(p, S_NF0)),
            rw(self.spent(p, S_NF1)),
            ro(SYSTEM),
        ]);
        a
    }
    fn remember(&mut self, proof: &Proof, payer: Address) {
        for k in [S_NF0, S_NF1] {
            let key = self.spent(proof, k);
            assert_eq!(self.word(key, N_OFF_SPENT), 1);
            assert_eq!(
                &self.data(key)[N_OFF_NULLIFIER..],
                &proof.statement[k..k + 32]
            );
        }
        assert!(self.bank.get_account(&self.page(payer, 3)).is_none());
        assert!(self.bank.get_account(&self.receipt(payer)).is_none());
        for k in [S_CM0, S_CM1] {
            self.leaves
                .push(proof.statement[k..k + 32].try_into().unwrap());
        }
    }
    fn settle(&mut self, p: &Proof, more: &[AccountMeta], payload: &[u8], extra: &[&Keypair]) {
        let mut accounts = self.accounts(p);
        accounts.extend_from_slice(more);
        let mut data = vec![if p.statement[S_ACTION] as usize == ACT_CROSS_MINI_PROP {
            IX_CROSS_MINI_PROP as u8
        } else {
            p.statement[S_ACTION] + IX_SETTLE_BASE as u8
        }];
        data.extend(payload);
        let balance = |bank: &LiteSVM| {
            accounts
                .iter()
                .map(|m| bank.get_balance(&m.pubkey).unwrap_or(0))
                .sum::<u64>()
        };
        let before = balance(&self.bank);
        let refund = |payer: Address| {
            [payer, self.page(payer, 3), self.receipt(payer)]
                .iter()
                .map(|k| self.bank.get_balance(k).unwrap())
                .sum::<u64>()
        };
        let cross = p.statement[S_ACTION] == 7;
        let payer_after_refund = refund(self.p());
        let second = cross.then(|| (more[2].pubkey, refund(more[2].pubkey)));
        let m = self.ok(accounts.clone(), data, extra);
        assert_eq!(balance(&self.bank) + m.fee, before);
        // The first payer funds all newly created nullifier PDAs. Each
        // signer receives the full lamports of its own scratch and receipt.
        let mut rents = self.bank.get_balance(&self.spent(p, S_NF0)).unwrap()
            + self.bank.get_balance(&self.spent(p, S_NF1)).unwrap();
        if let Some((payer, expected)) = second {
            assert_eq!(self.bank.get_balance(&payer), Some(expected));
            rents += self.bank.get_balance(&more[5].pubkey).unwrap()
                + self.bank.get_balance(&more[6].pubkey).unwrap();
        }
        assert_eq!(
            self.bank.get_balance(&self.p()).unwrap() + m.fee + rents,
            payer_after_refund
        );
        self.remember(p, self.p());
        if p.statement[S_ACTION] != 7 {
            self.check_root();
        }
    }
    fn check_root(&self) {
        let n = self.leaves.len();
        assert_eq!(self.word(self.v(), V_OFF_LEAF_COUNT), n as u64);
        let vault = self.data(self.v());
        let slot = V_HISTORY + 32 * ((n / 2) % 64);
        assert_eq!(
            &vault[slot..slot + 32],
            &vault[V_OFF_MERKLE_ROOT..V_OFF_MERKLE_ROOT + 32]
        );
        let mut nodes = self.leaves.clone();
        let mut empty = [0u8; 32];
        let parent = |q: &[[u8; 32]]| -> [u8; 32] {
            let mut hash = Sha256::new();
            hash.update([0x11]);
            for leaf in q {
                hash.update(leaf);
            }
            hash.finalize().into()
        };
        for _ in 0..SPLIFF_TREE_DEPTH {
            nodes.resize(nodes.len().div_ceil(4) * 4, empty);
            nodes = nodes.chunks(4).map(parent).collect();
            empty = parent(&[empty; 4]);
        }
        assert_eq!(nodes[0], vault[slot..slot + 32]);
    }
    fn deposit(&mut self, asset: u64, amount: u64) -> usize {
        let i = self.leaves.len();
        let p = self.prove(Request {
            action: 1,
            asset,
            sold: amount,
            context: self.p().to_bytes().to_vec(),
            ..Default::default()
        });
        self.verify(&p, None);
        self.settle(&p, &[], &[], &[]);
        i
    }
}

#[test]
fn shielded_cash_and_refusals() {
    let mut h = Harness::connected();
    let ix = h.deposit(0, 100);
    assert_eq!(h.word(h.reserves[0], SPL_OFF_AMOUNT), 100);
    let mut proof = h.prove(Request {
        action: 2,
        input: ix,
        before: 100,
        ..Default::default()
    });
    for i in [
        4, 7, 8, WIRE_ROUNDS, WIRE_U3, WIRE_OUTER, WIRE_POST, WIRE_POST + 24, WIRE_POST + 48,
    ] {
        proof.bytes[i] ^= 1;
        h.start_proof(&proof, None, Some(202));
        proof.bytes[i] ^= 1;
    }
    // A packed 31-bit all-ones word is outside the field.
    let root_word = proof.bytes[8..12].to_vec();
    proof.bytes[8..12].fill(0xff);
    h.start_proof(&proof, None, Some(201));
    proof.bytes[8..12].copy_from_slice(&root_word);

    // A changed seed must fail when the rank digest and ring projection are hashed.
    proof.bytes[WIRE_CHALLENGE] ^= 1;
    h.start_proof(&proof, None, None);
    h.continue_proof(None);
    h.first_terminal(&proof, None);
    for _ in 2..STAGE2_PARTS {
        h.ok(h.stage_accounts(h.p(), 1), vec![IX_STAGE2 as u8], &[]);
    }
    h.reject(h.accounts(&proof), vec![8], &[], 207);
    h.reject(h.stage_accounts(h.p(), 1), vec![IX_STAGE2 as u8], &[], 202);
    h.abort_verified();
    proof.bytes[WIRE_CHALLENGE] ^= 1;

    let backup = proof.bytes[WIRE_RESPONSE..WIRE_RESPONSE + 3].to_vec();
    proof.bytes[WIRE_RESPONSE..WIRE_RESPONSE + 3].copy_from_slice(&[0xff, 0xff, 0x1f]);
    h.start_proof(&proof, None, None);
    h.continue_proof(None);
    h.reject(h.stage_accounts(h.p(), 1), vec![6], &[], 204);
    h.ok(
        vec![sign(h.p()), rw(h.page(h.p(), 3)), rw(h.receipt(h.p()))],
        vec![4],
        &[],
    );
    proof.bytes[WIRE_RESPONSE..WIRE_RESPONSE + 3].copy_from_slice(&backup);
    h.start_proof(&proof, None, None);
    h.reject(h.accounts(&proof), vec![8], &[], 207);
    h.reject(h.stage_accounts(h.p(), 1), vec![6], &[], 207);
    h.continue_proof(None);
    let accounts = h.accounts(&proof);
    h.reject(accounts.clone(), vec![8], &[], 207);
    h.first_terminal(&proof, None);
    h.terminal(None);
    let mut dup = accounts.clone();
    dup[5] = dup[4].clone();
    h.reject(dup, vec![8], &[], 109);
    h.settle(&proof, &[], &[], &[]);
    assert_eq!(h.word(h.v(), V_OFF_POOL_BAL), 100);
    assert_eq!(h.word(h.reserves[0], SPL_OFF_AMOUNT), 100);
    h.verify(&proof, None);
    h.reject(h.accounts(&proof), vec![8], &[], 113);
    h.ok(
        vec![sign(h.p()), rw(h.page(h.p(), 3)), rw(h.receipt(h.p()))],
        vec![4],
        &[],
    );
    let wd = h.prove(Request {
        action: 3,
        before: 100,
        input: 2,
        sold: 100,
        context: h.p().to_bytes().to_vec(),
        ..Default::default()
    });
    h.verify(&wd, None);
    h.settle(&wd, &[], &[], &[]);
    assert_eq!(h.word(h.v(), V_OFF_POOL_BAL), 0);
    assert_eq!(h.word(h.reserves[0], SPL_OFF_AMOUNT), 0);
    assert_eq!(h.word(h.wallets[0], SPL_OFF_AMOUNT), 1_000_000);
}

struct Order {
    key: Address,
    input: usize,
    asset: u64,
    kind: u64,
    locked: u64,
}
impl Harness {
    fn create(&mut self, asset: u64, kind: u64, locked: u64) -> Order {
        let input = self.deposit(asset, locked);
        let key = self.blank(ORDER_DATA_LEN);
        let p = self.prove(Request {
            action: 4,
            input,
            asset,
            kind,
            before: locked,
            locked,
            context: key.pubkey().to_bytes().to_vec(),
            ..Default::default()
        });
        self.verify(&p, None);
        self.settle(&p, &[sign(key.pubkey())], &[], &[&key]);
        let data = self.data(key.pubkey());
        assert_eq!(data.len(), 256);
        assert_eq!(
            &data[O_ESCROW..O_ESCROW + 32],
            &p.statement[S_CM1..S_CM1 + 32]
        );
        assert_eq!(
            &data[O_OFF_POLICY_ROOT..O_OFF_POLICY_ROOT + 32],
            &p.statement[S_POLICY..S_POLICY + 32]
        );
        assert!(data[O_LAST_SLOT + 8..].iter().all(|b| *b == 0));
        Order {
            key: key.pubkey(),
            input: self.leaves.len() - 1,
            asset,
            kind,
            locked,
        }
    }
    fn leg(&self, o: &Order, action: u64, branch: u64) -> Request {
        let data = self.data(o.key);
        let generation = self.word(o.key, O_GENERATION);
        let before = o.locked - generation * 10;
        let sold = if action == 6 {
            0
        } else if o.kind == 2 {
            10
        } else {
            before
        };
        let mut context = o.key.to_bytes().to_vec();
        context.extend(&data[O_ESCROW..O_LAST_SLOT + 8]);
        Request {
            action,
            asset: o.asset,
            kind: o.kind,
            branch,
            before,
            input: o.input,
            sold,
            received: if o.asset == 0 { sold * 2 } else { sold / 2 },
            price: if action == 6 { 0 } else { PRICE },
            locked: o.locked,
            context,
            second: false,
        }
    }
    fn abort_verified(&mut self) {
        self.ok(
            vec![
                sign(self.p()),
                rw(self.page(self.p(), 3)),
                rw(self.receipt(self.p())),
            ],
            vec![IX_ABORT as u8],
            &[],
        );
    }
}

fn pool_state(vault_key: Address, x: u64, y: u64) -> [u8; 32] {
    Sha256::digest(
        [
            &[0x35][..],
            &x.to_le_bytes(),
            &y.to_le_bytes(),
            &vault_key.to_bytes(),
        ]
        .concat(),
    )
    .into()
}

struct FillPool {
    key: Address,
    balances: [u64; 2],
}

impl FillPool {
    fn funded(h: &mut Harness) -> Self {
        let key = h.blank(POOL_LEN);
        let [x, y] = [100, 400];
        let input = h.deposit(0, x);
        assert_eq!(h.deposit(1, y), input + 2);
        let initial = pool_state(h.v(), x, y);
        let funding = h.prove(Request {
            action: 8,
            input,
            before: x,
            sold: x,
            received: y,
            context: [key.pubkey().as_ref(), &[0; 32], &initial, &[0; 8]].concat(),
            ..Default::default()
        });
        h.verify(&funding, None);
        h.settle(&funding, &[sign(key.pubkey())], &initial, &[&key]);
        Self {
            key: key.pubkey(),
            balances: [x, y],
        }
    }

    fn request(&self, h: &Harness, order: &Order, branch: u64) -> Request {
        let mut q = h.leg(order, 5, branch);
        let [x, y] = self.balances;
        let old = pool_state(h.v(), x, y);
        assert_eq!(&h.data(self.key)[VENUE_STATE..], &old);
        let mut next = self.balances;
        let i = order.asset as usize;
        next[i] += q.sold;
        next[1 - i] -= q.received;
        q.context.extend(self.key.as_ref());
        q.context.extend(old);
        q.context.extend(pool_state(h.v(), next[0], next[1]));
        q.context.extend(x.to_le_bytes());
        q.context.extend(y.to_le_bytes());
        q
    }

    fn apply(&mut self, h: &mut Harness, order: &Order, p: &Proof) {
        let q = h.leg(order, 5, p.statement[S_BRANCH] as u64);
        let i = order.asset as usize;
        let [x, y] = self.balances;
        self.balances[i] += q.sold;
        self.balances[1 - i] -= q.received;
        let [a, b] = self.balances;
        assert!(a as u128 * b as u128 >= x as u128 * y as u128);
        assert_eq!(&p.statement[S_IN..S_OUT + 8], &[0; 16]);
        let next = pool_state(h.v(), a, b);
        let before = h.reserves.map(|k| h.data(k));
        h.settle(p, &[rw(order.key), ro(h.feed), rw(self.key)], &next, &[]);
        assert_eq!(&h.data(self.key)[VENUE_STATE..], &next);
        assert_eq!(h.reserves.map(|k| h.data(k)), before);
    }
}

#[test]
fn limit_oracle_oco_and_dca() {
    let mut h = Harness::connected();
    let mut pool = FillPool::funded(&mut h);
    let limit = h.create(0, 0, 10);
    let leg = pool.request(&h, &limit, 0);
    let mut data = vec![(IX_SETTLE_BASE + 5) as u8];
    data.extend(&leg.context[144..176]);
    let wrong = h.prepare(&Request {
        price: 1_100_000,
        ..leg.clone()
    });
    assert!(!wrong.invoke(true));
    assert!(!wrong.dir.join("proof.bin").exists());
    let p = h.prove(leg);
    h.verify(&p, None);
    let mut accounts = h.accounts(&p);
    accounts.extend([rw(limit.key), ro(h.feed), rw(pool.key)]);
    let mut unchanged = vec![data[0]];
    unchanged.extend(&h.data(pool.key)[VENUE_STATE..]);
    h.reject(accounts.clone(), unchanged, &[], 208);
    let mut stale = data.clone();
    stale[1] ^= 1;
    h.reject(accounts.clone(), stale, &[], 208);
    let mut wrong_pool = accounts.clone();
    wrong_pool[9] = rw(h.blank(POOL_LEN).pubkey());
    h.reject(wrong_pool, data.clone(), &[], 114);
    h.time(START, 1_800_000_031);
    h.reject(accounts.clone(), data.clone(), &[], 101);
    h.update(1_100_000);
    h.reject(accounts, data, &[], 101);
    h.update(PRICE);
    // -8 exponent, conservative confidence rounding to a full micro-unit.
    let mut oracle = h.bank.get_account(&h.feed).unwrap();
    oracle.data[PYTH_PRICE..PYTH_CONF].copy_from_slice(&(PRICE * 100 + 1).to_le_bytes());
    oracle.data[PYTH_CONF..PYTH_EXP].copy_from_slice(&9999u64.to_le_bytes());
    oracle.data[PYTH_EXP..PYTH_TIME].copy_from_slice(&(-8i32).to_le_bytes());
    h.bank.set_account(h.feed, oracle).unwrap();
    pool.apply(&mut h, &limit, &p);
    assert_eq!(h.word(limit.key, O_OFF_STATUS), ORDER_STATUS_SMASHED as u64);

    let oco = h.create(0, 1, 10);
    let first = h.prove(pool.request(&h, &oco, 1));
    let cancel = h.prove(h.leg(&oco, 6, 0));
    let second = h.prove(pool.request(&h, &oco, 0));
    for proof in [&first, &second, &cancel] {
        assert_eq!(h.spent(proof, S_NF0), h.spent(&first, S_NF0));
        h.verify(proof, None);
        let mut more = vec![rw(oco.key)];
        let act = proof.statement[S_ACTION];
        if act == 5 {
            more.extend([ro(h.feed), rw(pool.key)]);
        }
        if proof.statement[S_BRANCH] == 1 {
            pool.apply(&mut h, &oco, proof);
        } else {
            let mut a = h.accounts(proof);
            a.extend(more);
            let mut payload = vec![6 + act];
            if act == 5 {
                payload.extend([0xa5; 32]);
            }
            h.reject(a, payload, &[], 102);
            h.abort_verified();
        }
    }
    assert_eq!(h.word(oco.key, O_GENERATION), 1);
    let mut dca = h.create(0, 2, 30);
    for i in 0..2 {
        h.time(START + 5 * i, 1_800_000_031 + 5 * i as i64);
        let p = h.prove(pool.request(&h, &dca, 128));
        h.verify(&p, None);
        pool.apply(&mut h, &dca, &p);
        assert_eq!(h.word(dca.key, O_GENERATION), i + 1);
        assert_eq!(h.word(dca.key, O_LAST_SLOT), START + 5 * i);
        assert_eq!(h.word(dca.key, O_OFF_STATUS), ORDER_STATUS_ACTIVE as u64);
        dca.input = h.leaves.len() - 1;
        assert_eq!(
            &h.data(dca.key)[O_ESCROW..O_ESCROW + 32],
            &h.leaves[dca.input]
        );
    }
    let p = h.prove(h.leg(&dca, 6, 0));
    h.verify(&p, None);
    h.settle(&p, &[rw(dca.key)], &[], &[]);
    assert_eq!(h.word(dca.key, O_OFF_STATUS), ORDER_STATUS_CANCELLED as u64);
    assert_eq!(h.word(dca.key, O_GENERATION), 3);
}

#[test]
fn dark_cross() {
    let mut h = Harness::connected();
    let a = h.create(0, 0, 10);
    let b = h.create(1, 0, 20);
    let salt: [u8; 32] =
        Sha256::digest([&[0xa3][..], h.program.as_ref(), h.v().as_ref()].concat()).into();
    let lot: [u8; 32] = Sha256::digest(
        [
            &[0x34][..],
            &10u64.to_le_bytes(),
            &20u64.to_le_bytes(),
            &salt,
        ]
        .concat(),
    )
    .into();
    let leg = |o: &Order, second| {
        let mut req = h.leg(o, 7, 0);
        req.context.extend(lot);
        req.second = second;
        h.prove(req)
    };
    let x = leg(&a, false);
    let y = leg(&b, true);
    let other = Keypair::new();
    h.bank
        .airdrop(&other.pubkey(), 2 * LAMPORTS_PER_SOL)
        .unwrap();
    h.verify(&x, None);
    h.verify(&y, Some(&other));
    let before = h.reserves.map(|k| h.data(k));
    let more = [
        rw(a.key),
        ro(h.feed),
        sign(other.pubkey()),
        rw(h.receipt(other.pubkey())),
        rw(h.page(other.pubkey(), 3)),
        rw(h.spent(&y, S_NF0)),
        rw(h.spent(&y, S_NF1)),
        rw(b.key),
    ];
    let mut accounts = h.accounts(&x);
    accounts.extend_from_slice(&more);
    let mut bad = vec![13];
    bad.extend([9; 32]);
    h.reject(accounts, bad, &[&other], 208);
    h.settle(&x, &more, &lot, &[&other]);
    h.remember(&y, other.pubkey());
    h.check_root();
    assert_eq!(before, h.reserves.map(|k| h.data(k)));
    for key in [a.key, b.key] {
        assert_eq!(h.word(key, O_OFF_STATUS), ORDER_STATUS_SMASHED as u64);
    }
}

#[test]
fn amm_and_partition() {
    let mut h = Harness::connected();
    let pool = h.blank(POOL_LEN);
    let first = h.deposit(0, 100);
    assert_eq!(h.deposit(1, 220), first + 2);
    let vault_key = h.v();
    let state = |x, y| pool_state(vault_key, x, y);
    let genesis = state(100, 220);
    let next = state(110, 200);
    let ctx = |k: Address, old: [u8; 32], new: [u8; 32], resolution: u64| {
        [k.as_ref(), &old, &new, &resolution.to_le_bytes()].concat()
    };
    let funding = h.prove(Request {
        action: 8,
        input: first,
        before: 100,
        sold: 100,
        received: 220,
        context: ctx(pool.pubkey(), [0; 32], genesis, 0),
        ..Default::default()
    });
    h.verify(&funding, None);
    h.settle(&funding, &[sign(pool.pubkey())], &genesis, &[&pool]);
    let input = h.deposit(0, 10);
    let p = h.prove(Request {
        action: 8,
        input,
        before: 10,
        sold: 10,
        received: 20,
        context: ctx(pool.pubkey(), genesis, next, 0),
        ..Default::default()
    });
    h.verify(&p, None);
    h.settle(&p, &[rw(pool.pubkey())], &next, &[]);
    assert_eq!(&h.data(pool.pubkey())[VENUE_STATE..], &next);

    let input = h.deposit(0, 10);
    let market = h.blank(MARKET_LEN);
    let split = state(10, 10);
    let p = h.prove(Request {
        action: 9,
        input,
        before: 10,
        sold: 10,
        context: ctx(market.pubkey(), [0; 32], split, 0),
        ..Default::default()
    });
    h.verify(&p, None);
    let mut payload = split.to_vec();
    payload.extend(1_500_000u64.to_le_bytes());
    payload.extend((START + 10).to_le_bytes());
    let yes = h.leaves.len();
    h.settle(&p, &[sign(market.pubkey())], &payload, &[&market]);
    h.time(START + 10, 1_800_000_010);
    let final_state = state(0, 10);
    let redeem = h.prove(Request {
        action: 10,
        input: yes,
        before: 10,
        sold: 10,
        price: PRICE,
        context: ctx(market.pubkey(), split, final_state, 2),
        ..Default::default()
    });
    h.verify(&redeem, None);
    h.settle(
        &redeem,
        &[rw(market.pubkey()), ro(h.feed)],
        &final_state,
        &[],
    );
    assert_eq!(h.word(market.pubkey(), M_WIN), 2);
}

// Test-only openings. The guest receives just the state commitment and public
// lease fields. This independent encoder also checks the Lean byte layout.
#[derive(Clone, Copy, Default)]
struct PerpPool {
    total: u64,
    reserved: u64,
    supply: u64,
    slot: u64,
    salt: u8,
}

impl PerpPool {
    fn encode(self) -> Vec<u8> {
        let mut bytes = Vec::new();
        for n in [self.total, self.reserved, self.supply, 0, 0, self.slot] {
            bytes.extend(n.to_le_bytes());
        }
        bytes.extend([self.salt; 32]);
        bytes
    }

    fn commit(self, vault: Address) -> [u8; 32] {
        if self.salt == 0 {
            return [0; 32];
        }
        Sha256::digest([&[TAG_PERP_STATE as u8][..], vault.as_ref(), &self.encode()].concat())
            .into()
    }
}

#[derive(Clone, Copy, Default)]
struct Long {
    collateral: u64,
    gain: u64,
    entry: u64,
    maturity: u64,
    salt: u8,
}

impl Long {
    fn encode(self) -> Vec<u8> {
        let mut bytes = Vec::new();
        let size = if self.salt == 0 { 0 } else { 50_000 };
        for n in [
            size,
            0,
            self.collateral,
            self.gain,
            self.entry,
            self.entry,
            0,
            0,
            self.maturity,
        ] {
            bytes.extend(n.to_le_bytes());
        }
        bytes.extend([self.salt; 32]);
        bytes
    }
}

struct PerpTurn<'a> {
    action: usize,
    price: u64,
    lease: Option<&'a Keypair>,
    input: usize,
    sold: u64,
    received: u64,
    before: Long,
    after: Long,
    next: PerpPool,
}

impl PerpTurn<'_> {
    fn apply(mut self, h: &mut Harness, market: &Keypair, pool: &mut PerpPool) -> usize {
        use smashies_keeper::settlement::Aggregates;
        let key = market.pubkey();
        let public = h.data(key).len() == PUBLIC_PERP_LEN;
        let init = pool.supply == 0;
        let register = init && !public;
        let decode = |h: &Harness| Aggregates::decode(h.v(), &h.data(key)).unwrap();
        if public {
            let state = decode(h);
            *pool = PerpPool {
                total: state.total, reserved: state.reserved, supply: state.supply, slot: state.slot, salt: 0,
            };
            assert_eq!(state.encode().as_slice(), pool.encode());
            self.next.salt = 0;
        }
        let lp = self.action == ACT_PERP_LP;
        let open = self.action == ACT_PERP_OPEN;
        let heartbeat = self.action == ACT_PERP_SETTLE && self.after.salt != 0;
        let roll = open || heartbeat;
        let commit = |state: PerpPool| if public {
            Aggregates {total:state.total, reserved:state.reserved, supply:state.supply,
                slot:state.slot, ..Default::default()}.commitment(h.v())
        } else { state.commit(h.v()) };
        let fresh = commit(self.next);
        assert_eq!(&h.data(key)[VENUE_STATE..PERP_LEN], &commit(*pool));
        let mut ctx = [key.as_ref(), &commit(*pool), &fresh].concat();
        let mut payload = fresh.to_vec();
        let mut accounts = vec![if register { sign(key) } else { rw(key) }, ro(h.feed)];
        let mut signers = Vec::new();
        if register {
            signers.push(market);
        }
        let sk = Sha256::digest([&[0xa0][..], h.program.as_ref(), h.v().as_ref()].concat());
        let pk = Sha256::digest([&[0x21][..], sk.as_ref()].concat());
        if let Some(lease) = self.lease {
            let id = lease.pubkey();
            let old = h.data(id);
            ctx.extend(id.as_ref());
            ctx.extend(&old[L_POSITION..L_BENEFICIARY]);
            ctx.extend(pk);
            ctx.extend(self.before.maturity.to_le_bytes());
            ctx.extend(self.after.maturity.to_le_bytes());
            if open {
                signers.push(lease);
                accounts.push(sign(id));
                payload.extend(pk);
            } else {
                accounts.push(rw(id));
                assert_eq!(&old[L_POSITION..L_BENEFICIARY], &h.leaves[self.input]);
            }
            payload.extend(self.after.maturity.to_le_bytes());
        }
        if public {
            payload.extend(&self.next.encode()[..48]);
        }
        assert_eq!(ctx.len(), if lp { 96 } else { 208 });
        ctx.extend(pool.encode());
        ctx.extend(self.next.encode());
        ctx.extend(self.before.encode());
        ctx.extend(self.after.encode());
        let idx = h.leaves.len();
        h.time(self.next.slot, 1_800_000_000);
        h.update(self.price);
        let q = Request {
            action: self.action as u64,
            asset: if lp && !init { ASSET_PERP_LP as u64 } else { 0 },
            input: self.input,
            before: self.sold,
            sold: self.sold,
            received: self.received,
            branch: heartbeat as u64,
            price: self.price,
            context: ctx,
            ..Default::default()
        };
        let proof = h.prove(q);
        h.verify(&proof, None);
        if public && heartbeat {
            let mut all = h.accounts(&proof);
            all.extend_from_slice(&accounts);
            let mut wrong = vec![(IX_SETTLE_BASE + self.action) as u8];
            wrong.extend(&payload);
            let start = wrong.len() - 48;
            h.reject(all.clone(), wrong[..start].to_vec(), &[], 100);
            wrong[start + 16] ^= 1;
            h.reject(all.clone(), wrong.clone(), &[], 208);
            wrong[start + 8..start + 16].fill(255);
            h.reject(all, wrong, &[], 118);
        }
        if heartbeat {
            // Even a valid proof cannot be applied to a different successor.
            let mut wrong = vec![(IX_SETTLE_BASE + self.action) as u8];
            wrong.extend(&payload);
            wrong[1] ^= 1;
            let mut all = h.accounts(&proof);
            all.extend_from_slice(&accounts);
            h.reject(all, wrong, &[], 208);
        }
        if self.action == ACT_PERP_EXPIRE {
            // Same proof submitted at the exact inclusive lease boundary.
            h.time(self.before.maturity, 1_800_000_000);
            let mut all = h.accounts(&proof);
            all.extend_from_slice(&accounts);
            let mut data = vec![(IX_SETTLE_BASE + self.action) as u8];
            data.extend(&payload);
            h.reject(all, data, &[], 103);
            h.time(self.next.slot, 1_800_000_000);
        }
        let reserve = h.word(h.reserves[0], SPL_OFF_AMOUNT);
        h.settle(&proof, &accounts, &payload, &signers);
        assert_eq!(h.word(h.reserves[0], SPL_OFF_AMOUNT), reserve);
        assert_eq!(h.word(h.v(), V_OFF_POOL_BAL), reserve);
        assert_eq!(&h.data(h.v())[V_PERP..V_PERP + 32], key.as_ref());
        assert_eq!(h.word(key, 0), MAGIC_PERP as u64);
        assert_eq!(&h.data(key)[VENUE_STATE..PERP_LEN], &fresh);
        if public {
            assert_eq!(decode(h).encode().as_slice(), self.next.encode());
        }
        if let Some(lease) = self.lease {
            let id = lease.pubkey();
            let data = h.data(id);
            assert_eq!(data.len(), LEASE_LEN);
            assert_eq!(h.word(id, 0), MAGIC_LEASE as u64);
            assert_eq!(&data[L_VAULT..L_MARKET], h.v().as_ref());
            assert_eq!(&data[L_MARKET..L_ID], key.as_ref());
            assert_eq!(&data[L_ID..L_POSITION], id.as_ref());
            assert_eq!(&data[L_BENEFICIARY..L_MATURITY], &pk[..]);
            assert_eq!(h.word(id, L_STATUS), if roll { 1 } else { 2 });
            assert_eq!(
                h.word(id, L_MATURITY),
                if roll {
                    self.after.maturity
                } else {
                    self.before.maturity
                }
            );
            assert_eq!(
                &data[L_POSITION..L_BENEFICIARY],
                &h.leaves[if roll { idx } else { self.input }]
            );
        }
        *pool = self.next;
        idx
    }
}

fn funded_perp(h: &mut Harness) -> (Keypair, PerpPool, usize) {
    funded_perp_mode(h, false)
}

fn funded_perp_mode(h: &mut Harness, public: bool) -> (Keypair, PerpPool, usize) {
    let market = h.blank(if public { PUBLIC_PERP_LEN } else { PERP_LEN });
    if public {
        let ix = smashies_keeper::settlement::init_serverless(h.program, h.p(), h.v(), market.pubkey());
        h.ok(ix.accounts, ix.data, &[&market]);
    }
    let mut pool = PerpPool::default();
    let empty = Long::default();
    let funded = h.deposit(0, 100_000);
    let shares = PerpTurn {
        action: ACT_PERP_LP,
        price: PRICE,
        lease: None,
        input: funded,
        sold: 100_000,
        received: 100_000,
        before: empty,
        after: empty,
        next: PerpPool {
            total: 100_000,
            reserved: 0,
            supply: 100_000,
            slot: START,
            salt: 1,
        },
    }
    .apply(h, &market, &mut pool);
    (market, pool, shares)
}

fn open_perp(
    h: &mut Harness,
    market: &Keypair,
    pool: &mut PerpPool,
    case: u8,
) -> (Keypair, Long, usize) {
    let lease = h.blank(LEASE_LEN);
    let cash = h.deposit(0, 10_000);
    let slot = pool.slot + 1;
    let position = Long {
        collateral: 10_000,
        gain: 20_000,
        entry: PRICE,
        maturity: slot + PERP_LEASE_SLOTS as u64,
        salt: 20 + case,
    };
    let input = PerpTurn {
        action: ACT_PERP_OPEN,
        price: PRICE,
        lease: Some(&lease),
        input: cash,
        sold: 10_000,
        received: 30_000,
        before: Long::default(),
        after: position,
        next: PerpPool {
            total: pool.total + 10_000,
            reserved: 30_000,
            slot,
            salt: pool.salt + 1,
            ..*pool
        },
    }
    .apply(h, market, pool);
    (lease, position, input)
}

#[test]
fn private_perps_lifecycle_and_zero_bad_debt() {
    perp_lifecycle(false)
}

#[test]
fn serverless_perp_lifecycle() {
    perp_lifecycle(true)
}

fn perp_lifecycle(public: bool) {
    let mut h = Harness::connected();
    let (market, mut pool, shares) = funded_perp_mode(&mut h, public);
    let empty = Long::default();
    let withdraw = |h: &mut Harness, input, amount| {
        let balance = h.word(h.wallets[0], SPL_OFF_AMOUNT);
        let proof = h.prove(Request {
            action: 3,
            before: amount,
            input,
            sold: amount,
            context: h.p().to_bytes().to_vec(),
            ..Default::default()
        });
        h.verify(&proof, None);
        h.settle(&proof, &[], &[], &[]);
        assert_eq!(h.word(h.wallets[0], SPL_OFF_AMOUNT), balance + amount);
    };
    // Each position starts at 50,000 * 2 = 10 * 10,000 notional.
    for case in 0..3 {
        let (lease, mut position, mut input) = open_perp(&mut h, &market, &mut pool, case);
        if case == 0 {
            let mark = 2_100_000;
            let centered = Long {
                collateral: 15_000,
                gain: 15_000,
                entry: mark,
                maturity: position.maturity + 1,
                salt: 30,
            };
            input = PerpTurn {
                action: ACT_PERP_SETTLE,
                price: mark,
                lease: Some(&lease),
                input,
                sold: 30_000,
                received: 30_000,
                before: position,
                after: centered,
                next: PerpPool {
                    slot: pool.slot + 1,
                    salt: pool.salt + 1,
                    ..pool
                },
            }
            .apply(&mut h, &market, &mut pool);
            position = centered;
        }
        let (action, price, equity, slot) = match case {
            0 => (ACT_PERP_SETTLE, 2_200_000, 20_000, pool.slot + 1),
            1 => (ACT_PERP_SETTLE, PRICE / 20, 0, pool.slot + 1),
            _ => (ACT_PERP_EXPIRE, PRICE, 10_000, position.maturity + 1),
        };
        let paid = PerpTurn {
            action,
            price,
            lease: Some(&lease),
            input,
            sold: 30_000,
            received: equity,
            before: position,
            after: empty,
            next: PerpPool {
                total: pool.total - equity,
                reserved: 0,
                slot,
                salt: pool.salt + 1,
                ..pool
            },
        }
        .apply(&mut h, &market, &mut pool);
        assert_eq!(pool.total, [90_000, 100_000, 100_000][case as usize]);
        if equity != 0 {
            withdraw(&mut h, paid, equity);
        }
        assert_eq!(h.word(h.reserves[0], SPL_OFF_AMOUNT), pool.total);
    }
    let redeemed = PerpTurn {
        action: ACT_PERP_LP,
        price: PRICE,
        lease: None,
        input: shares,
        sold: 100_000,
        received: 100_000,
        before: empty,
        after: empty,
        next: PerpPool {
            slot: pool.slot + 1,
            salt: pool.salt + 1,
            ..Default::default()
        },
    }
    .apply(&mut h, &market, &mut pool);
    withdraw(&mut h, redeemed, 100_000);
    assert_eq!(h.word(h.v(), V_OFF_POOL_BAL), 0);
    assert_eq!(h.word(h.reserves[0], SPL_OFF_AMOUNT), 0);
    assert_eq!(h.word(h.wallets[0], SPL_OFF_AMOUNT), 1_000_000);
}

mod dregg;
mod paymaster_rollover;
mod prop;
mod settlement;
mod tachyon;
