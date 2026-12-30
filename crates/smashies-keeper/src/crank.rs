// SPDX-License-Identifier: AGPL-3.0-only
//! Stateless recovery. Derive each next operation from one account snapshot.
use crate::{
    abi::*,
    bytes, dword, require, sha,
    transport::{Account, ChainTransport, Dispatch, Snapshot},
    unhex, word, Digest, Relay, Result,
};
use serde::{Deserialize, Serialize};
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_system_interface::{
    instruction::{create_account, transfer},
    program::ID as SYSTEM,
};
use std::collections::HashSet;

const PINS: &[u8] = include_bytes!(concat!(env!("OUT_DIR"), "/pins.bin"));
const VK_BYTES: usize = SPLIFF_NSIS * (SPLIFF_BLK_RINGS + SPLIFF_LEAF_RINGS) * 4;
const MATCHER_BATCH: usize = 512;
const PAGE_TOTAL: usize = 40;
const PAGE_WRITTEN: usize = 44;
const ROW_START: usize = 8 + (SPLIFF_M + 1) * 4;
pub(crate) fn ro(a: Address) -> AccountMeta {
    AccountMeta::new_readonly(a, false)
}
pub(crate) fn rw(a: Address) -> AccountMeta {
    AccountMeta::new(a, false)
}
pub(crate) fn sign(a: Address) -> AccountMeta {
    AccountMeta::new(a, true)
}
fn pda(program: Address, seeds: &[&[u8]]) -> Address {
    Address::find_program_address(seeds, &program).0
}
pub fn page_address(program: Address, uploader: Address, kind: u8) -> Address {
    pda(program, &[b"spl-page", uploader.as_ref(), &[kind]])
}
pub fn receipt_address(program: Address, payer: Address, scratch: Address) -> Address {
    pda(program, &[b"spl-rcpt", payer.as_ref(), scratch.as_ref()])
}
pub fn spent_address(program: Address, vault: Address, nf: &Digest) -> Address {
    pda(program, &[b"spent", vault.as_ref(), nf])
}

#[derive(Clone, Copy, Deserialize)]
#[serde(try_from = "String")]
pub struct Key(pub Address);
impl TryFrom<String> for Key {
    type Error = &'static str;
    fn try_from(value: String) -> std::result::Result<Self, Self::Error> {
        value
            .parse()
            .map(Self)
            .map_err(|_| "invalid base58 account key")
    }
}
#[derive(Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum Venue {
    Cash {
        wallet: Key,
        reserve: Key,
        mint: Key,
    },
    Transfer,
    Order {
        order: Key,
    },
    Fill {
        order: Key,
        pool: Key,
    },
    CrossMiniProp {
        order: Key,
        market: Key,
    },
    ExternalDex {
        order: Key,
        reserve_sell: Key,
        reserve_buy: Key,
        treasury: Key,
        inventory: Key,
        router: Key,
    },
    DelegatedCancel {
        order: Key,
    },
    RequestExit {
        market: Key,
    },
    ForceExit {
        market: Key,
    },
    Cross {
        order: Key,
        other_payer: Key,
        other_receipt: Key,
        other_scratch: Key,
        other_spent: [Key; 2],
        other_order: Key,
    },
    Market {
        market: Key,
        fresh: bool,
    },
    Position {
        market: Key,
        lease: Key,
    },
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Route {
    pub program: Key,
    pub payer: Key,
    pub vault: Key,
    pub scratch: Key,
    pub vk: Key,
    pub smsh: Key,
    pub signing_receipt: Option<Key>,
    pub pyth: Option<Key>,
    pub venue: Venue,
    #[serde(default)]
    pub payload: String,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Phase {
    FundMatcher,
    WriteMatcher(usize),
    SealMatcher(usize),
    CreateScratch,
    WriteProof(usize),
    SealProof,
    Begin,
    Continue(usize),
    Terminal(usize),
    Settle,
    Abort,
    RegisterKeeper,
    RetireKeeper,
    OpenKeeperLease,
    ClaimKeeperLease,
    CloseKeeperLease,
}
pub struct Step {
    pub phase: Phase,
    pub instruction: Instruction,
}

#[derive(Debug, PartialEq, Eq)]
pub enum Outcome {
    /// Both nullifiers have been spent and the two temporary accounts are gone.
    /// Reconcile vault outputs separately to distinguish competing spends.
    Spent,
    Emitted,
    MatcherSealed,
    ExitRequested,
}

pub(crate) fn guest(
    program_id: Address,
    phase: Phase,
    accounts: Vec<AccountMeta>,
    data: Vec<u8>,
) -> Step {
    Step {
        phase,
        instruction: Instruction {
            program_id,
            accounts,
            data,
        },
    }
}

impl Route {
    pub fn receipt(&self) -> Address {
        self.signing_receipt.map_or_else(
            || receipt_address(self.program.0, self.payer.0, self.scratch.0),
            |r| r.0,
        )
    }
    pub fn spent(&self, r: &Relay) -> [Address; 2] {
        r.nullifiers()
            .map(|n| spent_address(self.program.0, self.vault.0, &n))
    }
    fn matcher(&self, r: &Relay) -> Result<Option<Address>> {
        if matches!(r.action() as usize, ACT_PROP_AMM | ACT_CROSS_MINI_PROP) && r.policy() != [0; 32] {
            if let Venue::Market {
                market,
                fresh: false,
            }
            | Venue::CrossMiniProp { market, .. }
            | Venue::RequestExit { market }
            | Venue::ForceExit { market } = self.venue
            {
                return Ok(Some(market.0));
            }
            return Err("custom matcher requires a registered PropVault".into());
        }
        Ok(None)
    }
    fn exit_ticket(&self, market: Address, r: &Relay) -> Address {
        pda(
            self.program.0,
            &[b"spl-exit", market.as_ref(), &r.statement_hash],
        )
    }
    fn settlement(&self, r: &Relay) -> Result<Step> {
        let a = r.action();
        let payload = unhex(&self.payload)?;
        let feed = self.pyth.map(|k| ro(k.0));
        let mut opcode = IX_SETTLE_BASE as u8 + a;
        let priced = !matches!(self.venue, Venue::ForceExit { .. })
            && (matches!(a, 5 | 7 | 10..=16)
                || (matches!(a, 2 | 3 | 4 | 6 | 8 | 9) && r.price() != 0));
        require(priced == feed.is_some(), "wrong Pyth account selection")?;
        let mut accounts = vec![sign(self.payer.0), rw(self.vault.0), rw(self.receipt())];
        if let (
            1 | 3,
            Venue::Cash {
                wallet,
                reserve,
                mint,
            },
        ) = (a, &self.venue)
        {
            let authority = pda(self.program.0, &[b"smash-va", self.vault.0.as_ref()]);
            let token = Address::new_from_array(TOKEN_PROGRAM);
            accounts.extend([
                rw(wallet.0),
                rw(reserve.0),
                ro(mint.0),
                ro(authority),
                ro(token),
            ]);
        }
        accounts.push(rw(self.scratch.0));
        accounts.extend(self.spent(r).map(rw));
        accounts.push(ro(SYSTEM));
        let payload_len = match (a, &self.venue) {
            (1 | 3, Venue::Cash { .. }) | (2, Venue::Transfer) => {
                accounts.extend(feed);
                0
            }
            (4 | 6, Venue::Order { order }) => {
                accounts.push(AccountMeta::new(order.0, a == 4));
                accounts.extend(feed);
                if a == 4 && !payload.is_empty() {
                    require(
                        payload.len() == 96 && payload.chunks_exact(32).all(|h| h != [0; 32]),
                        "missing cancellation or refund commitment",
                    )?;
                    96
                } else {
                    0
                }
            }
            (6, Venue::DelegatedCancel { order }) => {
                opcode = IX_DELEGATED_CANCEL as u8;
                accounts.push(rw(order.0));
                accounts.extend(feed);
                32
            }
            (
                5,
                Venue::ExternalDex {
                    order,
                    reserve_sell,
                    reserve_buy,
                    treasury,
                    inventory,
                    router,
                },
            ) => {
                require(
                    payload.len() > 72
                        && payload.len() < V1_PACKET_BYTES
                        && &payload[..8] == b"SPLFDEX1"
                        && word(&payload, 8) > 0
                        && word(&payload, 16) > 0
                        && word(&payload, 24) >= r.slot()
                        && payload[34..40] == [0; 6]
                        && payload[40..72] != [0; 32]
                        && r.statement()[S_ASSET] <= 1,
                    "invalid external quote",
                )?;
                crate::external_dex::DecimalNormalizer::new(payload[32], payload[33])?;
                opcode = IX_FILL_EXTERNAL_DEX as u8;
                accounts.push(rw(order.0));
                accounts.extend(feed);
                accounts.extend([
                    rw(reserve_sell.0),
                    rw(reserve_buy.0),
                    ro(pda(self.program.0, &[b"smash-va", self.vault.0.as_ref()])),
                    ro(Address::new_from_array(TOKEN_PROGRAM)),
                    rw(treasury.0),
                    rw(inventory.0),
                    ro(router.0),
                ]);
                payload.len()
            }
            (15, Venue::RequestExit { market } | Venue::ForceExit { market }) => {
                require(
                    r.branch() == 0 && r.statement()[S_ASSET] as usize == ASSET_PROP_LP,
                    "exit requires LP redemption",
                )?;
                let ticket = self.exit_ticket(market.0, r);
                if matches!(self.venue, Venue::RequestExit { .. }) {
                    opcode = IX_REQUEST_EXIT as u8;
                    accounts.truncate(4);
                    accounts.push(ro(market.0));
                    accounts.extend(feed);
                    accounts.extend([rw(ticket), ro(SYSTEM)]);
                    32
                } else {
                    opcode = IX_FORCE_EXIT as u8;
                    accounts.extend([rw(market.0), ro(ticket)]);
                    40
                }
            }
            (16, Venue::CrossMiniProp { order, market }) => {
                opcode = IX_CROSS_MINI_PROP as u8;
                accounts.push(rw(order.0));
                accounts.extend(feed);
                accounts.push(rw(market.0));
                32
            }
            (5, Venue::Fill { order, pool }) => {
                accounts.push(rw(order.0));
                accounts.extend(feed);
                accounts.push(rw(pool.0));
                32
            }
            (
                7,
                Venue::Cross {
                    order,
                    other_payer,
                    other_receipt,
                    other_scratch,
                    other_spent,
                    other_order,
                },
            ) => {
                accounts.push(rw(order.0));
                accounts.extend(feed);
                accounts.extend([
                    sign(other_payer.0),
                    rw(other_receipt.0),
                    rw(other_scratch.0),
                    rw(other_spent[0].0),
                    rw(other_spent[1].0),
                    rw(other_order.0),
                ]);
                32
            }
            (8..=11 | 15, Venue::Market { market, fresh }) => {
                require(a != 10 || !fresh, "redeem requires an existing market")?;
                accounts.push(AccountMeta::new(market.0, *fresh));
                accounts.extend(feed);
                match (a, *fresh) {
                    (9, true) => 48,
                    (15, true) => 88,
                    _ => 32,
                }
            }
            (12..=14, Venue::Position { market, lease }) => {
                accounts.push(rw(market.0));
                accounts.extend(feed);
                accounts.push(AccountMeta::new(lease.0, a == 12));
                if a == 12 {
                    72
                } else {
                    40
                }
            }
            _ => return Err("venue does not match statement action".into()),
        };
        if matches!(a, 11..=14) && payload.len() == payload_len + 48 {
            let state = crate::settlement::Aggregates::read(&payload[payload_len..])?;
            require(state.slot == r.slot() && state.commitment(self.vault.0) == payload[..32],
                "wrong public market successor")?;
        } else {
            require(payload.len() == payload_len, "invalid settlement length")?;
        }
        require(
            payload.is_empty() || payload[..32] != [0; 32],
            "invalid settlement payload",
        )?;
        if matches!(a, 12..=14) {
            let next = if a == 12 || r.branch() == 1 {
                r.slot()
                    .checked_add(PERP_LEASE_SLOTS as u64)
                    .ok_or("maturity overflow")?
            } else {
                0
            };
            require(
                word(&payload, payload_len - 8) == next,
                "invalid successor maturity",
            )?;
            if a == 12 {
                require(payload[32..64] != [0; 32], "missing beneficiary")?;
            }
        }
        if a == 15 && payload_len == 88 {
            require(
                r.branch() == 0
                    && word(&payload, 32) < 10000
                    && word(&payload, 40) < 10000
                    && word(&payload, 48) <= 10000,
                "invalid PropVault limits",
            )?;
        }
        let mut unique = HashSet::new();
        require(
            accounts
                .iter()
                .all(|m| m.pubkey != self.program.0 && unique.insert(m.pubkey)),
            "duplicate settlement account",
        )?;
        let mut data = vec![opcode];
        data.extend(payload);
        Ok(guest(self.program.0, Phase::Settle, accounts, data))
    }
}

struct Page<'a> {
    owner: Address,
    program: Address,
    key: Address,
    kind: u8,
    payload: &'a [u8],
}
impl Page<'_> {
    fn uploads(&self, from: usize, steps: &mut Vec<Step>) {
        for (i, chunk) in self.payload[from..].chunks(UPLOAD_CHUNK).enumerate() {
            let start = from + i * UPLOAD_CHUNK;
            let mut data = vec![IX_WRITE_PAGE as u8, self.kind];
            data.extend((start as u32).to_le_bytes());
            data.extend((self.payload.len() as u32).to_le_bytes());
            data.extend(chunk);
            let proof = self.kind == 3;
            let phase = if proof {
                Phase::WriteProof(start)
            } else {
                Phase::WriteMatcher(start)
            };
            let page = AccountMeta::new(self.key, proof && start == 0);
            steps.push(guest(
                self.program,
                phase,
                vec![sign(self.owner), page, ro(SYSTEM)],
                data,
            ));
        }
    }
    fn progress(&self, account: &Account) -> Result<(usize, u64)> {
        let d = &account.data;
        require(
            account.owner == self.program
                && d.len() >= SCRATCH_HEADER_LEN
                && word(d, 0) == MAGIC_SCRATCH_U64 as u64
                && d[8..40] == self.owner.to_bytes()
                && word(d, PAGE_KIND) == self.kind as u64
                && dword(d, PAGE_TOTAL) == self.payload.len(),
            "wrong page header or uploader",
        )?;
        let n = dword(d, PAGE_WRITTEN);
        let seal = word(d, PAGE_SEALED);
        require(
            n <= self.payload.len()
                && (seal == 0 || n == self.payload.len())
                && d.get(SCRATCH_HEADER_LEN..SCRATCH_HEADER_LEN + n) == Some(&self.payload[..n]),
            "upload prefix mismatch",
        )?;
        Ok((n, seal))
    }
    fn seal(&self, phase: Phase) -> Step {
        let mut data = vec![IX_SEAL as u8];
        if self.kind == 2 {
            data.push(1);
        }
        guest(
            self.program,
            phase,
            vec![sign(self.owner), rw(self.key)],
            data,
        )
    }
}

fn vacant(account: Option<&Account>) -> bool {
    account.is_none_or(|a| a.owner == SYSTEM && a.data.is_empty())
}
fn typed(a: &Account, program: Address, len: usize, magic: usize) -> bool {
    a.owner == program && a.data.len() == len && word(&a.data, 0) == magic as u64
}
fn artifact(
    a: Option<&Account>,
    program: Address,
    kind: u64,
    len: usize,
    digest: Digest,
) -> Result<()> {
    let a = a.ok_or("missing shared parameter page")?;
    let d = &a.data;
    require(
        typed(a, program, SCRATCH_HEADER_LEN + len, MAGIC_SCRATCH_U64)
            && word(d, PAGE_SEALED) == 1
            && word(d, PAGE_KIND) == kind
            && dword(d, PAGE_TOTAL) == len
            && dword(d, PAGE_WRITTEN) == len
            && bytes::<32>(d, PAGE_HASH) == digest
            && sha(&[&d[SCRATCH_HEADER_LEN..]]) == digest,
        "unsealed or mismatched parameter page",
    )
}

pub struct Crank<'a> {
    route: &'a Route,
    relay: &'a Relay,
    receipt: Address,
    matcher: Option<Address>,
    spent: [Address; 2],
    smsh_hash: Digest,
}
impl<'a> Crank<'a> {
    pub fn new(route: &'a Route, relay: &'a Relay) -> Result<Self> {
        let matcher = route.matcher(relay)?;
        let receipt = route.receipt();
        route.settlement(relay)?;
        let smsh_hash = if matcher.is_some() {
            relay.policy()
        } else {
            bytes(PINS, 32)
        };
        let mut keys = HashSet::new();
        require(
            [
                route.payer.0,
                route.scratch.0,
                receipt,
                route.smsh.0,
                route.vk.0,
                route.program.0,
                route.vault.0,
                SYSTEM,
            ]
            .into_iter()
            .chain(matcher)
            .all(|k| keys.insert(k)),
            "duplicate crank key",
        )?;
        Ok(Self {
            route,
            relay,
            receipt,
            matcher,
            spent: route.spent(relay),
            smsh_hash,
        })
    }
    fn stride(&self) -> usize {
        if self.matcher.is_some() {
            CUSTOM_STAGE1_ROWS
        } else {
            STAGE1_ROWS
        }
    }
    fn page(&self) -> Page<'_> {
        let r = self.route;
        Page {
            owner: r.payer.0,
            program: r.program.0,
            key: r.scratch.0,
            kind: 3,
            payload: self.relay.proof(),
        }
    }
    fn stage(&self, phase: Phase) -> Step {
        let r = self.route;
        let begin = phase == Phase::Begin;
        let terminal = matches!(phase, Phase::Terminal(_));
        let mut accounts = vec![
            sign(r.payer.0),
            rw(r.scratch.0),
            ro(if terminal { r.vk.0 } else { r.smsh.0 }),
            AccountMeta::new(self.receipt, begin && r.signing_receipt.is_some()),
        ];
        let mut data = vec![if terminal { IX_STAGE2 } else { IX_STAGE1 } as u8];
        if begin {
            accounts.extend(self.matcher.map(ro));
            if r.signing_receipt.is_none() {
                accounts.push(ro(SYSTEM));
            }
            data.extend(self.relay.statement());
        }
        guest(r.program.0, phase, accounts, data)
    }
    /// Offline templates assume shared pages and any signing receipt already exist.
    pub fn initial_plan(&self, rent: u64) -> Result<Vec<Step>> {
        self.schedule(Progress::Missing, rent)
    }

    fn schedule(&self, state: Progress, rent: u64) -> Result<Vec<Step>> {
        let mut steps = Vec::new();
        let p = self.page();
        if let Progress::Missing = state {
            require(rent > 0, "missing scratch rent")?;
            steps.push(Step {
                phase: Phase::CreateScratch,
                instruction: create_account(&p.owner, &p.key, rent, SCRATCH_LEN as u64, &p.program),
            });
        }
        let (cursor, parts) = match state {
            Progress::Spent => return Ok(steps),
            Progress::Verifying { cursor, parts } => (cursor, parts),
            _ => {
                if !matches!(state, Progress::Sealed) {
                    let offset = if let Progress::Filling(n) = state {
                        n
                    } else {
                        0
                    };
                    p.uploads(offset, &mut steps);
                    steps.push(p.seal(Phase::SealProof));
                }
                steps.push(self.stage(Phase::Begin));
                (SPLIFF_M, 0)
            }
        };
        for row in (1..=cursor / self.stride()).rev() {
            steps.push(self.stage(Phase::Continue(row * self.stride())));
        }
        for j in parts..STAGE2_PARTS {
            steps.push(self.stage(Phase::Terminal(j + 1)));
        }
        steps.push(self.route.settlement(self.relay)?);
        Ok(steps)
    }
    fn inspect(&self, s: &Snapshot) -> Result<Progress> {
        let r = self.route;
        let program = r.program.0;
        let scratch = s.get(&r.scratch.0);
        let receipt = s.get(&self.receipt);
        let mut burned = 0;
        for (k, nf) in self.spent.iter().zip(self.relay.nullifiers()) {
            if let Some(a) = s.get(k).filter(|a| !vacant(Some(a))) {
                require(
                    typed(a, program, NULLIFIER_DATA_LEN, MAGIC_NULLIFIER_U64)
                        && word(&a.data, N_OFF_SPENT) == 1
                        && a.data[N_OFF_NULLIFIER..] == nf,
                    "invalid spent record",
                )?;
                burned += 1;
            }
        }
        if burned != 0 {
            require(
                burned == 2 && scratch.is_none() && receipt.is_none(),
                "conflicting spend or open scratch, reconcile before aborting",
            )?;
            return Ok(Progress::Spent);
        }
        let linked = scratch.is_some_and(|a| {
            typed(a, program, SCRATCH_LEN, MAGIC_SCRATCH_U64) && word(&a.data, PAGE_SEALED) == 2
        });
        if !linked {
            if r.signing_receipt.is_some() {
                require(
                    receipt.is_some_and(|a| typed(a, program, RECEIPT_LEN, 0)),
                    "expected fresh preallocated signing receipt",
                )?;
            } else {
                require(vacant(receipt), "unexpected unlinked receipt")?;
            }
        }
        let Some(a) = scratch else {
            return Ok(Progress::Missing);
        };
        require(
            a.owner == program && a.data.len() == SCRATCH_LEN,
            "incorrect scratch owner or size",
        )?;
        if word(&a.data, 0) == 0 {
            require(a.data.iter().all(|x| *x == 0), "dirty scratch")?;
            return Ok(Progress::Filling(0));
        }
        let (written, sealed) = self.page().progress(a)?;
        if sealed == 0 {
            return Ok(Progress::Filling(written));
        }
        require(
            bytes::<32>(&a.data, PAGE_HASH) == self.relay.proof_hash,
            "scratch hash mismatch",
        )?;
        if sealed == 1 {
            return Ok(Progress::Sealed);
        }
        require(linked, "unknown page state")?;
        let rc = receipt.ok_or("missing linked receipt")?;
        let d = &rc.data;
        require(
            typed(rc, program, RECEIPT_LEN, MAGIC_RECEIPT)
                && bytes::<32>(d, RC_SCRATCH) == r.scratch.0.to_bytes()
                && bytes::<32>(d, RC_DIGEST) == self.relay.statement_hash
                && &d[RC_STATEMENT..RC_TRANSCRIPT] == self.relay.statement()
                && bytes::<32>(d, RC_PROOF_HASH) == self.relay.proof_hash,
            "receipt binding mismatch",
        )?;
        let status = word(d, RC_STATUS);
        let cursor = word(d, RC_CURSOR) as usize;
        if status == 0 || (status == 1 && cursor == 0) {
            require(
                bytes::<32>(d, RC_LINEAR) == self.smsh_hash,
                "receipt smsh mismatch",
            )?;
        }
        let (cursor, parts) = match (status, cursor) {
            (0, c) if c > 0 && c <= SPLIFF_M && c % self.stride() == 0 => (c, 0),
            (1, 0) => (0, 0),
            (1, c) if c % 2 == 1 && c < SPLIFF_KAPPA => (0, c.div_ceil(2)),
            (2, SPLIFF_KAPPA) => (0, STAGE2_PARTS),
            _ => return Err("invalid receipt status or cursor".into()),
        };
        Ok(Progress::Verifying { cursor, parts })
    }

    /// Explicitly reclaim an abandoned initialized page. The guest closes
    /// both accounts automatically on successful settlement.
    pub fn close_scratch(&self, s: &Snapshot) -> Result<Step> {
        let r = self.route;
        let a = s.get(&r.scratch.0).ok_or("missing scratch")?;
        let (_, seal) = self.page().progress(a)?;
        require(a.data.len() == SCRATCH_LEN && seal <= 2, "invalid scratch")?;
        let mut accounts = vec![sign(r.payer.0), rw(r.scratch.0)];
        if seal == 2 {
            let rc = s.get(&self.receipt).ok_or("missing receipt")?;
            require(
                typed(rc, r.program.0, RECEIPT_LEN, MAGIC_RECEIPT)
                    && bytes::<32>(&rc.data, RC_SCRATCH) == r.scratch.0.to_bytes()
                    && bytes::<32>(&rc.data, RC_DIGEST) == self.relay.statement_hash,
                "wrong linked receipt",
            )?;
            accounts.push(rw(self.receipt));
        }
        Ok(guest(
            r.program.0,
            Phase::Abort,
            accounts,
            vec![IX_ABORT as u8],
        ))
    }
    fn check_setup(&self, s: &Snapshot, state: Progress) -> Result<()> {
        let r = self.route;
        let program = r.program.0;
        let v = s.get(&r.vault.0).ok_or("vault unavailable")?;
        require(
            typed(v, program, VAULT_DATA_LEN, MAGIC_VAULT_U64)
                && v.data[V_HISTORY..]
                    .chunks_exact(32)
                    .any(|h| h == &self.relay.statement()[S_ANCHOR..S_NF0]),
            "unknown vault or expired anchor",
        )?;
        if let Progress::Verifying {
            parts: STAGE2_PARTS,
            ..
        } = state
        {
            return Ok(());
        }
        artifact(s.get(&r.vk.0), program, 1, VK_BYTES, bytes(PINS, 0))?;
        if let Progress::Verifying { cursor: 0, .. } = state {
            return Ok(());
        }
        let page = s.get(&r.smsh.0).ok_or("missing program page")?;
        let len = page.data.len().saturating_sub(SCRATCH_HEADER_LEN);
        require(len >= ROW_START + SPLIFF_M, "truncated program page")?;
        artifact(Some(page), program, 2, len, self.smsh_hash)?;
        if let Some(key) = self.matcher {
            let prop = s.get(&key).ok_or("missing PropVault")?;
            require(
                typed(prop, program, PROP_LEN, MAGIC_PROP)
                    && bytes::<32>(&prop.data, PROP_SMSH) == self.smsh_hash
                    && bytes::<32>(&prop.data, VENUE_STATE) != [0; 32]
                    && bytes::<32>(&prop.data, 8) == r.vault.0.to_bytes(),
                "PropVault pin mismatch",
            )?;
        }
        Ok(())
    }
}

#[derive(Clone, Copy)]
enum Progress {
    Missing,
    Filling(usize),
    Sealed,
    Verifying { cursor: usize, parts: usize },
    Spent,
}

pub fn resume_crank(chain: &mut impl ChainTransport, job: &Crank<'_>) -> Result<Outcome> {
    let r = job.route;
    let keys = [r.scratch.0, job.receipt, job.spent[0], job.spent[1]];
    let mut initial = keys.to_vec();
    initial.extend([r.vault.0, r.vk.0, r.smsh.0]);
    initial.extend(job.matcher);
    let mut previous = usize::MAX;
    loop {
        let first = previous == usize::MAX;
        let snapshot = chain.accounts(if first { &initial } else { &keys })?;
        let state = job.inspect(&snapshot)?;
        if matches!(state, Progress::Spent) {
            return Ok(Outcome::Spent);
        }
        if first {
            job.check_setup(&snapshot, state)?;
        }
        // Once the ticket exists, a retry must not try to initialize it again.
        if let Venue::RequestExit { market } = r.venue {
            let ticket = r.exit_ticket(market.0, job.relay);
            if let Some(account) = chain.accounts(&[ticket])?.get(&ticket) {
                if !vacant(Some(account)) {
                    let d = &account.data;
                    require(
                        typed(account, r.program.0, EXIT_LEN, MAGIC_EXIT)
                            && bytes::<32>(d, X_VAULT) == r.vault.0.to_bytes()
                            && bytes::<32>(d, X_VENUE) == market.0.to_bytes()
                            && bytes::<32>(d, X_REQUESTER) == job.relay.statement_hash,
                        "invalid exit ticket",
                    )?;
                    return Ok(Outcome::ExitRequested);
                }
            }
        }
        // A priced settlement still needs the authenticated price and confidence.
        if let (
            Progress::Verifying {
                parts: STAGE2_PARTS,
                ..
            },
            Some(feed),
        ) = (state, r.pyth)
        {
            let price = crate::triggers::watch(chain, r.program.0, r.vault.0, feed.0)?;
            require(
                crate::triggers::ready(job.relay, price.slot, Some(price)),
                "settlement observation does not match the ready receipt",
            )?;
        }
        let rent = if matches!(state, Progress::Missing) {
            chain.rent(SCRATCH_LEN)?
        } else {
            0
        };
        let steps = job.schedule(state, rent)?;
        require(
            steps.len() < previous,
            "crank did not advance, refresh chain state",
        )?;
        previous = steps.len();
        if matches!(chain.execute(r.payer.0, &steps)?, Dispatch::Emitted) {
            return Ok(Outcome::Emitted);
        }
    }
}

pub fn validate_matcher(data: &[u8]) -> Result<Digest> {
    require(
        data.len() >= ROW_START + SPLIFF_M
            && &data[..4] == b"SMSH"
            && data[4..6] == 0u16.to_le_bytes()
            && data[6..8] == (SPLIFF_M as u16).to_le_bytes(),
        "invalid smsh header or size",
    )?;
    let mut start = ROW_START;
    require(dword(data, 8) == start, "invalid program index")?;
    for i in 0..SPLIFF_M {
        let end = dword(data, 12 + 4 * i);
        require(start < end && end <= data.len(), "invalid row boundary")?;
        let row = &data[start..end];
        start = end;
        require(
            row.len() == 1 + 3 * row[0] as usize,
            "wrong matcher row arity",
        )?;
        let mut weight = 0;
        for t in row[1..].chunks_exact(3) {
            let wire = u16::from_le_bytes(bytes(t, 0));
            let scale = t[2] as i8;
            require(
                (wire == u16::MAX || (wire as usize) < SPLIFF_M + i)
                    && matches!(scale, -4 | -2 | -1 | 1),
                "invalid matcher term",
            )?;
            weight += scale.unsigned_abs() as usize;
        }
        require(weight <= SPLIFF_MAX_CONE_L1, "excessive matcher row norm")?;
    }
    require(start == data.len(), "trailing program data")?;
    Ok(sha(&[data]))
}

pub fn resume_matcher(
    chain: &mut impl ChainTransport,
    program: Address,
    payer: Address,
    payload: &[u8],
    pin: Digest,
) -> Result<Outcome> {
    require(validate_matcher(payload)? == pin, "matcher digest mismatch")?;
    let key = page_address(program, payer, 2);
    let p = Page {
        program,
        owner: payer,
        key,
        kind: 2,
        payload,
    };
    let full = SCRATCH_HEADER_LEN + payload.len();
    let rent = chain.rent(full)?;
    require(rent > 0, "missing matcher rent")?;
    let mut previous = usize::MAX;
    loop {
        let snapshot = chain.accounts(&[key])?;
        let a = snapshot.get(&key);
        let mut steps = Vec::new();
        let (n, cursor) = if let Some(a) = a.filter(|_| !vacant(a)) {
            let (n, seal) = p.progress(a)?;
            if seal == 1 {
                artifact(Some(a), program, 2, payload.len(), pin)?;
                return Ok(Outcome::MatcherSealed);
            }
            require(seal == 0 && a.data.len() <= full, "invalid matcher state")?;
            (n, word(&a.data, PAGE_HASH) as usize)
        } else {
            (0, 0)
        };
        let balance = a.map_or(0, |a| a.lamports);
        if balance < rent {
            steps.push(Step {
                phase: Phase::FundMatcher,
                instruction: transfer(&payer, &key, rent - balance),
            });
        }
        require(
            cursor < SPLIFF_M
                && cursor.is_multiple_of(MATCHER_BATCH)
                && (cursor == 0 || n == payload.len()),
            "invalid matcher cursor",
        )?;
        p.uploads(n, &mut steps);
        for row in (cursor..SPLIFF_M).step_by(MATCHER_BATCH) {
            steps.push(p.seal(Phase::SealMatcher(row)));
        }
        require(steps.len() < previous, "matcher did not advance")?;
        previous = steps.len();
        if matches!(chain.execute(payer, &steps)?, Dispatch::Emitted) {
            return Ok(Outcome::Emitted);
        }
    }
}
