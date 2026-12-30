// SPDX-License-Identifier: AGPL-3.0-only
//! Integer midpoint matching and a proposed atomic settlement instruction.
//! The outer program must independently verify the ready receipts, recompute
//! net obligations from authenticated fills and re-read both token accounts
//! after CPI. An RPC simulation or a router's return value cannot enforce this.
//! Batch netting is research-only. The guest supports one external order
//! per transaction through crank::Venue::ExternalDex.

use crate::{
    abi::*,
    bytes,
    crank::{ro, rw, sign, spent_address, Phase, Step},
    require, sha,
    transport::{unsigned_packet, Snapshot},
    triggers::{price_update_v2, Observation},
    word, Digest, Relay, Result,
};
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use std::collections::{HashSet, VecDeque};

pub const MAX_STAGING_SLOTS: u64 = crate::abi::MAX_STAGING_SLOTS as u64;
pub const MAX_AGE_SEC: i64 = 30;
const E6: u128 = 1_000_000;
const BPS: u128 = 10_000;
const FILL_ORDER: u8 = 5;
const TOKEN: Address = Address::new_from_array(TOKEN_PROGRAM);
const WSOL: Address = Address::from_str_const("So11111111111111111111111111111111111111112");
const ATA: Address = Address::from_str_const("ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL");
const JUPITER_V6: Address = Address::from_str_const("JUP6LkbZbjS1jKKwapdHNy74zcZ3tLUZoi5QNyVTaV4");

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Side {
    SellA,
    BuyA,
}

impl Side {
    fn input(self) -> usize {
        match self {
            Self::SellA => 0,
            Self::BuyA => 1,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct DecimalNormalizer {
    d_a: u8,
    d_b: u8,
    scale_a: u128,
    scale_b: u128,
}

fn product(x: u128, y: u128) -> Result<u128> {
    x.checked_mul(y)
        .ok_or_else(|| "quote product overflow".into())
}

impl DecimalNormalizer {
    pub fn new(d_a: u8, d_b: u8) -> Result<Self> {
        require(
            d_a <= 18 && d_b <= 18 && d_a.abs_diff(d_b) <= 12,
            "unsupported mint decimals",
        )?;
        let common = d_a.min(d_b);
        let scale = |d: u8| 10u128.pow(u32::from(d - common));
        Ok(Self {
            d_a,
            d_b,
            scale_a: scale(d_b),
            scale_b: scale(d_a),
        })
    }

    pub fn scales(self) -> (u128, u128) {
        (self.scale_a, self.scale_b)
    }

    fn weights(self, price_e6: u64) -> Result<[u128; 2]> {
        require(price_e6 > 0, "zero price")?;
        Ok([
            product(price_e6.into(), self.scale_a)?,
            product(E6, self.scale_b)?,
        ])
    }

    /// Smallest positive (A atoms, B atoms) that clears at this price.
    pub fn exact_lot(self, price_e6: u64) -> Result<[u64; 2]> {
        let [a, b] = self.weights(price_e6)?;
        let (mut x, mut y) = (a, b);
        while y != 0 {
            (x, y) = (y, x % y);
        }
        Ok([(b / x).try_into()?, (a / x).try_into()?])
    }

    /// Indicative floor quote. Matching uses exact_lot to exclude dust.
    pub fn quote(self, side: Side, sold: u64, price_e6: u64) -> Result<u64> {
        let w = self.weights(price_e6)?;
        let i = side.input();
        Ok((product(sold.into(), w[i])? / w[1 - i]).try_into()?)
    }

    /// No intermediate division or rounding of the maker's floor.
    pub fn slippage(
        self,
        side: Side,
        sold: u64,
        received: u64,
        price_e6: u64,
        bps: u16,
    ) -> Result<bool> {
        let w = self.weights(price_e6)?;
        let i = side.input();
        let keep = BPS.checked_sub(bps.into()).ok_or("invalid slippage")?;
        let offered = product(sold.into(), w[i])?;
        let paid = product(received.into(), w[1 - i])?;
        Ok(product(offered, keep)? <= product(paid, BPS)?)
    }
}

pub struct StagingJob<T> {
    pub observation: Observation,
    pub submitted: bool,
    pub payload: T,
}

pub struct StagingWindowPolicy;

impl StagingWindowPolicy {
    pub fn valid(stmt_slot: u64, clock_slot: u64, publish_time: i64, now: i64) -> bool {
        clock_slot
            .checked_sub(stmt_slot)
            .is_some_and(|d| d <= MAX_STAGING_SLOTS)
            && now
                .checked_sub(publish_time)
                .is_some_and(|a| (0..=MAX_AGE_SEC).contains(&a))
    }

    /// Replace the complete, unsubmitted proof job. A failed rebuild leaves
    /// the previous job available for inspection and cannot mark it ready.
    pub fn refresh<T>(
        job: &mut StagingJob<T>,
        current: Observation,
        now: i64,
        rebuild: impl FnOnce(Observation) -> Result<T>,
    ) -> Result<bool> {
        let old = job.observation;
        require(old.slot <= current.slot, "clock precedes statement")?;
        require(
            Self::valid(current.slot, current.slot, current.publish_time, now)
                && current.price_e6 > current.conf_e6,
            "invalid current observation",
        )?;
        if Self::valid(old.slot, current.slot, old.publish_time, now)
            && old.price_e6 == current.price_e6
            && old.conf_e6 == current.conf_e6
        {
            return Ok(false);
        }
        require(!job.submitted, "reconcile submitted staging job")?;
        let payload = rebuild(current)?;
        *job = StagingJob {
            observation: current,
            submitted: false,
            payload,
        };
        Ok(true)
    }
}

/// Quantities come from the maker's private opening. The public relay alone
/// cannot disclose or authenticate these amounts to the planner.
pub struct ReadyOrder<'a> {
    pub relay: &'a Relay,
    pub order: Address,
    pub payer: Address,
    pub receipt: Address,
    pub scratch: Address,
    pub sold: u64,
    pub received: u64,
    pub min_out: u64,
    pub slip_bps: u16,
    /// Fresh private opening of the common lot, from the dummy spend.
    pub lot_salt: Digest,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Cross {
    pub buyer: Address,
    pub seller: Address,
    pub amount_a: u64,
    pub amount_b: u64,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct QuoteRequest {
    pub input_mint: Address,
    pub output_mint: Address,
    pub max_vault_debit: u64,
    pub min_vault_credit: u64,
    pub side: Side,
}

#[derive(Clone)]
pub struct ExternalDexRoute {
    pub program_id: Address,
    pub accounts: Vec<AccountMeta>,
    pub data: Vec<u8>,
    pub min_vault_credit: u64,
    pub max_vault_debit: u64,
}

impl ExternalDexRoute {
    fn covers(&self, q: QuoteRequest) -> bool {
        self.max_vault_debit <= q.max_vault_debit && self.min_vault_credit >= q.min_vault_credit
    }

    /// A stricter router quote is checked before the solver is paid. It
    /// changes the allowable reserve deltas, never the maker liabilities.
    pub fn verify_post_swap(
        &self,
        q: QuoteRequest,
        pre: VaultBalances,
        post: [u64; 2],
    ) -> Result<SwapEffects> {
        let i = q.side.input();
        require(
            self.covers(q)
                && pre.reserves[i].saturating_sub(post[i]) <= self.max_vault_debit
                && post[1 - i]
                    .checked_sub(pre.reserves[1 - i])
                    .is_some_and(|n| n >= self.min_vault_credit),
            "route balance limits violated",
        )?;
        q.verify_post_swap(pre, post)
    }
}

/// Exact-in quote plus the decoded swap instruction, excluding setup,
/// cleanup, compute budget and arbitrary additional instructions.
pub struct JupiterQuoteRoute {
    pub input_mint: Address,
    pub output_mint: Address,
    pub in_amount: u64,
    pub other_amount_threshold: u64,
    pub swap: Instruction,
}

impl JupiterQuoteRoute {
    pub fn bind(self, q: QuoteRequest) -> Result<ExternalDexRoute> {
        require(
            self.swap.program_id == JUPITER_V6
                && self.input_mint == q.input_mint
                && self.output_mint == q.output_mint
                && self.in_amount == q.max_vault_debit
                && self.other_amount_threshold >= q.min_vault_credit,
            "Jupiter quote mismatch",
        )?;
        Ok(ExternalDexRoute {
            program_id: self.swap.program_id,
            accounts: self.swap.accounts,
            data: self.swap.data,
            min_vault_credit: self.other_amount_threshold,
            max_vault_debit: self.in_amount,
        })
    }
}

#[derive(Clone, Copy)]
pub struct BatchNetResidualPlanner {
    pub program: Address,
    pub vault: Address,
    pub pyth: Address,
    pub decimals: DecimalNormalizer,
}

#[derive(Clone, Copy)]
struct Binding {
    payer: Address,
    receipt: Address,
    scratch: Address,
    order: Address,
    spent: [Address; 2],
    digest: Digest,
    lot_commitment: Digest,
}

pub struct BatchPlan {
    market: BatchNetResidualPlanner,
    observation: Observation,
    mints: [Address; 2],
    reserves: [Address; 2],
    orders: Vec<Binding>,
    crosses: Vec<Cross>,
    quote: Option<QuoteRequest>,
}

fn record(
    snapshot: &Snapshot,
    program: Address,
    key: Address,
    len: usize,
    magic: usize,
) -> Result<&[u8]> {
    let a = snapshot.get(&key).ok_or("missing settlement account")?;
    require(
        a.owner == program
            && a.lamports > 0
            && a.data.len() == len
            && word(&a.data, 0) == magic as u64,
        "incorrect settlement account",
    )?;
    Ok(&a.data)
}

fn public_keys(data: &[u8], offsets: [usize; 2]) -> [Address; 2] {
    offsets.map(|offset| Address::new_from_array(bytes(data, offset)))
}

fn amounts(n: u64, lot: [u64; 2]) -> Result<[u64; 2]> {
    let scale = |qty: u64| qty.checked_mul(n).ok_or("lot quantity overflow");
    Ok([scale(lot[0])?, scale(lot[1])?])
}

impl BatchNetResidualPlanner {
    fn authority(&self) -> Address {
        Address::find_program_address(&[b"smash-va", self.vault.as_ref()], &self.program).0
    }

    fn binding(
        &self,
        snapshot: &Snapshot,
        order: &ReadyOrder<'_>,
        obs: Observation,
    ) -> Result<Binding> {
        let relay = order.relay;
        // Spliff.Witness.lot always serializes quantities in A,B order.
        let (a, b) = match relay.statement()[S_ASSET] {
            0 => (order.sold, order.received),
            1 => (order.received, order.sold),
            _ => return Err("unsupported mint".into()),
        };
        let lot_commitment = sha(&[&[0x34], &a.to_le_bytes(), &b.to_le_bytes(), &order.lot_salt]);
        let o = record(
            snapshot,
            self.program,
            order.order,
            ORDER_DATA_LEN,
            MAGIC_ORDER_U64,
        )?;
        require(
            relay.action() == FILL_ORDER
                && order.lot_salt != [0; 32]
                && relay.slot() == obs.slot
                && relay.price() == obs.price_e6
                && relay.confidence() == obs.conf_e6
                && word(o, O_OFF_STATUS) == ORDER_STATUS_ACTIVE as u64
                && word(o, O_GENERATION) < u64::MAX
                && bytes::<32>(o, O_ID) == order.order.to_bytes()
                && bytes::<32>(o, O_OFF_VAULT) == self.vault.to_bytes()
                && bytes::<32>(o, O_OFF_POLICY_ROOT) == relay.policy()
                && bytes::<32>(relay.statement(), S_DOMAIN)
                    == sha(&[
                        self.program.as_ref(),
                        self.vault.as_ref(),
                        order.order.as_ref(),
                        &o[O_ESCROW..O_LAST_SLOT + 8],
                        &lot_commitment,
                    ]),
            "stale or unrelated order",
        )?;
        let rc = record(
            snapshot,
            self.program,
            order.receipt,
            RECEIPT_LEN,
            MAGIC_RECEIPT,
        )?;
        let page = record(
            snapshot,
            self.program,
            order.scratch,
            SCRATCH_LEN,
            MAGIC_SCRATCH_U64,
        )?;
        require(
            word(rc, RC_STATUS) == 2
                && word(rc, RC_CURSOR) == SPLIFF_KAPPA as u64
                && bytes::<32>(rc, RC_SCRATCH) == order.scratch.to_bytes()
                && bytes::<32>(rc, RC_DIGEST) == relay.statement_hash
                && &rc[RC_STATEMENT..RC_TRANSCRIPT] == relay.statement()
                && bytes::<32>(rc, RC_PROOF_HASH) == relay.proof_hash
                && word(page, PAGE_SEALED) == 2
                && bytes::<32>(page, PAGE_HASH) == relay.proof_hash
                && bytes::<32>(page, 8) == order.payer.to_bytes(),
            "unready or mismatched receipt",
        )?;
        let spent = relay
            .nullifiers()
            .map(|nf| spent_address(self.program, self.vault, &nf));
        require(
            spent.iter().all(|k| !snapshot.contains_key(k)),
            "already spent",
        )?;
        Ok(Binding {
            order: order.order,
            payer: order.payer,
            receipt: order.receipt,
            scratch: order.scratch,
            spent,
            digest: relay.statement_hash,
            lot_commitment,
        })
    }

    /// One bucket per vault and authenticated observation. Reject the entire
    /// bucket on a conflicting, ineligible, stale or nonintegral order.
    pub fn plan(
        &self,
        snapshot: &Snapshot,
        orders: &[ReadyOrder<'_>],
        clock_slot: u64,
        now: i64,
    ) -> Result<BatchPlan> {
        let slot = orders.first().ok_or("empty batch")?.relay.slot();
        let v = record(
            snapshot,
            self.program,
            self.vault,
            VAULT_DATA_LEN,
            MAGIC_VAULT_U64,
        )?;
        let mints = public_keys(v, [V_MINT_A, V_MINT_B]);
        let reserves = public_keys(v, [V_OFF_RESERVE_ATA, V_RESERVE_B]);
        require(
            bytes::<32>(v, V_OFF_AUTHORITY) == self.authority().to_bytes()
                && mints[0] != mints[1]
                && reserves[0] != reserves[1],
            "invalid vault pair",
        )?;
        let mut seen = HashSet::new();
        require(
            [
                self.program,
                self.vault,
                self.pyth,
                self.authority(),
                TOKEN,
                solana_system_interface::program::ID,
                mints[0],
                mints[1],
                reserves[0],
                reserves[1],
            ]
            .into_iter()
            .all(|k| seen.insert(k)),
            "aliased vault accounts",
        )?;
        for o in orders {
            require(!seen.contains(&o.payer), "aliased payer")?;
        }
        seen.extend(orders.iter().map(|o| o.payer));
        for (key, decimals) in mints
            .into_iter()
            .zip([self.decimals.d_a, self.decimals.d_b])
        {
            let mint = snapshot.get(&key).ok_or("missing mint")?;
            require(
                mint.owner == TOKEN
                    && mint.lamports > 0
                    && mint.data.len() == 82
                    && (key != WSOL || decimals == 9)
                    && mint.data[44] == decimals
                    && mint.data[45] == 1,
                "mint decimals or profile mismatch",
            )?;
        }
        let price = snapshot.get(&self.pyth).ok_or("missing Pyth observation")?;
        let obs = price_update_v2(
            price.owner,
            &price.data,
            &bytes(v, V_OFF_PYTH_FEED),
            slot,
            now,
        )?;
        require(
            StagingWindowPolicy::valid(slot, clock_slot, obs.publish_time, now),
            "stale statement",
        )?;
        let lot = self.decimals.exact_lot(obs.price_e6)?;
        let mut bindings = Vec::with_capacity(orders.len());
        let mut queues = [VecDeque::new(), VecDeque::new()];
        let mut totals = [0u64; 2];
        for order in orders {
            let binding = self.binding(snapshot, order, obs)?;
            let anchor = bytes::<32>(order.relay.statement(), S_ANCHOR);
            require(
                v[V_HISTORY..].chunks_exact(32).any(|root| root == anchor),
                "unknown anchor",
            )?;
            require(
                [
                    binding.order,
                    binding.receipt,
                    binding.scratch,
                    binding.spent[0],
                    binding.spent[1],
                ]
                .into_iter()
                .all(|key| seen.insert(key)),
                "conflicting order accounts or nullifiers",
            )?;
            let side = match order.relay.statement()[S_ASSET] {
                0 => Side::SellA,
                1 => Side::BuyA,
                _ => return Err("unsupported mint".into()),
            };
            let i = side.input();
            let n = order.sold / lot[i];
            let pair = amounts(n, lot)?;
            require(
                n > 0
                    && pair[i] == order.sold
                    && pair[1 - i] == order.received
                    && order.min_out > 0
                    && order.received >= order.min_out
                    && self.decimals.slippage(
                        side,
                        order.sold,
                        order.received,
                        obs.price_e6,
                        order.slip_bps,
                    )?,
                "fill misses midpoint, maker floor or slippage limit",
            )?;
            totals[i] = totals[i].checked_add(n).ok_or("batch overflow")?;
            queues[i].push_back((order.order, n));
            bindings.push(binding);
        }
        let [mut sellers, mut buyers] = queues;
        let mut crosses = Vec::new();
        while let (Some((seller, sell)), Some((buyer, buy))) =
            (sellers.front_mut(), buyers.front_mut())
        {
            let n = (*sell).min(*buy);
            let [amount_a, amount_b] = amounts(n, lot)?;
            crosses.push(Cross {
                seller: *seller,
                buyer: *buyer,
                amount_a,
                amount_b,
            });
            *sell -= n;
            *buy -= n;
            if *sell == 0 {
                sellers.pop_front();
            }
            if *buy == 0 {
                buyers.pop_front();
            }
        }
        let quote = if totals[0] == totals[1] {
            None
        } else {
            let side = if totals[0] > totals[1] {
                Side::SellA
            } else {
                Side::BuyA
            };
            let i = side.input();
            let pair = amounts(totals[0].abs_diff(totals[1]), lot)?;
            Some(QuoteRequest {
                side,
                input_mint: mints[i],
                output_mint: mints[1 - i],
                max_vault_debit: pair[i],
                min_vault_credit: pair[1 - i],
            })
        };
        let plan = BatchPlan {
            market: *self,
            observation: obs,
            mints,
            reserves,
            orders: bindings,
            crosses,
            quote,
        };
        let pre = plan.balances(snapshot)?;
        for i in 0..2 {
            let sold = totals[i]
                .checked_mul(lot[i])
                .ok_or("gross input overflow")?;
            require(
                sold <= pre.liabilities[i] && pre.liabilities[i] <= pre.reserves[i],
                "unfunded batch",
            )?;
        }
        if let Some(q) = quote {
            let j = 1 - q.side.input();
            pre.reserves[j]
                .checked_add(q.min_vault_credit)
                .ok_or("credit overflow")?;
        }
        Ok(plan)
    }
}

/// Balances in mint order [A, B]. Only authenticated, same-bank account
/// reads of the pinned vault and reserves should be used as inputs.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct VaultBalances {
    pub reserves: [u64; 2],
    pub liabilities: [u64; 2],
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SwapEffects {
    pub liabilities: [u64; 2],
    pub unused_input: u64,
    pub surplus: u64,
}

impl QuoteRequest {
    /// Evaluate after the router returns, before distributing improvement.
    /// Both overflows and saturated subtractions would invalidate this check.
    pub fn verify_post_swap(self, pre: VaultBalances, post: [u64; 2]) -> Result<SwapEffects> {
        let i = self.side.input();
        let j = 1 - i;
        let mut liabilities = pre.liabilities;
        require(
            self.input_mint != self.output_mint
                && self.max_vault_debit > 0
                && self.min_vault_credit > 0
                && (0..2).all(|k| liabilities[k] <= pre.reserves[k]),
            "invalid pre-swap backing",
        )?;
        liabilities[i] = liabilities[i]
            .checked_sub(self.max_vault_debit)
            .ok_or("unfunded debit")?;
        liabilities[j] = liabilities[j]
            .checked_add(self.min_vault_credit)
            .ok_or("liability overflow")?;
        let floor = pre.reserves[i]
            .checked_sub(self.max_vault_debit)
            .ok_or("reserve underflow")?;
        let credit = pre.reserves[j]
            .checked_add(self.min_vault_credit)
            .ok_or("reserve overflow")?;
        Ok(SwapEffects {
            liabilities,
            unused_input: post[i].checked_sub(floor).ok_or("excessive vault debit")?,
            surplus: post[j]
                .checked_sub(credit)
                .ok_or("insufficient vault credit")?,
        })
    }
}

pub struct RouterCpi<'a> {
    /// Pin this independently of the quote provider.
    pub expected_program: Address,
    /// Dedicated token account funded only with this swap's bounded input.
    pub source: Address,
    pub route: &'a ExternalDexRoute,
}

impl BatchPlan {
    pub fn crosses(&self) -> &[Cross] {
        &self.crosses
    }

    pub fn quote_request(&self) -> Option<QuoteRequest> {
        self.quote
    }

    pub fn swap_authority(&self) -> Address {
        Address::find_program_address(
            &[
                b"smash-swap",
                self.market.vault.as_ref(),
                &self.orders[0].digest,
            ],
            &self.market.program,
        )
        .0
    }

    pub fn balances(&self, snapshot: &Snapshot) -> Result<VaultBalances> {
        let v = record(
            snapshot,
            self.market.program,
            self.market.vault,
            VAULT_DATA_LEN,
            MAGIC_VAULT_U64,
        )?;
        let authority = self.market.authority().to_bytes();
        require(
            bytes::<32>(v, V_OFF_AUTHORITY) == authority
                && public_keys(v, [V_MINT_A, V_MINT_B]) == self.mints
                && public_keys(v, [V_OFF_RESERVE_ATA, V_RESERVE_B]) == self.reserves,
            "changed vault binding",
        )?;
        let mut reserves = [0; 2];
        for (i, amount) in reserves.iter_mut().enumerate() {
            let token = snapshot.get(&self.reserves[i]).ok_or("missing reserve")?;
            let data = &token.data;
            require(
                token.owner == TOKEN
                    && token.lamports > 0
                    && data.len() == SPL_TOKEN_DATA_LEN
                    && data[SPL_OFF_STATE] == 1
                    && bytes::<32>(data, SPL_OFF_MINT) == self.mints[i].to_bytes()
                    && bytes::<32>(data, SPL_OFF_OWNER) == authority
                    && [72, 129].iter().all(|at| bytes::<4>(data, *at) == [0; 4]),
                "invalid reserve profile",
            )?;
            *amount = word(data, SPL_OFF_AMOUNT);
            let native = u32::from_le_bytes(bytes(data, 109));
            if self.mints[i] == WSOL {
                require(
                    native == 1 && token.lamports.checked_sub(word(data, 113)) == Some(*amount),
                    "unsynchronized native reserve",
                )?;
            } else {
                require(native == 0, "unexpected native reserve")?;
            }
        }
        Ok(VaultBalances {
            reserves,
            liabilities: [word(v, V_OFF_POOL_BAL), word(v, V_OFF_POOL_BAL + 8)],
        })
    }

    /// Check the committed liability words and token deltas, including any
    /// retained donation. A cross-only batch has no external obligations.
    pub fn verify_settlement(&self, before: &Snapshot, after: &Snapshot) -> Result<SwapEffects> {
        let pre = self.balances(before)?;
        let post = self.balances(after)?;
        let effects = if let Some(q) = self.quote {
            q.verify_post_swap(pre, post.reserves)?
        } else {
            require(
                (0..2).all(|i| {
                    pre.liabilities[i] <= pre.reserves[i] && pre.reserves[i] <= post.reserves[i]
                }),
                "unbacked internal cross",
            )?;
            SwapEffects {
                liabilities: pre.liabilities,
                unused_input: 0,
                surplus: 0,
            }
        };
        require(
            post.liabilities == effects.liabilities,
            "incorrect liability posting",
        )?;
        Ok(effects)
    }

    /// Proposed outer instruction. Accounts are vault, oracle, authority,
    /// token, system, mints, reserves, then six accounts per receipt. Only
    /// the trailing router metas may be forwarded. The sole inner signer is
    /// an isolated swap PDA. No payer or vault signer is lent to the router.
    pub fn settlement_instruction(&self, cpi: Option<RouterCpi<'_>>) -> Result<Step> {
        let mut accounts = vec![
            rw(self.market.vault),
            ro(self.market.pyth),
            ro(self.market.authority()),
            ro(TOKEN),
            ro(solana_system_interface::program::ID),
            ro(self.mints[0]),
            ro(self.mints[1]),
            rw(self.reserves[0]),
            rw(self.reserves[1]),
        ];
        let mut data = b"SPLFDEX1".to_vec();
        data.extend([
            self.market.decimals.d_a,
            self.market.decimals.d_b,
            self.orders.len().try_into()?,
        ]);
        for value in [
            self.observation.slot,
            self.observation.price_e6,
            self.observation.conf_e6,
        ] {
            data.extend(value.to_le_bytes());
        }
        data.extend(self.observation.publish_time.to_le_bytes());
        for b in &self.orders {
            accounts.extend([
                sign(b.payer),
                rw(b.receipt),
                rw(b.scratch),
                rw(b.order),
                rw(b.spent[0]),
                rw(b.spent[1]),
            ]);
            data.extend(b.digest);
            data.extend(b.lot_commitment);
        }
        match (self.quote, cpi) {
            (None, None) => data.push(0),
            (Some(q), Some(cpi)) => {
                let route = cpi.route;
                let auth = self.swap_authority();
                let dest = self.reserves[1 - q.side.input()];
                let router = route.program_id;
                let protected = |key: Address| {
                    accounts.iter().any(|m| m.pubkey == key) || key == self.market.program
                };
                require(
                    router == cpi.expected_program
                        && !protected(router)
                        && !protected(cpi.source)
                        && !protected(auth)
                        && router != auth
                        && router != cpi.source
                        && cpi.source != auth
                        && route.covers(q)
                        && !route.data.is_empty()
                        && route.data.len() <= V1_PACKET_BYTES,
                    "unacceptable route",
                )?;
                let mut seen = HashSet::new();
                for meta in &route.accounts {
                    let key = meta.pubkey;
                    let readonly = key == TOKEN || self.mints.contains(&key) || key == router;
                    require(
                        (seen.insert(key) || readonly)
                            && (key == auth) == meta.is_signer
                            && (!protected(key) || key == dest || readonly)
                            && (!(readonly || key == auth) || !meta.is_writable)
                            && (!(key == dest || key == cpi.source) || meta.is_writable),
                        "unsafe router privileges or alias",
                    )?;
                }
                require(
                    [auth, cpi.source, dest]
                        .into_iter()
                        .all(|k| seen.contains(&k)),
                    "missing swap account",
                )?;
                data.push(1 + q.side.input() as u8);
                for value in [
                    q.max_vault_debit,
                    q.min_vault_credit,
                    route.max_vault_debit,
                    route.min_vault_credit,
                ] {
                    data.extend(value.to_le_bytes());
                }
                data.push(route.accounts.len().try_into()?);
                // The first uploader is the solver. Both refunds go to
                // derived token accounts and are excluded from the CPI.
                let solver = self.orders[0].payer;
                let rewards = self.mints.map(|mint| {
                    Address::find_program_address(
                        &[solver.as_ref(), TOKEN.as_ref(), mint.as_ref()],
                        &ATA,
                    )
                    .0
                });
                require(
                    rewards
                        .iter()
                        .all(|k| !protected(*k) && !seen.contains(k) && *k != router),
                    "aliased solver token account",
                )?;
                accounts.extend([
                    ro(router),
                    ro(auth),
                    rw(cpi.source),
                    rw(rewards[0]),
                    rw(rewards[1]),
                ]);
                for meta in &route.accounts {
                    data.push(u8::from(meta.is_signer) | (u8::from(meta.is_writable) << 1));
                    accounts.push(AccountMeta {
                        is_signer: false,
                        ..meta.clone()
                    });
                }
                data.extend(&route.data);
            }
            _ => return Err("route must match residual".into()),
        }
        let step = Step {
            phase: Phase::Settle,
            instruction: Instruction {
                program_id: self.market.program,
                accounts,
                data,
            },
        };
        unsigned_packet(self.orders[0].payer, &step, Default::default())?;
        Ok(step)
    }
}
