// SPDX-License-Identifier: AGPL-3.0-only
//! Public relay scheduling and private trigger evaluation. An embedding
//! application supplies authenticated account reads and image policy.
use crate::{
    abi::*, bytes, require, stealth, transport::ChainTransport, word, Digest, Relay, Result,
};
use aes_gcm_siv::{
    aead::{AeadInPlace, KeyInit},
    Aes256GcmSiv,
};
use serde::{Deserialize, Serialize};
use solana_address::Address;
use zeroize::{Zeroize, ZeroizeOnDrop, Zeroizing};

pub const PYTH_OWNER: Address =
    Address::from_str_const("rec5EKMGg6MxZYaMdyBfgwp4d5rB9T1VQH5pJv5LtFJ");
const CLOCK: Address = Address::from_str_const("SysvarC1ock11111111111111111111111111111111");
const SCALE: i128 = 1_000_000;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Observation {
    pub slot: u64,
    pub price_e6: u64,
    pub conf_e6: u64,
    pub publish_time: i64,
}

pub fn price_update_v2(
    owner: Address,
    data: &[u8],
    feed: &Digest,
    slot: u64,
    now: i64,
) -> Result<Observation> {
    require(
        owner == PYTH_OWNER
            && data.len() == PYTH_DATA_LEN
            && word(data, 0) == PYTH_DISCRIMINATOR as u64
            && data[PYTH_FEED - 1] == 1
            && &data[PYTH_FEED..PYTH_PRICE] == feed,
        "invalid Pyth account, verification level or feed",
    )?;
    let p = word(data, PYTH_PRICE);
    let c = word(data, PYTH_CONF);
    require(
        p <= i64::MAX as u64 && c <= p / 100,
        "invalid price or confidence",
    )?;
    let publish_time = i64::from_le_bytes(bytes(data, PYTH_TIME));
    require(
        publish_time >= 0 && now >= publish_time && now - publish_time <= 30,
        "future or stale Pyth price",
    )?;
    let (price_e6, conf_e6) = match i32::from_le_bytes(bytes(data, PYTH_EXP)) {
        -6 => (p, c),
        -8 => (p / 100, (c + p % 100).div_ceil(100)),
        _ => return Err("unsupported Pyth exponent".into()),
    };
    require(price_e6 > conf_e6, "nonpositive lower confidence bound")?;
    Ok(Observation {
        slot,
        price_e6,
        conf_e6,
        publish_time,
    })
}

pub fn watch(
    chain: &mut impl ChainTransport,
    program: Address,
    vault: Address,
    pyth: Address,
) -> Result<Observation> {
    let snapshot = chain.accounts(&[vault, pyth, CLOCK])?;
    let v = snapshot.get(&vault).ok_or("missing vault")?;
    let c = snapshot.get(&CLOCK).ok_or("missing Clock")?;
    let p = snapshot.get(&pyth).ok_or("missing Pyth account")?;
    require(
        v.owner == program
            && v.data.len() == VAULT_DATA_LEN
            && word(&v.data, 0) == MAGIC_VAULT_U64 as u64
            && c.data.len() == 40,
        "invalid vault or Clock",
    )?;
    price_update_v2(
        p.owner,
        &p.data,
        &bytes(&v.data, V_OFF_PYTH_FEED),
        word(&c.data, 0),
        i64::from_le_bytes(bytes(&c.data, 32)),
    )
}

pub fn ready(relay: &Relay, slot: u64, price: Option<Observation>) -> bool {
    if relay.price() == 0 {
        return relay.slot() == 0 || relay.slot() == slot;
    }
    price.is_some_and(|p| {
        p.slot == slot
            && slot
                .checked_sub(relay.slot())
                .is_some_and(|age| age <= MAX_STAGING_SLOTS as u64)
            && relay.price() == p.price_e6
            && relay.confidence() == p.conf_e6
    })
}

/// One-shot queue. A failed callback keeps the relay for reconciliation.
/// Successful submission retires conflicting siblings using the same spend.
#[derive(Default)]
pub struct BlindQueue(Vec<Relay>);
impl BlindQueue {
    pub fn enqueue(&mut self, r: Relay) {
        if !self
            .0
            .iter()
            .any(|other| other.statement_hash == r.statement_hash)
        {
            self.0.push(r);
        }
    }
    pub fn tick(
        &mut self,
        slot: u64,
        price: Option<Observation>,
        mut submit: impl FnMut(&Relay) -> Result<()>,
    ) -> Result<usize> {
        let mut count = 0;
        while let Some(r) = self.0.iter().find(|r| ready(r, slot, price)) {
            submit(r)?;
            let nf = r.nullifiers();
            self.0
                .retain(|other| !other.nullifiers().iter().any(|n| nf.contains(n)));
            count += 1;
        }
        Ok(count)
    }
}

#[derive(Serialize, Deserialize, Zeroize, ZeroizeOnDrop)]
#[serde(deny_unknown_fields)]
pub struct Band {
    pub lower: u64,
    pub upper: u64,
    pub regimes: Digest,
}
impl Band {
    fn permits(&self, p: Observation) -> bool {
        let vol = (u128::from(p.conf_e6) * 10000)
            .div_ceil(p.price_e6.into())
            .min(15);
        let bit = ((p.slot / 9000 % 16) * 16 + vol as u64) as usize;
        (self.lower..=self.upper).contains(&p.price_e6)
            && self.regimes[bit / 8] & (1 << (bit % 8)) != 0
    }
}

#[derive(Serialize, Deserialize, Zeroize, ZeroizeOnDrop)]
#[serde(deny_unknown_fields)]
pub struct Position {
    pub maturity: u64,
    pub long: u64,
    pub short: u64,
    pub entry_long: u64,
    pub entry_short: u64,
    pub collateral: u64,
    pub gain_cap: u64,
    pub snapshot: [i64; 2],
}
impl Position {
    fn heartbeat(&self, p: Observation, funding: [i64; 2]) -> Option<Event> {
        let (long, short, price) = (
            i128::from(self.long),
            i128::from(self.short),
            i128::from(p.price_e6),
        );
        let delta = |i: usize| i128::from(funding[i]) - i128::from(self.snapshot[i]);
        let cost = long
            .checked_mul(delta(0))?
            .checked_add(short.checked_mul(delta(1))?)?
            .div_euclid(SCALE);
        let pnl = long
            .checked_mul(price - i128::from(self.entry_long))?
            .div_euclid(SCALE)
            .checked_add(
                short
                    .checked_mul(i128::from(self.entry_short) - price)?
                    .div_euclid(SCALE),
            )?
            .checked_sub(cost)?;
        let cap = self.collateral.checked_add(self.gain_cap)?;
        let equity = pnl
            .checked_add(self.collateral.into())?
            .clamp(0, cap.into());
        let gross = (u128::from(self.long) + u128::from(self.short))
            .checked_mul(p.price_e6.into())?
            .div_ceil(SCALE as u128);
        let next = p.slot.checked_add(PERP_LEASE_SLOTS as u64)?;
        if next <= self.maturity || equity as u128 * 10000 < gross * PERP_MM_BPS as u128 {
            return None;
        }
        Some(Event {
            action: ACT_PERP_SETTLE as u8,
            branch: 1,
            next_slot: next,
        })
    }
}

#[derive(Serialize, Deserialize, Zeroize, ZeroizeOnDrop)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum Trigger {
    Limit {
        band: Band,
    },
    Oco {
        primary: Band,
        alternate: Band,
    },
    Dca {
        band: Band,
        interval: u64,
        last_slot: Option<u64>,
        remaining_slices: u64,
    },
    Perp {
        position: Position,
        renew_at: u64,
    },
}

#[derive(Serialize, Deserialize, Zeroize, ZeroizeOnDrop)]
#[serde(deny_unknown_fields)]
pub struct Policy {
    pub trigger: Trigger,
    pub earliest: u64,
    pub expiry: u64,
    pub max_conf_bps: u64,
}
#[derive(Debug, PartialEq, Eq)]
pub struct Event {
    pub action: u8,
    pub branch: u8,
    pub next_slot: u64,
}
impl Policy {
    pub fn evaluate(&self, p: Observation, funding: [i64; 2]) -> Option<Event> {
        if p.price_e6 <= p.conf_e6
            || p.slot < self.earliest
            || p.slot > self.expiry
            || self.max_conf_bps > 10000
            || u128::from(p.conf_e6) * 10000
                > u128::from(p.price_e6) * u128::from(self.max_conf_bps)
        {
            return None;
        }
        let fill = |branch, next_slot| {
            Some(Event {
                action: 5,
                branch,
                next_slot,
            })
        };
        match &self.trigger {
            Trigger::Limit { band } if band.permits(p) => fill(0, 0),
            Trigger::Oco { primary, alternate } => {
                if primary.permits(p) {
                    fill(0, 0)
                } else if alternate.permits(p) {
                    fill(1, 0)
                } else {
                    None
                }
            }
            Trigger::Dca {
                band,
                interval,
                last_slot,
                remaining_slices,
            } if band.permits(p) && *interval > 0 && *remaining_slices > 0 => {
                if let Some(last) = last_slot {
                    if p.slot < last.checked_add(*interval)? {
                        return None;
                    }
                }
                if *remaining_slices == 1 {
                    fill(0, 0)
                } else {
                    fill(128, p.slot.checked_add(*interval)?)
                }
            }
            Trigger::Perp { position, renew_at } => {
                if p.slot > position.maturity {
                    Some(Event {
                        action: ACT_PERP_EXPIRE as u8,
                        branch: 0,
                        next_slot: 0,
                    })
                } else if p.slot >= *renew_at {
                    position.heartbeat(p, funding)
                } else {
                    None
                }
            }
            _ => None,
        }
    }
}

const OPENING_MAGIC: &[u8; 8] = b"SPLFMIN1";
const OPENING_LIMIT: usize = 65536;

impl crate::dregg::VerifiedKeeper<'_> {
    fn fresh(&self) -> Result<()> {
        require(
            self.issued.elapsed().as_secs() < 120,
            "expired keeper verification",
        )
    }

    /// Seal one opening in the same format as the browser and native wallet.
    pub fn seal_minismash(self, opening: &[u8]) -> Result<Vec<u8>> {
        self.fresh()?;
        require(
            (1..=OPENING_LIMIT).contains(&opening.len()),
            "invalid opening length",
        )?;
        let mut secret = Zeroizing::new([0; 32]);
        let mut nonce = [0; 12];
        getrandom::fill(&mut *secret).map_err(|_| "secret generation failed")?;
        getrandom::fill(&mut nonce).map_err(|_| "nonce generation failed")?;
        let delivery = stealth::encapsulate(self.address, &secret)?;
        let mut encrypted = Zeroizing::new(opening.to_vec());
        aes_gcm::Aes256Gcm::new((&*secret).into())
            .encrypt_in_place((&nonce).into(), &self.binding, &mut *encrypted)
            .map_err(|_| "opening encryption failed")?;
        Ok([OPENING_MAGIC.as_slice(), &delivery, &nonce, &encrypted].concat())
    }
}

/// Local encrypted job format, independent of the relay and stealth wires.
pub struct Bundle {
    pub delivery: Vec<u8>,
    pub nonce: [u8; 12],
    pub encrypted: Vec<u8>,
}
impl Bundle {
    /// Supply a fresh random delivery secret and nonce for each job.
    pub fn seal_registered(
        keeper: &crate::dregg::VerifiedKeeper<'_>,
        secret: &Digest,
        nonce: [u8; 12],
        policy: &Policy,
        job: &[u8],
    ) -> Result<Self> {
        keeper.fresh()?;
        Self::seal_bound(keeper.binding, keeper.address, secret, nonce, policy, job)
    }

    fn seal_bound(
        binding: Digest,
        address: &[u8],
        secret: &Digest,
        nonce: [u8; 12],
        policy: &Policy,
        job: &[u8],
    ) -> Result<Self> {
        let delivery = stealth::encapsulate(address, secret)?;
        let encoded = Zeroizing::new(serde_json::to_vec(policy)?);
        let mut data = Zeroizing::new(Vec::new());
        data.extend(u32::try_from(encoded.len())?.to_le_bytes());
        data.extend_from_slice(&encoded);
        data.extend_from_slice(job);
        Aes256GcmSiv::new(secret.into())
            .encrypt_in_place((&nonce).into(), &binding, &mut *data)
            .map_err(|_| "job sealing failed")?;
        Ok(Self {
            delivery,
            nonce,
            encrypted: std::mem::take(&mut data),
        })
    }
}
pub struct Runner {
    key: Zeroizing<Digest>,
    diversifier: [u8; 16],
    binding: Digest,
}
impl Runner {
    pub fn from_registered(
        view_key: Digest,
        diversifier: [u8; 16],
        keeper: &crate::dregg::VerifiedKeeper<'_>,
    ) -> Result<Self> {
        keeper.fresh()?;
        let key = Zeroizing::new(view_key);
        require(
            stealth::address(&key, &diversifier) == keeper.address,
            "registered address mismatch",
        )?;
        Ok(Self {
            key,
            diversifier,
            binding: keeper.binding,
        })
    }

    /// Open a recipient-encrypted browser or iOS file inside the keeper.
    /// Keep the plaintext within the supplied trusted callback.
    pub fn with_minismash<T>(
        &self,
        envelope: &[u8],
        consume: impl FnOnce(&[u8]) -> Result<T>,
    ) -> Result<T> {
        const HEAD: usize = 8 + stealth::CIPHERTEXT_BYTES;
        require(
            (HEAD + 12 + 17..=HEAD + 12 + 16 + OPENING_LIMIT).contains(&envelope.len())
                && &envelope[..8] == OPENING_MAGIC,
            "invalid encrypted opening",
        )?;
        let (key, d) = stealth::decapsulate(&self.key, &envelope[8..HEAD])?;
        let key = Zeroizing::new(key);
        require(d == self.diversifier, "wrong opening recipient")?;
        let mut opening = Zeroizing::new(envelope[HEAD + 12..].to_vec());
        aes_gcm::Aes256Gcm::new((&*key).into())
            .decrypt_in_place(
                (&bytes::<12>(envelope, HEAD)).into(),
                &self.binding,
                &mut *opening,
            )
            .map_err(|_| "invalid encrypted opening")?;
        consume(&opening)
    }
    /// The callback runs inside the trusted boundary. Return only the
    /// witness-free result to a host. An obsolete job needs a fresh bundle.
    pub fn tick(
        &self,
        bundle: &Bundle,
        price: Observation,
        funding: [i64; 2],
        on_fire: impl FnOnce(Event, &[u8]) -> Result<()>,
    ) -> Result<bool> {
        let (secret, d) = stealth::decapsulate(&self.key, &bundle.delivery)?;
        let secret = Zeroizing::new(secret);
        require(d == self.diversifier, "wrong recipient")?;
        let mut raw = Zeroizing::new(bundle.encrypted.clone());
        Aes256GcmSiv::new((&*secret).into())
            .decrypt_in_place((&bundle.nonce).into(), &self.binding, &mut *raw)
            .map_err(|_| "invalid encrypted job")?;
        require(raw.len() >= 4, "truncated job")?;
        let size = crate::dword(&raw, 0);
        let (encoded, job) = raw[4..]
            .split_at_checked(size)
            .ok_or("invalid job length")?;
        let policy: Policy = serde_json::from_slice(encoded).map_err(|_| "invalid trigger")?;
        if let Some(event) = policy.evaluate(price, funding) {
            on_fire(event, job)?;
            Ok(true)
        } else {
            Ok(false)
        }
    }
}
