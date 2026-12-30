// SPDX-License-Identifier: AGPL-3.0-only
//! Fixed-width binary PIR. Only the page, never the private offset, is routed.
use crate::{
    abi::*,
    bytes, dword,
    pir_server::{Epoch, SHARD_BYTES},
    require,
    ring::{self, Poly, WIDTH},
    sha, word, Digest, Result,
};
use base64::{engine::general_purpose::STANDARD, Engine};
use serde_json::{json, Value};
use solana_address::Address;

pub const HEADER: usize = 17;
pub const ONLINE_BYTES: usize = SHARD_BYTES * 10 / 8;
pub const HINT_BYTES: usize = VARIABLE * 256 * 19 / 8 + SHARD_BYTES - VARIABLE;
pub const STATELESS_QUERY: usize = HEADER + 32 + WIDTH * 256;
const VARIABLE: usize = 32 + 4 * 96;

fn uniform(seed: &[u8], label: u8) -> Poly {
    std::array::from_fn(|i| {
        sha(&[&[TAG_EPOCH_PIR, label], seed, &[i as u8]])
            .iter()
            .rev()
            .fold(0, |x, &y| (256 * x + i64::from(y)) % P_LS)
    })
}

fn switch(x: i64, bits: u32) -> u32 {
    let levels = 1i64 << bits;
    (((x.rem_euclid(P_LS) * levels + P_LS / 2) / P_LS) % levels) as u32
}

fn pack(out: &mut Vec<u8>, values: impl Iterator<Item = i64>, bits: u32) {
    let (mut acc, mut n) = (0u32, 0);
    for x in values {
        acc |= switch(x, bits) << n;
        n += bits;
        while n >= 8 {
            out.push(acc as u8);
            acc >>= 8;
            n -= 8;
        }
    }
    debug_assert_eq!(n, 0);
}

pub fn page(raw: &[u8]) -> Result<(u64, u32)> {
    require(
        raw.len() >= HEADER && (raw[13] == 0 || (raw[13] == 1 && raw[15..17] == [0, 0])),
        "invalid PIR header",
    )?;
    Ok((word(raw, 5), dword(raw, 13) as u32))
}

fn shared_path(epoch: &Epoch) -> Result<&[u8]> {
    let tail = &epoch.bytes()[VARIABLE..SHARD_BYTES];
    require(
        epoch
            .bytes()
            .chunks_exact(SHARD_BYTES)
            .all(|r| &r[VARIABLE..] == tail),
        "inconsistent page",
    )?;
    Ok(tail)
}

pub fn handle_pir_epoch(epoch: &Epoch, raw: &[u8]) -> Result<Vec<u8>> {
    require(
        raw.len() == HEADER && raw.starts_with(b"EPIR\0") && page(raw)?.1 == epoch.selector,
        "bad epoch request",
    )?;
    let tail = shared_path(epoch)?;
    let root = epoch.root();
    let seed = sha(&[&[TAG_EPOCH_PIR, 7], &root]);
    let packed = epoch.hint.get_or_init(|| {
        let a = uniform(&seed, 2);
        let mut out = Vec::with_capacity(HINT_BYTES);
        for r in 0..VARIABLE {
            let row = std::array::from_fn(|i| epoch.bytes()[i * SHARD_BYTES + r]);
            pack(&mut out, ring::product(&row, &a).into_iter(), 19);
        }
        out.extend_from_slice(tail);
        out
    });
    let mut out = Vec::with_capacity(HEADER + 64 + packed.len() + epoch.gap_tree.len());
    out.extend_from_slice(b"EPQH\0");
    out.extend_from_slice(&raw[5..]);
    out.extend_from_slice(&root);
    out.extend_from_slice(&seed);
    out.extend_from_slice(packed);
    out.extend_from_slice(&epoch.gap_tree);
    Ok(out)
}

pub fn handle_pir_query(epoch: &Epoch, raw: &[u8]) -> Result<Vec<u8>> {
    require(page(raw)?.1 == epoch.selector, "wrong PIR page")?;
    if raw.starts_with(b"EPQS\0") {
        return stateless(epoch, raw);
    }
    require(raw.starts_with(b"EPQQ\0"), "invalid query")?;
    let weights = ring::read(&raw[HEADER..])?;
    let rows = (0..SHARD_BYTES).map(|r| {
        weights
            .iter()
            .enumerate()
            .map(|(i, w)| w * i64::from(epoch.bytes()[i * SHARD_BYTES + r]))
            .sum::<i64>()
    });
    let mut out = Vec::with_capacity(5 + ONLINE_BYTES);
    out.extend_from_slice(b"EPQR\0");
    pack(&mut out, rows, 10);
    Ok(out)
}

// Four degree-256 ciphertexts cover 832 nibbles. The remaining twelve
// levels are identical for every leaf of an aligned page.
fn stateless(epoch: &Epoch, raw: &[u8]) -> Result<Vec<u8>> {
    require(
        raw.len() == STATELESS_QUERY && epoch.gap_tree.is_empty(),
        "invalid packed query",
    )?;
    let tail = shared_path(epoch)?;
    let mut u = [[0; 256]; 4];
    let mut v = u;
    for (i, ct) in raw[HEADER + 32..].chunks_exact(WIDTH).enumerate() {
        let b = ring::read(ct)?;
        let a = uniform(&raw[HEADER..HEADER + 32], i as u8);
        let record = &epoch.bytes()[i * SHARD_BYTES..][..VARIABLE];
        for block in 0..4 {
            let digits = std::array::from_fn(|j| {
                let pos = 256 * block + j;
                (record.get(pos / 2).copied().unwrap_or(0) >> (4 * (pos % 2))) & 15
            });
            u[block] = ring::add(&u[block], &ring::product(&digits, &a));
            v[block] = ring::add(&v[block], &ring::product(&digits, &b));
        }
    }
    let mut out = b"EPQP\0".to_vec();
    pack(&mut out, u.into_iter().flatten(), 14);
    pack(&mut out, v.into_iter().flatten(), 10);
    out.extend_from_slice(tail);
    Ok(out)
}

pub fn finalized_account(
    program: Address,
    key: Address,
    post: impl FnOnce(Value) -> Result<Value>,
) -> Result<Vec<u8>> {
    let res = post(json!({"jsonrpc":"2.0","id":1,"method":"getAccountInfo",
        "params":[key.to_string(),{"encoding":"base64","commitment":"finalized"}]}))?;
    let account = &res["result"]["value"];
    require(
        res["jsonrpc"] == "2.0"
            && res["id"] == 1
            && res.get("error").is_none()
            && account["owner"] == program.to_string()
            && account["executable"] == false
            && account["data"][1] == "base64",
        "unexpected finalized account",
    )?;
    Ok(STANDARD.decode(account["data"][0].as_str().ok_or("missing account")?)?)
}

pub fn notes(
    leaves: &[Digest],
    first: u32,
    id: u64,
    vault: Address,
    account: Address,
    data: &[u8],
) -> Result<Epoch> {
    pinned(Epoch::from_leaves(leaves, first)?, id, vault, account, data)
}

/// Load an archived page without materializing a full historical tree.
pub fn archived(
    records: Vec<u8>,
    first: u32,
    id: u64,
    vault: Address,
    account: Address,
    data: &[u8],
) -> Result<Epoch> {
    pinned(Epoch::read_page(first, records)?, id, vault, account, data)
}

fn pinned(db: Epoch, id: u64, vault: Address, account: Address, data: &[u8]) -> Result<Epoch> {
    let root = db.root();
    let valid = if account == vault {
        data.len() == VAULT_DATA_LEN
            && word(data, 0) == MAGIC_VAULT_U64 as u64
            && word(data, V_OFF_LEAF_COUNT) >> 34 == id
            && data[V_HISTORY..].chunks_exact(32).any(|x| x == root)
    } else {
        data.len() == EPOCH_ROOT_LEN
            && word(data, 0) == MAGIC_EPOCH_ROOT as u64
            && &data[E_VAULT..E_EPOCH] == vault.as_ref()
            && word(data, E_EPOCH) == id
            && bytes::<32>(data, E_ROOT) == root
    };
    require(valid && root != [0; 32], "unanchored note tree")?;
    Ok(db)
}

/// Note pages are 256-aligned. Reserve low byte 1 for active gap shards.
pub fn gap_selector(shard: u8) -> u32 {
    1 + 256 * u32::from(shard)
}

/// Replay chronological splits and bind the ordered digests to the active binary root.
pub fn gaps(
    spent: &[Digest],
    window: u64,
    shard: u8,
    vault: Address,
    data: &[u8],
) -> Result<Epoch> {
    require(
        data.len() == TACHYON_LEN
            && word(data, 0) == MAGIC_TACHYON as u64
            && &data[8..T_SHARD] == vault.as_ref()
            && data[T_SHARD] == shard
            && word(data, T_WINDOW) == window
            && (1..=24).contains(&data[T_DEPTH])
            && spent.len() < 256
            && spent.iter().all(|nf| nf[0] == shard && *nf != [0; 32]),
        "invalid gap page",
    )?;
    let mut state = crate::settlement::Shard::new(shard, data[T_DEPTH])?;
    for nf in spent {
        state = state.propose(*nf)?.0;
    }
    let (root, mut leaves, tree) = state.active_gaps();
    require(bytes::<32>(data, T_ACTIVE) == root, "unanchored gap tree")?;
    leaves.resize(256, sha(&[&[TAG_TACHYON]]));
    let mut db = Epoch::build(&leaves)?;
    db.selector = gap_selector(shard);
    db.gap_tree = tree;
    Ok(db)
}
