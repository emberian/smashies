// SPDX-License-Identifier: AGPL-3.0-only
//! Deterministic delivery compatible with the Lean wallet. Use a fresh,
//! uniformly random message for each encapsulation. No timing guarantee.
use crate::{
    abi::{P_LS as Q, TAG_OWNER_PK, TAG_STEALTH},
    bytes, require,
    ring::*,
    sha, Digest, Result,
};
use subtle::ConstantTimeEq;
use zeroize::Zeroizing;

pub const ADDRESS_BYTES: usize = 48 + 2 * WIDTH;
pub const CIPHERTEXT_BYTES: usize = 3 * WIDTH + 16;
type Pair = [Poly; 2];
type Diversifier = [u8; 16];

fn block(seed: &Digest, label: u8, i: usize) -> Digest {
    sha(&[&[TAG_STEALTH, label], seed, &[i as u8]])
}
fn sample(seed: &Digest, label: u8) -> Poly {
    std::array::from_fn(|i| {
        let b = block(seed, label, i)[0];
        i64::from((b & 7).count_ones()) - i64::from(((b >> 3) & 7).count_ones())
    })
}
fn pair(seed: &Digest, label: u8) -> Pair {
    [sample(seed, label), sample(seed, label + 1)]
}
fn uniform(rho: &Digest, label: u8) -> Poly {
    std::array::from_fn(|i| {
        block(rho, label, i)
            .iter()
            .rev()
            .fold(0, |x, &b| (x * 256 + i64::from(b)) % Q)
    })
}
fn dot(v: &Pair, x: &Poly, y: &Poly) -> Poly {
    add(&product(&v[0], x), &product(&v[1], y))
}
fn transform(rho: &Digest, v: &Pair, e: &Pair, transpose: bool) -> Pair {
    let rows = if transpose {
        [[1, 3], [2, 4]]
    } else {
        [[1, 2], [3, 4]]
    };
    std::array::from_fn(|i| {
        let [a, b] = rows[i];
        add(&dot(v, &uniform(rho, a), &uniform(rho, b)), &e[i])
    })
}
fn mask(d: &Diversifier, m: &Digest) -> Diversifier {
    let h = sha(&[m]);
    std::array::from_fn(|i| d[i] ^ h[i])
}

fn derive_address(secret: &Pair, d: &Diversifier) -> Vec<u8> {
    let packed = Zeroizing::new(secret.map(|p| p.map(|x| (x + 3) as u8)));
    let derive = |label| sha(&[&[TAG_STEALTH, label], &packed[0], &packed[1], d]);
    let rho = sha(&[&[TAG_OWNER_PK], &derive(7)]);
    let t = transform(&rho, secret, &pair(&derive(8), 9), false);
    let mut out = Vec::with_capacity(ADDRESS_BYTES);
    out.extend(d);
    out.extend(rho);
    for p in &t {
        pack(&mut out, p);
    }
    out
}

pub fn address(view_key: &Digest, d: &Diversifier) -> Vec<u8> {
    derive_address(&Zeroizing::new(pair(view_key, 5)), d)
}
fn public_pair(address: &[u8]) -> Result<Pair> {
    require(
        address.len() == ADDRESS_BYTES,
        "invalid stealth address length",
    )?;
    Ok([
        read(&address[48..48 + WIDTH])?,
        read(&address[48 + WIDTH..])?,
    ])
}

pub fn encapsulate(address: &[u8], message: &Digest) -> Result<Vec<u8>> {
    let [x, y] = public_pair(address)?;
    let seed = Zeroizing::new(sha(&[message, &sha(&[address])]));
    let r = Zeroizing::new(pair(&seed, 11));
    let u = transform(&bytes(address, 16), &r, &pair(&seed, 13), true);
    let noise = sample(&seed, 15);
    let encoded =
        std::array::from_fn(|i| noise[i] + (Q / 2) * i64::from((message[i / 8] >> (i % 8)) & 1));
    let v = add(&dot(&r, &x, &y), &encoded);
    let mut out = Vec::with_capacity(CIPHERTEXT_BYTES);
    for p in [&u[0], &u[1], &v] {
        pack(&mut out, p);
    }
    out.extend(mask(&bytes(address, 0), message));
    Ok(out)
}

pub fn decapsulate(view_key: &Digest, cipher: &[u8]) -> Result<(Digest, Diversifier)> {
    require(
        cipher.len() == CIPHERTEXT_BYTES,
        "invalid ciphertext length",
    )?;
    let x = read(&cipher[..WIDTH])?;
    let y = read(&cipher[WIDTH..2 * WIDTH])?;
    let v = read(&cipher[2 * WIDTH..3 * WIDTH])?;
    let s = Zeroizing::new(pair(view_key, 5));
    let phase = Zeroizing::new(dot(&s, &x, &y));
    let mut m = Zeroizing::new([0u8; 32]);
    for (i, &c) in v.iter().enumerate() {
        let t = (c - phase[i]).rem_euclid(Q);
        m[i / 8] |= u8::from((t > Q / 4) & (t < Q - Q / 4)) << (i % 8);
    }
    let d = mask(&bytes(cipher, 3 * WIDTH), &m);
    let regenerated = encapsulate(&derive_address(&s, &d), &m)?;
    require(bool::from(regenerated.ct_eq(cipher)), "delivery rejected")?;
    Ok((*m, d))
}

/// Canonical report data for local and registered keepers. The verifier must independently authenticate the quote.
pub fn attestation_stealth_binding(
    platform: u64,
    measurement: &[u8],
    address: &[u8],
) -> Result<Digest> {
    require((1..=3).contains(&platform), "unknown TEE platform")?;
    require(
        measurement.len() == 48 && measurement != [0; 48],
        "invalid enclave measurement",
    )?;
    public_pair(address)?;
    Ok(sha(&[
        &[crate::abi::TAG_TEE_ATTEST as u8],
        &platform.to_le_bytes(),
        measurement,
        address,
    ]))
}
