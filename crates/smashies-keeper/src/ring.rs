// SPDX-License-Identifier: AGPL-3.0-only
use crate::{
    abi::{P_LS as Q, SPLIFF_RING_DEG as N},
    dword, require, Result,
};

pub type Poly = [i64; N];
pub const WIDTH: usize = N * 4;

pub fn read(raw: &[u8]) -> Result<Poly> {
    require(raw.len() == WIDTH, "invalid polynomial length")?;
    let p = std::array::from_fn(|i| dword(raw, 4 * i) as i64);
    require(p.iter().all(|x| *x < Q), "noncanonical coefficient")?;
    Ok(p)
}

pub fn pack(out: &mut Vec<u8>, p: &Poly) {
    for &n in p {
        out.extend_from_slice(&(n as u32).to_le_bytes());
    }
}

// Inputs are canonical residues or short signed coefficients. Accumulate
// before folding X^256 = -1. Each coefficient needs at most 71 signed bits.
pub fn product<T: Copy + Into<i128>>(a: &[T; N], b: &Poly) -> Poly {
    let mut t = [0i128; 2 * N];
    for (i, &x) in a.iter().enumerate() {
        let x = x.into();
        for (acc, &y) in t[i..i + N].iter_mut().zip(b) {
            *acc += x * i128::from(y);
        }
    }
    std::array::from_fn(|i| (t[i] - t[i + N]).rem_euclid(Q.into()) as i64)
}

pub fn add(a: &Poly, b: &Poly) -> Poly {
    std::array::from_fn(|i| (a[i] + b[i]).rem_euclid(Q))
}
