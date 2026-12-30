// SPDX-License-Identifier: AGPL-3.0-only
#![forbid(unsafe_code)]

pub mod abi {
    include!(concat!(env!("OUT_DIR"), "/params.rs"));
    include!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../target/deploy/abi.rs"
    ));
}

pub mod crank;
pub mod dregg;
pub mod external_dex;
pub mod http;
pub mod pir;
pub mod pir_server;
mod ring;
pub mod settlement;
pub mod stealth;
pub mod tee;
pub mod transport;
pub mod triggers;
mod wire;

pub use stealth::attestation_stealth_binding;
pub use wire::{hex, unhex, Relay};
pub type Digest = [u8; 32];
pub type Result<T> = std::result::Result<T, Box<dyn std::error::Error + Send + Sync>>;

pub fn sha(parts: &[&[u8]]) -> Digest {
    use sha2::{Digest, Sha256};
    let mut hash = Sha256::new();
    for part in parts {
        hash.update(part);
    }
    hash.finalize().into()
}

fn require(ok: bool, why: &'static str) -> Result<()> {
    if !ok {
        return Err(why.into());
    }
    Ok(())
}

// Internal readers are used only after the enclosing record has been sized.
fn bytes<const N: usize>(data: &[u8], at: usize) -> [u8; N] {
    data[at..at + N].try_into().expect("fixed field")
}
fn word(data: &[u8], at: usize) -> u64 {
    u64::from_le_bytes(bytes(data, at))
}
fn dword(data: &[u8], at: usize) -> usize {
    u32::from_le_bytes(bytes(data, at)) as usize
}
