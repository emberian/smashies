// SPDX-License-Identifier: AGPL-3.0-only
use crate::{abi::*, bytes, require, sha, word, Digest, Result};
use serde::{Deserialize, Serialize};

pub fn hex(data: &[u8]) -> String {
    const DIGITS: &[u8] = b"0123456789abcdef";
    let mut out = String::with_capacity(data.len() * 2);
    for &b in data {
        out.push(DIGITS[(b >> 4) as usize] as char);
        out.push(DIGITS[(b & 15) as usize] as char);
    }
    out
}

pub fn unhex(s: &str) -> Result<Vec<u8>> {
    require(
        s.len().is_multiple_of(2)
            && s.bytes()
                .all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase()),
        "expected lowercase hex",
    )?;
    (0..s.len())
        .step_by(2)
        .map(|i| Ok(u8::from_str_radix(&s[i..i + 2], 16)?))
        .collect()
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Envelope {
    version: u8,
    statement: String,
    proof: String,
}

/// Structural checks only. The guest still has to verify the proof.
pub struct Relay {
    statement: [u8; SPLIFF_STATEMENT_BYTES],
    proof: Vec<u8>,
    pub(crate) proof_hash: Digest,
    pub(crate) statement_hash: Digest,
}

impl Relay {
    pub fn parse(raw: &[u8]) -> Result<Self> {
        let e: Envelope = serde_json::from_slice(raw)?;
        require(e.version == 1, "expected relay version 1")?;
        Self::new(&unhex(&e.statement)?, unhex(&e.proof)?)
    }

    pub fn encode(&self) -> Result<Vec<u8>> {
        Ok(serde_json::to_vec(&Envelope {
            version: 1,
            statement: hex(&self.statement),
            proof: hex(&self.proof),
        })?)
    }

    pub fn new(s: &[u8], proof: Vec<u8>) -> Result<Self> {
        require(
            s.len() == SPLIFF_STATEMENT_BYTES && proof.len() == PROOF_LEN,
            "incorrect SPLF lengths",
        )?;
        require(
            bytes::<4>(s, 0) == SPLIFF_PROOF_MAGIC_U32.to_le_bytes()
                && s[4] == 0
                && s[..5] == proof[..5]
                && proof[5..8] == [0; 3],
            "expected SPLF frame",
        )?;
        let a = s[S_ACTION];
        let branch = s[S_BRANCH];
        require(
            (1..=ACT_CROSS_MINI_PROP as u8).contains(&a)
                && s[S_ASSET] < NUM_SHIELDED_ASSETS
                && match a {
                    5 => matches!(branch, 0 | 1 | 128),
                    13 | 15 => branch <= 1,
                    16 => matches!(branch, 0 | 128),
                    _ => branch == 0,
                },
            "unsupported statement action, asset or branch",
        )?;
        require(
            (word(s, S_IN) > 0) == (a == 1)
                && (word(s, S_OUT) > 0) == (a == 3)
                && s[S_SLOT + 8..].iter().all(|b| *b == 0),
            "invalid public amounts or reserved words",
        )?;
        let key = |at| bytes::<32>(s, at);
        require(
            [S_DOMAIN, S_ANCHOR, S_NF0, S_NF1, S_CM0, S_CM1]
                .into_iter()
                .all(|at| key(at) != [0; 32])
                && key(S_NF0) != key(S_NF1)
                && key(S_CM0) != key(S_CM1),
            "invalid statement digests",
        )?;
        require(
            !(4..=7).contains(&a) || key(S_POLICY) != [0; 32],
            "missing policy",
        )?;
        require(
            !matches!(a, 5 | 7 | 10..=16) || word(s, S_PRICE) > 0,
            "missing price",
        )?;
        Ok(Self {
            statement: bytes(s, 0),
            statement_hash: sha(&[s]),
            proof_hash: sha(&[&proof]),
            proof,
        })
    }

    pub fn statement(&self) -> &[u8; SPLIFF_STATEMENT_BYTES] {
        &self.statement
    }
    pub fn proof(&self) -> &[u8] {
        &self.proof
    }
    pub fn action(&self) -> u8 {
        self.statement[S_ACTION]
    }
    pub fn branch(&self) -> u8 {
        self.statement[S_BRANCH]
    }
    pub fn price(&self) -> u64 {
        word(&self.statement, S_PRICE)
    }
    pub fn slot(&self) -> u64 {
        word(&self.statement, S_SLOT)
    }
    pub fn confidence(&self) -> u64 {
        word(&self.statement, S_CONF)
    }
    pub fn policy(&self) -> Digest {
        bytes(&self.statement, S_POLICY)
    }
    pub fn nullifiers(&self) -> [Digest; 2] {
        [S_NF0, S_NF1].map(|i| bytes(&self.statement, i))
    }
}
