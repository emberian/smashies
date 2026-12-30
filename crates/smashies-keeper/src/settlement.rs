// SPDX-License-Identifier: AGPL-3.0-only
//! Live insertion-order index. Apply a proposed successor only after confirmation.
use crate::{
    abi::*,
    bytes,
    crank::{ro, rw, sign},
    require, sha, word, Digest, Result,
};
use solana_address::Address;
use solana_instruction::Instruction;
use solana_system_interface::program::ID as SYSTEM;
use std::sync::Arc;

pub fn shard_address(program: Address, vault: Address, shard: u8) -> Address {
    Address::find_program_address(&[b"smash-tc", vault.as_ref(), &[shard]], &program).0
}

pub fn init_shard(
    program: Address,
    payer: Address,
    vault: Address,
    shard: u8,
    depth: u8,
) -> Result<Instruction> {
    require((1..=24).contains(&depth), "invalid shard depth")?;
    Ok(Instruction {
        program_id: program,
        accounts: vec![
            sign(payer),
            ro(vault),
            rw(shard_address(program, vault, shard)),
            ro(SYSTEM),
        ],
        data: vec![IX_INIT_TACHYON_SHARD as u8, shard, depth],
    })
}

pub fn roll_shard(program: Address, payer: Address, vault: Address, shard: u8) -> Instruction {
    Instruction {
        program_id: program,
        accounts: vec![
            sign(payer),
            ro(vault),
            rw(shard_address(program, vault, shard)),
        ],
        data: vec![IX_ROLLOVER_TACHYON_SHARD as u8],
    }
}

type Point = [u8; 33];
fn point(nf: Digest) -> Point {
    let mut x = [0; 33];
    x[..32].copy_from_slice(&nf);
    for b in &mut x {
        *b = b.wrapping_add(1);
        if *b != 0 {
            break;
        }
    }
    x
}
fn parent(a: Digest, b: Digest) -> Digest {
    sha(&[&[TAG_TACHYON, 1], &a, &b])
}

#[derive(Clone)]
struct Tree {
    hash: Digest,
    children: Option<Arc<(Point, Tree, Tree)>>,
}
impl Tree {
    fn gap(lo: Point, hi: Point) -> Self {
        Self {
            hash: sha(&[&[TAG_TACHYON], &lo, &hi]),
            children: None,
        }
    }
    fn fork(x: Point, l: Self, r: Self) -> Self {
        Self {
            hash: parent(l.hash, r.hash),
            children: Some(Arc::new((x, l, r))),
        }
    }
    fn split(&self, lo: Point, hi: Point, x: Point, path: &mut Vec<u8>, depth: u8) -> Result<Self> {
        if let Some(children) = &self.children {
            let (key, l, r) = children.as_ref();
            let next = depth.checked_add(1).ok_or("path too long")?;
            require(x != *key, "already spent")?;
            if x.iter().rev().lt(key.iter().rev()) {
                let child = l.split(lo, *key, x, path, next)?;
                path.push(0);
                path.extend(r.hash);
                Ok(Self::fork(*key, child, r.clone()))
            } else {
                let child = r.split(*key, hi, x, path, next)?;
                path.push(1);
                path.extend(l.hash);
                Ok(Self::fork(*key, l.clone(), child))
            }
        } else {
            path.extend(lo);
            path.extend(hi);
            path.push(depth);
            Ok(Self::fork(x, Self::gap(lo, x), Self::gap(x, hi)))
        }
    }
    fn root(&self, depth: u8) -> Digest {
        let mut empty = sha(&[&[TAG_TACHYON]]);
        let mut root = self.hash;
        for _ in 0..depth {
            root = parent(root, empty);
            empty = parent(empty, empty);
        }
        root
    }
}

const TOP: Point = {
    let mut top = [0; 33];
    top[0] = 1;
    top[32] = 1;
    top
};

#[derive(Clone)]
pub struct Shard {
    shard: u8,
    depth: u8,
    window: u64,
    active: Tree,
    union: Tree,
}
impl Shard {
    pub fn new(shard: u8, depth: u8) -> Result<Self> {
        require((1..=24).contains(&depth), "invalid shard depth")?;
        let active = Tree::gap([0; 33], TOP);
        Ok(Self {
            shard,
            depth,
            window: 0,
            union: active.clone(),
            active,
        })
    }
    pub fn verify(&self, vault: Address, data: &[u8]) -> Result<()> {
        require(
            data.len() == TACHYON_LEN
                && word(data, 0) == MAGIC_TACHYON as u64
                && data[8..40] == vault.to_bytes()
                && word(data, T_SHARD)
                    == u64::from_le_bytes([self.shard, self.depth, 0, 0, 0, 0, 0, 0])
                && word(data, T_WINDOW) == self.window
                && data[T_ACTIVE..T_UNION] == self.active.root(self.depth)
                && data[T_UNION..] == self.union.root(self.depth),
            "stale or invalid shard",
        )
    }
    /// Return the active binary commitment and an ordered witness for PIR.
    /// The active window can be replayed without earlier union history.
    pub(crate) fn active_gaps(&self) -> (Digest, Vec<Digest>, Vec<u8>) {
        fn visit(node: &Tree, leaves: &mut Vec<Digest>, witness: &mut Vec<u8>) {
            if let Some(children) = &node.children {
                witness.push(1);
                visit(&children.1, leaves, witness);
                visit(&children.2, leaves, witness);
            } else {
                witness.push(0);
                witness.extend(node.hash);
                leaves.push(node.hash);
            }
        }
        let (mut leaves, mut witness) = (Vec::new(), Vec::new());
        visit(&self.active, &mut leaves, &mut witness);
        (self.active.root(self.depth), leaves, witness)
    }
    pub fn rollover(&self) -> Result<Self> {
        Ok(Self {
            active: Tree::gap([0; 33], TOP),
            window: self.window.checked_add(1).ok_or("window overflow")?,
            ..self.clone()
        })
    }
    pub fn propose(&self, nf: Digest) -> Result<(Self, Vec<u8>)> {
        require(
            nf[0] == self.shard && nf != [0; 32],
            "wrong shard or zero nullifier",
        )?;
        let mut path = Vec::new();
        let active = self.active.split([0; 33], TOP, point(nf), &mut path, 0)?;
        let union = self.union.split([0; 33], TOP, point(nf), &mut path, 0)?;
        Ok((
            Self {
                active,
                union,
                ..self.clone()
            },
            path,
        ))
    }
}

/// Pass the inner instruction with its usual spent addresses. A repeated
/// prefix leaves an unused read-only address in the later slot.
pub fn wrap(mut ix: Instruction, burns: &[(Digest, Vec<u8>)]) -> Result<Instruction> {
    let op = *ix.data.first().ok_or("empty settlement")?;
    require(
        matches!(op, 7..=21 | 27 | 28 | 30 | 33) && burns.len() == if op == 13 { 4 } else { 2 },
        "wrong settlement",
    )?;
    let first = if matches!(op, 7 | 9) { 9 } else { 4 };
    let vault = ix.accounts.get(1).ok_or("missing vault")?.pubkey;
    let mut data = vec![IX_TACHYON_BURN_AND_SETTLE as u8];
    data.extend(u16::try_from(ix.data.len())?.to_le_bytes());
    data.extend(ix.data);
    for (j, (nf, path)) in burns.iter().enumerate() {
        let at = if j < 2 { first + j } else { 10 + j };
        let slot = ix.accounts.get_mut(at).ok_or("missing nullifier")?;
        *slot = if burns[..j].iter().any(|(n, _)| n[0] == nf[0]) {
            ro(crate::crank::spent_address(ix.program_id, vault, nf))
        } else {
            rw(shard_address(ix.program_id, vault, nf[0]))
        };
        data.extend(path);
    }
    ix.data = data;
    let signatures = ix.accounts.iter().filter(|a| a.is_signer).count();
    require(
        ix.data.len() + 54 + 33 * ix.accounts.len() + 32 + 64 * signatures <= V1_PACKET_BYTES,
        "oversized shard transaction",
    )?;
    Ok(ix)
}

pub fn init_serverless(
    program: Address,
    payer: Address,
    vault: Address,
    market: Address,
) -> Instruction {
    Instruction {
        program_id: program,
        accounts: vec![sign(payer), rw(vault), sign(market)],
        data: vec![IX_INIT_SERVERLESS_PERP as u8],
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Aggregates {
    pub total: u64,
    pub reserved: u64,
    pub supply: u64,
    pub long: i64,
    pub short: i64,
    pub slot: u64,
}
impl Aggregates {
    pub fn encode(self) -> [u8; 80] {
        let mut out = [0; 80];
        for (dst, x) in out.chunks_exact_mut(8).zip([
            self.total,
            self.reserved,
            self.supply,
            self.long as u64,
            self.short as u64,
            self.slot,
        ]) {
            dst.copy_from_slice(&x.to_le_bytes());
        }
        out
    }
    pub fn commitment(self, vault: Address) -> Digest {
        sha(&[&[TAG_PERP_STATE as u8], vault.as_ref(), &self.encode()])
    }
    pub fn decode(vault: Address, data: &[u8]) -> Result<Self> {
        require(
            data.len() == PUBLIC_PERP_LEN
                && word(data, 0) == MAGIC_PERP as u64
                && data[8..40] == vault.to_bytes()
                && word(data, P_PUBLIC) == 1,
            "invalid public market",
        )?;
        let a = Self::read(&data[P_AGGREGATES..])?;
        require(
            a.commitment(vault) == data[VENUE_STATE..P_PUBLIC],
            "wrong aggregate commitment",
        )?;
        Ok(a)
    }
    pub(crate) fn read(b: &[u8]) -> Result<Self> {
        require(
            b.len() == 48 && word(b, 8) <= word(b, 0),
            "invalid aggregate balances",
        )?;
        Ok(Self {
            total: word(b, 0),
            reserved: word(b, 8),
            supply: word(b, 16),
            long: i64::from_le_bytes(bytes(b, 24)),
            short: i64::from_le_bytes(bytes(b, 32)),
            slot: word(b, 40),
        })
    }
}
