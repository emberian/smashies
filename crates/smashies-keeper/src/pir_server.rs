// SPDX-License-Identifier: AGPL-3.0-only
//! Authenticated commitment epochs, single-server masked queries and
//! independent binary non-membership proofs.
use crate::{
    abi::{P_LS as Q, SPLIFF_RING_DEG as N, SPLIFF_TREE_DEPTH, TAG_MERKLE_NODE, TAG_TACHYON},
    bytes, hex, require,
    ring::{self, Poly, WIDTH},
    sha, Digest, Result,
};

pub const SHARD_BYTES: usize = 32 + SPLIFF_TREE_DEPTH * 96;
pub const EPOCH_BYTES: usize = N * SHARD_BYTES;
pub const DELTA: i64 = Q / 256;
pub const QUERY_BYTES: usize = 1 + 3 * WIDTH;
pub const REPLY_BYTES: usize = SHARD_BYTES * (WIDTH + 4);

fn parent(q: &[Digest]) -> Digest {
    sha(&[&[TAG_MERKLE_NODE], q.as_flattened()])
}

pub fn verify_shard(root: &Digest, index: u8, raw: &[u8]) -> Result<Digest> {
    verify_at(root, u32::from(index), raw)
}

pub fn verify_at(root: &Digest, index: u32, raw: &[u8]) -> Result<Digest> {
    require(raw.len() == SHARD_BYTES, "invalid shard size")?;
    require(
        &path_root(index, raw) == root,
        "shard authentication failed",
    )?;
    Ok(bytes(raw, 0))
}

fn path_root(index: u32, raw: &[u8]) -> Digest {
    let mut h = bytes(raw, 0);
    let mut i = index as usize;
    for siblings in raw[32..].chunks_exact(96) {
        let cut = (i % 4) * 32;
        h = sha(&[&[TAG_MERKLE_NODE], &siblings[..cut], &h, &siblings[cut..]]);
        i /= 4;
    }
    h
}

pub struct Epoch {
    root: Digest,
    records: Vec<u8>,
    pub(crate) selector: u32,
    pub(crate) gap_tree: Vec<u8>,
    pub(crate) hint: std::sync::OnceLock<Vec<u8>>,
}
impl Epoch {
    pub fn build(leaves: &[Digest]) -> Result<Self> {
        require(leaves.len() == N, "expected 256 commitments")?;
        Self::from_leaves(leaves, 0)
    }

    /// Extract an aligned page with its actual upper siblings in the vault.
    pub fn from_leaves(leaves: &[Digest], first: u32) -> Result<Self> {
        require(
            first % N as u32 == 0
                && (first as usize) < leaves.len()
                && leaves.len() <= 1usize << (2 * SPLIFF_TREE_DEPTH),
            "invalid page",
        )?;
        let mut records = vec![0; EPOCH_BYTES];
        let mut row = leaves.to_vec();
        let mut empty = [0; 32];
        row.resize(row.len().next_multiple_of(N), empty);
        for depth in 0..SPLIFF_TREE_DEPTH {
            row.resize(row.len().next_multiple_of(4), empty);
            for (idx, shard) in records.chunks_exact_mut(SHARD_BYTES).enumerate() {
                let pos = (first as usize + idx) >> (2 * depth);
                let base = pos & !3;
                if depth == 0 {
                    shard[..32].copy_from_slice(&row[pos]);
                }
                let mut off = 32 + 96 * depth;
                for (j, sibling) in row[base..base + 4].iter().enumerate() {
                    if base + j != pos {
                        shard[off..off + 32].copy_from_slice(sibling);
                        off += 32;
                    }
                }
            }
            row = row.chunks_exact(4).map(parent).collect();
            empty = parent(&[empty; 4]);
        }
        Ok(Self {
            root: row[0],
            records,
            selector: first,
            gap_tree: Vec::new(),
            hint: Default::default(),
        })
    }
    pub fn load(root: Digest, records: Vec<u8>) -> Result<Self> {
        let page = Self::read_page(0, records)?;
        require(root == page.root, "wrong page root")?;
        Ok(page)
    }

    /// Callers must bind the common root to the configured vault or sealed account.
    pub(crate) fn read_page(first: u32, records: Vec<u8>) -> Result<Self> {
        require(
            first % N as u32 == 0 && records.len() == EPOCH_BYTES,
            "invalid epoch page",
        )?;
        let root = path_root(first, &records[..SHARD_BYTES]);
        for (i, shard) in records.chunks_exact(SHARD_BYTES).enumerate().skip(1) {
            verify_at(&root, first + i as u32, shard)?;
        }
        Ok(Self {
            root,
            records,
            selector: first,
            gap_tree: Vec::new(),
            hint: Default::default(),
        })
    }
    pub fn root(&self) -> Digest {
        self.root
    }
    pub fn bytes(&self) -> &[u8] {
        &self.records
    }

    /// k:u8 || a || b || masked request. Return (row*a, row·request -
    /// (row*b)[k]) for each byte. Compute only the requested coefficient
    /// of the second product, keeping the full u required by the client.
    pub fn respond(&self, query: &[u8]) -> Result<Vec<u8>> {
        require(query.len() == QUERY_BYTES, "invalid PIR query size")?;
        let k = query[0] as usize;
        let get = |i: usize| ring::read(&query[1 + WIDTH * i..1 + WIDTH * (i + 1)]);
        let (a, b, request) = (get(0)?, get(1)?, get(2)?);
        let weights: Poly =
            std::array::from_fn(|i| request[i] - if i <= k { b[k - i] } else { -b[N + k - i] });
        let mut reply = Vec::with_capacity(REPLY_BYTES);
        for j in 0..SHARD_BYTES {
            let row = std::array::from_fn(|i| self.records[i * SHARD_BYTES + j]);
            ring::pack(&mut reply, &ring::product(&row, &a));
            let value = row
                .iter()
                .zip(weights)
                .map(|(&x, y)| i64::from(x) * y)
                .sum::<i64>()
                .rem_euclid(Q);
            reply.extend_from_slice(&(value as u32).to_le_bytes());
        }
        Ok(reply)
    }
}

/// All rotated inner products, in natural order, for one database row.
pub fn rotated_hints(row: &[u8; N], query: &[u8]) -> Result<[i64; N]> {
    let p = ring::read(query)?;
    let conjugate = std::array::from_fn(|i| if i == 0 { p[0] } else { -p[N - i] });
    Ok(ring::product(row, &conjugate))
}

// Sort as unsigned big-endian hex keys, hash as 33-byte little-endian words.
type Endpoint = [u8; 33];
const TOP: Endpoint = {
    let mut t = [0; 33];
    t[0] = 1;
    t[32] = 1;
    t
};
fn point(nf: &Digest) -> Endpoint {
    let mut x = [0; 33];
    x[1..].copy_from_slice(nf);
    for b in x.iter_mut().rev() {
        let (next, carry) = b.overflowing_add(1);
        *b = next;
        if !carry {
            break;
        }
    }
    x
}
fn gap_hash(mut lo: Endpoint, mut hi: Endpoint) -> Digest {
    lo.reverse();
    hi.reverse();
    sha(&[&[TAG_TACHYON], &lo, &hi])
}
fn pair(l: &Digest, r: &Digest) -> Digest {
    sha(&[&[TAG_TACHYON, 1], l, r])
}

pub struct Tachyon {
    points: Vec<Endpoint>,
    levels: Vec<Vec<Digest>>,
}
impl Tachyon {
    pub fn build(spent: &[Digest]) -> Self {
        let mut points: Vec<_> = spent.iter().map(point).collect();
        points.extend([[0; 33], TOP]);
        points.sort_unstable();
        points.dedup();
        // materialize uses log2(cuts.length)+1 even for zero cuts.
        let mut level: Vec<_> = points.windows(2).map(|p| gap_hash(p[0], p[1])).collect();
        level.resize(
            level.len().next_power_of_two().max(2),
            sha(&[&[TAG_TACHYON]]),
        );
        let mut levels = Vec::new();
        while level.len() > 1 {
            let next = level.chunks_exact(2).map(|p| pair(&p[0], &p[1])).collect();
            levels.push(level);
            level = next;
        }
        levels.push(level);
        Self { points, levels }
    }
    pub fn root(&self) -> Digest {
        self.levels[self.levels.len() - 1][0]
    }
    pub fn depth(&self) -> usize {
        self.levels.len() - 1
    }
    pub fn prove_gap(&self, nf: &Digest) -> Option<GapProof> {
        let index = self.points.binary_search(&point(nf)).err()? - 1;
        let siblings = self.levels[..self.depth()]
            .iter()
            .enumerate()
            .map(|(d, row)| row[(index >> d) ^ 1])
            .collect();
        let mut lo = self.points[index];
        let mut hi = self.points[index + 1];
        lo.reverse();
        hi.reverse();
        Some(GapProof {
            index,
            lo,
            hi,
            siblings,
        })
    }
}

pub struct GapProof {
    pub index: usize,
    /// Wire order is little endian.
    pub lo: Endpoint,
    pub hi: Endpoint,
    pub siblings: Vec<Digest>,
}
impl GapProof {
    pub fn verify(&self, root: &Digest, depth: usize, nf: &Digest) -> bool {
        let (mut a, mut b) = (self.lo, self.hi);
        a.reverse();
        b.reverse();
        let x = point(nf);
        if self.siblings.len() != depth
            || depth >= usize::BITS as usize
            || self.index >= 1 << depth
            || !(a < x && x < b && b <= TOP)
        {
            return false;
        }
        let mut h = gap_hash(a, b);
        for (d, s) in self.siblings.iter().enumerate() {
            h = if (self.index >> d) & 1 == 0 {
                pair(&h, s)
            } else {
                pair(s, &h)
            };
        }
        &h == root
    }
    pub fn json(&self, root: &Digest) -> serde_json::Value {
        serde_json::json!({"root":hex(root),"depth":self.siblings.len(),"index":self.index,
            "lo":hex(&self.lo),"hi":hex(&self.hi),
            "siblings":self.siblings.iter().map(|s|hex(s)).collect::<Vec<_>>()})
    }
}
