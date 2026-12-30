// SPDX-License-Identifier: AGPL-3.0-only
//! Offline relying-party checks for a registry-selected keeper. Supply the
//! image and TCB policy independently of the operator and the evidence.
mod cert;
mod nitro;

use crate::{
    attestation_stealth_binding, bytes, dregg::KeeperNode, dword, require, sha,
    transport::ChainTransport, unhex, word, Digest, Result,
};
use base64::{engine::general_purpose::STANDARD, Engine};
use solana_address::Address;
use std::time::{Instant, SystemTime, UNIX_EPOCH};

/// SHA-256 of DER SubjectPublicKeyInfo, partitioned by hardware family.
pub struct TrustAnchors<'a> {
    pub amd: &'a [&'a str],
    pub aws: &'a [&'a str],
    pub intel: &'a [&'a str],
}

pub const PRODUCTION: TrustAnchors<'static> = TrustAnchors {
    amd: &[
        "9f056bee44377e29308cb5ffa895bdfb62d18881fa6bed8d6f075b0204089cb9",
        "429a69c9422aa258ee4d8db5fcda9c6470ef15f8cd5a9cebd6cbc7d90b863831",
    ],
    aws: &["f2caf5ecc6190b4a8399b78bc58a2bbcd0382375db8a1bfd78a82743874fd225"],
    intel: &["a0af031289f5d5d4132f9186068a7fc13628633ba235777472e29b6b6c67a49e"],
};
impl TrustAnchors<'_> {
    fn pins(&self, platform: u64) -> &[&str] {
        match platform {
            1 => self.amd,
            2 => self.aws,
            3 => self.intel,
            _ => &[],
        }
    }
}

pub struct Policy {
    pub platform: u64,
    pub image: [u8; 48],
    pub snp_floor: [u8; 4],
    pub tdx_floor: [u8; 16],
    pub max_age_ms: u64,
    pub skew_ms: u64,
}

/// Only SNP carries a detached path, in VCEK, ASK, ARK order.
pub struct QuoteBundle<'a> {
    pub quote: &'a [u8],
    pub certificates: &'a [&'a [u8]],
}

/// A fresh holder challenge consumed by the production release gate.
pub struct Challenge {
    nonce: Digest,
    issued: Instant,
}
impl Challenge {
    pub fn new() -> Result<Self> {
        let mut nonce = [0; 32];
        getrandom::fill(&mut nonce).map_err(|_| "challenge generation failed")?;
        Ok(Self {
            nonce,
            issued: Instant::now(),
        })
    }
    pub fn nonce(&self) -> &Digest {
        &self.nonce
    }
    pub(crate) fn consume(self) -> Result<(Digest, Instant, u64)> {
        require(self.issued.elapsed().as_secs() < 120, "expired challenge")?;
        Ok((
            self.nonce,
            self.issued,
            SystemTime::now()
                .duration_since(UNIX_EPOCH)?
                .as_millis()
                .try_into()?,
        ))
    }
}

/// Only an owner-checked account read may authorize production delegation.
pub struct RegisteredNode(KeeperNode, Instant);
impl RegisteredNode {
    pub fn node(&self) -> &KeeperNode {
        &self.0
    }

    pub fn verify_quote<'a>(
        self,
        address: &'a [u8],
        endpoint: &[u8],
        evidence: &QuoteBundle,
        challenge: Challenge,
        policy: &Policy,
    ) -> Result<crate::dregg::VerifiedKeeper<'a>> {
        require(
            self.1 >= challenge.issued,
            "refresh registry after challenge",
        )?;
        self.0
            .verify_quote(address, endpoint, evidence, challenge, policy)
    }
}

/// Read the chosen keeper and check the program owner through trusted RPC.
pub fn registered_node(
    chain: &mut impl ChainTransport,
    program: Address,
    key: Address,
) -> Result<RegisteredNode> {
    let read = Instant::now();
    let accounts = chain.accounts(&[key])?;
    let account = accounts.get(&key).ok_or("unknown keeper")?;
    require(account.owner == program, "incorrect registry program")?;
    Ok(RegisteredNode(KeeperNode::decode(&account.data)?, read))
}

/// Offline verification including independent trust and time inputs.
/// Only RegisteredNode::verify_quote can issue the production release capability.
pub fn verify_keeper_attestation_bundle(
    node: &KeeperNode,
    address: &[u8],
    endpoint: &[u8],
    evidence: &QuoteBundle,
    nonce: &Digest,
    policy: &Policy,
    now_ms: u64,
    anchors: &TrustAnchors,
) -> Result<()> {
    node.validate()?;
    let binding = attestation_stealth_binding(node.tee_platform, &node.measurement, address)?;
    require(
        node.status == 1
            && node.tee_platform == policy.platform
            && node.measurement == policy.image
            && node.stealth_binding == binding
            && node.endpoint_digest == sha(&[endpoint])
            && (1..=4096).contains(&endpoint.len())
            && nonce != &[0; 32],
        "inactive or inconsistent keeper",
    )?;
    let data = [binding, *nonce].concat();
    let b = evidence.quote;
    require(
        b.len() <= 65536 && (node.tee_platform == 1 || evidence.certificates.is_empty()),
        "invalid evidence size or path",
    )?;
    match node.tee_platform {
        1 => snp(b, evidence.certificates, &data, policy, now_ms, anchors),
        2 => nitro::verify(b, &data, policy, now_ms, anchors),
        3 => tdx(b, &data, policy, now_ms, anchors),
        _ => Err("unsupported hardware".into()),
    }
}

fn snp(
    b: &[u8],
    chain: &[&[u8]],
    data: &[u8],
    p: &Policy,
    now: u64,
    anchors: &TrustAnchors,
) -> Result<()> {
    require(
        b.len() == 1184
            && dword(b, 0) >= 2
            && word(b, 8) & (3 << 18) == 0
            && dword(b, 48) == 0
            && dword(b, 52) == 1
            && b[72] & 0x1c == 0
            && &b[80..144] == data
            && b[144..192] == p.image
            && b[720..744].iter().chain(&b[792..]).all(|x| *x == 0),
        "invalid SNP report or policy",
    )?;
    let leaf = cert::chain(chain, 1, now, anchors)?;
    let chip = cert::extension(&leaf, "1.3.6.1.4.1.3704.1.4")?;
    require(
        chip == &b[416..480] && chip.iter().any(|x| *x != 0),
        "VCEK chip mismatch",
    )?;
    for (i, (offset, id)) in [(0, 1), (1, 2), (6, 3), (7, 8)].into_iter().enumerate() {
        let ext = cert::extension(&leaf, &format!("1.3.6.1.4.1.3704.1.3.{id}"))?;
        let spl = match ext {
            [2, 1, v] if *v < 128 => *v,
            [2, 2, 0, v] if *v >= 128 => *v,
            _ => return Err("invalid VCEK integer".into()),
        };
        let reported = b[384 + offset];
        require(
            b[56 + offset] >= p.snp_floor[i] && reported >= p.snp_floor[i] && spl == reported,
            "SNP TCB mismatch",
        )?;
    }
    // Each 384-bit scalar is in a padded 72-byte slot.
    let mut sig = [0; 96];
    sig[..48].copy_from_slice(&b[672..720]);
    sig[48..].copy_from_slice(&b[744..792]);
    sig[..48].reverse();
    sig[48..].reverse();
    cert::p384(leaf.public_key().raw, &b[..672], &sig)
}

fn short(b: &[u8], i: usize) -> usize {
    u16::from_le_bytes(bytes(b, i)).into()
}

fn pck_path(pem: &[u8]) -> Result<Vec<Vec<u8>>> {
    let mut text = std::str::from_utf8(pem.strip_suffix(&[0]).unwrap_or(pem))?.trim();
    let mut path = Vec::new();
    for _ in 0..3 {
        let (body, rest) = text
            .strip_prefix("-----BEGIN CERTIFICATE-----")
            .ok_or("missing PCK PEM")?
            .split_once("-----END CERTIFICATE-----")
            .ok_or("truncated PCK PEM")?;
        path.push(STANDARD.decode(body.split_ascii_whitespace().collect::<String>())?);
        text = rest.trim();
    }
    require(text.is_empty(), "unexpected PCK data")?;
    Ok(path)
}

fn tdx(b: &[u8], data: &[u8], p: &Policy, now: u64, anchors: &TrustAnchors) -> Result<()> {
    require(
        b.len() > 1226
            && short(b, 0) == 4
            && short(b, 2) == 2
            && dword(b, 4) == 129
            && b[12..28] == unhex("939a7233f79c4ca9940a0db3957f0607")?
            && b[48..64].iter().zip(p.tdx_floor).all(|(v, f)| *v >= f)
            && word(b, 168) & 0x10000001 == 0x10000000
            && b[184..232] == p.image
            && &b[568..632] == data
            && dword(b, 632) == b.len() - 636
            && short(b, 764) == 6
            && dword(b, 766) == b.len() - 770,
        "invalid TDX quote or policy",
    )?;
    let end = 1220 + short(b, 1218);
    require(
        end + 6 < b.len() && short(b, end) == 5 && dword(b, end + 2) == b.len() - end - 6,
        "invalid QE certification data",
    )?;
    let qe = &b[770..1154];
    let key = &b[700..764];
    // TD_QE identity, including the architectural flags mask and minimum ISVSVN.
    require(
        qe[16..20] == [0; 4]
            && word(qe, 48) & !4 == 17
            && qe[128..160]
                == unhex("dc9e2a7c6f948f17474e34a7fc43ed030f7c1563f1babddf6340c82e0e54a8c5")?
            && short(qe, 256) == 2
            && short(qe, 258) >= 4
            && qe[320..352] == sha(&[key, &b[1220..end]])
            && qe[352..] == [0; 32],
        "invalid QE identity or key",
    )?;
    let ders = pck_path(&b[end + 6..])?;
    let refs: Vec<_> = ders.iter().map(Vec::as_slice).collect();
    let leaf = cert::chain(&refs, 3, now, anchors)?;
    cert::extension(&leaf, "1.2.840.113741.1.13.1")?;
    use p256::pkcs8::DecodePublicKey;
    let pck = p256::ecdsa::VerifyingKey::from_public_key_der(leaf.public_key().raw)
        .map_err(|_| "bad PCK")?;
    cert::p256(pck.to_encoded_point(false).as_bytes(), qe, &b[1154..1218])?;
    cert::p256(&[&[4], key].concat(), &b[..632], &b[636..700])
}

#[cfg(test)]
mod tests;
