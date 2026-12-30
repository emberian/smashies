// SPDX-License-Identifier: AGPL-3.0-only
//! Closed, ordered hardware paths. Never consult host TLS roots or fetch
//! issuer URLs supplied in evidence.
use super::{require, sha, Result, TrustAnchors};
use crate::{hex, unhex};
use p256::ecdsa::signature::Verifier;
use p256::pkcs8::DecodePublicKey;
use sha2::{Digest, Sha384};
use subtle::ConstantTimeEq;
use x509_parser::prelude::*;
use x509_parser::public_key::PublicKey;

pub(super) fn p384(spki: &[u8], msg: &[u8], sig: &[u8]) -> Result<()> {
    use p384::ecdsa::{Signature, VerifyingKey};
    VerifyingKey::from_public_key_der(spki)
        .map_err(|_| "expected P-384")?
        .verify(msg, &Signature::from_slice(sig).map_err(|_| "bad ES384")?)
        .map_err(|_| "invalid ES384 signature".into())
}

pub(super) fn p256(key: &[u8], msg: &[u8], sig: &[u8]) -> Result<()> {
    use p256::ecdsa::{Signature, VerifyingKey};
    VerifyingKey::from_sec1_bytes(key)
        .map_err(|_| "expected P-256")?
        .verify(msg, &Signature::from_slice(sig).map_err(|_| "bad ES256")?)
        .map_err(|_| "invalid ES256 signature".into())
}

// KDS encodes the default trailer field explicitly. Both encodings specify
// SHA-384, MGF1-SHA384 and a 48-byte salt.
const PSS: &str = "a00f300d06096086480165030402020500a11c301a06092a864886f70d010108300d06096086480165030402020500a203020130";

fn verify_signature(cert: &X509Certificate, issuer: &X509Certificate) -> Result<()> {
    let alg = &cert.signature_algorithm;
    let key = issuer.public_key().raw;
    let msg = cert.tbs_certificate.as_ref();
    let sig = cert.signature_value.data.as_ref();
    require(
        alg == &cert.signature && cert.signature_value.unused_bits == 0,
        "inconsistent certificate signature",
    )?;
    match alg.algorithm.to_id_string().as_str() {
        "1.2.840.10045.4.3.2" if alg.parameters.is_none() => {
            use p256::ecdsa::{Signature, VerifyingKey};
            VerifyingKey::from_public_key_der(key)
                .map_err(|_| "bad issuer key")?
                .verify(
                    msg,
                    &Signature::from_der(sig).map_err(|_| "bad certificate signature")?,
                )
                .map_err(|_| "invalid certificate signature")?;
        }
        "1.2.840.10045.4.3.3" if alg.parameters.is_none() => {
            use p384::ecdsa::{Signature, VerifyingKey};
            VerifyingKey::from_public_key_der(key)
                .map_err(|_| "bad issuer key")?
                .verify(
                    msg,
                    &Signature::from_der(sig).map_err(|_| "bad certificate signature")?,
                )
                .map_err(|_| "invalid certificate signature")?;
        }
        "1.2.840.113549.1.1.10" => {
            let params = alg.parameters.as_ref().ok_or("missing PSS parameters")?;
            let expected = unhex(PSS)?;
            require(
                params.tag().0 == 16
                    && (params.data == expected
                        || params.data == [expected.as_slice(), &[163, 3, 2, 1, 1]].concat()),
                "unsupported PSS parameters",
            )?;
            let PublicKey::RSA(rsa_pk) = issuer
                .public_key()
                .parsed()
                .map_err(|_| "bad issuer RSA key")?
            else {
                return Err("expected RSA issuer key".into());
            };
            verify_rsa_pss_sha384(rsa_pk.modulus, rsa_pk.exponent, msg, sig)?;
        }
        _ => return Err("unsupported certificate algorithm".into()),
    }
    Ok(())
}

pub(super) fn extension<'a>(leaf: &X509Certificate<'a>, id: &str) -> Result<&'a [u8]> {
    leaf.extensions()
        .iter()
        .find(|e| e.oid.to_id_string() == id)
        .map(|e| e.value)
        .ok_or_else(|| "missing endorsement extension".into())
}

pub(super) fn chain<'a>(
    ders: &[&'a [u8]],
    platform: u64,
    now_ms: u64,
    anchors: &TrustAnchors,
) -> Result<X509Certificate<'a>> {
    require(
        (2..=8).contains(&ders.len()) && (platform == 2 || ders.len() == 3),
        "wrong certificate count",
    )?;
    let mut path = Vec::with_capacity(ders.len());
    for (i, der) in ders.iter().enumerate() {
        require(der.len() <= 8192, "oversized certificate")?;
        let (rest, cert) = parse_x509_certificate(der).map_err(|_| "malformed certificate")?;
        require(
            rest.is_empty()
                && cert.version() == X509Version::V3
                && cert.public_key().subject_public_key.unused_bits == 0,
            "invalid certificate",
        )?;
        let validity = cert.validity();
        let now = i128::from(now_ms);
        require(
            i128::from(validity.not_before.timestamp()) * 1000 <= now
                && now <= i128::from(validity.not_after.timestamp()) * 1000,
            "certificate outside validity",
        )?;
        cert.extensions_map()?;
        for ext in cert.extensions() {
            require(
                !ext.critical
                    || matches!(ext.oid.to_id_string().as_str(), "2.5.29.19" | "2.5.29.15"),
                "unsupported critical extension",
            )?;
            require(
                !matches!(ext.parsed_extension(), ParsedExtension::ParseError { .. }),
                "invalid certificate extension",
            )?;
        }
        // AMD VCEKs omit both basicConstraints and keyUsage. Absent
        // constraints never confer issuer authority.
        let ca = cert.basic_constraints()?;
        require(
            ca.as_ref().is_some_and(|x| x.value.ca) == (i > 0),
            "wrong CA role",
        )?;
        if let Some(limit) = ca.and_then(|x| x.value.path_len_constraint) {
            require(i > 0 && i - 1 <= limit as usize, "certificate path length")?;
        }
        if let Some(usage) = cert.key_usage()? {
            require(
                if i == 0 {
                    usage.value.digital_signature() && !usage.value.key_cert_sign()
                } else {
                    usage.value.key_cert_sign()
                },
                "wrong certificate usage",
            )?;
        }
        require(
            !path
                .iter()
                .any(|other: &X509Certificate| other.public_key().raw == cert.public_key().raw),
            "duplicate key in path",
        )?;
        path.push(cert);
    }
    let root = path.last().ok_or("missing root")?;
    let fingerprint = hex(&sha(&[root.public_key().raw]));
    require(
        anchors.pins(platform).contains(&fingerprint.as_str()),
        "untrusted hardware root",
    )?;
    for (i, cert) in path.iter().enumerate() {
        let issuer = path.get(i + 1).unwrap_or(root);
        require(
            cert.issuer().as_raw() == issuer.subject().as_raw(),
            "issuer mismatch",
        )?;
        verify_signature(cert, issuer)?;
    }
    Ok(path.remove(0))
}

fn strip_der_uint(bytes: &[u8]) -> Result<&[u8]> {
    require(!bytes.is_empty() && (bytes[0] & 0x80) == 0, "negative DER integer")?;
    if bytes.len() > 1 && bytes[0] == 0 {
        require((bytes[1] & 0x80) != 0, "non-minimal DER integer")?;
        Ok(&bytes[1..])
    } else {
        require(bytes[0] != 0, "zero RSA parameter")?;
        Ok(bytes)
    }
}

fn be_to_limbs(be: &[u8], limbs: usize) -> Vec<u64> {
    let mut out = vec![0u64; limbs];
    for (i, &b) in be.iter().rev().enumerate() {
        out[i / 8] |= u64::from(b) << ((i % 8) * 8);
    }
    out
}

fn limbs_ge(a: &[u64], b: &[u64]) -> bool {
    for i in (0..a.len()).rev() {
        if a[i] != b[i] {
            return a[i] > b[i];
        }
    }
    true
}

fn limbs_sub_assign(a: &mut [u64], b: &[u64]) {
    let mut borrow = 0u64;
    for (ai, &bi) in a.iter_mut().zip(b.iter()) {
        let (d1, o1) = ai.overflowing_sub(bi);
        let (d2, o2) = d1.overflowing_sub(borrow);
        *ai = d2;
        borrow = u64::from(o1) + u64::from(o2);
    }
}

fn limbs_add_mod(a: &mut [u64], b: &[u64], n: &[u64]) {
    let mut carry = 0u64;
    for (ai, &bi) in a.iter_mut().zip(b.iter()) {
        let (s1, o1) = ai.overflowing_add(bi);
        let (s2, o2) = s1.overflowing_add(carry);
        *ai = s2;
        carry = u64::from(o1) + u64::from(o2);
    }
    if carry != 0 || limbs_ge(a, n) {
        limbs_sub_assign(a, n);
    }
}

fn limbs_double_mod(a: &mut [u64], n: &[u64]) {
    let mut carry = 0u64;
    for ai in a.iter_mut() {
        let next = *ai >> 63;
        *ai = (*ai << 1) | carry;
        carry = next;
    }
    if carry != 0 || limbs_ge(a, n) {
        limbs_sub_assign(a, n);
    }
}

fn limbs_mul_mod(a: &[u64], b: &[u64], n: &[u64], mod_bits: usize) -> Vec<u64> {
    let mut acc = vec![0u64; n.len()];
    for bit in (0..mod_bits).rev() {
        limbs_double_mod(&mut acc, n);
        if ((b[bit / 64] >> (bit % 64)) & 1) == 1 {
            limbs_add_mod(&mut acc, a, n);
        }
    }
    acc
}

fn verify_rsa_pss_sha384(mod_der: &[u8], exp_der: &[u8], msg: &[u8], sig: &[u8]) -> Result<()> {
    let n_be = strip_der_uint(mod_der)?;
    let e_be = strip_der_uint(exp_der)?;
    let mod_bits = (n_be.len() - 1) * 8 + (8 - n_be[0].leading_zeros() as usize);
    require(
        (3072..=8192).contains(&mod_bits)
            && (n_be.last().copied().unwrap_or(0) & 1) == 1
            && e_be.len() <= 8
            && (e_be.last().copied().unwrap_or(0) & 1) == 1
            && (e_be.len() > 1 || e_be[0] >= 3)
            && sig.len() == n_be.len(),
        "short or invalid RSA key",
    )?;
    let k = n_be.len();
    let limbs = k.div_ceil(8);
    let n = be_to_limbs(n_be, limbs);
    let s = be_to_limbs(sig, limbs);
    require(!limbs_ge(&s, &n), "invalid RSA-PSS signature")?;

    let mut acc = vec![0u64; limbs];
    acc[0] = 1;
    let mut started = false;
    for &byte in e_be {
        for shift in (0..8).rev() {
            let bit = (byte >> shift) & 1;
            if !started {
                if bit == 1 {
                    started = true;
                    acc.copy_from_slice(&s);
                }
                continue;
            }
            acc = limbs_mul_mod(&acc, &acc, &n, mod_bits);
            if bit == 1 {
                acc = limbs_mul_mod(&acc, &s, &n, mod_bits);
            }
        }
    }
    let mut em_full = vec![0u8; k];
    for (i, slot) in em_full.iter_mut().rev().enumerate() {
        *slot = ((acc[i / 8] >> ((i % 8) * 8)) & 0xff) as u8;
    }

    let em_bits = mod_bits - 1;
    let em_len = em_bits.div_ceil(8);
    require(
        em_len <= k && em_full[..k - em_len].iter().all(|&b| b == 0),
        "invalid RSA-PSS signature",
    )?;
    let em = &em_full[k - em_len..];
    const H_LEN: usize = 48;
    const S_LEN: usize = 48;
    require(
        em_len >= H_LEN + S_LEN + 2 && em[em_len - 1] == 0xbc,
        "invalid RSA-PSS signature",
    )?;
    let db_len = em_len - H_LEN - 1;
    let masked_db = &em[..db_len];
    let h = &em[db_len..em_len - 1];
    let top_zeros = 8 * em_len - em_bits;
    if top_zeros > 0 {
        require(
            (masked_db[0] & (0xffu8 << (8 - top_zeros))) == 0,
            "invalid RSA-PSS signature",
        )?;
    }
    let mut db = Vec::with_capacity(db_len);
    for counter in 0..db_len.div_ceil(H_LEN) {
        let mut mgf = Sha384::new();
        mgf.update(h);
        mgf.update((counter as u32).to_be_bytes());
        let blk = mgf.finalize();
        for &b in blk.iter() {
            if db.len() < db_len {
                db.push(masked_db[db.len()] ^ b);
            }
        }
    }
    if top_zeros > 0 {
        db[0] &= 0xffu8 >> top_zeros;
    }
    let pad_len = db_len - S_LEN - 1;
    require(
        db[..pad_len].iter().all(|&b| b == 0) && db[pad_len] == 0x01,
        "invalid RSA-PSS signature",
    )?;
    let salt = &db[pad_len + 1..];
    let m_hash = Sha384::digest(msg);
    let mut hp = Sha384::new();
    hp.update([0u8; 8]);
    hp.update(m_hash);
    hp.update(salt);
    let h_prime = hp.finalize();
    require(
        bool::from(h.ct_eq(h_prime.as_slice())),
        "invalid RSA-PSS signature",
    )
}
