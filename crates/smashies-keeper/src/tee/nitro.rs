// SPDX-License-Identifier: AGPL-3.0-only
use super::{cert, require, Policy, Result, TrustAnchors};

#[derive(PartialEq)]
enum Item<'a> {
    Uint(u64),
    Text(&'a str),
    Bytes(&'a [u8]),
    Map(Vec<(Self, Self)>),
    Array(Vec<Self>),
    Null,
}
use Item::*;

struct Reader<'a>(&'a [u8]);
impl<'a> Reader<'a> {
    fn take(&mut self, n: usize) -> Result<&'a [u8]> {
        let (a, b) = self.0.split_at_checked(n).ok_or("truncated CBOR")?;
        self.0 = b;
        Ok(a)
    }
    fn item(&mut self, fuel: usize) -> Result<Item<'a>> {
        require(fuel > 0, "CBOR nesting")?;
        let h = self.take(1)?[0];
        let arg = h & 31;
        let n = match arg {
            0..=23 => u64::from(arg),
            24..=27 => {
                let w = 1usize << (arg - 24);
                let value = self
                    .take(w)?
                    .iter()
                    .fold(0u64, |v, b| v << 8 | u64::from(*b));
                require(
                    value >= if w == 1 { 24 } else { 1 << (4 * w) },
                    "overlong CBOR",
                )?;
                value
            }
            _ => return Err("invalid CBOR length".into()),
        };
        Ok(match h >> 5 {
            0 => Uint(n),
            2 => Bytes(self.take(n.try_into()?)?),
            3 => Text(std::str::from_utf8(self.take(n.try_into()?)?)?),
            4 if n <= 32 => Array((0..n).map(|_| self.item(fuel - 1)).collect::<Result<_>>()?),
            5 if n <= 32 => {
                let mut pairs = Vec::new();
                for _ in 0..n {
                    let key = self.item(fuel - 1)?;
                    require(
                        matches!(key, Uint(_) | Text(_)) && !pairs.iter().any(|(k, _)| k == &key),
                        "invalid CBOR key",
                    )?;
                    pairs.push((key, self.item(fuel - 1)?));
                }
                Map(pairs)
            }
            7 if n == 22 => Null,
            _ => return Err("unsupported CBOR".into()),
        })
    }
    fn decode(mut self) -> Result<Item<'a>> {
        let value = self.item(4)?;
        require(self.0.is_empty(), "trailing CBOR")?;
        Ok(value)
    }
}

fn bstr(out: &mut Vec<u8>, b: &[u8]) -> Result<()> {
    match b.len() {
        n @ 0..=23 => out.push(64 + n as u8),
        n @ 24..=255 => out.extend([88, n as u8]),
        n => {
            out.push(89);
            out.extend(u16::try_from(n)?.to_be_bytes());
        }
    }
    out.extend(b);
    Ok(())
}

pub(super) fn verify(
    b: &[u8],
    data: &[u8],
    p: &Policy,
    now: u64,
    anchors: &TrustAnchors,
) -> Result<()> {
    let Array(parts) = Reader(b.strip_prefix(&[210]).unwrap_or(b)).decode()? else {
        return Err("invalid COSE".into());
    };
    let [Bytes(protected), Map(headers), Bytes(payload), Bytes(sig)] = parts.as_slice() else {
        return Err("invalid Sign1".into());
    };
    require(
        *protected == [161, 1, 56, 34] && headers.is_empty() && sig.len() == 96,
        "expected COSE ES384",
    )?;
    let Map(doc) = Reader(payload).decode()? else {
        return Err("invalid attestation document".into());
    };
    let get = |name: &'static str| doc.iter().find(|(k, _)| *k == Text(name)).map(|(_, v)| v);
    require(
        matches!(get("module_id"),Some(Text(s)) if !s.is_empty())
            && get("digest") == Some(&Text("SHA384"))
            && get("user_data") == Some(&Bytes(data)),
        "invalid Nitro identity or report data",
    )?;
    let Some(Uint(ts)) = get("timestamp") else {
        return Err("missing timestamp".into());
    };
    require(
        *ts > 0 && *ts >= now.saturating_sub(p.max_age_ms) && *ts <= now.saturating_add(p.skew_ms),
        "stale Nitro quote",
    )?;
    let Some(Map(pcrs)) = get("pcrs") else {
        return Err("missing PCRs".into());
    };
    let mut mask = 0;
    for (k, v) in pcrs {
        let (Uint(i), Bytes(bytes)) = (k, v) else {
            return Err("invalid PCR map".into());
        };
        require(*i < 32 && bytes.len() == 48, "invalid PCR")?;
        if *i < 3 {
            require(
                *bytes != [0; 48] && (*i != 0 || *bytes == p.image),
                "debug or wrong Nitro image",
            )?;
            mask |= 1 << i;
        }
    }
    require(mask == 7, "incomplete PCRs")?;
    let (Some(Bytes(leaf)), Some(Array(bundle))) = (get("certificate"), get("cabundle")) else {
        return Err("missing Nitro chain".into());
    };
    let mut path = vec![*leaf];
    for der in bundle.iter().rev() {
        let Bytes(c) = der else {
            return Err("invalid Nitro issuer".into());
        };
        path.push(*c);
    }
    let leaf = cert::chain(&path, 2, now, anchors)?;
    let mut msg = b"\x84\x6aSignature1".to_vec();
    bstr(&mut msg, protected)?;
    msg.push(64);
    bstr(&mut msg, payload)?;
    cert::p384(leaf.public_key().raw, &msg, sig)
}
