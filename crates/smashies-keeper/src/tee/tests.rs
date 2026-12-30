// SPDX-License-Identifier: AGPL-3.0-only
use super::*;
use crate::{
    dregg::{sealed_job_digest, VerifiedKeeper},
    stealth,
    triggers::{self, Band, Bundle, Observation, Runner, Trigger},
};

fn decode(v: &serde_json::Value) -> Vec<u8> {
    STANDARD.decode(v.as_str().unwrap()).unwrap()
}

#[test]
fn signed_hardware_profiles_and_keeper_release() -> Result<()> {
    let test: serde_json::Value = serde_json::from_str(include_str!(
        "../../../../ios/Tests/SmashiesTests/Vectors/tee.json"
    ))?;
    let address = stealth::address(&[1; 32], &[2; 16]);
    assert_eq!(address, decode(&test["address"]));
    let now = test["now"].as_u64().unwrap();
    for case in test["cases"].as_array().unwrap() {
        let n = KeeperNode::decode(&decode(&case["node"]))?;
        let p = Policy {
            platform: n.tee_platform,
            image: [3; 48],
            snp_floor: [1, 2, 3, 8],
            tdx_floor: [5; 16],
            max_age_ms: 5000,
            skew_ms: 200,
        };
        let root = [case["root"].as_str().unwrap()];
        let trust = TrustAnchors {
            amd: &root,
            aws: &root,
            intel: &root,
        };
        let certs = case["certificates"]
            .as_array()
            .unwrap()
            .iter()
            .map(decode)
            .collect::<Vec<_>>();
        let certs = certs.iter().map(Vec::as_slice).collect::<Vec<_>>();
        let raw = decode(&case["quote"]);
        let verify = |quote: &[u8], nonce: u8, time, anchors: &TrustAnchors, policy: &Policy| {
            verify_keeper_attestation_bundle(
                &n,
                &address,
                b"test endpoint",
                &QuoteBundle {
                    quote,
                    certificates: &certs,
                },
                &[nonce; 32],
                policy,
                time,
                anchors,
            )
        };
        verify(&raw, 4, now, &trust, &p)?;
        assert!(verify(&raw, 4, now, &PRODUCTION, &p).is_err());
        assert!(verify(&raw, 5, now, &trust, &p).is_err());
        assert!(verify(&raw, 4, 0, &trust, &p).is_err());
        assert!(verify(&raw, 4, 2_000_000_000_000, &trust, &p).is_err());
        assert!(verify(&raw[..raw.len() - 1], 4, now, &trust, &p).is_err());
        for bad in case["reject"].as_array().unwrap() {
            assert!(verify(&decode(bad), 4, now, &trust, &p).is_err());
        }
        if p.platform == 2 {
            assert!(verify(&raw, 4, now + 5001, &trust, &p).is_err());
            assert!(verify(&raw, 4, now - 201, &trust, &p).is_err());
            verify(&[&[210], raw.as_slice()].concat(), 4, now, &trust, &p)?;
        } else {
            let stronger = Policy {
                snp_floor: [1, 2, 4, 8],
                tdx_floor: [6; 16],
                ..p
            };
            assert!(verify(&raw, 4, now, &trust, &stronger).is_err());
        }
        let offsets = match p.platform {
            1 => vec![0, 10, 48, 52, 80, 112, 144, 415, 416, 672, 720, 744],
            2 => vec![4, raw.len() - 1],
            _ => vec![
                0, 4, 168, 184, 376, 568, 600, 632, 636, 700, 764, 766, 770, 1090, 1154, 1218,
                1220, 1224,
            ],
        };
        for offset in offsets {
            let mut bad = raw.clone();
            bad[offset] ^= 1;
            assert!(verify(&bad, 4, now, &trust, &p).is_err(), "offset {offset}");
        }

        // Test-only capability after validation against the fixture key.
        let keeper = VerifiedKeeper {
            address: &address,
            binding: n.stealth_binding,
            issued: Instant::now(),
        };
        let policy = triggers::Policy {
            trigger: Trigger::Limit {
                band: Band {
                    lower: 90,
                    upper: 110,
                    regimes: [255; 32],
                },
            },
            earliest: 10,
            expiry: 100,
            max_conf_bps: 100,
        };
        let mut bundle = Bundle::seal_registered(&keeper, &[7; 32], [9; 12], &policy, b"job")?;
        assert_eq!(
            sealed_job_digest(&bundle.delivery)?,
            sha(&[&bundle.delivery])
        );
        assert!(sealed_job_digest(&bundle.delivery[1..]).is_err());
        assert!(Runner::from_registered([1; 32], [0; 16], &keeper).is_err());
        let runner = Runner::from_registered([1; 32], [2; 16], &keeper)?;
        let price = |slot| Observation {
            slot,
            price_e6: 100,
            conf_e6: 1,
            publish_time: 42,
        };
        assert!(!runner.tick(&bundle, price(9), [0; 2], |_, _| panic!())?);
        assert!(runner.tick(&bundle, price(10), [0; 2], |event, job| {
            assert_eq!((event.action, event.branch, job), (5, 0, b"job".as_slice()));
            Ok(())
        })?);
        bundle.encrypted[0] ^= 1;
        assert!(runner
            .tick(&bundle, price(10), [0; 2], |_, _| panic!())
            .is_err());
        let sealed = keeper.seal_minismash(b"fresh")?;
        runner.with_minismash(&sealed, |bytes| {
            assert_eq!(bytes, b"fresh");
            Ok(())
        })?;
        let mut encrypted = decode(&case["encrypted"]);
        runner.with_minismash(&encrypted, |v| {
            assert_eq!(v, b"private job");
            Ok(())
        })?;
        *encrypted.last_mut().unwrap() ^= 1;
        assert!(runner
            .with_minismash::<()>(&encrypted, |_| panic!())
            .is_err());
    }
    Ok(())
}

// Historical public samples authenticate unrelated workloads. Exercise
// the production pin, ordered path and signed message independently.
#[test]
fn published_endorsements_and_signatures() -> Result<()> {
    use p256::pkcs8::DecodePublicKey;
    let cases: Vec<serde_json::Value> = serde_json::from_str(include_str!(
        "../../../../ios/Tests/SmashiesTests/Vectors/tee-paths.json"
    ))?;
    for v in cases {
        let platform = v["platform"].as_u64().unwrap();
        let now = v["now"].as_u64().unwrap();
        let path: Vec<_> = v["path"].as_array().unwrap().iter().map(decode).collect();
        let mut ders: Vec<_> = path.iter().map(Vec::as_slice).collect();
        let leaf = cert::chain(&ders, platform, now, &PRODUCTION)?;
        let msg = decode(&v["message"]);
        let sig = decode(&v["signature"]);
        if platform == 3 {
            let pck = p256::ecdsa::VerifyingKey::from_public_key_der(leaf.public_key().raw)?;
            cert::p256(pck.to_encoded_point(false).as_bytes(), &msg, &sig)?;
            let key = decode(&v["key"]);
            assert_eq!(msg[320..352], sha(&[&key, &decode(&v["auth"])]));
            cert::p256(
                &[&[4], key.as_slice()].concat(),
                &decode(&v["body"]),
                &decode(&v["bodySignature"]),
            )?;
        } else {
            cert::p384(leaf.public_key().raw, &msg, &sig)?;
        }
        ders.swap(0, 1);
        assert!(cert::chain(&ders, platform, now, &PRODUCTION).is_err());
    }
    Ok(())
}
