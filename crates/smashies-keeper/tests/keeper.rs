// SPDX-License-Identifier: AGPL-3.0-only
use serde_json::json;
use smashies_keeper::{
    abi::*, crank::*, hex, http::Router, pir_server::*, sha, stealth, transport::*, triggers::*,
    Digest, Relay, Result,
};
use solana_address::Address;
use solana_hash::Hash;

fn key(i: u8) -> Key {
    Key(Address::new_from_array([i; 32]))
}
fn relay(action: u8, priced: bool, matcher: bool) -> Relay {
    let mut s = [0; SPLIFF_STATEMENT_BYTES];
    let mut proof = vec![0; PROOF_LEN];
    s[..5].copy_from_slice(b"SPLF\x00");
    proof[..5].copy_from_slice(&s[..5]);
    s[S_ACTION] = action;
    for (i, field) in [S_DOMAIN, S_ANCHOR, S_NF0, S_NF1, S_CM0, S_CM1]
        .into_iter()
        .enumerate()
    {
        s[field] = 1 + i as u8;
    }
    if action == 1 {
        s[S_IN] = 10
    }
    if action == 3 {
        s[S_OUT] = 10
    }
    if (4..=7).contains(&action) || matcher {
        s[S_POLICY] = 11
    }
    if priced {
        s[S_PRICE..S_CONF].copy_from_slice(&2_000_000u64.to_le_bytes());
        s[S_CONF] = 100;
        s[S_SLOT] = 42;
    }
    Relay::new(&s, proof).unwrap()
}
fn route(venue: Venue, priced: bool, payload: Vec<u8>) -> Route {
    Route {
        program: key(1),
        payer: key(2),
        vault: key(3),
        scratch: key(4),
        vk: key(5),
        cone: key(6),
        signing_receipt: None,
        pyth: priced.then(|| key(7)),
        venue,
        payload: hex(&payload),
    }
}

#[test]
fn frame_and_observation_boundaries() {
    let r = relay(5, true, false);
    let mut s = *r.statement();
    let mut proof = r.proof().to_vec();
    for i in 4..8 {
        proof[i] = 2;
        if i == 4 {
            s[i] = 2;
        }
        assert!(Relay::new(&s, proof.clone()).is_err());
        proof[i] = 0;
        s[4] = 0;
    }
    for slot in [41, 42, 62, 63] {
        assert_eq!(
            smashies_keeper::triggers::ready(&r, slot, Some(price(slot))),
            (42..=62).contains(&slot)
        );
    }
}

#[test]
fn dispatch_and_stage_layouts() -> Result<()> {
    for a in 1..=15 {
        let venue = match a {
            1 | 3 => Venue::Cash {
                wallet: key(8),
                reserve: key(9),
                mint: key(10),
            },
            2 => Venue::Transfer,
            4 | 6 => Venue::Order { order: key(8) },
            5 => Venue::Fill {
                order: key(8),
                pool: key(9),
            },
            7 => Venue::Cross {
                order: key(8),
                other_payer: key(9),
                other_receipt: key(10),
                other_scratch: key(11),
                other_spent: [key(12), key(13)],
                other_order: key(14),
            },
            12..=14 => Venue::Position {
                market: key(8),
                lease: key(9),
            },
            _ => Venue::Market {
                market: key(8),
                fresh: a == 9,
            },
        };
        let mut payload = match a {
            1..=4 | 6 => vec![],
            9 => vec![1; 48],
            12 => vec![1; 64],
            _ => vec![1; 32],
        };
        if (12..=14).contains(&a) {
            payload.extend(if a == 12 { 102u64 } else { 0 }.to_le_bytes());
        }
        let mut r = route(venue, a != 1, payload);
        let relay = relay(a, a != 1, a == 15);
        for signing in [false, true] {
            r.signing_receipt = signing.then(|| key(15));
            let plan = Crank::new(&r, &relay)?.initial_plan(1234)?;
            let ix = &plan[11].instruction;
            assert_eq!(
                ix.accounts.len(),
                5 + usize::from(a == 15) - usize::from(signing)
            );
            assert_eq!(ix.accounts[3].is_signer, signing);
            if a == 15 {
                assert_eq!(ix.accounts[4].pubkey, key(8).0);
            }
            let settle = &plan[24].instruction;
            assert_eq!(settle.data[0], 6 + a);
            let count = [12, 8, 13, 9, 10, 9, 15, 9, 9, 9, 9, 10, 10, 10, 9][a as usize - 1];
            assert_eq!(settle.accounts.len(), count);
            if a != 1 {
                let at = match a {
                    5 | 7 | 12..=14 => 8,
                    _ => count - 1,
                };
                assert_eq!(settle.accounts[at].pubkey, key(7).0);
                assert!(!settle.accounts[at].is_writable);
            }
        }
    }
    let r = route(Venue::Transfer, false, vec![]);
    let plan = Crank::new(&r, &relay(2, false, false))?.initial_plan(1234)?;
    let hashes = vec![Hash::new_from_array([1; 32]); 25];
    assert!(packet_batch(r.payer.0, &plan, &hashes).is_err());
    let batch = packet_batch(r.payer.0, &plan, &[])?;
    assert_eq!(batch["packets"][1]["bytes"], 4023);
    assert_eq!(batch["packets"][9]["bytes"], 3587);
    Ok(())
}

fn price(slot: u64) -> Observation {
    Observation {
        slot,
        price_e6: 2_000_000,
        conf_e6: 100,
        publish_time: 100,
    }
}
#[test]
fn full_price_update_and_blind_queue() -> Result<()> {
    let mut data = vec![0; PYTH_DATA_LEN];
    data[..8].copy_from_slice(&PYTH_DISCRIMINATOR.to_le_bytes());
    data[PYTH_FEED - 1] = 1;
    data[PYTH_FEED..PYTH_PRICE].fill(7);
    data[PYTH_PRICE..PYTH_CONF].copy_from_slice(&200_000_001u64.to_le_bytes());
    data[PYTH_CONF..PYTH_EXP].copy_from_slice(&9999u64.to_le_bytes());
    data[PYTH_EXP..PYTH_TIME].copy_from_slice(&(-8i32).to_le_bytes());
    data[PYTH_TIME] = 100;
    let parse = |d: &[u8], now| price_update_v2(PYTH_OWNER, d, &[7; 32], 42, now);
    assert_eq!(parse(&data, 130)?, price(42));
    assert!(parse(&data, 131).is_err() && parse(&data, 99).is_err());
    for (i, b) in [
        (0, 0),
        (PYTH_FEED - 1, 0),
        (PYTH_FEED, 0),
        (PYTH_EXP, 1),
        (PYTH_PRICE + 7, 255),
        (PYTH_CONF + 4, 1),
    ] {
        let mut bad = data.clone();
        bad[i] = b;
        assert!(parse(&bad, 105).is_err());
    }
    assert!(price_update_v2(key(7).0, &data, &[7; 32], 42, 100).is_err());
    data[PYTH_PRICE..PYTH_CONF].copy_from_slice(&2_000_000u64.to_le_bytes());
    data[PYTH_CONF..PYTH_EXP].copy_from_slice(&100u64.to_le_bytes());
    data[PYTH_EXP..PYTH_TIME].copy_from_slice(&(-6i32).to_le_bytes());
    let p = parse(&data, 100)?;
    let mut q = BlindQueue::default();
    q.enqueue(relay(5, true, false));
    q.enqueue(relay(7, true, false));
    for wrong in [
        price(41),
        Observation { price_e6: 1, ..p },
        Observation { conf_e6: 99, ..p },
    ] {
        assert_eq!(q.tick(42, Some(wrong), |_| panic!())?, 0);
    }
    assert!(q.tick(42, Some(p), |_| Err("unconfirmed".into())).is_err());
    assert_eq!(q.tick(42, Some(p), |_| Ok(()))?, 1);
    assert_eq!(q.tick(42, Some(p), |_| panic!())?, 0);
    Ok(())
}

fn band(lower: u64) -> Band {
    Band {
        lower,
        upper: lower + 1000,
        regimes: [255; 32],
    }
}
fn policy(trigger: Trigger) -> Policy {
    Policy {
        trigger,
        earliest: 10,
        expiry: u64::MAX,
        max_conf_bps: 100,
    }
}

#[test]
fn order_and_lease_boundaries() {
    let limit = policy(Trigger::Limit {
        band: band(2_000_000),
    });
    assert!(limit.evaluate(price(9), [0; 2]).is_none());
    assert_eq!(limit.evaluate(price(10), [0; 2]).unwrap().branch, 0);
    let oco = policy(Trigger::Oco {
        primary: band(1_000_000),
        alternate: band(2_000_000),
    });
    assert_eq!(oco.evaluate(price(10), [0; 2]).unwrap().branch, 1);
    let dca = |n| {
        policy(Trigger::Dca {
            band: band(2_000_000),
            interval: 5,
            last_slot: Some(10),
            remaining_slices: n,
        })
    };
    assert!(dca(3).evaluate(price(14), [0; 2]).is_none());
    assert_eq!(
        dca(3).evaluate(price(15), [0; 2]).unwrap(),
        Event {
            action: 5,
            branch: 128,
            next_slot: 20
        }
    );
    assert_eq!(dca(1).evaluate(price(15), [0; 2]).unwrap().branch, 0);
    let perp = policy(Trigger::Perp {
        position: Position {
            maturity: 70,
            long: 50_000,
            short: 0,
            entry_long: 2_000_000,
            entry_short: 2_000_000,
            collateral: 5000,
            gain_cap: 10_000,
            snapshot: [0; 2],
        },
        renew_at: 65,
    });
    assert!(perp.evaluate(price(64), [0; 2]).is_none());
    assert_eq!(
        perp.evaluate(price(70), [0; 2]).unwrap(),
        Event {
            action: 13,
            branch: 1,
            next_slot: 130
        }
    );
    assert!(perp.evaluate(price(70), [20, 0]).is_none());
    assert!(perp
        .evaluate(
            Observation {
                price_e6: 1_999_999,
                ..price(70)
            },
            [0; 2]
        )
        .is_none());
    assert_eq!(
        perp.evaluate(price(71), [20, 0]).unwrap(),
        Event {
            action: 14,
            branch: 0,
            next_slot: 0
        }
    );
}

struct TestQuote(Digest);
impl QuoteVerifier for TestQuote {
    fn verify(
        &self,
        evidence: &[u8],
        nonce: &Digest,
        measurement: &[u8],
        binding: &Digest,
    ) -> Result<()> {
        if evidence == b"test" && *nonce == [3; 32] && measurement == [7; 48] && *binding == self.0
        {
            Ok(())
        } else {
            Err("quote mismatch".into())
        }
    }
}
#[test]
fn attested_callback_only_on_eligible_price() -> Result<()> {
    let a = stealth::address(&[2; 32], &[9; 16]);
    let verifier = TestQuote(sha(&[&[0x3c], &2u64.to_le_bytes(), &[7; 48], &a]));
    assert!(stealth::attestation_stealth_binding(0, &[7; 48], &a).is_err());
    assert!(stealth::attestation_stealth_binding(2, &[7; 32], &a).is_err());
    assert!(Runner::attest([2; 32], [9; 16], 1, &[7; 48], &[3; 32], b"test", &verifier).is_err());
    let mut bundle = Bundle::seal(
        2,
        &[7; 48],
        &a,
        &[6; 32],
        [1; 12],
        &policy(Trigger::Limit {
            band: band(2_000_000),
        }),
        b"private job",
    )?;
    let attest = |d| Runner::attest([2; 32], d, 2, &[7; 48], &[3; 32], b"test", &verifier);
    assert!(attest([8; 16]).is_err());
    let runner = attest([9; 16])?;
    assert!(!runner.tick(&bundle, price(9), [0; 2], |_, _| panic!())?);
    assert!(runner.tick(&bundle, price(10), [0; 2], |e, data| {
        assert_eq!(e.branch, 0);
        assert_eq!(data, b"private job");
        Ok(())
    })?);
    bundle.encrypted[0] ^= 1;
    assert!(runner
        .tick(&bundle, price(10), [0; 2], |_, _| panic!())
        .is_err());
    Ok(())
}

#[test]
fn http_and_rpc_without_sockets() -> Result<()> {
    let mut router = Router::default();
    router.epochs.insert(9, Epoch::build(&[[42; 32]; 256])?);
    router.index = Some(Tachyon::build(&[[1; 32]]));
    let request = |method: &str, path: &str, body: &[u8], status: u16| {
        let mut input = format!(
            "{method} {path} HTTP/1.1\r\nContent-Length: {}\r\n\r\n",
            body.len()
        )
        .into_bytes();
        input.extend(body);
        let mut reply = Vec::new();
        router
            .handle(&input[..], &mut reply, |r| {
                assert_eq!(r.action(), 2);
                Ok(())
            })
            .unwrap();
        assert!(reply.starts_with(format!("HTTP/1.1 {status} ").as_bytes()));
        let off = reply.windows(4).position(|x| x == b"\r\n\r\n").unwrap() + 4;
        reply.split_off(off)
    };
    request("GET", "/health", &[], 200);
    assert_eq!(
        request("GET", "/epoch/9", &[], 200),
        router.epochs[&9].bytes()
    );
    let mut q = vec![0; 8 + QUERY_BYTES];
    q[0] = 9;
    assert_eq!(request("POST", "/pir-query", &q, 200).len(), REPLY_BYTES);
    request("GET", &format!("/tachyon-gap/{}", hex(&[1; 32])), &[], 409);
    request("GET", &format!("/tachyon-gap/{}", hex(&[2; 32])), &[], 200);
    let r = relay(2, false, false);
    let mut json = r.encode()?;
    request("POST", "/relay", &json, 202);
    json.pop();
    json.extend(br#","witness":""}"#);
    request("POST", "/relay", &json, 400);
    let route = route(Venue::Transfer, false, vec![]);
    let plan = Crank::new(&route, &r)?.initial_plan(100)?;
    let mut rpc = JsonRpc::new(|req| {
        let result = match req["method"].as_str().unwrap() {
            "getMultipleAccounts" => json!({"value":[null]}),
            "getMinimumBalanceForRentExemption" => json!(100),
            "getLatestBlockhash" => {
                json!({"value":{"blockhash":key(8).0.to_string(),"lastValidBlockHeight":99}})
            }
            _ => panic!(),
        };
        Ok(json!({"id":req["id"],"jsonrpc":"2.0","result":result}))
    });
    assert!(rpc.accounts(&[route.scratch.0])?.is_empty());
    assert_eq!(rpc.rent(SCRATCH_LEN)?, 100);
    assert!(matches!(
        rpc.execute(route.payer.0, &plan)?,
        Dispatch::Emitted
    ));
    let batch = rpc.batch.unwrap();
    assert_eq!(batch["packets"].as_array().unwrap().len(), 25);
    assert_ne!(batch["next"]["unsigned"], batch["packets"][0]["unsigned"]);
    Ok(())
}

#[test]
fn custom_matcher_resume() -> Result<()> {
    use base64::{engine::general_purpose::STANDARD, Engine};
    let src = include_str!("../../../web/src/constants.js");
    let base64 = src
        .lines()
        .find_map(|s| s.strip_prefix("export const CONE_BASE64 = '"))
        .unwrap()
        .trim_end_matches("';");
    let mut cone = STANDARD.decode(base64)?;
    let first = (8..cone.len()).find(|&i| cone[i] != 0).unwrap();
    let weight = first + 3;
    cone[weight] = 0;
    assert!(validate_matcher(&cone).is_err());
    cone[weight] = 1;
    let pin = validate_matcher(&cone)?;
    let program = key(1).0;
    let payer = key(2).0;
    let mut data = vec![0; SCRATCH_HEADER_LEN];
    data[..8].copy_from_slice(&MAGIC_SCRATCH_U64.to_le_bytes());
    data[8..40].copy_from_slice(payer.as_ref());
    for i in [40, 44] {
        data[i..i + 4].copy_from_slice(&(cone.len() as u32).to_le_bytes());
    }
    data[PAGE_KIND] = 2;
    data[PAGE_HASH..PAGE_HASH + 8].copy_from_slice(&(17u64 * 512).to_le_bytes());
    data.extend(&cone);
    for (account, expected) in [
        (serde_json::Value::Null, 169),
        (
            json!({"owner":program.to_string(),"lamports":111,"executable":false,"data":[STANDARD.encode(&data),"base64"]}),
            47,
        ),
    ] {
        let mut rpc = JsonRpc::new(|q| {
            let result = match q["method"].as_str().unwrap() {
                "getMultipleAccounts" => json!({"value":[account]}),
                "getMinimumBalanceForRentExemption" => json!(111),
                "getLatestBlockhash" => {
                    json!({"value":{"blockhash":key(3).0.to_string(),"lastValidBlockHeight":123}})
                }
                _ => panic!(),
            };
            Ok(json!({"id":q["id"],"jsonrpc":"2.0","result":result}))
        });
        assert_eq!(
            resume_matcher(&mut rpc, program, payer, &cone, pin)?,
            Outcome::Emitted
        );
        let batch = rpc.batch.unwrap();
        let packets = batch["packets"].as_array().unwrap();
        assert_eq!(packets.len(), expected);
        let last = STANDARD.decode(packets.last().unwrap()["unsigned"].as_str().unwrap())?;
        let tx: solana_transaction::versioned::VersionedTransaction = wincode::deserialize(&last)?;
        assert_eq!(tx.message.instructions()[0].data, [IX_SEAL as u8, 1]);
        if expected == 47 {
            assert_eq!(packets[0]["step"]["seal_matcher"], 17 * 512);
        }
    }
    Ok(())
}
