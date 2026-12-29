// SPDX-License-Identifier: AGPL-3.0-only
use smashies_keeper::{
    abi::*,
    attestation_stealth_binding,
    dregg::{sealed_job_digest, DreggKeeperLease, KeeperNode, MINT},
    sha, stealth,
    transport::unsigned_packet,
    triggers::*,
    Digest, Result,
};
use solana_address::Address;
use solana_hash::Hash;

struct FixtureVerifier(Digest);

impl QuoteVerifier for FixtureVerifier {
    fn verify(
        &self,
        evidence: &[u8],
        nonce: &Digest,
        measurement: &[u8],
        binding: &Digest,
    ) -> Result<()> {
        if evidence == b"fixture"
            && *nonce == [4; 32]
            && measurement == [3; 48]
            && *binding == self.0
        {
            Ok(())
        } else {
            Err("bad test quote".into())
        }
    }
}

fn key(byte: u8) -> Address {
    Address::new_from_array([byte; 32])
}
fn node(address: &[u8]) -> KeeperNode {
    KeeperNode {
        operator: key(1),
        bond_ata: key(2),
        bonded_dregg: MIN_KEEPER_BOND_DREGG as u64,
        min_park_dregg: 100,
        min_bounty_per_exec: 0,
        tee_platform: 2,
        measurement: [3; 48],
        stealth_binding: sha(&[&[0x3c], &2u64.to_le_bytes(), &[3; 48], address]),
        endpoint_digest: sha(&[b"test endpoint"]),
        status: 1,
    }
}

#[test]
fn registry_binds_quote_address_and_encrypted_job() -> Result<()> {
    let address = stealth::address(&[1; 32], &[2; 16]);
    let n = node(&address);
    let verifier = FixtureVerifier(n.stealth_binding);
    assert_eq!(
        attestation_stealth_binding(2, &[3; 48], &address)?,
        n.stealth_binding
    );
    assert_ne!(
        attestation_stealth_binding(3, &[3; 48], &address)?,
        n.stealth_binding
    );
    assert!(attestation_stealth_binding(4, &[3; 48], &address).is_err());
    assert!(attestation_stealth_binding(2, &[3; 32], &address).is_err());
    assert!(attestation_stealth_binding(2, &[0; 48], &address).is_err());
    assert!(attestation_stealth_binding(2, &[3; 48], &address[1..]).is_err());
    assert!(n
        .verify_quote(&address, b"other", b"fixture", &[4; 32], &verifier)
        .is_err());
    assert!(n
        .verify_quote(&address, b"test endpoint", b"fixture", &[5; 32], &verifier)
        .is_err());
    let keeper = n.verify_quote(&address, b"test endpoint", b"fixture", &[4; 32], &verifier)?;
    let policy = Policy {
        trigger: Trigger::Limit {
            band: Band {
                lower: 90,
                upper: 110,
                regimes: [255; 32],
            },
        },
        earliest: 0,
        expiry: 100,
        max_conf_bps: 100,
    };
    let bundle = Bundle::seal_registered(&keeper, &[7; 32], [9; 12], &policy, b"job")?;
    assert_eq!(
        sealed_job_digest(&bundle.delivery)?,
        sha(&[&bundle.delivery])
    );
    assert!(sealed_job_digest(&bundle.delivery[1..]).is_err());
    assert!(Runner::from_registered([1; 32], [0; 16], &keeper).is_err());
    let runner = Runner::from_registered([1; 32], [2; 16], &keeper)?;
    let observation = Observation {
        slot: 5,
        price_e6: 100,
        conf_e6: 1,
        publish_time: 42,
    };
    assert!(runner.tick(&bundle, observation, [0; 2], |event, job| {
        assert_eq!((event.action, job), (5, b"job".as_slice()));
        Ok(())
    })?);
    Ok(())
}

#[test]
fn registry_layout_and_packets() -> Result<()> {
    let n = node(&stealth::address(&[1; 32], &[2; 16]));
    assert_eq!(n.slots(299)?, 2);
    assert!(n.slots(99).is_err());
    let mut raw = n.encode()?;
    assert_eq!(&raw[..8], b"SPLFKPR1");
    assert_eq!(KeeperNode::decode(&raw)?, n);
    raw[K_STATUS] = 2;
    assert!(KeeperNode::decode(&raw).is_err());
    assert!(KeeperNode::decode(&raw[1..]).is_err());
    let l = DreggKeeperLease {
        owner: key(3),
        keeper_node: key(4),
        escrow_ata: key(5),
        target_account: key(6),
        sealed_job_digest: [7; 32],
        parked_principal: 100,
        bounty_remaining: 10,
        bounty_per_exec: 5,
        last_progress: 5,
        status: 1,
    };
    let mut raw = l.encode()?;
    assert_eq!(&raw[..8], b"SPLFDRG1");
    assert_eq!(DreggKeeperLease::decode(&raw)?, l);
    raw[D_REMAINING..D_RATE].fill(255);
    assert!(DreggKeeperLease::decode(&raw).is_err());
    assert!(DreggKeeperLease::decode(&raw[..207]).is_err());
    let (program, record, wallet) = (key(8), key(9), key(10));
    for (step, op, len, accounts, signers) in [
        (n.register(program, l.keeper_node, wallet)?, 22, 146, 7, 2),
        (n.retire(program, l.keeper_node, wallet)?, 22, 2, 7, 1),
        (l.open(program, record, wallet, &n)?, 23, 57, 9, 2),
        (l.claim(program, record, wallet, &n)?, 24, 1, 9, 1),
        (l.close(program, record, wallet)?, 25, 1, 7, 1),
    ] {
        let ix = &step.instruction;
        assert_eq!(
            (ix.data[0], ix.data.len(), ix.accounts.len()),
            (op, len, accounts)
        );
        assert_eq!(ix.accounts.iter().filter(|a| a.is_signer).count(), signers);
        assert_eq!(ix.accounts[accounts - 3].pubkey, MINT);
        assert!(ix.accounts[accounts - 3..]
            .iter()
            .all(|a| !a.is_writable && !a.is_signer));
        assert!(
            unsigned_packet(ix.accounts[0].pubkey, &step, Hash::default())?.len()
                <= V1_PACKET_BYTES
        );
    }
    Ok(())
}
