// SPDX-License-Identifier: AGPL-3.0-only
use smashies_keeper::{
    abi::*,
    attestation_stealth_binding,
    dregg::{DreggKeeperLease, KeeperNode, MINT},
    sha, stealth, tee,
    transport::unsigned_packet,
    Result,
};
use solana_address::Address;
use solana_hash::Hash;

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
fn registry_binds_address_and_rejects_unverified_jobs() -> Result<()> {
    let address = stealth::address(&[1; 32], &[2; 16]);
    let n = node(&address);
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
    let evidence = tee::QuoteBundle {
        quote: b"fixture",
        certificates: &[],
    };
    let policy = tee::Policy {
        platform: 2,
        image: [3; 48],
        snp_floor: [0; 4],
        tdx_floor: [0; 16],
        max_age_ms: 10000,
        skew_ms: 0,
    };
    use base64::{engine::general_purpose::STANDARD, Engine};
    use serde_json::json;
    let data = STANDARD.encode(n.encode()?);
    let mut rpc = smashies_keeper::transport::JsonRpc::new(|request| {
        assert_eq!(request["params"][0][0], key(5).to_string());
        Ok(
            json!({"id":request["id"],"jsonrpc":"2.0","result":{"value":[{
                "data":[data,"base64"],"owner":key(4).to_string(),"lamports":1,"executable":false
            }]}}),
        )
    });
    let challenge = tee::Challenge::new()?;
    assert!(tee::registered_node(&mut rpc, key(3), key(5)).is_err());
    let account = tee::registered_node(&mut rpc, key(4), key(5))?;
    assert_eq!(account.node(), &n);
    assert!(account
        .verify_quote(&address, b"test endpoint", &evidence, challenge, &policy)
        .is_err());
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
