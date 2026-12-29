// SPDX-License-Identifier: AGPL-3.0-only
//! Classic SPL keeper custody. Pass each Step to transport::message or
//! transport::unsigned_packet. Allocate the record and token accounts first.
use crate::{
    abi::*,
    attestation_stealth_binding, bytes,
    crank::{guest, ro, rw, sign, Phase, Step},
    require, sha,
    stealth::CIPHERTEXT_BYTES,
    triggers::QuoteVerifier,
    word, Digest, Result,
};
use solana_address::Address;
use solana_instruction::AccountMeta;

pub const MINT: Address = Address::new_from_array(DREGG_MINT);

/// Created only after the caller's quote verifier accepts the registry binding.
pub struct VerifiedKeeper<'a> {
    pub(crate) address: &'a [u8],
    pub(crate) binding: Digest,
}

pub fn authority(program: Address, record: Address) -> Address {
    Address::find_program_address(&[b"smash-dr", record.as_ref()], &program).0
}

pub fn sealed_job_digest(delivery: &[u8]) -> Result<Digest> {
    require(
        delivery.len() == CIPHERTEXT_BYTES,
        "invalid stealth ciphertext length",
    )?;
    Ok(sha(&[delivery]))
}

fn key(data: &[u8], at: usize) -> Address {
    Address::new_from_array(bytes(data, at))
}

fn put(data: &mut [u8], at: usize, field: &[u8]) {
    data[at..at + field.len()].copy_from_slice(field);
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct KeeperNode {
    pub operator: Address,
    pub bond_ata: Address,
    pub bonded_dregg: u64,
    pub min_park_dregg: u64,
    pub min_bounty_per_exec: u64,
    pub tee_platform: u64,
    pub measurement: [u8; 48],
    pub stealth_binding: Digest,
    pub endpoint_digest: Digest,
    pub status: u64,
}

impl KeeperNode {
    fn validate(&self) -> Result<()> {
        require(
            match self.status {
                1 => self.bonded_dregg >= MIN_KEEPER_BOND_DREGG as u64,
                2 => self.bonded_dregg == 0,
                _ => false,
            },
            "invalid node status or bond",
        )?;
        require(
            self.min_park_dregg > 0
                && (1..=3).contains(&self.tee_platform)
                && self.measurement != [0; 48]
                && self.stealth_binding != [0; 32]
                && self.endpoint_digest != [0; 32],
            "invalid keeper terms or attestation",
        )
    }

    pub fn decode(data: &[u8]) -> Result<Self> {
        require(
            data.len() == KEEPER_NODE_LEN && word(data, 0) == MAGIC_KEEPER_NODE as u64,
            "invalid keeper record",
        )?;
        let node = Self {
            operator: key(data, K_OPERATOR),
            bond_ata: key(data, K_BOND_ATA),
            bonded_dregg: word(data, K_BONDED),
            min_park_dregg: word(data, K_MIN_PARK),
            min_bounty_per_exec: word(data, K_MIN_BOUNTY),
            tee_platform: word(data, K_PLATFORM),
            measurement: bytes(data, K_MEASUREMENT),
            stealth_binding: bytes(data, K_BINDING),
            endpoint_digest: bytes(data, K_ENDPOINT),
            status: word(data, K_STATUS),
        };
        node.validate()?;
        Ok(node)
    }

    pub fn encode(&self) -> Result<[u8; KEEPER_NODE_LEN]> {
        self.validate()?;
        let mut data = [0; KEEPER_NODE_LEN];
        for (at, n) in [
            (0, MAGIC_KEEPER_NODE as u64),
            (K_BONDED, self.bonded_dregg),
            (K_MIN_PARK, self.min_park_dregg),
            (K_MIN_BOUNTY, self.min_bounty_per_exec),
            (K_PLATFORM, self.tee_platform),
            (K_STATUS, self.status),
        ] {
            put(&mut data, at, &n.to_le_bytes());
        }
        put(&mut data, K_OPERATOR, self.operator.as_ref());
        put(&mut data, K_BOND_ATA, self.bond_ata.as_ref());
        put(&mut data, K_MEASUREMENT, &self.measurement);
        put(&mut data, K_BINDING, &self.stealth_binding);
        put(&mut data, K_ENDPOINT, &self.endpoint_digest);
        Ok(data)
    }

    /// Authenticate the program owner of the account before decoding it.
    /// Use a verifier configured for the expected platform and image.
    pub fn verify_quote<'a>(
        &self,
        address: &'a [u8],
        endpoint: &[u8],
        evidence: &[u8],
        nonce: &Digest,
        verifier: &impl QuoteVerifier,
    ) -> Result<VerifiedKeeper<'a>> {
        self.validate()?;
        let binding = attestation_stealth_binding(self.tee_platform, &self.measurement, address)?;
        require(
            self.status == 1
                && self.stealth_binding == binding
                && self.endpoint_digest == sha(&[endpoint]),
            "inactive or inconsistent keeper",
        )?;
        verifier.verify(evidence, nonce, &self.measurement, &binding)?;
        Ok(VerifiedKeeper { address, binding })
    }

    pub fn slots(&self, principal: u64) -> Result<u64> {
        self.validate()?;
        require(
            self.status == 1 && principal >= self.min_park_dregg,
            "unavailable tier",
        )?;
        Ok(principal / self.min_park_dregg)
    }

    pub fn register(&self, program: Address, node: Address, wallet: Address) -> Result<Step> {
        require(self.status == 1, "expected active terms")?;
        let mut data = vec![IX_KEEPER_REGISTER as u8, 0];
        data.extend_from_slice(&self.encode()?[K_BONDED..K_STATUS]);
        Ok(custody_step(
            program,
            Phase::RegisterKeeper,
            self.operator,
            node,
            wallet,
            self.bond_ata,
            data,
        ))
    }

    pub fn retire(&self, program: Address, node: Address, wallet: Address) -> Result<Step> {
        self.validate()?;
        require(self.status == 1, "already retired")?;
        Ok(custody_step(
            program,
            Phase::RetireKeeper,
            self.operator,
            node,
            wallet,
            self.bond_ata,
            vec![IX_KEEPER_REGISTER as u8, 1],
        ))
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DreggKeeperLease {
    pub owner: Address,
    pub keeper_node: Address,
    pub escrow_ata: Address,
    pub target_account: Address,
    pub sealed_job_digest: Digest,
    pub parked_principal: u64,
    pub bounty_remaining: u64,
    pub bounty_per_exec: u64,
    pub last_progress: u64,
    pub status: u64,
}

impl DreggKeeperLease {
    fn validate(&self) -> Result<()> {
        require(
            self.sealed_job_digest != [0; 32]
                && self
                    .parked_principal
                    .checked_add(self.bounty_remaining)
                    .is_some()
                && match self.status {
                    1 => self.parked_principal > 0,
                    2 => self.parked_principal == 0 && self.bounty_remaining == 0,
                    _ => false,
                },
            "invalid keeper lease terms",
        )
    }

    pub fn decode(data: &[u8]) -> Result<Self> {
        require(
            data.len() == DREGG_LEASE_LEN && word(data, 0) == MAGIC_DREGG_LEASE as u64,
            "invalid keeper lease record",
        )?;
        let lease = Self {
            owner: key(data, D_OWNER),
            keeper_node: key(data, D_NODE),
            escrow_ata: key(data, D_ESCROW),
            target_account: key(data, D_TARGET),
            sealed_job_digest: bytes(data, D_JOB),
            parked_principal: word(data, D_PRINCIPAL),
            bounty_remaining: word(data, D_REMAINING),
            bounty_per_exec: word(data, D_RATE),
            last_progress: word(data, D_PROGRESS),
            status: word(data, D_STATUS),
        };
        lease.validate()?;
        Ok(lease)
    }

    pub fn encode(&self) -> Result<[u8; DREGG_LEASE_LEN]> {
        self.validate()?;
        let mut data = [0; DREGG_LEASE_LEN];
        for (at, n) in [
            (0, MAGIC_DREGG_LEASE as u64),
            (D_PRINCIPAL, self.parked_principal),
            (D_REMAINING, self.bounty_remaining),
            (D_RATE, self.bounty_per_exec),
            (D_PROGRESS, self.last_progress),
            (D_STATUS, self.status),
        ] {
            put(&mut data, at, &n.to_le_bytes());
        }
        put(&mut data, D_OWNER, self.owner.as_ref());
        put(&mut data, D_NODE, self.keeper_node.as_ref());
        put(&mut data, D_ESCROW, self.escrow_ata.as_ref());
        put(&mut data, D_TARGET, self.target_account.as_ref());
        put(&mut data, D_JOB, &self.sealed_job_digest);
        Ok(data)
    }

    /// Only the guest reads the initial watermark from the target.
    pub fn open(
        &self,
        program: Address,
        lease: Address,
        wallet: Address,
        node: &KeeperNode,
    ) -> Result<Step> {
        node.slots(self.parked_principal)?;
        require(
            self.status == 1 && self.bounty_per_exec >= node.min_bounty_per_exec,
            "invalid lease tier",
        )?;
        let mut data = vec![IX_KEEPER_LEASE_OPEN as u8];
        data.extend_from_slice(&self.encode()?[D_PRINCIPAL..D_PROGRESS]);
        data.extend_from_slice(&self.sealed_job_digest);
        Ok(self.target_step(
            program,
            lease,
            self.owner,
            wallet,
            Phase::OpenKeeperLease,
            data,
        ))
    }

    pub fn claim(
        &self,
        program: Address,
        lease: Address,
        wallet: Address,
        node: &KeeperNode,
    ) -> Result<Step> {
        self.validate()?;
        require(
            self.status == 1 && self.bounty_remaining > 0 && self.bounty_per_exec > 0,
            "no payable bounty",
        )?;
        Ok(self.target_step(
            program,
            lease,
            node.operator,
            wallet,
            Phase::ClaimKeeperLease,
            vec![IX_KEEPER_LEASE_CLAIM as u8],
        ))
    }

    pub fn close(&self, program: Address, lease: Address, wallet: Address) -> Result<Step> {
        self.validate()?;
        require(self.status == 1, "already closed")?;
        Ok(custody_step(
            program,
            Phase::CloseKeeperLease,
            self.owner,
            lease,
            wallet,
            self.escrow_ata,
            vec![IX_KEEPER_LEASE_CLOSE as u8],
        ))
    }

    fn target_step(
        &self,
        program: Address,
        lease: Address,
        signer: Address,
        wallet: Address,
        phase: Phase,
        data: Vec<u8>,
    ) -> Step {
        let mut accounts = vec![
            sign(signer),
            ro(self.keeper_node),
            AccountMeta::new(lease, phase == Phase::OpenKeeperLease),
            ro(self.target_account),
        ];
        accounts.extend(token_accounts(program, lease, wallet, self.escrow_ata));
        guest(program, phase, accounts, data)
    }
}

fn token_accounts(
    program: Address,
    record: Address,
    wallet: Address,
    escrow: Address,
) -> [AccountMeta; 5] {
    [
        rw(wallet),
        rw(escrow),
        ro(MINT),
        ro(authority(program, record)),
        ro(Address::new_from_array(TOKEN_PROGRAM)),
    ]
}

fn custody_step(
    program: Address,
    phase: Phase,
    signer: Address,
    record: Address,
    wallet: Address,
    escrow: Address,
    data: Vec<u8>,
) -> Step {
    let mut accounts = vec![
        sign(signer),
        AccountMeta::new(record, phase == Phase::RegisterKeeper),
    ];
    accounts.extend(token_accounts(program, record, wallet, escrow));
    guest(program, phase, accounts, data)
}
