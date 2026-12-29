// SPDX-License-Identifier: AGPL-3.0-only
//! Keep account reads, unsigned planning and confirmed execution separate.
use crate::{abi::*, crank::Step, require, Result};
use base64::{engine::general_purpose::STANDARD, Engine};
use serde_json::{json, Value};
use solana_address::Address;
use solana_hash::Hash;
use solana_message::{
    v1::{Message, TransactionConfig},
    VersionedMessage,
};
use solana_transaction::versioned::VersionedTransaction;
use std::collections::{BTreeMap, HashSet};

pub struct Account {
    pub owner: Address,
    pub lamports: u64,
    pub data: Vec<u8>,
}
/// Only absent accounts may be omitted. Read all requested keys at one bank.
pub type Snapshot = BTreeMap<Address, Account>;

pub enum Dispatch {
    ConfirmedFirst,
    Emitted,
}
pub trait ChainTransport {
    fn accounts(&mut self, keys: &[Address]) -> Result<Snapshot>;
    fn rent(&mut self, bytes: usize) -> Result<u64>;
    /// Confirm just the first transaction, or emit an unsigned batch and stop.
    fn execute(&mut self, payer: Address, remaining: &[Step]) -> Result<Dispatch>;
}

pub fn message(payer: Address, step: &Step, hash: Hash) -> Result<VersionedMessage> {
    let config = TransactionConfig::empty()
        .with_compute_unit_limit(MAX_CU as u32)
        .with_loaded_accounts_data_size_limit(LOADED_DATA_LIMIT);
    Ok(VersionedMessage::V1(Message::try_compile_with_config(
        &payer,
        std::slice::from_ref(&step.instruction),
        hash,
        config,
    )?))
}

pub fn unsigned_packet(payer: Address, step: &Step, hash: Hash) -> Result<Vec<u8>> {
    let message = message(payer, step, hash)?;
    let tx = VersionedTransaction {
        signatures: vec![Default::default(); usize::from(message.header().num_required_signatures)],
        message,
    };
    let bytes = wincode::serialize(&tx)?;
    require(bytes.len() <= V1_PACKET_BYTES, "oversized v1 packet")?;
    Ok(bytes)
}

/// With no hashes, emit zero-blockhash templates. A signed batch must
/// refresh repeated messages with distinct recent blockhashes.
pub fn packet_batch(payer: Address, steps: &[Step], hashes: &[Hash]) -> Result<Value> {
    require(
        hashes.is_empty() || hashes.len() == steps.len(),
        "supply one blockhash per step",
    )?;
    let mut unique = HashSet::new();
    let mut packets = Vec::with_capacity(steps.len());
    for (i, step) in steps.iter().enumerate() {
        let hash = hashes.get(i).cloned().unwrap_or_default();
        require(
            hashes.is_empty() || hash != Hash::default(),
            "zero blockhash",
        )?;
        let bytes = unsigned_packet(payer, step, hash)?;
        let wire = STANDARD.encode(&bytes);
        if !hashes.is_empty() {
            require(unique.insert(wire.clone()), "duplicate v1 message")?;
        }
        packets.push(json!({"step":step.phase,"bytes":bytes.len(),"unsigned":wire}));
    }
    Ok(json!({"version":1,"encoding":"base64","templates":hashes.is_empty(),"packets":packets}))
}

/// The callback posts a JSON-RPC request and returns its complete response.
/// No signing key or sendTransaction method is used by this adapter.
pub struct JsonRpc<F> {
    post: F,
    id: u64,
    pub batch: Option<Value>,
}
impl<F: FnMut(Value) -> Result<Value>> JsonRpc<F> {
    pub fn new(post: F) -> Self {
        Self {
            post,
            id: 0,
            batch: None,
        }
    }
    fn call(&mut self, method: &str, params: Value) -> Result<Value> {
        self.id += 1;
        let mut response =
            (self.post)(json!({"jsonrpc":"2.0","id":self.id,"method":method,"params":params}))?;
        require(
            response["id"] == self.id
                && response["jsonrpc"] == "2.0"
                && response.get("error").is_none()
                && response.get("result").is_some(),
            "invalid or failed JSON-RPC response",
        )?;
        Ok(response["result"].take())
    }
}
impl<F: FnMut(Value) -> Result<Value>> ChainTransport for JsonRpc<F> {
    fn accounts(&mut self, keys: &[Address]) -> Result<Snapshot> {
        let names = keys.iter().map(ToString::to_string).collect::<Vec<_>>();
        let response = self.call(
            "getMultipleAccounts",
            json!([names,{"encoding":"base64","commitment":"confirmed"}]),
        )?;
        let values = response["value"].as_array().ok_or("missing accounts")?;
        require(values.len() == keys.len(), "incomplete RPC snapshot")?;
        let mut snapshot = Snapshot::new();
        for (&key, v) in keys.iter().zip(values) {
            if v.is_null() {
                continue;
            }
            require(
                v["executable"] == false && v["data"][1] == "base64",
                "unexpected account encoding or executable",
            )?;
            let data = STANDARD.decode(v["data"][0].as_str().ok_or("missing data")?)?;
            if let Some(n) = v.get("space") {
                require(*n == data.len(), "truncated account")?;
            }
            snapshot.insert(
                key,
                Account {
                    owner: v["owner"].as_str().ok_or("missing owner")?.parse()?,
                    lamports: v["lamports"].as_u64().ok_or("missing lamports")?,
                    data,
                },
            );
        }
        Ok(snapshot)
    }
    fn rent(&mut self, bytes: usize) -> Result<u64> {
        self.call(
            "getMinimumBalanceForRentExemption",
            json!([bytes,{"commitment":"confirmed"}]),
        )?
        .as_u64()
        .ok_or_else(|| "missing rent".into())
    }
    fn execute(&mut self, payer: Address, remaining: &[Step]) -> Result<Dispatch> {
        require(!remaining.is_empty(), "empty transaction plan")?;
        let latest = self.call("getLatestBlockhash", json!([{"commitment":"confirmed"}]))?;
        let hash = latest["value"]["blockhash"]
            .as_str()
            .ok_or("missing blockhash")?
            .parse()?;
        let mut batch = packet_batch(payer, remaining, &[])?;
        batch["next"] = packet_batch(payer, &remaining[..1], &[hash])?["packets"][0].take();
        batch["lastValidBlockHeight"] = latest["value"]["lastValidBlockHeight"].clone();
        self.batch = Some(batch);
        Ok(Dispatch::Emitted)
    }
}
