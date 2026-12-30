# smashies-keeper

Off-chain Rust library and unsigned transaction planner for the Lean guest. GNU AGPL-3.0-only. Use synthetic funds and public test fixtures. The [proof ledger](../../docs/guide/AUDIT_AND_PROOFS.md) describes open soundness and custody questions. No composed security or constant-time guarantee is claimed.

## Build and check

Run from the workspace root with the pinned Lean dependencies already present. The build reads the generated `abi.rs`, the read-only parameter digests and row table in `smashies.so`, and scalar exports from `web/src/constants.js`. Use matching artifacts from the same checkout.

```sh
(cd lean && lake build smashies-cli && lake exe smashies-emit)
cargo build --locked -p smashies-keeper
cargo test --locked -p smashies-keeper -- --nocapture
keeper=./target/debug/smashies-keeper
"$keeper" --help
```

The tests use Node for the browser comparison and hashing the local CLI. They cache the deterministic public deposit relay and successful Lean PIR comparison in `target/`, keyed by the executable digest and inputs. The first run or a changed executable can take substantially longer. To repeat the expensive Lean computation, run `SMASHIES_REFRESH_PIR=1 cargo test --locked -p smashies-keeper --test sync epoch_authenticated -- --nocapture`. Every run executes the guest in a fresh LiteSVM bank and checks all 256 browser records.

## Plan or resume

Pass a version-1 `.smashrelay` containing only `version`, `statement` and `proof`. The latter two are lowercase hex for the 288-byte statement and 40,520-byte proof. Check the proof with `smashies-cli verify-proof-relay` before funding a run. Parsing only checks the envelope and frame structure. Never upload a private witness, policy or viewing key.

```sh
"$keeper" crank-plan job.smashrelay route.json --rent "$SCRATCH_RENT" > templates.json
"$keeper" crank-plan job.smashrelay route.json --rpc "$RPC_URL" > next.json
"$keeper" matcher-plan job.smashrelay route.json matcher.cone --rpc "$RPC_URL"
"$keeper" crank-plan job.smashrelay route.json --abort --rpc "$RPC_URL"
```

The route file uses base58 account keys. Replace the example strings with your deployment's keys. Pin the cluster, guest, vault, shared pages and intended context independently.

```json
{
  "program": "<program>",
  "payer": "<uploader>",
  "vault": "<vault>",
  "scratch": "<fresh signing key>",
  "vk": "<sealed key page>",
  "cone": "<sealed cone page>",
  "pyth": "<price update account>",
  "venue": {"kind":"fill","order":"<order>","pool":"<registered pool>"},
  "payload": "<32-byte successor commitment as lowercase hex>"
}
```

Omit `payload` for empty instruction tails. Otherwise supply just the bytes after the opcode. The [wire reference](../../docs/guide/WIRE_SPEC.md#settlement-payloads-and-account-order) gives the preimages and byte order. The planner derives the receipt, two spent addresses, reserve authority and classic token program. Set `signing_receipt` to use an already allocated, program-owned, zero-initialized 496-byte signing account. Fresh venue accounts also require advance allocation.

| Statement action | Venue kind and fields | Payload bytes |
|---|---|---|
| 1, 3 | `cash` with wallet, reserve, mint | 0 |
| 2 | `transfer` | 0 |
| 4, 6 | `order` with order | 0, or 96 on create to pin a cancellation capability digest and both refund commitments |
| 6 | `delegated_cancel` with order | 32-byte bearer capability |
| 5 | `external_dex` with order, reserve_sell, reserve_buy, treasury, inventory, router | 40-byte quote, 32-byte lot salt and router data |
| 15 | `request_exit` with market | 32-byte LP burn successor |
| 15 | `force_exit` with market | Same successor followed by the original eight-byte oracle age |
| 5 | `fill` with order, pool | 32 |
| 7 | `cross` with order, other_payer, other_receipt, other_scratch, other_spent (two keys), other_order | 32 |
| 8, 9, 10, 11, 15 | `market` with market, fresh (boolean) | 32, or 48 on first mint and 88 on first PropVault liquidity |
| 12, 13, 14 | `position` with market, lease | 72 on open, otherwise 40 |

Include `pyth` for 5, 7, 10–15 and priced 2, 3, 4, 6, 8, 9. A cross needs the other party's independently prepared receipt and signature. A custom PropVault start adds the read-only registered vault before the optional System Program. Its policy, registry and sealed matcher digests must agree. Use a free kind-2 uploader PDA to install the matcher. The planner checks row boundaries against the guest, prefunds rent, continues contiguous writes and resumes 512-row validation from the page hash field.

Offline planning assumes fresh scratch and ready shared pages. Pass rent for 42,664 bytes in lamports. `packets[].unsigned` is base64 SIMD-0296 v1 with zero signature slots and a 4,096-byte signed limit. Zero-blockhash templates require a new blockhash before signing. Supply `--hashes FILE` after rent for one base58 recent blockhash per line in transaction order. Duplicate messages are rejected in this mode.

RPC mode uses curl for read-only JSON-RPC at confirmed commitment. Choose a trusted endpoint. Only `next` carries a recent blockhash. Verify its expiry, sign externally, confirm and replan after each submission. Repeated continuations need distinct recent blockhashes. No network signing, system deployment or cluster feature activation is assumed.

`resume_crank` reads chain progress after every confirmed step. A transport can instead emit the remaining plan and return immediately. Stop on a disagreement in prefix, owner, hash, status or cursor. Resolve uncertain submissions before retrying. A priced settlement checks Clock and Pyth again. The statement slot may be up to 20 slots old. The exact price and confidence must still match and the oracle publication must be at most 30 seconds old.

For a single external order the quote starts with `SPLFDEX1`, then sold, received and expiry as little-endian u64 words, followed by A and B decimals and six zeros. The router sees four accounts in order. They are the read-only sell treasury, writable buy inventory, writable buy reserve and classic Token program. The router supplies its own authority. Both reserve changes must match exactly. The separate batch planner describes a research interface.

For a delayed PropVault burn use `request_exit` with the original oracle and a verified LP receipt. Preserve the receipt, scratch and successor. After the deadline use `force_exit` with the same proof, omit `pyth` and append the original age. The clock must be strictly past the 150-slot deadline. The snapshot and anchor must still be valid. This route does not recover private state openings.

Settlement refunds scratch and receipt automatically. `Spent` means both records exist and temporary accounts are gone. Check actual outputs to distinguish competing spends. For abandoned initialized pages the explicit abort plan refunds the uploader and includes the linked receipt when present. It cannot close an empty System-created allocation before its first proof write.

## Reactive jobs

`triggers::watch` reads a vault, Pyth and Clock in one snapshot. Only full PriceUpdateV2 reports from the configured receiver and feed qualify. Exponents −6 and −8 follow guest rounding. Age is inclusive through 30 seconds. `BlindQueue::tick` matches the public observation and retires conflicting spends after a successful callback. Return an error for unconfirmed submissions. Persist accepted relays separately and reload them after restart.

`Policy::evaluate` selects a Limit or OCO branch, schedules a DCA successor, or calculates marked equity using signed funding, rounded gross notional and the 500 bps maintenance rule. Heartbeats extend to slot + 60. Expiry starts strictly after maturity. Set the policy window to cover the intended expiry. Use a new job with the updated generation, remaining slices or lease after a successful transition. The prover still checks private amounts, beneficiary, slippage and openings.

For [attested jobs](../../docs/guide/TEE_ATTESTATION.md), create a `tee::Challenge`, send the nonce and load the operator’s response. Read the account with `tee::registered_node`, then call `RegisteredNode::verify_quote` with your independent image and TCB policy. A successful check yields a `VerifiedKeeper`. Use `seal_minismash` for a recipient-encrypted opening. Inside the enclave use `Runner::from_registered` and `Runner::with_minismash` to process it. Offline validation with alternate trust anchors cannot authorize delegation.

`Bundle::seal_registered` delivers a fresh random 32-byte secret with the 3,088-byte stealth ciphertext. Its local AES-256-GCM-SIV envelope uses a fresh 12-byte nonce and the binding as associated data. Plaintext is a little-endian u32 policy length, JSON policy and opaque job bytes. Keep execution and the `Runner::tick` callback inside the measured process. Only invoke the prover on a qualifying observation. Export only the resulting public relay. This wrapper is independent of the existing relay wire. Avoid logging secrets or accepting arbitrary host-supplied hypothetical prices. Timing can disclose eligibility.

## Private sync and HTTP

```sh
"$keeper" stealth-unseal view.key delivery.bin secret.bin diversifier.bin
"$keeper" build-epoch commitments.bin notes.epoch root.bin
./lean/.lake/build/bin/smashies-cli pir-sync 173 root.bin notes.epoch
"$keeper" tachyon-prove-gap spent.bin "$NF_HEX"
"$keeper" serve --bind 127.0.0.1:0 --epoch 7 root.bin notes.epoch --spent spent.bin --inbox ./inbox
```

Files are binary. Use exactly 256 concatenated 32-byte commitments and any number of concatenated 32-byte spent keys. Unsealing takes a 32-byte viewing key and writes a 32-byte secret and 16-byte diversifier to new files. Pin a trusted root independently before accepting records. Repeat `--epoch ID ROOT EPOCH` to load additional epochs. The listener prints its bound address and serves one bounded request per connection. Use local access or a trusted gateway with authentication, quotas, TLS and time limits.

| Request | Result |
|---|---|
| GET `/health` | JSON availability |
| GET `/epoch/7` | 401,408 bytes, 256 records of 1,568 bytes each |
| POST `/pir/epoch` | Seeded, cached hint for one page |
| POST `/pir/query` | 1,965-byte cached reply or 4,229-byte stateless note reply |
| POST `/pir-query` | Legacy full-polynomial response described below |
| GET `/tachyon-gap/<nf_hex>` | JSON root, depth, index, 33-byte little-endian lo and hi, bottom-up sibling hashes. HTTP 409 for a spent key. This direct lookup reveals the key. |
| POST `/relay` | Strict public relay JSON. HTTP 202 after idempotent local publication under its content digest. No signing or execution. |

For a live snapshot, use one or more of the following `serve` options. Supply base58 addresses, a trusted RPC URL, and binary records in ledger order. The keeper checks account ownership and finalized roots before listening. The wallet checks the account again through its own RPC.

```sh
"$keeper" serve --bind 127.0.0.1:8787 \
  --notes "$ID" "$FIRST" "$PROGRAM" "$VAULT" "$ACCOUNT" leaves.bin "$RPC" \
  --gaps "$WINDOW" "$SHARD" "$PROGRAM" "$VAULT" "$GAP_ACCOUNT" active-spends.bin "$RPC"
```

For notes, `FIRST` is a multiple of 256 and `leaves.bin` starts at leaf zero of the tree. The account is the vault or a sealed epoch. Include all leaves up to the intended root so every upper sibling can be built. For a large archive use `--page ID FIRST PROGRAM VAULT ACCOUNT RECORDS RPC` with 256 complete records in a 401,408-byte file. This checks all paths at their global indices without loading the full tree. For gaps, supply the active window's chronological nullifiers for a single shard, up to 255. Each pair of epoch and page or window and shard must be unique on this listener. Restart with a fresh snapshot when the root changes. The keeper does not continuously index chain events.

The [frame specification](../../docs/guide/MARKETS_AND_PRIVATE_SYNC.md#epochpir-and-local-verification) lists setup and online costs. Use `smashies-cli pir-reply records.epoch query.bin reply.bin` for a reference response to a cached query. With the debug keeper built, `node web/test/verify_pir.mjs --swift` exercises the Privacy tab and native transport using local Chromium, a real keeper, and simulated RPC accounts.

POST requests require Content-Length. The legacy PIR transport uses little-endian u64 epoch ID, one rotation byte, then setup polynomials a and b and the masked query. Each polynomial is 256 canonical little-endian u32 residues. Each of 1,568 responses has the full polynomial u = row × a and one u32 value = row · query − (row × b)[rotation] modulo P_LS. Use fresh client randomness and never reuse a rotation under the same setup. Keep the index, secret and mask client-side. Authenticate the recovered record with `verify_shard`. The direct epoch endpoint serves the identical packed bytes used by Lean and the browser.
