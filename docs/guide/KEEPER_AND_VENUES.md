# Keeper and venue manual

[Wallet](README.md) · [Wire](WIRE_SPEC.md) · [Audit](AUDIT_AND_PROOFS.md) · [Paper](../paper/smashies.tex)

**Use synthetic orders only.** The commands below exercise ZK-SPLIFF research files. Keep private openings and wallet secrets off public RPC and out of relay bundles. A locally verified proof still needs a matching live domain, anchor, generation and observation. The [proof ledger](AUDIT_AND_PROOFS.md) explains the outstanding soundness and privacy obligations.

## Local CLI rehearsal

From the repository root, use a fresh directory with restrictive permissions. The [CLI](../../lean/Smashies/Tools/Cli.lean) and [wire reference](WIRE_SPEC.md) are the authorities for file formats. This rehearsal needs no network, RPC or real tokens.

```sh
set -eu
umask 077
(cd lean && lake build smashies-cli)
cli=./lean/.lake/build/bin/smashies-cli
run=$(mktemp -d)
"$cli" --help
"$cli" emit-spliff-artifacts "$run"
shasum -a 256 "$run/spliff_vk.bin" "$run/kernel.smsh"
"$cli" fixture-spliff "$run/limit" limit
"$cli" verify-spliff "$run/limit/statement.bin" "$run/limit/proof.bin"
"$cli" prove-spliff "$run/limit/witness.bin" "$run/limit/statement.bin" "$run/fresh.bin"
"$cli" verify-spliff "$run/limit/statement.bin" "$run/fresh.bin"
"$cli" export-proof-relay "$run/limit/statement.bin" "$run/fresh.bin" "$run/fill.smashrelay"
"$cli" verify-proof-relay "$run/fill.smashrelay"
wc -c "$run/limit/statement.bin" "$run/fresh.bin"
```

Expect 288 statement bytes and 40,520 SPLF proof bytes. Fresh proving uses new randomness. Compare verification results across randomized proofs. The `limit` fixture uses public test keys and deterministic randomness. Never reuse them. Restrict access to `witness.bin` and any prover seeds. A deterministic test seed is never a production secret source. `verify-spliff` takes the statement first, while `prove-spliff` takes the witness first.

### Rehearse delegation

The following example creates an independent synthetic Limit policy and an eligible snapshot. Use the same shell, `cli` and `run` as above. Here `1000000` and `3000000` mean 1.00 and 3.00 in price units. The quantity uses raw mint units. This delegation exercise has its own policy and opening, separate from the public proof fixture.

```sh
"$cli" keygen "$run/order.key"
python3 - "$run" <<'PY'
import json, pathlib, sys
root = pathlib.Path(sys.argv[1])
policy = dict(kind=0, lower=1000000, upper=3000000,
              altLower=0, altUpper=0, maxConfBps=100, slipBps=50,
              locked=1000000, minOut=1990000, expiry=900000000,
              slice=0, interval=0, inbox="22"*32,
              allow="ff"*32, alternative="00"*32)
(root / "spec.json").write_text(json.dumps(policy))
PY
"$cli" commit-order "$run/order.key" "$run/spec.json" "$run/private.json"
"$cli" export-minismash "$run/order.key" "$run/private.json" "$run/watch.minismash"
python3 - "$run" <<'PY'
import json, pathlib, sys
root = pathlib.Path(sys.argv[1])
bundle = json.loads((root / "watch.minismash").read_text())
obs = dict(priceE6=2000000, confE6=100, slot=400000000,
           publishTime=1800000000, unixTimestamp=1800000001,
           earliestSlot=0, remainingLocked=1000000, swapIn=1000000,
           swapOut=2000000, inbox=bundle["policy"]["inbox"],
           policyCommit=bundle["policyCommit"], spent=False)
(root / "snapshot.json").write_text(json.dumps(obs))
PY
"$cli" keeper-check "$run/watch.minismash" "$run/snapshot.json"
```

Expect `eligible branch=0 index=193 remaining=0 next_slot=0`. The CLI tries `Terms.eligible` in branch order 0, 1, 128 using the A-to-B formula. The snapshot is caller-supplied. A positive result describes that snapshot only. Use an independently authenticated chain observation for the settlement checks. Retain the order key and private file locally.

### What can be sent

| File | Receiver | Contents and limits |
|---|---|---|
| `.smashrelay` | Proof relayer | JSON with exactly `version` (1), `statement` (576 hex characters) and `proof` (65,856 hex characters). No witness, seed, opening or policy table field. Supply account routing separately. |
| Local CLI `.minismash` | Local rehearsal | Plaintext policy, salt, opening and commitment. Keep this file private. The [encrypted delegation file](TEE_ATTESTATION.md) wraps the same JSON for one verified keeper. |
| `witness.bin` | Local prover only | Input notes, owner secrets, paths, output notes, policy, private amounts, context and the old reserve pair for fills. Never upload as a proof. |
| `kernel.smsh`, `spliff_vk.bin` | Anyone checking or preparing parameter pages | Deterministic public artifacts. Check [byte counts and digests](WIRE_SPEC.md#key-and-cone-artifacts). |

The CLI derives `opening = H(0x31 ‖ walletKey ‖ salt ‖ H(Terms.encode))` from 32-byte key and salt values. `export-minismash` checks this derivation. The CLI relay decoder requires lowercase hexadecimal and rejects unexpected JSON fields.

A recipient of a relay can read action, branch, asset, anchor, commitments, nullifiers, market observation and any public flow. Absence of a witness field is a serialization fact. The [simulator](AUDIT_AND_PROOFS.md#imported-results) concerns a specified distribution and public view. A short file alone supplies no privacy guarantee.

## Evaluate an order

Use raw mint units and integer arithmetic throughout. The [witness predicate](../../lean/Smashies/Spliff/SpliffWitness.lean) separates `Terms.valid`, `Terms.permits`, `Terms.eligible` and the action-specific `Witness.predicate`. A keeper checking only the trigger cannot infer that the actual output or escrow is valid.

1. Validate the order ID, vault, live status, policy digest, escrow and generation. Check the payer and program identity independently. For a live order the domain includes order ID, escrow, generation and last slot. A cross also binds the common lot. Reject any disagreement.
2. Read Clock and a verified update for the configured feed. Apply the [Pyth normalization](WIRE_SPEC.md#pyth-and-clock). Require a positive price `p`, confidence `c`, age at most 30 seconds, and `earliest ≤ slot ≤ expiry`. Price and confidence must match the live observation. Allow at most 20 slots from the statement slot through settlement. A stale upload needs a new proof.
3. Check the inclusive 64-bit `lo_e6` and `hi_e6` values (`lower` and `upper` in the policy) or the alternate band. Require `10000c ≤ p × maxConfBps`. The regime must also be enabled. The row cycles every 16 buckets of 9,000 slots. A bucket is measured in slots, with no fixed wall time.

   ```text
   timeBucket = floor(slot / 9000) mod 16
   volBucket  = min(15, ceil(10000 × c / p))
   index      = 16 × timeBucket + volBucket
   enabled    = (table[index >> 3] >> (index & 7)) & 1
   ```

   At slot 18,000, price 100,000,000 and confidence 35,000, the row is 2, column 4 and index 36. Read bit 4 of byte 4. Saturation at 15 never replaces the separate confidence bound.
4. Verify the locked quantity, output asset, fixed `inbox` beneficiary, `received ≥ minOut` and slippage. For an A sale require `sold × p × (10000 − slipBps) ≤ received × 1000000 × 10000`. For a B sale use `sold × 1000000 × (10000 − slipBps) ≤ received × p × 10000`. Both rates are bounded by 10,000 basis points. Use wide intermediates.
5. **Limit** uses the primary table and band. **OCO** selects branch 0 or 1 and shares one live generation, so the sibling cannot also fill. **DCA** uses a positive interval and a strict positive divisor of the locked quantity as its slice. On the forward path, branch 128 indicates a partial fill and a successor escrow, branch 0 the final slice. Check `generation × slice + remaining = locked` and a representable next slot. At generation zero the last slot is zero. Subsequently require `earliest ≥ lastSlot + interval`. The reverse-asset witness branch requires a full spend. Do not assume symmetric support for partial DCA.
6. Verify both input openings, membership, output commitments, private conservation and the intended action before proving. A dummy note must have zero value. The maker must retain the new opening to continue a DCA sequence. A cancellation consumes the current generation and competes with a fill. Recheck the latest state after a failed or uncertain submission.

### Refund-locked cancellation

For a live delegated refund, pin the authority and both refund commitments when creating the order. Supply the current proof and the capability to opcode 28. The guest also checks the order ID and generation. Each partial fill changes the remaining escrow, so check that the pinned outputs still match before relying on a delegated cancellation.

Keep the spend secret separate from a delegated cancellation capability. In [CancelAndUnwind](../../lean/Smashies/Protocol/CancelAndUnwind.lean), define `h(x,y) = SHA256(0x32 ‖ x ‖ y)` with `TAG_CANCEL_PK = 0x32`. Derive the capability as `h(cancelSecret, terms.inbox)`. Bind it to the order with `h(capability, orderId)` and hash that result with the escrow randomness under the same tag. Retain the binding across partial fills.

**[Mechanized]** `delegated_cancel_fixes_refund_to_maker_inbox` requires `checkDelegatedCancel`. The first output refunds 100% of the remaining escrow in the original asset to `terms.inbox`. The second has zero value. `delegated_cancel_and_fill_mutually_exclusive_on_order_status` excludes competing successful status updates on the same generation. Check the refund binding separately from basic action-6 conservation. Do not hand over a general spending key to emulate the capability.

For an A-side DCA that fills to completion, [ChainedProtocolLife](../../lean/Smashies/System/ChainedProtocolLife.lean) `chained_dca_history_exact_slices` gives the count `locked / slice`, total sold equal to the lock and aggregate payment at least `count × minOut`. It assumes checked creation, a valid chain and no collision among the named preimages.

## From a file to settlement

The uploader derives the program addresses and supplies rent. Prepare sealed key and cone pages once for the selected deployment. Check their hashes against the compiled references. Create a 42,664-byte program-owned scratch account (about 0.2978 SOL refundable at the model rate) with a fresh signer. Send eleven consecutive proof writes and seal. The scratch key signs creation and the first write. Begin `VerifyStage1` with the statement. Check the receipt after each continuation. The kernel takes eight calls of 4,096 rows each. Custom matchers take 32 calls of 1,024 rows each. At status 1, send four `VerifyStage2` calls and check that the completed row count advances through 1, 3, 5 and 7. Status 2 is the guest’s research receipt state. The single-payer Limit plan uses 27 signed v1 transactions after shared setup, 48,495 bytes in total. Its largest packet occupies 4,023 of 4,096 bytes.

Use [the account lists and packet sizes](WIRE_SPEC.md#instructions) to build the corresponding settlement instruction. The browser’s unsigned templates reserve signature space. Sign only after independently checking the program, payer, PDAs, accounts, recent blockhash and full payload. Reconcile the transaction result, nullifier records or shard roots, leaf count, output commitments and any reserve changes. Close abandoned scratch using the uploader, including the linked receipt when required. Earlier successful page transactions remain committed if a later call fails.

### Choose the nullifier accounts

Read the vault selector at 386. For 0, derive the usual permanent spent PDAs. For 1, use [sharded settlement](WIRE_SPEC.md#sharded-nullifier-settlement). Initialize missing prefixes with opcode 31. Each 120-byte `SPLFTCH1` covers one first byte of a nullifier. Funding is per shard. A subsequent burn locks 0.0000 SOL of new permanent rent.

1. Replay the ordered burns and rollovers for each prefix, then check both roots with [`Shard::verify`](../../crates/smashies-keeper/src/settlement.rs). For every input in receipt order, use `Shard::propose` to prepare the active and union openings. Use the proposed successor for a second burn in the same shard.
2. Use `settlement::wrap` to put opcode 35 around the complete inner instruction. Check signed size including all paths. A repeated prefix uses the first writable shard and leaves a distinct placeholder. After confirmation compare the shard and market successors with the proposal. On a stale path, refresh the shard before retrying.
3. Roll a window with opcode 32. It advances the counter and restores the padded active sentinel. Every burn already split the union root. Keep the historical tree available to supply future paths. [EpochPIR](MARKETS_AND_PRIVATE_SYNC.md#binary-frames) retrieves active gap digests only.

### Ordinary settlement routes

**Funded pool fills.** Opcode 11 for action 5 uses the vault’s registered `ShieldedAmmPool`. Include its writable account after Pyth and append the 32-byte successor commitment after opcode 11. Check the order ID, escrow, generation, previous slot, pool key and both state commitments against the [execution domain](WIRE_SPEC.md#settlement-payloads-and-account-order). Public input and output amounts stay zero. A changed pool state invalidates this route. Fetch a new opening and rebuild the proof instead of patching its payload.

For example, selling 10 A into (100 A, 220 B) permits at most 20 B from the pool. At that output the successor is (110 A, 200 B). A smaller positive output can also satisfy the pool inequality, subject to the maker’s limits. The private witness supplies both previous balances after its 176-byte context. Keep these openings off the relay. The CLI eligibility check alone has no authenticated reserve input. **[Mechanized]** `Spliff.fill_debit` and `PlsUnitsAndDerived.zero_rug_order_fill_guarantees` assume a checked pool-fill witness. They link the pool debit, order cap, slippage, minimum output and inbox. Treat the public path as research settlement.

**Sponsor a withdrawal.** Use the [nine-byte form of opcode 9](WIRE_SPEC.md#sponsored-withdrawal). Negotiate the fee in raw units of the chosen mint. Verify both token accounts and the payer’s control of the fee account. Bind the fee and addresses before proving. Compare the debit to the gross amount and both credits to the quote. Quote the bank for `SpliffPages.scratchLen` (42,664 bytes). A zero-SOL recipient still needs a ready token account.

For a priced spend, check the slot again before settlement. Clock must fall within the inclusive interval from the statement slot to 20 slots later. A controlled test clock cannot establish that live upload and verification will finish within this window.

## Dark midpoint crossing

`CrossMiniPair` uses two independently qualified receipts at a single Pyth price. Both contexts include the same nonzero confidential lot commitment `C_lot`. Each side binds its own order ID, escrow, generation and last slot. The [guest](../../lean/Smashies/Guest/Mini.lean) receives the digest as 32 instruction bytes, checks opposite assets, order state and the common observation, then consumes both legs atomically. The execution uses distinct uploaders, two receipts, two scratch accounts and four nullifier slots. With shards supply four pairs of openings.

With equal mint decimals and price `p` in B per A millionths, a lot of `a` A for `b` B satisfies `a × p = b × 1000000`. At `p = 2500000`, four A units exchange for ten B units. The B seller uses the reverse orientation. Each side must pass its independent output floor. The two makers must privately agree on the [lot opening](WIRE_SPEC.md#private-witness-file) including a common secret 32-byte salt from each right dummy note. Hashing identical lots with independent random salts gives unrelated digests. A shared digest alone cannot establish complementary private quantities. Check opposite sides, complementary flows and both beneficiaries. `ProgramProofs.cow_cross_zero_rug_conservation` assumes the two-leg `Cross` relation.

| Mode | Matching algorithm | Disclosure and cost |
|---|---|---|
| A, delegated | Evaluate each of M private policies once per tick. Bucket candidates by venue, observation and compatible lot with a queue per direction. | Expected `O(M)` with bounded evaluation and hash grouping. The delegate can see the terms. Proving, page writes and posting have separate costs. |
| B, self-proved | Makers submit receipt references after local qualification. Pair two opposite ready queue heads for the same observation and lot. | Target `O(1)` selection per ready pair after indexing. The ticket omits the policy opening. Equality, eligibility, side and timing still leak. |

**Mode B discovery.** Share the canonical lot and its secret privately. Build the [113-byte ticket](WIRE_SPEC.md#additional-model-encodings) only after qualification. Tag `0x3D` covers vault, price, slot, ordered quantities and secret. Tag `0x34` in the settlement lot has a different preimage. Reject repeated submissions under the registry’s admission checks, prune expired heads and take the oldest remaining ticket per side.

**[Mechanized]** In [CrossVenueAndDiscovery](../../lean/Smashies/Protocol/CrossVenueAndDiscovery.lean), `modeB_matcher_zero_policy_leakage_bijection` proves equal ticket bytes for two qualifying policies given identical public ticket inputs and lot. `rendezvous_tag_binds_canonical_lot_or_located_collision` covers tag binding. `rendezvous_fifo_fair_and_no_stale_match` assumes an ordered registry. These are matcher properties. The supplied-pair handler provides no queue service.

## Netting and external settlement

The [external fill](WIRE_SPEC.md#optional-order-and-exit-instructions) uses opcode 27, a distinct 184-byte order context and public raw amounts. The guest transfers the exact sale, invokes the selected router without forwarding the vault authority, then checks the exact sale debit and purchase credit. A reserve mismatch aborts settlement. The separate pool path uses opcode 11.

For eligible common midpoint lots with demand `B` and supply `S` in A atoms, match `min(B,S)` internally. This saves `2 × min(B,S)` of two-sided volume. Route only the residual `|B − S|`. For demand 90 and supply 55 the residual is 35. This minimizes external volume for those eligible lots, independent of fees or route quality.

**[Mechanized]** [ExternalDexAndDecimals](../../lean/Smashies/Protocol/ExternalDexAndDecimals.lean) proves `batch_net_residual_crossing_minimizes_external_dex_volume`. Its router model permits an untrusted CPI with protected-account restrictions. Snapshot both mint reserves, release at most the sale, check balances on return, then account for any refund and solver payment. Require the exact sold debit and promised bought credit. Only bought surplus can fund the solver. `external_dex_cpi_preserves_posting_both_mints` and `external_dex_cpi_zero_rug_and_book_backed` use these settlement premises.

| Check | Registered pool | `IX_FILL_EXTERNAL_DEX` |
|---|---|---|
| Decimal scale | Read `decA, decB` from the vault | Cancel the common decimal power with a gap of at most 12 |
| Clock | Observation slot through slot + 20 | `s ≤ clock ≤ s + 20` and publication age in `[0,30]` seconds |
| State change | Registered pool commitment | Measured reserve deltas and order update at actual settlement slot |

For wSOL(9) and USDC(6), the normalized equality is `a × priceE6 = b × 10⁹`. At 165,000,000 one billion wSOL atoms exchange for 165 million USDC atoms. `decimal_scale_coprime_and_exact_ratio` and `wsol_usdc_9_6_canonical_lots_and_slippage_no_overflow` justify the normalization and bounded products. `staging_window_blocks_stale_replay_and_preserves_dca_cadence` uses the actual clock as the previous execution time. A model admitting the whole 27-transaction sequence within both clocks does not guarantee inclusion.

### Fill directly against a PropVault

For equal-decimal assets use [`IX_CROSS_MINI_PROP = 33`](WIRE_SPEC.md#minismashie-to-propvault) with one `ACT_CROSS_MINI_PROP = 16` receipt and the 32-byte successor. Read the live order at account 7, Pyth at 8 and the registered PropVault at 9. Bind the maker policy in the 112-byte order prefix of the context and the venue matcher in `policyCommit`. Join that prefix to the 160-byte PropVault context. Pass the corresponding 256-byte venue tail only to the prover.

Check maker eligibility, minimum output and inbox against the same trade as the quote, staleness, fairness and drawdown tests. A stale generation, changed commitment or mismatched oracle age requires a fresh snapshot. [The guest](../../lean/Smashies/Guest/Venues.lean) commits the new venue state and advances the order atomically. Branch 0 finishes it, while 128 keeps `cm1` as DCA escrow. The public receipt alone cannot establish the private arithmetic.

**[Tested]** [`cross_mini_prop_limit_and_dca`](../../crates/smashies-tests/src/prop.rs) exercises a Limit and two DCA slices. The producer refuses a toxic quote. The guest refuses a wrong successor and late settlement. **[Mechanized]** `CrossVenue.fill_eight_asset_conservation` and `partial_fill_preserves_escrow_owner_and_capability` cover the accepted model transition.

## Pools and binary outcomes

**AMM.** For input reserve `x`, output reserve `y` and input `d > 0`, a fee-free constant-product quote is `floor(y × d / (x+d))`. First fund both reserves using action 8 with two genuine notes and an all-zero prior digest. For `x = 100, y = 220, d = 10` the next sale pays 20 and leaves `110 × 200 = 22000`. Check both the user floor and the old and new commitments. [Venues](../../lean/Smashies/Guest/Venues.lean) registers one pool key and advances its digest. The producer checks the old and new openings, the quotient and the product inequality. The guest sees digests. The state hash contains the public vault and two quantities without a secret salt, so it gives no general hiding guarantee for small amounts. Asset 4 identifies AMM-LP. The original constant-product pool has no independent share issue or exit opcode. Perp and PropVault shares have distinct codes and settlement paths.

**Partition.** The first mint registers the market key, strike and maturity. The guest fixes collateral to A for all issues and redemptions. Mint before maturity locks collateral and issues matching YES and NO. At or after maturity, redemption checks the live observation. Resolve YES when the entire confidence interval is at or above strike, NO when it is strictly below. Defer when the interval straddles the strike. The winner persists. Only the winning asset is burned for equal collateral in the redemption witness. Two contingent units issued against one collateral unit never imply two guaranteed redemptions.

## Compile a venue guard

Build [smashc](../../lean/Smashies/Tools/Smashc.lean) from the repository root. Use the separately reviewed SHA-256 of the exact bytes you intend to install as the pin. Without a pin, `verify` validates the structure and prints the digest.

```sh
(cd lean && lake build smashc)
compiler=./lean/.lake/build/bin/smashc
"$compiler" list
"$compiler" compile prop-curve -o target/quote.smsh
"$compiler" verify target/quote.smsh --sha256 b49024d7a4ab32bb93587bbcc1e25c2b7d7355ee3f599c7f8dfe818bd1edfe9b
```

The [source](../../lean/Smashies/Lang/SmashLang.lean) gives the exact inputs and assertions. For the three guards, supply these unsigned 64-bit words in order, least significant bit first. Arithmetic additions in financial comparisons reject overflow.

| Target | Inputs and condition |
|---|---|
| `kernel` | Full settlement template with the [kernel input schedule](WIRE_SPEC.md#key-and-cone-artifacts). |
| `prop-curve` | Quantity, knot, quote, floor, ceiling, peak NAV, current NAV, allowed drop, x, y, four table words. Bit x + 16y of the private table selects a bonus of min(quantity, knot). Quote must equal quantity plus bonus, lie in the inclusive band and respect the NAV floor. Both coordinates must be below 16. |
| `dark-batch-auction` | Price, mark, radius, two ask (limit, quantity) pairs and two bid pairs. At a positive price within mark ± radius, the total qualifying supply must cover positive qualifying demand. |
| `risk-cone-margin` | Equity, maintenance, long and short stress amounts for X, then long and short for Y. For each of four joint directions, equity plus gains must cover maintenance plus losses. |

The file is public. The publisher must bind each input to the intended market state and arrange witness generation. The stock settlement prover uses the kernel schedule. The three example guards are standalone relations. A successful seal or a Stage 1 diagnostic alone cannot establish the truth of a private quote.

## Operating a leased or programmable venue

Follow the [market examples](MARKETS_AND_PRIVATE_SYNC.md) and [settlement layouts](WIRE_SPEC.md#settlement-payloads-and-account-order). Pin the registered market key and predecessor digest before proving. Read a fresh Pyth observation, check its age and confirm that the lease or flow window still matches before submission. The public observation must accompany priced covenant spends even on otherwise unpriced routes.

- To use public aggregates, call [`IX_INIT_SERVERLESS_PERP = 34`](WIRE_SPEC.md#public-perpetual-markets) with a fresh 128-byte `SPLFPRP1` signer before the first deposit. Read mode 1 at offset 72. Use [`Aggregates::decode`](../../crates/smashies-keeper/src/settlement.rs) to check the market commitment against the six words at 80 and a zero salt. Append the 48 successor bytes to each ordinary 17–20 payload. Confirm both cash bounds and the new slot. A 72-byte salted market needs a private opening and takes no suffix.
- For a live perp close or heartbeat, obtain beneficiary authorization on the zero-valued input. For expiry require slot strictly greater than maturity. Recheck the committed position and pay the bound beneficiary. Opening availability is essential even after expiry.
- On a PropVault fill, advance only the relevant directional accumulator and keep the peak for the full share epoch. Rebase that peak on supply changes. If another fill wins the same state, fetch the new opening and recompute the quote.
- For a custom matcher, compare `smashc verify matcher.smsh --sha256 HEX` with the registered digest and the sealed page before starting Stage 1. A structural check leaves the economics and completeness of the custom relation to review. Do not disclose a curve, covenant, position or reserve opening in relay files.

## Blind keepers

### What a reusable trigger reveals

Suppose a delegated program can evaluate the predicate for arbitrary hypothetical prices at a fixed confidence and slot. A half-open $200 band at one-cent spacing has `200 / 0.01 = 20000` ticks. One evaluation per tick reveals the eligibility set on that grid. Including both endpoints adds one test. This is an interface-disclosure bound. It does not recover all hidden fields or apply to a relay restricted to one fixed proof. Live Pyth checks for settlement do not erase the delegate’s offline observations.

**Price-tick IBE.** A master secret `msk` permits deriving the key for a tick before the price occurs. A single issuer can peek. Splitting issuance among `(t, N)` holders introduces the rejected threshold committee. A standard public price update is data for a verifier. Asking independent Pyth publishers to operate a custom key-release service would add new software, key management, availability and trust obligations outside the price feed. This design does not depend on their participation.

**Sequential hash time-locks.** A fixed number of rounds finishes at different times on heterogeneous hardware. Queueing and connectivity also vary. Even a calibrated elapsed delay is unrelated to when a price condition becomes true.

### Two committee-free paths

1. **Local proving.** Follow the same uniform public Pyth stream regardless of private policy, evaluate privately and send a witness-free `.smashrelay` only on a qualifying observation. Keep the maker online. A relayer can observe timing, delay or withhold the transaction. Selective RPC polling may itself disclose the policy.
2. **Maker-controlled remote proving.** Authenticate the maker’s own remote box or verify the identity, measurement, freshness and key binding of an attested SEV-SNP, Nitro or TDX keeper. The registered job path uses DiversifiedStealth delivery and authenticated encryption for one job. Withhold general spending, reserve and cancellation secrets. **[Assumed]** The host must protect the delegated material, erase it as intended and remain available. The current full witness format contains input secrets. Keep that file local until a restricted delegation design is established.

**Custody boundary.** **[Mechanized]** `Coalgebra.compromised_tee_cannot_break_covenant_or_zero_rug` applies to proposals passing `delegatedAccept`. It requires the action bit and checks the cap on the whole input or, with bit 30, on the outflow after same-owner, same-asset change. Bit 31 forbids public payout. Clear bit 3 to prohibit withdrawal. Keep unrestricted keys off the remote system. This model relies on authentic inputs and enforcement of the predicate. A keeper can still learn private data or fail to execute.

## Base assets and fees

Base cash, venues and local proving require zero `$DREGG`. No governance token or keeper bond is required for those paths. A and B are supported user mints. YES and NO represent mutually exclusive claims. LP represents a specific pool interest. SOL still funds fees and rent. A new compulsory token would add acquisition, pricing and inventory costs without authenticating Pyth, fixing a beneficiary or proving an escrow bound. Budget for submission, retries and monitoring separately. The SPLF action list defines no automatic keeper reward.

## Park-to-rent keeper leases

The optional [registry and lease handlers](../../lean/Smashies/Guest/DreggLease.lean) use only classic SPL `$DREGG` at `XkeTXo1125vz5H9svJpGiw4JvLbN8VmMu9cmMvspump`. One token equals 1,000,000 base units. These public instructions sit outside the 16 private actions. Wallet addresses, the target, amounts, digests and claim timing are public.

### Register and verify an enclave

1. Allocate a fresh, program-owned 224-byte node and an empty token account controlled by the PDA derived from `["smash-dr", nodeKey]`. The token account must have no delegate or close authority. Use `KeeperNode::register` with both the operator and node signatures. Opcode 22 mode 0 locks at least 1,000 tokens and writes `SPLFKPR1`. Mode 1 returns the recorded bond to the operator and permanently retires that node.
2. Pick the program, account, image measurement and minimum TCB independently. Request a fresh quote and verify the account through a trusted RPC. The [client procedure](TEE_ATTESTATION.md) covers SEV-SNP, Nitro and TDX, their pinned certificate paths and the address binding. The guest checks the platform range and nonzero fields. The client checks the hardware evidence before encrypting the opening.
3. Use `Bundle::seal_registered` with fresh random delivery material. Hash exactly the 3,088-byte DiversifiedStealth delivery ciphertext with `sealed_job_digest`. Keep the encrypted policy and job off chain. The digest covers the delivery ciphertext only. The registered runner checks that its address matches the verified binding.

The [Rust keeper](../../crates/smashies-keeper/src/tee.rs), [WebCrypto client](../../web/src/tee-verify.js) and [CryptoKit client](../../ios/Sources/SmashiesCore/TeeQuoteVerifier.swift) check pinned X.509 paths and ECDSA signatures. SEV-SNP reports and Nitro `COSE_Sign1` use P-384, TDX v4 quotes use P-256. Recompute `K_BINDING = SHA256(0x3c ‖ LE8(p) ‖ measurement48 ‖ stealthAddr2096)` and require the signed 64-byte field to be this digest followed by the fresh 32-byte challenge. Review [component policy and revocation limits](TEE_ATTESTATION.md#release-and-evidence) separately. A bond or a registry entry alone cannot authenticate a keeper.

### Fund, claim and exit

The [Rust builders](../../crates/smashies-keeper/src/dregg.rs) return steps for the v1 transaction transport. Allocate a fresh 208-byte program account and a separate empty token account owned by the PDA for `["smash-dr", leaseKey]`. This authority is independent of the vault and bond. Each transfer checks the mint, token account authorities and both balance deltas around SPL `TransferChecked`.

| Instruction | Effect |
|---|---|
| 23 · Open | Owner and new lease sign. Bind `SPLFDRG1` to one active node and one active order or perpetual lease. Deposit principal plus bounty pool. The slot count is `floor(principal / minPark)`. A zero pool supports pure parking. The rate must meet the node minimum. |
| 24 · Claim | The bound operator signs. Pay the lesser of the remaining pool and the checked step count times the rate. Require positive payment and a strictly newer watermark. Principal stays parked. |
| 25 · Close | The owner signs and receives all principal and unspent bounty in an owner-controlled token account. The node and target are absent from the transaction. Neither retirement nor loss of the keeper endpoint blocks exit. |

An order pays for the increase in generation while active or filled. A cancelled order pays nothing even if cancellation advanced the generation. Claim before cancellation to collect an earlier fill. A perpetual lease starts at maturity. An increased maturity earns one step regardless of the slot difference. Settlement uses maturity plus one. Overflow rejects the claim. Progress proves a target state change. It does not identify who caused it. Retirement prevents new leases. Existing leases retain the bound operator for claims until owner close.

**[Mechanized]** `DreggLease.history_balance` and `owner_close_recovers_full_principal_and_unspent_bounty` cover successful transfers from an initially empty escrow with no outside deposits. Token units are conserved. Market value, execution and transaction inclusion are outside that guarantee. The guest tolerates a surplus and refunds only recorded balances. Run `cargo test --locked --release -p smashies-tests dregg_keeper_lease -- --nocapture` for a two-slice DCA order and a funded perp heartbeat and settlement. Separate synthetic inputs exercise arithmetic and token-account refusal cases. The `GuestRefinement` declarations `dregg_claim_stm_refines_book_step` and `dregg_close_stm_refines_ownerClose` require the corresponding host consistency predicates.
