# Wallet guide · Shielded notes and private orders

[Home](../../README.md) · [Wire reference](WIRE_SPEC.md) · [Keepers and venues](KEEPER_AND_VENUES.md) · [Audit and proofs](AUDIT_AND_PROOFS.md) · [Paper](../paper/smashies.tex)

Use synthetic notes for the [local rehearsal](KEEPER_AND_VENUES.md#local-cli-rehearsal). A verified file is one step toward settlement. Check the finalized vault, recipient credits and nullifier state before updating a balance.

| Wallet question | What to check |
|---|---|
| Can the keeper redirect my payment? | Check the inbox, input cap, output floor and generation in the [order terms](#set-an-order). Keep the unrestricted key local. |
| Can I leave without SOL or a keeper? | A sponsor can front SOL for a [withdrawal](#withdraw-without-sol). Keep the openings and [epoch path](#refresh-a-path-or-roll-over) needed to prove it. |
| What will the matcher learn? | The [Mode B ticket](KEEPER_AND_VENUES.md#dark-midpoint-crossing) omits the policy. It still shows eligibility, side and timing. |

The [paper](../paper/smashies.tex) begins with safety, progress and privacy. The [proof guide](AUDIT_AND_PROOFS.md#three-master-system-theorems) identifies the premises of each result. The [wire parameters](WIRE_SPEC.md#choose-the-matching-parameters) give a depth-16 tree with 4,294,967,296 leaves per epoch. Save the 48 sibling digests in leaf-to-root order. The 128-column proof still fits eleven upload packets.

## What to back up

A wallet computes its balance by summing its unspent notes for each asset. Keep the vault, epoch and tree identity, asset, raw quantity, owner secret, salt, leaf index, path and transaction reference together. Back up the delivery key separately. For a live order also retain the policy opening, cancellation material, beneficiary, escrow and current generation. Never give a relay these backups.

| Object | Wallet use | Public consequence |
|---|---|---|
| Note commitment `cm` | Recompute from an opening before counting it | A 32-byte leaf enters a tree of up to 4,294,967,296 notes |
| Anchor | Prove membership against an accepted root | Use one of the last 64 active roots or a sealed earlier epoch root |
| Nullifier `nf` | Identify the single consumption of a real input | Check the permanent spent PDA or the shard selected by `nf[0]`, according to vault byte 386 |
| Terms commitment | Check the maker’s exact execution policy | A digest identifies the policy across its uses |
| Proof relay | Transport a statement and candidate proof | Timing, action, branch, public fields, account access and fees remain observable |

Asset numbers are local to a vault. `0` and `1` identify SPL mints A and B. `2` and `3` identify YES and NO outcome units. `4` identifies AMM-LP, `5` PERP-POS, `6` PERP-LP and `7` PROP-LP. Keep the lease ID, beneficiary, position opening and any private market opening with a position. A PERP-POS must roll over or settle through the market. Keep raw units as integers. Changing the displayed decimals must never change the opening.

## Follow a payment

The following trace uses one vault and raw units of A. Ignore network fees, which are paid separately in SOL.

1. **Shield 90.** Check the program, mint, vault and reserve account. Generate fresh note randomness. A deposit exposes 90 as `amountIn`. Require a matching SPL debit and reserve increase before crediting the new opening. Reconcile the committed output against the finalized leaf.
2. **Pay 35 privately.** Recover the 90-unit note, authenticate its current path and derive its nullifier. Create a 35-unit recipient note and 55-unit change. Both external amounts are zero. Check `90 = 35 + 55` in A and zero net flow in every other asset. Deliver the opening securely. Keep the prior note pending until the spend finalizes.
3. **Carve 20.** Lock 20 of the 55 in a MiniSmashie and keep 35 as change. Record the order ID, generation and escrow digest. Do not count locked value as spendable cash.
4. **Cancel before a fill.** Spend the current escrow and check that the unfilled 20 returns to the intended wallet. The [delegated cancellation path](KEEPER_AND_VENUES.md#refund-locked-cancellation) fixes the entire refund to `terms.inbox`. The basic action-6 check alone gives no such destination guarantee. A competing fill can consume that generation first. Refresh state before retrying.
5. **Withdraw 12.** Consume the recovered 20 and keep 8 in a fresh note. The statement exposes 12 as `amountOut`. Check the destination mint, recipient credit and reserve debit. The two wallets now hold `35 + 35 + 8 = 78` internally and the vault has `90 − 12 = 78` in backing.

A receipt, uploaded page or locally accepted file is never a payment confirmation. Recheck the account state after finality. If a root falls outside the window, update the path and rebuild the proof. A lagging wallet needs authenticated leaf history to do this. A spent nullifier remains spent when its original root expires. A full tree needs rollover even for a withdrawal, since every exit still appends two leaves.

## Check the vault before spending

Read [byte 386](WIRE_SPEC.md#sharded-nullifier-settlement) before choosing a settlement route. A zero means the payer funds a permanent `SPLFSPNT` account for each nullifier. A one requires opcode 35 with current active and union paths for both inputs. Once its 120-byte shard is funded, each burn adds zero permanent rent. If another transaction changes the same shard, refresh the paths. Rolling a shard over clears only its active window. A note-tree rollover is a separate operation.

## Refresh a path or roll over

1. Read the current epoch, count and root for your vault. If the note is in the active epoch and its root was evicted, rebuild the path against the latest authenticated leaves. Verify the resulting root locally. Keep the original note index.
2. When the active tree fills, any payer can use [opcode 26](WIRE_SPEC.md#epoch-rollover-and-lookup) to seal the final root into an 80-byte `SPLFEPC1` PDA. Verify the previous epoch, vault, final root and new empty root before continuing.
3. For an archived note, rebuild against the sealed root and include the matching read-only record last at settlement. A path saved before the final append may need refreshing. Neither a new path nor rollover resets the spent set.

**[Mechanized]** [ProtocolProgress](../../lean/Smashies/System/ProtocolProgress.lean) gives `latest_root_path_always_exists` with the leaf array. `historical_note_two_step_withdraw_progress` permits direct withdrawal or rollover followed by withdrawal. `drain_trace` needs at most two abstract steps per live note. Each proof and settlement can cost many transactions. Preserve an authenticated history source and allow for a final representable epoch.

## Withdraw without SOL

A recipient with zero lamports can receive tokens without signing. Arrange for an initialized classic SPL token account first. Check its mint, address and owner yourself. The sponsor signs, fronts fees and rent, and receives the agreed fee in the withdrawal mint.

For example, withdraw 1,000 units for a fee of 15. The reserve and liability each fall by 1,000. Confirm a credit of 985 at the recipient and 15 at the sponsor. Require a positive net payout. Refuse a quote with the wrong address or a fee at least as large as the withdrawal.

Use the [sponsored payload](WIRE_SPEC.md#sponsored-withdrawal) with a 72-byte context and a nine-byte instruction. Changing either token account or the fee changes the domain preimage. Build a fresh proof for a new quote. The [Paymaster](../../lean/Smashies/Protocol/Paymaster.lean) result `virgin_wallet_zero_sol_unboarding_sound` assumes the measured split, coverage, sponsor funding, ownership and signer conditions. It supplies no sponsor or price guarantee.

## Deliver while the recipient is offline

Exchange an authenticated delivery key independently of the spending key. The client [Inbox](../../lean/Smashies/Protocol/Inbox.lean) helper accepts a 32-byte key, a fresh 12-byte nonce, a 128-byte context and exactly 20 bytes of memo. Its 48-byte ChaCha20-Poly1305 envelope can carry a reference to a longer encrypted opening. The context includes the program, vault, recipient hash and origin. Never reuse a nonce under one key.

Send the complete opening over an authenticated confidential channel. On reconnection the recipient authenticates the memo, retrieves the opening, checks the asset, amount, owner and salt against `cm`, then confirms its leaf and path. The memo alone lacks the space and data to recover a note. Arrange publication, indexing, key exchange and durable delivery separately. Preserve an independent recovery copy.

Rehearse authenticated delivery offline from the repository root after building the CLI. The four repeated-byte context fields below are public test values.

```sh
set -eu
umask 077
cli=./lean/.lake/build/bin/smashies-cli
box=$(mktemp -d)
"$cli" keygen "$box/delivery.key"
python3 -c 'import sys; sys.stdout.buffer.write(b"".join(bytes([i])*32 for i in range(1,5)))' > "$box/context"
printf '%s' 'note-ref-00000000001' > "$box/message"
"$cli" inbox-seal "$box/delivery.key" "$box/context" "$box/message" "$box/envelope"
"$cli" inbox-open "$box/delivery.key" "$box/context" "$box/envelope" "$box/opened"
cmp "$box/message" "$box/opened"
wc -c "$box/envelope"
```

## Set an order

Choose the vault and direction, an input cap, the output floor, a beneficiary and expiry. Set an inclusive 64-bit price band in millionths, a maximum confidence ratio, a slippage limit and the permitted time and confidence regimes. For example, 142.375 becomes `142375000`. Parse decimal strings into integers. Reject out-of-range values. Never round a limit using floating point.

| Kind | Private terms | Required effect of a fill |
|---|---|---|
| Limit | One price band and regime table | Enforce the band, oracle quality, time, quantity, slippage, minimum output and beneficiary together |
| OCO | Two alternative bands and tables | Use one authorized branch. Consuming the shared generation invalidates the sibling |
| DCA | Slice, interval, remaining escrow and schedule | Spend only the due slice. Commit the remainder and next eligible slot in a new generation or close on the last slice |

The 16 × 16 regime is one test inside the full predicate. For the [keeper calculation](KEEPER_AND_VENUES.md#evaluate-an-order), both the slot and confidence matter. An eligible observation may become stale, the floor may fail or the order may have advanced before inclusion. **Zero-Rug** is the requirement that a successful fill obey the cap and pay the fixed beneficiary. It gives no inclusion guarantee.

A pool fill (action 5, opcode 11) must use an existing funded pool. The [external route](WIRE_SPEC.md#optional-order-and-exit-instructions) uses opcode 27 and discloses the raw amounts. Before proving, check the registered pool key and obtain the current reserve opening privately. A sale adds the sold quantity to one reserve and removes the payment from the other. Rebuild the proof if the pool commitment, order generation or observation changes. The browser previews the debit on a local copy. The guest updates a commitment. The proof of the private debit starts from a checked witness.

A proof-only relay wraps a 288-byte statement and a 40,520-byte SPLF proof. Keep the 4,957-byte funded pool fill witness private, including its last 16 bytes of reserve openings. A relayer needs [eleven proof uploads](WIRE_SPEC.md#transaction-size) plus allocation, sealing, verification and settlement. A 27-transaction fill uses a 42,664-byte refundable scratch account. At the model rate, scratch requires about 0.2978 SOL. Check the RPC quote before signing and budget separately for fees, the receipt and any new nullifier accounts. The ordinary Limit plan peaks at 4,023 signed bytes. Check the size again after adding shard paths.

Keep the policy local and export only a proof relay for a qualifying observation. The CLI rehearsal leaves a plaintext `.minismash` on disk. [Attested delegation](TEE_ATTESTATION.md) encrypts the opening for one verified keeper, which can then inspect the policy. A relay can withhold or delay submission.

## Try a spending rule and private delivery

In the [market and wallet laboratory](MARKETS_AND_PRIVATE_SYNC.md), bind a private agent policy to a note. Preserve the secret, full specification and salt. Check the entire input against the cap before giving authority to an agent. A diversified viewing key is separate from a spending secret. Use an authenticated delivery address and independently verify the expected root before trusting a retrieved leaf. The viewing key disappears on reload. For [network sync](MARKETS_AND_PRIVATE_SYNC.md#epochpir-and-local-verification), select a keeper and a separate finalized RPC. The keeper sees the page and request timing. A cached response carries 1,960 bytes of data plus its five-byte tag.

## Choose a venue

- **Dark crossing.** Two opposite makers agree on the same lot commitment at one live Pyth observation. Check both sides, both floors and both generations atomically. An unmatched order stays open.
- **AMM.** Quote using the current reserves, enforce a minimum output and bind the old and new state commitments. LP units represent a specific pool claim. Asset code 4 alone supplies no deposit or withdrawal operation.
- **Binary partition.** Lock one unit of A for a YES and a NO. Once the market resolves, only a winning unit releases one collateral unit. Counting the two outcomes as two redeemable deposits overstates backing.
- **Cross-margin perps.** Reserve the entire claim and compare live maintenance with expiry. Back up the position and any private market opening. [Public markets](WIRE_SPEC.md#public-perpetual-markets) expose the six aggregate words needed to reconstruct the market. Action 14 pays the bound beneficiary strictly after maturity without requiring the beneficiary’s signature.
- **PropVault.** Check the pinned program, age surcharge and peak NAV floor. An [action-16 fill](WIRE_SPEC.md#minismashie-to-propvault) can consume a MiniSmashie directly against this venue. A second fill in the same direction and slot inherits earlier flow. Understand the [opening needed for a force-exit](MARKETS_AND_PRIVATE_SYNC.md#manager-loss-and-pro-rata-exit) before acquiring shares.

See the [venue manual](KEEPER_AND_VENUES.md) for matching assumptions, rounding and disclosure. See the [proof ledger](AUDIT_AND_PROOFS.md) before interpreting any demonstration as evidence of support on L1.
