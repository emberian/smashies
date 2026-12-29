# Wallet guide · Shielded notes and private orders

[Home](../../README.md) · [Wire reference](WIRE_SPEC.md) · [Keepers and venues](KEEPER_AND_VENUES.md) · [Audit and proofs](AUDIT_AND_PROOFS.md) · [Paper](../paper/smashies.pdf)

**Use synthetic data only.** This guide walks through the ZK-SPLIFF settlement design. The [local rehearsal](KEEPER_AND_VENUES.md#local-cli-rehearsal) exercises research artifacts. A passing transcript check cannot establish ownership, solvency or authorization to spend. Do not send funds to a test vault.

## What to back up

A wallet computes its balance by summing its unspent notes for each asset. Keep the vault and tree identity, asset, raw quantity, owner secret, salt, leaf index, path and transaction reference together. Back up the delivery key separately. For a live order also retain the policy opening, cancellation material, beneficiary, escrow and current generation. Never give a relay these backups.

| Object | Wallet use | Public consequence |
|---|---|---|
| Note commitment `cm` | Recompute from an opening before counting it | A 32-byte leaf enters a tree of up to 16,384 notes |
| Anchor | Prove membership against an accepted root | The statement selects one of the last 64 roots |
| Nullifier `nf` | Identify the single consumption of a real input | A permanent `["spent", vault, nf]` program-derived address (PDA) records it |
| Terms commitment | Check the maker’s exact execution policy | A digest identifies the policy across its uses |
| Proof relay | Transport a statement and candidate proof | Timing, action, branch, public fields, account access and fees remain observable |

Asset numbers are local to a vault. `0` and `1` identify SPL mints A and B. `2` and `3` identify YES and NO outcome units. `4` identifies AMM-LP, `5` PERP-POS, `6` PERP-LP and `7` PROP-LP. Keep lease ID, beneficiary, private position and market openings with a position. A PERP-POS must roll over or settle through the market. Keep raw units as integers. Changing the displayed decimals must never change the opening.

## Follow a payment

The following trace uses one vault and raw units of A. Ignore network fees, which are paid separately in SOL.

1. **Shield 90.** Check the program, mint, vault and reserve account. Generate fresh note randomness. A deposit exposes 90 as `amountIn`. Require a matching SPL debit and reserve increase before crediting the new opening. Reconcile the committed output against the finalized leaf.
2. **Pay 35 privately.** Recover the 90-unit note, authenticate its current path and derive its nullifier. Create a 35-unit recipient note and 55-unit change. Both external amounts are zero. Check `90 = 35 + 55` in A and zero net flow in every other asset. Deliver the opening securely. Keep the prior note pending until the spend finalizes.
3. **Carve 20.** Lock 20 of the 55 in a MiniSmashie and keep 35 as change. Record the order ID, generation and escrow digest. Do not count locked value as spendable cash.
4. **Cancel before a fill.** Spend the current escrow and check that the unfilled 20 returns to the intended wallet. The current cancellation predicate checks ownership, policy, escrow, positive value and conservation. Separate cancellation authority and a fixed refund destination remain **[Open]**. A competing fill can consume that generation first. Refresh state before retrying.
5. **Withdraw 12.** Consume the recovered 20 and keep 8 in a fresh note. The statement exposes 12 as `amountOut`. Check the destination mint, recipient credit and reserve debit. The two wallets now hold `35 + 35 + 8 = 78` internally and the vault has `90 − 12 = 78` in backing.

A receipt, uploaded page or locally accepted file is never a payment confirmation. Recheck the account state after finality. If a root falls outside the window, update the path and rebuild the proof. A lagging wallet needs authenticated leaf history to do this. A spent nullifier remains spent when its original root expires. A full tree needs a migration path before accepting more notes.

## Deliver while the recipient is offline

Exchange an authenticated delivery key independently of the spending key. The client [Inbox](../../lean/Smashies/Inbox.lean) helper accepts a 32-byte key, a fresh 12-byte nonce, a 128-byte context and exactly 20 bytes of memo. Its 48-byte ChaCha20-Poly1305 envelope can carry a reference to a longer encrypted opening. The context includes the program, vault, recipient hash and origin. Never reuse a nonce under one key.

Send the complete opening over an authenticated confidential channel. On reconnection the recipient authenticates the memo, retrieves the opening, checks the asset, amount, owner and salt against `cm`, then confirms its leaf and path. The memo alone lacks the space and data to recover a note. Automatic publication, indexing, key exchange and durable delivery are **[Open]**. Preserve an independent recovery copy.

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

A standalone fill (action 5) must use an existing funded pool. Before proving, check the registered pool key and obtain the current reserve opening privately. A sale adds the sold quantity to one reserve and removes the payment from the other. Rebuild the proof if the pool commitment, order generation or observation changes. The browser previews the debit on a local copy. The guest updates a commitment, while full public verification of the private arithmetic remains **[Open]**.

A proof-only relay wraps a 288-byte statement and a 32,928-byte SPLF v2 proof. Keep the 2,653-byte fill witness private, including its last 16 bytes of reserve openings. A relayer needs [nine proof uploads](WIRE_SPEC.md#transaction-size) plus allocation, sealing, verification and settlement. A successful upload alone has no effect on your balance.

Keep the policy local and export only a proof relay for a qualifying observation. A delegated `.minismash` reveals sensitive terms. Treat anyone holding it as able to inspect the policy. A relay can withhold or delay submission.

## Try a spending rule and private delivery

In the [market and wallet laboratory](MARKETS_AND_PRIVATE_SYNC.md), bind a private agent policy to a note. Preserve the secret, full specification and salt. Check the entire input against the cap before giving authority to an agent. A diversified viewing key is separate from a spending secret. Use an authenticated delivery address and independently verify the expected root before trusting a retrieved leaf. The laboratory has no persistent viewing key or network sync.

## Choose a venue

- **Dark crossing.** Two opposite makers agree on the same lot commitment at one live Pyth observation. Check both sides, both floors and both generations atomically. An unmatched order stays open.
- **AMM.** Quote using the current reserves, enforce a minimum output and bind the old and new state commitments. LP units represent a specific pool claim. Asset code 4 alone supplies no deposit or withdrawal operation.
- **Binary partition.** Lock one unit of A for a YES and a NO. Once the market resolves, only a winning unit releases one collateral unit. Counting the two outcomes as two redeemable deposits overstates backing.

- **Cross-margin perps.** Reserve the entire claim and compare live maintenance with expiry. Back up the position and market openings so the keeper can settle the lease.
- **PropVault.** Check the pinned program, age surcharge and peak NAV floor. A second fill in the same direction and slot inherits earlier flow.

See the [venue manual](KEEPER_AND_VENUES.md) for matching assumptions, rounding and disclosure. See the [proof ledger](AUDIT_AND_PROOFS.md) before interpreting any demonstration as evidence of support on L1.
