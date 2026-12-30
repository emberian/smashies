# Market and wallet laboratory

[Wallet](README.md) · [Wire layouts](WIRE_SPEC.md) · [Proof ledger](AUDIT_AND_PROOFS.md) · [Run the Studio](../../web/README.md) · [Paper](../paper/smashies.tex)

Use the local test wallet. Start with **Perps** for a position, **Venues** for a quote or matcher, and **Privacy** for a spending rule, delivery or retrieval. Keep secret values and witness files off the relay. A rehearsal runs on sample state. It cannot change SPL balances.

**[Mechanized]** names a Lean result with its premises. **[Assumed]** identifies an external requirement. The [proof guide](AUDIT_AND_PROOFS.md#three-master-system-theorems) separates the three system specifications from the implementations that can be exercised here. The [wire parameters](WIRE_SPEC.md#choose-the-matching-parameters) fix the depth at 16 and the prover width at 128.

## Private cross-margin perpetuals

In the [market model](../../lean/Smashies/Protocol/Perps.lean), one PERP-POS note carries both long size L and short size S against one mark. These legs share collateral C and a ceiling G on gains. This is cross-margin within the note. Other notes cannot be seized to rescue it.

1. Set collateral, gain cap, long, short or hedged exposure and 1×–20× initial leverage. Use a positive mark in millionths. Rounding to integral size can affect feasibility. The opening condition is `C × 10⁶ ≤ (L + S) × priceE6 ≤ 20 C × 10⁶`.
2. Open on a fork of the wallet. Move the mark across both ends of the chart. The cash line and LP return always sum to the reserved claim. The desk keeps funding flat. The relation allows bounded changes to both signed cumulative indexes, up to 100 units per elapsed slot for each.
3. At or before maturity try a **Private Solvency Heartbeat**. The worker builds action 13, branch 1, checks the witness, proves and checks the transcript. Successful rollover replaces the position and extends maturity to the current slot plus 60. Alternatively close for A on branch 0. To rehearse expiry, advance strictly past maturity and settle action 14. Export the last public proof or unsigned transaction templates. Closing ends this fork. The sample wallet stays intact.

### What pays the winner

Let T be total cash and R reserved cash before opening. The pool must have `T − R ≥ G`. It adds C to T and **C + G** to R. Reserving only G would let an LP take the collateral before settlement. For example, with 100 cash, no prior reservation, C = 10 and G = 30, total cash becomes 110 and free cash becomes 70. Withdrawing all 70 still leaves the largest possible payout, 40.

For entry marks PL and PS and funding changes FL and FS, let `f(x) = floor(x / 10⁶)`. Use signed floor on each term. Truncating negative BigInt division toward zero can change the last atom.

```text
pnl = f(L × (P − PL)) + f(S × (PS − P)) − f(L × FL + S × FS)
E   = min(C + G, max(0, C + pnl))
B   = C + G − E
```

At cash settlement the trader receives all E in an A note for the bound beneficiary. No winning balance waits for a loser to refresh. T drops by E, R drops by C + G and free cash increases by B. With the example above, gross PnL of +80, +5 or −90 gives (E,B) of (40,0), (15,25) or (0,40). Gains past the cap are outside the contract. “Instant” refers to payment in the same transition. Finality and a subsequent SPL withdrawal take separate steps.

**[Mechanized]** In `Smashies.Perp`, `open_reserves_claim`, `gain_only_counterexample`, `equity_clamp`, `clamped_conservation_exact` and `zero_bad_debt_all_prices` establish the accounting results under their reserve premises. Arbitrary price gaps cannot produce negative LP return or a claim exceeding the reserved amount. `hedged_delta_neutral_pnl_cancels` accounts for zero or one atom of negative rounding dust with equal sides and entries before funding. These properties do not predict liquidation prices or guarantee unbounded market exposure.

### Many traders at once

**[Mechanized]** In [FinancialCoalgebra](../../lean/Smashies/System/FinancialCoalgebra.lean), `perp_book_always_solvent` identifies the reservation with the sum of all live claims, `Σ(Cᵢ + Gᵢ) = R ≤ T`. For example, with 110 cash and claims of 40 and 50, the LP can withdraw at most 20. Even if both reach their caps the remaining 90 covers both. `perp_simultaneous_crash_spike_mass_payout_solvent` allows different marks for every lease. At one fixed observation, `perp_concurrent_closes_commute` gives identical payouts by distinct lease ID and identical final books in either settlement order.

### Lease, authorization and exit

A heartbeat requires `10000 E ≥ 500 ceil((L + S) P / 10⁶)` and live beneficiary authorization. It keeps quantities, resets both entry prices and funding snapshots, and sets `C′ = E` and `G′ = B`. No cash moves. The LP ledger stays reserved for the same total. The lease ID controls the escrow note through a public owner hash. A separate zero-value input authenticates the beneficiary for live owner operations. Position and market commitments use tags `36` and `37`. Public markets fix the market salt to zero. Ordinary transfers cannot strip the lease from a PERP-POS.

**[Mechanized]** `heartbeat_requires_maintenance_margin`, `heartbeat_preserves_total_claim`, `lp_mint_redeem_no_dilution_and_respects_reserved` and `expired_lease_unlocks_lp_reserve` cover these arithmetic conditions. Genesis mints one PERP-LP per A. Later mints floor the cash contribution times supply divided by total. Redemption floors the share fraction of total and may use only free cash. [PerpProofs](../../lean/Smashies/Protocol/PerpProofs.lean) connects `witness_open`, `witness_rollover` and `witness_cash_payout` to successful host checking with the relevant action and branch.

**[Assumed]** A keeper after expiry still needs the current state opening, position data, authenticated path, valid mark and inclusion. The beneficiary need not sign expiry. The LP can recover unused reserved cash upon that settlement. Expiry supplies no data availability or inclusion guarantee. The public lease exposes maturity, beneficiary key, position commitment, action and timing. No dedicated long/short or liquidation-cliff field is sent. A successful heartbeat reveals that maintenance passed. Metadata, repeated observations and the transcript may disclose more. Keep the current opening available to a backup settler.

### Public aggregate and private positions

The emitted guest supports two market formats. With a private 72-byte market, retain a recovery copy of the salted opening. To publish aggregates, use [`IX_INIT_SERVERLESS_PERP = 34`](WIRE_SPEC.md#public-perpetual-markets) before the first deposit. The 128-byte `SPLFPRP1` account stores a committed zero-salt genesis, mode 1 at 72 and all six aggregate words starting at 80. Read the market and verify the digest before building the next transition. Anyone can now reconstruct this part of the witness. Keep the position, note secrets and authentication path available separately.

Opcodes 17–20 take the next 48 aggregate bytes after the ordinary payload. [PerpGuest](../../lean/Smashies/Guest/PerpGuest.lean) recomputes the prior and successor digests, checks both reservations against cash and binds the new slot to the statement. A public market reveals balances, funding and their changes.

The [ServerlessPerpSys model](../../lean/Smashies/Protocol/ExternalDexAndDecimals.lean) uses a zero market salt and public total cash, reserved claims, LP supply, funding indexes and slot. The trader supplies the local position. **[Mechanized]** `serverless_perp_no_operator_salt_needed_and_always_solvent` lifts each admitted book action without an operator secret and preserves solvency. `serverless_perp_hides_direction_and_leverage` demonstrates three possible exposures, long 10, short 200 and hedged 50/50, all giving the same public delta (10,15). This ambiguity of one observation does not guarantee privacy of a history. The ordinary salted lease still requires the private market opening.

## Public LPs in a private PropVault

A public rule binds maximum mark deviation, maximum drawdown, staleness surcharge and a matcher digest. Private [PropState and Curve](../../lean/Smashies/Protocol/PropAmm.lean) hide inventory, supply, peak, directional flows, pricing coefficients and a 256-bit regime table behind salted commitments. Possession of an LP note alone cannot supply the opening needed to quote.

### Splitting a quote

Measure q in output atoms. A naive per-fill cost proportional to q² discounts a split by `2 q₁ q₂`. At 3 and 5 atoms it charges 34 instead of 64. Keep separate cumulative outputs f per direction in the same slot. B in for A increments buy flow, A in for B increments sell flow. In a new slot both start at zero. The impact numerator is

```text
I(f,q) = (f + q)² − f² = (2f + q)q
I(f,q₁) + I(f + q₁,q₂) = I(f,q₁ + q₂)
```

With f = 2, the first cost is 21 and the second 75, exactly the single cost 96. In **Venues** change prior flow, both outputs and the rate. The bars compare raw numerators. **[Mechanized]** `Smashies.PropAmm.split_order_exact_impact_invariance` and `window_flows` apply before rounding and with the stated flow update. Floors, input ceilings, a changing skew, crossing a slot or switching direction can change the final invoice.

**[Mechanized]** In [CancelAndUnwind](../../lean/Smashies/Protocol/CancelAndUnwind.lean), `PropAmm.prop_window_flow_no_u64_wrap` assumes either `f + q ≤ reserveBefore < 2^63` or a successful `checkImpactWidth`. This gives `2f + q < 2^64`. `impact_four_columns` reconstructs the full 128-bit product from four 16-bit tiles including the last carry. Check the bound before packing. A 64-bit bound on each operand alone is insufficient.

For any number of pieces, `Coalgebra.prop_multi_split_payment_dominance` requires compatible quotes at a common price, confidence, curve, age and direction, with cumulative flow and no relief for an initially heavy side. The combined payment passes the single quote for the total output. A changed slot or curve starts a different comparison.

For equal-decimal assets let one A atom mark at P, one B at 10⁶, and let Vin and Vout be the corresponding trade values. Add skew when the incoming side is at least as heavy by marked inventory. Require an enabled regime bit, positive price above confidence, and age at most 30 seconds. At fixed observation the following inequalities govern acceptance.

```text
spread = 100 (anchorBps + ceil(10000 conf / P) + heavySkewBps) + staleCentiBps × age
10⁶ Vin ≥ unitOut (q (10⁶ + spread) + 100 impactBps I(f,q))
10000 |Vin − Vout| ≤ fairnessBps Vout
10000 NAVpost ≥ (10000 − drawdownBps) max(H, NAVpre)
```

NAV is `A P + B × 10⁶`. The preview uses equal unit prices, 5 bps anchor, 7 bps confidence allowance and 3 bps heavy-side skew. It displays the continuous cost in millionths. The witness rounds input upward to whole atoms. A staler quote can breach the public fairness limit and be refused. The risk floor does not decay with elapsed slots. A fill records the higher of H and the pre-trade mark. An LP event rebases that peak by the new share count, rounding up and taking at least post-event NAV. The first mint takes the smaller deposit. Subsequent mints take the smaller proportional share amount. Redemption floors each reserve leg.

**[Mechanized]** `quote_floor`, `staleness_widens_maker_protection`, `no_toxic_drain_sound`, `high_water_forever`, `rebase_preserves_peak` and `lp_mint_redeem_no_dilution` state the precise arithmetic results. The no-toxic-drain result assumes `riskCheck = true` and applies at checked marks. It does not insure LPs against a price change between checks. [PropProofs](../../lean/Smashies/Protocol/PropProofs.lean) gives `Smashies.Spliff.prop_fill_witness`, `prop_mint_witness` and `prop_burn_witness` under successful host validation. These implications start with the host check.

### Fill a MiniSmashie directly

For equal-decimal assets, [opcode 33](WIRE_SPEC.md#minismashie-to-propvault) consumes a single action-16 receipt. The order policy and venue matcher have separate commitments. Check the same sold and received quantities against the maker’s limits and the PropVault quote, fairness, staleness and drawdown tests. The venue state and order generation change together. Branch 0 completes the order and branch 128 keeps the next DCA slice eligible under the committed schedule. Refresh both snapshots if another transaction wins.

### Peak reconciliation

At a fixed mark a liquid, accepted quote cannot lower NAV. `prop_quote_implies_nav_nondecreasing` identifies the gain with `Vin − Vout`. If NAV moves from 100 to 105 against a prior peak of 102, the ordinary trade stores 102 and the next trade at that mark observes 105. `prop_post_fill_peak_captured_at_next_step` requires that same mark. The stricter `nextStrictPeak` stores 105 immediately. `nextStrictPeak_refines_coalgebra_immediately` gives the corresponding abstract fill up to state salt.

**[Mechanized]** `Coalgebra.prop_vault_always_per_share_drawdown_safe` compares against every retained positive-supply pair `(N,S)` through LP mints and burns. For post-fill `(N′,S′)` and drawdown allowance `d`, it gives `(10000 − d) N S′ ≤ 10000 N′ S`. Rebasing rounds upward. Only full exit clears the benchmarks. These are guarantees at checked marks.

### Manager loss and pro rata exit

The guest supports [unilateral PropVault exit](WIRE_SPEC.md#optional-order-and-exit-instructions) with a verified LP burn. Post the ticket with opcode 29, then keep the original observation age, successor, receipt and scratch. Starting at slot `request + 151`, opcode 30 accepts the original proof if the venue state still matches and the spend is valid. A ticket leaves normal redemption available during the grace period.

In the `World` model a holder posts a fresh [176-byte ticket](WIRE_SPEC.md#additional-model-encodings) tagged `SPLFEXT1` at slot `t`. A matching response is timely through `t + 150`. With no response, freeze strictly after that deadline. Reveal the canonical opening matching the frozen commitment, then redeem `q` of `S` shares for `floor(qA/S)` and `floor(qB/S)`. For two of five shares against (11,19), the first payment is (4,7). The last three take (7,12).

**[Mechanized]** `CancelAndUnwind.world_prop_escape_preserves_posting_and_writable` preserves the posting and write rules. `world_prop_dead_manager_liveness_to_zero_reserve` constructs the post, freeze, reveal and burn transitions with layout, account, opening, funding, holder and width premises. With `q = S` both reserves and supply reach zero. A missing manager need not cooperate if the data remain available. Keep a recovery copy of the opening.

### Two levels of private programming

**Wallet.** In **Privacy**, set an agent’s permitted action, maximum input note, inclusive slot interval and confidence limit. The builder uses the current order observation and regime table. Build the rule, then try the synthetic action-2 transfer. Lower the cap below the input and rebuild. The default cap counts the whole input, including change. A per-note cap supplies no aggregate daily limit. Keep the salt and rule with the secret.

For a recurring allowance, set bit 30 when creating the rule. A 10,000-unit note with a cap of 250 can pay 200 and return 9,800 to output 1 under the same key and asset. Returning 9,749 or changing the owner fails. Bit 31 independently keeps both outputs shielded and bars any public payout. These rules bound a single lineage. A holder may spend again immediately if the other conditions permit it.

**[Mechanized]** `Covenant.recursive_treasury_single_step_conservation` and `recursive_treasury_k_step_outflow_bounded` require bit 30 set and withdrawal bit 3 clear. For a chain of checked spends under the same key, rule and pool, the final balance is at least `max(0, initial − steps × cap)` and the total public withdrawal is zero. These predicates concern the chain itself. A permitted payment to a different note can be spent separately.

**[Mechanized]** [Covenant](../../lean/Smashies/Protocol/Covenant.lean) `owner_domains`, `permits_iff` and `Smashies.Spliff.witness_covenants` bind a specification to an owner and unpack successful host permission. Bit n selects action n. The [RULE encoding](WIRE_SPEC.md#private-witness-file) extends only a private witness. Clear action bit 3 to deny withdrawals. `Coalgebra.compromised_tee_custody_backstop_always_safe` requires proposals to pass the delegated filter. A generic agent with access to an ordinary key is unrestricted by this scheme.

**Venue.** In **Venues**, download the reference `.smsh` or [compile a venue guard](KEEPER_AND_VENUES.md#compile-a-venue-guard), validate it and compare its SHA-256 with a separately reviewed digest. Save the 56-byte public configuration. A zero digest selects the standard program. A custom page carries its own row index. Sealing checks row boundaries, wire order, signed coefficients and the norm bound. Its sealed digest, registered PropVault and statement must agree on a custom use. See [staging](WIRE_SPEC.md#instructions). Anyone may prepare such a matcher. Pinning identifies the bytes. It cannot certify fairness, secrecy of a published page, satisfiability or a correct compiler for a new application.

**[Mechanized]** [VenuePorts](../../lean/Smashies/Protocol/VenuePorts.lean) proves `custom_venue_isolation_and_conservation` for arbitrary venue proposals. The model starts from conserved custody with a complete duplicate-free census, debits covered user inputs, and checks both asset equations. A net payout cannot exceed that venue’s opening reserve. Every other record remains identical. **[Open]** The [guest registration](WIRE_SPEC.md#venue-registration-and-lp-shares) binds commitments and program digests. Extracting authenticated reserve and user deltas from arbitrary accepted receipts remains open. The separate modeled manager-loss recovery procedure assumes a single linked venue.

## Diversified stealth delivery

Generate an address, seal a test message and recover it in **Privacy**. Compare the recovered diversifier and digest. Edit a copy of the ciphertext to exercise rejection. Reloading discards the viewing secret. Save no real funds or personal data in this exercise.

[The ring model](../../lean/Smashies/Protocol/DiversifiedStealth.lean) uses rank two over `R = (ℤ/P_LS)[X]/(X²⁵⁶ + 1)`. A common viewing secret s and a fresh 16-byte diversifier d give a public seed and `t = A_d s + e`. The 2,096-byte address is d, the 32-byte seed and two polynomials with 256 little-endian canonical 32-bit residues each. For a uniformly generated 32-byte message m the sender derives coins from m and the address hash, then sends

```text
u = transpose(A_d) r + e₁
v = transpose(t) r + e₂ + floor(P_LS / 2) bits(m)
ciphertext = encode(u,v) ‖ (d XOR first16(SHA256(m)))
```

A receiver computes `v − transpose(s) u`, rounds bits, unmasks d, regenerates the address and re-encrypts. Accept only exact equality across all 3,088 bytes. One decapsulation suffices regardless of the number of diversifiers. The receiver still processes each candidate ciphertext. The O(1) claim concerns the address count. It gives no execution-time guarantee.

**[Mechanized]** `Smashies.Stealth.negacyclic_bilinear_transpose` cancels the large matrix terms. With coefficient magnitudes at most 3, `decrypt_noise_bound_and_bit_exact` bounds the error by `2 × 2 × 256 × 9 + 3 = 9,219`. `roundtrip` proves honest recovery in the executable ring model. `fo_reencrypt_rejects_tampered_ciphertext` covers inconsistent re-encryption. Another valid ciphertext can pass. **[Assumed]** Independent secrets, authenticated address distribution and suitable hash and lattice assumptions. `PlsUnitsAndDerived.stealth_decaps_o1_diversifier_invariant` shows that extending the diversifier list leaves recovery unchanged. Sender authentication, spend binding and timing resistance require separate checks.

## EpochPIR and local verification

In **Privacy**, select a sample, **Local file**, or a [keeper snapshot](../../crates/smashies-keeper/README.md#private-sync-and-http). A page contains 256 records. The chosen offset stays local. The [browser](../../web/src/private-sync.js) and [Swift client](../../ios/Sources/SmashiesCore/SolanaTransport.swift) can query the [keeper over HTTP](../../crates/smashies-keeper/src/http.rs). The public page, request timing and network address remain visible. Obtain the program, vault and any historical or gap account address independently. Use a separate trusted RPC origin. On each retrieval, the browser and Swift client read the finalized account, check ownership, type, vault and epoch or window, and reject any root mismatch without a follow-up query.

For local files, use 256 consecutive records of 1,568 bytes each. Each holds a leaf and 48 ordered sibling digests. Supply the expected root separately as 64 hex digits. For the equivalent CLI check, save the root as 32 raw bytes and run `smashies-cli pir-sync 173 root.bin records.epoch`. Require an explicit verified commitment.

### Binary frames

All integers use little-endian order. A tag is four ASCII characters and a zero byte. Send binary POST requests. Requests and the hint start with a tag, a u64 epoch or window and a u32 page selector. A note selector is the first leaf, divisible by 256. A gap selector is `1 + 256 × shard`. Replies carry just the tag and payload. Counts exclude HTTP, TLS and RPC traffic.

| Request | Bytes | Reply | Bytes |
|---|---:|---|---:|
| `EPIR` to `/pir/epoch` | 17 | `EPQH`, root, public seed and 19-bit hint | 254,161 plus any gap witness |
| `EPQQ` to `/pir/query` | 1,041 | `EPQR\x00` and 1,568 modulus-switched 10-bit values | 1,965 |
| `EPQS` to `/pir/query` for stateless notes | 262,193 | `EPQP`, four ciphertexts and shared siblings | 4,229 |

The cached reply packs four values per five bytes. That gives **1,960 bytes of payload**, an **822.4×** reduction from the 1,611,904-byte full-polynomial reply. Add the five-byte tag for the HTTP body. A first note lookup transfers 257,184 bytes including setup and query. Reusing the hint cuts subsequent lookups to 3,006 bytes each. Refresh the snapshot and hint when the anchor changes.

**[Tested]** Chromium WebGPU samples verified record 173 in 13.3 and 13.9 ms locally. These times exclude network latency. The [loopback test](../../web/test/verify_pir.mjs) exercises browser and Swift `SolanaRpcClient.fetchShard` requests against the keeper with simulated finalized accounts. No cluster or mobile-device latency follows.

**[Mechanized]** [EpochPir](../../lean/Smashies/Protocol/EpochPir.lean) uses `q = 2147483249`, `Δ = 8388606` and degree 256 with negacyclic shifts. The identity `[D rev(M)]ₖ = inner(D, XᵏM)` explains cancellation. The client derives the public seed as SHA-256 of the epoch PIR tag byte, byte 7 and the page root. Expand with `publicPoly` label 2. Only the hint `U = D a` persists. For fresh private coins, set `b = za + rev(M) + f`, `Q = Xᵏ M + e + Δ selector(i)`. Transmit 256 canonical u32 weights `Q[j] − shift(b,j,k) mod q`. By `folded_response`, one dot product per row yields `w = inner(D,Q) − [D b]ₖ`. No server session or secret correction is required.

Every 256-aligned page shares its top twelve levels. The setup frame carries 416 rows of switched coefficients (252,928 bytes), followed by the shared 1,152 sibling bytes. For each such byte d, the client computes the product of the all-ones polynomial with a, scales by d, then switches and lifts as usual. The resulting logical hint matches all 1,568 expanded rows.

Each field with L levels encodes `floor((L x + floor(q/2))/q) mod L`. Lift with `floor((q y + L/2)/L)`. Pack consecutive values least significant bits first, in row order and coefficient order. **[Mechanized]** `modulus_switch_rounding_error_bound` gives circular error at most 1,048,577 for w. The two original noise terms cost at most 391,680 altogether, giving `391,680 + 1,048,577 = 1,440,257 < 4,194,303 = Δ/2` before hint rounding. Rounding U before multiplication by z needs a separate bound. A 14-bit per-coefficient bound of 65,537 scales by up to 768 and cannot certify byte recovery. With 19 bits, `hint_error` gives at most 1,573,632 after multiplication. The full cached bound is `1,440,257 + 1,573,632 = 3,013,889 < Δ/2`. `compressed_epoch_pir_decrypt_bit_exact` and `compressed_record_exact` cover honest byte rows and errors and secret coefficients bounded by three. `block10_exact` covers the four-word arithmetic. End-to-end binary interoperability is tested separately.

For the active vault, require the root in `V_HISTORY`. Historical accounts bind the vault and epoch to `SPLFEPC1`. The gap account `SPLFTCH1` commits to a binary tree. Its hint appends a preorder witness with byte 1 for a fork or byte 0 and a 32-byte digest for a leaf. Clients recompute the active root with its blank padding, then rebuild the delivery tree from the ordered leaves padded to 256 with the empty gap digest. This discloses the ordered digests during setup. A gap digest alone cannot authorize a spend.

**[Tested]** The stateless note path encrypts 256 selector constants under one fresh secret. Send a fresh 32-byte public seed and 256 canonical polynomials, each `bⱼ = aⱼ z + eⱼ + floor(q/16) [j=i]`, using the column number as the public expansion label. Split the first 416 bytes of each record into low then high nibbles and zero-pad to four polynomials. The keeper sums products of each block with the selector ciphertexts. Return all four first components at 14 bits, all four second components at 10 bits, then the common 1,152-byte upper path. The client subtracts the secret product, rounds each digit and checks padding and the full path. **[Derived]** The digit error bound is `256 × 256 × 15 × 3 + 768 × 65,537 + 1,048,577 = 54,330,113`, below the half-step of 67,108,851. The cached byte proof does not cover this mode.

**[Open]** Neither mode has a composed query-privacy or constant-time guarantee. JavaScript, WebGPU, Swift, Metal and network timing vary. The 1,960-byte figure describes only the online reply payload, and the stateless option trades a larger upload for avoiding the hint.

### What zero slack means

Recompute all sixteen four-way parents with the requested index and compare to the pinned root. **[Mechanized]** `vpir_merkle_sound_or_located_collision` gives the authentic shard at that location or identifies a SHA-256 collision in the path comparison, given the honest reference tree and path conditions. **[Assumed]** Collision resistance and an independent fresh root. Equality requires no extra range-proof tolerance or SIS noise allowance. This is the zero-slack integrity claim. Decryption still has a noise budget. A malicious server can withhold service. Query privacy under composition, traffic analysis, selective failures, stale roots and observable retries require separate controls. Treat failure as local, with no query-dependent network behavior.

### Which nullifier root to check

Read the selector at vault byte 386. For mode 0 the permanent record is a 48-byte `SPLFSPNT` PDA. Mode 1 uses [sharded nullifier settlement](WIRE_SPEC.md#sharded-nullifier-settlement). Select one of 256 prefixes with `nf[0]`. Each initialized 120-byte `SPLFTCH1` stores a window counter, an active root and an all-time union root. A gap lookup retrieves an active digest. To spend, obtain the endpoints and both paths for the current shard.

Shift the nullifier integer by one, leaving 0 and 2²⁵⁶ + 1 as sentinels. Opcode 31 installs the padded sentinel gap. Opcode 35 checks the strict interior condition and splits the authenticated gap in **both** trees. Opcode 32 resets only the active root and increments the window. The union already includes this window’s burns, so nobody has to publish a trusted merge. New burns add zero account rent after shard initialization. The cost of supplying current paths remains.

**[Mechanized]** [TachyonNullifiers](../../lean/Smashies/Protocol/TachyonNullifiers.lean) gives `Tachyon.Live.never_reopens` and `burned_nullifier_never_verifies_without_collision` for the split tree under the stated history and hash premises. The separate [four-field model](../../lean/Smashies/Protocol/CrossVenueAndDiscovery.lean) uses a 112-byte header. Its `tachyon_four_word_state_bisimulates_pda_nullifier_set` concerns agreement on spend decisions. Use the 120-byte layout for account reads.

## How the 2026 results compare

The figures below refer to distinct workloads. The keeper serves 256-record pages with cached or stateless retrieval. Its wire counts above describe this implementation.

- Akhavan Mahdavi, Patel, Seo and Yeo, [EpochPIR, ePrint 2026/3025](https://opencryptology.org/2026/3025), trade an encrypted batch hint and rotated secrets for zero client database hint. Their communication-oriented variant reports about 26 KB per query. The faster 8 GB, 256-byte-record experiment reports 74 KB and 10.7 GB/s on one core. Full server packing and selection matter to those figures.
- Their [ReinsPIRe and vReinsPIRe, ePrint 2026/1934](https://opencryptology.org/2026/1934), move much of FHE encoding to dense matrix packing without NTTs. Verification is an additional protocol dimension. This is separate from the partial NTT in the SPLF opening.
- Sabhnani and Wu, [SandwichPIR, ePrint 2026/1816](https://opencryptology.org/2026/1816/text), report peak effective batch throughput of 24.5 TB/s using INT8 Tensor Core matrix multiplication on an L40S. Compare batch sizes and record widths before interpreting that number as latency.
- Wang, Tan and Zhang, [SPAE, ePrint 2026/3619](https://opencryptology.org/2026/3619), amortize refresh with dual-sum client hints for sublinear online work. Zhou Zhang and colleagues, [SPIRIT, USENIX Security 2026](https://www.usenix.org/conference/usenixsecurity26/presentation/zhang-zhou), use stateful ciphertext conversion and batching to dispense with client hints. Keeping state changes recovery and refresh costs.
- Xinxuan Zhang and colleagues, [arXiv:2611.22911](https://arxiv.org/abs/2611.22911), use coding-based commitments and precise range checks to address verification slack. With an existing authenticated record root we can check the final decoded bytes directly. That narrower goal shifts work to consistent root publication and path delivery.

**[Mechanized]** `PlsUnitsAndDerived.splf_frame_kib_ratio_exact` gives the size comparison. An SPLF proof is 40,520 bytes, or 39.5703125 KiB. Its research producer covers cash, orders and programmable venue actions. A [secondary report on Hinoki payments](https://www.tokenpost.com/news/technology/83631) describes a roughly 68 KiB hash-based proof for a standard payment. The two numbers describe different relations and assurance levels. Neither includes an equivalent accounting of public inputs, setup artifacts, delivery, synchronization and all settlement packets. No security ranking follows from proof length.
