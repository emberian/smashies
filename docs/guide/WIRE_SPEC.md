# ZK-SPLIFF wire reference

[Wallet](README.md) · [Keepers](KEEPER_AND_VENUES.md) · [Audit](AUDIT_AND_PROOFS.md) · [Paper](../paper/smashies.tex)

[Statement](#public-statement) · [Proof](#proof-frame) · [Transcript](#transcript) · [Parameters](#key-and-cone-artifacts) · [Accounts](#program-accounts) · [Instructions](#instructions) · [Shards](#sharded-nullifier-settlement) · [Public perps](#public-perpetual-markets) · [EpochPIR](#epochpir-over-http) · [Packets](#transaction-size) · [ELF](#reproduce-and-compare)

## Choose the matching parameters

The ABI fixes `SPLIFF_TREE_DEPTH = 16` and `SPLIFF_K = 128`. It starts a **288-byte** statement with `SPLF\x00` and a **40,520-byte** proof with `SPLF\x00\x00\x00\x00`. Use `Smashies/SPLIFF/` for matrix derivation. The `.smashrelay` JSON envelope and SIMD-0296 v1 transaction have independent framing.

The [ABI](../../lean/Smashies/Spliff/SpliffAbi.lean), [key generator](../../lean/Smashies/Spliff/SpliffKeys.lean), [layout](../../lean/Smashies/Guest/Layout.lean) and [parameter emitter](../../lean/Smashies/Tools/WebParams.lean) supply the executable values. Compare [browser constants](../../web/src/constants.js) and [artifact digests](#key-and-cone-artifacts) before sealing pages. The proof length alone cannot identify a compatible key.

| Parameter | Value |
|---|---:|
| Columns × rows | 128 × 32,768 |
| Four-way levels | 16 |
| Leaves per epoch, including dummies | 4,294,967,296 |
| Epochs | 1,073,741,824 |
| Compact path, 48 siblings | 1,536 B |
| Full path, 16 quads | 2,048 B |
| Spend, 109 B plus full path | 2,157 B |
| Two-spend fixed witness prefix | 4,765 B |

A 32-bit index and a 30-bit epoch admit 2⁶² leaf positions over the vault lifetime, about 4.61 × 10¹⁸. Folding still produces 14 columns. The third commitment and the outer transcript together occupy 7,592 bytes.

## Conventions

Offsets start at zero. `[a,b)` includes byte `a` and stops before `b`. All multibyte integer fields are little-endian unless explicitly stated. `u8`, `u16`, `u32` and `u64` are unsigned. `i8`, `i22`, `i32` and `i64` use two’s complement. `k` means a raw 32-byte key or digest. `H` means SHA-256 on concatenated bytes. Hex tags below are single bytes. No length prefix, terminator, alignment bytes or JSON encoding enter a hash unless shown. Program account offsets start at the first byte of account **data**. The loader’s wrapper is separate.

- `p = 2,305,843,009,213,693,951`. An `Fp3` occupies 24 bytes, three canonical `u64` residues below `p` in increasing degree for `X³ = 5`.
- `q = P_LS = 2,147,483,249`. Use a three-level partial NTT on each 256-coefficient ring. With `ZETA16 = 2056890868` and `ζ_s = ZETA16^(2s+1) mod q`, word `32s+i` equals `Σ a[i+32j] ζ_s^j` over `0 ≤ j < 8`. Multiply each slot by convolution modulo `X^32 − ζ_s`. Slots and coefficients are in natural order. Key and challenge-hash words use little-endian `u32`. The wire packs roots at 31 bits.
- An outer file length, a program account length and a signed transaction length are different limits. The statement and proof are separate files. The ABI proof allocation bound is 65,536 bytes. The SPLF frame below is fixed length.

## Public statement

`SpliffStatement` occupies exactly **288 bytes**. Compare the [Lean](../../lean/Smashies/Spliff/SpliffWitness.lean) and [browser](../../web/src/spliff-wire.js) codecs using the header rule above.

| Offset | Type | Meaning |
|---:|---|---|
| 0 | 4 bytes | ASCII `SPLF`, hex `53 50 4c 46`, `u32` value `0x464c5053` |
| 4 | u8 | Reserved zero |
| 5 | u8 | Action 1 through 16, independent of the guest opcode |
| 6 | u8 | Asset code 0 A, 1 B, 2 YES, 3 NO, 4 AMM-LP, 5 PERP-POS, 6 PERP-LP, 7 PROP-LP |
| 7 | u8 | Branch, normally 0. Action 5 permits 1 for alternate OCO. Actions 5 and 16 permit 128 for DCA continuation. Branch 1 selects heartbeat on 13 or trading on 15 |
| 8 | k | `domain`, execution context digest |
| 40 | k | `anchor`, membership root |
| 72, 104 | k each | `nf0`, `nf1` in input order |
| 136, 168 | k each | `cm0`, `cm1` in output order |
| 200 | k | `policyCommit`, policy commitment for orders or pinned matcher digest on an existing PropVault |
| 232 | u64 | `amountIn`, positive only on deposit |
| 240 | u64 | `amountOut`, positive only on withdrawal |
| 248 | u64 | `priceE6`, millionths |
| 256 | u64 | `confE6`, millionths |
| 264 | u64 | `slot` |
| 272, 280 | u64 each | `remaining`, `nextSlot`, both zero on the public wire |

Accounting check for the size is `8 + 7×32 + 7×8 = 288`. Private amounts, successor balances and the next execution time cannot be inferred from a zero amount word alone. Compare the domain and policy to live accounts. Successfully decoding a statement does not perform that comparison.

Lean `SpliffStatement.valid` requires a nonzero domain, two distinct nonzero nullifiers, two distinct nonzero outputs, a nonzero policy commitment on actions 4 through 7 and a positive price for 5, 7 and 16. The guest `stmtCheck` also checks for a nonzero anchor. Check all requirements before submitting a packet.

### Domain separation

| Hex | Purpose |
|---|---|
| `11` | Merkle parent, four ordered children |
| `20 21 22 23` | Note, owner, real nullifier, dummy nullifier, respectively |
| `24 25` | Covenant owner, covenant specification |
| `30 31 32` | Order policy, fill salt, `TAG_CANCEL_PK` in delegated cancellation |
| `34 35` | Crossing lot, AMM state |
| `36 37 38` | Perp position, perp market, PropVault state |
| `39 3A 3B` | Diversified stealth, sorted gaps, epoch sampling |
| `3C` | `TAG_TEE_ATTEST`, keeper quote report data |
| `3D` | Blind rendezvous lot, distinct from the settlement lot |
| `41 42 43 44 45 46 47 48` | First commitment, second commitment, fold weights, sumcheck round, cascade, terminal challenge, linear challenge, third commitment |

Let `pool = programId:k ‖ vault:k`. The stable note domain is `d = H(pool)`. The statement’s execution domain is `H(pool ‖ context)`. [SpliffCircuit](../../lean/Smashies/Spliff/SpliffCircuit.lean) defines the following preimages.

```text
pk = H(21 ‖ sk:k) or H(24 ‖ sk:k ‖ H(25 ‖ spec:96))
cm = H(20 ‖ d ‖ asset:u8 ‖ value:u64 ‖ pk:k ‖ salt:k)
nf = H(tag ‖ d ‖ sk:k ‖ cm:k ‖ index:u32)
```

The tag is `22` for a nonzero note and `23` for a zero-valued dummy. Real spends must reconstruct the anchor. Both inputs require the correct owner key, a valid index and a path of the required shape.

A compact path contains 48 sibling digests in level order from the leaf. At each level insert the current digest among three siblings at `index & 3`, hash `11 ‖ child0 ‖ child1 ‖ child2 ‖ child3`, then shift the index right two bits. `E0` is 32 zero bytes. `E(h+1)` is the parent of four `Eh` children. The index range is `0 ≤ index < 4^depth`. A full depth-16 tree has a last index of `0xffffffff` and a count of `0x100000000`.

The [policy serializer](../../web/src/spliff-wire.js) hashes `30 ‖ opening:k ‖ kind:u8 ‖ scalars ‖ inbox:k ‖ allow:k ‖ alternative:k`. Kinds 0, 1, 2 mean Limit, OCO, DCA. The eleven `u64` scalars are `lower, upper, altLower, altUpper, maxConfBps, slipBps, locked, minOut, expiry, slice, interval` in that order. A table uses bit `i & 7` in byte `i >> 3` for `i = 16 × timeBucket + volBucket`. See [regime calculation](KEEPER_AND_VENUES.md#evaluate-an-order).

### Private witness file

Never relay this file. [Witness.encode](../../lean/Smashies/Spliff/SpliffWitness.lean) writes a 4,765-byte fixed part followed by action context and any action-specific private tail, then an optional covenant extension. `checkWitness` requires 32 context bytes on action 1, zero on 2, 32 or 72 on 3, 32 or 128 on 4, 176 or 184 on 5, 80 or 112 on 6, 112 on 7 and 104 on 8 through 10, 96 on 11, 208 on 12–14, 160 on 15 and 272 on 16. There is no header. A 73-byte note comprises asset `u8` at 0, value `u64` at 1, owner key at 9 and salt at 41. A 2,157-byte spend has the note at 0, secret at 73, index `u32` at 105 and **four** children at each of sixteen levels starting at 109 (2,048 bytes). Authentication replaces the selected child. The compact browser sibling list must be expanded for this codec.

| Start | Length | Private field |
|---:|---:|---|
| 0 | 64 | Program and vault keys |
| 64, 2,221 | 2,157 each | Left and right spends |
| 4,378, 4,451 | 73 each | Output notes 0 and 1 |
| 4,524 | 185 | Kind, eleven scalar words, inbox, primary and alternate tables |
| 4,709 | 32 | Policy opening |
| 4,741, 4,749, 4,757 | 8 each | Sold, received, earliest |
| 4,765 | Variable | Context as specified under settlement |
| 4,941 | 16 | Pool fill, previous A and B reserves as two private `u64` words |
| 4,949 | 16 | External fill, all zero |
| 4,861 or 4,973 | 368 | Action 11 or 12–14 respectively. Two 80-byte markets, then two 104-byte positions, prior before successor |
| 4,925 | 256 | Action 15. Prior state 128, curve 88, next salt 32, shares 8 |
| 5,037 | 256 | Action 16. Same PropVault tail as action 15, ending at 5,293 before any covenant extension |
| After private tail | 0 or 196 | Optional ASCII `RULE` followed by two 96-byte specifications in input order |

The [perp opening](../../lean/Smashies/Protocol/PerpWire.lean) uses total, reserved, supply as `u64`, two signed `i64` funding indexes, slot and salt. A position has long, short, cash, gain cap, two entries, two signed funding snapshots, maturity and salt. A missing position is 104 zero bytes. The market hash is `H(37 ‖ vault ‖ market:80)`. The PERP-POS note value is cash plus gain cap, its owner is `H(21 ‖ leaseId)` and its note salt is `H(36 ‖ position:104)`.

[PropState](../../lean/Smashies/Protocol/PropAmm.lean) stores A, B, supply, peak NAV (`u128`), slot, buy and sell flow, curve digest and state salt. All other quantities are `u64`. Hash `38 ‖ state:128`. The curve digest hashes three `u64` parameters (anchor, impact, skew), the 32-byte regime table and 32-byte curve salt, with no prefix. Recompute the successor from the transition and next salt.

Each 96-byte [spending rule](../../lean/Smashies/Protocol/CovenantSpec.lean) contains a spending cap, lower and upper slots as `u64`, action mask and confidence cap as `u32`, then regime table and nonzero salt, 32 bytes each. Bits 1 through 16 authorize their respective actions. A missing side is all zero. Omit the entire extension if neither side has a covenant. A `prop-fill` fixture with one covenant is 5,377 bytes. The extension has no place in the proof relay. The current host predicate checks the covenant owner hash and rule. The [trace](../../lean/Smashies/Spliff/SpliffTrace.lean) schedules covenant owner `24 ‖ sk ‖ H(25 ‖ spec)` and rule `25 ‖ spec` messages in input order within `covenantBudget`. Other owner slots use `21 ‖ sk`. Create, cancel, paired crossing (7) and PropVault mint have zero slots, actions 8–10 and sponsored withdrawals have one, and the remaining layouts have two. The host checks both inputs even when their rule messages are outside the public budget.

With bit 30 clear, charge the entire input value. With bit 30 set, require output 1 to have the same asset and exactly the same owner key as the input, even for zero change. Charge `max(input.value − out1.value, 0)`. Each charged amount must fit its cap. When both inputs require recursive change, output 1 must cover the sum of their individual minimum balances. Bit 31 independently requires `amountOut = 0` and two shielded asset codes (0–7). The flags enter the existing specification commitment at mask offset 24. Setting either flag changes the owner key.

For a positive price, pad to `scheduled = active + 3 × remainingBudget` for the witness commitment, projection, Gram and fold. Each included rule adds three real SHA blocks and consumes one slot. For zero price, authorization precludes covenants and `scheduled = active`. The bound is 128. All remaining columns are zero, including the affine unit. The affine sum uses 128 masked terms. Message construction and routing checks can vary with the witness. **[Mechanized]** [SpliffSchedule](../../lean/Smashies/Spliff/SpliffSchedule.lean) gives `priced_schedule_independent` and `finished_trace_schedule`. [PlsUnitsAndDerived](../../lean/Smashies/Spliff/PlsUnitsAndDerived.lean) gives `priced_transfer_schedule_exact` for 112, 115 and 118 active columns at a fixed budget of 118. These results concern work counts.

An ordinary action-5 witness has 4,957 bytes. It binds an existing pool at context offset 80, its previous digest at 112 and successor digest at 144. Its old and new balance pairs use the `state` encoding below. The previous state must be initialized and both balances must remain positive. Add the sale to the input side, subtract the payout from the other side and require the new product to be at least the old product. Neither balance opening is part of the execution domain.

On action 7, `C_lot = H(34 ‖ qtyA:u64 ‖ qtyB:u64 ‖ right.note.salt:k)`. For an A sale the quantities are `sold,received`, reversed for a B sale. Both legs use the same secret right-dummy salt.

On actions 8–10, use `Terms.lower,Terms.upper` as the old state pair `x,y`. Encode `state(x,y) = H(35 ‖ x:u64 ‖ y:u64 ‖ vault:k)`. An all-zero old digest denotes initialization from `(0,0)`. The new digest always uses the hash. All old and new coordinates must fit `u64`.

| Action | Pair meaning | New pair |
|---|---|---|
| 8, initial | Reserve A, reserve B | `(sold, received)` funded from positive A and B notes |
| 8, swap | Reserve A, reserve B | `(x+sold, y−received)` on an A sale, `(x−received, y+sold)` on a B sale |
| 9 | YES supply, NO supply | `(x+sold, y+sold)` with `x = y` |
| 10 | YES supply, NO supply | Subtract `sold` from the winning side only, without underflow |

The [client memo](../../lean/Smashies/Protocol/Inbox.lean) is a separate 48-byte object with nonce at 0 (12 bytes), ciphertext at 12 (20 bytes) and tag at 32 (16 bytes). Associated data is ASCII `smashies/inbox/v1` followed by program, vault, recipient hash and origin, 32 bytes each.

## Proof frame

**[Mechanized]** [SpliffOpening](../../lean/Smashies/Spliff/SpliffOpening.lean) gives `Smashies.Spliff.Wire.wire_bounds` for the offsets and **40,520-byte** frame. `PlsUnitsAndDerived.splf_frame_kib_ratio_exact` gives 39.5703125 KiB. No statement or trailer is embedded. The relay JSON keeps envelope version 1.

| Start | End | Bytes | Field |
|---:|---:|---:|---|
| 0 | 8 | 8 | `53 50 4c 46 00 00 00 00` |
| 8 | 6,952 | 6,944 | `u1`, merged witness and mask commitment |
| 6,952 | 13,896 | 6,944 | `u2`, metadata commitment |
| 13,896 | 14,616 | 720 | 15 rounds of `a:Fp3 ‖ c:Fp3` |
| 14,616 | 14,664 | 48 | Two masked terminal values |
| 14,664 | 14,688 | 24 | Terminal mask correction |
| 14,688 | 21,632 | 6,944 | Folded columns, quotients and pads under `u3` |
| 21,632 | 22,208 | 576 | 12 outer rounds of `a:Fp3 ‖ c:Fp3` |
| 22,208 | 22,280 | 72 | Three masked row evaluations |
| 22,280 | 29,224 | 6,944 | Leaf commitment |
| 29,224 | 29,256 | 32 | Terminal challenge seed |
| 29,256 | 40,520 | 11,264 | 16 coefficient-order rings of 256 signed responses each |

Pack each root separately as 1,792 canonical residues below `q`. For element `i` in a field of width `w`, bit `j` goes to bit `(wi+j) mod 8` of byte `floor((wi+j)/8)` relative to the field start. Index bits from the least significant end. Use `w=31` for roots and `w=22` for responses. Subtract `2^22` from a decoded response if bit 21 is set. There are no residual padding bits. Require `max |z_i| ≤ 1,670,160` and `Σ z_i² ≤ 154,244,184,145,920` in the integers.

## Transcript

Let `S` and `P` be statement and proof bytes. Counters begin at zero. All tags are hexadecimal. See [Gram](../../lean/Smashies/Spliff/SpliffGram.lean), [prover](../../lean/Smashies/Spliff/SpliffProver.lean) and [opening](../../lean/Smashies/Spliff/SpliffOpening.lean).

1. Pack the 128 × 32,768 witness bits in column-major order, three bits per coefficient with the first most significant. Retain the final short group. The 1,398,102 coefficients enter 22 blocks of at most 64,000 digits each. Keep six blinding rings per block, even beyond the scheduled prefix. With `r = H(seed ‖ 00)`, commit successive layers with seeds `r ‖ 00`, `r ‖ 01`, `r ‖ 02`. Within each layer append `LE32(blockIndex)` to its seed. Expand each centered residue into eight balanced radix-15 digits. The layers produce 315,392, 71,680 and 28,672 digits from 22, 5 and 2 blocks. Append 1,536 mask digits and commit the 30,208 digits once with `r ‖ 03` to obtain `u1`. Compute `t = H(41 ‖ S ‖ P[0:6952])`.
2. Generate Bin1 from successive `H(t ‖ LE32(counter))`. Each pair of little-endian 64-bit words supplies two bit vectors X and D. Sum `popcount(X & v) − popcount(D & v)` over the column. Encode the upper Gram triangle, projections and routes as 41,280 + 98,304 + 6,144 = 145,728 digits. Commit three blocks with layer seed `H(seed ‖ 06)`. Commit their 43,008 digits once with `H(seed ‖ 07)` to obtain `u2`. Compute `h0 = H(42 ‖ t ‖ P[6952:13896])`. For 128 × 14 = 1,792 fold weights scan successive `H(43 ‖ h0 ‖ LE32(counter))`, discarding 255 and subtracting 127. The magnitude bound 16,256 fits four balanced radix-15 digits.
3. Start with claim zero and state `h0`. In each 48-byte round read constant `a` and quadratic `c` and recover `b = claim − 2a − c`. The endpoint at one is `claim − a`. Update the state with `H(44 ‖ state ‖ a ‖ c)`. Form `r` from the first three little-endian 64-bit words, each masked to 61 bits and reduced modulo `p`. Set `claim = a + r(b + rc)`. Require the final claim equal the product of the two masked terminal values plus the correction.
4. Encode the 14 folded columns in column order using four digits per entry. Append three digits per Euclidean quotient for the 256 entries of `Y u` divided by `q` and for the Gram claim divided by `p`. Append 36 cubic pads from `H(seed ‖ 08 ‖ LE32(i))`, 48 digits each. Commit all 1,837,507 digits in successive groups of 29, 7, 2 and 1 blocks as in step 1 with `r = H(seed ‖ 09)` and no appended bank. Write the result as `u3` after the first sumcheck terminal. [Stage 1](../../lean/Smashies/Guest/SpliffVerifierAsm.lean) checks both sumchecks in its initial call.
5. Use `TAG_FS_U3 = 0x48` to initialize the outer state with `H(48 ‖ S ‖ P[0:21632])`. Extract the cubic challenge β as in step 3. Batch triples by `B(x,y,m) = x + β(y + βm)`. Begin with the batch of the first terminal. Replay 12 rounds as in step 3. With first challenges r and outer challenges t, require the resulting claim to equal the batch at byte 22,208 times `∏ (rᵢ tᵢ + (1−rᵢ)(1−tᵢ))` for i from 0 to 11.
6. Compute `h = H(45 ‖ S ‖ P[0:22280])`. For j from 0 to 7 take e as the first terminal x or y according to j mod 2. The target is `(u1[h[j]] + u2[h[8+j]] + u3[h[16+j]] + e[0] + 15e[1] + 225e[2] + readLE32(h,4j)) mod q`. Index unpacked roots by word.
7. The producer concatenates the folded commitment input, metadata, bank and packed witness. It combines 4,096-digit columns with ternary weights from `h ‖ 00` and blinds the final six rings. For all 16 rings use `R(v) = Σ 15ⁱ vᵢ` in the transformed basis. The producer inverse-transforms the difference between the eight constant slot polynomials and R, adding eight balanced digits per coefficient before committing the leaf.
8. Expand `H(challenge_seed32 ‖ 00 ‖ LE32(counter))` for up to 16 blocks. Each byte pair supplies a position and a sign. Keep the first occurrence of each position, choosing +1 for an even second byte and −1 for odd. Require 23 distinct positions. Transform the challenge and decoded response to ĉ and ẑ.
9. Recover `T = A_leaf × ẑ − ĉ × leaf0` by slot products. For every i from 0 to 255 recover `D[i] = R(ẑ)[i] − ĉ[i] × target[floor(i/32)] mod q`. Starting from 32 zero bytes, update `acc = H(acc ‖ encodePLS(rows))` for rows 0, 1–2, 3–4 and 5–6 of T in that order. Require the transmitted seed to equal `H(46 ‖ S ‖ P[0:29224] ‖ acc ‖ encodePLS(D))`. The projection occupies 1,024 bytes in this hash. All residues in these hash inputs are little-endian u32.

The [producer](../../lean/Smashies/Spliff/SpliffProver.lean) contracts the final three coordinates of the first challenge vector, leaving three masked tables on the 12-dimensional Boolean cube. Each transmitted value is a full 4,096-coordinate multilinear evaluation over `Fp3`. For table F and outer point t it equals `Σᵢ F[i] ∏ⱼ (bitⱼ(i) ? tⱼ : 1−tⱼ)`, using low bits first. The 12-round outer tie sumcheck replays the batched identity. [OuterEvaluation](../../lean/Smashies/Spliff/OuterEvaluation.lean) bounds agreement for two tables fixed before sampling.

**[Open]** The post-round values are three masked combinations. The verifier still needs an opening that authenticates them against the original digit columns, the block equations and the public routing constraints. The ring projection checks a corrected leaf. It does not authenticate an arbitrary cubic-field multilinear claim.

The producer samples a fresh Level-9 mask on each rejection. The verifier checks the public transcript. See [the core theorem premises](AUDIT_AND_PROOFS.md#imported-results) before interpreting these checks as a private witness.

## Key and cone artifacts

[SpliffKeys](../../lean/Smashies/Spliff/SpliffKeys.lean) emits `spliff_vk.bin` as `A_blk ‖ A_leaf`, raw partial-NTT `u32` words in row, column, slot, coefficient order. The first matrix has `7 × 256 × 256` words (1,835,008 bytes). The second starts at 1,835,008 and has `7 × 16 × 256` words (114,688 bytes). The total is 1,949,696 bytes. Independently for each matrix concatenate digests `H(ASCII("Smashies/SPLIFF/" + name) ‖ LE32(counter))` with `name` equal to `A_blk` or `A_leaf`. Consume eight little-endian words per digest, discard values ≥ `2q` and reduce the rest modulo `q`. Stop at the exact count. The Lean expansion allows at most one digest per required word and fails on exhaustion.

[SpliffCone](../../lean/Smashies/Spliff/SpliffCone.lean) encodes every `.smsh` with the eight bytes `53 4d 53 48 00 00 00 80`. These are ASCII `SMSH`, a reserved zero `u16` and the `u16` row count 32,768. The next 131,076 bytes are 32,769 little-endian `u32` offsets from the start of the payload. Offset zero is 131,084. Offset 32,768 equals the file length. Consecutive offsets differ by exactly `1 + 3 × count` for the corresponding row.

Record `i` starts with `count:u8` and has `count` pairs `(wire:u16, scale:i8)`. A zero count means `V[i] = W[i]`. Otherwise sum signed terms. Wires below 32,768 name `W`. Wire `32768+j` names `V[j]` with `j < i`. Wire 65,535 denotes one on active columns. The public schedule sets W, V and this affine constant to zero on all remaining columns. Action 5 omits the sixteen right-dummy path messages and includes old and new reserve messages before its domain, using 72 active columns. The Lean scope check allows scales −4, −2, −1 and 1 with total absolute weight at most 14 per row. In the kernel the first 256 bits input the SHA chaining state, the next 512 input sixteen message words. Use least significant bit first inside each big-endian SHA word.

**[Mechanized]** `PlsUnitsAndDerived.cone_encoded_size` counts one byte per row and three per signed term after the header and index. The source guard counts 8,113 identity rows and 117,310 signed terms in the reference DAG. Given those dimensions, `cone_binary_bytes_exact` proves the length `8 + 4 × 32769 + 32768 + 3 × 117310 = 515782` bytes. Use the [CLI](KEEPER_AND_VENUES.md#local-cli-rehearsal) to reproduce the executable artifacts. Hash the raw payload, excluding the account header.

| Artifact | SHA-256 digest or root value |
|---|---|
| `kernel.smsh` | `2e46a65a7e2f3ec57f145f0711acf68e9a23d21bffc5b910592e746ca3d0e70e` |
| `spliff_vk.bin`, matrix dimensions above | `4a46f11ae9effe6a02e05d62f1211aa05b967672ab3cb4ec7b66b76f720adbea` |
| Empty root `E16` (value itself) | `309e4f1b96a167dc2ea99bc6e6b9fbd7bd58d800c683ead54e43f841ca951047` |

## Program accounts

All discriminators below are eight literal ASCII bytes at offset 0. Integer fields are `u64` unless marked otherwise. Derive PDAs under the program ID with the seeds in the listed order and the canonical bump. Seed strings are exact ASCII.

### Vault, order and spent records

| Account | Offset | Type and purpose |
|---|---:|---|
| Vault, `SPLFVLT1`, 4,488 B | 8, 40, 72 | `k` each, authority, feed ID, reserve A |
| | 104, 136 | `k` current root, `u64` packed epoch and active count |
| | 144, 152 | Aggregate external liabilities A and B |
| | 160, 192, 224 | `k` each, mint A, mint B, reserve B |
| | 256, 288 | `k` each, pool and market keys |
| | 320, 352 | `k` each, perp and first PropVault keys |
| | 384, 385 | `u8` decimals for A and B. Five alignment bytes follow the selector at 386 |
| | 386 | `V_TACHYON:u8` fixed at initialization. 0 selects permanent records, 1 selects [sharded settlement](#sharded-nullifier-settlement) |
| | 392 | 2,048 B frontier. Child `j` of level `i` starts at `392 + 32(4i+j)` |
| | 2,440 | 64 roots × 32 B. Pair cursor `(activeLeafCount / 2) mod 64` |
| Archived root, `SPLFEPC1`, 80 B | 8, 40, 48 | Vault key, `u64` epoch, 32-byte final root |
| Order, `SPLFORD1`, 256 B | 8 | Status 1 active, 2 filled, 3 cancelled |
| | 16, 48 | `k` each, vault, order ID |
| | 80, 112 | `k` each, policy and escrow commitments |
| | 144, 152 | Generation and last execution slot |
| | 160 | Cancellation authority digest at 160, refund commitments at 192 and 224 for opt-in orders |
| Nullifier, `SPLFSPNT`, 48 B | 8, 16 | Spent word, then `k` nullifier. Seeds `["spent", vault, nf]` |
| Shard, `SPLFTCH1`, 120 B | 8, 40, 41 | Vault key, prefix `u8`, depth `u8` in 1–24. Reserved zeros at `[42,48)` |
| | 48, 56, 88 | Window `u64`, `activeRoot:k`, `unionRoot:k`. Seeds `["smash-tc", vault, prefix:u8]` |
| Pool, `SPLFAMM1`, 72 B | 8, 40 | `k` each, vault and state commitment |
| Market, `SPLFOUT1`, 96 B | 8, 40 | `k` each, vault and state commitment |
| | 72, 80, 88 | Strike, end and winner |
| Perpetual market, `SPLFPRP1`, 72 or 128 B | 8, 40 | Vault and state commitment. The salted format ends at 72 |
| [Public format](#public-perpetual-markets) only | 72, 80, 88, 96 | `P_PUBLIC = 1` as a u64, total cash, reserved cash, LP supply |
| | 104, 112, 120 | Long and short cumulative funding (`i64` each), last slot |
| Lease, `SPLFLSE1`, 184 B | 8, 40, 72, 104, 136 | Vault, market, lease ID, position commitment, beneficiary key |
| | 168, 176 | Maturity, status (1 active, 2 settled) |
| PropVault, `SPLFPRM1`, 128 B | 8, 40 | Vault and state commitment |
| | 72, 80, 88, 96 | Fairness and drawdown bps, stale centibps per second, matcher digest `k` |

The reserve authority derives from `["smash-va", vault]`. The [custody checks](../../lean/Smashies/Guest/Custody.lean) use classic SPL Token. The mint spans 82 bytes with decimals at 44, initialization at 45 and freeze option at 46. A 165-byte token account has mint at 0, authority at 32, amount at 64, delegate option at 72, state at 108, native option at 109 and close option at 129. A checked transfer snapshots both balances, invokes SPL and verifies the exact debit and credit.

### Keeper registry and escrow

[Keeper records](../../lean/Smashies/Guest/Layout.lean) are program-owned. Amounts use six-decimal base units of the classic SPL `$DREGG` mint `XkeTXo1125vz5H9svJpGiw4JvLbN8VmMu9cmMvspump`.

| Account | Offset | Field |
|---|---:|---|
| KeeperNode, `SPLFKPR1`, 224 B | 8, 40 | Operator and bond token account, `k` each |
| | 72, 80, 88, 96 | Bonded amount, minimum park, minimum bounty rate, platform ID |
| | 104 | Measurement, 48 B |
| | 152, 184 | Attestation binding and endpoint descriptor digest, `k` each |
| | 216 | Status (1 active, 2 retired) |
| DreggKeeperLease, `SPLFDRG1`, 208 B | 8, 40, 72, 104 | Owner, keeper node, escrow token account and target, `k` each |
| | 136 | SHA-256 of the 3,088-byte sealed delivery, `k` |
| | 168, 176, 184, 192 | Parked principal, remaining bounty, rate per step and last progress |
| | 200 | Status (1 active, 2 closed) |

The escrow authority PDA uses `["smash-dr", recordKey]` with the node key for a bond or the lease key for a job. At offset 152 store `K_BINDING = H(3C ‖ platform:u64 ‖ measurement:48 ‖ stealthAddress:2096)`. The signed 64-byte report field is `K_BINDING ‖ freshChallenge:k`. The platform occupies eight little-endian bytes (1 SEV-SNP, 2 Nitro, 3 TDX). The guest checks platform range and nonzero fields. The [three client verifiers](TEE_ATTESTATION.md#hardware-profiles) authenticate the quote, certificate path, freshness and expected measurement off chain.

### Epoch rollover and lookup

Read `word` at vault offset 136. The active count is `word & 0x3ffffffff` and the epoch is `word >> 34`. Use opcode `IX_ROLLOVER_TREE = 26` with no payload and ordered accounts `[payer+*, vault+, epochRootPda+, Sys]`. The payer can be any signer. Derive the PDA from `["smash-ep", vault, LE64(epoch)]`. Require a full tree and a successor epoch. Seal the old root, advance the epoch, reset the active count and frontier, clear the history and install the empty root in its first slot. The low 34 bits admit the full count 2³².

With room for a trailing account, a receipt can use an active history root or a sealed earlier epoch. The external router already occupies all 16 accounts and requires an active anchor. Append the read-only epoch record **last**, after any oracle. The fallback in [Roots.anchor](../../lean/Smashies/Guest/Roots.lean) checks program ownership, exact size, discriminator, read-only status, matching vault, earlier epoch and root equality. A paired cross has a single optional trailing record shared by both receipts.

**[Mechanized]** [EpochRollover](../../lean/Smashies/Protocol/EpochRollover.lean) gives `epoch_root_layout_exact`, `pack_unpack_roundtrip`, `packed_rollover_step_exact` and `rollover_handler_wired_in_program`. `epoch_root_irreversible_across_life` assumes `WritesOnly`. `forest_capacity_u30` explicitly checks refusal at the top epoch.

### Additional model encodings

These records have separate consumers. The 112-byte model header differs from the 120-byte on-chain shard above. Keep them out of the proof pages.

| Model | Ordered fields | Bytes |
|---|---|---:|
| `BlindRendezvous.ReadyCrossTicket` | `orderId:k ‖ side:u8 ‖ blindLotTag32:k ‖ readyReceiptKey:k ‖ expirySlot:u64 ‖ arrivalSeq:u64` | 113 |
| `Tachyon.FourWordL1State` | `windowIdx:LE32bytes ‖ activeDepth:LE16bytes ‖ activeRoot:k ‖ materializedUnionRoot:k` | 112 |
| `CancelAndUnwind.EscapeShell` | `"SPLFEXT1" ‖ vault:k ‖ venue:k ‖ stateCommit:k ‖ requesterCommit:k ‖ ticketId:u64 ‖ requestedSlot:u64 ‖ deadlineSlot:u64 ‖ zero:16` | 176 |

**[Mechanized]** [CrossVenueAndDiscovery](../../lean/Smashies/Protocol/CrossVenueAndDiscovery.lean) gives `ticket_fields_spec` and `header_exact`. [CancelAndUnwind](../../lean/Smashies/Protocol/CancelAndUnwind.lean) gives `escape_shell_roundtrip` and `decodeEscapeShell_rejects_wrong_length`. The discovery tag is `H(3D ‖ vault:k ‖ priceE6:u64 ‖ slot:u64 ‖ qtyA:u64 ‖ qtyB:u64 ‖ secret:k)`.

### SpliffVkPda, SmshPda and proof scratch

[SpliffPages](../../lean/Smashies/Guest/SpliffPages.lean) uses a shared page format. Only kinds 1 and 2 use seeds `["spl-page", payer, kind:u8]`. Offset 0 is `SPLFPAG1`. Offset 8 holds the uploader key. Offset 40 is total payload bytes (`u32`), 44 is next write offset (`u32`), 48 is kind, 56 is seal state and 64 is the SHA-256 payload digest. Payload starts at 96.

| Kind | Payload bytes | Account bytes | Tail |
|---:|---:|---:|---|
| 1, `SpliffVkPda` | 1,949,696 | 1,949,792 | None |
| 2, `SmshPda` | 515,782 for the kernel, 163,852–1,540,108 in general | Payload + 96 | None |
| 3, proof scratch | 40,520 | 42,664 | 2,048 workspace bytes at 40,616 |

The workspace occupies account bytes `[40616,42664)` with `WORKSPACE_LEN = 2048`. Relative to its start, the chained SHA-256 digest begins at 0, the 15 first-round challenges at 32, the linear challenge at 392 and the 12 outer challenges at 416. Stage 1 starts with 32 zero bytes. Each continuation computes its own 6,168-byte folded operator in the heap and hashes the previous digest followed by those bytes. Stage 2 copies the final diagnostic to the receipt and resets the digest for T. It recovers at most 2,048 bytes of T per transaction in the heap. Retain scratch through settlement or abort.

For kinds 1 and 2 a first write at offset zero creates a 10,240-byte account. Later writes can grow it by at most 10,240 bytes per instruction. For kind 3 first use the System Program to create a fresh signer account at the exact full size with the Smashies program as owner. Require a zero discriminator. The new account signs the first write with the payer. Never send empty growth writes. All uploads are contiguous and keep the same kind, payer and total. Seal checks completeness and hashes the declared payload. For ordinary seals of kinds 1 and 2 it compares the digest with read-only constants. Page state 0 means filling, 1 sealed and 2 linked to a receipt. The mapped-data cap per account is 2,097,152 bytes.

**[Mechanized]** `SpliffPages.page_bounds` and `PlsUnitsAndDerived.staged_verification_scratch_and_v1_packet_plan_exact` cover the executable layout. [CompactScratch](../../lean/Smashies/Guest/CompactScratch.lean) gives the rent calculation `(42,664 + 128) × 6,960 = 297,832,320` lamports, about 0.2978 SOL. `compact_scratch_rent_strictly_below_0_30_sol` proves the total for `96 + 40,520 + 2,048 = 42,664` bytes is below 0.30 SOL. Settlement or abort refunds scratch. Quote receipt rent, nullifier storage and fees separately.

### Receipt

`SPLFRCP1` occupies **496 bytes**. Seeds are `["spl-rcpt", payer, proofScratchKey]`. Do not confuse a receipt status with the identically numbered order status or page seal state.

| Offset | Length | Contents |
|---:|---:|---|
| 8 | 8 | Verification state |
| 16 | 32 | Proof scratch key |
| 48 | 32 | SHA-256 of the statement |
| 80 | 288 | Statement |
| 368 | 32 | Final outer round transcript digest |
| 400 | 24 | Final outer claim, one `Fp3` |
| 424 | 32 | Proof hash |
| 456 | 8 | Stage 1 descending exclusive row cursor, then completed Stage 2 rank rows |
| 464 | 32 | `RC_LINEAR` holds the cone digest during Stage 1 and the chain digest of the folded operators at Stage 2 |

[SpliffVerifierAsm](../../lean/Smashies/Guest/SpliffVerifierAsm.lean) sets status 0 and cursor 32,768 after the round checks, storing the statement and its digest, final transcript, claim, scratch key and proof hash. The page changes to state 2. The kernel uses eight reverse scans of 4,096 rows. A registered matcher uses 32 scans of 1,024 rows to bound the work for dense programs. Both read row addresses from the sealed payload. The guest accumulates 256 committed coefficients plus a bias, folding a separate 128-term virtual polynomial into the bias. Cursor zero advances the receipt to status 1. Stage 2 saves that digest, validates roots and response bounds, and rebuilds transient operands from the sealed proof. Four calls advance the rank cursor to 1, 3, 5 and 7. Only the final hash check sets status 2. The diagnostic alone cannot authenticate the prover’s fully substituted adjoint. The [browser verifier](../../web/src/smashies-prover.js) checks a file without Solana account state.

### Pyth and Clock

At an oracle check, the guest requires `s ≤ Clock.slot ≤ s + 20` and matching price and confidence. The guest checks a 134-byte PriceUpdateV2 owned by `rec5EKMGg6MxZYaMdyBfgwp4d5rB9T1VQH5pJv5LtFJ`. The `u64` discriminator at 0 is `14840625886530892066`. Verification level at 40 must be 1. Match the 32-byte feed at 41 against the vault. Price `i64` is at 73, confidence `u64` at 81, exponent `i32` at 89 and publish time `i64` at 93. Clock slot and Unix time begin at 0 and 32 in the Clock buffer.

Require positive price, raw confidence at most `floor(rawPrice / 100)` and age in [0,30] seconds. For exponent −6 copy price and confidence. For −8 set `priceE6 = floor(rawPrice / 100)` and `confE6 = ceil((rawConf + rawPrice mod 100) / 100)`. Other exponents fail. Require `priceE6 > confE6`. This normalization accounts for discarded fractional price units. The policy can impose tighter bounds.

## Instructions

The [dispatcher](../../lean/Smashies/Guest/Program.lean) accepts one-byte opcodes 1–35. It rejects 0 and values above 35. Function slot 0 is the program entry. The discriminator belongs to account data. The instruction payload begins immediately after its opcode. The guest accepts at most 16 instruction accounts and rejects duplicate account records. In the following tables `+` denotes writable, `*` denotes signer. `U` is the payer, `S` proof scratch, `R` receipt, `C` cone, `K` verification key and `Sys` the System Program. Account order is the order of instruction indices, independent of sorted message keys.

| Opcode (decimal) | Data after opcode | Accounts in order | Effect |
|---:|---|---|---|
| 1 · `IX_INIT_VAULT` | `feedId:k` or `feedId:k ‖ 01` | U+*, vault+*, authority, mint A, reserve A, mint B, reserve B | Store both mint decimals (each ≤ 18, gap ≤ 12) and a nonzero feed ID. The optional byte selects shards |
| 2 | `kind:u8, offset:u32, total:u32, bytes` | U+*, page+, Sys | Write a nonempty consecutive slice. Page also signs the first kind-3 write |
| 3 | Empty | U+*, page+ | Seal one full page |
| 3 | `01` | U+*, page+ | Validate 512 rows of a custom cone, repeat for all 64 batches |
| 4 | Empty | U+*, page+, then R+ if page state is 2 | Close and refund to uploader |
| 5 | Statement, 288 B | U+*, S+, C, R+, Sys | `VerifyStage1`, create intermediate receipt |
| 5 | Empty | U+*, S+, C, R+ | Resume Stage 1, no System Program account |
| 6 | Empty | U+*, S+, K, R+ | `VerifyStage2`, terminal verification |

For an action-15 or action-16 start with a nonzero `policyCommit`, insert the read-only registered PropVault immediately after R. Check the digest against the configuration and custom cone page. For a preallocated receipt R also signs the start and Sys is omitted. Continuations keep their ordinary account order. Custom matchers can choose every row arity independently. Each seal call checks the header and endpoints, bounds each read, checks the next 512 row boundaries and validates their terms. The first eight bytes of the digest field hold the row cursor until the final call hashes the entire payload, including the index. Weights belong to {−4, −2, −1, 1} with row absolute sum at most 14. Verify the same bytes with `smashc verify FILE.smsh --sha256 HEX` before signing. A pin authenticates the artifact subject to SHA-256 binding.

### Settlement dispatch

For actions 1–15 the default settlement opcode is `6 + action`. Action 16 uses 33. Instruction 26 [archives the note tree](#epoch-rollover-and-lookup), 31–32 manage shards, 34 initializes public perps and 35 wraps burns. [Optional instructions](#optional-order-and-exit-instructions) use 27–30 with action codes 5, 6 and 15. Byte 5 of the statement is the action. Verification opcodes 5 and 6 are distinct from fill and cancel action codes 5 and 6.

| Action | Opcode (decimal) | Relation |
|---:|---:|---|
| 1 | 7 | Shielded deposit |
| 2 | 8 | Zero-delta transfer |
| 3 | 9 | Shielded withdrawal |
| 4 | 10 | Create order |
| 5 | 11 | Fill order |
| 6 | 12 | Cancel order |
| 7 | 13 | CrossMiniPair |
| 8 | 14 | AMM swap |
| 9 | 15 | Partition mint |
| 10 | 16 | Partition redeem |
| 11 | 17 | PERP-LP mint for A or redeem PERP-LP |
| 12 | 18 | Open PERP-POS |
| 13 | 19 | Close (0) or heartbeat (1) |
| 14 | 20 | Expire after maturity |
| 15 | 21 | PropVault liquidity (0) or fill (1) |
| 16 | 33 | `ACT_CROSS_MINI_PROP`, complete fill (0) or DCA continuation (128) |

### Public keeper instructions

These [handlers](../../lean/Smashies/Guest/DreggLease.lean) run separately from settlement. Each length includes the opcode. Fields shown after the opcode are concatenated without padding. Use the signer’s own token account for `wallet`. The final three accounts `mint, authority, token` are the fixed mint, record PDA and classic SPL Token program.

| Opcode | Total B | Data after opcode | Ordered accounts |
|---:|---:|---|---|
| 22 register | 146 | `00 ‖ bond:u64 ‖ minPark:u64 ‖ minBounty:u64 ‖ platform:u64 ‖ measurement:48 ‖ binding:k ‖ endpointDigest:k` | operator+*, node+*, wallet+, bondAccount+, mint, authority, token |
| 22 retire | 2 | `01` | operator+*, node+, wallet+, bondAccount+, mint, authority, token |
| 23 open | 57 | `principal:u64 ‖ bountyPool:u64 ‖ rate:u64 ‖ jobDigest:k` | owner+*, node, lease+*, target, wallet+, escrow+, mint, authority, token |
| 24 claim | 1 | Empty | operator+*, node, lease+, target, wallet+, escrow+, mint, authority, token |
| 25 close | 1 | Empty | owner+*, lease+, wallet+, escrow+, mint, authority, token |

Register and open require a fresh signing record and empty bond or escrow token account. The minimum bond is 1,000,000,000 base units and `minPark` must be positive. Open requires an active node and target. Progress counts order generation increases (cancelled orders fail) or a single step for increased perp maturity or settlement. Claims debit only the bounty. Retirement blocks new leases. Close refunds principal and unused bounty without the node or target. See [keeper operations](KEEPER_AND_VENUES.md#park-to-rent-keeper-leases).

### Settlement payloads and account order

The [cash handlers](../../lean/Smashies/Guest/Roots.lean), [order handlers](../../lean/Smashies/Guest/Mini.lean) and [venue handlers](../../lean/Smashies/Guest/Venues.lean) use the following layouts. Let `V` be the vault, `N0,N1` the two nullifier accounts for the selected mode, `O` the order, `F` the Pyth account and `X` the pool or market. Define the seven-account prefix `P = [U+*, V+, R+, S+, N0+, N1+, Sys]`. A fresh signer account is program-owned, writable, preallocated to its exact size and has a zero discriminator.

| Opcode | Payload after opcode | Ordered accounts |
|---|---|---|
| 7, 9 | Empty | U+*, V+, R+, userToken+, reserve+, mint, authority, tokenProgram, S+, N0+, N1+, Sys |
| 9, sponsored | `relayerFee:u64` | U+*, V+, R+, recipientAta+, reserve+, mint, authority, tokenProgram, S+, N0+, N1+, Sys, relayerFeeAta+ |
| 8 | Empty | P |
| 10 | Empty or `auth:k ‖ refund0:k ‖ refund1:k` | P, O+* (fresh) |
| 11 | `newState:k` | P, O+, F, X+ (existing registered pool) |
| 12 | Empty | P, O+ |
| 13 | `C_lot:k`, nonzero | P, O+, F, U2+*, R2+, S2+, N20+, N21+, O2+ |
| 14 | `newState:k` | P, X+ (signer on first use) |
| 15 | `newState:k` followed on first use by `strike:u64, endSlot:u64` | P, X+ (signer on first use) |
| 16 | `newState:k` | P, X+, F |
| 17 | `newState:k` | P, X+ (signer on first use), F |
| 18 | `newState:k ‖ beneficiary:k ‖ nextMaturity:u64` | P, X+, F, lease+* |
| 19, 20 | `newState:k ‖ nextMaturity:u64` | P, X+, F, lease+ |
| 21 | `newState:k` then `config:56` only on first use | P, X+ (signer on first use), F |
| 27 · `IX_FILL_EXTERNAL_DEX` | `quote:40 ‖ lotSalt:k ‖ routerData` | P, O+, F, sellReserve+, buyReserve+, authority, tokenProgram, sellDestination+, buyInventory+, router |
| 28 · `IX_DELEGATED_CANCEL` | `capability:k` | P, O+ |
| 29 · `IX_REQUEST_EXIT` | `newState:k` | U+*, V+, R+, S+, X, F, ticket+, Sys |
| 30 · `IX_FORCE_EXIT` | `newState:k ‖ originalAge:u64` | P, X+, ticket |
| 33 · `IX_CROSS_MINI_PROP` | `nextProp:k` | P, O+, F, X+ (registered PropVault) |

On a 128-byte market append the [48-byte aggregate suffix](#public-perpetual-markets) to each payload for 17–20. For actions 2, 3, 4, 6, 8 and 9 append F read-only when `priceE6` is nonzero. A priced covenant spend requires a live observation. Other account lists above already include F where required. The [perp handler](../../lean/Smashies/Guest/PerpGuest.lean) expects next maturity equal to the statement slot plus 60 on open or heartbeat and zero for a terminal payout. The configuration is `fairness:u64 ‖ drawdown:u64 ‖ stale:u64 ‖ matcherDigest:k`. Initialization uses the standard cone. Subsequent action-15 statements use the configured digest, zero for standard.

For the domain `H(programId ‖ vault ‖ context)` use the following context bytes, without a length or tag.

| Opcodes | Context |
|---|---|
| 7, 9 (one byte) | Payer key |
| 9 (`ixLen = 9`) | `recipientAta:k ‖ relayerFeeAta:k ‖ relayerFee:u64` |
| 8 | Empty |
| 10 | New order account key, then the optional 96-byte refund binding |
| 11 | `orderId:k ‖ escrow:k ‖ generation:u64 ‖ lastSlot:u64 ‖ poolKey:k ‖ oldState:k ‖ newState:k` |
| 12 | `orderId:k ‖ escrow:k ‖ generation:u64 ‖ lastSlot:u64` |
| 13 | Each side’s order context followed by the same `C_lot:k` |
| 14–16 | `venueKey:k ‖ oldState:k ‖ newState:k ‖ winner:u64`, zero winner for pool |
| 17 | `venueKey:k ‖ oldState:k ‖ newState:k` |
| 18–20 | Same 96-byte prefix as 17, then `leaseId:k ‖ oldPositionCM:k ‖ beneficiary:k ‖ oldMaturity:u64 ‖ nextMaturity:u64` |
| 21, 29, 30 | Same 96-byte prefix as 17, then `config:56 ‖ ageSeconds:u64` |
| 33 | `orderId:k ‖ orderPolicy:k ‖ escrow:k ‖ generation:u64 ‖ lastSlot:u64`, followed by the 160-byte context of 21 |

### Venue registration and LP shares

Each 89-byte opcode-21 registration requires a fresh, signing, program-owned 128-byte account. It stores the vault key, state commitment and immutable 56-byte charter. The first registration populates `V_PROP`. Additional registrations leave that pointer alone and require an explicit nonzero program digest. Only the first may select the built-in program implicitly with a zero digest. Use a 33-byte opcode-21 instruction for existing venues. The guest checks the selected account type, vault binding, live state and statement digest for settlement, order crossing and both exit instructions. The statement domain commits to the selected account key and charter. A ticket also stores the exact venue key and state.

For an explicit digest, use `H(programId ‖ vaultKey ‖ venueKey)` as the note domain for action-15 LP mint output 0 and burn input 0, including the burn nullifier. This uses the venue key even if two venues select identical program bytes. Cash, dummy inputs and implicit default shares keep `H(programId ‖ vaultKey)`. Explicitly scoped shares redeem directly at their venue. Ordinary transfers do not carry a venue key. Existing unscoped shares of an explicitly pinned venue need redemption before switching to this rule.

### MiniSmashie to PropVault

For `IX_CROSS_MINI_PROP = 33` send a 33-byte instruction and one action-16 receipt. Context offsets 0–111 copy the live order starting at `O_ID`. The PropVault key, old and new commitments start at 112, 144 and 176. The 56-byte charter starts at 208 and the oracle age at 264. The order policy at context offset 32 binds the maker. Statement offset 200 binds the registered matcher digest, zero for the standard cone. Both mints must have equal decimals.

[Venues.crossMiniProp](../../lean/Smashies/Guest/Venues.lean) checks the active order, registered venue, matcher, distinct nonzero commitments, asset A or B, branch, live observation and 272-byte context. Settlement advances the venue and order atomically. Branch 128 keeps `cm1` as the next escrow. The [private predicate](../../lean/Smashies/Spliff/SpliffWitness.lean) checks maker terms, destination, quote and risk rules against the same quantities. A receipt alone cannot establish those private checks.

### Public perpetual markets

Send the single byte `IX_INIT_SERVERLESS_PERP = 34` with `[U+*, V+, X+*]` while the vault has no registered perp. Supply a fresh 128-byte market. [PerpGuest](../../lean/Smashies/Guest/PerpGuest.lean) registers its key, sets mode 1 and writes six zero words. The genesis commitment at 40 is `H(37 ‖ vault:k ‖ zero:80)`. The salted 72-byte market initializes through opcode 17. Neither path changes modes later.

For 17, 18, 19 and 20 append all six successor words in account order from `[80,128)`. Total instruction lengths including opcode become **81, 121, 89 and 89 bytes**, respectively. The guest checks `reserved ≤ total` on both states, requires a nondecreasing slot equal to the statement slot in the successor, and recomputes both `H(37 ‖ vault:k ‖ aggregates:48 ‖ zero:32)` digests with `sol_sha256`. The lease fields stay in their ordinary positions. Anyone can reconstruct the market opening. Position data and note paths remain necessary.

### Sharded nullifier settlement

The [vault initializer](../../lean/Smashies/Guest/Roots.lean) fixes byte 386 for the life of the vault. With the 33-byte instruction the value is 0 and each burn creates a permanent `SPLFSPNT` PDA. The 34-byte instruction ending in `01` selects mode 1. It requires [opcode 35](../../lean/Smashies/Guest/Tachyon.lean) for every burn. Each of 256 prefixes `nf[0]` has its own `SPLFTCH1` PDA. After shard creation each spend adds **0 lamports (0.0000 SOL)** of permanent nullifier rent. Fees, initial shard funding and path delivery remain separate.

| Opcode | Data after opcode | Ordered accounts | Effect |
|---|---|---|---|
| 31 · `IX_INIT_TACHYON_SHARD` | `prefix:u8 ‖ depth:u8` | U+*, V, shard+, Sys | Set window 0 and both roots to the padded sentinel gap |
| 32 · `IX_ROLLOVER_TACHYON_SHARD` | Empty | U*, V, shard+ | Increment the window without overflow, reset only the active root |
| 35 · `IX_TACHYON_BURN_AND_SETTLE` | `innerLen:u16 ‖ inner ‖ openings` | Inner account list with writable shards in nullifier slots | Split both roots and execute the inner instruction atomically |

Include the inner opcode in `innerLen`. Allowed opcodes are 7–21, 27, 28, 30 and 33. Supply an active opening followed by a union opening for each nullifier in statement order, including dummies. Opcode 13 takes both pairs in receipt order. Replace accounts 9 and 10 for 7 or 9, otherwise 4 and 5, plus 12 and 13 for the second pair on 13. For a repeated prefix leave a distinct unused account in its slot. The guest reuses the first shard and the next opening must match the updated root.

Each opening is `lo:LE33 ‖ hi:LE33 ‖ count:u8 ‖ count × (dir:u8 ‖ sibling:k)`. Require `lo < x = LE_integer(nf) + 1 < hi ≤ 2²⁵⁶ + 1`. Hash the old gap as `g(lo,hi) = H(3A ‖ lo ‖ hi)` and its replacement as `parent(g(lo,x),g(x,hi))`, where `parent(L,R) = H(3A ‖ 01 ‖ L ‖ R)`. Walk both hashes bottom up. Direction 0 places the current node on the left, 1 on the right. Above these steps apply `depth` implicit right siblings starting at `H(3A)` and pairing each blank with itself for the next level. Omit those siblings from the wire.

The guest uses `sol_sha256` to match the old roots and write both successors in place. The union includes the current window, so rollover accepts no replacement root and needs no trusted merge. A failed settlement rolls back both updates. Check the entire signed packet against 4,096 bytes as paths grow.

### Optional order and exit instructions

These instructions reuse the existing statements and 40,520-byte proofs. Use the appropriate settlement accounts and context.

- **Create and cancel.** For the 128-byte creation context append three nonzero digests to the order ID. Set `auth = H(TAG_CANCEL_PK ‖ capability ‖ orderId)` with tag `0x32`. The 112-byte delegated cancellation context appends `auth` to the ordinary 80-byte live order prefix. Opcode 28 checks the supplied capability and both pinned refund commitments. The private check requires the original asset and whole remaining balance at `terms.inbox`, with a zero second output. Ordinary cancellation uses opcode 12.
- **External fill.** The 184-byte context appends `router:k ‖ C_lot:k ‖ quote:40` to the live order prefix. Encode the quote as `"SPLFDEX1" ‖ sold:u64 ‖ received:u64 ‖ expiry:u64 ‖ decA:u8 ‖ decB:u8 ‖ zero:6`. The public instruction reveals the raw amounts and lot salt. Use the right dummy salt, a nonempty router payload and exactly 16 accounts. The private trace hashes the lot in place of the two pool messages. For an A sale scale sold by `10^max(decB−decA,0)` and received by `10^max(decA−decB,0)` before the slippage check. Swap these scales for a B sale. Both decimals must be at most 18 with a gap at most 12. The guest checks both reserve balances around the CPI and demands the exact debit and credit.
- **PropVault exit.** Start with a ready action-15 LP redemption, asset 7, branch 0. Opcode 29 verifies the observation and writes a 176-byte `SPLFEXT1` ticket at `["spl-exit", venue, SHA256(statement)]`. The ticket binds the statement, registered state and deadline. Keep the receipt and scratch open. After slot `requested + 150`, opcode 30 reuses the original age and successor, checks the ticket, snapshot, anchor and unspent notes, and settles without a new oracle or manager signature. The first eligible slot is `requested + 151`. A changed state requires a fresh proof.

### Sponsored withdrawal

For `[9]` use the payer key as context. For `[9] ‖ LE64(relayerFee)`, hash 64 bytes of program and vault plus 72 bytes of context into `S_DOMAIN` at statement offset 8. The unextended sponsored witness occupies 4,837 bytes, or 5,033 with `RULE`. The recipient account at index 3 must already be initialized for the selected mint. Independently check its intended owner. The fee account at index 12 must belong to signer 0. The owner of the recipient account need not sign or hold SOL. A priced withdrawal appends the oracle, then the epoch record if necessary.

Require `fee ≤ amountOut` and a positive gross withdrawal. The guest skips zero legs, measures both `TransferChecked` calls and verifies all three final balances. The liability decreases by the gross amount once. The wallet should require `fee < amountOut` for positive proceeds. **[Mechanized]** [Paymaster](../../lean/Smashies/Protocol/Paymaster.lean) supplies `withdrawal_wire_formats`, `witness_wire_sizes_disjoint`, `paymaster_domain_binds_recipient_and_fee_or_collision` and `paymaster_u64_split_exact`.

### Commitment and settlement checks

Settlement requires a status-2 receipt for the action, the corresponding uploader and scratch digest, the saved statement hash and an active or archived root. It commits both nullifier burns in the selected mode, appends the output pair and closes the scratch and receipt to their payer. A crossing uses two such sets and one vault. Deposit and withdrawal update the selected aggregate liability and require reserve coverage after transfer.

Creation saves `cm1` as escrow and starts generation and last slot at zero. Live orders must match vault, ID, policy, status and context. Fill and crossing require the live price and confidence to match, with `s ≤ Clock.slot ≤ s + 20` for statement slot `s`. For action 5, the guest checks the existing pool against the vault and replaces its nonzero commitment with the distinct nonzero instruction digest. The reserve arithmetic is a private witness obligation. Cancellation reads Clock. Completion increments generation and records the execution slot. Branch 128 keeps the order active and replaces escrow with `cm1`. Other fills and cancellations set a terminal status. The guest cannot infer the private policy from the commitment.

A venue transition binds the registered key, checks a nonzero new digest and replaces the state commitment. The guest accepts only asset 0 or 1 for action 8 and fixes collateral to asset 0 (A) for actions 9 and 10. This check is stricter than the generic statement decoder. Market creation requires a positive strike and future end. Mint precedes the end. Redeem requires a current observation at or after the end. On first resolution the winner is 2 when `priceE6 − confE6 ≥ strike` or 3 when `priceE6 + confE6 < strike`. An overlapping interval postpones resolution. Later redemptions retain the recorded winner.

## Transaction size

The [v1 serializer](../../web/src/solana-tx.js) enforces the **SIMD-0296 4,096-byte** packet budget including signatures. The browser uses version byte `81` hex and one instruction. It encodes three header counts, a `u32` resource mask `0x0c`, recent blockhash, instruction and key counts, sorted keys, two `u32` limits (1,400,000 CU and 67,108,864 loaded bytes), program index, account count, `u16` data length, account indices, data and signature slots. A zeroed slot reserves space for signing. It carries no authority.

With `n` distinct keys including the program, `m` instruction account indices, `b` data bytes including opcode and `s` signers, the size is `42 + 32n + 8 + 4 + m + b + 64s`. For a proof write use `n = 4`, `m = 3`, `b = 10 + payload` and two signers on the first write, one thereafter. At 3,700 payload bytes the first packet is 4,023 bytes and subsequent full packets are 3,959. The last 3,520 bytes fit in 3,779. Eleven uploads cover the proof.

The first transaction targets the System Program. Its instruction data is `0:u32 ‖ lamports:u64 ‖ SCRATCH_LEN:u64 ‖ owner:k`. Use the bank's rent requirement for the full allocation. The browser provides an unsigned simulation with sample rent. A caller using live routes must supply accurate funding, fresh keys and signatures. Repeated continuations with the same accounts, data and blockhash would duplicate a message. Use distinct blockhashes and check each confirmed cursor. Track the strict settlement slot separately.

**[Mechanized]** `PlsUnitsAndDerived.v1_bytes_formula` and `staged_verification_scratch_and_v1_packet_plan_exact` cover the following template. A Limit plan has 27 packets and 48,495 bytes with signature slots. Creation uses 332 bytes. The eleven writes total 43,433. Seal uses 217, Stage 1 start 604, eight Stage 1 continuations and four Stage 2 calls 283 each, and settlement 513. See [measurements](AUDIT_AND_PROOFS.md#guest-measurements). Exclude reusable key and cone setup. At the same chunk size those need 527 and 140 writes respectively.

## EpochPIR over HTTP

The [keeper HTTP service](../../crates/smashies-keeper/src/http.rs) accepts binary POST bodies. Each request starts with a four-byte ASCII tag and NUL, then `epochOrWindow:u64 ‖ selector:u32`. Select an aligned note page by its first leaf or an active gap page by `1 + 256 × prefix`. The private offset stays local.

| Endpoint | Request body | Response body |
|---|---|---|
| `/pir/epoch` | `EPIR\x00`, 17 B | `EPQH\x00`, same counters, root and seed (32 B each), 252,928 B of 19-bit hint, 1,152 shared sibling bytes. Total 254,161 B plus any active gap witness |
| `/pir/query` | `EPQQ\x00`, prefix and 256 folded u32 weights, 1,041 B | `EPQR\x00` plus 1,568 modulus-switched 10-bit residues, 1,960 B payload and 1,965 B total |
| `/pir/query` | `EPQS\x00`, stateless note query, 262,193 B | `EPQP\x00`, four ciphertexts and shared siblings, 4,229 B total |

Pack four residues into five bytes, low bits first. The cached reply payload is 822.4 times smaller than the 1,611,904-byte full-polynomial representation. The [binary frames and recovery bounds](MARKETS_AND_PRIVATE_SYNC.md#binary-frames) include hint rounding and independent root checks. These sizes exclude transport headers and RPC.

## Loader and executable

The aligned loader input starts with an eight-byte account count. For each full record, byte 0 is `ff`, bytes 1, 2 and 3 mark signer, writable and executable, key starts at 8, owner at 40, lamports at 72, data length at 80 and data at 88. [World](../../lean/Smashies/System/World.lean) defines the resize allowance and next aligned offset. A duplicate uses an eight-byte stub. After all accounts come instruction-data length (`u64`), instruction data and program ID. These loader bytes are outside the signed-packet calculation.

[Emitted ELF](../../lean/Smashies/Tools/Emit.lean) is ELF64 little-endian sBPFv3. [SbpfDecode](../../lean/Smashies/Vm/SbpfDecode.lean) checks the mapped segments and decodes slots. Machine ID is 247, flags 3, ELF header length 64 and program-header length 56. Checked assembly requires entry slot zero and equality with the assembled slots. [SpliffPages](../../lean/Smashies/Guest/SpliffPages.lean) defines the read-only prefix as seventeen empty roots `E0…E16` followed by the two 32-byte digests for VK and the default program. Each program page supplies its own row index.

The local indexed build has 654,000 ELF bytes and 81,652 instruction slots. Compare the image, generated harness ABI and browser parameters from a single build. Verify a deployed program independently.

| Local artifact | SHA-256 |
|---|---|
| `target/deploy/smashies.so` | `8e74858edb11f0bac13d25cc945209e78a6c7e501836277df20bd956cb793f88` |
| `target/deploy/abi.rs` | `ff478656f7cfab452e1900d2181b9cdd931b8410ca8a95fd0ca132c5a5027f22` |
| `web/src/constants.js` | `bcad2aa155990de732888c20c58220af498a3261c9dd54ba66d8ab813377d6b5` |

## Reproduce and compare

From the repository root, build with the pinned compiler and preloaded dependency. Use an empty directory for the second emission so the generated harness ABI stays separate.

```sh
set -eu
checkdir=$(mktemp -d)
(cd lean && lake build && ./.lake/build/bin/smashies-audit && lake exe smashies-emit)
(cd lean && lake exe smashies-emit "$checkdir/smashies.so")
cmp target/deploy/smashies.so "$checkdir/smashies.so"
cmp target/deploy/abi.rs "$checkdir/abi.rs"
./lean/.lake/build/bin/smashies-cli verify-elf "$checkdir/smashies.so"
shasum -a 256 target/deploy/smashies.so "$checkdir/smashies.so" target/deploy/abi.rs web/src/constants.js
./lean/.lake/build/bin/smashies-cli emit-spliff-artifacts "$checkdir"
shasum -a 256 "$checkdir/spliff_vk.bin" "$checkdir/kernel.smsh"
```

`verify-elf` parses the image, checks its decoded code, rebuilds the Lean program and requires both hash and byte equality. For a second check independent of ELF packaging, use the deterministic Limit fixture in the same shell.

```sh
./lean/.lake/build/bin/smashies-cli fixture-spliff "$checkdir/limit" limit
shasum -a 256 "$checkdir/limit/statement.bin" "$checkdir/limit/proof.bin"
```

The 4,957-byte private Limit fixture uses public test secrets. With its `seed.bin`, the Lean, JavaScript and Swift provers produce the same proof bytes. Decode `TEST_DIGEST` from base64 to check the known-answer digest. For the packet plan hash the concatenated binary templates in [fixture order](../../ios/Tools/bundle-prover.mjs), including the zero signature slots.

| File or proof section | SHA-256 |
|---|---|
| `statement.bin` | `7b8f96e071f36c4bfea510c455ccd7ba56df2d2550e86ab040fcb9ace7e20bb1` |
| `proof.bin` | `32ea7081a978e3e5765c19503ba46913c48cc1c35ffb7452a54d95c0dbc10246` |
| `u3` | `d12aa2d2a2a29901655911566b1fe5ba5baa108fba967f12f575fe7021c3c8be` |
| Outer round messages | `6d403fac84546f8f10b1ca8c82670897d8f6644e8e2a67f092d22292dca3e654` |
| Outer terminal | `2d674e979be89c6fbd26072f71954bc92ddc13212fed31a2303929da325791c4` |
| `leaf0` | `291b58c1a4fb55998381cb4ec7e3d1c7e59c640bce88e0cae51560f8ba03d0e5` |
| Response | `26aaa060d9d845dfac6b260589032751ec3aebd7c881998a54dde4ecb72390b4` |
| [Limit packet plan](../../ios/Tests/SmashiesTests/Vectors/fixtures.json), 27 serialized templates with signature slots | `808fcc32e157562c226a765eacc2a9912e7d53ffaafc0378159e35b8773aa2eb` |

For an independently identified installation, set `RPC_URL` and `PROGRAM_ID` from a trusted release and check its cluster genesis hash. The following optional comparison requires an online Solana CLI. No deployed program ID is assumed.

```sh
solana --url "$RPC_URL" genesis-hash
solana --url "$RPC_URL" --commitment finalized program show "$PROGRAM_ID"
solana --url "$RPC_URL" --commitment finalized program dump "$PROGRAM_ID" "$checkdir/chain.so"
solana --url "$RPC_URL" --commitment finalized program show "$PROGRAM_ID"
shasum -a 256 target/deploy/smashies.so "$checkdir/chain.so"
cmp target/deploy/smashies.so "$checkdir/chain.so"
```

Check loader, ProgramData address, deployment slot, authority and length before and after the dump. A loader-v3 ProgramData account includes metadata (variant 3 at 0, slot at 4, authority option at 12, body at 45). A CLI program dump already contains the image. Compare the full bytes. If a release specifies allocation padding, check its length and every padding byte separately. Reject unexplained differences. A hash identifies bytes at the observed slot. It cannot establish program correctness or prevent a future upgrade.
