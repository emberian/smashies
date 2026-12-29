# ZK-SPLIFF wire reference

[Wallet](README.md) · [Keepers](KEEPER_AND_VENUES.md) · [Audit](AUDIT_AND_PROOFS.md) · [Paper](../paper/smashies.pdf)

[Statement](#public-statement) · [Proof](#proof-frame) · [Transcript](#transcript) · [Parameters](#key-and-cone-artifacts) · [Accounts](#program-accounts) · [Instructions](#instructions) · [Packets](#transaction-size) · [ELF](#reproduce-and-compare)

## Choose the matching parameters

The unversioned specification uses `SPLIFF_TREE_DEPTH = 16` and `SPLIFF_K = 128`. It starts a **288-byte** statement with `SPLF\x00` and a **32,928-byte** proof with `SPLF\x00\x00\x00\x00`. Use `Smashies/SPLIFF/` for matrix derivation. The `.smashrelay` JSON envelope and SIMD-0296 v1 transaction have independent framing.

**Compatibility check.** The [ABI](../../lean/Smashies/SpliffAbi.lean), [key generator](../../lean/Smashies/SpliffKeys.lean) and [browser constants](../../web/constants.js) at `ccc69af` describe a different build. Its decoder requires `0x02` at byte 4 of each file. Its matrix label also differs. Never patch a header in a proof or reuse a key page across profiles. Inspect generated constants and compare the [digests](#key-and-cone-artifacts) first. File size alone cannot select the profile.

| Parameter | Unversioned specification | Executable at `ccc69af` |
|---|---:|---:|
| `SPLIFF_TREE_DEPTH` | 16 | 7 |
| `SPLIFF_K` | 128 | 64 |
| Leaves per epoch, including dummies | 4,294,967,296 | 16,384 |
| Number of epochs | 1,073,741,824 | 281,474,976,710,656 |
| Sibling path, three digests per level | 1,536 B | 672 B |
| Full path, four digests per level | 2,048 B | 896 B |
| Spend, 109 B plus full path | 2,157 B | 1,005 B |
| Two-spend fixed witness prefix | 4,765 B | 2,461 B |

The statement and proof tables specify the unversioned header. The witness offsets, trace schedule, account layout, packet fixtures and emitter commands below describe the executable column. Recompute all variable offsets before changing depth. Consult [Layout](../../lean/Smashies/Layout.lean) and [WebParams](../../lean/Smashies/WebParams.lean) for a particular build.

## Conventions

Offsets start at zero. `[a,b)` includes byte `a` and stops before `b`. All multibyte integer fields are little-endian unless explicitly stated. `u8`, `u16`, `u32` and `u64` are unsigned. `i8`, `i22`, `i32` and `i64` use two’s complement. `k` means a raw 32-byte key or digest. `H` means SHA-256 on concatenated bytes. Hex tags below are single bytes. No length prefix, terminator, alignment bytes or JSON encoding enter a hash unless shown. Program account offsets start at the first byte of account **data**. The loader’s wrapper is separate.

- `p = 2,305,843,009,213,693,951`. An `Fp3` occupies 24 bytes, three canonical `u64` residues below `p` in increasing degree for `X³ = 5`.
- `q = P_LS = 2,147,483,249`. Use a three-level partial NTT on each 256-coefficient ring. With `ZETA16 = 2056890868` and `ζ_s = ZETA16^(2s+1) mod q`, word `32s+i` equals `Σ a[i+32j] ζ_s^j` over `0 ≤ j < 8`. Multiply each slot by convolution modulo `X^32 − ζ_s`. Slots and coefficients are in natural order. Key and challenge-hash words use little-endian `u32`. The wire packs roots at 31 bits.
- An outer file length, a program account length and a signed transaction length are different limits. The statement and proof are separate files. The ABI proof allocation bound is 65,536 bytes. The SPLF frame below is fixed length.

## Public statement

`SpliffStatement` occupies exactly **288 bytes**. Compare the [Lean](../../lean/Smashies/SpliffWitness.lean) and [browser](../../web/spliff-wire.js) codecs using the header rule above.

| Offset | Type | Meaning |
|---:|---|---|
| 0 | 4 bytes | ASCII `SPLF`, hex `53 50 4c 46`, `u32` value `0x464c5053` |
| 4 | u8 | Reserved zero |
| 5 | u8 | Action 1 through 15, independent of the guest opcode |
| 6 | u8 | Asset code 0 A, 1 B, 2 YES, 3 NO, 4 AMM-LP, 5 PERP-POS, 6 PERP-LP, 7 PROP-LP |
| 7 | u8 | Branch, normally 0. Fill permits 1 for alternate OCO and 128 for DCA continuation. Branch 1 selects heartbeat on 13 or trading on 15 |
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

Lean `SpliffStatement.valid` requires a nonzero domain, two distinct nonzero nullifiers, two distinct nonzero outputs, a nonzero policy commitment on actions 4 through 7 and a positive price for 5 and 7. The guest `stmtCheck` also checks for a nonzero anchor. Check all requirements before submitting a packet.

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
| `41 42 43 44 45 46` | First commitment, second commitment, fold weights, sumcheck round, cascade, terminal challenge |

Let `pool = programId:k ‖ vault:k`. The stable note domain is `d = H(pool)`. The statement’s execution domain is `H(pool ‖ context)`. [SpliffCircuit](../../lean/Smashies/SpliffCircuit.lean) defines the following preimages.

```text
pk = H(21 ‖ sk:k) or H(24 ‖ sk:k ‖ H(25 ‖ spec:96))
cm = H(20 ‖ d ‖ asset:u8 ‖ value:u64 ‖ pk:k ‖ salt:k)
nf = H(tag ‖ d ‖ sk:k ‖ cm:k ‖ index:u32)
```

The tag is `22` for a nonzero note and `23` for a zero-valued dummy. Real spends must reconstruct the anchor. Both inputs require the correct owner key, a valid index and a path of the required shape.

A compact path contains 48 sibling digests at depth 16 or 21 at depth 7 in level order from the leaf. At each level insert the current digest among three siblings at `index & 3`, hash `11 ‖ child0 ‖ child1 ‖ child2 ‖ child3`, then shift the index right two bits. `E0` is 32 zero bytes. `E(h+1)` is the parent of four `Eh` children. The index range is `0 ≤ index < 4^depth`. A full depth-16 tree has a last index of `0xffffffff` and a count of `0x100000000`.

The [policy serializer](../../web/spliff-wire.js) hashes `30 ‖ opening:k ‖ kind:u8 ‖ scalars ‖ inbox:k ‖ allow:k ‖ alternative:k`. Kinds 0, 1, 2 mean Limit, OCO, DCA. The eleven `u64` scalars are `lower, upper, altLower, altUpper, maxConfBps, slipBps, locked, minOut, expiry, slice, interval` in that order. A table uses bit `i & 7` in byte `i >> 3` for `i = 16 × timeBucket + volBucket`. See [regime calculation](KEEPER_AND_VENUES.md#evaluate-an-order).

### Private witness file

Never relay this file. [Witness.encode](../../lean/Smashies/SpliffWitness.lean) writes a 2,461-byte fixed part followed by action context and any action-specific private tail, then an optional covenant extension. `checkWitness` requires 32 context bytes on actions 1 and 4, 32 or 72 on 3, zero on 2, 176 on 5, 80 on 6, 112 on 7 and 104 on 8 through 10, 96 on 11, 208 on 12–14 and 160 on 15. There is no header. A 73-byte note comprises asset `u8` at 0, value `u64` at 1, owner key at 9 and salt at 41. A 1,005-byte spend has the note at 0, secret at 73, index `u32` at 105 and **four** children at each of seven levels starting at 109 (896 bytes). Authentication replaces the selected child. The compact browser sibling list must be expanded for this codec.

| Start | Length | Private field |
|---:|---:|---|
| 0 | 64 | Program and vault keys |
| 64, 1,069 | 1,005 each | Left and right spends |
| 2,074, 2,147 | 73 each | Output notes 0 and 1 |
| 2,220 | 185 | Kind, eleven scalar words, inbox, primary and alternate tables |
| 2,405 | 32 | Policy opening |
| 2,437, 2,445, 2,453 | 8 each | Sold, received, earliest |
| 2,461 | Variable | Context as specified under settlement |
| 2,637 | 16 | Action 5 only, previous A and B reserves as two private `u64` words |
| 2,557 or 2,669 | 368 | Action 11 or 12–14 respectively. Two 80-byte markets, then two 104-byte positions, prior before successor |
| 2,621 | 256 | Action 15. Prior state 128, curve 88, next salt 32, shares 8 |
| After private tail | 0 or 196 | Optional ASCII `COV1` followed by two 96-byte specifications in input order |

The [perp opening](../../lean/Smashies/PerpWire.lean) uses total, reserved, supply as `u64`, two signed `i64` funding indexes, slot and salt. A position has long, short, cash, gain cap, two entries, two signed funding snapshots, maturity and salt. A missing position is 104 zero bytes. The market hash is `H(37 ‖ vault ‖ market:80)`. The PERP-POS note value is cash plus gain cap, its owner is `H(21 ‖ leaseId)` and its note salt is `H(36 ‖ position:104)`.

[PropState](../../lean/Smashies/PropAmm.lean) stores A, B, supply, peak NAV (`u128`), slot, buy and sell flow, curve digest and state salt. All other quantities are `u64`. Hash `38 ‖ state:128`. The curve digest hashes three `u64` parameters (anchor, impact, skew), the 32-byte regime table and 32-byte curve salt, with no prefix. Recompute the successor from the transition and next salt.

Each [covenant](../../lean/Smashies/Covenant.lean) record contains maximum note value, lower and upper slots as `u64`, action mask and confidence cap as `u32`, then regime table and nonzero salt, 32 bytes each. Bit n authorizes action n. A missing side is all zero. Omit the entire extension if neither side has a covenant. A `prop-fill` fixture with one covenant is 3,073 bytes. The extension has no place in the proof relay. The current host predicate checks the covenant owner hash and rule. The [trace](../../lean/Smashies/SpliffTrace.lean) schedules covenant owner `24 ‖ sk ‖ H(25 ‖ spec)` and rule `25 ‖ spec` messages in input order within `covenantBudget`. Other owner slots use `21 ‖ sk`. Create, cancel, crossing and PropVault mint have zero slots, actions 8–10 and sponsored withdrawals have one, and the remaining layouts have two. The host checks both inputs even when their rule messages do not fit.

For `priceE6 > 0`, pad to `scheduled = active + 3 × remainingBudget` for the witness commitment, projection, Gram and fold. Each included rule adds three real SHA blocks and consumes one slot. For zero price, authorization precludes covenants and `scheduled = active`. The bound never exceeds 64. All remaining columns are zero, including the affine unit. The affine sum uses 64 masked terms. Message construction and routing checks can vary with the witness. **[Mechanized]** [SpliffSchedule](../../lean/Smashies/SpliffSchedule.lean) gives `priced_schedule_independent` and `finished_trace_schedule` for those lengths. [PlsUnitsAndDerived](../../lean/Smashies/PlsUnitsAndDerived.lean) gives `priced_transfer_schedule_exact` for 58, 61 and 64 active columns at a fixed budget of 64. These results concern work counts.

An ordinary action-5 witness has 2,653 bytes. It binds an existing pool at context offset 80, its previous digest at 112 and successor digest at 144. Its old and new balance pairs use the `state` encoding below. The previous state must be initialized and both balances must remain positive. Add the sale to the input side, subtract the payout from the other side and require the new product to be at least the old product. Neither balance opening is part of the execution domain.

On action 7, `C_lot = H(34 ‖ qtyA:u64 ‖ qtyB:u64 ‖ right.note.salt:k)`. For an A sale the quantities are `sold,received`, reversed for a B sale. Both legs use the same secret right-dummy salt.

On actions 8–10, use `Terms.lower,Terms.upper` as the old state pair `x,y`. Encode `state(x,y) = H(35 ‖ x:u64 ‖ y:u64 ‖ vault:k)`. An all-zero old digest denotes initialization from `(0,0)`. The new digest always uses the hash. All old and new coordinates must fit `u64`.

| Action | Pair meaning | New pair |
|---|---|---|
| 8, initial | Reserve A, reserve B | `(sold, received)` funded from positive A and B notes |
| 8, swap | Reserve A, reserve B | `(x+sold, y−received)` on an A sale, `(x−received, y+sold)` on a B sale |
| 9 | YES supply, NO supply | `(x+sold, y+sold)` with `x = y` |
| 10 | YES supply, NO supply | Subtract `sold` from the winning side only, without underflow |

The [client memo](../../lean/Smashies/Inbox.lean) is a separate 48-byte object with nonce at 0 (12 bytes), ciphertext at 12 (20 bytes) and tag at 32 (16 bytes). Associated data is ASCII `smashies/inbox/v1` followed by program, vault, recipient hash and origin, 32 bytes each.

## Proof frame

**[Mechanized]** [SpliffOpening](../../lean/Smashies/SpliffOpening.lean) gives `Smashies.Spliff.Wire.wire_bounds` for the offsets and **32,928-byte** frame. `PlsUnitsAndDerived.splf_frame_kib_ratio_exact` gives 32.15625 KiB. No statement or trailer is embedded. The relay JSON keeps envelope version 1.

| Start | End | Bytes | Field |
|---:|---:|---:|---|
| 0 | 8 | 8 | `53 50 4c 46 00 00 00 00` |
| 8 | 6,952 | 6,944 | `u1`, merged witness and mask commitment |
| 6,952 | 13,896 | 6,944 | `u2`, metadata commitment |
| 13,896 | 14,616 | 720 | 15 rounds of `a:Fp3 ‖ c:Fp3` |
| 14,616 | 14,664 | 48 | Two masked terminal values |
| 14,664 | 14,688 | 24 | Terminal mask correction |
| 14,688 | 21,632 | 6,944 | `leaf0`, the only leaf commitment |
| 21,632 | 21,664 | 32 | `challenge_seed32` |
| 21,664 | 32,928 | 11,264 | 16 coefficient-order rings of 256 signed responses each |

Pack each root separately as 1,792 canonical residues below `q`. For element `i` in a field of width `w`, bit `j` goes to bit `(wi+j) mod 8` of byte `floor((wi+j)/8)` relative to the field start. Index bits from the least significant end. Use `w=31` for roots and `w=22` for responses. Subtract `2^22` from a decoded response if bit 21 is set. There are no residual padding bits. Require `max |z_i| ≤ 1,670,160` and `Σ z_i² ≤ 154,244,184,145,920` in the integers.

## Transcript

The concrete transcript below follows the 64-column executable at `ccc69af`. Use that build’s header and key bytes to reproduce its fixtures. A depth change affects the message schedule, and a column change affects packing, Gram dimensions and fold challenges.

Let `S` and `P` be statement and proof bytes. Counters begin at zero. All tags are hexadecimal. See [Gram](../../lean/Smashies/SpliffGram.lean), [prover](../../lean/Smashies/SpliffProver.lean) and [opening](../../lean/Smashies/SpliffOpening.lean).

1. Pack three successive witness bits per digit, first bit most significant, in column-major order. Keep the fixed 64-column shape. Commit blocks of 64,000 digits with six further blinding rings. Expand each result using eight balanced radix-15 digits per centered word. After the second layer append the 1,536 mask digits to the child digits before the final block commitment. This gives `u1`. Compute `t = H(41 ‖ S ‖ P[0:6952])`.
2. Generate Bin1 from successive `H(t ‖ LE32(counter))`. Each pair of little-endian 64-bit words supplies two bit vectors X and D. The signed dot with v is `popcount(X & v) − popcount(D & v)`, summed over the column. Commit the upper Gram triangle, projections and routes as `u2`. Compute `h0 = H(42 ‖ t ‖ P[6952:13896])`. For 64 × 14 fold weights scan successive `H(43 ‖ h0 ‖ LE32(counter))`, discarding 255 and subtracting 127.
3. Start with claim zero and state `h0`. In each 48-byte round read constant `a` and quadratic `c` and recover `b = claim − 2a − c`. The endpoint at one is `claim − a`. Update the state with `H(44 ‖ state ‖ a ‖ c)`. Form `r` from the first three little-endian 64-bit words, each masked to 61 bits and reduced modulo `p`. Set `claim = a + r(b + rc)`. Require the final claim equal the product of the two masked terminal values plus the correction.
4. Compute `h = H(45 ‖ S ‖ P[0:14688])`. For `j = 0…3`, take `end` as the terminal triple at index `j mod 2`. The target is `(u1[h[j]] + u2[h[4+j]] + end[0] + 15 end[1] + 225 end[2] + readLE32(h,8+4j)) mod q`. Index unpacked roots by word.
5. For a transformed vector define the ring `B(v) = Σ 15^i v_i` over the first ten rings. In the producer set slots 0…3 to the four target constant polynomials. Inverse-transform the difference, zero elsewhere, and add its eight centered radix-15 digits coefficientwise to the data rings before adding six blinders. Commit once as `leaf0`.
6. Expand `H(challenge_seed32 ‖ 00 ‖ LE32(counter))` for up to 16 blocks. In each byte pair take the first byte as a position. Keep its first occurrence and choose +1 for an even second byte, −1 for odd. Require 23 distinct positions. Transform this challenge and the decoded response to `ĉ` and `ẑ`.
7. Recover `T = A_leaf × ẑ − ĉ × leaf0` by slot products. Recover `D4[j] = B(ẑ)[32j] − ĉ[32j] × target[j] mod q`. Require the transmitted seed to equal `H(46 ‖ S ‖ P[0:21632] ‖ encodePLS(T) ‖ encodePLS(D4))`. Here `encodePLS` writes full `u32` words, 7,168 bytes for T and 16 for D4. Neither object appears separately in P.

The producer samples a fresh Level-9 mask on each rejection. The verifier checks the public transcript. See [the core theorem premises](AUDIT_AND_PROOFS.md#imported-results) before interpreting these checks as a private witness.

## Key and cone artifacts

[SpliffKeys](../../lean/Smashies/SpliffKeys.lean) emits `spliff_vk.bin` as `A_blk ‖ A_leaf`, raw partial-NTT `u32` words in row, column, slot, coefficient order. The first matrix has `7 × 256 × 256` words (1,835,008 bytes). The second starts at 1,835,008 and has `7 × 16 × 256` words (114,688 bytes). The total is 1,949,696 bytes. For the unversioned specification, independently for each matrix concatenate digests `H(ASCII("Smashies/SPLIFF/" + name) ‖ LE32(counter))` with `name` equal to `A_blk` or `A_leaf`. Consume eight little-endian words per digest, discard values ≥ `2q` and reduce the rest modulo `q`. Stop at the exact count. The Lean expansion allows at most one digest per required word and fails on exhaustion.

[SpliffCone](../../lean/Smashies/SpliffCone.lean) encodes `spliff_cone.bin` as ASCII `CONE`, `u16` version 1, `u16` row count 32,768, then one record per row. Record `i` starts with `count:u8` and has `count` pairs `(wire:u16, scale:i8)`. A zero count means `V[i] = W[i]`. Otherwise sum signed terms. Wires below 32,768 name `W`. Wire `32768+j` names `V[j]` with `j < i`. Wire 65,535 denotes one on active columns. The public schedule sets W, V and this affine constant to zero on all remaining columns. Action 5 omits the seven right-dummy path messages and includes old and new reserve messages before its domain, using 45 active columns. The Lean scope check allows scales −4, −2, −1 and 1 with total absolute weight at most 14 per row. The first 256 bits input the SHA chaining state, the next 512 input sixteen message words. Use least significant bit first inside each big-endian SHA word.

**[Mechanized]** `PlsUnitsAndDerived.cone_encoded_size` counts one byte per row and three per signed term after the header. The source guard counts 8,113 identity rows and 117,310 signed terms in the reference DAG. Given those dimensions, `cone_binary_bytes_exact` proves the length `8 + 32768 + 3 × 117310 = 384706` bytes. Use the [CLI](KEEPER_AND_VENUES.md#local-cli-rehearsal) to reproduce the executable artifacts. Hash the raw payload, excluding the account header.

| Artifact | SHA-256 digest or root value |
|---|---|
| `spliff_cone.bin` | `3a56507301134ea81b142ebc9d515577d47d9b1b3f14f1c6d4d2bed1f0b23245` |
| Unversioned `spliff_vk.bin`, matrix dimensions above | `4a46f11ae9effe6a02e05d62f1211aa05b967672ab3cb4ec7b66b76f720adbea` |
| Empty root `E16` (value itself) | `309e4f1b96a167dc2ea99bc6e6b9fbd7bd58d800c683ead54e43f841ca951047` |
| `ccc69af` emitter `spliff_vk.bin` | `1f45760b9408ccae8c3b3ee31efff7cad30c1d9546ace125603b745aefa8f631` |
| Empty root `E7` (value itself) | `0cf93b15b2325e1664063eb2f041865be708f113c381a994cd48c704c38e331d` |

## Program accounts

All discriminators below are eight literal ASCII bytes at offset 0. Integer fields are `u64` unless marked otherwise. Derive PDAs under the program ID with the seeds in the listed order and the canonical bump. Seed strings are exact ASCII.

### Vault, order and spent records

| Account | Offset | Type and purpose |
|---|---:|---|
| Vault, `SPLFVLT1`, 3,328 B | 8, 40, 72 | `k` each, authority, feed ID, reserve A |
| | 104, 136 | `k` current root, `u64` packed epoch and active count |
| | 144, 152 | Aggregate external liabilities A and B |
| | 160, 192, 224 | `k` each, mint A, mint B, reserve B |
| | 256, 288 | `k` each, pool and market keys |
| | 320, 352 | `k` each, perp and PropVault keys |
| | 384 | 896 B frontier. Child `j` of level `i` starts at `384 + 32(4i+j)` |
| | 1,280 | 64 roots × 32 B. Pair cursor `(activeLeafCount / 2) mod 64` |
| Archived root, `SPLFEPC1`, 80 B | 8, 40, 48 | Vault key, `u64` epoch, 32-byte final root |
| Order, `SPLFORD1`, 256 B | 8 | Status 1 active, 2 filled, 3 cancelled |
| | 16, 48 | `k` each, vault, order ID |
| | 80, 112 | `k` each, policy and escrow commitments |
| | 144, 152 | Generation and last execution slot |
| | 160 | 96 bytes reserved |
| Nullifier, `SPLFSPNT`, 48 B | 8, 16 | Spent word, then `k` nullifier. Seeds `["spent", vault, nf]` |
| Pool, `SPLFAMM1`, 72 B | 8, 40 | `k` each, vault and state commitment |
| Market, `SPLFOUT1`, 96 B | 8, 40 | `k` each, vault and state commitment |
| | 72, 80, 88 | Strike, end and winner |
| ShieldedPerpMarket, `SPLFPRP1`, 72 B | 8, 40 | Vault and state commitment |
| Lease, `SPLFLSE1`, 184 B | 8, 40, 72, 104, 136 | Vault, market, lease ID, position commitment, beneficiary key |
| | 168, 176 | Maturity, status (1 active, 2 settled) |
| PropVault, `SPLFPRM1`, 128 B | 8, 40 | Vault and state commitment |
| | 72, 80, 88, 96 | Fairness and drawdown bps, stale centibps per second, matcher digest `k` |

The reserve authority derives from `["smash-va", vault]`. The [custody checks](../../lean/Smashies/Custody.lean) use classic SPL Token. The mint spans 82 bytes with decimals at 44, initialization at 45 and freeze option at 46. A 165-byte token account has mint at 0, authority at 32, amount at 64, delegate option at 72, state at 108, native option at 109 and close option at 129. A checked transfer snapshots both balances, invokes SPL and verifies the exact debit and credit.

### Keeper registry and escrow

[Keeper records](../../lean/Smashies/Layout.lean) are program-owned. Amounts use six-decimal base units of the classic SPL `$DREGG` mint `XkeTXo1125vz5H9svJpGiw4JvLbN8VmMu9cmMvspump`.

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

The escrow authority PDA uses `["smash-dr", recordKey]` with the node key for a bond or the lease key for a job. The only report-data binding is `H(3C ‖ platform:u64 ‖ measurement:48 ‖ stealthAddress:2096)`. The platform occupies eight little-endian bytes (1 SEV-SNP, 2 Nitro, 3 TDX). The guest checks platform range and nonzero fields. An external verifier must authenticate the quote, freshness and expected measurement.

### Epoch rollover and lookup

At `ccc69af` read `word` at vault offset 136. The active count is `word & 0xffff` and the epoch is `word >> 16`. Use opcode `IX_ROLLOVER_TREE = 26` with no payload and ordered accounts `[payer+*, vault+, epochRootPda+, Sys]`. The payer can be any signer. Derive the PDA from `["smash-ep", vault, LE64(epoch)]`. Require a full tree and a successor epoch. Seal the old root, advance the epoch, reset the active count and frontier, clear the history and install the empty root in its first slot. A 16-bit count cannot encode a full depth-16 tree.

A receipt can use an active history root or a sealed earlier epoch. Append the read-only epoch record **last**, after any oracle. The fallback in [Roots.anchor](../../lean/Smashies/Roots.lean) checks program ownership, exact size, discriminator, read-only status, matching vault, earlier epoch and root equality. A paired cross has a single optional trailing record shared by both receipts.

**[Mechanized]** [EpochRollover](../../lean/Smashies/EpochRollover.lean) gives `epoch_root_layout_exact`, `pack_unpack_roundtrip`, `packed_rollover_step_exact` and `rollover_handler_wired_in_program`. `epoch_root_irreversible_across_life` assumes `WritesOnly`. `forest_capacity_unbounded_u48` explicitly checks refusal at the top epoch.

### Additional model encodings

These records have separate consumers. Do not send them as proof pages or assign them settlement opcodes.

| Model | Ordered fields | Bytes |
|---|---|---:|
| `BlindRendezvous.ReadyCrossTicket` | `orderId:k ‖ side:u8 ‖ blindLotTag32:k ‖ readyReceiptKey:k ‖ expirySlot:u64 ‖ arrivalSeq:u64` | 113 |
| `Tachyon.FourWordL1State` | `windowIdx:LE32bytes ‖ activeDepth:LE16bytes ‖ activeRoot:k ‖ materializedUnionRoot:k` | 112 |
| `CancelAndUnwind.EscapeShell` | `"SPLFEXT1" ‖ vault:k ‖ venue:k ‖ stateCommit:k ‖ requesterCommit:k ‖ ticketId:u64 ‖ requestedSlot:u64 ‖ deadlineSlot:u64 ‖ zero:16` | 176 |

**[Mechanized]** [CrossVenueAndDiscovery](../../lean/Smashies/CrossVenueAndDiscovery.lean) gives `ticket_fields_spec` and `header_exact`. [CancelAndUnwind](../../lean/Smashies/CancelAndUnwind.lean) gives `escape_shell_roundtrip` and `decodeEscapeShell_rejects_wrong_length`. The discovery tag is `H(3D ‖ vault:k ‖ priceE6:u64 ‖ slot:u64 ‖ qtyA:u64 ‖ qtyB:u64 ‖ secret:k)`.

### SpliffVkPda, SpliffConePda and proof scratch

[SpliffPages](../../lean/Smashies/SpliffPages.lean) uses a shared page format. Only kinds 1 and 2 use seeds `["spl-page", payer, kind:u8]`. Offset 0 is `SPLFPAG1`. Offset 8 holds the uploader key. Offset 40 is total payload bytes (`u32`), 44 is next write offset (`u32`), 48 is kind, 56 is seal state and 64 is the SHA-256 payload digest. Payload starts at 96.

| Kind | Payload bytes | Account bytes | Tail |
|---:|---:|---:|---|
| 1, `SpliffVkPda` | 1,949,696 | 1,949,792 | None |
| 2, `SpliffConePda` | 384,706 | 384,802 | None |
| 3, proof scratch | 32,928 | 1,638,680 | 1,605,656 workspace bytes at 33,024 |

The workspace follows the proof on an eight-byte boundary. Relative to 33,024, Stage 1 uses round challenges at 0, two equality tables at 512 and 3,584, expanded weights at 10,240, the affine constant at 32,768 and W and V adjoints at 32,792 and 819,224. Stage 2 reuses workspace for transformed rings, expanded slots, decoded roots and recovered T. Both stages use scratch, so retain it through settlement or abort.

For kinds 1 and 2 a first write at offset zero creates a 10,240-byte account. Later writes can grow it by at most 10,240 bytes per instruction. For kind 3 first use the System Program to create a fresh signer account at the exact full size with the Smashies program as owner. Require a zero discriminator. The new account signs the first write with the payer. Never send empty growth writes. All uploads are contiguous and keep the same kind, payer and total. Seal checks completeness and hashes the declared payload. For ordinary seals of kinds 1 and 2 it compares the digest with read-only constants. Page state 0 means filling, 1 sealed and 2 linked to a receipt. The mapped-data cap per account is 2,097,152 bytes.

**[Mechanized]** `SpliffPages.page_bounds` and `PlsUnitsAndDerived.staged_verification_scratch_and_v1_packet_plan_exact` cover the executable layout. [CompactScratch](../../lean/Smashies/CompactScratch.lean) defines a separate 41,216-byte layout with an 8,192-byte tail. `compact_scratch_rent_strictly_below_0_30_sol` compares 287,754,240 lamports with 11,406,103,680 at `(bytes + 128) × 6,960`. The ratio exceeds 39.6. The compact calculation does not change the size accepted by the page handler.

### Receipt

`SPLFRCP1` occupies **496 bytes**. Seeds are `["spl-rcpt", payer, proofScratchKey]`. Do not confuse a receipt status with the identically numbered order status or page seal state.

| Offset | Length | Contents |
|---:|---:|---|
| 8 | 8 | Verification state |
| 16 | 32 | Proof scratch key |
| 48 | 32 | SHA-256 of the statement |
| 80 | 288 | Statement |
| 368 | 32 | Final round transcript digest |
| 400 | 24 | Claim |
| 424 | 32 | Proof hash |
| 456 | 8 | Stage 1 descending exclusive row cursor, then completed Stage 2 rank rows |
| 464 | 32 | `RC_LINEAR` holds the cone digest during Stage 1. Stage 2 overwrites it with SHA-256 of the 24-byte affine constant and the 786,432-byte stored-wire adjoint |

[SpliffVerifierAsm](../../lean/Smashies/SpliffVerifierAsm.lean) sets status 0 and cursor 32,768 after the round checks, storing the statement and its digest, the final transcript and claim, the scratch key and proof hash. The page changes to state 2. Eight Stage 1 continuations each traverse 4,096 sealed cone rows in reverse. Cursor zero advances the receipt to status 1. Stage 2 first hashes the affine constant and W adjoint into `RC_LINEAR`, validates roots and response bounds and prepares the transformed operands. Four calls with identical opcode and accounts advance the rank cursor to 1, 3, 5 and 7. The final call checks the reconstructed hash before setting receipt status 2. The terminal check still lacks an authenticated evaluation of that stored adjoint. The [browser verifier](../../web/smashies-prover.js) checks a file without Solana account state.

### Pyth and Clock

The guest checks a 134-byte PriceUpdateV2 owned by `rec5EKMGg6MxZYaMdyBfgwp4d5rB9T1VQH5pJv5LtFJ`. The `u64` discriminator at 0 is `14840625886530892066`. Verification level at 40 must be 1. Match the 32-byte feed at 41 against the vault. Price `i64` is at 73, confidence `u64` at 81, exponent `i32` at 89 and publish time `i64` at 93. Clock slot and Unix time begin at 0 and 32 in the Clock buffer.

Require positive price, raw confidence at most `floor(rawPrice / 100)` and age in [0,30] seconds. For exponent −6 copy price and confidence. For −8 set `priceE6 = floor(rawPrice / 100)` and `confE6 = ceil((rawConf + rawPrice mod 100) / 100)`. Other exponents fail. Require `priceE6 > confE6`. This normalization accounts for discarded fractional price units. The policy can impose tighter bounds.

## Instructions

The guest uses one-byte opcodes. The discriminator belongs to account data. The instruction payload begins immediately after its opcode. The guest accepts at most 16 instruction accounts and rejects duplicate account records. In the following tables `+` denotes writable, `*` denotes signer. `U` is the payer, `S` proof scratch, `R` receipt, `C` cone, `K` verification key and `Sys` the System Program. Account order is the order of instruction indices, independent of sorted message keys.

| Opcode (decimal) | Data after opcode | Accounts in order | Effect |
|---:|---|---|---|
| 1 | `feedId:k` | U+*, vault+*, authority, mint A, reserve A, mint B, reserve B | Initialize vault with equal mint decimals and nonzero feed ID |
| 2 | `kind:u8, offset:u32, total:u32, bytes` | U+*, page+, Sys | Write a nonempty consecutive slice. Page also signs the first kind-3 write |
| 3 | Empty | U+*, page+ | Seal one full page |
| 3 | `01` | U+*, page+ | Validate 512 rows of a custom cone, repeat for all 64 batches |
| 4 | Empty | U+*, page+, then R+ if page state is 2 | Close and refund to uploader |
| 5 | Statement, 288 B | U+*, S+, C, R+, Sys | `VerifyStage1`, create intermediate receipt |
| 5 | Empty | U+*, S+, C, R+ | Resume Stage 1, no System Program account |
| 6 | Empty | U+*, S+, K, R+ | `VerifyStage2`, terminal verification |

For an action-15 start with a nonzero `policyCommit`, insert the read-only registered PropVault immediately after R. Check the digest against the configuration and custom cone page. For a preallocated receipt R also signs the start and Sys is omitted. Continuations keep their ordinary account order. Custom matchers preserve the reference row arities and scoped wire indices. Weights belong to {−4, −2, −1, 1} with row absolute sum at most 14. Verify the same bytes with `smashies-cli verify-cone FILE` before signing. A pin authenticates the artifact subject to SHA-256 binding.

### Settlement dispatch

Settlement opcode is `6 + action`. Byte 5 of the statement is the action. Verification opcodes 5 and 6 are distinct from fill and cancel action codes 5 and 6.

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

### Public keeper instructions

These [handlers](../../lean/Smashies/DreggLease.lean) run separately from settlement. Each length includes the opcode. Fields shown after the opcode are concatenated without padding. Use the signer’s own token account for `wallet`. The final three accounts `mint, authority, token` are the fixed mint, record PDA and classic SPL Token program.

| Opcode | Total B | Data after opcode | Ordered accounts |
|---:|---:|---|---|
| 22 register | 146 | `00 ‖ bond:u64 ‖ minPark:u64 ‖ minBounty:u64 ‖ platform:u64 ‖ measurement:48 ‖ binding:k ‖ endpointDigest:k` | operator+*, node+*, wallet+, bondAccount+, mint, authority, token |
| 22 retire | 2 | `01` | operator+*, node+, wallet+, bondAccount+, mint, authority, token |
| 23 open | 57 | `principal:u64 ‖ bountyPool:u64 ‖ rate:u64 ‖ jobDigest:k` | owner+*, node, lease+*, target, wallet+, escrow+, mint, authority, token |
| 24 claim | 1 | Empty | operator+*, node, lease+, target, wallet+, escrow+, mint, authority, token |
| 25 close | 1 | Empty | owner+*, lease+, wallet+, escrow+, mint, authority, token |

Register and open require a fresh signing record and empty bond or escrow token account. The minimum bond is 1,000,000,000 base units and `minPark` must be positive. Open requires an active node and target. Progress counts order generation increases (cancelled orders fail) or a single step for increased perp maturity or settlement. Claims debit only the bounty. Retirement blocks new leases. Close refunds principal and unused bounty without the node or target. See [keeper operations](KEEPER_AND_VENUES.md#park-to-rent-keeper-leases).

### Settlement payloads and account order

The [cash handlers](../../lean/Smashies/Roots.lean), [order handlers](../../lean/Smashies/Mini.lean) and [venue handlers](../../lean/Smashies/Venues.lean) use the following layouts. Let `V` be the vault, `N0,N1` the two new spent PDAs, `O` the order, `F` the Pyth account and `X` the pool or market. Define the seven-account prefix `P = [U+*, V+, R+, S+, N0+, N1+, Sys]`. A fresh signer account is program-owned, writable, preallocated to its exact size and has a zero discriminator.

| Opcode | Payload after opcode | Ordered accounts |
|---|---|---|
| 7, 9 | Empty | U+*, V+, R+, userToken+, reserve+, mint, authority, tokenProgram, S+, N0+, N1+, Sys |
| 9, sponsored | `relayerFee:u64` | U+*, V+, R+, recipientAta+, reserve+, mint, authority, tokenProgram, S+, N0+, N1+, Sys, relayerFeeAta+ |
| 8 | Empty | P |
| 10 | Empty | P, O+* (fresh) |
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

For actions 2, 3, 4, 6, 8 and 9 append F read-only when `priceE6` is nonzero. A priced covenant spend requires a live observation. Other account lists above already include F where required. The [perp handler](../../lean/Smashies/PerpGuest.lean) expects next maturity equal to slot plus 60 on open or heartbeat and zero for a terminal payout. The configuration is `fairness:u64 ‖ drawdown:u64 ‖ stale:u64 ‖ matcherDigest:k`. Initialization uses the standard cone. Subsequent action-15 statements use the configured digest, zero for standard.

For the domain `H(programId ‖ vault ‖ context)` use the following context bytes, without a length or tag.

| Opcodes | Context |
|---|---|
| 7, 9 (one byte) | Payer key |
| 9 (`ixLen = 9`) | `recipientAta:k ‖ relayerFeeAta:k ‖ relayerFee:u64` |
| 8 | Empty |
| 10 | New order account key |
| 11 | `orderId:k ‖ escrow:k ‖ generation:u64 ‖ lastSlot:u64 ‖ poolKey:k ‖ oldState:k ‖ newState:k` |
| 12 | `orderId:k ‖ escrow:k ‖ generation:u64 ‖ lastSlot:u64` |
| 13 | Each side’s order context followed by the same `C_lot:k` |
| 14–16 | `venueKey:k ‖ oldState:k ‖ newState:k ‖ winner:u64`, zero winner for pool |
| 17 | `venueKey:k ‖ oldState:k ‖ newState:k` |
| 18–20 | Same 96-byte prefix as 17, then `leaseId:k ‖ oldPositionCM:k ‖ beneficiary:k ‖ oldMaturity:u64 ‖ nextMaturity:u64` |
| 21 | Same 96-byte prefix as 17, then `config:56 ‖ ageSeconds:u64` |

### Sponsored withdrawal

For `[9]` use the payer key as context. For `[9] ‖ LE64(relayerFee)`, hash 64 bytes of program and vault plus 72 bytes of context into `S_DOMAIN` at statement offset 8. The unextended sponsored witness occupies 2,533 bytes, or 2,729 with `COV1`. The recipient account at index 3 must already be initialized for the selected mint. Independently check its intended owner. The fee account at index 12 must belong to signer 0. The owner of the recipient account need not sign or hold SOL. A priced withdrawal appends the oracle, then the epoch record if necessary.

Require `fee ≤ amountOut` and a positive gross withdrawal. The guest skips zero legs, measures both `TransferChecked` calls and verifies all three final balances. The liability decreases by the gross amount once. The wallet should require `fee < amountOut` for positive proceeds. **[Mechanized]** [Paymaster](../../lean/Smashies/Paymaster.lean) supplies `withdrawal_wire_formats`, `witness_wire_sizes_disjoint`, `paymaster_domain_binds_recipient_and_fee_or_collision` and `paymaster_u64_split_exact`.

### Commitment and settlement checks

Settlement requires a status-2 receipt for the action, the corresponding uploader and scratch digest, the saved statement hash and an active or archived root. It creates both spent records, appends the output pair and closes the scratch and receipt to their payer. A crossing uses two such sets and one vault. Deposit and withdrawal update the selected aggregate liability and require reserve coverage after transfer.

Creation saves `cm1` as escrow and starts generation and last slot at zero. Live orders must match vault, ID, policy, status and context. Fill and crossing require price, confidence and slot equal to the observation. For action 5, the guest checks the existing pool against the vault and replaces its nonzero commitment with the distinct nonzero instruction digest. The reserve arithmetic is a private witness obligation. Cancellation reads Clock. Completion increments generation and records the execution slot. Branch 128 keeps the order active and replaces escrow with `cm1`. Other fills and cancellations set a terminal status. The guest cannot infer the private policy from the commitment.

A venue transition binds the registered key, checks a nonzero new digest and replaces the state commitment. The guest accepts only asset 0 or 1 for action 8 and fixes collateral to asset 0 (A) for actions 9 and 10. This check is stricter than the generic statement decoder. Market creation requires a positive strike and future end. Mint precedes the end. Redeem requires a current observation at or after the end. On first resolution the winner is 2 when `priceE6 − confE6 ≥ strike` or 3 when `priceE6 + confE6 < strike`. An overlapping interval postpones resolution. Later redemptions retain the recorded winner.

## Transaction size

The [v1 serializer](../../web/solana-tx.js) enforces the **SIMD-0296 4,096-byte** packet budget including signatures. The browser uses version byte `81` hex and one instruction. It encodes three header counts, a `u32` resource mask `0x0c`, recent blockhash, instruction and key counts, sorted keys, two `u32` limits (1,400,000 CU and 67,108,864 loaded bytes), program index, account count, `u16` data length, account indices, data and signature slots. A zeroed slot reserves space for signing. It carries no authority.

With `n` distinct keys including the program, `m` instruction account indices, `b` data bytes including opcode and `s` signers, the size is `42 + 32n + 8 + 4 + m + b + 64s`. For a proof write use `n = 4`, `m = 3`, `b = 10 + payload` and two signers on the first write, one thereafter. At 3,700 payload bytes the first packet is 4,023 bytes and subsequent full packets are 3,959. The last 3,328 bytes fit in 3,587. Nine uploads cover the proof.

The first transaction targets the System Program. Its instruction data is `0:u32 ‖ lamports:u64 ‖ SCRATCH_LEN:u64 ‖ owner:k`. Use the bank's rent requirement for the full allocation. The browser provides an unsigned simulation with sample rent. A caller using live routes must supply accurate funding, fresh keys and signatures. Repeated continuations with the same accounts, data and blockhash would duplicate a message. Use distinct blockhashes and check each confirmed cursor. Track the strict settlement slot separately.

**[Mechanized]** `PlsUnitsAndDerived.v1_bytes_formula` and `staged_verification_scratch_and_v1_packet_plan_exact` cover the following template. A Limit plan has 25 packets and 40,385 bytes with signature slots. Creation uses 332 bytes. The nine writes total 35,323. Seal uses 217, Stage 1 start 604, eight Stage 1 continuations and four Stage 2 calls 283 each, and settlement 513. See [measurements](AUDIT_AND_PROOFS.md#guest-measurements). Exclude reusable key and cone setup. At the same chunk size those need 527 and 104 writes respectively.

## Loader and executable

The aligned loader input starts with an eight-byte account count. For each full record, byte 0 is `ff`, bytes 1, 2 and 3 mark signer, writable and executable, key starts at 8, owner at 40, lamports at 72, data length at 80 and data at 88. [World](../../lean/Smashies/World.lean) defines the resize allowance and next aligned offset. A duplicate uses an eight-byte stub. After all accounts come instruction-data length (`u64`), instruction data and program ID. These loader bytes are outside the signed-packet calculation.

[Emitted ELF](../../lean/Smashies/Emit.lean) is ELF64 little-endian sBPFv3. [SbpfDecode](../../lean/Smashies/SbpfDecode.lean) checks the mapped segments and decodes slots. Machine ID is 247, flags 3, ELF header length 64 and program-header length 56. Checked assembly requires entry slot zero and equality with the assembled slots. [SpliffPages](../../lean/Smashies/SpliffPages.lean) defines the read-only prefix as eight empty roots `E0…E7` followed by the two 32-byte digests for VK and cone. A table at 320 holds 32,769 `u32` byte offsets into the cone. The first 32,768 are row starts beginning at 8. The terminal sentinel is `384706`, the exclusive end of the final row.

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
shasum -a 256 target/deploy/smashies.so "$checkdir/smashies.so"
./lean/.lake/build/bin/smashies-cli emit-spliff-artifacts "$checkdir"
shasum -a 256 "$checkdir/spliff_vk.bin" "$checkdir/spliff_cone.bin"
```

`verify-elf` parses the image, checks its decoded code, rebuilds the Lean program and requires both hash and byte equality. For a second check independent of ELF packaging, use the deterministic Limit fixture in the same shell.

```sh
./lean/.lake/build/bin/smashies-cli fixture-spliff "$checkdir/limit" limit
shasum -a 256 "$checkdir/limit/statement.bin" "$checkdir/limit/proof.bin"
```

The 2,653-byte private fixture at `ccc69af` uses public test secrets. With its `seed.bin`, the Lean and JavaScript provers produced the same proof bytes.

| File | SHA-256 |
|---|---|
| `statement.bin` | `317fda427adb7ba150be9a8e6a6112dc7e392c8f4b0c30d54f7a284145d5fe56` |
| `proof.bin` | `5ea318a8a42ccb259b8b3a5c63129afe06ed55f63aab5f1683e4eb9c38cee1ae` |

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
