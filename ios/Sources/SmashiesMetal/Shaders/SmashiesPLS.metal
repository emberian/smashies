// SPDX-License-Identifier: AGPL-3.0-only
// Native Apple Silicon Metal Shading Language (MSL 3.0+) kernels for Smashies.
//
// Because Apple MSL natively supports 64-bit unsigned integer arithmetic (`uint64_t`),
// four canonical P_LS = 2^31 - 399 = 2,147,483,249 products plus a canonical accumulator
// satisfy:
//   (P_LS - 1) + 4 * (P_LS - 1)^2 = 18,446,737,203,910,001,264 < 2^64
// enabling exact lazy-4 modular accumulation directly in `uint64_t` with zero overflow.

#include <metal_stdlib>
using namespace metal;

constant uint32_t P_LS = 2147483249u;
constant uint64_t P_LS_U64 = 2147483249ull;
constant uint32_t PIR_DELTA = 8388606u;   // floor(P_LS / 256)
constant uint32_t PIR_RADIUS = 4194303u;  // floor(PIR_DELTA / 2)
constant uint32_t STEALTH_EDGE = 536870812u; // floor((P_LS - 1) / 4) = P_LS >> 2
constant uint32_t REV3[8] = {0u, 4u, 2u, 6u, 1u, 5u, 3u, 7u};

// One invocation per row. A bit selects all 14 signed weights with a
// mask. Each sum lies in [-16256, 16256] even with all 128 columns set.
kernel void pls_fold_rows(
    device const uint4* rows [[buffer(0)]],
    device const int* weights [[buffer(1)]],
    device short* out [[buffer(2)]],
    constant uint& scheduled [[buffer(3)]],
    uint row [[thread_position_in_grid]])
{
    uint4 bits = rows[row];
    int sums[14] = {};
    for (uint col = 0; col < scheduled; ++col) {
        int mask = -int((bits[col >> 5] >> (col & 31u)) & 1u);
        for (uint j = 0; j < 14; ++j) sums[j] += weights[14 * col + j] & mask;
    }
    for (uint j = 0; j < 14; ++j) out[14 * row + j] = short(sums[j]);
}

inline uint32_t pls_canon(uint32_t x) {
    return x >= P_LS ? (x - P_LS) : x;
}

inline uint32_t pls_from_i32(int32_t x) {
    return (uint32_t)(x < 0 ? (x + (int32_t)P_LS) : x);
}

inline uint32_t pls_add(uint32_t a, uint32_t b) {
    return pls_canon(a + b);
}

inline uint32_t pls_sub(uint32_t a, uint32_t b) {
    return pls_canon(a + P_LS - b);
}

// Exact division-free modular reduction of any uint64_t x in [0, 2^64 - 1] mod P_LS = 2^31 - 399.
// Since 2^31 == 399 (mod P_LS) and 2^62 == 399^2 = 159,201 (mod P_LS):
//   t = (x & 0x7fffffff) + 399 * ((x >> 31) & 0x7fffffff) + 159201 * (x >> 62)  < 401 * 2^31
//   u = (t & 0x7fffffff) + 399 * (t >> 31)                                      < 2 * P_LS
// One conditional subtract produces the exact canonical residue in [0, P_LS - 1].
inline uint64_t pls_reduce_u64(uint64_t x) {
    uint64_t t = (x & 0x7fffffffull)
        + 399ull * ((x >> 31u) & 0x7fffffffull)
        + 159201ull * (x >> 62u);
    uint64_t u = (t & 0x7fffffffull) + 399ull * (t >> 31u);
    return u >= P_LS_U64 ? (u - P_LS_U64) : u;
}

inline uint32_t pls_mul(uint32_t a, uint32_t b) {
    return (uint32_t)pls_reduce_u64((uint64_t)a * (uint64_t)b);
}

inline uint64_t pls_lazy4(
    uint64_t acc,
    uint32_t a0, uint32_t b0,
    uint32_t a1, uint32_t b1,
    uint32_t a2, uint32_t b2,
    uint32_t a3, uint32_t b3
) {
    uint64_t sum = acc
        + (uint64_t)a0 * (uint64_t)b0
        + (uint64_t)a1 * (uint64_t)b1
        + (uint64_t)a2 * (uint64_t)b2
        + (uint64_t)a3 * (uint64_t)b3;
    return pls_reduce_u64(sum);
}

// ---------------------------------------------------------------------------
// 1. Batched 8-slot partial NTT + cyclic slot window expansion
// ---------------------------------------------------------------------------
// Grid: (256 * 32 = 8192, blockCount, 1)
// Each thread transforms one fixed degree k in [0, 32) across all 8 slots of one ring.
// Public-schedule padding interval [gap.x, gap.y) is skipped; blinding rings [250, 256)
// are always transformed.
kernel void pls_ntt_transform_batch(
    device const int32_t* src [[buffer(0)]],
    device const uint32_t* tables [[buffer(1)]],   // twist[8], roots[8], zetas[8]
    device uint32_t* expanded [[buffer(2)]],       // blockCount * 256 * 512
    device const uint2* gaps [[buffer(3)]],        // (beginRing, endRing) per block
    uint2 gid [[thread_position_in_grid]]
) {
    uint ring = gid.x >> 5u;
    uint k = gid.x & 31u;
    uint blk = gid.y;

    uint2 gap = gaps[blk];
    if (ring >= gap.x && ring < gap.y) {
        return;
    }

    uint base = (blk * 256u + ring) * 256u;

    uint32_t a[8];
    for (uint i = 0u; i < 8u; ++i) {
        uint32_t v = pls_from_i32(src[base + i * 32u + k]);
        a[REV3[i]] = pls_mul(v, tables[i]);
    }

    for (uint stride = 1u; stride < 8u; stride <<= 1u) {
        for (uint i = 0u; i < 8u; i += (stride << 1u)) {
            for (uint j = 0u; j < stride; ++j) {
                uint32_t w = tables[8u + (j * 4u) / stride];
                uint32_t x = a[i + j];
                uint32_t y = pls_mul(a[i + j + stride], w);
                a[i + j] = pls_add(x, y);
                a[i + j + stride] = pls_sub(x, y);
            }
        }
    }

    uint outBase = base * 2u;
    for (uint i = 0u; i < 8u; ++i) {
        uint pos = outBase + i * 64u + k;
        expanded[pos] = pls_mul(a[i], tables[16u + i]);
        expanded[pos + 32u] = a[i];
    }
}

// ---------------------------------------------------------------------------
// 2. Batched SPLIFF_KAPPA = 7, 1,792-coord Module-SIS blockCommit
// ---------------------------------------------------------------------------
// Grid: (1792, blockCount, 1)
// Computes A_blk (7 x 256 rings) * expanded (256 rings) in slot-product form.
// Skips only public padding rings [gap.x, gap.y); preserves all 6 blinding rings.
kernel void pls_block_commit_batch(
    device const uint32_t* expanded [[buffer(0)]],
    device const uint32_t* key [[buffer(1)]],      // 7 * 256 * 256 = 458,752 words
    device uint32_t* dst [[buffer(2)]],            // blockCount * 1792
    device const uint2* gaps [[buffer(3)]],
    uint2 gid [[thread_position_in_grid]]
) {
    uint coord = gid.x; // 0 .. 1791
    uint blk = gid.y;
    if (coord >= 1792u) {
        return;
    }

    uint row = coord >> 8u;     // 0 .. 6
    uint slot = coord & 224u;   // 0, 32, ..., 224
    uint k = coord & 31u;       // 0 .. 31
    uint2 gap = gaps[blk];

    uint64_t acc = 0ull;
    uint keyRowBase = row * 65536u + slot;
    uint expBlkBase = blk * 131072u + slot * 2u + 32u + k;

    for (uint r = 0u; r < 256u; ++r) {
        if (r >= gap.x && r < gap.y) {
            continue;
        }
        uint left = keyRowBase + r * 256u;
        uint right = expBlkBase + r * 512u;

        for (uint j = 0u; j < 32u; j += 4u) {
            acc = pls_lazy4(
                acc,
                key[left + j],      expanded[right - j],
                key[left + j + 1u], expanded[right - j - 1u],
                key[left + j + 2u], expanded[right - j - 2u],
                key[left + j + 3u], expanded[right - j - 3u]
            );
        }
    }

    dst[blk * 1792u + coord] = (uint32_t)acc;
}

// ---------------------------------------------------------------------------
// 2b. Repack child roots into 8 balanced radix-15 digits for parent blocks
// ---------------------------------------------------------------------------
kernel void pls_pack_roots(
    device const uint32_t* roots [[buffer(0)]],
    device int32_t* dst [[buffer(1)]],
    constant uint32_t& count [[buffer(2)]],
    uint gid [[thread_position_in_grid]]
) {
    if (gid >= count) {
        return;
    }
    int32_t word = (int32_t)roots[gid];
    int32_t x = word - (word > (int32_t)(P_LS >> 1u) ? (int32_t)P_LS : 0);
    uint pos = (gid / 8000u) * 65536u + (gid % 8000u) * 8u;
    for (uint j = 0u; j < 8u; ++j) {
        int32_t r = (x + 7) % 15;
        int32_t d = (r < 0 ? (r + 15) : r) - 7;
        dst[pos + j] = d;
        x = (x - d) / 15;
    }
}

// ---------------------------------------------------------------------------
// 3. DiversifiedStealth rank-2 Ring256 (X^256 = -1) batched trial decryption
// ---------------------------------------------------------------------------
// Dispatch: `count` threadgroups of 256 threads each (1 thread per coefficient k).
// Each ciphertext is 3,088 bytes = 772 uint32 words: u0[256], u1[256], v[256], masked[4].
// Outputs 8 uint32 words (32-byte candidate message m) per ciphertext.
kernel void pls_stealth_scan_batch(
    device const uint32_t* ciphers [[buffer(0)]],
    device const int32_t* secretIn [[buffer(1)]],  // s0[256], s1[256]
    device uint32_t* outMsgs [[buffer(2)]],        // count * 8 uint32 words
    device atomic_uint* invalidFlag [[buffer(3)]], // set to 1 if any ring word >= P_LS
    uint tgId [[threadgroup_position_in_grid]],
    uint k [[thread_index_in_threadgroup]]
) {
    threadgroup uint2 coeffs[512];
    threadgroup uint2 secret[256];
    threadgroup uint32_t bits[256];

    uint base = tgId * 772u;
    uint32_t u0k = ciphers[base + k];
    uint32_t u1k = ciphers[base + 256u + k];
    uint32_t vk = ciphers[base + 512u + k];
    if (u0k >= P_LS || u1k >= P_LS || vk >= P_LS) {
        atomic_store_explicit(invalidFlag, 1u, memory_order_relaxed);
    }
    uint2 u = uint2(u0k, u1k);
    coeffs[k] = uint2(pls_sub(0u, u.x), pls_sub(0u, u.y));
    coeffs[k + 256u] = u;
    secret[k] = uint2(pls_from_i32(secretIn[k]), pls_from_i32(secretIn[256u + k]));

    threadgroup_barrier(mem_flags::mem_threadgroup);

    uint64_t acc = 0ull;
    for (uint j = 0u; j < 256u; j += 2u) {
        uint2 v0 = coeffs[256u + k - j];
        uint2 s0 = secret[j];
        uint2 v1 = coeffs[255u + k - j];
        uint2 s1 = secret[j + 1u];
        acc = pls_lazy4(acc, s0.x, v0.x, s0.y, v0.y, s1.x, v1.x, s1.y, v1.y);
    }

    uint32_t x = pls_sub(vk, (uint32_t)acc);
    bits[k] = (x > STEALTH_EDGE && x < (P_LS - STEALTH_EDGE)) ? 1u : 0u;

    threadgroup_barrier(mem_flags::mem_threadgroup);

    if (k < 8u) {
        uint32_t word = 0u;
        uint offset = k * 32u;
        for (uint i = 0u; i < 32u; ++i) {
            word |= (bits[offset + i] << i);
        }
        outMsgs[tgId * 8u + k] = word;
    }
}

// ---------------------------------------------------------------------------
// 4a. EpochPIR 256-entry inner products (standalone server or client pass)
// ---------------------------------------------------------------------------
kernel void pls_epoch_pir_inner(
    device const int32_t* rows [[buffer(0)]],      // rowCount * 256
    device const int32_t* vec [[buffer(1)]],       // 256
    device uint32_t* dst [[buffer(2)]],            // rowCount
    constant uint32_t& rowCount [[buffer(3)]],
    uint row [[thread_position_in_grid]]
) {
    if (row >= rowCount) {
        return;
    }
    uint base = row * 256u;
    uint64_t acc = 0ull;
    for (uint j = 0u; j < 256u; j += 4u) {
        acc = pls_lazy4(
            acc,
            pls_from_i32(rows[base + j]),      pls_from_i32(vec[j]),
            pls_from_i32(rows[base + j + 1u]), pls_from_i32(vec[j + 1u]),
            pls_from_i32(rows[base + j + 2u]), pls_from_i32(vec[j + 2u]),
            pls_from_i32(rows[base + j + 3u]), pls_from_i32(vec[j + 3u])
        );
    }
    dst[row] = (uint32_t)acc;
}

// ---------------------------------------------------------------------------
// 4b. EpochPIR fused 1568 x 256 negacyclic Toeplitz evaluation + byte decode
// ---------------------------------------------------------------------------
// Evaluates both the online query inner product and the client negacyclic-rotated
// hint inner product for all 1568 shard byte rows in parallel, subtracts v[row, rot],
// and decodes each recovered shard byte via floor(((phase + delta/2) mod P_LS) / delta).
kernel void pls_epoch_pir_batch(
    device const int32_t* dbRows [[buffer(0)]],    // rowCount * 256 (0..255)
    device const int32_t* uMatrix [[buffer(1)]],   // rowCount * 256 (0..<P_LS)
    device const uint32_t* vAtRot [[buffer(2)]],   // rowCount
    device const int32_t* query [[buffer(3)]],     // 256
    device const int32_t* zWeights [[buffer(4)]],  // 256 signed rotation weights
    device uint32_t* outDecoded [[buffer(5)]],     // rowCount decoded byte values (0..255 or >255 on overflow)
    device uint32_t* outOnline [[buffer(6)]],      // rowCount server online products
    device uint32_t* outHint [[buffer(7)]],        // rowCount client hint products
    constant uint32_t& rowCount [[buffer(8)]],
    uint row [[thread_position_in_grid]]
) {
    if (row >= rowCount) {
        return;
    }

    uint base = row * 256u;
    uint64_t onlineAcc = 0ull;
    uint64_t hintAcc = 0ull;

    for (uint j = 0u; j < 256u; j += 4u) {
        onlineAcc = pls_lazy4(
            onlineAcc,
            pls_from_i32(dbRows[base + j]),      pls_from_i32(query[j]),
            pls_from_i32(dbRows[base + j + 1u]), pls_from_i32(query[j + 1u]),
            pls_from_i32(dbRows[base + j + 2u]), pls_from_i32(query[j + 2u]),
            pls_from_i32(dbRows[base + j + 3u]), pls_from_i32(query[j + 3u])
        );
        hintAcc = pls_lazy4(
            hintAcc,
            pls_from_i32(uMatrix[base + j]),      pls_from_i32(zWeights[j]),
            pls_from_i32(uMatrix[base + j + 1u]), pls_from_i32(zWeights[j + 1u]),
            pls_from_i32(uMatrix[base + j + 2u]), pls_from_i32(zWeights[j + 2u]),
            pls_from_i32(uMatrix[base + j + 3u]), pls_from_i32(zWeights[j + 3u])
        );
    }

    uint32_t online = (uint32_t)onlineAcc;
    uint32_t hint = (uint32_t)hintAcc;
    outOnline[row] = online;
    outHint[row] = hint;

    uint32_t phase = pls_add(pls_sub(online, vAtRot[row]), hint);
    uint32_t shifted = pls_canon(phase + PIR_RADIUS);
    outDecoded[row] = shifted / PIR_DELTA;
}

// ---------------------------------------------------------------------------
// 5. Direct arithmetic verification kernel for lazy-4 uint64 edge cases
// ---------------------------------------------------------------------------
kernel void pls_arithmetic_check(
    device const uint32_t* triples [[buffer(0)]],  // count * 3: (a, b, repeats)
    device uint32_t* out [[buffer(1)]],            // count * 2: (a*b mod P, repeats*a*b mod P)
    constant uint32_t& count [[buffer(2)]],
    uint idx [[thread_position_in_grid]]
) {
    if (idx >= count) {
        return;
    }
    uint32_t a = triples[idx * 3u];
    uint32_t b = triples[idx * 3u + 1u];
    uint32_t reps = triples[idx * 3u + 2u];

    out[idx * 2u] = pls_mul(a, b);

    uint64_t acc = 0ull;
    uint32_t full = reps >> 2u;
    for (uint32_t i = 0u; i < full; ++i) {
        acc = pls_lazy4(acc, a, b, a, b, a, b, a, b);
    }
    uint32_t rem = reps & 3u;
    uint32_t a0 = rem > 0u ? a : 0u;
    uint32_t a1 = rem > 1u ? a : 0u;
    uint32_t a2 = rem > 2u ? a : 0u;
    acc = pls_lazy4(acc, a0, b, a1, b, a2, b, 0u, 0u);
    out[idx * 2u + 1u] = (uint32_t)acc;
}
