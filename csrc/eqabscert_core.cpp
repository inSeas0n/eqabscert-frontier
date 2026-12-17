#define EQABSCERT_BUILD_DLL
#include "eqabscert_core.h"

#include <immintrin.h>
#include <limits.h>
#include <stdlib.h>
#include <string.h>

#include <algorithm>
#include <cstdint>
#include <vector>

#ifdef _MSC_VER
#include <intrin.h>
#include <malloc.h>
#endif

namespace {

inline void* alloc_aligned64(size_t bytes) {
    if (bytes == 0) {
        bytes = 64;
    }
    const size_t padded = (bytes + 63u) & ~size_t(63u);
#ifdef _MSC_VER
    return _aligned_malloc(padded, 64);
#else
    void* ptr = nullptr;
    if (posix_memalign(&ptr, 64, padded) != 0) {
        return nullptr;
    }
    return ptr;
#endif
}

inline void free_aligned64(void* ptr) {
    if (!ptr) {
        return;
    }
#ifdef _MSC_VER
    _aligned_free(ptr);
#else
    free(ptr);
#endif
}

#if defined(_MSC_VER) || defined(__AVX512F__)
#define EQABS_USE_AVX512F 1
using EqAbsVec512 = __m512i;
#else
#define EQABS_USE_AVX512F 0
struct alignas(64) EqAbsVec512 {
    uint64_t w[8];
};
#endif

struct AlignedVecBuffer {
    EqAbsVec512* data = nullptr;
    size_t count = 0;

    explicit AlignedVecBuffer(size_t n) : count(n) {
        data = static_cast<EqAbsVec512*>(alloc_aligned64(n * sizeof(EqAbsVec512)));
    }
    ~AlignedVecBuffer() {
        free_aligned64(data);
    }
    AlignedVecBuffer(const AlignedVecBuffer&) = delete;
    AlignedVecBuffer& operator=(const AlignedVecBuffer&) = delete;
};

int32_t validate_hypergraph(
    int32_t num_classes,
    int32_t num_nodes,
    const int32_t* node_heads,
    const int32_t* child_offsets,
    const int32_t* child_indices
) {
    if (num_classes <= 0 || num_nodes < 0) {
        return -1;
    }
    if (num_nodes == 0) {
        return 0;
    }
    if (!node_heads || !child_offsets) {
        return -1;
    }
    if (child_offsets[0] != 0) {
        return -2;
    }
    for (int32_t i = 0; i < num_nodes; ++i) {
        if (node_heads[i] < 0 || node_heads[i] >= num_classes) {
            return -2;
        }
        const int32_t s = child_offsets[i];
        const int32_t e = child_offsets[i + 1];
        if (e < s) {
            return -2;
        }
    }
    const int32_t total_children = child_offsets[num_nodes];
    if (total_children > 0 && !child_indices) {
        return -1;
    }
    for (int32_t j = 0; j < total_children; ++j) {
        if (child_indices[j] < 0 || child_indices[j] >= num_classes) {
            return -2;
        }
    }
    return 0;
}

inline uint8_t interval_is_nz(const EqAbsInterval& iv) {
    if (iv.is_bot) {
        return 1;
    }
    if (!iv.lo_neg_inf && iv.lo > 0) {
        return 1;
    }
    if (!iv.hi_pos_inf && iv.hi < 0) {
        return 1;
    }
    return 0;
}

inline EqAbsInterval make_bot() {
    EqAbsInterval r{};
    r.is_bot = 1;
    r.nz = 1;
    return r;
}

inline EqAbsInterval make_valid(int64_t lo, int64_t hi, uint8_t lo_neg_inf, uint8_t hi_pos_inf) {
    if (!lo_neg_inf && !hi_pos_inf && lo > hi) {
        return make_bot();
    }
    EqAbsInterval r{};
    r.lo = lo_neg_inf ? 0 : lo;
    r.hi = hi_pos_inf ? 0 : hi;
    r.is_bot = 0;
    r.lo_neg_inf = lo_neg_inf;
    r.hi_pos_inf = hi_pos_inf;
    r.nz = interval_is_nz(r);
    return r;
}

inline EqAbsInterval scalar_meet(const EqAbsInterval& a, const EqAbsInterval& b) {
    if (a.is_bot || b.is_bot) {
        return make_bot();
    }
    uint8_t lo_inf = 0;
    int64_t lo = 0;
    if (a.lo_neg_inf && b.lo_neg_inf) {
        lo_inf = 1;
    } else if (a.lo_neg_inf) {
        lo = b.lo;
    } else if (b.lo_neg_inf) {
        lo = a.lo;
    } else {
        lo = (a.lo >= b.lo) ? a.lo : b.lo;
    }

    uint8_t hi_inf = 0;
    int64_t hi = 0;
    if (a.hi_pos_inf && b.hi_pos_inf) {
        hi_inf = 1;
    } else if (a.hi_pos_inf) {
        hi = b.hi;
    } else if (b.hi_pos_inf) {
        hi = a.hi;
    } else {
        hi = (a.hi <= b.hi) ? a.hi : b.hi;
    }
    return make_valid(lo, hi, lo_inf, hi_inf);
}

inline EqAbsInterval scalar_join(const EqAbsInterval& a, const EqAbsInterval& b) {
    if (a.is_bot) {
        EqAbsInterval r = b;
        r.nz = interval_is_nz(r);
        return r;
    }
    if (b.is_bot) {
        EqAbsInterval r = a;
        r.nz = interval_is_nz(r);
        return r;
    }
    uint8_t lo_inf = (a.lo_neg_inf || b.lo_neg_inf) ? 1 : 0;
    int64_t lo = lo_inf ? 0 : ((a.lo <= b.lo) ? a.lo : b.lo);
    uint8_t hi_inf = (a.hi_pos_inf || b.hi_pos_inf) ? 1 : 0;
    int64_t hi = hi_inf ? 0 : ((a.hi >= b.hi) ? a.hi : b.hi);
    return make_valid(lo, hi, lo_inf, hi_inf);
}

inline EqAbsInterval scalar_widen(const EqAbsInterval& a, const EqAbsInterval& b) {
    if (a.is_bot) {
        EqAbsInterval r = b;
        r.nz = interval_is_nz(r);
        return r;
    }
    if (b.is_bot) {
        EqAbsInterval r = a;
        r.nz = interval_is_nz(r);
        return r;
    }
    uint8_t lo_inf = 0;
    int64_t lo = 0;
    if (a.lo_neg_inf || b.lo_neg_inf) {
        lo_inf = 1;
    } else if (b.lo < a.lo) {
        lo_inf = 1;
    } else {
        lo = a.lo;
    }

    uint8_t hi_inf = 0;
    int64_t hi = 0;
    if (a.hi_pos_inf || b.hi_pos_inf) {
        hi_inf = 1;
    } else if (a.hi < b.hi) {
        hi_inf = 1;
    } else {
        hi = a.hi;
    }
    return make_valid(lo, hi, lo_inf, hi_inf);
}

/* FIPS 180-4 SHA-256 constants */
static const uint32_t kSha256K[64] = {
    0x428a2f98u, 0x71374491u, 0xb5c0fbcfu, 0xe9b5dba5u,
    0x3956c25bu, 0x59f111f1u, 0x923f82a4u, 0xab1c5ed5u,
    0xd807aa98u, 0x12835b01u, 0x243185beu, 0x550c7dc3u,
    0x72be5d74u, 0x80deb1feu, 0x9bdc06a7u, 0xc19bf174u,
    0xe49b69c1u, 0xefbe4786u, 0x0fc19dc6u, 0x240ca1ccu,
    0x2de92c6fu, 0x4a7484aau, 0x5cb0a9dcu, 0x76f988dau,
    0x983e5152u, 0xa831c66du, 0xb00327c8u, 0xbf597fc7u,
    0xc6e00bf3u, 0xd5a79147u, 0x06ca6351u, 0x14292967u,
    0x27b70a85u, 0x2e1b2138u, 0x4d2c6dfcu, 0x53380d13u,
    0x650a7354u, 0x766a0abbu, 0x81c2c92eu, 0x92722c85u,
    0xa2bfe8a1u, 0xa81a664bu, 0xc24b8b70u, 0xc76c51a3u,
    0xd192e819u, 0xd6990624u, 0xf40e3585u, 0x106aa070u,
    0x19a4c116u, 0x1e376c08u, 0x2748774cu, 0x34b0bcb5u,
    0x391c0cb3u, 0x4ed8aa4au, 0x5b9cca4fu, 0x682e6ff3u,
    0x748f82eeu, 0x78a5636fu, 0x84c87814u, 0x8cc70208u,
    0x90befffau, 0xa4506cebu, 0xbef9a3f7u, 0xc67178f2u
};

inline uint32_t rotr32(uint32_t x, uint32_t n) {
    return (x >> n) | (x << (32u - n));
}

void sha256_compress(uint32_t state[8], const uint8_t block[64]) {
    uint32_t w[64];
    for (int i = 0; i < 16; ++i) {
        w[i] = (uint32_t(block[4 * i]) << 24) |
               (uint32_t(block[4 * i + 1]) << 16) |
               (uint32_t(block[4 * i + 2]) << 8) |
               uint32_t(block[4 * i + 3]);
    }
    for (int i = 16; i < 64; ++i) {
        const uint32_t s0 = rotr32(w[i - 15], 7) ^ rotr32(w[i - 15], 18) ^ (w[i - 15] >> 3);
        const uint32_t s1 = rotr32(w[i - 2], 17) ^ rotr32(w[i - 2], 19) ^ (w[i - 2] >> 10);
        w[i] = w[i - 16] + s0 + w[i - 7] + s1;
    }
    uint32_t a = state[0], b = state[1], c = state[2], d = state[3];
    uint32_t e = state[4], f = state[5], g = state[6], h = state[7];
    for (int i = 0; i < 64; ++i) {
        const uint32_t S1 = rotr32(e, 6) ^ rotr32(e, 11) ^ rotr32(e, 25);
        const uint32_t ch = (e & f) ^ ((~e) & g);
        const uint32_t t1 = h + S1 + ch + kSha256K[i] + w[i];
        const uint32_t S0 = rotr32(a, 2) ^ rotr32(a, 13) ^ rotr32(a, 22);
        const uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
        const uint32_t t2 = S0 + maj;
        h = g;
        g = f;
        f = e;
        e = d + t1;
        d = c;
        c = b;
        b = a;
        a = t1 + t2;
    }
    state[0] += a;
    state[1] += b;
    state[2] += c;
    state[3] += d;
    state[4] += e;
    state[5] += f;
    state[6] += g;
    state[7] += h;
}

}  // namespace

extern "C" {

EQABS_API int32_t eqabs_version_info(int32_t* out_avx512f) {
    int32_t avx512f = 0;
#ifdef _MSC_VER
    int cpu_info[4] = {0, 0, 0, 0};
    __cpuidex(cpu_info, 7, 0);
    avx512f = (cpu_info[1] & (1 << 16)) ? 1 : 0;
#elif defined(__AVX512F__)
    avx512f = 1;
#endif
    if (out_avx512f) {
        *out_avx512f = avx512f;
    }
    return (1 << 16);
}

EQABS_API int32_t eqabs_b_reach_without_avx512(
    int32_t num_classes,
    int32_t num_nodes,
    const int32_t* node_heads,
    const int32_t* child_offsets,
    const int32_t* child_indices,
    int32_t forbid_class,
    uint8_t* out_reach_mask,
    int32_t* out_discovery_tiers
) {
    const int32_t vrc = validate_hypergraph(
        num_classes, num_nodes, node_heads, child_offsets, child_indices
    );
    if (vrc != 0) {
        return vrc;
    }
    if (!out_reach_mask || !out_discovery_tiers) {
        return -1;
    }

    const size_t num_vecs = static_cast<size_t>((num_classes + 511) / 512);
    AlignedVecBuffer reach_prev(num_vecs);
    AlignedVecBuffer reach_next(num_vecs);
    if (!reach_prev.data || !reach_next.data) {
        return -3;
    }

#if EQABS_USE_AVX512F
    const __m512i zero = _mm512_setzero_si512();
    for (size_t v = 0; v < num_vecs; ++v) {
        _mm512_store_si512(reach_prev.data + v, zero);
        _mm512_store_si512(reach_next.data + v, zero);
    }
#else
    memset(reach_prev.data, 0, num_vecs * sizeof(EqAbsVec512));
    memset(reach_next.data, 0, num_vecs * sizeof(EqAbsVec512));
#endif
    for (int32_t c = 0; c < num_classes; ++c) {
        out_reach_mask[c] = 0;
        out_discovery_tiers[c] = -1;
    }

    auto* prev_u64 = reinterpret_cast<uint64_t*>(reach_prev.data);
    auto* next_u64 = reinterpret_cast<uint64_t*>(reach_next.data);

    for (int32_t tier = 1; tier <= num_classes; ++tier) {
#if EQABS_USE_AVX512F
        for (size_t v = 0; v < num_vecs; ++v) {
            _mm512_store_si512(reach_next.data + v, _mm512_load_si512(reach_prev.data + v));
        }
#else
        memcpy(reach_next.data, reach_prev.data, num_vecs * sizeof(EqAbsVec512));
#endif

        for (int32_t i = 0; i < num_nodes; ++i) {
            const int32_t h = node_heads[i];
            if (h == forbid_class) {
                continue;
            }
            if ((prev_u64[h >> 6] >> (h & 63)) & 1ull) {
                continue;
            }
            const int32_t s = child_offsets[i];
            const int32_t e = child_offsets[i + 1];
            bool all_ok = true;
            for (int32_t j = s; j < e; ++j) {
                const int32_t ch = child_indices[j];
                if (((prev_u64[ch >> 6] >> (ch & 63)) & 1ull) == 0ull) {
                    all_ok = false;
                    break;
                }
            }
            if (all_ok) {
                next_u64[h >> 6] |= (1ull << (h & 63));
                if (out_discovery_tiers[h] == -1) {
                    out_discovery_tiers[h] = tier;
                }
            }
        }

#if EQABS_USE_AVX512F
        __mmask8 diff_mask = 0;
        for (size_t v = 0; v < num_vecs; ++v) {
            const __m512i vp = _mm512_load_si512(reach_prev.data + v);
            const __m512i vn = _mm512_load_si512(reach_next.data + v);
            diff_mask |= _mm512_cmpneq_epi64_mask(vp, vn);
            _mm512_store_si512(reach_prev.data + v, vn);
        }
        if (diff_mask == 0) {
            break;
        }
#else
        bool changed = false;
        for (size_t v = 0; v < num_vecs; ++v) {
            for (int w = 0; w < 8; ++w) {
                if (reach_prev.data[v].w[w] != reach_next.data[v].w[w]) {
                    changed = true;
                    reach_prev.data[v].w[w] = reach_next.data[v].w[w];
                }
            }
        }
        if (!changed) {
            break;
        }
#endif
    }

    for (int32_t c = 0; c < num_classes; ++c) {
        out_reach_mask[c] = static_cast<uint8_t>((prev_u64[c >> 6] >> (c & 63)) & 1ull);
    }
    return 0;
}

EQABS_API int32_t eqabs_local_dead_sweep_avx512(
    int32_t num_classes,
    int32_t num_nodes,
    const int32_t* node_heads,
    const int32_t* child_offsets,
    const int32_t* child_indices,
    uint8_t* out_local_live_mask,
    uint8_t* out_reach_matrix
) {
    const int32_t vrc = validate_hypergraph(
        num_classes, num_nodes, node_heads, child_offsets, child_indices
    );
    if (vrc != 0) {
        return vrc;
    }
    if (num_nodes > 0 && !out_local_live_mask) {
        return -1;
    }

    /* CSR index: nodes grouped by head class for cache-friendly sweeping and tile readback. */
    std::vector<int32_t> head_counts(static_cast<size_t>(num_classes), 0);
    for (int32_t i = 0; i < num_nodes; ++i) {
        head_counts[static_cast<size_t>(node_heads[i])] += 1;
    }
    std::vector<int32_t> head_offsets(static_cast<size_t>(num_classes) + 1u, 0);
    for (int32_t c = 0; c < num_classes; ++c) {
        head_offsets[static_cast<size_t>(c) + 1u] =
            head_offsets[static_cast<size_t>(c)] + head_counts[static_cast<size_t>(c)];
    }
    std::vector<int32_t> head_nodes(static_cast<size_t>(num_nodes), 0);
    std::vector<int32_t> head_cursor = head_offsets;
    for (int32_t i = 0; i < num_nodes; ++i) {
        const size_t h = static_cast<size_t>(node_heads[i]);
        head_nodes[static_cast<size_t>(head_cursor[h]++)] = i;
    }

    /* Separate leaf nodes (always seed) from non-leaf nodes (propagated in wave rounds). */
    std::vector<int32_t> non_leaf_nodes;
    non_leaf_nodes.reserve(static_cast<size_t>(num_nodes));
    std::vector<uint8_t> has_leaf(static_cast<size_t>(num_classes), 0);
    for (int32_t i = 0; i < num_nodes; ++i) {
        if (child_offsets[i] == child_offsets[i + 1]) {
            has_leaf[static_cast<size_t>(node_heads[i])] = 1;
            out_local_live_mask[i] = 1;
        } else {
            non_leaf_nodes.push_back(i);
            out_local_live_mask[i] = 0;
        }
    }

    /* Reverse adjacency: for each class u, list of non-leaf nodes containing u as a child. */
    std::vector<int32_t> dep_counts(static_cast<size_t>(num_classes), 0);
    for (int32_t idx : non_leaf_nodes) {
        const int32_t s = child_offsets[idx];
        const int32_t e = child_offsets[idx + 1];
        for (int32_t j = s; j < e; ++j) {
            dep_counts[static_cast<size_t>(child_indices[j])] += 1;
        }
    }
    std::vector<int32_t> dep_offsets(static_cast<size_t>(num_classes) + 1u, 0);
    for (int32_t c = 0; c < num_classes; ++c) {
        dep_offsets[static_cast<size_t>(c) + 1u] =
            dep_offsets[static_cast<size_t>(c)] + dep_counts[static_cast<size_t>(c)];
    }
    std::vector<int32_t> dep_nodes(static_cast<size_t>(dep_offsets[static_cast<size_t>(num_classes)]), 0);
    std::vector<int32_t> dep_cursor = dep_offsets;
    for (int32_t idx : non_leaf_nodes) {
        const int32_t s = child_offsets[idx];
        const int32_t e = child_offsets[idx + 1];
        for (int32_t j = s; j < e; ++j) {
            const size_t ch = static_cast<size_t>(child_indices[j]);
            dep_nodes[static_cast<size_t>(dep_cursor[ch]++)] = idx;
        }
    }

    AlignedVecBuffer reach(static_cast<size_t>(num_classes));
    AlignedVecBuffer forbid_masks(static_cast<size_t>(num_classes));
    if (!reach.data || !forbid_masks.data) {
        return -3;
    }

#if EQABS_USE_AVX512F
    const __m512i zero = _mm512_setzero_si512();
    const __m512i all_ones = _mm512_set1_epi64(-1ll);
#endif
    std::vector<int32_t> worklist;
    std::vector<int32_t> next_worklist;
    worklist.reserve(static_cast<size_t>(num_classes));
    next_worklist.reserve(static_cast<size_t>(num_classes));
    std::vector<uint8_t> in_next(static_cast<size_t>(num_classes), 0);

    /* Process 512 forbidden classes simultaneously per 512-bit bitset tile! */
    for (int32_t c_base = 0; c_base < num_classes; c_base += 512) {
        const int32_t tile_len = std::min(512, num_classes - c_base);

        /* Build valid-lane mask for partial last tile (active bits 0 .. tile_len-1). */
        alignas(64) uint64_t tile_valid_u64[8] = {0, 0, 0, 0, 0, 0, 0, 0};
        for (int32_t k = 0; k < tile_len; ++k) {
            tile_valid_u64[k >> 6] |= (1ull << (k & 63));
        }
#if EQABS_USE_AVX512F
        const __m512i tile_valid = _mm512_load_si512(tile_valid_u64);

        worklist.clear();
        for (int32_t u = 0; u < num_classes; ++u) {
            __m512i fmask = tile_valid;
            if (u >= c_base && u < c_base + tile_len) {
                const int32_t k = u - c_base;
                alignas(64) uint64_t clear_u64[8] = {0, 0, 0, 0, 0, 0, 0, 0};
                clear_u64[k >> 6] = (1ull << (k & 63));
                const __m512i clear_bit = _mm512_load_si512(clear_u64);
                fmask = _mm512_andnot_si512(clear_bit, tile_valid);
            }
            _mm512_store_si512(forbid_masks.data + u, fmask);

            if (has_leaf[static_cast<size_t>(u)]) {
                _mm512_store_si512(reach.data + u, fmask);
                if (_mm512_cmpneq_epi64_mask(fmask, zero) != 0) {
                    worklist.push_back(u);
                }
            } else {
                _mm512_store_si512(reach.data + u, zero);
            }
        }

        /* Event-driven 512-way AVX-512F worklist propagation to exact least fixpoint. */
        while (!worklist.empty()) {
            next_worklist.clear();
            for (int32_t changed_u : worklist) {
                const int32_t ds = dep_offsets[static_cast<size_t>(changed_u)];
                const int32_t de = dep_offsets[static_cast<size_t>(changed_u) + 1u];
                for (int32_t di = ds; di < de; ++di) {
                    const int32_t nidx = dep_nodes[static_cast<size_t>(di)];
                    const int32_t h = node_heads[nidx];
                    const __m512i old_h = _mm512_load_si512(reach.data + h);
                    const __m512i fmask_h = _mm512_load_si512(forbid_masks.data + h);
                    /* Fast skip if h has already reached every permitted lane in this tile. */
                    if (_mm512_cmpneq_epi64_mask(old_h, fmask_h) == 0) {
                        continue;
                    }
                    __m512i acc = fmask_h;
                    const int32_t cs = child_offsets[nidx];
                    const int32_t ce = child_offsets[nidx + 1];
                    for (int32_t cj = cs; cj < ce; ++cj) {
                        acc = _mm512_and_si512(acc, _mm512_load_si512(reach.data + child_indices[cj]));
                        if (_mm512_cmpneq_epi64_mask(acc, zero) == 0) {
                            break;
                        }
                    }
                    const __m512i merged = _mm512_or_si512(old_h, acc);
                    if (_mm512_cmpneq_epi64_mask(merged, old_h) != 0) {
                        _mm512_store_si512(reach.data + h, merged);
                        if (!in_next[static_cast<size_t>(h)]) {
                            in_next[static_cast<size_t>(h)] = 1;
                            next_worklist.push_back(h);
                        }
                    }
                }
            }
            for (int32_t h : next_worklist) {
                in_next[static_cast<size_t>(h)] = 0;
            }
            worklist.swap(next_worklist);
        }
#else
        worklist.clear();
        for (int32_t u = 0; u < num_classes; ++u) {
            EqAbsVec512 fmask{};
            for (int w = 0; w < 8; ++w) fmask.w[w] = tile_valid_u64[w];
            if (u >= c_base && u < c_base + tile_len) {
                const int32_t k = u - c_base;
                fmask.w[k >> 6] &= ~(1ull << (k & 63));
            }
            forbid_masks.data[u] = fmask;
            if (has_leaf[static_cast<size_t>(u)]) {
                reach.data[u] = fmask;
                uint64_t any = 0;
                for (int w = 0; w < 8; ++w) any |= fmask.w[w];
                if (any != 0) worklist.push_back(u);
            } else {
                for (int w = 0; w < 8; ++w) reach.data[u].w[w] = 0;
            }
        }
        while (!worklist.empty()) {
            next_worklist.clear();
            for (int32_t changed_u : worklist) {
                const int32_t ds = dep_offsets[static_cast<size_t>(changed_u)];
                const int32_t de = dep_offsets[static_cast<size_t>(changed_u) + 1u];
                for (int32_t di = ds; di < de; ++di) {
                    const int32_t nidx = dep_nodes[static_cast<size_t>(di)];
                    const int32_t h = node_heads[nidx];
                    const EqAbsVec512& old_h = reach.data[h];
                    const EqAbsVec512& fmask_h = forbid_masks.data[h];
                    bool eq_full = true;
                    for (int w = 0; w < 8; ++w) {
                        if (old_h.w[w] != fmask_h.w[w]) { eq_full = false; break; }
                    }
                    if (eq_full) continue;
                    EqAbsVec512 acc = fmask_h;
                    const int32_t cs = child_offsets[nidx];
                    const int32_t ce = child_offsets[nidx + 1];
                    for (int32_t cj = cs; cj < ce; ++cj) {
                        const EqAbsVec512& ch = reach.data[child_indices[cj]];
                        uint64_t any = 0;
                        for (int w = 0; w < 8; ++w) {
                            acc.w[w] &= ch.w[w];
                            any |= acc.w[w];
                        }
                        if (any == 0) break;
                    }
                    bool changed = false;
                    for (int w = 0; w < 8; ++w) {
                        const uint64_t m = old_h.w[w] | acc.w[w];
                        if (m != old_h.w[w]) {
                            reach.data[h].w[w] = m;
                            changed = true;
                        }
                    }
                    if (changed && !in_next[static_cast<size_t>(h)]) {
                        in_next[static_cast<size_t>(h)] = 1;
                        next_worklist.push_back(h);
                    }
                }
            }
            for (int32_t h : next_worklist) in_next[static_cast<size_t>(h)] = 0;
            worklist.swap(next_worklist);
        }
#endif

        /* Classify every non-leaf node whose head lies in [c_base, c_base + tile_len). */
        for (int32_t k = 0; k < tile_len; ++k) {
            const int32_t h = c_base + k;
            const int32_t word_idx = k >> 6;
            const uint64_t bit_mask = 1ull << (k & 63);
            const int32_t ns = head_offsets[static_cast<size_t>(h)];
            const int32_t ne = head_offsets[static_cast<size_t>(h) + 1u];
            for (int32_t ni = ns; ni < ne; ++ni) {
                const int32_t nidx = head_nodes[static_cast<size_t>(ni)];
                const int32_t cs = child_offsets[nidx];
                const int32_t ce = child_offsets[nidx + 1];
                if (cs == ce) {
                    out_local_live_mask[nidx] = 1;
                    continue;
                }
                bool live = true;
                for (int32_t cj = cs; cj < ce; ++cj) {
                    const int32_t ch = child_indices[cj];
                    const auto* r_u64 = reinterpret_cast<const uint64_t*>(reach.data + ch);
                    if ((r_u64[word_idx] & bit_mask) == 0ull) {
                        live = false;
                        break;
                    }
                }
                out_local_live_mask[nidx] = live ? 1 : 0;
            }
        }

        /* Optional full reachability matrix writeout [forbid * num_classes + u]. */
        if (out_reach_matrix) {
            for (int32_t u = 0; u < num_classes; ++u) {
                const auto* r_u64 = reinterpret_cast<const uint64_t*>(reach.data + u);
                for (int32_t k = 0; k < tile_len; ++k) {
                    const int32_t forbid = c_base + k;
                    const uint8_t bit = static_cast<uint8_t>((r_u64[k >> 6] >> (k & 63)) & 1ull);
                    out_reach_matrix[static_cast<size_t>(forbid) * static_cast<size_t>(num_classes) +
                                     static_cast<size_t>(u)] = bit;
                }
            }
        }
    }

#if EQABS_USE_AVX512F
    (void)all_ones;
#endif
    return 0;
}

EQABS_API int32_t eqabs_verify_rank_dag(
    int32_t num_classes,
    int32_t num_nodes,
    const int32_t* node_heads,
    const int32_t* child_offsets,
    const int32_t* child_indices,
    const int64_t* node_costs,
    int32_t root_class,
    int32_t num_active,
    const int32_t* active_classes,
    const int32_t* chosen_node_idx,
    const int64_t* class_ranks,
    int64_t claimed_cost,
    int64_t* out_computed_cost
) {
    const int32_t vrc = validate_hypergraph(
        num_classes, num_nodes, node_heads, child_offsets, child_indices
    );
    if (vrc != 0) {
        return vrc;
    }
    if (!node_costs || !active_classes || !chosen_node_idx || !class_ranks || !out_computed_cost) {
        return -1;
    }
    *out_computed_cost = -1;
    if (root_class < 0 || root_class >= num_classes || num_active <= 0) {
        return 0;
    }
    if (claimed_cost < 0) {
        return 0;
    }

    std::vector<uint8_t> is_active(static_cast<size_t>(num_classes), 0);
    for (int32_t i = 0; i < num_active; ++i) {
        const int32_t c = active_classes[i];
        if (c < 0 || c >= num_classes) {
            return 0;
        }
        if (is_active[static_cast<size_t>(c)]) {
            return 0; /* Duplicate active class rejected fail-closed. */
        }
        is_active[static_cast<size_t>(c)] = 1;
    }
    if (!is_active[static_cast<size_t>(root_class)]) {
        return 0;
    }

    int64_t total_cost = 0;
    bool structurally_valid = true;
    for (int32_t i = 0; i < num_active; ++i) {
        const int32_t c = active_classes[i];
        const int32_t nidx = chosen_node_idx[c];
        if (nidx < 0 || nidx >= num_nodes) {
            return 0;
        }
        if (node_heads[nidx] != c) {
            structurally_valid = false;
        }
        const int64_t cost = node_costs[nidx];
        if (cost < 0 || total_cost > (INT64_MAX - cost)) {
            return 0;
        }
        total_cost += cost;

        const int64_t rc = class_ranks[c];
        const int32_t cs = child_offsets[nidx];
        const int32_t ce = child_offsets[nidx + 1];
        for (int32_t cj = cs; cj < ce; ++cj) {
            const int32_t ch = child_indices[cj];
            if (ch < 0 || ch >= num_classes) {
                structurally_valid = false;
                continue;
            }
            if (!is_active[static_cast<size_t>(ch)]) {
                structurally_valid = false;
                continue;
            }
            if (!(class_ranks[ch] < rc)) {
                structurally_valid = false;
            }
        }
    }

    *out_computed_cost = total_cost;
    return (structurally_valid && total_cost == claimed_cost) ? 1 : 0;
}

EQABS_API int32_t eqabs_interval_join_meet_batch(
    int32_t count,
    const EqAbsInterval* lhs,
    const EqAbsInterval* rhs,
    EqAbsInterval* out_meet,
    EqAbsInterval* out_join,
    EqAbsInterval* out_widen
) {
    if (count < 0) {
        return -1;
    }
    if (count == 0) {
        return 0;
    }
    if (!lhs || !rhs || !out_meet || !out_join || !out_widen) {
        return -1;
    }

    int32_t i = 0;
#if EQABS_USE_AVX512F
    for (; i + 8 <= count; i += 8) {
        bool all_finite_non_bot = true;
        for (int k = 0; k < 8; ++k) {
            const EqAbsInterval& a = lhs[i + k];
            const EqAbsInterval& b = rhs[i + k];
            if (a.is_bot || b.is_bot || a.lo_neg_inf || a.hi_pos_inf ||
                b.lo_neg_inf || b.hi_pos_inf) {
                all_finite_non_bot = false;
                break;
            }
        }
        if (all_finite_non_bot) {
            alignas(64) int64_t a_lo[8], a_hi[8], b_lo[8], b_hi[8];
            for (int k = 0; k < 8; ++k) {
                a_lo[k] = lhs[i + k].lo;
                a_hi[k] = lhs[i + k].hi;
                b_lo[k] = rhs[i + k].lo;
                b_hi[k] = rhs[i + k].hi;
            }
            const __m512i val_a_lo = _mm512_load_si512(a_lo);
            const __m512i val_a_hi = _mm512_load_si512(a_hi);
            const __m512i val_b_lo = _mm512_load_si512(b_lo);
            const __m512i val_b_hi = _mm512_load_si512(b_hi);

            const __m512i m_lo_v = _mm512_max_epi64(val_a_lo, val_b_lo);
            const __m512i m_hi_v = _mm512_min_epi64(val_a_hi, val_b_hi);
            const __m512i j_lo_v = _mm512_min_epi64(val_a_lo, val_b_lo);
            const __m512i j_hi_v = _mm512_max_epi64(val_a_hi, val_b_hi);

            const __mmask8 w_lo_inf = _mm512_cmplt_epi64_mask(val_b_lo, val_a_lo);
            const __mmask8 w_hi_inf = _mm512_cmplt_epi64_mask(val_a_hi, val_b_hi);

            alignas(64) int64_t m_lo[8], m_hi[8], j_lo[8], j_hi[8];
            _mm512_store_si512(m_lo, m_lo_v);
            _mm512_store_si512(m_hi, m_hi_v);
            _mm512_store_si512(j_lo, j_lo_v);
            _mm512_store_si512(j_hi, j_hi_v);

            for (int k = 0; k < 8; ++k) {
                out_meet[i + k] = make_valid(m_lo[k], m_hi[k], 0, 0);
                out_join[i + k] = make_valid(j_lo[k], j_hi[k], 0, 0);
                const uint8_t wl = static_cast<uint8_t>((w_lo_inf >> k) & 1u);
                const uint8_t wh = static_cast<uint8_t>((w_hi_inf >> k) & 1u);
                out_widen[i + k] = make_valid(a_lo[k], a_hi[k], wl, wh);
            }
        } else {
            for (int k = 0; k < 8; ++k) {
                out_meet[i + k] = scalar_meet(lhs[i + k], rhs[i + k]);
                out_join[i + k] = scalar_join(lhs[i + k], rhs[i + k]);
                out_widen[i + k] = scalar_widen(lhs[i + k], rhs[i + k]);
            }
        }
    }
#endif
    for (; i < count; ++i) {
        out_meet[i] = scalar_meet(lhs[i], rhs[i]);
        out_join[i] = scalar_join(lhs[i], rhs[i]);
        out_widen[i] = scalar_widen(lhs[i], rhs[i]);
    }
    return 0;
}

EQABS_API int32_t eqabs_sha256_canonical(
    const uint8_t* data,
    size_t len,
    char out_hex[65]
) {
    if (!out_hex || (len > 0 && !data)) {
        return -1;
    }
    uint32_t state[8] = {
        0x6a09e667u, 0xbb67ae85u, 0x3c6ef372u, 0xa54ff53au,
        0x510e527fu, 0x9b05688cu, 0x1f83d9abu, 0x5be0cd19u
    };

    size_t offset = 0;
    while (offset + 64 <= len) {
        sha256_compress(state, data + offset);
        offset += 64;
    }

    uint8_t tail[128];
    memset(tail, 0, sizeof(tail));
    const size_t rem = len - offset;
    if (rem > 0) {
        memcpy(tail, data + offset, rem);
    }
    tail[rem] = 0x80u;
    const size_t total_tail = (rem + 1 + 8 <= 64) ? 64 : 128;
    const uint64_t bit_len = static_cast<uint64_t>(len) * 8ull;
    for (int i = 0; i < 8; ++i) {
        tail[total_tail - 1 - i] = static_cast<uint8_t>((bit_len >> (8 * i)) & 0xffu);
    }
    sha256_compress(state, tail);
    if (total_tail == 128) {
        sha256_compress(state, tail + 64);
    }

    static const char kHex[] = "0123456789abcdef";
    for (int i = 0; i < 8; ++i) {
        const uint32_t w = state[i];
        for (int b = 0; b < 8; ++b) {
            out_hex[i * 8 + b] = kHex[(w >> (28 - 4 * b)) & 0xfu];
        }
    }
    out_hex[64] = '\0';
    return 0;
}

}  // extern "C"
