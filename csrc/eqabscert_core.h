#pragma once

#include <stddef.h>
#include <stdint.h>

#ifdef _WIN32
#ifdef EQABSCERT_BUILD_DLL
#define EQABS_API __declspec(dllexport)
#else
#define EQABS_API __declspec(dllimport)
#endif
#else
#define EQABS_API __attribute__((visibility("default")))
#endif

#ifdef __cplusplus
extern "C" {
#endif

typedef struct EqAbsInterval {
    int64_t lo;
    int64_t hi;
    uint8_t is_bot;
    uint8_t lo_neg_inf;
    uint8_t hi_pos_inf;
    uint8_t nz;
    uint8_t reserved[4];
} EqAbsInterval;

/* Returns packed version: (1 << 16) | (0 << 8) | 0; sets *out_avx512f = 1 if AVX-512F supported. */
EQABS_API int32_t eqabs_version_info(int32_t* out_avx512f);

/* Exact synchronous bottom-up B-reachability in H \ {forbid_class} with AVX-512F fixpoint check.
 * Writes out_reach_mask[num_classes] (0/1) and out_discovery_tiers[num_classes] (-1 or 1..N).
 * Returns 0 on success, negative error code on invalid input / bounds violation. */
EQABS_API int32_t eqabs_b_reach_without_avx512(
    int32_t num_classes,
    int32_t num_nodes,
    const int32_t* node_heads,
    const int32_t* child_offsets,
    const int32_t* child_indices,
    int32_t forbid_class,
    uint8_t* out_reach_mask,
    int32_t* out_discovery_tiers
);

/* 512-way bit-sliced AVX-512F all-classes local-dead sweep across arbitrary e-graphs.
 * Writes out_local_live_mask[num_nodes] (1 = local-live, 0 = local-dead).
 * If out_reach_matrix is non-null, writes row-major [forbid * num_classes + cls] reachability.
 * Returns 0 on success, negative error code on invalid input / bounds violation. */
EQABS_API int32_t eqabs_local_dead_sweep_avx512(
    int32_t num_classes,
    int32_t num_nodes,
    const int32_t* node_heads,
    const int32_t* child_offsets,
    const int32_t* child_indices,
    uint8_t* out_local_live_mask,
    uint8_t* out_reach_matrix
);

/* Fail-closed strict topological-rank DAG extraction certificate verifier (EA4c).
 * Returns 1 if accepted, 0 if rejected, negative error code on malformed arguments. */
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
);

/* Vectorized AVX-512F + exact infinite/bottom batch evaluator for IntInterval meet/join/widen/nz.
 * Returns 0 on success, negative error code on invalid input. */
EQABS_API int32_t eqabs_interval_join_meet_batch(
    int32_t count,
    const EqAbsInterval* lhs,
    const EqAbsInterval* rhs,
    EqAbsInterval* out_meet,
    EqAbsInterval* out_join,
    EqAbsInterval* out_widen
);

/* Deterministic FIPS 180-4 SHA-256 hex digest (writes 64 lowercase hex chars + NUL).
 * Returns 0 on success, negative error code on invalid input. */
EQABS_API int32_t eqabs_sha256_canonical(
    const uint8_t* data,
    size_t len,
    char out_hex[65]
);

#ifdef __cplusplus
}
#endif
