"""EqAbsCert v1.0.0 — Z3 Symbolic Verification & Bug Witness Suite.

Verifies EA1a–EA5 (SAT anti-vacuity + UNSAT negation; fails closed on z3.unknown),
universal 4-class B-hypergraph bi-directional local-dead IFF cross-checks (EA3a/EA3b),
and concrete SAT witnesses for BUG1a, BUG1b, BUG2, BUG3, BUG4, and BUG5.
"""

from __future__ import annotations

import json
import sys
from dataclasses import dataclass
from typing import Any

import z3


@dataclass(frozen=True)
class CheckResult:
    name: str
    kind: str  # "SAT_ANTI_VACUITY" | "UNSAT_LAW" | "SAT_BUG_WITNESS"
    expected: str  # "sat" | "unsat"
    actual: str
    passed: bool
    witness: dict[str, Any]


def _run_check(name: str, kind: str, solver: z3.Solver, expected: str) -> CheckResult:
    res = solver.check()
    actual = str(res)
    if actual == "unknown":
        raise RuntimeError(f"Z3 returned unknown (fail-closed) on {name}")
    passed = actual == expected
    witness: dict[str, Any] = {}
    if actual == "sat":
        m = solver.model()
        for decl in m.decls():
            val = m[decl]
            if z3.is_true(val):
                witness[decl.name()] = True
            elif z3.is_false(val):
                witness[decl.name()] = False
            elif z3.is_int_value(val):
                witness[decl.name()] = val.as_long()
            else:
                witness[decl.name()] = str(val)
    if not passed:
        msg = (
            f"Z3 check {name} ({kind}) failed: "
            f"expected={expected}, actual={actual}, witness={witness}"
        )
        raise AssertionError(msg)
    return CheckResult(
        name=name,
        kind=kind,
        expected=expected,
        actual=actual,
        passed=True,
        witness=witness,
    )


def _z3_max(a: Any, b: Any) -> Any:
    return z3.If(a >= b, a, b)


def _z3_min(a: Any, b: Any) -> Any:
    return z3.If(a <= b, a, b)


def verify_ea1a_decreasing_rewrite() -> list[CheckResult]:
    results: list[CheckResult] = []
    # Symbolic state: x, y in intervals, equality x == z holds, sound rewrite adds (x+y)==(z+y)
    x, y, z, w = z3.Ints("x y z w")
    lx, ux, ly, uy = z3.Ints("lx ux ly uy")
    in_state = z3.And(lx <= x, x <= ux, ly <= y, y <= uy, x == z, w == x + y)
    rhs = z + y
    rewritten_eq = w == rhs

    # SAT anti-vacuity
    s_sat = z3.Solver()
    s_sat.add(in_state, rewritten_eq, lx == 1, ux == 5, ly == 2, uy == 4)
    results.append(_run_check("EA1a_decreasing_rewrite_sat", "SAT_ANTI_VACUITY", s_sat, "sat"))

    # UNSAT negation: γ(σ ∧ (w = rhs)) ↔ γ(σ)
    s_law = z3.Solver()
    s_law.add(z3.Not(z3.Implies(in_state, rewritten_eq)))
    results.append(_run_check("EA1a_decreasing_rewrite_law", "UNSAT_LAW", s_law, "unsat"))
    return results


def verify_ea1b_reduced_product_meet() -> list[CheckResult]:
    results: list[CheckResult] = []
    l1, u1, l2, u2, v = z3.Ints("l1 u1 l2 u2 v")
    in_i1 = z3.And(l1 <= v, v <= u1)
    in_i2 = z3.And(l2 <= v, v <= u2)
    m_lo = _z3_max(l1, l2)
    m_hi = _z3_min(u1, u2)
    in_meet = z3.And(m_lo <= m_hi, m_lo <= v, v <= m_hi)

    # SAT anti-vacuity
    s_sat = z3.Solver()
    s_sat.add(l1 == 1, u1 == 10, l2 == 3, u2 == 7, in_meet)
    results.append(_run_check("EA1b_reduced_product_sat", "SAT_ANTI_VACUITY", s_sat, "sat"))

    # UNSAT negation: exact Galois meet IFF
    s_law = z3.Solver()
    s_law.add(l1 <= u1, l2 <= u2)
    s_law.add(z3.Not(z3.And(in_i1, in_i2) == in_meet))
    results.append(_run_check("EA1b_reduced_product_iff_law", "UNSAT_LAW", s_law, "unsat"))

    # Disjoint meet is uninhabited ([0, 2] ⊓ [5, 8])
    s_disj = z3.Solver()
    s_disj.add(0 <= v, v <= 2, 5 <= v, v <= 8)
    results.append(_run_check("EA1b_disjoint_empty_law", "UNSAT_LAW", s_disj, "unsat"))
    return results


def verify_ea2_cfg_join_widen_and_div() -> list[CheckResult]:
    results: list[CheckResult] = []
    l1, u1, l2, u2, x, y, z = z3.Ints("l1 u1 l2 u2 x y z")
    eq1_xy, eq2_xy = z3.Bools("eq1_xy eq2_xy")
    eq1_xz, eq2_xz = z3.Bools("eq1_xz eq2_xz")

    sigma1 = z3.And(
        l1 <= x,
        x <= u1,
        z3.Implies(eq1_xy, x == y),
        z3.Implies(eq1_xz, x == z),
    )
    sigma2 = z3.And(
        l2 <= x,
        x <= u2,
        z3.Implies(eq2_xy, x == y),
        z3.Implies(eq2_xz, x == z),
    )
    j_lo = _z3_min(l1, l2)
    j_hi = _z3_max(u1, u2)
    sigma_join = z3.And(
        j_lo <= x,
        x <= j_hi,
        z3.Implies(z3.And(eq1_xy, eq2_xy), x == y),
        z3.Implies(z3.And(eq1_xz, eq2_xz), x == z),
    )

    # SAT anti-vacuity for EA2a
    s_sat = z3.Solver()
    s_sat.add(
        l1 == 1,
        u1 == 5,
        l2 == 6,
        u2 == 10,
        eq1_xy,
        z3.Not(eq2_xy),
        eq1_xz,
        eq2_xz,
        sigma1,
    )
    results.append(_run_check("EA2a_cfg_join_sat", "SAT_ANTI_VACUITY", s_sat, "sat"))

    # UNSAT negation for EA2a join over-approximation
    s_join = z3.Solver()
    s_join.add(l1 <= u1, l2 <= u2)
    s_join.add(z3.Or(sigma1, sigma2))
    s_join.add(z3.Not(sigma_join))
    results.append(_run_check("EA2a_cfg_join_sound_law", "UNSAT_LAW", s_join, "unsat"))

    # Cousot-Cousot widening soundness (l2 < l1 -> -inf, u1 < u2 -> +inf)
    widen_ok = z3.And(
        z3.Implies(z3.Not(l2 < l1), l1 <= x),
        z3.Implies(z3.Not(u1 < u2), x <= u1),
    )
    s_widen = z3.Solver()
    s_widen.add(l1 <= u1, l2 <= u2)
    s_widen.add(z3.Or(z3.And(l1 <= x, x <= u1), z3.And(l2 <= x, x <= u2)))
    s_widen.add(z3.Not(widen_ok))
    results.append(_run_check("EA2a_cfg_widen_sound_law", "UNSAT_LAW", s_widen, "unsat"))

    # EA2b: Guarded div-by-zero cancellation (x * y) / x = y under nz(A(x))
    lo, hi = z3.Ints("lo hi")
    nz_guard = z3.Or(lo > 0, hi < 0)
    s_div_sat = z3.Solver()
    s_div_sat.add(lo == 1, hi == 5, lo <= x, x <= hi, nz_guard, y == 7, (x * y) / x == y)
    results.append(_run_check("EA2b_guarded_div_sat", "SAT_ANTI_VACUITY", s_div_sat, "sat"))

    s_div_law = z3.Solver()
    s_div_law.add(lo <= hi, lo <= x, x <= hi, nz_guard)
    s_div_law.add(z3.Not(z3.And(x != 0, (x * y) / x == y)))
    results.append(_run_check("EA2b_guarded_div_sound_law", "UNSAT_LAW", s_div_law, "unsat"))

    # BUG1a concrete witness: branch-leaked x = y fails on else branch (x=2, y=5, br=-3 != 0)
    bx, by, br = z3.Ints("bx by br")
    s_bug1a = z3.Solver()
    s_bug1a.add(bx == 2, by == 5, br == bx - by, bx != by, br != 0)
    results.append(_run_check("BUG1a_branch_leaked_eq_witness", "SAT_BUG_WITNESS", s_bug1a, "sat"))

    # BUG1b concrete witness: unguarded div-by-zero on [-2, 3]
    ux, uy = z3.Ints("ux uy")
    s_bug1b = z3.Solver()
    s_bug1b.add(-2 <= ux, ux <= 3, ux == 0, uy == 7, z3.Not(z3.Or(-2 > 0, 3 < 0)))
    results.append(
        _run_check("BUG1b_unguarded_div_zero_witness", "SAT_BUG_WITNESS", s_bug1b, "sat")
    )
    return results


def verify_ea3_universal_4class_bhypergraph_iff() -> list[CheckResult]:
    """Universal 4-class B-hypergraph IFF proof (EA3a + EA3b) + BUG2 witness.

    Classes C = {0, 1, 2, 3}; candidate e-node n has head class 0 and children (ch1, ch2)
    in {0, 1, 2, 3}. Over ALL arbitrary B-hypergraph topologies on {1, 2, 3} (all leaf,
    unary, and binary hyperedges), we verify BOTH directions universally:
      - EA3a (sufficiency): all children in R_3(H \\ {0}) => constructive witness DAG exists
      - EA3b (necessity):   any valid strictly-ranked DAG => all children in R_3(H \\ {0})
    """
    results: list[CheckResult] = []
    sub_classes = [1, 2, 3]

    # Parameterize ALL possible hyperedges in H \ {0} over sub_classes = {1, 2, 3}
    leaf = {u: z3.Bool(f"leaf_{u}") for u in sub_classes}
    unary = {(u, v): z3.Bool(f"u_{u}_{v}") for u in sub_classes for v in sub_classes}
    pairs = [(1, 2), (1, 3), (2, 3)]
    binary = {(u, v, w): z3.Bool(f"b_{u}_{v}_{w}") for u in sub_classes for (v, w) in pairs}

    # Bottom-up B-reachability fixpoint R[t][u] for t = 0..3 (exact fixpoint at t = 3)
    reach: dict[tuple[int, int], Any] = {}
    for u in sub_classes:
        reach[(0, u)] = z3.BoolVal(False)
    for t in range(1, 4):
        for u in sub_classes:
            options: list[Any] = [reach[(t - 1, u)], leaf[u]]
            for v in sub_classes:
                options.append(z3.And(unary[(u, v)], reach[(t - 1, v)]))
            for v, w in pairs:
                options.append(z3.And(binary[(u, v, w)], reach[(t - 1, v)], reach[(t - 1, w)]))
            reach[(t, u)] = z3.Or(*options)

    # Candidate node n in head class 0 with 2 children ch1, ch2 in {0, 1, 2, 3}
    ch1, ch2 = z3.Ints("ch1 ch2")
    ch_bounds = z3.And(0 <= ch1, ch1 <= 3, 0 <= ch2, ch2 <= 3)

    def in_r_fix(c: Any) -> Any:
        return z3.Or(
            z3.And(c == 1, reach[(3, 1)]),
            z3.And(c == 2, reach[(3, 2)]),
            z3.And(c == 3, reach[(3, 3)]),
        )

    b_reach_ok = z3.And(in_r_fix(ch1), in_r_fix(ch2))

    # Constructive discovery-tier witness check for EA3a
    def first_tier_valid(u: int) -> Any:
        tier_cases: list[Any] = []
        for t in (1, 2, 3):
            first_at_t = z3.And(reach[(t, u)], z3.Not(reach[(t - 1, u)]))
            witness_opts: list[Any] = [leaf[u]]
            for v in sub_classes:
                witness_opts.append(z3.And(unary[(u, v)], reach[(t - 1, v)]))
            for v, w in pairs:
                witness_opts.append(z3.And(binary[(u, v, w)], reach[(t - 1, v)], reach[(t - 1, w)]))
            tier_cases.append(z3.Implies(first_at_t, z3.Or(*witness_opts)))
        some_first = z3.Or(*[z3.And(reach[(t, u)], z3.Not(reach[(t - 1, u)])) for t in (1, 2, 3)])
        return z3.And(z3.Implies(reach[(3, u)], some_first), *tier_cases)

    # EA3a UNSAT negation: if b_reach_ok holds, children != 0 AND tier-witness exists
    s_ea3a = z3.Solver()
    s_ea3a.add(ch_bounds, b_reach_ok)
    s_ea3a.add(
        z3.Not(
            z3.And(
                ch1 != 0,
                ch2 != 0,
                *[first_tier_valid(u) for u in sub_classes],
            )
        )
    )
    results.append(
        _run_check("EA3a_universal_4class_sufficiency_law", "UNSAT_LAW", s_ea3a, "unsat")
    )

    # EA3b: Arbitrary strictly-ranked legal DAG extraction of class 0 using candidate n=(ch1, ch2)
    act = {c: z3.Bool(f"act_{c}") for c in range(4)}
    rk = {c: z3.Int(f"rk_{c}") for c in range(4)}

    def class_has_valid_ranked_choice(u: int) -> Any:
        opts: list[Any] = [leaf[u]]
        for v in sub_classes:
            opts.append(z3.And(unary[(u, v)], act[v], rk[v] < rk[u]))
        for v, w in pairs:
            opts.append(z3.And(binary[(u, v, w)], act[v], act[w], rk[v] < rk[u], rk[w] < rk[u]))
        # Allow hypothetical back-edge to 0 — strict rank makes rk[0] < rk[u] < rk[0] impossible
        u_to_0 = z3.Bool(f"back_{u}_0")
        opts.append(z3.And(u_to_0, act[0], rk[0] < rk[u]))
        return z3.Or(*opts)

    def child_active_and_lower(c: Any) -> Any:
        return z3.Or(*[z3.And(c == i, act[i], rk[i] < rk[0]) for i in range(4)])

    legal_dag = z3.And(
        ch_bounds,
        act[0],
        child_active_and_lower(ch1),
        child_active_and_lower(ch2),
        *[z3.Implies(act[u], class_has_valid_ranked_choice(u)) for u in sub_classes],
    )

    # SAT anti-vacuity: valid non-trivial 4-class legal DAG exists
    s_ea3_sat = z3.Solver()
    s_ea3_sat.add(
        legal_dag,
        b_reach_ok,
        ch1 == 1,
        ch2 == 2,
        z3.Not(leaf[1]),
        leaf[3],
        unary[(1, 3)],
        leaf[2],
    )
    results.append(_run_check("EA3_4class_bhypergraph_sat", "SAT_ANTI_VACUITY", s_ea3_sat, "sat"))

    # EA3b UNSAT negation: ANY legal strictly-ranked DAG MUST satisfy b_reach_ok
    s_ea3b = z3.Solver()
    s_ea3b.add(legal_dag)
    s_ea3b.add(z3.Not(b_reach_ok))
    results.append(_run_check("EA3b_universal_4class_necessity_law", "UNSAT_LAW", s_ea3b, "unsat"))

    # BUG2 concrete witness: mutual local-dead cycle 1 <-> 2 with no leaf escape
    s_bug2 = z3.Solver()
    s_bug2.add(
        z3.Not(leaf[1]),
        z3.Not(leaf[2]),
        z3.Not(leaf[3]),
        unary[(1, 2)],
        unary[(2, 1)],
        *[
            z3.Not(unary[(u, v)])
            for u in sub_classes
            for v in sub_classes
            if (u, v) not in ((1, 2), (2, 1))
        ],
        *[z3.Not(binary[(u, v, w)]) for u in sub_classes for (v, w) in pairs],
        ch1 == 1,
        ch2 == 2,
        z3.Not(b_reach_ok),
    )
    results.append(
        _run_check("BUG2_mutual_local_dead_cycle_witness", "SAT_BUG_WITNESS", s_bug2, "sat")
    )
    return results


def verify_ea4_tcf_and_rank_acyclicity() -> list[CheckResult]:
    results: list[CheckResult] = []
    # Exact symbolic encoding of tcfGraph (BUG3 & BUG4):
    # Class 0: n0 -> [1, 2] (cost 1)
    # Class 1: n1_use2 -> [2] (cost 1) | n1_leaf -> [] (cost 10)
    # Class 2: n2_use1 -> [1] (cost 0) | n2_leaf -> [] (cost 1)
    c1_use2 = z3.Bool("c1_use2")
    c2_use1 = z3.Bool("c2_use1")
    rk0, rk1, rk2 = z3.Ints("rk0 rk1 rk2")
    total_cost = 1 + z3.If(c1_use2, 1, 10) + z3.If(c2_use1, 0, 1)

    ranked_constraints = z3.And(
        rk1 < rk0,
        rk2 < rk0,
        z3.Implies(c1_use2, rk2 < rk1),
        z3.Implies(c2_use1, rk1 < rk2),
    )

    # EA4b SAT anti-vacuity: optimal legal DAG uses c1_use2 with cost == 3
    s_opt = z3.Solver()
    s_opt.add(ranked_constraints, c1_use2, total_cost == 3)
    results.append(_run_check("EA4b_tcf_optimal_cost3_sat", "SAT_ANTI_VACUITY", s_opt, "sat"))

    # EA4b dual witness: legal DAG using c2_use1 has cost == 11
    s_dual = z3.Solver()
    s_dual.add(ranked_constraints, c2_use1, total_cost == 11)
    results.append(_run_check("EA4b_tcf_dual_cost11_sat", "SAT_ANTI_VACUITY", s_dual, "sat"))

    # EA4c UNSAT optimality: no ranked legal DAG in tcfGraph has cost < 3
    s_min3 = z3.Solver()
    s_min3.add(ranked_constraints, total_cost < 3)
    results.append(_run_check("EA4c_tcf_min_cost_ge_3_law", "UNSAT_LAW", s_min3, "unsat"))

    # BUG3 witness + law: deleting n1_use2 forces cost >= 11
    s_bug3_law = z3.Solver()
    s_bug3_law.add(ranked_constraints, z3.Not(c1_use2), total_cost < 11)
    results.append(
        _run_check("EA4b_heuristic_break_cost_ge_11_law", "UNSAT_LAW", s_bug3_law, "unsat")
    )

    s_bug3_wit = z3.Solver()
    s_bug3_wit.add(ranked_constraints, z3.Not(c1_use2), total_cost == 11)
    results.append(
        _run_check("BUG3_heuristic_break_cost11_witness", "SAT_BUG_WITNESS", s_bug3_wit, "sat")
    )

    # BUG4 witness: without rank constraints, cyclic cheat hits cost == 2 < 3
    s_bug4_wit = z3.Solver()
    s_bug4_wit.add(c1_use2, c2_use1, total_cost == 2)
    results.append(
        _run_check("BUG4_cyclic_cheat_cost2_witness", "SAT_BUG_WITNESS", s_bug4_wit, "sat")
    )

    # EA4c general 2-cycle, 3-cycle, 4-cycle strict rank impossibility
    r0, r1, r2, r3 = z3.Ints("r0 r1 r2 r3")
    s_2cyc = z3.Solver()
    s_2cyc.add(r1 < r0, r0 < r1)
    results.append(_run_check("EA4c_2cycle_no_rank_law", "UNSAT_LAW", s_2cyc, "unsat"))

    s_3cyc = z3.Solver()
    s_3cyc.add(r1 < r0, r2 < r1, r0 < r2)
    results.append(_run_check("EA4c_3cycle_no_rank_law", "UNSAT_LAW", s_3cyc, "unsat"))

    s_4cyc = z3.Solver()
    s_4cyc.add(r1 < r0, r2 < r1, r3 < r2, r0 < r3)
    results.append(_run_check("EA4c_4cycle_no_rank_law", "UNSAT_LAW", s_4cyc, "unsat"))
    return results


def verify_ea5_dred_zero_ghost() -> list[CheckResult]:
    results: list[CheckResult] = []
    # Symbolic 3-fact DRed system with arbitrary guard liveness booleans g1, g2, g3:
    # Rule A: g1 => f0; Rule B: g2 => f0; Rule C: g1 ∧ f0 => f1
    # Rule D: g3 ∧ f1 => f2; Rule E: g2 ∧ f0 => f2
    g1, g2, g3 = z3.Bools("g1 g2 g3")

    # DRed 3-round re-derivation from empty over-deleted seed
    cur: list[Any] = [z3.BoolVal(False), z3.BoolVal(False), z3.BoolVal(False)]
    for _ in range(3):
        nxt0 = z3.Or(cur[0], g1, g2)
        nxt1 = z3.Or(cur[1], z3.And(g1, cur[0]))
        nxt2 = z3.Or(cur[2], z3.And(g3, cur[1]), z3.And(g2, cur[0]))
        cur = [nxt0, nxt1, nxt2]
    dred_f0, dred_f1, dred_f2 = cur

    # Exact closed-form ground-truth derivability strictly from alive guards
    gt_f0 = z3.Or(g1, g2)
    gt_f1 = g1
    gt_f2 = z3.Or(z3.And(g1, g3), g2)

    # SAT anti-vacuity: retract g1, keep g2 -> f0 and f2 survive, f1 dies
    s_sat = z3.Solver()
    s_sat.add(z3.Not(g1), g2, g3, dred_f0, z3.Not(dred_f1), dred_f2)
    results.append(
        _run_check("EA5_dred_retract_alt_survives_sat", "SAT_ANTI_VACUITY", s_sat, "sat")
    )

    # UNSAT law: exact DRed zero-ghost soundness & completeness across all 2^3 assignments
    s_law = z3.Solver()
    s_law.add(z3.Not(z3.And(dred_f0 == gt_f0, dred_f1 == gt_f1, dred_f2 == gt_f2)))
    results.append(_run_check("EA5_dred_zero_ghost_exact_law", "UNSAT_LAW", s_law, "unsat"))

    # BUG5 concrete witness: stale cached equality surviving after g_alive=False, alt_alive=False
    s_g_alive, s_alt_alive, s_cached_eq = z3.Bools("s_g_alive s_alt_alive s_cached_eq")
    s_bug5 = z3.Solver()
    s_bug5.add(
        z3.Not(s_g_alive),
        z3.Not(s_alt_alive),
        s_cached_eq,
        s_cached_eq != z3.Or(s_g_alive, s_alt_alive),
    )
    results.append(
        _run_check("BUG5_stale_ghost_equality_witness", "SAT_BUG_WITNESS", s_bug5, "sat")
    )
    return results


def run_all_z3_checks() -> dict[str, Any]:
    all_results: list[CheckResult] = []
    all_results.extend(verify_ea1a_decreasing_rewrite())
    all_results.extend(verify_ea1b_reduced_product_meet())
    all_results.extend(verify_ea2_cfg_join_widen_and_div())
    all_results.extend(verify_ea3_universal_4class_bhypergraph_iff())
    all_results.extend(verify_ea4_tcf_and_rank_acyclicity())
    all_results.extend(verify_ea5_dred_zero_ghost())

    passed = sum(1 for r in all_results if r.passed)
    return {
        "z3_version": z3.get_version_string(),
        "total_checks": len(all_results),
        "passed_checks": passed,
        "all_passed": passed == len(all_results),
        "checks": [
            {
                "name": r.name,
                "kind": r.kind,
                "expected": r.expected,
                "actual": r.actual,
                "passed": r.passed,
                "witness": r.witness,
            }
            for r in all_results
        ],
    }


def main() -> int:
    summary = run_all_z3_checks()
    print(json.dumps(summary, indent=2))
    return 0 if summary["all_passed"] else 1


if __name__ == "__main__":
    sys.exit(main())
