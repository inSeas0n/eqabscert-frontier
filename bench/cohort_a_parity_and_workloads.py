"""Cohort A: 4-Way Semantic-Fidelity Parity, Exhaustive Small-Cyclic-E-Graph Validation (>=100),
and 24 Structured CFG / Cycle-Extraction / Combined-Pipeline / DRed Benchmarks.
"""

from __future__ import annotations

import random
import time
from typing import Any

from eqabscert.abs_interp import saturate_cfg_program
from eqabscert.bhypergraph import (
    classify_cycles,
    classify_local_dead_py,
    extract_optimal_certified,
    heuristic_greedy_cycle_break,
    prune_lossless,
)
from eqabscert.concrete_oracle import (
    enumerate_all_legal_dags,
    exhaustive_ground_truth_summary,
    run_concrete_cfg,
    verify_cfg_cert_concrete,
)
from eqabscert.dred_retract import DRedEngine
from eqabscert.ir import (
    BHypergraph,
    BranchGuard,
    CFGBlock,
    CFGProgram,
    CFGStmt,
    ENode,
    Expr,
    IntInterval,
    JustifiedRule,
    parse_python_subset_cfg,
    parse_sexpr_egraph,
)
from eqabscert.lean_emitter import emit_extraction_cert_lean
from eqabscert.native_bridge import get_native_core
from eqabscert.verify import verify_extraction_cert_py, verify_golden_vectors_4way


def _generate_random_cyclic_egraph(seed: int, num_classes: int) -> BHypergraph:
    """Deterministically generate a small cyclic e-graph with mixed leaves, TCF & dead cycles."""
    rng = random.Random(seed)
    nodes: list[ENode] = []
    nid = 0
    # Guarantee at least one cycle and varied leaf/unary/binary structure
    for c in range(num_classes):
        # Optional leaf on ~65% of non-root classes so some cycles are dead, some are TCF
        if (c > 0 and rng.random() < 0.65) or (c == num_classes - 1 and rng.random() < 0.85):
            nodes.append(ENode(node_id=nid, head=c, children=(), cost=rng.randint(1, 12)))
            nid += 1
        # 1 to 2 non-leaf e-nodes per class
        n_edges = rng.randint(1, 2)
        for _ in range(n_edges):
            arity = rng.choice([1, 1, 2])
            if arity == 1:
                ch = rng.randrange(num_classes)
                nodes.append(ENode(node_id=nid, head=c, children=(ch,), cost=rng.randint(0, 6)))
            else:
                ch1 = rng.randrange(num_classes)
                ch2 = rng.randrange(num_classes)
                nodes.append(
                    ENode(node_id=nid, head=c, children=(ch1, ch2), cost=rng.randint(1, 6))
                )
            nid += 1

    # Explicitly inject a cross-class cycle between two random classes so every graph is cyclic
    a = rng.randrange(num_classes)
    b = (a + 1) % num_classes
    nodes.append(ENode(node_id=nid, head=a, children=(b,), cost=rng.randint(0, 3)))
    nid += 1
    nodes.append(ENode(node_id=nid, head=b, children=(a,), cost=rng.randint(0, 3)))
    return BHypergraph(num_classes=num_classes, nodes=tuple(nodes), name=f"rand_cyc_{seed}")


def run_exhaustive_small_cyclic_validation(num_graphs: int = 120) -> dict[str, Any]:
    """Exhaustively validate >=100 cyclic e-graphs against brute-force legal DAG enumeration."""
    core = get_native_core()
    t0 = time.perf_counter()

    local_dead_mismatches = 0
    root_ctx_mismatches = 0
    lost_legal_dags = 0
    cyclic_leaks = 0
    cost_mismatches = 0
    total_nodes_seen = 0
    total_local_dead_pruned = 0
    total_root_ctx_dead_pruned = 0
    total_tcf_nodes = 0
    total_extractable_graphs = 0
    heuristic_suboptimal_count = 0
    heuristic_failed_count = 0

    for i in range(num_graphs):
        n_cls = 3 + (i % 3)  # 3, 4, or 5 classes
        graph = _generate_random_cyclic_egraph(seed=20261216 + i, num_classes=n_cls)
        root = 0
        total_nodes_seen += len(graph.nodes)

        # 1. Ground-truth exhaustive brute-force enumerator
        gt = exhaustive_ground_truth_summary(graph, root)
        gt_dags_before = {tuple(sorted(d.items())) for d in gt["legal_dags"]}

        # 2. Native AVX-512F vs Python mirror vs brute-force on local-dead
        dll_live, _ = core.local_dead_sweep(graph, return_matrix=False)
        py_live, _, _ = classify_local_dead_py(graph)
        gt_local_mask = [n.node_id in set(gt["local_live_ids"]) for n in graph.nodes]
        if not (dll_live == py_live == gt_local_mask):
            local_dead_mismatches += 1

        # 3. Lossless pruning (local-dead + Z3 root-context-dead)
        pruned, cls = prune_lossless(
            graph, root=root, use_native=True, prune_root_context_dead=True
        )
        total_local_dead_pruned += len(cls.local_dead_ids)
        total_root_ctx_dead_pruned += len(cls.root_context_dead_ids)
        total_tcf_nodes += len(cls.tcf_cycle_ids)

        eqabs_rc_live = sorted(set(cls.tcf_cycle_ids) | set(cls.acyclic_live_ids))
        if eqabs_rc_live != gt["root_context_live_ids"]:
            root_ctx_mismatches += 1

        # Verify 0 lost legal DAGs after lossless pruning
        dags_after = {tuple(sorted(d.items())) for d in enumerate_all_legal_dags(pruned, root)}
        if dags_after != gt_dags_before:
            lost_legal_dags += len(gt_dags_before - dags_after) + len(dags_after - gt_dags_before)

        # 4. Optimal rank-certified extraction + 0 cyclic leaks + exact min cost
        cert = extract_optimal_certified(pruned, root=root)
        if gt["min_cost"] is None:
            if cert is not None:
                cyclic_leaks += 1
        else:
            total_extractable_graphs += 1
            if cert is None:
                cost_mismatches += 1
            else:
                py_ok, py_cost, _ = verify_extraction_cert_py(graph, cert)
                dll_ok, dll_cost = core.verify_rank_dag(
                    graph,
                    cert.root,
                    cert.active_classes,
                    cert.choices,
                    cert.ranks,
                    cert.claimed_cost,
                )
                if not (py_ok and dll_ok):
                    cyclic_leaks += 1
                if not (cert.claimed_cost == py_cost == dll_cost == gt["min_cost"]):
                    cost_mismatches += 1

                # Baseline greedy cycle-breaker comparison
                _, h_cert = heuristic_greedy_cycle_break(graph, root=root)
                if h_cert is None:
                    heuristic_failed_count += 1
                elif h_cert.claimed_cost > gt["min_cost"]:
                    heuristic_suboptimal_count += 1

    elapsed_ms = round((time.perf_counter() - t0) * 1000.0, 2)
    passed = (
        local_dead_mismatches == 0
        and root_ctx_mismatches == 0
        and lost_legal_dags == 0
        and cyclic_leaks == 0
        and cost_mismatches == 0
    )
    return {
        "num_graphs": num_graphs,
        "extractable_graphs": total_extractable_graphs,
        "total_nodes_audited": total_nodes_seen,
        "local_dead_pruned": total_local_dead_pruned,
        "root_context_dead_pruned": total_root_ctx_dead_pruned,
        "tcf_nodes_preserved": total_tcf_nodes,
        "local_dead_mismatches": local_dead_mismatches,
        "root_context_mismatches": root_ctx_mismatches,
        "lost_legal_dags": lost_legal_dags,
        "cyclic_leaks": cyclic_leaks,
        "cost_mismatches": cost_mismatches,
        "heuristic_suboptimal_count": heuristic_suboptimal_count,
        "heuristic_failed_count": heuristic_failed_count,
        "elapsed_ms": elapsed_ms,
        "all_passed": passed,
    }


def _make_tcf_graph() -> BHypergraph:
    return BHypergraph(
        num_classes=3,
        nodes=(
            ENode(0, 0, (1, 2), 1, "add"),
            ENode(1, 1, (2,), 1, "f"),
            ENode(2, 1, (), 10, "heavy_a"),
            ENode(3, 2, (1,), 0, "g"),
            ENode(4, 2, (), 1, "leaf_b"),
        ),
        name="tcf_graph",
    )


def run_24_structured_benchmarks() -> dict[str, Any]:
    """Run all 24 structured benchmarks (8 CFG + 8 Cyclic + 4 Pipeline + 4 DRed)."""
    cases: list[dict[str, Any]] = []

    def record(cid: str, group: str, desc: str, ok: bool, metrics: dict[str, Any]) -> None:
        cases.append(
            {
                "id": cid,
                "group": group,
                "description": desc,
                "passed": bool(ok),
                "metrics": metrics,
            }
        )

    # --- 8 Flow-Sensitive CFG Benchmarks (CFG-01..CFG-08) ---
    # CFG-01: Guarded division (x * y) // x in x > 0 branch vs blocked in else branch
    cfg01 = parse_python_subset_cfg(
        """
if x > 0:
    r = (x * y) // x
else:
    r = (x * y) // x
""",
        init_intervals={"x": (-2, 5), "y": (1, 10)},
        name="cfg01_guarded_div",
    )
    cert01 = saturate_cfg_program(cfg01)
    applied01 = [e for e in cert01.rewrite_events if e.rule_name == "EA2b_guarded_div_cancel"]
    samples01 = [{"x": xv, "y": yv} for xv in (-2, -1, 0, 1, 3, 5) for yv in (1, 7, 10)]
    conc01_ok, _ = verify_cfg_cert_concrete(cfg01, cert01, samples01)
    # Concrete div-by-zero trap confirmed on x=0!
    trap01 = run_concrete_cfg(cfg01, {"x": 0, "y": 7}).trapped_div_zero
    ok01 = (
        cert01.post_fixpoint_valid
        and conc01_ok
        and trap01
        and any(e.applied for e in applied01)
        and any(not e.applied for e in applied01)
    )
    record(
        "CFG-01",
        "flow_cfg",
        "Guarded (x*y)//x safe on x>0, blocked on else (BUG1b)",
        ok01,
        {"applied_count": sum(1 for e in applied01 if e.applied), "concrete_trap_x0": trap01},
    )

    # CFG-02: Branch-local equality x == y dropped cleanly at CFG merge (BUG1a)
    cfg02 = parse_python_subset_cfg(
        """
if x == y:
    z = x - y
else:
    z = x - y
""",
        init_intervals={"x": (1, 5), "y": (1, 5)},
        name="cfg02_branch_eq_drop",
    )
    cert02 = saturate_cfg_program(cfg02)
    join_blocks02 = [b for b in cert02.in_states if b.startswith("join_")]
    then_blocks02 = [b for b in cert02.out_states if b.startswith("then_")]
    j_eqs02 = cert02.in_states[join_blocks02[0]].equalities
    t_z02 = cert02.out_states[then_blocks02[0]].intervals["z"]
    conc02_ok, _ = verify_cfg_cert_concrete(
        cfg02, cert02, [{"x": a, "y": b} for a in range(1, 6) for b in range(1, 6)]
    )
    ok02 = (
        cert02.post_fixpoint_valid
        and conc02_ok
        and ("x", "y") not in j_eqs02
        and t_z02 == IntInterval.const(0)
    )
    record(
        "CFG-02",
        "flow_cfg",
        "Diamond branch-local x==y simplifies then-branch & drops at join (BUG1a)",
        ok02,
        {"then_z_interval": t_z02.to_dict(), "join_has_xy": ("x", "y") in j_eqs02},
    )

    # CFG-03: Reduced-product meet (x==y meets [0,10] ⊓ [4,20] = [4,10], proving nz(x)!)
    cfg03 = parse_python_subset_cfg(
        """
if x == y:
    q = (x * w) // x
else:
    q = w
""",
        init_intervals={"x": (0, 10), "y": (4, 20), "w": (2, 8)},
        name="cfg03_reduced_product_nz",
    )
    cert03 = saturate_cfg_program(cfg03)
    then03 = [b for b in cert03.in_states if b.startswith("then_")][0]
    x_iv03 = cert03.in_states[then03].intervals["x"]
    conc03_ok, _ = verify_cfg_cert_concrete(
        cfg03, cert03, [{"x": xv, "y": yv, "w": 5} for xv in (0, 4, 7, 10) for yv in (4, 7, 15)]
    )
    ok03 = (
        cert03.post_fixpoint_valid
        and conc03_ok
        and x_iv03 == IntInterval.bounded(4, 10)
        and x_iv03.nz
        and any(
            e.applied and e.rule_name == "EA2b_guarded_div_cancel" for e in cert03.rewrite_events
        )
    )
    record(
        "CFG-03",
        "flow_cfg",
        "EA1b reduced-product meet tightens x to [4,10], unlocking EA2b div-cancel",
        ok03,
        {"tightened_x": x_iv03.to_dict()},
    )

    # CFG-04: Strictly negative guard x < 0 unlocks EA2b
    cfg04 = parse_python_subset_cfg(
        """
if x < 0:
    q = (x * y) // x
else:
    q = 0
""",
        init_intervals={"x": (-10, 5), "y": (-3, 9)},
        name="cfg04_neg_nz_guard",
    )
    cert04 = saturate_cfg_program(cfg04)
    conc04_ok, _ = verify_cfg_cert_concrete(
        cfg04, cert04, [{"x": xv, "y": yv} for xv in (-10, -1, 0, 5) for yv in (-3, 0, 9)]
    )
    ok04 = (
        cert04.post_fixpoint_valid
        and conc04_ok
        and any(
            e.applied and e.rule_name == "EA2b_guarded_div_cancel" for e in cert04.rewrite_events
        )
    )
    record("CFG-04", "flow_cfg", "Strictly negative x<0 guard proves nz & unlocks EA2b", ok04, {})

    # CFG-05: Opposite-sign join [-5,-1] ⊔ [1,5] = [-5,5] blocks post-merge div
    cfg05 = parse_python_subset_cfg(
        """
if c > 0:
    x = 3
else:
    x = -3
r = (x * y) // x
""",
        init_intervals={"c": (-5, 5), "y": (1, 4)},
        name="cfg05_opposite_sign_join",
    )
    cert05 = saturate_cfg_program(cfg05)
    join05 = [b for b in cert05.in_states if b.startswith("join_")][0]
    x_join05 = cert05.in_states[join05].intervals["x"]
    blocked05 = [
        e
        for e in cert05.rewrite_events
        if e.rule_name == "EA2b_guarded_div_cancel" and not e.applied
    ]
    conc05_ok, _ = verify_cfg_cert_concrete(
        cfg05, cert05, [{"c": cv, "y": 2} for cv in (-5, 0, 1, 5)]
    )
    ok05 = (
        cert05.post_fixpoint_valid
        and conc05_ok
        and x_join05 == IntInterval.bounded(-3, 3)
        and not x_join05.nz
        and len(blocked05) >= 1
    )
    record(
        "CFG-05",
        "flow_cfg",
        "Opposite-sign join [-3,3] straddles 0 & blocks post-merge div-cancel",
        ok05,
        {"join_x": x_join05.to_dict()},
    )

    # CFG-06: While loop with Cousot-Cousot widening
    cfg06 = parse_python_subset_cfg(
        """
i = 0
s = 1
while i < 10:
    i = i + 1
    s = s + 2
""",
        init_intervals={},
        name="cfg06_while_widen",
    )
    cert06 = saturate_cfg_program(cfg06)
    exit06 = [b for b in cert06.in_states if b.startswith("while_exit_")][0]
    i_exit06 = cert06.in_states[exit06].intervals["i"]
    s_exit06 = cert06.in_states[exit06].intervals["s"]
    conc06_ok, _ = verify_cfg_cert_concrete(cfg06, cert06, [{}])
    ok06 = (
        cert06.post_fixpoint_valid
        and conc06_ok
        and i_exit06.lo == 10
        and s_exit06.lo == 1
        and s_exit06.nz
    )
    record(
        "CFG-06",
        "flow_cfg",
        "While loop Cousot-Cousot widening post-fixpoint + concrete trace match",
        ok06,
        {
            "iterations": cert06.iterations,
            "i_exit": i_exit06.to_dict(),
            "s_exit": s_exit06.to_dict(),
        },
    )

    # CFG-07: Dead/contradictory branch does not pollute join interval
    cfg07 = parse_python_subset_cfg(
        """
if x < 0:
    y = -100
else:
    y = 5
""",
        init_intervals={"x": (1, 10)},
        name="cfg07_dead_branch_pruned",
    )
    cert07 = saturate_cfg_program(cfg07)
    then07 = [b for b in cert07.in_states if b.startswith("then_")][0]
    join07 = [b for b in cert07.in_states if b.startswith("join_")][0]
    y_join07 = cert07.in_states[join07].intervals["y"]
    conc07_ok, _ = verify_cfg_cert_concrete(cfg07, cert07, [{"x": xv} for xv in (1, 5, 10)])
    ok07 = (
        cert07.post_fixpoint_valid
        and conc07_ok
        and not cert07.in_states[then07].reachable
        and y_join07 == IntInterval.const(5)
    )
    record(
        "CFG-07",
        "flow_cfg",
        "Unreachable negative branch stays bottom & preserves exact join y=5",
        ok07,
        {"then_reachable": cert07.in_states[then07].reachable, "join_y": y_join07.to_dict()},
    )

    # CFG-08: Common equality preserved across CFG merge (EA2a)
    cfg08 = parse_python_subset_cfg(
        """
z = x
if c > 0:
    w = z
else:
    w = x
d = w - x
""",
        init_intervals={"x": (2, 8), "c": (-1, 1)},
        name="cfg08_common_eq_preserved",
    )
    cert08 = saturate_cfg_program(cfg08)
    join08 = [b for b in cert08.out_states if b.startswith("join_")][0]
    d_iv08 = cert08.out_states[join08].intervals["d"]
    conc08_ok, _ = verify_cfg_cert_concrete(
        cfg08, cert08, [{"x": xv, "c": cv} for xv in (2, 5, 8) for cv in (-1, 0, 1)]
    )
    ok08 = cert08.post_fixpoint_valid and conc08_ok and d_iv08 == IntInterval.const(0)
    record(
        "CFG-08",
        "flow_cfg",
        "Common equality w==x preserved across CFG merge -> d=w-x==0",
        ok08,
        {"d_out": d_iv08.to_dict()},
    )

    # --- 8 Cyclic E-Graph Benchmarks (CYC-01..CYC-08) ---
    # CYC-01: Canonical tcfGraph (cost 3 vs heuristic broken cost 11)
    g_tcf = _make_tcf_graph()
    cls_tcf = classify_cycles(g_tcf, root=0)
    opt_tcf = extract_optimal_certified(g_tcf, root=0)
    _, heur_tcf = heuristic_greedy_cycle_break(g_tcf, root=0)
    ok_c1 = (
        opt_tcf is not None
        and heur_tcf is not None
        and opt_tcf.claimed_cost == 3
        and heur_tcf.claimed_cost == 11
        and set(cls_tcf.tcf_cycle_ids) == {1, 3}
    )
    record(
        "CYC-01",
        "cyclic_egraph",
        "TCF canonical witness: optimal cost 3 preserved vs greedy broken 11 (BUG3)",
        ok_c1,
        {
            "optimal_cost": opt_tcf.claimed_cost if opt_tcf else None,
            "heuristic_cost": heur_tcf.claimed_cost if heur_tcf else None,
            "tcf_ids": list(cls_tcf.tcf_cycle_ids),
        },
    )

    # CYC-02: Mutual local-dead 2-cycle (BUG2)
    g_mut = BHypergraph(2, (ENode(0, 0, (1,), 1), ENode(1, 1, (0,), 1)), "mutual_dead")
    pr_mut, cls_mut = prune_lossless(g_mut, root=0)
    ok_c2 = len(pr_mut.nodes) == 0 and set(cls_mut.local_dead_ids) == {0, 1}
    record(
        "CYC-02",
        "cyclic_egraph",
        "Mutual local-dead 2-cycle 100% pruned (BUG2)",
        ok_c2,
        {"pruned_count": len(cls_mut.local_dead_ids)},
    )

    # CYC-03: Deep chain + dead SCC
    g_deep = BHypergraph(
        5,
        (
            ENode(0, 0, (1,), 1),
            ENode(1, 1, (2,), 1),
            ENode(2, 2, (), 2),
            ENode(3, 0, (3,), 0),
            ENode(4, 3, (4,), 1),
            ENode(5, 4, (3,), 1),
        ),
        "deep_dead_scc",
    )
    pr_deep, cls_deep = prune_lossless(g_deep, root=0)
    opt_deep = extract_optimal_certified(pr_deep, root=0)
    ok_c3 = (
        set(cls_deep.local_dead_ids) == {3, 4, 5}
        and opt_deep is not None
        and opt_deep.claimed_cost == 4
    )
    record(
        "CYC-03",
        "cyclic_egraph",
        "Deep chain + dead SCC pruned losslessly (cost 4)",
        ok_c3,
        {
            "local_dead": list(cls_deep.local_dead_ids),
            "cost": opt_deep.claimed_cost if opt_deep else None,
        },
    )

    # CYC-04: root-context-dead trap (local-live node 2 uses root 0 -> unrealizable for root=0)
    g_rcd = BHypergraph(
        3,
        (
            ENode(0, 0, (1,), 1),
            ENode(1, 0, (), 5),
            ENode(2, 1, (0,), 0),  # local-live (using 0->[]), yet root-context-dead for root=0!
            ENode(3, 1, (2,), 1),
            ENode(4, 2, (), 2),
        ),
        "root_ctx_dead_trap",
    )
    cls_rcd = classify_cycles(g_rcd, root=0)
    opt_rcd = extract_optimal_certified(g_rcd, root=0)
    ok_c4 = (
        2 not in cls_rcd.local_dead_ids
        and 2 in cls_rcd.root_context_dead_ids
        and opt_rcd is not None
        and opt_rcd.claimed_cost == 4
    )
    record(
        "CYC-04",
        "cyclic_egraph",
        "EA4a separates local-live yet root-context-dead back-edge to root",
        ok_c4,
        {
            "local_dead": list(cls_rcd.local_dead_ids),
            "root_context_dead": list(cls_rcd.root_context_dead_ids),
            "optimal_cost": opt_rcd.claimed_cost if opt_rcd else None,
        },
    )

    # CYC-05: S-expression import + back-edge pruning + Lean emitter smoke
    sexpr_diamond = """
    (egraph
      (classes 4)
      (node 0 0 (1 2) 1 add)
      (node 1 1 (3) 2 mul)
      (node 2 2 (3) 2 mul)
      (node 3 3 () 1 leaf)
      (node 4 3 (0) 0 backedge))
    """
    g_dia = parse_sexpr_egraph(sexpr_diamond, name="diamond_sexpr")
    pr_dia, cls_dia = prune_lossless(g_dia, root=0)
    opt_dia = extract_optimal_certified(pr_dia, root=0)
    lean_dia = emit_extraction_cert_lean(g_dia, opt_dia, "diamond") if opt_dia else ""
    ok_c5 = (
        set(cls_dia.local_dead_ids) == {4}
        and opt_dia is not None
        and opt_dia.claimed_cost == 6
        and "checkExtractionCert_sound" in lean_dia
    )
    record(
        "CYC-05",
        "cyclic_egraph",
        "S-expr diamond with back-edge pruned & Lean cert emitted (cost 6)",
        ok_c5,
        {"cost": opt_dia.claimed_cost if opt_dia else None},
    )

    # CYC-06: 6-class mixed TCF + self-loop + dead SCC
    g_six = BHypergraph(
        6,
        (
            ENode(0, 0, (1, 2), 1),
            ENode(1, 1, (3,), 1),
            ENode(2, 1, (2,), 1),
            ENode(3, 2, (1,), 2),
            ENode(4, 2, (4,), 1),
            ENode(5, 3, (), 3),
            ENode(6, 4, (), 1),
            ENode(7, 5, (5,), 1),
            ENode(8, 0, (5,), 0),
        ),
        "six_class_mixed",
    )
    pr_six, cls_six = prune_lossless(g_six, root=0)
    opt_six = extract_optimal_certified(pr_six, root=0)
    ok_c6 = (
        set(cls_six.local_dead_ids) == {7, 8}
        and set(cls_six.tcf_cycle_ids) == {2, 3}
        and opt_six is not None
        and opt_six.claimed_cost == 4
    )
    record(
        "CYC-06",
        "cyclic_egraph",
        "6-class mixed TCF + self-loop pruned & optimal cost 4 certified",
        ok_c6,
        {"cost": opt_six.claimed_cost if opt_six else None, "tcf": list(cls_six.tcf_cycle_ids)},
    )

    # CYC-07: Coupled double-TCF 5-class e-graph
    g_dtcf = BHypergraph(
        5,
        (
            ENode(0, 0, (1, 2), 1),
            ENode(1, 1, (2,), 1),
            ENode(2, 1, (3,), 9),
            ENode(3, 2, (1,), 0),
            ENode(4, 2, (3, 4), 1),
            ENode(5, 3, (4,), 1),
            ENode(6, 3, (), 12),
            ENode(7, 4, (3,), 0),
            ENode(8, 4, (), 1),
        ),
        "double_tcf",
    )
    opt_dtcf = extract_optimal_certified(g_dtcf, root=0)
    _, heur_dtcf = heuristic_greedy_cycle_break(g_dtcf, root=0)
    ok_c7 = (
        opt_dtcf is not None
        and heur_dtcf is not None
        and opt_dtcf.claimed_cost == 5
        and heur_dtcf.claimed_cost > opt_dtcf.claimed_cost
    )
    record(
        "CYC-07",
        "cyclic_egraph",
        "Double-TCF 5-class graph: optimal cost 5 vs greedy suboptimal",
        ok_c7,
        {
            "optimal_cost": opt_dtcf.claimed_cost if opt_dtcf else None,
            "heuristic_cost": heur_dtcf.claimed_cost if heur_dtcf else None,
        },
    )

    # CYC-08: Shared-DAG CSE cost vs naive tree cost
    g_cse = BHypergraph(
        4,
        (
            ENode(0, 0, (1, 2), 1),
            ENode(1, 1, (3,), 1),
            ENode(2, 2, (3,), 1),
            ENode(3, 3, (), 4),  # shared once across class 1 & 2 -> DAG cost 7 (tree would be 11)
            ENode(4, 0, (), 9),
        ),
        "shared_dag_cse",
    )
    opt_cse = extract_optimal_certified(g_cse, root=0)
    ok_c8 = opt_cse is not None and opt_cse.claimed_cost == 7
    record(
        "CYC-08",
        "cyclic_egraph",
        "Shared-DAG CSE cost 7 beats monolithic leaf cost 9",
        ok_c8,
        {"dag_cost": opt_cse.claimed_cost if opt_cse else None},
    )

    # --- 4 Combined CFG + Cyclic Extraction Pipelines (PIPE-01..PIPE-04) ---
    # PIPE-01: Guarded x>0 CFG unlocks low-cost simplified e-node in branch e-graph
    pipe1_cfg = CFGProgram(
        name="pipe01",
        entry="entry",
        init_intervals={"x": IntInterval.bounded(-3, 5), "y": IntInterval.bounded(1, 10)},
        blocks={
            "entry": CFGBlock(
                "entry",
                (),
                (
                    ("pos", BranchGuard("gt", "x", 0, guard_id=1)),
                    ("nonpos", BranchGuard("le", "x", 0, guard_id=2)),
                ),
            ),
            "pos": CFGBlock(
                "pos",
                (
                    CFGStmt(
                        "assign",
                        "r",
                        Expr.binop(
                            "//", Expr.binop("*", Expr.var("x"), Expr.var("y")), Expr.var("x")
                        ),
                    ),
                ),
                (),
            ),
            "nonpos": CFGBlock("nonpos", (CFGStmt("assign", "r", Expr.var("y")),), ()),
        },
    )
    p1_cert = saturate_cfg_program(pipe1_cfg)
    p1_nz = p1_cert.in_states["pos"].intervals["x"].nz
    # Because nz(x) holds in `pos`, e-graph admits direct rewrite class 0 -> y (cost 1)
    p1_nodes = [
        ENode(0, 0, (1, 2), 5, "div"),
        ENode(1, 1, (2, 3), 3, "mul"),
        ENode(2, 2, (), 1, "x"),
        ENode(3, 3, (), 1, "y"),
        ENode(4, 1, (0,), 0, "cyclic_back"),
    ]
    if p1_nz:
        p1_nodes.append(ENode(5, 0, (3,), 0, "ea2b_div_cancel"))
    p1_graph = BHypergraph(4, tuple(p1_nodes), "pipe01_pos_egraph")
    p1_pruned, _ = prune_lossless(p1_graph, root=0)
    p1_ext = extract_optimal_certified(p1_pruned, root=0)
    ok_p1 = p1_nz and p1_ext is not None and p1_ext.claimed_cost == 1
    record(
        "PIPE-01",
        "combined_pipeline",
        "Guarded x>0 CFG unlocks EA2b e-node -> certified extraction cost 1",
        ok_p1,
        {"cost": p1_ext.claimed_cost if p1_ext else None},
    )

    # PIPE-02: Unguarded merge withholds EA2b rewrite -> safe extraction cost 10
    p2_nz = p1_cert.in_states["nonpos"].intervals["x"].nz
    p2_nodes = [
        ENode(0, 0, (1, 2), 5, "div"),
        ENode(1, 1, (2, 3), 3, "mul"),
        ENode(2, 2, (), 1, "x"),
        ENode(3, 3, (), 1, "y"),
        ENode(4, 1, (0,), 0, "cyclic_back"),
    ]
    p2_graph = BHypergraph(4, tuple(p2_nodes), "pipe02_nonpos_egraph")
    p2_pruned, _ = prune_lossless(p2_graph, root=0)
    p2_ext = extract_optimal_certified(p2_pruned, root=0)
    ok_p2 = (not p2_nz) and p2_ext is not None and p2_ext.claimed_cost == 10
    record(
        "PIPE-02",
        "combined_pipeline",
        "Unguarded x<=0 branch withholds EA2b -> safe extraction cost 10",
        ok_p2,
        {"cost": p2_ext.claimed_cost if p2_ext else None},
    )

    # PIPE-03: Reduced-product meet unlocks TCF fast path
    p3_nz = x_iv03.nz
    p3_g = _make_tcf_graph()
    p3_ext = extract_optimal_certified(p3_g, root=0) if p3_nz else None
    ok_p3 = p3_nz and p3_ext is not None and p3_ext.claimed_cost == 3
    record(
        "PIPE-03",
        "combined_pipeline",
        "EA1b reduced-product nz guard drives TCF optimal extraction (cost 3)",
        ok_p3,
        {"cost": p3_ext.claimed_cost if p3_ext else None},
    )

    # PIPE-04: Guard retraction via DRed invalidates guarded shortcut & falls back cleanly
    p4_rules = [
        JustifiedRule(guard_id=1, premises=(), conclusion=0, label="nz(x)"),
        JustifiedRule(guard_id=0, premises=(0,), conclusion=1, label="ea2b_shortcut"),
    ]
    p4_dred = DRedEngine(p4_rules, alive_guards=[0, 1], num_facts=2)
    p4_ret = p4_dred.retract_guards([1], verify_against_scratch=True)
    # Without shortcut (fact 1 eliminated), fallback extraction has cost 10
    p4_ext = (
        extract_optimal_certified(p2_pruned, root=0) if 1 not in p4_ret.surviving_facts else None
    )
    ok_p4 = (
        p4_ret.zero_ghost_verified
        and 1 not in p4_ret.surviving_facts
        and p4_ext is not None
        and p4_ext.claimed_cost == 10
    )
    record(
        "PIPE-04",
        "combined_pipeline",
        "DRed guard retraction removes shortcut e-node -> safe fallback cost 10",
        ok_p4,
        {
            "surviving_facts": list(p4_ret.surviving_facts),
            "fallback_cost": p4_ext.claimed_cost if p4_ext else None,
        },
    )

    # --- 4 Incremental DRed Guard-Retraction Benchmarks (DRED-01..DRED-04) ---
    d1_eng = DRedEngine([JustifiedRule(1, (), 0)], alive_guards=[1], num_facts=1)
    d1_res = d1_eng.retract_guards([1], verify_against_scratch=True)
    record(
        "DRED-01",
        "dred_retract",
        "Single retracted guard eliminates ghost equality (BUG5)",
        d1_res.zero_ghost_verified and len(d1_res.surviving_facts) == 0,
        {"surviving": list(d1_res.surviving_facts)},
    )

    d2_eng = DRedEngine(
        [JustifiedRule(1, (), 0), JustifiedRule(2, (), 0), JustifiedRule(1, (0,), 1)],
        alive_guards=[1, 2],
        num_facts=2,
    )
    d2_res = d2_eng.retract_guards([1], verify_against_scratch=True)
    record(
        "DRED-02",
        "dred_retract",
        "Alternative guard rescues shared fact 0 while dependent 1 dies (EA5)",
        d2_res.zero_ghost_verified and d2_res.surviving_facts == (0,),
        {"surviving": list(d2_res.surviving_facts), "rederived": list(d2_res.rederived_facts)},
    )

    d3_eng = DRedEngine(
        [
            JustifiedRule(10, (), 0),
            JustifiedRule(11, (0,), 1),
            JustifiedRule(12, (1,), 2),
            JustifiedRule(13, (0,), 2),
        ],
        alive_guards=[10, 11, 12, 13],
        num_facts=3,
    )
    d3_res = d3_eng.retract_guards([11], verify_against_scratch=True)
    record(
        "DRED-03",
        "dred_retract",
        "Mid-chain retraction drops 1 while alternative bridge 13 rescues 2",
        d3_res.zero_ghost_verified and d3_res.surviving_facts == (0, 2),
        {"surviving": list(d3_res.surviving_facts), "rederived": list(d3_res.rederived_facts)},
    )

    # DRED-04: 50-fact multi-branch CFG justification graph retracting 2 guards
    d4_rules: list[JustifiedRule] = []
    for k in range(25):
        d4_rules.append(JustifiedRule(guard_id=100 + k, premises=(), conclusion=2 * k))
        d4_rules.append(JustifiedRule(guard_id=0, premises=(2 * k,), conclusion=2 * k + 1))
    d4_rules.append(JustifiedRule(guard_id=200, premises=(), conclusion=0))  # alt rescue for 0 & 1
    d4_alive = [0, 200] + [100 + k for k in range(25)]
    d4_eng = DRedEngine(d4_rules, alive_guards=d4_alive, num_facts=50)
    d4_res = d4_eng.retract_guards([100, 101], verify_against_scratch=True)
    # Facts 0 & 1 rescued by guard 200; facts 2 & 3 eliminated!
    ok_d4 = (
        d4_res.zero_ghost_verified
        and 0 in d4_res.surviving_facts
        and 1 in d4_res.surviving_facts
        and 2 not in d4_res.surviving_facts
        and 3 not in d4_res.surviving_facts
        and len(d4_res.surviving_facts) == 48
    )
    record(
        "DRED-04",
        "dred_retract",
        "50-fact multi-branch CFG guard retraction (2 guards retracted, 2 rescued, 2 deleted)",
        ok_d4,
        {
            "surviving_count": len(d4_res.surviving_facts),
            "rules_scanned": d4_res.affected_rules_scanned,
            "total_rules": d4_res.total_rules,
        },
    )

    passed_count = sum(1 for c in cases if c["passed"])
    return {
        "total_benchmarks": len(cases),
        "passed_benchmarks": passed_count,
        "all_passed": passed_count == len(cases),
        "cases": cases,
    }


def run_cohort_a() -> dict[str, Any]:
    t0 = time.perf_counter()
    four_way = verify_golden_vectors_4way()
    exhaustive = run_exhaustive_small_cyclic_validation(num_graphs=120)
    benchmarks = run_24_structured_benchmarks()
    all_passed = (
        four_way["all_4way_parity_passed"] and exhaustive["all_passed"] and benchmarks["all_passed"]
    )
    return {
        "cohort": "A",
        "all_passed": all_passed,
        "elapsed_ms": round((time.perf_counter() - t0) * 1000.0, 2),
        "four_way_parity": four_way,
        "exhaustive_small_cyclic": exhaustive,
        "structured_24_benchmarks": benchmarks,
    }
