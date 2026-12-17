"""Tests for B-hypergraph cycle classification, TCF optimality, exhaustive checks, & Lean."""

from __future__ import annotations

from bench.cohort_a_parity_and_workloads import run_exhaustive_small_cyclic_validation
from eqabscert.bhypergraph import (
    classify_cycles,
    classify_local_dead_py,
    extract_optimal_certified,
    heuristic_greedy_cycle_break,
    prune_lossless,
)
from eqabscert.ir import BHypergraph, ENode, parse_sexpr_egraph
from eqabscert.lean_emitter import emit_dred_cert_lean, emit_extraction_cert_lean
from eqabscert.native_bridge import get_native_core
from eqabscert.shim import extract_certified


def test_tcf_canonical_graph_ea4b_bug3_bug4() -> None:
    sexpr = """
    (egraph
      (classes 3)
      (node 0 0 (1 2) 1 add)
      (node 1 1 (2) 1 f)
      (node 2 1 () 10 heavy)
      (node 3 2 (1) 0 g)
      (node 4 2 () 1 leaf))
    """
    g = parse_sexpr_egraph(sexpr, name="tcf")
    cls = classify_cycles(g, root=0)
    assert cls.local_dead_ids == ()
    assert cls.root_context_dead_ids == ()
    assert set(cls.tcf_cycle_ids) == {1, 3}

    opt = extract_optimal_certified(g, root=0)
    assert opt is not None
    assert opt.claimed_cost == 3

    _, heur = heuristic_greedy_cycle_break(g, root=0)
    assert heur is not None
    assert heur.claimed_cost == 11

    # Shim end-to-end with emitted Lean proof
    res = extract_certified(sexpr, root=0, emit_lean=True)
    assert res["verified"] is True
    assert res["cert"]["claimed_cost"] == 3
    assert "checkExtractionCert_sound" in res["lean_certificate"]


def test_root_context_dead_ea4a_separation() -> None:
    g = BHypergraph(
        num_classes=3,
        nodes=(
            ENode(0, 0, (1,), 1),
            ENode(1, 0, (), 5),
            ENode(2, 1, (0,), 0),  # local-live, yet root-context-dead for root=0
            ENode(3, 1, (2,), 1),
            ENode(4, 2, (), 2),
        ),
    )
    pruned, cls = prune_lossless(g, root=0)
    assert cls.local_dead_ids == ()
    assert cls.root_context_dead_ids == (2,)
    assert all(n.node_id != 2 for n in pruned.nodes)


def test_avx512_vs_python_parity_256_classes() -> None:
    from bench.cohort_b_constellation_and_avx512 import _make_scaling_cyclic_egraph

    g = _make_scaling_cyclic_egraph(256)
    core = get_native_core()
    dll_live, _ = core.local_dead_sweep(g, return_matrix=False)
    py_live, _, _ = classify_local_dead_py(g)
    assert dll_live == py_live
    assert any(not ok for ok in dll_live)
    assert any(ok for ok in dll_live)


def test_exhaustive_small_cyclic_egraphs_40_zero_loss() -> None:
    res = run_exhaustive_small_cyclic_validation(num_graphs=40)
    assert res["all_passed"] is True
    assert res["local_dead_mismatches"] == 0
    assert res["root_context_mismatches"] == 0
    assert res["lost_legal_dags"] == 0
    assert res["cyclic_leaks"] == 0
    assert res["cost_mismatches"] == 0


def test_lean_emitter_outputs_valid_pure_init_syntax() -> None:
    from eqabscert.ir import JustifiedRule

    g = BHypergraph(2, (ENode(0, 0, (1,), 1), ENode(1, 1, (), 2)))
    cert = extract_optimal_certified(g, root=0)
    assert cert is not None
    lean_ext = emit_extraction_cert_lean(g, cert, "smoke")
    assert "import EqAbsCert" in lean_ext
    assert "sorry" not in lean_ext
    assert "native_decide" not in lean_ext

    lean_dred = emit_dred_cert_lean([JustifiedRule(1, (), 0)], [], 1, [], "smoke_dred")
    assert "evalDRedMask" in lean_dred
    assert "sorry" not in lean_dred
