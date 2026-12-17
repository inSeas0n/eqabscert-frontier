"""Drop-in public Python API shim for EqAbsCert v1.0.0.

Provides ergonomic, fail-closed wrappers accepting dicts, typed IR objects, S-expressions,
or Python-subset CFG source strings:
  - saturate_cfg
  - classify_cycles
  - prune_lossless
  - extract_certified
  - retract_guard
  - verify_cert
  - import_python_cfg / import_sexpr_egraph
"""

from __future__ import annotations

from collections.abc import Iterable, Sequence
from typing import Any

from eqabscert.abs_interp import saturate_cfg_program
from eqabscert.bhypergraph import (
    classify_cycles as _classify_cycles,
)
from eqabscert.bhypergraph import (
    extract_optimal_certified,
)
from eqabscert.bhypergraph import (
    prune_lossless as _prune_lossless,
)
from eqabscert.dred_retract import DRedEngine
from eqabscert.ir import (
    BHypergraph,
    CFGProgram,
    JustifiedRule,
    parse_python_subset_cfg,
    parse_sexpr_egraph,
)
from eqabscert.lean_emitter import emit_extraction_cert_lean
from eqabscert.verify import verify_cert as _verify_cert


def _coerce_graph(graph: BHypergraph | dict[str, Any] | str) -> BHypergraph:
    if isinstance(graph, BHypergraph):
        return graph
    if isinstance(graph, str):
        return parse_sexpr_egraph(graph)
    if isinstance(graph, dict):
        return BHypergraph.from_dict(graph)
    raise TypeError(f"Unsupported graph input type: {type(graph).__name__}")


def _coerce_cfg(
    program: CFGProgram | dict[str, Any] | str,
    init_intervals: dict[str, tuple[int | None, int | None]] | None = None,
) -> CFGProgram:
    if isinstance(program, CFGProgram):
        return program
    if isinstance(program, str):
        return parse_python_subset_cfg(program, init_intervals=init_intervals)
    if isinstance(program, dict):
        return CFGProgram.from_dict(program)
    raise TypeError(f"Unsupported CFG input type: {type(program).__name__}")


def import_python_cfg(
    source: str,
    init_intervals: dict[str, tuple[int | None, int | None]] | None = None,
    name: str = "python_cfg",
) -> CFGProgram:
    return parse_python_subset_cfg(source, init_intervals=init_intervals, name=name)


def import_sexpr_egraph(sexpr: str, name: str = "sexpr_egraph") -> BHypergraph:
    return parse_sexpr_egraph(sexpr, name=name)


def saturate_cfg(
    program: CFGProgram | dict[str, Any] | str,
    init_intervals: dict[str, tuple[int | None, int | None]] | None = None,
    widen_after: int = 2,
) -> dict[str, Any]:
    """Run flow-sensitive CFG EqAbs saturation and return a signed post-fixpoint certificate."""
    cfg = _coerce_cfg(program, init_intervals=init_intervals)
    cert = saturate_cfg_program(cfg, widen_after=widen_after)
    return cert.to_dict()


def classify_cycles(
    graph: BHypergraph | dict[str, Any] | str,
    root: int | None = None,
    use_native: bool = True,
    exact_root_context: bool = True,
) -> dict[str, Any]:
    """Partition cyclic e-nodes into local-dead, root-context-dead, TCF, and acyclic-live."""
    g = _coerce_graph(graph)
    cls = _classify_cycles(
        g, root=root, use_native=use_native, exact_root_context=exact_root_context
    )
    return cls.to_dict()


def prune_lossless(
    graph: BHypergraph | dict[str, Any] | str,
    root: int | None = None,
    use_native: bool = True,
    prune_root_context_dead: bool = True,
) -> dict[str, Any]:
    """Losslessly delete local-dead (and optionally root-context-dead) e-nodes."""
    g = _coerce_graph(graph)
    pruned, cls = _prune_lossless(
        g,
        root=root,
        use_native=use_native,
        prune_root_context_dead=prune_root_context_dead,
    )
    return {
        "pruned_graph": pruned.to_dict(),
        "classification": cls.to_dict(),
        "original_node_count": len(g.nodes),
        "pruned_node_count": len(pruned.nodes),
    }


def extract_certified(
    graph: BHypergraph | dict[str, Any] | str,
    root: int = 0,
    prune_first: bool = True,
    emit_lean: bool = False,
) -> dict[str, Any]:
    """Extract a rank-certified globally optimal acyclic DAG (EA4c) with optional Lean proof."""
    g = _coerce_graph(graph)
    work_g = g
    if prune_first:
        work_g, _ = _prune_lossless(g, root=root, use_native=True, prune_root_context_dead=False)
    cert = extract_optimal_certified(work_g, root=root)
    if cert is None:
        return {
            "extractable": False,
            "root": root,
            "cert": None,
            "verified": False,
        }
    ver = _verify_cert("extraction_cert", {"graph": g.to_dict(), "cert": cert.to_dict()})
    out: dict[str, Any] = {
        "extractable": True,
        "root": root,
        "cert": cert.to_dict(),
        "verified": ver.valid,
        "verify_reasons": list(ver.reasons),
    }
    if emit_lean and ver.valid:
        out["lean_certificate"] = emit_extraction_cert_lean(g, cert)
    return out


def retract_guard(
    rules: Sequence[JustifiedRule | dict[str, Any]],
    alive_guards: Iterable[int],
    retracted_guards: Iterable[int],
    num_facts: int | None = None,
) -> dict[str, Any]:
    """Run incremental DRed guard retraction and verify zero-ghost soundness (EA5)."""
    parsed_rules = [
        r if isinstance(r, JustifiedRule) else JustifiedRule.from_dict(r) for r in rules
    ]
    engine = DRedEngine(rules=parsed_rules, alive_guards=alive_guards, num_facts=num_facts)
    res = engine.retract_guards(retracted_guards, verify_against_scratch=True)
    return res.to_dict()


def verify_cert(cert_type: str, payload: dict[str, Any]) -> dict[str, Any]:
    """Fail-closed verifier blocking all 12 adversarial attacks (ATK-01..ATK-12)."""
    try:
        res = _verify_cert(cert_type, payload)
        return res.to_dict()
    except Exception as exc:
        return {
            "valid": False,
            "cert_type": cert_type,
            "reasons": [f"Fail-closed exception: {exc}"],
            "digest": "",
            "details": {},
        }
