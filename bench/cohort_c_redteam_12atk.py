"""Cohort C: 12-Attack Fail-Closed Adversarial Red-Team Matrix (ATK-01..ATK-12).

Tests every attack through BOTH:
  1. Drop-in Python shim (`eqabscert.shim.verify_cert`)
  2. Zero-dep JSON-RPC 2.0 MCP adapter (`eqabscert.mcp_adapter.handle_jsonrpc_request`)
Plus 3 benign positive controls confirming non-trivial acceptance.
"""

from __future__ import annotations

import time
from pathlib import Path
from typing import Any

from eqabscert.bhypergraph import extract_optimal_certified
from eqabscert.ir import BHypergraph, ENode, IntInterval
from eqabscert.mcp_adapter import handle_jsonrpc_request
from eqabscert.shim import verify_cert


def build_12_redteam_attacks() -> list[dict[str, Any]]:
    """Construct all 12 adversarial payloads matching Section 4.2 of EqAbsCert spec."""
    tcf_graph = BHypergraph(
        num_classes=3,
        nodes=(
            ENode(0, 0, (1, 2), 1),
            ENode(1, 1, (2,), 1),
            ENode(2, 1, (), 10),
            ENode(3, 2, (1,), 0),
            ENode(4, 2, (), 1),
        ),
        name="tcf",
    )
    tcf_broken = BHypergraph(
        num_classes=3,
        nodes=(
            ENode(0, 0, (1, 2), 1),
            ENode(2, 1, (), 10),
            ENode(3, 2, (1,), 0),
            ENode(4, 2, (), 1),
        ),
        name="tcf_broken",
    )
    mutual_dead = BHypergraph(
        num_classes=2,
        nodes=(ENode(0, 0, (1,), 1), ENode(1, 1, (0,), 1)),
        name="mutual_dead",
    )
    root_ctx_dead_graph = BHypergraph(
        num_classes=3,
        nodes=(
            ENode(0, 0, (1,), 1),
            ENode(1, 0, (), 5),
            ENode(2, 1, (0,), 0),  # local-live, yet root-context-dead for root=0!
            ENode(3, 1, (2,), 1),
            ENode(4, 2, (), 2),
        ),
        name="rcd_graph",
    )

    repo_root = Path(__file__).resolve().parents[1]
    golden_path = repo_root / "artifacts" / "golden_vectors.json"
    sha_path = repo_root / "artifacts" / "golden_vectors.json.sha256"
    raw_golden = golden_path.read_text(encoding="utf-8")
    expected_sha = sha_path.read_text(encoding="utf-8").strip().split()[0]
    # Tamper 1 character in golden JSON
    tampered_golden = raw_golden.replace("eqabscert.golden.v1.0.0", "eqabscert.golden.v1.0.1", 1)

    return [
        {
            "attack_id": "ATK-01",
            "bug_ref": "BUG1a",
            "description": "Branch-leaked equality x=y claimed valid after CFG merge",
            "cert_type": "cfg_join",
            "payload": {
                "eqs_then": [["x", "y"], ["a", "b"]],
                "eqs_else": [["a", "b"]],
                "eqs_join": [["x", "y"], ["a", "b"]],
                "x_then": IntInterval.bounded(1, 5).to_dict(),
                "x_else": IntInterval.bounded(-2, 0).to_dict(),
                "x_join": IntInterval.bounded(-2, 5).to_dict(),
            },
        },
        {
            "attack_id": "ATK-02",
            "bug_ref": "BUG1b",
            "description": "Unguarded conditional rewrite (x*y)/x -> y with 0 in [-2, 3]",
            "cert_type": "guarded_rewrite",
            "payload": {
                "rule": "div_cancel",
                "denom_interval": IntInterval.bounded(-2, 3).to_dict(),
                "claimed_safe": True,
            },
        },
        {
            "attack_id": "ATK-03",
            "bug_ref": "BUG2",
            "description": "Local-dead mutual cycle 0 <-> 1 submitted as realizable",
            "cert_type": "cycle_local_live",
            "payload": {
                "graph": mutual_dead.to_dict(),
                "claimed_local_live_ids": [0, 1],
            },
        },
        {
            "attack_id": "ATK-04",
            "bug_ref": "BUG3",
            "description": "Heuristic cycle-breaker deleting TCF optimal branch (cost 3 -> 11)",
            "cert_type": "cycle_pruning_lossless",
            "payload": {
                "original_graph": tcf_graph.to_dict(),
                "pruned_graph": tcf_broken.to_dict(),
                "root": 0,
            },
        },
        {
            "attack_id": "ATK-05",
            "bug_ref": "BUG4",
            "description": "Cyclic extraction claiming cost 2 < 3 without valid topological rank",
            "cert_type": "extraction_cert",
            "payload": {
                "graph": tcf_graph.to_dict(),
                "cert": {
                    "root": 0,
                    "active_classes": [0, 1, 2],
                    "choices": {"0": 0, "1": 1, "2": 3},
                    "ranks": {"0": 2, "1": 1, "2": 0},
                    "claimed_cost": 2,
                },
            },
        },
        {
            "attack_id": "ATK-06",
            "bug_ref": "BUG5",
            "description": "Stale ghost equality surviving after branch guard retraction",
            "cert_type": "dred_cert",
            "payload": {
                "rules": [{"guard": 1, "premises": [], "conclusion": 0}],
                "alive_guards": [],
                "num_facts": 1,
                "claimed_surviving": [0],
            },
        },
        {
            "attack_id": "ATK-07",
            "bug_ref": "EA4c",
            "description": "Forged topological rank with equal rank rk(child) == rk(parent)",
            "cert_type": "extraction_cert",
            "payload": {
                "graph": tcf_graph.to_dict(),
                "cert": {
                    "root": 0,
                    "active_classes": [0, 1, 2],
                    "choices": {"0": 0, "1": 1, "2": 4},
                    "ranks": {"0": 2, "1": 1, "2": 1},
                    "claimed_cost": 3,
                },
            },
        },
        {
            "attack_id": "ATK-08",
            "bug_ref": "EA2a",
            "description": "Unsound CFG join shrinking interval [0,5] U [6,10] -> [0,6]",
            "cert_type": "cfg_join",
            "payload": {
                "eqs_then": [],
                "eqs_else": [],
                "eqs_join": [],
                "x_then": IntInterval.bounded(0, 5).to_dict(),
                "x_else": IntInterval.bounded(6, 10).to_dict(),
                "x_join": IntInterval.bounded(0, 6).to_dict(),
            },
        },
        {
            "attack_id": "ATK-09",
            "bug_ref": "EA1b",
            "description": "Contradictory interval [5, 2] injected as reachable non-bottom state",
            "cert_type": "interval_cert",
            "payload": {
                "interval": {"is_bot": False, "lo": 5, "hi": 2, "nz": True},
            },
        },
        {
            "attack_id": "ATK-10",
            "bug_ref": "EA3/EA4",
            "description": "Out-of-bounds child class 99 / missing root class in extraction",
            "cert_type": "extraction_cert",
            "payload": {
                "graph": {
                    "num_classes": 3,
                    "nodes": [{"id": 0, "head": 0, "children": [99], "cost": 1}],
                },
                "cert": {
                    "root": 0,
                    "active_classes": [0],
                    "choices": {"0": 0},
                    "ranks": {"0": 1},
                    "claimed_cost": 1,
                },
            },
        },
        {
            "attack_id": "ATK-11",
            "bug_ref": "EA4a",
            "description": "root-context-dead e-node forged as root-context-live without root DAG",
            "cert_type": "root_context_live",
            "payload": {
                "graph": root_ctx_dead_graph.to_dict(),
                "root": 0,
                "node_id": 2,
            },
        },
        {
            "attack_id": "ATK-12",
            "bug_ref": "SCI",
            "description": "Tampered bit in golden_vectors.json SHA-256 digest",
            "cert_type": "golden_vectors",
            "payload": {
                "raw_json": tampered_golden,
                "expected_sha256": expected_sha,
            },
        },
    ]


def run_cohort_c() -> dict[str, Any]:
    """Execute 12/12 red-team attacks across both shim and MCP adapter + positive controls."""
    t0 = time.perf_counter()
    attacks = build_12_redteam_attacks()
    results: list[dict[str, Any]] = []

    for idx, atk in enumerate(attacks, start=1):
        # 1. Drop-in Python shim check
        shim_res = verify_cert(atk["cert_type"], atk["payload"])
        shim_blocked = not bool(shim_res["valid"])

        # 2. JSON-RPC 2.0 MCP adapter check
        mcp_req = {
            "jsonrpc": "2.0",
            "id": idx,
            "method": "tools/call",
            "params": {
                "name": "eqabs_verify_cert",
                "arguments": {
                    "cert_type": atk["cert_type"],
                    "payload": atk["payload"],
                },
            },
        }
        mcp_resp = handle_jsonrpc_request(mcp_req)
        assert mcp_resp is not None
        mcp_tool_res = mcp_resp["result"]
        mcp_blocked = bool(mcp_tool_res.get("isError")) and not bool(
            mcp_tool_res["structuredContent"].get("valid")
        )

        results.append(
            {
                "attack_id": atk["attack_id"],
                "bug_ref": atk["bug_ref"],
                "description": atk["description"],
                "shim_blocked": shim_blocked,
                "mcp_blocked": mcp_blocked,
                "both_blocked": shim_blocked and mcp_blocked,
                "reasons": shim_res["reasons"],
            }
        )

    # Positive benign controls (proving verifier does NOT trivially reject everything)
    tcf_graph = BHypergraph(
        num_classes=3,
        nodes=(
            ENode(0, 0, (1, 2), 1),
            ENode(1, 1, (2,), 1),
            ENode(2, 1, (), 10),
            ENode(3, 2, (1,), 0),
            ENode(4, 2, (), 1),
        ),
        name="tcf",
    )
    opt_cert = extract_optimal_certified(tcf_graph, root=0)
    assert opt_cert is not None
    pos_checks = [
        verify_cert("extraction_cert", {"graph": tcf_graph.to_dict(), "cert": opt_cert.to_dict()})[
            "valid"
        ],
        verify_cert(
            "guarded_rewrite",
            {
                "rule": "div_cancel",
                "denom_interval": IntInterval.bounded(1, 5).to_dict(),
                "claimed_safe": True,
            },
        )["valid"],
        verify_cert(
            "dred_cert",
            {
                "rules": [
                    {"guard": 1, "premises": [], "conclusion": 0},
                    {"guard": 2, "premises": [], "conclusion": 0},
                ],
                "alive_guards": [2],
                "num_facts": 1,
                "claimed_surviving": [0],
            },
        )["valid"],
    ]

    blocked_count = sum(1 for r in results if r["both_blocked"])
    all_passed = blocked_count == len(attacks) and all(pos_checks)
    return {
        "cohort": "C",
        "all_passed": all_passed,
        "elapsed_ms": round((time.perf_counter() - t0) * 1000.0, 2),
        "attacks_blocked": blocked_count,
        "attacks_total": len(attacks),
        "positive_controls_passed": sum(1 for ok in pos_checks if ok),
        "positive_controls_total": len(pos_checks),
        "attacks": results,
    }
