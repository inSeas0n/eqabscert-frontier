"""Tests for Cohort C 12/12 red-team attacks (shim + MCP), MCP protocol, CLI, & Z3 proofs."""

from __future__ import annotations

import json
from pathlib import Path

from bench.cohort_c_redteam_12atk import run_cohort_c
from eqabscert.cli import main as cli_main
from eqabscert.mcp_adapter import handle_jsonrpc_request
from proofs.symbolic.verify_eqabscert_z3 import run_all_z3_checks


def test_z3_symbolic_proofs_all_28_pass() -> None:
    summary = run_all_z3_checks()
    assert summary["all_passed"] is True
    assert summary["total_checks"] == 28
    assert summary["passed_checks"] == 28


def test_cohort_c_12_redteam_attacks_blocked_both_shim_and_mcp() -> None:
    res = run_cohort_c()
    assert res["all_passed"] is True
    assert res["attacks_blocked"] == 12
    assert res["attacks_total"] == 12
    assert res["positive_controls_passed"] == 3
    for atk in res["attacks"]:
        assert atk["shim_blocked"] is True, atk["attack_id"]
        assert atk["mcp_blocked"] is True, atk["attack_id"]


def test_mcp_jsonrpc_protocol_and_all_tools() -> None:
    init = handle_jsonrpc_request({"jsonrpc": "2.0", "id": 1, "method": "initialize"})
    assert init is not None
    assert init["result"]["serverInfo"]["name"] == "eqabscert-mcp"

    listed = handle_jsonrpc_request({"jsonrpc": "2.0", "id": 2, "method": "tools/list"})
    assert listed is not None
    tool_names = {t["name"] for t in listed["result"]["tools"]}
    assert tool_names == {
        "eqabs_saturate_cfg",
        "eqabs_classify_cycles",
        "eqabs_prune_lossless",
        "eqabs_extract_certified",
        "eqabs_retract_guard",
        "eqabs_verify_cert",
    }

    # Test eqabs_saturate_cfg via MCP
    sat_resp = handle_jsonrpc_request(
        {
            "jsonrpc": "2.0",
            "id": 3,
            "method": "tools/call",
            "params": {
                "name": "eqabs_saturate_cfg",
                "arguments": {
                    "program": "if x > 0:\n    r = (x * y) // x\nelse:\n    r = y\n",
                    "init_intervals": {"x": [-2, 5], "y": [1, 4]},
                },
            },
        }
    )
    assert sat_resp is not None
    assert sat_resp["result"]["isError"] is False
    assert sat_resp["result"]["structuredContent"]["post_fixpoint_valid"] is True

    # Test eqabs_extract_certified via MCP
    ext_resp = handle_jsonrpc_request(
        {
            "jsonrpc": "2.0",
            "id": 4,
            "method": "tools/call",
            "params": {
                "name": "eqabs_extract_certified",
                "arguments": {
                    "graph": "(egraph (classes 2) (node 0 0 (1) 1) (node 1 1 () 3))",
                    "root": 0,
                },
            },
        }
    )
    assert ext_resp is not None
    assert ext_resp["result"]["isError"] is False
    assert ext_resp["result"]["structuredContent"]["cert"]["claimed_cost"] == 4


def test_cli_verify_golden_and_extract(tmp_path: Path) -> None:
    rc_g = cli_main(["verify-golden"])
    assert rc_g == 0

    g_file = tmp_path / "tcf.sexpr"
    g_file.write_text(
        "(egraph (classes 3) (node 0 0 (1 2) 1) (node 1 1 (2) 1) "
        "(node 2 1 () 10) (node 3 2 (1) 0) (node 4 2 () 1))\n",
        encoding="utf-8",
    )
    rc_e = cli_main(["extract", str(g_file), "--root", "0"])
    assert rc_e == 0

    bad_cert = tmp_path / "bad_interval.json"
    bad_cert.write_text(
        json.dumps({"interval": {"is_bot": False, "lo": 9, "hi": 2}}), encoding="utf-8"
    )
    rc_v = cli_main(["verify", "interval_cert", str(bad_cert)])
    assert rc_v == 1
