"""Per-certificate Pure-Init Lean 4.37.0 proof emitter (0 Mathlib, 0 sorryAx, 0 Classical.choice).

Emits self-contained Lean 4.37.0 certificate verification modules importing `EqAbsCert`,
using only kernel `rfl` + constructive soundness theorems (`checkExtractionCert_sound`,
`evalDRedMask`) — zero `native_decide`, zero `sorryAx`, zero `Classical.choice`.
"""

from __future__ import annotations

import subprocess
from collections.abc import Sequence
from pathlib import Path

from eqabscert.ir import BHypergraph, ENode, ExtractionCert, JustifiedRule


def _lean_nat_list(vals: Sequence[int]) -> str:
    return "[" + ", ".join(str(int(v)) for v in vals) + "]"


def _lean_bool_list(vals: Sequence[bool]) -> str:
    return "[" + ", ".join("true" if v else "false" for v in vals) + "]"


def _lean_enode(node: ENode) -> str:
    return (
        f"{{ id := {node.node_id}, head := {node.head}, "
        f"children := {_lean_nat_list(node.children)}, cost := {node.cost} }}"
    )


def _lean_bhypergraph(graph: BHypergraph) -> str:
    nodes_str = ",\n    ".join(_lean_enode(n) for n in graph.nodes)
    return f"{{\n  numClasses := {graph.num_classes},\n  nodes := [\n    {nodes_str}\n  ]\n}}"


def emit_extraction_cert_lean(
    graph: BHypergraph,
    cert: ExtractionCert,
    theorem_prefix: str = "cert",
) -> str:
    """Emit a Pure-Init Lean 4.37.0 module verifying `cert` via `checkExtractionCert_sound`."""
    node_map = graph.node_by_id()
    choice_entries = ",\n    ".join(
        f"({c}, {_lean_enode(node_map[nid])})" for c, nid in sorted(cert.choices.items())
    )
    rank_entries = ",\n    ".join(f"({c}, {r})" for c, r in sorted(cert.ranks.items()))
    active_str = _lean_nat_list(cert.active_classes)

    return "\n".join(
        [
            "import EqAbsCert",
            "",
            "namespace EqAbsCert.Emitted",
            "",
            f"def {theorem_prefix}_graph : BHypergraph :=",
            _lean_bhypergraph(graph),
            "",
            f"def {theorem_prefix}_cert : ExtractionCert :=",
            "  {",
            f"    root := {cert.root},",
            f"    activeList := {active_str},",
            "    choiceMap := [",
            f"    {choice_entries}",
            "    ],",
            "    rankMap := [",
            f"    {rank_entries}",
            "    ],",
            f"    claimedCost := {cert.claimed_cost}",
            "  }",
            "",
            f"theorem {theorem_prefix}_cert_verified :",
            f"    checkExtractionCert {theorem_prefix}_graph {theorem_prefix}_cert = true := rfl",
            "",
            f"theorem {theorem_prefix}_cost_verified :",
            f"    certCost {theorem_prefix}_graph {theorem_prefix}_cert = "
            f"{cert.claimed_cost} := rfl",
            "",
            f"theorem {theorem_prefix}_legal_dag_exists :",
            f"    Nonempty (LegalDAG {theorem_prefix}_graph {cert.root}) :=",
            f"  checkExtractionCert_sound {theorem_prefix}_graph "
            f"{theorem_prefix}_cert {theorem_prefix}_cert_verified",
            "",
            "end EqAbsCert.Emitted",
            "",
        ]
    )


def emit_dred_cert_lean(
    rules: Sequence[JustifiedRule],
    alive_guards: Sequence[int],
    num_facts: int,
    expected_surviving: Sequence[int],
    theorem_prefix: str = "dred_cert",
) -> str:
    """Emit a Pure-Init Lean 4.37.0 module verifying zero-ghost DRed survival (EA5)."""
    rules_str = ",\n    ".join(
        f"{{ guard := {r.guard_id}, premises := {_lean_nat_list(r.premises)}, "
        f"conclusion := {r.conclusion} }}"
        for r in rules
    )
    alive_str = _lean_nat_list(alive_guards)
    steps = max(len(rules) + 2, num_facts + 2)
    surv_set = set(expected_surviving)
    expected_mask = _lean_bool_list([f in surv_set for f in range(num_facts)])

    return "\n".join(
        [
            "import EqAbsCert",
            "",
            "namespace EqAbsCert.Emitted",
            "",
            f"def {theorem_prefix}_rules : List JustifiedRule := [",
            f"    {rules_str}",
            "  ]",
            "",
            f"def {theorem_prefix}_alive : List Nat := {alive_str}",
            "",
            f"theorem {theorem_prefix}_mask_verified :",
            f"    evalDRedMask {theorem_prefix}_rules {theorem_prefix}_alive "
            f"{num_facts} {steps} = {expected_mask} := rfl",
            "",
            "end EqAbsCert.Emitted",
            "",
        ]
    )


def check_emitted_lean(lean_source: str, lean_project_dir: Path | None = None) -> tuple[bool, str]:
    """Run Lean 4.37.0 kernel verification on emitted source via stdin (`--stdin`)."""
    proj_dir = lean_project_dir or (Path(__file__).resolve().parents[2] / "lean")
    cmd = [
        "lake",
        "env",
        "lean",
        "-D",
        "warningAsError=true",
        "-D",
        "warn.sorry=true",
        "--stdin",
    ]
    proc = subprocess.run(
        cmd,
        input=lean_source,
        text=True,
        capture_output=True,
        cwd=str(proj_dir),
        check=False,
        timeout=60,
    )
    output = (proc.stdout + "\n" + proc.stderr).strip()
    return proc.returncode == 0, output
