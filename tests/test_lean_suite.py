"""Sequential Pure-Init Lean 4.37.0 audit, 10/10 negative controls, & emitted cert kernel check."""

from __future__ import annotations

import subprocess
from pathlib import Path

from eqabscert.bhypergraph import extract_optimal_certified
from eqabscert.ir import BHypergraph, ENode, JustifiedRule
from eqabscert.lean_emitter import (
    check_emitted_lean,
    emit_dred_cert_lean,
    emit_extraction_cert_lean,
)

_REPO_ROOT = Path(__file__).resolve().parents[1]
_LEAN_DIR = _REPO_ROOT / "lean"


def test_verify_axioms_zero_sorry_zero_classical_choice() -> None:
    proc = subprocess.run(
        [
            "lake",
            "env",
            "lean",
            "-D",
            "warningAsError=true",
            "-D",
            "warn.sorry=true",
            "VerifyAxioms.lean",
        ],
        cwd=str(_LEAN_DIR),
        capture_output=True,
        text=True,
        check=False,
        timeout=120,
    )
    out = proc.stdout + "\n" + proc.stderr
    assert proc.returncode == 0, out
    lines = [
        line.strip()
        for line in out.splitlines()
        if line.strip().startswith("'EqAbsCert.")
    ]
    assert len(lines) == 64, f"Expected 64 audited theorems, got {len(lines)}"
    for forbidden in ("Classical.choice", "sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"):
        assert forbidden not in out, f"Forbidden axiom {forbidden} found in VerifyAxioms output"


def test_all_10_negative_controls_fail_kernel_elaboration() -> None:
    neg_dir = _LEAN_DIR / "neg"
    neg_files = sorted(neg_dir.glob("neg_*.lean"))
    assert len(neg_files) == 10
    for nf in neg_files:
        proc = subprocess.run(
            [
                "lake",
                "env",
                "lean",
                "-D",
                "warningAsError=true",
                "-D",
                "warn.sorry=true",
                str(nf),
            ],
            cwd=str(_LEAN_DIR),
            capture_output=True,
            text=True,
            check=False,
            timeout=60,
        )
        assert proc.returncode == 1, (
            f"Negative control {nf.name} unexpectedly passed (rc={proc.returncode})"
        )


def test_emitted_lean_extraction_and_dred_certs_kernel_check() -> None:
    tcf = BHypergraph(
        num_classes=3,
        nodes=(
            ENode(0, 0, (1, 2), 1),
            ENode(1, 1, (2,), 1),
            ENode(2, 1, (), 10),
            ENode(3, 2, (1,), 0),
            ENode(4, 2, (), 1),
        ),
    )
    cert = extract_optimal_certified(tcf, root=0)
    assert cert is not None
    lean_src = emit_extraction_cert_lean(tcf, cert, theorem_prefix="tcf_live")
    ok, output = check_emitted_lean(lean_src, lean_project_dir=_LEAN_DIR)
    assert ok is True, output

    dred_src = emit_dred_cert_lean(
        rules=[
            JustifiedRule(1, (), 0),
            JustifiedRule(2, (), 0),
            JustifiedRule(1, (0,), 1),
        ],
        alive_guards=[2],
        num_facts=2,
        expected_surviving=[0],
        theorem_prefix="dred_live",
    )
    ok_d, output_d = check_emitted_lean(dred_src, lean_project_dir=_LEAN_DIR)
    assert ok_d is True, output_d
