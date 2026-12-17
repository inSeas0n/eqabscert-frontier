"""Unified 3-Cohort Benchmark & Verification Runner -> artifacts/phase1_report.json."""

from __future__ import annotations

import json
import platform
import sys
from pathlib import Path
from typing import Any

# Ensure sibling bench/ and proofs/ imports resolve when invoked directly
_REPO_ROOT = Path(__file__).resolve().parents[1]
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

from bench.cohort_a_parity_and_workloads import run_cohort_a  # noqa: E402
from bench.cohort_b_constellation_and_avx512 import run_cohort_b  # noqa: E402
from bench.cohort_c_redteam_12atk import run_cohort_c  # noqa: E402
from proofs.symbolic.verify_eqabscert_z3 import run_all_z3_checks  # noqa: E402


def run_all() -> dict[str, Any]:
    z3_summary = run_all_z3_checks()
    cohort_a = run_cohort_a()
    cohort_b = run_cohort_b()
    cohort_c = run_cohort_c()

    all_passed = (
        z3_summary["all_passed"]
        and cohort_a["all_passed"]
        and cohort_b["all_passed"]
        and cohort_c["all_passed"]
    )
    report: dict[str, Any] = {
        "schema_version": "eqabscert.phase1_report.v1.0.0",
        "eqabscert_version": "1.0.0",
        "all_passed": all_passed,
        "environment": {
            "python_version": platform.python_version(),
            "platform": platform.platform(),
            "processor": platform.processor(),
        },
        "z3_summary": {
            "z3_version": z3_summary["z3_version"],
            "total_checks": z3_summary["total_checks"],
            "passed_checks": z3_summary["passed_checks"],
            "all_passed": z3_summary["all_passed"],
        },
        "cohort_a": cohort_a,
        "cohort_b": cohort_b,
        "cohort_c": cohort_c,
    }
    return report


def main() -> int:
    report = run_all()
    out_path = _REPO_ROOT / "artifacts" / "phase1_report.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n")
    summary = {
        "all_passed": report["all_passed"],
        "z3": f"{report['z3_summary']['passed_checks']}/{report['z3_summary']['total_checks']}",
        "cohort_a_golden_4way": report["cohort_a"]["four_way_parity"]["total_vectors"],
        "cohort_a_exhaustive_graphs": report["cohort_a"]["exhaustive_small_cyclic"]["num_graphs"],
        "cohort_a_benchmarks": (
            f"{report['cohort_a']['structured_24_benchmarks']['passed_benchmarks']}/"
            f"{report['cohort_a']['structured_24_benchmarks']['total_benchmarks']}"
        ),
        "cohort_b_passed": report["cohort_b"]["all_passed"],
        "cohort_c_blocked": (
            f"{report['cohort_c']['attacks_blocked']}/{report['cohort_c']['attacks_total']}"
        ),
        "report_path": "artifacts/phase1_report.json",
    }
    print(json.dumps(summary, indent=2))
    return 0 if report["all_passed"] else 1


if __name__ == "__main__":
    sys.exit(main())
