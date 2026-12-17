"""Command-line interface (`eqabscert`) for EqAbsCert v1.0.0."""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path
from typing import Any

from eqabscert.ir import BHypergraph, ExtractionCert
from eqabscert.lean_emitter import emit_extraction_cert_lean
from eqabscert.shim import (
    classify_cycles,
    extract_certified,
    prune_lossless,
    retract_guard,
    saturate_cfg,
    verify_cert,
)
from eqabscert.verify import verify_golden_vectors_4way


def _load_json_or_text(path: str) -> Any:
    p = Path(path)
    text = p.read_text(encoding="utf-8")
    if p.suffix.lower() == ".json":
        return json.loads(text)
    return text


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="eqabscert",
        description=(
            "EqAbsCert v1.0.0 — Flow-Sensitive Abstract-Interpretation EqSat & "
            "Lossless B-Hyperpath E-Graph Cycle Certifier"
        ),
    )
    sub = parser.add_subparsers(dest="command", required=True)

    p_vg = sub.add_parser("verify-golden", help="Run 4-way golden_vectors.json parity check")
    p_vg.add_argument("--path", default=None, help="Optional path to golden_vectors.json")

    p_sat = sub.add_parser("saturate", help="Saturate a CFG (JSON or Python-subset file)")
    p_sat.add_argument("input", help="Path to CFG .json or .py file")

    p_cls = sub.add_parser("classify", help="Classify e-graph cycles (JSON or S-expr)")
    p_cls.add_argument("input", help="Path to e-graph .json or .sexpr file")
    p_cls.add_argument("--root", type=int, default=None, help="Optional root e-class")
    p_cls.add_argument("--no-native", action="store_true", help="Disable AVX-512F DLL")

    p_pr = sub.add_parser("prune", help="Losslessly prune local-dead & root-context-dead cycles")
    p_pr.add_argument("input", help="Path to e-graph .json or .sexpr file")
    p_pr.add_argument("--root", type=int, default=None, help="Optional root e-class")

    p_ext = sub.add_parser("extract", help="Extract rank-certified optimal acyclic DAG")
    p_ext.add_argument("input", help="Path to e-graph .json or .sexpr file")
    p_ext.add_argument("--root", type=int, default=0, help="Root e-class (default: 0)")
    p_ext.add_argument("--emit-lean", action="store_true", help="Include Lean 4.37.0 cert")

    p_ret = sub.add_parser("retract", help="Run incremental DRed guard retraction")
    p_ret.add_argument("input", help="Path to DRed task JSON")

    p_ver = sub.add_parser("verify", help="Verify an EqAbsCert certificate JSON fail-closed")
    p_ver.add_argument("cert_type", help="Certificate type (e.g., extraction_cert, cfg_join)")
    p_ver.add_argument("input", help="Path to payload JSON")

    p_lean = sub.add_parser("emit-lean", help="Emit Lean 4.37.0 proof for an extraction cert JSON")
    p_lean.add_argument("input", help="Path to JSON containing graph and cert")
    return parser


def main(argv: list[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)

    if args.command == "verify-golden":
        res = verify_golden_vectors_4way(Path(args.path) if args.path else None)
        print(json.dumps(res, indent=2))
        return 0 if res["all_4way_parity_passed"] else 1

    if args.command == "saturate":
        data = _load_json_or_text(args.input)
        res = saturate_cfg(data)
        print(json.dumps(res, indent=2))
        return 0 if res["post_fixpoint_valid"] else 1

    if args.command == "classify":
        data = _load_json_or_text(args.input)
        res = classify_cycles(data, root=args.root, use_native=not args.no_native)
        print(json.dumps(res, indent=2))
        return 0

    if args.command == "prune":
        data = _load_json_or_text(args.input)
        res = prune_lossless(data, root=args.root)
        print(json.dumps(res, indent=2))
        return 0

    if args.command == "extract":
        data = _load_json_or_text(args.input)
        res = extract_certified(data, root=args.root, emit_lean=args.emit_lean)
        print(json.dumps(res, indent=2))
        return 0 if res.get("verified") else 1

    if args.command == "retract":
        data = json.loads(Path(args.input).read_text(encoding="utf-8"))
        res = retract_guard(
            rules=data["rules"],
            alive_guards=data["alive_guards"],
            retracted_guards=data["retracted_guards"],
            num_facts=data.get("num_facts"),
        )
        print(json.dumps(res, indent=2))
        return 0 if res["zero_ghost_verified"] else 1

    if args.command == "verify":
        data = json.loads(Path(args.input).read_text(encoding="utf-8"))
        res = verify_cert(args.cert_type, data)
        print(json.dumps(res, indent=2))
        return 0 if res["valid"] else 1

    if args.command == "emit-lean":
        data = json.loads(Path(args.input).read_text(encoding="utf-8"))
        g = BHypergraph.from_dict(data["graph"])
        cert = ExtractionCert.from_dict(data["cert"])
        print(emit_extraction_cert_lean(g, cert))
        return 0

    return 1


if __name__ == "__main__":
    sys.exit(main())
