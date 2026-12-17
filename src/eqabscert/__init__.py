"""EqAbsCert v1.0.0 — Proof-Carrying Flow-Sensitive Abstract-Interpretation EqSat &
Lossless B-Hyperpath E-Graph Cycle Certifier.
"""

from __future__ import annotations

from eqabscert.ir import (
    BHypergraph,
    BranchGuard,
    CFGBlock,
    CFGProgram,
    CFGStmt,
    ENode,
    Expr,
    ExtractionCert,
    IntInterval,
    JustifiedRule,
)
from eqabscert.shim import (
    classify_cycles,
    extract_certified,
    import_python_cfg,
    import_sexpr_egraph,
    prune_lossless,
    retract_guard,
    saturate_cfg,
    verify_cert,
)
from eqabscert.verify import verify_golden_vectors_4way

__version__ = "1.0.0"

__all__ = [
    "__version__",
    "BHypergraph",
    "BranchGuard",
    "CFGBlock",
    "CFGProgram",
    "CFGStmt",
    "ENode",
    "Expr",
    "ExtractionCert",
    "IntInterval",
    "JustifiedRule",
    "classify_cycles",
    "extract_certified",
    "import_python_cfg",
    "import_sexpr_egraph",
    "prune_lossless",
    "retract_guard",
    "saturate_cfg",
    "verify_cert",
    "verify_golden_vectors_4way",
]
