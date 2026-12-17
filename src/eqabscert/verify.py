"""4-Way Semantic-Fidelity Verifier & Fail-Closed Certificate Auditor (ATK-01..ATK-12).

Cross-checks:
  1. Lean 4.37.0 golden vectors (`artifacts/golden_vectors.json` + `.sha256`)
  2. Compiled C++20/AVX-512F DLL (`artifacts/build/eqabscert_core.dll`)
  3. Pure-Python / Z3 reference mirror
  4. Live Concrete CFG Interpreter & Exhaustive Legal-DAG Enumerator

Also provides fail-closed verification for every certificate class so all 12 adversarial
red-team attacks (ATK-01..ATK-12) are deterministically rejected across both shim and MCP.
"""

from __future__ import annotations

import hashlib
import json
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from eqabscert.bhypergraph import (
    classify_local_dead,
    classify_local_dead_py,
    extract_optimal_certified,
    is_node_root_context_live_z3,
)
from eqabscert.concrete_oracle import enumerate_all_legal_dags
from eqabscert.dred_retract import dred_surviving_mask, verify_dred_certificate
from eqabscert.ir import (
    BHypergraph,
    ExtractionCert,
    IntInterval,
    JustifiedRule,
    canonical_sha256,
)
from eqabscert.native_bridge import get_native_core


@dataclass(frozen=True)
class VerifyResult:
    valid: bool
    cert_type: str
    reasons: tuple[str, ...]
    digest: str = ""
    details: dict[str, Any] | None = None

    def to_dict(self) -> dict[str, Any]:
        return {
            "valid": self.valid,
            "cert_type": self.cert_type,
            "reasons": list(self.reasons),
            "digest": self.digest,
            "details": self.details or {},
        }


def verify_extraction_cert_py(
    graph: BHypergraph, cert: ExtractionCert
) -> tuple[bool, int, list[str]]:
    """Pure-Python fail-closed mirror of Lean checkExtractionCert & C++ eqabs_verify_rank_dag."""
    errors: list[str] = []
    if not (0 <= cert.root < graph.num_classes):
        errors.append(f"ATK-10: root class {cert.root} out of bounds [0, {graph.num_classes})")
    if not cert.active_classes:
        errors.append("ATK-10: empty active_classes")
    if len(set(cert.active_classes)) != len(cert.active_classes):
        errors.append("ATK-10: duplicate entries in active_classes")
    active_set = set(cert.active_classes)
    if cert.root not in active_set:
        errors.append(f"ATK-10: root class {cert.root} missing from active_classes")
    for c in cert.active_classes:
        if not (0 <= c < graph.num_classes):
            errors.append(f"ATK-10: active class {c} out of bounds [0, {graph.num_classes})")

    node_map = graph.node_by_id()
    total_cost = 0
    for c in cert.active_classes:
        if not (0 <= c < graph.num_classes):
            continue
        nid = cert.choices.get(c)
        if nid is None or nid not in node_map:
            errors.append(f"Missing or unknown chosen node for active class {c}")
            continue
        node = node_map[nid]
        if node.head != c:
            errors.append(f"Chosen node {nid} has head {node.head} != active class {c}")
        total_cost += node.cost
        if c not in cert.ranks:
            errors.append(f"ATK-05: missing rank for active class {c}")
            continue
        rc = cert.ranks[c]
        for ch in node.children:
            if ch not in active_set:
                errors.append(f"Child class {ch} of node {nid} not in active_classes")
                continue
            if ch not in cert.ranks:
                errors.append(f"ATK-05: missing rank for child class {ch}")
                continue
            rch = cert.ranks[ch]
            if rch == rc:
                errors.append(f"ATK-07: equal-rank forgery rk[{ch}]={rch} == rk[{c}]={rc}")
            elif not (rch < rc):
                errors.append(f"ATK-05/BUG4: strict rank violation rk[{ch}]={rch} >= rk[{c}]={rc}")

    if cert.claimed_cost < 0:
        errors.append(f"Negative claimed_cost {cert.claimed_cost}")
    elif total_cost != cert.claimed_cost:
        errors.append(f"Cost mismatch: claimed {cert.claimed_cost} != computed {total_cost}")

    if cert.digest:
        expected_dig = canonical_sha256(cert.canonical_payload())
        if cert.digest != expected_dig:
            errors.append(f"ATK-12: tampered digest {cert.digest} != expected {expected_dig}")

    return len(errors) == 0, total_cost, errors


def verify_cert(cert_type: str, payload: dict[str, Any]) -> VerifyResult:
    """Unified fail-closed verifier blocking all 12 adversarial attacks (ATK-01..ATK-12)."""
    if not isinstance(payload, dict):
        return VerifyResult(False, cert_type, ("Payload must be a JSON object",))

    # Optional canonical digest check for any payload carrying expected_digest / digest
    if cert_type == "cfg_join":
        return _verify_cfg_join_payload(payload)
    if cert_type == "guarded_rewrite":
        return _verify_guarded_rewrite_payload(payload)
    if cert_type == "cycle_local_live":
        return _verify_cycle_local_live_payload(payload)
    if cert_type == "cycle_pruning_lossless":
        return _verify_cycle_pruning_payload(payload)
    if cert_type == "root_context_live":
        return _verify_root_context_live_payload(payload)
    if cert_type == "extraction_cert":
        return _verify_extraction_payload(payload)
    if cert_type == "dred_cert":
        return _verify_dred_payload(payload)
    if cert_type == "interval_cert":
        return _verify_interval_payload(payload)
    if cert_type == "golden_vectors":
        return _verify_golden_digest_payload(payload)
    return VerifyResult(False, cert_type, (f"Unknown certificate type: {cert_type}",))


def _verify_interval_payload(payload: dict[str, Any]) -> VerifyResult:
    try:
        iv = IntInterval.from_dict(payload["interval"])
    except (KeyError, ValueError, TypeError) as exc:
        return VerifyResult(False, "interval_cert", (f"ATK-09: {exc}",))
    if "digest" in payload:
        exp = canonical_sha256({"interval": iv.to_dict()})
        if payload["digest"] != exp:
            return VerifyResult(False, "interval_cert", ("ATK-12: digest mismatch",))
    return VerifyResult(
        True, "interval_cert", (), digest=canonical_sha256({"interval": iv.to_dict()})
    )


def _verify_cfg_join_payload(payload: dict[str, Any]) -> VerifyResult:
    errors: list[str] = []
    try:
        eqs_then = {tuple(sorted((str(a), str(b)))) for a, b in payload["eqs_then"]}
        eqs_else = {tuple(sorted((str(a), str(b)))) for a, b in payload["eqs_else"]}
        eqs_join = {tuple(sorted((str(a), str(b)))) for a, b in payload["eqs_join"]}
        x_then = IntInterval.from_dict(payload["x_then"])
        x_else = IntInterval.from_dict(payload["x_else"])
        x_join = IntInterval.from_dict(payload["x_join"])
    except (KeyError, ValueError, TypeError) as exc:
        return VerifyResult(False, "cfg_join", (f"ATK-09/malformed cfg_join: {exc}",))

    # EA2a: join equalities MUST be subset of E1 ∩ E2 (catches ATK-01 / BUG1a)
    allowed_eqs = eqs_then & eqs_else
    leaked = sorted(eqs_join - allowed_eqs)
    if leaked:
        errors.append(f"ATK-01/BUG1a: branch-leaked equalities at CFG join: {leaked}")

    # EA2a: join interval MUST over-approximate x_then ⊔ x_else (catches ATK-08)
    min_join = x_then.join(x_else)
    if not min_join.is_subset_of(x_join):
        errors.append(
            f"ATK-08: unsound CFG interval join {x_join.to_dict()} shrinks "
            f"required join {min_join.to_dict()}"
        )

    if "digest" in payload:
        body = {k: v for k, v in payload.items() if k != "digest"}
        if payload["digest"] != canonical_sha256(body):
            errors.append("ATK-12: tampered cfg_join digest")

    return VerifyResult(len(errors) == 0, "cfg_join", tuple(errors))


def _verify_guarded_rewrite_payload(payload: dict[str, Any]) -> VerifyResult:
    try:
        denom_iv = IntInterval.from_dict(payload["denom_interval"])
    except (KeyError, ValueError, TypeError) as exc:
        return VerifyResult(False, "guarded_rewrite", (f"ATK-09: {exc}",))
    rule = str(payload.get("rule", "div_cancel"))
    claimed_safe = bool(payload.get("claimed_safe", True))
    if rule == "div_cancel" and claimed_safe and not denom_iv.nz:
        return VerifyResult(
            False,
            "guarded_rewrite",
            (
                f"ATK-02/BUG1b: unguarded div-by-zero rewrite claimed safe on "
                f"{denom_iv.to_dict()} (0 ∈ γ(A(x)))",
            ),
        )
    if "digest" in payload:
        body = {k: v for k, v in payload.items() if k != "digest"}
        if payload["digest"] != canonical_sha256(body):
            return VerifyResult(False, "guarded_rewrite", ("ATK-12: tampered digest",))
    return VerifyResult(True, "guarded_rewrite", ())


def _verify_cycle_local_live_payload(payload: dict[str, Any]) -> VerifyResult:
    try:
        graph = BHypergraph.from_dict(payload["graph"])
        claimed_live = [int(nid) for nid in payload["claimed_local_live_ids"]]
    except (KeyError, ValueError, TypeError) as exc:
        return VerifyResult(False, "cycle_local_live", (f"ATK-10: {exc}",))
    live_mask_native = classify_local_dead(graph, use_native=True)
    live_mask_py, _, _ = classify_local_dead_py(graph)
    if live_mask_native != live_mask_py:
        return VerifyResult(False, "cycle_local_live", ("Internal parity fault: native != python",))
    true_live = {n.node_id for n, ok in zip(graph.nodes, live_mask_native, strict=True) if ok}
    bad = sorted(set(claimed_live) - true_live)
    if bad:
        return VerifyResult(
            False,
            "cycle_local_live",
            (f"ATK-03/BUG2: local-dead e-nodes claimed realizable: {bad}",),
        )
    return VerifyResult(True, "cycle_local_live", ())


def _verify_cycle_pruning_payload(payload: dict[str, Any]) -> VerifyResult:
    try:
        original = BHypergraph.from_dict(payload["original_graph"])
        pruned = BHypergraph.from_dict(payload["pruned_graph"])
        root = int(payload["root"])
    except (KeyError, ValueError, TypeError) as exc:
        return VerifyResult(False, "cycle_pruning_lossless", (f"ATK-10: {exc}",))
    if not (0 <= root < original.num_classes):
        return VerifyResult(False, "cycle_pruning_lossless", ("ATK-10: root out of bounds",))

    opt_orig = extract_optimal_certified(original, root)
    opt_pruned = extract_optimal_certified(pruned, root)
    if opt_orig is not None:
        if opt_pruned is None:
            return VerifyResult(
                False,
                "cycle_pruning_lossless",
                ("ATK-04/BUG3: lossy pruning eliminated all legal DAG extractions",),
            )
        if opt_pruned.claimed_cost > opt_orig.claimed_cost:
            return VerifyResult(
                False,
                "cycle_pruning_lossless",
                (
                    f"ATK-04/BUG3: lossy cycle-breaking sacrificed optimal DAG "
                    f"(pruned cost {opt_pruned.claimed_cost} > optimal {opt_orig.claimed_cost})",
                ),
            )
    # Also check whether any deleted node was actually root-context-live (strict lossless EA4b)
    pruned_ids = {n.node_id for n in pruned.nodes}
    for n in original.nodes:
        if n.node_id not in pruned_ids:
            is_rc_live, _ = is_node_root_context_live_z3(original, root, n.node_id)
            if is_rc_live:
                return VerifyResult(
                    False,
                    "cycle_pruning_lossless",
                    (
                        f"ATK-04/BUG3: deleted node {n.node_id} is root-context-live "
                        "(violates EA4b lossless pruning)",
                    ),
                )
    return VerifyResult(True, "cycle_pruning_lossless", ())


def _verify_root_context_live_payload(payload: dict[str, Any]) -> VerifyResult:
    try:
        graph = BHypergraph.from_dict(payload["graph"])
        root = int(payload["root"])
        node_id = int(payload["node_id"])
    except (KeyError, ValueError, TypeError) as exc:
        return VerifyResult(False, "root_context_live", (f"ATK-10: {exc}",))
    if not (0 <= root < graph.num_classes):
        return VerifyResult(False, "root_context_live", ("ATK-10: root out of bounds",))
    if node_id not in graph.node_by_id():
        return VerifyResult(False, "root_context_live", (f"ATK-10: unknown node_id {node_id}",))

    is_live, witness = is_node_root_context_live_z3(graph, root, node_id)
    if not is_live:
        return VerifyResult(
            False,
            "root_context_live",
            (
                f"ATK-11: root-context-dead e-node {node_id} forged as root-context-live "
                f"for root {root}",
            ),
        )
    return VerifyResult(
        True,
        "root_context_live",
        (),
        details={"witness_cost": witness.claimed_cost if witness else None},
    )


def _verify_extraction_payload(payload: dict[str, Any]) -> VerifyResult:
    try:
        graph = BHypergraph.from_dict(payload["graph"])
        cert = ExtractionCert.from_dict(payload["cert"])
    except (KeyError, ValueError, TypeError) as exc:
        return VerifyResult(False, "extraction_cert", (f"ATK-10: {exc}",))

    py_ok, py_cost, py_errors = verify_extraction_cert_py(graph, cert)
    core = get_native_core()
    dll_ok, dll_cost = core.verify_rank_dag(
        graph=graph,
        root=cert.root,
        active_classes=cert.active_classes,
        choices_by_class=cert.choices,
        ranks_by_class=cert.ranks,
        claimed_cost=cert.claimed_cost,
    )
    errors = list(py_errors)
    if dll_ok != py_ok and not errors:
        errors.append(f"Native DLL rejected extraction cert (dll_ok={dll_ok}, dll_cost={dll_cost})")
    if not dll_ok and py_ok:
        errors.append("Native DLL fail-closed rejection")
    return VerifyResult(
        valid=(py_ok and dll_ok and len(errors) == 0),
        cert_type="extraction_cert",
        reasons=tuple(errors),
        digest=cert.digest or canonical_sha256(cert.canonical_payload()),
        details={"py_cost": py_cost, "dll_cost": dll_cost},
    )


def _verify_dred_payload(payload: dict[str, Any]) -> VerifyResult:
    try:
        rules = [JustifiedRule.from_dict(r) for r in payload["rules"]]
        alive = [int(g) for g in payload["alive_guards"]]
        num_facts = int(payload["num_facts"])
        claimed = [int(f) for f in payload["claimed_surviving"]]
    except (KeyError, ValueError, TypeError) as exc:
        return VerifyResult(False, "dred_cert", (f"Malformed dred_cert: {exc}",))
    ok, errs = verify_dred_certificate(rules, alive, num_facts, claimed)
    if "digest" in payload:
        body = {k: v for k, v in payload.items() if k != "digest"}
        if payload["digest"] != canonical_sha256(body):
            ok = False
            errs.append("ATK-12: tampered dred_cert digest")
    return VerifyResult(ok, "dred_cert", tuple(errs))


def _verify_golden_digest_payload(payload: dict[str, Any]) -> VerifyResult:
    try:
        raw_bytes = str(payload["raw_json"]).encode("utf-8")
        claimed_sha = str(payload["expected_sha256"]).strip().lower()
    except (KeyError, TypeError) as exc:
        return VerifyResult(False, "golden_vectors", (f"Malformed golden payload: {exc}",))
    py_sha = hashlib.sha256(raw_bytes).hexdigest()
    dll_sha = get_native_core().sha256_canonical(raw_bytes)
    errors: list[str] = []
    if py_sha != dll_sha:
        errors.append(f"SHA-256 parity mismatch: py={py_sha} vs dll={dll_sha}")
    if py_sha != claimed_sha:
        errors.append(f"ATK-12: tampered golden_vectors digest {py_sha} != expected {claimed_sha}")
    return VerifyResult(len(errors) == 0, "golden_vectors", tuple(errors), digest=py_sha)


def verify_golden_vectors_4way(
    golden_path: Path | None = None,
) -> dict[str, Any]:
    """Execute full 4-way semantic-fidelity parity check against Lean golden_vectors.json."""
    repo_root = Path(__file__).resolve().parents[2]
    g_path = golden_path or (repo_root / "artifacts" / "golden_vectors.json")
    sha_path = Path(str(g_path) + ".sha256")
    raw_bytes = g_path.read_bytes()
    expected_sha = sha_path.read_text(encoding="utf-8").strip().split()[0].lower()

    core = get_native_core()
    py_sha = hashlib.sha256(raw_bytes).hexdigest()
    dll_sha = core.sha256_canonical(raw_bytes)
    if not (py_sha == dll_sha == expected_sha):
        raise AssertionError(
            f"Golden SHA-256 mismatch: lean={expected_sha}, py={py_sha}, dll={dll_sha}"
        )

    data = json.loads(raw_bytes.decode("utf-8"))
    counts = {
        "interval_vectors": 0,
        "cfg_join_vectors": 0,
        "bhypergraph_vectors": 0,
        "extraction_cert_vectors": 0,
        "dred_vectors": 0,
    }
    mismatches: list[str] = []

    # 1. Interval vectors: Lean <-> C++20/AVX-512F DLL <-> Python <-> Concrete endpoint samples
    iv_vecs = data["interval_vectors"]
    lhs_list = [IntInterval.from_dict(v["i1"]) for v in iv_vecs]
    rhs_list = [IntInterval.from_dict(v["i2"]) for v in iv_vecs]
    dll_meets, dll_joins, dll_widens = core.interval_batch_eval(lhs_list, rhs_list)

    for idx, v in enumerate(iv_vecs):
        counts["interval_vectors"] += 1
        name = v["name"]
        i1, i2 = lhs_list[idx], rhs_list[idx]
        lean_meet = IntInterval.from_dict(v["meet"])
        lean_join = IntInterval.from_dict(v["join"])
        lean_widen = IntInterval.from_dict(v["widen"])

        if not (i1.meet(i2) == lean_meet == dll_meets[idx]):
            mismatches.append(f"interval[{name}].meet mismatch")
        if not (i1.join(i2) == lean_join == dll_joins[idx]):
            mismatches.append(f"interval[{name}].join mismatch")
        if not (i1.widen(i2) == lean_widen == dll_widens[idx]):
            mismatches.append(f"interval[{name}].widen mismatch")

        # 4th leg: concrete integer witness spot-check on endpoints & zero
        probes = {0, -1, 1}
        for iv in (i1, i2):
            if not iv.is_bot:
                if iv.lo is not None:
                    probes.update({iv.lo - 1, iv.lo, iv.lo + 1})
                if iv.hi is not None:
                    probes.update({iv.hi - 1, iv.hi, iv.hi + 1})
        for pt in probes:
            if (i1.contains(pt) and i2.contains(pt)) != lean_meet.contains(pt):
                mismatches.append(f"interval[{name}].concrete_meet failed at {pt}")
            if (i1.contains(pt) or i2.contains(pt)) and not lean_join.contains(pt):
                mismatches.append(f"interval[{name}].concrete_join failed at {pt}")
            if (i1.contains(pt) or i2.contains(pt)) and not lean_widen.contains(pt):
                mismatches.append(f"interval[{name}].concrete_widen failed at {pt}")

    # 2. CFG join vectors: Lean <-> Python <-> C++20 DLL <-> Concrete branch semantics
    for v in data["cfg_join_vectors"]:
        counts["cfg_join_vectors"] += 1
        name = v["name"]
        eqs_t = {tuple(e) for e in v["eqs_then"]}
        eqs_e = {tuple(e) for e in v["eqs_else"]}
        eqs_j = {tuple(e) for e in v["eqs_join"]}
        if (eqs_t & eqs_e) != eqs_j:
            mismatches.append(f"cfg_join[{name}].eqs_join mismatch")
        xt = IntInterval.from_dict(v["x_then"])
        xe = IntInterval.from_dict(v["x_else"])
        xj = IntInterval.from_dict(v["x_join"])
        _, dll_j, _ = core.interval_batch_eval([xt], [xe])
        if not (xt.join(xe) == xj == dll_j[0]):
            mismatches.append(f"cfg_join[{name}].x_join mismatch")
        if xt.nz != bool(v["div_rewrite_safe_then"]) or xj.nz != bool(v["div_rewrite_safe_join"]):
            mismatches.append(f"cfg_join[{name}].nz_div_safe mismatch")
        if xj.nz and xj.contains(0):
            mismatches.append(f"cfg_join[{name}].concrete_zero_violation")

    # 3. B-hypergraph vectors: Lean <-> AVX-512F DLL <-> Python <-> Exhaustive Legal-DAG Enumerator
    for v in data["bhypergraph_vectors"]:
        counts["bhypergraph_vectors"] += 1
        name = v["name"]
        graph = BHypergraph.from_dict(v)
        py_live, py_reach, py_tiers = classify_local_dead_py(graph)
        dll_live, dll_matrix = core.local_dead_sweep(graph, return_matrix=True)

        if not (py_live == dll_live == v["local_live_mask"]):
            mismatches.append(f"bhypergraph[{name}].local_live_mask mismatch")
        if not (py_reach == dll_matrix == v["b_reach_without_by_class"]):
            mismatches.append(f"bhypergraph[{name}].b_reach_matrix mismatch")

        for forbid in range(graph.num_classes):
            r_dll, t_dll = core.b_reach_without(graph, forbid)
            if r_dll != v["b_reach_without_by_class"][forbid]:
                mismatches.append(f"bhypergraph[{name}].b_reach_without[{forbid}] mismatch")
            if not (t_dll == py_tiers[forbid] == v["discovery_tiers_by_class"][forbid]):
                mismatches.append(f"bhypergraph[{name}].discovery_tiers[{forbid}] mismatch")

        # 4th leg: Exhaustive brute-force legal DAG enumerator verifies exact local-live IFF!
        bf_live_ids: set[int] = set()
        for c in range(graph.num_classes):
            for dag in enumerate_all_legal_dags(graph, c):
                bf_live_ids.add(dag[c])
        bf_mask = [n.node_id in bf_live_ids for n in graph.nodes]
        if bf_mask != v["local_live_mask"]:
            mismatches.append(
                f"bhypergraph[{name}].exhaustive_oracle mismatch: "
                f"bf={bf_mask} vs lean={v['local_live_mask']}"
            )

    # 4. Extraction cert vectors: Lean <-> C++20 DLL <-> Python mirror
    for v in data["extraction_cert_vectors"]:
        counts["extraction_cert_vectors"] += 1
        name = v["name"]
        graph = BHypergraph.from_dict(v)
        choices = {int(e["class"]): int(e["node"]["id"]) for e in v["choice_map"]}
        ranks = {int(e["class"]): int(e["rank"]) for e in v["rank_map"]}
        cert = ExtractionCert(
            root=int(v["root"]),
            active_classes=tuple(int(c) for c in v["active_list"]),
            choices=choices,
            ranks=ranks,
            claimed_cost=int(v["claimed_cost"]),
        )
        py_ok, py_cost, _ = verify_extraction_cert_py(graph, cert)
        dll_ok, dll_cost = core.verify_rank_dag(
            graph=graph,
            root=cert.root,
            active_classes=cert.active_classes,
            choices_by_class=cert.choices,
            ranks_by_class=cert.ranks,
            claimed_cost=cert.claimed_cost,
        )
        expected_acc = bool(v["accepted"])
        if not (py_ok == dll_ok == expected_acc):
            mismatches.append(
                f"extraction[{name}].accepted mismatch: "
                f"lean={expected_acc}, py={py_ok}, dll={dll_ok}"
            )
        if expected_acc and not (py_cost == dll_cost == int(v["computed_cost"])):
            mismatches.append(
                f"extraction[{name}].cost mismatch: "
                f"lean={v['computed_cost']}, py={py_cost}, dll={dll_cost}"
            )

    # 5. DRed vectors: Lean <-> Python DRed engine
    for v in data["dred_vectors"]:
        counts["dred_vectors"] += 1
        name = v["name"]
        rules = [JustifiedRule.from_dict(r) for r in v["rules"]]
        mask = dred_surviving_mask(rules, v["alive_guards"], int(v["num_facts"]))
        if mask != v["surviving_mask"]:
            mismatches.append(f"dred[{name}] mismatch: py={mask} vs lean={v['surviving_mask']}")

    total_vectors = sum(counts.values())
    return {
        "schema_version": data["schema_version"],
        "lean_version": data["lean_version"],
        "sha256_verified": True,
        "sha256": py_sha,
        "counts": counts,
        "total_vectors": total_vectors,
        "mismatches": mismatches,
        "all_4way_parity_passed": len(mismatches) == 0,
    }
