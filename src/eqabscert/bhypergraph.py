"""Directed B-Hypergraph E-Graph Cycle Classifier & Certified Optimal DAG Extractor.

Implements:
- Exact polynomial bottom-up B-reachability in H \\ {c} with discovery tiers (EA3a/EA3b)
- Lossless local-dead pruning (AVX-512F accelerated or Pure-Python mirror)
- Exact Z3 SMT root-context-dead classifier with strict root-reachability (EA4a, ATK-11)
- Topological Choice Freedom (TCF) residual cycle detector (EA4b, BUG3)
- Exact Z3 Optimize rank-certified optimal acyclic DAG extractor (EA4c, BUG4)
- Baseline greedy cycle-breaker for empirical Cohort A/B optimality comparison
"""

from __future__ import annotations

from collections import deque
from dataclasses import dataclass
from typing import Any

import z3

from eqabscert.ir import BHypergraph, ENode, ExtractionCert, canonical_sha256
from eqabscert.native_bridge import get_native_core


def b_reach_without_py(graph: BHypergraph, forbid_class: int) -> tuple[list[bool], list[int]]:
    """Pure-Python exact mirror of Lean bReachWithout & synchronous discovery_tiers."""
    n_cls = graph.num_classes
    reach = [False] * n_cls
    tiers = [-1] * n_cls

    for tier in range(1, n_cls + 1):
        nxt = list(reach)
        changed = False
        for node in graph.nodes:
            h = node.head
            if h == forbid_class or reach[h]:
                continue
            if all(reach[ch] for ch in node.children):
                if not nxt[h]:
                    nxt[h] = True
                    changed = True
                if tiers[h] == -1:
                    tiers[h] = tier
        reach = nxt
        if not changed:
            break
    return reach, tiers


def classify_local_dead_py(
    graph: BHypergraph,
) -> tuple[list[bool], list[list[bool]], list[list[int]]]:
    """Pure-Python all-classes EA3 local-live classification with full reach/tier tables."""
    reach_by_forbid: list[list[bool]] = []
    tiers_by_forbid: list[list[int]] = []
    for forbid in range(graph.num_classes):
        r, t = b_reach_without_py(graph, forbid)
        reach_by_forbid.append(r)
        tiers_by_forbid.append(t)

    live_mask: list[bool] = []
    for node in graph.nodes:
        r_for_head = reach_by_forbid[node.head]
        live_mask.append(all(r_for_head[ch] for ch in node.children))
    return live_mask, reach_by_forbid, tiers_by_forbid


def classify_local_dead(graph: BHypergraph, use_native: bool = True) -> list[bool]:
    """Compute exact EA3 local-live mask (True=local-live, False=local-dead)."""
    if use_native:
        core = get_native_core()
        live_mask, _ = core.local_dead_sweep(graph, return_matrix=False)
        return live_mask
    live_mask, _, _ = classify_local_dead_py(graph)
    return live_mask


def prune_local_dead(graph: BHypergraph, use_native: bool = True) -> tuple[BHypergraph, list[int]]:
    """Losslessly delete all EA3 local-dead e-nodes."""
    live_mask = classify_local_dead(graph, use_native=use_native)
    kept: list[ENode] = []
    deleted_ids: list[int] = []
    for node, is_live in zip(graph.nodes, live_mask, strict=True):
        if is_live:
            kept.append(node)
        else:
            deleted_ids.append(node.node_id)
    pruned = BHypergraph(
        num_classes=graph.num_classes,
        nodes=tuple(kept),
        name=f"{graph.name}_local_pruned" if graph.name else "local_pruned",
    )
    return pruned, deleted_ids


def _build_legal_dag_z3_constraints(
    graph: BHypergraph, root: int
) -> tuple[dict[int, Any], dict[int, Any], dict[int, Any], list[Any]]:
    """Build exact Z3 constraints for legal root-rooted strictly-ranked acyclic DAGs.

    Includes strict upward parent reachability so EVERY active class is reachable from root
    (no floating unreachable islands — closes ATK-11!).
    """
    n_cls = graph.num_classes
    act: dict[int, Any] = {c: z3.Bool(f"act_{c}") for c in range(n_cls)}
    rk: dict[int, Any] = {c: z3.Int(f"rk_{c}") for c in range(n_cls)}
    pick: dict[int, Any] = {n.node_id: z3.Bool(f"pick_{n.node_id}") for n in graph.nodes}

    nodes_by_head: dict[int, list[ENode]] = {c: [] for c in range(n_cls)}
    parent_nodes: dict[int, list[ENode]] = {c: [] for c in range(n_cls)}
    for n in graph.nodes:
        nodes_by_head[n.head].append(n)
        for ch in set(n.children):
            parent_nodes[ch].append(n)

    constraints: list[Any] = [act[root]]
    for c in range(n_cls):
        constraints.append(z3.And(0 <= rk[c], rk[c] < n_cls))
        c_nodes = nodes_by_head[c]
        if not c_nodes:
            constraints.append(z3.Not(act[c]))
        else:
            c_picks = [pick[n.node_id] for n in c_nodes]
            # If active, pick at least one; if inactive, pick none; always at most one
            constraints.append(z3.Implies(act[c], z3.Or(*c_picks)))
            for p in c_picks:
                constraints.append(z3.Implies(p, act[c]))
            if len(c_picks) > 1:
                constraints.append(z3.AtMost(*c_picks, 1))
        # Strict root-reachability: every active non-root class needs a picked parent
        if c != root:
            p_nodes = parent_nodes[c]
            if not p_nodes:
                constraints.append(z3.Not(act[c]))
            else:
                constraints.append(z3.Implies(act[c], z3.Or(*[pick[p.node_id] for p in p_nodes])))

    for n in graph.nodes:
        p = pick[n.node_id]
        for ch in n.children:
            if ch == n.head:
                constraints.append(z3.Not(p))
            else:
                constraints.append(z3.Implies(p, z3.And(act[ch], rk[ch] < rk[n.head])))

    return act, rk, pick, constraints


def _model_to_extraction_cert(
    graph: BHypergraph,
    root: int,
    model: z3.ModelRef,
    act: dict[int, Any],
    rk: dict[int, Any],
    pick: dict[int, Any],
) -> ExtractionCert:
    active: list[int] = []
    choices: dict[int, int] = {}
    ranks: dict[int, int] = {}
    node_map = graph.node_by_id()
    for c in range(graph.num_classes):
        if z3.is_true(model.evaluate(act[c], model_completion=True)):
            active.append(c)
            r_val = model.evaluate(rk[c], model_completion=True)
            ranks[c] = int(r_val.as_long())  # type: ignore[union-attr]
    for n in graph.nodes:
        if z3.is_true(model.evaluate(pick[n.node_id], model_completion=True)):
            choices[n.head] = n.node_id
    # Normalize ranks to compact non-negative integers preserving strict order
    sorted_vals = sorted(set(ranks.values()))
    val_to_norm = {v: idx for idx, v in enumerate(sorted_vals)}
    norm_ranks = {c: val_to_norm[r] for c, r in ranks.items()}
    total_cost = sum(node_map[choices[c]].cost for c in active)
    return ExtractionCert(
        root=root,
        active_classes=tuple(sorted(active)),
        choices=choices,
        ranks=norm_ranks,
        claimed_cost=total_cost,
    ).with_digest()


def is_node_root_context_live_z3(
    graph: BHypergraph, root: int, target_node_id: int
) -> tuple[bool, ExtractionCert | None]:
    """Exact EA4a Z3 check: does target_node_id participate in ANY legal root-rooted DAG?"""
    if not (0 <= root < graph.num_classes):
        return False, None
    node_map = graph.node_by_id()
    if target_node_id not in node_map:
        return False, None

    act, rk, pick, constraints = _build_legal_dag_z3_constraints(graph, root)
    solver = z3.Solver()
    solver.add(*constraints)
    solver.add(pick[target_node_id])
    res = solver.check()
    if res == z3.unknown:
        raise RuntimeError(
            f"Z3 returned unknown checking root-context liveness of {target_node_id}"
        )
    if res != z3.sat:
        return False, None
    cert = _model_to_extraction_cert(graph, root, solver.model(), act, rk, pick)
    return True, cert


def extract_optimal_certified(graph: BHypergraph, root: int) -> ExtractionCert | None:
    """Exact rank-certified globally optimal acyclic DAG extractor via Z3 Optimize (EA4c)."""
    if not (0 <= root < graph.num_classes):
        raise ValueError(f"Out-of-bounds root class {root} for num_classes={graph.num_classes}")
    act, rk, pick, constraints = _build_legal_dag_z3_constraints(graph, root)
    opt = z3.Optimize()
    for c in constraints:
        opt.add(c)
    cost_terms = [z3.If(pick[n.node_id], n.cost, 0) for n in graph.nodes]
    total_expr = z3.Sum(*cost_terms) if cost_terms else z3.IntVal(0)
    opt.minimize(total_expr)
    res = opt.check()
    if res == z3.unknown:
        raise RuntimeError("Z3 Optimize returned unknown (fail-closed)")
    if res != z3.sat:
        return None
    return _model_to_extraction_cert(graph, root, opt.model(), act, rk, pick)


def _nodes_on_residual_cycles(graph: BHypergraph, live_ids: set[int]) -> set[int]:
    """Identify live e-nodes belonging to directed class cycles (SCCs of size >= 2 or self-loop)."""
    # Tarjan SCC on the class dependency graph restricted to live_ids
    adj: dict[int, set[int]] = {c: set() for c in range(graph.num_classes)}
    live_nodes = [n for n in graph.nodes if n.node_id in live_ids]
    for n in live_nodes:
        for ch in n.children:
            adj[n.head].add(ch)

    index_counter = [0]
    indices: dict[int, int] = {}
    lowlink: dict[int, int] = {}
    stack: list[int] = []
    on_stack: set[int] = set()
    cyclic_classes: set[int] = set()

    def strongconnect(v: int) -> None:
        indices[v] = index_counter[0]
        lowlink[v] = index_counter[0]
        index_counter[0] += 1
        stack.append(v)
        on_stack.add(v)
        for w in sorted(adj[v]):
            if w not in indices:
                strongconnect(w)
                lowlink[v] = min(lowlink[v], lowlink[w])
            elif w in on_stack:
                lowlink[v] = min(lowlink[v], indices[w])
        if lowlink[v] == indices[v]:
            scc: list[int] = []
            while True:
                w = stack.pop()
                on_stack.remove(w)
                scc.append(w)
                if w == v:
                    break
            if len(scc) >= 2:
                cyclic_classes.update(scc)

    for c in range(graph.num_classes):
        if c not in indices:
            strongconnect(c)

    tcf_ids: set[int] = set()
    for n in live_nodes:
        if n.head in cyclic_classes and any(ch in cyclic_classes for ch in n.children):
            tcf_ids.add(n.node_id)
    return tcf_ids


@dataclass(frozen=True)
class CycleClassification:
    """3-way partition of e-nodes per arXiv:2612.04180 + EA3/EA4."""

    root: int | None
    local_dead_ids: tuple[int, ...]
    root_context_dead_ids: tuple[int, ...]
    tcf_cycle_ids: tuple[int, ...]
    acyclic_live_ids: tuple[int, ...]
    local_live_mask: tuple[bool, ...]
    witness_dags: dict[int, ExtractionCert]
    digest: str

    def to_dict(self) -> dict[str, Any]:
        return {
            "root": self.root,
            "local_dead_ids": list(self.local_dead_ids),
            "root_context_dead_ids": list(self.root_context_dead_ids),
            "tcf_cycle_ids": list(self.tcf_cycle_ids),
            "acyclic_live_ids": list(self.acyclic_live_ids),
            "local_live_mask": list(self.local_live_mask),
            "digest": self.digest,
        }


def classify_cycles(
    graph: BHypergraph,
    root: int | None = None,
    use_native: bool = True,
    exact_root_context: bool = True,
) -> CycleClassification:
    """Classify every e-node into local-dead, root-context-dead, TCF, or acyclic-live."""
    live_mask = classify_local_dead(graph, use_native=use_native)
    local_dead: list[int] = []
    local_live_nodes: list[ENode] = []
    for n, is_live in zip(graph.nodes, live_mask, strict=True):
        if is_live:
            local_live_nodes.append(n)
        else:
            local_dead.append(n.node_id)

    pruned_local = BHypergraph(
        num_classes=graph.num_classes, nodes=tuple(local_live_nodes), name=graph.name
    )

    root_ctx_dead: list[int] = []
    surviving_live_ids: set[int] = set()
    witness_dags: dict[int, ExtractionCert] = {}

    if root is not None and exact_root_context:
        if not (0 <= root < graph.num_classes):
            raise ValueError(f"Out-of-bounds root class {root}")
        # Fast BFS reachability filter from root before Z3
        reachable_from_root: set[int] = set()
        by_head = pruned_local.nodes_by_head()
        q: deque[int] = deque([root])
        reachable_from_root.add(root)
        while q:
            u = q.popleft()
            for n in by_head[u]:
                for ch in n.children:
                    if ch not in reachable_from_root:
                        reachable_from_root.add(ch)
                        q.append(ch)
        for n in local_live_nodes:
            if n.head not in reachable_from_root:
                root_ctx_dead.append(n.node_id)
                continue
            is_rc_live, cert = is_node_root_context_live_z3(pruned_local, root, n.node_id)
            if is_rc_live and cert is not None:
                surviving_live_ids.add(n.node_id)
                witness_dags[n.node_id] = cert
            else:
                root_ctx_dead.append(n.node_id)
    else:
        surviving_live_ids = {n.node_id for n in local_live_nodes}

    tcf_ids = _nodes_on_residual_cycles(pruned_local, surviving_live_ids)
    acyclic_live_ids = surviving_live_ids - tcf_ids

    payload = {
        "root": root,
        "local_dead_ids": sorted(local_dead),
        "root_context_dead_ids": sorted(root_ctx_dead),
        "tcf_cycle_ids": sorted(tcf_ids),
        "acyclic_live_ids": sorted(acyclic_live_ids),
    }
    return CycleClassification(
        root=root,
        local_dead_ids=tuple(sorted(local_dead)),
        root_context_dead_ids=tuple(sorted(root_ctx_dead)),
        tcf_cycle_ids=tuple(sorted(tcf_ids)),
        acyclic_live_ids=tuple(sorted(acyclic_live_ids)),
        local_live_mask=tuple(live_mask),
        witness_dags=witness_dags,
        digest=canonical_sha256(payload),
    )


def prune_lossless(
    graph: BHypergraph,
    root: int | None = None,
    use_native: bool = True,
    prune_root_context_dead: bool = True,
) -> tuple[BHypergraph, CycleClassification]:
    """Losslessly prune all local-dead (and optionally root-context-dead) e-nodes (EA3 + EA4a)."""
    cls = classify_cycles(
        graph,
        root=root,
        use_native=use_native,
        exact_root_context=(root is not None and prune_root_context_dead),
    )
    remove_ids = set(cls.local_dead_ids) | set(cls.root_context_dead_ids)
    kept = tuple(n for n in graph.nodes if n.node_id not in remove_ids)
    pruned = BHypergraph(
        num_classes=graph.num_classes,
        nodes=kept,
        name=f"{graph.name}_lossless" if graph.name else "lossless",
    )
    return pruned, cls


def heuristic_greedy_cycle_break(
    graph: BHypergraph, root: int
) -> tuple[BHypergraph, ExtractionCert | None]:
    """Naive DFS/greedy cycle-breaker baseline (models BUG3 lossy cycle deletion).

    Deletes the first cyclic e-node encountered in ascending node_id order on any cycle,
    ignoring global cost optimality (demonstrating BUG3 on TCF graphs).
    """
    remaining = list(graph.nodes)
    # Iteratively delete the lowest-id non-leaf node belonging to a directed cycle
    while True:
        cur_g = BHypergraph(num_classes=graph.num_classes, nodes=tuple(remaining), name="tmp")
        live_ids = {n.node_id for n in remaining}
        cyc_ids = _nodes_on_residual_cycles(cur_g, live_ids)
        # Also catch self-loops
        for n in remaining:
            if n.head in n.children:
                cyc_ids.add(n.node_id)
        if not cyc_ids:
            break
        victim = min(cyc_ids)
        remaining = [n for n in remaining if n.node_id != victim]
    broken = BHypergraph(
        num_classes=graph.num_classes,
        nodes=tuple(remaining),
        name=f"{graph.name}_heuristic_broken" if graph.name else "heuristic_broken",
    )
    return broken, extract_optimal_certified(broken, root)
