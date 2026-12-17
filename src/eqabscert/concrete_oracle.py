"""Concrete Oracle (4th Leg of 4-Way Semantic-Fidelity Guard, SCI=∞ Defense).

Provides:
1. Live Concrete CFG Interpreter executing CFGProgram on concrete integer environments,
   checking branch guards, trapping division-by-zero (BUG1b), and cross-checking every
   visited concrete state against CFGSaturationCert (EA1a, EA1b, EA2a, EA2b).
2. Exhaustive Brute-Force Legal Acyclic DAG Enumerator for small cyclic e-graphs,
   establishing exact ground truth for local-dead (EA3), root-context-dead (EA4a),
   topological choice freedom (EA4b), and globally optimal DAG cost (EA4c).
"""

from __future__ import annotations

from collections import deque
from dataclasses import dataclass
from typing import Any

from eqabscert.abs_interp import CFGSaturationCert
from eqabscert.ir import BHypergraph, BranchGuard, CFGProgram, ENode, Expr


def eval_expr_concrete(expr: Expr, env: dict[str, int]) -> int:
    if expr.kind == "const":
        assert isinstance(expr.value, int)
        return expr.value
    if expr.kind == "var":
        assert isinstance(expr.value, str)
        if expr.value not in env:
            raise KeyError(f"Unbound concrete variable: {expr.value}")
        return env[expr.value]
    if expr.kind == "binop":
        assert expr.left is not None and expr.right is not None and expr.op is not None
        lv = eval_expr_concrete(expr.left, env)
        rv = eval_expr_concrete(expr.right, env)
        if expr.op == "+":
            return lv + rv
        if expr.op == "-":
            return lv - rv
        if expr.op == "*":
            return lv * rv
        if expr.op == "//":
            if rv == 0:
                raise ZeroDivisionError("Concrete division by zero trapped (BUG1b)")
            return lv // rv
    raise ValueError(f"Unsupported Expr: {expr}")


def eval_guard_concrete(guard: BranchGuard, env: dict[str, int]) -> bool:
    if guard.kind == "true":
        return True
    lv = env[guard.lhs]
    rv = guard.rhs if isinstance(guard.rhs, int) else env[str(guard.rhs)]
    if guard.kind == "eq":
        return lv == rv
    if guard.kind == "ne":
        return lv != rv
    if guard.kind == "lt":
        return lv < rv
    if guard.kind == "le":
        return lv <= rv
    if guard.kind == "gt":
        return lv > rv
    if guard.kind == "ge":
        return lv >= rv
    raise ValueError(f"Unsupported BranchGuard kind: {guard.kind}")


@dataclass(frozen=True)
class ConcreteTrace:
    steps: tuple[tuple[str, dict[str, int]], ...]
    halted_normally: bool
    trapped_div_zero: bool
    final_env: dict[str, int]


def run_concrete_cfg(
    program: CFGProgram, init_env: dict[str, int], max_steps: int = 500
) -> ConcreteTrace:
    """Execute a CFGProgram concretely from entry on integer environment init_env."""
    env = dict(init_env)
    cur_bid: str | None = program.entry
    trace: list[tuple[str, dict[str, int]]] = []
    trapped = False

    steps = 0
    while cur_bid is not None and steps < max_steps:
        steps += 1
        trace.append((cur_bid, dict(env)))
        blk = program.blocks[cur_bid]
        try:
            for stmt in blk.stmts:
                if stmt.kind == "assign":
                    assert stmt.expr is not None
                    env[stmt.target] = eval_expr_concrete(stmt.expr, env)
        except ZeroDivisionError:
            trapped = True
            break

        next_bid: str | None = None
        for tgt, guard in blk.succs:
            if eval_guard_concrete(guard, env):
                next_bid = tgt
                break
        cur_bid = next_bid

    return ConcreteTrace(
        steps=tuple(trace),
        halted_normally=(cur_bid is None and not trapped),
        trapped_div_zero=trapped,
        final_env=env,
    )


def verify_cfg_cert_concrete(
    program: CFGProgram,
    cert: CFGSaturationCert,
    sample_envs: list[dict[str, int]],
) -> tuple[bool, list[str]]:
    """Verify concrete soundness of CFGSaturationCert across concrete integer executions."""
    errors: list[str] = []
    for idx, env in enumerate(sample_envs):
        # Skip envs outside init_intervals precondition
        pre_ok = all(
            iv.contains(env[var]) for var, iv in program.init_intervals.items() if var in env
        )
        if not pre_ok:
            continue
        trace = run_concrete_cfg(program, env)
        for bid, snap in trace.steps:
            st = cert.in_states[bid]
            if not st.reachable:
                errors.append(f"Sample {idx}: visited block '{bid}' marked unreachable")
                continue
            for u, v in st.equalities:
                if u in snap and v in snap and snap[u] != snap[v]:
                    errors.append(
                        f"Sample {idx} at '{bid}': {u}=={v} violated ({snap[u]} != {snap[v]})"
                    )
            for var, iv in st.intervals.items():
                if var in snap and not iv.contains(snap[var]):
                    errors.append(
                        f"Sample {idx} at '{bid}': {var}={snap[var]} outside {iv.to_dict()}"
                    )
    return len(errors) == 0, errors


def _is_acyclic_choices(choices: dict[int, ENode]) -> bool:
    """Exact Kahn topological sort acyclicity check on a chosen partial map."""
    in_deg: dict[int, int] = {c: 0 for c in choices}
    rev_adj: dict[int, list[int]] = {c: [] for c in choices}
    for c, node in choices.items():
        for ch in node.children:
            if ch not in choices:
                return False
            in_deg[c] += 1
            rev_adj[ch].append(c)
    q: deque[int] = deque(c for c, deg in in_deg.items() if deg == 0)
    visited = 0
    while q:
        u = q.popleft()
        visited += 1
        for parent in rev_adj[u]:
            in_deg[parent] -= 1
            if in_deg[parent] == 0:
                q.append(parent)
    return visited == len(choices)


def enumerate_all_legal_dags(
    graph: BHypergraph, root: int, max_dags: int = 20000
) -> list[dict[int, int]]:
    """Exhaustively enumerate ALL legal root-rooted acyclic DAG extractions of `root`.

    Each returned DAG is a dict {class_id: node_id} restricted strictly to classes reachable
    from `root` in the chosen DAG, guaranteed cycle-free.
    """
    if not (0 <= root < graph.num_classes):
        return []
    by_head = graph.nodes_by_head()
    results: list[dict[int, int]] = []
    seen_canonical: set[tuple[tuple[int, int], ...]] = set()

    def backtrack(
        frontier: list[int],
        chosen: dict[int, ENode],
    ) -> None:
        if len(results) >= max_dags:
            return
        if not frontier:
            if _is_acyclic_choices(chosen):
                key = tuple(sorted((c, n.node_id) for c, n in chosen.items()))
                if key not in seen_canonical:
                    seen_canonical.add(key)
                    results.append(dict(key))
            return

        cls = frontier[0]
        rest = frontier[1:]
        if cls in chosen:
            backtrack(rest, chosen)
            return

        for node in by_head[cls]:
            # Fast cycle rejection: self-loop or already-forming cycle
            if cls in node.children:
                continue
            chosen[cls] = node
            # Early cycle check over closed subset if all children chosen
            new_frontier = list(rest)
            for ch in node.children:
                if ch not in chosen and ch not in new_frontier:
                    new_frontier.append(ch)
            # Detect immediate directed path back to cls through already chosen nodes
            if not _has_path_in_chosen(chosen, node.children, cls):
                backtrack(new_frontier, chosen)
            del chosen[cls]

    backtrack([root], {})
    return results


def _has_path_in_chosen(chosen: dict[int, ENode], starts: tuple[int, ...], target: int) -> bool:
    seen: set[int] = set()
    stack = list(starts)
    while stack:
        u = stack.pop()
        if u == target:
            return True
        if u in seen:
            continue
        seen.add(u)
        if u in chosen:
            stack.extend(chosen[u].children)
    return False


def exhaustive_ground_truth_summary(graph: BHypergraph, root: int) -> dict[str, Any]:
    """Compute brute-force ground truth for local-live, root-context-live, and min DAG cost."""
    node_map = graph.node_by_id()
    root_dags = enumerate_all_legal_dags(graph, root)
    root_live_ids: set[int] = set()
    min_cost: int | None = None
    for dag in root_dags:
        cost = sum(node_map[nid].cost for nid in dag.values())
        if min_cost is None or cost < min_cost:
            min_cost = cost
        root_live_ids.update(dag.values())

    # Exact local-live by brute-force legal DAG existence rooted at each node's head class
    local_live_ids: set[int] = set()
    for c in range(graph.num_classes):
        c_dags = enumerate_all_legal_dags(graph, c)
        for dag in c_dags:
            if c in dag:
                local_live_ids.add(dag[c])

    return {
        "root": root,
        "num_legal_dags": len(root_dags),
        "min_cost": min_cost,
        "root_context_live_ids": sorted(root_live_ids),
        "local_live_ids": sorted(local_live_ids),
        "legal_dags": root_dags,
    }
