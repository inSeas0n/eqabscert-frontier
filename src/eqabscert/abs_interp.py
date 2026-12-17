"""Flow-sensitive Abstract-Interpretation Equality Saturation over CFGs (EA1a, EA1b, EA2a, EA2b).

Implements:
- Symbolic EqAbsState: equality conjunction (congruence closure) + reduced-product IntInterval map
- Branch guard refinement (eq/ne/lt/le/gt/ge) with zero-exclusion tightening
- Sound decreasing rewrites (EA1a): congruence propagation, x - y -> 0 when x == y
- Guarded division cancellation (EA2b): (x * y) // x -> y strictly when nz(A(x)) holds
- Flow-sensitive CFG join (EA2a): E_1 ∩ E_2 equality intersection + A_1 ⊔ A_2 interval join
- Cousot-Cousot widening on loop back-edges + global post-fixpoint certificate emission
"""

from __future__ import annotations

from collections import deque
from dataclasses import dataclass
from typing import Any

from eqabscert.ir import (
    BranchGuard,
    CFGProgram,
    CFGStmt,
    Expr,
    IntInterval,
    JustifiedRule,
    canonical_sha256,
)


def _norm_eq(a: str, b: str) -> tuple[str, str]:
    return (a, b) if a <= b else (b, a)


def close_equalities(pairs: set[tuple[str, str]]) -> frozenset[tuple[str, str]]:
    """Compute canonical symmetric-transitive equivalence pairs (excluding trivial u == u)."""
    parent: dict[str, str] = {}

    def find(x: str) -> str:
        parent.setdefault(x, x)
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    def union(a: str, b: str) -> None:
        ra, rb = find(a), find(b)
        if ra != rb:
            if ra < rb:
                parent[rb] = ra
            else:
                parent[ra] = rb

    for a, b in pairs:
        if a != b:
            union(a, b)

    groups: dict[str, list[str]] = {}
    for v in sorted(parent):
        groups.setdefault(find(v), []).append(v)

    closed: set[tuple[str, str]] = set()
    for members in groups.values():
        for i in range(len(members)):
            for j in range(i + 1, len(members)):
                closed.add((members[i], members[j]))
    return frozenset(closed)


@dataclass(frozen=True)
class EqAbsState:
    """Flow-sensitive abstract-interpretation e-graph state σ = (E, A)."""

    reachable: bool
    equalities: frozenset[tuple[str, str]]
    intervals: dict[str, IntInterval]

    @classmethod
    def bottom(cls) -> EqAbsState:
        return cls(reachable=False, equalities=frozenset(), intervals={})

    def reduced_product(self) -> EqAbsState:
        """EA1b reduced product: tighten every equivalence class to the meet of its intervals."""
        if not self.reachable:
            return EqAbsState.bottom()
        closed = close_equalities(set(self.equalities))
        intervals = dict(self.intervals)

        # Build equivalence classes
        adj: dict[str, set[str]] = {}
        for u, v in closed:
            adj.setdefault(u, set()).add(v)
            adj.setdefault(v, set()).add(u)

        visited: set[str] = set()
        for var in sorted(adj):
            if var in visited:
                continue
            comp: list[str] = []
            q: deque[str] = deque([var])
            visited.add(var)
            while q:
                cur = q.popleft()
                comp.append(cur)
                for nxt in adj.get(cur, ()):
                    if nxt not in visited:
                        visited.add(nxt)
                        q.append(nxt)
            acc = IntInterval.top()
            for member in comp:
                acc = acc.meet(intervals.get(member, IntInterval.top()))
            if acc.is_bot:
                return EqAbsState.bottom()
            for member in comp:
                intervals[member] = acc

        for iv in intervals.values():
            if iv.is_bot:
                return EqAbsState.bottom()
        return EqAbsState(reachable=True, equalities=closed, intervals=intervals)

    def join(self, other: EqAbsState, widen: bool = False) -> EqAbsState:
        """EA2a sound CFG join: E_1 ∩ E_2 equality intersection + A_1 ⊔/∇ A_2 interval join."""
        if not self.reachable:
            return other
        if not other.reachable:
            return self
        common_eqs = self.equalities & other.equalities
        all_vars = sorted(set(self.intervals) | set(other.intervals))
        merged_iv: dict[str, IntInterval] = {}
        for v in all_vars:
            iv1 = self.intervals.get(v, IntInterval.top())
            iv2 = other.intervals.get(v, IntInterval.top())
            merged_iv[v] = iv1.widen(iv2) if widen else iv1.join(iv2)
        return EqAbsState(reachable=True, equalities=common_eqs, intervals=merged_iv)

    def subsumes(self, other: EqAbsState) -> bool:
        """True iff γ(other) ⊆ γ(self): self is at least as coarse as other."""
        if not other.reachable:
            return True
        if not self.reachable:
            return False
        # Fewer equalities = coarser constraint set
        if not self.equalities.issubset(other.equalities):
            return False
        for v, self_iv in self.intervals.items():
            other_iv = other.intervals.get(v, IntInterval.top())
            if not other_iv.is_subset_of(self_iv):
                return False
        return True

    def to_dict(self) -> dict[str, Any]:
        return {
            "reachable": self.reachable,
            "equalities": [[a, b] for a, b in sorted(self.equalities)],
            "intervals": {k: v.to_dict() for k, v in sorted(self.intervals.items())},
        }


def eval_expr_interval(expr: Expr, state: EqAbsState) -> IntInterval:
    """Sound interval evaluation of an Expr under EqAbsState (with EA1a/EA2b awareness)."""
    if not state.reachable:
        return IntInterval.bot()
    if expr.kind == "const":
        assert isinstance(expr.value, int)
        return IntInterval.const(expr.value)
    if expr.kind == "var":
        assert isinstance(expr.value, str)
        return state.intervals.get(expr.value, IntInterval.top())
    if expr.kind == "binop":
        assert expr.left is not None and expr.right is not None and expr.op is not None
        # EA1a symbolic equality shortcut: x - y == 0 when (x, y) in E
        if (
            expr.op == "-"
            and expr.left.kind == "var"
            and expr.right.kind == "var"
            and isinstance(expr.left.value, str)
            and isinstance(expr.right.value, str)
        ):
            if expr.left.value == expr.right.value or (
                _norm_eq(expr.left.value, expr.right.value) in state.equalities
            ):
                return IntInterval.const(0)
        # EA2b guarded div-by-zero cancellation: (x * y) // x -> y when nz(A(x))
        if expr.op == "//":
            cancelled = _detect_guarded_div_cancel(expr, state)
            if cancelled is not None:
                return state.intervals.get(cancelled, IntInterval.top())
        lv = eval_expr_interval(expr.left, state)
        rv = eval_expr_interval(expr.right, state)
        if expr.op == "+":
            return lv.add(rv)
        if expr.op == "-":
            return lv.sub(rv)
        if expr.op == "*":
            return lv.mul(rv)
        if expr.op == "//":
            if rv.is_bot or lv.is_bot:
                return IntInterval.bot()
            if not rv.nz:
                return IntInterval.top()
            if lv.lo is not None and lv.hi is not None and rv.lo is not None and rv.hi is not None:
                quots = [lv.lo // rv.lo, lv.lo // rv.hi, lv.hi // rv.lo, lv.hi // rv.hi]
                return IntInterval.bounded(min(quots), max(quots))
            return IntInterval.top()
    raise ValueError(f"Unsupported expr: {expr}")


def _detect_guarded_div_cancel(expr: Expr, state: EqAbsState) -> str | None:
    """Detect (x * y) // x or (y * x) // x when nz(A(x)) holds (EA2b)."""
    if (
        expr.kind != "binop"
        or expr.op != "//"
        or expr.left is None
        or expr.right is None
        or expr.left.kind != "binop"
        or expr.left.op != "*"
        or expr.right.kind != "var"
        or not isinstance(expr.right.value, str)
    ):
        return None
    denom = expr.right.value
    denom_iv = state.intervals.get(denom, IntInterval.top())
    if not denom_iv.nz:
        return None
    ml, mr = expr.left.left, expr.left.right
    if ml is None or mr is None or ml.kind != "var" or mr.kind != "var":
        return None
    assert isinstance(ml.value, str) and isinstance(mr.value, str)
    eqs = state.equalities
    if ml.value == denom or _norm_eq(ml.value, denom) in eqs:
        return mr.value
    if mr.value == denom or _norm_eq(mr.value, denom) in eqs:
        return ml.value
    return None


def _is_unguarded_div_cancel_pattern(expr: Expr, state: EqAbsState) -> tuple[str, str] | None:
    """Detect (x * y) // x where nz(A(x)) FAILS (BUG1b blocked)."""
    if (
        expr.kind != "binop"
        or expr.op != "//"
        or expr.left is None
        or expr.right is None
        or expr.left.kind != "binop"
        or expr.left.op != "*"
        or expr.right.kind != "var"
        or not isinstance(expr.right.value, str)
    ):
        return None
    denom = expr.right.value
    denom_iv = state.intervals.get(denom, IntInterval.top())
    if denom_iv.nz:
        return None
    ml, mr = expr.left.left, expr.left.right
    if ml is None or mr is None or ml.kind != "var" or mr.kind != "var":
        return None
    assert isinstance(ml.value, str) and isinstance(mr.value, str)
    eqs = state.equalities
    if ml.value == denom or _norm_eq(ml.value, denom) in eqs:
        return denom, mr.value
    if mr.value == denom or _norm_eq(mr.value, denom) in eqs:
        return denom, ml.value
    return None


def apply_branch_guard(state: EqAbsState, guard: BranchGuard) -> EqAbsState:
    """Refine EqAbsState along a conditional CFG branch edge."""
    if not state.reachable:
        return EqAbsState.bottom()
    if guard.kind == "true":
        return state

    intervals = dict(state.intervals)
    eqs = set(state.equalities)
    lhs = guard.lhs
    lhs_iv = intervals.get(lhs, IntInterval.top())

    if isinstance(guard.rhs, int):
        k = guard.rhs
        if guard.kind == "eq":
            intervals[lhs] = lhs_iv.meet(IntInterval.const(k))
        elif guard.kind == "ne":
            if lhs_iv.lo == k and lhs_iv.hi == k:
                return EqAbsState.bottom()
            if lhs_iv.lo == k:
                intervals[lhs] = IntInterval.bounded(k + 1, lhs_iv.hi)
            elif lhs_iv.hi == k:
                intervals[lhs] = IntInterval.bounded(lhs_iv.lo, k - 1)
        elif guard.kind == "gt":
            intervals[lhs] = lhs_iv.meet(IntInterval.bounded(k + 1, None))
        elif guard.kind == "ge":
            intervals[lhs] = lhs_iv.meet(IntInterval.bounded(k, None))
        elif guard.kind == "lt":
            intervals[lhs] = lhs_iv.meet(IntInterval.bounded(None, k - 1))
        elif guard.kind == "le":
            intervals[lhs] = lhs_iv.meet(IntInterval.bounded(None, k))
    elif isinstance(guard.rhs, str):
        rhs = guard.rhs
        rhs_iv = intervals.get(rhs, IntInterval.top())
        if guard.kind == "eq":
            if lhs != rhs:
                eqs.add(_norm_eq(lhs, rhs))
            met = lhs_iv.meet(rhs_iv)
            intervals[lhs] = met
            intervals[rhs] = met
        elif guard.kind == "ne":
            if lhs == rhs or _norm_eq(lhs, rhs) in eqs:
                return EqAbsState.bottom()
            if (
                lhs_iv.lo is not None
                and lhs_iv.hi is not None
                and lhs_iv.lo == lhs_iv.hi
                and rhs_iv.lo == lhs_iv.lo
                and rhs_iv.hi == lhs_iv.hi
            ):
                return EqAbsState.bottom()
        elif guard.kind == "lt":
            if lhs == rhs or _norm_eq(lhs, rhs) in eqs:
                return EqAbsState.bottom()
            if rhs_iv.hi is not None:
                intervals[lhs] = lhs_iv.meet(IntInterval.bounded(None, rhs_iv.hi - 1))
            if lhs_iv.lo is not None:
                intervals[rhs] = rhs_iv.meet(IntInterval.bounded(lhs_iv.lo + 1, None))
        elif guard.kind == "le":
            if rhs_iv.hi is not None:
                intervals[lhs] = lhs_iv.meet(IntInterval.bounded(None, rhs_iv.hi))
            if lhs_iv.lo is not None:
                intervals[rhs] = rhs_iv.meet(IntInterval.bounded(lhs_iv.lo, None))
        elif guard.kind == "gt":
            if lhs == rhs or _norm_eq(lhs, rhs) in eqs:
                return EqAbsState.bottom()
            if rhs_iv.lo is not None:
                intervals[lhs] = lhs_iv.meet(IntInterval.bounded(rhs_iv.lo + 1, None))
            if lhs_iv.hi is not None:
                intervals[rhs] = rhs_iv.meet(IntInterval.bounded(None, lhs_iv.hi - 1))
        elif guard.kind == "ge":
            if rhs_iv.lo is not None:
                intervals[lhs] = lhs_iv.meet(IntInterval.bounded(rhs_iv.lo, None))
            if lhs_iv.hi is not None:
                intervals[rhs] = rhs_iv.meet(IntInterval.bounded(None, lhs_iv.hi))

    return EqAbsState(
        reachable=True, equalities=frozenset(eqs), intervals=intervals
    ).reduced_product()


@dataclass(frozen=True)
class RewriteEvent:
    block_id: str
    target: str
    rule_name: str
    applied: bool
    reason: str

    def to_dict(self) -> dict[str, Any]:
        return {
            "block_id": self.block_id,
            "target": self.target,
            "rule_name": self.rule_name,
            "applied": self.applied,
            "reason": self.reason,
        }


def transfer_block(
    block_id: str,
    stmts: tuple[CFGStmt, ...],
    in_state: EqAbsState,
) -> tuple[EqAbsState, list[RewriteEvent]]:
    """Apply basic-block transfer over statements with EA1a/EA1b/EA2b rewrites."""
    if not in_state.reachable:
        return EqAbsState.bottom(), []

    cur = in_state.reduced_product()
    events: list[RewriteEvent] = []

    for stmt in stmts:
        if stmt.kind == "nop":
            continue
        if stmt.kind == "assign":
            assert stmt.expr is not None
            tgt = stmt.target
            rhs_iv = eval_expr_interval(stmt.expr, cur)

            # Check EA2b guarded div-by-zero cancellation
            cancelled_var = _detect_guarded_div_cancel(stmt.expr, cur)
            unguarded_div = _is_unguarded_div_cancel_pattern(stmt.expr, cur)

            # Kill stale equalities mentioning target (strong update)
            new_eqs = {pair for pair in cur.equalities if tgt not in pair}
            new_ivs = dict(cur.intervals)
            new_ivs[tgt] = rhs_iv

            if stmt.expr.kind == "var" and isinstance(stmt.expr.value, str):
                src = stmt.expr.value
                if src != tgt:
                    new_eqs.add(_norm_eq(tgt, src))
                    events.append(
                        RewriteEvent(
                            block_id=block_id,
                            target=tgt,
                            rule_name="EA1a_copy_equality",
                            applied=True,
                            reason=f"{tgt} == {src}",
                        )
                    )
            elif cancelled_var is not None:
                if cancelled_var != tgt:
                    new_eqs.add(_norm_eq(tgt, cancelled_var))
                events.append(
                    RewriteEvent(
                        block_id=block_id,
                        target=tgt,
                        rule_name="EA2b_guarded_div_cancel",
                        applied=True,
                        reason=f"nz guard verified -> {tgt} == {cancelled_var}",
                    )
                )
            elif unguarded_div is not None:
                denom, num_var = unguarded_div
                events.append(
                    RewriteEvent(
                        block_id=block_id,
                        target=tgt,
                        rule_name="EA2b_guarded_div_cancel",
                        applied=False,
                        reason=f"BLOCKED (BUG1b): nz({denom}) false; cannot simplify to {num_var}",
                    )
                )
            elif (
                stmt.expr.kind == "binop"
                and stmt.expr.op == "-"
                and stmt.expr.left is not None
                and stmt.expr.right is not None
                and stmt.expr.left.kind == "var"
                and stmt.expr.right.kind == "var"
                and isinstance(stmt.expr.left.value, str)
                and isinstance(stmt.expr.right.value, str)
                and (
                    stmt.expr.left.value == stmt.expr.right.value
                    or _norm_eq(stmt.expr.left.value, stmt.expr.right.value) in cur.equalities
                )
            ):
                events.append(
                    RewriteEvent(
                        block_id=block_id,
                        target=tgt,
                        rule_name="EA1a_eq_sub_zero",
                        applied=True,
                        reason=f"{stmt.expr.left.value} == {stmt.expr.right.value} -> {tgt} = 0",
                    )
                )

            cur = EqAbsState(
                reachable=True, equalities=frozenset(new_eqs), intervals=new_ivs
            ).reduced_product()
            if not cur.reachable:
                return EqAbsState.bottom(), events

    return cur, events


@dataclass(frozen=True)
class CFGSaturationCert:
    """Flow-sensitive CFG EqAbs post-fixpoint certificate."""

    program_name: str
    entry: str
    in_states: dict[str, EqAbsState]
    out_states: dict[str, EqAbsState]
    rewrite_events: tuple[RewriteEvent, ...]
    justified_rules: tuple[JustifiedRule, ...]
    fact_labels: dict[int, str]
    alive_guards: tuple[int, ...]
    iterations: int
    post_fixpoint_valid: bool
    digest: str

    def to_dict(self) -> dict[str, Any]:
        return {
            "program_name": self.program_name,
            "entry": self.entry,
            "in_states": {k: v.to_dict() for k, v in sorted(self.in_states.items())},
            "out_states": {k: v.to_dict() for k, v in sorted(self.out_states.items())},
            "rewrite_events": [e.to_dict() for e in self.rewrite_events],
            "justified_rules": [r.to_dict() for r in self.justified_rules],
            "fact_labels": {str(k): v for k, v in sorted(self.fact_labels.items())},
            "alive_guards": list(self.alive_guards),
            "iterations": self.iterations,
            "post_fixpoint_valid": self.post_fixpoint_valid,
            "digest": self.digest,
        }


def _find_back_edges(program: CFGProgram) -> set[tuple[str, str]]:
    """DFS back-edge detector to place Cousot-Cousot widening strictly on loop headers."""
    visited: set[str] = set()
    on_stack: set[str] = set()
    back_edges: set[tuple[str, str]] = set()

    def dfs(u: str) -> None:
        visited.add(u)
        on_stack.add(u)
        for v, _ in program.blocks[u].succs:
            if v in on_stack:
                back_edges.add((u, v))
            elif v not in visited:
                dfs(v)
        on_stack.remove(u)

    dfs(program.entry)
    return back_edges


def saturate_cfg_program(
    program: CFGProgram, widen_after: int = 2, max_iterations: int = 256
) -> CFGSaturationCert:
    """Compute flow-sensitive CFG EqAbs post-fixpoint with widening & DRed justifications."""
    program.validate()
    back_edges = _find_back_edges(program)

    in_states: dict[str, EqAbsState] = {bid: EqAbsState.bottom() for bid in program.blocks}
    out_states: dict[str, EqAbsState] = {bid: EqAbsState.bottom() for bid in program.blocks}
    entry_state = EqAbsState(
        reachable=True, equalities=frozenset(), intervals=dict(program.init_intervals)
    ).reduced_product()
    in_states[program.entry] = entry_state

    visit_counts: dict[str, int] = {bid: 0 for bid in program.blocks}
    worklist: deque[str] = deque([program.entry])
    in_queue: set[str] = {program.entry}
    iterations = 0
    latest_events: dict[str, list[RewriteEvent]] = {bid: [] for bid in program.blocks}

    while worklist and iterations < max_iterations:
        iterations += 1
        bid = worklist.popleft()
        in_queue.discard(bid)
        visit_counts[bid] += 1

        blk = program.blocks[bid]
        out_st, events = transfer_block(bid, blk.stmts, in_states[bid])
        out_states[bid] = out_st
        latest_events[bid] = events

        for tgt, guard in blk.succs:
            edge_st = apply_branch_guard(out_st, guard)
            if not edge_st.reachable:
                continue
            old_in = in_states[tgt]
            use_widen = (bid, tgt) in back_edges and visit_counts[tgt] >= widen_after
            merged = old_in.join(edge_st, widen=use_widen)
            if not old_in.subsumes(merged):
                in_states[tgt] = merged
                if tgt not in in_queue:
                    worklist.append(tgt)
                    in_queue.add(tgt)

    # Verify global post-fixpoint invariance (EA2a): every edge is subsumed by target in_state
    post_fixpoint = True
    for bid, blk in program.blocks.items():
        expected_out, _ = transfer_block(bid, blk.stmts, in_states[bid])
        if not out_states[bid].subsumes(expected_out):
            post_fixpoint = False
            break
        for tgt, guard in blk.succs:
            edge_st = apply_branch_guard(out_states[bid], guard)
            if not in_states[tgt].subsumes(edge_st):
                post_fixpoint = False
                break
        if not post_fixpoint:
            break

    # Build justification-tracked DRed rules tying branch guards to branch-derived equalities
    fact_to_id: dict[str, int] = {}
    id_to_fact: dict[int, str] = {}
    rules: list[JustifiedRule] = []
    alive_guards: set[int] = {0}

    def intern_fact(label: str) -> int:
        if label not in fact_to_id:
            fid = len(fact_to_id)
            fact_to_id[label] = fid
            id_to_fact[fid] = label
        return fact_to_id[label]

    for bid, blk in sorted(program.blocks.items()):
        for tgt, guard in blk.succs:
            if guard.guard_id != 0:
                alive_guards.add(guard.guard_id)
            if guard.kind == "eq" and isinstance(guard.rhs, str):
                eq_lbl = f"{tgt}:eq({guard.lhs},{guard.rhs})"
                fid = intern_fact(eq_lbl)
                rules.append(
                    JustifiedRule(
                        guard_id=guard.guard_id,
                        premises=(),
                        conclusion=fid,
                        label=eq_lbl,
                    )
                )
            elif guard.kind in {"gt", "lt", "ne"} and guard.rhs == 0:
                nz_lbl = f"{tgt}:nz({guard.lhs})"
                fid = intern_fact(nz_lbl)
                rules.append(
                    JustifiedRule(
                        guard_id=guard.guard_id,
                        premises=(),
                        conclusion=fid,
                        label=nz_lbl,
                    )
                )
        for ev in latest_events[bid]:
            if ev.applied and ev.rule_name == "EA2b_guarded_div_cancel":
                rw_lbl = f"{bid}:rw({ev.target})"
                rw_fid = intern_fact(rw_lbl)
                # Link to any nz fact present in this block
                prem = tuple(fid for lbl, fid in fact_to_id.items() if lbl.startswith(f"{bid}:nz("))
                rules.append(
                    JustifiedRule(
                        guard_id=0,
                        premises=prem,
                        conclusion=rw_fid,
                        label=rw_lbl,
                    )
                )

    all_events: list[RewriteEvent] = []
    for bid in sorted(latest_events):
        all_events.extend(latest_events[bid])

    payload = {
        "program_name": program.name,
        "entry": program.entry,
        "in_states": {k: v.to_dict() for k, v in sorted(in_states.items())},
        "out_states": {k: v.to_dict() for k, v in sorted(out_states.items())},
        "post_fixpoint_valid": post_fixpoint,
    }
    return CFGSaturationCert(
        program_name=program.name,
        entry=program.entry,
        in_states=in_states,
        out_states=out_states,
        rewrite_events=tuple(all_events),
        justified_rules=tuple(rules),
        fact_labels=id_to_fact,
        alive_guards=tuple(sorted(alive_guards)),
        iterations=iterations,
        post_fixpoint_valid=post_fixpoint,
        digest=canonical_sha256(payload),
    )
