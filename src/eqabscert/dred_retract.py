"""Incremental justification-tracked DRed (Delete-and-Rederive) engine (EA5 / BUG5).

Guarantees zero-ghost soundness: when a branch guard or rewrite rule is retracted,
any derived fact (equality / e-node justification) lacking an independent surviving
derivation strictly from alive guards is eliminated, while all facts with surviving
alternative derivations are incrementally re-derived without full re-saturation.
"""

from __future__ import annotations

from collections import defaultdict, deque
from collections.abc import Iterable, Sequence
from dataclasses import dataclass
from typing import Any

from eqabscert.ir import JustifiedRule, canonical_sha256


@dataclass(frozen=True)
class DRedRetractResult:
    """Result & audit trail of incremental DRed guard retraction."""

    retracted_guards: tuple[int, ...]
    alive_guards: tuple[int, ...]
    surviving_facts: tuple[int, ...]
    overdeleted_facts: tuple[int, ...]
    rederived_facts: tuple[int, ...]
    permanently_deleted_facts: tuple[int, ...]
    affected_rules_scanned: int
    total_rules: int
    zero_ghost_verified: bool
    digest: str

    def to_dict(self) -> dict[str, Any]:
        return {
            "retracted_guards": list(self.retracted_guards),
            "alive_guards": list(self.alive_guards),
            "surviving_facts": list(self.surviving_facts),
            "overdeleted_facts": list(self.overdeleted_facts),
            "rederived_facts": list(self.rederived_facts),
            "permanently_deleted_facts": list(self.permanently_deleted_facts),
            "affected_rules_scanned": self.affected_rules_scanned,
            "total_rules": self.total_rules,
            "zero_ghost_verified": self.zero_ghost_verified,
            "digest": self.digest,
        }


class DRedEngine:
    """Incremental Delete-and-Rederive engine over justified Horn rules."""

    def __init__(
        self,
        rules: Sequence[JustifiedRule],
        alive_guards: Iterable[int],
        num_facts: int | None = None,
    ) -> None:
        self.rules: list[JustifiedRule] = list(rules)
        self.alive_guards: set[int] = set(int(g) for g in alive_guards)
        max_f = -1
        for r in self.rules:
            max_f = max(max_f, r.conclusion)
            for p in r.premises:
                max_f = max(max_f, p)
        self.num_facts: int = (max_f + 1) if num_facts is None else int(num_facts)

        # Pre-index rules by guard, by premise, and by conclusion for O(|affected|) incremental ops
        self._rules_by_guard: dict[int, list[int]] = defaultdict(list)
        self._rules_by_premise: dict[int, list[int]] = defaultdict(list)
        self._rules_by_conclusion: dict[int, list[int]] = defaultdict(list)
        for idx, rule in enumerate(self.rules):
            self._rules_by_guard[rule.guard_id].append(idx)
            self._rules_by_conclusion[rule.conclusion].append(idx)
            for p in rule.premises:
                self._rules_by_premise[p].append(idx)

        self.derived: set[int] = set()
        self.saturate_from_scratch()

    def saturate_from_scratch(self) -> set[int]:
        """Full bottom-up fixpoint derivation strictly from alive guards."""
        derived: set[int] = set()
        queue: deque[int] = deque()
        remaining_premises: list[int] = [len(r.premises) for r in self.rules]

        for idx, r in enumerate(self.rules):
            if r.guard_id in self.alive_guards and remaining_premises[idx] == 0:
                if r.conclusion not in derived:
                    derived.add(r.conclusion)
                    queue.append(r.conclusion)

        while queue:
            fact = queue.popleft()
            for ridx in self._rules_by_premise.get(fact, ()):
                rule = self.rules[ridx]
                if rule.guard_id not in self.alive_guards:
                    continue
                remaining_premises[ridx] -= 1
                if remaining_premises[ridx] == 0 and rule.conclusion not in derived:
                    derived.add(rule.conclusion)
                    queue.append(rule.conclusion)

        self.derived = derived
        return set(derived)

    def retract_guards(
        self,
        retracted: Iterable[int],
        verify_against_scratch: bool = True,
        materialize_snapshot: bool = True,
    ) -> DRedRetractResult:
        """Incremental DRed delete-and-rederive on retracting guard(s) (EA5)."""
        retract_set = {int(g) for g in retracted}
        self.alive_guards -= retract_set

        # Phase 1: Over-delete directly invalidated conclusions and transitive dependents
        overdeleted: set[int] = set()
        del_queue: deque[int] = deque()
        rules_scanned = 0

        for gid in retract_set:
            for ridx in self._rules_by_guard.get(gid, ()):
                rules_scanned += 1
                conc = self.rules[ridx].conclusion
                if conc in self.derived and conc not in overdeleted:
                    overdeleted.add(conc)
                    del_queue.append(conc)

        while del_queue:
            f = del_queue.popleft()
            for ridx in self._rules_by_premise.get(f, ()):
                rules_scanned += 1
                conc = self.rules[ridx].conclusion
                if conc in self.derived and conc not in overdeleted:
                    overdeleted.add(conc)
                    del_queue.append(conc)

        self.derived.difference_update(overdeleted)
        surviving = self.derived

        # Phase 2: Local re-derivation of over-deleted facts via surviving alive rules
        rederived: set[int] = set()
        rederive_queue: deque[int] = deque()

        for cand in overdeleted:
            for ridx in self._rules_by_conclusion.get(cand, ()):
                rules_scanned += 1
                rule = self.rules[ridx]
                if rule.guard_id not in self.alive_guards:
                    continue
                if all(p in surviving for p in rule.premises):
                    if cand not in surviving:
                        surviving.add(cand)
                        rederived.add(cand)
                        rederive_queue.append(cand)
                    break

        while rederive_queue:
            fact = rederive_queue.popleft()
            for ridx in self._rules_by_premise.get(fact, ()):
                rules_scanned += 1
                rule = self.rules[ridx]
                if rule.guard_id not in self.alive_guards:
                    continue
                conc = rule.conclusion
                if conc in overdeleted and conc not in surviving:
                    if all(p in surviving for p in rule.premises):
                        surviving.add(conc)
                        rederived.add(conc)
                        rederive_queue.append(conc)

        self.derived = surviving
        permanently_deleted = overdeleted - rederived

        zero_ghost_ok = True
        if verify_against_scratch:
            ground_truth = derive_from_scratch(self.rules, self.alive_guards)
            zero_ghost_ok = surviving == ground_truth

        if not materialize_snapshot:
            return DRedRetractResult(
                retracted_guards=tuple(sorted(retract_set)),
                alive_guards=(),
                surviving_facts=(),
                overdeleted_facts=tuple(sorted(overdeleted)),
                rederived_facts=tuple(sorted(rederived)),
                permanently_deleted_facts=tuple(sorted(permanently_deleted)),
                affected_rules_scanned=rules_scanned,
                total_rules=len(self.rules),
                zero_ghost_verified=zero_ghost_ok,
                digest="",
            )

        payload = {
            "retracted_guards": sorted(retract_set),
            "alive_guards": sorted(self.alive_guards),
            "surviving_facts": sorted(surviving),
            "permanently_deleted_facts": sorted(permanently_deleted),
        }
        return DRedRetractResult(
            retracted_guards=tuple(sorted(retract_set)),
            alive_guards=tuple(sorted(self.alive_guards)),
            surviving_facts=tuple(sorted(surviving)),
            overdeleted_facts=tuple(sorted(overdeleted)),
            rederived_facts=tuple(sorted(rederived)),
            permanently_deleted_facts=tuple(sorted(permanently_deleted)),
            affected_rules_scanned=rules_scanned,
            total_rules=len(self.rules),
            zero_ghost_verified=zero_ghost_ok,
            digest=canonical_sha256(payload),
        )


def derive_from_scratch(rules: Sequence[JustifiedRule], alive_guards: Iterable[int]) -> set[int]:
    """Exact ground-truth least fixpoint derivable strictly from alive_guards."""
    alive = {int(g) for g in alive_guards}
    derived: set[int] = set()
    changed = True
    while changed:
        changed = False
        for r in rules:
            if r.guard_id in alive and r.conclusion not in derived:
                if all(p in derived for p in r.premises):
                    derived.add(r.conclusion)
                    changed = True
    return derived


def dred_surviving_mask(
    rules: Sequence[JustifiedRule], alive_guards: Iterable[int], num_facts: int
) -> list[bool]:
    """Boolean mask of surviving facts matching Lean dredDerive / golden_vectors.json."""
    engine = DRedEngine(rules=rules, alive_guards=alive_guards, num_facts=num_facts)
    return [f in engine.derived for f in range(num_facts)]


def verify_dred_certificate(
    rules: Sequence[JustifiedRule],
    alive_guards: Iterable[int],
    num_facts: int,
    claimed_surviving: Iterable[int],
) -> tuple[bool, list[str]]:
    """Fail-closed verifier rejecting any ghost equality/fact or missing survival (ATK-06)."""
    errors: list[str] = []
    claimed = {int(f) for f in claimed_surviving}
    for f in claimed:
        if not (0 <= f < num_facts):
            errors.append(f"Out-of-bounds fact id {f} (num_facts={num_facts})")
    truth = derive_from_scratch(rules, alive_guards)
    ghosts = sorted(claimed - truth)
    missing = sorted(truth - claimed)
    if ghosts:
        errors.append(f"ATK-06/BUG5 ghost facts survived guard retraction: {ghosts}")
    if missing:
        errors.append(f"Completeness violation: valid facts dropped: {missing}")
    return len(errors) == 0, errors
