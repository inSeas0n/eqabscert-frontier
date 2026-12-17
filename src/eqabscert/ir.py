"""Core Intermediate Representations (IR) and parsers for EqAbsCert v1.0.0.

Covers:
- Constructive IntInterval abstract domain (with strict lo <= hi invariant; ATK-09 fail-closed)
- Symbolic CFG IR (expressions, statements, branch guards, blocks, programs)
- Directed B-Hypergraph E-Graph IR & Extraction Certificates (strict bounds; ATK-10 fail-closed)
- Justification-tracked DRed rules
- JSON, S-expression, and Python-subset AST importers + canonical SHA-256 hashing
"""

from __future__ import annotations

import ast
import hashlib
import json
from dataclasses import dataclass, field
from typing import Any


def canonical_json(obj: Any) -> str:
    """Deterministic UTF-8 canonical JSON string for digest stability."""
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False)


def canonical_sha256(obj: Any) -> str:
    """Deterministic lowercase hex SHA-256 digest of a canonical JSON object."""
    payload = canonical_json(obj).encode("utf-8")
    return hashlib.sha256(payload).hexdigest()


@dataclass(frozen=True)
class IntInterval:
    """Extended integer interval: bottom or [lo, hi] with None representing -inf/+inf."""

    is_bot: bool = False
    lo: int | None = None
    hi: int | None = None

    def __post_init__(self) -> None:
        if self.is_bot:
            if self.lo is not None or self.hi is not None:
                object.__setattr__(self, "lo", None)
                object.__setattr__(self, "hi", None)
            return
        if self.lo is not None and self.hi is not None and self.lo > self.hi:
            raise ValueError(
                f"Contradictory non-bottom IntInterval [{self.lo}, {self.hi}] (lo > hi)"
            )

    @classmethod
    def bot(cls) -> IntInterval:
        return cls(is_bot=True, lo=None, hi=None)

    @classmethod
    def top(cls) -> IntInterval:
        return cls(is_bot=False, lo=None, hi=None)

    @classmethod
    def const(cls, value: int) -> IntInterval:
        return cls(is_bot=False, lo=value, hi=value)

    @classmethod
    def bounded(cls, lo: int | None, hi: int | None) -> IntInterval:
        if lo is not None and hi is not None and lo > hi:
            return cls.bot()
        return cls(is_bot=False, lo=lo, hi=hi)

    @property
    def nz(self) -> bool:
        """True iff 0 is guaranteed excluded from gamma_int(self)."""
        if self.is_bot:
            return True
        if self.lo is not None and self.lo > 0:
            return True
        if self.hi is not None and self.hi < 0:
            return True
        return False

    def contains(self, v: int) -> bool:
        if self.is_bot:
            return False
        if self.lo is not None and v < self.lo:
            return False
        if self.hi is not None and v > self.hi:
            return False
        return True

    def is_subset_of(self, other: IntInterval) -> bool:
        """Exact Galois inclusion self ⊑ other."""
        if self.is_bot:
            return True
        if other.is_bot:
            return False
        lo_ok = other.lo is None or (self.lo is not None and other.lo <= self.lo)
        hi_ok = other.hi is None or (self.hi is not None and self.hi <= other.hi)
        return lo_ok and hi_ok

    def meet(self, other: IntInterval) -> IntInterval:
        """Exact Galois meet self ⊓ other (EA1b)."""
        if self.is_bot or other.is_bot:
            return IntInterval.bot()
        if self.lo is None:
            new_lo = other.lo
        elif other.lo is None:
            new_lo = self.lo
        else:
            new_lo = max(self.lo, other.lo)

        if self.hi is None:
            new_hi = other.hi
        elif other.hi is None:
            new_hi = self.hi
        else:
            new_hi = min(self.hi, other.hi)

        if new_lo is not None and new_hi is not None and new_lo > new_hi:
            return IntInterval.bot()
        return IntInterval(is_bot=False, lo=new_lo, hi=new_hi)

    def join(self, other: IntInterval) -> IntInterval:
        """Exact Galois join self ⊔ other (EA2a)."""
        if self.is_bot:
            return other
        if other.is_bot:
            return self
        new_lo = None if (self.lo is None or other.lo is None) else min(self.lo, other.lo)
        new_hi = None if (self.hi is None or other.hi is None) else max(self.hi, other.hi)
        return IntInterval(is_bot=False, lo=new_lo, hi=new_hi)

    def widen(self, other: IntInterval) -> IntInterval:
        """Cousot-Cousot widening self ∇ other."""
        if self.is_bot:
            return other
        if other.is_bot:
            return self
        if self.lo is None or other.lo is None or other.lo < self.lo:
            new_lo = None
        else:
            new_lo = self.lo
        if self.hi is None or other.hi is None or self.hi < other.hi:
            new_hi = None
        else:
            new_hi = self.hi
        return IntInterval(is_bot=False, lo=new_lo, hi=new_hi)

    def add(self, other: IntInterval) -> IntInterval:
        if self.is_bot or other.is_bot:
            return IntInterval.bot()
        lo = None if (self.lo is None or other.lo is None) else (self.lo + other.lo)
        hi = None if (self.hi is None or other.hi is None) else (self.hi + other.hi)
        return IntInterval(is_bot=False, lo=lo, hi=hi)

    def sub(self, other: IntInterval) -> IntInterval:
        if self.is_bot or other.is_bot:
            return IntInterval.bot()
        lo = None if (self.lo is None or other.hi is None) else (self.lo - other.hi)
        hi = None if (self.hi is None or other.lo is None) else (self.hi - other.lo)
        return IntInterval(is_bot=False, lo=lo, hi=hi)

    def mul(self, other: IntInterval) -> IntInterval:
        if self.is_bot or other.is_bot:
            return IntInterval.bot()
        if (
            self.lo is not None
            and self.hi is not None
            and other.lo is not None
            and other.hi is not None
        ):
            prods = [
                self.lo * other.lo,
                self.lo * other.hi,
                self.hi * other.lo,
                self.hi * other.hi,
            ]
            return IntInterval(is_bot=False, lo=min(prods), hi=max(prods))
        if self.lo == 0 and self.hi == 0:
            return IntInterval.const(0)
        if other.lo == 0 and other.hi == 0:
            return IntInterval.const(0)
        return IntInterval.top()

    def to_dict(self) -> dict[str, Any]:
        if self.is_bot:
            return {"is_bot": True, "lo": None, "hi": None, "nz": True}
        lo_val: int | str = "-inf" if self.lo is None else self.lo
        hi_val: int | str = "+inf" if self.hi is None else self.hi
        return {"is_bot": False, "lo": lo_val, "hi": hi_val, "nz": self.nz}

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> IntInterval:
        if not isinstance(data, dict):
            raise ValueError("Interval payload must be a dict")
        is_bot = bool(data.get("is_bot", False))
        if is_bot:
            return cls.bot()
        raw_lo = data.get("lo")
        raw_hi = data.get("hi")
        lo: int | None = None if raw_lo in (None, "-inf") else int(raw_lo)
        hi: int | None = None if raw_hi in (None, "+inf") else int(raw_hi)
        if lo is not None and hi is not None and lo > hi:
            raise ValueError(f"Contradictory interval [{lo}, {hi}] injected as non-bottom")
        iv = cls(is_bot=False, lo=lo, hi=hi)
        if "nz" in data and bool(data["nz"]) != iv.nz:
            raise ValueError(f"Forged nz flag: claimed {data['nz']} vs true {iv.nz}")
        return iv


@dataclass(frozen=True)
class Expr:
    """Integer expression AST for CFG EqAbs programs."""

    kind: str  # "var" | "const" | "binop"
    value: str | int | None = None
    op: str | None = None  # "+" | "-" | "*" | "//"
    left: Expr | None = None
    right: Expr | None = None

    @classmethod
    def var(cls, name: str) -> Expr:
        return cls(kind="var", value=name)

    @classmethod
    def const(cls, v: int) -> Expr:
        return cls(kind="const", value=v)

    @classmethod
    def binop(cls, op: str, left: Expr, right: Expr) -> Expr:
        if op not in {"+", "-", "*", "//"}:
            raise ValueError(f"Unsupported binary operator: {op}")
        return cls(kind="binop", op=op, left=left, right=right)

    def to_dict(self) -> dict[str, Any]:
        if self.kind in {"var", "const"}:
            return {"kind": self.kind, "value": self.value}
        assert self.left is not None and self.right is not None
        return {
            "kind": "binop",
            "op": self.op,
            "left": self.left.to_dict(),
            "right": self.right.to_dict(),
        }

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> Expr:
        kind = str(data["kind"])
        if kind == "var":
            return cls.var(str(data["value"]))
        if kind == "const":
            return cls.const(int(data["value"]))
        if kind == "binop":
            return cls.binop(
                str(data["op"]),
                cls.from_dict(data["left"]),
                cls.from_dict(data["right"]),
            )
        raise ValueError(f"Unknown Expr kind: {kind}")


@dataclass(frozen=True)
class BranchGuard:
    """Conditional edge guard in a CFG."""

    kind: str  # "true" | "eq" | "ne" | "lt" | "le" | "gt" | "ge"
    lhs: str = ""
    rhs: str | int | None = None
    guard_id: int = 0

    def to_dict(self) -> dict[str, Any]:
        return {
            "kind": self.kind,
            "lhs": self.lhs,
            "rhs": self.rhs,
            "guard_id": self.guard_id,
        }

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> BranchGuard:
        kind = str(data.get("kind", "true"))
        if kind not in {"true", "eq", "ne", "lt", "le", "gt", "ge"}:
            raise ValueError(f"Unsupported BranchGuard kind: {kind}")
        return cls(
            kind=kind,
            lhs=str(data.get("lhs", "")),
            rhs=data.get("rhs"),
            guard_id=int(data.get("guard_id", 0)),
        )


@dataclass(frozen=True)
class CFGStmt:
    """CFG statement inside a basic block."""

    kind: str  # "assign" | "nop"
    target: str = ""
    expr: Expr | None = None

    def to_dict(self) -> dict[str, Any]:
        return {
            "kind": self.kind,
            "target": self.target,
            "expr": None if self.expr is None else self.expr.to_dict(),
        }

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> CFGStmt:
        kind = str(data.get("kind", "nop"))
        if kind == "nop":
            return cls(kind="nop")
        if kind == "assign":
            return cls(
                kind="assign",
                target=str(data["target"]),
                expr=Expr.from_dict(data["expr"]),
            )
        raise ValueError(f"Unknown CFGStmt kind: {kind}")


@dataclass(frozen=True)
class CFGBlock:
    """Basic block with statements and guarded outgoing edges."""

    block_id: str
    stmts: tuple[CFGStmt, ...] = ()
    succs: tuple[tuple[str, BranchGuard], ...] = ()

    def to_dict(self) -> dict[str, Any]:
        return {
            "block_id": self.block_id,
            "stmts": [s.to_dict() for s in self.stmts],
            "succs": [{"target": tgt, "guard": g.to_dict()} for tgt, g in self.succs],
        }

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> CFGBlock:
        return cls(
            block_id=str(data["block_id"]),
            stmts=tuple(CFGStmt.from_dict(s) for s in data.get("stmts", [])),
            succs=tuple(
                (str(e["target"]), BranchGuard.from_dict(e.get("guard", {"kind": "true"})))
                for e in data.get("succs", [])
            ),
        )


@dataclass(frozen=True)
class CFGProgram:
    """Unstructured flow-sensitive CFG program."""

    name: str
    entry: str
    init_intervals: dict[str, IntInterval]
    blocks: dict[str, CFGBlock]

    def validate(self) -> None:
        if self.entry not in self.blocks:
            raise ValueError(f"Entry block '{self.entry}' missing from CFG")
        for bid, blk in self.blocks.items():
            if blk.block_id != bid:
                raise ValueError(f"Block key '{bid}' != block_id '{blk.block_id}'")
            for tgt, _ in blk.succs:
                if tgt not in self.blocks:
                    raise ValueError(f"Edge target '{tgt}' missing from CFG blocks")

    def to_dict(self) -> dict[str, Any]:
        return {
            "name": self.name,
            "entry": self.entry,
            "init_intervals": {k: v.to_dict() for k, v in sorted(self.init_intervals.items())},
            "blocks": {k: v.to_dict() for k, v in sorted(self.blocks.items())},
        }

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> CFGProgram:
        init_iv = {
            str(k): IntInterval.from_dict(v) for k, v in data.get("init_intervals", {}).items()
        }
        raw_blocks = data.get("blocks", {})
        if isinstance(raw_blocks, list):
            blocks = {str(b["block_id"]): CFGBlock.from_dict(b) for b in raw_blocks}
        else:
            blocks = {str(k): CFGBlock.from_dict(v) for k, v in raw_blocks.items()}
        prog = cls(
            name=str(data.get("name", "unnamed_cfg")),
            entry=str(data["entry"]),
            init_intervals=init_iv,
            blocks=blocks,
        )
        prog.validate()
        return prog


@dataclass(frozen=True)
class JustifiedRule:
    """Justification-tracked DRed inference rule: guard_id ∧ premises => conclusion."""

    guard_id: int
    premises: tuple[int, ...]
    conclusion: int
    label: str = ""

    def to_dict(self) -> dict[str, Any]:
        return {
            "guard": self.guard_id,
            "premises": list(self.premises),
            "conclusion": self.conclusion,
            "label": self.label,
        }

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> JustifiedRule:
        return cls(
            guard_id=int(data["guard"]),
            premises=tuple(int(p) for p in data.get("premises", [])),
            conclusion=int(data["conclusion"]),
            label=str(data.get("label", "")),
        )


@dataclass(frozen=True)
class ENode:
    """Directed B-hyperedge representing an e-node in head class `head`."""

    node_id: int
    head: int
    children: tuple[int, ...]
    cost: int
    op: str = ""

    def to_dict(self) -> dict[str, Any]:
        out: dict[str, Any] = {
            "id": self.node_id,
            "head": self.head,
            "children": list(self.children),
            "cost": self.cost,
        }
        if self.op:
            out["op"] = self.op
        return out

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> ENode:
        cost = int(data.get("cost", 1))
        if cost < 0:
            raise ValueError(f"Negative e-node cost forbidden: {cost}")
        return cls(
            node_id=int(data["id"]),
            head=int(data["head"]),
            children=tuple(int(c) for c in data.get("children", [])),
            cost=cost,
            op=str(data.get("op", "")),
        )


@dataclass(frozen=True)
class BHypergraph:
    """Directed B-hypergraph representation of an e-graph."""

    num_classes: int
    nodes: tuple[ENode, ...]
    name: str = ""

    def __post_init__(self) -> None:
        self.validate()

    def validate(self) -> None:
        if self.num_classes <= 0:
            raise ValueError(f"num_classes must be > 0, got {self.num_classes}")
        seen_ids: set[int] = set()
        for n in self.nodes:
            if n.node_id in seen_ids:
                raise ValueError(f"Duplicate e-node id: {n.node_id}")
            seen_ids.add(n.node_id)
            if not (0 <= n.head < self.num_classes):
                raise ValueError(
                    f"Out-of-bounds e-node head {n.head} for num_classes={self.num_classes}"
                )
            if n.cost < 0:
                raise ValueError(f"Negative cost {n.cost} on e-node {n.node_id}")
            for ch in n.children:
                if not (0 <= ch < self.num_classes):
                    raise ValueError(
                        f"Out-of-bounds child class {ch} on e-node {n.node_id} "
                        f"(num_classes={self.num_classes})"
                    )

    def node_by_id(self) -> dict[int, ENode]:
        return {n.node_id: n for n in self.nodes}

    def nodes_by_head(self) -> dict[int, list[ENode]]:
        out: dict[int, list[ENode]] = {c: [] for c in range(self.num_classes)}
        for n in self.nodes:
            out[n.head].append(n)
        return out

    def to_dict(self) -> dict[str, Any]:
        return {
            "name": self.name,
            "num_classes": self.num_classes,
            "nodes": [n.to_dict() for n in self.nodes],
        }

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> BHypergraph:
        num_classes = int(data["num_classes"])
        nodes = tuple(ENode.from_dict(n) for n in data.get("nodes", []))
        return cls(num_classes=num_classes, nodes=nodes, name=str(data.get("name", "")))


@dataclass(frozen=True)
class ExtractionCert:
    """Rank-certified acyclic DAG extraction certificate (EA4c)."""

    root: int
    active_classes: tuple[int, ...]
    choices: dict[int, int]  # class_id -> node_id
    ranks: dict[int, int]  # class_id -> strict topological rank
    claimed_cost: int
    digest: str = ""
    metadata: dict[str, Any] = field(default_factory=dict)

    def canonical_payload(self) -> dict[str, Any]:
        return {
            "root": self.root,
            "active_classes": list(self.active_classes),
            "choices": {str(k): v for k, v in sorted(self.choices.items())},
            "ranks": {str(k): v for k, v in sorted(self.ranks.items())},
            "claimed_cost": self.claimed_cost,
        }

    def with_digest(self) -> ExtractionCert:
        dig = canonical_sha256(self.canonical_payload())
        return ExtractionCert(
            root=self.root,
            active_classes=self.active_classes,
            choices=self.choices,
            ranks=self.ranks,
            claimed_cost=self.claimed_cost,
            digest=dig,
            metadata=self.metadata,
        )

    def to_dict(self) -> dict[str, Any]:
        out = self.canonical_payload()
        out["digest"] = self.digest or canonical_sha256(self.canonical_payload())
        if self.metadata:
            out["metadata"] = self.metadata
        return out

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> ExtractionCert:
        return cls(
            root=int(data["root"]),
            active_classes=tuple(int(c) for c in data["active_classes"]),
            choices={int(k): int(v) for k, v in data["choices"].items()},
            ranks={int(k): int(v) for k, v in data["ranks"].items()},
            claimed_cost=int(data["claimed_cost"]),
            digest=str(data.get("digest", "")),
            metadata=dict(data.get("metadata", {})),
        )


def _tokenize_sexpr(text: str) -> list[str]:
    tokens: list[str] = []
    i = 0
    n = len(text)
    while i < n:
        ch = text[i]
        if ch.isspace():
            i += 1
        elif ch == ";":
            while i < n and text[i] != "\n":
                i += 1
        elif ch in "()":
            tokens.append(ch)
            i += 1
        else:
            j = i
            while j < n and (not text[j].isspace()) and text[j] not in "();":
                j += 1
            tokens.append(text[i:j])
            i = j
    return tokens


def _parse_sexpr_tokens(tokens: list[str], pos: int) -> tuple[Any, int]:
    if pos >= len(tokens):
        raise ValueError("Unexpected EOF in S-expression")
    tok = tokens[pos]
    if tok == "(":
        lst: list[Any] = []
        pos += 1
        while pos < len(tokens) and tokens[pos] != ")":
            item, pos = _parse_sexpr_tokens(tokens, pos)
            lst.append(item)
        if pos >= len(tokens) or tokens[pos] != ")":
            raise ValueError("Unclosed '(' in S-expression")
        return lst, pos + 1
    if tok == ")":
        raise ValueError("Unexpected ')' in S-expression")
    return tok, pos + 1


def parse_sexpr_egraph(text: str, name: str = "sexpr_egraph") -> BHypergraph:
    """Parse an S-expression e-graph:
    (egraph (classes N) (node id head (c1 c2) cost [op]) ...)
    """
    tokens = _tokenize_sexpr(text)
    if not tokens:
        raise ValueError("Empty S-expression")
    expr, end_pos = _parse_sexpr_tokens(tokens, 0)
    if end_pos != len(tokens):
        raise ValueError("Trailing tokens in S-expression")
    if not isinstance(expr, list) or not expr or expr[0] != "egraph":
        raise ValueError("Top-level form must be (egraph ...)")
    num_classes: int | None = None
    nodes: list[ENode] = []
    for item in expr[1:]:
        if not isinstance(item, list) or not item:
            raise ValueError(f"Malformed egraph entry: {item}")
        tag = item[0]
        if tag == "classes":
            if len(item) != 2:
                raise ValueError("Expected (classes N)")
            num_classes = int(item[1])
        elif tag == "node":
            if len(item) not in {5, 6}:
                raise ValueError("Expected (node id head (children...) cost [op])")
            nid = int(item[1])
            head = int(item[2])
            if not isinstance(item[3], list):
                raise ValueError("Node children must be a list (...)")
            children = tuple(int(c) for c in item[3])
            cost = int(item[4])
            op = str(item[5]) if len(item) == 6 else ""
            nodes.append(ENode(node_id=nid, head=head, children=children, cost=cost, op=op))
        else:
            raise ValueError(f"Unknown S-expression tag: {tag}")
    if num_classes is None:
        raise ValueError("Missing (classes N) declaration")
    return BHypergraph(num_classes=num_classes, nodes=tuple(nodes), name=name)


def _ast_to_expr(node: ast.AST) -> Expr:
    if isinstance(node, ast.Name):
        return Expr.var(node.id)
    if (
        isinstance(node, ast.Constant)
        and isinstance(node.value, int)
        and not isinstance(node.value, bool)
    ):
        return Expr.const(node.value)
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
        inner = _ast_to_expr(node.operand)
        if inner.kind == "const" and isinstance(inner.value, int):
            return Expr.const(-inner.value)
        return Expr.binop("-", Expr.const(0), inner)
    if isinstance(node, ast.BinOp):
        op_map: dict[type[ast.operator], str] = {
            ast.Add: "+",
            ast.Sub: "-",
            ast.Mult: "*",
            ast.FloorDiv: "//",
        }
        op_str = op_map.get(type(node.op))
        if op_str is None:
            raise ValueError(f"Unsupported Python binary operator: {type(node.op).__name__}")
        return Expr.binop(op_str, _ast_to_expr(node.left), _ast_to_expr(node.right))
    raise ValueError(f"Unsupported Python expression AST node: {type(node).__name__}")


def _ast_to_guard_pair(
    test: ast.AST, gid_true: int, gid_false: int
) -> tuple[BranchGuard, BranchGuard]:
    if not isinstance(test, ast.Compare) or len(test.ops) != 1 or len(test.comparators) != 1:
        raise ValueError("Condition must be a single binary comparison (e.g., x > 0 or x == y)")
    if not isinstance(test.left, ast.Name):
        raise ValueError("Comparison LHS must be a variable name")
    lhs = test.left.id
    comp = test.comparators[0]
    rhs: str | int
    if isinstance(comp, ast.Name):
        rhs = comp.id
    elif (
        isinstance(comp, ast.Constant)
        and isinstance(comp.value, int)
        and not isinstance(comp.value, bool)
    ):
        rhs = comp.value
    elif (
        isinstance(comp, ast.UnaryOp)
        and isinstance(comp.op, ast.USub)
        and isinstance(comp.operand, ast.Constant)
        and isinstance(comp.operand.value, int)
    ):
        rhs = -comp.operand.value
    else:
        raise ValueError("Comparison RHS must be a variable or integer constant")

    op_pairs: dict[type[ast.cmpop], tuple[str, str]] = {
        ast.Eq: ("eq", "ne"),
        ast.NotEq: ("ne", "eq"),
        ast.Lt: ("lt", "ge"),
        ast.LtE: ("le", "gt"),
        ast.Gt: ("gt", "le"),
        ast.GtE: ("ge", "lt"),
    }
    pair = op_pairs.get(type(test.ops[0]))
    if pair is None:
        raise ValueError(f"Unsupported comparison operator: {type(test.ops[0]).__name__}")
    return (
        BranchGuard(kind=pair[0], lhs=lhs, rhs=rhs, guard_id=gid_true),
        BranchGuard(kind=pair[1], lhs=lhs, rhs=rhs, guard_id=gid_false),
    )


def parse_python_subset_cfg(
    source: str,
    init_intervals: dict[str, tuple[int | None, int | None]] | None = None,
    name: str = "python_cfg",
) -> CFGProgram:
    """Import a safe integer Python subset (assigns, if/else, while) into a CFGProgram."""
    tree = ast.parse(source)
    stmts = tree.body
    if len(stmts) == 1 and isinstance(stmts[0], ast.FunctionDef):
        name = stmts[0].name
        stmts = stmts[0].body

    blocks: dict[str, list[CFGStmt]] = {}
    edges: dict[str, list[tuple[str, BranchGuard]]] = {}
    counter = [0]
    guard_counter = [1]

    def new_block(prefix: str) -> str:
        bid = f"{prefix}_{counter[0]}"
        counter[0] += 1
        blocks[bid] = []
        edges[bid] = []
        return bid

    def next_guard_id() -> int:
        gid = guard_counter[0]
        guard_counter[0] += 1
        return gid

    def lower_seq(body: list[ast.stmt], cur_bid: str) -> str:
        for st in body:
            if isinstance(st, ast.Assign):
                if len(st.targets) != 1 or not isinstance(st.targets[0], ast.Name):
                    raise ValueError("Only simple single-variable assignments are supported")
                blocks[cur_bid].append(
                    CFGStmt(kind="assign", target=st.targets[0].id, expr=_ast_to_expr(st.value))
                )
            elif isinstance(st, ast.Pass):
                blocks[cur_bid].append(CFGStmt(kind="nop"))
            elif isinstance(st, ast.If):
                g_t, g_f = _ast_to_guard_pair(st.test, next_guard_id(), next_guard_id())
                then_b = new_block("then")
                else_b = new_block("else")
                join_b = new_block("join")
                edges[cur_bid].append((then_b, g_t))
                edges[cur_bid].append((else_b, g_f))
                then_end = lower_seq(st.body, then_b)
                else_end = lower_seq(st.orelse, else_b)
                edges[then_end].append((join_b, BranchGuard(kind="true", guard_id=0)))
                edges[else_end].append((join_b, BranchGuard(kind="true", guard_id=0)))
                cur_bid = join_b
            elif isinstance(st, ast.While):
                hdr_b = new_block("while_hdr")
                body_b = new_block("while_body")
                exit_b = new_block("while_exit")
                g_t, g_f = _ast_to_guard_pair(st.test, next_guard_id(), next_guard_id())
                edges[cur_bid].append((hdr_b, BranchGuard(kind="true", guard_id=0)))
                edges[hdr_b].append((body_b, g_t))
                edges[hdr_b].append((exit_b, g_f))
                body_end = lower_seq(st.body, body_b)
                edges[body_end].append((hdr_b, BranchGuard(kind="true", guard_id=0)))
                cur_bid = exit_b
            elif isinstance(st, ast.Return):
                if st.value is not None:
                    blocks[cur_bid].append(
                        CFGStmt(kind="assign", target="__return__", expr=_ast_to_expr(st.value))
                    )
            else:
                raise ValueError(f"Unsupported Python statement: {type(st).__name__}")
        return cur_bid

    entry_b = new_block("entry")
    exit_b = lower_seq(stmts, entry_b)
    if exit_b not in blocks:
        blocks[exit_b] = []
        edges[exit_b] = []

    cfg_blocks = {
        bid: CFGBlock(block_id=bid, stmts=tuple(blocks[bid]), succs=tuple(edges[bid]))
        for bid in blocks
    }
    iv_map = {var: IntInterval.bounded(lo, hi) for var, (lo, hi) in (init_intervals or {}).items()}
    return CFGProgram(name=name, entry=entry_b, init_intervals=iv_map, blocks=cfg_blocks)
