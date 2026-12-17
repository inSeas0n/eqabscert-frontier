"""ctypes bridge to the compiled zero-dep C++20/AVX-512F eqabscert_core DLL."""

from __future__ import annotations

import ctypes
import os
from collections.abc import Sequence
from pathlib import Path

from eqabscert.ir import BHypergraph, IntInterval


class EqAbsIntervalC(ctypes.Structure):
    _fields_ = [
        ("lo", ctypes.c_int64),
        ("hi", ctypes.c_int64),
        ("is_bot", ctypes.c_uint8),
        ("lo_neg_inf", ctypes.c_uint8),
        ("hi_pos_inf", ctypes.c_uint8),
        ("nz", ctypes.c_uint8),
        ("reserved", ctypes.c_uint8 * 4),
    ]


def _default_dll_path() -> Path:
    env_override = os.environ.get("EQABSCERT_DLL_PATH")
    if env_override:
        return Path(env_override)
    repo_root = Path(__file__).resolve().parents[2]
    return repo_root / "artifacts" / "build" / "eqabscert_core.dll"


def _to_c_interval(iv: IntInterval) -> EqAbsIntervalC:
    if iv.is_bot:
        return EqAbsIntervalC(lo=0, hi=0, is_bot=1, lo_neg_inf=0, hi_pos_inf=0, nz=1)
    lo_inf = 1 if iv.lo is None else 0
    hi_inf = 1 if iv.hi is None else 0
    return EqAbsIntervalC(
        lo=0 if iv.lo is None else int(iv.lo),
        hi=0 if iv.hi is None else int(iv.hi),
        is_bot=0,
        lo_neg_inf=lo_inf,
        hi_pos_inf=hi_inf,
        nz=1 if iv.nz else 0,
    )


def _from_c_interval(civ: EqAbsIntervalC) -> IntInterval:
    if civ.is_bot:
        return IntInterval.bot()
    lo = None if civ.lo_neg_inf else int(civ.lo)
    hi = None if civ.hi_pos_inf else int(civ.hi)
    return IntInterval(is_bot=False, lo=lo, hi=hi)


class NativeCore:
    """Wrapper around C++20/AVX-512F eqabscert_core.dll."""

    def __init__(self, dll_path: Path | None = None) -> None:
        self.dll_path = dll_path or _default_dll_path()
        if not self.dll_path.is_file():
            raise FileNotFoundError(f"Native DLL not found at {self.dll_path}")
        self._lib = ctypes.CDLL(str(self.dll_path))
        self._bind_signatures()

    def _bind_signatures(self) -> None:
        lib = self._lib
        lib.eqabs_version_info.argtypes = [ctypes.POINTER(ctypes.c_int32)]
        lib.eqabs_version_info.restype = ctypes.c_int32

        lib.eqabs_b_reach_without_avx512.argtypes = [
            ctypes.c_int32,
            ctypes.c_int32,
            ctypes.POINTER(ctypes.c_int32),
            ctypes.POINTER(ctypes.c_int32),
            ctypes.POINTER(ctypes.c_int32),
            ctypes.c_int32,
            ctypes.POINTER(ctypes.c_uint8),
            ctypes.POINTER(ctypes.c_int32),
        ]
        lib.eqabs_b_reach_without_avx512.restype = ctypes.c_int32

        lib.eqabs_local_dead_sweep_avx512.argtypes = [
            ctypes.c_int32,
            ctypes.c_int32,
            ctypes.POINTER(ctypes.c_int32),
            ctypes.POINTER(ctypes.c_int32),
            ctypes.POINTER(ctypes.c_int32),
            ctypes.POINTER(ctypes.c_uint8),
            ctypes.POINTER(ctypes.c_uint8),
        ]
        lib.eqabs_local_dead_sweep_avx512.restype = ctypes.c_int32

        lib.eqabs_verify_rank_dag.argtypes = [
            ctypes.c_int32,
            ctypes.c_int32,
            ctypes.POINTER(ctypes.c_int32),
            ctypes.POINTER(ctypes.c_int32),
            ctypes.POINTER(ctypes.c_int32),
            ctypes.POINTER(ctypes.c_int64),
            ctypes.c_int32,
            ctypes.c_int32,
            ctypes.POINTER(ctypes.c_int32),
            ctypes.POINTER(ctypes.c_int32),
            ctypes.POINTER(ctypes.c_int64),
            ctypes.c_int64,
            ctypes.POINTER(ctypes.c_int64),
        ]
        lib.eqabs_verify_rank_dag.restype = ctypes.c_int32

        lib.eqabs_interval_join_meet_batch.argtypes = [
            ctypes.c_int32,
            ctypes.POINTER(EqAbsIntervalC),
            ctypes.POINTER(EqAbsIntervalC),
            ctypes.POINTER(EqAbsIntervalC),
            ctypes.POINTER(EqAbsIntervalC),
            ctypes.POINTER(EqAbsIntervalC),
        ]
        lib.eqabs_interval_join_meet_batch.restype = ctypes.c_int32

        lib.eqabs_sha256_canonical.argtypes = [
            ctypes.POINTER(ctypes.c_uint8),
            ctypes.c_size_t,
            ctypes.c_char_p,
        ]
        lib.eqabs_sha256_canonical.restype = ctypes.c_int32

    def version_info(self) -> tuple[str, bool]:
        flag = ctypes.c_int32(0)
        packed = int(self._lib.eqabs_version_info(ctypes.byref(flag)))
        major = (packed >> 16) & 0xFF
        minor = (packed >> 8) & 0xFF
        patch = packed & 0xFF
        return f"{major}.{minor}.{patch}", bool(flag.value)

    @staticmethod
    def _pack_hypergraph(
        graph: BHypergraph,
    ) -> tuple[
        ctypes.Array[ctypes.c_int32],
        ctypes.Array[ctypes.c_int32],
        ctypes.Array[ctypes.c_int32],
        ctypes.Array[ctypes.c_int64],
    ]:
        num_nodes = len(graph.nodes)
        heads = (ctypes.c_int32 * max(1, num_nodes))()
        offsets = (ctypes.c_int32 * (num_nodes + 1))()
        costs = (ctypes.c_int64 * max(1, num_nodes))()
        flat_children: list[int] = []
        offsets[0] = 0
        for i, node in enumerate(graph.nodes):
            heads[i] = node.head
            costs[i] = node.cost
            flat_children.extend(node.children)
            offsets[i + 1] = len(flat_children)
        children = (ctypes.c_int32 * max(1, len(flat_children)))()
        for j, ch in enumerate(flat_children):
            children[j] = ch
        return heads, offsets, children, costs

    def b_reach_without(
        self, graph: BHypergraph, forbid_class: int
    ) -> tuple[list[bool], list[int]]:
        heads, offsets, children, _ = self._pack_hypergraph(graph)
        out_mask = (ctypes.c_uint8 * graph.num_classes)()
        out_tiers = (ctypes.c_int32 * graph.num_classes)()
        rc = int(
            self._lib.eqabs_b_reach_without_avx512(
                graph.num_classes,
                len(graph.nodes),
                heads,
                offsets,
                children,
                forbid_class,
                out_mask,
                out_tiers,
            )
        )
        if rc != 0:
            raise RuntimeError(f"eqabs_b_reach_without_avx512 failed with rc={rc}")
        return [bool(out_mask[i]) for i in range(graph.num_classes)], [
            int(out_tiers[i]) for i in range(graph.num_classes)
        ]

    def local_dead_sweep(
        self, graph: BHypergraph, return_matrix: bool = False
    ) -> tuple[list[bool], list[list[bool]] | None]:
        heads, offsets, children, _ = self._pack_hypergraph(graph)
        num_nodes = len(graph.nodes)
        out_live = (ctypes.c_uint8 * max(1, num_nodes))()
        if return_matrix:
            mat_size = graph.num_classes * graph.num_classes
            out_mat = (ctypes.c_uint8 * mat_size)()
            mat_ptr = ctypes.cast(out_mat, ctypes.POINTER(ctypes.c_uint8))
        else:
            out_mat = None
            mat_ptr = ctypes.POINTER(ctypes.c_uint8)()

        rc = int(
            self._lib.eqabs_local_dead_sweep_avx512(
                graph.num_classes,
                num_nodes,
                heads,
                offsets,
                children,
                out_live,
                mat_ptr,
            )
        )
        if rc != 0:
            raise RuntimeError(f"eqabs_local_dead_sweep_avx512 failed with rc={rc}")
        live_mask = [bool(out_live[i]) for i in range(num_nodes)]
        if out_mat is None:
            return live_mask, None
        n_cls = graph.num_classes
        matrix = [[bool(out_mat[r * n_cls + c]) for c in range(n_cls)] for r in range(n_cls)]
        return live_mask, matrix

    def verify_rank_dag(
        self,
        graph: BHypergraph,
        root: int,
        active_classes: Sequence[int],
        choices_by_class: dict[int, int],
        ranks_by_class: dict[int, int],
        claimed_cost: int,
    ) -> tuple[bool, int]:
        heads, offsets, children, costs = self._pack_hypergraph(graph)
        id_to_idx = {n.node_id: idx for idx, n in enumerate(graph.nodes)}
        num_active = len(active_classes)
        act_arr = (ctypes.c_int32 * max(1, num_active))()
        for i, c in enumerate(active_classes):
            act_arr[i] = int(c)

        chosen_arr = (ctypes.c_int32 * graph.num_classes)()
        ranks_arr = (ctypes.c_int64 * graph.num_classes)()
        for c in range(graph.num_classes):
            nid = choices_by_class.get(c)
            chosen_arr[c] = id_to_idx.get(nid, -1) if nid is not None else -1
            ranks_arr[c] = int(ranks_by_class.get(c, 0))

        out_cost = ctypes.c_int64(-1)
        rc = int(
            self._lib.eqabs_verify_rank_dag(
                graph.num_classes,
                len(graph.nodes),
                heads,
                offsets,
                children,
                costs,
                int(root),
                num_active,
                act_arr,
                chosen_arr,
                ranks_arr,
                int(claimed_cost),
                ctypes.byref(out_cost),
            )
        )
        if rc < 0:
            raise RuntimeError(f"eqabs_verify_rank_dag returned error rc={rc}")
        return rc == 1, int(out_cost.value)

    def interval_batch_eval(
        self, lhs: Sequence[IntInterval], rhs: Sequence[IntInterval]
    ) -> tuple[list[IntInterval], list[IntInterval], list[IntInterval]]:
        if len(lhs) != len(rhs):
            raise ValueError("lhs and rhs interval sequences must have equal length")
        count = len(lhs)
        if count == 0:
            return [], [], []
        c_lhs = (EqAbsIntervalC * count)(*(_to_c_interval(iv) for iv in lhs))
        c_rhs = (EqAbsIntervalC * count)(*(_to_c_interval(iv) for iv in rhs))
        c_meet = (EqAbsIntervalC * count)()
        c_join = (EqAbsIntervalC * count)()
        c_widen = (EqAbsIntervalC * count)()
        rc = int(
            self._lib.eqabs_interval_join_meet_batch(count, c_lhs, c_rhs, c_meet, c_join, c_widen)
        )
        if rc != 0:
            raise RuntimeError(f"eqabs_interval_join_meet_batch failed with rc={rc}")
        meets = [_from_c_interval(c_meet[i]) for i in range(count)]
        joins = [_from_c_interval(c_join[i]) for i in range(count)]
        widens = [_from_c_interval(c_widen[i]) for i in range(count)]
        return meets, joins, widens

    def sha256_canonical(self, data: bytes) -> str:
        buf = (ctypes.c_uint8 * max(1, len(data)))()
        if data:
            ctypes.memmove(buf, data, len(data))
        out_hex = ctypes.create_string_buffer(65)
        rc = int(self._lib.eqabs_sha256_canonical(buf, len(data), out_hex))
        if rc != 0:
            raise RuntimeError(f"eqabs_sha256_canonical failed with rc={rc}")
        return out_hex.value.decode("ascii")


_CACHED_CORE: NativeCore | None = None


def get_native_core(dll_path: Path | None = None) -> NativeCore:
    global _CACHED_CORE
    if dll_path is not None:
        return NativeCore(dll_path)
    if _CACHED_CORE is None:
        _CACHED_CORE = NativeCore()
    return _CACHED_CORE
