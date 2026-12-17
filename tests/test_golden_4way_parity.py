"""Tests for 4-way semantic-fidelity parity (Lean <-> C++20/AVX-512F <-> Python <-> Concrete)."""

from __future__ import annotations

import hashlib
import os

from eqabscert.ir import BHypergraph, ENode, IntInterval
from eqabscert.native_bridge import get_native_core
from eqabscert.verify import verify_golden_vectors_4way


def test_golden_vectors_4way_parity() -> None:
    res = verify_golden_vectors_4way()
    assert res["sha256_verified"] is True
    assert res["mismatches"] == []
    assert res["all_4way_parity_passed"] is True
    assert res["total_vectors"] == 38
    assert res["counts"]["interval_vectors"] == 12
    assert res["counts"]["cfg_join_vectors"] == 4
    assert res["counts"]["bhypergraph_vectors"] == 8
    assert res["counts"]["extraction_cert_vectors"] == 8
    assert res["counts"]["dred_vectors"] == 6


def test_native_avx512_version_and_sha256_parity() -> None:
    core = get_native_core()
    ver, has_avx512f = core.version_info()
    assert ver == "1.0.0"
    assert isinstance(has_avx512f, bool)
    if os.name == "nt":
        assert has_avx512f is True

    for payload in (b"", b"abc", b"eqabscert-v1.0.0" * 17):
        assert core.sha256_canonical(payload) == hashlib.sha256(payload).hexdigest()


def test_native_interval_batch_avx512_8lane_and_tail() -> None:
    core = get_native_core()
    lhs = [
        IntInterval.bounded(1, 10),
        IntInterval.bounded(-5, 5),
        IntInterval.bounded(0, 2),
        IntInterval.bounded(-10, -1),
        IntInterval.bounded(100, 200),
        IntInterval.bounded(-1000, 1000),
        IntInterval.bounded(7, 7),
        IntInterval.bounded(-9, -3),
        IntInterval.bot(),
        IntInterval.bounded(None, 5),
        IntInterval.bounded(2, None),
    ]
    rhs = [
        IntInterval.bounded(3, 7),
        IntInterval.bounded(-2, 9),
        IntInterval.bounded(5, 8),
        IntInterval.bounded(-6, -2),
        IntInterval.bounded(150, 180),
        IntInterval.bounded(500, 2000),
        IntInterval.bounded(7, 7),
        IntInterval.bounded(-12, -4),
        IntInterval.bounded(1, 2),
        IntInterval.bounded(1, 10),
        IntInterval.bounded(5, 8),
    ]
    meets, joins, widens = core.interval_batch_eval(lhs, rhs)
    for a, b, m, j, w in zip(lhs, rhs, meets, joins, widens, strict=True):
        assert m == a.meet(b)
        assert j == a.join(b)
        assert w == a.widen(b)


def test_native_b_reach_without_discovery_tiers() -> None:
    core = get_native_core()
    g = BHypergraph(
        num_classes=4,
        nodes=(
            ENode(0, 0, (1, 2), 1),
            ENode(1, 1, (3,), 2),
            ENode(2, 2, (3,), 2),
            ENode(3, 3, (), 1),
            ENode(4, 3, (0,), 0),
        ),
    )
    mask, tiers = core.b_reach_without(g, forbid_class=0)
    assert mask == [False, True, True, True]
    assert tiers == [-1, 2, 2, 1]
