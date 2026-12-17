"""Tests for IntInterval domain, Flow-Sensitive CFG EqAbs saturation, concrete oracle, & DRed."""

from __future__ import annotations

import pytest

from eqabscert.abs_interp import saturate_cfg_program
from eqabscert.concrete_oracle import run_concrete_cfg, verify_cfg_cert_concrete
from eqabscert.dred_retract import DRedEngine, verify_dred_certificate
from eqabscert.ir import IntInterval, JustifiedRule, parse_python_subset_cfg
from eqabscert.shim import retract_guard, saturate_cfg


def test_contradictory_interval_rejected() -> None:
    with pytest.raises(ValueError, match="Contradictory"):
        IntInterval(is_bot=False, lo=5, hi=2)
    with pytest.raises(ValueError, match="Contradictory"):
        IntInterval.from_dict({"is_bot": False, "lo": 5, "hi": 2})


def test_cfg_guarded_div_and_concrete_oracle() -> None:
    src = """
if x > 0:
    r = (x * y) // x
else:
    r = (x * y) // x
"""
    prog = parse_python_subset_cfg(src, init_intervals={"x": (-2, 4), "y": (1, 8)})
    cert = saturate_cfg_program(prog)
    assert cert.post_fixpoint_valid is True

    div_events = [e for e in cert.rewrite_events if e.rule_name == "EA2b_guarded_div_cancel"]
    assert any(e.applied for e in div_events)
    assert any(not e.applied for e in div_events)

    samples = [{"x": xv, "y": yv} for xv in (-2, -1, 0, 1, 2, 4) for yv in (1, 5, 8)]
    ok, errs = verify_cfg_cert_concrete(prog, cert, samples)
    assert ok is True, errs

    # BUG1b concrete witness: x=0 traps division by zero
    trap = run_concrete_cfg(prog, {"x": 0, "y": 7})
    assert trap.trapped_div_zero is True


def test_cfg_branch_local_eq_dropped_at_join_bug1a() -> None:
    src = """
if x == y:
    z = x - y
else:
    z = x - y
"""
    res = saturate_cfg(src, init_intervals={"x": (1, 5), "y": (1, 5)})
    assert res["post_fixpoint_valid"] is True
    join_key = [k for k in res["in_states"] if k.startswith("join_")][0]
    assert ["x", "y"] not in res["in_states"][join_key]["equalities"]


def test_cfg_while_loop_widening_converges_and_concrete_sound() -> None:
    src = """
i = 0
s = 1
while i < 8:
    i = i + 1
    s = s + 3
"""
    prog = parse_python_subset_cfg(src)
    cert = saturate_cfg_program(prog)
    assert cert.post_fixpoint_valid is True
    ok, errs = verify_cfg_cert_concrete(prog, cert, [{}])
    assert ok is True, errs


def test_dred_incremental_retraction_zero_ghost_ea5() -> None:
    rules = [
        JustifiedRule(guard_id=1, premises=(), conclusion=0),
        JustifiedRule(guard_id=2, premises=(), conclusion=0),
        JustifiedRule(guard_id=1, premises=(0,), conclusion=1),
        JustifiedRule(guard_id=3, premises=(1,), conclusion=2),
        JustifiedRule(guard_id=2, premises=(0,), conclusion=2),
    ]
    eng = DRedEngine(rules, alive_guards=[1, 2, 3], num_facts=3)
    assert eng.derived == {0, 1, 2}

    res = eng.retract_guards([1], verify_against_scratch=True)
    assert res.zero_ghost_verified is True
    assert res.surviving_facts == (0, 2)
    assert 1 in res.permanently_deleted_facts

    # Verify ghost injection fails closed (BUG5)
    ok_ghost, errs = verify_dred_certificate(rules, [2, 3], 3, [0, 1, 2])
    assert ok_ghost is False
    assert any("ATK-06" in e for e in errs)

    # Shim wrapper parity
    shim_res = retract_guard(rules, alive_guards=[1, 2, 3], retracted_guards=[1], num_facts=3)
    assert shim_res["zero_ghost_verified"] is True
    assert shim_res["surviving_facts"] == [0, 2]
