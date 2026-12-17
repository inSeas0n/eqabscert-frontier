import EqAbsCert

/-! Negative control 09: claiming 3-cycle `0 -> 1 -> 2 -> 0` admits a strict topological rank.
    MUST fail kernel elaboration (`rc = 1`). -/

theorem neg_09_three_cycle_valid_rank :
    ∃ rk : Nat → Nat, rk 1 < rk 0 ∧ rk 2 < rk 1 ∧ rk 0 < rk 2 := by
  refine ⟨fun n => n, ?_, ?_, ?_⟩ <;> decide
