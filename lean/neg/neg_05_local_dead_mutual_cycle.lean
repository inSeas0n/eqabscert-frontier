import EqAbsCert

/-! Negative control 05 (`BUG2`): claiming mutual cycle `0 <-> 1` without leaves is `local-live`.
    MUST fail kernel elaboration (`rc = 1`). -/

theorem neg_05_local_dead_mutual_cycle :
    EqAbsCert.isLocalLiveBool EqAbsCert.bug2MutualCycleGraph
      { id := 0, head := 0, children := [1], cost := 1 } = true := by
  decide
