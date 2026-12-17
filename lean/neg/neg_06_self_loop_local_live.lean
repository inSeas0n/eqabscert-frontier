import EqAbsCert

/-! Negative control 06: claiming self-loop `0 -> f(0)` is `local-live`.
    MUST fail kernel elaboration (`rc = 1`). -/

theorem neg_06_self_loop_local_live :
    EqAbsCert.isLocalLiveBool EqAbsCert.selfLoopGraph
      { id := 0, head := 0, children := [0], cost := 1 } = true := by
  decide
