import EqAbsCert

/-! Negative control 03: claiming `[0, 5] ⊔ [6, 10]` excludes `7`.
    MUST fail kernel elaboration (`rc = 1`). -/

theorem neg_03_interval_join_shrink :
    (EqAbsCert.IntInterval.join
      (EqAbsCert.IntInterval.ofFinite 0 5)
      (EqAbsCert.IntInterval.ofFinite 6 10)).mem 7 = false := by
  decide
