import EqAbsCert

/-! Negative control 02 (`BUG1b`): claiming `(x * y) / x = y` universally on `[-2, 3]`
    without checking `nz(I)`. MUST fail kernel elaboration (`rc = 1`). -/

theorem neg_02_unguarded_div_zero :
    (EqAbsCert.IntInterval.ofFinite (-2) 3).nz = true := by
  decide
