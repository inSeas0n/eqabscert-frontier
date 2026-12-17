import EqAbsCert

/-! Negative control 10 (`BUG5`): claiming equality solely justified by a retracted guard
    survives `DRed`. MUST fail kernel elaboration (`rc = 1`). -/

theorem neg_10_dred_ghost_survives :
    EqAbsCert.dredRun EqAbsCert.bug5Rules (fun _ => false) (fun _ => false) 4 0 = true := by
  decide
