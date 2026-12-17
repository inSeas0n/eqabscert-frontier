import EqAbsCert

/-! Negative control 07 (`BUG3`): claiming deleting `tcfN1Use2` in `tcfGraph` preserves
    an extraction certificate of cost `3`. MUST fail kernel elaboration (`rc = 1`). -/

theorem neg_07_heuristic_break_preserves_opt :
    EqAbsCert.checkExtractionCert EqAbsCert.tcfGraphBroken EqAbsCert.tcfOptCert = true := by
  decide
