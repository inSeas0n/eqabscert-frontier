import EqAbsCert

/-! Negative control 08 (`BUG4`): claiming a 2-cycle extraction admits a strict topological rank.
    MUST fail kernel elaboration (`rc = 1`). -/

theorem neg_08_cyclic_extraction_valid_rank :
    EqAbsCert.checkExtractionCert EqAbsCert.tcfGraph EqAbsCert.tcfCyclicCheatCert = true := by
  decide
