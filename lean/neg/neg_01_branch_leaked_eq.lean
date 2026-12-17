import EqAbsCert

/-! Negative control 01 (`BUG1a`): claiming branch-local `x = y` holds for all concrete
    environments in the CFG join when the else-branch contains `x = 2, y = 5`.
    MUST fail kernel elaboration (`rc = 1`). -/

theorem neg_01_branch_leaked_eq :
    ∀ ρ : EqAbsCert.Env,
      EqAbsCert.gammaState
        { eqs := []
          absMap := EqAbsCert.lookupInterval
            [(0, EqAbsCert.IntInterval.ofFinite 2 2), (1, EqAbsCert.IntInterval.ofFinite 5 5)] }
        ρ →
      ρ 0 = ρ 1 := by
  intro ρ _
  rfl
