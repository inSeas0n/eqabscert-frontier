import EqAbsCert

/-! Negative control 04: claiming `[0, 2] ⊓ [5, 8]` is inhabited (non-bottom).
    MUST fail kernel elaboration (`rc = 1`). -/

theorem neg_04_reduced_product_empty_sat :
    ∃ v : Int,
      EqAbsCert.IntInterval.gammaInt
        (EqAbsCert.IntInterval.meet
          (EqAbsCert.IntInterval.ofFinite 0 2)
          (EqAbsCert.IntInterval.ofFinite 5 8)) v := by
  refine ⟨3, ?_⟩
  rfl
