/-!
# EqAbsCert.AbstractDomainCore
Constructive integer interval abstract domain with ±∞ bounds, meet (reduced product `EA1b`),
join, widening, non-zero guard `nz`, and Galois concretization `gammaInt`.
Pure-`Init` Lean 4.37.0 — zero Mathlib, zero `Classical.choice`.
-/

namespace EqAbsCert

/-- Extended integer bound for constructive interval arithmetic. -/
inductive IntBound where
  | negInf
  | fin (v : Int)
  | posInf
  deriving DecidableEq, Repr

/-- Decidable total preorder on `IntBound` (explicit non-overlapping match: 0 axioms). -/
def boundLe (a b : IntBound) : Bool :=
  match a with
  | .negInf => true
  | .fin x =>
    match b with
    | .negInf => false
    | .fin y  => decide (x ≤ y)
    | .posInf => true
  | .posInf =>
    match b with
    | .negInf => false
    | .fin _  => false
    | .posInf => true

/-- Decidable strict order on `IntBound` (explicit non-overlapping match: 0 axioms). -/
def boundLt (a b : IntBound) : Bool :=
  match a with
  | .negInf =>
    match b with
    | .negInf => false
    | .fin _  => true
    | .posInf => true
  | .fin x =>
    match b with
    | .negInf => false
    | .fin y  => decide (x < y)
    | .posInf => true
  | .posInf => false

/-- Constructive minimum of two bounds. -/
def boundMin (a b : IntBound) : IntBound :=
  if boundLe a b then a else b

/-- Constructive maximum of two bounds. -/
def boundMax (a b : IntBound) : IntBound :=
  if boundLe a b then b else a

theorem boundLe_refl (a : IntBound) : boundLe a a = true := by
  cases a with
  | negInf => rfl
  | posInf => rfl
  | fin x  => exact decide_eq_true (Int.le_refl x)

theorem boundLe_trans {a b c : IntBound}
    (hab : boundLe a b = true) (hbc : boundLe b c = true) :
    boundLe a c = true := by
  cases a with
  | negInf => rfl
  | posInf =>
    cases b with
    | negInf => exact Bool.noConfusion hab
    | fin _  => exact Bool.noConfusion hab
    | posInf => exact hbc
  | fin x =>
    cases b with
    | negInf => exact Bool.noConfusion hab
    | posInf =>
      cases c with
      | posInf => rfl
      | negInf => exact Bool.noConfusion hbc
      | fin _  => exact Bool.noConfusion hbc
    | fin y =>
      cases c with
      | posInf => rfl
      | negInf => exact Bool.noConfusion hbc
      | fin z  =>
        exact decide_eq_true (Int.le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc))

theorem boundLe_of_false {a b : IntBound} (h : boundLe a b = false) :
    boundLe b a = true := by
  cases a with
  | negInf => exact Bool.noConfusion h
  | posInf =>
    cases b with
    | negInf => rfl
    | fin _  => rfl
    | posInf => exact Bool.noConfusion h
  | fin x =>
    cases b with
    | negInf => rfl
    | posInf => exact Bool.noConfusion h
    | fin y  =>
      exact decide_eq_true (Int.le_of_not_le (of_decide_eq_false h))

theorem boundLe_of_not_lt {a b : IntBound} (h : boundLt a b = false) :
    boundLe b a = true := by
  cases a with
  | negInf =>
    cases b with
    | negInf => rfl
    | fin _  => exact Bool.noConfusion h
    | posInf => exact Bool.noConfusion h
  | posInf =>
    cases b with
    | negInf => rfl
    | fin _  => rfl
    | posInf => rfl
  | fin x =>
    cases b with
    | negInf => rfl
    | posInf => exact Bool.noConfusion h
    | fin y  =>
      exact decide_eq_true (Int.not_lt.mp (of_decide_eq_false h))

theorem boundLe_min_left (a b : IntBound) : boundLe (boundMin a b) a = true := by
  unfold boundMin
  cases h : boundLe a b with
  | false => exact boundLe_of_false h
  | true  => exact boundLe_refl a

theorem boundLe_min_right (a b : IntBound) : boundLe (boundMin a b) b = true := by
  unfold boundMin
  cases h : boundLe a b with
  | false => exact boundLe_refl b
  | true  => exact h

theorem boundLe_max_left (a b : IntBound) : boundLe a (boundMax a b) = true := by
  unfold boundMax
  cases h : boundLe a b with
  | false => exact boundLe_refl a
  | true  => exact h

theorem boundLe_max_right (a b : IntBound) : boundLe b (boundMax a b) = true := by
  unfold boundMax
  cases h : boundLe a b with
  | false => exact boundLe_of_false h
  | true  => exact boundLe_refl b

theorem boundLe_max_lub {a b c : IntBound}
    (hac : boundLe a c = true) (hbc : boundLe b c = true) :
    boundLe (boundMax a b) c = true := by
  unfold boundMax
  cases boundLe a b with
  | false => exact hac
  | true  => exact hbc

theorem boundLe_min_glb {a b c : IntBound}
    (hca : boundLe c a = true) (hcb : boundLe c b = true) :
    boundLe c (boundMin a b) = true := by
  unfold boundMin
  cases boundLe a b with
  | false => exact hcb
  | true  => exact hca

theorem boundLt_imp_lt_fin {a b : Int}
    (h : boundLt (.fin a) (.fin b) = true) : a < b :=
  of_decide_eq_true h

/-- Constructive integer interval domain: bottom or `[lo, hi]`. -/
inductive IntInterval where
  | bot
  | range (lo hi : IntBound)
  deriving DecidableEq, Repr

namespace IntInterval

/-- Top interval `[-∞, +∞]`. -/
def top : IntInterval := .range .negInf .posInf

/-- Construct a finite interval `[lo, hi]`, collapsing to `bot` if `lo > hi`. -/
def ofFinite (lo hi : Int) : IntInterval :=
  if lo ≤ hi then .range (.fin lo) (.fin hi) else .bot

/-- Singleton interval `[v, v]`. -/
def singleton (v : Int) : IntInterval := .range (.fin v) (.fin v)

/-- Non-`posInf` check (0 axioms). -/
def boundNotPosInf : IntBound → Bool
  | .posInf => false
  | .negInf => true
  | .fin _  => true

/-- Non-`negInf` check (0 axioms). -/
def boundNotNegInf : IntBound → Bool
  | .negInf => false
  | .posInf => true
  | .fin _  => true

/-- Well-formedness predicate: `bot` or `lo ≤ hi` with valid infinity orientation. -/
def wellFormed : IntInterval → Bool
  | .bot => true
  | .range lo hi =>
      boundLe lo hi && boundNotPosInf lo && boundNotNegInf hi

/-- Decidable membership in concretization `gammaInt`. -/
def mem (I : IntInterval) (v : Int) : Bool :=
  match I with
  | .bot => false
  | .range lo hi => boundLe lo (.fin v) && boundLe (.fin v) hi

/-- Galois concretization predicate `γ_int(I)`. -/
def gammaInt (I : IntInterval) (v : Int) : Prop :=
  I.mem v = true

/-- Reduced-product meet `I₁ ⊓ I₂ = [max(l₁, l₂), min(u₁, u₂)]` (or `⊥` if empty). -/
def meet (I1 I2 : IntInterval) : IntInterval :=
  match I1 with
  | .bot => .bot
  | .range l1 u1 =>
    match I2 with
    | .bot => .bot
    | .range l2 u2 =>
      let lo := boundMax l1 l2
      let hi := boundMin u1 u2
      if boundLe lo hi && boundNotPosInf lo && boundNotNegInf hi then
        .range lo hi
      else
        .bot

/-- Over-approximating interval join `I₁ ⊔ I₂ = [min(l₁, l₂), max(u₁, u₂)]`. -/
def join (I1 I2 : IntInterval) : IntInterval :=
  match I1 with
  | .bot => I2
  | .range l1 u1 =>
    match I2 with
    | .bot => .range l1 u1
    | .range l2 u2 =>
      .range (boundMin l1 l2) (boundMax u1 u2)

/-- Cousot–Cousot interval widening `I₁ ∇ I₂`. -/
def widen (I1 I2 : IntInterval) : IntInterval :=
  match I1 with
  | .bot => I2
  | .range l1 u1 =>
    match I2 with
    | .bot => .range l1 u1
    | .range l2 u2 =>
      let lo := if boundLt l2 l1 then .negInf else l1
      let hi := if boundLt u1 u2 then .posInf else u1
      .range lo hi

/-- Non-zero guard `nz(I) ↔ (0 < lo ∨ hi < 0)` (vacuously true on `⊥`). -/
def nz : IntInterval → Bool
  | .bot => true
  | .range lo hi => boundLt (.fin 0) lo || boundLt hi (.fin 0)

/-- Branch refinement `x ≥ k`. -/
def refineGe (I : IntInterval) (k : Int) : IntInterval :=
  I.meet (.range (.fin k) .posInf)

/-- Branch refinement `x < k` (i.e. `x ≤ k - 1`). -/
def refineLt (I : IntInterval) (k : Int) : IntInterval :=
  I.meet (.range .negInf (.fin (k - 1)))

/-- Branch refinement `x = k`. -/
def refineEq (I : IntInterval) (k : Int) : IntInterval :=
  I.meet (singleton k)

theorem gammaInt_bot_empty (v : Int) : ¬ gammaInt .bot v :=
  fun h => Bool.noConfusion h

theorem gammaInt_top (v : Int) : gammaInt top v := rfl

/-- `EA1b` (Forward): Reduced-product interval meet is sound w.r.t. `γ_int`. -/
theorem ea1b_meet_sound (I1 I2 : IntInterval) (v : Int)
    (h1 : gammaInt I1 v) (h2 : gammaInt I2 v) :
    gammaInt (meet I1 I2) v := by
  cases I1 with
  | bot => exact False.elim (gammaInt_bot_empty v h1)
  | range l1 u1 =>
    cases I2 with
    | bot => exact False.elim (gammaInt_bot_empty v h2)
    | range l2 u2 =>
      have ⟨h1l, h1u⟩ := Bool.and_eq_true_iff.mp h1
      have ⟨h2l, h2u⟩ := Bool.and_eq_true_iff.mp h2
      have hlo : boundLe (boundMax l1 l2) (.fin v) = true :=
        boundLe_max_lub h1l h2l
      have hhi : boundLe (.fin v) (boundMin u1 u2) = true :=
        boundLe_min_glb h1u h2u
      have hlohi : boundLe (boundMax l1 l2) (boundMin u1 u2) = true :=
        boundLe_trans hlo hhi
      have hlo_ne_pos : boundNotPosInf (boundMax l1 l2) = true := by
        cases hbm : boundMax l1 l2 with
        | negInf => rfl
        | fin _  => rfl
        | posInf =>
          rw [hbm] at hlo
          exact Bool.noConfusion hlo
      have hhi_ne_neg : boundNotNegInf (boundMin u1 u2) = true := by
        cases hbm : boundMin u1 u2 with
        | posInf => rfl
        | fin _  => rfl
        | negInf =>
          rw [hbm] at hhi
          exact Bool.noConfusion hhi
      have hcond : (boundLe (boundMax l1 l2) (boundMin u1 u2) &&
          boundNotPosInf (boundMax l1 l2) && boundNotNegInf (boundMin u1 u2)) = true :=
        Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hlohi, hlo_ne_pos⟩, hhi_ne_neg⟩
      dsimp only [gammaInt, meet]
      rw [hcond]
      exact Bool.and_eq_true_iff.mpr ⟨hlo, hhi⟩

/-- `EA1b` (Backward): Any concrete integer in `γ_int(I₁ ⊓ I₂)` belongs to both `I₁` and `I₂`. -/
theorem ea1b_meet_elim (I1 I2 : IntInterval) (v : Int)
    (hm : gammaInt (meet I1 I2) v) :
    gammaInt I1 v ∧ gammaInt I2 v := by
  cases I1 with
  | bot => exact False.elim (Bool.noConfusion hm)
  | range l1 u1 =>
    cases I2 with
    | bot => exact False.elim (Bool.noConfusion hm)
    | range l2 u2 =>
      dsimp only [gammaInt, meet] at hm
      cases hcond : (boundLe (boundMax l1 l2) (boundMin u1 u2) &&
          boundNotPosInf (boundMax l1 l2) && boundNotNegInf (boundMin u1 u2)) with
      | true =>
        rw [hcond] at hm
        have ⟨hml, hmu⟩ := Bool.and_eq_true_iff.mp hm
        exact ⟨Bool.and_eq_true_iff.mpr
                ⟨boundLe_trans (boundLe_max_left l1 l2) hml,
                 boundLe_trans hmu (boundLe_min_left u1 u2)⟩,
               Bool.and_eq_true_iff.mpr
                ⟨boundLe_trans (boundLe_max_right l1 l2) hml,
                 boundLe_trans hmu (boundLe_min_right u1 u2)⟩⟩
      | false =>
        rw [hcond] at hm
        exact False.elim (Bool.noConfusion hm)

/-- `EA1b` (Exact Galois Meet IFF): `γ_int(I₁ ⊓ I₂) = γ_int(I₁) ∩ γ_int(I₂)`. -/
theorem ea1b_meet_iff (I1 I2 : IntInterval) (v : Int) :
    gammaInt (meet I1 I2) v ↔ gammaInt I1 v ∧ gammaInt I2 v :=
  ⟨ea1b_meet_elim I1 I2 v, fun ⟨h1, h2⟩ => ea1b_meet_sound I1 I2 v h1 h2⟩

/-- Interval join over-approximates left operand. -/
theorem join_sound_left (I1 I2 : IntInterval) (v : Int)
    (h1 : gammaInt I1 v) : gammaInt (join I1 I2) v := by
  cases I1 with
  | bot => exact False.elim (gammaInt_bot_empty v h1)
  | range l1 u1 =>
    cases I2 with
    | bot => exact h1
    | range l2 u2 =>
      have ⟨h1l, h1u⟩ := Bool.and_eq_true_iff.mp h1
      exact Bool.and_eq_true_iff.mpr
        ⟨boundLe_trans (boundLe_min_left l1 l2) h1l,
         boundLe_trans h1u (boundLe_max_left u1 u2)⟩

/-- Interval join over-approximates right operand. -/
theorem join_sound_right (I1 I2 : IntInterval) (v : Int)
    (h2 : gammaInt I2 v) : gammaInt (join I1 I2) v := by
  cases I1 with
  | bot => exact h2
  | range l1 u1 =>
    cases I2 with
    | bot => exact False.elim (gammaInt_bot_empty v h2)
    | range l2 u2 =>
      have ⟨h2l, h2u⟩ := Bool.and_eq_true_iff.mp h2
      exact Bool.and_eq_true_iff.mpr
        ⟨boundLe_trans (boundLe_min_right l1 l2) h2l,
         boundLe_trans h2u (boundLe_max_right u1 u2)⟩

/-- Widening over-approximates left operand. -/
theorem widen_sound_left (I1 I2 : IntInterval) (v : Int)
    (h1 : gammaInt I1 v) : gammaInt (widen I1 I2) v := by
  cases I1 with
  | bot => exact False.elim (gammaInt_bot_empty v h1)
  | range l1 u1 =>
    cases I2 with
    | bot => exact h1
    | range l2 u2 =>
      have ⟨h1l, h1u⟩ := Bool.and_eq_true_iff.mp h1
      dsimp only [gammaInt, widen, mem]
      apply Bool.and_eq_true_iff.mpr
      constructor
      · cases boundLt l2 l1 with
        | false => exact h1l
        | true  => rfl
      · cases boundLt u1 u2 with
        | false => exact h1u
        | true  => rfl

/-- Widening over-approximates right operand. -/
theorem widen_sound_right (I1 I2 : IntInterval) (v : Int)
    (h2 : gammaInt I2 v) : gammaInt (widen I1 I2) v := by
  cases I1 with
  | bot => exact h2
  | range l1 u1 =>
    cases I2 with
    | bot => exact False.elim (gammaInt_bot_empty v h2)
    | range l2 u2 =>
      have ⟨h2l, h2u⟩ := Bool.and_eq_true_iff.mp h2
      dsimp only [gammaInt, widen, mem]
      apply Bool.and_eq_true_iff.mpr
      constructor
      · cases hlt : boundLt l2 l1 with
        | false => exact boundLe_trans (boundLe_of_not_lt hlt) h2l
        | true  => rfl
      · cases hlt : boundLt u1 u2 with
        | false => exact boundLe_trans h2u (boundLe_of_not_lt hlt)
        | true  => rfl

/-- Non-zero guard soundness: `nz(I) = true` guarantees every `v ∈ γ_int(I)` is nonzero. -/
theorem nz_sound (I : IntInterval) (v : Int)
    (hnz : I.nz = true) (hv : gammaInt I v) : v ≠ 0 := by
  cases I with
  | bot => exact False.elim (gammaInt_bot_empty v hv)
  | range lo hi =>
    have ⟨hvl, hvu⟩ := Bool.and_eq_true_iff.mp hv
    cases Bool.or_eq_true_iff.mp hnz with
    | inl hpos =>
      cases lo with
      | negInf => exact Bool.noConfusion hpos
      | posInf => exact Bool.noConfusion hvl
      | fin l  =>
        have hl0 : 0 < l := boundLt_imp_lt_fin hpos
        have hlv : l ≤ v := of_decide_eq_true hvl
        exact Int.ne_of_gt (Int.lt_of_lt_of_le hl0 hlv)
    | inr hneg =>
      cases hi with
      | posInf => exact Bool.noConfusion hneg
      | negInf => exact Bool.noConfusion hvu
      | fin u  =>
        have hu0 : u < 0 := boundLt_imp_lt_fin hneg
        have hvu' : v ≤ u := of_decide_eq_true hvu
        exact Int.ne_of_lt (Int.lt_of_le_of_lt hvu' hu0)

/-- Meet preserves interval well-formedness. -/
theorem meet_wellFormed (I1 I2 : IntInterval) : (meet I1 I2).wellFormed = true := by
  cases I1 with
  | bot => rfl
  | range l1 u1 =>
    cases I2 with
    | bot => rfl
    | range l2 u2 =>
      dsimp only [meet]
      cases hcond : (boundLe (boundMax l1 l2) (boundMin u1 u2) &&
          boundNotPosInf (boundMax l1 l2) && boundNotNegInf (boundMin u1 u2)) with
      | true  => exact hcond
      | false => rfl

/-- Concrete refutation witness for `neg_04`: `[0, 2] ⊓ [5, 8]` has empty concretization. -/
theorem reduced_product_empty_refutation (v : Int) :
    ¬ gammaInt (meet (ofFinite 0 2) (ofFinite 5 8)) v :=
  gammaInt_bot_empty v

/-- Concrete soundness witness for `neg_03`: `7 ∈ γ_int([0, 5] ⊔ [6, 10])`. -/
theorem interval_join_contains_interior :
    gammaInt (join (ofFinite 0 5) (ofFinite 6 10)) 7 := rfl

end IntInterval
end EqAbsCert
