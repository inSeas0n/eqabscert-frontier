import EqAbsCert.AbstractDomainCore

/-!
# EqAbsCert.FlowEqSatSoundness
Flow-sensitive abstract-interpretation equality saturation (`arXiv:2612.00698`):
- `EA1a`: Decreasing rewrite soundness preserves `γ(σ)` identically.
- `EA1b`: State-level reduced-product interval tightening along `u ≡ v` preserves `γ(σ)`.
- `EA2a`: CFG join (`E₁ ∩ E₂`, `A₁ ⊔ A₂`) and widening over-approximate `γ(σ₁) ∪ γ(σ₂)`.
- `EA2b`: Guarded `(x * y) / x = y` concrete soundness under `nz(A(x))`.
- Global CFG post-fixpoint inductive invariance + `BUG1a`/`BUG1b` concrete refutations.
Pure-`Init` Lean 4.37.0 — zero Mathlib, zero `Classical.choice`.
-/

namespace EqAbsCert

/-- Concrete environment mapping variable/e-class indices to exact integers. -/
abbrev Env := Nat → Int

/-- Symbolic equality assertion `lhs = rhs` between e-class/variable indices. -/
structure SymEq where
  lhs : Nat
  rhs : Nat
  deriving DecidableEq, Repr

/-- Control-flow branch guard constraints. -/
inductive BranchGuard where
  | eqVar (u v : Nat)
  | geConst (x : Nat) (k : Int)
  | ltConst (x : Nat) (k : Int)
  | eqConst (x : Nat) (k : Int)
  deriving DecidableEq, Repr

/-- Concrete semantics of a branch guard under environment `ρ`. -/
def guardHolds (ρ : Env) : BranchGuard → Prop
  | .eqVar u v   => ρ u = ρ v
  | .geConst x k => k ≤ ρ x
  | .ltConst x k => ρ x < k
  | .eqConst x k => ρ x = k

/-- Versioned flow-sensitive EqAbs state: symbolic equalities + interval map. -/
structure EqAbsState where
  eqs    : List SymEq
  absMap : Nat → IntInterval

/-- Concretization of equality conjunction `E`. -/
def gammaEqs (eqs : List SymEq) (ρ : Env) : Prop :=
  ∀ e ∈ eqs, ρ e.lhs = ρ e.rhs

/-- Concretization of reduced-product e-class interval analysis `A`. -/
def gammaAbs (A : Nat → IntInterval) (ρ : Env) : Prop :=
  ∀ c, IntInterval.gammaInt (A c) (ρ c)

/-- Joint concretization `γ(σ)` of an `EqAbsState`. -/
def gammaState (σ : EqAbsState) (ρ : Env) : Prop :=
  gammaEqs σ.eqs ρ ∧ gammaAbs σ.absMap ρ

/-- Constructive finite interval map lookup (defaulting to `top`). -/
def lookupInterval (entries : List (Nat × IntInterval)) (c : Nat) : IntInterval :=
  match entries.find? (fun p => p.1 == c) with
  | some (_, iv) => iv
  | none => IntInterval.top

/-- Add a symbolic equality to `σ`. -/
def EqAbsState.addEq (σ : EqAbsState) (e : SymEq) : EqAbsState :=
  { eqs := e :: σ.eqs, absMap := σ.absMap }

/-- Reduced-product tightening across congruent classes `u` and `v`. -/
def EqAbsState.reduceProduct (σ : EqAbsState) (u v : Nat) : EqAbsState :=
  let m := IntInterval.meet (σ.absMap u) (σ.absMap v)
  { eqs := σ.eqs
    absMap := fun c => if c = u ∨ c = v then m else σ.absMap c }

/-- Apply a branch guard to refine an `EqAbsState`. -/
def EqAbsState.applyGuard (σ : EqAbsState) : BranchGuard → EqAbsState
  | .eqVar u v => σ.addEq ⟨u, v⟩
  | .geConst x k =>
      { eqs := σ.eqs
        absMap := fun c => if c = x then (σ.absMap x).refineGe k else σ.absMap c }
  | .ltConst x k =>
      { eqs := σ.eqs
        absMap := fun c => if c = x then (σ.absMap x).refineLt k else σ.absMap c }
  | .eqConst x k =>
      { eqs := σ.eqs
        absMap := fun c => if c = x then (σ.absMap x).refineEq k else σ.absMap c }

/-- Flow-sensitive CFG join: retain `E₁ ∩ E₂` and join intervals `A₁ ⊔ A₂`. -/
def EqAbsState.join (σ1 σ2 : EqAbsState) : EqAbsState :=
  { eqs := σ1.eqs.filter (fun e => σ2.eqs.contains e)
    absMap := fun c => IntInterval.join (σ1.absMap c) (σ2.absMap c) }

/-- Flow-sensitive CFG widening: retain `E₁ ∩ E₂` and widen intervals `A₁ ∇ A₂`. -/
def EqAbsState.widen (σ1 σ2 : EqAbsState) : EqAbsState :=
  { eqs := σ1.eqs.filter (fun e => σ2.eqs.contains e)
    absMap := fun c => IntInterval.widen (σ1.absMap c) (σ2.absMap c) }

/-- `EA1a`: Adding any guard-satisfied sound equality preserves `γ(σ)` identically. -/
theorem ea1a_decreasing_rewrite_sound (σ : EqAbsState) (e : SymEq)
    (hsound : ∀ ρ, gammaState σ ρ → ρ e.lhs = ρ e.rhs) (ρ : Env) :
    gammaState (σ.addEq e) ρ ↔ gammaState σ ρ := by
  constructor
  · intro ⟨heqs, habs⟩
    exact ⟨fun x hx => heqs x (List.mem_cons_of_mem e hx), habs⟩
  · intro hσ
    refine ⟨?_, hσ.2⟩
    intro x hx
    cases hx with
    | head => exact hsound ρ hσ
    | tail _ hxm => exact hσ.1 x hxm

/-- `EA1b` (State Level): Tightening `A(u)` and `A(v)` to `A(u) ⊓ A(v)` along `u = v ∈ E`
    preserves `γ(σ)` identically. -/
theorem ea1b_reduced_product_state_sound (σ : EqAbsState) (u v : Nat)
    (heq : SymEq.mk u v ∈ σ.eqs) (ρ : Env) :
    gammaState (σ.reduceProduct u v) ρ ↔ gammaState σ ρ := by
  constructor
  · intro ⟨heqs, habs⟩
    refine ⟨heqs, ?_⟩
    intro c
    have hc := habs c
    dsimp only [EqAbsState.reduceProduct] at hc
    by_cases hcv : c = u ∨ c = v
    · simp only [hcv, ↓reduceIte] at hc
      have hm := IntInterval.ea1b_meet_elim (σ.absMap u) (σ.absMap v) (ρ c) hc
      cases hcv with
      | inl hcu => subst hcu; exact hm.1
      | inr hcv' => subst hcv'; exact hm.2
    · simp only [hcv, ↓reduceIte] at hc
      exact hc
  · intro ⟨heqs, habs⟩
    refine ⟨heqs, ?_⟩
    intro c
    dsimp only [EqAbsState.reduceProduct]
    by_cases hcv : c = u ∨ c = v
    · simp only [hcv, ↓reduceIte]
      have hρuv : ρ u = ρ v := heqs ⟨u, v⟩ heq
      cases hcv with
      | inl hcu =>
        subst hcu
        exact IntInterval.ea1b_meet_sound _ _ _ (habs c) (hρuv ▸ habs v)
      | inr hcv' =>
        subst hcv'
        exact IntInterval.ea1b_meet_sound _ _ _ (hρuv.symm ▸ habs u) (habs c)
    · simp only [hcv, ↓reduceIte]
      exact habs c

/-- Applying any branch guard preserves concrete environments satisfying that guard. -/
theorem branchGuard_sound (σ : EqAbsState) (g : BranchGuard) (ρ : Env)
    (hσ : gammaState σ ρ) (hg : guardHolds ρ g) :
    gammaState (σ.applyGuard g) ρ := by
  cases g with
  | eqVar u v =>
    refine ⟨?_, hσ.2⟩
    intro x hx
    cases hx with
    | head => exact hg
    | tail _ hxm => exact hσ.1 x hxm
  | geConst x k =>
    refine ⟨hσ.1, ?_⟩
    intro c
    dsimp only [EqAbsState.applyGuard]
    by_cases hcx : c = x
    · simp only [hcx, ↓reduceIte]
      subst hcx
      exact IntInterval.ea1b_meet_sound _ _ _ (hσ.2 c)
        (Bool.and_eq_true_iff.mpr ⟨decide_eq_true hg, rfl⟩)
    · simp only [hcx, ↓reduceIte]
      exact hσ.2 c
  | ltConst x k =>
    refine ⟨hσ.1, ?_⟩
    intro c
    dsimp only [EqAbsState.applyGuard]
    by_cases hcx : c = x
    · simp only [hcx, ↓reduceIte]
      subst hcx
      exact IntInterval.ea1b_meet_sound _ _ _ (hσ.2 c)
        (Bool.and_eq_true_iff.mpr ⟨rfl, decide_eq_true (Int.le_sub_one_of_lt hg)⟩)
    · simp only [hcx, ↓reduceIte]
      exact hσ.2 c
  | eqConst x k =>
    refine ⟨hσ.1, ?_⟩
    intro c
    dsimp only [EqAbsState.applyGuard]
    by_cases hcx : c = x
    · simp only [hcx, ↓reduceIte]
      subst hcx
      have hge : k ≤ ρ c := hg ▸ Int.le_refl k
      have hle : ρ c ≤ k := hg ▸ Int.le_refl k
      exact IntInterval.ea1b_meet_sound _ _ _ (hσ.2 c)
        (Bool.and_eq_true_iff.mpr ⟨decide_eq_true hge, decide_eq_true hle⟩)
    · simp only [hcx, ↓reduceIte]
      exact hσ.2 c

/-- `EA2a` (Left): Flow-sensitive CFG join over-approximates left branch state. -/
theorem ea2a_join_sound_left (σ1 σ2 : EqAbsState) (ρ : Env)
    (h1 : gammaState σ1 ρ) : gammaState (σ1.join σ2) ρ :=
  ⟨fun e he => h1.1 e (List.mem_filter.mp he).1,
   fun c => IntInterval.join_sound_left (σ1.absMap c) (σ2.absMap c) (ρ c) (h1.2 c)⟩

/-- `EA2a` (Right): Flow-sensitive CFG join over-approximates right branch state. -/
theorem ea2a_join_sound_right (σ1 σ2 : EqAbsState) (ρ : Env)
    (h2 : gammaState σ2 ρ) : gammaState (σ1.join σ2) ρ :=
  ⟨fun e he => h2.1 e (List.contains_iff_mem.mp (List.mem_filter.mp he).2),
   fun c => IntInterval.join_sound_right (σ1.absMap c) (σ2.absMap c) (ρ c) (h2.2 c)⟩

/-- `EA2a` (Union): `γ(σ₁) ∪ γ(σ₂) ⊆ γ(σ₁ ⊔ σ₂)`. -/
theorem ea2a_join_union_sound (σ1 σ2 : EqAbsState) (ρ : Env)
    (h : gammaState σ1 ρ ∨ gammaState σ2 ρ) : gammaState (σ1.join σ2) ρ := by
  cases h with
  | inl h1 => exact ea2a_join_sound_left σ1 σ2 ρ h1
  | inr h2 => exact ea2a_join_sound_right σ1 σ2 ρ h2

/-- Flow-sensitive CFG widening over-approximates `γ(σ₁) ∪ γ(σ₂)`. -/
theorem widen_union_sound (σ1 σ2 : EqAbsState) (ρ : Env)
    (h : gammaState σ1 ρ ∨ gammaState σ2 ρ) : gammaState (σ1.widen σ2) ρ := by
  cases h with
  | inl h1 =>
    exact ⟨fun e he => h1.1 e (List.mem_filter.mp he).1,
           fun c => IntInterval.widen_sound_left _ _ _ (h1.2 c)⟩
  | inr h2 =>
    exact ⟨fun e he => h2.1 e (List.contains_iff_mem.mp (List.mem_filter.mp he).2),
           fun c => IntInterval.widen_sound_right _ _ _ (h2.2 c)⟩

/-- `EA2b`: Under `nz(A(x))`, `x ≠ 0` and exact integer cancellation `(x * y) / x = y`
    holds universally (constructive, zero `Classical.choice`). -/
theorem ea2b_guarded_div_mul_sound (σ : EqAbsState) (x y : Nat) (ρ : Env)
    (hσ : gammaState σ ρ) (hnz : (σ.absMap x).nz = true) :
    ρ x ≠ 0 ∧ (ρ x * ρ y) / ρ x = ρ y := by
  have hne : ρ x ≠ 0 := IntInterval.nz_sound (σ.absMap x) (ρ x) hnz (hσ.2 x)
  exact ⟨hne, Int.mul_ediv_cancel_left (ρ y) hne⟩

/-- Directed CFG transition edge with optional branch guard and concrete transfer semantics. -/
structure CFGEdge (Node : Type) where
  src      : Node
  dst      : Node
  guard    : Option BranchGuard
  transfer : Env → Env

/-- Concrete reachability relation over a CFG from `(n0, ρ0)`. -/
inductive ReachableCFG {Node : Type} (edges : List (CFGEdge Node)) (n0 : Node) (ρ0 : Env) :
    Node → Env → Prop where
  | init : ReachableCFG edges n0 ρ0 n0 ρ0
  | step {u v : Node} {ρ : Env} (e : CFGEdge Node) :
      ReachableCFG edges n0 ρ0 u ρ →
      e ∈ edges →
      e.src = u →
      e.dst = v →
      (match e.guard with | none => True | some g => guardHolds ρ g) →
      ReachableCFG edges n0 ρ0 v (e.transfer ρ)

/-- Post-fixpoint soundness condition for an abstract CFG invariant map `inv`. -/
def IsPostFixpoint {Node : Type} (edges : List (CFGEdge Node))
    (inv : Node → EqAbsState) : Prop :=
  ∀ e ∈ edges, ∀ ρ,
    gammaState (inv e.src) ρ →
    (match e.guard with | none => True | some g => guardHolds ρ g) →
    gammaState (inv e.dst) (e.transfer ρ)

/-- Global CFG Post-Fixpoint Inductive Invariance: every concretely reachable `(n, ρ)`
    lies in `γ(inv n)`. -/
theorem cfg_postfixpoint_inductive_sound {Node : Type}
    (edges : List (CFGEdge Node)) (inv : Node → EqAbsState)
    (n0 : Node) (ρ0 : Env) (n : Node) (ρ : Env)
    (hinit : gammaState (inv n0) ρ0)
    (hpf : IsPostFixpoint edges inv)
    (hreach : ReachableCFG edges n0 ρ0 n ρ) :
    gammaState (inv n) ρ := by
  induction hreach with
  | init => exact hinit
  | step e _ he hsrc hdst hg ih =>
    subst hsrc
    subst hdst
    exact hpf e he _ ih hg

/-- `BUG1a` Refutation: Branch-leaked equality `x = y` from a then-branch (`[⟨0, 1⟩]`)
    is refuted on the else-branch (`x = 2, y = 5`, `x - y = -3 ≠ 0`). -/
theorem bug1a_branch_leaked_eq_refutation :
    ∃ ρ : Env,
      gammaState
        { eqs := [], absMap := lookupInterval [(0, IntInterval.ofFinite 2 2), (1, IntInterval.ofFinite 5 5)] }
        ρ ∧
      ρ 0 ≠ ρ 1 := by
  refine ⟨fun c => if c = 0 then 2 else if c = 1 then 5 else 0, ?_, by decide⟩
  constructor
  · intro _ h
    cases h
  · intro c
    cases c with
    | zero => rfl
    | succ c' =>
      cases c' with
      | zero => rfl
      | succ _ => rfl

/-- `BUG1b` Refutation: `0 ∈ γ_int([-2, 3])`, so an unguarded rewrite `(x * y) / x -> y`
    triggers division by zero and fails concrete equality on `x = 0, y = 7`. -/
theorem bug1b_unguarded_div_zero_refutation :
    IntInterval.gammaInt (IntInterval.ofFinite (-2) 3) 0 ∧
    (IntInterval.ofFinite (-2) 3).nz = false ∧
    ((0 : Int) * 7) / 0 ≠ 7 :=
  ⟨rfl, rfl, by decide⟩

end EqAbsCert
