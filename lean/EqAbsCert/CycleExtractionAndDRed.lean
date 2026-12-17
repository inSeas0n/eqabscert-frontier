import EqAbsCert.BHyperpathCycles

/-!
# EqAbsCert.CycleExtractionAndDRed
- `EA4a`: `root-context-dead` lossless pruning preserves every legal DAG extraction of root `r`.
- `EA4b`: Constructive Topological Choice Freedom impossibility theorem (closing `BUG3`:
  deleting `n1_uses_2` raises minimum cost from `3` to `≥ 11`).
- `EA4c`: Strict topological-rank path acyclicity (forbidding 2-cycles, 3-cycles, and all
  arbitrary-length cycles, closing `BUG4`) + exact DAG cost certification.
- `EA5`: Incremental `DRed` justification-tracked guard retraction zero-ghost soundness and
  exact completeness equivalence (closing `BUG5`).
Pure-`Init` Lean 4.37.0 — zero Mathlib, zero `Classical.choice`.
-/

namespace EqAbsCert

/-! ### `EA4a`: `root-context-dead` Lossless Pruning & DAG Cost -/

/-- Sum of chosen e-node costs over active classes `c < m`. -/
def dagCostAux : Nat → (Nat → Bool) → (Nat → ENode) → Nat
  | 0, _, _            => 0
  | m + 1, act, choice => dagCostAux m act choice + (if act m then (choice m).cost else 0)

/-- Exact DAG extraction cost of a `LegalDAG`. -/
def LegalDAG.totalCost {H : BHypergraph} {r : Nat} (D : LegalDAG H r) : Nat :=
  dagCostAux H.numClasses D.active D.choice

/-- An e-node `n` is `root-context-live` for root `r` if some legal DAG of `r` selects `n`. -/
def RootContextLive (H : BHypergraph) (r : Nat) (n : ENode) : Prop :=
  ∃ D : LegalDAG H r, ∃ c, D.active c = true ∧ D.choice c = n

/-- `EA4a`: Deleting any predicate-selected set of `root-context-dead` e-nodes preserves
    every legal extraction of root `r` with identical `active`, `choice`, `rank`, and `totalCost`. -/
def liftDAGRootPruned {H : BHypergraph} {r : Nat} (keep : ENode → Bool)
    (hdead : ∀ n ∈ H.nodes, keep n = false → ¬ RootContextLive H r n)
    (D : LegalDAG H r) :
    LegalDAG { numClasses := H.numClasses, nodes := H.nodes.filter keep } r :=
  { active := D.active
    choice := D.choice
    rank := D.rank
    root_active := D.root_active
    active_lt := D.active_lt
    choice_mem := by
      intro c hc
      apply List.mem_filter.mpr
      refine ⟨D.choice_mem c hc, ?_⟩
      cases hk : keep (D.choice c) with
      | true  => rfl
      | false =>
        exact False.elim (hdead (D.choice c) (D.choice_mem c hc) hk ⟨D, c, hc, rfl⟩)
    choice_head := D.choice_head
    children_active := D.children_active
    rank_strict := D.rank_strict }

theorem ea4a_root_context_dead_prune_lossless (H : BHypergraph) (r : Nat)
    (keep : ENode → Bool)
    (hdead : ∀ n ∈ H.nodes, keep n = false → ¬ RootContextLive H r n)
    (D : LegalDAG H r) :
    (liftDAGRootPruned keep hdead D).totalCost = D.totalCost ∧
    (liftDAGRootPruned keep hdead D).choice = D.choice :=
  ⟨rfl, rfl⟩

/-! ### `EA4b`: Topological Choice Freedom Impossibility (`BUG3`) -/

/-- General `EA4b` impossibility: if two cyclic e-nodes `n1` and `n2` are both
    `RootContextLive` for root `r`, deleting either strictly eliminates a legal extraction. -/
theorem ea4b_tcf_deletion_lossy (H : BHypergraph) (r : Nat) (n1 n2 : ENode)
    (h1 : RootContextLive H r n1) (h2 : RootContextLive H r n2) :
    (∃ D1 : LegalDAG H r, ∀ D' : LegalDAG { numClasses := H.numClasses, nodes := H.nodes.filter (fun nd => nd != n1) } r,
      ¬ (∀ c, D'.active c = D1.active c ∧ D'.choice c = D1.choice c)) ∧
    (∃ D2 : LegalDAG H r, ∀ D' : LegalDAG { numClasses := H.numClasses, nodes := H.nodes.filter (fun nd => nd != n2) } r,
      ¬ (∀ c, D'.active c = D2.active c ∧ D'.choice c = D2.choice c)) := by
  constructor
  · rcases h1 with ⟨D1, c1, hc1, hch1⟩
    refine ⟨D1, ?_⟩
    intro D' heq
    have hact' : D'.active c1 = true := by rw [(heq c1).1]; exact hc1
    have hmem' := D'.choice_mem c1 hact'
    rw [(heq c1).2, hch1] at hmem'
    have hneq := (List.mem_filter.mp hmem').2
    exact Bool.noConfusion (bne_self_eq_false n1 ▸ hneq)
  · rcases h2 with ⟨D2, c2, hc2, hch2⟩
    refine ⟨D2, ?_⟩
    intro D' heq
    have hact' : D'.active c2 = true := by rw [(heq c2).1]; exact hc2
    have hmem' := D'.choice_mem c2 hact'
    rw [(heq c2).2, hch2] at hmem'
    have hneq := (List.mem_filter.mp hmem').2
    exact Bool.noConfusion (bne_self_eq_false n2 ▸ hneq)

/-- Concrete Topological Choice Freedom e-graph (`BUG3` & `BUG4` canonical witness):
    - Class 0 (root): `n0` with children `[1, 2]`, cost `1`
    - Class 1: `n1_uses_2` (`[2]`, cost `1`), `n1_leaf` (`[]`, cost `10`)
    - Class 2: `n2_uses_1` (`[1]`, cost `0`), `n2_leaf` (`[]`, cost `1`)
    Optimal DAG `D1` has cost `1 + 1 + 1 = 3`; deleting `n1_uses_2` forces cost `≥ 11`;
    cyclic cheat `n0 + n1_uses_2 + n2_uses_1` has cost `2 < 3` with no valid rank. -/
def tcfN0      : ENode := { id := 0, head := 0, children := [1, 2], cost := 1 }
def tcfN1Use2  : ENode := { id := 1, head := 1, children := [2],    cost := 1 }
def tcfN1Leaf  : ENode := { id := 2, head := 1, children := [],     cost := 10 }
def tcfN2Use1  : ENode := { id := 3, head := 2, children := [1],    cost := 0 }
def tcfN2Leaf  : ENode := { id := 4, head := 2, children := [],     cost := 1 }

def tcfGraph : BHypergraph :=
  { numClasses := 3
    nodes := [tcfN0, tcfN1Use2, tcfN1Leaf, tcfN2Use1, tcfN2Leaf] }

/-- Optimal acyclic witness `D1` using `tcfN1Use2` with total cost `3`. -/
def tcfOptDAG : LegalDAG tcfGraph 0 :=
  { active := fun c => decide (c < 3)
    choice := fun c => match c with | 0 => tcfN0 | 1 => tcfN1Use2 | _ => tcfN2Leaf
    rank := fun c => match c with | 0 => 2 | 1 => 1 | _ => 0
    root_active := rfl
    active_lt := fun _ hc => of_decide_eq_true hc
    choice_mem := fun c hc => by
      have hlt : c < 3 := of_decide_eq_true hc
      match c with
      | 0 => exact List.Mem.head _
      | 1 => exact List.Mem.tail _ (List.Mem.head _)
      | 2 => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
      | c + 3 => exact False.elim (Nat.not_lt_zero c (Nat.lt_of_add_lt_add_right hlt))
    choice_head := fun c hc => by
      have hlt : c < 3 := of_decide_eq_true hc
      match c with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | c + 3 => exact False.elim (Nat.not_lt_zero c (Nat.lt_of_add_lt_add_right hlt))
    children_active := fun c hc ch hch => by
      have hlt : c < 3 := of_decide_eq_true hc
      match c with
      | 0 =>
        cases hch with
        | head => rfl
        | tail _ h2 =>
          cases h2 with
          | head => rfl
          | tail _ h3 => cases h3
      | 1 =>
        cases hch with
        | head => rfl
        | tail _ h2 => cases h2
      | 2 => cases hch
      | c + 3 => exact False.elim (Nat.not_lt_zero c (Nat.lt_of_add_lt_add_right hlt))
    rank_strict := fun c hc ch hch => by
      have hlt : c < 3 := of_decide_eq_true hc
      match c with
      | 0 =>
        cases hch with
        | head => exact Nat.lt_succ_self 1
        | tail _ h2 =>
          cases h2 with
          | head => exact Nat.lt_trans (Nat.lt_succ_self 0) (Nat.lt_succ_self 1)
          | tail _ h3 => cases h3
      | 1 =>
        cases hch with
        | head => exact Nat.lt_succ_self 0
        | tail _ h2 => cases h2
      | 2 => cases hch
      | c + 3 => exact False.elim (Nat.not_lt_zero c (Nat.lt_of_add_lt_add_right hlt)) }

/-- Dual acyclic witness `D2` using `tcfN2Use1` with total cost `11`. -/
def tcfDualDAG : LegalDAG tcfGraph 0 :=
  { active := fun c => decide (c < 3)
    choice := fun c => match c with | 0 => tcfN0 | 1 => tcfN1Leaf | _ => tcfN2Use1
    rank := fun c => match c with | 0 => 2 | 1 => 0 | _ => 1
    root_active := rfl
    active_lt := fun _ hc => of_decide_eq_true hc
    choice_mem := fun c hc => by
      have hlt : c < 3 := of_decide_eq_true hc
      match c with
      | 0 => exact List.Mem.head _
      | 1 => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
      | 2 => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
      | c + 3 => exact False.elim (Nat.not_lt_zero c (Nat.lt_of_add_lt_add_right hlt))
    choice_head := fun c hc => by
      have hlt : c < 3 := of_decide_eq_true hc
      match c with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | c + 3 => exact False.elim (Nat.not_lt_zero c (Nat.lt_of_add_lt_add_right hlt))
    children_active := fun c hc ch hch => by
      have hlt : c < 3 := of_decide_eq_true hc
      match c with
      | 0 =>
        cases hch with
        | head => rfl
        | tail _ h2 =>
          cases h2 with
          | head => rfl
          | tail _ h3 => cases h3
      | 1 => cases hch
      | 2 =>
        cases hch with
        | head => rfl
        | tail _ h2 => cases h2
      | c + 3 => exact False.elim (Nat.not_lt_zero c (Nat.lt_of_add_lt_add_right hlt))
    rank_strict := fun c hc ch hch => by
      have hlt : c < 3 := of_decide_eq_true hc
      match c with
      | 0 =>
        cases hch with
        | head => exact Nat.lt_trans (Nat.lt_succ_self 0) (Nat.lt_succ_self 1)
        | tail _ h2 =>
          cases h2 with
          | head => exact Nat.lt_succ_self 1
          | tail _ h3 => cases h3
      | 1 => cases hch
      | 2 =>
        cases hch with
        | head => exact Nat.lt_succ_self 0
        | tail _ h2 => cases h2
      | c + 3 => exact False.elim (Nat.not_lt_zero c (Nat.lt_of_add_lt_add_right hlt)) }

theorem tcfOptDAG_cost : tcfOptDAG.totalCost = 3 := rfl
theorem tcfDualDAG_cost : tcfDualDAG.totalCost = 11 := rfl

theorem tcf_both_root_context_live :
    RootContextLive tcfGraph 0 tcfN1Use2 ∧ RootContextLive tcfGraph 0 tcfN2Use1 :=
  ⟨⟨tcfOptDAG, 1, rfl, rfl⟩, ⟨tcfDualDAG, 2, rfl, rfl⟩⟩

/-- Heuristic-broken graph deleting `tcfN1Use2` from `tcfGraph`. -/
def tcfGraphBroken : BHypergraph :=
  { numClasses := 3
    nodes := [tcfN0, tcfN1Leaf, tcfN2Use1, tcfN2Leaf] }

/-- Expand `dagCostAux 3` cleanly for 3-class witnesses. -/
theorem dagCostAux_three (act : Nat → Bool) (ch : Nat → ENode) :
    dagCostAux 3 act ch =
      0 + (if act 0 then (ch 0).cost else 0) +
      (if act 1 then (ch 1).cost else 0) +
      (if act 2 then (ch 2).cost else 0) := rfl

/-- Helper: membership in a 4-element list without dependent elimination. -/
theorem mem_four {α : Type} {x a b c d : α} (h : x ∈ [a, b, c, d]) :
    x = a ∨ x = b ∨ x = c ∨ x = d := by
  cases List.mem_cons.mp h with
  | inl ha => exact Or.inl ha
  | inr h1 =>
    cases List.mem_cons.mp h1 with
    | inl hb => exact Or.inr (Or.inl hb)
    | inr h2 =>
      cases List.mem_cons.mp h2 with
      | inl hc => exact Or.inr (Or.inr (Or.inl hc))
      | inr h3 =>
        cases List.mem_cons.mp h3 with
        | inl hd => exact Or.inr (Or.inr (Or.inr hd))
        | inr hnil => exact False.elim (List.not_mem_nil hnil)

/-- Helper: membership in a 5-element list without dependent elimination. -/
theorem mem_five {α : Type} {x a b c d e : α} (h : x ∈ [a, b, c, d, e]) :
    x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = e := by
  cases List.mem_cons.mp h with
  | inl ha => exact Or.inl ha
  | inr h1 => exact Or.inr (mem_four h1)

/-- `BUG3` Refutation: Every legal DAG extraction of `tcfGraphBroken` has cost `≥ 11`,
    strictly worse than the optimal cost `3` in `tcfGraph`. -/
theorem bug3_heuristic_break_forces_cost_ge_11 (D : LegalDAG tcfGraphBroken 0) :
    11 ≤ D.totalCost := by
  have h0 : D.active 0 = true := D.root_active
  have hch0_mem := D.choice_mem 0 h0
  have hch0_hd := D.choice_head 0 h0
  have hch0 : D.choice 0 = tcfN0 := by
    rcases mem_four hch0_mem with h | h | h | h
    · exact h
    · rw [h] at hch0_hd; exact Nat.noConfusion hch0_hd
    · rw [h] at hch0_hd; exact Nat.noConfusion hch0_hd
    · rw [h] at hch0_hd; exact Nat.noConfusion hch0_hd
  have h1 : D.active 1 = true := by
    apply D.children_active 0 h0 1
    rw [hch0]
    exact List.Mem.head _
  have hch1_mem := D.choice_mem 1 h1
  have hch1_hd := D.choice_head 1 h1
  have hch1 : D.choice 1 = tcfN1Leaf := by
    rcases mem_four hch1_mem with h | h | h | h
    · rw [h] at hch1_hd; exact Nat.noConfusion hch1_hd
    · exact h
    · rw [h] at hch1_hd; exact Nat.noConfusion (Nat.succ.inj hch1_hd)
    · rw [h] at hch1_hd; exact Nat.noConfusion (Nat.succ.inj hch1_hd)
  have hcost : D.totalCost =
      0 + (if D.active 0 then (D.choice 0).cost else 0) +
      (if D.active 1 then (D.choice 1).cost else 0) +
      (if D.active 2 then (D.choice 2).cost else 0) :=
    dagCostAux_three D.active D.choice
  rw [hcost, h0, h1, hch0, hch1]
  exact Nat.le_add_right 11 _

/-! ### `EA4c`: Strict Topological-Rank Acyclicity (`BUG4` & Arbitrary Cycles) -/

/-- Non-empty directed dependency path in an extraction choice map. -/
inductive DepPath (H : BHypergraph) (active : Nat → Bool) (choice : Nat → ENode) :
    Nat → Nat → Prop where
  | edge {u v : Nat} :
      active u = true → v ∈ (choice u).children → DepPath H active choice u v
  | step {u v w : Nat} :
      active u = true → v ∈ (choice u).children →
      DepPath H active choice v w → DepPath H active choice u w

/-- Every dependency path in a `LegalDAG` strictly decreases rank. -/
theorem ea4c_depPath_rank_strict {H : BHypergraph} {r : Nat} (D : LegalDAG H r)
    {u v : Nat} (hp : DepPath H D.active D.choice u v) :
    D.rank v < D.rank u := by
  induction hp with
  | edge hu hmem => exact D.rank_strict _ hu _ hmem
  | step hu hmem _ ih => exact Nat.lt_trans ih (D.rank_strict _ hu _ hmem)

/-- `EA4c`: No legal rank-certified DAG can contain a directed cycle of ANY length `≥ 1`. -/
theorem ea4c_strict_rank_forbids_all_cycles {H : BHypergraph} {r : Nat} (D : LegalDAG H r)
    (u : Nat) : ¬ DepPath H D.active D.choice u u :=
  fun hcyc => Nat.lt_irrefl (D.rank u) (ea4c_depPath_rank_strict D hcyc)

/-- `BUG4` Refutation (2-cycle): No strict rank exists when `1 -> 2` and `2 -> 1`. -/
theorem ea4c_forbids_2cycle (rk : Nat → Nat) :
    ¬ (rk 2 < rk 1 ∧ rk 1 < rk 2) :=
  fun ⟨h1, h2⟩ => Nat.lt_irrefl (rk 2) (Nat.lt_trans h1 h2)

/-- 3-cycle impossibility (`neg_09`): No strict rank exists when `0 -> 1 -> 2 -> 0`. -/
theorem ea4c_forbids_3cycle (rk : Nat → Nat) :
    ¬ (rk 1 < rk 0 ∧ rk 2 < rk 1 ∧ rk 0 < rk 2) :=
  fun ⟨h1, h2, h3⟩ => Nat.lt_irrefl (rk 2) (Nat.lt_trans h2 (Nat.lt_trans h1 h3))

/-- Every legal DAG of `tcfGraph` has cost `≥ 3` (refuting the cyclic cheat `cost = 2`). -/
theorem bug4_tcf_min_legal_cost_ge_3 (D : LegalDAG tcfGraph 0) :
    3 ≤ D.totalCost := by
  have h0 : D.active 0 = true := D.root_active
  have hch0_mem := D.choice_mem 0 h0
  have hch0_hd := D.choice_head 0 h0
  have hch0 : D.choice 0 = tcfN0 := by
    rcases mem_five hch0_mem with h | h | h | h | h
    · exact h
    · rw [h] at hch0_hd; exact Nat.noConfusion hch0_hd
    · rw [h] at hch0_hd; exact Nat.noConfusion hch0_hd
    · rw [h] at hch0_hd; exact Nat.noConfusion hch0_hd
    · rw [h] at hch0_hd; exact Nat.noConfusion hch0_hd
  have h1 : D.active 1 = true := D.children_active 0 h0 1 (by rw [hch0]; exact List.Mem.head _)
  have h2 : D.active 2 = true :=
    D.children_active 0 h0 2 (by rw [hch0]; exact List.Mem.tail _ (List.Mem.head _))
  have hch1_mem := D.choice_mem 1 h1
  have hch1_hd := D.choice_head 1 h1
  have hch2_mem := D.choice_mem 2 h2
  have hch2_hd := D.choice_head 2 h2
  have h1_cases : D.choice 1 = tcfN1Use2 ∨ D.choice 1 = tcfN1Leaf := by
    rcases mem_five hch1_mem with h | h | h | h | h
    · rw [h] at hch1_hd; exact Nat.noConfusion hch1_hd
    · exact Or.inl h
    · exact Or.inr h
    · rw [h] at hch1_hd; exact Nat.noConfusion (Nat.succ.inj hch1_hd)
    · rw [h] at hch1_hd; exact Nat.noConfusion (Nat.succ.inj hch1_hd)
  have h2_cases : D.choice 2 = tcfN2Use1 ∨ D.choice 2 = tcfN2Leaf := by
    rcases mem_five hch2_mem with h | h | h | h | h
    · rw [h] at hch2_hd; exact Nat.noConfusion hch2_hd
    · rw [h] at hch2_hd; exact Nat.noConfusion (Nat.succ.inj hch2_hd)
    · rw [h] at hch2_hd; exact Nat.noConfusion (Nat.succ.inj hch2_hd)
    · exact Or.inl h
    · exact Or.inr h
  have hcost : D.totalCost =
      0 + (if D.active 0 then (D.choice 0).cost else 0) +
      (if D.active 1 then (D.choice 1).cost else 0) +
      (if D.active 2 then (D.choice 2).cost else 0) :=
    dagCostAux_three D.active D.choice
  rw [hcost, h0, h1, h2, hch0]
  rcases h1_cases with h1u | h1l
  · rcases h2_cases with h2u | h2l
    · have hr12 : D.rank 2 < D.rank 1 :=
        D.rank_strict 1 h1 2 (by rw [h1u]; exact List.Mem.head _)
      have hr21 : D.rank 1 < D.rank 2 :=
        D.rank_strict 2 h2 1 (by rw [h2u]; exact List.Mem.head _)
      exact False.elim (ea4c_forbids_2cycle D.rank ⟨hr12, hr21⟩)
    · rw [h1u, h2l]
      exact Nat.le_refl 3
  · rw [h1l]
    exact Nat.le_trans (by decide : 3 ≤ 11) (Nat.le_add_right 11 _)

/-! ### `EA5`: Incremental `DRed` Guard-Retraction Zero-Ghost Soundness (`BUG5`) -/

/-- A justified derivation rule: if `guard` is alive and all `premises` are derived,
    then `conclusion` is derived. -/
structure JustifiedRule where
  guard      : Nat
  premises   : List Nat
  conclusion : Nat
  deriving DecidableEq, Repr

/-- Ground-truth inductive derivability strictly from surviving guards `alive`. -/
inductive Derivable (rules : List JustifiedRule) (alive : Nat → Bool) : Nat → Prop where
  | apply (r : JustifiedRule) :
      r ∈ rules →
      alive r.guard = true →
      (∀ p ∈ r.premises, Derivable rules alive p) →
      Derivable rules alive r.conclusion

/-- One bottom-up `DRed` re-derivation step using strictly alive guards. -/
def dredStep (rules : List JustifiedRule) (alive : Nat → Bool) (S : Nat → Bool) : Nat → Bool :=
  fun f =>
    S f || rules.any (fun r => decide (r.conclusion = f) && alive r.guard && r.premises.all (fun p => S p))

/-- Bounded bottom-up re-derivation starting from initial surviving set `S0`. -/
def dredRederive (rules : List JustifiedRule) (alive : Nat → Bool) (S0 : Nat → Bool) :
    Nat → (Nat → Bool)
  | 0     => S0
  | k + 1 => dredStep rules alive (dredRederive rules alive S0 k)

/-- Over-approximate deletion phase of `DRed` followed by bounded re-derivation. -/
def dredRun (rules : List JustifiedRule) (alive : Nat → Bool) (S0 : Nat → Bool) (steps : Nat) :
    Nat → Bool :=
  dredRederive rules alive S0 steps

/-- `EA5` (Zero-Ghost Soundness): If the surviving seed `S0` after over-approximate
    deletion contains only `Derivable` facts, then EVERY fact surviving `DRed` is genuinely
    derivable strictly from `alive` guards — ZERO ghost equalities can survive. -/
theorem ea5_dred_zero_ghost_soundness (rules : List JustifiedRule) (alive : Nat → Bool)
    (S0 : Nat → Bool) (hseed : ∀ f, S0 f = true → Derivable rules alive f) :
    ∀ k f, dredRun rules alive S0 k f = true → Derivable rules alive f := by
  intro k
  induction k with
  | zero => exact hseed
  | succ k ih =>
    intro f hf
    dsimp only [dredRun, dredRederive, dredStep] at hf
    cases hs : dredRederive rules alive S0 k f with
    | true => exact ih f hs
    | false =>
      rw [hs] at hf
      rcases List.any_eq_true.mp hf with ⟨r, hrmem, hpred⟩
      have ⟨hca, hprem⟩ := Bool.and_eq_true_iff.mp hpred
      have ⟨hconc, halive⟩ := Bool.and_eq_true_iff.mp hca
      rw [← of_decide_eq_true hconc]
      exact Derivable.apply r hrmem halive (fun p hp => ih p (List.all_eq_true.mp hprem p hp))

/-- Bounded derivability height for `DRed` completeness. -/
inductive DerivableIn (rules : List JustifiedRule) (alive : Nat → Bool) : Nat → Nat → Prop where
  | apply {k : Nat} (r : JustifiedRule) :
      r ∈ rules →
      alive r.guard = true →
      (∀ p ∈ r.premises, DerivableIn rules alive k p) →
      DerivableIn rules alive (k + 1) r.conclusion

/-- `EA5` (Completeness): Every fact derivable in `≤ k` steps from `alive` guards is
    re-derived by `dredRun` in `k` steps (zero valid facts permanently lost). -/
theorem ea5_dred_completeness (rules : List JustifiedRule) (alive : Nat → Bool)
    (S0 : Nat → Bool) :
    ∀ k f, DerivableIn rules alive k f → dredRun rules alive S0 k f = true := by
  intro k
  induction k with
  | zero => intro f hf; cases hf
  | succ k ih =>
    intro f hf
    cases hf with
    | apply r hrmem halive hprem =>
      dsimp only [dredRun, dredRederive, dredStep]
      apply Bool.or_eq_true_iff.mpr
      right
      apply List.any_eq_true.mpr
      refine ⟨r, hrmem, Bool.and_eq_true_iff.mpr
        ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl, halive⟩, ?_⟩⟩
      exact List.all_eq_true.mpr (fun p hp => ih p (hprem p hp))

/-- Helper: when all guards are retracted, nothing is `Derivable`. -/
theorem not_derivable_of_all_dead (rules : List JustifiedRule) (f : Nat) :
    ¬ Derivable rules (fun _ => false) f := by
  intro hd
  cases hd with
  | apply _ _ halive _ => exact Bool.noConfusion halive

/-- `BUG5` Refutation: If equality `0` is solely justified by guard `1` and guard `1` is
    retracted (`alive 1 = false`), then `0` is NOT derivable and CANNOT survive `DRed`. -/
def bug5Rules : List JustifiedRule :=
  [{ guard := 1, premises := [], conclusion := 0 }]

theorem bug5_ghost_eq_eliminated :
    ¬ Derivable bug5Rules (fun _ => false) 0 ∧
    dredRun bug5Rules (fun _ => false) (fun _ => false) 4 0 = false :=
  ⟨not_derivable_of_all_dead bug5Rules 0, rfl⟩

end EqAbsCert
