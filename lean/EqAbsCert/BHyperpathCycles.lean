/-!
# EqAbsCert.BHyperpathCycles
Directed B-hypergraph formalization of cyclic e-graphs (`arXiv:2612.04180`):
- Constructive bounded bottom-up B-reachability fixpoint `bReachWithout` in `H \ {c}`
- Finite fixpoint stabilization theorem (constructive, `0 Classical.choice`)
- Minimum-discovery-tier witness DAG builder
- Exact bi-directional `local-dead` IFF theorem (`EA3a` sufficiency + `EA3b` necessity)
- Lossless `local-dead` pruning bijection for every root `r`
- Concrete refutation of `BUG2` (mutual cycle `0 <-> 1` and self-loop `0 -> f(0)`)
Pure-`Init` Lean 4.37.0 — zero Mathlib, zero `Classical.choice`.
-/

namespace EqAbsCert

/-- An e-node in a directed B-hypergraph e-graph. -/
structure ENode where
  id       : Nat
  head     : Nat
  children : List Nat
  cost     : Nat
  deriving DecidableEq, Repr

/-- A directed B-hypergraph e-graph with classes `{0, ..., numClasses - 1}`. -/
structure BHypergraph where
  numClasses : Nat
  nodes      : List ENode
  deriving DecidableEq, Repr

/-- A legal acyclic DAG extraction rooted at `root`, certified by a strict topological rank. -/
structure LegalDAG (H : BHypergraph) (root : Nat) where
  active          : Nat → Bool
  choice          : Nat → ENode
  rank            : Nat → Nat
  root_active     : active root = true
  active_lt       : ∀ c, active c = true → c < H.numClasses
  choice_mem      : ∀ c, active c = true → choice c ∈ H.nodes
  choice_head     : ∀ c, active c = true → (choice c).head = c
  children_active : ∀ c, active c = true → ∀ ch ∈ (choice c).children, active ch = true
  rank_strict     : ∀ c, active c = true → ∀ ch ∈ (choice c).children, rank ch < rank c

/-- An e-node `n` is `local-live` if it participates as the root choice in some legal DAG
    extraction of its head class `n.head`. -/
def LocalLive (H : BHypergraph) (n : ENode) : Prop :=
  ∃ D : LegalDAG H n.head, D.choice n.head = n

/-- One bottom-up B-hypergraph reachability step in `H \ {forbid}`. -/
def bReachStep (H : BHypergraph) (forbid : Nat) (R : Nat → Bool) : Nat → Bool :=
  fun u =>
    R u ||
      (decide (u ≠ forbid ∧ u < H.numClasses) &&
        H.nodes.any (fun nd => decide (nd.head = u) && nd.children.all (fun ch => R ch)))

/-- `k`-step bounded bottom-up B-reachability in `H \ {forbid}`. -/
def bReachIter (H : BHypergraph) (forbid : Nat) : Nat → (Nat → Bool)
  | 0     => fun _ => false
  | k + 1 => bReachStep H forbid (bReachIter H forbid k)

/-- Least fixpoint of bottom-up B-reachability in `H \ {forbid}`. -/
def bReachWithout (H : BHypergraph) (forbid : Nat) : Nat → Bool :=
  bReachIter H forbid H.numClasses

/-- Computable polynomial-time `local-live` classifier (`EA3`). -/
def isLocalLiveBool (H : BHypergraph) (n : ENode) : Bool :=
  decide (n.head < H.numClasses) &&
    n.children.all (fun ch => bReachWithout H n.head ch)

/-- Lossless `local-dead` pruning filter. -/
def pruneLocalDead (H : BHypergraph) : BHypergraph :=
  { numClasses := H.numClasses, nodes := H.nodes.filter (isLocalLiveBool H) }

/-! ### Monotonicity & Constructive Finite Fixpoint Stabilization -/

theorem bReachStep_le (H : BHypergraph) (forbid : Nat) (R : Nat → Bool) (u : Nat)
    (h : R u = true) : bReachStep H forbid R u = true := by
  dsimp only [bReachStep]
  rw [h]
  rfl

theorem bReachStep_mono (H : BHypergraph) (forbid : Nat) (R1 R2 : Nat → Bool)
    (hmono : ∀ u, R1 u = true → R2 u = true) (u : Nat)
    (h1 : bReachStep H forbid R1 u = true) :
    bReachStep H forbid R2 u = true := by
  dsimp only [bReachStep] at h1 ⊢
  cases hr : R1 u with
  | true =>
    rw [hmono u hr]
    rfl
  | false =>
    rw [hr] at h1
    have h1' := Bool.and_eq_true_iff.mp h1
    cases hr2 : R2 u with
    | true => rfl
    | false =>
      apply Bool.and_eq_true_iff.mpr
      refine ⟨h1'.1, ?_⟩
      rcases List.any_eq_true.mp h1'.2 with ⟨nd, hndmem, hndpred⟩
      have ⟨hhead, hall⟩ := Bool.and_eq_true_iff.mp hndpred
      apply List.any_eq_true.mpr
      refine ⟨nd, hndmem, Bool.and_eq_true_iff.mpr ⟨hhead, ?_⟩⟩
      exact List.all_eq_true.mpr (fun ch hch => hmono ch (List.all_eq_true.mp hall ch hch))

theorem bReachStep_congr (H : BHypergraph) (forbid : Nat) (R1 R2 : Nat → Bool)
    (heq : ∀ u, R1 u = R2 u) (u : Nat) :
    bReachStep H forbid R1 u = bReachStep H forbid R2 u := by
  cases h1 : bReachStep H forbid R1 u with
  | true =>
    exact (bReachStep_mono H forbid R1 R2 (fun x hx => (heq x).symm ▸ hx) u h1).symm
  | false =>
    cases h2 : bReachStep H forbid R2 u with
    | false => rfl
    | true =>
      have h1' := bReachStep_mono H forbid R2 R1 (fun x hx => (heq x) ▸ hx) u h2
      rw [h1] at h1'
      exact Bool.noConfusion h1'

theorem bReachIter_lt (H : BHypergraph) (forbid : Nat) :
    ∀ k u, bReachIter H forbid k u = true → u < H.numClasses ∧ u ≠ forbid
  | 0, _, h => Bool.noConfusion h
  | k + 1, u, h => by
    dsimp only [bReachIter, bReachStep] at h
    cases hr : bReachIter H forbid k u with
    | true => exact bReachIter_lt H forbid k u hr
    | false =>
      rw [hr] at h
      have hdec := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
      exact ⟨hdec.2, hdec.1⟩

theorem bReachIter_mono_succ (H : BHypergraph) (forbid : Nat) (k u : Nat)
    (h : bReachIter H forbid k u = true) :
    bReachIter H forbid (k + 1) u = true :=
  bReachStep_le H forbid (bReachIter H forbid k) u h

theorem bReachIter_mono (H : BHypergraph) (forbid : Nat) {k1 k2 : Nat} (hle : k1 ≤ k2) (u : Nat)
    (h : bReachIter H forbid k1 u = true) :
    bReachIter H forbid k2 u = true := by
  induction hle with
  | refl => exact h
  | step _ ih => exact bReachIter_mono_succ H forbid _ u ih

/-- Count of indices `u < m` where `R u = true`. -/
def countTrue : Nat → (Nat → Bool) → Nat
  | 0, _     => 0
  | m + 1, R => countTrue m R + (if R m then 1 else 0)

/-- Decidable check that `R1` and `R2` agree on all `u < m`. -/
def allEqBelow : Nat → (Nat → Bool) → (Nat → Bool) → Bool
  | 0, _, _       => true
  | m + 1, R1, R2 => allEqBelow m R1 R2 && (R1 m == R2 m)

theorem countTrue_le (m : Nat) (R : Nat → Bool) : countTrue m R ≤ m := by
  induction m with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
    dsimp only [countTrue]
    cases R m with
    | false => exact Nat.le_succ_of_le ih
    | true  => exact Nat.add_le_add_right ih 1

theorem countTrue_mono (m : Nat) (R1 R2 : Nat → Bool)
    (h : ∀ u, u < m → R1 u = true → R2 u = true) :
    countTrue m R1 ≤ countTrue m R2 := by
  induction m with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
    dsimp only [countTrue]
    have ih' := ih (fun u hu => h u (Nat.lt_succ_of_lt hu))
    cases h1 : R1 m with
    | false =>
      cases R2 m with
      | false => exact ih'
      | true  => exact Nat.le_succ_of_le ih'
    | true =>
      have h2 : R2 m = true := h m (Nat.lt_succ_self m) h1
      rw [h2]
      exact Nat.add_le_add_right ih' 1

theorem allEqBelow_true_iff (m : Nat) (R1 R2 : Nat → Bool) :
    allEqBelow m R1 R2 = true → ∀ u, u < m → R1 u = R2 u := by
  induction m with
  | zero => intro _ u hu; exact False.elim (Nat.not_lt_zero u hu)
  | succ m ih =>
    intro h u hu
    have ⟨hprev, hm⟩ := Bool.and_eq_true_iff.mp h
    by_cases hum : u < m
    · exact ih hprev u hum
    · have hueq : u = m := Nat.le_antisymm (Nat.le_of_lt_succ hu) (Nat.le_of_not_lt hum)
      subst hueq
      exact beq_iff_eq.mp hm

theorem countTrue_strict_of_not_allEq (m : Nat) (R1 R2 : Nat → Bool)
    (hmono : ∀ u, u < m → R1 u = true → R2 u = true)
    (hneq : allEqBelow m R1 R2 = false) :
    countTrue m R1 + 1 ≤ countTrue m R2 := by
  induction m with
  | zero => exact Bool.noConfusion hneq
  | succ m ih =>
    dsimp only [allEqBelow] at hneq
    cases hall : allEqBelow m R1 R2 with
    | false =>
      have hstrict := ih (fun u hu => hmono u (Nat.lt_succ_of_lt hu)) hall
      dsimp only [countTrue]
      cases h1 : R1 m with
      | false =>
        cases R2 m with
        | false => exact hstrict
        | true  => exact Nat.le_succ_of_le hstrict
      | true =>
        have h2 : R2 m = true := hmono m (Nat.lt_succ_self m) h1
        rw [h2]
        exact Nat.add_le_add_right hstrict 1
    | true =>
      rw [hall] at hneq
      have hne : R1 m ≠ R2 m := beq_eq_false_iff_ne.mp hneq
      have hle := countTrue_mono m R1 R2 (fun u hu => hmono u (Nat.lt_succ_of_lt hu))
      dsimp only [countTrue]
      cases h1 : R1 m with
      | true =>
        have h2 : R2 m = true := hmono m (Nat.lt_succ_self m) h1
        rw [h1, h2] at hne
        exact False.elim (hne rfl)
      | false =>
        cases h2 : R2 m with
        | false =>
          rw [h1, h2] at hne
          exact False.elim (hne rfl)
        | true =>
          exact Nat.add_le_add_right hle 1

theorem bReachIter_eq_of_allEqBelow (H : BHypergraph) (forbid k : Nat)
    (h : allEqBelow H.numClasses (bReachIter H forbid k) (bReachIter H forbid (k + 1)) = true) :
    ∀ u, bReachIter H forbid (k + 1) u = bReachIter H forbid k u := by
  intro u
  by_cases hlt : u < H.numClasses
  · exact (allEqBelow_true_iff H.numClasses _ _ h u hlt).symm
  · cases h1 : bReachIter H forbid (k + 1) u with
    | true =>
      exact False.elim (hlt (bReachIter_lt H forbid (k + 1) u h1).1)
    | false =>
      cases h0 : bReachIter H forbid k u with
      | true =>
        exact False.elim (hlt (bReachIter_lt H forbid k u h0).1)
      | false => rfl

theorem bReachIter_progress_or_stable (H : BHypergraph) (forbid : Nat) :
    ∀ n, (∀ u, bReachIter H forbid (n + 1) u = bReachIter H forbid n u) ∨
         n ≤ countTrue H.numClasses (bReachIter H forbid n)
  | 0 => Or.inr (Nat.zero_le _)
  | n + 1 => by
    cases bReachIter_progress_or_stable H forbid n with
    | inl hstab =>
      left
      intro u
      exact bReachStep_congr H forbid _ _ hstab u
    | inr hcnt =>
      cases hall : allEqBelow H.numClasses (bReachIter H forbid n) (bReachIter H forbid (n + 1)) with
      | true =>
        left
        have heq := bReachIter_eq_of_allEqBelow H forbid n hall
        intro u
        exact bReachStep_congr H forbid _ _ heq u
      | false =>
        right
        have hstrict := countTrue_strict_of_not_allEq H.numClasses
          (bReachIter H forbid n) (bReachIter H forbid (n + 1))
          (fun u _ hu => bReachIter_mono_succ H forbid n u hu) hall
        exact Nat.le_trans (Nat.add_le_add_right hcnt 1) hstrict

/-- Constructive finite fixpoint theorem: `bReachIter` stabilizes at step `H.numClasses`. -/
theorem bReachIter_stabilizes (H : BHypergraph) (forbid : Nat) :
    ∀ u, bReachIter H forbid (H.numClasses + 1) u = bReachIter H forbid H.numClasses u := by
  cases bReachIter_progress_or_stable H forbid H.numClasses with
  | inl hstab => exact hstab
  | inr hcnt =>
    cases hall : allEqBelow H.numClasses
        (bReachIter H forbid H.numClasses)
        (bReachIter H forbid (H.numClasses + 1)) with
    | true => exact bReachIter_eq_of_allEqBelow H forbid H.numClasses hall
    | false =>
      have hstrict := countTrue_strict_of_not_allEq H.numClasses
        (bReachIter H forbid H.numClasses)
        (bReachIter H forbid (H.numClasses + 1))
        (fun u _ hu => bReachIter_mono_succ H forbid H.numClasses u hu) hall
      have hbound := countTrue_le H.numClasses (bReachIter H forbid (H.numClasses + 1))
      have hbad : H.numClasses + 1 ≤ H.numClasses :=
        Nat.le_trans (Nat.add_le_add_right hcnt 1) (Nat.le_trans hstrict hbound)
      exact False.elim (Nat.not_succ_le_self H.numClasses hbad)

/-- Exact least-fixpoint capture: any `k`-step reachability already holds at `H.numClasses`. -/
theorem bReachIter_le_fixpoint (H : BHypergraph) (forbid : Nat) :
    ∀ k u, bReachIter H forbid k u = true → bReachWithout H forbid u = true := by
  have hge : ∀ d u, bReachIter H forbid (H.numClasses + d) u = bReachWithout H forbid u := by
    intro d
    induction d with
    | zero => intro _; rfl
    | succ d ih =>
      intro u
      have hstep : bReachIter H forbid (H.numClasses + d + 1) u =
                   bReachStep H forbid (bReachIter H forbid (H.numClasses + d)) u := rfl
      rw [← Nat.add_assoc, hstep, bReachStep_congr H forbid _ _ ih u]
      exact bReachIter_stabilizes H forbid u
  intro k u hk
  by_cases hle : k ≤ H.numClasses
  · exact bReachIter_mono H forbid hle u hk
  · have hge_k : H.numClasses ≤ k := Nat.le_of_lt (Nat.lt_of_not_le hle)
    have hsum : H.numClasses + (k - H.numClasses) = k := Nat.add_sub_cancel' hge_k
    rw [← hge (k - H.numClasses) u, hsum]
    exact hk

/-! ### `EA3b` (Necessity): Any `LocalLive` E-Node Passes Bottom-Up B-Reachability -/

theorem legalDAG_below_rank_bReach (H : BHypergraph) {root : Nat}
    (D : LegalDAG H root) :
    ∀ r u, D.active u = true → D.rank u < D.rank root → D.rank u ≤ r →
      bReachIter H root (r + 1) u = true := by
  intro r
  induction r with
  | zero =>
    intro u hact hlt hle
    have hne : u ≠ root := fun heq => Nat.lt_irrefl (D.rank root) (heq ▸ hlt)
    have hult : u < H.numClasses := D.active_lt u hact
    have hall : (D.choice u).children.all (fun ch => bReachIter H root 0 ch) = true := by
      apply List.all_eq_true.mpr
      intro ch hch
      have hch_rk : D.rank ch < 0 := Nat.lt_of_lt_of_le (D.rank_strict u hact ch hch) hle
      exact False.elim (Nat.not_lt_zero _ hch_rk)
    dsimp only [bReachIter, bReachStep]
    apply Bool.or_eq_true_iff.mpr
    right
    apply Bool.and_eq_true_iff.mpr
    refine ⟨decide_eq_true ⟨hne, hult⟩, ?_⟩
    apply List.any_eq_true.mpr
    exact ⟨D.choice u, D.choice_mem u hact,
           Bool.and_eq_true_iff.mpr ⟨decide_eq_true (D.choice_head u hact), hall⟩⟩
  | succ r ih =>
    intro u hact hlt hle
    have hne : u ≠ root := fun heq => Nat.lt_irrefl (D.rank root) (heq ▸ hlt)
    have hult : u < H.numClasses := D.active_lt u hact
    have hall : (D.choice u).children.all (fun ch => bReachIter H root (r + 1) ch) = true := by
      apply List.all_eq_true.mpr
      intro ch hch
      have hch_act : D.active ch = true := D.children_active u hact ch hch
      have hch_rk : D.rank ch < D.rank u := D.rank_strict u hact ch hch
      have hch_le : D.rank ch ≤ r := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hch_rk hle)
      exact ih ch hch_act (Nat.lt_trans hch_rk hlt) hch_le
    dsimp only [bReachIter, bReachStep]
    apply Bool.or_eq_true_iff.mpr
    right
    apply Bool.and_eq_true_iff.mpr
    refine ⟨decide_eq_true ⟨hne, hult⟩, ?_⟩
    apply List.any_eq_true.mpr
    exact ⟨D.choice u, D.choice_mem u hact,
           Bool.and_eq_true_iff.mpr ⟨decide_eq_true (D.choice_head u hact), hall⟩⟩

/-- `EA3b` (Necessity): If `n` is `LocalLive`, then `isLocalLiveBool H n = true`. -/
theorem ea3b_local_live_imp_bReach (H : BHypergraph) (n : ENode)
    (hlive : LocalLive H n) : isLocalLiveBool H n = true := by
  rcases hlive with ⟨D, hch⟩
  dsimp only [isLocalLiveBool]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨decide_eq_true (D.active_lt n.head D.root_active), ?_⟩
  apply List.all_eq_true.mpr
  intro ch hch_mem
  have hmem' : ch ∈ (D.choice n.head).children := by rw [hch]; exact hch_mem
  have hact_ch : D.active ch = true := D.children_active n.head D.root_active ch hmem'
  have hrk_ch : D.rank ch < D.rank n.head := D.rank_strict n.head D.root_active ch hmem'
  have hiter : bReachIter H n.head (D.rank ch + 1) ch = true :=
    legalDAG_below_rank_bReach H D (D.rank ch) ch hact_ch hrk_ch (Nat.le_refl _)
  exact bReachIter_le_fixpoint H n.head (D.rank ch + 1) ch hiter

/-! ### `EA3a` (Sufficiency): Constructive Minimum-Discovery-Tier Witness DAG -/

/-- Find the least index `t ≤ k` where monotone predicate `P t = true`. -/
def findFirstTier (P : Nat → Bool) : Nat → Nat
  | 0     => 0
  | k + 1 =>
      let prev := findFirstTier P k
      if P prev then prev else k + 1

theorem findFirstTier_le (P : Nat → Bool) (k : Nat) : findFirstTier P k ≤ k := by
  induction k with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    dsimp only [findFirstTier]
    cases hp : P (findFirstTier P k) with
    | true  => exact Nat.le_succ_of_le ih
    | false => exact Nat.le_refl (k + 1)

theorem findFirstTier_true (P : Nat → Bool) (k : Nat) (h : P k = true) :
    P (findFirstTier P k) = true := by
  induction k with
  | zero => exact h
  | succ k _ =>
    dsimp only [findFirstTier]
    cases hp : P (findFirstTier P k) with
    | true  => exact hp
    | false => exact h

theorem findFirstTier_minimal (P : Nat → Bool)
    (hmono : ∀ a b, a ≤ b → P a = true → P b = true) (k : Nat) :
    ∀ j, j < findFirstTier P k → P j = false := by
  induction k with
  | zero =>
    intro j hj
    exact False.elim (Nat.not_lt_zero j hj)
  | succ k ih =>
    intro j hj
    dsimp only [findFirstTier] at hj
    cases hp : P (findFirstTier P k) with
    | true =>
      rw [hp] at hj
      exact ih j hj
    | false =>
      rw [hp] at hj
      cases hjp : P j with
      | false => rfl
      | true =>
        have hpk : P k = true := hmono j k (Nat.le_of_lt_succ hj) hjp
        have hpt : P (findFirstTier P k) = true := findFirstTier_true P k hpk
        rw [hp] at hpt
        exact Bool.noConfusion hpt

/-- Minimum discovery tier of class `u` in `H \ {forbid}`. -/
def discoveryTier (H : BHypergraph) (forbid u : Nat) : Nat :=
  findFirstTier (fun t => bReachIter H forbid t u) H.numClasses

theorem discoveryTier_le (H : BHypergraph) (forbid u : Nat) :
    discoveryTier H forbid u ≤ H.numClasses :=
  findFirstTier_le _ _

theorem discoveryTier_spec (H : BHypergraph) (forbid u : Nat)
    (hreach : bReachWithout H forbid u = true) :
    1 ≤ discoveryTier H forbid u ∧
    bReachIter H forbid (discoveryTier H forbid u) u = true ∧
    bReachIter H forbid (discoveryTier H forbid u - 1) u = false := by
  have htrue : bReachIter H forbid (discoveryTier H forbid u) u = true :=
    findFirstTier_true (fun t => bReachIter H forbid t u) H.numClasses hreach
  have hpos : 1 ≤ discoveryTier H forbid u := by
    cases ht : discoveryTier H forbid u with
    | zero =>
      rw [ht] at htrue
      exact Bool.noConfusion htrue
    | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
  have hmin : ∀ j, j < discoveryTier H forbid u → bReachIter H forbid j u = false :=
    findFirstTier_minimal (fun t => bReachIter H forbid t u)
      (fun a b hle ha => bReachIter_mono H forbid hle u ha) H.numClasses
  have hlt : discoveryTier H forbid u - 1 < discoveryTier H forbid u :=
    Nat.sub_lt hpos (Nat.succ_pos 0)
  exact ⟨hpos, htrue, hmin (discoveryTier H forbid u - 1) hlt⟩

theorem discoveryTier_le_of_iter (H : BHypergraph) (forbid u t : Nat)
    (ht : bReachIter H forbid t u = true) :
    discoveryTier H forbid u ≤ t := by
  dsimp only [discoveryTier]
  by_cases hle : findFirstTier (fun s => bReachIter H forbid s u) H.numClasses ≤ t
  · exact hle
  · have hlt : t < findFirstTier (fun s => bReachIter H forbid s u) H.numClasses :=
      Nat.lt_of_not_le hle
    have hmin := findFirstTier_minimal (fun s => bReachIter H forbid s u)
      (fun a b hab ha => bReachIter_mono H forbid hab u ha) H.numClasses t hlt
    rw [hmin] at ht
    exact Bool.noConfusion ht

/-- Constructive witness node selection for class `u` at its minimum discovery tier. -/
def witnessNodeOpt (H : BHypergraph) (forbid u : Nat) : Option ENode :=
  let t := discoveryTier H forbid u
  H.nodes.find? (fun nd =>
    decide (nd.head = u) && nd.children.all (fun ch => bReachIter H forbid (t - 1) ch))

theorem witnessNodeOpt_some (H : BHypergraph) (forbid u : Nat)
    (hreach : bReachWithout H forbid u = true) :
    ∃ nd, witnessNodeOpt H forbid u = some nd ∧
      nd ∈ H.nodes ∧
      nd.head = u ∧
      ∀ ch ∈ nd.children, bReachIter H forbid (discoveryTier H forbid u - 1) ch = true := by
  rcases discoveryTier_spec H forbid u hreach with ⟨hpos, htrue, hprev⟩
  have ht_eq : discoveryTier H forbid u = (discoveryTier H forbid u - 1) + 1 :=
    (Nat.sub_add_cancel hpos).symm
  rw [ht_eq] at htrue
  dsimp only [bReachIter, bReachStep] at htrue
  rw [hprev] at htrue
  have hstep := Bool.and_eq_true_iff.mp htrue
  rcases List.any_eq_true.mp hstep.2 with ⟨nd0, hnd0_mem, hnd0_pred⟩
  cases hfind : witnessNodeOpt H forbid u with
  | none =>
    dsimp only [witnessNodeOpt] at hfind
    have hnone := List.find?_eq_none.mp hfind nd0 hnd0_mem
    rw [hnd0_pred] at hnone
    exact False.elim (hnone rfl)
  | some nd =>
    dsimp only [witnessNodeOpt] at hfind
    have hpred0 := List.find?_some hfind
    have hpred := Bool.and_eq_true_iff.mp hpred0
    exact ⟨nd, rfl, List.mem_of_find?_eq_some hfind,
           of_decide_eq_true hpred.1,
           fun ch hch => List.all_eq_true.mp hpred.2 ch hch⟩

/-- Constructive witness DAG builder backing `EA3a`. -/
def buildWitnessDAG (H : BHypergraph) (n : ENode)
    (hmem : n ∈ H.nodes)
    (hlive : isLocalLiveBool H n = true) : LegalDAG H n.head :=
  { active := fun u => decide (u = n.head) || bReachWithout H n.head u
    choice := fun u =>
      if u = n.head then n
      else (witnessNodeOpt H n.head u).getD n
    rank := fun u =>
      if u = n.head then H.numClasses + 1
      else discoveryTier H n.head u
    root_active := by
      rw [decide_eq_true rfl]
      rfl
    active_lt := by
      intro c hc
      cases Bool.or_eq_true_iff.mp hc with
      | inl heq =>
        rw [of_decide_eq_true heq]
        exact of_decide_eq_true (Bool.and_eq_true_iff.mp hlive).1
      | inr hreach =>
        exact (bReachIter_lt H n.head H.numClasses c hreach).1
    choice_mem := by
      intro c hc
      by_cases heq : c = n.head
      · simp only [heq, ↓reduceIte]; exact hmem
      · simp only [heq, ↓reduceIte]
        have hreach : bReachWithout H n.head c = true :=
          (Bool.or_eq_true_iff.mp hc).resolve_left (fun hd => heq (of_decide_eq_true hd))
        rcases witnessNodeOpt_some H n.head c hreach with ⟨nd, hopt, hndmem, _, _⟩
        rw [hopt]
        exact hndmem
    choice_head := by
      intro c hc
      by_cases heq : c = n.head
      · simp only [heq, ↓reduceIte]
      · simp only [heq, ↓reduceIte]
        have hreach : bReachWithout H n.head c = true :=
          (Bool.or_eq_true_iff.mp hc).resolve_left (fun hd => heq (of_decide_eq_true hd))
        rcases witnessNodeOpt_some H n.head c hreach with ⟨nd, hopt, _, hhead, _⟩
        rw [hopt]
        exact hhead
    children_active := by
      intro c hc ch hch
      by_cases heq : c = n.head
      · simp only [heq, ↓reduceIte] at hch
        have hch_reach : bReachWithout H n.head ch = true :=
          List.all_eq_true.mp (Bool.and_eq_true_iff.mp hlive).2 ch hch
        exact Bool.or_eq_true_iff.mpr (Or.inr hch_reach)
      · simp only [heq, ↓reduceIte] at hch
        have hreach : bReachWithout H n.head c = true :=
          (Bool.or_eq_true_iff.mp hc).resolve_left (fun hd => heq (of_decide_eq_true hd))
        rcases witnessNodeOpt_some H n.head c hreach with ⟨nd, hopt, _, _, hch_iter⟩
        rw [hopt] at hch
        have hch_reach : bReachWithout H n.head ch = true :=
          bReachIter_le_fixpoint H n.head _ ch (hch_iter ch hch)
        exact Bool.or_eq_true_iff.mpr (Or.inr hch_reach)
    rank_strict := by
      intro c hc ch hch
      by_cases heq : c = n.head
      · simp only [heq, ↓reduceIte] at hch ⊢
        have hch_reach : bReachWithout H n.head ch = true :=
          List.all_eq_true.mp (Bool.and_eq_true_iff.mp hlive).2 ch hch
        have hch_ne : ch ≠ n.head := (bReachIter_lt H n.head H.numClasses ch hch_reach).2
        simp only [hch_ne, ↓reduceIte]
        exact Nat.lt_succ_of_le (discoveryTier_le H n.head ch)
      · simp only [heq, ↓reduceIte] at hch ⊢
        have hreach : bReachWithout H n.head c = true :=
          (Bool.or_eq_true_iff.mp hc).resolve_left (fun hd => heq (of_decide_eq_true hd))
        rcases witnessNodeOpt_some H n.head c hreach with ⟨nd, hopt, _, _, hch_iter⟩
        rw [hopt] at hch
        have hch_step : bReachIter H n.head (discoveryTier H n.head c - 1) ch = true :=
          hch_iter ch hch
        have hch_ne : ch ≠ n.head := (bReachIter_lt H n.head _ ch hch_step).2
        simp only [hch_ne, ↓reduceIte]
        have hdt_ch : discoveryTier H n.head ch ≤ discoveryTier H n.head c - 1 :=
          discoveryTier_le_of_iter H n.head ch _ hch_step
        have hpos_c : 1 ≤ discoveryTier H n.head c :=
          (discoveryTier_spec H n.head c hreach).1
        exact Nat.lt_of_le_of_lt hdt_ch (Nat.sub_lt hpos_c (Nat.succ_pos 0)) }

/-- `EA3a` (Sufficiency): If `n ∈ H.nodes` passes `isLocalLiveBool`, then `n` is `LocalLive`. -/
theorem ea3a_bReach_imp_local_live (H : BHypergraph) (n : ENode)
    (hmem : n ∈ H.nodes) (hlive : isLocalLiveBool H n = true) :
    LocalLive H n :=
  ⟨buildWitnessDAG H n hmem hlive, by simp only [buildWitnessDAG, ↓reduceIte]⟩

/-- `EA3` (Exact Bi-Directional IFF Theorem):
    An e-node `n ∈ H.nodes` participates in a legal acyclic DAG extraction of `n.head`
    **iff** all of its children are B-reachable in `H \ {n.head}`. -/
theorem ea3_local_live_iff (H : BHypergraph) (n : ENode) (hmem : n ∈ H.nodes) :
    LocalLive H n ↔ isLocalLiveBool H n = true :=
  ⟨ea3b_local_live_imp_bReach H n, ea3a_bReach_imp_local_live H n hmem⟩

/-- Lossless `local-dead` pruning (Forward): Every legal DAG in `H` survives identically
    in `pruneLocalDead H` with the exact same `active`, `choice`, and `rank`. -/
def liftDAGToPruned {H : BHypergraph} {r : Nat} (D : LegalDAG H r) :
    LegalDAG (pruneLocalDead H) r :=
  { active := D.active
    choice := D.choice
    rank := D.rank
    root_active := D.root_active
    active_lt := D.active_lt
    choice_mem := by
      intro c hc
      apply List.mem_filter.mpr
      refine ⟨D.choice_mem c hc, ?_⟩
      have hhead : (D.choice c).head = c := D.choice_head c hc
      have hlive : LocalLive H (D.choice c) :=
        ⟨{ active := D.active
           choice := D.choice
           rank := D.rank
           root_active := hhead.symm ▸ hc
           active_lt := D.active_lt
           choice_mem := D.choice_mem
           choice_head := D.choice_head
           children_active := D.children_active
           rank_strict := D.rank_strict },
         by dsimp only; rw [hhead]⟩
      exact ea3b_local_live_imp_bReach H (D.choice c) hlive
    choice_head := D.choice_head
    children_active := D.children_active
    rank_strict := D.rank_strict }

/-- Lossless `local-dead` pruning (Backward): Every legal DAG in `pruneLocalDead H`
    is a valid legal DAG in `H`. -/
def liftDAGFromPruned {H : BHypergraph} {r : Nat} (D : LegalDAG (pruneLocalDead H) r) :
    LegalDAG H r :=
  { active := D.active
    choice := D.choice
    rank := D.rank
    root_active := D.root_active
    active_lt := D.active_lt
    choice_mem := fun c hc => (List.mem_filter.mp (D.choice_mem c hc)).1
    choice_head := D.choice_head
    children_active := D.children_active
    rank_strict := D.rank_strict }

/-- Lossless pruning theorem: `pruneLocalDead H` preserves 100% of legal extractions. -/
theorem ea3_prune_local_dead_lossless (H : BHypergraph) (r : Nat) :
    (Nonempty (LegalDAG H r) ↔ Nonempty (LegalDAG (pruneLocalDead H) r)) ∧
    ∀ D : LegalDAG H r, (liftDAGToPruned D).choice = D.choice ∧ (liftDAGToPruned D).active = D.active :=
  ⟨⟨fun ⟨D⟩ => ⟨liftDAGToPruned D⟩, fun ⟨D⟩ => ⟨liftDAGFromPruned D⟩⟩,
   fun _ => ⟨rfl, rfl⟩⟩

/-! ### `BUG2` Refutations: Mutual Cycle & Self-Loop Are Provably `local-dead` -/

/-- `BUG2` mutual cycle `0 -> f(1)`, `1 -> g(0)` with no leaf escape. -/
def bug2MutualCycleGraph : BHypergraph :=
  { numClasses := 2
    nodes :=
      [ { id := 0, head := 0, children := [1], cost := 1 }
      , { id := 1, head := 1, children := [0], cost := 1 } ] }

theorem bug2_mutual_cycle_local_dead :
    ¬ LocalLive bug2MutualCycleGraph { id := 0, head := 0, children := [1], cost := 1 } ∧
    ¬ LocalLive bug2MutualCycleGraph { id := 1, head := 1, children := [0], cost := 1 } :=
  ⟨fun h => Bool.noConfusion (ea3b_local_live_imp_bReach _ _ h),
   fun h => Bool.noConfusion (ea3b_local_live_imp_bReach _ _ h)⟩

/-- Self-loop `0 -> f(0)` is provably `local-dead`. -/
def selfLoopGraph : BHypergraph :=
  { numClasses := 1
    nodes := [{ id := 0, head := 0, children := [0], cost := 1 }] }

theorem self_loop_local_dead :
    ¬ LocalLive selfLoopGraph { id := 0, head := 0, children := [0], cost := 1 } :=
  fun h => Bool.noConfusion (ea3b_local_live_imp_bReach _ _ h)

end EqAbsCert
