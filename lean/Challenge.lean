import EqAbsCert

/-!
# The Theorems of EqAbsCert, Restated, and Their Axioms (`Challenge.lean`)

`lake build` builds this file. Structured after the Palomar / minimal-import `Challenge.lean`
convention (Pure `Init`-only Lean 4.37.0, `0` Mathlib):
- Each definitional `example` shows by `rfl` how every predicate and operator used by the main
  theorems unfolds into primitive Lean `Init` types (`Nat`, `Int`, `Bool`, `List`, `Option`, `Prop`).
- Each theorem `example` restates all 28 audited headline theorems across the five core paper
  theorem families (`EA1`–`EA5`, plus `BUG1a`–`BUG5` refutations and executable certificate
  soundness) with their full un-abbreviated types.
- Every `#guard_msgs` block fails the build unless every audited theorem matches its exact live
  axiom footprint strictly within `{propext, Quot.sound}` (`10` zero-axiom, `8` `[propext]`-only,
  `10` `[propext, Quot.sound]`; `0` `Classical.choice`, `0` `sorryAx`, `0` `Lean.ofReduceBool`,
  `0` `Lean.trustCompiler`, `0` custom axioms).
-/

open EqAbsCert

namespace EqAbsCert.Challenge

/-! ## Definitions (Definitional Unfolding Checks) -/

example (a b : IntBound) : boundMin a b = (if boundLe a b then a else b) := rfl
example (a b : IntBound) : boundMax a b = (if boundLe a b then b else a) := rfl

example : IntInterval.top = IntInterval.range .negInf .posInf := rfl
example (lo hi : Int) :
    IntInterval.ofFinite lo hi = (if lo ≤ hi then .range (.fin lo) (.fin hi) else .bot) := rfl
example (v : Int) : IntInterval.singleton v = .range (.fin v) (.fin v) := rfl

example (v : Int) : IntInterval.mem .bot v = false := rfl
example (lo hi : IntBound) (v : Int) :
    IntInterval.mem (.range lo hi) v = (boundLe lo (.fin v) && boundLe (.fin v) hi) := rfl
example (I : IntInterval) (v : Int) : IntInterval.gammaInt I v = (I.mem v = true) := rfl

example : IntInterval.nz .bot = true := rfl
example (lo hi : IntBound) :
    IntInterval.nz (.range lo hi) = (boundLt (.fin 0) lo || boundLt hi (.fin 0)) := rfl

example (I2 : IntInterval) : IntInterval.meet .bot I2 = .bot := rfl
example (l1 u1 l2 u2 : IntBound) :
    IntInterval.meet (.range l1 u1) (.range l2 u2) =
      let lo := boundMax l1 l2
      let hi := boundMin u1 u2
      if boundLe lo hi && IntInterval.boundNotPosInf lo && IntInterval.boundNotNegInf hi then
        .range lo hi
      else
        .bot := rfl

example (I2 : IntInterval) : IntInterval.join .bot I2 = I2 := rfl
example (l1 u1 l2 u2 : IntBound) :
    IntInterval.join (.range l1 u1) (.range l2 u2) =
      .range (boundMin l1 l2) (boundMax u1 u2) := rfl

example (I2 : IntInterval) : IntInterval.widen .bot I2 = I2 := rfl
example (l1 u1 l2 u2 : IntBound) :
    IntInterval.widen (.range l1 u1) (.range l2 u2) =
      let lo := if boundLt l2 l1 then .negInf else l1
      let hi := if boundLt u1 u2 then .posInf else u1
      .range lo hi := rfl

example (ρ : Env) (u v : Nat) : guardHolds ρ (.eqVar u v) = (ρ u = ρ v) := rfl
example (ρ : Env) (x : Nat) (k : Int) : guardHolds ρ (.geConst x k) = (k ≤ ρ x) := rfl
example (ρ : Env) (x : Nat) (k : Int) : guardHolds ρ (.ltConst x k) = (ρ x < k) := rfl
example (ρ : Env) (x : Nat) (k : Int) : guardHolds ρ (.eqConst x k) = (ρ x = k) := rfl

example (eqs : List SymEq) (ρ : Env) :
    gammaEqs eqs ρ = (∀ e ∈ eqs, ρ e.lhs = ρ e.rhs) := rfl
example (A : Nat → IntInterval) (ρ : Env) :
    gammaAbs A ρ = (∀ c, IntInterval.gammaInt (A c) (ρ c)) := rfl
example (σ : EqAbsState) (ρ : Env) :
    gammaState σ ρ = (gammaEqs σ.eqs ρ ∧ gammaAbs σ.absMap ρ) := rfl

example (σ : EqAbsState) (e : SymEq) :
    σ.addEq e = { eqs := e :: σ.eqs, absMap := σ.absMap } := rfl
example (σ : EqAbsState) (u v : Nat) :
    σ.reduceProduct u v =
      { eqs := σ.eqs
        absMap := fun c => if c = u ∨ c = v then IntInterval.meet (σ.absMap u) (σ.absMap v) else σ.absMap c } := rfl
example (σ1 σ2 : EqAbsState) :
    σ1.join σ2 =
      { eqs := σ1.eqs.filter (fun e => σ2.eqs.contains e)
        absMap := fun c => IntInterval.join (σ1.absMap c) (σ2.absMap c) } := rfl
example (σ1 σ2 : EqAbsState) :
    σ1.widen σ2 =
      { eqs := σ1.eqs.filter (fun e => σ2.eqs.contains e)
        absMap := fun c => IntInterval.widen (σ1.absMap c) (σ2.absMap c) } := rfl

example {Node : Type} (edges : List (CFGEdge Node)) (inv : Node → EqAbsState) :
    IsPostFixpoint edges inv =
      (∀ e ∈ edges, ∀ ρ,
        gammaState (inv e.src) ρ →
        (match e.guard with | none => True | some g => guardHolds ρ g) →
        gammaState (inv e.dst) (e.transfer ρ)) := rfl

example (H : BHypergraph) (n : ENode) :
    LocalLive H n = (∃ D : LegalDAG H n.head, D.choice n.head = n) := rfl
example (H : BHypergraph) (forbid : Nat) (R : Nat → Bool) (u : Nat) :
    bReachStep H forbid R u =
      (R u ||
        (decide (u ≠ forbid ∧ u < H.numClasses) &&
          H.nodes.any (fun nd => decide (nd.head = u) && nd.children.all (fun ch => R ch)))) := rfl
example (H : BHypergraph) (forbid : Nat) :
    bReachIter H forbid 0 = (fun _ => false) := rfl
example (H : BHypergraph) (forbid k : Nat) :
    bReachIter H forbid (k + 1) = bReachStep H forbid (bReachIter H forbid k) := rfl
example (H : BHypergraph) (forbid : Nat) :
    bReachWithout H forbid = bReachIter H forbid H.numClasses := rfl
example (H : BHypergraph) (n : ENode) :
    isLocalLiveBool H n =
      (decide (n.head < H.numClasses) && n.children.all (fun ch => bReachWithout H n.head ch)) := rfl
example (H : BHypergraph) :
    pruneLocalDead H = { numClasses := H.numClasses, nodes := H.nodes.filter (isLocalLiveBool H) } := rfl

example (act : Nat → Bool) (ch : Nat → ENode) : dagCostAux 0 act ch = 0 := rfl
example (m : Nat) (act : Nat → Bool) (ch : Nat → ENode) :
    dagCostAux (m + 1) act ch = dagCostAux m act ch + (if act m then (ch m).cost else 0) := rfl
example {H : BHypergraph} {r : Nat} (D : LegalDAG H r) :
    D.totalCost = dagCostAux H.numClasses D.active D.choice := rfl
example (H : BHypergraph) (r : Nat) (n : ENode) :
    RootContextLive H r n = (∃ D : LegalDAG H r, ∃ c, D.active c = true ∧ D.choice c = n) := rfl

example (rules : List JustifiedRule) (alive : Nat → Bool) (S : Nat → Bool) (f : Nat) :
    dredStep rules alive S f =
      (S f || rules.any (fun r => decide (r.conclusion = f) && alive r.guard && r.premises.all (fun p => S p))) := rfl
example (rules : List JustifiedRule) (alive S0 : Nat → Bool) :
    dredRederive rules alive S0 0 = S0 := rfl
example (rules : List JustifiedRule) (alive S0 : Nat → Bool) (k : Nat) :
    dredRederive rules alive S0 (k + 1) = dredStep rules alive (dredRederive rules alive S0 k) := rfl
example (rules : List JustifiedRule) (alive S0 : Nat → Bool) (steps : Nat) :
    dredRun rules alive S0 steps = dredRederive rules alive S0 steps := rfl

example (cert : ExtractionCert) (c : Nat) :
    certActiveBool cert c = cert.activeList.any (fun x => decide (x = c)) := rfl
example (H : BHypergraph) (cert : ExtractionCert) :
    checkExtractionCert H cert =
      (certActiveBool cert cert.root &&
      cert.activeList.all (fun c => decide (c < H.numClasses)) &&
      (List.range H.numClasses).all (fun c =>
        if certActiveBool cert c then
          match lookupNode cert.choiceMap c with
          | none => false
          | some nd =>
            match lookupRank cert.rankMap c with
            | none => false
            | some rc =>
              H.nodes.any (fun x => decide (x = nd)) &&
              decide (nd.head = c) &&
              nd.children.all (fun ch =>
                certActiveBool cert ch &&
                match lookupRank cert.rankMap ch with
                | some rch => decide (rch < rc)
                | none => false)
        else true) &&
      decide (certCost H cert = cert.claimedCost)) := rfl

/-! ## Theorem Family EA1: Decreasing Rewrite & Galois Reduced-Product Meet -/

example (σ : EqAbsState) (e : SymEq)
    (hsound : ∀ ρ, gammaState σ ρ → ρ e.lhs = ρ e.rhs) (ρ : Env) :
    gammaState (σ.addEq e) ρ ↔ gammaState σ ρ :=
  ea1a_decreasing_rewrite_sound σ e hsound ρ

example (I1 I2 : IntInterval) (v : Int) :
    IntInterval.gammaInt (IntInterval.meet I1 I2) v ↔
      IntInterval.gammaInt I1 v ∧ IntInterval.gammaInt I2 v :=
  IntInterval.ea1b_meet_iff I1 I2 v

example (σ : EqAbsState) (u v : Nat)
    (heq : SymEq.mk u v ∈ σ.eqs) (ρ : Env) :
    gammaState (σ.reduceProduct u v) ρ ↔ gammaState σ ρ :=
  ea1b_reduced_product_state_sound σ u v heq ρ

example (v : Int) :
    ¬ IntInterval.gammaInt (IntInterval.meet (IntInterval.ofFinite 0 2) (IntInterval.ofFinite 5 8)) v :=
  IntInterval.reduced_product_empty_refutation v

/-! ## Theorem Family EA2: Sound CFG Join, Widening, Guarded Division & Post-Fixpoint -/

example (σ1 σ2 : EqAbsState) (ρ : Env)
    (h : gammaState σ1 ρ ∨ gammaState σ2 ρ) :
    gammaState (σ1.join σ2) ρ :=
  ea2a_join_union_sound σ1 σ2 ρ h

example (σ1 σ2 : EqAbsState) (ρ : Env)
    (h : gammaState σ1 ρ ∨ gammaState σ2 ρ) :
    gammaState (σ1.widen σ2) ρ :=
  widen_union_sound σ1 σ2 ρ h

example {Node : Type}
    (edges : List (CFGEdge Node)) (inv : Node → EqAbsState)
    (n0 : Node) (ρ0 : Env) (n : Node) (ρ : Env)
    (hinit : gammaState (inv n0) ρ0)
    (hpf : IsPostFixpoint edges inv)
    (hreach : ReachableCFG edges n0 ρ0 n ρ) :
    gammaState (inv n) ρ :=
  cfg_postfixpoint_inductive_sound edges inv n0 ρ0 n ρ hinit hpf hreach

example (σ : EqAbsState) (x y : Nat) (ρ : Env)
    (hσ : gammaState σ ρ) (hnz : (σ.absMap x).nz = true) :
    ρ x ≠ 0 ∧ (ρ x * ρ y) / ρ x = ρ y :=
  ea2b_guarded_div_mul_sound σ x y ρ hσ hnz

example :
    ∃ ρ : Env,
      gammaState
        { eqs := [], absMap := lookupInterval [(0, IntInterval.ofFinite 2 2), (1, IntInterval.ofFinite 5 5)] }
        ρ ∧
      ρ 0 ≠ ρ 1 :=
  bug1a_branch_leaked_eq_refutation

example :
    IntInterval.gammaInt (IntInterval.ofFinite (-2) 3) 0 ∧
    (IntInterval.ofFinite (-2) 3).nz = false ∧
    ((0 : Int) * 7) / 0 ≠ 7 :=
  bug1b_unguarded_div_zero_refutation

/-! ## Theorem Family EA3: Exact B-Hyperpath `local-live` IFF, Lossless Pruning & `BUG2` -/

example (H : BHypergraph) (n : ENode)
    (hmem : n ∈ H.nodes) (hlive : isLocalLiveBool H n = true) :
    LocalLive H n :=
  ea3a_bReach_imp_local_live H n hmem hlive

example (H : BHypergraph) (n : ENode) (hlive : LocalLive H n) :
    isLocalLiveBool H n = true :=
  ea3b_local_live_imp_bReach H n hlive

example (H : BHypergraph) (n : ENode) (hmem : n ∈ H.nodes) :
    LocalLive H n ↔ isLocalLiveBool H n = true :=
  ea3_local_live_iff H n hmem

example (H : BHypergraph) (r : Nat) :
    (Nonempty (LegalDAG H r) ↔ Nonempty (LegalDAG (pruneLocalDead H) r)) ∧
    ∀ D : LegalDAG H r, (liftDAGToPruned D).choice = D.choice ∧ (liftDAGToPruned D).active = D.active :=
  ea3_prune_local_dead_lossless H r

example :
    ¬ LocalLive bug2MutualCycleGraph { id := 0, head := 0, children := [1], cost := 1 } ∧
    ¬ LocalLive bug2MutualCycleGraph { id := 1, head := 1, children := [0], cost := 1 } :=
  bug2_mutual_cycle_local_dead

example :
    ¬ LocalLive selfLoopGraph { id := 0, head := 0, children := [0], cost := 1 } :=
  self_loop_local_dead

/-! ## Theorem Family EA4: Root-Context Pruning, TCF Impossibility, Strict-Rank Acyclicity & Checker -/

example (H : BHypergraph) (r : Nat)
    (keep : ENode → Bool)
    (hdead : ∀ n ∈ H.nodes, keep n = false → ¬ RootContextLive H r n)
    (D : LegalDAG H r) :
    (liftDAGRootPruned keep hdead D).totalCost = D.totalCost ∧
    (liftDAGRootPruned keep hdead D).choice = D.choice :=
  ea4a_root_context_dead_prune_lossless H r keep hdead D

example (H : BHypergraph) (r : Nat) (n1 n2 : ENode)
    (h1 : RootContextLive H r n1) (h2 : RootContextLive H r n2) :
    (∃ D1 : LegalDAG H r, ∀ D' : LegalDAG { numClasses := H.numClasses, nodes := H.nodes.filter (fun nd => nd != n1) } r,
      ¬ (∀ c, D'.active c = D1.active c ∧ D'.choice c = D1.choice c)) ∧
    (∃ D2 : LegalDAG H r, ∀ D' : LegalDAG { numClasses := H.numClasses, nodes := H.nodes.filter (fun nd => nd != n2) } r,
      ¬ (∀ c, D'.active c = D2.active c ∧ D'.choice c = D2.choice c)) :=
  ea4b_tcf_deletion_lossy H r n1 n2 h1 h2

example :
    RootContextLive tcfGraph 0 tcfN1Use2 ∧ RootContextLive tcfGraph 0 tcfN2Use1 :=
  tcf_both_root_context_live

example (D : LegalDAG tcfGraphBroken 0) : 11 ≤ D.totalCost :=
  bug3_heuristic_break_forces_cost_ge_11 D

example {H : BHypergraph} {r : Nat} (D : LegalDAG H r)
    {u v : Nat} (hp : DepPath H D.active D.choice u v) :
    D.rank v < D.rank u :=
  ea4c_depPath_rank_strict D hp

example {H : BHypergraph} {r : Nat} (D : LegalDAG H r) (u : Nat) :
    ¬ DepPath H D.active D.choice u u :=
  ea4c_strict_rank_forbids_all_cycles D u

example (D : LegalDAG tcfGraph 0) : 3 ≤ D.totalCost :=
  bug4_tcf_min_legal_cost_ge_3 D

example (H : BHypergraph) (cert : ExtractionCert)
    (hok : checkExtractionCert H cert = true) :
    Nonempty (LegalDAG H cert.root) :=
  checkExtractionCert_sound H cert hok

/-! ## Theorem Family EA5: Incremental `DRed` Guard Retraction & `BUG5` -/

example (rules : List JustifiedRule) (alive : Nat → Bool)
    (S0 : Nat → Bool) (hseed : ∀ f, S0 f = true → Derivable rules alive f) :
    ∀ k f, dredRun rules alive S0 k f = true → Derivable rules alive f :=
  ea5_dred_zero_ghost_soundness rules alive S0 hseed

example (rules : List JustifiedRule) (alive : Nat → Bool) (S0 : Nat → Bool) :
    ∀ k f, DerivableIn rules alive k f → dredRun rules alive S0 k f = true :=
  ea5_dred_completeness rules alive S0

example :
    ¬ Derivable bug5Rules (fun _ => false) 0 ∧
    dredRun bug5Rules (fun _ => false) (fun _ => false) 4 0 = false :=
  bug5_ghost_eq_eliminated

example :
    let alive : Nat → Bool := fun g => g == 2
    dredRun witnessDRedRules alive (fun _ => false) 4 0 = true ∧
    dredRun witnessDRedRules alive (fun _ => false) 4 1 = false :=
  witness_dred_alternative_survives_ghost_dies

/-! ## Strict Exact Axiom Pinning (`⊆ {propext, Quot.sound}`, `0 Classical.choice`, `0 sorryAx`) -/

/-- info: 'EqAbsCert.ea1a_decreasing_rewrite_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms EqAbsCert.ea1a_decreasing_rewrite_sound

/-- info: 'EqAbsCert.IntInterval.ea1b_meet_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EqAbsCert.IntInterval.ea1b_meet_iff

/-- info: 'EqAbsCert.ea1b_reduced_product_state_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EqAbsCert.ea1b_reduced_product_state_sound

/-- info: 'EqAbsCert.IntInterval.reduced_product_empty_refutation' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms EqAbsCert.IntInterval.reduced_product_empty_refutation

/-- info: 'EqAbsCert.ea2a_join_union_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EqAbsCert.ea2a_join_union_sound

/-- info: 'EqAbsCert.widen_union_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EqAbsCert.widen_union_sound

/-- info: 'EqAbsCert.cfg_postfixpoint_inductive_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms EqAbsCert.cfg_postfixpoint_inductive_sound

/-- info: 'EqAbsCert.ea2b_guarded_div_mul_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EqAbsCert.ea2b_guarded_div_mul_sound

/-- info: 'EqAbsCert.bug1a_branch_leaked_eq_refutation' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms EqAbsCert.bug1a_branch_leaked_eq_refutation

/-- info: 'EqAbsCert.bug1b_unguarded_div_zero_refutation' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms EqAbsCert.bug1b_unguarded_div_zero_refutation

/-- info: 'EqAbsCert.ea3a_bReach_imp_local_live' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EqAbsCert.ea3a_bReach_imp_local_live

/-- info: 'EqAbsCert.ea3b_local_live_imp_bReach' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EqAbsCert.ea3b_local_live_imp_bReach

/-- info: 'EqAbsCert.ea3_local_live_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EqAbsCert.ea3_local_live_iff

/-- info: 'EqAbsCert.ea3_prune_local_dead_lossless' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EqAbsCert.ea3_prune_local_dead_lossless

/-- info: 'EqAbsCert.bug2_mutual_cycle_local_dead' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EqAbsCert.bug2_mutual_cycle_local_dead

/-- info: 'EqAbsCert.self_loop_local_dead' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EqAbsCert.self_loop_local_dead

/-- info: 'EqAbsCert.ea4a_root_context_dead_prune_lossless' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EqAbsCert.ea4a_root_context_dead_prune_lossless

/-- info: 'EqAbsCert.ea4b_tcf_deletion_lossy' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EqAbsCert.ea4b_tcf_deletion_lossy

/-- info: 'EqAbsCert.tcf_both_root_context_live' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms EqAbsCert.tcf_both_root_context_live

/-- info: 'EqAbsCert.bug3_heuristic_break_forces_cost_ge_11' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EqAbsCert.bug3_heuristic_break_forces_cost_ge_11

/-- info: 'EqAbsCert.ea4c_depPath_rank_strict' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms EqAbsCert.ea4c_depPath_rank_strict

/-- info: 'EqAbsCert.ea4c_strict_rank_forbids_all_cycles' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms EqAbsCert.ea4c_strict_rank_forbids_all_cycles

/-- info: 'EqAbsCert.bug4_tcf_min_legal_cost_ge_3' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EqAbsCert.bug4_tcf_min_legal_cost_ge_3

/-- info: 'EqAbsCert.checkExtractionCert_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EqAbsCert.checkExtractionCert_sound

/-- info: 'EqAbsCert.ea5_dred_zero_ghost_soundness' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EqAbsCert.ea5_dred_zero_ghost_soundness

/-- info: 'EqAbsCert.ea5_dred_completeness' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EqAbsCert.ea5_dred_completeness

/-- info: 'EqAbsCert.bug5_ghost_eq_eliminated' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms EqAbsCert.bug5_ghost_eq_eliminated

/-- info: 'EqAbsCert.witness_dred_alternative_survives_ghost_dies' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms EqAbsCert.witness_dred_alternative_survives_ghost_dies

end EqAbsCert.Challenge
