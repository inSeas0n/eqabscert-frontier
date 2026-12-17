import EqAbsCert.FlowEqSatSoundness
import EqAbsCert.CycleExtractionAndDRed

/-!
# EqAbsCert.InhabitationAndRefinement
Constructive non-vacuity inhabitation witnesses across `EA1`–`EA5`, executable decidable
certificate checkers with soundness proofs, and canonical witnesses backing `EmitGoldenVectors.lean`.
Pure-`Init` Lean 4.37.0 — zero Mathlib, zero `Classical.choice`.
-/

namespace EqAbsCert

/-! ### Constructive Non-Vacuity Inhabitation Witnesses -/

/-- Witness 1 (`EA1` + `EA2`): A concrete diamond CFG with branch guard `x ≥ 1` on `then`
    enabling `nz(A(x))`, and `x < 1` on `else`, joining soundly at merge node `3`. -/
def witnessEntryState : EqAbsState :=
  { eqs := []
    absMap := lookupInterval [(0, IntInterval.ofFinite (-2) 5), (1, IntInterval.ofFinite 1 10)] }

def witnessThenState : EqAbsState :=
  witnessEntryState.applyGuard (.geConst 0 1)

def witnessElseState : EqAbsState :=
  witnessEntryState.applyGuard (.ltConst 0 1)

def witnessJoinState : EqAbsState :=
  witnessThenState.join witnessElseState

/-- Non-vacuity witness: concrete environment `(x=3, y=7)` inhabits `witnessThenState`,
    where `nz(A(x)) = true` certifies `(3 * 7) / 3 = 7`. -/
theorem witness_then_inhabited_and_nz :
    let ρ : Env := fun c => if c = 0 then 3 else if c = 1 then 7 else 0
    gammaState witnessThenState ρ ∧
    (witnessThenState.absMap 0).nz = true ∧
    (ρ 0 * ρ 1) / ρ 0 = ρ 1 := by
  refine ⟨?_, rfl, rfl⟩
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

/-- Non-vacuity witness: concrete environment `(-1, 4)` inhabits `witnessElseState`
    and lifts into `witnessJoinState` via `EA2a`. -/
theorem witness_join_inhabited :
    let ρ : Env := fun c => if c = 0 then (-1) else if c = 1 then 4 else 0
    gammaState witnessJoinState ρ := by
  apply ea2a_join_sound_right witnessThenState witnessElseState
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

/-- Witness 2 (`EA3`): Non-trivial cyclic e-graph with BOTH `local-dead` and `local-live` nodes. -/
def witnessMixedCycleGraph : BHypergraph :=
  { numClasses := 3
    nodes :=
      [ { id := 0, head := 0, children := [1], cost := 1 }
      , { id := 1, head := 0, children := [2], cost := 1 }
      , { id := 2, head := 1, children := [],  cost := 2 }
      , { id := 3, head := 1, children := [0], cost := 1 }
      , { id := 4, head := 2, children := [2], cost := 1 }
      ] }

theorem witness_mixed_cycle_exact_classification :
    isLocalLiveBool witnessMixedCycleGraph { id := 0, head := 0, children := [1], cost := 1 } = true ∧
    isLocalLiveBool witnessMixedCycleGraph { id := 1, head := 0, children := [2], cost := 1 } = false ∧
    isLocalLiveBool witnessMixedCycleGraph { id := 2, head := 1, children := [],  cost := 2 } = true ∧
    isLocalLiveBool witnessMixedCycleGraph { id := 3, head := 1, children := [0], cost := 1 } = false ∧
    isLocalLiveBool witnessMixedCycleGraph { id := 4, head := 2, children := [2], cost := 1 } = false :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Witness 3 (`EA5`): Multi-derivation `DRed` trace where fact `0` has an alternative
    surviving guard `2` while fact `1` depends solely on retracted guard `1`. -/
def witnessDRedRules : List JustifiedRule :=
  [ { guard := 1, premises := [], conclusion := 0 }
  , { guard := 2, premises := [], conclusion := 0 }
  , { guard := 1, premises := [0], conclusion := 1 }
  ]

theorem witness_dred_alternative_survives_ghost_dies :
    let alive : Nat → Bool := fun g => g == 2
    dredRun witnessDRedRules alive (fun _ => false) 4 0 = true ∧
    dredRun witnessDRedRules alive (fun _ => false) 4 1 = false :=
  ⟨rfl, rfl⟩

/-! ### Executable Decidable Certificate Checkers & Soundness Bridges -/

/-- Decidable certificate for a rank-certified DAG extraction over finite lists. -/
structure ExtractionCert where
  root        : Nat
  activeList  : List Nat
  choiceMap   : List (Nat × ENode)
  rankMap     : List (Nat × Nat)
  claimedCost : Nat
  deriving DecidableEq, Repr

def lookupNode (m : List (Nat × ENode)) (c : Nat) : Option ENode :=
  match m.find? (fun p => decide (p.1 = c)) with
  | some (_, nd) => some nd
  | none => none

def lookupRank (m : List (Nat × Nat)) (c : Nat) : Option Nat :=
  match m.find? (fun p => decide (p.1 = c)) with
  | some (_, r) => some r
  | none => none

def certActiveBool (cert : ExtractionCert) (c : Nat) : Bool :=
  cert.activeList.any (fun x => decide (x = c))

def certCost (H : BHypergraph) (cert : ExtractionCert) : Nat :=
  (List.range H.numClasses).foldl
    (fun acc c =>
      if certActiveBool cert c then
        match lookupNode cert.choiceMap c with
        | some nd => acc + nd.cost
        | none => acc
      else acc)
    0

/-- Executable fail-closed verifier for rank-certified acyclic DAG extractions (`EA4c`). -/
def checkExtractionCert (H : BHypergraph) (cert : ExtractionCert) : Bool :=
  certActiveBool cert cert.root &&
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
  decide (certCost H cert = cert.claimedCost)

theorem certActiveBool_mem {cert : ExtractionCert} {c : Nat}
    (hc : certActiveBool cert c = true) : c ∈ cert.activeList := by
  rcases List.any_eq_true.mp hc with ⟨x, hmem, heq⟩
  rw [← of_decide_eq_true heq]
  exact hmem

/-- Soundness bridge: any `ExtractionCert` accepted by `checkExtractionCert` constructs
    a genuine kernel `LegalDAG H cert.root` (constructive, zero `Classical.choice`). -/
theorem checkExtractionCert_sound (H : BHypergraph) (cert : ExtractionCert)
    (hok : checkExtractionCert H cert = true) :
    Nonempty (LegalDAG H cert.root) := by
  have ⟨h123, _⟩ := Bool.and_eq_true_iff.mp hok
  have ⟨h12, hrange_b⟩ := Bool.and_eq_true_iff.mp h123
  have ⟨hroot, hact_b⟩ := Bool.and_eq_true_iff.mp h12
  have hact_lt : ∀ c ∈ cert.activeList, c < H.numClasses :=
    fun c hc => of_decide_eq_true (List.all_eq_true.mp hact_b c hc)
  have hrange := List.all_eq_true.mp hrange_b
  let fallback : ENode := { id := 0, head := 0, children := [], cost := 0 }
  refine ⟨{
    active := certActiveBool cert
    choice := fun c => (lookupNode cert.choiceMap c).getD fallback
    rank := fun c => (lookupRank cert.rankMap c).getD 0
    root_active := hroot
    active_lt := fun c hc => hact_lt c (certActiveBool_mem hc)
    choice_mem := by
      intro c hc
      have hlt : c < H.numClasses := hact_lt c (certActiveBool_mem hc)
      have hc_check := hrange c (List.mem_range.mpr hlt)
      rw [hc] at hc_check
      cases hln : lookupNode cert.choiceMap c with
      | none => rw [hln] at hc_check; exact Bool.noConfusion hc_check
      | some nd =>
        rw [hln] at hc_check
        cases hlr : lookupRank cert.rankMap c with
        | none => rw [hlr] at hc_check; exact Bool.noConfusion hc_check
        | some rc =>
          rw [hlr] at hc_check
          have hmem := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc_check).1).1
          rcases List.any_eq_true.mp hmem with ⟨x, hxmem, hxeq⟩
          rw [← of_decide_eq_true hxeq]
          exact hxmem
    choice_head := by
      intro c hc
      have hlt : c < H.numClasses := hact_lt c (certActiveBool_mem hc)
      have hc_check := hrange c (List.mem_range.mpr hlt)
      rw [hc] at hc_check
      cases hln : lookupNode cert.choiceMap c with
      | none => rw [hln] at hc_check; exact Bool.noConfusion hc_check
      | some nd =>
        rw [hln] at hc_check
        cases hlr : lookupRank cert.rankMap c with
        | none => rw [hlr] at hc_check; exact Bool.noConfusion hc_check
        | some rc =>
          rw [hlr] at hc_check
          have hhd := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc_check).1).2
          exact of_decide_eq_true hhd
    children_active := by
      intro c hc ch hch
      have hlt : c < H.numClasses := hact_lt c (certActiveBool_mem hc)
      have hc_check := hrange c (List.mem_range.mpr hlt)
      rw [hc] at hc_check
      cases hln : lookupNode cert.choiceMap c with
      | none => rw [hln] at hc_check; exact Bool.noConfusion hc_check
      | some nd =>
        rw [hln] at hc_check
        cases hlr : lookupRank cert.rankMap c with
        | none => rw [hlr] at hc_check; exact Bool.noConfusion hc_check
        | some rc =>
          rw [hlr] at hc_check
          rw [hln] at hch
          have hall := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hc_check).2 ch hch
          exact (Bool.and_eq_true_iff.mp hall).1
    rank_strict := by
      intro c hc ch hch
      have hlt : c < H.numClasses := hact_lt c (certActiveBool_mem hc)
      have hc_check := hrange c (List.mem_range.mpr hlt)
      rw [hc] at hc_check
      cases hln : lookupNode cert.choiceMap c with
      | none => rw [hln] at hc_check; exact Bool.noConfusion hc_check
      | some nd =>
        rw [hln] at hc_check
        cases hlr : lookupRank cert.rankMap c with
        | none => rw [hlr] at hc_check; exact Bool.noConfusion hc_check
        | some rc =>
          rw [hlr] at hc_check
          rw [hln] at hch
          have hch_rk := (Bool.and_eq_true_iff.mp
            (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hc_check).2 ch hch)).2
          cases hlr2 : lookupRank cert.rankMap ch with
          | none => rw [hlr2] at hch_rk; exact Bool.noConfusion hch_rk
          | some rch =>
            rw [hlr2] at hch_rk
            exact of_decide_eq_true hch_rk
  }⟩

/-- Executable local-dead mask across all e-nodes of `H`. -/
def classifyLocalLiveMask (H : BHypergraph) : List Bool :=
  H.nodes.map (isLocalLiveBool H)

/-- Executable CFG join equality intersection (`EA2a`). -/
def checkCFGJoinEqs (eqs1 eqs2 : List SymEq) : List SymEq :=
  eqs1.filter (fun e => eqs2.contains e)

/-- Executable `DRed` surviving fact mask for facts `0 .. numFacts - 1`. -/
def evalDRedMask (rules : List JustifiedRule) (aliveGuards : List Nat)
    (numFacts steps : Nat) : List Bool :=
  let alive : Nat → Bool := fun g => aliveGuards.contains g
  let res := dredRun rules alive (fun _ => false) steps
  (List.range numFacts).map res

/-- Executable verification of our canonical `tcfOptDAG` certificate (`cost = 3`). -/
def tcfOptCert : ExtractionCert :=
  { root := 0
    activeList := [0, 1, 2]
    choiceMap := [(0, tcfN0), (1, tcfN1Use2), (2, tcfN2Leaf)]
    rankMap := [(0, 2), (1, 1), (2, 0)]
    claimedCost := 3 }

/-- Executable verification of `BUG4` cyclic cheat certificate (`cost = 2`, MUST reject). -/
def tcfCyclicCheatCert : ExtractionCert :=
  { root := 0
    activeList := [0, 1, 2]
    choiceMap := [(0, tcfN0), (1, tcfN1Use2), (2, tcfN2Use1)]
    rankMap := [(0, 2), (1, 1), (2, 1)]
    claimedCost := 2 }

theorem checkExtractionCert_tcf_opt_accepts :
    checkExtractionCert tcfGraph tcfOptCert = true := rfl

theorem checkExtractionCert_tcf_cyclic_cheat_rejects :
    checkExtractionCert tcfGraph tcfCyclicCheatCert = false := rfl

end EqAbsCert
