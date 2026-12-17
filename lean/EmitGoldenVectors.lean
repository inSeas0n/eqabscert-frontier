import EqAbsCert

/-!
# EqAbsCert.EmitGoldenVectors
Executable Pure-`Init` Lean 4.37.0 golden-vector oracle for `EqAbsCert v1.0.0`.
Invokes the kernel-verified executable checkers (`IntInterval`, `EqAbsState`,
`isLocalLiveBool`, `bReachWithout`, `discoveryTier`, `checkExtractionCert`, `evalDRedMask`),
computes FIPS 180-4 SHA-256 in pure Lean 4, and writes:
- `artifacts/golden_vectors.json`
- `artifacts/golden_vectors.json.sha256`
-/

namespace EqAbsCert.Golden

/-! ### Pure-Init FIPS 180-4 SHA-256 -/

private def sha256K : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
]

private def rotr32 (x n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

private def hexDigit (n : UInt8) : Char :=
  let v := n.toNat
  if v < 10 then Char.ofNat (48 + v) else Char.ofNat (87 + v)

private def u32ToHex (x : UInt32) : String :=
  let b0 := ((x >>> 24) &&& 0xff).toUInt8
  let b1 := ((x >>> 16) &&& 0xff).toUInt8
  let b2 := ((x >>> 8) &&& 0xff).toUInt8
  let b3 := (x &&& 0xff).toUInt8
  let byteHex (b : UInt8) : String :=
    String.ofList [hexDigit (b >>> 4), hexDigit (b &&& 0x0f)]
  byteHex b0 ++ byteHex b1 ++ byteHex b2 ++ byteHex b3

def sha256Hex (msg : ByteArray) : String := Id.run do
  let bitLen : UInt64 := msg.size.toUInt64 * 8
  let mut padded := msg.push 0x80
  while padded.size % 64 != 56 do
    padded := padded.push 0x00
  for i in [0:8] do
    let shift : UInt64 := (7 - i).toUInt64 * 8
    padded := padded.push ((bitLen >>> shift) &&& 0xff).toUInt8
  let mut h0 : UInt32 := 0x6a09e667
  let mut h1 : UInt32 := 0xbb67ae85
  let mut h2 : UInt32 := 0x3c6ef372
  let mut h3 : UInt32 := 0xa54ff53a
  let mut h4 : UInt32 := 0x510e527f
  let mut h5 : UInt32 := 0x9b05688c
  let mut h6 : UInt32 := 0x1f83d9ab
  let mut h7 : UInt32 := 0x5be0cd19
  let numBlocks := padded.size / 64
  for blk in [0:numBlocks] do
    let base := blk * 64
    let mut w : Array UInt32 := Array.replicate 64 0
    for i in [0:16] do
      let idx := base + i * 4
      let b0 := (padded.get! idx).toUInt32
      let b1 := (padded.get! (idx + 1)).toUInt32
      let b2 := (padded.get! (idx + 2)).toUInt32
      let b3 := (padded.get! (idx + 3)).toUInt32
      w := w.set! i ((b0 <<< 24) ||| (b1 <<< 16) ||| (b2 <<< 8) ||| b3)
    for i in [16:64] do
      let w15 := w[i - 15]!
      let w2  := w[i - 2]!
      let s0  := (rotr32 w15 7) ^^^ (rotr32 w15 18) ^^^ (w15 >>> 3)
      let s1  := (rotr32 w2 17) ^^^ (rotr32 w2 19) ^^^ (w2 >>> 10)
      w := w.set! i (w[i - 16]! + s0 + w[i - 7]! + s1)
    let mut a := h0
    let mut b := h1
    let mut c := h2
    let mut d := h3
    let mut e := h4
    let mut f := h5
    let mut g := h6
    let mut hh := h7
    for i in [0:64] do
      let s1 := (rotr32 e 6) ^^^ (rotr32 e 11) ^^^ (rotr32 e 25)
      let ch := (e &&& f) ^^^ ((~~~ e) &&& g)
      let t1 := hh + s1 + ch + sha256K[i]! + w[i]!
      let s0 := (rotr32 a 2) ^^^ (rotr32 a 13) ^^^ (rotr32 a 22)
      let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
      let t2 := s0 + maj
      hh := g
      g := f
      f := e
      e := d + t1
      d := c
      c := b
      b := a
      a := t1 + t2
    h0 := h0 + a
    h1 := h1 + b
    h2 := h2 + c
    h3 := h3 + d
    h4 := h4 + e
    h5 := h5 + f
    h6 := h6 + g
    h7 := h7 + hh
  return u32ToHex h0 ++ u32ToHex h1 ++ u32ToHex h2 ++ u32ToHex h3 ++
         u32ToHex h4 ++ u32ToHex h5 ++ u32ToHex h6 ++ u32ToHex h7

/-! ### Minimal Deterministic JSON Serialization -/

private def jStr (s : String) : String := "\"" ++ s ++ "\""
private def jBool (b : Bool) : String := if b then "true" else "false"
private def jNat (n : Nat) : String := toString n
private def jInt (z : Int) : String := toString z

private def jList (items : List String) : String :=
  "[" ++ String.intercalate ", " items ++ "]"

private def jObj (fields : List (String × String)) : String :=
  "{" ++ String.intercalate ", " (fields.map fun (k, v) => jStr k ++ ": " ++ v) ++ "}"

private def jBound : IntBound → String
  | .negInf => jStr "-inf"
  | .posInf => jStr "+inf"
  | .fin z  => jInt z

private def jInterval : IntInterval → String
  | .bot => jObj [("is_bot", "true"), ("lo", "null"), ("hi", "null"), ("nz", "true")]
  | iv@(.range lo hi) =>
      jObj [("is_bot", "false"), ("lo", jBound lo), ("hi", jBound hi), ("nz", jBool iv.nz)]

private def jSymEq (e : SymEq) : String :=
  jList [jNat e.lhs, jNat e.rhs]

private def jENode (nd : ENode) : String :=
  jObj [ ("id", jNat nd.id)
       , ("head", jNat nd.head)
       , ("children", jList (nd.children.map jNat))
       , ("cost", jNat nd.cost) ]

/-! ### Golden Vector Definitions Across EA1–EA5 -/

private def emitIntervalVector (name : String) (i1 i2 : IntInterval) : String :=
  jObj [ ("name", jStr name)
       , ("i1", jInterval i1)
       , ("i2", jInterval i2)
       , ("meet", jInterval (i1.meet i2))
       , ("join", jInterval (i1.join i2))
       , ("widen", jInterval (i1.widen i2)) ]

private def intervalVectors : List String :=
  [ emitIntervalVector "ea1b_overlap_positive"
      (IntInterval.ofFinite 1 10) (IntInterval.ofFinite 3 7)
  , emitIntervalVector "ea1b_disjoint_empty_neg04"
      (IntInterval.ofFinite 0 2) (IntInterval.ofFinite 5 8)
  , emitIntervalVector "ea2a_join_bridge_neg03"
      (IntInterval.ofFinite 0 5) (IntInterval.ofFinite 6 10)
  , emitIntervalVector "ea2b_straddles_zero_bug1b"
      (IntInterval.ofFinite (-2) 3) (IntInterval.ofFinite (-5) 4)
  , emitIntervalVector "ea2b_strictly_negative_nz"
      (IntInterval.ofFinite (-10) (-1)) (IntInterval.ofFinite (-6) (-2))
  , emitIntervalVector "ea2b_strictly_positive_nz"
      (IntInterval.ofFinite 1 5) (IntInterval.ofFinite 2 9)
  , emitIntervalVector "ea1b_bot_left"
      .bot (IntInterval.ofFinite 4 9)
  , emitIntervalVector "ea1b_bot_right"
      (IntInterval.ofFinite (-3) (-1)) .bot
  , emitIntervalVector "ea2a_widen_upper_unbounded"
      (IntInterval.ofFinite 0 5) (IntInterval.ofFinite 0 8)
  , emitIntervalVector "ea2a_widen_lower_unbounded"
      (IntInterval.ofFinite (-2) 10) (IntInterval.ofFinite (-5) 10)
  , emitIntervalVector "ea1b_singleton_zero"
      (IntInterval.singleton 0) (IntInterval.ofFinite (-1) 1)
  , emitIntervalVector "ea1b_large_i64_safe"
      (IntInterval.ofFinite (-1000000) 2000000) (IntInterval.ofFinite 500000 3000000)
  ]

private def emitCFGJoinVector (name : String)
    (eqs1 eqs2 : List SymEq) (x1 x2 : IntInterval) : String :=
  let joinedEqs := checkCFGJoinEqs eqs1 eqs2
  let joinedX := x1.join x2
  jObj [ ("name", jStr name)
       , ("eqs_then", jList (eqs1.map jSymEq))
       , ("eqs_else", jList (eqs2.map jSymEq))
       , ("eqs_join", jList (joinedEqs.map jSymEq))
       , ("x_then", jInterval x1)
       , ("x_else", jInterval x2)
       , ("x_join", jInterval joinedX)
       , ("div_rewrite_safe_then", jBool x1.nz)
       , ("div_rewrite_safe_join", jBool joinedX.nz) ]

private def cfgJoinVectors : List String :=
  [ emitCFGJoinVector "bug1a_branch_local_eq_dropped"
      [⟨0, 1⟩, ⟨2, 3⟩] [⟨2, 3⟩]
      (IntInterval.ofFinite 1 5) (IntInterval.ofFinite (-2) 0)
  , emitCFGJoinVector "ea2a_common_eq_preserved"
      [⟨0, 1⟩, ⟨1, 2⟩] [⟨0, 1⟩, ⟨3, 4⟩]
      (IntInterval.ofFinite 2 4) (IntInterval.ofFinite 5 9)
  , emitCFGJoinVector "ea2b_both_branches_nonzero_positive"
      [⟨0, 2⟩] [⟨0, 2⟩]
      (IntInterval.ofFinite 1 3) (IntInterval.ofFinite 4 8)
  , emitCFGJoinVector "ea2b_opposite_sign_join_straddles_zero"
      [] []
      (IntInterval.ofFinite (-5) (-1)) (IntInterval.ofFinite 1 5)
  ]

private def graphDiamondCycle : BHypergraph :=
  { numClasses := 4
    nodes :=
      [ { id := 0, head := 0, children := [1, 2], cost := 1 }
      , { id := 1, head := 1, children := [3],    cost := 2 }
      , { id := 2, head := 2, children := [3],    cost := 2 }
      , { id := 3, head := 3, children := [],     cost := 1 }
      , { id := 4, head := 3, children := [0],    cost := 0 } -- cycle 3 -> 0 -> 1,2 -> 3 (local-dead!)
      ] }

private def graphDeepChainAndDeadSCC : BHypergraph :=
  { numClasses := 5
    nodes :=
      [ { id := 0, head := 0, children := [1],    cost := 1 }
      , { id := 1, head := 1, children := [2],    cost := 1 }
      , { id := 2, head := 2, children := [],     cost := 2 }
      , { id := 3, head := 0, children := [3],    cost := 0 } -- points to dead SCC {3,4}
      , { id := 4, head := 3, children := [4],    cost := 1 } -- dead SCC
      , { id := 5, head := 4, children := [3],    cost := 1 } -- dead SCC
      ] }

private def graphSixClassMixed : BHypergraph :=
  { numClasses := 6
    nodes :=
      [ { id := 0, head := 0, children := [1, 2], cost := 1 }
      , { id := 1, head := 1, children := [3],    cost := 1 }
      , { id := 2, head := 1, children := [2],    cost := 1 }
      , { id := 3, head := 2, children := [1],    cost := 2 }
      , { id := 4, head := 2, children := [4],    cost := 1 }
      , { id := 5, head := 3, children := [],     cost := 3 }
      , { id := 6, head := 4, children := [],     cost := 1 }
      , { id := 7, head := 5, children := [5],    cost := 1 }
      , { id := 8, head := 0, children := [5],    cost := 0 }
      ] }

private def emitBHypergraphVector (name : String) (H : BHypergraph) : String :=
  let mask := classifyLocalLiveMask H
  let pruned := (pruneLocalDead H).nodes.map (fun nd => nd.id)
  let reachByClass := (List.range H.numClasses).map fun forbid =>
    jList ((List.range H.numClasses).map fun u => jBool (bReachWithout H forbid u))
  let tiersByClass := (List.range H.numClasses).map fun forbid =>
    jList ((List.range H.numClasses).map fun u =>
      if bReachWithout H forbid u then jNat (discoveryTier H forbid u) else "-1")
  jObj [ ("name", jStr name)
       , ("num_classes", jNat H.numClasses)
       , ("nodes", jList (H.nodes.map jENode))
       , ("local_live_mask", jList (mask.map jBool))
       , ("pruned_node_ids", jList (pruned.map jNat))
       , ("b_reach_without_by_class", jList reachByClass)
       , ("discovery_tiers_by_class", jList tiersByClass) ]

private def bhypergraphVectors : List String :=
  [ emitBHypergraphVector "bug2_mutual_cycle" bug2MutualCycleGraph
  , emitBHypergraphVector "neg06_self_loop" selfLoopGraph
  , emitBHypergraphVector "witness_mixed_cycle" witnessMixedCycleGraph
  , emitBHypergraphVector "ea4b_tcf_graph" tcfGraph
  , emitBHypergraphVector "bug3_tcf_graph_broken" tcfGraphBroken
  , emitBHypergraphVector "diamond_with_backedge" graphDiamondCycle
  , emitBHypergraphVector "deep_chain_and_dead_scc" graphDeepChainAndDeadSCC
  , emitBHypergraphVector "six_class_mixed_tcf_and_dead" graphSixClassMixed
  ]

private def tcfDualCert : ExtractionCert :=
  { root := 0
    activeList := [0, 1, 2]
    choiceMap := [(0, tcfN0), (1, tcfN1Leaf), (2, tcfN2Use1)]
    rankMap := [(0, 2), (1, 0), (2, 1)]
    claimedCost := 11 }

private def tcfEqualRankForgeryCert : ExtractionCert :=
  { root := 0
    activeList := [0, 1, 2]
    choiceMap := [(0, tcfN0), (1, tcfN1Use2), (2, tcfN2Leaf)]
    rankMap := [(0, 2), (1, 1), (2, 1)]
    claimedCost := 3 }

private def tcfWrongCostCert : ExtractionCert :=
  { root := 0
    activeList := [0, 1, 2]
    choiceMap := [(0, tcfN0), (1, tcfN1Use2), (2, tcfN2Leaf)]
    rankMap := [(0, 2), (1, 1), (2, 0)]
    claimedCost := 2 }

private def tcfOOBCert : ExtractionCert :=
  { root := 0
    activeList := [0, 1, 2, 5]
    choiceMap := [(0, tcfN0), (1, tcfN1Use2), (2, tcfN2Leaf)]
    rankMap := [(0, 2), (1, 1), (2, 0)]
    claimedCost := 3 }

private def graphThreeCycle : BHypergraph :=
  { numClasses := 3
    nodes :=
      [ { id := 0, head := 0, children := [1], cost := 1 }
      , { id := 1, head := 1, children := [2], cost := 1 }
      , { id := 2, head := 2, children := [0], cost := 1 } ] }

private def threeCycleCheatCert : ExtractionCert :=
  { root := 0
    activeList := [0, 1, 2]
    choiceMap :=
      [ (0, { id := 0, head := 0, children := [1], cost := 1 })
      , (1, { id := 1, head := 1, children := [2], cost := 1 })
      , (2, { id := 2, head := 2, children := [0], cost := 1 }) ]
    rankMap := [(0, 2), (1, 1), (2, 0)]
    claimedCost := 3 }

private def emitExtractionVector (name : String) (H : BHypergraph) (cert : ExtractionCert) : String :=
  let ok := checkExtractionCert H cert
  let computed := certCost H cert
  jObj [ ("name", jStr name)
       , ("num_classes", jNat H.numClasses)
       , ("nodes", jList (H.nodes.map jENode))
       , ("root", jNat cert.root)
       , ("active_list", jList (cert.activeList.map jNat))
       , ("choice_map", jList (cert.choiceMap.map fun (c, nd) => jObj [("class", jNat c), ("node", jENode nd)]))
       , ("rank_map", jList (cert.rankMap.map fun (c, r) => jObj [("class", jNat c), ("rank", jNat r)]))
       , ("claimed_cost", jNat cert.claimedCost)
       , ("computed_cost", jNat computed)
       , ("accepted", jBool ok) ]

private def extractionVectors : List String :=
  [ emitExtractionVector "ea4b_tcf_optimal_cost3_accept" tcfGraph tcfOptCert
  , emitExtractionVector "ea4b_tcf_dual_cost11_accept" tcfGraph tcfDualCert
  , emitExtractionVector "bug4_tcf_cyclic_cheat_cost2_reject" tcfGraph tcfCyclicCheatCert
  , emitExtractionVector "atk07_equal_rank_forgery_reject" tcfGraph tcfEqualRankForgeryCert
  , emitExtractionVector "ea4c_wrong_claimed_cost_reject" tcfGraph tcfWrongCostCert
  , emitExtractionVector "atk10_oob_active_class_reject" tcfGraph tcfOOBCert
  , emitExtractionVector "bug3_broken_graph_deleted_node_reject" tcfGraphBroken tcfOptCert
  , emitExtractionVector "neg09_three_cycle_reject" graphThreeCycle threeCycleCheatCert
  ]

private def jRule (r : JustifiedRule) : String :=
  jObj [ ("guard", jNat r.guard)
       , ("premises", jList (r.premises.map jNat))
       , ("conclusion", jNat r.conclusion) ]

private def emitDRedVector (name : String) (rules : List JustifiedRule)
    (aliveGuards : List Nat) (numFacts steps : Nat) : String :=
  let mask := evalDRedMask rules aliveGuards numFacts steps
  jObj [ ("name", jStr name)
       , ("rules", jList (rules.map jRule))
       , ("alive_guards", jList (aliveGuards.map jNat))
       , ("num_facts", jNat numFacts)
       , ("steps", jNat steps)
       , ("surviving_mask", jList (mask.map jBool)) ]

private def chainDRedRules : List JustifiedRule :=
  [ { guard := 10, premises := [],  conclusion := 0 }
  , { guard := 11, premises := [0], conclusion := 1 }
  , { guard := 12, premises := [1], conclusion := 2 }
  , { guard := 13, premises := [0], conclusion := 2 }
  ]

private def dredVectors : List String :=
  [ emitDRedVector "bug5_single_guard_retracted" bug5Rules [] 1 4
  , emitDRedVector "bug5_single_guard_alive" bug5Rules [1] 1 4
  , emitDRedVector "ea5_alt_guard_survives_ghost_dies" witnessDRedRules [2] 2 4
  , emitDRedVector "ea5_both_guards_alive" witnessDRedRules [1, 2] 2 4
  , emitDRedVector "ea5_chain_mid_retracted_no_bridge" chainDRedRules [10, 12] 3 5
  , emitDRedVector "ea5_chain_mid_retracted_alt_bridge_saves_2" chainDRedRules [10, 12, 13] 3 5
  ]

def buildGoldenJson : String :=
  let body :=
    "{\n" ++
    "  \"schema_version\": \"eqabscert.golden.v1.0.0\",\n" ++
    "  \"lean_version\": \"4.37.0\",\n" ++
    "  \"interval_vectors\": [\n    " ++
      String.intercalate ",\n    " intervalVectors ++ "\n  ],\n" ++
    "  \"cfg_join_vectors\": [\n    " ++
      String.intercalate ",\n    " cfgJoinVectors ++ "\n  ],\n" ++
    "  \"bhypergraph_vectors\": [\n    " ++
      String.intercalate ",\n    " bhypergraphVectors ++ "\n  ],\n" ++
    "  \"extraction_cert_vectors\": [\n    " ++
      String.intercalate ",\n    " extractionVectors ++ "\n  ],\n" ++
    "  \"dred_vectors\": [\n    " ++
      String.intercalate ",\n    " dredVectors ++ "\n  ]\n" ++
    "}\n"
  body

end EqAbsCert.Golden

def main : IO Unit := do
  let cwd ← IO.currentDir
  let rootDir : System.FilePath :=
    if cwd.fileName == some "lean" then
      cwd.parent.getD cwd
    else
      cwd
  let artifactsDir := rootDir / "artifacts"
  IO.FS.createDirAll artifactsDir
  let jsonStr := EqAbsCert.Golden.buildGoldenJson
  let jsonBytes := jsonStr.toUTF8
  let digest := EqAbsCert.Golden.sha256Hex jsonBytes
  let jsonPath := artifactsDir / "golden_vectors.json"
  let shaPath := artifactsDir / "golden_vectors.json.sha256"
  IO.FS.writeBinFile jsonPath jsonBytes
  IO.FS.writeBinFile shaPath ((digest ++ "  golden_vectors.json\n").toUTF8)
  IO.println s!"Wrote {jsonPath} ({jsonBytes.size} bytes) sha256={digest}"
