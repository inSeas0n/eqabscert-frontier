<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
    <img alt="eqabscert-frontier — Verified Results Overview" src="assets/hero-light.svg" width="100%">
  </picture>
</p>

<!-- fleet:constellation:start -->
> **[@inSeas0n Research Constellation](https://github.com/inSeas0n)** · [Pillar III · Formal & Tools](https://jordanendres.com/systems#math-abstract) · `E-Graphs, Data, Prob & Tools` · Related: [`dred-egglog`](https://github.com/inSeas0n/dred-egglog) · [`datalog-guard-frontier`](https://github.com/inSeas0n/datalog-guard-frontier) · [`sqlcert-frontier`](https://github.com/inSeas0n/sqlcert-frontier) · [`einsumcert-frontier`](https://github.com/inSeas0n/einsumcert-frontier) · [Agent Index](llms.txt) · [Full Catalog](https://github.com/inSeas0n/inSeas0n/blob/main/docs/CATALOG.md)
<!-- fleet:constellation:end -->

> **Preprint (7 pp, CC-BY-4.0):** [Monograph & BibTeX](https://jordanendres.com/papers/eqabscert-frontier) · [Preprint PDF](https://jordanendres.com/papers/eqabscert-frontier.pdf) · TeX in [`paper/`](paper/main.tex)

# EqAbsCert `v1.0.0`

**Proof-Carrying Flow-Sensitive Abstract-Interpretation Equality Saturation & Lossless B-Hyperpath E-Graph Cycle Certifier**

[![License: MIT](https://img.shields.io/badge/Code_License-MIT-blue.svg)](LICENSE)
[![Data License: CC0 1.0](https://img.shields.io/badge/Proofs_%26_Vectors-CC0_1.0-lightgrey.svg)](LICENSE-DATA-CC0)
[![Lean 4.37.0](https://img.shields.io/badge/Lean-4.37.0_Pure--Init-success.svg)](lean/lean-toolchain)
[![GPU Usage: 0 B](https://img.shields.io/badge/GPU_VRAM-0_B_CPU--Only-informational.svg)](artifacts/phase1_report.json)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25314335.svg)](https://doi.org/10.5281/zenodo.25314335)
`EqAbsCert` unifies **flow-sensitive abstract-interpretation equality saturation over unstructured CFGs** (arXiv:2612.00698) with **lossless B-hypergraph e-graph cycle classification and topological-rank optimal DAG extraction** (arXiv:2612.04180) and **incremental justification-tracked DRed guard retraction**, backed by a **zero-Mathlib Pure-`Init` Lean `4.37.0` proof tower**, a **512-way bit-sliced C++20/AVX-512F native verification kernel**, a **4-way semantic-fidelity refinement harness**, a drop-in Python API + CLI, and a zero-dependency JSON-RPC 2.0 MCP server.

---

## Core Formal Laws (`EA1`–`EA5`) & Refuted Failure Modes (`BUG1a`–`BUG5`)

| Law | Mathematical Guarantee | Refuted Bug Mode | Lean `4.37.0` Module |
| :---: | :--- | :--- | :--- |
| **`EA1a` / `EA1b`** | Decreasing rewrite preservation of `γ(σ)` and exact Galois reduced-product interval meet `I₁ ⊓ I₂` (`max lo`, `min hi`) | Unsound interval shrinkage / unguarded congruence merge | `AbstractDomainCore.lean`, `FlowEqSatSoundness.lean` |
| **`EA2a` / `EA2b`** | Sound CFG join (`E₁ ∩ E₂`, `A₁ ⊔ A₂`), Cousot–Cousot widening, global post-fixpoint invariance, and `nz(A(x))`-guarded division cancellation `(x * y) / x = y` | **`BUG1a`** (branch-leaked `x = y` after merge); **`BUG1b`** (unguarded div-by-zero on `[-2, 3]`) | `FlowEqSatSoundness.lean` |
| **`EA3a` / `EA3b`** | Exact bi-directional `local-live` IFF theorem: e-node `n ∈ c` participates in a legal acyclic DAG of `c` **iff** all `ch(n) ⊆ R(H \ {c})`; lossless `local-dead` pruning | **`BUG2`** (mutual `local-dead` cycle `0 ↔ 1` without leaf escape) | `BHyperpathCycles.lean` |
| **`EA4a`–`EA4c`** | Lossless `root-context-dead` pruning, constructive **Topological Choice Freedom (TCF)** impossibility, and strict rank-certified acyclicity (`rk(child) < rk(parent)`) + exact DAG cost | **`BUG3`** (heuristic cycle-breaker drops optimal DAG cost `3`, forcing cost `11`); **`BUG4`** (cyclic extraction cheats cost `2 < 3`) | `CycleExtractionAndDRed.lean` |
| **`EA5`** | Incremental `DRed` guard retraction zero-ghost soundness & completeness | **`BUG5`** (stale ghost equality surviving after guard retraction) | `CycleExtractionAndDRed.lean` |

---

## Verification Summary (`v1.0.0` Live Receipts)

| Verification Gate | Verified Result | Artifact / Script |
| :--- | :--- | :--- |
| **Pure-`Init` Lean `4.37.0` Proof Tower** | **`64` audited theorems** (`25` zero-axiom, **`0` `Classical.choice`**, **`0` `sorryAx`**, **`0` `Lean.ofReduceBool`**, **`0` Mathlib**) | `lean/VerifyAxioms.lean` |
| **Failing Lean Negative Controls** | **`10 / 10`** reject on genuine Lean kernel elaboration (`rc = 1`) | `lean/neg/neg_01..neg_10.lean` |
| **Z3 `5.5.0` Symbolic Proofs & Witnesses** | **`28 / 28`** passed (`EA1a`–`EA5` SAT anti-vacuity + UNSAT laws incl. universal 4-class B-hypergraph IFF, plus `BUG1a`–`BUG5` witnesses) | `proofs/symbolic/verify_eqabscert_z3.py` |
| **4-Way Semantic-Fidelity Parity** | **`38 / 38`** golden vectors (`Lean 4.37.0 ↔ C++20/AVX-512F DLL ↔ Python/Z3 ↔ Concrete Oracle & Exhaustive Enumerator`), `0` mismatches | `artifacts/golden_vectors.json` (`sha256: 2f5ad999...9fb0e5`) |
| **Exhaustive Small-Cyclic-E-Graph Audit** | **`120`** cyclic e-graphs (`1,235` e-nodes): **`0` lost legal DAGs**, **`0` cyclic leaks**, **`0` parity/cost mismatches** (vs. greedy cycle-breaker failing `59/101` & suboptimal on `4/101`) | `artifacts/phase1_report.json` (Cohort A) |
| **Structured CFG / Cycle / Pipeline / DRed** | **`24 / 24`** passed (`8` flow-CFG, `8` cyclic e-graph, `4` combined CFG+extraction pipelines, `4` `DRed`) | `artifacts/phase1_report.json` (Cohort A) |
| **Read-Only Constellation Audit** | `3 / 3` passed (`dred-egglog`, `sqlcert-frontier`, `einsumcert-frontier`; `0` sibling writes; optimality gaps prevented: `+7`, `+10`, `+104` FLOPs) | `artifacts/phase1_report.json` (Cohort B) |
| **Adversarial Red-Team Suite** | **`12 / 12`** attacks (`ATK-01..ATK-12`) blocked fail-closed across **both** Python shim & MCP adapter (`3 / 3` positive controls accepted) | `artifacts/phase1_report.json` (Cohort C) |
| **Pytest / Ruff / Ty Hygiene** | **`21 / 21` pytest passed** (including live Lean `4.37.0` kernel checking of emitted extraction & `DRed` proofs), `0` `ruff` / `0` `ty` diagnostics | `tests/` |

---

## Performance Benchmarks (Ryzen 7 9800X3D, Strictly `0 B` GPU)

### 512-Way Bit-Sliced AVX-512F B-Hypergraph `local-dead` Sweep vs. Pure-Python (`0` Parity Mismatches)

| E-Classes | E-Nodes | `local-dead` Found | C++20 / AVX-512F (ms) | Pure-Python (ms) | Speedup | Bit-Exact Parity |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `64` | `107` | `32` | `0.0536` | `4.6524` | **`86.80×`** | `True` |
| `128` | `207` | `57` | `0.0917` | `16.1278` | **`175.88×`** | `True` |
| `256` | `414` | `116` | `0.1632` | `68.7279` | **`421.13×`** | `True` |
| `512` | `819` | `220` | `0.3346` | `273.0417` | **`816.02×`** | `True` |
| `1024` | `1643` | `446` | `0.4035` | `1110.6717` | **`2752.59×`** | `True` |
| `2048` | `3301` | `907` | **`1.3954`** | `4571.1374` | **`3275.86×`** | `True` |

### Incremental `DRed` Guard Retraction vs. Full Re-Saturation (`Zero-Ghost Exact Match`)

| Branches | Total Rules | Affected Rules Scanned | Incremental `DRed` (ms) | Full Re-Saturation (ms) | Speedup |
| :---: | :---: | :---: | :---: | :---: | :---: |
| `100` | `401` | `10` | `0.0092` | `0.1097` | **`11.92×`** |
| `500` | `2001` | `10` | `0.0095` | `0.5776` | **`60.80×`** |
| `2000` | `8001` | `10` | **`0.0225`** | `2.3675` | **`105.22×`** |

---

## Quickstart

### Python Drop-In API

```python
import eqabscert

# 1. Flow-sensitive CFG saturation with guarded division cancellation (EA2a / EA2b)
cfg_cert = eqabscert.saturate_cfg(
    """
if x > 0:
    r = (x * y) // x
else:
    r = (x * y) // x
""",
    init_intervals={"x": (-2, 5), "y": (1, 10)},
)
assert cfg_cert["post_fixpoint_valid"]

# 2. Lossless cycle pruning & rank-certified optimal DAG extraction (EA3 / EA4)
tcf_sexpr = """
(egraph
  (classes 3)
  (node 0 0 (1 2) 1 add)
  (node 1 1 (2) 1 f)
  (node 2 1 () 10 heavy)
  (node 3 2 (1) 0 g)
  (node 4 2 () 1 leaf))
"""
ext = eqabscert.extract_certified(tcf_sexpr, root=0, emit_lean=True)
assert ext["verified"] and ext["cert"]["claimed_cost"] == 3

# 3. Incremental DRed guard retraction (EA5)
dred = eqabscert.retract_guard(
    rules=[
        {"guard": 1, "premises": [], "conclusion": 0},
        {"guard": 2, "premises": [], "conclusion": 0},
        {"guard": 1, "premises": [0], "conclusion": 1},
    ],
    alive_guards=[1, 2],
    retracted_guards=[1],
    num_facts=2,
)
assert dred["zero_ghost_verified"] and dred["surviving_facts"] == [0]
```

### CLI & Zero-Dependency MCP Server

```powershell
# Verify 4-way golden vectors (Lean <-> C++20/AVX-512F DLL <-> Python <-> Concrete)
uv run --no-sync eqabscert verify-golden

# Run all 3 benchmark cohorts -> artifacts/phase1_report.json
uv run --no-sync python bench/run_all_cohorts.py

# Start stdio JSON-RPC 2.0 MCP server (exposes 6 fail-closed eqabs_* tools)
uv run --no-sync eqabscert-mcp
```

### Rebuilding Lean `4.37.0` Proofs & C++20/AVX-512F Native Kernel

Run Lean commands **sequentially** (`concurrency = 1`):

```powershell
lake -d lean build
Push-Location lean
lake env lean -D warningAsError=true -D warn.sorry=true VerifyAxioms.lean
lake env lean -D warningAsError=true -D warn.sorry=true --run EmitGoldenVectors.lean
Pop-Location
```

Compile the native AVX-512F DLL via Visual Studio 2022 BuildTools (`vcvars64.bat`):

```cmd
cl /nologo /O2 /arch:AVX512 /fp:precise /std:c++20 /LD /W3 csrc\eqabscert_core.cpp /Fe:artifacts\build\eqabscert_core.dll /Fo:artifacts\build\eqabscert_core.obj
```

---

## Repository Layout

- `lean/EqAbsCert/` — 5-module Pure-`Init` Lean `4.37.0` proof tower (`AbstractDomainCore.lean`, `FlowEqSatSoundness.lean`, `BHyperpathCycles.lean`, `CycleExtractionAndDRed.lean`, `InhabitationAndRefinement.lean`), plus `VerifyAxioms.lean`, `EmitGoldenVectors.lean`, and 10 failing negative controls `lean/neg/neg_01..neg_10.lean`.
- `proofs/symbolic/verify_eqabscert_z3.py` — Z3 `5.5.0` symbolic verification & concrete bug-witness suite (`28 / 28`).
- `csrc/eqabscert_core.{h,cpp}` — Zero-dependency C++20/AVX-512F bitset B-hypergraph, rank-DAG verifier, interval batch evaluator, and FIPS 180-4 SHA-256 kernel.
- `src/eqabscert/` — Python package (`ir`, `abs_interp`, `dred_retract`, `bhypergraph`, `concrete_oracle`, `lean_emitter`, `native_bridge`, `verify`, `shim`, `cli`, `mcp_adapter`).
- `bench/` — Cohort A (`4-way parity`, `120` exhaustive cyclic e-graphs, `24` structured benchmarks), Cohort B (read-only constellation audit, `DRed` & AVX-512F scaling), and Cohort C (`12/12` red-team attacks).
- `tests/` — Comprehensive `pytest` suite (`21` tests covering 4-way parity, CFG/DRed, cyclic extraction, red-team/MCP, and sequential Lean `4.37.0` verification).
- `artifacts/` — Lean-emitted `golden_vectors.json` + `.sha256`, `phase1_report.json`, and compiled `build/eqabscert_core.dll`.

---

## Authorship, Licensing & Non-Affiliation Disclaimer

- **Author:** Jordan D. Endres (Independent Researcher; ORCID [`0009-0007-1081-324X`](https://orcid.org/0009-0007-1081-324X); [`jordanendres.com`](https://jordanendres.com); `jdendres93@gmail.com`).
- **AI Assistance:** Portions of the implementation, proof engineering, and test scaffolding were developed with assistance from Gemini 4 Neon xHigh, with all formal theorems, compiled kernels, golden vectors, and red-team suites independently machine-verified by the Lean `4.37.0` kernel, Z3 `5.5.0`, MSVC C++20/AVX-512F, and human review.
- **Licenses:** Source code is dual-licensed under the **MIT License** ([`LICENSE`](LICENSE)); formal proofs, golden vectors, and benchmark datasets are dedicated to the public domain under **CC0 1.0 Universal** ([`LICENSE-DATA-CC0`](LICENSE-DATA-CC0)).
- **Non-Affiliation Disclaimer:** This project is an independent research artifact by Jordan D. Endres. It is not affiliated with, endorsed by, sponsored by, or officially connected with Google LLC, Google DeepMind, Alphabet Inc., Springer Nature, Nature Portfolio, or any of their subsidiaries or affiliates. All product, framework, and benchmark names remain the property of their respective owners.
