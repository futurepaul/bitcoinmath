# Track 13 (`SpaDay 2`: Exact Unrestricted `MC(TruncMul₄) = MC(CycMul₄) = 8`) — Lean 4 Verification Status

- **Source file:** [Track13.lean](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track13.lean) (`8,496` lines, SHA-256 `1382d1946b730dc3ac15bafd64151d27c47d5ba2eb217e867dddd9673dfc226a`, Lean `v4.36.0` + Mathlib4 `v4.36.0`, 100% self-contained importing only Mathlib4)
- **Verification command:** `cd /home/futurepaul/.t3/projects/rhofloor && lake env lean RhoFloor/Frontier/Track13.lean`
- **Status:** **PASS — exit code `0`, ZERO errors, ZERO warnings, ZERO output (`27s`), ZERO `sorry`, ZERO `admit`, ZERO custom `axiom`, ZERO `native_decide`, ZERO `maxHeartbeats` overrides.**
- **Axiom audit:** All **29** headline and core-machinery theorems audited via `#print axioms` (`lake env lean --stdin`); **every single theorem depends strictly on `[propext, Classical.choice, Quot.sound]`.**
- **Standalone / Oracle-Free Status & Honest `decide` Footprint:** **100% unconditional inside Lean 4** with **zero external C++/SAT oracles** and **zero `native_decide`**. The earlier 512-case `Alt5` `decide` enumeration has been **completely eliminated** and replaced by Astra-6.3's analytic Pfaffian linear-functional proof (`a2_pf4_linear_eq`, `a2_rk2_mask_hyperplane`, `a2_no_4_rk2_span`). All remaining kernel `decide` invocations across the file (`60` grep matches total, including the docstring line `zero-native_decide`) consist of:
  1. `pf4_mat_inv` ([Track13.lean:5516](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track13.lean#L5516)): explicit 4×4 inverse verification over the 64 six-bit skew-symmetric patterns in `ZMod 2`.
  2. `trunc4_c2_rk6_inv` & `trunc4_c2_polarMat_eq` ([Track13.lean:8075](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track13.lean#L8075), [Track13.lean:8093](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track13.lean#L8093)): 4-case 6×6 inverse and polar-matrix verifications over `(c₀, c₁) ∈ (ZMod 2)²`.
  3. Small local kernel `decide` lemmas and subgoals scattered through the file (2–4 bit `ZMod 2` / `chi` identities, concrete `Fin` index disequalities, and small numeric facts such as `¬ 4 ≤ 2`).
- **Model alignment & formalization scope:**
  - `Vec`, `BFun`, `MCCircuit`, `MCCircuit.eval`, `MCCircuit.computes`, `HasDepth1QMC`, `truncMul4`, and `cycMul4` match [SpaDay.lean](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/SpaDay.lean) exactly.
  - `truncToCyc` ([Track13.lean:8447](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track13.lean#L8447)) is an explicit involutive `𝔽₂`-linear change of coordinates satisfying the multiplication identity `truncMul4_eq_cycMul4_comp` ([Track13.lean:8454](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track13.lean#L8454)). No `RingEquiv` declaration or separate bilinear-rank / tensor-rank definition is formalized in `Track13.lean`; equality with bilinear rank $R = 8$ follows mathematically from the separated 8-product witnesses (`mc_truncMul4_le_8`, `mc_cycMul4_le_8`) and the unrestricted lower bounds (`mc_truncMul4_ge_8`, `mc_cycMul4_ge_8`).
  - `Track13.lean` proves `MC ≥ 7` on all `252` non-exceptional hyperplane normals (`w ∉ span{a₀, b₀}`) and handles the `3` exceptional directions `{a₀, b₀, a₀ + b₀}` via `circuit_collapse_outside_span2`; it does **not** formalize exact multiplicative complexities of individual hyperplane restrictions (for example, `a₀ = 0` collapses to `t · TruncMul₃` plus a dummy input, which has `MC = 5`, and `a₀ = a₃ = 0` is computable in 4 ANDs).

---

## Headline Results

$$\mathbf{MC(\operatorname{TruncMul}_4) \;=\; qMC(\operatorname{TruncMul}_4) \;=\; 8}$$

$$\mathbf{MC(\operatorname{CycMul}_4) \;=\; qMC(\operatorname{CycMul}_4) \;=\; 8}$$

(matching the known bilinear rank $R_{\mathbb{F}_2}(\operatorname{TruncMul}_4) = R_{\mathbb{F}_2}(\operatorname{CycMul}_4) = 8$), where $\operatorname{TruncMul}_4 : \mathbb{F}_2^8 \to \mathbb{F}_2^4$ is four-term truncated binary polynomial multiplication in $\mathbb{F}_2[t]/(t^4)$ (`truncMul4`) and $\operatorname{CycMul}_4 : \mathbb{F}_2^8 \to \mathbb{F}_2^4$ is length-four binary cyclic convolution in $\mathbb{F}_2[x]/(x^4 + 1)$ (`cycMul4`). Unrestricted arbitrary-depth nonlinear Boolean circuits over $\{\oplus, \wedge, 1\}$ **cannot** beat depth-1 quadratic multiplicative complexity `8` on either map.

---

## Theorem Index

### 1. Headline Exact-MC Theorems (`TruncMul₄` & `CycMul₄`)

| Tag | Lean Theorem / Def | Location | Statement |
|---|---|---|---|
| `[HEADLINE-LB]` | `mc_truncMul4_ge_8` | [Track13.lean:8370](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track13.lean#L8370) | **Unrestricted Lower Bound:** For every arbitrary-depth `MCCircuit 8 4` computing `truncMul4`, `8 ≤ C.mcSize`. |
| `[HEADLINE-UB]` | `mc_truncMul4_le_8` | [Track13.lean:3583](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track13.lean#L3583) | **Matching Depth-1 Upper Bound:** `HasDepth1QMC truncMul4 8` (explicit separated 8-product witness). |
| `[HEADLINE-QMC]` | `not_qmc_truncMul4_7` | [Track13.lean:8441](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track13.lean#L8441) | **Depth-1 Lower Bound Corollary:** `¬ HasDepth1QMC truncMul4 7`. |
| `[CYC-COORD]` | `truncToCyc` / `truncMul4_eq_cycMul4_comp` | [Track13.lean:8447](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track13.lean#L8447), [Track13.lean:8454](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track13.lean#L8454) | Explicit involutive `𝔽₂`-linear coordinate change (`t = x + 1` on each 4-block) satisfying the multiplication identity `truncMul4 = cycMul4 ∘ truncToCyc` (up to an explicit invertible output matrix). |
| `[CYC-LB]` | `mc_cycMul4_ge_8` | [Track13.lean:8477](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track13.lean#L8477) | **Unrestricted Lower Bound:** For every arbitrary-depth `MCCircuit 8 4` computing `cycMul4`, `8 ≤ C.mcSize`. |
| `[CYC-UB]` | `mc_cycMul4_le_8` | [Track13.lean:3633](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track13.lean#L3633) | **Matching Depth-1 Upper Bound:** `HasDepth1QMC cycMul4 8` (explicit separated 8-product witness). |
| `[CYC-QMC]` | `not_qmc_cycMul4_7` | [Track13.lean:8491](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track13.lean#L8491) | **Depth-1 Lower Bound Corollary:** `¬ HasDepth1QMC cycMul4 7`. |

---

### 2. General Circuit-Elimination & Rigidity Machinery (Reusable Beyond `TruncMul₄`)

| Tag | Lean Theorem | Location | Statement |
|---|---|---|---|
| `[RIGID-0]` | `zero_slack_rigidity` | [Track13.lean:3254](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track13.lean#L3254) | Zero-slack rigidity (embedded from `SpaDay.lean`): an `outDim F`-AND unrestricted circuit computing quadratic `F` forces `HasDepth1QMC F (outDim F)`. |
| `[RIGID-1]` | `slack1_rigidity_d_le_4` | [Track13.lean:2135](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track13.lean#L2135) | Slack-1 rigidity for `outDim F ≤ 4` (embedded from `SpaDay.lean`; implied by Yu Yoshimuta's 5-AND transfer theorem): an `(outDim F + 1)`-AND circuit computing quadratic `F` forces `HasDepth1QMC F (outDim F + 1)`. |
| `[LB-INCR]` | `circuit_collapse_outside_span2` | [Track13.lean:4004](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track13.lean#L4004) | **Lower-Bound Increment Outside a 2D Dual Span:** For `k ≥ 2`, if `F : Fin m → BFun (n + 1)` satisfies BOTH the full-space lower bound `MC(F) ≥ k` AND the hyperplane lower bound `MC(F|_H) ≥ k` on every injective affine hyperplane embedding orthogonal to any nonzero `w ∉ span{u, v}`, then `MC(F) ≥ k + 1`. Handles the 3 exceptional directions `{a₀, b₀, a₀ + b₀}` without requiring `MC ≥ k` on those 3 hyperplanes. |
| `[SUBSPACE-ELIM]` | `circuit_elim_subspace` | [Track13.lean:4596](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track13.lean#L4596) | **Multi-Variable Nonlinear Subspace Elimination:** Generalizes Lemma 1 of Yuki Obuchi's `F2MM₂ = 7` proof to multi-variable subspace elimination while retaining substituted outputs. Requires affine dependence `F_j(x, z) = F₀_j(x) + ∑_{t < r} z_t T_{j, t}(x)` on the eliminated variables `z ∈ 𝔽₂ʳ` AND directional nondegeneracy (`∀ v ≠ 0, ∃ j₀, ∑_t v_t T_{j₀, t}` non-constant), yielding `r ≤ C.mcSize` and a circuit of size `C.mcSize - r` computing a possibly nonlinear graph restriction `x ↦ F(x, f(x))`. |
| `[PF4-RANK]` | `pf4_eq_one_imp_rank_ge_4` | [Track13.lean:5526](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track13.lean#L5526) | **Universal 4×4 Pfaffian Rank Certifier:** Over `𝔽₂`, any alternating matrix `M` with a 4×4 principal submatrix satisfying `pf4 = 1` (`s01*s23 + s02*s13 + s03*s12 = 1`) has `Matrix.rank M ≥ 4`. |
| `[COND-A]` | `ker5_no_condA` / `not_qmc5_of_condA` | [Track13.lean:7814](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track13.lean#L7814), [Track13.lean:7926](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track13.lean#L7926) | **Universal `𝔽₂⁵` Parity Obstruction (Cond A):** If a 4-output quadratic map `F` on `𝔽₂^n` with `outDim F = 4` has `c₀` as its unique nonzero rank-`≤ 2` linear combination AND two distinct cosets `{a, a + c₀}`, `{b, b + c₀}` all having rank `≥ 6`, then **`¬ HasDepth1QMC F 5`** (hence by `slack1_rigidity_d_le_4`, **`MC(F) ≥ 6`** unrestricted). |

---

### 3. Orbit-by-Orbit Hyperplane & Codim-2 Lower Bounds on `TruncMul₄`

| Orbit Family | Lean Theorem | Location | Statement |
|---|---|---|---|
| **`Aut(TruncMul₄)`** | `trunc4_orbit_normalize` | [Track13.lean:7332](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track13.lean#L7332) | Constructive orbit classification of **all `252` non-exceptional normals** `w ∉ span{a₀, b₀}` under the unit-and-swap subgroup of order **`2 · 8² = 128`** (`swapAB`, `mulUnitA`, `mulUnitB`): partitions all `252` normals into **`3 + 4 + 5 = 12`** representative orbits (`12` `a₁`-type + `48` `a₂`-type + `192` `a₃`-type = `252`). |
| **`a₁` Hyperplanes** | `mc_trunc4_a1_type1_ge_7` / `mc_trunc4_a1_type2_ge_7` | [Track13.lean:5210](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track13.lean#L5210), [Track13.lean:5271](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track13.lean#L5271) | All `3` `a₁`-type hyperplane orbit representatives (`a₁`, `a₁ + b₀`, `a₁ + b₁`) satisfy **`MC ≥ 7`** (3-variable elimination via `circuit_elim_subspace` down to 4 independent outputs mod affine on `𝔽₂⁴`). |
| **`a₁ ∩ a₃` Codim-2** | `mc_trunc4_a1_type1_inter_a3_ge_6` / `mc_trunc4_a1_type2_inter_a3_ge_6` | [Track13.lean:5344](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track13.lean#L5344), [Track13.lean:5420](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track13.lean#L5420) | All `a₁ ∩ a₃` codim-2 subspaces satisfy **`MC ≥ 6`** unrestricted. |
| **`a₂` Analytic Pfaffian Core** | `a2_pf4_linear_eq`, `a2_rk2_mask_hyperplane`, `a2_no_4_rk2_span` | [Track13.lean:5724](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track13.lean#L5724), [Track13.lean:5737](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track13.lean#L5737), [Track13.lean:5767](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track13.lean#L5767) | **100% Analytic Rank-2 Span Obstruction (incorporating Astra-6.3's simplification):** For any alternating 5×5 matrix `M₃` with `M₃ 1 3 = 0` and `M₃ 1 4 = 1` (no condition on `M₃ 3 4` needed), the `(0,1,3,4)` Pfaffian yields the exact linear relation `b + (1 + M₃ 0 4)*c + (M₃ 0 3 + M₃ 0 1 * M₃ 3 4)*d = 0` on all rank-`≤ 2` masks, proving no 4 rank-`≤ 2` matrices can span `(polarMat a2C0, polarMat a2C1, polarMat (a2C2 opt), M₃)`. Completely eliminates the earlier 512-case `Alt5` enumeration! |
| **`a₂` 4-AND Core** | `biasSum_a2C0_mul_aff`, `no_4and_a2_hole1`, `no_4and_a2_hole2`, `no_4and_a2_subproblem` | [Track13.lean:5869](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track13.lean#L5869), [Track13.lean:5977](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track13.lean#L5977), [Track13.lean:6023](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track13.lean#L6023), [Track13.lean:6753](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track13.lean#L6753) | **Zero-Slack + Strict-Bias 4-AND Impossibility on `𝔽₂⁵`:** Proves no unrestricted 4-AND circuit computes `a2SubMap opt f₁ f₂` for arbitrary (possibly non-quadratic) `f₁, f₂ : BFun 5`. Hole #1 (`c̃₃` quadratic) follows from `zero_slack_rigidity` + `a2_no_4_rk2_span`; Hole #2 (`c̃₃` non-quadratic) collapses to `a2_no_4_rk2_span` via `biasSum_a2C0_mul_aff`, `nested_depth2_all_variants`, and `strict_bias_colliding_rank_le_2` (with basis change `q₂ = h₂ + h₁` in gate 3). |
| **`a₂` Hyperplanes** | `mc_trunc4_a2_ge_7` | [Track13.lean:6787](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track13.lean#L6787) | All `4` `a₂`-type hyperplane orbit representatives (`48` normals) satisfy **`MC ≥ 7`** unrestricted. |
| **`a₂ ∩ a₃` Codim-2** | `mc_trunc4_a2_inter_a3_ge_6` | [Track13.lean:6895](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track13.lean#L6895) | All `a₂ ∩ a₃` codim-2 subspaces satisfy **`MC ≥ 6`** unrestricted. |
| **`a₃` Codim-2 (`w 6 = 0`)** | `mc_trunc4_a3_inter_non_a3_ge_6` | [Track13.lean:7666](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track13.lean#L7666) | **Unified `w 6 = 0` Lift (`300` pairs):** Explicitly excludes the 3 exceptional directions `{a₀, b₀, a₀ + b₀}` via `hnt : w₂ 1 = 1 ∨ w₂ 2 = 1 ∨ w₂ 5 = 1 ∨ w₂ 6 = 1`. Every `(outer representative, inner normal)` pair with `w 6 = 0` lifts to a zero-`(a₃, b₃)` non-exceptional hyperplane in `𝔽₂⁸`, normalized via `trunc4_orbit_normalize` to `a₁ ∩ a₃` or `a₂ ∩ a₃` (`MC ≥ 6`). *(The `300 + 320 = 620` count enumerates `(outer rep, inner normal)` pairs, which may repeat ambient 6D subspaces.)* |
| **`a₃` Codim-2 (`w 6 = 1`)** | `mc_trunc4_a3_inter_k6_ge_6` | [Track13.lean:8110](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track13.lean#L8110) | **Unified `w 6 = 1` Cond-A Kill (`320` pairs):** All `5` `a₃`-orbit representatives × all `64` inner hyperplanes `b₃ = k · x` (`320` `(outer rep, inner normal)` pairs) satisfy Cond A uniformly and analytically via 3 `(r, k)`-independent `pf4` minors `(1,2,4,5)`, `(0,1,4,5)`, `(0,1,3,4)` and 4 `(r, k)`-independent 6×6 inverses `trunc4_c2_rk6_inv`, yielding **`MC ≥ 6`** via `not_qmc5_of_condA` + `slack1_rigidity_d_le_4`. |
| **`a₃` Hyperplanes** | `mc_trunc4_a3_ge_7` | [Track13.lean:8261](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track13.lean#L8261) | All `5` `a₃`-type hyperplane orbit representatives (`192` normals) satisfy **`MC ≥ 7`** unrestricted (applying `circuit_collapse_outside_span2` at `k = 6` for the inner `{a₀, b₀, a₀ + b₀}` directions). |

---

## Verification & Audit Logs

### 1. Standalone Lean 4 Check
```text
$ cd /home/futurepaul/.t3/projects/rhofloor && lake env lean RhoFloor/Frontier/Track13.lean
(exit code 0, 27s, zero output — zero errors, zero warnings)
```

### 2. Forbidden-Token Scan
```text
$ grep -nE '\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|set_option)\b' RhoFloor/Frontier/Track13.lean
10:Self-contained, pure-Mathlib, zero-`sorry`, zero-`native_decide` Lean 4 proof establishing:
38:set_option autoImplicit false
39:set_option relaxedAutoImplicit false
```
Zero occurrences of `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, or `maxHeartbeats` anywhere in code.

### 3. Verbatim `#print axioms` Audit Output (`29` Theorems)
Verified by piping [Track13.lean](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track13.lean) followed by 29 `#print axioms` statements into `lake env lean --stdin` (exit code `0`, `25s`):

```text
'RhoFloor.Frontier.Track13.mc_truncMul4_ge_8' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track13.mc_truncMul4_le_8' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track13.not_qmc_truncMul4_7' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track13.mc_cycMul4_ge_8' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track13.mc_cycMul4_le_8' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track13.not_qmc_cycMul4_7' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track13.zero_slack_rigidity' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track13.slack1_rigidity_d_le_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track13.circuit_collapse_outside_span2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track13.circuit_elim_subspace' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track13.mc_trunc4_a1_type1_ge_7' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track13.mc_trunc4_a1_type2_ge_7' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track13.mc_trunc4_a1_type1_inter_a3_ge_6' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track13.mc_trunc4_a1_type2_inter_a3_ge_6' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track13.pf4_eq_one_imp_rank_ge_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track13.a2_pf4_linear_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track13.a2_rk2_mask_hyperplane' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track13.a2_no_4_rk2_span' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track13.biasSum_a2C0_mul_aff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track13.no_4and_a2_subproblem' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track13.mc_trunc4_a2_ge_7' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track13.mc_trunc4_a2_inter_a3_ge_6' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track13.trunc4_orbit_normalize' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track13.mc_trunc4_a3_inter_non_a3_ge_6' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track13.ker5_no_condA' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track13.not_qmc5_of_condA' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track13.mc_trunc4_a3_inter_k6_ge_6' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track13.mc_trunc4_a3_ge_7' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track13.truncMul4_eq_cycMul4_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## Honest Literature Attribution & Novelty Scope

- **Known bilinear-complexity prior art:**
  - Classical polynomial and cyclic convolution bilinear bounds: Winograd; Averbuch–Galil–Winograd; Cenk–Özbudak.
  - Exact bilinear rank tables over `𝔽₂` ($R(\operatorname{TruncMul}_4) = R(\operatorname{CycMul}_4) = 8$): Wang (`arXiv:2603.07280`, Tables 5–6).
- **Known unrestricted Boolean multiplicative-complexity prior art:**
  - **Boyar–Find (`arXiv:1407.6169`) / Find–Peralta:** multiplicative complexity foundations and low-gate quadratic / small-function lower bounds.
  - **Yuki Obuchi:** `MC(F2MM₂) = 7` hand proof (with Tulsyan–Obuchi; Lemma 1 already contains the central nonlinear variable-substitution idea that `circuit_elim_subspace` generalizes to multi-variable subspace elimination while retaining substituted outputs; self-contained Lean proof in [SpaDay.lean](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/SpaDay.lean)), `MC(GF(16)) = 9` (note: already `MC = 9` on 8 inputs and 4 outputs), and the earlier `d = 5` slack-1 separation (`ObuchiYuki/quadratic-mc-gap`).
  - **Yu Yoshimuta** (`my-name-is-yu/math`, credited in `CITATION.cff` of the `ObuchiYuki/math` fork): the `d = 4` slack-2 separation (`four-output-gap`, `MC = 6 < qMC = 7`), the 5-AND transfer theorem (`small-budget/STRUCTURE.md`, implying `slack1_rigidity_d_le_4`), and the light-representative / single-high-degree-direction mechanism (which has substantial conceptual overlap with our strict-bias collision mechanism).
  - **Morse (`arXiv:2608.30238`):** `MC(Mul₄) = 9` for the 7-output full binary polynomial product.
  - **Alhodali–Morse (`arXiv:2611.15992`):** multiplicative complexity of integer low-half multiplication (with carries).
- **Novelty of Track 13:**
  - *To the best of our knowledge, this is the first exact determination of unrestricted Boolean multiplicative complexity for four-term truncated binary polynomial multiplication, equivalently length-four binary cyclic convolution* (`MC(TruncMul₄) = MC(CycMul₄) = 8`), 100% Lean-4-verified without external C++/SAT oracles.
  - Analytic Pfaffian upgrade (`a2_pf4_linear_eq`, `a2_rk2_mask_hyperplane`, `a2_no_4_rk2_span`) explicitly credits **Astra-6.3** for eliminating the earlier 512-case `Alt5` `decide` enumeration.
- **Companion Track 13 files:**
  - [BRIEF.md](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track13_truncmul4_7_vs_8/BRIEF.md)
  - [PROOF_DRAFT.md](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track13_truncmul4_7_vs_8/PROOF_DRAFT.md)
