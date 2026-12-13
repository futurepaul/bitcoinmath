# Track 8 ("Erase Cubic Wires and Keep a Smaller Multiplier") — Lean 4 Verification Status

- **Source file:** [Track8.lean](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track8.lean) (`5,667` lines, Lean `v4.36.0` + Mathlib4 `v4.36.0`, 100% self-contained importing only Mathlib4)
- **Verification command:** `cd /home/futurepaul/.t3/projects/rhofloor && lake env lean RhoFloor/Frontier/Track8.lean`
- **Status:** **PASS — exit code `0`, ZERO errors, ZERO warnings, ZERO `sorry`, ZERO custom `axiom`, ZERO `native_decide`.**
- **Axiom audit:** All **26** headline theorems audited via `#print axioms` (`lake env lean --stdin`); **every single theorem depends strictly on `[propext, Classical.choice, Quot.sound]`.**
- **Local vs. External Scope:** `Track8.lean` locally verifies Step B (`stepB_mm_extraction_ceilSqrt`), Step A (`stepA_deg3_program_erasure`, `stepA_two_cuts_sharp_witness`), tensor-rank monotonicity (`f2MMTensorRank_mono`), the unconditional degree-3 reduction (`track8_deg3_mc_f2mm_ge_half_tensor_rank`), the transitivity plug-in wrapper (`track8_deg3_mc_f2mm_of_tensor_rank_lb`), the unbounded-degree affine-stepped peeling theorem (`guitar_harmonics_affine_stepped_unbounded_tensor_rank_le`), and the exact three-way Degree-4 Wall (`deg4_wall_affine_subspace_resists_lt_r_cuts`, `deg4_wall_killed_by_r_cuts`, `deg4_wall_three_operand_types`). The external OpenAI Act I tensor-rank lower bound ($\omega_{\mathbb{F}_2} = 9/4$ / finite-size $R_{\mathbb{F}_2}(\mathrm{MM}_k) \ge k^{9/4}$) is **not** imported into `Track8.lean`; it plugs externally into `track8_deg3_mc_f2mm_of_tensor_rank_lb`.
- **Model alignment:** `MCAffine`, `MCGate`, `MCProgram`, `MCCircuit`, `f2MMRect`, `f2MM`, `F2MMBilinearDecomp`, and `f2MMTensorRank` in [Track8.lean](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track8.lean#L131-L420) match [Track3Bridge.lean](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track3Bridge.lean) and `/home/futurepaul/dev/math/mul-mc-all-n/MulMCAllN/CircuitModel.lean`.

---

## Theorem Index (`[FOUNDATION]`, `[ADVANCE B]`, `[ADVANCE A]`, `[MAIN THEOREM]`, `[GUITAR HARMONICS]`)

### `[FOUNDATION]` Tensor-Rank Interface

| Tag | Lean Theorem | Location | Statement |
|---|---|---|---|
| `[FOUNDATION]` | `f2MMTensorRank_mono` | [Track8.lean:405](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track8.lean#L405) | **Rank monotonicity:** If `k₁ ≤ k₂`, then `f2MMTensorRank k₁ ≤ f2MMTensorRank k₂` (proved by restricting an optimal `F2MMBilinearDecomp k₂ R` to the top-left `k₁ × k₁` subblock, with nonemptiness certified by the explicit schoolbook decomposition `f2MMBilinearDecomp_schoolbook`). |

---

### `[ADVANCE B]` Standalone Matrix Multiplication Extraction Under `h` Linear Constraints

| Tag | Lean Theorem | Location | Statement |
|---|---|---|---|
| `[ADVANCE B1]` | `stepB_exists_row_cuts_max_rank_le` | [Track8.lean:903](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track8.lean#L903) | **Pure integer double-counting (no probability/reals, exact for `ℓ = 0` and `ℓ ≥ 1`):** For any matrix subspace `H ≤ 𝔽₂^{n×n}` with `dim H ≤ ℓ²`, there exists a tuple `u : Fin ℓ → 𝔽₂^n` such that every `M ∈ H` with `Mᵀ u_a = 0` for all `a` has `Matrix.rank M ≤ ℓ`. |
| `[ADVANCE B2]` | `stepB_one_sided_correction` | [Track8.lean:1081](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track8.lean#L1081) | **One-sided linear correction over `𝔽₂`:** For any `H ≤ 𝔽₂^{n×n}` with `dim H ≤ ℓ²`, there exist subspaces `U, W ≤ 𝔽₂^n` with `dim U ≤ 2ℓ`, `dim W ≤ ℓ`, and a linear map `Γ : dataSubspace W^⊥ →ₗ corrSubspace U` such that `M · (A₀ + Γ A₀) = 0` for all `M ∈ H` and all `A₀` with rows in `W^⊥`. |
| `[ADVANCE B3]` | `exists_outer_proj_right_inv` | [Track8.lean:1243](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track8.lean#L1243) | For `U ≤ 𝔽₂^n` with `dim U ≤ 2ℓ` and `k = n - 2ℓ`, constructs `P ∈ 𝔽₂^{k×n}` (rows in `U^⊥`) and `L ∈ 𝔽₂^{n×k}` with `P * L = I_k`. |
| `[ADVANCE B4]` | `exists_inner_dual_lists` | [Track8.lean:1297](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track8.lean#L1297) | **Handles `𝔽₂` self-orthogonality:** For `W_A, W_B ≤ 𝔽₂^n` with `dim W_A, dim W_B ≤ ℓ` and `k = n - 2ℓ`, constructs `S ∈ 𝔽₂^{k×n}` (rows in `W_A^⊥`) and `T ∈ 𝔽₂^{n×k}` (cols in `W_B^⊥`) with `S * T = I_k`. |
| `[ADVANCE B]` | `stepB_mm_extraction` | [Track8.lean:1406](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track8.lean#L1406) | **Standalone Step B Theorem:** Given `h ≤ ℓ²` arbitrary homogeneous linear functionals `f_s : 𝔽₂^{n×n} × 𝔽₂^{n×n} →ₗ 𝔽₂` and `k = n - 2ℓ` (in `ℕ`, i.e., `max(0, n - 2ℓ)`), there exist linear maps `Φ_A, Φ_B : 𝔽₂^{k×k} →ₗ 𝔽₂^{n×n}` and matrices `P ∈ 𝔽₂^{k×n}`, `Q ∈ 𝔽₂^{n×k}` such that `f_s (Φ_A X, Φ_B Y) = 0` for all `s, X, Y` and `P * (Φ_A X * Φ_B Y) * Q = X * Y` identically. |
| `[ADVANCE B']` | `stepB_mm_extraction_ceilSqrt` | [Track8.lean:1575](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track8.lean#L1575) | Specialization of `stepB_mm_extraction` to `ℓ = ceilSqrt h` (`k = n - 2 * ceilSqrt h`), holding for ALL `n, h : ℕ` with zero side conditions. |

---

### `[ADVANCE A]` Purely Linear Symplectic Basis & Two-Cut Cubic Erasure

| Tag | Lean Theorem | Location | Statement |
|---|---|---|---|
| `[ADVANCE A1]` | `symplectic_linear_basis` | [Track8.lean:1924](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track8.lean#L1924) | **Purely linear symplectic normal form (no affine shift):** For every `IsDegLe 2 u` on `𝔽₂^N`, there exist `2r ≤ N`, a linear automorphism `Φ : 𝔽₂^N ≃ₗ 𝔽₂^N`, a linear form `α`, and `c ∈ 𝔽₂` such that `u (Φ y) = ∑_{i < r} y_{2i} y_{2i+1} + α y + c`. |
| `[ADVANCE A2]` | `sympQuad_wedge_zero_extract` | [Track8.lean:2378](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track8.lean#L2378) | **Exact degree-4 wedge classification via 4th discrete derivatives:** If `deg(sympQuad r * B) ≤ 3`, then: for `r ≥ 3`, `B ∈ {0, sympQuad r}`; for `r = 2`, `B` is supported on `{0,1,2,3}` with `b₀₁ = b₂₃` (yielding the exact pointwise identity `A · B = (ℓ_B + c_B) · A`). |
| `[ADVANCE A]` | `stepA_single_cubic_two_cuts` | [Track8.lean:2613](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track8.lean#L2613) | **Core Single-Gate Step A Lemma:** If `deg u ≤ 2`, `deg v ≤ 2`, and `deg(u * v) ≤ 3` on `𝔽₂^N`, there exist TWO homogeneous linear functionals `L₁, L₂` such that `deg((u * v)|_{ker L₁ ∩ ker L₂}) ≤ 2` (covers all Dickson ranks `0, 2, 4, ≥ 6` and all constant/linear terms). |
| `[ADVANCE A']` | `stepA_deg3_program_erasure` | [Track8.lean:3258](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track8.lean#L3258) | **Program-Level Cubic Erasure:** For every `m`-AND `IsDegLeProgram 3 P`, there exists a linear subspace `V ≤ 𝔽₂^N` of codimension `≤ 2 * cubicSpanDim P` on which every wire of `P` simultaneously has semantic Boolean degree `≤ 2`. |
| `[SHARP A]` | `stepA_two_cuts_sharp_witness` | [Track8.lean:3427](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track8.lean#L3427) | **Sharpness Witness (`Test 8`, kernel-verified `decide`, no `native_decide`):** On `𝔽₂⁶`, `u = x₀x₁ + x₂x₃ + x₄` and `v = x₀x₂ + x₁x₃ + x₅` satisfy `deg u, deg v ≤ 2`, `deg(uv) ≤ 3`, NO single homogeneous linear cut drops `deg(uv)` to `≤ 2`, and 2 cuts (`x₄ = 0`, `x₅ + x₀ + x₁ + x₂ + x₃ = 0`) succeed. |

---

### `[MAIN THEOREM]` Light-Fiber Deg-2 Bridge & Degree-3 `MM_n` Tensor-Rank Lower Bound

| Tag | Lean Theorem | Location | Statement |
|---|---|---|---|
| `[BRIDGE 1]` | `sympQuad_weight_gt_quarter` | [Track8.lean:3634](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track8.lean#L3634) | **Quarter-weight lower bound:** Any quadratic `sympQuad N r + α + c` with `r ≥ 2` has Hamming weight `≥ 6 · 2^{N-4}` (`4 * wt > 2^N`). |
| `[BRIDGE 2]` | `deg2_product_polarForm_step` | [Track8.lean:3799](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track8.lean#L3799) | **Obuchi 4-fiber proof of the Deg-2 quadratic product step:** If `u, v, u * v` have `IsDegLe 2`, then there exist `cu, cv : ZMod 2` and linear functionals `L₁, L₂` such that `polarForm (u * v) x y = cu * polarForm u x y + cv * polarForm v x y + (L₁ x * L₂ y + L₂ x * L₁ y)` (linear combination of `polarForm u, polarForm v` **plus** a rank-`≤ 2` alternating form). |
| `[BRIDGE 3]` | `deg2_program_polarForm_span` | [Track8.lean:3922](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track8.lean#L3922) | Every wire of an `m`-AND `IsDegLeProgram 2` has polar form in the span of `m` rank-`≤ 2` alternating forms. |
| `[BRIDGE 4]` | `deg2_mc_f2mm_ge_half_tensor_rank` | [Track8.lean:4006](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track8.lean#L4006) | Self-contained proof of `f2MMTensorRank n ≤ 2 * C.mcSize` for any `IsDegLeProgram 2` computing `f2MM n`. |
| `[GENERAL]` | `mm_circuit_deg2_on_subspace_tensor_rank_le` | [Track8.lean:4241](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track8.lean#L4241) | **Degree-agnostic Subspace-to-MM Reduction:** For ANY `MCCircuit` `C` computing `f2MM n`, if all wires of `C` restrict to degree `≤ 2` on a linear subspace `V ≤ 𝔽₂^{2n²}` of codimension `≤ ℓ²`, then `f2MMTensorRank (n - 2 * ℓ) ≤ 2 * C.mcSize`. |
| `[GENERAL']` | `mm_circuit_deg2_on_codim_subspace_ceilSqrt` | [Track8.lean:4416](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track8.lean#L4416) | Specialization of `mm_circuit_deg2_on_subspace_tensor_rank_le` to codimension `≤ h` and `k = n - 2 * ceilSqrt h`. |
| `[HEADLINE]` | `track8_deg3_mc_f2mm_ge_half_tensor_rank` | [Track8.lean:4436](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track8.lean#L4436) | **Track 8 Main Theorem:** For every `n : ℕ` and every arbitrary-depth `IsDegLeProgram 3` `MCCircuit` `C` computing `f2MM n`, `f2MMTensorRank (n - 2 * ceilSqrt (2 * cubicSpanDim C.program)) ≤ 2 * C.mcSize`. |
| `[COROLLARY]` | `track8_deg3_mc_f2mm_of_tensor_rank_lb` | [Track8.lean:4448](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track8.lean#L4448) | **External Rank Lower-Bound Plug-In Wrapper:** Transitivity lemma: any externally supplied lower bound `R ≤ f2MMTensorRank (n - 2 * ceilSqrt (2 * cubicSpanDim C.program))` directly yields `R ≤ 2 * C.mcSize`. |

---

### `[GUITAR HARMONICS]` Unbounded-Degree Peeling & Exact Sharp Three-Way Degree-4 Wall

| Tag | Lean Theorem | Location | Statement |
|---|---|---|---|
| `[HARMONIC 1]` | `guitar_harmonics_peel_one_level` | [Track8.lean:4466](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track8.lean#L4466) | **General Single-Level Peeling Lemma:** If the first wire exceeding degree `d` on any `V ≤ V₀` drops to degree `≤ d` in `≤ c` cuts, then ALL wires drop to degree `≤ d` simultaneously in `≤ c * degQuotDimOn P d V₀` cuts. |
| `[HARMONIC 2]` | `guitar_harmonics_affine_stepped_unbounded_tensor_rank_le` | [Track8.lean:4579](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track8.lean#L4579) | **Stronger Unbounded-Degree Peeling Theorem (Astra revision):** For ANY `MCCircuit` computing `f2MM n` satisfying `IsAffineSteppedAbove3` ([Track8.lean:4545](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track8.lean#L4545) — every wire exceeding degree `3` admits a semantic factorization through earlier wires with at least one affine operand, with **NO global degree cap `d`** and **NO sum over higher levels**!), `f2MMTensorRank (n - 2 * ceilSqrt (2 * degQuotDim C.program 2)) ≤ 2 * C.mcSize`. |
| `[HARMONIC 2']` | `guitar_harmonics_affine_stepped_deg_d_tensor_rank_le` | [Track8.lean:4719](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track8.lean#L4719) | Bounded-degree corollary (`h = (∑_{j=4}^d degQuotDim P (j - 1)) + 2 * cubicSpanDim P`), derived in 4 lines from `guitar_harmonics_affine_stepped_unbounded_tensor_rank_le` via `f2MMTensorRank_mono` and `ceilSqrt_mono`. |
| `[DEG-4 WALL]` | `deg4_wall_affine_subspace_resists_lt_r_cuts` | [Track8.lean:4833](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track8.lean#L4833) | **Exact Sharp Degree-4 Wall (Linear AND Affine Cuts):** For every `r ≥ 1`, every subspace `K ≤ 𝔽₂^{4r}` of codimension `< r`, and every shift `s ∈ 𝔽₂^{4r}`, the single quartic wire `deg4WallFn r = A_r * B_r` restricted to `K + s` STILL has exact degree `4` (`¬ IsDegLe 3`). |
| `[DEG-4 SHARP]` | `deg4_wall_killed_by_r_cuts` | [Track8.lean:5359](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track8.lean#L5359) | **Exact Upper Match (`c*(A_r * B_r) = r`):** There exists a linear subspace `K ≤ 𝔽₂^{4r}` of exact codimension `r` on which `deg4WallFn r` vanishes identically. |
| `[DEG-4 3-WAY]` | `deg4_wall_three_operand_types` | [Track8.lean:5393](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track8.lean#L5393) | **Upgraded Exact Three-Way Realizability on `4r` variables (Astra revision):** ALL THREE nonlinear degree-4 operand pairs — exact `(2,2)` (`u = A_r, v = B_r`), exact `(3,2)` (`u = A_r + z_0 (1 + B_r), v = B_r`), and exact `(3,3)` (`u = A_r + z_0 (A_r + B_r), v = B_r + z_0 (A_r + B_r)`) — are realized on the **same `4r` variables** with explicit exact-degree lower bounds (`¬ IsDegLe 1`, `¬ IsDegLe 2`), identical product `∀ z, u z * v z = deg4WallFn r z`, and resistance to every affine subspace of codimension `< r`. |

---

## Exact `#print axioms` Audit Output

Verified by piping [Track8.lean](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track8.lean) + `#print axioms` through `lake env lean --stdin` (exit code `0`):

```text
'RhoFloor.Frontier.Track8.f2MMTensorRank_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track8.stepB_exists_row_cuts_max_rank_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track8.stepB_one_sided_correction' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track8.exists_outer_proj_right_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track8.exists_inner_dual_lists' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track8.stepB_mm_extraction' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track8.stepB_mm_extraction_ceilSqrt' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track8.symplectic_linear_basis' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track8.sympQuad_wedge_zero_extract' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track8.stepA_single_cubic_two_cuts' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track8.stepA_deg3_program_erasure' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track8.stepA_two_cuts_sharp_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track8.sympQuad_weight_gt_quarter' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track8.deg2_product_polarForm_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track8.deg2_program_polarForm_span' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track8.deg2_mc_f2mm_ge_half_tensor_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track8.mm_circuit_deg2_on_subspace_tensor_rank_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track8.mm_circuit_deg2_on_codim_subspace_ceilSqrt' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track8.track8_deg3_mc_f2mm_ge_half_tensor_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track8.track8_deg3_mc_f2mm_of_tensor_rank_lb' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track8.guitar_harmonics_peel_one_level' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track8.guitar_harmonics_affine_stepped_unbounded_tensor_rank_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track8.guitar_harmonics_affine_stepped_deg_d_tensor_rank_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track8.deg4_wall_affine_subspace_resists_lt_r_cuts' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track8.deg4_wall_killed_by_r_cuts' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track8.deg4_wall_three_operand_types' depends on axioms: [propext, Classical.choice, Quot.sound]
```
