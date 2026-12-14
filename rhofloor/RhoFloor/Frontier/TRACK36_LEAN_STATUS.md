# Track 36 Lean 4 Formalization Status (Blueprint B Follow-Up: Quotient-Dimension `degQuotDim 3 ≤ t₄` Unstructured Deg-4 `MM_n`, Exact `deg4GateCount ≤ 1` Zero-Cut Collapse, Hybrid `(2, 2) + (1, 3)+` & Track 30 `d_mix`/`f2MatSq` Unification, & Pointwise-Sharp Degree-5 Exterior Koszul Rigidity `6s + 2` vs `6s`)

**Formalization file:** [`RhoFloor/Frontier/Track36.lean`](Track36.lean) (`5,944` lines, `100` proved declarations: `46` public `theorem`s, `20` public `lemma`s, `34` private helper `lemma`s, plus `18` public definitions and `1` public structure = `85` public declarations total)

**Verification command & result:**
```bash
cd rhofloor && \
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 \
  taskset -c 4 env LEAN_NUM_THREADS=1 lake build --wfail RhoFloor.Frontier.Track36
# Exit code: 0 (ZERO errors, ZERO warnings under --wfail; Build completed successfully (6377 jobs), ~1m8s)
```

**Integrity audit:**
- **Imports (zero heavy shards):** Pure Mathlib4 (`Mathlib.Algebra.Field.ZMod`, `Mathlib.FieldTheory.Finite.GaloisField`, `Mathlib.LinearAlgebra.Matrix.ToLin`, `Mathlib.LinearAlgebra.Dimension.Finrank`, `Mathlib.LinearAlgebra.Dual.Lemmas`, `Mathlib.Data.Fintype.Card`, `Mathlib.Tactic`) + `RhoFloor.Frontier.Track23` + `RhoFloor.Frontier.Track30` + `RhoFloor.Frontier.Track35` (all three transitive `RhoFloor` imports are themselves 100% pure Mathlib4; zero Era-1/2 shards).
- **Forbidden-token audit (raw file, code + comments + docstrings):** `0` occurrences of `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `maxHeartbeats`, or `maxRecDepth` (verified via case-insensitive `grep -inE`).
- **Compiler hygiene:** Strict `set_option autoImplicit false` and `set_option relaxedAutoImplicit false`; strictly `0` warnings under `--wfail`; default `200000` heartbeats throughout; strictly `< 6,000` lines (`5,944` lines).
- **Axiom audit:** All **85/85** public declarations (`46` public `theorem`s, `20` public `lemma`s, `18` public `def`s, `1` public `structure`) were independently verified via `#print axioms` through `systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 4 env LEAN_NUM_THREADS=1 lake env lean --stdin`; every single declaration depends strictly on a subset of `[propext, Classical.choice, Quot.sound]` (`0` violations).
- **Companion Python verification:** [`sketches/frontier_tracks/track36_quotient_dim_koszul_deg5/verify_track36.py`](../../sketches/frontier_tracks/track36_quotient_dim_koszul_deg5/verify_track36.py) passed under `taskset -c 4 python3 -W error -B` with exit code `0` and zero warnings (covering Front A factorization counterexample at `s = 2, min_rank = 6`, positive factorization rigidity at `N = 16`, 12-gate `t₄ = 1, d_diff = 2` quotient-dim collapse, Wall 36A exact weight & exhaustive 1023-hyperplane 1-cut resistance; Front B 50/50 `Pure_B + (1, 3)+` cross-polar rank-`≤ 2` trials & 40/40 `(1, 1)` replacement trials; Front C 100/100 degree-5 `(2, 3)` algebraic bridge trials, `s = 1` sharp rank-6 vs rank-8 Hard Lefschetz transition, universal Galois `𝔽_{2^s}^6` obstruction family for `s = 1, 2, 3`, and empirical degree-6 `Λ² ∧ Λ⁴ → Λ⁶` rank-8 vs rank-10 transition).

---

## 1. Master Index of All 46 Public Theorems

### Section 1 — Front A: Exact `deg4GateCount ≤ 1` Zero-Cut Collapse, `4s + 6` Exterior Factorization Rigidity, Quotient-Dimension `degQuotDim 3 ≤ t₄` Unstructured Deg-4 `MM_n`, & Rim Wall 36A

| Tag | Lean Theorem Name | Location | What It Proves |
|---|---|---|---|
| `[ZERO-CUT]` | `single_high_deg_gate_zero_cut_collapse` | [Track36.lean:L174](Track36.lean#L174) | **Exact Zero-Cut Single-Gate Collapse:** Under `IsDeg3ClosedOnGoodGates P` and `deg4GateCount P ≤ 1`, constructs `P' : MCProgram N m` on the **full ambient space** (`0` subspace cuts!) with `IsDegLeProgram 3 P'`, `degQuotDim P' 2 ≤ degQuotDim P 2`, preserving every `IsDegLe 3` wire identically and zeroing the lone non-`IsDegLe 3` wire. |
| `[HEADLINE]` | `track36_single_deg4_zero_cut_dmix_mm` | [Track36.lean:L335](Track36.lean#L335) | **Zero-Cut `d_mix` Single-Gate `MM_n` Bound:** For any `MCCircuit` computing `f2MM n` with `IsDeg3ClosedOnGoodGates` and `deg4GateCount ≤ 1`: `f2MMTensorRank (n - Nat.sqrt (d_mix C.program)) ≤ 3150 * C.mcSize` (`0` extra cuts, vs `5` in Track 35!). |
| `[HEADLINE]` | `track36_single_deg4_zero_cut_mm` | [Track36.lean:L400](Track36.lean#L400) | **Zero-Cut `d₂` Single-Gate `MM_n` Bound:** Specializes to `IsDeg3OrUnstructured22Program` + `deg4GateCount ≤ 1`: `f2MMTensorRank (n - Nat.sqrt (degQuotDim C.program 2)) ≤ 3150 * C.mcSize`. |
| `[ENGINE]` | `wedge22_mem_span_implies_factors_mem_span` | [Track36.lean:L417](Track36.lean#L417) | **Exterior Factorization Rigidity at `min_rank ≥ 4s + 6`:** If `min_rank(ω₁, …, ω_s) ≥ 4s + 6` and `α ∧ β ∈ span{ω_i ∧ ω_j : i < j}` is nonzero (`α, β ∈ Λ²(E)` of **unrestricted** rank, even rank 2!), then **`α, β ∈ span{ω₁, …, ω_s}`**! |
| `[ENGINE]` | `peel_alt2_span_to_min_rank_add` | [Track36.lean:L550](Track36.lean#L550) | Generalized alternating-span peeling to arbitrary affine threshold `2 * (a * |J| + b + 1)` with codimension `≤ a * (s * (s + 1) / 2) + b * s` (instantiated at `a = 2, b = 2` for `4s + 6` with codim `≤ 4 t₄² + 6 t₄`). |
| `[BRIDGE]` | `sum_lin_mul_quad_isDegLe2_iff_wedge12` | [Track36.lean:L621](Track36.lean#L621) | Exact cubic algebraic bridge: `IsDegLe 2 (∑ i, ℓ i * q i) ↔ ∀ v₁ v₂ v₃, ∑ i, wedge12Eval (ℓ i) (Bq i) v₁ v₂ v₃ = 0`. |
| `[SHARPNESS]` | `factorization_rigidity_s2_rank6_counterexample` | [Track36.lean:L657](Track36.lean#L657) | **Sharpness Counterexample for Factorization Rigidity (`s = 2, min_rank = 6`):** Explicit 6×6 alternating forms `ω₁, ω₂, α, β` over `𝔽₂^6` where every nonzero combination of `{ω₁, ω₂}` has rank `6`, `α ∧ β = ω₁ ∧ ω₂ ≠ 0`, yet `α ∉ span{ω₁, ω₂}`! |
| `[FLAGSHIP]` | `quotient_dim_deg4_collapse_to_deg3_subspace` | [Track36.lean:L2577](Track36.lean#L2577) | **Core Quotient-Dimension `degQuotDim 3 ≤ t₄` Collapse Engine (Resolves Blueprint B2.4 Open Quotient-Dimension Variant!):** Given `IsDeg3OrUnstructured22ProgramOn P V₀` and `degQuotDimOn P 3 V₀ ≤ t₄` (**arbitrarily many** `(2, 2)` quartic gates!), constructs `W₂ ≤ V₀`, `P' : MCProgram N m`, and `d_diff ≤ degQuotDimOn P 2 V₀` (`d_diff = 0` under `IsQuadShiftedQuarticQuotientOn P V₀`) with `codim(W₂ ≤ V₀) ≤ 4 t₄² + 8 t₄ + 2 d_diff`, `degQuotDimOn P' 2 W₂ ≤ degQuotDimOn P 2 V₀ - d_diff`, every wire of `P'` degree `≤ 3` on `W₂`, and exact elimination of all `IsDegLe 3` combinations. |
| `[HEADLINE]` | `track36_quotient_dim_deg4_mm` | [Track36.lean:L2745](Track36.lean#L2745) | **Unconditional Blueprint B2.4 Quotient-Dimension `MM_n` Theorem:** Under `IsDeg3OrUnstructured22Program` and `degQuotDim C.program 3 ≤ t₄`: `f2MMTensorRank (n - Nat.sqrt (2 * degQuotDim C.program 2 + 4 * t₄ ^ 2 + 8 * t₄)) ≤ 3150 * C.mcSize` (combining `d_diff` cancellation `(d₂ - d_diff) + 2 d_diff = d₂ + d_diff ≤ 2 d₂`!). |
| `[HEADLINE]` | `track36_quotient_dim_deg4_quad_shifted_mm` | [Track36.lean:L2765](Track36.lean#L2765) | **Zero-Overhead Quad-Shifted Quotient-Dimension Bound:** When heavy quartic gates differ from earlier basis quartics by `IsDegLe 2` (`IsQuadShiftedQuarticQuotientOn C.program ⊤`), `d_diff = 0` gives `f2MMTensorRank (n - Nat.sqrt (degQuotDim C.program 2 + 4 * t₄ ^ 2 + 8 * t₄)) ≤ 3150 * C.mcSize`. |
| `[HEADLINE]` | `track36_quotient_dim_deg4_linear_scale` | [Track36.lean:L2784](Track36.lean#L2784) | **Linear-Scale Quotient-Dimension Extraction:** Whenever `num < den` and `den * (2 d₂ + 4 t₄² + 8 t₄) ≤ num * n²`, extracts `c ≥ ((den - num) * n) / (2 * den)` with `f2MMTensorRank c ≤ 3150 * C.mcSize`. |
| `[WALL]` | `cubicDiffWall_wt_exact` | [Track36.lean:L2839](Track36.lean#L2839) | Exact Hamming weight of `cubicDiffWall r = q₁ ℓ₂ + q₂ ℓ₁` on `4r + 2` variables: `2 * wtZ2 (cubicDiffWall r) + 2^(3r + 1) + 2^(2r) = 3 * 2^(4r)`. |
| `[WALL]` | `wall36A_quotient_dim_2cut_cubic_diff` | [Track36.lean:L2922](Track36.lean#L2922) | **Rim Wall 36A (Sharp 2-Cut Necessity for General Quotient-Dimension Cubic Differences):** For every `r ≥ 2`, `cubicDiffWall r` has strictly above-quarter weight (`2^(4r) < wtZ2`) **AND** resists **every** single hyperplane `ker L` (`codim ≤ 1`) from dropping to `IsDegLe 2`, justifying why general cubic differences incur `2` cuts per basis difference (`2 * d_diff`) rather than `1`. |

---

### Section 2 — Front B: Track 30 `f2MatSq` (`5/4 n²` & `7/6 n²`) + `d_mix` Upgrades, `Pure_B`/`Pure_A` + Unbounded-Degree `(1, 3)+` Affine-Stepped Peeling, & Full Hybrid `(2, 2) + (1, 3)+` Unification

| Tag | Lean Theorem Name | Location | What It Proves |
|---|---|---|---|
| `[INFRA]` | `separable_polarForm_matsq_outputs_tensor_rank_le` | [Track36.lean:L3099](Track36.lean#L3099) | Bi-polar output-only tensor-rank bridge for `f2MatSq n` (`A ↦ A²`), supporting both Track 30's `5/4 n²` off-diagonal extraction and `7/6 n²` block-orthogonal compression. |
| `[HEADLINE]` | `track36_unstructured_deg4_matsq_quarter_nsq` | [Track36.lean:L3242](Track36.lean#L3242) | **`f2MatSq n` with Unstructured `(2, 2)` Deg-4 Gates (`5/4 n²` Diagonal Compression, Gate-Count):** `f2MMTensorRank (n / 2 - Nat.sqrt (d₂ + 2 t₄² + 3 t₄)) ≤ 3150 * C.mcSize`. |
| `[HEADLINE]` | `track36_unstructured_deg4_matsq_direct_7_6` | [Track36.lean:L3255](Track36.lean#L3255) | **`f2MatSq n` Companion Direct `7/6 n²` Bound:** `f2MMTensorRank (n / 2 - Nat.sqrt (3 * (d₂ + 2 t₄² + 3 t₄) / 2)) ≤ 3150 * C.mcSize`. |
| `[HEADLINE]` | `track36_quotient_dim_deg4_matsq_quarter_nsq` | [Track36.lean:L3269](Track36.lean#L3269) | **`f2MatSq n` with Quotient-Dimension `degQuotDim 3 ≤ t₄` (`5/4 n²`):** `f2MMTensorRank (n / 2 - Nat.sqrt (2 d₂ + 4 t₄² + 8 t₄)) ≤ 3150 * C.mcSize`. |
| `[HEADLINE]` | `track36_single_deg4_matsq_zero_cut` | [Track36.lean:L3288](Track36.lean#L3288) | **`f2MatSq n` Exact Zero-Cut Single-Gate Bound (`deg4GateCount ≤ 1`):** `f2MMTensorRank (n / 2 - Nat.sqrt (degQuotDim C.program 2)) ≤ 3150 * C.mcSize`. |
| `[ENGINE]` | `unstructured_deg4_collapse_to_deg3_subspace_on` | [Track36.lean:L3454](Track36.lean#L3454) | Subspace-relativized Track 35 gate-count collapse engine on any `V₀ ≤ 𝔽₂^N` (`codim(W₁ ≤ V₀) ≤ 2 t₄² + 3 t₄`), preserving `P'.wireZ2 = P.wireZ2 ∨ P'.wireZ2 = 0` on `W₁`. |
| `[HEADLINE]` | `track36_unstructured_deg4_dmix_mm` | [Track36.lean:L3811](Track36.lean#L3811) | **Track 30 `d_mix` Upgrade of Track 35:** Replaces `degQuotDim C.program 2` by `d_mix C.program` (`min(mixedCubicSpanDimB, mixedCubicSpanDimA) ≤ d₂`): `f2MMTensorRank (n - Nat.sqrt (d_mix C.program + 2 t₄² + 3 t₄)) ≤ 3150 * C.mcSize`. |
| `[HEADLINE]` | `track36_quotient_dim_deg4_quad_shifted_dmix_mm` | [Track36.lean:L3831](Track36.lean#L3831) | **Track 30 `d_mix` Upgrade of Quad-Shifted Quotient-Dim:** `f2MMTensorRank (n - Nat.sqrt (d_mix C.program + 4 t₄² + 8 t₄)) ≤ 3150 * C.mcSize`. |
| `[ENGINE]` | `lin_mul_in_deg2PureB_cross_polar_rank_le_two` | [Track36.lean:L3922](Track36.lean#L3922) | **Key Rank-`≤ 2` Cross-Polar Lemma (B-side):** If `L * v ∈ deg2PureB W` for linear `L` and **arbitrary-degree** `v`, then `polarForm (L * v)` on `W_A × W_B` has separable rank `≤ 2`! |
| `[ENGINE]` | `lin_mul_in_deg2PureA_cross_polar_rank_le_two` | [Track36.lean:L3944](Track36.lean#L3944) | Symmetric A-side cross-polar rank-`≤ 2` lemma for `L * v ∈ deg2PureA W`. |
| `[ENGINE]` | `deg3_pureB_affine_stepped_peeling` | [Track36.lean:L4302](Track36.lean#L4302) | **Coset-Dickson Peeling for `Deg3 + Pure_B + Unbounded (1, 3)+`:** Peels `W ≤ V` of codim `≤ mixedCubicSpanDimOnB P V` where every wire has cross-polar form in a `3150 * m`-term separable span! |
| `[ENGINE]` | `deg3_pureA_affine_stepped_peeling` | [Track36.lean:L4362](Track36.lean#L4362) | Symmetric A-side peeling engine for `Deg3 + Pure_A + Unbounded (1, 3)+`. |
| `[HEADLINE]` | `track36_pureB_prep_and_affine_stepped_mm` | [Track36.lean:L4422](Track36.lean#L4422) | **Unified `Pure_B` Arbitrary-Degree Preprocessing + Unbounded-Degree `(1, 3)+` Affine-Stepped `MM_n`:** `f2MMTensorRank (n - Nat.sqrt (mixedCubicSpanDimB C.program)) ≤ 3150 * C.mcSize`! |
| `[HEADLINE]` | `track36_pureA_prep_and_affine_stepped_mm` | [Track36.lean:L4451](Track36.lean#L4451) | **Unified `Pure_A` Arbitrary-Degree Preprocessing + Unbounded-Degree `(1, 3)+` Affine-Stepped `MM_n`:** `f2MMTensorRank (n - Nat.sqrt (mixedCubicSpanDimA C.program)) ≤ 3150 * C.mcSize`! |
| `[HEADLINE]` | `track36_deg3_or_affine_stepped_dmix_mm` | [Track36.lean:L4482](Track36.lean#L4482) | **Track 30 `d_mix` Upgrade of Track 23's Affine-Stepped Theorem:** Under `IsDeg3ClosedOnGoodGates` + `IsAffineSteppedAbove 3`, sharpens `degQuotDim C.program 2` to `d_mix C.program`: `f2MMTensorRank (n - Nat.sqrt (d_mix C.program)) ≤ 3150 * C.mcSize`! |
| `[FLAGSHIP]` | `peel_affine_stepped_to_22_program` | [Track36.lean:L4585](Track36.lean#L4585) | **Hybrid Pre-Collapse Compiler (`(2, 2) + (1, 3)+ → Pure (2, 2)`):** Given ANY `IsHybrid22AndAffineSteppedProgram P`, peels `V_aff ≤ 𝔽₂^N` (paying `codim V_aff + d₂(P_mid, V_aff) ≤ d₂(P)`) and replaces every affine-stepped gate `(L + c) · v` by an equivalent `(1, 1)` gate `L · (L' + c')` via invertible wire maps `(fwd, bwd)`, producing `P_mid` satisfying `IsDeg3OrUnstructured22ProgramOn P_mid V_aff` with `deg4GateCountOn P_mid V_aff ≤ deg22GateCount P` and `degQuotDimOn P_mid 3 V_aff ≤ degQuotDim P 3`! |
| `[HEADLINE]` | `track36_hybrid_22_and_affine_stepped_mm` | [Track36.lean:L4900](Track36.lean#L4900) | **Unified Hybrid `(2, 2)` Arbitrary-Rank + Unbounded `(1, 3)+` Affine-Stepped `MM_n` (Gate-Count):** `f2MMTensorRank (n - Nat.sqrt (d₂ + 2 t₄² + 3 t₄)) ≤ 3150 * C.mcSize` (`t₄ = deg22GateCount`). |
| `[HEADLINE]` | `track36_hybrid_22_and_affine_stepped_quotient_dim_mm` | [Track36.lean:L4914](Track36.lean#L4914) | **Unified Hybrid `(2, 2) + (1, 3)+` `MM_n` (Quotient-Dim `degQuotDim 3 ≤ t₄`):** `f2MMTensorRank (n - Nat.sqrt (2 d₂ + 4 t₄² + 8 t₄)) ≤ 3150 * C.mcSize`. |
| `[HEADLINE]` | `track36_hybrid_22_and_affine_stepped_matsq_quarter_nsq` | [Track36.lean:L4928](Track36.lean#L4928) | **Unified Hybrid `(2, 2) + (1, 3)+` `f2MatSq n` (`5/4 n²`, Gate-Count):** `f2MMTensorRank (n / 2 - Nat.sqrt (d₂ + 2 t₄² + 3 t₄)) ≤ 3150 * C.mcSize`. |
| `[HEADLINE]` | `track36_hybrid_22_and_affine_stepped_quotient_dim_matsq` | [Track36.lean:L4943](Track36.lean#L4943) | **Unified Hybrid `(2, 2) + (1, 3)+` `f2MatSq n` (`5/4 n²`, Quotient-Dim):** `f2MMTensorRank (n / 2 - Nat.sqrt (2 d₂ + 4 t₄² + 8 t₄)) ≤ 3150 * C.mcSize`. |

---

### Section 3 — Front C: Pointwise-Sharp General-`s` Degree-5 Exterior Koszul Rigidity (`Λ² ∧ Λ³ → Λ⁵`, `min_rank ≥ 6s + 2`) & Universal Galois Obstruction Family `𝔽_{2^s}^6` (`min_rank = 6s`)

| Tag | Lean Theorem Name | Location | What It Proves |
|---|---|---|---|
| `[INFRA]` | `isFiveFormSyzygyOn_of_koszul` | [Track36.lean:L5065](Track36.lean#L5065) | Converse direction: every Koszul-trivial tuple `τ_i = ∑_j A_{ij} ∧ ω_j` (`A_{ij} = A_{ji} ∈ E*`) is automatically a 5-form syzygy `∑ ω_i ∧ τ_i = 0` in `Λ⁵(E)`. |
| `[BRIDGE]` | `f2Deriv_five_quad_mul_cubic` | [Track36.lean:L5165](Track36.lean#L5165) | **Exact `(2, 3)` Degree-5 Algebraic Bridge (Single Product):** For any quadratic `q` (polar form `B`) and cubic `c` (3rd derivative `T ∈ Alt3FormOn E`), `f2DerivIter ![v₁, v₂, v₃, v₄, v₅] (q * c) x = wedge23EvalBilin B T.trilin v₁ v₂ v₃ v₄ v₅` identically. |
| `[BRIDGE]` | `sum_quad_mul_cubic_isDegLe4_iff_syzygy` | [Track36.lean:L5210](Track36.lean#L5210) | **Exact `(2, 3)` Degree-5 Sum Equivalence:** `IsDegLe 4 (∑ i, q i * c i) ↔ IsFiveFormSyzygyOn ω τ`. |
| `[ENGINE]` | `local_vanish_3form_eq_zero` | [Track36.lean:L5372](Track36.lean#L5372) | **Local-to-Zero 3-Form Lemma at `min_rank ≥ 3s + 1`:** If `min_rank(ω₁, …, ω_s) ≥ 3s + 1` and `T ∈ Λ³(E)` vanishes on every orthogonal complement `H_v = ⋂_i ker(ω_i(v, ·))` (`T(v, y, z) = 0` for `y, z ∈ H_v`), then `T = 0` (4-step disjoint-span pigeonhole splitting proof). |
| `[FLAGSHIP]` | `exterior_5form_koszul_rigidity_on` | [Track36.lean:L5418](Track36.lean#L5418) | **Coordinate-Free General-`s` Degree-5 Koszul Rigidity (`min_rank ≥ 6s + 2`):** For **EVERY** `s : ℕ` and every finite-dimensional `𝔽₂`-space `E`, if `min_rank(ω₁, …, ω_s) ≥ 6s + 2`, then every 5-form syzygy `∑ ω_i ∧ τ_i = 0` in `Λ⁵(E)` is Koszul-trivial (`∃` symmetric `A_{ij} = A_{ji} ∈ E*`, `τ_i = ∑_j A_{ij} ∧ ω_j`). |
| `[COROLLARY]` | `exterior_5form_koszul_rigidity_s1` | [Track36.lean:L5516](Track36.lean#L5516) | **Sharp `s = 1` Hard Lefschetz / Degree-5 Rigidity (`rank ≥ 8`):** For any `ω ∈ Λ²(E)` of rank `≥ 8` and `τ ∈ Λ³(E)`, `ω ∧ τ = 0 in Λ⁵(E)` forces `∃ α ∈ E*, τ = α ∧ ω`. |
| `[COROLLARY]` | `exterior_5form_koszul_rigidity_s2` | [Track36.lean:L5532](Track36.lean#L5532) | **Sharp `s = 2` Degree-5 Koszul Rigidity (`min_rank ≥ 14`):** `rank(ω₁), rank(ω₂), rank(ω₁ + ω₂) ≥ 14` forces every 5-form syzygy `ω₁ ∧ τ₁ + ω₂ ∧ τ₂ = 0` to be Koszul-trivial. |
| `[FLAGSHIP]` | `finrank_fiveFormSyzygySubmodule_eq` | [Track36.lean:L5609](Track36.lean#L5609) | **Exact 5-Form Syzygy Space Dimension Formula:** Whenever `min_rank(ω) ≥ 6s + 2`, `finrank (fiveFormSyzygySubmodule ω) = finrank E * (s * (s + 1) / 2)`. |
| `[SHARPNESS]` | `galois_deg5_obstruction_family_general_s` | [Track36.lean:L5847](Track36.lean#L5847) | **Universal Sharp Galois Obstruction Family `𝔽_{2^s}^6`:** Constructed via Mathlib's `GaloisField 2 s` for **EVERY `s ≥ 1`** on `N = 6s` variables: explicit `ω : Fin s → Alt2FormOn (Fin (6s) → 𝔽₂)` and `τ : Fin s → Alt3FormOn (Fin (6s) → 𝔽₂)` where EVERY nonzero `𝔽₂`-combination of `ω` has exact full rank **`6s`**, yet `IsFiveFormSyzygyOn ω τ ∧ ¬ IsFiveFormKoszulOn ω τ`! |
| `[SHARPNESS]` | `deg5_s1_f2_6_counterexample_rank6` | [Track36.lean:L5898](Track36.lean#L5898) | Explicit `s = 1` primitive 3-form witness on `𝔽₂^6`: `rank(ω) = 6`, `ω ∧ τ = 0`, yet `τ ∉ ω ∧ (𝔽₂^6)*`. |
| `[SHARPNESS]` | `deg5_s2_f4_6_counterexample_rank12` | [Track36.lean:L5912](Track36.lean#L5912) | Explicit `s = 2` witness on `𝔽₄^6 ≅ 𝔽₂^{12}`: `min_rank = 12`, non-Koszul 5-form syzygy. |
| `[SHARPNESS]` | `deg5_s3_f8_6_counterexample_rank18` | [Track36.lean:L5920](Track36.lean#L5920) | Explicit `s = 3` witness on `𝔽₈^6 ≅ 𝔽₂^{18}`: `min_rank = 18`, non-Koszul 5-form syzygy. |
| `[HEADLINE]` | `exterior_5form_koszul_threshold_exact_dichotomy` | [Track36.lean:L5930](Track36.lean#L5930) | **Pointwise-Sharp Degree-5 Threshold Dichotomy for Every `s ≥ 1`:** Exact transition between `min_rank = 6s` (non-Koszul Galois obstruction on `𝔽_{2^s}^6`) and `min_rank ≥ 6s + 2` (every 5-form syzygy is Koszul-trivial)! |

---

## 2. Honest Scope Matrix, Literature Positioning, & Non-Claims

| Topic | Exact Proved Scope in `Track36.lean` | Explicit Boundaries & Non-Claims |
|---|---|---|
| **Exact `deg4GateCount ≤ 1` Zero-Cut Theorem** | Proves **0 extra cuts** (`f2MMTensorRank (n - √(d_mix)) ≤ 3150 * mcSize` and `n - √(d₂)`) for ANY circuit satisfying `IsDeg3ClosedOnGoodGates` (strictly more general than `IsDeg3OrUnstructured22Program`!) and `deg4GateCount ≤ 1` — even when the lone non-`IsDegLe 3` gate has arbitrary degree `≥ 4`. | Requires `deg4GateCount ≤ 1` (at most **one** non-`IsDegLe 3` gate), NOT merely `degQuotDim 3 ≤ 1`! As Wall 36A proves, two gates in the same quartic class (`degQuotDim 3 = 1`, `deg4GateCount = 2`), such as `q₁ q₂` and `(q₁ + ℓ₁)(q₂ + ℓ₂)`, can cancel into a genuinely new high-weight cubic `q₁ ℓ₂ + q₂ ℓ₁` that resists every single hyperplane cut. |
| **Quotient-Dimension `degQuotDim 3 ≤ t₄` Collapse (`B2.4` Open Variant)** | Completely resolves Blueprint B2.4's open quotient-dimension variant under `IsDeg3OrUnstructured22Program`: `f2MMTensorRank (n - √(2 d₂ + 4 t₄² + 8 t₄)) ≤ 3150 * mcSize` for arbitrarily many `(2, 2)` quartic gates spanning `≤ t₄` dimensions mod `RM(3)`, sharpening to `d₂ + 4 t₄² + 8 t₄` (and `d_mix + 4 t₄² + 8 t₄`) under `IsQuadShiftedQuarticQuotientOn`. | 1. **Factor-of-2 on `d₂` in the general case:** Killing the affine tails `(ℓ_L, ℓ_R)` of a chronological basis `I₂` (`|I₂| = d_diff ≤ d₂`) of heavy cubic differences `δ_g = g + ∑ c_{gb} b` spends `2 d_diff` cuts while reducing `degQuotDimOn P' 2 W₂ ≤ d₂ - d_diff`, giving net budget `(d₂ - d_diff) + 2 d_diff = d₂ + d_diff ≤ 2 d₂`. Rim Wall 36A (`wall36A_quotient_dim_2cut_cubic_diff`) proves that a single difference `q₁ ℓ₂ + q₂ ℓ₁` genuinely resists 1-cut degree reduction and exceeds quarter weight.<br>2. **Circuit class:** Still requires `IsDeg3OrUnstructured22Program` (or `IsHybrid22AndAffineSteppedProgram` in Section 2); arbitrary nonlinear quartic reuse producing a cubic gate without a degree-`≤ 3` earlier-wire factorization (Track 35's 4-bit witness) remains outside the predicate.<br>3. **`4s + 6` factorization threshold:** Sufficient for all `s`; sharpness counterexample `factorization_rigidity_s2_rank6_counterexample` rules out `min_rank = 6` at `s = 2` (leaving `8, 10, 12` at `s = 2` open as a minor constant-factor refinement). |
| **Front B Unification (`f2MatSq`, `d_mix`, `Pure_B`/`Pure_A`, Hybrid `(2, 2) + (1, 3)+`)** | Unifies Track 23 + Track 30 + Track 35 into: (i) `f2MatSq n` at `5/4 n²` (and `7/6 n²`) under gate-count, quotient-dim, zero-cut, and hybrid predicates; (ii) `d_mix` upgrades of Track 35, Track 23 affine-stepped, and quad-shifted quotient-dim; (iii) `Pure_B`/`Pure_A` arbitrary-degree preprocessing + unbounded `(1, 3)+` affine-stepped gates (`n - √(mixedCubicSpanDimB/A)`); (iv) full `IsHybrid22AndAffineSteppedProgram` (`(2, 2)` arbitrary-rank + unbounded `(1, 3)+` affine-stepped) for both `f2MM n` and `f2MatSq n`. | 1. **Hybrid `(2, 2) + (1, 3)+` uses `d₂` (not `d_mix`):** Pre-peeling affine-stepped gates in `peel_affine_stepped_to_22_program` works on a general space `𝔽₂^N` (paying `codim V_aff + d₂(P_mid, V_aff) ≤ d₂(P)`), so combining arbitrary-rank `(2, 2)` AND unbounded `(1, 3)+` AND `Pure_B` preprocessing simultaneously with `d_mix` (rather than `d₂`) is not claimed.<br>2. **`f2MatSq` extraction rate:** `n / 2 - √h` is positive whenever `h < (n / 2)²` (diagonal codimension `n² + h < (5/4) n²`), matching `Track30.offdiag_diagonal_extraction_beyond_nsq`.<br>3. **Unconditional Lean theorems:** All Lean results are 100% unconditional; asymptotic `liminf` lower bounds require an external super-linear bound on `f2MMTensorRank`. |
| **Front C Degree-5 Exterior Koszul Rigidity (`Λ² ∧ Λ³ → Λ⁵`) & Degree-6 Frontier** | Proves **exact pointwise-sharp dichotomy for EVERY `s ≥ 1`** in Lean 4: `min_rank ≥ 6s + 2` forces every 5-form syzygy `∑ ω_i ∧ τ_i = 0` to be Koszul-trivial with exact dimension `dim(E) · s(s + 1)/2`, matched pointwise at `min_rank = 6s` by the universal Galois obstruction family `𝔽_{2^s}^6` (`GaloisField 2 s`)! Also proves the exact `(2, 3)` degree-5 algebraic bridge `f2DerivIter_5(q · c) = B_q ∧ T_c`. | 1. **Circuit collapse for `(2, 3)` degree-5 gates NOT claimed:** Front C resolves the pure algebraic exterior-Koszul rigidity dichotomy (`6s + 2` vs `6s`) and its Boolean-derivative bridge, NOT a degree-5 circuit-collapse theorem for `MM_n` (eliminating `τ_i = ∑ A_{ij} ∧ ω_j` leaves cubic/quartic lower-order tails that require separate peeling).<br>2. **Degree-6 (`Λ² ∧ Λ⁴ → Λ⁶`) is empirical only:** `verify_track36.py` (Check C.4) verifies the empirical `s = 1` transition at `rank 8` (`ker_dim = 43 > 27`) vs `rank 10` (`ker_dim = 44 = dim(ω ∧ Λ²)`) on `𝔽₂^8`/`𝔽₂^{10}`, supporting the conjectured pattern `2(d - 2)s + 2` (`= 8s + 2` at `d = 6`), which is NOT formalized in Lean 4. |

### Scholarly Literature Positioning
- **Hard Lefschetz & primitive forms in characteristic 2 (`Λ² ∧ Λ³ → Λ⁵` at `s = 1`):** Over `ℂ` (or characteristic `0`), the classical Hard Lefschetz theorem states that wedging with a nondegenerate symplectic 2-form `ω` of rank `2r` maps `Λ^k → Λ^{k+2}` injectively for `k ≤ r - 1` and surjectively for `k ≥ r - 1`, with primitive cohomology `P^k = ker(ω^{r-k+1} ∧ ·)`. Over `𝔽₂` (characteristic 2), at `s = 1, k = 3` (`Λ² ∧ Λ³ → Λ⁵`), at rank `6` (`r = 3`) `dim Λ³(𝔽₂^6) = 20` vs `dim Λ⁵(𝔽₂^6) = 6`, so the kernel has dimension `14 > 6 = dim(ω ∧ Λ¹)` (with non-Koszul primitive 3-form `e₀ ∧ e₂ ∧ e₄`), whereas at rank `≥ 8` (`r ≥ 4`), `exterior_5form_koszul_rigidity_s1` proves the kernel collapses strictly to the Koszul image `ω ∧ Λ¹` (`dim = dim(E)`).
- **Weil-descent obstructions in `𝔽_{2^s}^6` (`min_rank = 6s`):** Extending the Weil-descent mechanism of Timothy Hodges, Christophe Petit, & Jacob Schlather (2014), *First Fall Degree and Weil Descent*, *Finite Fields and Their Applications* 30 (Def. 2.1, Thms 3.3 & 5.1) and Track 35's `𝔽_{2^s}^4` degree-4 family, Track 36 lifts `Ω = X₀∧X₁ + X₂∧X₃ + X₄∧X₅` and `Τ = X₀∧X₂∧X₄` over `K = 𝔽_{2^s}` (`GaloisField 2 s`) to `𝔽₂^{6s}`, matching the general-`s` positive rigidity threshold `6s + 2` pointwise at `6s` for every `s ≥ 1`.
- **Algebraic reflexivity & local-to-global rigidity:** Building on Track 35's binary local-to-global Lemma L2 (cf. Clément de Seguins Pazzis 2014, *On the minimal rank in non-reflexive operator spaces over finite fields*, Thm 1.4, `arXiv:1406.3367`) and generic exterior-ideal studies (Verónica Crispin Quiñonez, Samuel Lundqvist, & Gleb Nenashev 2018, `arXiv:1803.08918`), Track 36's `local_vanish_3form_eq_zero` introduces a self-contained four-step disjoint-dual-span pigeonhole splitting argument at `min_rank ≥ 3s + 1` (paired with contraction to Track 35's `4s + 2` 4-form theorem on `H_v` of codimension `≤ s`) to achieve the sharp `6s + 2` threshold without Kronecker canonical form.
- **Dickson normal form & symplectic bent quadratics:** Wall 36A's exact weight identity `2 * wt(q₁ ℓ₂ + q₂ ℓ₁) = 3 · 2^{4r} - 2^{3r+1} - 2^{2r}` builds directly on Track 35's self-contained `sympQuad_wt_exact` (cf. Claude Carlet, *Boolean Functions for Cryptography and Coding Theory*).

---

## 3. Verbatim `#print axioms` Verification Output

Independently verified against [`RhoFloor/Frontier/Track36.lean`](Track36.lean) via `systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 4 env LEAN_NUM_THREADS=1 lake env lean --stdin` (exit code `0`). All **46/46** public `theorem`s (as well as all **20/20** public `lemma`s, **18/18** public `def`s, and **1/1** public `structure`, **`85/85` total public declarations**) depend strictly on subsets of `[propext, Classical.choice, Quot.sound]`:

```text
'RhoFloor.Frontier.Track36.single_high_deg_gate_zero_cut_collapse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track36.track36_single_deg4_zero_cut_dmix_mm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track36.track36_single_deg4_zero_cut_mm' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track36.wedge22_mem_span_implies_factors_mem_span' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track36.peel_alt2_span_to_min_rank_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track36.sum_lin_mul_quad_isDegLe2_iff_wedge12' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track36.factorization_rigidity_s2_rank6_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track36.quotient_dim_deg4_collapse_to_deg3_subspace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track36.track36_quotient_dim_deg4_mm' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track36.track36_quotient_dim_deg4_quad_shifted_mm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track36.track36_quotient_dim_deg4_linear_scale' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track36.cubicDiffWall_wt_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track36.wall36A_quotient_dim_2cut_cubic_diff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track36.separable_polarForm_matsq_outputs_tensor_rank_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track36.track36_unstructured_deg4_matsq_quarter_nsq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track36.track36_unstructured_deg4_matsq_direct_7_6' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track36.track36_quotient_dim_deg4_matsq_quarter_nsq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track36.track36_single_deg4_matsq_zero_cut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track36.unstructured_deg4_collapse_to_deg3_subspace_on' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track36.track36_unstructured_deg4_dmix_mm' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track36.track36_quotient_dim_deg4_quad_shifted_dmix_mm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track36.lin_mul_in_deg2PureB_cross_polar_rank_le_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track36.lin_mul_in_deg2PureA_cross_polar_rank_le_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track36.deg3_pureB_affine_stepped_peeling' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track36.deg3_pureA_affine_stepped_peeling' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track36.track36_pureB_prep_and_affine_stepped_mm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track36.track36_pureA_prep_and_affine_stepped_mm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track36.track36_deg3_or_affine_stepped_dmix_mm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track36.peel_affine_stepped_to_22_program' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track36.track36_hybrid_22_and_affine_stepped_mm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track36.track36_hybrid_22_and_affine_stepped_quotient_dim_mm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track36.track36_hybrid_22_and_affine_stepped_matsq_quarter_nsq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track36.track36_hybrid_22_and_affine_stepped_quotient_dim_matsq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track36.isFiveFormSyzygyOn_of_koszul' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track36.f2Deriv_five_quad_mul_cubic' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track36.sum_quad_mul_cubic_isDegLe4_iff_syzygy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track36.local_vanish_3form_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track36.exterior_5form_koszul_rigidity_on' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track36.exterior_5form_koszul_rigidity_s1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track36.exterior_5form_koszul_rigidity_s2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track36.finrank_fiveFormSyzygySubmodule_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track36.galois_deg5_obstruction_family_general_s' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track36.deg5_s1_f2_6_counterexample_rank6' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track36.deg5_s2_f4_6_counterexample_rank12' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track36.deg5_s3_f8_6_counterexample_rank18' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track36.exterior_5form_koszul_threshold_exact_dichotomy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
