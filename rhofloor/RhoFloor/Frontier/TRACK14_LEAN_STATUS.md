# Track 14 Lean 4 Formalization Status (`Track 10B`: Exact Symplectic Sheet-Cover Tightness & Multilinear (`k`-Tensor) Sharp Adaptive Surjectivity)

**Formalization file:** [`RhoFloor/Frontier/Track14.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track14.lean) (`6,349` lines, `82` proved declarations: `40` public `theorem`s, `35` public `lemma`s, `7` private helper lemmas)

**Verification command & result:**
```bash
cd /home/futurepaul/.t3/projects/rhofloor && lake env lean RhoFloor/Frontier/Track14.lean
# Exit code: 0 (ZERO errors, ZERO warnings, ZERO output)
```

**Integrity audit:**
- Imports: 100% self-contained, importing **only Mathlib4** (`Mathlib.LinearAlgebra.Dimension.Finrank`, `Mathlib.LinearAlgebra.Dual.Defs`, `Mathlib.LinearAlgebra.Matrix.Rank`, `Mathlib.LinearAlgebra.Matrix.DotProduct`, `Mathlib.Data.ZMod.Basic`, `Mathlib.FieldTheory.Finite.GaloisField`, `Mathlib.RingTheory.Trace.Basic`, `Mathlib.Analysis.SpecialFunctions.Complex.Circle`, `Mathlib.Tactic`).
- `sorry`: **0** (only mentioned in header docstring)
- Custom `axiom`: **0**
- `native_decide`: **0** (the finite `𝔽₁₆` 3-level separation theorem uses pure kernel `decide`!)
- `unsafe` / `admit` / `set_option` / `implemented_by` / `extern`: **0**
- Axiom dependencies: All **40/40** public `theorem`s were independently audited via `#print axioms` through `lake env lean --stdin`; every single declaration depends strictly on `[propext, Classical.choice, Quot.sound]`.

---

## 1. Master Index of Formalized `[ADVANCE]` and `[WALL]` Theorems

### Section 0 — Additive Characters, Quadratic Gauss-Sum Squaring Bound & Polar-Rank Drop (Every Finite Field `𝔽_q`)

| Tag | Lean Theorem Name | Location | What It Proves |
|---|---|---|---|
| `[INFRA]` | `NontrivialAddChar.quad_gauss_sum_sq_le` | [Track14.lean:L263](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track14.lean#L263) | Exact quadratic Gauss-sum squaring bound `‖∑_{w ∈ W} χ(q(w))‖² ≤ |W| · q^{dim(ker ω)}` for any quadratic map `q` with bilinear polar form `ω`, valid uniformly in even and odd characteristic. |
| `[INFRA]` | `NontrivialAddChar.quad_gauss_sum_norm_mul_pow_le` | [Track14.lean:L337](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track14.lean#L337) | Polar-rank form `‖∑_{w ∈ W} χ(q(w))‖ · q^r ≤ |W|` whenever `2r ≤ dim(range ω)`. |

---

### Section 1 — `[ADVANCE 1]`: Exact Hyperbolic Affine-Sheet Dimension Thresholds Over Every Finite Field `𝔽_q`

| Tag | Lean Theorem Name | Location | What It Proves |
|---|---|---|---|
| `[ADVANCE]` | `hyperbolic_sheet_surjective_of_dim_gt` | [Track14.lean:L750](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track14.lean#L750) | **Exact Nonzero-Target Threshold (Lower Bound on Codimension):** Over every finite field `𝔽_q`, every affine sheet `z₀ + W ⊆ 𝔽_q^{2b}` with `dim W ≥ b + 1` maps surjectively onto all of `𝔽_q` under `Q_b(x, y) = x · y`. |
| `[ADVANCE]` | `hyperbolic_nonzero_avoiding_dim_b` | [Track14.lean:L768](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track14.lean#L768) | **Matching Upper Witness (`dim = b`):** Explicit `b`-dimensional totally singular sheet `{(x, 0)}` avoids every nonzero target `t ≠ 0`, proving `max dim = b` is exact over every `𝔽_q`. |
| `[ADVANCE]` | `hyperbolic_zero_avoiding_dim_le` | [Track14.lean:L1067](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track14.lean#L1067) | **Exact Zero-Target Threshold (Even & Odd `q`):** Over every finite field `𝔽_q`, every affine sheet `z₀ + W ⊆ 𝔽_q^{2b}` avoiding `0` satisfies `dim W ≤ b - 1` (reduces to `totSing_perp_no_avoiding_line` via orthogonal-slice character sum `|{z ∈ W₀⊥ : Q_b(z) = 0}| = (2q - 1) q^{b-1}`). |
| `[ADVANCE]` | `hyperbolic_zero_avoiding_dim_pred` | [Track14.lean:L1369](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track14.lean#L1369) | **Matching Upper Witness (`dim = b - 1`):** For every `b ≥ 1` and every field `K`, explicit `(b - 1)`-dimensional affine sheet `z₀ + W` on which `Q_b ≡ 1 ≠ 0`, proving `max dim = b - 1` is exact over every `𝔽_q`. |

---

### Section 2 — `[ADVANCE 2]`: Exact `𝔽₂` Symplectic Sheet-Cover Tightness, Kerdock Spreads & Asymptotic `4/3` Separation

| Tag | Lean Theorem Name | Location | What It Proves |
|---|---|---|---|
| `[ADVANCE]` | `ip_f2_fiber1_cover_lb` | [Track14.lean:L1543](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track14.lean#L1543) | Any affine-sheet cover of `Q_b⁻¹(1) ⊆ 𝔽₂^{2b}` (`b ≥ 1`) requires **at least `2^b - 1`** sheets (`|Q_b⁻¹(1)| = 2^{b-1}(2^b - 1)` and each `0`-avoiding sheet has size `≤ 2^{b-1}`; recovers Cohen–Shinkar 2014, ECCC TR14-099, Theorem 1.5, for one-sided `DNF_⊕(IP_b)`). |
| `[ADVANCE]` | `ip_f2_fiber1_partition_exact` | [Track14.lean:L1580](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track14.lean#L1580) | **Exact Tightness for `Q_b⁻¹(1)` (All `b ≥ 1`):** Explicit pairwise-disjoint affine partition of `Q_b⁻¹(1)` of size **`2^b - 1`** (indexing by `y ≠ 0`), proving exact one-sided cover number `DNF_⊕(IP_b) = 2^b - 1`. |
| `[ADVANCE]` | `ip_f2_fiber0_cover_lb` | [Track14.lean:L1651](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track14.lean#L1651) | Any affine-sheet cover of `Q_b⁻¹(0) ⊆ 𝔽₂^{2b}` (`b ≥ 1`) requires **at least `2^{b-1} + 1`** sheets (`|Q_b⁻¹(0)| = 2^{b-1}(2^b + 1)` and each sheet has size `≤ 2^b`). |
| `[ADVANCE]` | `ip_f2_dim_b_sheets_nonempty_inter` | [Track14.lean:L1694](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track14.lean#L1694) | **Symplectic Non-Disjointness Obstruction:** Every two `b`-dimensional affine sheets contained in `Q_b⁻¹(0)` have **nonempty intersection** (proved via `z₁ - z₂ ∈ (W₁ ⊓ W₂)⊥ = W₁ ⊔ W₂`). |
| `[ADVANCE]` | `ip_f2_fiber0_kerdock_spread_exact` | [Track14.lean:L1826](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track14.lean#L1826) | **Exact Kerdock-Spread Tightness for `Q_{2k}⁻¹(0)` (Every Even `b = 2k ≥ 2`):** Following Kantor (1982) and Calderbank–Cameron–Kantor–Seidel (1997), using `GaloisField 2 (2k - 1)` (`Tr(1) = 1`, `Tr(x²) = Tr(x)`), the `2^{2k-1}` alternating Kerdock sheets `{(M_t(y), y)}` with `M_t(u, a) = (Tr(tu)•t + t²u + a•t, Tr(tu))` plus `{(x, 0)}` **exactly cover `Q_{2k}⁻¹(0)` in `2^{2k-1} + 1` sheets** (zero gap!). |
| `[ADVANCE]` | `ip_f2_full_cube_cover_lb` | [Track14.lean:L2121](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track14.lean#L2121) | **Full-Cube Two-Sided Monochromatic Cover Lower Bound (All `b ≥ 1`):** Covering all of `𝔽₂^{2b}` by sheets each missing some value of `Q_b` (`DNF_⊕(Q_b) + DNF_⊕(¬Q_b)`) requires **`≥ 3 · 2^{b-1}`** sheets (at `b = 3`: `≥ 12`, beating Track 10's `4` by `3×` and naive symplectic `8` by `1.5×`). |
| `[ADVANCE]` | `ip_f2_full_cube_cover_exact_even` | [Track14.lean:L2181](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track14.lean#L2181) | **Exact Full-Cube Cover Tightness (Every Even `b = 2k ≥ 2`):** Combining the Kerdock spread (`2^{2k-1} + 1`) and `Q_{2k}⁻¹(1)` partition (`2^{2k} - 1`) achieves **exact minimum two-sided monochromatic cover size `3 · 2^{2k-1}`** (zero gap!). |
| `[ADVANCE]` | `ip_f2_fiber0_disjoint_partition_lb` | [Track14.lean:L2222](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track14.lean#L2222) | Because no two `b`-dim sheets in `Q_b⁻¹(0)` are disjoint, every **pairwise-disjoint** affine partition of `Q_b⁻¹(0)` requires **`≥ 2^b`** sheets (all `b ≥ 1`). |
| `[ADVANCE]` | `ip_f2_full_cube_disjoint_partition_lb` | [Track14.lean:L2322](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track14.lean#L2322) | Every **pairwise-disjoint** fiber-avoiding affine partition of `𝔽₂^{2b}` requires **`≥ 2^{b+1} - 1`** sheets (all `b ≥ 1`). |
| `[ADVANCE]` | `ip_f2_full_cube_disjoint_partition_exact` | [Track14.lean:L2376](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track14.lean#L2376) | **Exact Disjoint-Partition Tightness & Asymptotic `4/3` Separation (All `b ≥ 1`):** Explicit disjoint partition of `𝔽₂^{2b}` of size **`2^{b+1} - 1`** (fixing `y`). For every even `b = 2k ≥ 2`, the ratio of disjoint affine partitions / `⊕`-DTs to two-sided monochromatic affine covers (`DNF_⊕(Q_b) + DNF_⊕(¬Q_b)`) is `(2^{b+1} - 1) / (3 · 2^{b-1}) = 4/3 - 1 / (3 · 2^{b-1})` (`7/6` at `b = 2`, `31/24` at `b = 4`, approaching `4/3` strictly from below), while the ratio vs. one-sided `DNF_⊕(Q_b)` is `(2^{b+1} - 1) / (2^b - 1) = 2 + 1 / (2^b - 1)` (asymptotic `2`). |

---

### Section 3 — `[ADVANCE 3]`: Multi-Output Symplectic Bounds, Sharp Arbitrary-Field `X * Yᵀ` (`b - m + 1`), Adjugate Wall & Exact `⊕`-DT Complexity

*(Note: `Res(⊕)` proof complexity motivates the affine-sheet cover problem studied here; `Track14.lean` formalizes exact affine-sheet covers and `ParityDT` leaf complexity rather than a `Res(⊕)` proof system itself.)*

| Tag | Lean Theorem Name | Location | What It Proves |
|---|---|---|---|
| `[ADVANCE]` | `multi_bilinear_surjective_of_codim_le` | [Track14.lean:L2550](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track14.lean#L2550) | Over every finite field `𝔽_q`, any `m`-output bilinear map `B : 𝔽_q^b × 𝔽_q^b → 𝔽_q^m` of pencil rank `≥ ρ` (`1 ≤ ρ`, `m ≤ ρ ≤ b`) is surjective onto `𝔽_q^m` on every affine sheet of codimension `≤ ρ - m` (so avoiding sheets require `codim(W) ≥ ρ - m + 1`). |
| `[ADVANCE]` | `multi_bilinear_sheet_cover_lb` | [Track14.lean:L2655](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track14.lean#L2655) | Any finite cover of `𝔽_q^b × 𝔽_q^b` by fiber-avoiding affine sheets for a pencil-rank-`≥ ρ` map `B` has size **`≥ q^{ρ - m + 1}`**. |
| `[ADVANCE]` | `multi_bilinear_tight_witness_m2_f2` | [Track14.lean:L2712](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track14.lean#L2712) | **Exact Tightness Witness for `m = 2`, All `ρ ≥ 2` over `𝔽₂`:** Explicit direct sum `B = 𝔽₄-mult ⊕ Toeplitz_{ρ-2}` on `b = ρ + 1` has pencil rank `≥ ρ` and an affine sheet of exact codimension `ρ - 1 = ρ - m + 1` avoiding `![1, 0]`. *(Honest scope note: tightness of `ρ - m + 1` is proved for `m = 1` (all `q`) and `m = 2` (all `ρ ≥ 2` over `𝔽₂`); it is NOT claimed tight for `m ≥ 3`.)* |
| `[ADVANCE]` | `matmul_symplectic_surjective_of_codim_le` | [Track14.lean:L3362](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track14.lean#L3362) | **Finite-Field Rank-Stratified Gauss-Sum Bound (`codim ≥ b - 2m`, All `𝔽_q`, `m ≥ 1`, `b ≥ 2m + 1`):** Using exact polar rank `2 b · rank(Λ)` and rank-stratified count `N_q(m, s) ≤ q^{2ms}`, `X * Yᵀ : (𝔽_q^{m×b})² → 𝔽_q^{m×m}` is surjective on every affine sheet of codimension `≤ b - 2m - 1`. |
| `[ADVANCE]` | `matmul_symplectic_sheet_cover_lb` | [Track14.lean:L3631](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track14.lean#L3631) | Finite-field Gauss-sum sheet cover corollary **`≥ q^{b - 2m}`** for `X * Yᵀ` (`m ≥ 1, b ≥ 2m + 1`), doubling Track 10's exponent from `b/2` to `b`. |
| `[ADVANCE]` | `matmul_sharp_surjective_of_codim_le` | [Track14.lean:L3691](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track14.lean#L3691) | **Sharp Arbitrary-Field Matrix Multiplication Surjectivity (`codim ≤ b - m → surjective`, Every Field `K`, All `m ≤ b`!):** *(Linear-algebraic sharpening suggested by Astra-6.3.)* Over EVERY field `K` (finite or infinite) and ALL `m ≤ b`, via row-filtration of `D⊥` and greedy independent row selection modulo `H`, every affine sheet of codimension `k ≤ b - m` maps surjectively onto all of `K^{m×m}` under `X * Yᵀ` — forcing avoiding `codim ≥ b - m + 1` and matching `m = 1` (`b`) and `m = b = 2` (`1`) on the nose! |
| `[ADVANCE]` | `matmul_sharp_sheet_cover_lb` | [Track14.lean:L4174](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track14.lean#L4174) | **Sharp Matrix-Multiplication Sheet-Cover Lower Bound (`≥ q^{b - m + 1}`, All `1 ≤ m ≤ b`, Every `𝔽_q`):** Improves `matmul_symplectic_sheet_cover_lb` (`q^{b - 2m}`) by a factor of `q^{m + 1}` and extends down to `b = m`. |
| `[WALL]` | `matmul_f2_m2_b2_adjugate_hyperplane_wall` | [Track14.lean:L4230](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track14.lean#L4230) | **Adjugate Hyperplane Wall (`codim = 1 = b - m + 1 < b`):** At `m = 2, b = 2` over `𝔽₂`, the single codimension-`1` hyperplane `X 0 1 + Y 0 0 = 1` misses the swap matrix `!![0, 1; 1, 0]`, refuting `codim ≥ b` for `m ≥ 2` and matching `matmul_sharp_surjective_of_codim_le`'s `b - m + 1 = 1` exactly! |
| `[ADVANCE]` | `ParityDT.induces_disjoint_affine_partition` | [Track14.lean:L4331](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track14.lean#L4331) | Every parity decision tree (`⊕`-DT) `T` induces a pairwise-disjoint affine-sheet partition of size **`≤ T.leafCount`** (unreachable leaves dropped) on which `T.eval` is constant on each sheet. |
| `[ADVANCE]` | `parityDT_innerProduct_leafCount_lb` | [Track14.lean:L4492](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track14.lean#L4492) | **Exact `⊕`-DT Lower Bound for Inner Product:** Every parity decision tree computing `Q_b(x, y) = x · y` on `𝔽₂^{2b}` (`b ≥ 1`) has **`≥ 2^{b+1} - 1`** leaves. |
| `[ADVANCE]` | `parityDT_innerProduct_leafCount_exact` | [Track14.lean:L4627](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track14.lean#L4627) | **Exact Matching `⊕`-DT Upper Bound (`leafCount = 2^{b+1} - 1`, All `b`):** Explicit recursive `ParityDT` (`ipParityTreeFrom`) querying all `b` bits of `y`, outputting `0` on `y = 0` (`1` leaf) and querying `x · y` on each of the `2^b - 1` nonzero `y` branches (`2` leaves each), achieving exact `1 + 2(2^b - 1) = 2^{b+1} - 1` leaves! |

---

### Section 4 — `[ADVANCE 4]` & `[ADVANCE 5]`: Multilinear (`k`-Tensor) Sharp Adaptive Surjectivity & Exact Slice-Rank Characterization

| Tag | Lean Theorem Name | Location | What It Proves |
|---|---|---|---|
| `[ADVANCE]` | `klinear_diag_surjective_m1` | [Track14.lean:L4957](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track14.lean#L4957) | **Sharp `k`-Linear Diagonal Surjectivity (`b ≥ 1 + kr`, Every Field `K`, All `k ≥ 2`):** `∑_{t < b} ∏_{p < k} X_p(t)` restricted to any codimension-`≤ r` affine subspaces `u_p + U_p ⊆ K^b` is surjective onto `K`. |
| `[WALL]` | `klinear_diag_wall_below` | [Track14.lean:L4967](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track14.lean#L4967) | **Matching Sharpness Wall (`b = kr`):** Killing disjoint `r`-coordinate blocks on the `k` modes kills `kDiagForm K k (kr)` identically, missing `1`. |
| `[ADVANCE]` | `trilinear_1mm_reduction_to_bilinear` | [Track14.lean:L5058](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track14.lean#L5058) | **Exact Zero-Slack `(1, m, m)` Lifting Reduction (`b ≥ m + 3r → b' ≥ m + 2r`, Every Field `K`):** Finds a target-independent `x ∈ u₀ + U₀` of support `b' ≥ m + 2r` such that any projected `m × m` bilinear solution `(Y', Z')` on codim-`≤ r` subspaces in `K^{b'}` (supplied separately by Track 10's `adaptive_bilinear_surjective_pairing`) lifts to a `(1, m, m)` trilinear solution. |
| `[WALL]` | `trilinear_1mm_wall_below` | [Track14.lean:L5143](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track14.lean#L5143) | **Matching `(1, m, m)` Sharpness Wall (`b = m + 3r - 1`, Every Field `K`):** Killing disjoint `r`-blocks on `x, Y, Z` caps `rank(Y diag(x) Zᵀ) ≤ m - 1`, missing `I_m`. |
| `[ADVANCE]` | `trilinear_affine_surjective_iff_no_slice_decomp` | [Track14.lean:L5288](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track14.lean#L5288) | **Exact Balanced Slice-Rank Characterization (Every Field `K`):** A trilinear form `T : E₁ × E₂ × E₃ → K` is affinely surjective on all codim-`≤ (r₁, r₂, r₃)` affine subspaces **if and only if** `¬ HasBalancedSliceDecomp T r₁ r₂ r₃` (builds on Sawin–Tao 2016, Lemma 1(iv), retaining individual codimension budgets and upgrading linear vanishing to full affine surjectivity over every field `K`). |
| `[ADVANCE]` | `trilinear_affine_surjective_of_slice_rank_gt` | [Track14.lean:L5504](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track14.lean#L5504) | **Tao Slice-Rank Corollary:** If Tao's slice rank satisfies `sliceRank(T) > r₁ + r₂ + r₃`, then `T` is affinely surjective on all codim-`≤ (r₁, r₂, r₃)` affine subspaces. |
| `[WALL]` | `trilinear_flattening_rank_wall` | [Track14.lean:L5528](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track14.lean#L5528) | **3-Tensor Flattening-Rank Wall (Every Field `K`, Every `b ≥ 2`):** `T_wall(x, y, z) = x₀(y·z) + y₀(x·z) + z₀(x·y)` has ALL THREE flattening ranks maximal (`= b`, injective in every mode), yet `HasSliceRankLe T_wall 3` and vanishes identically on codim-`1` hyperplanes `{x₀ = 0} × {y₀ = 0} × {z₀ = 0}`. |

---

### Section 5 — `[WALLS]`: Universal `k`-Linear Orthogonality Bound, `(m, m, m)` Zero-Target Walls & Strict 3-Level Ordered-Mode Adaptivity Hierarchy

| Tag | Lean Theorem Name | Location | What It Proves |
|---|---|---|---|
| `[WALL]` | `klinear_orth_dim_sum_le` | [Track14.lean:L5606](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track14.lean#L5606) | **Universal `k`-Linear Orthogonality Bound (Every Field `K`, All `k ≥ 2`; cf. Tao 2016 diagonal slice-rank lemma):** If `∀ t, w t ≠ 0` and `W₀, …, W_{k-1} ≤ K^b` satisfy `∑_t w_t ∏_p X_p(t) = 0` on `∏_p W_p`, then `∑_p dim W_p ≤ (k - 1) b`. |
| `[WALL]` | `klinear_orth_dim_sum_sharp` | [Track14.lean:L5760](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track14.lean#L5760) | **Exact Sharpness of `(k - 1) b`:** Witness `W₀ = ⊥, W_p = ⊤ (p ≥ 1)` achieves exact equality `∑_p dim W_p = (k - 1) b`. |
| `[WALL]` | `trilinear_mmm_zero_target_wall_fq_general` | [Track14.lean:L5794](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track14.lean#L5794) | **`(m, m, m)` Zero-Target Wall Over Every `𝔽_q` (`m = q^b - 1, r = 1`):** Using all nonzero normals `{a · x = 1}` forces `span(X) = span(Y) = span(Z) = K^b`, making the zero 3-tensor `T = 0` unsolvable. |
| `[WALL]` | `trilinear_mmm_zero_target_wall_f2_m3_r1_b3` | [Track14.lean:L5900](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track14.lean#L5900) | **Concrete Small `(m, m, m)` Zero-Target Wall (`m = 3, r = 1, b = 3`, `𝔽₂`):** Just 3 codim-`1` hyperplanes `{x₀ = 1}, {x₁ = 1}, {x₀ + x₁ = 1}` on each mode make `T = 0` unsolvable in `𝔽₂³` (proving `b = s + 3r` fails for `(m, m, m)` when `m` is not controlled!). |
| `[WALL]` | `trilinear_1mm_pg1q_wall_general` | [Track14.lean:L6027](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track14.lean#L6027) | **Universal `𝔽_q` `1-Fixed ≻ 2-Fixed` Separation (`m = q + 1, r = 1, b = q + 4`):** `PG(1, q)` inside a 2-plane blocks every 2-fixed `(x, Y)`, while an explicit 1-fixed `x ∈ U₀` hits every target `T ∈ K^{(q+1)×(q+1)}`. |
| `[WALL]` | `trilinear_three_level_adaptivity_separation_f16` | [Track14.lean:L6325](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track14.lean#L6325) | **Full 3-Level Ordered-Mode Adaptivity Separation (`Adaptive ≻ 1-Fixed ≻ 2-Fixed`, Kernel `decide`):** On `B(x, y, z) = (x·y·z in 𝔽₁₆) mod 4 : (𝔽₂⁴)³ → 𝔽₂²` (with `f16Mul` bilinearity/commutativity and `U₁, U₂, U₃` 2-dim subspace closure of size `4 = |𝔽₂²|` verified inside the theorem, with designated first mode `x` and second mode `y`), `(U₁, U₂, U₃)` separates Adaptive from 1-Fixed and `(U₂, U₁, U₃)` separates 1-Fixed from 2-Fixed. |

---

## 2. `#print axioms` Verification Output

Verified directly against [`RhoFloor/Frontier/Track14.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track14.lean) via `lake env lean --stdin` (exit code `0`, all **40/40** public theorems):

```text
'RhoFloor.Frontier.Track14.NontrivialAddChar.quad_gauss_sum_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track14.NontrivialAddChar.quad_gauss_sum_norm_mul_pow_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track14.hyperbolic_sheet_surjective_of_dim_gt' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track14.hyperbolic_nonzero_avoiding_dim_b' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track14.hyperbolic_zero_avoiding_dim_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track14.hyperbolic_zero_avoiding_dim_pred' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track14.ip_f2_fiber1_cover_lb' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track14.ip_f2_fiber1_partition_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track14.ip_f2_fiber0_cover_lb' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track14.ip_f2_dim_b_sheets_nonempty_inter' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track14.ip_f2_fiber0_kerdock_spread_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track14.ip_f2_full_cube_cover_lb' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track14.ip_f2_full_cube_cover_exact_even' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track14.ip_f2_fiber0_disjoint_partition_lb' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track14.ip_f2_full_cube_disjoint_partition_lb' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track14.ip_f2_full_cube_disjoint_partition_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track14.multi_bilinear_surjective_of_codim_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track14.multi_bilinear_sheet_cover_lb' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track14.multi_bilinear_tight_witness_m2_f2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track14.matmul_symplectic_surjective_of_codim_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track14.matmul_symplectic_sheet_cover_lb' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track14.matmul_sharp_surjective_of_codim_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track14.matmul_sharp_sheet_cover_lb' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track14.matmul_f2_m2_b2_adjugate_hyperplane_wall' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track14.ParityDT.induces_disjoint_affine_partition' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track14.parityDT_innerProduct_leafCount_lb' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track14.parityDT_innerProduct_leafCount_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track14.klinear_diag_surjective_m1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track14.klinear_diag_wall_below' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track14.trilinear_1mm_reduction_to_bilinear' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track14.trilinear_1mm_wall_below' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track14.trilinear_affine_surjective_iff_no_slice_decomp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track14.trilinear_affine_surjective_of_slice_rank_gt' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track14.trilinear_flattening_rank_wall' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track14.klinear_orth_dim_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track14.klinear_orth_dim_sum_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track14.trilinear_mmm_zero_target_wall_fq_general' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track14.trilinear_mmm_zero_target_wall_f2_m3_r1_b3' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track14.trilinear_1mm_pg1q_wall_general' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track14.trilinear_three_level_adaptivity_separation_f16' depends on axioms: [propext, Classical.choice, Quot.sound]
```
