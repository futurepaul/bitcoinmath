# Track 17 Lean 4 Formalization Status (`Track 12B` + `Track 14B`: Crossing the `h = n²/2` Polarized Compression Fence, Exact `X * Yᵀ` Avoiding-Codimension Classification, & Universal Odd-`b` Hyperbolic Sheet Covers)

**Formalization file:** [`RhoFloor/Frontier/Track17.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track17.lean) (`6,822` lines, `130` proved declarations: `38` public `theorem`s, `84` public `lemma`s, `8` private helper lemmas)

**Verification command & result:**
```bash
cd /home/futurepaul/.t3/projects/rhofloor && lake env lean RhoFloor/Frontier/Track17.lean
# Exit code: 0 (ZERO errors, ZERO warnings, ZERO output)
```

**Integrity audit:**
- Imports: 100% self-contained, importing **only Mathlib4** (`Mathlib.Algebra.Field.ZMod`, `Mathlib.LinearAlgebra.Matrix.ToLin`, `Mathlib.LinearAlgebra.Matrix.Rank`, `Mathlib.LinearAlgebra.Matrix.NonsingularInverse`, `Mathlib.LinearAlgebra.Matrix.DotProduct`, `Mathlib.LinearAlgebra.Dimension.Finrank`, `Mathlib.LinearAlgebra.Dual.Lemmas`, `Mathlib.FieldTheory.Finite.GaloisField`, `Mathlib.RingTheory.Trace.Basic`, `Mathlib.Data.Fintype.Card`, `Mathlib.Data.Fintype.Pigeonhole`, `Mathlib.Tactic`).
- `sorry`: **0** (only mentioned in header docstring)
- Custom `axiom`: **0**
- `native_decide`: **0**
- `unsafe` / `admit` / `implemented_by` / `extern`: **0**
- `set_option`: only strict type-hygiene options `set_option autoImplicit false` and `set_option relaxedAutoImplicit false` (zero `maxHeartbeats` or linter suppressions).
- Axiom dependencies: All **38/38** public `theorem`s were independently audited via `#print axioms` through `lake env lean --stdin`; every single declaration depends strictly on `[propext, Classical.choice, Quot.sound]`.

---

## 1. Master Index of Formalized `[ADVANCE]` and `[WALL]` Theorems

### Section 0 — Shared Alternating Bilinear Forms & Even Dimension Over Every Field `K`

| Tag | Lean Theorem Name | Location | What It Proves |
|---|---|---|---|
| `[INFRA]` | `alternating_nondegenerate_even_finrank` | [Track17.lean:L79](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track17.lean#L79) | Over **every** field `K` (characteristic `2` or odd), any finite-dimensional `K`-vector space admitting a nondegenerate alternating bilinear form has **even dimension** (used in both Section 1's `𝔽₂` polar-form rank-`≤ 2` decomposition and Section 3's odd-`b` hyperbolic cover obstruction). |

---

### Section 1 — `[FRONTIER A: Track 12B]` Crossing the `h = n²/2` Polarized Compression Fence (`1/4 → 6 - 4√2 ≈ 0.3431` Purely Over `𝔽₂`)

| Tag | Lean Theorem Name | Location | What It Proves |
|---|---|---|---|
| `[INFRA]` | `f2MMTensorRank_cube_le_rect` | [Track17.lean:L691](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track17.lean#L691) | Exact Strassen cyclic-Kronecker cube reduction over `𝔽₂`: `R_{𝔽₂}(MM_{p · k · q}) ≤ R_{𝔽₂}(MM_{p, k, q})³`. |
| `[INFRA]` | `deg2_product_polarForm_step` | [Track17.lean:L1023](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track17.lean#L1023) | Pure-`ℤ` Walsh squaring bound: if `u, v, u · v` all have semantic Boolean degree `≤ 2` over `𝔽₂`, then `polarForm (u · v)` lies in a rank-`≤ 2` bilinear span (every `AND` gate contributes `≤ 2` to bilinear tensor rank). |
| `[INFRA]` | `deg2_program_polarForm_span` | [Track17.lean:L1101](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track17.lean#L1101) | Every semantic degree-`≤ 2` `MCProgram` of `m` `AND` gates has all wire polar forms in a single `≤ 2m`-dimensional rank-`1` bilinear span. |
| `[INFRA]` | `deg2_mc_polarized_f2mmRect_tensor_rank_le` | [Track17.lean:L1175](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track17.lean#L1175) | Polarized rectangular `MM_{p, k, q}` bilinear tensor-rank bound `f2MMRectTensorRank p k q ≤ 2 * C.mcSize` for any semantic degree-`≤ 2` circuit whose polar form matches `X * Y`. |
| `[INFRA]` | `polarized_constraint_split` | [Track17.lean:L1564](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track17.lean#L1564) | Splits any subspace `V ≤ Mat_n(𝔽₂)²` into `(H_A, H_Bᵀ, Λ)` with `dim H_A + dim H_Bᵀ = codim V`, `(matPerp H_A, 0) ⊆ V`, and `{(Λ B, B) | Bᵀ ∈ matPerp H_Bᵀ} ⊆ V`. |
| `[ADVANCE]` | `stepB_single_side_rank_drop` | [Track17.lean:L1655](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track17.lean#L1655) | **Zero-Slack Single-Side Rank-Drop Lemma:** For any `H ≤ Mat_n(𝔽₂)` with `dim H = 0 ∨ dim H ≤ (a₁ + a₂) * (b + 1)` (`a₁, a₂ ≤ n`), there exist `U₁, V₁ ≤ 𝔽₂^n` (`dim U₁ ≤ a₁, dim V₁ ≤ a₂`) forcing `rank M ≤ b` on `H ∩ {Mᵀ U₁ = 0, M V₁ = 0}` (25-line tuple-counting proof with zero `GL_n` and zero `+ 1` slack). |
| `[INFRA]` | `stepB_two_sided_correction` | [Track17.lean:L1788](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track17.lean#L1788) | Exact two-sided linear correction `Γ : Mat_n →ₗ corrSubspace U₁ × dataSubspace V₁` neutralizing `H` when `rank M ≤ b` on the annihilated sub-block. |
| `[ADVANCE]` | `row_filtration_backsub_proj` | [Track17.lean:L1981](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track17.lean#L1981) | **Row-Filtration Projection Back-Substitution Lemma (Purely Over `𝔽₂`):** Given `V_A ≤ Mat_n(𝔽₂)` (`codim ≤ h_A`) and `V₁B, W_B ≤ 𝔽₂^n` (`dim ≤ a₂, b`) with `h_A + n(a₂ + b) + n(m - 1) + 2pn ≤ n²` (`k + 1 ≤ m`), constructs row-selector `P : Mat_{p×n}`, column-selector `T : Mat_{n×k}` (`cols ∈ vecPerp W_B`), and linear embedding `ΦA : Mat_{p×k} →ₗ V_A` (`rows ∈ vecPerp V₁B`) with `P * ΦA(X) * T = X` identically! |
| `[ADVANCE]` | `polarized_hybrid_rect_extraction_left` | [Track17.lean:L2462](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track17.lean#L2462) | **Hybrid Polarized Rectangular Extraction (Left-Heavy Split):** Applies two-sided correction ONLY to `H_Bᵀ` (eliminating `V₁A ⊥ V₁B`) and `row_filtration_backsub_proj` to `matPerp H_A`, extracting exact polarized `MM_{p, k, q}` inside `V`. |
| `[ADVANCE]` | `polarized_hybrid_rect_extraction_right` | [Track17.lean:L2549](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track17.lean#L2549) | Exact transposed mirror for right-heavy splits `h_A < h_B`. |
| `[ADVANCE]` | `polarized_hybrid_beyond_half_nsq` | [Track17.lean:L2944](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track17.lean#L2944) | **Headline Crossing of `h = n²/2` Up to `(12 - 8√2) n² ≈ 0.68629 n²` Purely Over `𝔽₂`:** For every rational `num / den < 12 - 8√2` (`24 * num * den < num² + 16 * den²`, `num < den`) and every `V ≤ Mat_n(𝔽₂)²` with `den * codim V ≤ num * n²` (explicit `n ≥ N₀(num, den)`), extracts exact polarized `MM_{p, k, q}` inside `V` with `p, k, q ≥ (g_num * n) / (8 * g_den) = Ω(n)`. |
| `[ADVANCE]` | `polarized_pureA_extraction_all_the_way_to_nsq` | [Track17.lean:L2994](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track17.lean#L2994) | **Pure-`A` Extraction All the Way to `h_A < n²`:** For any `num < den` and any `HA ≤ Mat_n(𝔽₂)` with `den * dim HA ≤ num * n²`, extracts exact `MM_{p, k, n}` inside `matPerp HA × ⊤` with `p, k ≥ ((den - num) * n) / (8 * den)`, doubling Track 12's `n²/2` pure-`A` ceiling! |
| `[ADVANCE]` | `track17_subspace_deg2_of_polarized_rect` | [Track17.lean:L3058](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track17.lean#L3058) | Polarized rectangular circuit-to-tensor-rank bridge: `f2MMRectTensorRank p k q ≤ 2 * C.mcSize` and `f2MMTensorRank (p * k * q) ≤ (2 * C.mcSize) ^ 3`. |
| `[ADVANCE]` | `track17_subspace_deg2_hybrid_tensor_rank_le` | [Track17.lean:L3231](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track17.lean#L3231) | **Headline Circuit Tensor-Rank Reduction Up to `h < (12 - 8√2) n²`:** Any `f2MM n` circuit whose wires drop to `IsDegLe 2` on a subspace of codim `≤ (num / den) n²` (`num / den < 12 - 8√2`) satisfies `f2MMTensorRank (p * k * q) ≤ (2 * C.mcSize)^3` with `p, k, q = Ω(n)`. Combined with Track 12's `stepA_deg3_program_erasure` (`h = 2 * cubicSpanDim`, plus Track 12's separate affine-stepped reduction at `Track12.lean:6033–6038`) and external `ω_{𝔽₂} = 9/4` (which by tensor powering gives `R_{𝔽₂}(MM_N) ≥ N^{9/4}` for all `N ≥ 2`), this pushes the conditional `liminf t / n²` lower bound for `m = o(n^{9/4})` from **`1/4 = 0.25`** to **`6 - 4√2 ≈ 0.34314575`**. |
| `[ADVANCE]` | `track17_subspace_deg2_two_thirds_tensor_rank_le` | [Track17.lean:L3266](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track17.lean#L3266) | **Concrete `2/3` Milestone (`h ≤ (2/3) n²`, `n ≥ 9216`):** Yields `p, k, q ≥ n / 1152` and `f2MMTensorRank (p * k * q) ≤ (2 * C.mcSize)^3` (giving conditional `liminf t / n² ≥ 1/3` for `m = o(n^{9/4})` under external `ω_{𝔽₂} = 9/4`, strictly beating Track 12's `1/4`). |
| `[WALL]` | `oblivious_two_sided_pureA_wall_half_nsq` | [Track17.lean:L3294](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track17.lean#L3294) | **Oblivious Pure-`A` Wall (`h_A ≤ n²/2`):** Track 12's oblivious two-sided parameter system `a₁ + b ≤ n, a₂ + b ≤ n, h_A ≤ (a₁ + a₂) b` forces `2 * h_A ≤ n²`. |
| `[WALL]` | `hybrid_balanced_parameter_wall` | [Track17.lean:L3317](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track17.lean#L3317) | **Sharp Balanced Hybrid Parameter Wall (`h ≤ (12 - 8√2) n²`):** For even `h` at balanced split `h_A = h_B = h/2`, any `(a₁, a₂, b)` satisfying the stated parameter system `a₁ + b ≤ n, n(a₂ + b) + h/2 ≤ n², h/2 ≤ (a₁ + a₂) b` MUST satisfy `24 * h * n² ≤ h² + 16 * n⁴` (matching the asymptotic ceiling `12 - 8√2`; note `stepB_single_side_rank_drop` itself uses `(a₁ + a₂)(b + 1)` at finite `n`, which differs by `O(n)`). |

---

### Section 2 — `[FRONTIER B1: Track 14B]` Exact Avoiding-Codimension Classification of `X * Yᵀ` Over Every Field `K`

| Tag | Lean Theorem Name | Location | What It Proves |
|---|---|---|---|
| `[ADVANCE]` | `matmul_codim1_hits_singular` | [Track17.lean:L3600](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track17.lean#L3600) | Over **every** field `K` and all `m ≥ 1`, every codimension-`1` hyperplane `⟨U, X⟩ + ⟨V, Y⟩ = c` (`(U, V) ≠ 0`) hits **every singular matrix** `T ∈ Mat_m(K)` (`T.det = 0`) via 1-entry perturbation of a zero-column factorization `T = A₀ * Yᵀ`. |
| `[ADVANCE]` | `matmul_codim1_hits_invertible` | [Track17.lean:L3731](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track17.lean#L3731) | Over **every** field `K` and every `m ≥ 2` with `3 ≤ m ∨ ∃ lam : K, lam ≠ 0 ∧ lam ≠ 1`, every codimension-`1` hyperplane hits **every invertible matrix** `T ∈ GL_m(K)` via elementary transvections `X ↦ X(1 + t E_{i,j})` + diagonal/3-cycle/swap rigidity! |
| `[ADVANCE]` | `matmul_square_codim2_avoiding_witness` | [Track17.lean:L4125](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track17.lean#L4125) | **Universal Matching Codimension-`2` Witness:** For every field `K` and every `m ≥ 2`, the codim-`2` sheet `{X (m-1) 0 = 1 ∧ Y (m-1) 0 = 1}` avoids `T = diag(1, …, 1, 0)` under `X * Yᵀ` — proving exact `minAvoidCodim(m, m, K) = 2` for EVERY `(m, K)` with `m ≥ 2` and `(m, |K|) ≠ (2, 2)`! |
| `[WALL]` | `matmul_f2_m2_b2_adjugate_hyperplane_wall` | [Track17.lean:L4227](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track17.lean#L4227) | **Sole `m ≥ 2` Codim-`1` Exception (`m = b = 2, K = 𝔽₂`):** Self-contained 10-line algebraic proof that `{X 0 1 + Y 0 0 = 1}` avoids `!![0, 1; 1, 0]` over `ZMod 2`. |
| `[ADVANCE]` | `affine_sheet_contains_full_row_rank_gen` | [Track17.lean:L4296](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track17.lean#L4296) | Unified row-filtration full-row-rank lemma over every field `K` (`codim ≤ b - m` for all `m ≤ b`, OR `codim ≤ b - m + 1` for all `2 ≤ m ≤ b`). |
| `[ADVANCE]` | `affine_sheet_contains_full_row_rank` | [Track17.lean:L4631](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track17.lean#L4631) | **Full-Row-Rank Affine Sheet Theorem:** Over every field `K` and every `2 ≤ m ≤ b`, every affine sheet `z₀ + U ⊆ K^{m×b}` of codimension `≤ b - m + 1` contains a full-row-rank matrix. |
| `[INFRA]` | `matmul_surjective_of_codim_le_b_sub_m` | [Track17.lean:L4957](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track17.lean#L4957) | Self-contained arbitrary-field `codim ≤ b - m` surjectivity of `X * Yᵀ` (`1 ≤ m ≤ b`). |
| `[ADVANCE]` | `matmul_surjective_codim_b_sub_m_add_one_of_uncoupled` | [Track17.lean:L5003](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track17.lean#L5003) | **Universal Semi-Coupled `b - m + 1` Upgrade (Every Field `K`, All `2 ≤ m ≤ b`):** Every codim-`≤ b - m + 1` affine sheet with `W.map fst ≠ ⊤ ∨ W.map snd ≠ ⊤` is surjective onto all of `K^{m×m}` — forcing EVERY codim-`(b - m + 1)` avoiding sheet to be strictly coupled on both factors! |
| `[ADVANCE]` | `matmul_codim1_surjective_general` | [Track17.lean:L5084](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track17.lean#L5084) | **Universal Arbitrary-Field Codim-`1` Surjectivity:** Over EVERY field `K` (finite or infinite) and ALL `1 ≤ m ≤ b` with `m < b ∨ 3 ≤ m ∨ (m = 2 ∧ ∃ lam : K, lam ≠ 0 ∧ lam ≠ 1)`, every codim-`1` affine hyperplane is surjective onto `K^{m×m}`. |
| `[ADVANCE]` | `matmul_codim1_surjective_iff` | [Track17.lean:L5126](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track17.lean#L5126) | **Complete Exact `iff` Classification Over Every Finite Field `𝔽_q`:** Every codim-`1` affine hyperplane in `(K^{m×b})²` (`1 ≤ m ≤ b`) is surjective onto `K^{m×m}` **iff** `¬(m = 1 ∧ b = 1) ∧ ¬(m = 2 ∧ b = 2 ∧ Fintype.card K = 2)`. |
| `[ADVANCE]` | `matmul_square_sheet_cover_lb_sq` | [Track17.lean:L5261](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track17.lean#L5261) | **Square Matrix-Multiplication Sheet-Cover Lower Bound `≥ |K|²`:** Over every finite field `K` and every `m ≥ 2` with `3 ≤ m ∨ 3 ≤ |K|`, covering `(K^{m×m})²` by avoiding affine sheets requires `≥ |K|²` sheets (strictly beating Track 14's `|K|¹` bound at `m = b`). |

---

### Section 3 — `[FRONTIER B2: Track 14B]` Universal Odd-`b` Hyperbolic Sheet Covers (`≥ q^{2k} + 2`, `≤ 3 · 2^{2k-1}`, Exact `b = 3`)

| Tag | Lean Theorem Name | Location | What It Proves |
|---|---|---|---|
| `[ADVANCE]` | `hyperbolic_dim_b_sheets_nonempty_inter_general` | [Track17.lean:L5511](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track17.lean#L5511) | Over **every** field `K` (finite or infinite, any char), any two `b`-dimensional affine sheets inside `Q_b⁻¹(0)` have **nonempty intersection**. |
| `[ADVANCE]` | `hyperbolic_three_disjoint_max_isotropic_even` | [Track17.lean:L5554](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track17.lean#L5554) | **Geometric Even-Dimension Obstruction (Every Field `K`):** Three `b`-dimensional sheets in `Q_b⁻¹(0)` passing through a common point `z₀` with pairwise trivial subspace intersection `W_i ⊓ W_j = ⊥` induce a nondegenerate alternating form on `W₂`, forcing **`Even b`** via `alternating_nondegenerate_even_finrank`! |
| `[INFRA]` | `hyperbolic_fiber0_card_general` | [Track17.lean:L5665](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track17.lean#L5665) | Exact count `|Q_b⁻¹(0)| = q^{b-1}(q^b + q - 1)` over every finite field `K` (`b ≥ 1`), proved in 15 lines without character sums. |
| `[ADVANCE]` | `hyperbolic_odd_fiber0_cover_lb_general` | [Track17.lean:L5741](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track17.lean#L5741) | **Universal Odd-`b` Zero-Fiber Cover Lower Bound (`≥ |K|^{b-1} + 2`, Every Finite Field `𝔽_q`!):** For every finite field `K` and every odd `b = 2k + 1 ≥ 3`, any affine-sheet cover of `Q_b⁻¹(0)` requires **`≥ |K|^{b - 1} + 2`** sheets (resolving Track 14's Fence #1 lower bound via overlap-budget star collapse + `hyperbolic_three_disjoint_max_isotropic_even`!). |
| `[ADVANCE]` | `ip_f2_fiber1_dim_le_pred_walsh` | [Track17.lean:L6125](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track17.lean#L6125) | Pure-`ℤ` Walsh proof (`∑ (-1)^{x·y} = 2^b`) that every affine sheet in `Q_b⁻¹(1) ⊆ 𝔽₂^{2b}` has `finrank ≤ b - 1` (zero complex characters). |
| `[INFRA]` | `ip_f2_fiber1_cover_lb` | [Track17.lean:L6217](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track17.lean#L6217) | Self-contained `2^b - 1 ≤ I.card` lower bound for covering `Q_b⁻¹(1) ⊆ 𝔽₂^{2b}` (`b ≥ 1`). |
| `[ADVANCE]` | `ip_f2_odd_full_cube_cover_lb` | [Track17.lean:L6278](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track17.lean#L6278) | **Universal Odd-`b` Full-Cube Cover Lower Bound (`≥ 3 · 2^{b-1} + 1`):** For every odd `b = 2k + 1 ≥ 3`, covering `𝔽₂^{2b}` by `Q_b`-monochromatic affine sheets requires **`≥ 3 · 2^{2k} + 1`** sheets (`13` at `b = 3`, `49` at `b = 5`). |
| `[ADVANCE]` | `ip_f2_odd_fiber0_cover_ub` | [Track17.lean:L6385](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track17.lean#L6385) | **All-Odd-`b` Explicit Upper Bound (`3 · 2^{2k-1}`):** For every `k ≥ 1` (`b = 2k + 1 ≥ 3`), constructs an explicit linear `(2k + 1)`-subspace cover of `Q_{2k+1}⁻¹(0)` of size **`3 · 2^{2k - 1}`** (`6` at `b = 3`, `24` at `b = 5`) from `2^{2k}` linear coset sheets `S_c` plus `2^{2k-1}` lifted Kerdock spread sheets `T_t` over `GaloisField 2 (2k - 1)`. |
| `[ADVANCE]` | `ip_f2_b3_exact_covers` | [Track17.lean:L6766](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track17.lean#L6766) | **Exact `b = 3` Tightness (`6` and `13`):** Unconditionally establishes exact minimum cover size **`6`** for `Q_3⁻¹(0)` and exact minimum full-cube monochromatic cover size **`13`** for `Q_3` on `𝔽₂^6` (zero gap!). |

---

## 2. Honest Scope, External Assumptions, & Remaining Open Fences

1. **Fence A (Polarized `MM_n` Compression):**
   - **Unconditional Lean theorems:** `polarized_hybrid_beyond_half_nsq`, `polarized_pureA_extraction_all_the_way_to_nsq`, `track17_subspace_deg2_hybrid_tensor_rank_le`, `track17_subspace_deg2_two_thirds_tensor_rank_le`, `oblivious_two_sided_pureA_wall_half_nsq`, and `hybrid_balanced_parameter_wall` are 100% unconditional finite-`n` theorems over `𝔽₂`.
   - **External assumption for asymptotic cubic-wire lower bound:** Deriving `liminf t / n² ≥ 6 - 4√2 ≈ 0.3431` (or `≥ 1/3` at the `2/3` milestone) for degree-3 `MM_n` circuits with `m = o(n^{9/4})` AND gates combines `track17_subspace_deg2_hybrid_tensor_rank_le` with Track 12's `stepA_deg3_program_erasure` (`h = 2 * cubicSpanDim`; the affine-stepped case uses Track 12's separate reduction at `Track12.lean:6033–6038`) and the external hypothesis `ω_{𝔽₂} = 9/4`: by submultiplicativity under tensor powering (`R(N^k) ≤ R(N)^k`), `ω_{𝔽₂} = 9/4` implies the exact pointwise lower bound `R_{𝔽₂}(MM_N) ≥ N^{9/4}` for every `N ≥ 2`. Combining this with `(2 m)³ ≥ R_{𝔽₂}(MM_{p k q})` (`Track17.lean:3245–3247`) yields `2 m ≥ (p k q)^{3/4} = Ω(n^{9/4})`, contradicting `m = o(n^{9/4})`.
   - **Remaining open fence (`[(12 - 8√2) n², n²)`):** `hybrid_balanced_parameter_wall` proves `24 h n² ≤ h² + 16 n⁴` (i.e., `h ≤ (12 - 8√2) n²`) is the exact algebraic wall for the stated parameter system `a₁ + b ≤ n, n(a₂ + b) + h/2 ≤ n², h/2 ≤ (a₁ + a₂) b` at balanced even splits `h_A = h_B = h / 2` (note `stepB_single_side_rank_drop` uses `(a₁ + a₂)(b + 1)` at finite `n`, which agrees asymptotically up to `O(n)`). Crossing asymptotically into `[(12 - 8√2) n², n²)` requires a genuinely bidirectional non-oblivious extraction (avoiding the `(a₁ + a₂) b` rank-drop budget on BOTH sides simultaneously).
2. **Fence B1 (`X * Yᵀ` Avoiding-Codimension Classification):**
   - **Resolved completely:** Square case `m = b` over EVERY field `K` (`minAvoidCodim(m, m, K) = 1` iff `m = 1 ∨ (m = 2 ∧ |K| = 2)`, and `= 2` in EVERY other case), ALL codim-1 hyperplanes across all `1 ≤ m ≤ b` and every field `K`, AND all semi-coupled codim-`(b - m + 1)` sheets (`2 ≤ m ≤ b`, every field `K`).
   - **Remaining open fence (strictly coupled rectangular `2 ≤ m < b`):** Exhaustive Python search at `(m = 2, b = 3, q = 2)` found ZERO codim-`2` avoiding sheets (`minAvoidCodim(2, 3, 𝔽₂) = 3 = b`), suggesting that for rectangular `2 ≤ m < b`, strictly coupled sheets at codim `b - m + 1` may ALSO always be surjective (pushing `minAvoidCodim(m, b, K)` strictly above `b - m + 1` toward `b - m + 2` or `b`!).
3. **Fence B2 (Odd-`b` Hyperbolic Sheet Covers):**
   - **Resolved completely:** Universal odd-`b` (`b = 2k + 1 ≥ 3`) lower bound `≥ q^{2k} + 2` over every finite field `𝔽_q`, universal odd-`b` full-cube `𝔽₂` lower bound `≥ 3 · 2^{2k} + 1`, all-odd-`b` explicit upper bound `≤ 3 · 2^{2k - 1}` over `𝔽₂`, and **EXACT `b = 3` tightness (`6` and `13`)**.
   - **Remaining open fence (`b = 2k + 1 ≥ 5`):** For `b = 5` (`k = 2`), our unconditional bounds give `cover(Q_5⁻¹(0)) ∈ [18, 24]`; in general `cover(Q_{2k+1}⁻¹(0)) ∈ [2^{2k} + 2, 3 · 2^{2k - 1}]` (asymptotic ratio `3/2`).

---

## 3. `#print axioms` Verification Output

Verified directly against [`RhoFloor/Frontier/Track17.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track17.lean) via `lake env lean --stdin` (exit code `0`, all **38/38** public theorems):

```text
'RhoFloor.Frontier.Track17.alternating_nondegenerate_even_finrank' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track17.f2MMTensorRank_cube_le_rect' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track17.deg2_product_polarForm_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track17.deg2_program_polarForm_span' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track17.deg2_mc_polarized_f2mmRect_tensor_rank_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track17.polarized_constraint_split' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track17.stepB_single_side_rank_drop' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track17.stepB_two_sided_correction' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track17.row_filtration_backsub_proj' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track17.polarized_hybrid_rect_extraction_left' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track17.polarized_hybrid_rect_extraction_right' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track17.polarized_hybrid_beyond_half_nsq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track17.polarized_pureA_extraction_all_the_way_to_nsq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track17.track17_subspace_deg2_of_polarized_rect' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track17.track17_subspace_deg2_hybrid_tensor_rank_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track17.track17_subspace_deg2_two_thirds_tensor_rank_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track17.oblivious_two_sided_pureA_wall_half_nsq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track17.hybrid_balanced_parameter_wall' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track17.matmul_codim1_hits_singular' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track17.matmul_codim1_hits_invertible' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track17.matmul_square_codim2_avoiding_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track17.matmul_f2_m2_b2_adjugate_hyperplane_wall' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track17.affine_sheet_contains_full_row_rank_gen' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track17.affine_sheet_contains_full_row_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track17.matmul_surjective_of_codim_le_b_sub_m' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track17.matmul_surjective_codim_b_sub_m_add_one_of_uncoupled' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track17.matmul_codim1_surjective_general' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track17.matmul_codim1_surjective_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track17.matmul_square_sheet_cover_lb_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track17.hyperbolic_dim_b_sheets_nonempty_inter_general' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track17.hyperbolic_three_disjoint_max_isotropic_even' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track17.hyperbolic_fiber0_card_general' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track17.hyperbolic_odd_fiber0_cover_lb_general' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track17.ip_f2_fiber1_dim_le_pred_walsh' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track17.ip_f2_fiber1_cover_lb' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track17.ip_f2_odd_full_cube_cover_lb' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track17.ip_f2_odd_fiber0_cover_ub' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track17.ip_f2_b3_exact_covers' depends on axioms: [propext, Classical.choice, Quot.sound]
```
