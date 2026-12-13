# Track 12 (`Track 8B`: Polarized Compression `1/8 → 1/4` & Structured Degree-4 Peeling on `MM_n`) — Lean 4 Verification Status

- **Source file:** [Track12.lean](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track12.lean) (`8,257` lines, Lean `v4.36.0` + Mathlib4 `v4.36.0`, 100% self-contained importing only Mathlib4)
- **Verification command:** `cd /home/futurepaul/.t3/projects/rhofloor && lake env lean RhoFloor/Frontier/Track12.lean`
- **Status:** **PASS — exit code `0`, ZERO errors, ZERO warnings, ZERO `sorry`, ZERO custom `axiom`, ZERO `native_decide`, ZERO `maxHeartbeats` overrides.**
- **Axiom audit:** All **25** headline theorems audited via `#print axioms` (`lake env lean --stdin`); **every single theorem depends strictly on `[propext, Classical.choice, Quot.sound]`.**
- **Local Unconditional Results vs. External Assumption & Size Hypothesis:**
  - Every theorem in `Track12.lean` is **100% unconditional** over $\mathbb{F}_2$.
  - Any asymptotic cubic-wire lower bound requires **BOTH** an **external** $\mathbb{F}_2$ tensor-rank lower bound (e.g., OpenAI Act I's $R_{\mathbb{F}_2}(\mathrm{MM}_k) \ge k^{9/4}$ / $\omega_{\mathbb{F}_2} = 9/4$, which is **NOT** assumed or imported inside `Track12.lean`; it plugs externally into `track12_deg3_mc_f2mm_of_tensor_rank_lb`) **AND** a circuit-size upper bound!
  - Specifically, under $R_{\mathbb{F}_2}(\mathrm{MM}_k) \ge k^{9/4}$, our unconditional inequality $R_{\mathbb{F}_2}(\mathrm{MM}_{n - \lceil\sqrt{4t}\rceil}) \le 2m$ (where $m = C.\mathrm{mcSize}$) yields the exact finite bound
    $$t \;\ge\; \frac{1}{4}\bigl(\max(0,\ n - 1 - (2m)^{4/9})\bigr)^2,$$
    which forces **$\liminf_{n\to\infty} t / n^2 \ge 1/4$ for every circuit family of size $m = o(n^{9/4})$** (in particular, all quadratic-size families $m = O(n^2)$). Without a size bound such as $m = o(n^{9/4})$, no positive lower bound on $t$ can hold (schoolbook $\mathrm{MM}_n$ has $m = n^3$, all wires degree $\le 2$, and $t = 0$).
- **Model alignment:** `MCAffine`, `MCGate`, `MCProgram`, `MCCircuit`, `f2MMRect`, `f2MM`, `F2MMBilinearDecomp`, and `f2MMTensorRank` match [Track8.lean](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track8.lean) exactly (plus rectangular `F2MMRectBilinearDecomp` and `f2MMRectTensorRank` proved equal to `f2MMTensorRank` on squares in `f2MMTensorRank_eq_rect`).

---

## Headline Theorem Index

### `[FOUNDATION 1B]` Rectangular Tensor Rank & Polarized Degree-2 Bridge

| Tag | Lean Theorem | Location | Statement |
|---|---|---|---|
| `[RECT-CUBE]` | `f2MMTensorRank_cube_le_rect` | [Track12.lean:4299](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track12.lean#L4299) | Exact non-asymptotic cyclic-Kronecker cube bound: `f2MMTensorRank (p * k * q) ≤ (f2MMRectTensorRank p k q) ^ 3`. |
| `[POLAR-BRIDGE]` | `deg2_mc_polarized_f2mmRect_tensor_rank_le` | [Track12.lean:4322](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track12.lean#L4322) | **Polarized Degree-2 Bridge:** If an `IsDegLeProgram 2` circuit computes `f(X, Y) = X * Y + g(Y)` (with arbitrary extra pure-`Y` perturbation `g(Y)`), its polar form cancels `g(Y)` identically, yielding `f2MMRectTensorRank p k q ≤ 2 * C.mcSize`. |

---

### `[FRONTIER A ADVANCE]` Polarized Orthogonal-Pair Step B (`1/8 → 1/4` Purely Over `𝔽₂`)

| Tag | Lean Theorem | Location | Statement |
|---|---|---|---|
| `[ORTH-PAIR]` | `stepB_simultaneous_orth_pair_rank_drop` | [Track12.lean:4860](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track12.lean#L4860) | **Pure `ℕ` `GL_n(𝔽₂)` Counting Lemma (Zero Reals / Zero Field Extensions):** Simultaneously extracts `U1A, V1A, U1B, V1B` (`dim ≤ a1A, a2A, a1B, a2B`) with **`V1A ⊥ V1B`** (`∀ v ∈ V1A, ∀ w ∈ V1B, v · w = 0`) such that every **surviving** `M ∈ HA` satisfying BOTH `∀ u ∈ U1A, Mᵀ *ᵥ u = 0` and `∀ v ∈ V1A, M *ᵥ v = 0` has `Matrix.rank M ≤ bA`, and every **surviving** `N ∈ HBT` satisfying BOTH `∀ u ∈ U1B, Nᵀ *ᵥ u = 0` and `∀ v ∈ V1B, N *ᵥ v = 0` has `Matrix.rank N ≤ bB` (whenever `dim HA + 1 ≤ (a1A + a2A)(bA + 1)` and `dim HBT + 1 ≤ (a1B + a2B)(bB + 1)`). |
| `[2-SIDED]` | `stepB_two_sided_correction` | [Track12.lean:5201](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track12.lean#L5201) | **Two-Sided Linear Correction over `𝔽₂`:** Given `U₁, V₁` capping the rank of all surviving `M ∈ H` (with `Mᵀ U₁ = 0` and `M V₁ = 0`) to `≤ b`, constructs `U` (`dim U ≤ dim U₁ + b`), `W` (`dim W ≤ b`), and **two** linear correction maps with distinct supports — `Γ₁ : dataSubspace (vecPerp W) →ₗ corrSubspace U` (columns in `U`) and `Γ₂ : dataSubspace (vecPerp W) →ₗ dataSubspace V₁` (rows in `V₁`) — such that `A₀ + Γ₁ A₀ + Γ₂ A₀ ∈ matPerp H` for all `A₀ ∈ dataSubspace (vecPerp W)`. |
| `[SPLIT]` | `polarized_constraint_split` | [Track12.lean:5463](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track12.lean#L5463) | **Exact Rank-Nullity Constraint Splitting:** Any codim-`h` subspace `V ≤ Mat_n × Mat_n` splits into `HA, HBT` with **`dim HA + dim HBT = h` EXACTLY** plus a linear section `Λ` with `(A, 0) ∈ V` for `A ∈ matPerp HA` and `(Λ B, B) ∈ V` for `Bᵀ ∈ matPerp HBT`. |
| `[RECT-STEPB]` | `polarized_stepB_rect_extraction` | [Track12.lean:5569](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track12.lean#L5569) | General rectangular polarized Step B extracting `(ΦA X + Λ(ΦB Y), ΦB Y) ∈ V` with exact `P * (ΦA X * ΦB Y) * Q = X * Y` (using `V1A ⊥ V1B` to kill the correction–correction cross term `C₂ * D₂ = 0`, `Track12.lean:5687–5691`). |
| `[SQUARE-STEPB]` | `polarized_stepB_square_extraction_ceilSqrt2` | [Track12.lean:5706](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track12.lean#L5706) | **Zero-Slack Square Polarized Step B (`2√h → √(2h)`):** For ALL `n, h : ℕ`, extracts exact square `MM_{n - ceilSqrt (2 * h)}` (up to pure-`Y` term `P(Λ(ΦB Y)ΦB Y)Q`) inside ANY codimension-`≤ h` subspace `V ≤ Mat_n × Mat_n` purely over `𝔽₂`. |
| `[SUBSPACE-A]` | `track12_subspace_deg2_tensor_rank_le` | [Track12.lean:5821](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track12.lean#L5821) | **Degree-Agnostic Polarized Subspace Reduction:** If all wires of `C` computing `f2MM n` drop to `IsDegLe 2` on a codimension-`≤ h` subspace `V`, then `f2MMTensorRank (n - ceilSqrt (2 * h)) ≤ 2 * C.mcSize`. |
| `[HEADLINE A1]` | `track12_deg3_mc_f2mm_ge_half_tensor_rank` | [Track12.lean:6008](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track12.lean#L6008) | **Upgraded Degree-3 `MM_n` Theorem:** For every arbitrary-depth `IsDegLeProgram 3` circuit `C` computing `f2MM n`, **`f2MMTensorRank (n - ceilSqrt (4 * cubicSpanDim C.program)) ≤ 2 * C.mcSize`** (under external `R(k) ≥ k^{9/4}`, yields `liminf t/n² ≥ 1/4` for every family with `m = o(n^{9/4})`). |
| `[PLUG-IN A]` | `track12_deg3_mc_f2mm_of_tensor_rank_lb` | [Track12.lean:6019](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track12.lean#L6019) | External tensor-rank lower-bound plug-in wrapper (`R ≤ f2MMTensorRank (n - ceilSqrt (4 * cubicSpanDim C.program)) → R ≤ 2 * C.mcSize`). |
| `[HEADLINE A2]` | `track12_affine_stepped_unbounded_tensor_rank_le` | [Track12.lean:6029](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track12.lean#L6029) | **Upgraded Unbounded Affine-Stepped Theorem:** For every `IsAffineSteppedAbove3` circuit `C` computing `f2MM n`, **`f2MMTensorRank (n - ceilSqrt (4 * degQuotDim C.program 2)) ≤ 2 * C.mcSize`**. |

---

### `[FRONTIER A WALLS]` Exact Matching Thresholds Separating Product-Form vs. Polarized Compression

| Tag | Lean Theorem | Location | Statement |
|---|---|---|---|
| `[WALL A1]` | `product_form_annihilation_wall_and_polarized_separation` | [Track12.lean:6231](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track12.lean#L6231) | **Exact Product-Form Wall at `h = n²/2` & Polarized Separation:** For `n = 2m`, explicit `prodWallSubspace m` (codim `2m² = n²/2`) forces `A * B = 0` for ALL product-form pairs `(A,0), (0,B) ∈ V`, YET admits a polarized coupled embedding extracting exact **`MM_{2m, m, 2m}`**. |
| `[WALL A1']` | `product_form_nonzero_below_half_nsq` | [Track12.lean:6354](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track12.lean#L6354) | **Matching Converse (`2h < n²`):** Below `n²/2`, every codimension-`h` subspace admits `(A,0), (0,B) ∈ V` with `A * B ≠ 0`. |
| `[WALL A2]` | `polarized_annihilation_threshold_exact` | [Track12.lean:6416](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track12.lean#L6416) | **Exact Matching Polarized Annihilation Threshold at `h = n²`:** The polarized bilinear map `A₁B₂ + A₂B₁` on `V × V` is ALWAYS nonzero for `codim V < n²`, and vanishes identically at `codim V = n²` (`V = {(0, B)}`). |

---

### `[FRONTIER B ADVANCE]` Structured Degree-4 Peeling (Bounded Rank + Matrix-Aware Block Pullback)

| Tag | Lean Theorem | Location | Statement |
|---|---|---|---|
| `[POTENTIAL]` | `potential_peel_deg2_deg3` | [Track12.lean:6652](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track12.lean#L6652) | **Two-Level Quotient Potential Peeling (`r ≥ 1`):** Tracks `Φ(V) = 2 * degQuotDimOn P 2 V + (r - 1) * degQuotDimOn P 3 V` across arbitrary depth and unbounded degree. |
| `[PEEL B1]` | `track12_bounded_rank_deg4_peeling` | [Track12.lean:6845](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track12.lean#L6845) | Every `IsRankBoundedAbove3 r` program (`r ≥ 1`) collapses to `IsDegLe 2` in codimension `≤ 2 * degQuotDim P 2 + (r - 1) * degQuotDim P 3`. |
| `[HEADLINE B1]` | `track12_bounded_rank_deg4_tensor_rank_le` | [Track12.lean:6897](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track12.lean#L6897) | **Rank-Parameterized Degree-4 `MM_n` Compression:** For every `r ≥ 1` and `IsRankBoundedAbove3 r` circuit `C` computing `f2MM n`, **`f2MMTensorRank (n - ceilSqrt (4 * t_{≥3} + 2 * (r - 1) * t_{≥4})) ≤ 2 * C.mcSize`**. |
| `[COROLLARY B1]` | `track12_rank1_quartic_same_as_deg3_tensor_rank_le` | [Track12.lean:6913](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track12.lean#L6913) | **Zero-Penalty `r = 1` Corollary:** For circuits whose above-degree-3 gates have a rank-`≤ 1` (factorizable-up-to-affine) quadratic operand, **`f2MMTensorRank (n - ceilSqrt (4 * degQuotDim C.program 2)) ≤ 2 * C.mcSize`** (same finite bound as degree-3, and same `1/4` asymptotic threshold for `m = o(n^{9/4})` under external `R(k) ≥ k^{9/4}`). |
| `[HEADLINE B2]` | `track12_matrix_block_pullback_mm` | [Track12.lean:6964](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track12.lean#L6964) | **Matrix-Aware Block Submatrix Pullback:** For any `RA, WA, WB, CB ≤ 𝔽₂^n` and `k ≤ min(n - dim RA, n - dim WA - dim WB, n - dim CB)`, constructs a linear map `Φ` landing in `blockMatSubspace RA WA WB CB` and linear output projections `outProj` so `MCCircuit.mk C.mcSize (C.program.pullback Φ) outProj` computes exact `f2MM k`. |
| `[COMPOSED B]` | `track12_block_plus_rank_bounded_deg4_tensor_rank_le` | [Track12.lean:7127](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track12.lean#L7127) | **Composed Block + Bounded-Rank Theorem:** Under the strong sufficient hypothesis `hBlock` (`Track12.lean:7131–7133`) that **`C.program.pullback Φ` satisfies `IsRankBoundedAbove3 r` for EVERY linear map `Φ` landing in `blockMatSubspace RA WA WB CB`**, composes Regime 2, Regime 1, and Polarized Step B to yield an explicit `Φ` landing in the block with `f2MMTensorRank (k - ceilSqrt (4 * d₂(P∘Φ) + 2 * (r - 1) * d₃(P∘Φ))) ≤ 2 * C.mcSize`. |
| `[SEP B2]` | `row_localized_quartic_separation` | [Track12.lean:7162](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track12.lean#L7162) | **Explicit `Θ(n)` Separation Witness:** For `n = 2m, 1 ≤ s ≤ 2m`, the row-localized separated quartic `rowLocQuad m s A * rowLocQuad m s B`: (1) directly exports an explicit linear coordinate embedding `ι : 𝔽₂^{4sm} →ₗ Mat_{2m} × Mat_{2m}` on which `w ∘ ι = deg4WallFn (s * m)`, resisting EVERY affine subspace of codimension `< s * m` on that embedded `4sm`-coordinate domain (ambient affine resistance of codimension `< s * m` follows immediately by projecting onto the `4sm` active coordinates); (2) is annihilated identically (`w p = 0`) on `blockMatSubspace RA ⊥ ⊥ ⊥` with `dim RA = s`, preserving `(2m - s) + dim RA ≤ 2m` (exact `MM_{2m - s}`). |

---

### `[FRONTIER B WALLS]` Exact Tightness (`c_{4→2}(r) = r + 1`) & Resistance Theorems for Separated `(A, B)` Quartics

| Tag | Lean Theorem | Location | Statement |
|---|---|---|---|
| `[WALL B1']` | `deg4WallDeg2Fn_rank_and_upper_bound` | [Track12.lean:7343](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track12.lean#L7343) | Both factors of `deg4WallDeg2Fn r` on `𝔽₂^{4r+2}` have `HasSympHalfRankLe r`, and `r + 1` linear cuts kill it identically to `0`. |
| `[WALL B1]` | `deg4_wall_to_deg2_resists_le_r_cuts` | [Track12.lean:7422](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track12.lean#L7422) | **Matching Sharp Lower Bound (`c_{4→2}(r) = r + 1`):** For every `r ≥ 1`, every subspace `K ≤ 𝔽₂^{4r+2}` of codimension `≤ r`, and every shift `s`, `deg4WallDeg2Fn r` restricted to `K + s` satisfies `¬ IsDegLe 2`. Proves the per-gate peeling cost `r + 1` in Section 4 is exact! |
| `[WALL B2]` | `separated_full_rank_quartic_dichotomy` | [Track12.lean:7847](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track12.lean#L7847) | **Separated Full-Rank `(A, B)` Resistance vs. Half-`n` Killing (`n = 2m`):** `sepFullQuartic m` stays exact degree 4 (`¬ IsDegLe 3`) under EVERY pair of **separate** injective linear maps `(ΦA(X), ΦB(Y))` (`ΦA, ΦB : Mat_k →ₗ Mat_{2m}`) with `2k² > n²` (does not cover mixed/polarized embeddings, and leaves `n/2 < k ≤ n/√2` unresolved), YET at `k = m = n/2` an explicit even-column submatrix embedding kills it while extracting exact `MM_m`. |
| `[WALL B3]` | `exists_delocalized_separated_quartic_resisting_submatrix_mm` | [Track12.lean:8173](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track12.lean#L8173) | **Existence of Delocalized Resistant Quadratic Against Full-Rank Sandwich Embeddings:** For each admissible `(n, k)` satisfying `2 * k * n < k² * (k² - 1) / 2` (nonvacuous for `k ≤ n`, asymptotically `k ≳ (4n)^{1/3}`), there EXISTS `q* : Mat_n → 𝔽₂` (`IsDegLe 2 q*`) such that `q*(A) * q*(B)` stays exact degree 4 (`¬ IsDegLe 3`) under EVERY full-rank sandwich embedding `A = L X S, B = T Y R` (`rank L = rank S = rank T = rank R = k`). (Scoped strictly to full-rank sandwich embeddings, not a universal circuit obstruction or arbitrary-affine-restriction impossibility.) |

---

## Exact `#print axioms` Audit Output

Verified by piping [Track12.lean](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track12.lean) + `#print axioms` through `lake env lean --stdin` (exit code `0`):

```text
'RhoFloor.Frontier.Track12.f2MMTensorRank_cube_le_rect' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track12.deg2_mc_polarized_f2mmRect_tensor_rank_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track12.stepB_simultaneous_orth_pair_rank_drop' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track12.stepB_two_sided_correction' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track12.polarized_constraint_split' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track12.polarized_stepB_rect_extraction' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track12.polarized_stepB_square_extraction_ceilSqrt2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track12.track12_subspace_deg2_tensor_rank_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track12.track12_deg3_mc_f2mm_ge_half_tensor_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track12.track12_deg3_mc_f2mm_of_tensor_rank_lb' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track12.track12_affine_stepped_unbounded_tensor_rank_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track12.product_form_annihilation_wall_and_polarized_separation' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track12.product_form_nonzero_below_half_nsq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track12.polarized_annihilation_threshold_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track12.potential_peel_deg2_deg3' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track12.track12_bounded_rank_deg4_peeling' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track12.track12_bounded_rank_deg4_tensor_rank_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track12.track12_rank1_quartic_same_as_deg3_tensor_rank_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track12.track12_matrix_block_pullback_mm' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track12.track12_block_plus_rank_bounded_deg4_tensor_rank_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track12.row_localized_quartic_separation' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track12.deg4WallDeg2Fn_rank_and_upper_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track12.deg4_wall_to_deg2_resists_le_r_cuts' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track12.separated_full_rank_quartic_dichotomy' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track12.exists_delocalized_separated_quartic_resisting_submatrix_mm' depends on axioms: [propext, Classical.choice, Quot.sound]
```
