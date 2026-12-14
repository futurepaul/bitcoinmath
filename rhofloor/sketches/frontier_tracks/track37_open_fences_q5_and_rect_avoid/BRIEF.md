# Track 37: Closing Open Fence #5 (`minAvoidCodim(3, b, K) = b` & Universal `b - m + 3`), Super-Constant & `W* + ℓ_4` Odd-`b` Hyperbolic Sheet Covers (Open Fence #6), & Upgraded `𝔽₄`-Sound `Res(⊕)`

## Executive Summary

Track 37 attacks **Open Fences #5 & #6 (`PORTFOLIO.md`)** left after Track 20 ([`Track20.lean`](../../../RhoFloor/Frontier/Track20.lean)) and Track 31 ([`Track31.lean`](../../../RhoFloor/Frontier/Track31.lean)), delivering **25** zero-sorry, zero-custom-axiom Lean 4 theorems split cleanly across [`Track37Rect.lean`](../../../RhoFloor/Frontier/Track37Rect.lean) (`3,249` lines) and [`Track37.lean`](../../../RhoFloor/Frontier/Track37.lean) (`3,409` lines), both strictly `< 6,000` lines and importing **zero** Era-1/2 shards.

---

### 1. Front B (Open Fence #5) — Universal `minAvoidCodim(m, b, K) ≥ b - m + 3` & Exact `minAvoidCodim(3, b, K) = b`

1. **Universal Rectangular Codim-`(b - m + 2)` Surjectivity (`[ADVANCE]` `matmul_surjective_of_codim_le_b_sub_m_add_2`):**
   - Over **EVERY** field `K` (finite or infinite, arbitrary characteristic, including `𝔽₂` and `𝔽₄`) and **ALL** `3 ≤ m < b`, **EVERY** affine sheet `z₀ + W ⊆ (K^{m × b})²` of codimension `≤ b - m + 2` (`finrank K W ≥ 2mb - (b - m + 2)`) maps **surjectively** onto `K^{m × m}` under `(X, Y) ↦ X * Yᵀ`.
   - This universally lifts Track 20's `b - m + 1` surjectivity threshold by `+1` across every `3 ≤ m < b`, proving `minAvoidCodim(m, b, K) ≥ b - m + 3` unconditionally!
   - Proof architecture (uniform across all fields, zero characteristic restrictions):
     - **Square Codim-1 Engine (`matmul_mm_codim1_surjective`):** General-`m ≥ 3` `GL_m` transvection-slope rigidity and characteristic-free companion-matrix trace-inv-plus-trace surjectivity (`trace_inv_add_trace_surjective_glm`) handle `A ≠ 0 ∨ (T * B)ᵀ ≠ 0` via `(X, Y) = (P, (P⁻¹ T)ᵀ)`, while the degenerate case `A = 0, (T * B)ᵀ = 0` chooses `P ∈ GL_m(K)` via `glm_hits_codim1` and sets `(X, Y) = (T (P⁻¹)ᵀ, P)`.
     - **Left/Right Split Reduction (`matmul_surjective_from_left_split_m3`):** When the `Y`-slice `D_Y` or `X`-slice `D_X` has codimension `≤ b - m`, `full_row_rank_of_codim_le_b_sub_m_add_2` transfers surjectivity to `b - m` kernel columns or a codim-1 `(m, m)` square system closed by `matmul_mm_codim1_surjective`.
     - **Coupled Case (`d_X ≥ b - m + 1` and `d_Y ≥ b - m + 1`, `matmul_case_rank_ge_d_add_1_U` & `matmul_case2_alpha`):** Evaluating the `d + 2` linear constraints (`d = b - m`) on a `d`-dimensional subspace `N ≤ K^b` either achieves full rank `d + 2` (absorbed directly by the `d · m` free columns), achieves rank `d + 1` and row-reduces to a **codim-1** square system closed by `matmul_mm_codim1_surjective` (after `exists_avoiding_d_subspace_rank_d_add_1`), or triggers `rank_one_rigidity_general` forcing all constraints into 1-row families.
2. **Complete Exact `m = 3` Infinite Family (`[ADVANCE]` `matmul_m3_rect_exact_min_avoid_codim`, `matmul_35_exact_min_avoid_codim`):**
   - Setting `m = 3` gives `b - 3 + 3 = b`, matching `Track20.matmul_rect_zero_row_avoiding_witness` (codim `b`) with **ZERO gap**:
     $$\mathrm{minAvoidCodim}(3, b, K) \;=\; b \qquad \text{for EVERY } b \ge 4 \text{ and EVERY field } K.$$
   - In particular, Track 31's Open Fence #5 **`minAvoidCodim(3, 5, K) = 5`** is **100% closed** over every field `K`!
3. **Upgraded Sheet-Cover Lower Bound & Tightened Higher Brackets (`[ADVANCE]` `matmul_rect_sheet_cover_lb_m3`, `matmul_45_min_avoid_codim_bracket_4_5`, `matmul_67_min_avoid_codim_bracket_4_6`):**
   - Finite-field avoiding sheet covers of `(𝔽_q^{m × b})²` (`3 ≤ m < b`) now satisfy the lower bound **`|I| ≥ q^{b - m + 3}`** (upgrading Track 20's `q^{b - m + 2}` by a full factor of `q`; yields lower bound `≥ q^b` for `m = 3`, with no matching upper-bound sheet-cover construction claimed in Track 37).
   - **`(4, 5)` narrowed `[3, 5] → [4, 5]`** over every field `K`.
   - **`(6, 7)` narrowed `[3, 6] → [4, 6]`** over every field `K` (against Track 20's upper-triangular `s(s + 1) = 6` avoiding witness).
   - **Honest Open Rim:** Settling exact `minAvoidCodim(4, 5, K) ∈ [4, 5]` and locating the first exact break `minAvoidCodim(m, m + 1, K) < m + 1` among `m ∈ {4, 5, 6}` remains open.

---

### 2. Front A (Open Fence #6) — `𝔽_q` `W* + ℓ_4` Obstruction, Super-Constant `𝔽₂` All-Affine Growth, Karamata–Corrádi Upgrades, & `Q_3` Non-Linear `[WALL]`

1. **Universal `𝔽_q` (`q ≥ 3`) `Q_5` Concentration-Subspace `W* + ℓ_4` Obstruction (`[ADVANCE]` `hyperbolic_b5_fq_wstar_obstruction`):**
   - Track 31's universal quadratic inequality left `Q_5` brackets at `𝔽₃ ∈ [88, 91]`, `𝔽₄ ∈ [267, 274]`, `𝔽₅ ∈ [642, 653]`, `𝔽₉ ≥ 6616`, `𝔽₁₃ ≥ 28677`.
   - Track 37 lifts Track 31's concentration-subspace extraction `W*` from `𝔽₂` to **EVERY** finite field `𝔽_q` (via internal/private helper `fq_q5_extract_wstar`) and sharpens it with the **dim-4 intersection parameter `ℓ₄`** (`|{ U ∈ L' | dim(U ∩ W*) = 4 }|`):
     - Given a deduplicated 5-dim totally singular linear cover `S` (`M = |S|`, `c = M - q⁴ ≥ 2`) satisfying `2((c - 1)²(q⁵ - 1) + (c - 1)(q⁴ - 1)) < M(M - 2)(q - 1)`, the exported theorem `hyperbolic_b5_fq_wstar_obstruction` (`Track37.lean:L671`) establishes the **numerical coupled `(g', ℓ', ℓ₄)` incidence inequalities** (proved internally by extracting the concentration subspace `W*`, splitting `S = G' ⊔ L'` by parity of `dim(U ∩ W*)`, and counting `≥ q³ - 1` intersections for pairs in `L₄`).
     - Applying the convex tangent bound `ℓ₄(ℓ₄ - 1) ≥ (2a - 1)ℓ₄ - a²` (valid for all `ℓ₄ ∈ ℤ`) and eliminating `ℓ₄` linearly via the first incidence inequality yields a single strictly convex quadratic `A (ℓ')² + B ℓ' + C ≤ 0` with `A > 0` and negative discriminant `B² < 4 A C` (zero case split!), giving **four strict new finite-field `Q_5` lower bounds** (lifted to ALL affine covers via Track 20's `q ≥ 3` affine-to-linear lemma):
       - **`𝔽₄` (`hyperbolic_b5_f4_cover_ge_268`):** **`≥ 268`** (`[267, 274] → [268, 274]`, `a = 9`)
       - **`𝔽₅` (`hyperbolic_b5_f5_cover_ge_643`):** **`≥ 643`** (`[642, 653] → [643, 653]`, `a = 19`)
       - **`𝔽₉` (`hyperbolic_b5_f9_cover_ge_6617`):** **`≥ 6617`** (was `6616`, `a = 130`)
       - **`𝔽₁₃` (`hyperbolic_b5_f13_cover_ge_28678`):** **`≥ 28678`** (was `28677`, `a = 100`)
2. **Universal `𝔽₂` Affine Extension, Corrádi Incidence Engine, & Super-Constant All-Affine Growth `2^{2k} < 10 s³` (`[ADVANCE]` `hyperbolic_f2_affine_sheet_extends_to_dim_b`, `corradi_subset_bounds`, `ip_f2_odd_affine_cover_cube_lb`):**
   - Over `𝔽₂` (`q = 2`), affine-to-linear lifting fails, and Track 31's all-affine bound stood at constant excess `≥ 2^{2k} + 3` for all `k ≥ 2`.
   - Combining **universal `𝔽₂` affine maximal extension** (`z + W ⊆ Q_b⁻¹(0)` extends to dim `b` via shift-automorphism `Φ`), **bounded pairwise codegree `≤ s = |I| - 2^{2k}`** (from Track 31's directional multiplicity ceiling), and **Quadratic & Linear Corrádi incidence inequalities** (`corradi_subset_bounds`: `S_H² - n S_H ≤ s n h (h - 1)` and `2(S_H - n) ≤ s h (h - 1)`), Track 37 proves unconditionally for **ALL `k ≥ 2`**:
     $$2^{2k} \;<\; 10 \cdot \bigl(|I| - 2^{2k}\bigr)^3 \quad\Longrightarrow\quad \mathrm{cover}_{\mathrm{aff}}\bigl(Q_{2k+1}^{-1}(0), \mathbb{F}_2\bigr) \;\ge\; 2^{2k} + \Omega\bigl(2^{(2/3)k}\bigr),$$
     strictly beating Track 31's constant `+3` for EVERY `k ≥ 5`!
3. **Pure-`ℤ` Discrete Karamata–Corrádi Upgrades at `b = 7` & `b = 9` (`[ADVANCE]` `ip_f2_b7_affine_cover_ge_68`, `ip_f2_b7_full_cube_cover_ge_195`, `ip_f2_b9_affine_cover_ge_261`, `ip_f2_b9_full_cube_cover_ge_772`):**
   - Since `phiW(m) = (3 m² - 2 m - (m mod 2)) / 2` has non-decreasing discrete forward difference `phiDiff(m) = 3m + (m mod 2)`, pure-`ℤ` Abel summation proves discrete weak Karamata majorization `∑ phiW(x_i) ≤ ∑ phiW(u_i)` against explicit prefix-capped Corrádi majorizers:
     - **`Q_7⁻¹(0)` over `𝔽₂`:** **`≥ 68`** (`[67, 82] → [68, 82]`), lifting the full 14-bit cube `Q_7` to **`≥ 195`** (`[194, 209] → [195, 209]`).
     - **`Q_9⁻¹(0)` over `𝔽₂`:** **`≥ 261`** (`[259, 274] → [261, 274]`, `+2` jump eliminating BOTH `259` and `260`!), lifting the full 18-bit cube `Q_9` to **`≥ 772`** (`[770, 785] → [772, 785]`).
4. **Honest `Q_5` `19`-Sheet Multiplicity Window & `Q_3` Non-Linear 6-Sheet `[WALL]` (`ip_f2_b5_affine19_mult_window`, `q3_f2_nonlinear_cover_6_wall`):**
   - **`[ADVANCE]` `ip_f2_b5_affine19_mult_window`:** Any hypothetical 19-sheet affine cover of `Q_5⁻¹(0)` over `𝔽₂` satisfies **`max_p m(p) ≤ 18` unconditionally** (before extension; any point in all 19 sheets reduces via shift-automorphism to a 19-sheet linear cover, contradicting `Track31.ip_f2_b5_linear_cover_exact_20`), and **under the explicit hypothesis that every sheet has dimension 5** (achievable from any affine cover via `hyperbolic_f2_affine_sheet_extends_to_dim_b`) satisfies **`max_p m(p) ≥ 6`** (since `phiW(m) ≤ 8(m - 1)` for `m ≤ 5` yields `684 ≤ 640`).
   - **`[WALL]` `q3_f2_nonlinear_cover_6_wall`:** Proves inside the Lean kernel (`decide`, zero `native_decide`) that `Q_3⁻¹(0)` over `𝔽₂` admits a **6-sheet genuinely non-linear dim-3 affine cover** inside `Q_3⁻¹(0)` with pointwise multiplicity **`≤ 3 < 6`** (no common point). *(Independent verification in `verify_track37.py` on those exact 6 sheets further confirms the exact multiplicity histogram `{1: 30, 3: 6}` and tight weight `∑ phiW = 60 = 2 · 6 · 5`, not exported as separate conjuncts of the Lean theorem.)* This seals off any naive argument claiming that `phiW`-tightness forces a single common point over `𝔽₂`, and pinpoints why settling `Q_5` non-linear `19` vs `20` (and full 10-bit cube `50` vs `51`) requires geometric/incidence structure beyond pure `phiW` counting.

---

### 3. Front C — Upgraded Non-Vacuous `𝔽₄`-Sound `Res(⊕)` Seam Conservation & Rectangular Width/Count/Cover

1. **`[ADVANCE]` `res_xor_f4_tblock_q5_seam_cover_ge_268`:** Upgrades Track 31's exponential `t`-block `Q_5` first-capture seam-step lower bound from `267 · 257^{t - 1}` to **`≥ 268 · 257^{t - 1}`**, paired directly with Track 31's kernel non-vacuity witness `exists_satisfiable_confined_tblock_seam_refutation` at `b = 5` (`n = 20t + 1`).
2. **`[ADVANCE]` `res_xor_f4_rect_matmul_m3_upgraded_width_and_count`:** Upgrades Track 31's unconditional rectangular `𝔽₄`-sound `Res(⊕)` lower bounds by `+1` codimension across ALL `3 ≤ m < b`:
   - Every `𝔽₄`-sound input clause `C` with `(sheet F4 C).Nonempty` has codimension & literal width **`≥ b - m + 3`**;
   - Every `GhostRefutation` has **`≥ 2^{b - m + 3}`** input-clause line indices (from avoiding codimension alone);
   - Every `𝔽₄`-domain cover avoiding clause-dependent targets has **`≥ 4^{b - m + 3}`** sheets.
3. **`[ADVANCE]` `res_xor_f4_matmul_m3_exact_threshold`, `res_xor_f4_matmul_35_exact_lb`, `res_xor_f4_matmul_45_upgraded_lb`:**
   - `m = 3` (`b ≥ 4`) lower bounds (`b / 2^b / 4^b`) paired with the exact avoiding-codimension witness `minAvoidCodim(3, b, F4) = b`;
   - Concrete `(3, 5)` lower-bound upgrade **`5 / 32 / 1024`** (was `4 / 16 / 256`, derived from exact `minAvoidCodim(3, 5, F4) = 5`);
   - Concrete `(4, 5)` lower-bound upgrade **`4 / 16 / 256`** (was `3 / 8 / 64`).
   *(Note: matching upper-bound sheet covers or `Res(⊕)` refutations are not claimed in Track 37.)*

---

## Verification Artifacts
- Lean 4 formalizations: [`RhoFloor/Frontier/Track37Rect.lean`](../../../RhoFloor/Frontier/Track37Rect.lean) & [`RhoFloor/Frontier/Track37.lean`](../../../RhoFloor/Frontier/Track37.lean)
- Lean status & `#print axioms` audit: [`RhoFloor/Frontier/TRACK37_LEAN_STATUS.md`](../../../RhoFloor/Frontier/TRACK37_LEAN_STATUS.md)
- Complete mathematical proof draft: [`PROOF_DRAFT.md`](./PROOF_DRAFT.md)
- Executable verifier (`python3 -W error -B`): [`verify_track37.py`](./verify_track37.py)
