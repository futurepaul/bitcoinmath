# Track 37 Lean 4 Formalization Status (Open Fences #5 & #6: Universal `minAvoidCodim(3, b, K) = b` & `b - m + 3` Lower Bound, `𝔽_q` `W* + ℓ_4` & `𝔽₂` Super-Constant / Karamata–Corrádi Hyperbolic Sheet Covers, & Upgraded `𝔽₄`-Sound `Res(⊕)`)

**Formalization modules (clean 2-file split, BOTH strictly `< 6,000` lines, single unified namespace `RhoFloor.Frontier.Track37`):**
- [`Track37Rect.lean`](./Track37Rect.lean) (`3,249` lines `< 6,000`, `52` declarations: `6` public `theorem`s, `40` private `lemma`s, `6` private `def`s) — Section 1 (Front B: universal rectangular matrix-product avoidance for all `3 ≤ m < b` over every field `K`).
- [`Track37.lean`](./Track37.lean) (`3,409` lines `< 6,000`, `74` declarations: `19` public `theorem`s, `44` private `lemma`s, `11` private `def`s; `public import RhoFloor.Frontier.Track37Rect` re-exporting all 6 Front B theorems under `RhoFloor.Frontier.Track37`) — Section 2 (Front A: odd-`b` hyperbolic zero-fiber & full-cube covers over `𝔽_q` and `𝔽₂`) + Section 3 (Front C: upgraded non-vacuous `𝔽₄`-sound `Res(⊕)` seam conservation & rectangular width/count/cover lower bounds).
- **Combined public API:** **`25` public `theorem`s** (`6` Front B + `14` Front A + `5` Front C), `0` public `lemma`s, `0` custom `axiom`s.

**Verification commands & results:**
```bash
cd rhofloor && \
  systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 6 \
  env LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true RhoFloor/Frontier/Track37Rect.lean
# Exit code: 0 — ZERO errors, ZERO warnings.

cd rhofloor && \
  systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 6 \
  env LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true RhoFloor/Frontier/Track37.lean
# Exit code: 0 — ZERO errors, ZERO warnings.

cd rhofloor && \
  systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 6 \
  env LEAN_NUM_THREADS=1 lake build --wfail RhoFloor.Frontier.Track37
# Exit code: 0 — Build completed successfully (6377 jobs), ZERO errors, ZERO warnings.
```

**Integrity & Import Audit:**
- **Zero-Shard / Lightweight Import Rule:**
  - `Track37Rect.lean` imports ONLY **2** modules: `public import RhoFloor.Frontier.Track20` and `public import RhoFloor.Frontier.Track31`.
  - `Track37.lean` imports ONLY **3** modules: `public import RhoFloor.Frontier.Track20`, `public import RhoFloor.Frontier.Track31`, and `public import RhoFloor.Frontier.Track37Rect`.
  - Zero Era-1/2 shards, zero `Mathlib` omnibus import, zero `Track5` import.
- **Forbidden Tokens (raw case-insensitive substring grep across BOTH files, including comments):**
  - `sorry` / `admit` / `axiom` / `native_decide` / `unsafe` / `implemented_by` / `extern` / `maxRecDepth` / `maxHeartbeats`: **0 matches** across all `6,658` combined lines.
- **`set_option`:** ONLY strict type-hygiene options `set_option autoImplicit false` and `set_option relaxedAutoImplicit false` (`Track37Rect.lean:L18-L19`, `Track37.lean:L52-L53`); zero linter suppressions, zero heartbeat/recursion overrides.
- **Axiom Audit:** All **`25/25`** public theorems across both files were programmatically audited via `#print axioms` through guarded `lake env lean --stdin` on Core 6; **100%** depend strictly on `[propext, Classical.choice, Quot.sound]`.
- **Executable Verification:** `python3 -W error -B rhofloor/sketches/frontier_tracks/track37_open_fences_q5_and_rect_avoid/verify_track37.py` exited `0` (`ALL TRACK 37 CHECKS PASSED.`).

---

## 1. Master Index of Formalized Public Theorems (`25` Public Theorems Across 3 Sections)

### Section 1 — `[FRONT B / OPEN FENCE #5]` Universal Rectangular Matrix-Product Avoidance `minAvoidCodim(m, b, K)` (`6` Public Theorems in [`Track37Rect.lean`](./Track37Rect.lean))

| Tag | Lean Theorem Name | Location | What It Proves |
|---|---|---|---|
| `[ADVANCE]` | `matmul_surjective_of_codim_le_b_sub_m_add_2` | [Track37Rect.lean:L2911](./Track37Rect.lean#L2911) | **Universal Rectangular Codim-`(b - m + 2)` Surjectivity (`3 ≤ m < b`, Every Field `K`):** Over EVERY field `K` (finite or infinite, arbitrary characteristic, including `𝔽₂` and `𝔽₄`), EVERY affine sheet `z₀ + W ⊆ (K^{m × b})²` with `codim ≤ b - m + 2` (`finrank K W ≥ 2mb - (b - m + 2)`) maps **surjectively** onto `K^{m × m}` under `(X, Y) ↦ X * Yᵀ`. Upgrades Track 20's universal `b - m + 1` bound by `+1` across the entire `3 ≤ m < b` family! |
| `[ADVANCE]` | `matmul_m3_rect_exact_min_avoid_codim` | [Track37Rect.lean:L3140](./Track37Rect.lean#L3140) | **Complete Exact Classification `minAvoidCodim(3, b, K) = b` (All `b ≥ 4`, Every Field `K`):** Combines `matmul_surjective_of_codim_le_b_sub_m_add_2` at `m = 3` (`b - 3 + 2 = b - 1`) with `Track20.matmul_rect_zero_row_avoiding_witness` (codim `b`) to close the ENTIRE infinite `m = 3` rectangular family `(3, 4), (3, 5), (3, 6), ...` to an exact equality over every field `K`. |
| `[ADVANCE]` | `matmul_rect_sheet_cover_lb_m3` | [Track37Rect.lean:L3154](./Track37Rect.lean#L3154) | **Upgraded Finite-Field Avoiding Sheet-Cover Lower Bound (`≥ |K|^{b - m + 3}`, All `3 ≤ m < b`):** Every affine cover of `(𝔽_q^{m × b})²` whose sheets each avoid at least one target matrix `T_α ∈ 𝔽_q^{m × m}` has cardinality **`≥ q^{b - m + 3}`** (upgrading Track 20's `q^{b - m + 2}` by a full factor of `q`; yields lower bound `≥ q^b` at `m = 3`, with no matching upper-bound sheet-cover construction claimed in Track 37). |
| `[ADVANCE]` | `matmul_35_exact_min_avoid_codim` | [Track37Rect.lean:L3207](./Track37Rect.lean#L3207) | **Headline Exact `(3, 5)` Classification `minAvoidCodim(3, 5, K) = 5` (Closing Open Fence #5):** Closes Track 31's open `(3, 5)` bracket `[4, 5]` completely over every field `K`: every codim-4 (`finrank ≥ 26`) affine sheet surjects onto `K^{3 × 3}`, matching the codim-5 zero-row witness. |
| `[ADVANCE]` | `matmul_45_min_avoid_codim_bracket_4_5` | [Track37Rect.lean:L3219](./Track37Rect.lean#L3219) | **Upgraded `(4, 5)` Bracket `minAvoidCodim(4, 5, K) ∈ [4, 5]` (Was `[3, 5]`):** Every codim-3 (`finrank ≥ 37`) affine sheet in `(K^{4 × 5})²` surjects onto `K^{4 × 4}` over every field `K`, narrowing Track 20/31's `[3, 5]` bracket to `[4, 5]`. |
| `[ADVANCE]` | `matmul_67_min_avoid_codim_bracket_4_6` | [Track37Rect.lean:L3233](./Track37Rect.lean#L3233) | **Upgraded `(6, 7)` Bracket `minAvoidCodim(6, 7, K) ∈ [4, 6]` (Was `[3, 6]`):** Every codim-3 (`finrank ≥ 81`) affine sheet in `(K^{6 × 7})²` surjects onto `K^{6 × 6}` over every field `K`, narrowing Track 20's `[3, 6]` bracket (paired with the upper-triangular `s(s + 1) = 6` witness) to `[4, 6]`. |

---

### Section 2 — `[FRONT A / OPEN FENCE #6]` Odd-`b` Hyperbolic Zero-Fiber & Full-Cube Affine Covers Over `𝔽_q` & `𝔽₂` (`14` Public Theorems in [`Track37.lean`](./Track37.lean))

| Tag | Lean Theorem Name | Location | What It Proves |
|---|---|---|---|
| `[ADVANCE]` | `hyperbolic_b5_fq_wstar_obstruction` | [Track37.lean:L671](./Track37.lean#L671) | **Universal `𝔽_q` `Q_5` Concentration-Subspace `W* + ℓ_4` Numerical Incidence Obstruction:** Given a deduplicated family `S` of 5-dim totally singular linear subspaces covering `Q_5⁻¹(0)` over `𝔽_q` (`M = |S|`, `c = M - q⁴ ≥ 2`) satisfying `2((c - 1)²(q⁵ - 1) + (c - 1)(q⁴ - 1)) < M(M - 2)(q - 1)`, exports the **numerical coupled `(g', ℓ', ℓ₄)` incidence inequalities** (internally proved via private helper `fq_q5_extract_wstar`, which extracts the concentration subspace `W*` and tracks dim-4 intersections `ℓ₄`). |
| `[ADVANCE]` | `hyperbolic_b5_f4_cover_ge_268` | [Track37.lean:L1083](./Track37.lean#L1083) | **Upgraded `𝔽₄` `Q_5⁻¹(0)` All-Affine Cover Lower Bound (`≥ 268`, Narrowing `[267, 274] → [268, 274]`):** Eliminates `M = 267` (tangent pivot `a = 9`) via the `W* + ℓ_4` discriminant obstruction, strictly beating Track 31's `267`. |
| `[ADVANCE]` | `hyperbolic_b5_f5_cover_ge_643` | [Track37.lean:L1094](./Track37.lean#L1094) | **Upgraded `𝔽₅` `Q_5⁻¹(0)` All-Affine Cover Lower Bound (`≥ 643`, Narrowing `[642, 653] → [643, 653]`):** Holds for EVERY field `K` with `|K| = 5` (tangent pivot `a = 19`), strictly beating Track 31's `642`. |
| `[ADVANCE]` | `hyperbolic_b5_f9_cover_ge_6617` | [Track37.lean:L1106](./Track37.lean#L1106) | **Upgraded `𝔽₉` `Q_5⁻¹(0)` All-Affine Cover Lower Bound (`≥ 6617`, Beating Track 31's `6616`):** Holds for EVERY field `K` with `|K| = 9` (tangent pivot `a = 130`). |
| `[ADVANCE]` | `hyperbolic_b5_f13_cover_ge_28678` | [Track37.lean:L1118](./Track37.lean#L1118) | **Upgraded `𝔽₁₃` `Q_5⁻¹(0)` All-Affine Cover Lower Bound (`≥ 28678`, Beating Track 31's `28677`):** Holds for EVERY field `K` with `|K| = 13` (tangent pivot `a = 100`). |
| `[INFRA]` | `hyperbolic_f2_affine_sheet_extends_to_dim_b` | [Track37.lean:L1292](./Track37.lean#L1292) | **Universal `𝔽₂` Affine Sheet Maximal Extension (All `b ≥ 1`):** Every affine sheet `z + W ⊆ Q_b⁻¹(0)` over `𝔽₂` extends to a `b`-dimensional affine sheet `z + W' ⊆ Q_b⁻¹(0)` with `W ≤ W'`, proved via shift-automorphism `Φ : V ≃ₗ V` (`Q_b(z + Φ w) = Q_b(w)`) and linear Witt extension. |
| `[INFRA]` | `corradi_subset_bounds` | [Track37.lean:L1902](./Track37.lean#L1902) | **Corrádi Incidence Inequalities (Quadratic & Linear) Over `ℤ`:** For any incidence relation `R ⊆ H × I` with pairwise codegree `≤ s`, `S_H² - n S_H ≤ s n h (h - 1)` AND `2(S_H - n) ≤ s h (h - 1)`. |
| `[ADVANCE]` | `ip_f2_odd_affine_cover_cube_lb` | [Track37.lean:L2179](./Track37.lean#L2179) | **Super-Constant All-Affine `𝔽₂` Odd-`b` Lower Bound (`2^{2k} < 10 s³`, All `k ≥ 2`):** Every affine cover of `Q_{2k+1}⁻¹(0)` over `𝔽₂` satisfies `2^{2k} < 10 (|I| - 2^{2k})³`, giving unconditional super-constant growth `cover_affine(Q_{2k+1}⁻¹(0), 𝔽₂) ≥ 2^{2k} + Ω(2^{(2/3)k})` (strictly beating Track 31's constant `+ 3` for all `k ≥ 5`!). |
| `[ADVANCE]` | `ip_f2_b7_affine_cover_ge_68` | [Track37.lean:L2601](./Track37.lean#L2601) | **Upgraded `Q_7⁻¹(0)` All-Affine Cover Over `𝔽₂`: `≥ 68` (`[68, 82]`, Beating Track 31's `67`):** Eliminates `N = 67` unconditionally via discrete Karamata–Corrádi majorization (Case 1: `x₀ + x₁ ≤ 63` via `u7`; Case 2: `x₀ + x₁ ≥ 64` via linear Corrádi forcing `x₀ + x₁ ≤ 70, x₂ ≤ 12`). |
| `[ADVANCE]` | `ip_f2_b7_full_cube_cover_ge_195` | [Track37.lean:L2824](./Track37.lean#L2824) | **Upgraded Full 14-Bit Cube `Q_7` Monochromatic Cover Over `𝔽₂`: `≥ 195` (`[195, 209]`):** Lifts `Q_7⁻¹(0) ≥ 68` via `+ (2⁷ - 1) = + 127` sheets needed for `Q_7⁻¹(1)`. |
| `[ADVANCE]` | `ip_f2_b9_affine_cover_ge_261` | [Track37.lean:L2835](./Track37.lean#L2835) | **Upgraded `Q_9⁻¹(0)` All-Affine Cover Over `𝔽₂`: `≥ 261` (`[261, 274]`, Beating Track 31's `259` by `+2`):** Eliminates BOTH `N = 259` (`u259`) AND `N = 260` (`u260`) unconditionally via pure-`ℤ` discrete Karamata–Corrádi majorization. |
| `[ADVANCE]` | `ip_f2_b9_full_cube_cover_ge_772` | [Track37.lean:L2942](./Track37.lean#L2942) | **Upgraded Full 18-Bit Cube `Q_9` Monochromatic Cover Over `𝔽₂`: `≥ 772` (`[772, 785]`):** Lifts `Q_9⁻¹(0) ≥ 261` via `+ (2⁹ - 1) = + 511`. |
| `[ADVANCE]` | `ip_f2_b5_affine19_mult_window` | [Track37.lean:L2960](./Track37.lean#L2960) | **Hypothetical 19-Sheet `Q_5⁻¹(0)` Affine Cover Multiplicity Window (`≤ 18` unconditional; `≥ 6` for dim-5 sheets):** (1) **Unconditionally** (before extension), NO point lies in all 19 sheets (else a shift-automorphism reduces it to a 19-sheet linear cover, contradicting `Track31.ip_f2_b5_linear_cover_exact_20`); (2) under the explicit hypothesis **every sheet has dimension 5** (`∀ α ∈ I, finrank (ZMod 2) (W α) = 5`, achievable from any affine cover via `hyperbolic_f2_affine_sheet_extends_to_dim_b`), SOME point has multiplicity `≥ 6` (`phiW(m) ≤ 8(m - 1)` for `m ≤ 5` yields `684 ≤ 640`). |
| `[WALL]` | `q3_f2_nonlinear_cover_6_wall` | [Track37.lean:L3091](./Track37.lean#L3091) | **Explicit Kernel-Verified 6-Sheet Genuinely Non-Linear Affine Cover of `Q_3⁻¹(0)` Over `𝔽₂` (`max_p m(p) ≤ 3 < 6`):** Exported Lean theorem proves existence of 6 dimension-3 affine sheets contained in `Q_3⁻¹(0)`, covering all of `Q_3⁻¹(0)`, with pointwise multiplicity `≤ 3` (no common point). *(Independent audit in `verify_track37.py` further confirms the exact histogram `{1: 30, 3: 6}` and tight weight `∑ phiW = 60 = 2 · 6 · 5` on the same 6 sheets — not exported as separate Lean conjuncts.)* |

---

### Section 3 — `[FRONT C]` Upgraded Non-Vacuous `𝔽₄`-Sound `Res(⊕)` Seam Conservation & Rectangular Width/Count/Cover Lower Bounds (`5` Public Theorems in [`Track37.lean`](./Track37.lean))

| Tag | Lean Theorem Name | Location | What It Proves |
|---|---|---|---|
| `[ADVANCE]` | `res_xor_f4_tblock_q5_seam_cover_ge_268` | [Track37.lean:L3185](./Track37.lean#L3185) | **Upgraded Non-Vacuous `t`-Block `Q_5` `𝔽₄`-Sound `Res(⊕)` First-Capture Seam Cover (`≥ 268 · 257^{t - 1}`):** Upgrades Track 31's `267 · 257^{t - 1}` using `hyperbolic_b5_f4_cover_ge_268`, paired directly with `Track31.exists_satisfiable_confined_tblock_seam_refutation` at `b = 5` (`n = 20t + 1`) certifying 100% kernel non-vacuity. |
| `[ADVANCE]` | `res_xor_f4_rect_matmul_m3_upgraded_width_and_count` | [Track37.lean:L3244](./Track37.lean#L3244) | **Upgraded General-`(m, b)` (`3 ≤ m < b`) `𝔽₄`-Sound `Res(⊕)` Lower Bounds:** Upgrades Track 31 by `+1` codimension for ALL `3 ≤ m < b`: every `𝔽₄`-sound input clause with `(sheet F4 C).Nonempty` has codimension & literal width **`≥ b - m + 3`**, every `GhostRefutation` has **`≥ 2^{b - m + 3}`** input-clause line indices, and every `𝔽₄`-domain cover avoiding clause-dependent targets has **`≥ 4^{b - m + 3}`** sheets. |
| `[ADVANCE]` | `res_xor_f4_matmul_m3_exact_threshold` | [Track37.lean:L3353](./Track37.lean#L3353) | **`m = 3` (`b ≥ 4`) `𝔽₄`-Sound `Res(⊕)` Lower Bounds Paired With Exact Avoiding Codimension `= b`:** Pairs the exact `minAvoidCodim(3, b, F4) = b` witness with lower bounds on input-clause width **`≥ b`** (for `(sheet F4 C).Nonempty`), Boolean input-clause line indices **`≥ 2^b`**, and `𝔽₄`-domain avoiding covers **`≥ 4^b`** (lower bounds only; no matching upper-bound refutations or covers are claimed in Track 37). |
| `[ADVANCE]` | `res_xor_f4_matmul_35_exact_lb` | [Track37.lean:L3377](./Track37.lean#L3377) | **Concrete `(3, 5)` `𝔽₄`-Sound `Res(⊕)` Lower Bounds (`5 / 32 / 1024`, Was `4 / 16 / 256`):** Derived from exact `minAvoidCodim(3, 5, F4) = 5`: input-clause width **`≥ 5`** (for nonempty `𝔽₄`-sheet), Boolean input-clause line indices **`≥ 32`** (from avoiding codimension alone), and `𝔽₄`-domain avoiding cover **`≥ 1024 = 4⁵`** (lower bounds only). |
| `[ADVANCE]` | `res_xor_f4_matmul_45_upgraded_lb` | [Track37.lean:L3393](./Track37.lean#L3393) | **Concrete `(4, 5)` Upgraded `𝔽₄`-Sound `Res(⊕)` Lower Bounds (`4 / 16 / 256`, Was `3 / 8 / 64`):** Width **`≥ 4`** (for nonempty `𝔽₄`-sheet), Boolean input-clause line indices **`≥ 16`**, and `𝔽₄`-domain cover **`≥ 256 = 4⁴`**. |

---

## 2. Honest `[ADVANCE]` + `[WALL]` Rim Summary & Remaining Open Fences

1. **Front B (Open Fence #5 — Rectangular `minAvoidCodim(m, b, K)`):**
   - **Closed `[ADVANCE]`s:** Track 31's `(3, 5)` fence is **100% closed** over EVERY field `K` (`minAvoidCodim(3, 5, K) = 5`), together with the ENTIRE infinite `m = 3` rectangular family **`minAvoidCodim(3, b, K) = b`** for ALL `b ≥ 4`! Across ALL `3 ≤ m < b`, the universal lower bound advances from `b - m + 2` to **`b - m + 3`** (upgrading finite-field sheet covers to `≥ |K|^{b - m + 3}` and narrowing `(4, 5)` from `[3, 5] → [4, 5]` and `(6, 7)` from `[3, 6] → [4, 6]`).
   - **Remaining open rim:** Determining exact `minAvoidCodim(4, 5, K) ∈ [4, 5]` (and general `(m, m + 1)` for `m ≥ 4`, where `(6, 7) ∈ [4, 6]` has the `s(s + 1) = 6 < 7` upper-triangular witness).
2. **Front A (Open Fence #6 — Odd-`b` Hyperbolic Affine Covers Over `𝔽_q` & `𝔽₂`):**
   - **Closed `[ADVANCE]`s:** Universal `𝔽_q` `Q_5` `W* + ℓ_4` numerical incidence obstruction upgrading `𝔽₄` to **`[268, 274]`** (was `[267, 274]`), `𝔽₅` to **`[643, 653]`** (was `[642, 653]`), `𝔽₉` to **`≥ 6617`** (was `6616`), `𝔽₁₃` to **`≥ 28678`** (was `28677`); unconditional super-constant all-affine `𝔽₂` bound **`2^{2k} < 10 s³`** (`cover_affine ≥ 2^{2k} + Ω(2^{(2/3)k})`) for all `k ≥ 2`; concrete Karamata–Corrádi lower-bound upgrades **`Q_7 ≥ 68`** (`[68, 82]`, full 14-bit cube **`≥ 195`** `[195, 209]`) and **`Q_9 ≥ 261`** (`[261, 274]`, full 18-bit cube **`≥ 772`** `[772, 785]`); hypothetical `Q_5` 19-sheet affine multiplicity bounds **`max_p m(p) ≤ 18`** (unconditional) and **`max_p m(p) ≥ 6`** (for dim-5 sheets).
   - **Sealed `[WALL]`:** `q3_f2_nonlinear_cover_6_wall` exports a kernel-verified 6-sheet dim-3 affine cover of `Q_3⁻¹(0)` over `𝔽₂` with `max_p m(p) ≤ 3 < 6` (`verify_track37.py` independently verifies the exact histogram `{1: 30, 3: 6}` and tight weight `∑ phiW = 60 = 2 · 6 · 5` on those same 6 sheets), proving that `phiW` tightness alone does NOT force a common point over `𝔽₂`!
   - **Remaining open rim:** Settling whether a genuinely non-linear affine 19-sheet cover of `Q_5⁻¹(0)` over `𝔽₂` exists (`[19, 20]`, full 10-bit cube `[50, 51]`, localized for dim-5 covers to `6 ≤ max_p m(p) ≤ 18`), closing `𝔽₃ Q_5 ∈ [88, 91]`, `𝔽₄ Q_5 ∈ [268, 274]`, `𝔽₅ Q_5 ∈ [643, 653]`, and tightening `Q_7 ∈ [68, 82]` / `Q_9 ∈ [261, 274]`.
3. **Front C (`𝔽₄`-Sound `Res(⊕)` Seam Conservation & Rectangular Width/Size):**
   - **Closed `[ADVANCE]`s:** Non-vacuous `t`-block `Q_5` seam conservation upgraded to **`≥ 268 · 257^{t - 1}`**; unconditional rectangular width/count/cover lower bounds upgraded by `+1` codimension across ALL `3 ≤ m < b` (with every width hypothesis properly qualified by `(sheet F4 C).Nonempty`), `m = 3` lower bounds (`b / 2^b / 4^b`) paired with exact `minAvoidCodim(3, b, F4) = b`, concrete `(3, 5)` lower bounds (`5 / 32 / 1024`), and upgraded `(4, 5)` lower bounds (`4 / 16 / 256`). *(Lower bounds only — no matching upper-bound covers or refutations are claimed; as in Track 31, the `2^{b - m + 3}` Boolean input-line-index bound follows purely from avoiding codimension, while on `rectMatmulUnsatPoly` Track 14's monochromatic cube bound yields the stronger `3 · 2^{b - 1}`.)*

---

## 3. `#print axioms` Verification Output (`25/25` Public Theorems)

Verified directly against compiled [`Track37.lean`](./Track37.lean) (re-exporting [`Track37Rect.lean`](./Track37Rect.lean)) via guarded `lake env lean --stdin` on Core 6 (`MemoryMax=8G`, exit code `0`):

```text
'RhoFloor.Frontier.Track37.matmul_surjective_of_codim_le_b_sub_m_add_2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track37.matmul_m3_rect_exact_min_avoid_codim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track37.matmul_rect_sheet_cover_lb_m3' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track37.matmul_35_exact_min_avoid_codim' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track37.matmul_45_min_avoid_codim_bracket_4_5' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track37.matmul_67_min_avoid_codim_bracket_4_6' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track37.hyperbolic_b5_fq_wstar_obstruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track37.hyperbolic_b5_f4_cover_ge_268' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track37.hyperbolic_b5_f5_cover_ge_643' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track37.hyperbolic_b5_f9_cover_ge_6617' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track37.hyperbolic_b5_f13_cover_ge_28678' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track37.hyperbolic_f2_affine_sheet_extends_to_dim_b' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track37.corradi_subset_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track37.ip_f2_odd_affine_cover_cube_lb' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track37.ip_f2_b7_affine_cover_ge_68' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track37.ip_f2_b7_full_cube_cover_ge_195' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track37.ip_f2_b9_affine_cover_ge_261' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track37.ip_f2_b9_full_cube_cover_ge_772' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track37.ip_f2_b5_affine19_mult_window' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track37.q3_f2_nonlinear_cover_6_wall' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track37.res_xor_f4_tblock_q5_seam_cover_ge_268' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track37.res_xor_f4_rect_matmul_m3_upgraded_width_and_count' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track37.res_xor_f4_matmul_m3_exact_threshold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track37.res_xor_f4_matmul_35_exact_lb' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track37.res_xor_f4_matmul_45_upgraded_lb' depends on axioms: [propext, Classical.choice, Quot.sound]
```
