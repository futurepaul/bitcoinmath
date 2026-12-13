# Track 20 Lean 4 Formalization Status (`Track 17B`: Complete Rectangular `X * Yᵀ` Codim-`(b - m + 1)` Surjectivity, Sub-`b` Witnesses, Exact `q² + q` Covers of `Q_3⁻¹(0)` Over Every `𝔽_q`, & Asymptotically Optimal `(1 + O(2^{-k})) · 2^{2k}` Odd-`b` Hyperbolic Covers)

**Formalization file:** [`RhoFloor/Frontier/Track20.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track20.lean) (`6,274` lines, `96` declarations: `23` public `theorem`s, `32` public `lemma`s, `31` private helper lemmas, `8` public `def`s, `2` private `def`s)

**Verification command & result:**
```bash
cd /home/futurepaul/.t3/projects/rhofloor && lake env lean RhoFloor/Frontier/Track20.lean
# Exit code: 0 (ZERO errors, ZERO warnings, ZERO output)
```

**Integrity audit:**
- Imports: 100% self-contained, importing **only Mathlib4** (`Mathlib.Algebra.Field.ZMod`, `Mathlib.LinearAlgebra.Matrix.ToLin`, `Mathlib.LinearAlgebra.Matrix.Rank`, `Mathlib.LinearAlgebra.Matrix.NonsingularInverse`, `Mathlib.LinearAlgebra.Matrix.DotProduct`, `Mathlib.LinearAlgebra.Matrix.Determinant.Basic`, `Mathlib.LinearAlgebra.Dimension.Finrank`, `Mathlib.LinearAlgebra.Dual.Lemmas`, `Mathlib.FieldTheory.Finite.GaloisField`, `Mathlib.FieldTheory.Finite.Basic`, `Mathlib.FieldTheory.Finite.Trace`, `Mathlib.FieldTheory.Perfect`, `Mathlib.RingTheory.Trace.Basic`, `Mathlib.Data.Fintype.Card`, `Mathlib.Data.Fintype.Pigeonhole`, `Mathlib.Tactic`).
- `sorry`: **0** (only mentioned in header docstring)
- Custom `axiom`: **0**
- `native_decide`: **0**
- `unsafe` / `admit` / `implemented_by` / `extern`: **0**
- `set_option`: only strict type-hygiene options `set_option autoImplicit false` and `set_option relaxedAutoImplicit false` (zero `maxHeartbeats` or linter suppressions).
- Axiom dependencies: All **23/23** public `theorem`s were independently audited via `#print axioms` through `lake env lean --stdin`; every single declaration depends strictly on `[propext, Classical.choice, Quot.sound]`.

---

## 1. Master Index of Formalized `[ADVANCE]` Theorems

### Section 1 — `[FRONTIER B1]` Complete Rectangular `X * Yᵀ` Codim-`(b - m + 1)` Surjectivity, Exact `m = 2` Classification, & Universal Sub-`b` Avoiding Witnesses (`2 ≤ m < b`, Every Field `K`)

| Tag | Lean Theorem Name | Location | What It Proves |
|---|---|---|---|
| `[ADVANCE]` | `rank_one_rigidity_of_hits_all_m_subspaces` | [Track20.lean:L227](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track20.lean#L227) | **Rank-1 Common-Column-Space Rigidity:** Over **every** field `K` and all `1 ≤ m < b`, if `V ≤ K^{m×b}` has `finrank K V = b - m + 1` and contains a nonzero matrix with all rows in `S` for every `m`-dimensional subspace `S ≤ K^b`, then there exists `u ≠ 0` such that `∀ M ∈ V, ∃ w, M = u ⊗ wᵀ`. |
| `[ADVANCE]` | `matmul_surjective_of_codim_le_b_sub_m_add_one` | [Track20.lean:L1344](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track20.lean#L1344) | **Headline Rectangular Surjectivity Upgrade (Strictly Coupled Included!):** Over **every** field `K` (finite or infinite, any characteristic, including `𝔽₂`) and **all** `2 ≤ m < b`, EVERY affine sheet `z₀ + W ⊆ (K^{m×b})²` of codimension `≤ b - m + 1` maps surjectively onto `K^{m×m}` under `(X, Y) ↦ X * Yᵀ` (closing Track 17's strictly coupled rectangular fence completely!). |
| `[ADVANCE]` | `matmul_rect_sheet_cover_lb` | [Track20.lean:L2149](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track20.lean#L2149) | **Upgraded Rectangular Sheet-Cover Lower Bound `≥ |K|^{b - m + 2}`:** Over every finite field `𝔽_q` and all `2 ≤ m < b`, covering `(𝔽_q^{m×b})²` by avoiding affine sheets for `X * Yᵀ` requires at least **`q^{b - m + 2}`** sheets (upgrading Track 14/17's `q^{b - m + 1}` bound by a full factor of `q`). |
| `[INFRA]` | `matmul_rect_zero_row_avoiding_witness` | [Track20.lean:L2206](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track20.lean#L2206) | Universal codimension-`b` witness `{row_0(X) = 0}` avoiding `1 : Matrix (Fin m) (Fin m) K` (`1 ≤ m`, `0 < b`, every field `K`). |
| `[ADVANCE]` | `matmul_m2_rect_exact_min_avoid_codim` | [Track20.lean:L2237](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track20.lean#L2237) | **Complete Exact `m = 2` Rectangular Classification (`minAvoidCodim(2, b, K) = b`):** Over **every** field `K` and **every** `b ≥ 3`, every codim-`≤ b - 1` affine sheet in `(K^{2×b})²` is surjective onto `K^{2×2}` AND an explicit codim-`b` avoiding sheet exists! |
| `[ADVANCE]` | `matmul_rect_upper_triangular_avoiding_witness` | [Track20.lean:L2258](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track20.lean#L2258) | **Universal Sub-`b` Rectangular Avoiding Witness (`codim = (b - m + 1)(b - m + 2)`):** Over every field `K` and all `2 ≤ m ≤ b ≤ 2m - 1`, fixing the leading `s × s` blocks (`s = b - m + 1`) of the bottom `s` rows of `X` and `Y` to be unit upper-triangular (`1` on diagonal, `0` below diagonal) gives a codim-`s(s + 1)` sheet avoiding `diag(I_{m-s}, 0_s)`. Strictly beats `codim = b` whenever `(b - m + 1)(b - m + 2) < b` (e.g., `codim = 6 < 7 = b` at `(6, 7)`). |

---

### Section 2 — `[FRONTIER B2]` Exact `q² + q` Covers of `Q_3⁻¹(0)` Over Every `𝔽_q`, Universal `𝔽_q` Odd-`b` Upper Bounds, & Asymptotically Optimal `(1 + O(2^{-k})) · 2^{2k}` Odd-`b` Covers Over `𝔽₂`

| Tag | Lean Theorem Name | Location | What It Proves |
|---|---|---|---|
| `[ADVANCE]` | `hyperbolic_affine_sheet_lifts_to_linear` | [Track20.lean:L2771](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track20.lean#L2771) | **One-Step Affine-to-Linear Lifting (`|K| ≥ 3`, Arbitrary Char):** Over every field `K` with `∃ lam, lam ≠ 0 ∧ lam ≠ 1` and every `b`, every affine sheet `z₀ + W ⊆ Q_b⁻¹(0)` lies in a linear `b`-dimensional totally singular subspace `W' = U ⊔ (hypPerp U ⊓ {(x, 0)})` (zero Witt's theorem needed). |
| `[ADVANCE]` | `hyperbolic_b3_fiber0_cover_ub_general` | [Track20.lean:L2867](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track20.lean#L2867) | **Universal `q² + q` Linear Cover of `Q_3⁻¹(0)` Over Every `𝔽_q`:** Explicit `q² + q` linear `3`-subspaces covering `Q_3⁻¹(0) ⊆ K³ × K³` with an explicit disjoint pair `W αA ⊓ W αB = ⊥`. |
| `[ADVANCE]` | `klein_max_isotropic_dichotomy` | [Track20.lean:L3405](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track20.lean#L3405) | **Explicit Klein/Plücker Maximal Isotropic Dichotomy:** Over every field `K`, every `3`-dimensional linear totally singular subspace `W ≤ Q_3⁻¹(0)` is contained in either a point-star (`∃ p`, `dim p = 1`) or a plane-star (`∃ H`, `dim H = 3`) of `K⁴`. |
| `[ADVANCE]` | `pg3q_line_cover_lb` | [Track20.lean:L4312](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track20.lean#L4312) | **Sharp `PG(3, q)` Line-Cover Lower Bound `≥ q² + q`:** Over every finite field `𝔽_q`, covering all lines of `PG(3, q)` by `g` point-stars and `ℓ` plane-stars requires `g + ℓ ≥ q² + q` (proved by primal-dual first moments via `vecPerp4` polarity + quadratic completion in `ℤ`). |
| `[ADVANCE]` | `hyperbolic_b3_fiber0_cover_lb_general` | [Track20.lean:L4731](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track20.lean#L4731) | **Universal Lower Bound `q² + q` for `Q_3⁻¹(0)` Over Every `𝔽_q`:** Combines `q = 2` (self-contained `6`-sheet obstruction) and `q ≥ 3` (`hyperbolic_affine_sheet_lifts_to_linear` + `klein_max_isotropic_dichotomy` + `pg3q_line_cover_lb`). |
| `[ADVANCE]` | `hyperbolic_b3_exact_cover_general` | [Track20.lean:L4848](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track20.lean#L4848) | **Headline Exact `b = 3` Classification Over Every Finite Field `𝔽_q`:** **`cover(Q_3⁻¹(0), 𝔽_q) = q² + q`** (`6` at `q = 2`, `12` at `q = 3`, `20` at `q = 4`, `30` at `q = 5`, … — zero gap over EVERY finite field!). |
| `[ADVANCE]` | `hyperbolic_spread_extension_step` | [Track20.lean:L5081](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track20.lean#L5081) | **Unified Arbitrary-`𝔽_q` Spread-Extension Recursion `Q_m → Q_{r+m}`:** Given `2 ≤ r ≤ m`, a spread of `q^{r-1}` alternating maps on `(E, β)`, and a size-`N ≥ 3` linear cover of `Q_m⁻¹(0)` with a disjoint pair, lifts via a degree-`m` splitting-field extension `F / K` (`traceForm_nondegenerate K F`) to a linear `(r + m)`-subspace cover of `Q_{r+m}⁻¹(0)` of exact size **`q^{r + m - 1} + N - 2`** preserving a disjoint pair! |
| `[ADVANCE]` | `hyperbolic_odd_fiber0_cover_ub_fq` | [Track20.lean:L5620](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track20.lean#L5620) | **Universal `𝔽_q` All-Odd-`b` Linear Cover Upper Bound:** Specializing `r = 2` gives `oddCoverUBFq q 1 = q² + q`, `oddCoverUBFq q (k + 1) = q^{2(k+1)} + oddCoverUBFq q k - 2` linear `(2k + 1)`-sheets covering `Q_{2k+1}⁻¹(0)` over **every** finite field `𝔽_q` (extending Track 17's `𝔽₂`-only odd-`b` upper bound to arbitrary odd-characteristic `𝔽_q`). |
| `[ADVANCE]` | `hyperbolic_b5_fiber0_cover_ub_fq` | [Track20.lean:L5723](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track20.lean#L5723) | **Concrete `b = 5` `𝔽_q` Corollary:** `q⁴ + q² + q - 2` linear `5`-sheets cover `Q_5⁻¹(0)` over every `𝔽_q` (`20` at `q = 2`, `91` at `q = 3`, `274` at `q = 4`). |
| `[ADVANCE]` | `ip_f2_hyperbolic_even_r_step` | [Track20.lean:L5794](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track20.lean#L5794) | **Even-`r` Kerdock Spread Step Over `𝔽₂`:** Plugs the `GaloisField 2 (2t - 1)` Kerdock spread (`r = 2t ≤ m`) into `hyperbolic_spread_extension_step` to lift `Q_m → Q_{2t+m}` in `2^{2t + m - 1} + N - 2` linear sheets. |
| `[INFRA]` | `oddCoverUBF2_le_asymptotic_one` | [Track20.lean:L5994](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track20.lean#L5994) | Strong-induction closed-form bound: `oddCoverUBF2 k ≤ 2^{2k} + 3 · 2^k` for ALL `k ≥ 1`, and `≤ 2^{2k} + 2^{k+1}` for all even `k ≥ 2`. |
| `[ADVANCE]` | `ip_f2_odd_fiber0_cover_ub_asymptotic_one` | [Track20.lean:L6058](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track20.lean#L6058) | **Headline Asymptotically Optimal `(1 + O(2^{-k})) · 2^{2k}` Odd-`b` Cover Over `𝔽₂`:** For EVERY `k ≥ 1`, explicit linear `(2k + 1)`-subspace cover of `Q_{2k+1}⁻¹(0)` of size `oddCoverUBF2 k ≤ 2^{2k} + 3 · 2^k` — closing Track 17's asymptotic ratio from `3/2` all the way to **`1 + O(2^{-k}) → 1`**! |
| `[ADVANCE]` | `ip_f2_b5_cover_le_20` | [Track20.lean:L6185](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track20.lean#L6185) | **Concrete `b = 5` Breakthrough Over `𝔽₂`:** `20` linear `5`-subspaces cover `Q_5⁻¹(0) ⊆ 𝔽₂^{10}` (shattering Track 17's `24`, narrowing the bracket to **`[18, 20]`**!). |
| `[ADVANCE]` | `ip_f2_b7_cover_le_82` | [Track20.lean:L6195](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track20.lean#L6195) | Concrete `b = 7` breakthrough over `𝔽₂`: `82` linear `7`-subspaces cover `Q_7⁻¹(0)` (vs Track 17's `96`). |
| `[ADVANCE]` | `ip_f2_b9_cover_le_274` | [Track20.lean:L6205](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track20.lean#L6205) | Concrete `b = 9` breakthrough over `𝔽₂`: `274` linear `9`-subspaces cover `Q_9⁻¹(0)` (vs Track 17's `384`). |
| `[ADVANCE]` | `ip_f2_odd_full_cube_cover_ub_asymptotic_one` | [Track20.lean:L6219](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track20.lean#L6219) | **Asymptotically Optimal Full-Cube Cover Over `𝔽₂`:** For every `k ≥ 1`, `oddCoverUBF2 k + (2^{2k+1} - 1) ≤ 3 · 2^{2k} + 3 · 2^k - 1` monochromatic affine sheets cover all of `𝔽₂^{2(2k+1)}` for `Q_{2k+1}` (matching Track 17's `3 · 2^{2k} + 1` lower bound up to `O(2^{-k})` relative error). |
| `[ADVANCE]` | `ip_f2_b5_full_cube_cover_le_51` | [Track20.lean:L6262](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track20.lean#L6262) | Concrete `b = 5` full-cube corollary: `51` monochromatic affine sheets cover all of `𝔽₂^{10}` for `Q_5` (bracketing Track 17's `49` lower bound to **`[49, 51]`**!). |

---

## 2. Honest Scope & Remaining Open Fences

1. **Fence B1 (Rectangular `X * Yᵀ` Avoiding Codimension, `2 ≤ m < b`, Every Field `K`):**
   - **Closed unconditionally:** ALL codim-`(b - m + 1)` affine sheets (strictly coupled included!) are surjective for ALL `2 ≤ m < b` over every field `K` (`matmul_surjective_of_codim_le_b_sub_m_add_one`), upgrading finite-field avoiding sheet covers to `≥ |K|^{b - m + 2}` (`matmul_rect_sheet_cover_lb`). The entire `m = 2` slice is now 100% classified: `minAvoidCodim(2, b, K) = b` for all `b ≥ 3` (`matmul_m2_rect_exact_min_avoid_codim`). For `2 ≤ m ≤ b ≤ 2m - 1`, `matmul_rect_upper_triangular_avoiding_witness` exhibits a codim-`(b - m + 1)(b - m + 2)` avoiding witness, strictly beating `codim = b` whenever `(b - m + 1)(b - m + 2) < b` (e.g., `6 < 7` at `(6, 7)`).
   - **Remaining open fence (`3 ≤ m < b`):** Unconditionally bracketed as `b - m + 2 ≤ minAvoidCodim(m, b, K) ≤ min(b, (b - m + 1)(b - m + 2))` (second upper bound for `b ≤ 2m - 1`). Computational probing at `(3, 4, 2)` found zero codim-`3` avoiding sheets across 3,276 pairs (and exhaustive check confirmed `GL_3(𝔽₂)` hits every codim-`2` affine sheet in `𝔽₂^{3×3}`), pointing to `minAvoidCodim(3, 4, K) = 4`. Determining the exact formula for `minAvoidCodim(m, b, K)` at `3 ≤ m < b` remains open.
2. **Fence B2 (Odd-`b` Hyperbolic Zero-Fiber & Full-Cube Covers):**
   - **Closed unconditionally:** **Exact** `cover(Q_3⁻¹(0), 𝔽_q) = q² + q` over **every** finite field `𝔽_q` (`hyperbolic_b3_exact_cover_general`); universal all-odd-`b` upper bound over every finite field `𝔽_q` (`oddCoverUBFq q k`, extending Track 17's `𝔽₂` bound to odd characteristic and giving `q⁴ + q² + q - 2` at `b = 5`); and **asymptotically optimal** `(1 + O(2^{-k})) · 2^{2k}` zero-fiber covers (`≤ 2^{2k} + 3 · 2^k`) and `(1 + O(2^{-k})) · 3 · 2^{2k}` full-cube covers over `𝔽₂` (`20` and `51` at `b = 5`, `82` at `b = 7`, `274` at `b = 9`).
   - **Remaining open fence (`b = 2k + 1 ≥ 5`):** Over `𝔽₂` at `b = 5`, the exact zero-fiber cover size is bracketed to **`[18, 20]`** (and full cube to **`[49, 51]`**); WalkSAT/Tabu search over all 75,735 affine 5-sheets reached `0` uncovered at `k = 20`, `16` uncovered at `k = 19`, and `36` uncovered at `k = 18` (heuristic, not exhaustive). Over `𝔽_q` (`q ≥ 3`), closing `[q⁴ + 2, q⁴ + q² + q - 2]` at `b = 5` and determining the exact lower-order term `cover(Q_{2k+1}⁻¹(0)) - q^{2k}` for odd `b ≥ 5` remain open.

---

## 3. `#print axioms` Verification Output

Verified directly against [`RhoFloor/Frontier/Track20.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track20.lean) via `lake env lean --stdin` (exit code `0`, all **23/23** public theorems):

```text
'RhoFloor.Frontier.Track20.rank_one_rigidity_of_hits_all_m_subspaces' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track20.matmul_surjective_of_codim_le_b_sub_m_add_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track20.matmul_rect_sheet_cover_lb' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track20.matmul_rect_zero_row_avoiding_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track20.matmul_m2_rect_exact_min_avoid_codim' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track20.matmul_rect_upper_triangular_avoiding_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track20.hyperbolic_affine_sheet_lifts_to_linear' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track20.hyperbolic_b3_fiber0_cover_ub_general' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track20.klein_max_isotropic_dichotomy' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track20.pg3q_line_cover_lb' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track20.hyperbolic_b3_fiber0_cover_lb_general' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track20.hyperbolic_b3_exact_cover_general' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track20.hyperbolic_spread_extension_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track20.hyperbolic_odd_fiber0_cover_ub_fq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track20.hyperbolic_b5_fiber0_cover_ub_fq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track20.ip_f2_hyperbolic_even_r_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track20.oddCoverUBF2_le_asymptotic_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track20.ip_f2_odd_fiber0_cover_ub_asymptotic_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track20.ip_f2_b5_cover_le_20' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track20.ip_f2_b7_cover_le_82' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track20.ip_f2_b9_cover_le_274' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track20.ip_f2_odd_full_cube_cover_ub_asymptotic_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track20.ip_f2_b5_full_cube_cover_le_51' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## 4. Supporting Research & Verification Artifacts

All computational discovery scripts, mathematical proof notes, and standalone verification checks live in [`sketches/frontier_tracks/track20_rect_matmul_and_odd_covers/`](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track20_rect_matmul_and_odd_covers/):
- [`BRIEF.md`](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track20_rect_matmul_and_odd_covers/BRIEF.md) — Executive summary of both fronts, computational discoveries, exact theorem index, and honest remaining fences.
- [`PROOF_DRAFT.md`](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track20_rect_matmul_and_odd_covers/PROOF_DRAFT.md) — Complete human-readable mathematical proofs matching `Track20.lean` 1-to-1.
- Python discovery & verification scripts (`probe_front1_rect_matmul.py`, `check_gl3_codim2.py`, `probe_front2_odd_covers.py`, `test_pg3q_bound.py`, `inspect_q5_20.py`, `decode_q5_20.py`, `canonical_q5_20.py`, `verify_track20_constructions.py`, all run with `python3 -W error -B` with zero warnings) and C++ discovery programs (`search_q5_cover.cpp`, `search_q5_walksat.cpp`, `analyze_q5_20.cpp`; compiled locally during search, no binaries left behind).
