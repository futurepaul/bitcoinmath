# Track 30 Lean 4 Formalization Status (Coset Dickson One-Sided Preprocessing `d_mix`, Off-Diagonal `5/4 n²` & Direct Block-Orthogonal `7/6 n²` Diagonal Compression Beyond `h = n²` for `f2MatSq`, Tight Rank-`r` Affine Degree-4 Peeling `d₂ + (r - 1) · d₃`, & Exact Rim Walls `30A`–`30E`)

**Formalization file:** [`RhoFloor/Frontier/Track30.lean`](Track30.lean) (`5,975` lines, `81` proved declarations: `36` public `theorem`s, `36` public `lemma`s, `9` private helper `lemma`s, plus `28` definitions/abbreviations)

**Verification command & result:**
```bash
cd /home/futurepaul/dev/bitcoinmath-wt-track30/rhofloor && \
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 \
  taskset -c 7 env LEAN_NUM_THREADS=1 lake build --wfail RhoFloor.Frontier.Track30
# Exit code: 0 (Build completed successfully (6373 jobs); ZERO errors, ZERO warnings)
```

**Integrity audit:**
- **Imports (Zero-Shard Import Rule):** Strictly `Mathlib.*` (`Mathlib.Algebra.Field.ZMod`, `Mathlib.LinearAlgebra.Matrix.ToLin`, `Mathlib.LinearAlgebra.Matrix.Determinant.Basic`, `Mathlib.LinearAlgebra.Matrix.DotProduct`, `Mathlib.LinearAlgebra.Dimension.Finrank`, `Mathlib.LinearAlgebra.Dual.Lemmas`, `Mathlib.Data.Fintype.Card`, `Mathlib.Tactic`) and `RhoFloor.Frontier.Track23` (which itself is 100% pure Mathlib4). Zero Era-1/2 shards; zero other `RhoFloor.*` imports.
- **Forbidden token scan (case-insensitive, including comments/docstrings):** `grep -inE 'sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|maxHeartbeats|maxRecDepth' RhoFloor/Frontier/Track30.lean` → **0 matches**.
- **`set_option`:** Strictly `set_option autoImplicit false` (L67) and `set_option relaxedAutoImplicit false` (L68); **zero** heartbeat or linter overrides.
- **Axiom dependencies:** All **36/36** public `theorem`s and all **36/36** public `lemma`s (72/72 public declarations) were independently audited via `#print axioms` through `lake env lean --stdin`; every single declaration depends strictly on `[propext, Classical.choice, Quot.sound]`.
- **Python verification:** [`sketches/frontier_tracks/track30_mm_beyond_codim_n2/verify_track30.py`](../../sketches/frontier_tracks/track30_mm_beyond_codim_n2/verify_track30.py) passed all 6 verification suites under `taskset -c 7 python3 -W error -B` with exit code `0` and zero warnings.

---

## 1. Master Index of All 36 Public Theorems

### Section 1 — Coset Dickson Cross-Polar Rank Theorem & Affine-Shifted Cross-Polar Bridges

| Tag | Lean Theorem Name | Location | What It Proves |
|---|---|---|---|
| `[FLAGSHIP]` | `coset_dickson_cross_polar_rank_le_two` | [Track30.lean:L155](Track30.lean#L155) | On ANY direct product `E₁ × E₂` of finite-dimensional `𝔽₂`-spaces, if `f(x, y) = g(x, y) + h(y)` with `IsDegLe 2 g`, **arbitrary-degree** `h : E₂ → 𝔽₂`, and quarter-weight `4 * wtZ2 f ≤ 2^(d₁ + d₂)`, then the cross-polar form `polarForm f (x, 0) (0, y)` has `𝔽₂` bilinear rank **`≤ 2`** with **ZERO cuts** (Walsh-spectrum proof via `r + rk(ψ) ≤ 1 ⇒ rk(φ) ≤ 2r + rk(ψ) ≤ 2`). |
| `[INFRA]` | `polarized_rank_nullity_split_A` | [Track30.lean:L444](Track30.lean#L444) | Symmetric `A`-anchored rank-nullity split over every field `K`: splits any `V ≤ Mat_n(K)²` into `(V_A, V_B, Λ_A)` with `finrank V_A + finrank V_B = finrank V`, `∀ B ∈ V_B, (0, B) ∈ V`, and `∀ A ∈ V_A, (A, Λ_A A) ∈ V`. |
| `[ADVANCE]` | `coset_dickson_coupled_B` | [Track30.lean:L510](Track30.lean#L510) | Coupled `B`-anchored Coset Dickson theorem: on ANY `V ≤ 𝔽₂^{2n²}` with arbitrary coupled split `p₁(A₁) = (A₁, 0)`, `p₂(B₂) = (Λ B₂, B₂)` (`Λ ≠ 0` allowed!), every quarter-weight `f = g + h(B)` (`IsDegLe 2 g`, arbitrary-degree pure-`B` `h`) has cross-polar rank `≤ 2` with zero cuts. |
| `[ADVANCE]` | `coset_dickson_coupled_A` | [Track30.lean:L602](Track30.lean#L602) | Symmetric `A`-anchored coupled Coset Dickson theorem for `f = g + h(A)` (`IsDegLe 2 g`, arbitrary-degree pure-`A` `h`) under `p₁(A₁) = (A₁, Λ_A A₁)`, `p₂(B₂) = (0, B₂)`. |
| `[ADVANCE]` | `pureB_cross_polar_zero` | [Track30.lean:L694](Track30.lean#L694) | Any arbitrary-degree pure-`B` function on `V` has identically `0` cross-polar form under arbitrary `B`-anchored coupled splits (`Λ ≠ 0`). |
| `[ADVANCE]` | `pureA_cross_polar_zero` | [Track30.lean:L714](Track30.lean#L714) | Symmetric `A`-anchored version: any arbitrary-degree pure-`A` function has identically `0` cross-polar form. |
| `[ADVANCE]` | `aff_mul_pureB_cross_polar_rank_le_one` | [Track30.lean:L737](Track30.lean#L737) | Any single `Aff(A, B) · Pure_B(B)` gate (with **arbitrary-degree** `Pure_B`) has cross-polar separable rank **`≤ 1`** with ZERO cuts under arbitrary `B`-anchored coupled splits (`Λ ≠ 0`). |
| `[ADVANCE]` | `aff_mul_pureA_cross_polar_rank_le_one` | [Track30.lean:L769](Track30.lean#L769) | Symmetric `A`-anchored version: any single `Aff(A, B) · Pure_A(A)` gate has cross-polar separable rank `≤ 1` with zero cuts. |
| `[INFRA]` | `cross_polar_rect_tensor_rank_le_B` | [Track30.lean:L806](Track30.lean#L806) | Affine-shifted `B`-anchored cross-polar rectangular tensor-rank bridge: if on `V + s` every wire's cross-polar form along `(p₁(ΦA X), p₂(ΦB Y))` lies in an `R`-dimensional separable span, then `mmRectTensorRank (ZMod 2) p k q ≤ R` (affine shift `s` cancels identically in `polarForm`). |
| `[INFRA]` | `cross_polar_rect_tensor_rank_le_A` | [Track30.lean:L952](Track30.lean#L952) | Symmetric `A`-anchored affine-shifted cross-polar rectangular tensor-rank bridge. |
| `[INFRA]` | `separable_polarForm_affine_tensor_rank_le` | [Track30.lean:L1097](Track30.lean#L1097) | Affine-shifted universal bi-polar square tensor-rank bridge: `codim V ≤ h` and `R`-dimensional separable `polarForm` span on `V + s` imply `f2MMTensorRank (n - Nat.sqrt h) ≤ R`. |
| `[INFRA]` | `polarized_sharp_square_extraction_A` | [Track30.lean:L1131](Track30.lean#L1131) | Symmetric `A`-anchored pointwise-sharp square extraction `c = n - Nat.sqrt h` over every field `K`. |

---

### Section 2 — Front A: End-to-End `d_mix` Sharpening & Explicit `≥ n²` Pure-`B` Separation Circuit

| Tag | Lean Theorem Name | Location | What It Proves |
|---|---|---|---|
| `[FLAGSHIP]` | `deg3_pureB_coset_dickson_peeling` | [Track30.lean:L1580](Track30.lean#L1580) | Coset Dickson peeling for `IsDeg3OrPureBPrepOn`: finds `W ≤ V` with `finrank V - finrank W ≤ mixedCubicSpanDimOnB P V` such that every wire's `B`-anchored cross-polar form lies in a `3150 * m`-dimensional separable span (pure-`B` wires have cross-polar rank `0`; individual `Aff · Pure_B` gates have rank `≤ 1` without cutting, though mixed terms like `a₀ b₀ b₁` may still contribute to `mixedCubicSpanDimOnB`; deg-3 gates with deg-`≤ 3` operands peel via quarter-weight dichotomy or Coset Dickson). |
| `[FLAGSHIP]` | `deg3_pureA_coset_dickson_peeling` | [Track30.lean:L1922](Track30.lean#L1922) | Symmetric `A`-anchored Coset Dickson peeling for `IsDeg3OrPureAPrepOn` paying at most `mixedCubicSpanDimOnA P V` cuts. |
| `[HEADLINE]` | `track30_pureB_prep_mc_f2mm` | [Track30.lean:L2350](Track30.lean#L2350) | **One-Sided Arbitrary-Degree Pure-`B` Preprocessing + `Aff · Pure_B` + Deg-3 `MM_n` Theorem:** For every `n : ℕ` and every `IsDeg3OrPureBPrep` circuit `C` computing `f2MM n`: **`f2MMTensorRank (n - Nat.sqrt (mixedCubicSpanDimB C.program)) ≤ 3150 * C.mcSize`** (uses one-sided `mixedCubicSpanDimB`). |
| `[HEADLINE]` | `track30_pureA_prep_mc_f2mm` | [Track30.lean:L2388](Track30.lean#L2388) | Symmetric one-sided `A`-anchored arbitrary-degree theorem: **`f2MMTensorRank (n - Nat.sqrt (mixedCubicSpanDimA C.program)) ≤ 3150 * C.mcSize`**. |
| `[HEADLINE]` | `track30_deg3_mc_f2mm_d_mix` | [Track30.lean:L2428](Track30.lean#L2428) | **Sharpened Degree-3 `MM_n` Theorem via `d_mix`:** For every `n : ℕ` and every arbitrary-depth **degree-`≤ 3`** (`IsDegLeProgram 3`) circuit `C` computing `f2MM n`: **`f2MMTensorRank (n - Nat.sqrt (d_mix C.program)) ≤ 3150 * C.mcSize`**, where `d_mix P := min (mixedCubicSpanDimB P) (mixedCubicSpanDimA P) ≤ cubicSpanDim P`. |
| `[FLAGSHIP]` | `track30_pureB_separation_exceeds_nsq` | [Track30.lean:L3198](Track30.lean#L3198) | **Explicit `≥ n²` Separation Circuit Family:** For every `n ≥ 2`, `pureBSeparationCircuit n` computes `f2MM n`, satisfies `IsDegLeProgram 3`, has `n * n ≤ cubicSpanDim` (causing total Track 23 collapse: `n - Nat.sqrt cubicSpanDim = 0`), while `d_mix = 0` — extracting full unreduced **`f2MMTensorRank n ≤ 3150 * C.mcSize`** with ZERO cut loss! (Its `n²` cyclic pure-`B` cubic preprocessing gates are unused by the outputs, showing `cubicSpanDim` is fooled by dead/pure-side cubic preprocessing whereas `d_mix` ignores it.) |

---

### Section 3 — Front A Rim Walls (`30A`, `30B`, `30C`)

| Tag | Lean Theorem Name | Location | What It Proves |
|---|---|---|---|
| `[WALL 30A]` | `wall30A_coupling_asymmetry_pureA` | [Track30.lean:L3272](Track30.lean#L3272) | Explicit pure-`A` cubic **`a₀ a₂ (a₁ + a₃)`** (`= a₀ * (a₁ a₂ + a₂ a₃)`) on `𝔽₂⁴ × 𝔽₂⁴` at `Λ = I`: has quarter-weight (`wt = 32/256 ≤ 64`) yet Lean-proved `B`-anchored coupled cross-polar rank **`≥ 6 > 2`** via an explicit `6×6` identity submatrix (Python-verified exact rank `= 6`), proving one cannot quotient out BOTH `Pure_A` and `Pure_B` simultaneously under coupled cuts. |
| `[WALL 30A]` | `wall30A_coupling_asymmetry_quadA_linB` | [Track30.lean:L3331](Track30.lean#L3331) | Explicit `(2, 1)` mixed cubic `(a₀ a₁ + a₂ a₃) b₀` on `𝔽₂⁴ × 𝔽₂⁴` at `Λ = I`: has quarter-weight (`wt = 48/256 ≤ 64`) yet Lean-proved `B`-anchored coupled cross-polar rank **`≥ 4 > 2`** via an explicit `4×4` identity submatrix (Python-verified exact rank `= 4`). |
| `[WALL 30B]` | `wall30B_product_subspace_uncoupled_cut` | [Track30.lean:L3438](Track30.lean#L3438) | For every `k : ℕ`, `g_k(a, b) = (a₀ + b₀) ∑_{i=1}^k a_i b_i` has quarter-weight (`4 * wt ≤ 2^{2k+2}`), collapses to `0` under 1 coupled cut (`a₀ + b₀ = 0`), yet **EVERY** single uncoupled `A`-hyperplane OR `B`-hyperplane leaves cross-polar rank **`≥ k - 1`** (so for any target rank `< k - 1`, e.g. `k ≥ 4` for target `≤ 2` or `k ≥ 3152` for target `≤ 3150`, at least 2 uncoupled cuts are required). |
| `[WALL 30C]` | `wall30C_linear_span_trap_affA_quadB` | [Track30.lean:L3644](Track30.lean#L3644) | For every `k : ℕ`, `h_k(a, b) = b₀ ∑_{i=1}^k a_i b_i ∈ Span(Aff_A · Quad_B)` has quarter-weight AND exact cross-polar separable rank **`= k`** (`≤ k` and `≥ k`), proving one cannot quotient out `Span(Aff_A · Quad_B)` globally even though each individual `Aff · Pure_B` gate has rank `≤ 1`. |

---

### Section 4 — Front B1: Asymmetric `(h_A, h_B)` Extraction, Wall 30D, Off-Diagonal (`5/4 n²`) & Direct Block-Orthogonal (`7/6 n²`) Diagonal Compression Beyond `h = n²`, & Degree-3 Matrix Squaring `f2MatSq`

| Tag | Lean Theorem Name | Location | What It Proves |
|---|---|---|---|
| `[ADVANCE]` | `asymmetric_rect_extraction_sharp` | [Track30.lean:L3828](Track30.lean#L3828) | Over **every** field `K`, for any `V ≤ Mat_n(K)²` with canonical split codimensions `(h_A, h_B)`, extracts exact `MM_{p, k, q}` whenever `∃ w ∈ [k..n]` with `h_A < (n - p + 1)(n - w + 1)` and `h_B < (n - q + 1)(w - k + 1)`. |
| `[ADVANCE]` | `asymmetric_square_extraction_sharp` | [Track30.lean:L3945](Track30.lean#L3945) | Over **every** field `K`, extracts exact square `MM_c` (`D = n - c + 1`) whenever `h_A / D + h_B / D < D` (strictly improving `h_A + h_B < D²` up to `h_A + h_B = D² + D - 2`). |
| `[ADVANCE]` | `asymmetric_square_exceeds_nsq_at_c1` | [Track30.lean:L3988](Track30.lean#L3988) | Explicit `c = 1` corollary: extracts `MM_1` whenever `h_A < n` and `h_B < n²` (total codimension up to `h_A + h_B = n² + n - 2 > n²` for `n ≥ 3`). |
| `[WALL 30D]` | `wall30D_balanced_product_annihilation` | [Track30.lean:L4014](Track30.lean#L4014) | **Balanced-Codimension Annihilation Wall:** Over **every** field `K` and every `r ≤ n`, `V = V_A × V_B` has exact codimensions `h_A = (n - r) n`, `h_B = r n`, `h_A + h_B = n²` (100% balanced `h_A = h_B = n² / 2` when `n = 2 m, r = m`) and satisfies **`A * B = 0` identically** — proving balancing `(h_A, h_B)` alone cannot guarantee positive extraction at `h = n²`. |
| `[COMPANION]` | `coupled_diagonal_extraction_beyond_nsq` | [Track30.lean:L4089](Track30.lean#L4089) | **Direct Block-Orthogonal Diagonal Compression (`7/6 n²`, All Fields `K`):** For ANY subspace `U ≤ Mat_n(K)` of codimension `≤ h₀` (diagonal embedding `W_diag = {(A, A) | A ∈ U}` of codimension `n² + codim U ≤ n² + h₀`, strictly `> n²` when `U` is proper), two-stage `P * T = 0` compression extracts exact **`MM_{n / 2 - Nat.sqrt (3 * h₀ / 2)}`** via `P * (Φ₁ X * Φ₂ Y + Φ₂ Y * Φ₁ X) * Q = X * Y`. Strictly positive **iff `3 * h₀ < 2 * (n / 2)^2`** (e.g. odd `n = 5, h₀ = 3` gives `c = 0`; asymptotic rate `1/6`, diagonal codim up to `(7/6) n²`). |
| `[HEADLINE]` | `offdiag_diagonal_extraction_beyond_nsq` | [Track30.lean:L4347](Track30.lean#L4347) | **Sharp Off-Diagonal Squaring Compression (`5/4 n²`, All Fields `K`):** Pulling `U ≤ Mat_n(K)` (`codim U ≤ h₀`) back along the standard off-diagonal embedding `J(A, B) = [[0, A], [B, 0]]` (`m = n / 2`, zero-padded for odd `n`) and applying `Track23.polarized_sharp_square_extraction` extracts exact **`MM_{n / 2 - Nat.sqrt h₀}`** via `P * (Φ₁ X * Φ₂ Y + Φ₂ Y * Φ₁ X) * Q = X * Y` with `Φ₁ X, Φ₂ Y ∈ U`. Strictly positive **iff `h₀ < (n / 2)^2`** (asymptotic rate `1/4`, total diagonal codimension `n² + codim U` up to `(5/4) n²`). |
| `[WALL 30D]` | `wall30D_diagonal_nilpotent_annihilation` | [Track30.lean:L4469](Track30.lean#L4469) | **Diagonal Nilpotent Wall:** Over **every** field `K` and every `n : ℕ`, the upper-right strictly nilpotent block `U_nil ≤ Mat_n(K)` has exact codimension `n² - (n / 2) * (n - n / 2)` (`⌈3 n² / 4⌉`, total diagonal codim `≈ (7/4) n²`) and satisfies `A₁ * A₂ = 0` and `A₁ * A₂ + A₂ * A₁ = 0` identically. |
| `[HEADLINE]` | `track30_deg3_matsq_sharp_quarter_nsq` | [Track30.lean:L4672](Track30.lean#L4672) | **Arbitrary-Depth Degree-3 Matrix Squaring (`A ↦ A²`) Bound (`5/4 n²`):** For every `n : ℕ` and every arbitrary-depth degree-3 circuit `C : MCCircuit (n * n) (n * n)` computing `f2MatSq n`: **`f2MMTensorRank (n / 2 - Nat.sqrt (cubicSpanDim C.program)) ≤ 3150 * C.mcSize`** (strictly positive iff `cubicSpanDim < (n / 2)^2`; asymptotic threshold `1/4`). |
| `[COMPANION]` | `track30_deg3_matsq_beyond_nsq` | [Track30.lean:L4685](Track30.lean#L4685) | Companion degree-3 `f2MatSq n` bound via direct `P * T = 0` block-orthogonal compression: **`f2MMTensorRank (n / 2 - Nat.sqrt (3 * cubicSpanDim C.program / 2)) ≤ 3150 * C.mcSize`** (strictly positive iff `3 * cubicSpanDim < 2 * (n / 2)^2`; asymptotic threshold `1/6`). |

---

### Section 5 — Front B2: Tight Rank-`r` Affine Degree-4 Peeling (`d₂ + (r - 1) · d₃`) & Degree-4 Quarter-Weight Wall (`30E`)

| Tag | Lean Theorem Name | Location | What It Proves |
|---|---|---|---|
| `[FLAGSHIP]` | `radical_free_quad_affine_const_codim_le` | [Track30.lean:L5135](Track30.lean#L5135) | **Radical-Free Affine Quadratic Collapse (Arf 0 & Arf 1):** Every radical-free quadratic `f : E → 𝔽₂` (whose linear part vanishes on `ker B_f`) of symplectic half-rank `≤ r` becomes constant on an **affine** subspace `I + s` of codimension **`≤ r`** (curing the Arf-1 obstruction `u v + u + v` and saving 1 full cut over linear codimension `r + 1`). |
| `[FLAGSHIP]` | `tight_symp_half_rank_affine_collapse` | [Track30.lean:L5282](Track30.lean#L5282) | **Affine Restriction Invariance of `HasTightSympHalfRankLe r` (`r ≥ 1`):** Under ANY affine restriction `V + s₀`, either the restricted alternating rank drops to `≤ 2(r - 1)` (by `alternating_finrank_range_even`) so linear collapse takes `≤ r` cuts, OR the rank stays `2 r` so `ker(B\|_V) ⊆ ker B` preserves radical-freeness and affine collapse takes `≤ r` cuts. |
| `[HEADLINE]` | `track30_tight_rank_bounded_deg4_beyond_track23` | [Track30.lean:L5624](Track30.lean#L5624) | **Tight Radical-Free Rank-`r` Degree-4 / Higher-Degree Peeling:** For every `n : ℕ`, `1 ≤ r`, and every unbounded-degree `IsTightRankBoundedAbove3 r` circuit `C` computing `f2MM n`: **`f2MMTensorRank (n - Nat.sqrt (degQuotDim C.program 2 + (r - 1) * degQuotDim C.program 3)) ≤ 3150 * C.mcSize`**. On this radical-free factor class, the budget sharpens Track 23 (`d₂ + r d₃`, which admits a broader non-radical-free factor class; budgets coincide at `d₃ = 0`) and Track 12 (`2 d₂ + (r - 1) d₃`, which has rank multiplier `2` vs `3150`). |
| `[HEADLINE]` | `track30_rank2_quad_factor_deg4_zero_d3_penalty` | [Track30.lean:L5668](Track30.lean#L5668) | **Zero-`d₃`-Penalty Corollary (`r = 1`):** When every wire above degree 3 factors with an affine or radical-free rank-2 quadratic factor (`ℓ₁ ℓ₂ + c` or `ℓ₁ ℓ₂ + ℓ₁ + ℓ₂ + c`, excluding non-radical-free quadratics such as `x y + x z + y z` and `x y + z`), **`f2MMTensorRank (n - Nat.sqrt (degQuotDim C.program 2)) ≤ 3150 * C.mcSize`** (ZERO `d₃` penalty!). |
| `[WALL 30E]` | `wall30E_deg4_quarter_weight_dichotomy` | [Track30.lean:L5771](Track30.lean#L5771) | **Exact Degree-4 Quarter-Weight Dichotomy Wall:** For every `k : ℕ`, `f_k((a,b),(c,d)) = (a · b)(c · d)` on `4 k` variables has `IsDegLe 4`, strictly sub-quarter weight `4 * wtZ2 f_k < 2^(4k)`, resists **EVERY** affine subspace `W + s` of codimension `< k` from dropping to `IsDegLe 3`, AND has two-argument `polarForm` separable rank **`≥ k * k`** (proving Track 23's `RM(3)` quarter-weight dichotomy has NO degree-4 analogue). |

---

## 2. Honest Scope, Walls, & Literature Attribution

1. **Unconditional Lean Theorems vs Conditional Asymptotic Corollaries:**
   - Every theorem in `Track30.lean` is **100% unconditional** over Lean's standard logic (`[propext, Classical.choice, Quot.sound]`).
   - Combining `track30_deg3_mc_f2mm_d_mix`, `track30_pureB_prep_mc_f2mm`, `track30_tight_rank_bounded_deg4_beyond_track23`, or `track30_deg3_matsq_sharp_quarter_nsq` with any external tensor-rank lower bound $R_{\mathbb{F}_2}(\mathrm{MM}_c) = \omega(m)$ at $c = \Omega(n)$ (e.g., $R_{\mathbb{F}_2}(\mathrm{MM}_c) \ge c^{9/4}$ for $m = o(n^{9/4})$) lifts Track 23's `liminf t / n² ≥ 1` ceiling to **`liminf d_mix / n² ≥ 1`** (allowing unbounded arbitrary-degree single-sided preprocessing `Pure_B` or `Pure_A` at zero cut cost for the corresponding one-sided theorems), **`liminf (d₂ + (r - 1) d₃) / n² ≥ 1`** (zero `d₃` penalty at `r = 1`), and **`liminf cubicSpanDim(f2MatSq) / n² ≥ 1/4`** for arbitrary-depth degree-3 matrix-squaring circuits (upgraded from `1/6`).
2. **Exact Honest Rim-Sealing (What Does NOT Work):**
   - **No two-sided pure quotient under coupled cuts (`Wall 30A`):** Under `B`-anchored coupled splits `Λ ≠ 0`, pure-`A` `a₀ a₂ (a₁ + a₃)` (Lean `rk ≥ 6`, Python exact `= 6`) and `(a₀ a₁ + a₂ a₃) b₀` (Lean `rk ≥ 4`, Python exact `= 4`) fail `rk ≤ 2`. Thus `d_mix = min(mixedCubicSpanDimB, mixedCubicSpanDimA)` (choosing ONE side) is structurally optimal for coupled cuts.
   - **No uncoupled product-subspace shortcut (`Wall 30B`):** Forcing `Λ = 0` fails on `(a₀ + b₀) ∑_{i=1}^k a_i b_i` (every single uncoupled hyperplane leaves cross-polar rank `≥ k - 1`, forcing `≥ 2` uncoupled cuts whenever the target rank is `< k - 1`, e.g., `k ≥ 4` for rank `≤ 2` or `k ≥ 3152` for rank `≤ 3150`).
   - **No global `Span(Aff_A · Quad_B)` quotient (`Wall 30C`):** Although every individual `Aff · Pure_B` gate has cross-polar rank `≤ 1` (while mixed terms like `a₀ b₀ b₁` may still enter `mixedCubicSpanDimB`), their linear span contains `b₀ ∑_{i=1}^k a_i b_i` of quarter-weight and exact cross-polar rank `k`.
   - **Wall 30D honest scope (Balanced subspaces & diagonal nilpotent wall):** `wall30D_balanced_product_annihilation` proves that balanced split codimensions `(h_A, h_B) = (n²/2, n²/2)` do not guarantee positive extraction at `h = n²` (`A * B = 0` identically). Note two exact subtleties: (i) asymmetric extraction (`asymmetric_square_exceeds_nsq_at_c1`) *does* admit uncoupled product subspaces beyond `n²` (up to `h_A + h_B = n² + n - 2` at `c = 1`); and (ii) for `wall30D_diagonal_nilpotent_annihilation`, in characteristic `2` adjoining the identity matrix `I_n` to the strictly upper-right nilpotent block `U_nil` increases dimension by `1` (reducing codimension by `1`, to `n² - ⌊n/2⌋ ⌈n/2⌉ - 1`) while still satisfying `A₁ A₂ + A₂ A₁ = 0` identically (since `I_n` commutes with all matrices and `2 = 0`, though `A₁ A₂` is no longer identically zero).
   - **Radical-free scope (`Front B2`):** `HasTightSympHalfRankLe r` requires radical-freeness at the top half-rank `r` (linear part vanishes on `ker B_q`); it covers both `Arf = 0` and `Arf = 1` nondegenerate/radical-free classes, but does NOT include non-radical-free homogeneous quadratics such as `x y + x z + y z` (radical `(1,1,1)` with `q = 1`) or arbitrary rank-2 quadratics such as `x y + z`.
   - **No `RM(4)` quarter-weight dichotomy (`Wall 30E`):** Unlike `RM(3)`, sub-quarter-weight degree-4 products `(a · b)(c · d)` resist `< k` affine cuts AND have `polarForm` rank `≥ k²`, so unstructured high-rank `q₁ · q₂` degree-4 gates require an approach beyond quarter-weight polar-form rank.
3. **Literature & Prior-Track Attribution:**
   - **Four-fiber & degree-quotient foundations (`Track23.lean`):** Distinguishes Yuki Obuchi's four-fiber quarter-weight argument (`ObuchiYuki/quadratic-mc-gap`) from Yu Yoshimuta's high-part / degree-quotient invariant research note (`my-name-is-yu/math`).
   - **Quadratic forms over `𝔽₂`:** Classical Dickson normal form (Dickson 1901; Carlet) and Arf invariant classification (Arf 1941; Conrad) provide the algebraic backdrop; Track 30 proves the radical-free affine collapse, affine restriction-invariance of `HasTightSympHalfRankLe r`, and potential-peeling circuit application directly from scratch.
   - **Bilinear compression & squaring reduction:** Distinguishes Wigderson–Zuiddam Thm 11.12 (which uses a large-field hypothesis) from Track 19's arbitrary-field theorem and `Track23.polarized_sharp_square_extraction`; `offdiag_diagonal_extraction_beyond_nsq` combines the classical off-diagonal matrix-squaring embedding `J(A, B) = [[0, A], [B, 0]]` with `Track23.polarized_sharp_square_extraction`, alongside Track 30's direct `P * T = 0` block-orthogonal compression.
   - **Degree-4 wall (`Wall 30E`):** Builds on the affine degree-resistance phenomenon already formalized in Track 12 (`Track12.lean:3495`), adding the strictly sub-quarter weight proof and the `≥ k²` two-argument `polarForm` separable-rank lower bound.
   - **New in `Track30.lean`:** Coset Dickson cross-polar rank theorem & one-sided `d_mix` peeling, explicit `≥ n²` pure-`B` separation circuit, asymmetric `(h_A, h_B)` refinement, off-diagonal (`5/4 n²`) & direct (`7/6 n²`) diagonal compression for `f2MatSq`, tight radical-free affine degree-4 peeling, and all five rim walls `30A`–`30E`.

---

## 3. Verbatim `#print axioms` Verification Output (All 36 Public Theorems)

Independently verified via guarded `lake env lean --stdin` on core 7 (exit code `0`; all 36 public `lemma`s were also audited in the same run — 72/72 public declarations strictly `[propext, Classical.choice, Quot.sound]`):

```text
'RhoFloor.Frontier.Track30.coset_dickson_cross_polar_rank_le_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track30.polarized_rank_nullity_split_A' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track30.coset_dickson_coupled_B' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track30.coset_dickson_coupled_A' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track30.pureB_cross_polar_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track30.pureA_cross_polar_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track30.aff_mul_pureB_cross_polar_rank_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track30.aff_mul_pureA_cross_polar_rank_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track30.cross_polar_rect_tensor_rank_le_B' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track30.cross_polar_rect_tensor_rank_le_A' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track30.separable_polarForm_affine_tensor_rank_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track30.polarized_sharp_square_extraction_A' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track30.deg3_pureB_coset_dickson_peeling' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track30.deg3_pureA_coset_dickson_peeling' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track30.track30_pureB_prep_mc_f2mm' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track30.track30_pureA_prep_mc_f2mm' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track30.track30_deg3_mc_f2mm_d_mix' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track30.track30_pureB_separation_exceeds_nsq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track30.wall30A_coupling_asymmetry_pureA' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track30.wall30A_coupling_asymmetry_quadA_linB' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track30.wall30B_product_subspace_uncoupled_cut' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track30.wall30C_linear_span_trap_affA_quadB' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track30.asymmetric_rect_extraction_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track30.asymmetric_square_extraction_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track30.asymmetric_square_exceeds_nsq_at_c1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track30.wall30D_balanced_product_annihilation' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track30.coupled_diagonal_extraction_beyond_nsq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track30.offdiag_diagonal_extraction_beyond_nsq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track30.wall30D_diagonal_nilpotent_annihilation' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track30.track30_deg3_matsq_sharp_quarter_nsq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track30.track30_deg3_matsq_beyond_nsq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track30.radical_free_quad_affine_const_codim_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track30.tight_symp_half_rank_affine_collapse' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track30.track30_tight_rank_bounded_deg4_beyond_track23' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track30.track30_rank2_quad_factor_deg4_zero_d3_penalty' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track30.wall30E_deg4_quarter_weight_dichotomy' depends on axioms: [propext, Classical.choice, Quot.sound]
```
