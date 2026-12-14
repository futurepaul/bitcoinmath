# Track 30 Lean 4 Formalization Status (Coset Dickson One-Sided Preprocessing `d_mix`, Coupled Diagonal Compression Beyond `h = n²` & `f2MatSq`, Tight Rank-`r` Affine Degree-4 Peeling `d₂ + (r - 1) · d₃`, & Exact Rim Walls `30A`–`30E`)

**Formalization file:** [`RhoFloor/Frontier/Track30.lean`](file:///home/futurepaul/dev/bitcoinmath-wt-track30/rhofloor/RhoFloor/Frontier/Track30.lean) (`5,817` lines, `78` proved declarations: `34` public `theorem`s, `36` public `lemma`s, `8` private helper `lemma`s, plus `28` definitions/abbreviations)

**Verification command & result:**
```bash
cd /home/futurepaul/dev/bitcoinmath-wt-track30/rhofloor && \
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 \
  taskset -c 4 env LEAN_NUM_THREADS=1 lake build --wfail RhoFloor.Frontier.Track30
# Exit code: 0 (Build completed successfully (6373 jobs); ZERO errors, ZERO warnings)
```

**Integrity audit:**
- **Imports (Zero-Shard Import Rule):** Strictly `Mathlib.*` (`Mathlib.Algebra.Field.ZMod`, `Mathlib.LinearAlgebra.Matrix.ToLin`, `Mathlib.LinearAlgebra.Matrix.Determinant.Basic`, `Mathlib.LinearAlgebra.Matrix.DotProduct`, `Mathlib.LinearAlgebra.Dimension.Finrank`, `Mathlib.LinearAlgebra.Dual.Lemmas`, `Mathlib.Data.Fintype.Card`, `Mathlib.Tactic`) and `RhoFloor.Frontier.Track23` (which itself is 100% pure Mathlib4). Zero Era-1/2 shards; zero other `RhoFloor.*` imports.
- **Forbidden token scan (case-insensitive, including comments/docstrings):** `grep -inE 'sorry|admit|axiom|native_decide|unsafe|implemented_by|@\[extern|maxHeartbeats' RhoFloor/Frontier/Track30.lean` → **0 matches**.
- **`set_option`:** Strictly `set_option autoImplicit false` (L81) and `set_option relaxedAutoImplicit false` (L82); **zero** heartbeat or linter overrides.
- **Axiom dependencies:** All **34/34** public `theorem`s and all **36/36** public `lemma`s (70/70 public declarations) were independently audited via `#print axioms` through `lake env lean --stdin`; every single declaration depends strictly on `[propext, Classical.choice, Quot.sound]`.
- **Python verification:** [`sketches/frontier_tracks/track30_mm_beyond_codim_n2/verify_track30.py`](file:///home/futurepaul/dev/bitcoinmath-wt-track30/rhofloor/sketches/frontier_tracks/track30_mm_beyond_codim_n2/verify_track30.py) passed all 6 verification suites under `taskset -c 4 python3 -W error -B` with exit code `0` and zero warnings.

---

## 1. Master Index of All 34 Public Theorems

### Section 1 — Coset Dickson Cross-Polar Rank Theorem & Affine-Shifted Cross-Polar Bridges

| Tag | Lean Theorem Name | Location | What It Proves |
|---|---|---|---|
| `[FLAGSHIP]` | `coset_dickson_cross_polar_rank_le_two` | [Track30.lean:L169](file:///home/futurepaul/dev/bitcoinmath-wt-track30/rhofloor/RhoFloor/Frontier/Track30.lean#L169) | On ANY direct product `E₁ × E₂` of finite-dimensional `𝔽₂`-spaces, if `f(x, y) = g(x, y) + h(y)` with `IsDegLe 2 g`, **arbitrary-degree** `h : E₂ → 𝔽₂`, and quarter-weight `4 * wtZ2 f ≤ 2^(d₁ + d₂)`, then the cross-polar form `polarForm f (x, 0) (0, y)` has `𝔽₂` bilinear rank **`≤ 2`** with **ZERO cuts** (Walsh-spectrum proof via `r + rk(ψ) ≤ 1 ⇒ rk(φ) ≤ 2r + rk(ψ) ≤ 2`). |
| `[INFRA]` | `polarized_rank_nullity_split_A` | [Track30.lean:L458](file:///home/futurepaul/dev/bitcoinmath-wt-track30/rhofloor/RhoFloor/Frontier/Track30.lean#L458) | Symmetric `A`-anchored rank-nullity split over every field `K`: splits any `V ≤ Mat_n(K)²` into `(V_A, V_B, Λ_A)` with `finrank V_A + finrank V_B = finrank V`, `∀ B ∈ V_B, (0, B) ∈ V`, and `∀ A ∈ V_A, (A, Λ_A A) ∈ V`. |
| `[ADVANCE]` | `coset_dickson_coupled_B` | [Track30.lean:L524](file:///home/futurepaul/dev/bitcoinmath-wt-track30/rhofloor/RhoFloor/Frontier/Track30.lean#L524) | Coupled `B`-anchored Coset Dickson theorem: on ANY `V ≤ 𝔽₂^{2n²}` with arbitrary coupled split `p₁(A₁) = (A₁, 0)`, `p₂(B₂) = (Λ B₂, B₂)` (`Λ ≠ 0` allowed!), every quarter-weight `f = g + h(B)` (`IsDegLe 2 g`, arbitrary-degree pure-`B` `h`) has cross-polar rank `≤ 2` with zero cuts. |
| `[ADVANCE]` | `coset_dickson_coupled_A` | [Track30.lean:L616](file:///home/futurepaul/dev/bitcoinmath-wt-track30/rhofloor/RhoFloor/Frontier/Track30.lean#L616) | Symmetric `A`-anchored coupled Coset Dickson theorem for `f = g + h(A)` (`IsDegLe 2 g`, arbitrary-degree pure-`A` `h`) under `p₁(A₁) = (A₁, Λ_A A₁)`, `p₂(B₂) = (0, B₂)`. |
| `[ADVANCE]` | `pureB_cross_polar_zero` | [Track30.lean:L708](file:///home/futurepaul/dev/bitcoinmath-wt-track30/rhofloor/RhoFloor/Frontier/Track30.lean#L708) | Any arbitrary-degree pure-`B` function on `V` has identically `0` cross-polar form under arbitrary `B`-anchored coupled splits (`Λ ≠ 0`). |
| `[ADVANCE]` | `pureA_cross_polar_zero` | [Track30.lean:L728](file:///home/futurepaul/dev/bitcoinmath-wt-track30/rhofloor/RhoFloor/Frontier/Track30.lean#L728) | Symmetric `A`-anchored version: any arbitrary-degree pure-`A` function has identically `0` cross-polar form. |
| `[ADVANCE]` | `aff_mul_pureB_cross_polar_rank_le_one` | [Track30.lean:L751](file:///home/futurepaul/dev/bitcoinmath-wt-track30/rhofloor/RhoFloor/Frontier/Track30.lean#L751) | Any single `Aff(A, B) · Pure_B(B)` gate (with **arbitrary-degree** `Pure_B`) has cross-polar separable rank **`≤ 1`** with ZERO cuts under arbitrary `B`-anchored coupled splits (`Λ ≠ 0`). |
| `[ADVANCE]` | `aff_mul_pureA_cross_polar_rank_le_one` | [Track30.lean:L783](file:///home/futurepaul/dev/bitcoinmath-wt-track30/rhofloor/RhoFloor/Frontier/Track30.lean#L783) | Symmetric `A`-anchored version: any single `Aff(A, B) · Pure_A(A)` gate has cross-polar separable rank `≤ 1` with zero cuts. |
| `[INFRA]` | `cross_polar_rect_tensor_rank_le_B` | [Track30.lean:L820](file:///home/futurepaul/dev/bitcoinmath-wt-track30/rhofloor/RhoFloor/Frontier/Track30.lean#L820) | Affine-shifted `B`-anchored cross-polar rectangular tensor-rank bridge: if on `V + s` every wire's cross-polar form along `(p₁(ΦA X), p₂(ΦB Y))` lies in an `R`-dimensional separable span, then `mmRectTensorRank (ZMod 2) p k q ≤ R` (affine shift `s` cancels identically in `polarForm`). |
| `[INFRA]` | `cross_polar_rect_tensor_rank_le_A` | [Track30.lean:L966](file:///home/futurepaul/dev/bitcoinmath-wt-track30/rhofloor/RhoFloor/Frontier/Track30.lean#L966) | Symmetric `A`-anchored affine-shifted cross-polar rectangular tensor-rank bridge. |
| `[INFRA]` | `separable_polarForm_affine_tensor_rank_le` | [Track30.lean:L1111](file:///home/futurepaul/dev/bitcoinmath-wt-track30/rhofloor/RhoFloor/Frontier/Track30.lean#L1111) | Affine-shifted universal bi-polar square tensor-rank bridge: `codim V ≤ h` and `R`-dimensional separable `polarForm` span on `V + s` imply `f2MMTensorRank (n - Nat.sqrt h) ≤ R`. |
| `[INFRA]` | `polarized_sharp_square_extraction_A` | [Track30.lean:L1145](file:///home/futurepaul/dev/bitcoinmath-wt-track30/rhofloor/RhoFloor/Frontier/Track30.lean#L1145) | Symmetric `A`-anchored pointwise-sharp square extraction `c = n - Nat.sqrt h` over every field `K`. |

---

### Section 2 — Front A: End-to-End `d_mix` Sharpening & Explicit `≥ n²` Pure-`B` Separation Circuit

| Tag | Lean Theorem Name | Location | What It Proves |
|---|---|---|---|
| `[FLAGSHIP]` | `deg3_pureB_coset_dickson_peeling` | [Track30.lean:L1594](file:///home/futurepaul/dev/bitcoinmath-wt-track30/rhofloor/RhoFloor/Frontier/Track30.lean#L1594) | Coset Dickson peeling for `IsDeg3OrPureBPrepOn`: finds `W ≤ V` with `finrank V - finrank W ≤ mixedCubicSpanDimOnB P V` such that every wire's `B`-anchored cross-polar form lies in a `3150 * m`-dimensional separable span (pure-`B` wires cost 0 cuts; `Aff · Pure_B` gates cost 0 cuts; deg-3 wires cost ≤ 1 cut per mixed quotient dimension). |
| `[FLAGSHIP]` | `deg3_pureA_coset_dickson_peeling` | [Track30.lean:L1936](file:///home/futurepaul/dev/bitcoinmath-wt-track30/rhofloor/RhoFloor/Frontier/Track30.lean#L1936) | Symmetric `A`-anchored Coset Dickson peeling for `IsDeg3OrPureAPrepOn` paying at most `mixedCubicSpanDimOnA P V` cuts. |
| `[HEADLINE]` | `track30_pureB_prep_mc_f2mm` | [Track30.lean:L2363](file:///home/futurepaul/dev/bitcoinmath-wt-track30/rhofloor/RhoFloor/Frontier/Track30.lean#L2363) | **Arbitrary-Degree Pure-`B` Preprocessing + `Aff · Pure_B` + Deg-3 `MM_n` Theorem:** For every `n : ℕ` and every `IsDeg3OrPureBPrep` circuit `C` computing `f2MM n`: **`f2MMTensorRank (n - Nat.sqrt (mixedCubicSpanDimB C.program)) ≤ 3150 * C.mcSize`**. |
| `[HEADLINE]` | `track30_pureA_prep_mc_f2mm` | [Track30.lean:L2401](file:///home/futurepaul/dev/bitcoinmath-wt-track30/rhofloor/RhoFloor/Frontier/Track30.lean#L2401) | Symmetric `A`-anchored theorem: **`f2MMTensorRank (n - Nat.sqrt (mixedCubicSpanDimA C.program)) ≤ 3150 * C.mcSize`**. |
| `[HEADLINE]` | `track30_deg3_mc_f2mm_d_mix` | [Track30.lean:L2441](file:///home/futurepaul/dev/bitcoinmath-wt-track30/rhofloor/RhoFloor/Frontier/Track30.lean#L2441) | **Sharpened Degree-3 `MM_n` Theorem via `d_mix`:** For every `n : ℕ` and every arbitrary-depth degree-3 circuit `C` computing `f2MM n`: **`f2MMTensorRank (n - Nat.sqrt (d_mix C.program)) ≤ 3150 * C.mcSize`**, where `d_mix P := min (mixedCubicSpanDimB P) (mixedCubicSpanDimA P) ≤ cubicSpanDim P`. |
| `[FLAGSHIP]` | `track30_pureB_separation_exceeds_nsq` | [Track30.lean:L3210](file:///home/futurepaul/dev/bitcoinmath-wt-track30/rhofloor/RhoFloor/Frontier/Track30.lean#L3210) | **Explicit `≥ n²` Separation Circuit Family:** For every `n ≥ 2`, `pureBSeparationCircuit n` computes `f2MM n`, satisfies `IsDegLeProgram 3`, has `n * n ≤ cubicSpanDim` (causing total Track 23 collapse: `n - Nat.sqrt cubicSpanDim = 0`), while `d_mix = 0` — extracting full unreduced **`f2MMTensorRank n ≤ 3150 * C.mcSize`** with ZERO cut loss! |

---

### Section 3 — Front A Rim Walls (`30A`, `30B`, `30C`)

| Tag | Lean Theorem Name | Location | What It Proves |
|---|---|---|---|
| `[WALL 30A]` | `wall30A_coupling_asymmetry_pureA` | [Track30.lean:L3284](file:///home/futurepaul/dev/bitcoinmath-wt-track30/rhofloor/RhoFloor/Frontier/Track30.lean#L3284) | Explicit pure-`A` cubic `a₀ a₁ a₂` on `𝔽₂⁴ × 𝔽₂⁴` at `Λ = I`: has quarter-weight (`wt = 32/256 ≤ 64`) yet `B`-anchored coupled cross-polar rank **`≥ 6 > 2`** (proving one cannot quotient out BOTH `Pure_A` and `Pure_B` simultaneously under coupled cuts). |
| `[WALL 30A]` | `wall30A_coupling_asymmetry_quadA_linB` | [Track30.lean:L3343](file:///home/futurepaul/dev/bitcoinmath-wt-track30/rhofloor/RhoFloor/Frontier/Track30.lean#L3343) | Explicit `(2, 1)` mixed cubic `(a₀ a₁ + a₂ a₃) b₀` on `𝔽₂⁴ × 𝔽₂⁴` at `Λ = I`: has quarter-weight (`wt = 48/256 ≤ 64`) yet `B`-anchored coupled cross-polar rank **`≥ 4 > 2`**. |
| `[WALL 30B]` | `wall30B_product_subspace_uncoupled_cut` | [Track30.lean:L3450](file:///home/futurepaul/dev/bitcoinmath-wt-track30/rhofloor/RhoFloor/Frontier/Track30.lean#L3450) | For every `k : ℕ`, `g_k(a, b) = (a₀ + b₀) ∑_{i=1}^k a_i b_i` has strictly sub-quarter weight, collapses to `0` under 1 coupled cut (`a₀ + b₀ = 0`), yet **EVERY** single uncoupled `A`-hyperplane OR `B`-hyperplane leaves cross-polar rank **`≥ k - 1`** (forcing 2 uncoupled cuts and showing why `Λ ≠ 0` coupling is indispensable). |
| `[WALL 30C]` | `wall30C_linear_span_trap_affA_quadB` | [Track30.lean:L3656](file:///home/futurepaul/dev/bitcoinmath-wt-track30/rhofloor/RhoFloor/Frontier/Track30.lean#L3656) | For every `k : ℕ`, `h_k(a, b) = b₀ ∑_{i=1}^k a_i b_i ∈ Span(Aff_A · Quad_B)` has quarter-weight AND exact cross-polar separable rank **`= k`** (`≤ k` and `≥ k`), proving one cannot quotient out `Span(Aff_A · Quad_B)` globally even though each individual `Aff · Pure_B` gate has rank `≤ 1`. |

---

### Section 4 — Front B1: Asymmetric `(h_A, h_B)` Extraction, Wall 30D, Coupled Diagonal Compression Beyond `h = n²` (`(7/6) n²`), & Degree-3 Matrix Squaring `f2MatSq`

| Tag | Lean Theorem Name | Location | What It Proves |
|---|---|---|---|
| `[ADVANCE]` | `asymmetric_rect_extraction_sharp` | [Track30.lean:L3834](file:///home/futurepaul/dev/bitcoinmath-wt-track30/rhofloor/RhoFloor/Frontier/Track30.lean#L3834) | Over **every** field `K`, for any `V ≤ Mat_n(K)²` with canonical split codimensions `(h_A, h_B)`, extracts exact `MM_{p, k, q}` whenever `∃ w ∈ [k..n]` with `h_A < (n - p + 1)(n - w + 1)` and `h_B < (n - q + 1)(w - k + 1)`. |
| `[ADVANCE]` | `asymmetric_square_extraction_sharp` | [Track30.lean:L3951](file:///home/futurepaul/dev/bitcoinmath-wt-track30/rhofloor/RhoFloor/Frontier/Track30.lean#L3951) | Over **every** field `K`, extracts exact square `MM_c` (`D = n - c + 1`) whenever `h_A / D + h_B / D < D` (strictly improving `h_A + h_B < D²` up to `h_A + h_B = D² + D - 2`). |
| `[ADVANCE]` | `asymmetric_square_exceeds_nsq_at_c1` | [Track30.lean:L3994](file:///home/futurepaul/dev/bitcoinmath-wt-track30/rhofloor/RhoFloor/Frontier/Track30.lean#L3994) | Explicit `c = 1` corollary: extracts `MM_1` whenever `h_A < n` and `h_B < n²` (total codimension up to `h_A + h_B = n² + n - 2 > n²` for `n ≥ 3`). |
| `[WALL 30D]` | `wall30D_balanced_product_annihilation` | [Track30.lean:L4020](file:///home/futurepaul/dev/bitcoinmath-wt-track30/rhofloor/RhoFloor/Frontier/Track30.lean#L4020) | **Balanced-Codimension Annihilation Wall:** Over **every** field `K` and every `r ≤ n`, `V = V_A × V_B` has exact codimensions `h_A = (n - r) n`, `h_B = r n`, `h_A + h_B = n²` (100% balanced `h_A = h_B = n² / 2` when `n = 2 m, r = m`) and satisfies **`A * B = 0` identically** — proving balancing `(h_A, h_B)` alone cannot break `h = n²`. |
| `[HEADLINE]` | `coupled_diagonal_extraction_beyond_nsq` | [Track30.lean:L4093](file:///home/futurepaul/dev/bitcoinmath-wt-track30/rhofloor/RhoFloor/Frontier/Track30.lean#L4093) | **Coupled Diagonal Breakthrough Past `h = n²` (All Fields `K`):** For ANY subspace `U ≤ Mat_n(K)` of codimension `≤ h₀` (diagonal embedding `W_diag = {(A, A) | A ∈ U}` of total codimension `n² + h₀ > n²`), two-stage block-orthogonal compression (`P * T = 0`) extracts exact **`MM_{n / 2 - Nat.sqrt (3 * h₀ / 2)}`** via `P * (Φ₁ X * Φ₂ Y + Φ₂ Y * Φ₁ X) * Q = X * Y` — remaining strictly positive all the way to `h₀ < n² / 6` (total codimension **`h < (7/6) n²`**)! |
| `[WALL 30D]` | `wall30D_diagonal_nilpotent_annihilation` | [Track30.lean:L4347](file:///home/futurepaul/dev/bitcoinmath-wt-track30/rhofloor/RhoFloor/Frontier/Track30.lean#L4347) | **Diagonal Nilpotent Wall:** Over **every** field `K` and every `n : ℕ`, the upper-right strictly nilpotent block `U_nil ≤ Mat_n(K)` has exact codimension `n² - (n / 2) * (n - n / 2)` (`⌈3 n² / 4⌉`, total codim `≈ (7/4) n²`) and satisfies `A₁ * A₂ = 0` and `A₁ * A₂ + A₂ * A₁ = 0` identically. |
| `[HEADLINE]` | `track30_deg3_matsq_beyond_nsq` | [Track30.lean:L4409](file:///home/futurepaul/dev/bitcoinmath-wt-track30/rhofloor/RhoFloor/Frontier/Track30.lean#L4409) | **First Unconditional Arbitrary-Depth Degree-3 Matrix Squaring (`A ↦ A²`) Lower Bound:** For every `n : ℕ` and every arbitrary-depth degree-3 circuit `C : MCCircuit (n * n) (n * n)` computing `f2MatSq n`: **`f2MMTensorRank (n / 2 - Nat.sqrt (3 * cubicSpanDim C.program / 2)) ≤ 3150 * C.mcSize`** (positive up to `cubicSpanDim < n² / 6`). |

---

### Section 5 — Front B2: Tight Rank-`r` Affine Degree-4 Peeling (`d₂ + (r - 1) · d₃`) & Degree-4 Quarter-Weight Wall (`30E`)

| Tag | Lean Theorem Name | Location | What It Proves |
|---|---|---|---|
| `[FLAGSHIP]` | `radical_free_quad_affine_const_codim_le` | [Track30.lean:L4982](file:///home/futurepaul/dev/bitcoinmath-wt-track30/rhofloor/RhoFloor/Frontier/Track30.lean#L4982) | **Radical-Free Affine Quadratic Collapse (Arf 0 & Arf 1):** Every radical-free quadratic `f : E → 𝔽₂` of symplectic half-rank `≤ r` becomes constant on an **affine** subspace `I + s` of codimension **`≤ r`** (curing the Arf-1 obstruction `u v + u + v` and saving 1 full cut over Track 23's linear codimension `r + 1`). |
| `[FLAGSHIP]` | `tight_symp_half_rank_affine_collapse` | [Track30.lean:L5129](file:///home/futurepaul/dev/bitcoinmath-wt-track30/rhofloor/RhoFloor/Frontier/Track30.lean#L5129) | **Affine Restriction Invariance of `HasTightSympHalfRankLe r` (`r ≥ 1`):** Under ANY affine restriction `V + s₀`, either the restricted alternating rank drops to `≤ 2(r - 1)` (by `alternating_finrank_range_even`) so linear collapse takes `≤ r` cuts, OR the rank stays `2 r` so `ker(B\|_V) ⊆ ker B` preserves radical-freeness and affine collapse takes `≤ r` cuts. |
| `[HEADLINE]` | `track30_tight_rank_bounded_deg4_beyond_track23` | [Track30.lean:L5466](file:///home/futurepaul/dev/bitcoinmath-wt-track30/rhofloor/RhoFloor/Frontier/Track30.lean#L5466) | **Tight Bounded-Rank Degree-4 / Higher-Degree Beyond Track 12 & Track 23:** For every `n : ℕ`, `1 ≤ r`, and every unbounded-degree `IsTightRankBoundedAbove3 r` circuit `C` computing `f2MM n`: **`f2MMTensorRank (n - Nat.sqrt (degQuotDim C.program 2 + (r - 1) * degQuotDim C.program 3)) ≤ 3150 * C.mcSize`** — simultaneously beating Track 12 (`2 d₂ + (r - 1) d₃`) AND Track 23 (`d₂ + r d₃`) for EVERY `r ≥ 1`! |
| `[HEADLINE]` | `track30_rank2_quad_factor_deg4_zero_d3_penalty` | [Track30.lean:L5510](file:///home/futurepaul/dev/bitcoinmath-wt-track30/rhofloor/RhoFloor/Frontier/Track30.lean#L5510) | **Zero-`d₃`-Penalty Corollary (`r = 1`):** When every wire above degree 3 factors with an affine or radical-free rank-2 quadratic factor (`ℓ₁ ℓ₂ + c` or `ℓ₁ ℓ₂ + ℓ₁ + ℓ₂ + c`), **`f2MMTensorRank (n - Nat.sqrt (degQuotDim C.program 2)) ≤ 3150 * C.mcSize`** (ZERO `d₃` penalty!). |
| `[WALL 30E]` | `wall30E_deg4_quarter_weight_dichotomy` | [Track30.lean:L5613](file:///home/futurepaul/dev/bitcoinmath-wt-track30/rhofloor/RhoFloor/Frontier/Track30.lean#L5613) | **Exact Degree-4 Quarter-Weight Dichotomy Wall:** For every `k : ℕ`, `f_k((a,b),(c,d)) = (a · b)(c · d)` on `4 k` variables has `IsDegLe 4`, strictly sub-quarter weight `4 * wtZ2 f_k < 2^(4k)`, resists **EVERY** affine subspace `W + s` of codimension `< k` from dropping to `IsDegLe 3`, AND has two-argument `polarForm` separable rank **`≥ k * k`** (proving Track 23's `RM(3)` quarter-weight dichotomy has NO degree-4 analogue). |

---

## 2. Honest Scope, Walls, & Literature Attribution

1. **Unconditional Lean Theorems vs Conditional Asymptotic Corollaries:**
   - Every theorem in `Track30.lean` is **100% unconditional** over Lean's standard logic (`[propext, Classical.choice, Quot.sound]`).
   - Combining `track30_deg3_mc_f2mm_d_mix`, `track30_pureB_prep_mc_f2mm`, or `track30_tight_rank_bounded_deg4_beyond_track23` with any external tensor-rank lower bound $R_{\mathbb{F}_2}(\mathrm{MM}_c) = \omega(m)$ at $c = \Omega(n)$ (e.g., $R_{\mathbb{F}_2}(\mathrm{MM}_c) \ge c^{9/4}$ for $m = o(n^{9/4})$) lifts Track 23's `liminf t / n² ≥ 1` ceiling to **`liminf d_mix / n² ≥ 1`** (allowing unbounded arbitrary-degree single-sided preprocessing `Pure_B` or `Pure_A` at zero cut cost!) and to **`liminf (d₂ + (r - 1) d₃) / n² ≥ 1`** (zero `d₃` penalty at `r = 1`), and yields **`liminf cubicSpanDim(f2MatSq) / n² ≥ 1/6`** for arbitrary-depth degree-3 matrix-squaring circuits.
2. **Exact Honest Rim-Sealing (What Does NOT Work):**
   - **No two-sided pure quotient under coupled cuts (`Wall 30A`):** Under `B`-anchored coupled splits `Λ ≠ 0`, `Pure_A` cubics (`a₀ a₁ a₂`, `rk = 6`) and `Quad_A · Lin_B` cubics (`(a₀ a₁ + a₂ a₃) b₀`, `rk = 4`) fail `rk ≤ 2`. Thus `d_mix = min(d_mix^B, d_mix^A)` (choosing ONE side) is structurally optimal for coupled cuts.
   - **No uncoupled product-subspace shortcut (`Wall 30B`):** Forcing `Λ = 0` fails on `(a₀ + b₀) ∑_{i=1}^k a_i b_i` (every single uncoupled cut leaves rank `≥ k - 1`, reverting `1/2 → 1` back to `1/2`).
   - **No global `Span(Aff_A · Quad_B)` quotient (`Wall 30C`):** Although every individual `Aff · Pure_B` gate has cross-polar rank `≤ 1`, their linear span contains `b₀ ∑_{i=1}^k a_i b_i` of quarter-weight and exact cross-polar rank `k`.
   - **Balancing `(h_A, h_B)` alone does NOT break `h = n²` (`Wall 30D Part 1`):** `V_A × V_B` at `h_A = h_B = n² / 2` annihilates `A * B = 0` identically over every field `K`. Only coupled geometry (such as the diagonal `{(A, A) | A ∈ U}`) breaks past `h = n²`, reaching `(7/6) n²`, with a diagonal nilpotent ceiling at `(7/4) n²` (`Wall 30D Part 2`).
   - **No `RM(4)` quarter-weight dichotomy (`Wall 30E`):** Unlike `RM(3)`, sub-quarter-weight degree-4 products `(a · b)(c · d)` resist `< k` affine cuts AND have `polarForm` rank `≥ k²`, so unstructured high-rank `q₁ · q₂` degree-4 gates require an approach beyond quarter-weight polar-form rank.
3. **Attribution:** Builds directly on `Track23.lean` (pure Mathlib4; Yuki Obuchi's quotient invariant & four-fiber flattening; Dickson 1901 alternating forms; Strassen / Wigderson–Zuiddam rectangular compression). The Coset Dickson cross-polar rank theorem, coupled diagonal `P * T = 0` compression, radical-free affine quadratic collapse (`Arf = 0, 1`), and all five rim walls `30A`–`30E` are proved completely from scratch in `Track30.lean`.

---

## 3. Verbatim `#print axioms` Verification Output (All 34 Public Theorems)

Independently verified via guarded `lake env lean --stdin` (exit code `0`; all 36 public `lemma`s were also audited and confirmed strictly `[propext, Classical.choice, Quot.sound]`):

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
'RhoFloor.Frontier.Track30.wall30D_diagonal_nilpotent_annihilation' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track30.track30_deg3_matsq_beyond_nsq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track30.radical_free_quad_affine_const_codim_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track30.tight_symp_half_rank_affine_collapse' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track30.track30_tight_rank_bounded_deg4_beyond_track23' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track30.track30_rank2_quad_factor_deg4_zero_d3_penalty' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track30.wall30E_deg4_quarter_weight_dichotomy' depends on axioms: [propext, Classical.choice, Quot.sound]
```
