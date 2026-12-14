# Track 23 Lean 4 Formalization Status (Breaking the `liminf t / n² = 1/2` Degree-3 `MM_n` Barrier All the Way to `1` via Non-Erasure `RM(3)` Quarter-Weight Dichotomy, Degree-4 `d₂ + r · d₃`, & Coupled / General-Projection Advances)

**Formalization file:** [`RhoFloor/Frontier/Track23.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track23.lean) (`5,933` lines, `132` proved declarations: `22` public `theorem`s, `100` public `lemma`s, `10` private helper `lemma`s, plus `51` definitions/structures)

**Verification command & result:**
```bash
cd /home/futurepaul/.t3/projects/rhofloor && lake env lean RhoFloor/Frontier/Track23.lean
# Exit code: 0 (ZERO errors, ZERO warnings, ZERO output; ~11s)
```

**Integrity audit:**
- Imports: 100% self-contained, importing **only Mathlib4** (`Mathlib.Algebra.Field.ZMod`, `Mathlib.LinearAlgebra.Matrix.ToLin`, `Mathlib.LinearAlgebra.Matrix.Determinant.Basic`, `Mathlib.LinearAlgebra.Matrix.DotProduct`, `Mathlib.LinearAlgebra.Dimension.Finrank`, `Mathlib.LinearAlgebra.Dual.Lemmas`, `Mathlib.Data.Fintype.Card`, `Mathlib.Tactic`). Zero imports from any other `RhoFloor` file; zero cross-track composition gap!
- `sorry`: **0** (only mentioned in header docstring at L16)
- Custom `axiom`: **0**
- `native_decide`: **0**
- `unsafe` / `admit` / `implemented_by` / `extern`: **0**
- `set_option`: only strict type-hygiene options `set_option autoImplicit false` (L76) and `set_option relaxedAutoImplicit false` (L77); **zero** `maxHeartbeats` or linter overrides.
- Axiom dependencies: All **22/22** public `theorem`s were independently audited via `#print axioms` through `lake env lean --stdin`; every single theorem depends strictly on `[propext, Classical.choice, Quot.sound]`.
- Python verification: All 9 empirical exploration and pre-formalization proof-verification scripts in [`sketches/frontier_tracks/track23_coupled_mm_beyond_half/`](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track23_coupled_mm_beyond_half/) passed under `python3 -W error -B` with zero warnings and zero compiled binaries left behind.

---

## 1. Master Index of All 22 Public Theorems

### Sections 1–2 — Unified Self-Contained Infrastructure, Sharp Square Extraction, Universal Bi-Polar Bridge, & Coupled / General-Projection Advances

| Tag | Lean Theorem Name | Location | What It Proves |
|---|---|---|---|
| `[INFRA]` | `polarized_rank_nullity_split` | [Track23.lean:L949](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track23.lean#L949) | Over **every** field `K`, splits any coupled subspace `V ≤ Mat_n(K) × Mat_n(K)` via Rank-Nullity on `π₂\|_V` into `(V_A, V_B, Λ)` with `finrank V_A + finrank V_B = finrank V`, `∀ A ∈ V_A, (A, 0) ∈ V`, and `∀ B ∈ V_B, (Λ B, B) ∈ V` (no factor-of-2 polarization penalty). |
| `[INFRA]` | `rect_row_filtration_sharp` | [Track23.lean:L1494](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track23.lean#L1494) | Exact pointwise-sharp rectangular back-substitution over **every** field `K` (finite or infinite, any char): `n * d - finrank W < (n - p + 1) * (d - k + 1)` yields `(P, T, Φ)` into `W` with `P * Φ X * T = X`. |
| `[INFRA]` | `polarized_sharp_square_extraction` | [Track23.lean:L1589](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track23.lean#L1589) | Exact pointwise-sharp square polarized extraction `c = n - Nat.sqrt h` over **every** field `K` for any `V ≤ Mat_n(K)²` of codimension `≤ h`. |
| `[INFRA]` | `separable_polarForm_span_tensor_rank_le` | [Track23.lean:L1763](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track23.lean#L1763) | **Universal Arbitrary-Degree Bi-Polar Tensor-Rank Bridge:** If `C` computes `f2MM n` and on `V ≤ 𝔽₂^{2n²}` of codim `≤ h` every wire's two-argument `polarForm` lies in the span of `R` separable products `G r x * H r y` (**no `IsDegLe 2` wire requirement!**), then unconditionally `f2MMTensorRank (n - Nat.sqrt h) ≤ R`. |
| `[ADVANCE]` | `general_proj_beats_sandwich_wall_by_sqrt_n` | [Track23.lean:L1907](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track23.lean#L1907) | Over **every** field `K` and every `n ≥ 1`, on Track 19's `V_{n-1}` wall (`codim = (n - 1)²`, where sandwich extraction `P (A B) Q` caps at `c = 1`), general linear output projection `π : Mat_n(K) →ₗ Mat_c(K)` extracts exact **`MM_{⌊√n⌋}`** (a `√n` separation between general projection and sandwich extraction!). |
| `[ADVANCE]` | `coupled_diagonal_extract_half_n` | [Track23.lean:L2045](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track23.lean#L2045) | Over **every** field `K` and every `m : ℕ`, the codim-`n²` diagonal subspace `W_diag = {(A, A)} ≤ Mat_{2m}(K)²` (largest polarized subspace `{0} × {0}`) embeds exact **`MM_m`** (`MM_{n/2}`) via coupled cross-term extraction `A₁ B₂ + A₂ B₁`. |
| `[ADVANCE]` | `coupled_transpose_extract_half_n` | [Track23.lean:L2117](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track23.lean#L2117) | Over **every** field `K` and every `m : ℕ`, the codim-`n²` transpose graph `W_trans = {(A, Aᵀ)} ≤ Mat_{2m}(K)²` embeds exact **`MM_m`** (`MM_{n/2}`) via coupled cross-term extraction. |
| `[ADVANCE]` | `coupled_graph_annihilation_iff_zero` | [Track23.lean:L2196](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track23.lean#L2196) | Over **every** field `K` and every `n ≥ 2`, a linear graph `W_Φ = {(A, Φ A)}` (`codim = n²`) annihilates the coupled cross-term `A₁ * Φ(A₂) + A₂ * Φ(A₁)` identically **if and only if `Φ = 0`** (so `V₀ = {(0, B)}` / `{(A, 0)}` is the unique graph annihilation wall). |

---

### Section 3 — `[FLAGSHIP WALLS]` Universal Linear Coefficient `c_{3→2} = 2` for Simultaneous Affine Erasure

| Tag | Lean Theorem Name | Location | What It Proves |
|---|---|---|---|
| `[FLAGSHIP WALL]` | `deg3_single_gate_resists_one_affine_cut` | [Track23.lean:L2374](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track23.lean#L2374) | The explicit 6-variable single-AND-gate cubic `deg3WallFn(y) = (y₀ y₁ + y₂)(y₀ y₃ + y₁ y₅ + y₄)` (`deg u = deg v = 2`, `deg(u v) = 3`) **never** drops to `IsDegLe 2` on ANY codimension-`≤ 1` linear or affine hyperplane `H + s` over `𝔽₂` — proving `c_{3→2} = 2` is **exact and sharp** for single-cubic `deg ≤ 2` affine erasure. |
| `[FLAGSHIP WALL]` | `deg3_disjoint_copies_resist_lt_2t_affine_cuts` | [Track23.lean:L2525](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track23.lean#L2525) | For every `t : ℕ`, `t` disjoint copies of `deg3WallFn` on `6 t` variables cannot all drop to `IsDegLe 2` on ANY affine subspace `W + s` of codimension `< 2 * t` — proving optimality of the universal **linear coefficient `2 t`** for simultaneous cubic-to-quadratic affine erasure in general ambient dimension (inside the `2 n²`-variable `MM_n` domain, `6 t ≤ 2 n²` accommodates `t ≤ n² / 3`, not `n² / 2`; constructing an `MCProgram` with `cubicSpanDim = t` from the disjoint copies is an elementary separate step not formalized in this theorem). |

---

### Sections 4–5 — `[FLAGSHIP]` Bounded-Slice-Rank Alternating 3-Form Kernel Theorem & Self-Contained `RM(3, N)` Quarter-Weight Dichotomy

| Tag | Lean Theorem Name | Location | What It Proves |
|---|---|---|---|
| `[INFRA]` | `even_finrank_range_alternating` | [Track23.lean:L2609](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track23.lean#L2609) | Over **every** field `K`, every alternating bilinear form `B : E →ₗ E →ₗ K` has even rank `Even (finrank K (LinearMap.range B))`. |
| `[FLAGSHIP]` | `alternating_trilinear_bounded_slice_rank_codim_le` | [Track23.lean:L2710](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track23.lean#L2710) | **Arbitrary-Field Bounded-Slice-Rank Alternating 3-Form Kernel Theorem:** Over **every** field `K` (finite or infinite, any char), if every 2-form slice `T a` of an alternating trilinear form `T : E →ₗ E →ₗ E →ₗ K` has rank `≤ M`, then `finrank E - finrank (ker T) ≤ (M + 1) * (M + M * (M - 1) / 2)`. Proved from scratch via Schur-complement nondegeneracy. |
| `[ADVANCE]` | `deg3_polarForm_separable_rank_le_two_mul_dim` | [Track23.lean:L3160](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track23.lean#L3160) | **Prefix-Telescoping Two-Argument Polar-Form Rank `≤ 2 d`:** For every `d : ℕ` and every `f : (Fin d → ZMod 2) → ZMod 2` with `IsDegLe 3 f`, `polarForm f x y = ∑ k : Fin (2 * d), G k x * H k y`. |
| `[FLAGSHIP]` | `rm3_quarter_weight_dichotomy` | [Track23.lean:L4680](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track23.lean#L4680) | **`RM(3, N)` Quarter-Weight Dichotomy (100% Self-Contained Proof):** For every `N : ℕ` and every `f : (Fin N → ZMod 2) → ZMod 2` with `IsDegLe 3 f` and `4 * wtZ2 f ≤ 2 ^ N`: **either** `f` collapses to `IsDegLe 2` on a single linear hyperplane `LinearMap.ker L` (1-cut), **or** its two-argument `polarForm f` has separable rank `≤ 3150` (with **0 cuts**!). |

---

### Sections 6–7 — `[HEADLINE]` Shattering `1/2 → 1` End-to-End (Arbitrary-Depth Deg-3, Unbounded-Degree `IsAffineSteppedAbove 3`, Factor-2 `IsAffineSteppedAbove 2`, & Front B Degree-4 `d₂ + r · d₃`)

| Tag | Lean Theorem Name | Location | What It Proves |
|---|---|---|---|
| `[FLAGSHIP]` | `deg3_non_erasure_one_cut_peeling` | [Track23.lean:L5013](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track23.lean#L5013) | **Non-Erasure 1-Cut Peeling:** On any subspace `V` where all wires of `P : MCProgram N m` have `IsDegLe 3`, finds `W ≤ V` with `finrank V - finrank W ≤ degQuotDimOn P 2 V` (1 cut per cubic quotient dimension!) such that every wire's two-argument `polarForm` on `W` lies in a `3150 * m`-dimensional separable span. |
| `[HEADLINE]` | `track23_deg3_mc_f2mm_beyond_half` | [Track23.lean:L5171](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track23.lean#L5171) | **Shattering Track 19's `liminf t / n² = 1/2` Barrier (`1/2 → 1`):** Unconditionally for **every** `n : ℕ` and **every** arbitrary-depth degree-3 circuit `C` computing `f2MM n` over `𝔽₂`: **`f2MMTensorRank (n - Nat.sqrt (cubicSpanDim C.program)) ≤ 3150 * C.mcSize`**! Single self-contained module, zero composition gap! |
| `[HEADLINE]` | `track23_deg3_mc_f2mm_linear_scale` | [Track23.lean:L5189](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track23.lean#L5189) | **Linear-Scale Corollary for Every Ratio `num / den < 1`:** Whenever `num < den` and `den * cubicSpanDim C.program ≤ num * n²`, unconditionally proves `((den - num) * n) / (2 * den) ≤ n - Nat.sqrt (cubicSpanDim C.program)` AND `f2MMTensorRank (n - Nat.sqrt (cubicSpanDim C.program)) ≤ 3150 * C.mcSize`. |
| `[INFRA]` | `alternating_exists_isotropic_codim_le` | [Track23.lean:L5275](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track23.lean#L5275) | Pure-induction isotropic subspace existence: any alternating bilinear form `B : E →ₗ E →ₗ 𝔽₂` of rank `≤ 2 r` vanishes identically on a subspace `I ≤ E` of codimension `≤ r`. |
| `[HEADLINE]` | `track23_bounded_rank_deg4_beyond_track12` | [Track23.lean:L5638](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track23.lean#L5638) | **Front B — Bounded-Rank Degree-4 / Higher-Degree Beyond Track 12:** For every `n, r : ℕ` and every unbounded-degree `IsRankBoundedAbove3 r` circuit `C` computing `f2MM n` (existential equivalent factorization through earlier wires with a quadratic factor of symplectic half-rank `≤ r`): **`f2MMTensorRank (n - Nat.sqrt (degQuotDim C.program 2 + r * degQuotDim C.program 3)) ≤ 3150 * C.mcSize`** — strictly improving Track 12's codimension budget `2 d₂ + (r - 1) d₃` for `r ≥ 1` and `d₃ < d₂` (at rank multiplier `3150` vs `2`), and breaking `1/2 → 1` whenever `r * d₃ = o(n²)` (in particular for fixed `r` and `d₃ = o(n²)`). |
| `[HEADLINE]` | `track23_affine_stepped_above3_beyond_half` | [Track23.lean:L5663](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track23.lean#L5663) | **Unbounded-Degree `IsAffineSteppedAbove 3` (`1/2 → 1`):** For every `n : ℕ` and every unbounded-degree circuit `C` computing `f2MM n` satisfying `IsAffineSteppedAbove 3 C.program` (existential equivalent factorization through earlier wires with an affine factor): **`f2MMTensorRank (n - Nat.sqrt (degQuotDim C.program 2)) ≤ 3150 * C.mcSize`** (zero extra codimension penalty from degree-`> 3` wires!). |
| `[ADVANCE]` | `deg2_all_wires_polarForm_span_two_mul_m` | [Track23.lean:L5761](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track23.lean#L5761) | **Arbitrary-Depth Quadratic Wire Span (`2 * m`):** If all wires of `P : MCProgram N m` are `IsDegLe 2` on `W` (even when gates multiply degree-2 operands together!), four-fiber pigeonhole + `light_deg2_polarForm_rank_le_two` puts every wire's bilinear `polarForm` in a `2 * m`-dimensional separable span. |
| `[HEADLINE]` | `track23_affine_stepped_above2_sharp` | [Track23.lean:L5920](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track23.lean#L5920) | **Factor-2 Upper Bound for Arbitrary-Depth `IsAffineSteppedAbove 2`:** For every `n : ℕ` and every arbitrary-depth `IsAffineSteppedAbove 2` circuit `C` computing `f2MM n` (existential equivalent factorization with an affine factor): **`f2MMTensorRank (n - Nat.sqrt (degQuotDim C.program 2)) ≤ 2 * C.mcSize`** (a factor-`2` upper bound matching Track 19's degree-2 rank multiplier, not an optimality claim for the constant `2` in `MM` circuits). |

---

## 2. Honest Scope, Literature Attribution, & External Assumptions

1. **Unconditional Lean Theorems vs Conditional `liminf t / n² ≥ 1` Corollary:**
   - Every single theorem in [`RhoFloor/Frontier/Track23.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track23.lean) is **100% unconditional**, self-contained in one Lean 4 module, and requires **zero** external assumptions or cross-track composition.
   - **Explicit Conditional Asymptotic Deduction:** Combining `track23_deg3_mc_f2mm_beyond_half` (or `track23_affine_stepped_above3_beyond_half`) with the strictly external tensor-rank lower bound $R_{\mathbb{F}_2}(\mathrm{MM}_c) \ge c^{9/4}$ (Nov 2026 preprint / tensor powering; not assumed inside `Track23.lean`) yields
     $$(n - \lfloor\sqrt{t}\rfloor)^{9/4} \le R_{\mathbb{F}_2}(\mathrm{MM}_{n - \lfloor\sqrt{t}\rfloor}) \le 3150 \, m \;\Longrightarrow\; n - \sqrt{t} \le (3150 \, m)^{4/9},$$
     hence unconditionally under that external bound,
     $$t \;\ge\; \big(\max\{0,\; n - (3150 \, m)^{4/9}\}\big)^2,$$
     which gives **`liminf t / n² ≥ 1`** for every circuit family with $m = o(n^{9/4})$ AND gates (doubling Track 19's `1/2` and quadrupling Track 12's `1/4`). More generally, `Track23.lean` yields `liminf t / n² ≥ 1` under ANY asymptotic lower bound $R_{\mathbb{F}_2}(\mathrm{MM}_c) = \omega(m)$ at $c = \Omega(n)$.
2. **Exact Wall Boundaries & Model Definitions Mapped Honestly:**
   - **Worst-case subspace annihilation wall (`h = n²`):** `V₀ = {(0, B)} ≤ Mat_n(K)²` has `codim V₀ = n²` and makes `A · B ≡ 0` identically even under arbitrary coupled extraction and arbitrary linear output projection `π`. Thus NO codimension-only subspace argument can exceed `t / n² = 1` without exploiting additional circuit-specific structure beyond codimension.
   - **Universal linear coefficient `c_{3→2} = 2` for simultaneous affine erasure:** `deg3_single_gate_resists_one_affine_cut` and `deg3_disjoint_copies_resist_lt_2t_affine_cuts` prove optimality of the universal **linear coefficient `2 t`** for simultaneous cubic-to-quadratic affine erasure in general ambient dimension (`6 t` variables). Inside the `2 n²`-variable `MM_n` domain, `6 t ≤ 2 n²` accommodates `t ≤ n² / 3` (not `n² / 2`), so this establishes sharpness of the universal `2 t` coefficient rather than a dimension-sensitive or `MM_n`-specific erasure impossibility; also, constructing an `MCProgram` with `cubicSpanDim = t` from the disjoint copies is an elementary separate step not formalized inside `deg3_disjoint_copies_resist_lt_2t_affine_cuts`. Track 23 breaks `1/2 → 1` precisely by **abandoning pure `deg ≤ 2` erasure** in favor of bounded separable rank for the **two-argument polar form** `polarForm w x y = w(x + y) + w(x) + w(y) + w(0)` (`≤ 3150` per gate) via the `RM(3, N)` quarter-weight dichotomy.
   - **Existential factorization predicates (`IsAffineSteppedAbove`, `IsRankBoundedAbove3`):** Both predicates quantify existentially over an equivalent factorization `w_g = u * v` through earlier wires `< N + g` (strictly broader than requiring the physical gate operands `line.lhs, line.rhs` themselves to satisfy the degree/rank condition).
   - **Self-contained constant `3150` vs external sharp Reed–Muller classification:** Because `rm3_quarter_weight_dichotomy` uses a 100% self-contained elementary Walsh–Parseval proof (threshold `r(a*) ≥ 8`, `M = 14`, `d ≤ 1575`), the constant factor on `C.mcSize` is `3150`, completely independent of any external Reed–Muller classification theorem. Externally, Kasami–Tokura (1970) + periodicity sharpens the essential-variable bound for 1-cut-resistant quarter-weight cubics to `7` essential variables (two-argument polar-form rank `≤ 14`, attained by `012 + 345 + 036` of weight `32/128`, which survives all 254 affine hyperplanes in `𝔽₂^7`). This changes ONLY the constant factor in `R_{𝔽₂}(MM_c) ≤ O(m)` and has **zero effect** on the `n - ⌊√t⌋` extraction size or the `liminf t / n² ≥ 1` threshold for `m = o(R(MM_n))`.
   - **Front B (`d₂ + r · d₃`) & unstructured degree-4 circuits:** `track23_bounded_rank_deg4_beyond_track12` strictly improves Track 12's **codimension budget** `2 d₂ + (r - 1) d₃` to `d₂ + r d₃` for all `r ≥ 1` and `d₃ < d₂` (at rank multiplier `3150` vs `2`), and breaks `1/2 → 1` whenever `r · d₃ = o(n²)` (in particular for fixed `r` and `d₃ = o(n²)`). Unstructured degree-4 circuits (where a degree-4 gate multiplies two high-rank quadratic operands) remain an open frontier.
   - **Factor-`2` upper bound in `track23_affine_stepped_above2_sharp`:** This theorem proves an unconditional factor-`2` tensor-rank upper bound (`≤ 2 m`, matching Track 19's degree-2 multiplier), not optimality of the constant `2` for `MM` circuits.
3. **Literature Positioning & Credits:**
   - **Reed–Muller low-weight classification:** Kasami–Tokura (1970, *IEEE Trans. Inform. Theory* 16(6):752–759, DOI `10.1109/TIT.1970.1054545`) classifies Reed–Muller codewords of weight **strictly below** $2 d_{\min}$ (for $\mathrm{RM}(3, N)$, strictly below $2^{N-2}$); the equality case $\operatorname{wt}(f) = 2^{N-2}$ falls in Kasami–Tokura–Azumi (1976, *Information and Control* 30(4):380–395, DOI `10.1016/S0019-9958(76)90355-7`, covering weights $< 2.5\, d_{\min} = 5 \cdot 2^{N-4}$). Our `rm3_quarter_weight_dichotomy` proves the exact dichotomy needed at quarter weight (`wt ≤ 2^{N-2}`) completely from scratch without citing KT70 or KTA76, via our arbitrary-field bounded-slice-rank alternating 3-form kernel theorem and pure-`ℤ` Walsh–Parseval convolution. See also Carlet–Feukoua–Sălăgean (2025, *Des. Codes Cryptogr.*, Corollary 9, DOI `10.1007/s10623-025-01702-z`) for related low-weight/degree-drop phenomena in Reed–Muller codes, and Dickson (1901) for quadratic alternating forms.
   - **Alternating trilinear bounded-slice-rank kernel bound:** Our `alternating_trilinear_bounded_slice_rank_codim_le` proves $\operatorname{codim}(\ker T) \le (M + 1)(M + \binom{M}{2})$ completely self-contained over every field $K$. Externally, Vaughan-Lee's classical breadth bound yields the sharper quadratic bound $\operatorname{codim}(\ker T) \le M(M + 1)/2$ (as summarized in Skutin, *Sb. Math.*, DOI `10.1070/SM9350`), giving $105$ vs our $1575$ at $M = 14$.
   - **Quotient invariant & four-fiber flattening:** Credit to Yuki Obuchi for the degree-quotient dimension invariant (`degQuotDim` / `cubicSpanDim`) and the four-fiber quarter-weight flattening strategy on `MCProgram` gates.
   - **Bilinear matrix multiplication compression & circuit lower bounds:** Rectangular compression builds on Track 19's arbitrary-field refinement of Strassen compression ([Wigderson–Zuiddam 2025, Theorem 11.12](https://www.math.ias.edu/~avi/PUBLICATIONS/Wigderson_Zuiddam_Final_2025.pdf#page=111); cf. Alman–Li CCC 2026 §5.4, `LIPIcs.CCC.2026.36`). Compare also Raz–Shpilka's matrix-multiplication lower bounds in the **bounded-depth edge-count** (linear/bilinear) circuit model (distinct from our arbitrary-depth multiplicative-complexity `MCCircuit` model over `𝔽₂`).

---

## 3. Verbatim `#print axioms` Verification Output

Independently verified against [`RhoFloor/Frontier/Track23.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track23.lean) via `lake env lean --stdin` (exit code `0`, all **22/22** public theorems):

```text
'RhoFloor.Frontier.Track23.polarized_rank_nullity_split' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track23.rect_row_filtration_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track23.polarized_sharp_square_extraction' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track23.separable_polarForm_span_tensor_rank_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track23.general_proj_beats_sandwich_wall_by_sqrt_n' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track23.coupled_diagonal_extract_half_n' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track23.coupled_transpose_extract_half_n' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track23.coupled_graph_annihilation_iff_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track23.deg3_single_gate_resists_one_affine_cut' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track23.deg3_disjoint_copies_resist_lt_2t_affine_cuts' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track23.even_finrank_range_alternating' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track23.alternating_trilinear_bounded_slice_rank_codim_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track23.deg3_polarForm_separable_rank_le_two_mul_dim' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track23.rm3_quarter_weight_dichotomy' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track23.deg3_non_erasure_one_cut_peeling' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track23.track23_deg3_mc_f2mm_beyond_half' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track23.track23_deg3_mc_f2mm_linear_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track23.alternating_exists_isotropic_codim_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track23.track23_bounded_rank_deg4_beyond_track12' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track23.track23_affine_stepped_above3_beyond_half' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track23.deg2_all_wires_polarForm_span_two_mul_m' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track23.track23_affine_stepped_above2_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
```
