# Track 30 Brief: Pushing the `MM_n` Circuit Complexity Frontier Past Track 23 — Coset Dickson One-Sided Preprocessing (`d_mix`), Coupled Diagonal Compression Beyond `h = n²` (`f2MatSq`), Tight Rank-`r` Affine Degree-4 Peeling (`d₂ + (r - 1) · d₃`), & Exact Rim Walls (`30A`–`30E`)

**Status:** **COMPLETE & FULLY FORMALIZED IN LEAN 4** (`34/34` public theorems and `36/36` public lemmas verified under `lake build --wfail` with zero warnings, zero forbidden tokens even in comments, zero Era-1/2 shard imports, and axioms strictly `[propext, Classical.choice, Quot.sound]`).

- **Lean 4 formalization:** [`RhoFloor/Frontier/Track30.lean`](file:///home/futurepaul/dev/bitcoinmath-wt-track30/rhofloor/RhoFloor/Frontier/Track30.lean) (`5,817` lines; imports only `Mathlib.*` + `RhoFloor.Frontier.Track23`)
- **Status & axiom audit:** [`RhoFloor/Frontier/TRACK30_LEAN_STATUS.md`](file:///home/futurepaul/dev/bitcoinmath-wt-track30/rhofloor/RhoFloor/Frontier/TRACK30_LEAN_STATUS.md)
- **Complete mathematical proofs:** [`PROOF_DRAFT.md`](file:///home/futurepaul/dev/bitcoinmath-wt-track30/rhofloor/sketches/frontier_tracks/track30_mm_beyond_codim_n2/PROOF_DRAFT.md)
- **Executable verification suite:** [`verify_track30.py`](file:///home/futurepaul/dev/bitcoinmath-wt-track30/rhofloor/sketches/frontier_tracks/track30_mm_beyond_codim_n2/verify_track30.py) (`taskset -c 4 python3 -W error -B`, 6/6 suites passing)

---

## 1. Mission & Three-Front Architecture

Track 23 broke the `liminf t / n² = 1/2` barrier all the way to `1` for arbitrary-depth degree-3 `MM_n` circuits over `𝔽₂`, proving `f2MMTensorRank (n - Nat.sqrt (cubicSpanDim C.program)) ≤ 3150 * C.mcSize` and `f2MMTensorRank (n - Nat.sqrt (d₂ + r · d₃)) ≤ 3150 * C.mcSize` for `IsRankBoundedAbove3 r`, while hitting two sharp ceilings:
1. The raw cubic dimension `cubicSpanDim` collapses to `n - ⌊√t⌋ = 0` at `t = n²`, even if every cubic wire is harmless single-sided preprocessing of `A` or `B`.
2. Worst-case codimension-only Step B hits an exact annihilation wall at `h = n²` (`V₀ = {(0, B)}`), and Track 23's degree-4 peeling pays `r + 1` cuts per half-rank-`r` factor (yielding `d₂ + r · d₃`), leaving unstructured high-rank `q₁ · q₂` degree-4 gates open.

Track 30 advances **all three fronts** simultaneously while sealing every single boundary with an exact, formalized rim wall (`[ADVANCE]` + `[WALL]` discipline):

---

## 2. Front A — One-Sided Arbitrary-Degree Preprocessing & Coset Dickson `d_mix`

### Breakthroughs
1. **Coset Dickson Cross-Polar Rank Theorem (`coset_dickson_cross_polar_rank_le_two`, `coset_dickson_coupled_B/A`):**
   On ANY direct-sum or coupled split `p₁(A₁) = (A₁, 0)`, `p₂(B₂) = (Λ B₂, B₂)` (**arbitrary coupling `Λ ≠ 0`!**), every quarter-weight function `f(A, B) = g(A, B) + h(B)` with `IsDegLe 2 g` and **arbitrary-degree** pure-`B` `h(B)` satisfies `rk_{𝔽₂}(polarForm f (p₁ ·) (p₂ ·)) ≤ 2` with **ZERO cuts**!
   *Proof insight:* Write `g(x, y) = q(x) + φ(x, y) + ℓ_y(y)`. Computing the squared Walsh sum over `x ∈ E₁` for each fixed `y ∈ E₂` yields `(W_{f_y})² = 2^{2 d₁ - 2 r}` on the affine fiber `S = ψ⁻¹(ℓ_q)` (`r` = half-rank of `B_q`, `ψ(y) = φ(·, y)|_{ker B_q}`) and `0` off `S`. Quarter-weight forces `2^{d₁ + d₂ - 1} ≤ |∑_y W_{f_y}| ≤ 2^{d₁ + d₂ - r - rk(ψ)}`, hence **`r + rk(ψ) ≤ 1`**, which directly yields **`rk(φ) ≤ 2 r + rk(ψ) ≤ 2`** without Dickson normal-form classification!
2. **Zero-Cut Pure-`B` & `Aff · Pure_B` Bounds (`pureB_cross_polar_zero`, `aff_mul_pureB_cross_polar_rank_le_one`):**
   Even under `Λ ≠ 0`, arbitrary-degree `Pure_B` wires have cross-polar rank `0`, and individual `Aff(A, B) · Pure_B(B)` gates have cross-polar rank `≤ 1` with **ZERO cuts**.
3. **End-to-End `d_mix` & Arbitrary-Degree Preprocessing Theorems (`track30_deg3_mc_f2mm_d_mix`, `track30_pureB_prep_mc_f2mm`, `track30_pureA_prep_mc_f2mm`):**
   Defining `mixedCubicSpanDimB P := dim(Wires / (Deg_≤2 + Pure_B))`, `mixedCubicSpanDimA P := dim(Wires / (Deg_≤2 + Pure_A))`, and `d_mix P := min(mixedCubicSpanDimB P, mixedCubicSpanDimA P)`:
   $$R_{\mathbb{F}_2}\!\left(\mathrm{MM}_{n - \lfloor \sqrt{d_{\mathrm{mix}}(C)} \rfloor}\right) \;\le\; 3150 \cdot \mathrm{mcSize}(C),$$
   and the same bound holds for unbounded-degree `IsDeg3OrPureBPrep` / `IsDeg3OrPureAPrep` circuits (arbitrary-degree single-sided preprocessing + `Aff · Pure_B` gates + deg-3 wires).
4. **Explicit `≥ n²` Separation Circuit Family (`track30_pureB_separation_exceeds_nsq`):**
   For every `n ≥ 2`, `pureBSeparationCircuit n` computes `f2MM n` in degree 3 (`mcSize = 2 n² + n³`) using `n²` cyclic pure-`B` cubic monomials `b_t b_{t+1} b_{t+2} (mod n²)`:
   - Track 23 raw invariant: **`n² ≤ cubicSpanDim`** ⇒ **`n - ⌊√cubicSpanDim⌋ = 0`** (total collapse!).
   - Track 30 invariant: **`d_mix = 0`** ⇒ **`f2MMTensorRank n ≤ 3150 * C.mcSize`** (ZERO cut loss!).

### Sealed Front A Rim Walls
- **Wall 30A (`wall30A_coupling_asymmetry_pureA`, `wall30A_coupling_asymmetry_quadA_linB`):** At `n_A = n_B = 4, Λ = I`, pure-`A` `a₀ a₁ a₂` (`wt = 32/256`) has `B`-anchored coupled cross-polar rank `= 6 > 2`, and `(a₀ a₁ + a₂ a₃) b₀` (`wt = 48/256`) has rank `= 4 > 2`. You cannot quotient out both `Pure_A` and `Pure_B` simultaneously under coupled cuts.
- **Wall 30B (`wall30B_product_subspace_uncoupled_cut`):** Quarter-weight `g_k = (a₀ + b₀) ∑_{i=1}^k a_i b_i` collapses to `0` in 1 coupled cut (`a₀ + b₀ = 0`), yet **every** single uncoupled `A`- or `B`-hyperplane leaves cross-polar rank `≥ k - 1`, forcing 2 uncoupled cuts (reverting `1/2 → 1` to `1/2`).
- **Wall 30C (`wall30C_linear_span_trap_affA_quadB`):** Quarter-weight `h_k = b₀ ∑_{i=1}^k a_i b_i ∈ Span(Aff_A · Quad_B)` has exact cross-polar rank `= k`, proving `Span(Aff_A · Quad_B)` cannot be quotiented out globally.

---

## 3. Front B1 — Pushing Past `h = n²` via Asymmetric `(h_A, h_B)` & Coupled Diagonal Compression (`f2MatSq`)

### Honest Diagnosis + Breakthroughs
1. **Honest Wall on Balanced Subspaces (`wall30D_balanced_product_annihilation`):**
   Balancing `(h_A, h_B)` alone does **NOT** break worst-case `h = n²`! Over EVERY field `K` and every `r ≤ n`, `V_A × V_B` (`V_A` zeroing columns `≥ r`, `V_B` zeroing rows `< r`) has exact split codimensions `h_A = (n - r) n`, `h_B = r n`, total codimension `h_A + h_B = n²` (100% balanced `h_A = h_B = n² / 2` when `n = 2 m, r = m`), and satisfies **`A * B = 0` identically**.
2. **Sharp Asymmetric `(h_A, h_B)` Refinement (`asymmetric_rect_extraction_sharp`, `asymmetric_square_extraction_sharp`, `asymmetric_square_exceeds_nsq_at_c1`):**
   Over every field `K`, exact `MM_c` (`D = n - c + 1`) is extracted whenever `⌊h_A / D⌋ + ⌊h_B / D⌋ < D`, strictly improving `h_A + h_B < D²` up to `h_A + h_B = D² + D - 2` (reaching `h_A + h_B = n² + n - 2 > n²` at `c = 1` for `n ≥ 3`).
3. **Genuine Breakthrough Past `h = n²` — Coupled Diagonal Compression (`coupled_diagonal_extraction_beyond_nsq`):**
   Over **EVERY field `K`**, for ANY subspace `U ≤ Mat_n(K)` of codimension `≤ h₀` (whose diagonal embedding `W_diag = {(A, A) | A ∈ U} ≤ Mat_n(K)²` has total codimension **`n² + h₀ > n²`**!), two-stage block-orthogonal compression (`P = [P₀ | 0]`, `T = [0; T₀]`, forcing **`P * T = 0`** so the cross term `P * (Φ₂ Y * Φ₁ X) * Q` vanishes automatically!) extracts exact
   $$\mathrm{MM}_{\lfloor n / 2 \rfloor - \lfloor \sqrt{3 h_0 / 2} \rfloor} \quad\text{via}\quad P \cdot \big(\Phi_1(X)\,\Phi_2(Y) + \Phi_2(Y)\,\Phi_1(X)\big) \cdot Q \;=\; X Y,$$
   staying strictly positive all the way to **`h₀ < n² / 6` (total codimension `h < (7/6) n²`)**!
4. **Exact Diagonal Nilpotent Rim Wall (`wall30D_diagonal_nilpotent_annihilation`):**
   The upper-right nilpotent block `U_nil ≤ Mat_n(K)` has exact codimension `n² - ⌊n/2⌋ ⌈n/2⌉ = ⌈3 n² / 4⌉` (total codim `≈ (7/4) n²`) and satisfies `A₁ * A₂ = 0` and `A₁ * A₂ + A₂ * A₁ = 0` identically over every field `K`.
5. **First Unconditional Arbitrary-Depth Degree-3 Matrix Squaring Lower Bound (`track30_deg3_matsq_beyond_nsq`):**
   Since the polar form of Matrix Squaring `f2MatSq n` (`A ↦ A²`) IS the anticommutator `A₁ A₂ + A₂ A₁`, composing Track 23's degree-3 peeling with `coupled_diagonal_extraction_beyond_nsq` yields:
   $$R_{\mathbb{F}_2}\!\left(\mathrm{MM}_{\lfloor n / 2 \rfloor - \lfloor \sqrt{3 \cdot \mathrm{cubicSpanDim}(C) / 2} \rfloor}\right) \;\le\; 3150 \cdot \mathrm{mcSize}(C).$$

---

## 4. Front B2 — Tight Rank-`r` Affine Degree-4 Peeling (`d₂ + (r - 1) · d₃`) & Wall 30E

### Breakthroughs
1. **Curing the Arf-1 Obstruction via Affine Shifts (`radical_free_quad_affine_const_codim_le`):**
   A radical-free quadratic of half-rank `r` with `Arf = 1` (e.g., `u v + u + v` at `r = 1`) cannot be made constant on ANY linear subspace of codim `r`, yet ALWAYS becomes constant on an **affine** subspace `I + s` of codim `≤ r` (extending isotropic `I₀` to `I = I₀ ⊔ ker B` and solving `B(s, ·)|_I = L` via linear independence of `B(u_i)` on a complement of `ker B` in `I`).
2. **Exact Affine Restriction Invariance (`tight_symp_half_rank_affine_collapse`):**
   Define `HasTightSympHalfRankLe r f := (1 ≤ r ∧ HasSympHalfRankLe (r - 1) f) ∨ (HasSympHalfRankLe r f ∧ IsRadicalFree f)`. Under ANY affine restriction `V + s₀`:
   - If `rk(B|_V) < 2 r`, then by evenness of alternating rank (`alternating_finrank_range_even`), `rk(B|_V) ≤ 2(r - 1)` ⇒ linear collapse in `≤ (r - 1) + 1 = r` cuts!
   - If `rk(B|_V) = 2 r`, then `ker(B|_V) ⊆ ker B`, so `f(· + s₀)` stays radical-free on `V` ⇒ affine collapse in `≤ r` cuts!
3. **Tight End-to-End Bound (`track30_tight_rank_bounded_deg4_beyond_track23`, `track30_rank2_quad_factor_deg4_zero_d3_penalty`):**
   Composing affine potential peeling (`Φ = d₂ + (r - 1) d₃`) with `shiftProgram s P` (which shifts input wires by constants and preserves all `d ≥ 1` degree quotient dimensions and `polarForm`s verbatim) and `Track23.deg3_non_erasure_one_cut_peeling`:
   $$R_{\mathbb{F}_2}\!\left(\mathrm{MM}_{n - \lfloor \sqrt{d_2(C) + (r - 1) \cdot d_3(C)} \rfloor}\right) \;\le\; 3150 \cdot \mathrm{mcSize}(C) \qquad (\forall r \ge 1),$$
   strictly dominating BOTH Track 12 (`2 d₂ + (r - 1) d₃`) AND Track 23 (`d₂ + r d₃`) for EVERY `r ≥ 1`! At **`r = 1`**, rank-2 quadratic factors (`ℓ₁ ℓ₂ + c` and `ℓ₁ ℓ₂ + ℓ₁ + ℓ₂ + c`) incur **ZERO `d₃` penalty**: `f2MMTensorRank (n - Nat.sqrt (degQuotDim C.program 2)) ≤ 3150 * C.mcSize`!

### Sealed Front B2 Rim Wall
- **Wall 30E (`wall30E_deg4_quarter_weight_dichotomy`):** For EVERY `k : ℕ`, the single-AND-gate degree-4 product `f_k((a,b),(c,d)) = (∑_{i=1}^k a_i b_i)(∑_{i=1}^k c_i d_i)` on `4 k` variables has `IsDegLe 4`, strictly sub-quarter weight `wt = (2^{2k-1} - 2^{k-1})² < 2^{4k-2}`, resists **EVERY** affine subspace `W + s` of codimension `< k` from dropping to `IsDegLe 3` (verified exhaustively across all `510/510` affine hyperplanes at `k = 2`), AND has two-argument `polarForm` separable rank **`≥ k²`** (exact `k² × k²` identity submatrix). Thus Track 23's `RM(3)` quarter-weight dichotomy has **NO degree-4 analogue**.
