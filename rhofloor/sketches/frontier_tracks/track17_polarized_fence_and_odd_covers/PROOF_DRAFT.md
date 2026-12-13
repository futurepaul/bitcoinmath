# Track 17 Proof Draft (Blueprint for `RhoFloor/Frontier/Track17.lean`)

`Track17.lean` is **100% self-contained** (importing only Mathlib4), zero `sorry`, zero custom `axiom`, zero `native_decide`, zero warnings.

---

## Section 1 — `[FRONTIER A]` Polarized Hybrid Compression (`h < (12 - 8√2) n²`, `1/4 → 6 - 4√2 ≈ 0.3431` Over `𝔽₂`)

### 1.1 Self-Contained `𝔽₂` Circuit, Polarized Degree-2 Bridge, & Two-Sided Correction Infrastructure
Align exact definitions with `Track12.lean`:
- `MCAffine`, `MCGate`, `MCProgram`, `MCCircuit`, `f2MMRect`, `f2MM`, `F2MMRectBilinearDecomp`, `f2MMRectTensorRank`, `f2MMTensorRank`, `f2MMTensorRank_cube_le_rect`, `deg2_mc_polarized_f2mmRect_tensor_rank_le`.
- `matDot`, `matPerp`, `vecPerp`, `dataSubspace`, `corrSubspace`, `polarized_constraint_split`, `stepB_two_sided_correction`, `exists_outer_proj_right_inv_gen`.
- Single-side rank-drop lemma `stepB_single_side_rank_drop`: for ANY `H ≤ Mat_n(𝔽₂)` with `dim H = 0 ∨ dim H ≤ (a1 + a2) * (b + 1)` (`Track17.lean:1657`, zero `+ 1` slack), there exist `U₁, V₁ ≤ 𝔽₂^n` (`dim U₁ ≤ a1, dim V₁ ≤ a2`) such that every `M ∈ H` with `Mᵀ U₁ = 0` and `M V₁ = 0` has `rank M ≤ b`. (Much simpler than Track 12's simultaneous orthogonal-pair version because we only apply two-sided correction to **ONE** side `H_Bᵀ` — ZERO orthogonality constraint `V1A ⊥ V1B`!)

### 1.2 `[NEW INFRA]` Row-Filtration Projection Back-Substitution (`row_filtration_backsub_proj`)
Given `V_A ≤ Mat_n(𝔽₂)` (`n² - dim V_A ≤ h_A`), `V_{1B}, W_B ≤ 𝔽₂^n` (`dim V_{1B} ≤ a₂, dim W_B ≤ b`):
1. Restrict to `V_A' = {A ∈ V_A : ∀ i, A i ∈ vecPerp V_{1B}}`.
   Since `dataSubspace (vecPerp V_{1B})` has dim `n * (n - dim V_{1B}) ≥ n * (n - a₂)`, `dim V_A' ≥ n² - h_A - n * a₂`.
2. Row filtration `F r = {A ∈ V_A' : ∀ i < r, A i = 0}` with pivot row spaces `S i = range (A ∈ F i ↦ A i) ≤ vecPerp V_{1B}`.
   Exact rank-nullity telescope: `∑ i : Fin n, dim (S i) = dim V_A'`.
3. Project each `S i` along `π : (Fin n → 𝔽₂) →ₗ (vecPerp W_B →ₗ 𝔽₂)` (`v ↦ (w ↦ dotProduct v w)`):
   - `ker π = vecPerp (vecPerp W_B) = W_B`, so `dim (S i ⊓ W_B) ≤ dim W_B ≤ b`.
   - `S̄ i := (S i).map π` satisfies `dim (S̄ i) ≥ dim (S i) - b` AND `dim (S̄ i) ≤ dim (vecPerp V_{1B} / (vecPerp V_{1B} ⊓ W_B)) ≤ n - dim V_{1B}` (in fact `≤ L_eff ≤ n`; even better, let `L := n - a₂ - b`? CAREFUL: if `dim V_{1B} < a₂` or `W_B ⊈ vecPerp V_{1B}`, `dim (S̄ i)` can be up to `n`, NOT `n - a₂ - b`! Using the safe unconditional upper bound `dim (S̄ i) ≤ n` STILL gives `|I₀| * n + n * (m - 1) ≥ Δ`, hence `|I₀| ≥ (Δ - n*(m-1)) / n ≥ Δ / (2n)`, which is IDENTICAL up to a constant factor and avoids ANY extra side assumption!!).
   - **CRUCIAL CHECK:** `∑ i, dim (S̄ i) ≥ (∑ i, dim (S i)) - n * b = dim V_A' - n * b ≥ n² - h_A - n * (a₂ + b) =: Δ`!
   - And `∀ i, dim (S̄ i) ≤ n` unconditionally!
4. Let `m ≥ 1`, `I₀ = {i : Fin n | m ≤ dim (S̄ i)}`.
   - `Δ ≤ ∑ i, dim (S̄ i) ≤ |I₀| * n + (n - |I₀|) * (m - 1) ≤ |I₀| * n + n * (m - 1)`.
   - Hence `Δ - n * (m - 1) ≤ |I₀| * n`.
5. **Pure `ℕ` Averaging over `T : Fin k → vecPerp W_B`** (for any `k ≤ m - 1`):
   - Call `i ∈ I₀` **good for `T`** if the linear map `eval_T(i) : S i →ₗ (Fin k → 𝔽₂)`, `v ↦ (r ↦ dotProduct v (T r).1)`, is surjective.
   - `eval_T(i)` is NOT surjective iff `∃ c : Fin k → 𝔽₂, c ≠ 0 ∧ ∀ v ∈ S i, dotProduct v (∑ r, c r • (T r).1) = 0`, i.e., `∑ r, c r • (T r).1 ∈ K_i`, where `K_i := {w ∈ vecPerp W_B : ∀ v ∈ S i, dotProduct v w = 0}`.
   - Exact codimension of `K_i` in `vecPerp W_B`: `K_i = ker (w ∈ vecPerp W_B ↦ (φ ∈ S̄ i ↦ φ w))`, so `dim K_i + dim (S̄ i) = dim (vecPerp W_B)`!
   - For fixed `c ≠ 0` (pick `r₀` with `c r₀ = 1`), the map `T ↦ ∑ r, c r • T r` is a surjective linear map `(Fin k → vecPerp W_B) →ₗ vecPerp W_B`, so each fiber has identical cardinality `|vecPerp W_B|^(k - 1)`!
   - Hence `|{T : ∑ r, c r • T r ∈ K_i}| = |vecPerp W_B|^(k - 1) * |K_i|`, so `2^(dim (S̄ i)) * |{T : ...}| = |vecPerp W_B|^k`.
   - Since `m ≤ dim (S̄ i)`, `2^m * |{T : i bad for T}| ≤ (2^k - 1) * |vecPerp W_B|^k`.
   - Summing over `i ∈ I₀`:
     `2^m * ∑_T |{i ∈ I₀ : i good for T}| ≥ |I₀| * (2^m - (2^k - 1)) * |(Fin k → vecPerp W_B)|`.
   - Since `k ≤ m - 1`, `2 * (2^m - (2^k - 1)) > 2^m`, so by pigeonhole `∃ T` with `2 * |good(T)| ≥ |I₀|` (in fact `> |I₀|` when `|I₀| > 0`)!
6. **Linear Back-Substitution (`Φ_A : Mat_{p×k} →ₗ V_A'`):**
   Pick `p` indices `i₀ < i₁ < … < i_{p-1}` in `good(T)` (via `Finset.orderEmbOfFin`).
   For each `a : Fin p`, `ψ_a : F (i_a) →ₗ (Fin k → 𝔽₂)` (`A ↦ (r ↦ dotProduct (A (i_a)) (T r).1)`) is surjective, so pick a linear right inverse `s_a : (Fin k → 𝔽₂) →ₗ F (i_a)`.
   Recursively define `buildA : ∀ r ≤ p, Mat_{p×k} →ₗ V_A'` with `buildA 0 = 0` and
   `buildA (r+1) X = buildA r X + s_r (X r - ψ_r (buildA r X))`.
   By induction, `(buildA r X) (i_a) · T = X a` for all `a < r` (because `s_r(...) ∈ F (i_r)` vanishes on all rows `< i_r`, and `i_a < i_r` for `a < r`!).
   Setting `Φ_A = buildA p` and `P` the `p × n` row-selector matrix for `i_0, …, i_{p-1}` gives `P * Φ_A(X) * T = X` identically!

### 1.3 `[HEADLINE A]` Hybrid Polarized Extraction (`polarized_hybrid_rect_extraction_left`/`_right`, `polarized_hybrid_beyond_half_nsq`, `track17_subspace_deg2_hybrid_tensor_rank_le`)
- Given `V ≤ Mat_n × Mat_n` of codimension `≤ h`, split into `(H_A, H_Bᵀ, Λ)` with `h_A + h_B ≤ h`.
- If `h_B ≤ h_A`: apply `stepB_single_side_rank_drop` + `stepB_two_sided_correction` to `H_Bᵀ` and `row_filtration_backsub_proj` to `matPerp H_A`.
- If `h_A < h_B`: apply the exact mirror (`stepB_single_side_rank_drop` + `stepB_two_sided_correction` to `H_A` and `row_filtration_backsub_proj` to `matPerp H_Bᵀ`, transposing `Φ_B, P, Q` cleanly so `P * (Φ_A X * Φ_B Y) * Q = X * Y`!).
- **Pure-`ℕ` Beyond-`n²/2` Theorem (`polarized_hybrid_beyond_half_nsq`):**
  For ANY `num, den : ℕ` with `0 < den`, `num < den`, and **`num² + 16 * den² > 24 * num * den`** (exact algebraic characterization of `num / den < 12 - 8√2 ≈ 0.68629`!):
  Explicit `g_num := min (num² + 16 * den² - 24 * num * den) (2 * den²)`, `g_den := 64 * den²` (`Track17.lean:2952`), and for ALL `n` with `64 * g_den ≤ g_num * n` and EVERY codim-`≤ h` subspace `V` with `den * h ≤ num * n²`:
  Extracts exact polarized `MM_{p, k, q}` with `p, k, q ≥ (g_num * n) / (8 * g_den) ≥ 1` (all three `Ω(n)`!).
- **Circuit Tensor-Rank Theorem & Derived Cubic-Wire Corollary (`track17_subspace_deg2_hybrid_tensor_rank_le`, `track17_subspace_deg2_two_thirds_tensor_rank_le`):**
  For any circuit `C` computing `f2MM n` whose wires drop to `IsDegLe 2` on a subspace `V` of codim `≤ h` with `den * h ≤ num * n²`, extracts `f2MMTensorRank (p * k * q) ≤ (2 * C.mcSize) ^ 3` with `p, k, q ≥ (g_num * n) / (8 * g_den)`. As an external derived corollary, combining with Track 12's `stepA_deg3_program_erasure` (`h = 2 * cubicSpanDim`; affine-stepped circuits use Track 12's separate reduction at `Track12.lean:6033–6038`) and external `ω_{𝔽₂} = 9/4` (which by tensor powering gives `R_{𝔽₂}(MM_N) ≥ N^{9/4}` for all `N ≥ 2`, forcing `2 m ≥ (p k q)^{3/4} = Ω(n^{9/4})`) yields `liminf t/n² ≥ 1/3` at the `2/3` milestone and `liminf t/n² ≥ 6 - 4√2 ≈ 0.3431` in the limit for `m = o(n^{9/4})`.
- **Pure-`A` Theorem (`polarized_pureA_extraction_all_the_way_to_nsq`):** For ANY `0 < den`, `num < den`, `8 * den ≤ (den - num) * n` (`Track17.lean:2996`), and `den * dim H_A ≤ num * n²` on `V = matPerp H_A × ⊤`, extracts `MM_{p, k, n}` with `p, k ≥ ((den - num) * n) / (8 * den)`.
- **Sharp Algebraic Parameter Walls (`oblivious_two_sided_pureA_wall_half_nsq`, `hybrid_balanced_parameter_wall`):**
  - Track 12's oblivious parameter constraints `a₁ + b ≤ n, a₂ + b ≤ n, h_A ≤ (a₁ + a₂) b` force `2 * h_A ≤ n²`.
  - For even `h` (`2 ∣ h`), the stated balanced Hybrid parameter constraints `a₁ + b ≤ n, n * (a₂ + b) + h / 2 ≤ n², h / 2 ≤ (a₁ + a₂) * b` force **`24 * h * n² ≤ h² + 16 * n⁴`** (`Track17.lean:3317–3322`, matching `h ≤ (12 - 8√2) n²`; note `stepB_single_side_rank_drop` uses `(a₁ + a₂)(b + 1)` at finite `n`, which agrees asymptotically up to `O(n)`).

---

## Section 2 — `[FRONTIER B1]` Exact Avoiding-Codimension Classification of `X * Yᵀ` Over EVERY Field `K`

1. **`matmul_codim1_hits_singular`:** Over every field `K` and `m ≥ 1`, every codim-1 hyperplane `⟨U, X⟩ + ⟨V, Y⟩ = c` (`(U, V) ≠ (0, 0)`) hits every singular `T ∈ Mat_m(K)` (`¬ IsUnit T.det`).
   - Proof: `T.det = 0 → ∃ w ≠ 0, Tᵀ *ᵥ w = 0` → `rank T ≤ m - 1` → factor `T = A₀ * B₀ᵀ` with last column of `B₀` equal to `0`! Swap `X ↔ Y` WLOG so `U ≠ 0`. Pick `v` with `U *ᵥ v ≠ 0`, extend `v` to a basis forming columns of `G ∈ GL_m(K)` with `G e_{m-1} = v`. Set `X(w) = (A₀ + w e_{m-1}ᵀ) Gᵀ`, `Y = B₀ G⁻¹`: `X(w) Yᵀ = T` identically, and `⟨U, X(w)⟩ + ⟨V, Y⟩` is non-constant affine in `w ∈ K^m`, hitting `c`!
2. **`matmul_codim1_hits_invertible`:** Over every field `K` and `m ≥ 2`, assuming `3 ≤ m ∨ ∃ c : K, c ≠ 0 ∧ c ≠ 1`, every codim-1 hyperplane hits every invertible `T ∈ Mat_m(K)`.
   - Proof: Reduce to `T = 1` via `Y ↦ T⁻ᵀ Y`. Define `f(X) = tr(A X) + tr(B X⁻¹)` on `GL_m(K)` with `(A, B) ≠ (0, 0)`.
   - For any `X ∈ GL_m(K)` and `i ≠ j`, `X (1 + t E_{i,j}) ∈ GL_m(K)` with inverse `(1 - t E_{i,j}) X⁻¹`, giving `f(X (1 + t E_{i,j})) = f(X) + t * ((A X)_{j, i} - (X⁻¹ B)_{j, i})`.
   - If `f` misses some `c`, then `A X - X⁻¹ B` is diagonal for EVERY `X ∈ GL_m(K)`.
   - Case 1 (`∃ λ : K, λ ≠ 0 ∧ λ ≠ 1 ∧ λ ≠ -1`, i.e. `|K| ≥ 4`): `X = 1` and `X = λ • 1` force `A, B` diagonal; `X = 1 + E_{i,j}` and `X = diag_i(λ) (1 + E_{i,j})` force `A_{i,i} + B_{j,j} = 0` and `λ A_{i,i} + λ⁻¹ B_{j,j} = 0`, hence `A = B = 0`!
   - Case 2 (`char K ≠ 2`, covers `|K| = 3` and all odd char!): `X = 1` gives `A - B` diagonal; `X = diag_i(-1)` forces `A_{i,j} = B_{i,j} = 0` (`i ≠ j`), so `A, B` diagonal; `X = 1 + E_{i,j}` gives `A_{i,i} + B_{j,j} = 0`; `X = swap_{i,j}` gives `A_{i,i} - B_{j,j} = 0`; since `2 ≠ 0`, `A = B = 0`!
   - Case 3 (`3 ≤ m`, covers `K = 𝔽₂` and all fields with `m ≥ 3`!): `X = 1` gives `A_{i,j} = B_{i,j}` (`i ≠ j`); for distinct `i, j, k`, `X = 1 + E_{i,j}` gives `(A(1+E_{i,j}) - (1-E_{i,j})B)_{i,k} = A_{i,k} - (B_{i,k} - B_{j,k}) = B_{j,k} = 0`, so `A, B` diagonal; then `X = 3-cycle (i j k)` has `X_{i,j} = 1, (X⁻¹)_{i,j} = 0`, forcing `A_{i,i} = 0` (and `X⁻¹` gives `B_{i,i} = 0`)!
3. **`matmul_square_codim2_avoiding_witness`:** For every field `K` and `m ≥ 2`, the codim-2 sheet `{X (m-1) 0 = 1 ∧ Y (m-1) 0 = 1}` avoids `T = diag(1,…,1,0)`.
4. **`matmul_codim1_surjective_general`, `matmul_codim1_surjective_iff`, & `matmul_square_sheet_cover_lb_sq`:** Finite-field codim-1 `iff` classification, arbitrary-field sufficiency, derived exact square `minAvoidCodim(m, m, K)` corollary (combining with `matmul_f2_m2_b2_adjugate_hyperplane_wall` and `matmul_square_codim2_avoiding_witness`), and `≥ |K|²` finite-field square sheet-cover lower bound!
5. **`affine_sheet_contains_full_row_rank` & `matmul_surjective_codim_b_sub_m_add_one_of_uncoupled`:** For every field `K` and `2 ≤ m ≤ b`, every codim-`(b - m + 1)` affine sheet with `π₁(W) ≠ ⊤ ∨ π₂(W) ≠ ⊤` is surjective onto `K^{m×m}`!

---

## Section 3 — `[FRONTIER B2]` Universal Odd-`b` Hyperbolic Sheet Covers (`≥ q^{2k} + 2`, `≤ 3 · 2^{2k-1}`, Exact `b = 3`)

1. **`alternating_nondegenerate_even_finrank`:** Strong induction on `finrank K E`: peel hyperbolic plane `span(e₁, e₂)` and restrict to `P⊥` (works in every characteristic, zero extra assumptions!).
2. **`hyperbolic_three_disjoint_max_isotropic_even`:** If `Q_b(z₀ + w) = 0` on three `b`-dim subspaces `W₁, W₂, W₃` with `W_i ⊓ W_j = ⊥` (`i ≠ j`), then `W₁ ⊕ W₂ = ⊤`, `W₃ = graph(M : W₂ →ₗ W₁)` with `M` bijective, and `B(v₁, v₂) = ω(M v₁, v₂)` is nondegenerate alternating on `W₂`, forcing `Even b`!
3. **`hyperbolic_dim_b_sheets_nonempty_inter_general` & `hyperbolic_fiber0_card_general`:** General-`𝔽_q` pairwise nonempty intersection of `b`-sheets in `Q_b⁻¹(0)` and exact count `q^{2b-1} + q^b - q^{b-1}`.
4. **`hyperbolic_odd_fiber0_cover_lb_general`:** Universal odd-`b` (`Odd b`, `3 ≤ b`) lower bound `|K|^{b - 1} + 2 ≤ I.card` over EVERY finite field `K`!
5. **`ip_f2_fiber1_dim_le_pred_walsh` & `ip_f2_odd_full_cube_cover_lb`:** 15-line pure-`ℤ` Walsh sum `∑_{x,y} (-1)^{x·y} = 2^b` gives `dim W ≤ b - 1` on `Q_b⁻¹(1)`, hence `2^b - 1` sheets for `Q_b⁻¹(1)` and **`3 · 2^{2k} + 1`** sheets for full cube `𝔽₂^{2(2k+1)}`!
6. **`ip_f2_odd_fiber0_cover_ub` & `ip_f2_b3_exact_covers`:** Explicit `3 · 2^{2k-1}` linear `(2k+1)`-sheet cover of `Q_{2k+1}⁻¹(0)` for EVERY `k ≥ 1` (`b = 2k + 1 ≥ 3`) via `GaloisField 2 (2k - 1)` Kerdock lift + `2^{2k}` linear coset sheets `S_c`, giving **EXACT `6`** (`Q_3⁻¹(0)`) and **EXACT `13`** (full cube `Q_3`) at `b = 3`!
