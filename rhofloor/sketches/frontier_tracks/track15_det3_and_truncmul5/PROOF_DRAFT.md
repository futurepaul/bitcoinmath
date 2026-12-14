# Track 15 (`Track 13B`) Proof Draft — Complete Architecture of `RhoFloor/Frontier/Track15.lean`

All results in Sections I.1–I.6 and II.1–II.3 below are **formally verified** in `/home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track15.lean` (20,481 lines, zero executable `sorry`/`admit`/`native_decide`/`maxHeartbeats`, zero warnings). As noted explicitly in Section II.3, `mc_truncMul5_ge_10_of_truncMul4` and `mc_truncMul_ge_two_mul_of_truncMul4` are proved inside standalone `Track15.lean` **conditionally** on `h4 : ∀ C, C.computes (truncMul 4) → 8 ≤ C.mcSize` (so `Track15.lean` does not import `Track13.lean`).

---

## Part I. Target A — Unrestricted `7 ≤ MC(det₃) ≤ 8`

### 1. Explicit Upper Bounds (Lines 5107–5705)
- **`mc_det3_le_8` (`MC(det₃) ≤ 8`):** Uses the 5-AND bilinear `Cross₃` circuit on rows 2–3 (`p₁ = dh, p₂ = eg, p₃ = f(g+h+i), p₄ = (d+e+f)i, p₅ = (d+f)(h+i)`) to span the three `2×2` cofactors, followed by 3 outer multiplications by `a, b, c`.
- **`mc_det3_rk1_a0_le_6` (`MC(det₃|_{a=0}) ≤ 6`):** Factors `det₃|_{a=0} = d(bi + ch) + g(bf + ce)` using 4 inner products `bi, ch, bf, ce` + 2 outer products by `d, g`.
- **`mc_det3_rk1_a1_le_6` (`MC(det₃|_{a=1}) ≤ 6`):** Schur complement over `𝔽₂`:
  `(e + bd)(i + cg) + (f + cd)(h + bg) = (ei + fh) + b(di + fg) + c(dh + eg) + 2 bcdg = det₃|_{a=1}`
  using 4 inner products `bd, cg, cd, bg` + 2 `quad × quad` outer products!
- **`mc_det3_rk2_a0_le_7`, `mc_det3_rk2_a1_le_7`, `mc_det3_rk3_tr0_le_7` (`≤ 7`):** Each uses a 4-AND (non-bilinear for Rank-2, bilinear for Rank-3) realization of the 3 cofactors on rows 1–2, plus 3 outer products by row 3 (`g, h, i`).

### 2. Gate-0 `GL₃(𝔽₂) × GL₃(𝔽₂)` Orbit Reduction (`mc_det3_ge_7`, Lines 5707–6048 & 20382–20479)
Let `C` be any unrestricted `k`-AND circuit computing `det₃` with `k ≤ 6`. By strong induction on `k`:
- `k = 0`: impossible because `det₃` is not affine (`D_{e₀} D_{e₄} D_{e₈} det₃(0) = 1`).
- `k = k' + 1`: let `w ∈ 𝔽₂⁹` be the linear mask of Gate 0's left input `L₀(A) = c₀ + w · A`.
  - If `w = 0`, Gate 0 is redundant and eliminated directly via `substAffine_elim_gate0` into a `k'`-AND circuit for `det₃`.
  - If `w ≠ 0`, `gl3RowReduce_spec` constructs explicit matrices `P, Q ∈ GL₃(𝔽₂)` (`P.det = Q.det = 1`) such that `P · mat(w) · Q ∈ {matRk1, matRk2, matRk3}`. Applying the linear automorphism `T(A) = Pᵀ A Qᵀ` preserves `det₃` (`det3_gl3ActLin`) and transforms `w · T(A) = (P · mat(w) · Q) · A` (`dotProduct_gl3ActLin`).
  - Restricting to one chosen canonical affine hyperplane per rank that makes `L₀(T(A))` constant eliminates Gate 0 via `substAffine_elim_gate0`, yielding an unrestricted `(≤ 5)`-AND circuit on 8 variables computing:
    1. **Orbit 1 (`matRk1`):** `a = 0` → `det3_rk1_a0` — refuted by **`mc_det3_rk1_a0_ge_6`**.
    2. **Orbit 2 (`matRk2`):** `a + e = 1` → `det3_rk2_a1` — refuted by **`mc_det3_rk2_a1_ge_6`**.
    3. **Orbit 3 (`matRk3`):** `a + e + i = 0` → `det3_rk3_tr0` — refuted by **`mc_det3_rk3_tr0_ge_6`**.
  - Hence no circuit with `k ≤ 6` exists: **`7 ≤ C.mcSize`**.

### 3. General Cubic Machinery & Penultimate-Gate Kernel Dichotomy (Lines 6674–9505, followed by shared utilities)
For any 8-variable cubic Boolean function `f` with `HasNoLinStruct f` (no nonzero direction has affine first derivative):
- **`mcSize_ge_half_of_noLinStruct` (Line 7337):** `MC(f) ≥ 4` (any `≤ 3`-gate prefix has `dim(ker) ≥ 2`, forcing a **constant** derivative — `0` or `1`, due to free affine output terms — for every function in `wireSpan 3`, contradicting `HasNoLinStruct f` at Line 7353).
- **`penultimate_gate_kernel_dichotomy` (Line 8994):** Given an unrestricted `5`-AND circuit `C₅` for `f`, its first 3 gates `P₃` have 6 affine inputs (at most 6 linear constraints on `𝔽₂⁸`), so `P₃` has a **2-dimensional invariance subspace** `{0, h₁, h₂, h₁ + h₂}` (`Invariant (P₃.gateFun t) h` for `t ∈ {0, 1, 2}`). Analyzing the last two gates `g₃ = L₃ R₃` and `g₄ = L₄ R₄` under directional derivatives `D_{h₁}`, `D_{h₂}` forces one of **five exhaustive structural outcomes**:
  - **Case A (Parallel Last Two Gates):** `f = Q₀ + L₃ R₃ + L₄ R₄` (`Q₀, L₃, R₃, L₄, R₄ ∈ wireSpan P₃ 3`) AND both `D_{h₁} f, D_{h₂} f ∈ wireSpan P₃ 3`.
  - **Case B1 (Derivative-Implication Collapse):** There exist distinct nonzero `a, b ∈ 𝔽₂⁸` and `c₁, c₂ ∈ 𝔽₂` such that `D_a f(x) = c₁ ⇒ D_b f(x) = c₂` for all `x`.
  - **Case B2 (Constant-1 Second-Derivative Level-Set Collapse):** **`D_{h₂} D_{h₁} f = 1`** everywhere, `D_{h₁} f ∈ wireSpan P₃ 3`, and there exist `c₀ : ZMod 2` and `Q ∈ wireSpan P₃ 3` such that `f x = Q x` for all `x` with `D_{h₁} f x = c₀`!
  - **Case B3-rk2 (All Three 2-Plane Derivatives Have Rank `≤ 2`):** `quadRank (D_{h₁} f) ≤ 2`, `quadRank (D_{h₂} f) ≤ 2`, AND `quadRank (D_{h₁ + h₂} f) ≤ 2`.
  - **Case B-rk2 ("Micro-corner #1"):** `quadRank (D_{h₁} f) ≤ 2` AND `f = (R₄' + α₃)(L₃ R₃) + L₄' R₄' + Q₀` with `D_{h₁} R₄' = 0` and `D_{h₂} R₄' = 1`.

### 4. Orbit 3 Proof — `mc_det3_rk3_tr0_ge_6` (Lines 9768–10945)
`det3_rk3_tr0` (`sl₃(𝔽₂)`) has **no** rank-≤-2 nonzero derivatives at all (minimum derivative polar rank is `4` across all 255 nonzero directions), so **Cases B3-rk2 and B-rk2 are vacuously empty**.
- **Case B1:** Compressed via the 336-element `SL₃(𝔽₂)`-conjugation/transpose symmetry group to **6 orbit representatives** `{1, 2, 5, 11, 12, 79}` and verified that every pair `(a, b)` realizes all 4 values `(D_a f(x), D_b f(x)) ∈ {0, 1}²`.
- **Case B2:** Using the `D_{h₂} D_{h₁} f = 1` condition isolates the single surviving normalized representative `79`, establishes quadraticity of `Q` on its level set, and refutes it via `dual_witness_refutes_quad_on`.
- **Case A:** Using `rank4_pair_middle_wedge` and `three_gate_all_quad_span3`, any 2-plane `{h₁, h₂, h₁+h₂}` whose derivatives lie in `wireSpan P₃ 3` forces either an all-quadratic 3-gate prefix whose polar matrices vanish on a 3-dimensional affine subspace where `det3_rk3_tr0` has nonzero 3rd derivative, or a non-quadratic `g₁`/`g₂` contradiction.

### 5. Orbit 1 Proof — `mc_det3_rk1_a0_ge_6` (Lines 10947–14494, Exact `MC = 6`!)
Because `det3_rk1_a0 = d(bi + ch) + g(bf + ce)` is **linear in `(d, g)` with quadratic coefficients in `(b, c, e, f, h, i)`** (trilinear under the natural three-block partition `(d, g) × (b, c) × (e, f, h, i)`), we prove `MC ≥ 6` via a **3-step inductive descent** (independent of `penultimate_gate_kernel_dichotomy`):
1. **`mc_rk1G0_ge_4` (6 variables → `MC ≥ 4`):** Uses `no_pure_x_gate_of_homog_z_coeffs`, 5-variable affine restrictions, and the 2-gate obstruction (`mc2_cubic_has_affine_hyperplane` / `mc2_deriv_rank_le_two`).
2. **`mc_rk1F_ge_5` (7 variables → `MC ≥ 5`):** Eliminating Gate 0 on the two 7-variable slices `rk1F false` and `rk1F true` lands on 6-variable slices killed by `mc3StrictKills_sound` (which invokes `mc3_6var_obstruction`), except for two exceptional 7-variable branches handled directly via `mc_rk1G0_ge_4` at Lines 14109–14122.
3. **`mc_det3_rk1_a0_ge_6` (8 variables → `MC ≥ 6`):** Eliminating Gate 0 on `det3_rk1_a0` via its symmetry group lands on either `rk1F false` or `rk1F true`, forcing `≥ 5 + 1 = 6` AND gates.

### 6. Orbit 2 Proof — `mc_det3_rk2_a1_ge_6` (Lines 14497–20372)
`det3_rk2_a1` (`a + e = 1`) has a **unique** rank-2 nonzero derivative direction: **`e₇ = fin256ToVec 128`** (`i`-direction), with `D_{e₇} det3_rk2_a1 = b · d` (rank 2). All other 254 nonzero directions have polar rank `≥ 4`, organized into **11 orbits** plus the singleton **`{128}`** (`12` total orbits with representatives `{1, 2, 3, 4, 12, 36, 37, 39, 47, 48, 56, 128}`) under a 5-generator involutive group of affine function symmetries whose induced direction actions (`rk2GenLin 0..4`) are linear and fix `e₇`.

Applying `penultimate_gate_kernel_dichotomy` to any 5-AND circuit for `det3_rk2_a1`:
- **Case B3-rk2:** Immediately impossible since `e₇` is the unique nonzero direction of polar rank `≤ 2`, contradicting `h₁ ≠ h₂`.
- **Case B1 (`rk2_B1_all_ok`):** Compressed to the 12 orbit representatives; for each rep `r` and every `b ≠ 0, r`, all 4 values `(D_r(x), D_b(x)) ∈ {0,1}²` are witnessed within `x < 128` (verified in pure Lean kernel via `16 × 8` `List.finRange` folds).
- **Case B2 (`rk2_caseB2_kill`):** The `D_{h₂} D_{h₁} f = 1` condition isolates normalized representatives `47` and `48`; rep `47` is refuted via dual cubic witnesses (`dual_witness_refutes_quad_on`), while rep `48` additionally requires rank-4 slice analysis including the exceptional masks `8` and `10` (Lines 16382–16412).
- **Case A (`rk2_caseA_444_kill`, `rk2_caseA_ei_kill`):**
  - *Non-`e₇` planes (`rk2_caseA_444_kill`):* Every 2-plane avoiding `e₇` has all three derivatives of polar rank `≥ 4`, reducing to canonical `(4,4,4)` pairs (`rk2_caseA_444_canon_kill`) refuted by Pfaffian rank bounds and 3-var subspace contradictions (`rk2_caseA_subspace_contradict`).
  - *`e₇`-planes (`rk2_caseA_ei_kill`):* Normalizing the partner direction `h'` under the 5-generator group eliminates partners `2` and `56` because their mixed derivatives with `128` are **nonconstant** (`d` and `b` respectively, Lines 18443–18458), and eliminates every other non-`{1, 4, 48}` representative because both partner derivatives `D_{r₂}` and `D_{128 + r₂}` have polar rank `6` (impossible in a 3-gate span), leaving ONLY `r₂ ∈ {1, 4, 48}` (whose plane rank triples `(rank D_{128}, rank D_{r₂}, rank D_{128+r₂})` are `(2, 4, 6)` for `r₂ = 1` and `(2, 4, 4)` for `r₂ ∈ {4, 48}`):
    - **`r₂ = 1` (`rk2_caseA_ei_r1_kill`):** `D₁ + D₁₂₈` has rank 6, forcing all 3 gates of `P₃'` to be quadratic and splitting `polarMat D₁ = polarMat W₁ + polarMat W₂` (rank `≤ 2` each). A 5-line `pf4` identity on `{2,4,5,6}` forces one of 3 explicit 3-var subspaces (`rk2R1Iota1..3`) to annihilate all 3 gates while preserving a nonzero 3rd derivative of `det3_rk2_a1`.
    - **`r₂ ∈ {4, 48}`, all-quad `P₃'` (`rk2_caseA_ei_448_allq_kill`):** Pullback lemma `alt_pullback_zero_of_range_le_one_func` kills all 4 `(r₂, useSum)` combinations on explicit 3-var subspaces.
    - **`r₂ ∈ {4, 48}`, non-quad `P₃'` (`rk2_caseA_ei_nonquad_kill`):** `g₀ = bd + aff₀`, `g₁ = m₁(g₀ + u₁)`, `g₂ = m₂(g₀ + u₂)`. Quadraticity of `(m₁ + m₂)·bd` plus 3-var affine slices in `{b = 0, d = 0, m₁ = 0}` force `w₁, w₂` to be supported on `{0, 1, 3}` and then kill `r₂ = 4` on `ι(b,f,g)` and `r₂ = 48` on `ι(c,d,h)`.
- **Case B-rk2 ("Micro-corner #1", `rk2_caseB_rk2_kill` + `rk2_caseB_rk2_kill_d1` + `no_3gate_F0_and_Q1`):**
  1. Pin `h₁ = e₇`, differentiate along `e₇` to get `b·d = (R₄' + α₃) M₃ + c_{L₄} R₄' + c_{Q₀}`, then differentiate along `h₂` to express `M₃` in terms of `ℓ(x) = h₂[3]·b + h₂[1]·d + h₂[1]·h₂[3]` and factor `L₃ R₃ = W · M₃`.
  2. By `rk2GenLin 4` (`b ↔ d` transpose symmetry), WLOG `h₂[3] = 1` with `mode = (h₂[1] == 1) ∈ {false, true}`.
  3. Restrict to the 6-variable affine subspace `{i = 0, b = 1}` (`mode = false`) or `{i = 0, b = d}` (`mode = true`), where `R₄' + α₃ = d`, so `F₆ = d · L̃ + Q̃` with `L̃, Q̃ ∈ wireSpan P₆ 3`, forcing `D_{h₆} F₆ ∈ wireSpan P₆ 3`.
  4. Restrict further to `d = 0` (`rk2Emb5 : Vec 5 →ₗ Vec 6`), obtaining a **3-gate, 5-variable program `P₅`** computing BOTH the cubic `F₀(a,c,f,g,h) = a(fh + cg) + cg + (if mode then 0 else fg)` AND the quadratic `Q₁ = (D_{h₆} F₆)|_{d=0}`.
  5. Finite verification (`rk2_Q1_4x4_props_dec`, 64 cases) confirms that for every `mode ∈ {false, true}` and every `h₅ ∈ Fin 32`, `polarMat Q₁` restricted to `{1..4}` is nonzero, unequal to `PT := polarMat (D_{e₀} F₀)`, and satisfies `pf4(Q₁) = 1 ∨ pf4(Q₁ + PT) = 1`.
  6. **Pure-algebra 5-variable refutation (`no_3gate_F0_and_Q1`):** Splits into `IsQuad g₁` (`no_3gate_F0_and_Q1_quad1`) vs. `¬ IsQuad g₁` (`no_3gate_F0_and_Q1_nonquad1` + `no_3gate_F0_and_Q1_c0e0`), using `four_aff_mul_isCubic_imp_dep` (4-affine product cubic ⇒ linear dependence) and `isQuad_rank_le_two_eq_mul_add_aff` to refute every possible 3-gate 5-variable circuit simultaneously spanning `F₀` and `Q₁`.

---

## Part II. Target B — `TruncMul₅` (`𝔽₂[t]/(t⁵)`) & Infinite Family `TruncMulₙ`

1. **Upper Bound (`mc_truncMul5_le_11`, Line 6060):** Explicit 11-AND separated bilinear (`HasDepth1QMC`) circuit over `𝔽₂` independently found by C++ search and verified algebraically in Lean 4 (matching the known bilinear rank `R(TruncMul₅) = 11` of Cenk–Özbudak 2011 and Covanov 2019).
2. **Inductive `+2` Step (`mc_truncMul_step`, Line 6182):**
   For any `n ≥ 1`, let `C` be an unrestricted circuit computing `TruncMul_{n+1}` (`(a₀..aₙ, b₀..bₙ) ↦ (c₀..cₙ)`).
   - Partition the inputs into `y = (a₀, …, a_{n-1}, b₀, …, b_{n-1})` (the `2n` lower-degree inputs) and `z = (aₙ, bₙ)` (the 2 top-degree inputs).
   - The first `n` outputs `(c₀, …, c_{n-1}) = TruncMul_n(y)` do **not** depend on `z = (aₙ, bₙ)` at all, while the top output satisfies
     $$c_n(y, z) = a_n b_0 + b_n a_0 + \sum_{i=1}^{n-1} a_i b_{n-i}.$$
   - Because the two coefficient functions `b₀(y)` and `a₀(y)` multiplying `z = (aₙ, bₙ)` are linearly independent, our general unrestricted elimination lemma `circuit_elim_subspace` (Lines 4438–4456; corresponding in this application to Yuki Obuchi's unrestricted substitution lemma) supplies a possibly nonlinear substitution `z = f(y)` that removes **2 AND gates** simultaneously.
   - Discarding the final output `cₙ` leaves all lower coefficients `(c₀, …, c_{n-1}) = TruncMul_n(y)` completely unchanged, yielding an unrestricted `(C.mcSize - 2)`-AND circuit computing `TruncMul_n`. Thus **`MC(TruncMul_{n+1}) ≥ MC(TruncMul_n) + 2`**.
3. **Standalone & Conditional Track-13-Lift Lower Bounds (Lines 6348–6673):**
   - `mc_truncMul3_ge_5` (Line 6399): Standalone proof (`MC(TruncMul₃) ≥ 5`) via slack-one rigidity (`d = 3`, 4 quadratic products), polar-span decomposition, explicit rank certificates, and a four-coordinate weight contradiction (with Fourier estimates entering only indirectly through the earlier rigidity machinery).
   - `mc_truncMul_ge_two_mul_sub_one` (Line 6664): Standalone unconditional `MC(TruncMul_n) ≥ 2n - 1` for all `n ≥ 3` (giving standalone `mc_truncMul5_ge_9`: `MC(TruncMul₅) ≥ 9`).
   - `mc_truncMul5_ge_10_of_truncMul4` (Line 6362) & `mc_truncMul_ge_two_mul_of_truncMul4` (Line 6368): **Conditional** lift theorems inside standalone `Track15.lean` taking `h4 : ∀ C : MCCircuit 8 4, C.computes (truncMul 4) → 8 ≤ C.mcSize` and returning `10 ≤ C.mcSize` (`TruncMul₅`) and `2 * n ≤ C.mcSize` (`n ≥ 4`). Combining these with `Track13.mc_truncMul4_ge_8` requires translating both the separate `Track13.MCCircuit` vs. `Track15.MCCircuit` namespaces and the explicit 4-coefficient `Track13.truncMul4` vs. parameterized finite-sum `Track15.truncMul 4` definitions (independently kernel-checked via `lake env lean --stdin` in Review #1 and queued for the combined standalone `truncmul` package).
