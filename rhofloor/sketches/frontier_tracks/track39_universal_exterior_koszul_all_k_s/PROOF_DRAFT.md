# Track 39 Proof Draft & Lean Architecture

## Module Layout (`RhoFloor/Frontier/Track39.lean`, `5,937` lines, strictly `< 6,000`)

Imports ONLY lightweight Mathlib4 + `RhoFloor.Frontier.Track23`, `Track30`, `Track35`, `Track36`.

### Section 1: Exterior Algebra `ExtAlg N` & Coordinate-Free `AlternatingMap` Bridge
1. **`ExtAlg N` (`structure ExtAlg (N : ℕ) where coeff : Finset (Fin N) → ZMod 2`):**
   - Equipped with `CommRing (ExtAlg N)`, `Module (ZMod 2) (ExtAlg N)`, and multiplication/scalar compatibility lemmas (`ExtAlg.mul_coeff`, `ExtAlg.one_coeff`, `ExtAlg.mul_comm'`, `ExtAlg.mul_assoc'`, `ExtAlg.one_mul'`, `ExtAlg.add_mul'`, `ExtAlg.smul_mul_assoc'`, `ExtAlg.mul_smul_comm'`, `ExtAlg.mul_self_of_coeff_empty_zero`, `ExtAlg.mul_self_of_isHomog_pos`).
   - Homogeneous predicate `ExtAlg.IsHomog m f := ∀ S, f.coeff S ≠ 0 → S.card = m`, closure under addition, scalar multiplication, and multiplication (`ExtAlg.isHomog_add`, `ExtAlg.isHomog_smul`, `ExtAlg.isHomog_sum`, `ExtAlg.isHomog_mul`, `ExtAlg.isHomog_prod`), plus `ExtAlg.homogSubmodule` and `ExtAlg.finrank_homogSubmodule`.
   - `q`-fold product map `qfoldWedge ω C := ∑ I : QSet s q, C I * ∏ i ∈ I.1, ω i` (using `CommRing (ExtAlg N)` so `Finset.prod` and `ExtAlg.mul_prod_eq_zero_of_mem` work natively).
2. **Coordinate-Free `AltFormOn E m := AlternatingMap (ZMod 2) E (ZMod 2) (Fin m)` & `wedgeAlt`:**
   - `(wedgeAlt α β) v := ∑ S ∈ ((Finset.univ : Finset (Fin (p + q))).powersetCard p).attach, α (v ∘ S.1.orderEmbOfFin ...) * β (v ∘ S.1ᶜ.orderEmbOfFin ...)`.
   - Proves `wedgeAlt` is an `AlternatingMap (ZMod 2) E (ZMod 2) (Fin (p + q))`, bilinear (`wedgeAlt_add_left/right`, `wedgeAlt_smul_left/right`, `wedgeAlt_sum_left/right`), and functorial (`wedgeAlt_compLinearMap`).
   - Canonical linear equivalence `altFormEquivExtHomog N m : AltFormOn (Fin N → ZMod 2) m ≃ₗ[ZMod 2] ExtAlg.homogSubmodule N m` (built from `toExtAlg` and `ofExtAlg`), proving `toExtAlg_wedgeAlt : toExtAlg (wedgeAlt α β) = toExtAlg α * toExtAlg β` and `finrank_altFormOn : finrank (ZMod 2) (AltFormOn E m) = Nat.choose (finrank (ZMod 2) E) m`.

### Section 2: Front A — Universal All-`(s, q, m)` Exterior Symplectic Koszul Rigidity & Sharp Galois Family `𝔽_{2^s}^{2k}`
1. **Regular Vectors & Adapted Basis Splitting (`exists_many_regular_vectors`, `exists_adapted_equiv_of_regular`):**
   - Given `ω : Fin s → Alt2FormOn (Fin N → ZMod 2)` with `min_rank(ω) ≥ 2s + 2` (`s ≥ 1`), `exists_many_regular_vectors` yields strictly more than `2^{N - 1}` regular vectors `v₀` (enough to force any linear map vanishing on all regular vectors to vanish identically via `linearMap_eq_zero_of_card_vanish_gt_half`).
   - For any regular vector `v₀`, `exists_adapted_equiv_of_regular` constructs a linear equivalence `e : (Fin N → ZMod 2) ≃ₗ[ZMod 2] (Fin (1 + s + M) → ZMod 2)` mapping index `0` to `v₀`, indices `1 .. s` (`embF`) to dual vectors `f_0 .. f_{s-1}` with `ω_i(v₀, f_j) = δ_{ij}`, and indices `s + 1 .. s + M` (`embH`) to a complement `H_0` of `𝔽₂·v₀` in `H = ⋂_i ker(ω_i(v₀, ·))`.
   - In `ExtAlg (1 + s + M)` under `e`: `ω_i = ExtAlg.basisElem {0} * ExtAlg.basisElem {i + 1} + ω̃_i` (`coeffA_adapted_omega`), with restricted forms `alt2FormH0` on `H_0` satisfying `min_rank ≥ min_rank(ω) - 2s`.
2. **Master Inductive Theorem `exterior_qfold_koszul_rigidity_ext_fin` (`Star(q, m)`):**
   - Strong induction on `D = q + m` (`min_rank(ω) ≥ 2(q + m - 1)s + 2`):
     - Base `m = 0` (all `q ≥ 1`): induction on `q` via adapted-basis contraction on `H_0`.
     - Base `m = 1` (all `q ≥ 1`): contract along every regular `v₀` (`exists_many_regular_vectors` + `linearMap_eq_zero_of_card_vanish_gt_half`) and invoke `m = 0`.
     - Step `m ≥ 2, q ≥ 1`: in the adapted basis `ExtAlg (1 + s + M)`, prove `Inv(0)`, `Inv(0) ⇒ Inv(1)` (via `Star(q - 1, m)` on `s - 1` forms + `exists_triv_shift_to_pushMin` / `pushMin` normalization + `Star(q + 1, m - 2)` + `Star(q, m - 2)`), and `Inv(r - 1) ⇒ Inv(r)` for `2 ≤ r ≤ m + 1` (via `Star(q, m - r + 1)` and `Star(q, m - 1 - r)`), concluding `C ∈ trivQFoldSubmodule q m ω`.
3. **Flagship All-`(s, k)` Specializations:**
   - `exterior_kform_koszul_rigidity_all_s_k` (`q = 1, m = k`, coordinate-free on arbitrary finite-dimensional `E`, threshold `2ks + 2`).
   - Exact `s = 1` Koszul complex recurrence `finrank_ker_wedgeLeftAlt2_add_two` and alternating sum formula `finrank_ker_wedgeLeftAlt2_eq_alt_sum`: `∑_{j=1}^{⌊k/2⌋} (-1)^{j-1} C(dim E, k - 2j)`.
   - Universal Galois obstruction family `galois_kform_obstruction_family_all_s_k` on `(GaloisField 2 s)^{2k} ≅ 𝔽₂^{2ks}` for EVERY `s ≥ 1, k ≥ 1` (exact `min_rank = 2ks`, `Ω = ∑_{j=0}^{k-1} X_{2j} ∧ X_{2j+1}`, `Τ = Matrix.detRowAlternating` on the `k` even coordinates, coordinate components `ω_i = b.coord i ∘ Ω` paired with dual components `τ_i = λ(b_i · Τ)` where `λ = b.coord 0`, Lagrangian witness `(e_0, e_2, …, e_{2k-2})`).
   - Exact pointwise-sharp dichotomy `exterior_kform_koszul_exact_dichotomy_all_s_k`.

### Section 3: Front B — All-Degree Boolean Bridge & Constant-Degree-`D` Unstructured `(2, d - 2)` Peeling
1. **All-Degree Boolean Derivative Bridge:**
   - `f2DerivIter_base_indep` and `topFormOn`: every `f ∈ IsDegLe k` has canonical top alternating `k`-form `topFormOn k f hf : AltFormOn E k` (`topFormOn_apply`, `topFormOn_two_eq`, `topFormOn_one_eq_linear`).
   - `f2DerivIter_mul_sum` and `f2DerivIter_mul_eq_wedgeAlt`: for every `p, q : ℕ`, `f ∈ IsDegLe p`, `g ∈ IsDegLe q`, `f2DerivIter (p + q) (f * g) x = wedgeAlt (topFormOn p f hf) (topFormOn q g hg)`.
   - `exists_isDegLe_with_topFormOn`: every `A : AltFormOn E m` is realized as `topFormOn m f hf = A` for an explicit degree-`≤ m` polynomial `f ∈ IsDegLe m`.
2. **Downward All-Degree Koszul Collapse:**
   - Reuses Track 36's `peel_alt2_span_to_min_rank_add` (`a = D - 2`, `b = t`) inside `unstructured_2D_wire_rep_on_W1` to reach `min_rank ≥ 2(D - 2)s* + 2` in `≤ (D - 2) * (t * (t + 1) / 2) + t^2 + t` cuts on `W₁`.
   - `downward_koszul_collapse_to_deg3`: under `min_rank(ω) ≥ 2(D - 2)s + 2`, any `IsDegLe 3` sum `∑_a q_a · P_a` (`P_a ∈ IsDegLe (D - 2)`) collapses identically (zero cuts!) to `∑_a L_a · q_a + ∑_a d_a · q_a` preserving vanishing support (`P_a = 0 → L_a = 0 ∧ d_a = 0`); uniqueness of `(L_a, d_a)` follows separately from `linear_quad_sum_unique`.
3. **Constant-Degree-`D` Circuit Collapse & `MM_n` / `f2MatSq` Headlines:**
   - `IsGoodDeg3Gate`, `nonDeg3GateCount`, `IsDeg3OrUnstructured2DProgram D P` (allowing either branch regardless of output degree; e.g., a degree-`≤ 3` output can arise from a `≥ 4`-degree factor whose top-degree terms cancel, such as `(1 + a + ab)(a + cd + abcd) = ab + cd + acd` over `𝔽₂`, and because `IsGoodDeg3Gate` is existential over earlier-wire affine combinations `L₁, L₂`, `nonDeg3GateCount P` counts a gate toward `t` if and only if no alternative earlier-wire degree-`≤ 3` factorization exists).
   - `unstructured_const_deg_D_collapse_to_deg3`: builds `W₂ ≤ 𝔽₂^N` (codimension `≤ (D - 2) * (t * (t + 1) / 2) + 2 * t^2 + t`) and rebuilt `P' : MCProgram N m` whose wires all satisfy `IsDegLe 3` **on `W₂`** with `degQuotDimOn P' 2 W₂ ≤ degQuotDim P 2`.
   - Headlines: `track39_const_deg_D_unstructured_mm` (`degQuotDim 2` `f2MM n`), `track39_const_deg_D_unstructured_matsq_quarter_nsq` (`5/4 n²` `f2MatSq n`).

### Section 4: Front C — Cubic × Cubic Degree-6 Rigidity (`Λ³ ∧ Λ³ → Λ⁶`)
1. `f2DerivIter_six_cubic_mul_cubic` (exact `(3, 3)` Boolean bridge).
2. `cubic_wedge_cubic_wall_4_to_9` (universal `dim ker ≥ 2` for ALL `4 ≤ N ≤ 9` and ALL nonzero `τ ∈ Λ³(𝔽₂^N)`, with honest `N = 3` boundary `dim Λ³(𝔽₂^3) = 1`).
3. `ag23_cartan_isotropic_4dim_f2_9` (explicit 4-dim `AG(2, 3)` Cartan isotropic subspace in `Λ³(𝔽₂^9)`).
4. `cubic_wedge_cubic_koszul_rigidity` (`∀ v ≠ 0, 22 ≤ sympRank(ι_v τ) ⇒ (τ ∧ u = 0 → u = 0 ∨ u = τ)` + exact `finrank ker = 1`), plus Boolean degree-6 corollary `cubic_mul_cubic_deg5_koszul_rigidity`.
5. `galois_det3_contraction_rank_exact` & `galois_det3_koszul_rigidity_all_m_ge_11` (`τ_m = λ(det)` on `(GaloisField 2 m)^3 ≅ 𝔽₂^{3m}`, where `λ = b.coord 0` is a nonzero `𝔽₂`-linear coordinate projection — valid for any nonzero `𝔽₂`-linear functional — achieving exact `∀ v ≠ 0, sympRank(ι_v τ_m) = 2m` and infinite non-vacuity for every `m ≥ 11`).
