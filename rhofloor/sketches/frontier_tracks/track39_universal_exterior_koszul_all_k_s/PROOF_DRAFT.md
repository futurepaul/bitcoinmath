# Track 39 Proof Draft & Lean Architecture

## Module Layout (`RhoFloor/Frontier/Track39.lean`, strictly `< 6,000` lines)

Imports ONLY lightweight Mathlib4 + `RhoFloor.Frontier.Track23`, `Track30`, `Track35`, `Track36`.

### Section 1: Exterior Algebra `ExtAlg N` & Coordinate-Free `AlternatingMap` Bridge
1. **`ExtAlg N := Finset (Fin N) → ZMod 2`:**
   - Commutative `ZMod 2`-algebra with product `(extMul f g) U = ∑ S ∈ U.powerset, f S * g (U \ S)` and unit `extOne U = if U = ∅ then 1 else 0`.
   - Core laws: `extMul_comm`, `extMul_assoc`, `extMul_add_left/right`, `extMul_smul_left/right`, `extMul_one`, `extMul_self_of_empty_zero` (`f ∅ = 0 → extMul f f = 0`).
   - Homogeneous predicate `IsHomog m f := ∀ S, f S ≠ 0 → S.card = m`, closure under addition, scalar mult, and `extMul` (`p + q`).
   - Product over `I : Finset (Fin s)`: `extProd ω I := I.prod (fun i => ω i)` (using the `CommRing (ExtAlg N)` instance so `Finset.prod` works natively with `Finset.prod_insert`, `mul_self = 0`, etc.!).
2. **Coordinate-Free `AltFormOn E m := AlternatingMap (ZMod 2) E (ZMod 2) (Fin m)` & `wedgeAlt`:**
   - `(wedgeAlt α β) v := ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (p + q)) => S.card = p), α (v ∘ S.orderEmbOfFin ...) * β (v ∘ Sᶜ.orderEmbOfFin ...)`.
   - Prove `wedgeAlt` is an `AlternatingMap (ZMod 2) E (ZMod 2) (Fin (p + q))` (multilinearity + alternating via pairing transpositions that swap two equal entries!).
   - Canonical linear equivalence `altFormEquivExtHomog N m : AltFormOn (Fin N → ZMod 2) m ≃ₗ[ZMod 2] ExtHomog N m` (evaluation on strictly increasing standard basis vectors `S.orderEmbOfFin`), proving `toExtAlg (wedgeAlt α β) = extMul (toExtAlg α) (toExtAlg β)`!
   - For any finite-dimensional `E` and any basis `b : Basis (Fin N) (ZMod 2) E`, transport `AltFormOn E m` to `ExtHomog N m` preserving `wedgeAlt` and `sympRank`!

### Section 2: Front A — Universal All-`(s, q, m)` Exterior Symplectic Koszul Rigidity & Sharp Galois Family `𝔽_{2^s}^{2k}`
1. **Regular Vector & Adapted Basis Splitting (`exists_adapted_basis_of_min_rank`):**
   - Given `ω : Fin s → Alt2FormOn E` with `min_rank(ω) ≥ 2s + 2` (`s ≥ 1`), pick a regular vector `e ∈ E` (from `|Reg| > 2^{N - 1}`), dual vectors `f : Fin s → E` with `ω_i(e, f_j) = δ_{ij}`, and a complement basis `h : Fin (N - s - 1) → H_0` of `𝔽₂·e` in `H = ⋂_i ker(ω_i(e, ·))`.
   - Combine into a `Basis (Fin N) (ZMod 2) E` where index `0` is `e`, indices `1 .. s` are `f_0 .. f_{s-1}`, and indices `s + 1 .. N - 1` are `H_0`!
   - In `ExtAlg N` under this basis:
     - `ω_i = ε * φ_i + ω̃_i` where `ε = extSingle {0}`, `φ_i = extSingle {i + 1}`, and `ω̃_i` has zero `0`-support (`∀ S, 0 ∈ S → ω̃_i S = 0`), with `ω_i^0` = restriction to `{s + 1 .. N - 1}` having `min_rank(ω^0) ≥ min_rank(ω) - 2s`!
2. **Master Inductive Theorem `exterior_qfold_koszul_rigidity` (`Star(q, m)`):**
   - Strong induction on `D = q + m`:
     - Base `m = 0` (all `q ≥ 1`): induction on `q` via contraction with `(v₀, w_a)` on `H_{v₀}`.
     - Base `m = 1` (all `q ≥ 1`): contract with every regular `v₀ ∈ Reg` (`|Reg| > 2^{N - 1}`) on `H_{v₀}` and invoke `m = 0`.
     - Step `m ≥ 2, q ≥ 1`: in the adapted basis `ExtAlg N`, prove `Inv(0)`, `Inv(0) ⇒ Inv(1)` (via `Star(q - 1, m)` on `s - 1` forms + Type-1/Type-2 normalization to `F_J` + `Star(q + 1, m - 2)` + `Star(q, m - 2)`), `Inv(r - 1) ⇒ Inv(r)` for `2 ≤ r ≤ m + 1` (via `Star(q, m - r + 1)` and `Star(q, m - 1 - r)`), concluding `C ∈ Triv_{q, m}(ω)`.
3. **Flagship All-`(s, k)` Specializations:**
   - `exterior_kform_koszul_rigidity_all_s_k` (`q = 1, m = k`, threshold `2ks + 2`).
   - Exact `s = 1` all-`k` kernel dimension formula `finrank_s1_syzygy_eq`: alternating sum `∑_{j=1}^{⌊k/2⌋} (-1)^{j-1} C(N, k - 2j)`.
   - Universal Galois obstruction family `galois_kform_obstruction_family_all_s_k` on `(GaloisField 2 s)^{2k} ≅ 𝔽₂^{2ks}` for EVERY `s ≥ 1, k ≥ 1` (exact `min_rank = 2ks`, `Ω = ∑_{j=0}^{k-1} X_{2j} ∧ X_{2j+1}`, `Τ = det(X_{2b}(v_a))`, Lagrangian witness `(e_0, e_2, ..., e_{2k-2})`).
   - Exact pointwise-sharp dichotomy `exterior_kform_koszul_exact_dichotomy_all_s_k`.

### Section 3: Front B — All-Degree Boolean Bridge & Constant-Degree-`D` Unstructured `(2, d - 2)` Peeling
1. **All-Degree Boolean Derivative Bridge:**
   - `f2DerivIter_eq_altFormOn_of_isDegLe`: every `f ∈ IsDegLe k` has canonical top alternating `k`-form `topForm_k f : AltFormOn E k`.
   - `f2DerivIter_mul_eq_wedgeAlt`: for `f ∈ IsDegLe p`, `g ∈ IsDegLe q`, `f2DerivIter (p + q) (f * g) = wedgeAlt (topForm p f) (topForm q g)`.
   - `sum_quad_mul_degk_isDegLe_iff_syzygy`: `IsDegLe (k + 1) (∑_i q_i * p_i) ↔ ∑_i ω_i ∧ τ_i = 0` in `Λ^{k+2}(E)`.
   - `exists_isDegLe_with_topForm`: every `A : AltFormOn E m` is realized as `topForm_m f` for an explicit ANF polynomial `f ∈ IsDegLe m`!
2. **Downward All-Degree Koszul Collapse:**
   - `peel_alt2_span_to_min_rank_offset`: generalizes Track 35's peeling to target `2 * mult * s* + 2 * offset + 2` in `≤ mult * s(s+1)/2 + offset * s` cuts.
   - `downward_koszul_collapse_to_deg3`: under `min_rank(ω) ≥ 2(D - 2)s* + 2`, any `∑_a q_a · P_a ∈ IsDegLe 3` (`P_a ∈ IsDegLe (D - 2)`) collapses identically on `W₁` to unique `∑_a L_a · q_a + ∑_a d_a · q_a`, preserving chronological support!
3. **Constant-Degree-`D` Circuit Collapse & `MM_n` / `f2MatSq` Headlines:**
   - `IsDeg3OrUnstructured2DProgram D P`.
   - `unstructured_const_deg_D_collapse_to_deg3`: builds `W₂` (codim `≤ (D - 2) * (t * (t + 1) / 2) + 2 * t^2 + t`) and pure deg-3 `P'` (`m = C.mcSize`).
   - Headlines: `track39_const_deg_D_unstructured_mm` (`degQuotDim 2` `f2MM n`), `track39_const_deg_D_unstructured_matsq_quarter_nsq` (`5/4 n²` `f2MatSq n`).

### Section 4: Front C — Cubic × Cubic Degree-6 Rigidity (`Λ³ ∧ Λ³ → Λ⁶`)
1. `f2DerivIter_six_cubic_mul_cubic` (exact `(3, 3)` Boolean bridge).
2. `cubic_wedge_cubic_wall_4_to_9` (universal `dim ker ≥ 2` for ALL `4 ≤ N ≤ 9` and ALL nonzero `τ ∈ Λ³(𝔽₂^N)`, with honest `N = 3` boundary `dim Λ³(𝔽₂^3) = 1`).
3. `ag23_cartan_isotropic_4dim_f2_9` (explicit 4-dim `AG(2, 3)` Cartan isotropic subspace in `Λ³(𝔽₂^9)`).
4. `cubic_wedge_cubic_koszul_rigidity` (`∀ v ≠ 0, 22 ≤ sympRank(ι_v τ) ⇒ (τ ∧ u = 0 → u = 0 ∨ u = τ)` + exact `finrank ker = 1`), plus Boolean degree-6 corollary `cubic_mul_cubic_deg5_koszul_rigidity`.
5. `galois_det3_contraction_rank_exact` & `galois_det3_koszul_rigidity_all_m_ge_11` (`τ_m = tr(det)` on `(GaloisField 2 m)^3 ≅ 𝔽₂^{3m}` has `∀ v ≠ 0, sympRank(ι_v τ_m) = 2m`, yielding infinite non-vacuity for every `m ≥ 11`).
