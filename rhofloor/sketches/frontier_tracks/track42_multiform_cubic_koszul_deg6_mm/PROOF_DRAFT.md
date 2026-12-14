# Track 42 Proof Draft: Multi-Form Cubic × Cubic Koszul Rigidity (`Λ³ ∧ Λ³ → Λ⁶`), Sharp `N = 9 → 10` Transition, All-`s` `6s` Galois Obstruction, Zero-Cut `(3, 3) → 3` & Hybrid `(2, 2) + (3, 3)` `MM_n` Collapse, and Rim Wall 42A

Every theorem and proof below corresponds 1-to-1 with the formally verified Lean 4.36.0 proofs in:
- `rhofloor/RhoFloor/Frontier/Track42SingleForm.lean` (Front A)
- `rhofloor/RhoFloor/Frontier/Track42MultiForm.lean` (Front B)
- `rhofloor/RhoFloor/Frontier/Track42Deg6MM.lean` (Front C)
- `rhofloor/RhoFloor/Frontier/Track42.lean` (Umbrella & Master Capstone)

---

## Part I (Front A): Single-Form `Λ³ ∧ Λ³ → Λ⁶` Sharpening & Exact Minimal Dimension (`Track42SingleForm.lean`)

### Theorem A.1 (`cubic_wedge_cubic_koszul_rigidity_14`)
**Statement.** Let `E` be a finite-dimensional vector space over `𝔽₂`, and let `τ ∈ Λ³(E)` be nonzero (`τ ≠ 0`) with uniform contraction rank
$$\forall v \in E \setminus \{0\}, \qquad \operatorname{rank}(\iota_v \tau) \ge 14.$$
Then for every `u ∈ Λ³(E)` with `τ ∧ u = 0` in `Λ⁶(E)`, we have `u = 0` or `u = τ`, and consequently `dim ker(τ ∧ ·) = 1`.

**Proof (matching `Track42SingleForm.lean:358–703`).**
1. **Double-Contraction Reduction on a Codimension-`≤ 2` Subspace (`hpair`, L375–450).**
   Fix any linearly independent pair `v, w ∈ E` (`v ≠ 0`, `w ≠ 0`, `w ≠ v`). Let
   $$H_{v, w} := \ker((\iota_v \tau)(w)) \cap \ker((\iota_v u)(w)) \le E.$$
   Then `codim_E(H_{v, w}) ≤ 2`. By `contractAlt3_double_wedge33_eq_zero`, contracting `τ ∧ u = 0` successively at `v` and `w` and restricting to `H_{v, w}` kills the two linear-contraction terms, yielding the degree-4 symplectic Koszul syzygy in `Λ⁴(H_{v, w})`:
   $$(\iota_v \tau)|_{H_{v, w}} \wedge (\iota_w u)|_{H_{v, w}} + (\iota_w \tau)|_{H_{v, w}} \wedge (\iota_v u)|_{H_{v, w}} = 0.$$
   Every nonzero `𝔽₂`-combination of `(ι_v τ, ι_w τ)` is `ι_{a v + b w} τ` for `a v + b w ≠ 0`, which has rank `≥ 14` on `E`. Restricting to `H_{v, w}` (`codim ≤ 2`) drops rank by at most `2 · 2 = 4`, leaving minimum rank `≥ 14 - 4 = 10 = 2 · 2 · 2 + 2` on `H_{v, w}`. Applying Track 39's `exterior_kform_koszul_rigidity_all_s_k` (`s = 2, k = 2`) yields scalars `b, c ∈ 𝔽₂` such that
   $$(\iota_v u + b \, \iota_v \tau + c \, \iota_w \tau)|_{H_{v, w}} = 0,$$
   hence `rank(ι_v u + b ι_v τ + c ι_w τ) ≤ 2 · codim_E(H_{v, w}) ≤ 4`.
2. **Common Scalar `b₀` and Elimination of the Cross-Term `c` (`hkill` & `hall_w`, L451–577).**
   Fix any `v ≠ 0`. Whenever two vectors `w₁, w₂ ∉ {0, v}` satisfy `w₁ ≠ w₂` and `w₁ ≠ v + w₂` (so `{v, w₁, w₂}` is linearly independent), comparing their two rank-`≤ 4` bounds via `finrank_range_add_le` gives
   $$\operatorname{rank}(\iota_{(b_1 + b_2) v + c_1 w_1 + c_2 w_2} \tau) \le 4 + 4 = 8 < 14,$$
   forcing `(b₁ + b₂) v + c₁ w₁ + c₂ w₂ = 0`, hence **`b₁ = b₂` and `c₁ = c₂ = 0`** (`hkill`).
   Since `dim E ≥ 14 ≥ 3`, pick `w₀ ∉ span{v}` and `w₁ ∉ span{v, w₀}`, obtaining common scalar `b₀` with `c₀ = c₁ = 0`. Then for EVERY admissible `w ∉ {0, v}`, applying `hkill` against `w₁` (if `w ∈ {w₀, v + w₀}`) or against `w₀` (otherwise) yields the **same** scalar `b₀` and `c_w = 0`, establishing (`hall_w`, L559–577):
   $$\forall w \notin \{0, v\}, \qquad (\iota_v u + b_0 \, \iota_v \tau)|_{H_{v, w}} = 0.$$
3. **Forcing Arbitrary `(x, y)` into `H_{v, w}` via Four Linear Constraints (`hEq_b0`, L579–654).**
   To conclude `(ι_v u) = b₀ · (ι_v τ)` identically on ALL of `E`, fix arbitrary `x, y ∈ E` and define the four linear functionals `f₄ : Fin 4 → E →ₗ 𝔽₂` by
   $$f_4(0)(w) = \tau(v, w, x), \quad f_4(1)(w) = u(v, w, x), \quad f_4(2)(w) = \tau(v, w, y), \quad f_4(3)(w) = u(v, w, y).$$
   Their common kernel `W := ⋂_{i=0}^3 ker(f₄ i)` satisfies `dim W ≥ dim E - 4 ≥ 14 - 4 = 10 > 1 = dim span{v}` (by `codim_iInf_ker_le`). Hence there exists `w ∈ W \ span{v}` (`w ≠ 0, w ≠ v`). Because `f₄(i)(w) = 0` for all `i : Fin 4`, BOTH `x` and `y` belong to `H_{v, w} = ker((ι_v τ)(w)) ∩ ker((ι_v u)(w))`! Evaluating `hall_w w` on `(x, y)` directly yields `(ι_v u)(x, y) + b₀ · (ι_v τ)(x, y) = 0`, so `(ι_v u) = b₀ · (ι_v τ)` on all of `E` (`ι_v u = 0 ∨ ι_v u = ι_v τ` for every `v ∈ E`).
4. **Global Constancy of `b₀` (`L656–703`).**
   Since `ι_v τ ≠ 0` for every `v ≠ 0`, pick any `v₁ ≠ 0`. If `ι_{v₁} u = 0`, then for any `w` with `ι_w u = ι_w τ` and `w ≠ 0`, checking `ι_{v₁ + w} u ∈ {0, ι_{v₁ + w} τ}` contradicts `ι_{v₁} τ ≠ 0` and `ι_w τ ≠ 0`, forcing `ι_w u = 0` for all `w` (`u = 0`). Symmetrically, `ι_{v₁} u = ι_{v₁} τ` forces `u = τ`. Hence `u ∈ {0, τ}` and `dim ker(τ ∧ ·) = 1`. ∎

### Theorem A.2 (`galois_det3_koszul_rigidity_all_m_ge_7` & `cubic_wedge_cubic_exact_min_dim_10`)
1. **Galois `det₃` for `m ≥ 7`:** Track 39's `galois_det3_contraction_rank_exact` proves `coord₀(det_{𝔽_{2^m}})` on `(𝔽_{2^m})³ ≅ 𝔽₂^{3m}` has exact uniform contraction rank `2m`. For every `m ≥ 7`, `2m ≥ 14`, so Theorem A.1 immediately yields `dim ker = 1`.
2. **Exact `N = 9 → 10` Transition (`exists_rigid_alt3_f2_10`):**
   Consider the 9-term alternating 3-form `τ₁₀ ∈ Λ³(𝔽₂^{10})` supported on bitmasks `[7, 56, 448, 521, 530, 580, 672, 289, 194]`, i.e.:
   $$e_{012} + e_{345} + e_{678} + e_{039} + e_{149} + e_{269} + e_{579} + e_{058} + e_{167}.$$
   Let `u ∈ Λ³(𝔽₂^{10})` satisfy `τ₁₀ ∧ u = 0`, and set `u' := u + u({0,1,2}) · τ₁₀` so `u'({0,1,2}) = 0` and `τ₁₀ ∧ u' = 0`.
   The explicit 119-step table `tau10Step (i : Fin 119) = (target_i, six_i)` satisfies:
   - Each `target_i` has popcount 3, `six_i` has popcount 6, and `target_i ⊂ six_i` with `six_i \ target_i ∈ supp(τ₁₀)`.
   - For every other `a ∈ supp(τ₁₀)` with `a ⊂ six_i`, the complementary triple `six_i \ a` is either `{0,1,2}` (bitmask `7`, already zero!) or `target_j` for some strictly earlier step `j < i`.
   - The 119 triples `target_0, …, target_{118}` plus `{0,1,2}` are pairwise distinct, covering all `C(10, 3) = 120` 3-subsets of `Fin 10`.
   Strong induction on `i < 119` proves `u'(target_i) = 0` for all `i`, hence `u' = 0` and `u ∈ {0, τ₁₀}`, so `dim ker(τ₁₀ ∧ ·) = 1`. Paired with Track 39's `cubic_wedge_cubic_wall_4_to_9` (`dim ker ≥ 2` for all `4 ≤ N ≤ 9`), this establishes `N = 10` as the exact minimal ambient dimension (`≥ 4`). ∎

---

## Part II (Front B): Multi-Form Cubic × Cubic Koszul Rigidity & Universal `6s` Galois Obstruction (`Track42MultiForm.lean`)

### Auxiliary Exterior Hyperplane Lemmas
1. `restrict_ker_zero_of_wedge1_zero`: if `p : E →ₗ 𝔽₂` is nonzero and `p ∧ α = 0`, then `α|_{ker p} = 0`.
2. `restrict_iInf_ker_zero_of_sum_wedge1_zero`: if `q₁, …, q_k : E →ₗ 𝔽₂` are linearly independent and `∑_b q_b ∧ α_b = 0`, then for every `b`, `α_b|_{⋂_c ker q_c} = 0`.
3. `exists_wedge1_of_restrict_ker_zero` & `exists_sum_wedge1_of_restrict_iInf_ker_zero`: conversely, if `α|_{⋂_b ker q_b} = 0`, then `α = ∑_b q_b ∧ β_b` for explicit `(m - 1)`-forms `β_b`.

### Theorem B.1 (`multiform_lin_wedge_cubic_rigidity` & `multiform_quad_wedge_cubic_rigidity`)
1. **`Λ¹ ∧ Λ³ → Λ⁴` at `2s + 2` (`L571–613`):** Given `∑_{i=1}^s ℓ_i ∧ τ_i = 0` with uniform contraction rank `≥ 2s + 2`, pick `0 ≠ v ∈ ⋂_{i=1}^s ker ℓ_i` (possible since `dim E ≥ 2s + 2 > s`). Contracting at `v` yields `∑_i (ι_v τ_i) ∧ ℓ_i = 0` in `Λ³(E)` with `min_rank(ι_v τ) ≥ 2s + 2 = 2 · 1 · s + 2`. Track 39 (`k = 1`) forces `∀ i, ℓ_i = 0`.
2. **`Λ² ∧ Λ³ → Λ⁵` at `6s + 2` (`L627–814`, pigeonhole proof at L713–814):**
   Given `∑_{i=1}^s ω_i ∧ τ_i = 0` with uniform contraction rank `≥ 6s + 2` (ZERO rank assumption on `ω_i`!):
   - **Step 1 (Contraction onto `H_v`, L650–712):** For every `v ≠ 0`, set `H_v := ⋂_{i=1}^s ker((ω_i)(v))` (`codim_E(H_v) ≤ s`). Contracting `∑ ω_i ∧ τ_i = 0` at `v` and restricting to `H_v` kills every `ι_v ω_i`, leaving `∑_i (ω_i)|_{H_v} ∧ (ι_v τ_i)|_{H_v} = 0` in `Λ⁴(H_v)` with `min_rank((ι_v τ)|_{H_v}) ≥ (6s + 2) - 2s = 4s + 2 = 2 · 2 · s + 2`. Applying Track 39 (`k = 2`) on `H_v` gives scalars `M(v)_{ab} ∈ 𝔽₂` such that for each `a`,
     $$\bigl(\omega_a + \iota_v(\textstyle\sum_b M(v)_{ab} \tau_b)\bigr)\big|_{H_v} = 0.$$
   - **Step 2 (Pigeonhole Injectivity, L713–769):** Fix `a : Fin s`, set `mFun(v) := (M(v)_a : Fin s → 𝔽₂)` (`0` at `v = 0`), and define `BadNe := {v ∈ E : v ≠ 0 ∧ mFun(v) ≠ 0}`. Then **`mFun` is injective on `BadNe`**: if two distinct `v₁ ≠ v₂ ∈ BadNe` satisfied `mFun(v₁) = mFun(v₂) = c ≠ 0`, each of `(ω_a + ι_{v₁} τ_c)` and `(ω_a + ι_{v₂} τ_c)` vanishes on a codimension-`≤ s` subspace (`H_{v₁}`, `H_{v₂}`), hence has rank `≤ 2s`. Adding them cancels `ω_a` and gives `rank(ι_{v₁ + v₂} τ_c) ≤ 2s + 2s = 4s < 6s + 2`, contradicting the contraction-rank hypothesis at `v₁ + v₂ ≠ 0`! Because `mFun(BadNe) ⊆ (Fin s → 𝔽₂) \ {0}`, injectivity forces `|BadNe| ≤ 2^s - 1`, so `|Bad| = |{0} ∪ BadNe| ≤ 2^s`.
   - **Step 3 (Avoiding `Bad` for Arbitrary `x, y`, L770–814):** Fix arbitrary `x, y ∈ E`, and set `U := ⋂_{i=1}^s (ker((ω_i)(x)) ∩ ker((ω_i)(y)))`. By `codim_iInf_ker_le`, `dim U ≥ dim E - 2s ≥ 4s + 2 > s`, so `|U| = 2^{dim U} > 2^s ≥ |Bad|`. Pick `v ∈ U \ Bad`: then `v ≠ 0`, `mFun(v) = 0`, and (by symmetry `alt2_bilin_symm` of alternating bilinear forms over `𝔽₂`) BOTH `x, y ∈ H_v`. Evaluating `(ω_a + 0)|_{H_v} = 0` at `(x, y)` gives `ω_a(x, y) = 0`. Thus `∀ a, (ω_a).bilin = 0`. ∎

### Theorem B.2 (`multiform_cubic_wedge_cubic_koszul_rigidity`)
**Statement.** For every `s ≥ 1`, finite-dimensional `E / 𝔽₂`, and **nonzero** `τ : Fin s → AltFormOn E 3` (`τ ≠ 0`, excluding the 0-dimensional space where the rank bound holds vacuously while `ker = 0`) with
$$\forall c \in \mathbb{F}_2^s \setminus \{0\}, \forall v \in E \setminus \{0\}, \qquad \operatorname{rank}\!\left(\iota_v \Bigl(\sum_{i=1}^s c_i \tau_i\Bigr)\right) \ge 9 s^2 + 9 s + 2,$$
every syzygy `∑_{i=1}^s τ_i ∧ u_i = 0` in `Λ⁶(E)` has a symmetric scalar matrix `C_{ij} = C_{ji} ∈ 𝔽₂` with `u_i = ∑_j C_{ij} τ_j`, and `dim ker(multiWedgeAlt3 τ) = s(s + 1) / 2`.

**Proof Architecture (matching `Track42MultiForm.lean:1644–2780`).**
1. **Pointwise Contraction & Multi-Form Peeling Contradiction (`peelBudget` & `multiform_peeling_contra`, L1644–2115):**
   Fix any `v ≠ 0`. Contracting `∑_i τ_i ∧ u_i = 0` at `v` produces the degree-5 syzygy
   $$\sum_{i=1}^s (\iota_v \tau_i) \wedge u_i + \sum_{i=1}^s (\iota_v u_i) \wedge \tau_i = 0.$$
   We prove that EVERY `ι_v u_j` lies in `span_{𝔽₂}(ι_v τ_1, …, ι_v τ_s)`.
   Assume for contradiction that `span(ι_v τ, ι_v u) / span(ι_v τ)` has positive dimension `p` (`1 ≤ p ≤ s`). Extracting a basis `ζ_1, …, ζ_p` of the quotient (`reduce_extra_forms_mod_omega`) rewrites the syzygy as `∑_{i=1}^s ω_i ∧ u'_i + ∑_{b=1}^p ζ_b ∧ σ_b = 0` where `σ_b` are linearly independent nonzero combinations of `τ_1, …, τ_s`.
   Define the **peeling budget** (`L1645–1663`):
   $$B(s, p) := \sum_{q = p + 1}^{s} 3 (s + q),$$
   which satisfies `B(s, s) = 0`, the exact one-step recurrence `B(s, p) + 3(s + p) = B(s, p - 1)` for `1 ≤ p ≤ s`, antitonicity `p₁ ≤ p₂ ⇒ B(s, p₂) ≤ B(s, p₁)` (`peelBudget_mono`), and total bound `2 · B(s, 0) = 9 s² + 3 s` (`two_mul_peelBudget_zero`).
   We run strong induction on `p` (`1 ≤ p ≤ s`) with the invariant `codim_E(F) ≤ B(s, p)` (holding initially at `F = E` since `0 ≤ B(s, p)`):
   - **High-rank case:** If EVERY nonzero combination of `(ω_1, …, ω_s, ζ_1, …, ζ_p)` on `F` has rank `≥ 6 (s + p) + 2`, then Track 39 (`s + p` forms, `k = 3`) expresses `σ_0|_F = ∑_{a=1}^{s+p} γ_a ∧ Ω_a`. Picking `0 ≠ w ∈ F ∩ ⋂_a ker γ_a` forces `rank((ι_w σ_0)|_F) ≤ 2(s + p)`, contradicting `rank(ι_w σ_0) ≥ 9 s² + 9 s + 2`.
   - **Low-rank case:** Otherwise, some nonzero combination `η = ∑ a_i ω_i + ∑ d_b ζ_b` (`d ≠ 0`, since `ω` retains rank `≥ 6(s + p) + 2` on `F`) has `rank(η) = 2r < 6(s + p) + 2`, so `r ≤ 3(s + p)`. Taking a maximal isotropic subspace `I ≤ F` for `η` (`codim_F(I) ≤ r ≤ 3(s + p)`) kills `η|_I = 0`, so `codim_E(I) ≤ B(s, p) + 3(s + p) = B(s, p - 1)` and the new quotient dimension `d` satisfies `d < p`.
     - **Subcase `1 ≤ d < p` (`L2106–2114`):** Even when `d` drops by more than `1` (`d ≤ p - 1`), antitonicity `peelBudget_mono` immediately gives `codim_E(I) ≤ B(s, p - 1) ≤ B(s, d)`, closing the strong induction on `(d, I)`!
     - **Subcase `d = 0` (`L2020–2105`):** All remaining extra forms collapse into `span(ω)` on `I`. Walking step-by-step down a hyperplane chain from `F` to `I` finds the **first hyperplane drop** `F' = ker q_F ⊂ F_j` (`exists_hyperplane_drop`) where all remaining `k ≥ 1` (`k ≤ p`) extra forms collapse into `span(ω|_{F'})` simultaneously! Because `B(s, p - 1) + k ≤ B(s, 0) + 1` and `2 · B(s, 0) = 9 s² + 3 s`, `hyperplane_collapse_step1_cancel_p` cancels `q_F` using Track 39 (`s` forms, `k = 3`, threshold `6s + 2`), reducing to a degree-4 syzygy `∑ ω_i|_{F'} ∧ β_i + ∑ q_b ∧ σ_b|_{F'} = 0` on `F'` with linearly independent `q_1, …, q_k`. Then `hyperplane_collapse_step2_on_ker` restricts to `K = ⋂_b ker q_b ≤ F'` (`codim_{F'}(K) ≤ k`), applies Track 39 (`s` forms, `k = 2`, threshold `4s + 2`) on `K` to cancel `β_i`, extracts `σ_0|_K = ∑_i γ_{i0} ∧ ω_i|_K`, and picks `0 ≠ w ∈ K ∩ ⋂_i ker γ_{i0}` to get `rank((ι_w σ_0)|_K) ≤ 2s`, contradicting `rank(ι_w σ_0) ≥ 9 s² + 9 s + 2`!
2. **Global Constancy (`multiform_cubic_global_constancy`, L2230–2555):**
   Thus for every `v ≠ 0` and every `i`, `ι_v u_i = ∑_j c_{ij}(v) ι_v τ_j` (unique by linear independence of `ι_v τ`). Applying linearity of `v ↦ ι_v` on `v, w, v + w` (via `Track39.linearMap_eq_zero_of_card_vanish_gt_half`) proves `c_{ij}(v) = C_{ij}` is globally constant across all `v ≠ 0`, hence `u_i = ∑_j C_{ij} τ_j` identically.
3. **Symmetry of `C_{ij}` via Track 39 Degree-3 Rigidity (`multiform_cubic_symm`, L2560–2624):**
   Set `D_{ij} := C_{ij} + C_{ji}` (so `D_{ii} = 0` and `D_{ij} = D_{ji}`). Substituting `u_i = ∑_j C_{ij} τ_j` into `∑_i τ_i ∧ u_i = 0` and splitting into diagonal / upper / lower triangles yields `∑_{i < j} D_{ij} (τ_i ∧ τ_j) = 0`. Contracting at any `v₀ ≠ 0` yields the degree-5 syzygy
   $$\sum_{i=1}^s (\iota_{v_0} \tau_i) \wedge \Bigl(\sum_{j=1}^s D_{ij} \tau_j\Bigr) = 0.$$
   Since `min_rank(ι_{v₀} τ) ≥ 9 s² + 9 s + 2 ≥ 6 s + 2 = 2 · 3 · s + 2`, applying **Track 39's `exterior_kform_koszul_rigidity_all_s_k` (`k = 3`, L2601)** produces 1-forms `A_{ik}` (`ℓ_{ik} := alt1ToLin (A_{ik})`) with `∑_j D_{ij} τ_j = ∑_k ℓ_{ik} ∧ (ι_{v₀} τ_k)`. If `D_i ≠ 0` for some `i`, picking `0 ≠ w ∈ ⋂_{k=1}^s ker(ℓ_{ik})` (`dim E > s`) forces `rank(ι_w(∑_j D_{ij} τ_j)) ≤ 2s < 9 s² + 9 s + 2`, contradiction! Hence `∀ i j, D_{ij} = 0`, i.e. `C_{ij} = C_{ji}`.
4. **Exact Kernel Dimension `s(s + 1)/2`:**
   Linear independence of `τ_1, …, τ_s` implies the map from symmetric `s × s` matrices over `𝔽₂` (dimension `s(s + 1)/2` via `card_upper_tri`) to `ker(multiWedgeAlt3 τ)` is a linear isomorphism. ∎

### Theorem B.3 (`galois_det3_multiform_koszul_rigidity` & `galois_cubic_obstruction_family_all_s`)
1. **Infinite Multi-Form Witness (`galois_det3_multiform_koszul_rigidity`):**
   Take `L = GaloisField 2 m` (`m ≥ s`, `9 s² + 9 s + 2 ≤ 2 m`), `V = L³ ≅ 𝔽₂^{3m}`, `𝔽₂`-basis `b` of `L`, and `τ_i := b.coord i ∘ det_L`. Any nonzero combination `∑_i c_i τ_i` equals `lam ∘ det_L` for a nonzero `𝔽₂`-linear functional `lam = ∑_i c_i • b.coord i ≠ 0`, whose contraction rank at every `v ≠ 0` is **exact `2m`** (`det3_contraction_rank_exact_of_functional`). Theorem B.2 applies directly.
2. **Universal All-`s` Galois `6s` Obstruction (`galois_cubic_obstruction_family_all_s`, L3005–3470):**
   For every `s ≥ 1`, let `L = GaloisField 2 (3 s)` and let `K := {x ∈ L : x^{2^s} = x} ≅ 𝔽_{2^s}` (`[L : K] = 3`). Let `bL` be a `K`-basis of `L` (`|bL| = 3`), `lamK := bL.coord 0 : L →ₗ[K] K`, `bK` an `𝔽₂`-basis of `K` (`|bK| = s`), and `lam0 := bK.coord 0 : K →ₗ[𝔽₂] 𝔽₂`. On `V = L³ ≅ 𝔽₂^{9s}`, define:
   - `τ_i(w) := bK.coord i (lamK (det_L w))` (`i : Fin s`),
   - `u_i(w) := lam0 (bK i · U_K w)`, where `U_K(w) := det_K(bL.coord j (w_a 0))` (the `K`-determinant of the `K`-coordinates of column `0` of `w`).
   Then:
   - **Exact rank `6s`:** Every nonzero `∑ c_i τ_i` is `lamC ∘ det_L` for a nonzero `𝔽₂`-functional `lamC` on `L`, hence has exact uniform contraction rank `2 · (3s) = 6s` for EVERY `c ≠ 0` and EVERY `v ≠ 0`.
   - **Exact syzygy `∑_i τ_i ∧ u_i = 0` (`L3192–3379`):** By dual pairing `∑_i bK.coord i x · lam0(bK i · y) = lam0(x · y)`, the `𝔽₂`-syzygy reduces to `lam0` applied to the `K`-valued identity `∑_{|S|=3} lamK(det_L(v|_S)) · U_K(v|_{Sᶜ}) = 0`. Cofactor-expanding `det_L` along column `0` pairs `(S, r)` bijectively with `(P = S \ {S_r}, qIdx ∈ Pᶜ)`, producing for each 2-subset `P` the inner sum
     $$\sum_{q \in \operatorname{Fin} 4} \operatorname{lamK}\bigl(v(P^c_q)_0 \cdot \operatorname{cof2}(P)\bigr) \cdot U_K\bigl(v(P^c \setminus \{P^c_q\})\bigr).$$
     Crucially, because `cof2(P) ∈ L` (not in `K`!), `cof2(P)` cannot be pulled outside the `K`-linear map `lamK : L →ₗ[K] K`. Instead (`hlin`, L3364–3379), expanding any `x ∈ L` in the `K`-basis `bL` as `x = ∑_{j=0}^2 (bL.coord j x) • bL j` expresses the `K`-linear functional `x ↦ lamK(x · cof2(P))` as
     $$\operatorname{lamK}\bigl(x \cdot \operatorname{cof2}(P)\bigr) = \sum_{j=0}^{2} \operatorname{lamK}\bigl(bL_j \cdot \operatorname{cof2}(P)\bigr) \cdot \operatorname{bL.coord}_j(x),$$
     where each scalar `lamK(bL_j · cof2(P))` now lies in `K` and factors outside the sum over `q : Fin 4`! For each `j : Fin 3`, the remaining `K`-valued sum `∑_{q : Fin 4} bL.coord_j(v(Pᶜ_q)_0) · U_K(v(Pᶜ \ {Pᶜ_q}))` is a `4 × 4` determinant over `K` with column `j` repeated (`det4_repeated_col_sum_zero`), which vanishes identically in `K`!
   - **Strict non-Koszulness:** Choosing `k₀ ∈ K` with `lam0(bK 0 · k₀) = 1` and evaluating on the triple `((k₀ · bL 0, 0, 0), (bL 1, 0, 0), (bL 2, 0, 0))` (columns 1 and 2 identically zero!) gives `det_L = 0` (so `τ_i = 0` for all `i`) while `U_K = k₀`, so `u_0 = lam0(bK 0 · k₀) = 1`. Thus `¬ ∃ C, ∀ i, u_i = ∑_j C_{ij} τ_j`. ∎

---

## Part III (Front C): Zero-Cut `(3, 3) → 3` & Hybrid `(2, 2) + (3, 3)` `MM_n` Collapse + Rim Wall 42A (`Track42Deg6MM.lean`)

### Theorem C.1 (`multiform_cubic_mul_cubic_deg3_zero_cut_collapse`)
**Proof.** Suppose `c_1, …, c_s, d_1, …, d_s ∈ IsDegLe 3` on `E`, `topFormOn 3 (c_i)` satisfies the sufficient uniform contraction rank `≥ cubicKoszulRankBound s` (`14` if `s ≤ 1`, `9 s² + 9 s + 2` if `s ≥ 2`), and `∑ c_i d_i ∈ IsDegLe 3`.
1. **Stage 1 (`6 → (2, 3)`, `multiform_cubic_mul_cubic_deg5_collapse`):** Since `∑ c_i d_i ∈ IsDegLe 5`, Theorem A.1 (`s = 1`) or Theorem B.2 (`s ≥ 2`) produces symmetric `C_{ij} = C_{ji}` with `topFormOn 3 (d_i) = ∑_j C_{ij} topFormOn 3 (c_j)` (handling the trivial 0-dimensional space `∀ v, v = 0` directly by `C = 0, q = d`). Thus `q_i := d_i + ∑_j C_{ij} c_j ∈ IsDegLe 2`. Because `c_i² = c_i` and `c_i c_j + c_j c_i = 0` over `𝔽₂`,
   $$\sum_{i=1}^s c_i d_i = \sum_{i=1}^s C_{ii} c_i + \sum_{i=1}^s q_i c_i.$$
   Moreover, if `d_i = 0`, linear independence of `topFormOn 3 (c_j)` forces `∀ j, C_{ij} = 0` and `q_i = 0`.
2. **Stage 2 (`(2, 3) → (1, 3)`, `multiform_quad_mul_cubic_deg4_collapse`):** Since `∑ q_i c_i = ∑ c_i d_i + ∑ C_{ii} c_i ∈ IsDegLe 3 ⊆ IsDegLe 4` and `6s + 2 ≤ cubicKoszulRankBound s`, Theorem B.1 (`Λ² ∧ Λ³ → Λ⁵`) kills `polarForm (q_i) = 0`, forcing `∀ i, IsDegLe 1 (q_i)`.
3. **Stage 3 (`(1, 3) → 3`, `multiform_lin_mul_cubic_deg3_collapse`):** Writing `q_i(x) = L_i(x) + e_i` and applying Theorem B.1 (`Λ¹ ∧ Λ³ → Λ⁴`, `2s + 2 ≤ cubicKoszulRankBound s`) kills `∀ i, L_i = 0` globally on `E`. Setting `coeff_i := C_{ii} + e_i` gives `∑ c_i d_i = ∑ coeff_i · c_i` identically on ALL of `E` with ZERO cuts and `d_i = 0 ⇒ coeff_i = 0`. ∎

### Theorem C.2 (`deg6_cubic_cubic_zero_cut_collapse_to_deg3`, `track42_deg6_cubic_cubic_mm`, `track42_deg6_cubic_cubic_matsq_quarter_nsq`)
Given `IsDeg3OrHighRankCubicCubicProgram P` (existential earlier-wire `IsDegLe 3` factorizations `c_g · d_g` for every non-good gate `g ∈ G := {g | ¬ IsGoodDeg3Gate P g}` whose chosen left cubic operands `{c_g : g ∈ G}` satisfy uniform contraction rank `≥ cubicKoszulRankBound |G|` across every nonzero linear combination):
- Partition the wires into `IsGoodWire42 P` (inputs + `IsGoodDeg3Gate`) and the `(3, 3)` gates `G`. Any globally `IsDegLe 3` affine wire combination `c₀ + ∑ α_j w_j` supported on wires `< idx` splits directly into `(good wires) + ∑_{κ ∈ G} cOp κ · (α_{N + g_κ} dOp κ)`.
- Theorem C.1 replaces the `(3, 3)` sum with `∑_{κ ∈ G} coeff_κ · cOp κ` where `coeff_κ = 0` whenever `N + g_κ ≥ idx` (since `α_{N + g_κ} = 0`), enabling immediate strong induction on `idx` with **ZERO subspace cuts**.
- Rebuilding all good gates (and zeroing non-good high-degree gates) yields a pure `IsDegLe 3` program `P'` on ALL of `𝔽₂^N` satisfying `degQuotDim P' 2 ≤ degQuotDim P 2` that re-expresses every globally `IsDegLe 3` affine wire combination identically on `𝔽₂^N`. Feeding `P'` directly into Track 30's `deg3_non_erasure_one_cut_peeling` and `separable_polarForm_*` gives `track42_deg6_cubic_cubic_mm` and `track42_deg6_cubic_cubic_matsq_quarter_nsq` with **zero extra codimension loss**. ∎

### Theorem C.3 (`hybrid_lin_cubic_plus_quad_quad_decoupling`, `hybrid_deg6_cubic_and_deg4_collapse_to_deg3`, `track42_hybrid_deg6_deg4_mm`, `track42_hybrid_deg6_deg4_matsq_quarter_nsq`)
1. **Hybrid `(1, 3) + (2, 2)` Decoupling:** Given `∑_{i=1}^{s₂} ω_i ∧ η_i + ∑_{a=1}^{s₆} L_a ∧ τ_a = 0` in `Λ⁴(W)` with `min_rank(ω) ≥ 4 s₂ + 2 s₆ + 2` and uniform contraction rank `≥ 2 s₂ + 2 s₆ + 2` for `τ`: if some `L_{a₀} ≠ 0`, extract a basis `q'_1, …, q'_k` (`1 ≤ k ≤ s₆`) of `span(L)` via `chronological_basis_subset`, rewrite `∑ L_a ∧ τ_a = ∑ q'_b ∧ σ'_b` with `σ'_0` a nonzero combination of `τ`, and invoke `hyperplane_collapse_step2_on_ker` directly on `W` to obtain `K ≤ W` (`codim ≤ k ≤ s₆`) and `0 ≠ w ∈ K` with `rank((ι_w σ'_0)|_K) ≤ 2 s₂`, whence `rank(ι_w σ'_0) ≤ 2 s₂ + 2 s₆ < 2 s₂ + 2 s₆ + 2`, contradiction! Hence `∀ a, L_a = 0`.
2. **Simultaneous `(2, 2) + (3, 3)` Circuit Collapse:** Given `IsDeg3OrHybridDeg4AndHighRankDeg6Program t₂ t₆ P` (non-good gates partitioned into `G₂`, `|G₂| ≤ t₂`, existential earlier-wire `(2, 2)` factorizations with zero rank cap, and `G₆`, `|G₆| ≤ t₆`, existential earlier-wire `(3, 3)` factorizations whose chosen left cubic operands satisfy uniform contraction rank `≥ hybridCubicRankBound t₂ t₆` across every nonzero linear combination), peel the `≤ t₂` quadratic operands via `peel_alt2_span_to_min_rank_add` (`mult = 2, bonus = t₂ + t₆`) plus `≤ t₂` affine-tail cuts to `W₁` (`codim(W₁) ≤ 2 t₂² + t₂ t₆ + 2 t₂`). On `W₁`, `ωJ` retains rank `≥ 4 s₂ + 2 s₆ + 2`, while `cJ` retains contraction rank `≥ max(cubicKoszulRankBound s₆, 2 s₂ + 2 s₆ + 2)`. Every `IsDegLe 3` wire combination collapses simultaneously via Stages 1–2–3 (decoupling `(3, 3)` with ZERO linear terms) + Track 39's `downward_koszul_collapse_to_deg3 (D := 4)` (leaving linear multipliers ONLY on the `s₂` quadratics, killed on `W₂ ≤ W₁` of `codim ≤ t₂(t₂ + t₆)`). Rebuilding all good gates (zeroing non-good gates) produces a pure `IsDegLe 3` program `P'` on `W₂` (total codimension `≤ 3 t₂² + 2 t₂ t₆ + 2 t₂`, `degQuotDimOn P' 2 W₂ ≤ degQuotDim P 2`) that re-expresses every globally `IsDegLe 3` affine wire combination on `W₂`, feeding straight into Track 30's `MM_n` and `f2MatSq` extractors. ∎

### Theorem C.4 (Rim Wall 42A — `low_contraction_rank_cubic_unbounded_kill_codim`)
For any `m ≥ 1`, let `τ₂ ∈ Λ³(𝔽₂^{3m})` be the `s = 1` Galois `det₃` form with exact uniform contraction rank `2m` (`galois_det3_multiform_contraction_rank_exact 1 m`), and define `τ := (det₃ ∘ π₁) + (τ₂ ∘ π₂)` on `𝔽₂^{3 + 3m} = 𝔽₂³ ⊕ 𝔽₂^{3m}`.
1. For `v₀ = e₀ ∈ 𝔽₂³ ⊕ {0}`, `π₂ v₀ = 0`, so `(ι_{v₀} τ)(x, y) = x₁ y₂ + x₂ y₁`, which has exact rank **`2`**.
2. For ANY subspace `W ≤ 𝔽₂^{3 + 3m}` with `codim(W) < m`, let `U := W.comap ι₂ ≤ 𝔽₂^{3m}`. By Grassmann's formula on `W ∩ range(ι₂)`, `3m - dim U ≤ codim(W) < m`, so `dim U > 2m > 0`. Pick any `0 ≠ u ∈ U`; since `rank(ι_u τ₂) = 2m`, restricting to `U` preserves rank `≥ 2m - 2(3m - dim U) ≥ 2 > 0`, yielding `y, z ∈ U` with `τ(ι₂ u, ι₂ y, ι₂ z) = τ₂(u, y, z) ≠ 0`, hence `τ|_W ≠ 0`. This disproves any universal bounded-codimension annihilation guarantee for cubics possessing a rank-`2` contraction (even though decomposable cubics such as `e₀ ∧ e₁ ∧ e₂` vanish on a single hyperplane). ∎
