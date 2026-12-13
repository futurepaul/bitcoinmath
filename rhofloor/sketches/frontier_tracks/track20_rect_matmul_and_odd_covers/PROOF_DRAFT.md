# Track 20 Proof Draft (`Track 17B`)

Every proof below maps 1-to-1 to an unconditional Lean 4 theorem in [`RhoFloor/Frontier/Track20.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track20.lean) (Mathlib4-only, zero `sorry`, zero custom axioms).

---

## Part 1: Front 1 (Fence B1) — Rectangular `X * Yᵀ` Avoiding Codimension (`2 ≤ m < b`, Every Field `K`)

### 1.1 Rank-1 Column-Space Rigidity (`rank_one_rigidity_of_hits_all_m_subspaces`)
**Statement.** Let `K` be any field, `1 ≤ m < b`, and `V ≤ Matrix (Fin m) (Fin b) K` with `finrank K V = b - m + 1`. Suppose that for every `m`-dimensional subspace `S ≤ (Fin b → K)`, there exists `M ∈ V`, `M ≠ 0`, with `∀ i : Fin m, M i ∈ S`. Then there exists `u : Fin m → K`, `u ≠ 0`, such that for every `M ∈ V`, there exists `w : Fin b → K` with `∀ i j, M i j = u i * w j`.

**Proof.**
1. *Row-filtration avoidance lemma (`exists_m_subspace_avoiding_of_finrank_le`):* For any `1 ≤ m' ≤ b'` and any subspace `U ≤ K^{m' × b'}` with `finrank K U ≤ b' - m'`, Track 17's row filtration produces `H ≤ K^{b'}` of dimension `≤ b' - m'` such that every nonzero `M ∈ U` has some row `M i ∈ H \ {0}`. Picking any `m'`-dimensional subspace `S ≤ K^{b'}` with `S ⊓ H = ⊥` (exists since `dim H + m' ≤ b'`), NO nonzero `M ∈ U` has all rows in `S`.
2. *Pointwise column-rank `≤ 1`:* Fix any `n₀ : Fin b → K`, `n₀ ≠ 0`. Consider `eval : V →ₗ (Fin m → K)`, `M ↦ M *ᵥ n₀`, with kernel `V₀ = {M ∈ V | M *ᵥ n₀ = 0}`. Notice `M *ᵥ n₀ = 0 ↔ ∀ i, M i ∈ n₀⊥`, where `n₀⊥ = {v | dotProduct v n₀ = 0}` has `finrank = b - 1 ≥ m`. Identifying `n₀⊥ ≃ₗ (Fin (b - 1) → K)` maps `V₀` injectively into `U ≤ K^{m × (b - 1)}` such that every `m`-subspace `S' ≤ K^{b - 1}` contains all rows of some nonzero `M' ∈ U` (pulling `S'` back to an `m`-subspace `S ≤ n₀⊥ ≤ K^b`). By Step 1, `finrank K V₀ > (b - 1) - m = b - m - 1`, so `finrank K V₀ ≥ b - m`. By rank-nullity, `finrank K (range eval) = finrank K V - finrank K V₀ ≤ (b - m + 1) - (b - m) = 1`.
3. *Every `M ∈ V` has rank `≤ 1`:* Suppose `M₁ ∈ V` has `v₁ = M₁ *ᵥ n₁` and `v₂ = M₁ *ᵥ n₂` linearly independent. Since `finrank V = b - m + 1 ≥ 2`, choose `M₂ ∈ V` not in `K · M₁`. By Step 2 at `n₁, n₂, n₁ + n₂`, we get `M₂ *ᵥ n₁ = λ₁ • v₁`, `M₂ *ᵥ n₂ = λ₂ • v₂`, and `λ₁ • v₁ + λ₂ • v₂ = μ • (v₁ + v₂)`, forcing `λ₁ = λ₂`. Set `M₃ := M₂ - λ₁ • M₁ ∈ V \ {0}`, and choose `n₃` with `w := M₃ *ᵥ n₃ ≠ 0`. Applying Step 2 at `n₃`, `n₁ + n₃`, `n₂ + n₃` (note `M₃ *ᵥ n₁ = M₃ *ᵥ n₂ = 0`) places `M₁ *ᵥ n₃`, `v₁ + M₁ *ᵥ n₃`, `v₂ + M₁ *ᵥ n₃` all in `K · w`, forcing `v₁, v₂ ∈ K · w`, contradiction.
4. *Common column space `K · u`:* Pick `M₁ ∈ V \ {0}` and `n₁` with `u := M₁ *ᵥ n₁ ≠ 0`. By Step 3, `M₁ *ᵥ n ∈ K · u` for all `n`. For any `M ∈ V` and any `n`: if `M₁ *ᵥ n ≠ 0`, Step 2 forces `M *ᵥ n ∈ K · (M₁ *ᵥ n) = K · u`; if `M₁ *ᵥ n = 0`, then `M₁ *ᵥ (n + n₁) = u ≠ 0`, so `M *ᵥ (n + n₁) ∈ K · u` and `M *ᵥ n₁ ∈ K · u`, hence `M *ᵥ n = M *ᵥ (n + n₁) - M *ᵥ n₁ ∈ K · u`. Picking `i₀` with `u i₀ ≠ 0` and setting `w j := M i₀ j * (u i₀)⁻¹` yields `M i j = u i * w j` for all `i, j` (evaluating `M *ᵥ (Pi.single j 1) ∈ K · u` at `i₀` and `i`). ∎

### 1.2 Unconditional Rectangular Codim-`(b - m + 1)` Surjectivity (`matmul_surjective_of_codim_le_b_sub_m_add_one`)
**Statement.** Over every field `K` and all `2 ≤ m < b`, every affine sheet `z₀ + W ⊆ (K^{m × b})²` with `2 * m * b - (b - m + 1) ≤ finrank K W` maps surjectively onto `K^{m × m}` under `(X, Y) ↦ X * Yᵀ`.

**Proof.**
1. If `finrank K W ≥ 2 * m * b - (b - m)`, apply Track 17's `codim ≤ b - m` surjectivity.
2. If `W.map fst ≠ ⊤ ∨ W.map snd ≠ ⊤`, apply Track 17's uncoupled `codim ≤ b - m + 1` surjectivity.
3. Otherwise `finrank K W = 2 * m * b - (b - m + 1)` and `W.map fst = ⊤ ∧ W.map snd = ⊤`. Let `D_Y = {Y | (0, Y) ∈ W}` and `D_X = {X | (X, 0) ∈ W}`, so `finrank D_Y^⊥ = finrank D_X^⊥ = b - m + 1`.
4. If there exists an `m`-subspace `S ≤ K^b` avoiding `D_Y^⊥`, pick `X` with `rowspan(X) = S` (full row rank `m`), lift to `(X, Y₀) ∈ z₀ + W`, and solve `X * Bᵀ = T - X * Y₀ᵀ` for `B ∈ D_Y` (surjective because `Cᵀ * X ∈ D_Y^⊥` forces `Cᵀ * X = 0 ⇒ C = 0`). Symmetrically if some `S` avoids `D_X^⊥` (swap factors and transpose `T`).
5. Otherwise, `rank_one_rigidity_of_hits_all_m_subspaces` applies to BOTH `D_X^⊥` and `D_Y^⊥`, giving nonzero `u', u : Fin m → K` such that `D_X^⊥ ⊆ {u' ⊗ wᵀ}` and `D_Y^⊥ ⊆ {u ⊗ wᵀ}`.
6. Choose a basis `(U_r, V_r)_{r=1}^k` (`k = b - m + 1`) of `W^⊥` (`(X, Y) ∈ W ↔ ∀ r, ⟨U_r, X⟩ + ⟨V_r, Y⟩ = 0`). Then `U_r ∈ D_X^⊥` and `V_r ∈ D_Y^⊥` are linearly independent, so `U_r = u' ⊗ a_rᵀ` and `V_r = u ⊗ b_rᵀ` with `a_1, …, a_k` independent and `b_1, …, b_k` independent.
7. Choose invertible `P₁, P₂ ∈ GL_m(K)` with row `0` equal to `u'` and `u` respectively. Replacing `(X, Y)` by `(P₁⁻¹ X', P₂⁻¹ Y')` transforms `X * Yᵀ = T` to `X' * Y'ᵀ = T' := P₁ * T * P₂ᵀ` and transforms the `k` constraints to `a_r · x₀ + b_r · y₀ = c_r` purely on row `0` `(x₀, y₀)` of `(X', Y')`, leaving rows `1..m-1` completely unconstrained!
8. **Case `T' 0 0 ≠ 0`:** Since `k = b - m + 1 ≤ b - 1`, `codim ≤ b - 1` surjectivity at `m = 1` finds `(x₀, y₀)` satisfying `a_r · x₀ + b_r · y₀ = c_r` and `x₀ · y₀ = T' 0 0`. Since `x₀ · y₀ ≠ 0`, the dot product on `y₀⊥ × x₀⊥` is nondegenerate of dimension `b - 1 ≥ m - 1`, allowing arbitrary Schur complement `x'_i · y'_j = T' i j - (T' 0 0)⁻¹ T' i 0 T' 0 j`, so setting `x_i = (T' 0 0)⁻¹ T' i 0 • x₀ + x'_i` and `y_j = (T' 0 0)⁻¹ T' 0 j • y₀ + y'_j` achieves `X' * Y'ᵀ = T'`.
9. **Case `T' 0 0 = 0`:**
   - First find `(x₀, y₀)` with `x₀ ≠ 0`, `y₀ ≠ 0`, `x₀ · y₀ = 0`, and `a_r · x₀ + b_r · y₀ = c_r`:
     Let `H₁ = span(b_1, …, b_k)` (`dim = k ≤ b - 1`).
     - If `m ≥ 3`: pick any `x₀ ∉ H₁` (so `x₀ ≠ 0`). Then `b_1, …, b_k, x₀` are `k + 1 ≤ b - 1` linearly independent vectors, so `{y | ∀ r, b_r · y = c_r - a_r · x₀ ∧ x₀ · y = 0}` is a nonempty affine space of dimension `b - (k + 1) = m - 2 ≥ 1`, hence contains some `y₀ ≠ 0`.
     - If `m = 2`: `k = b - 1 ≥ 2 > 1 = b - k = dim(span(a_r)⊥)`, so `H₁ ⊈ span(a_r)⊥`. Pick `h ∈ H₁` and `r₀` with `a_{r₀} · h ≠ 0`, and pick `v₀ ∉ H₁`. One of `v₀, v₀ + h` (both `∉ H₁`, hence `≠ 0`) has `a_{r₀} · x₀ ≠ c_{r₀}`. Then `b_1, …, b_k, x₀` are `b` linearly independent vectors, so `{y | ∀ r, b_r · y = c_r - a_r · x₀ ∧ x₀ · y = 0}` has a solution `y₀`, which satisfies `b_{r₀} · y₀ = c_{r₀} - a_{r₀} · x₀ ≠ 0`, hence `y₀ ≠ 0`.
   - Next extend `(x₀, y₀)` to `X' * Y'ᵀ = T'`: pick `e_x, e_y ∈ K^b` with `e_x · y₀ = 1` and `x₀ · e_y = 1`. Let `A₁ = {v | v · y₀ = 0 ∧ v · e_y = 0}` and `A₂ = {w | x₀ · w = 0 ∧ e_x · w = 0}`. Both have dimension `b - 2 ≥ m - 1` (using `m < b`!), and the dot product restricted to `A₁ × A₂` is nondegenerate (if `v ∈ A₁ ∩ A₂⊥`, then `v ∈ span(x₀, e_x)`, and dotting with `y₀, e_y` kills both coefficients). Choosing `m - 1` independent vectors `x'_i ∈ A₁` and solving `x'_i · y'_j = T' i j - T' i 0 T' 0 j (e_x · e_y)` in `A₂`, then setting `x_i = T' i 0 • e_x + x'_i` and `y_j = T' 0 j • e_y + y'_j`, achieves `X' * Y'ᵀ = T'`. ∎

### 1.3 Sheet-Cover Upgrade, Exact `m = 2`, & Universal `s(s + 1)` Rectangular Witness
- **`matmul_rect_sheet_cover_lb`:** Every avoiding sheet in `(𝔽_q^{m×b})²` (`2 ≤ m < b`) has codim `≥ b - m + 2`, so union bound gives `|I| ≥ q^{b - m + 2}`.
- **`matmul_m2_rect_exact_min_avoid_codim`:** For `m = 2, b ≥ 3`, `b - 2 + 2 = b` matches `{row_0(X) = 0}` avoiding `I_2`.
- **`matmul_rect_upper_triangular_avoiding_witness`:** For `2 ≤ m ≤ b ≤ 2m - 1`, set `s = b - m + 1` (`1 ≤ s ≤ m`) and `T = diag(I_{m-s}, 0_s)`. Let `X₁, Y₁` be the top `m - s` rows and `X₂, Y₂` the bottom `s` rows. If `X * Yᵀ = T`, then `X₁ * Y₁ᵀ = I_{m-s}` and `X₂ * Y₁ᵀ = 0` imply the rows of `X₁` are linearly independent and `rowspan(X₁) ⊓ rowspan(X₂) = ⊥`, so `dim(rowspan X) = (m - s) + rank(X₂)`. Since `X * Y₂ᵀ = 0`, `rowspan(Y₂) ≤ (rowspan X)⊥`, hence `rank(Y₂) ≤ b - (m - s) - rank(X₂)`, giving `rank(X₂) + rank(Y₂) ≤ b - m + s = 2s - 1`. Fixing the leading `s × s` blocks of `X₂` and `Y₂` to be unit upper-triangular (`X₂ i j = 1` if `i = j`, `0` if `j < i`; similarly `Y₂`) uses `s(s + 1)/2 + s(s + 1)/2 = s(s + 1)` constraints and forces `rank(X₂) = s` and `rank(Y₂) = s`, contradiction `2s ≤ 2s - 1`!

---

## Part 2: Front 2 (Fence B2) — Odd-`b` Hyperbolic Zero-Fiber Covers

### 2.1 Affine-to-Linear Lifting Over `|K| ≥ 3` (`hyperbolic_affine_sheet_lifts_to_linear`)
Let `K` be any field with `∃ λ : K, λ ≠ 0 ∧ λ ≠ 1`, and let `z₀ + W ⊆ Q_b⁻¹(0)`.
For any `w ∈ W`, evaluating `Q_b(z₀ + t • w) = Q_b(z₀) + t · ω(z₀, w) + t² · Q_b(w) = 0` at `t = 0, 1, λ` forces `Q_b(z₀) = 0`, `ω(z₀, w) + Q_b(w) = 0`, and `λ ω(z₀, w) + λ² Q_b(w) = 0`, hence `(λ² - λ) Q_b(w) = 0 ⇒ Q_b(w) = 0` and `ω(z₀, w) = 0`.
Thus `U := (K ∙ z₀) ⊔ W` is a linear totally singular subspace containing `z₀ + W`.
Setting `W_0 := {(x, 0) : x ∈ K^b}` and `W' := U ⊔ (hypPerp U ⊓ W_0)`:
- `W'` is totally singular: `Q_b(u + v) = Q_b(u) + ω(u, v) + Q_b(v) = 0 + 0 + 0 = 0`.
- `finrank K W' = finrank U + finrank(U⊥ ⊓ W_0) - finrank(U ⊓ W_0) = r + ((2b - r) + b - (2b - dim(U ⊓ W_0))) - dim(U ⊓ W_0) = b`! ∎

### 2.2 Exact `cover(Q_3⁻¹(0)) = q² + q` Over Every Finite Field `𝔽_q`
1. **Upper bound (`hyperbolic_b3_fiber0_cover_ub_general`):** Over any finite field `K` (`q = |K|`), take:
   - `q²` sheets `S_c = {((-x'·c, x'), (y₀, y₀ • c)) : x' ∈ K², y₀ ∈ K}` (`c ∈ K²`),
   - `q` sheets `T_t = {((x₀, t y₂, -t y₁), (0, y₁, y₂)) : x₀, y₁, y₂ ∈ K}` (`t ∈ K`).
   Total `q² + q` linear 3-subspaces covering `Q_3⁻¹(0)`, with `S_0 ⊓ T_0 = ⊥` (disjoint pair!).
2. **Lower bound (`hyperbolic_b3_fiber0_cover_lb_general`):**
   - For `q = 2`: `q² + q = 6 = 2² + 2`, proved by Track 17's `hyperbolic_odd_fiber0_cover_lb_general`.
   - For `q ≥ 3`: By `hyperbolic_affine_sheet_lifts_to_linear`, replace every sheet by a linear 3-dimensional totally singular subspace `W_α ⊆ Q_3⁻¹(0)`.
   - **Plücker/Klein Map (`plucker`):** Define `plucker (u v : Fin 4 → K) : (Fin 3 → K) × (Fin 3 → K)` by `((u 0 v 1 - u 1 v 0, u 0 v 2 - u 2 v 0, u 0 v 3 - u 3 v 0), (u 2 v 3 - u 3 v 2, u 3 v 1 - u 1 v 3, u 1 v 2 - u 2 v 1))`.
     Identities (pure `ring`):
     - `Q_3(plucker u v) = 0`,
     - `ω(plucker u₁ v₁, plucker u₂ v₂) = det ![u₁, v₁, u₂, v₂]`,
     - `plucker u v = 0 ↔ u, v` are linearly dependent,
     - Surjectivity onto `Q_3⁻¹(0) \ {0}` (explicit 6-coordinate formula).
   - **Maximal Totally Singular 3-Subspace Dichotomy (`klein_max_isotropic_dichotomy`):**
     Every 3-dimensional linear subspace `W ≤ Q_3⁻¹(0)` is EITHER:
     - a **point-star** `pointStar p = {plucker p v : v ∈ K⁴}` for a 1-dim subspace `P = K · p ≤ K⁴`, OR
     - a **plane-star** `planeStar H = span{plucker u v : u, v ∈ H}` for a 3-dim subspace `H ≤ K⁴`.
     (Proof: take 3 linearly independent `z₁, z₂, z₃ ∈ W`, lift to lines `L₁, L₂, L₃` in `K⁴`; pairwise `det = 0` means `L_i ∩ L_j ≠ ⊥`, so `L₁, L₂` meet in a 1-dim `P₀` and span a 3-dim `H₀`; if `P₀ ≤ L₃` then every line in `W` must contain `P₀`; if `P₀ ≰ L₃` then `L₃ ≤ H₀` forms a triangle with `L₁, L₂` and every line in `W` must lie in `H₀`.)
   - **Primal-Dual First-Moment Bound (`pg3q_line_cover_lb`):**
     Suppose `g` 1-dim subspaces `P` and `ℓ` 3-dim subspaces `Π` in `K⁴` cover all 2-dim subspaces (lines) of `K⁴`, with `g + ℓ ≤ q² + q - 1`. (WLOG `g + ℓ = q² + q - 1` by keeping `g' = g, ℓ' = ℓ`; actually works directly for `g + ℓ ≤ q² + q - 1`!)
     - Let `N_pts = q³ + q² + q + 1`, `N_pl = q² + q + 1`.
     - For every 1-dim `x ∉ P`: if `m(x) := |{H ∈ Π | x ≤ H}| = 0`, then every line through `x` (`q² + q + 1` of them) hits a distinct point of `P`, giving `g ≥ q² + q + 1`, contradiction. Thus `m(x) ≥ 1`, and the `m(x)` planes through `x` cover `≤ m(x) q + 1` lines through `x`, so `g ≥ (q² + q + 1) - (m(x) q + 1) = q² + q - q m(x)`, i.e., `q m(x) ≥ q² + q - g ≥ ℓ + 1`.
     - Dually, for every 3-dim `H ∉ Π`: letting `n(H) := |{p ∈ P | p ≤ H}|`, if `n(H) = 0` then all `q² + q + 1` lines in `H` must be `H' ∩ H` for distinct `H' ∈ Π`, giving `ℓ ≥ q² + q + 1`, contradiction. Thus `n(H) ≥ 1` and `q n(H) ≥ q² + q - ℓ ≥ g + 1`.
     - Set `a := (q² + q - g + q - 1) / q` (`= ⌈(q² + q - g)/q⌉`) and `b := (q² + q - ℓ + q - 1) / q`. Wait: even simpler! Set `a := (ℓ + q) / q` and `b := (g + q) / q`? Care: if `g + ℓ < q² + q - 1`, `q² + q - g ≥ ℓ + 1` STILL holds! Let `a := (ℓ + q) / q` (`q a ≥ ℓ + 1` and `q a ≤ ℓ + q`) and `b := (g + q) / q` (`q b ≥ g + 1` and `q b ≤ g + q`)! Wait: check `a + b` when `g + ℓ < q² + q - 1`! If `g + ℓ` is smaller, we can just replace `g` or `ℓ` or set `a := (q² + q - g + q - 1) / q` directly!
       Check with `a := (q² + q - g + q - 1) / q` and `b := (q² + q - ℓ + q - 1) / q`:
       - `q a ≥ q² + q - g`, `q a ≤ q² + 2q - 1 - g`,
       - `q b ≥ q² + q - ℓ`, `q b ≤ q² + 2q - 1 - ℓ`,
       - `q(a + b) ≥ 2(q² + q) - (g + ℓ) ≥ 2(q² + q) - (q² + q - 1) = q² + q + 1 > q(q + 1)` ⇒ **`a + b ≥ q + 2`**!!
       - First moments:
         `a (N_pts - g) ≤ ℓ N_pl` and `b (N_pts - ℓ) ≤ g N_pl`.
       - Adding and multiplying by `q`:
         `q(a + b) N_pts ≤ q(g + ℓ) N_pl + (q a) g + (q b) ℓ`.
       - Wait: if `g + ℓ` is smaller than `q² + q - 1`, `(q a) g` is slightly larger (`q² + 2q - 1 - g` vs `ℓ + q`), so it's EVEN CLEANER to pad `P` with arbitrary extra points (or assume `g + ℓ = q² + q - 1` by induction/monotonicity: any cover of size `≤ q² + q - 1` extends to a cover of size `= q² + q - 1` since `q² + q - 1 ≤ q³ + q² + q + 1`!)!
       - YES!! Padding `P` with extra distinct points of `PG(3, q)` so `g + ℓ = q² + q - 1` takes 5 lines, and THEN `q a ≤ ℓ + q`, `q b ≤ g + q`, `a + b ≥ q + 2`, and `2(LHS - RHS) ≥ q⁴ + 5 q² + 10 q - 1 > 0` (matching `Track20.lean:4300–4304`) by `nlinarith`!!

### 2.3 Unified Spread-Extension Recursion, Universal `𝔽_q` Covers, & Asymptotically Optimal `𝔽₂` Even-`r` Kerdock Recursion
1. **Standard-Form Isometry Lemma (`hyperbolic_disjoint_pair_to_coord`):** Any linear `m`-subspace cover of `Q_m⁻¹(0)` containing two disjoint subspaces `W_A, W_B` (`W_A ⊓ W_B = ⊥`) can be transported by a hyperbolic linear equivalence `Φ` so that `W_A = {y = 0}` and `W_B = {x = 0}` (using `W_A ⊕ W_B = K^m × K^m` and the nondegenerate polar pairing `ω : W_A × W_B → K`).
2. **Unified Arbitrary-`𝔽_q` Spread-Extension Step (`hyperbolic_spread_extension_step`):** Over ANY finite field `K` (`q = |K|`), given `2 ≤ r ≤ m`, `3 ≤ N`, an `r`-dimensional `K`-space `(E, β)` with a spread of `q^{r - 1}` alternating maps `M : A → (E →ₗ E)` (`M α₀ = 0`, `M α₁` injective, covering `y⊥` for every `y ≠ 0`), and a linear `m`-subspace cover of `Q_m⁻¹(0)` of size `N` containing two disjoint sheets `W_A ⊓ W_B = ⊥`:
   - Construct a degree-`m` finite field extension `F / K` (`exists_finite_field_extension_finrank`, splitting field of `X^{q^m} - X` over `K`), with nondegenerate trace pairing `Tr_{F/K}(u v)` (`traceForm_nondegenerate K F`), an injective `K`-linear map `Ω : E →ₗ F`, and its `β`/`Tr`-adjoint `Ω* : F →ₗ E`.
   - Define `(q^{r - 1} - 1) q^m` Greek sheets `G_{α, t} = {((-Ω*(x' t) + M_α y_H, x'), (y_H, Ω(y_H) t))}` (`α ≠ α₀, t ∈ F`), `q^m` Latin sheets `L_s = {((-Ω*(y' s), Ω(y_H) s), (y_H, y'))}` (`s ∈ F`), plus the `N - 2` lifted sheets of `Q_m` (omitting `{y' = 0}` and `{x' = 0}`).
   - **Verify `Q_{r + m} = 0` in 2 lines** (valid in ALL characteristics):
     - On `G_{α, t}`: `β(-Ω*(x' t) + M_α y_H, y_H) + Tr(x' (Ω(y_H) t)) = -Tr((x' t) Ω(y_H)) + 0 + Tr(x' Ω(y_H) t) = 0`.
     - On `L_s`: `β(-Ω*(y' s), y_H) + Tr((Ω(y_H) s) y') = -Tr((y' s) Ω(y_H)) + Tr(Ω(y_H) s y') = 0`.
   - **Verify 100% coverage in 5 lines:**
     - For `y_H ≠ 0`: `Ω(y_H) ≠ 0`, set `t = Ω(y_H)⁻¹ y'` and `s = Ω(y_H)⁻¹ x'`. Then `x' t = y' s`, `x_base := -Ω*(x' t)` satisfies `β(x_H - x_base, y_H) = β(x_H, y_H) + Tr(x' y') = 0`, so `∃ α ∈ A, M_α y_H = x_H - x_base`. If `α = α₀`, covered by `L_s`; if `α ≠ α₀`, covered by `G_{α, t}`.
     - For `y_H = 0, y' = 0, x' ≠ 0`: `t ↦ -Ω*(x' t)` is surjective onto `E` (since `y_H ↦ x' Ω(y_H)` is injective), so `G_{α₁, t}` covers ALL `{y_H = 0, y' = 0, x' ≠ 0}`.
     - For `y_H = 0, x' = 0, y' ≠ 0`: symmetrically `L_s` covers ALL `{y_H = 0, x' = 0, y' ≠ 0}`.
     - Remaining points have `y_H = 0` and `(x' = 0 ∧ y' = 0) ∨ (x' ≠ 0 ∧ y' ≠ 0)`, covered by the `N - 2 ≥ 1` lifted sheets of `Q_m`.
   - **Disjoint pair:** `G_{α₁, 0} ⊓ L_0 = ⊥` (since `M_{α₁}` is injective).
   - **Total size:** `q^{r + m - 1} + N - 2`!
3. **Universal `𝔽_q` All-Odd-`b` Cover (`hyperbolic_odd_fiber0_cover_ub_fq` & `hyperbolic_b5_fiber0_cover_ub_fq`):** Specializing `hyperbolic_spread_extension_step` to `r = 2`, `E = K × K`, `M_α(y₀, y₁) = (α y₁, -(α y₀))` yields `oddCoverUBFq q 1 = q² + q`, `oddCoverUBFq q (k + 1) = q^{2(k+1)} + oddCoverUBFq q k - 2` (`q⁴ + q² + q - 2` at `b = 5`).
4. **Asymptotically Optimal `𝔽₂` Even-`r` Kerdock Step (`ip_f2_hyperbolic_even_r_step`):** Specializing `hyperbolic_spread_extension_step` to `K = ZMod 2`, `r = 2t ≥ 2`, `E = GaloisField 2 (2t - 1) × ZMod 2`, and Track 17's Kerdock spread `M_α` yields `2^{2t + m - 1} + N - 2`!
5. **Strong Induction (`oddCoverUBF2_le_asymptotic_one`, `ip_f2_odd_fiber0_cover_ub_asymptotic_one`, `ip_f2_b5_cover_le_20`, `ip_f2_b7_cover_le_82`, `ip_f2_b9_cover_le_274`, `ip_f2_odd_full_cube_cover_ub_asymptotic_one`, `ip_f2_b5_full_cube_cover_le_51`):**
   - `k = 1` (`b = 3`): `6`.
   - `k ≥ 2`: `t = k / 2`, `r = 2 * t`, `m = 2 * (k - t) + 1`, giving `oddCoverUBF2 k = 2^{2k} + oddCoverUBF2 (k - k / 2) - 2`, satisfying `oddCoverUBF2 k ≤ 2^{2k} + 2^{k + 1}` for even `k ≥ 2` and `oddCoverUBF2 k ≤ 2^{2k} + 3 · 2^k` for ALL `k ≥ 1` (`b = 5 → 20` and full cube `51`; `b = 7 → 82`; `b = 9 → 274`)! ∎
