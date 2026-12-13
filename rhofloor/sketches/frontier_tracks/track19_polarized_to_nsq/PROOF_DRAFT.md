# Track 19 Proof Draft: Exact Pointwise-Sharp Polarized `MM_n` Extraction (`c*(n, h, K) = n - ⌊√h⌋`) Over Every Field `K`

This proof draft mirrors the exact structure, hypotheses, pure-`ℕ` inequalities, and theorem statements formalized in [`RhoFloor/Frontier/Track19.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track19.lean).

---

## 0. Context & Literature Positioning

Classical Strassen compression (see [Wigderson–Zuiddam 2025, Theorem 11.12](https://www.math.ias.edu/~avi/PUBLICATIONS/Wigderson_Zuiddam_Final_2025.pdf#page=111); cf. [Alman–Li, CCC 2026, §5.4](https://drops.dagstuhl.de/storage/00lipics/lipics-vol383-ccc2026/html/LIPIcs.CCC.2026.36/LIPIcs.CCC.2026.36.html)) achieves the single-matrix codimension threshold `codim W < (n - p + 1)(d - k + 1)` over **sufficiently large fields** via duality / Zariski-open projections.

Track 19 initially closed the polarized `MM_n` compression gap up to `h < n²` over every field `K` via two-stage cascaded row-filtration back-substitution (`rect_row_filtration_backsub`, `polarized_cascaded_extraction_to_nsq`, giving `p, k, q ≥ ((den - num) * n) / (8 * den)`). Incorporating the **1-D line-projection telescoping refinement** from Review #1 tightens each stage to the exact threshold `codim W < (n - p + 1)(d - k + 1)` over **every field `K` (including `𝔽₂`)**, yielding:
- the **exact pointwise** square extraction `c = n - ⌊√h⌋` for every `n, h : ℕ` and every field `K` (`polarized_sharp_square_extraction`), with zero `n ≥ N₀` threshold and zero cubing;
- the **exact matching** `D × D` block obstruction (`polarized_sharp_square_obstruction`), establishing `c*(n, h, K) = n - ⌊√h⌋` across all fields; and
- the **direct square `𝔽₂` circuit tensor-rank bound** `f2MMTensorRank (n - Nat.sqrt h) ≤ 2 * C.mcSize` (`track19_subspace_deg2_sharp_square_tensor_rank_le`).

---

## 1. Dual-Free Rank-Nullity Split (`polarized_rank_nullity_split`)

Let `K` be any field and `V ≤ Mat_n(K) × Mat_n(K)` any subspace. Let `φ₂ : V →ₗ[K] Mat_n(K)` be `φ₂(A, B) = B`, and set `V_B := range(φ₂)` and `V_A := V.comap(inl) = {A | (A, 0) ∈ V}`.
1. `A ↦ ((A, 0), rfl)` gives `V_A ≃ₗ[K] ker(φ₂)`, so by Rank-Nullity `dim_K V_A + dim_K V_B = dim_K V`, i.e., `h_A + h_B = codim V` where `h_A := n² - dim_K V_A`, `h_B := n² - dim_K V_B`.
2. Choosing a linear right-inverse `sec_B : V_B →ₗ[K] V` of `φ₂.rangeRestrict` and extending `fst ∘ sec_B` from `V_B` to all of `Mat_n(K)` via `Submodule.projectionOnto` yields `Λ : Mat_n(K) →ₗ[K] Mat_n(K)` with `(Λ B, B) ∈ V` for all `B ∈ V_B`.

---

## 2. Sharp Single-Stage Lemma via 1-D Line-Projection Telescoping (`rect_row_filtration_sharp`)

Let `K` be **any** field (finite or infinite, any characteristic), `1 ≤ k ≤ d`, `p ≤ n`, and `W ≤ Mat_{n × d}(K)` with:
$$n d - \dim_K W \;<\; (n - p + 1)(d - k + 1).$$
We construct `P : Mat_{p × n}(K)`, `T : Mat_{d × k}(K)`, and `Φ : Mat_{p × k}(K) →ₗ[K] Mat_{n × d}(K)` with `Φ(X) ∈ W` and `P * Φ(X) * T = X` identically. (For `p = 0`, `(0, 0, 0)` works trivially; assume `1 ≤ p ≤ n`.)

### 2.1 Row Filtration & Universal Back-Substitution (`sum_finrank_rowFiltPivotSpace`, `row_filtration_backsub_of_good_T`)

Define `F_r := {A ∈ W | ∀ i < r, A_i = 0}` and pivot row spaces `S_i := {A_i | A ∈ F_i} ≤ K^d`. Telescoping Rank-Nullity gives `∑_{i=0}^{n-1} dim_K S_i = dim_K W`.

For any `T ∈ Mat_{d × k}(K)`, if `goodSet = {i | v ↦ vᵀ T : S_i → K^k is surjective}` has `p ≤ |goodSet|`, pick the `p` smallest indices `i_0 < ⋯ < i_{p-1}` in `goodSet`, define the row-selector `P_{a, j} = δ_{j, i_a}`, pick right-inverses `sec_a : K^k →ₗ F_{i_a}`, and inductively set:
$$\mathrm{build}_{r+1}(X) := \mathrm{build}_r(X) + \mathrm{sec}_r\bigl(X_r - (\mathrm{build}_r(X))_{i_r} T\bigr).$$
Using subtraction (valid in every characteristic!), `Φ := W.subtype ∘ build_p` satisfies `Φ(X) ∈ W` and `P * Φ(X) * T = X` identically.

### 2.2 Single 1-D Line-Projection Step (`exists_linMap_dim_pred_weight_step`)

Define the excess weight `w_k(s) := s + 1 - k` in `ℕ` (equal to `max(0, s - k + 1)` for all `k ≥ 1`). Let `k ≤ m`, `dim_K E = m + 1`, and `S : Fin n → Submodule K E`.

For any nonzero `v ∈ E`, let `L_v := K · v` (`dim L_v = 1`) and let `π_v : E →ₗ[K] (Fin m → K)` be `L_v.mkQ` followed by an isomorphism `(E ⧸ L_v) ≃ₗ[K] K^m`. By Rank-Nullity on `L_v.mkQ |_{S_i}`, `dim((S_i).map π_v)` equals `dim S_i - 1` if `v ∈ S_i` and `dim S_i` otherwise, so:
$$w_k\bigl(\dim((S_i).\mathrm{map}\,\pi_v)\bigr) + \mathbf{1}[v \in S_i \land k \le \dim S_i] \;=\; w_k(\dim S_i).$$

- **Finite field `K` (`Q = |K| ≥ 2`, `k ≤ m`):** Average over `Ω := E \ {0}` (`|Ω| = Q^{m+1} - 1`). For each `i` with `k ≤ s := dim S_i ≤ m + 1`, exactly `Q^s - 1` vectors `v ∈ Ω` lie in `S_i`. Writing `r := m + 1 - s ≥ 0` and `a := s + 1 - k ≥ 1` (so `m - k + 2 = r + a` and `s + r = m + 1`):
  - `r + 1 ≤ 2^r ≤ Q^r` (`nat_add_one_le_two_pow`),
  - `r + a ≤ a (r + 1) ≤ a Q^r`,
  - `Q^r (Q^s - 1) = Q^{m+1} - Q^r ≤ Q^{m+1} - 1`,
  giving `(m - k + 2)(Q^s - 1) ≤ (s + 1 - k)(Q^{m+1} - 1)` (`finfield_line_proj_weight_ineq`). Consequently,
  $$(m - k + 1)\, w_k(s)\, |\Omega| \;\le\; (m - k + 2) \sum_{v \in \Omega} w_k\bigl(\dim((S_i).\mathrm{map}\,\pi_v)\bigr).$$
  Summing over `i : Fin n`, swapping sums, and applying pigeonhole yields `v ∈ Ω` with:
  $$(m - k + 1) \sum_{i} w_k(\dim S_i) \;\le\; (m - k + 2) \sum_{i} w_k\bigl(\dim((S_i).\mathrm{map}\,\pi_v)\bigr). \tag{$\star$}$$
- **Infinite field `K`:** Since a finite union of proper submodules never covers `E` over an infinite field (`exists_notMem_finset_proper_submodules`, proved by induction on `J` via affine lines `u + t • w`), pick `v ≠ 0` outside every `S_i ≠ ⊤`. For `S_i ≠ ⊤`, `w_k` is unchanged (`(m - k + 1) w_k ≤ (m - k + 2) w_k`); for `S_i = ⊤`, `w_k` drops from `m - k + 2` to `m - k + 1`, preserving `($\star$)` with equality!

### 2.3 Telescoping from `d` Down to `k` (`exists_linMap_to_fin_k_weight`)

Inducting on `r := d - k` and cancelling `r + 1 > 0` at each step composes the 1-D projections into a single linear map `π : K^d →ₗ[K] K^k` (represented by `T ∈ Mat_{d × k}(K)`) satisfying:
$$\sum_{i=0}^{n-1} w_k(\dim S_i) \;\le\; (d - k + 1) \sum_{i=0}^{n-1} w_k\bigl(\dim((S_i).\mathrm{map}\,\pi)\bigr).$$
Since `(S_i).map π ≤ K^k`, `w_k(dim((S_i).map π))` is `1` if `evalT(T, i)` is surjective and `0` otherwise, so the right-hand sum equals `|goodSet|`. Using `dim W ≤ ∑ w_k(dim S_i) + n(k - 1)` together with the identity `(n - p + 1)(d - k + 1) + (p - 1)(d - k + 1) + n(k - 1) = n d` and `n d - dim W < (n - p + 1)(d - k + 1)` yields `(d - k + 1)(p - 1) < (d - k + 1)|goodSet|`, hence `p ≤ |goodSet|`. Apply Lemma 2.1.

*(Note: Section 2.1 of `Track19.lean` also retains the direct averaging / univariate polynomial line-stepping theorems `rect_row_filtration_backsub_finfield`, `rect_row_filtration_backsub_infinite`, and `rect_row_filtration_backsub`.)*

---

## 3. Sharp Square Cascade `c = n - ⌊√h⌋` (`polarized_sharp_square_extraction`)

Let `K` be any field, `n, h : ℕ`, and `V ≤ Mat_n(K)²` with `codim V ≤ h`. Set `c := n - Nat.sqrt h`.
- If `c = 0` (`n ≤ ⌊√h⌋`), `(0, 0, 0, 0, 0)` holds vacuously on `Fin 0`.
- If `c ≥ 1`, then `⌊√h⌋ < n`. Set `D := ⌊√h⌋ + 1` (so `D ≤ n`, `n - c + 1 = D`, and `h < D²`).
  1. Split `V` into `(V_A, V_B, Λ)` with `h_A + h_B ≤ h < D²`.
  2. Set `a := ⌊h_A / D⌋` and `w := n - a`. Then `a < D`, so `1 ≤ c ≤ w ≤ n` and:
     - **Stage 1 budget:** `h_A < D (a + 1) = (n - c + 1)(n - w + 1)`. Applying `rect_row_filtration_sharp` to `V_A ≤ Mat_{n × n}(K)` with `(p, k) = (c, w)` gives `(P, T, Φ_A)` with `P * Φ_A(Z) * T = Z`. Since `c ≥ 1`, `mulT : C ↦ T * C` is automatically injective (`Z = E_{0, r} ⇒ (Z * C)_{0, j} = C_{r, j}`).
     - **Stage 2 budget:** `W_C := V_B.comap mulT ≤ Mat_{w × n}(K)` satisfies `w n ≤ dim W_C + h_B`. Transposing to `W_Cᵀ ≤ Mat_{n × w}(K)` gives `n w - dim W_Cᵀ ≤ h_B`. Since `D a ≤ h_A` and `h_A + h_B < D² = D a + D (D - a)`, we obtain `h_B < D (D - a) = (n - c + 1)(w - c + 1)`. Applying `rect_row_filtration_sharp` to `W_Cᵀ` with `(p, k) = (c, c)` gives `(Qᵀ, M_leftᵀ, Ψ_Cᵀ)`.
  3. **Stage 3 assembly:** Set `Q := (Qᵀ)ᵀ`, `M_left := (M_leftᵀ)ᵀ`, `Ψ_C(Y) := (Ψ_Cᵀ(Yᵀ))ᵀ ∈ W_C`, `Φ_A'(X) := Φ_A(X * M_left) ∈ V_A`, and `Φ_B'(Y) := T * Ψ_C(Y) ∈ V_B`. Then `(Φ_A'(X) + Λ(Φ_B'(Y)), Φ_B'(Y)) ∈ V` and:
     $$P \cdot \bigl(\Phi_A'(X) \cdot \Phi_B'(Y)\bigr) \cdot Q
       = \bigl(P \cdot \Phi_A(X \cdot M_{\mathrm{left}}) \cdot T\bigr) \cdot \Psi_C(Y) \cdot Q
       = X \cdot \bigl(M_{\mathrm{left}} \cdot \Psi_C(Y) \cdot Q\bigr)
       = X \cdot Y.$$

**Linear-scale corollary (`sub_sqrt_ge_half_gap`):** For any fixed `num < den` (`ε = (den - num) / den > 0`) and `den * h ≤ num * n²`, setting `s := ((den - num) * n) / (2 * den)` gives `(2 * den * (n - s))² ≥ ((den + num) * n)² ≥ 4 * den * num * n² ≥ (2 * den)² * h`, hence `h ≤ (n - s)²`, so `s ≤ n - ⌊√h⌋` unconditionally for all `n : ℕ`. (In contrast, at `h = n² - 1` without a fixed fractional gap `ε > 0`, `c = n - ⌊√(n² - 1)⌋ = 1`, which is tight for `V = span(E_{11}) × Mat_n`.)

---

## 4. Exact Matching `D × D` Block Obstruction (`polarized_sharp_square_obstruction`)

Let `K` be any field, `D ≤ n`, and `c > n - D`. Define `V_D := ker(res)` where `res(A, B) = A|_{[0, D) × [0, D)}`.
1. Since `res` is surjective onto `Mat_D(K)`, Rank-Nullity gives `codim V_D = D²`.
2. Suppose `(Φ_A, Φ_B, Λ, P, Q)` extracts polarized `MM_{c, c, c}` inside `V_D`. Plugging `Y = 0` gives `(Φ_A(X))_{i, j} = 0` for all `i, j < D`; plugging `Y = 1` gives `P * Φ_A(X) * R = X` for all `X` where `R := Φ_B(1) * Q`.
3. Projecting `u ↦ (uᵀ P)|_{≥ D}` and `v ↦ (R v)|_{≥ D}` maps `K^c → K^{n - D}`; since `n - D < c`, both maps have nonzero kernel vectors `u, v ∈ K^c \ {0}`. Pick `a₀, b₀` with `u_{a₀} ≠ 0, v_{b₀} ≠ 0` and set `X := E_{a₀, b₀}`. Then:
   $$0 \ne u_{a_0} v_{b_0} = u^\top X v = \sum_{i, j} (u^\top P)_i (\Phi_A X)_{i, j} (R v)_j = 0,$$
   since every `(i, j)` has `i ≥ D` (killing `(uᵀ P)_i`), or `j ≥ D` (killing `(R v)_j`), or `i, j < D` (killing `(Φ_A X)_{i, j}`) — contradiction!

Together with Section 3, this proves `c*(n, h, K) = n - ⌊√h⌋` identically for all fields `K` and all `0 ≤ h ≤ n²` (and `polarized_annihilation_threshold_exact_any_field` gives the exact `h = n²` annihilation and `MM_{1, 1, 1}` threshold).

---

## 5. Direct Square Tensor-Rank & `𝔽₂` Circuit Bounds (No Cubing!)

1. **Arbitrary field `K` (`polarized_sharp_square_tensor_rank_lb_any_field`):** Plugging `(Φ_A(E_{a, b}), 0), (Λ(Φ_B(E_{c', d})), Φ_B(E_{c', d})) ∈ V` into any rank-`R` bilinear decomposition of `p₁.1 * p₂.2 + p₂.1 * p₁.2` on `V × V` directly yields a rank-`R` bilinear decomposition of square `MM_{n - ⌊√h⌋}` over `K`, proving `mmTensorRank K (n - Nat.sqrt h) ≤ R`.
2. **`𝔽₂` Boolean circuits (`track19_subspace_deg2_sharp_square_tensor_rank_le`, `track19_subspace_deg2_sharp_linear_scale`):** Pulling back any `f2MM n` `MCCircuit` `C` whose wires drop to `IsDegLe 2` on `V ≤ 𝔽₂^{2n²}` (`codim V ≤ h`) along `polarized_sharp_square_extraction` and applying `track19_subspace_deg2_of_polarized_rect` (Walsh squaring + rank-`≤ 2` alternating decomposition) directly proves:
   $$\mathrm{f2MMTensorRank}\bigl(n - \lfloor\sqrt{h}\rfloor\bigr) \;\le\; 2 \cdot C.\mathrm{mcSize}$$
   for **every** `n, h : ℕ` — with zero cubing and zero `n ≥ N₀` threshold!
3. **Conditional asymptotic cubic-wire consequence (`liminf t / n² ≥ 1/2`):**
   Mathematically combining `track19_subspace_deg2_sharp_square_tensor_rank_le` with Track 12's `stepA_deg3_program_erasure` (`h = 2 * cubicSpanDim`, plus Track 12's complete affine-stepped reduction at `Track12.lean:6035–6154`; note `Track12.lean` and `Track19.lean` define separate mathematically equivalent circuit types—e.g. `IsDegLe` uses function equality in `Track12.lean:437` and pointwise equality in `Track19.lean:2735`, equivalent by function extensionality—not yet linked inside Lean) and the external pointwise bound `R_{𝔽₂}(MM_N) ≥ N^{9/4}` (Nov 2026 preprint; also implied for every `N ≥ 2` by `ω_{𝔽₂} = 9/4` via tensor powering `R(N^r) ≤ R(N)^r`):
   if `t ≤ (num / (2 * den)) n²` (`h = 2 t ≤ (num / den) n²`) for any fixed `num < den`, then `c = n - ⌊√h⌋ ≥ ((den - num) * n) / (2 * den) = Ω_{num, den}(n)`, so:
   $$2 m \;\ge\; R_{\mathbb{F}_2}\!\bigl(\mathrm{MM}_c\bigr) \;\ge\; c^{9/4} \;=\; \Omega_{\mathrm{num}, \mathrm{den}}\!\bigl(n^{9/4}\bigr),$$
   contradicting `m = o(n^{9/4})`. Since `num / den < 1` is arbitrary, `liminf_{n → ∞} t / n² ≥ 1/2`. This `1/2` constant is sharp **for this codimension-only erasure strategy** (`h = 2 t` vs `h = n²` annihilation), not a tightness claim for `MM_n` circuit complexity itself.
