# Track 25 Proof Draft — Analytic Proof of `MC ≥ d + m + 1` (`d ≥ 2, m ≥ 5`) & Unrestricted `GF(2^n)` Corollaries

This document mirrors the exact architecture formalized in `rhofloor/RhoFloor/Frontier/Track25.lean` (Sections 1–7). The primary mathematical lineage (helper/terminal extraction, modified backward expansion, Key Count formula, rank-`≤ 3` classification, and simultaneous-flip pairing) is credited to the unrefereed `cave-math` notes (`cave-math/stability/{rank,sharing}`), with two audit tightenings (`a < h` unified handling and strengthened `r = 3` short-support impossibility under `score ≥ 1/2` / `M₁ ≥ 5`) incorporated directly in Lean.

Track 25 proves a **general unrestricted non-quadratic bias-sharing lower bound** (`≥ d + m` for `m ≥ 3`, `≥ d + m + 1` for `m ≥ 5`, 100% analytic with zero finite replay) and derives unrestricted `GF(2^n)` multiplication bounds (`≥ 2n` for all `n ≥ 3`, `≥ 2n + 1` for all `n ≥ 5`) as corollaries — completely independent of Mirwald–Schnorr (1992, Thm 4.6) / MF-147 (see `BRIEF.md` for full literature reconciliation).

---

## 1. Setup: Product Programs, Dimension `d` mod `V`, & Bias Cap

Let `X` be a nonempty finite type, `V ≤ S ≤ (X → 𝔽₂)` be `𝔽₂`-subspaces, and `F : Fin d → (X → 𝔽₂)` (`d ≥ 2`) satisfy:
1. **Dimension `d` modulo `V`:** `F i ∈ S` for all `i`, and `F` is `𝔽₂`-linearly independent modulo `V` (`∀ c : Fin d → 𝔽₂, ∑_i c_i F_i ∈ V → c = 0`, i.e., `dim_𝔽₂(S / V) ≥ d`). *(Essential: without this, `d` constant/affine outputs satisfy the bias bound vacuously on `S \ V = ∅` with `0` AND gates.)*
2. **Uniform bias cap (`HasBiasBound V S m`):** for every `w ∈ S \ V`,
   $$\left|\sum_{x \in X} (-1)^{w(x)}\right| \le |X| \cdot 2^{-m}.$$

A **`G`-AND product program above `V`** is a sequence `p : Fin G → (X → 𝔽₂)` where each gate `p_t = L_t · R_t` multiplies two elements of `prefixSpan V p t := V + span{p_0, ..., p_{t-1}}`, and `S ≤ prefixSpan V p G`. Every `MCCircuit N d` (and via `b2Circuit_to_mcCircuit`, every `B2Circuit N d` with `mcSize = nonlinearGateCount`) yields a product program above `V = affSubspace N` (`mcCircuit_to_productProgram`).

---

## 2. Helper / Terminal Extraction (`helper_terminal_extract`)

Scan the `G` gates left to right, classifying each gate `p_t` relative to `S` and `W_t = V + span(Q) + span(H)`:
- **Redundant (`p_t ∈ W_t`):** discard.
- **Terminal (`(W_t + span{p_t}) ∩ S > (V + span(Q))`):** extract a new target `q ∈ S \ (V + span(Q))` expressed as `q = γ + c·g + (α_T + u_T·g)(β_T + v_T·g)` using only helpers `g` created so far.
- **Helper (otherwise):** append `p_t` to `H`, preserving `span(H) ∩ S = {0}` (`span_disj_snoc`).

At completion, `S ≤ V + span(Q)`, so linear independence of `F` modulo `V` forces `|Q| ≥ d ≥ 2`. Stopping at the second terminal extraction yields `TwoTargetData V S` with `h` helper gates (`h + d ≤ G`), `a ≤ h` helpers before terminal 1, strictly lower-triangular helper incidence matrices `u, v : Fin h → 𝔽₂^h`, and two target expressions:
- `q₁ ∈ S \ V` with `c₁, uT₁, vT₁` supported strictly on `< a`, `α_j, β_j ∈ V` for `j < a`, and `γ₁, αT₁, βT₁ ∈ V`;
- `q₂ ∈ S \ (V + span{q₁})` using all `h` helpers, with `α_j, β_j, γ₂, αT₂, βT₂ ∈ V + span{q₁}`.

---

## 3. Master Modified Backward Expansion & Flip-Indicator Lemma

For any helper flip vector `t ∈ 𝔽₂^h`, define the modified helper sequence `g_j(t)` recursively by
$$g_j(t) = t_j + (\alpha_j + u_j \cdot g(t))(\beta_j + v_j \cdot g(t)),$$
so `g(0) = g` (`gMod_zero_eq`). Using the exact 4-term identity
$$(-1)^{ab} = \frac{1}{2}\sum_{p \in \mathbb{F}_2^2} \mathrm{pairSign}(p)\, (-1)^{p_1 a + p_2 b}, \qquad \mathrm{pairSign}(p) = (-1)^{p_1 p_2},$$
we expand `(-1)^{m · g(t)}` backward from gate `h - 1` down to `0` (`master_backward_expansion`):
$$(-1)^{m \cdot g(t)} = 4^{-h} \sum_{\omega \in (\mathbb{F}_2^2)^h} 2^{|U|} \prod_{j : U_j = 1} \mathrm{pairSign}(\omega_j) \cdot (-1)^{t \cdot U} \cdot (-1)^{\zeta(\omega, U)},$$
where `U = L(ω)(m)` (`usedMap u v ω m`) is the **used mask** produced by composing the lower-triangular shears `m ↦ m + m_j (ω_{j,1} u_j + ω_{j,2} v_j)`, and `ζ(ω, U) = ∑_{j : U_j = 1} (ω_{j,1} α_j + ω_{j,2} β_j)`.

Applying the 4-term identity to each terminal gate gives:
- **Single terminal (`terminal_modified_expansion`):** with missing mask `Y = 1 + U` (`missMask`),
  $$\phi_i(t, x) = \sum_{y \in \mathbb{F}_2^h} (-1)^{t \cdot (1 + y)} f_{i, y}(x),$$
  where the grouped subtotal `f_{i, y}(x)` vanishes whenever `p_i(y) = 0` (`subTotal1_eq_zero_of_prob_zero`, `subTotal2_eq_zero_of_prob_zero`) and satisfies `|E_x[\phi_i(0, x) f_{i, y}(x)]| ≤ 2^{h + 1 - m} p_i(y) 2^{-|y|}` (`subTotal1_corr_le`, `subTotal2_corr_le`). Crucially, for expression 1, `usedMap_supp_lt` guarantees `U` is supported strictly on `< a`, so `ζ(ω, U) ∈ V`, hence `q₁ + offset ∈ S \ V` even when `a < h` (and every coordinate `j ≥ a` is forced to `1` in `Y₁`).
- **Simultaneous pair (`pair_modified_expansion`, `td_pair_flip_upper`):** coupling independent terminal pairs `(p₁, p₂)` with ONE shared helper randomness `ω` gives `U₁ + U₂ = Y₁ + Y₂`. Averaging `φ₁(0) φ₂(0) φ₁(t) φ₂(t)` over `x ∈ X` and `t ∈ flipSet U := {t : t|_U = 0}` annihilates every term with `supp(Y₁ + Y₂) ⊄ U`:
  $$\mathbb{E}_x \mathbb{E}_{t \in \mathrm{flipSet}(U)}[\phi_1(0)\phi_2(0)\phi_1(t)\phi_2(t)] \le 4 \cdot 2^{-m} \, \mathbb{E}_{\mathrm{PairRand}}\!\left[\mathbf{1}_{\mathrm{supp}(Y_1 + Y_2) \subseteq U} \cdot 2^{|Y_1 + Y_2|}\right].$$

Setting `U = Finset.univ` (`flipSet = {0}`) gives the **ordinary pair inequality** (`td_pair_ineq`): `1 ≤ 4 · 2^{-m} E[2^{|Y₁ + Y₂|}]`. Summing the single-expression bounds over `y` gives the **single-expression score inequalities** (`td_single_score_1`, `td_single_score_2`): `1 ≤ 2^{h + 1 - m} E[2^{-|Y_i|}]`.

Immediate consequences:
- `h ≥ m - 1` (`td_helpers_ge_m_sub_1`), giving `G ≥ d + m - 1`.
- If `h = m - 1` and `m ≥ 3`, then `E[2^{-|Y_i|}] ≥ 1` forces `Y₁ = Y₂ = 0` deterministically, so `td_pair_ineq` gives `1 ≤ 4 · 2^{-m} ≤ 1/2`, contradiction (`td_helpers_ge_m`) ⇒ **`G ≥ d + m` for ALL `m ≥ 3`!**

### Pointwise Flip-Indicator Derivation (`expr_flip_behavior`, `flip_avg_lower`)
Fix any coordinate subset `U ⊆ Fin h` and consider `t ∈ flipSet U` (so `t · y = 0` for every mask `y` with `supp(y) ⊆ U`):
1. **Short-in-`U` case (`expr_flip_behavior.1`):** If every reachable mask `y` (`p(y) > 0`) satisfies `supp(y) ⊆ U`, then for every `t ∈ flipSet U`:
   $$(-1)^{t \cdot 1} \phi(t, x) = \sum_{y : p(y) > 0} (-1)^{t \cdot y} f_y(x) = \sum_{y : p(y) > 0} f_y(x) = \phi(0, x).$$
2. **Unique-long-`L` case (`expr_flip_behavior.2`):** Suppose `L` has `wt L ≥ 1` and every other reachable mask `y ≠ L` has `supp(y) ⊆ U` AND is disjoint from `L` (`y_j ≠ 0 ⇒ L_j = 0`).
   - Pick any coordinate `k ∈ supp(L)` (`L_k = 1`) and flip `t = e_k`. For `y = L`, `e_k · (1 + L) = 0`; for every other reachable `y ≠ L`, `y_k = 0` so `e_k · (1 + y) = 1`. Adding `φ(0, x)` and `φ(e_k, x)` cancels all `y ≠ L`:
     $$\phi(0, x) + \phi(e_k, x) = 2 f_L(x) \implies f_L(x) = \frac{\phi(0, x) + \phi(e_k, x)}{2}.$$
   - Since `φ(0, x), φ(e_k, x) ∈ {±1}`, the product `E(x) := φ(0, x) f_L(x) = (1 + φ(0, x) φ(e_k, x)) / 2` takes values strictly in `{0, 1}`! Moreover `f_L(x) = 0` when `E(x) = 0` and `f_L(x) = φ(0, x)` when `E(x) = 1`.
   - For any `t ∈ flipSet U`, subtracting `φ(0, x)` from `(-1)^{t·1} φ(t, x)` cancels every reachable `y ≠ L` (since `t · y = 0`), leaving:
     $$(-1)^{t \cdot 1} \phi(t, x) - \phi(0, x) = \bigl((-1)^{t \cdot L} - 1\bigr) f_L(x) \implies (-1)^{t \cdot 1} \phi(t, x) = \phi(0, x) \cdot \begin{cases} (-1)^{t \cdot L} & \text{if } E(x) = 1, \\ 1 & \text{if } E(x) = 0. \end{cases}$$
3. **Combined simultaneous-flip lower bound (`flip_avg_lower`):** Suppose expressions 1 and 2 have `{0, 1}`-indicators `E₁, E₂` and masks `L₁, L₂` such that `E_i(x) = 1` implies `supp(L_i) ⊄ U` (with `E_i ≡ 0` in the short-in-`U` case). Multiplying the two identities uses `((-1)^{t·1})^2 = 1` and `φ_i(0, x)^2 = 1`:
   $$\phi_1(0, x)\phi_2(0, x)\phi_1(t, x)\phi_2(t, x) = \begin{cases} 1 & \text{if } E_1(x) = 0, E_2(x) = 0, \\ (-1)^{t \cdot L_2} & \text{if } E_1(x) = 0, E_2(x) = 1, \\ (-1)^{t \cdot L_1} & \text{if } E_1(x) = 1, E_2(x) = 0, \\ (-1)^{t \cdot (L_1 + L_2)} & \text{if } E_1(x) = 1, E_2(x) = 1. \end{cases}$$
   Summing over `t ∈ flipSet U` via character orthogonality (`sum_flipSet_chi_dot`):
   - `E₁ = E₂ = 0` gives `|flipSet U|`;
   - `E₁ + E₂ = 1` gives `0` (because `supp(L_i) ⊄ U`);
   - `E₁ = E₂ = 1` gives `|flipSet U| ≥ 0` or `0 ≥ 0` (always `≥ -|flipSet U| = |flipSet U| (1 - 1 - 1)`!).
   Hence pointwise `∑_{t ∈ flipSet U} φ₁(0) φ₂(0) φ₁(t) φ₂(t) ≥ |flipSet U| · (1 - E₁(x) - E₂(x))`, and averaging over `x ∈ X` yields:
   $$\mathbb{E}_x \mathbb{E}_{t \in \mathrm{flipSet}(U)}[\phi_1(0)\phi_2(0)\phi_1(t)\phi_2(t)] \ge 1 - \mathbb{E}_x[E_1] - \mathbb{E}_x[E_2].$$
   Finally, whenever `h = m` and `E_i(x) = φ_i(0, x) f_{i, L_i}(x)` with `wt L_i ≥ 3`, `subTotal_corr_le` bounds `E_x[E_i] ≤ 2 p_i(L_i) 2^{-wt L_i} ≤ p_i(L_i) / 4`.

---

## 4. Key Count Formula, Strict Singleton Pivot Budget & Single-Expression Classification

Because `u, v` are strictly lower-triangular, `Y = 1 + U` occurs iff `1 + y + c ∈ im(M_y)`, where `M_y := colMap u v uT vT y` has active columns `{uT, vT} ∪ {u_j, v_j : y_j = 0}` (`missMask_eq_iff`). Therefore (`missProb_eq`):
$$p(y) = \begin{cases} 2^{-r_y} & \text{if } 1 + y + c \in \mathrm{im}(M_y), \\ 0 & \text{otherwise}, \end{cases} \qquad r_y := \mathrm{rank}_{\mathbb{F}_2}(M_y).$$

Suppose `h = m`, so `score := E[2^{-|Y|}] ≥ 1/2`. Set `r := r_0 = \mathrm{rank}(M_0)` and define the integer multiplicity `mult(y) := 2^{r - r_y}` (if `p(y) > 0`, else `0`), so `∑_y mult(y) = 2^r` and `2 M₂ + 3 M₃ ≤ 4` (`score_ge_half_nat_ineq`).

### Strict Singleton Pivot Budget (`singleton_pivot_budget`)
Choose a column basis `P` of `im(M_0)` (`|P| = r`), and let `b_j ∈ {0, 1, 2}` be the number of basis columns in `P` coming from helper gate `j` (`u_j, v_j`). Deleting gate `j` keeps `P \ P_j` linearly independent inside `im(M_{e_j})`, so `r_{e_j} ≥ r - b_j`, giving `mult(e_j) ≤ 2^{b_j}` and `∑_j b_j ≤ r`.

Moreover, let `I := {j : p(e_j) > 0}` be the set of reachable singletons. **Whenever `|I| ≥ 2` OR (`0` is reachable and `|I| ≥ 1`), the strict budget holds:**
$$\sum_{j \in I} b_j \le r - 1.$$
*Proof:* Let `j* = max I`. By strict lower-triangularity (`j ≤ j* ⇒ u_j(j*) = v_j(j*) = 0`), every column in `⋃_{j ∈ I} P_j` vanishes at coordinate `j*`. Yet `im(M_0)` contains a vector whose `j*`-th coordinate is `1`: specifically `e_{j*} = (1 + e_{j*} + c) + (1 + 0 + c)` when `0` is reachable, or `e_{j*} + e_{j₁} = (1 + e_{j*} + c) + (1 + e_{j₁} + c)` for a second `j₁ ∈ I` (`j₁ < j*`) when `|I| ≥ 2`. Therefore `P` cannot be contained in `⋃_{j ∈ I} P_j`, forcing at least one basis column outside `I`, i.e., `∑_{j ∈ I} b_j ≤ r - 1`.

Combining the strict singleton pivot budget (`2 · 2^{b_j} ≤ 2 + 3 b_j` for `b_j ≤ 2`) with `2 M₂ + 3 M₃ ≤ 4` forces:
1. **`r ≤ 3`** (and `r ≤ 2` with only weight-`1` masks if `p(0) = 0`) (`rank_le_three_of_score`);
2. **`r3_short_not_two_singletons`:** When `r = 3`, `p(0) > 0`, no long mask (`wt ≥ 3`) is reachable, **and the combined singleton multiplicity satisfies `M₁ ≥ 5` (forced by `score ≥ 1/2`, since `2 M₂ ≤ 4 ⇒ M₂ ≤ 2` and `1 + M₁ + M₂ = 8`)**, `|I| = 2` is impossible: if `I = {a < b}`, projecting onto `(a, b)` gives `r_{e_a} ≥ 2` (`mult(e_a) ≤ 2`), so `M₁ ≥ 5` forces `mult(e_b) ≥ 3`, i.e., `r_{e_b} = 1`! This forces all helper columns `u_j, v_j` for `j < b` to vanish, making the entire 2D plane `P = span{u_b, v_b}` reachable and producing a 3rd singleton in `P` by weight parity, contradiction! *(Note: the `M₁ ≥ 5` / `score ≥ 1/2` hypothesis is genuinely necessary — without it, `r = 3` short examples with `|I| = 2` exist, e.g., at `h = 5, score = 13/32`.)* Thus every `r = 3` short survivor with `score ≥ 1/2` has `|I| = 3` and total support size `≤ 3`.

Consequently (`single_expr_classify`), EVERY expression with `score ≥ 1/2` falls into one of three classes (`ExprClass`):
- **`long`:** unique reachable long mask `L` (`wt L ≥ 3`) with `p(L) = p(0) ≤ 1/2`; all other reachable masks have `wt ≤ 1`, are disjoint from `L`, and their union support `U_short` satisfies `|U_short| ≤ 1`.
- **`nonExcShort`:** every reachable mask has `wt ≤ 2`, total support size `≤ 3`, and `E[4^{|Y|}] ≤ 53/8`.
- **`excShort`:** unique reachable doubleton `D` (`wt D = 2, p(D) = 1/2`), `p(0) > 0`, all other reachable masks have `wt ≤ 1`, support size `≤ 3`, `E[4^{|Y|}] ≤ 37/4`, `E[2^{|Y|}] ≤ 11/4`, and either `(r = 1, im(M_0) = span{D})` or `(r = 2, r_D = 1, im(M_0) = span{D, e_k})`.

---

## 5. Contradiction at `h = m`, `m ≥ 5` (`td_helpers_ge_m_add_1`)

At `h = m ≥ 5`, we have `score₁ ≥ 1/2`, `score₂ ≥ 1/2`, `4 · 2^{-m} ≤ 1/8`, and `E[2^{|Y₁ + Y₂|}] ≥ 8`. Classify BOTH expressions via `single_expr_classify` and dispatch all 9 pairs:

1. **Short vs. Short, at least one `nonExcShort` (3 cases):** By Cauchy–Schwarz (`pair_cauchy_schwarz`),
   `64 ≤ (E[2^{|Y₁ + Y₂|}])^2 ≤ E[4^{|Y₁|}] · E[4^{|Y₂|}] ≤ (37/4)(53/8) = 1961/32 < 64`. $\bot$
2. **`(excShort, excShort)` (1 case):**
   - **All helper columns zero (`u = v = 0`):** `usedMap = id`, so `Y₁` and `Y₂` are independent (`pair_expect_prod_of_zero_helpers`), giving `E[2^{|Y₁ + Y₂|}] ≤ E[2^{|Y₁|}] E[2^{|Y₂|}] ≤ (11/4)^2 = 121/16 < 8`. $\bot$
   - **Some helper column nonzero:** `exc_short_doubletons_overlap` proves `D₁` and `D₂` must share a coordinate (any shared weight-`≥ 2` column contains `supp(D₁) ∪ supp(D₂)` of size `4`, contradicting `wt ≤ 3`; if all nonzero helper columns have weight `1`, a single `e_s` lies in both ranges, neither side can have rank `1`, and on the side where `D_a(s) = 0` all helper gates outside `D_a` must vanish, collapsing `r_b(D_b) = r_b(0) = 2 ≠ 1`). Thus `wt(D₁ + D₂) ≤ 2`, so `wt(Y₁ + Y₂) ≤ 3` everywhere and `≤ 2` whenever `Y₁ = 0` (`p₁(0) > 0`), yielding `E[2^{|Y₁ + Y₂|}] ≤ 8 - 4 p₁(0) < 8`. $\bot$
3. **`(long, long)` (1 case, `td_long_long_contra`):** Take `U := U₁ ∪ U₂` (`|U| ≤ 2 < 3 ≤ wt L_i`). By Section 3's flip-indicator derivation (`flip_avg_lower`), LHS `≥ 1 - E_x[E₁] - E_x[E₂] ≥ 1 - 1/8 - 1/8 = 3/4`, while `td_pair_flip_upper` gives RHS `≤ (1/8) · 2^{|U|} ≤ 1/2`. $\bot$
4. **`(long, short)` and `(short, long)` (4 cases):** Let `U := U_long ∪ U_short`.
   - **If `L` extends outside `U`:** `flip_avg_lower` with `E_short ≡ 0` gives LHS `≥ 1 - p(L)/4`. On the RHS, `supp(Y₁ + Y₂) ⊆ U` forces `Y_long ≠ L`, hence `wt(Y₁ + Y₂) ≤ 1 + 2 = 3` and `P(supp ⊆ U) ≤ 1 - p(L)`, giving RHS `≤ (1/8) · 8 · (1 - p(L)) = 1 - p(L) < 1 - p(L)/4`. $\bot$
   - **If `supp(L) ⊆ U`:** Disjointness from `U_long` forces `supp(L) ⊆ U_short` (`|U_short| ≤ 3`). Hence `wt(Y₁ + Y₂) ≤ 3` everywhere and `≤ 2` whenever `Y_long = 0` (`p(0) > 0`), giving `E[2^{|Y₁ + Y₂|}] ≤ 8 - 4 p(0) < 8`. $\bot$

Thus `h ≥ m + 1`, so **`G ≥ h + d ≥ d + m + 1`**!

---

## 6. Quadratic Polar-Rank Walsh-Bias Bridge & `GF(2^n)` Corollaries

For any finite `𝔽₂`-vector space `E`, any quadratic `f : E → 𝔽₂` (`IsQuad f`), and any affine `c + ℓ` (`isQuad_walsh_sum_sq_eq`):
$$\left(\sum_{x \in E} (-1)^{f(x) + c + \ell(x)}\right)^2 = |E| \sum_{a \in \ker(\mathrm{polarForm}\, f)} (-1)^{f(a) + f(0) + \ell(a)} \le |E| \cdot |\ker(\mathrm{polarForm}\, f)| = \frac{|E|^2}{2^{\mathrm{quadRank}(f)}}.$$
Hence `2m ≤ quadRank(f)` implies Walsh bias `≤ 2^{-m}` (`isQuad_bias_le_of_quadRank`), without needing Dickson's normal form.

For `GF(2^n)` multiplication over any field `K ≅ GF(2^n)` and any nonzero functional `λ : K →ₗ 𝔽₂`, `polarVal(λ(xy))((a, b), (x, y)) = λ(ay) + λ(xb)` has trivial kernel `ker = ⊥` (`fieldMulQuad_ker_eq_bot`), giving:
- `quadRank = 2n` (`fieldMulQuad_quadRank_eq_two_n`), and
- Exact bent equality `|∑_{p ∈ K × K} (-1)^{λ(p_1 p_2) + c + ℓ(p)}| = 2^n` (`fieldMulQuad_walsh_exact`), i.e., normalized Walsh bias identically `2^{-n}` (`fieldMulBool_walsh_exact`), plus linear independence of the `n` output coordinates modulo affine functions (`fieldMulBool_indep_and_bias`).

Applying Sections 5 & 6 with `d = m = n` gives `MC(GF(2^n)) ≥ 2n` for all `n ≥ 3` and `MC(GF(2^n)) ≥ 2n + 1` for all `n ≥ 5` (`GF(2^5) ≥ 11`, **AES `≥ 17`**, **GCM `≥ 257`**, **B-233 `≥ 467`**, **B-283 `≥ 567`**), for both `MCCircuit` and full 16-gate `B2Circuit`.
