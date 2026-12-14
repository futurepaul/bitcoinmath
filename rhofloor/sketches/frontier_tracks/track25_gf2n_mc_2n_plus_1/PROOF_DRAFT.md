# Track 25 Proof Draft — Analytic Proof of `MC ≥ d + m + 1` (`d ≥ 2, m ≥ 5`) & Unrestricted `MC(GF(2^n)) ≥ 2n + 1` (`n ≥ 5`)

This document mirrors the exact architecture formalized in `rhofloor/RhoFloor/Frontier/Track25.lean` (Sections 1–7). Mathematical architecture credited to `cave-math/stability/{rank,sharing}` with the two audit tightenings (`a < h` unified handling and strengthened `r = 3` short-support impossibility) incorporated throughout.

---

## 1. Setup: Product Programs & Bias Cap

Let `X` be a nonempty finite type, `V ≤ S ≤ (X → 𝔽₂)` be `𝔽₂`-subspaces, and `F : Fin d → (X → 𝔽₂)` (`d ≥ 2`) satisfy:
1. `F i ∈ S` for all `i`, and `F` is linearly independent modulo `V`;
2. **Uniform bias cap `HasBiasBound V S m`:** for every `w ∈ S \ V`,
   $$\left|\sum_{x \in X} (-1)^{w(x)}\right| \le |X| \cdot 2^{-m}.$$

A **`G`-AND product program above `V`** is a sequence `p : Fin G → (X → 𝔽₂)` where each gate `p_t = L_t · R_t` multiplies two elements of `prefixSpan V p t := V + span{p_0, ..., p_{t-1}}`, and `S ≤ prefixSpan V p G`. Every `MCCircuit N d` (and via `b2Circuit_to_mcCircuit`, every `B2Circuit N d` with `mcSize = nonlinearGateCount`) yields a product program above `V = affSubspace N` (`mcCircuit_to_productProgram`).

---

## 2. Helper / Terminal Extraction (`helper_terminal_extract`)

Scan the `G` gates left to right, classifying each gate `p_t` relative to `S` and the current span `W_t = V + span(Q) + span(H)`:
- **Redundant (`p_t ∈ W_t`):** discard.
- **Terminal (`(W_t + span{p_t}) ∩ S > (V + span(Q))`):** extract a new target `q ∈ S \ (V + span(Q))` expressed as `q = γ + c·g + (α_T + u_T·g)(β_T + v_T·g)` using only helpers `g` created so far.
- **Helper (otherwise):** append `p_t` to `H`, preserving `span(H) ∩ S = {0}` (`span_disj_snoc`).

When the scan terminates, `S ≤ V + span(Q)`, so linear independence of `F` mod `V` forces `|Q| ≥ d ≥ 2`. Stopping at the second terminal extraction yields `TwoTargetData V S` with `h` helper gates (`h + d ≤ G`), `a ≤ h` helpers before terminal 1, strictly lower-triangular helper incidence matrices `u, v : Fin h → 𝔽₂^h`, and two target expressions:
- `q₁ ∈ S \ V` using only helpers `< a` (`c₁, uT₁, vT₁` vanish on `≥ a`), with `α_j, β_j ∈ V` for `j < a` and `γ₁, αT₁, βT₁ ∈ V`;
- `q₂ ∈ S \ (V + span{q₁})` using all `h` helpers, with `α_j, β_j, γ₂, αT₂, βT₂ ∈ V + span{q₁}`.

---

## 3. Master Modified Backward Expansion (`master_backward_expansion`, `pair_modified_expansion`)

For any helper flip vector `t ∈ 𝔽₂^h`, define the modified helper sequence `g_j(t)` recursively by
$$g_j(t) = t_j + (\alpha_j + u_j \cdot g(t))(\beta_j + v_j \cdot g(t)).$$
At `t = 0`, `g(0) = g` (`gMod_zero_eq`). Using the exact 4-term identity
$$(-1)^{ab} = \frac{1}{2}\sum_{p \in \mathbb{F}_2^2} \mathrm{pairSign}(p)\, (-1)^{p_1 a + p_2 b}, \qquad \mathrm{pairSign}(p) = (-1)^{p_1 p_2},$$
we expand any linear combination `(-1)^{m · g(t)}` backward from gate `h - 1` down to `0`.

Each helper gate `j` draws an independent `ω_j ∈ 𝔽₂^2`. Letting `L(ω) : 𝔽₂^h →ₗ 𝔽₂^h` (`usedMap u v ω`) be the product of elementary lower-triangular shears `m ↦ m + m_j (ω_{j,1} u_j + ω_{j,2} v_j)`, we obtain (`master_backward_expansion`):
$$(-1)^{m \cdot g(t)} = 4^{-h} \sum_{\omega \in (\mathbb{F}_2^2)^h} 2^{|U|} \prod_{j : U_j = 1} \mathrm{pairSign}(\omega_j) \cdot (-1)^{t \cdot U} \cdot (-1)^{\zeta(\omega, U)},$$
where `U = L(ω)(m)` is the **used mask** and `ζ(ω, U) = ∑_{j : U_j = 1} (ω_{j,1} α_j + ω_{j,2} β_j)`.

Applying the 4-term identity once more to each terminal gate gives:
- **Single terminal (`terminal_modified_expansion`):** with missing mask `Y = 1 + U` (`missMask`),
  $$\phi_i(t, x) = \sum_{y \in \mathbb{F}_2^h} (-1)^{t \cdot (1 + y)} f_{i, y}(x),$$
  where the grouped subtotal `f_{i, y}` satisfies `|E_x[\phi_i(0, x) f_{i, y}(x)]| ≤ 2^{h + 1 - m} p_i(y) 2^{-|y|}` (`subTotal1_corr_le`, `subTotal2_corr_le`). Crucially, for expression 1, `usedMap_supp_lt` guarantees `U` is supported on `< a`, so `ζ(ω, U) ∈ V`, hence `q₁ + offset ∈ S \ V` even when `a < h`!
- **Simultaneous pair (`pair_modified_expansion`):** coupling two independent terminal pairs `(p₁, p₂)` with ONE shared helper randomness `ω` gives `U₁ + U₂ = Y₁ + Y₂`! Averaging `φ₁(0) φ₂(0) φ₁(t) φ₂(t)` over `x ∈ X` and `t ∈ flipSet U := {t : t|_U = 0}` kills every term with `supp(Y₁ + Y₂) ⊄ U` (`td_pair_flip_upper`):
  $$\mathbb{E}_x \mathbb{E}_{t \in \mathrm{flipSet}(U)}[\phi_1(0)\phi_2(0)\phi_1(t)\phi_2(t)] \le 4 \cdot 2^{-m} \, \mathbb{E}_{\mathrm{PairRand}}\!\left[\mathbf{1}_{\mathrm{supp}(Y_1 + Y_2) \subseteq U} \cdot 2^{|Y_1 + Y_2|}\right].$$

Setting `U = Finset.univ` (`flipSet = {0}`) yields the **ordinary pair inequality** (`td_pair_ineq`):
$$1 \le 4 \cdot 2^{-m} \, \mathbb{E}\!\left[2^{|Y_1 + Y_2|}\right].$$
Summing the single-expression bounds over `y` yields the **single-expression score inequalities** (`td_single_score_1`, `td_single_score_2`):
$$1 \le 2^{h + 1 - m} \, \mathbb{E}\!\left[2^{-|Y_i|}\right].$$

Immediate consequences:
- `h ≥ m - 1` (`td_helpers_ge_m_sub_1`), giving `G ≥ d + m - 1`.
- If `h = m - 1` and `m ≥ 3`, then `E[2^{-|Y_i|}] ≥ 1` forces `Y₁ = Y₂ = 0` deterministically, so `td_pair_ineq` gives `1 ≤ 4 · 2^{-m} ≤ 1/2`, contradiction (`td_helpers_ge_m`) ⇒ **`G ≥ d + m` for ALL `m ≥ 3`!**

---

## 4. Key Count Formula & Single-Expression Classification (`missProb_eq`, `single_expr_classify`)

Because `u, v` are strictly lower-triangular, `Y = 1 + U` is fixed by the backward shear iff `1 + y + c` lies in the image of the linear column map `colMap u v uT vT y` whose active columns are `{uT, vT} ∪ {u_j, v_j : y_j = 0}` (`missMask_eq_iff`). Therefore (`missProb_eq`):
$$p(y) = \begin{cases} 2^{-r_y} & \text{if } 1 + y + c \in \mathrm{im}(M_y), \\ 0 & \text{otherwise}, \end{cases} \qquad r_y := \mathrm{rank}_{\mathbb{F}_2}(M_y).$$

Suppose `h = m`, so `score := E[2^{-|Y|}] ≥ 1/2`. Set `r := r_0 = \mathrm{rank}(M_0)` and define the integer multiplicity `mult(y) := 2^{r - r_y}` (if `p(y) > 0`, else `0`), so `∑_y mult(y) = 2^r` and `2 · M₂ + 3 · M₃ ≤ 4` (`score_ge_half_nat_ineq`).

By the **singleton pivot budget** (`singleton_pivot_budget`): each reachable singleton `e_j` drops rank by `b_j = r - r_{e_j} ≤ 2`, and `∑_{j ∈ I} b_j ≤ r` (or `≤ r - 1` if `p(0) > 0` and some non-singleton has `r_y = r`, since dropping all columns in `I` still preserves at least one basis vector). This forces:
1. **`r ≤ 3`** (and `r ≤ 2` with only weight-`1` masks if `p(0) = 0`) (`rank_le_three_of_score`);
2. **`r3_short_not_two_singletons`:** when `r = 3`, `p(0) > 0`, and no long mask (`wt ≥ 3`) is reachable, `|I| = 2` is impossible (if `I = {a < b}`, then `r_{e_b} = 1` forces `u_j = v_j = 0` for all `j < b`, making all 4 vectors of `P = span{u_b, v_b}` reachable and producing a 3rd singleton in `P` by weight parity). Hence `|I| = 3`, so support size `≤ 3`.

Consequently (`single_expr_classify`), EVERY expression with `score ≥ 1/2` falls into one of three disjoint classes (`ExprClass`):
- **`long`:** unique reachable long mask `L` (`wt L ≥ 3`) with `p(L) = p(0) ≤ 1/2`, all other reachable masks have `wt ≤ 1`, are disjoint from `L`, and their union support `U_short` satisfies `|U_short| ≤ 1`.
- **`nonExcShort`:** every reachable mask has `wt ≤ 2`, total support size `≤ 3`, and second moment `E[4^{|Y|}] ≤ 53/8`.
- **`excShort`:** unique reachable doubleton `D` (`wt D = 2, p(D) = 1/2`), `p(0) > 0`, all other reachable masks have `wt ≤ 1`, support size `≤ 3`, `E[4^{|Y|}] ≤ 37/4`, `E[2^{|Y|}] ≤ 11/4`, and either `r = 1` with `im(M_0) = span{D}` or `r = 2, r_D = 1` with `im(M_0) = span{D, e_k}`.

---

## 5. Contradiction at `h = m`, `m ≥ 5` (`td_helpers_ge_m_add_1`)

At `h = m ≥ 5`, we have `score₁ ≥ 1/2`, `score₂ ≥ 1/2`, `4 · 2^{-m} ≤ 1/8`, and `E[2^{|Y₁ + Y₂|}] ≥ 8`. Classify BOTH expressions via `single_expr_classify` and dispatch all 9 combinations:

1. **Short vs. Short, at least one `nonExcShort` (3 cases):**
   By Cauchy–Schwarz (`pair_cauchy_schwarz`),
   $$64 \le \left(\mathbb{E}[2^{|Y_1 + Y_2|}]\right)^2 \le \mathbb{E}[4^{|Y_1|}] \cdot \mathbb{E}[4^{|Y_2|}] \le \frac{37}{4} \cdot \frac{53}{8} = \frac{1961}{32} < 64. \quad\bot$$
2. **`(excShort, excShort)` (1 case):**
   - **All helper columns zero (`u = v = 0`):** `usedMap = id`, so `Y₁` and `Y₂` are independent (`pair_expect_prod_of_zero_helpers`), giving `E[2^{|Y₁ + Y₂|}] ≤ E[2^{|Y₁|}] E[2^{|Y₂|}] ≤ (11/4)^2 = 121/16 < 8`. $\bot$
   - **Some helper column nonzero:** `exc_short_doubletons_overlap` proves `D₁` and `D₂` MUST share a coordinate (any shared weight-`≥ 2` column contains `supp(D₁) ∪ supp(D₂)` of size `4`, contradicting `wt ≤ 3`; if all nonzero helper columns have weight `1`, a single `e_s` lies in both ranges, neither side can have rank `1`, and on the side where `D_a(s) = 0` all helper gates outside `D_a` must vanish, collapsing `colRank_b(D_b) = colRank_b(0) = 2 ≠ 1`!). Hence `wt(D₁ + D₂) ≤ 2`, so `wt(Y₁ + Y₂) ≤ 3` everywhere and `≤ 2` whenever `Y₁ = 0` (`p₁(0) > 0`), yielding `E[2^{|Y₁ + Y₂|}] ≤ 8 - 4 p₁(0) < 8`. $\bot$
3. **`(long, long)` (1 case, `td_long_long_contra`):**
   Take `U := U₁ ∪ U₂` (`|U| ≤ 2 < 3 ≤ wt L_i`). Simultaneous flips on `flipSet U` (`expr_flip_behavior`, `flip_avg_lower`) give LHS `≥ 1 - E₁ - E₂ ≥ 1 - 1/8 - 1/8 = 3/4`, while `td_pair_flip_upper` gives RHS `≤ (1/8) · 2^{|U|} ≤ 1/2`. $\bot$
4. **`(long, short)` and `(short, long)` (4 cases):**
   Let `U := U_long ∪ U_short`.
   - **If `L` extends outside `U`:** simultaneous flips on `flipSet U` give LHS `≥ 1 - p(L)/4`. On the RHS, `supp(Y₁ + Y₂) ⊆ U` forces `Y_long ≠ L`, hence `wt(Y₁ + Y₂) ≤ 1 + 2 = 3` and `P(supp ⊆ U) ≤ 1 - p(L)`, giving RHS `≤ (1/8) · 8 · (1 - p(L)) = 1 - p(L) < 1 - p(L)/4`. $\bot$
   - **If `supp(L) ⊆ U`:** disjointness from `U_long` forces `supp(L) ⊆ U_short` (`|U_short| ≤ 3`). Hence `wt(Y₁ + Y₂) ≤ 3` everywhere and `≤ 2` whenever `Y_long = 0` (`p(0) > 0`), giving `E[2^{|Y₁ + Y₂|}] ≤ 8 - 4 p(0) < 8`. $\bot$

Thus `h ≥ m + 1`, so **`G ≥ h + d ≥ d + m + 1`**!

---

## 6. Quadratic Polar-Rank Walsh-Bias Bridge & `GF(2^n)` Bent Equality

For any finite `𝔽₂`-vector space `E`, any quadratic `f : E → 𝔽₂` (`IsQuad f`), and any affine `c + ℓ` (`isQuad_walsh_sum_sq_eq`):
$$\left(\sum_{x \in E} (-1)^{f(x) + c + \ell(x)}\right)^2 = |E| \sum_{a \in \ker(\mathrm{polarForm}\, f)} (-1)^{f(a) + f(0) + \ell(a)} \le |E| \cdot |\ker(\mathrm{polarForm}\, f)| = \frac{|E|^2}{2^{\mathrm{quadRank}(f)}}.$$
Hence `2m ≤ quadRank(f)` implies Walsh bias `≤ 2^{-m}` (`isQuad_bias_le_of_quadRank`), without needing Dickson's normal form.

For `GF(2^n)` multiplication over any field `K ≅ GF(2^n)` and any nonzero functional `λ : K →ₗ 𝔽₂`, `polarVal(λ(xy))((a, b), (x, y)) = λ(ay) + λ(xb)` has trivial kernel `ker = ⊥` (`fieldMulQuad_ker_eq_bot`), hence:
- `quadRank = 2n` (`fieldMulQuad_quadRank_eq_two_n`), and
- Exact bent equality `|∑_{p ∈ K × K} (-1)^{λ(p_1 p_2) + c + ℓ(p)}| = 2^n` (`fieldMulQuad_walsh_exact`), i.e., normalized Walsh bias identically `2^{-n}` (`fieldMulBool_walsh_exact`).

Applying Sections 5 & 6 with `d = m = n` gives:
- `MC(GF(2^n)) ≥ 2n` for all `n ≥ 3`,
- `MC(GF(2^n)) ≥ 2n + 1` for all `n ≥ 5` (including `GF(2^5) ≥ 11`, **AES `≥ 17`**, **GCM `≥ 257`**, **B-233 `≥ 467`**, **B-283 `≥ 567`**), for both `MCCircuit` and full 16-gate `B2Circuit`.
