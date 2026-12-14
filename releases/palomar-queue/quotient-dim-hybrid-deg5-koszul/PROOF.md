# Mathematical Proof Exposition & 46-Theorem Concordance for `quotient-dim-hybrid-deg5-koszul`

This document presents the self-contained mathematical architecture formalized in `QuotientDimDeg5Koszul/` and exported through [`Solution.lean`](./Solution.lean) against [`Challenge.lean`](./Challenge.lean) (`46` headline theorems, `87` audited definitions/structures/non-`Prop` projections plus `6` `Prop` structure projections, zero `sorry` in `Solution.lean` and `QuotientDimDeg5Koszul/`, strictly standard foundations `[propext, Classical.choice, Quot.sound]`, and independently cross-checked by [`verify_track36.py`](./verify_track36.py)).

---

## 1. Front A — Exact `deg4GateCount ≤ 1` Zero-Cut Collapse, `4s + 6` Exterior Factorization Rigidity, Weaker Quotient-Dimension `degQuotDim 3 ≤ t₄` Variant, & Rim Wall 36A

### 1.1 Exact `deg4GateCount ≤ 1` Zero-Cut Collapse (`ZeroCutAndFactorization.lean`)

Let $P : \mathrm{MCProgram}\; N\; m$ satisfy `IsDeg3ClosedOnGoodGates P` (every gate $g < m$ whose wire satisfies `IsDegLe 3` admits an equivalent factorization $u \cdot v$ through earlier wires $< N + g$ with both $u, v$ globally `IsDegLe 3`) and `deg4GateCount P ≤ 1`. Let $g_0$ be the unique gate wire (if any) with $\neg\mathrm{IsDegLe}\; 3\;(P.\mathrm{wireZ2}\; g_0)$. Since every wire preceding $g_0$ has algebraic degree $\le 3$, the lone high gate $g_0$ is a product of two affine combinations of degree-$\le 3$ wires and therefore has algebraic degree **at most 6** (under the stronger predicate `IsDeg3OrUnstructured22Program P`, it has degree **4**).

1. **Linear-combination exclusion (`coeff_eq_zero_of_not_isDegLe3_of_deg4GateCount_le_one`):** If $c_0 + \sum_j \alpha_j w_j \in \mathrm{RM}(3)$, subtracting all degree-$\le 3$ wire terms leaves $\alpha_{g_0} w_{g_0} \in \mathrm{RM}(3)$, forcing $\alpha_{g_0} = 0$ because $w_{g_0} \notin \mathrm{RM}(3)$.
2. **Ambient-space program reconstruction (`single_high_deg_gate_zero_cut_collapse`):** Because every degree-$\le 3$ gate has degree-$\le 3$ operands by `IsDeg3ClosedOnGoodGates`, zeroing out wire $g_0$ and masking $g_0$ to `false` in every degree-$\le 3$ gate operand produces $P' : \mathrm{MCProgram}\; N\; m$ on the **full ambient space $\top$ (`0` subspace cuts)** with `IsDegLeProgram 3 P'`, $\operatorname{degQuotDim}(P', 2) \le \operatorname{degQuotDim}(P, 2)$, $P'.\mathrm{wireZ2}\; i = P.\mathrm{wireZ2}\; i$ on every degree-$\le 3$ wire, $P'.\mathrm{wireZ2}\; g_0 = 0$, and exact agreement on every globally degree-$\le 3$ affine wire combination of $P$.
3. **Zero-cut `d_mix` and `d₂` `MM_n` bounds (`track36_single_deg4_zero_cut_dmix_mm`, `track36_single_deg4_zero_cut_mm`):** Feeding $P'$ into the embedded one-sided Coset-Dickson peeling engine (`deg3_pureB_coset_dickson_peeling` / `deg3_pureA_coset_dickson_peeling`) immediately proves:
   $$R_{\mathbb{F}_2}\!\left(\mathrm{MM}_{n - \lfloor\sqrt{d_{\mathrm{mix}}(C)}\rfloor}\right) \;\le\; 3150 \cdot C.\mathrm{mcSize}, \qquad R_{\mathbb{F}_2}\!\left(\mathrm{MM}_{n - \lfloor\sqrt{d_2(C)}\rfloor}\right) \;\le\; 3150 \cdot C.\mathrm{mcSize}.$$

---

### 1.2 Exterior Factorization Rigidity at `min_rank ≥ 4s + 6` & Sharp `s = 2, min_rank = 6` Witness (`ZeroCutAndFactorization.lean`)

**Theorem (`wedge22_mem_span_implies_factors_mem_span`):** Let $E$ be a finite-dimensional $\mathbb{F}_2$-vector space, let $\omega_1, \dots, \omega_s \in \Lambda^2(E)$ satisfy
$$\min_{c \in \mathbb{F}_2^s \setminus \{0\}} \operatorname{rank}\!\left(\sum_{i=1}^s c_i \omega_i\right) \;\ge\; 4s + 6,$$
and let $\alpha, \beta \in \Lambda^2(E)$ (of **unrestricted** rank, including rank $2$) satisfy
$$\alpha \wedge \beta \;=\; \sum_{i < j} \gamma_{ij} (\omega_i \wedge \omega_j) \;\ne\; 0 \quad \text{in } \Lambda^4(E).$$
Then **both** $\alpha \in \operatorname{span}\{\omega_1, \dots, \omega_s\}$ **and** $\beta \in \operatorname{span}\{\omega_1, \dots, \omega_s\}$.

*Proof (3 steps):*
1. **Uniform rank lower bound on every nonzero combination of $(\alpha, \beta)$:** For every $(c_0, c_1) \in \mathbb{F}_2^2 \setminus \{(0, 0)\}$, we establish
   $$\operatorname{rank}(c_0 \alpha + c_1 \beta) \;\ge\; 2s + 6.$$
   Indeed, suppose $\Omega_c := c_0 \alpha + c_1 \beta$ had $\operatorname{rank}(\Omega_c) < 2s + 6$. Because alternating bilinear forms over every field have even rank (`even_finrank_range_alternating`), $\operatorname{rank}(\Omega_c) \le 2(s + 2)$. By `alternating_exists_isotropic_codim_le`, $\Omega_c$ vanishes identically on an isotropic subspace $I \le E$ of codimension $\le s + 2$. On $I$, either $\beta|_I = 0$ or $\alpha|_I = c_1 \beta|_I$, so $(\alpha \wedge \beta)|_I = 0$ identically. Restricting $\omega_1, \dots, \omega_s$ to $I$ drops rank by at most $2(s + 2)$, leaving $\min\text{-}\operatorname{rank}(\omega|_I) \ge (4s + 6) - 2(s + 2) = 2s + 2$. By `exterior_wedge_pair_linear_independent` (Lemma L3), this forces $\gamma_{ij} = 0$ for all $i < j$, contradicting $\alpha \wedge \beta \ne 0$.
2. **Local span inclusion on $H_v$ via Lemma L1:** Fix $v \in E$ and set $H_v := \bigcap_{i=1}^s \ker(\iota_v \omega_i)$ ($\operatorname{codim} H_v \le s$). By Step 1, every nonzero $\mathbb{F}_2$-combination of $(\beta|_{H_v}, \alpha|_{H_v})$ has rank $\ge (2s + 6) - 2s = 6 = 2 \cdot 2 + 2$. Contracting $\alpha \wedge \beta = \sum_{i<j} \gamma_{ij} \omega_i \wedge \omega_j$ by $v$ on $H_v$ kills the right-hand side and leaves
   $$(\iota_v \alpha)|_{H_v} \wedge \beta|_{H_v} + (\iota_v \beta)|_{H_v} \wedge \alpha|_{H_v} = 0 \quad \text{in } \Lambda^3(H_v).$$
   Applying `exterior_threeForm_contraction_rigidity` (Lemma L1 for $2$ forms at minimum rank $\ge 6$) forces $(\iota_v \alpha)|_{H_v} = 0$ and $(\iota_v \beta)|_{H_v} = 0$, hence $\iota_v \alpha, \iota_v \beta \in \operatorname{span}\{\iota_v \omega_1, \dots, \iota_v \omega_s\}$ by kernel-inclusion duality.
3. **Global span inclusion via Lemma L2:** Since $\min\text{-}\operatorname{rank}(\omega) \ge 4s + 6 \ge 2s + 2$, `local_span_implies_global_span` (Lemma L2) yields $\alpha, \beta \in \operatorname{span}\{\omega_1, \dots, \omega_s\}$ globally. $\square$

**Supporting engines:**
- `peel_alt2_span_to_min_rank_add`: generalized iterative alternating-span peeling to threshold $2(\mathrm{mult} \cdot s' + \mathrm{bonus}) + 2$ with codimension $\le \mathrm{mult} \cdot \frac{s(s+1)}{2} + \mathrm{bonus} \cdot s$ (instantiated at $\mathrm{mult} = 2, \mathrm{bonus} = 2$ to reach $4s' + 6$ with codimension $\le 4 t_4^2 + 6 t_4$).
- `sum_lin_mul_quad_isDegLe2_iff_wedge12`: exact cubic algebraic bridge $\mathrm{IsDegLe}\; 2\;(\sum_i \ell_i q_i) \iff \sum_i \ell_i \wedge B_{q_i} = 0$ in $\Lambda^3(E)$.

**Exact verified sharpness counterexample (`factorization_rigidity_s2_rank6_counterexample`):** On $\mathbb{F}_2^6$, the four explicit alternating 2-forms (matching `ZeroCutAndFactorization.lean` and `verify_track36.py` Check A.1 bit-for-bit):
$$\omega_1 = e_0 \wedge e_1 + e_2 \wedge e_3 + e_4 \wedge e_5, \qquad \omega_2 = e_0 \wedge e_1 + e_0 \wedge e_2 + e_1 \wedge e_4 + e_3 \wedge e_5,$$
$$\alpha = e_0 \wedge e_5 + e_1 \wedge e_3, \qquad \beta = e_0 \wedge e_2 + e_0 \wedge e_5 + e_1 \wedge e_4 + e_2 \wedge e_4$$
satisfy $\operatorname{rank}(\omega_1) = \operatorname{rank}(\omega_2) = \operatorname{rank}(\omega_1 + \omega_2) = 6$ and $\alpha \wedge \beta = \omega_1 \wedge \omega_2 \ne 0$ in $\Lambda^4(\mathbb{F}_2^6)$ (evaluating to $1$ on $(0, 1, 3, 5)$), yet $\alpha \notin \operatorname{span}\{\omega_1, \omega_2\}$ (since $\alpha_{0,5} = 1$ while $(\omega_1)_{0,5} = (\omega_2)_{0,5} = 0$). This rules out $s = 2, \min\text{-}\operatorname{rank} = 6$ (leaving ranks $8, 10, 12$ at $s = 2$ open as a constant-factor refinement).

---

### 1.3 Weaker Quotient-Dimension `degQuotDim 3 ≤ t₄` Variant (`QuotientDimCollapse.lean`)

Given $P : \mathrm{MCProgram}\; N\; m$ and $V_0 \le \mathbb{F}_2^N$ satisfying `IsDeg3OrUnstructured22ProgramOn P V₀` and `degQuotDimOn P 3 V₀ ≤ t₄` (**arbitrarily many `(2, 2)` quartic gates**):

1. **Chronological quartic basis $B_4$ ($|B_4| \le t_4$):** Select a chronological basis $B_4$ of the wire classes in $(V_0 \to \mathbb{F}_2) / \mathrm{RM}(3)$ via `chronological_basis_subset`. Every gate $g$ satisfies $\delta_g := w_{N+g} + \sum_{b \in B_4, b \le g} c_{gb} w_{N+b} \in \mathrm{RM}(3)$ on $V_0$.
2. **Peeling the $\le 2 t_4$ operands of $B_4$ to $\min\text{-}\operatorname{rank} \ge 4|J| + 6$:** Applying `peel_alt2_span_to_min_rank_add` ($\mathrm{mult} = 2, \mathrm{bonus} = 2$) passes to $V^* \le V_0$ of codimension $\le 4 t_4^2 + 6 t_4$ with chronological operand basis $J$ ($|J| \le 2 t_4$) and affine decompositions $\mathrm{opB}(\kappa) = L_{\mathrm{tailB}}(\kappa) + c_{\mathrm{tailB}}(\kappa) + \sum_{a \in J, a \le \kappa} \lambda_B(\kappa, a)\,\mathrm{opB}(a)$.
3. **Factorizing arbitrarily many non-basis heavy gates (`heavy_gate_factor_on_Vsub`):** For every non-basis gate $g \notin B_4$ remaining non-cubic on $V^*$, its top 4-form $\alpha_g \wedge \beta_g$ lies in $\Lambda^2(\operatorname{span}\{\omega_a : a \in J, \mathrm{gate}(a) < g\})$ and is nonzero. By `wedge22_mem_span_implies_factors_mem_span` at $4|J| + 6$, **both** $\alpha_g, \beta_g$ lie in $\operatorname{span}\{\omega_a : a \in J, \mathrm{gate}(a) < g\}$. Hence on $V^*$:
   $$u_g = \ell_{L,g} + c_{L,g} + \sum_{\substack{a \in J \\ \mathrm{gate}(a) < g}} \lambda_{L,g}(a)\,\mathrm{opB}(a), \qquad v_g = \ell_{R,g} + c_{R,g} + \sum_{\substack{a \in J \\ \mathrm{gate}(a) < g}} \lambda_{R,g}(a)\,\mathrm{opB}(a),$$
   with an invertible $2 \times 2$ minor $\lambda_{L,g}(a_1)\lambda_{R,g}(a_2) + \lambda_{L,g}(a_2)\lambda_{R,g}(a_1) = 1$ (since $\alpha_g \wedge \beta_g \ne 0$) and a symmetric combined quadratic matrix $M_{\mathrm{tot}}(a, b) = M_{\mathrm{tot}}(b, a)$ (by Lemma L3).
4. **Universal cubic-difference identity (`heavy_delta_algebraic_identity`):** Symmetry of $M_{\mathrm{tot}}$ cancels all quartic cross-products identically, yielding
   $$\delta_g \;\equiv\; \sum_{a \in J} F_{\mathrm{cub}}(g, a) \cdot \mathrm{opB}(a) \pmod{\mathrm{RM}(2)}, \qquad F_{\mathrm{cub}}(g, a) = \lambda_{L,g}(a)\ell_{R,g} + \lambda_{R,g}(a)\ell_{L,g} + \sum_p c_{gp}(\cdots L_{\mathrm{tailB}}).$$
5. **Chronological cubic-difference basis $I_2$ & vanishing of all heavy tails (`heavy_tails_vanish_on_Ktot`):** Choose a chronological basis $I_2$ of $\{[\delta_g] \bmod \mathrm{RM}(2) : g \in \mathrm{Heavy}\}$ with $d_{\mathrm{diff}} := |I_2| \le \operatorname{degQuotDimOn}(P, 2, V_0)$ (and $d_{\mathrm{diff}} = 0$ whenever `IsQuadShiftedQuarticQuotientOn P V₀` holds). Cut
   $$W_2 := \left(\bigcap_\kappa \ker L_{\mathrm{tailB}}(\kappa)\right) \cap \left(\bigcap_{h \in I_2} \ker \ell_{L,h} \cap \ker \ell_{R,h}\right),$$
   spending extra codimension $\le 2 t_4 + 2 d_{\mathrm{diff}}$ (total codimension $\le 4 t_4^2 + 8 t_4 + 2 d_{\mathrm{diff}}$). For **every** heavy gate $g$, expressing $[\delta_g] = \sum_{h \in I_2} \mu_h [\delta_h] \pmod{\mathrm{RM}(2)}$ and applying `sum_lin_mul_quad_isDegLe2_iff_wedge12` together with Lemma L1 forces $F_{\mathrm{cub}}(g, a)|_{W_2} = 0$ for all $a \in J$; evaluating at the invertible $2 \times 2$ minor $(a_1, a_2)$ forces **$\ell_{L,g}|_{W_2} = \ell_{R,g}|_{W_2} = 0$**.
6. **Chronological elimination & rank-nullity $d_{\mathrm{diff}}$ cancellation (`quotient_dim_deg4_collapse_to_deg3_subspace`):** On $W_2$, every heavy difference $\delta_g$ collapses to a pure quadratic combination of strictly earlier $\mathrm{opB}(a)$, and every basis quartic sum cancels by Lemma L3. Chronological strong induction produces a pure degree-$\le 3$ program $P'$ on $W_2$, while rank-nullity on $(V^* \to \mathbb{F}_2) / \mathrm{RM}(2)$ proves $\operatorname{degQuotDimOn}(P', 2, W_2) \le \operatorname{degQuotDimOn}(P, 2, V_0) - d_{\mathrm{diff}}$. Downstream degree-3 peeling adds $\le d_2 - d_{\mathrm{diff}}$ cuts, so the net codimension is $(4 t_4^2 + 8 t_4 + 2 d_{\mathrm{diff}}) + (d_2 - d_{\mathrm{diff}}) = d_2 + d_{\mathrm{diff}} + 4 t_4^2 + 8 t_4 \le 2 d_2 + 4 t_4^2 + 8 t_4$, giving `track36_quotient_dim_deg4_mm`, `track36_quotient_dim_deg4_quad_shifted_mm` ($d_{\mathrm{diff}} = 0 \Rightarrow d_2 + 4 t_4^2 + 8 t_4$), and `track36_quotient_dim_deg4_linear_scale`.

*Scope note:* This is a **weaker quotient-dimension variant** than the original Blueprint B2.4 formula $d_2 + 4 t_4^2 + 2 t_4$ without the extra per-gate semantic predicate `IsDeg3OrUnstructured22Program`: both `2 d₂` (halving the linear-extraction $d_2$ budget from $< n^2$ to $< n^2 / 2$ unless `IsQuadShiftedQuarticQuotientOn` holds) and `8 t₄` affect the linear-extraction regime, and linear-scale extraction requires a fixed fractional budget gap `den * (2 d₂ + 4 t₄² + 8 t₄) ≤ num * n²` with `num < den`.

---

### 1.4 Rim Wall 36A (`QuotientDimCollapse.lean`)

Consider the quartic difference $(q_r(u) + \ell_1)(q_r(v) + \ell_2) + q_r(u) q_r(v) = q_r(u)\ell_2 + q_r(v)\ell_1 + \ell_1\ell_2$ on $4r + 2$ variables (weight $328$ at $r = 2$), whose pure cubic part is `cubicDiffWall r` $= q_r(u)\ell_2 + q_r(v)\ell_1$.
- **Exact weight (`cubicDiffWall_wt_exact`):** Conditioning on $(\ell_1, \ell_2) \in \{(0, 1), (1, 0), (1, 1)\}$ and substituting `sympQuad_wt_exact` ($2\,\operatorname{wt}(q_r) = 2^{2r} - 2^r$) proves
  $$2\,\operatorname{wt}(\mathrm{cubicDiffWall}\; r) + 2^{3r+1} + 2^{2r} = 3 \cdot 2^{4r},$$
  giving $\operatorname{wt} = 312 > 256$ at $r = 2$ and strictly above-quarter weight $2^{4r} < \operatorname{wt}$ for every $r \ge 2$.
- **Individual hyperplane resistance (`wall36A_quotient_dim_2cut_cubic_diff`):** For every $r \ge 2$ and every linear functional $L : \mathbb{F}_2^{4r+2} \to \mathbb{F}_2$, $\ker L \cap \operatorname{span}\{e_{4r}, e_{4r+1}\}$ contains a nonzero vector $w = c_1 e_{4r} + c_2 e_{4r+1}$. If `cubicDiffWall r` dropped to `IsDegLe 2` on $\ker L$, contracting the 3-form identity $\ell_2 \wedge B_1 + \ell_1 \wedge B_2 = 0$ on $\ker L$ by $w$ would force $(c_2 B_1 + c_1 B_2)|_{\ker L} = 0$, contradicting $\operatorname{rank}(c_2 B_1 + c_1 B_2) \ge 2r \ge 4 > 2 \cdot \operatorname{codim}(\ker L)$.
- *Scope boundary:* Wall 36A proves **individual hyperplane resistance** (no single hyperplane drops `cubicDiffWall r` to degree $\le 2$); it does not prove general zero-cut impossibility for arbitrary `degQuotDim 3 = 1` circuits or a universal additive lower bound of $2 d_{\mathrm{diff}}$ cuts.

---

## 2. Front B — `f2MatSq` (`5/4 n²` & `7/6 n²`), `d_mix` Upgrades, `Pure_B`/`Pure_A` + `(1, 3)+`, & Hybrid `(2, 2) + (1, 3)+` (`HybridAndMatSq.lean`)

### 2.1 Binary Matrix Squaring `f2MatSq n` & `d_mix` Upgrades

- **Bi-polar `f2MatSq` bridge (`separable_polarForm_matsq_outputs_tensor_rank_le`):** Connects any codimension-$\le h$ subspace $W \le \mathbb{F}_2^{n^2}$ on which all output polar forms of `f2MatSq n` lie in a shared $R$-term separable span to diagonal anticommutator extraction $P(\Phi_1(X)\Phi_2(Y) + \Phi_2(Y)\Phi_1(X))Q = X Y$, yielding `f2MMTensorRank c ≤ R`.
- Composing with `offdiag_diagonal_extraction_beyond_nsq` ($m - \lfloor\sqrt{h}\rfloor$ where $m = \lfloor n / 2 \rfloor$, strictly positive iff $h < m^2$, asymptotically $5/4 n^2$) and `coupled_diagonal_extraction_beyond_nsq` ($m - \lfloor\sqrt{3h/2}\rfloor$, strictly positive iff $3h < 2m^2$, asymptotically $7/6 n^2$) yields `track36_unstructured_deg4_matsq_quarter_nsq`, `track36_unstructured_deg4_matsq_direct_7_6`, `track36_quotient_dim_deg4_matsq_quarter_nsq`, and `track36_single_deg4_matsq_zero_cut` (scoped to `IsDeg3OrUnstructured22Program`, so the lone high gate has degree $4$). Note finite-size behavior: e.g. at $n = 3, h = 1$ ($m = 1$), $m - \lfloor\sqrt{1}\rfloor = 0$ yields zero extraction; linear-scale extraction requires a fixed fractional budget gap.
- **Relativized gate-count collapse & `d_mix` upgrades (`unstructured_deg4_collapse_to_deg3_subspace_on`, `track36_unstructured_deg4_dmix_mm`, `track36_quotient_dim_deg4_quad_shifted_dmix_mm`):** Relativizes gate-count collapse to any subspace $V_0 \le \mathbb{F}_2^N$ while preserving the pointwise wire invariant $P'.\mathrm{wireZ2} = P.\mathrm{wireZ2} \lor P'.\mathrm{wireZ2} = 0$ on $W_1$. Since zeroing a subset of wires cannot increase `mixedCubicSpanDimOnB` or `mixedCubicSpanDimOnA`, composing with Coset-Dickson peeling upgrades $d_2$ to $d_{\mathrm{mix}}$ in both the gate-count and quad-shifted quotient-dimension theorems.

### 2.2 Cross-Polar Rank `≤ 2` & `Pure_B`/`Pure_A` + Unbounded `(1, 3)+` Affine-Stepped Unification

- **Bilinear vanishing on $\ker \ell_U \times \ker \ell_V$ (`bilinear_vanish_codim1_rank_le_two`):** If a bilinear form $B : U \times V \to \mathbb{F}_2$ vanishes whenever **both $\ell_U(u) = 0$ and $\ell_V(v) = 0$ hold separately**, then $B$ has separable rank $\le 2$: pick $u_0$ with $\ell_U(u_0) = 1$ and $v_0$ with $\ell_V(v_0) = 1$ (handling the degenerate zero-functional cases directly), decompose $u = u' + \ell_U(u) u_0$ and $v = v' + \ell_V(v) v_0$, and expand $B(u, v) = \ell_U(u) B(u_0, v) + B(u', v_0) \ell_V(v)$. (Note in the cross-polar application below that vanishing of $f$ on the combined kernel $\{\ell_U(u) + \ell_V(v) = 0\}$ does **not** imply vanishing of its cross-polar $B_f$ there — e.g. $f(a, b) = (a + b)a$ vanishes whenever $a + b = 0$, yet its cross-polar evaluates to $1$ at $(1, 1)$.)
- **Cross-polar lemma (`lin_mul_in_deg2PureB_cross_polar_rank_le_two`, `_pureA_`):** If $f = L \cdot v \in \mathrm{deg2PureBSubmodule}(V)$, then `polarForm f` on $W_A \times W_B$ is bilinear (because the arbitrary-degree `Pure_B` part has identically zero cross-polar form) and vanishes whenever **both** $\ell_A(A) := L(A, 0) = 0$ **and** $\ell_B(B) := L(\Lambda B, B) = 0$ vanish separately (because then all four polar-form arguments $(A + \Lambda B, B)$, $(A, 0)$, $(\Lambda B, B)$, $(0, 0)$ lie in $\ker L$), hence has separable rank $\le 2$.
- Plugging this directly into Coset-Dickson peeling gives `deg3_pureB_affine_stepped_peeling`, `deg3_pureA_affine_stepped_peeling`, `track36_pureB_prep_and_affine_stepped_mm`, `track36_pureA_prep_and_affine_stepped_mm`, and `track36_deg3_or_affine_stepped_dmix_mm`.
- *Strict separation from bare `IsAffineSteppedAbove 3`:* `track36_deg3_or_affine_stepped_dmix_mm` requires the **genuinely stronger hypothesis `IsDeg3ClosedOnGoodGates`**. On $4$ inputs $(a, b, c, d)$, the circuit $x = ab$, $y = xc$, $z = yd$ (affine-stepped degree-4 gate), $H = (x + d + z)(1 + c + y) = ab + d + cd$ ($\deg H = 2 \le 3$) satisfies `IsAffineSteppedAbove 3` while admitting zero earlier-wire factorizations of $H$ that are either degree-$\le 3$ or affine (exhaustively verified over all $65{,}536$ factor pairs in `verify_track36.py` Check B.3), violating both `IsDeg3ClosedOnGoodGates` and `IsHybrid22AndAffineSteppedProgram`.

### 2.3 Full Hybrid `(2, 2) + (1, 3)+` Pre-Collapse Compiler

- **Elementary `(1, 1)` replacement (`lin_mul_isDegLe2_eq_lin_mul_aff`):** Over $\mathbb{F}_2$, if $L : V \to \mathbb{F}_2$ is linear and $L \cdot v \in \mathrm{RM}(2)$ (even when $v$ has arbitrarily high degree!), pick $e$ with $L(e) = 1$ (if $L \ne 0$) and set $L'(x) := \operatorname{polarForm}(L v)(x, e)$ (linear in $x$ since $L v \in \mathrm{RM}(2)$) and $c' := (L v)(e)$; then $L(x) v(x) = L(x)(L'(x) + c')$ identically on $V$.
- **Pre-collapse (`peel_affine_stepped_to_22_program`):** Peel $V_{\mathrm{aff}} \le \mathbb{F}_2^N$ until no hyperplane cut strictly reduces `degQuotDimOn P 2 V_aff` (charging $\operatorname{codim}(V_{\mathrm{aff}}) + \operatorname{degQuotDimOn}(P, 2, V_{\mathrm{aff}}) \le \operatorname{degQuotDim}(P, 2)$). Under `IsHybrid22AndAffineSteppedProgram`, every affine-stepped gate $(L + c) \cdot v$ must already satisfy $L \cdot v \in \mathrm{RM}(2)$ on $V_{\mathrm{aff}}$ (otherwise cutting $\ker L$ would strictly drop `degQuotDimOn P 2 V_aff`). Replacing each such gate by the equivalent `(1, 1)` gate $L \cdot (L' + c')$ while maintaining invertible affine wire maps `(fwd, bwd)` produces $P_{\mathrm{mid}}$ satisfying `IsDeg3OrUnstructured22ProgramOn P_mid V_aff`, `deg4GateCountOn P_mid V_aff ≤ deg22GateCount P`, `degQuotDimOn P_mid 3 V_aff ≤ degQuotDim P 3`, and $\operatorname{codim}(V_{\mathrm{aff}}) + \operatorname{degQuotDimOn}(P_{\mathrm{mid}}, 2, V_{\mathrm{aff}}) \le \operatorname{degQuotDim}(P, 2)$. Composing with the gate-count and quotient-dimension collapse engines gives all four hybrid `f2MM` and `f2MatSq` theorems (`track36_hybrid_22_and_affine_stepped_*`).

---

## 3. Front C — Pointwise-Sharp General-`s` Degree-5 Exterior Koszul Rigidity (`6s + 2` vs `6s`) (`Deg5Koszul.lean`)

### 3.1 Exact `(2, 3)` Degree-5 Boolean Derivative Bridge

Iterating the characteristic-2 Leibniz rule $D_v(fg) = (D_v f) g + f (D_v g) + (D_v f)(D_v g)$ five times on $q \cdot c$ ($\deg q \le 2$, $\deg c \le 3$) annihilates all cross-terms by degree counting and produces the exact 10-term $\binom{5}{2}$ exterior wedge product (`f2Deriv_five_quad_mul_cubic`):
$$D_{v_1, v_2, v_3, v_4, v_5}(q \cdot c)(x) = (B_q \wedge T_c)(v_1, v_2, v_3, v_4, v_5).$$
Summing over $i \in \mathrm{Fin}\; s$ gives `sum_quad_mul_cubic_isDegLe4_iff_syzygy`: $\sum_{i=1}^s q_i c_i \in \mathrm{RM}(4) \iff \mathrm{IsFiveFormSyzygyOn}\;\omega\;\tau$. The converse `isFiveFormSyzygyOn_of_koszul` confirms every Koszul-trivial tuple $\tau_i = \sum_j A_{ij} \wedge \omega_j$ ($A_{ij} = A_{ji} \in E^*$) is a 5-form syzygy.

### 3.2 General-`s` Degree-5 Koszul Rigidity at `min_rank ≥ 6s + 2` & Exact Dimension

Given $\omega_1, \dots, \omega_s \in \Lambda^2(E)$ with $\min\text{-}\operatorname{rank}(\omega) \ge 6s + 2$ and $\sum_{i=1}^s \omega_i \wedge \tau_i = 0$ in $\Lambda^5(E)$:

1. **Local contraction to degree-4 Koszul rigidity (`4s + 2`):** For each $v \in E$, restrict to $H_v := \bigcap_{j=1}^s \ker(\iota_v \omega_j)$ ($\operatorname{codim} H_v \le s$, hence $\min\text{-}\operatorname{rank}(\omega|_{H_v}) \ge (6s + 2) - 2s = 4s + 2$). Contracting the 5-form syzygy by $v$ on $H_v$ produces the 4-form syzygy $\sum_i \omega_i|_{H_v} \wedge (\iota_v \tau_i)|_{H_v} = 0$. Applying `exterior_4form_koszul_rigidity_on` gives symmetric scalars $\alpha(v)_{ij} = \alpha(v)_{ji} \in \mathbb{F}_2$ with $(\iota_v \tau_i)|_{H_v} = \sum_j \alpha(v)_{ij} \omega_j|_{H_v}$.
2. **Global linearity of $v \mapsto \alpha(v)_{ij}$:** Restricting to $H_v \cap H_w \subseteq H_{v+w}$ ($\operatorname{codim} \le 2s$, leaving $\min\text{-}\operatorname{rank} \ge 2s + 2 > 0$), trilinearity of $\tau_i$ forces $\sum_j (\alpha(v+w)_{ij} + \alpha(v)_{ij} + \alpha(w)_{ij})\,\omega_j|_{H_v \cap H_w} = 0$, hence $\alpha(v+w)_{ij} = \alpha(v)_{ij} + \alpha(w)_{ij}$. Thus $A_{ij}(v) := \alpha(v)_{ij}$ defines a symmetric $s \times s$ matrix of linear functionals $A_{ij} = A_{ji} \in E^*$.
3. **Local-to-zero 3-form rigidity (`local_vanish_3form_eq_zero` at $\min\text{-}\operatorname{rank} \ge 3s + 1$):** Set $R_i := \tau_i + \sum_j A_{ij} \wedge \omega_j \in \Lambda^3(E)$; by Step 1, $R_i(v, y, z) = 0$ for all $v \in E$ and $y, z \in H_v$. Define the dual span $S(v) := \operatorname{span}\{\iota_v \omega_1, \dots, \iota_v \omega_s\} \subseteq E^*$.
   - Whenever $S(u) \cap S(v) = \{0\}$, dual dimension counting gives $H_u + H_v = E$.
   - On any subspace $U \le E$ of codimension $\le s$, the bad set $\{x \in U \mid S(x) \cap S(u) \ne \{0\}\}$ is covered by $(2^s - 1) 2^s < 2^{2s}$ fibers of size $\le 2^{\dim E - (3s + 1)}$, so $2|\mathrm{Bad}| < 2^{2s + 1 + \dim E - 3s - 1} = 2^{\dim E - s} \le |U|$. Pigeonhole yields a splitting $v = y + z$ with $y, z \in U$ and $S(y) \cap S(u) = S(z) \cap S(u) = \{0\}$.
   - Four alternating steps ($v \in H_u \land \text{disj} \Rightarrow v \in H_u \Rightarrow \text{disj} \Rightarrow \text{all } (u, v, w)$) force $R_i = 0$ identically, proving `exterior_5form_koszul_rigidity_on` (and specializing to `exterior_5form_koszul_rigidity_s1` at rank $\ge 8$ and `exterior_5form_koszul_rigidity_s2` at $\min\text{-}\operatorname{rank} \ge 14$).
4. **Exact dimension (`finrank_fiveFormSyzygySubmodule_eq`):** Parameterizing symmetric matrices of 1-forms by upper-triangular pairs $\{(i, j) : i \le j\}$ (cardinality $s(s+1)/2$) yields a linear isomorphism onto `fiveFormSyzygySubmodule ω` (surjective by rigidity, injective by contracting on $H_v$ where $\min\text{-}\operatorname{rank} \ge 4s + 2 > 0$), giving exact dimension $\dim(E) \cdot \frac{s(s+1)}{2}$.

### 3.3 Universal Sharp Galois Obstruction Family $\mathbb{F}_{2^s}^6$ at Exact `min_rank = 6s`

For every $s \ge 1$, let $K = \mathbb{F}_{2^s}$ (`GaloisField 2 s`) with $\mathbb{F}_2$-basis $b_0, \dots, b_{s-1}$ and 0-th dual **coordinate functional** $\varphi_0 = b_0^* : K \to \mathbb{F}_2$ (note: $\varphi_0$ is a dual-basis coordinate functional and need not coincide with the canonical field trace). On $K^6 \cong \mathbb{F}_2^{6s}$, set
$$\Omega(x, y) := \sum_{r \in \{0, 2, 4\}} (x_r y_{r+1} + x_{r+1} y_r), \qquad \mathrm{T}(x, y, z) := (X_0 \wedge X_2 \wedge X_4)(x, y, z).$$
In characteristic $2$, $(p \wedge q) \wedge (p \wedge M) = 0$, so each symplectic pair annihilates $\mathrm{T}$ and $\Omega \wedge \mathrm{T} = 0$ in $\Lambda^5_K(K^6)$. Setting $\omega_i(x, y) := b_i^*(\Omega(x, y))$ and $\tau_i(x, y, z) := \varphi_0(b_i \cdot \mathrm{T}(x, y, z))$ gives (`galois_deg5_obstruction_family_general_s`):
- Every nonzero combination $\sum_i c_i \omega_i = (\sum_i c_i b_i^*) \circ \Omega$ is nondegenerate on $K^6$, hence has exact symplectic rank **`6s`**.
- Since $\sum_i b_i^*(a)\,\varphi_0(b_i d) = \varphi_0(ad)$, $\sum_i \omega_i \wedge \tau_i = \varphi_0(\Omega \wedge \mathrm{T}) = 0$ (`IsFiveFormSyzygyOn ω τ`).
- On the Lagrangian basis triple $(e_0, e_2, e_4)$ (where $\Omega$ vanishes pairwise), $\tau_0(e_0, e_2, e_4) = \varphi_0(b_0 \cdot 1) = 1$, whereas every Koszul image $(\sum_j A_{0j} \wedge \omega_j)(e_0, e_2, e_4) = 0$, proving $\neg\mathrm{IsFiveFormKoszulOn}\;\omega\;\tau$.

Specializing to $s = 1, 2, 3$ yields `deg5_s1_f2_6_counterexample_rank6`, `deg5_s2_f4_6_counterexample_rank12`, and `deg5_s3_f8_6_counterexample_rank18`; pairing with `exterior_5form_koszul_rigidity_on` gives the exact pointwise-sharp threshold dichotomy `exterior_5form_koszul_threshold_exact_dichotomy` for every $s \ge 1$.

---

## 4. Literature Context

- **Weil descent over $\mathbb{F}_{2^s}$:** Timothy Hodges, Christophe Petit, & Jacob Schlather (2014), *First Fall Degree and Weil Descent*, *Finite Fields and Their Applications* 30 (Def. 2.1, Thms 3.3 & 5.1) — precedent for extension-field obstructions in exterior/polynomial ideals; lifted here to the sharp degree-5 family $\mathbb{F}_{2^s}^6$ at exact `min_rank = 6s`.
- **Algebraic reflexivity of operator spaces:** Clément de Seguins Pazzis (2014), *On the minimal rank in non-reflexive operator spaces over finite fields*, `arXiv:1406.3367` (Thm 1.4) — background for the embedded binary local-to-global Lemma L2 (`min_rank ≥ 2s + 2`), extended here by our four-step disjoint-span splitting proof of `local_vanish_3form_eq_zero` at `min_rank ≥ 3s + 1`.
- **Generic exterior ideals:** Verónica Crispin Quiñonez, Samuel Lundqvist, & Gleb Nenashev (2018), *On ideals generated by two generic quadratic forms in the exterior algebra*, `arXiv:1803.08918` — generic complex pencil context distinct from our deterministic minimum-rank theorems over $\mathbb{F}_2$.
- **Dickson normal form & Boolean weights:** Claude Carlet, *Boolean Functions for Cryptography and Coding Theory* (Cambridge University Press) — classical quadratic weight theory underlying `sympQuad_wt_exact` and `cubicDiffWall_wt_exact`.
- **Matrix compression, bilinear rank, & MC circuits:** Volker Strassen (1987); Claus-Peter Schnorr (1989); Avi Wigderson & Jeroen Zuiddam (2025 survey, Thm 11.12); Josh Alman & Baitian Li (CCC 2026, §5.4); Yuki Obuchi (`ObuchiYuki/quadratic-mc-gap`) & Yu Yoshimuta (`my-name-is-yu/math`).

---

## 5. Complete 46-Theorem Concordance (`Solution.lean` ↔ `QuotientDimDeg5Koszul/`)

| # | Headline Theorem (`QuotientDimDeg5Koszul.*`) | Proof Module | Summary |
|---|---|---|---|
| 1 | `single_high_deg_gate_zero_cut_collapse` | `ZeroCutAndFactorization.lean` | Zero-cut collapse of `IsDeg3ClosedOnGoodGates` + `deg4GateCount ≤ 1` (lone gate deg `≤ 6`) |
| 2 | `track36_single_deg4_zero_cut_dmix_mm` | `ZeroCutAndFactorization.lean` | Zero-cut `d_mix` `MM_n` bound at `deg4GateCount ≤ 1` |
| 3 | `track36_single_deg4_zero_cut_mm` | `ZeroCutAndFactorization.lean` | Zero-cut `d₂` `MM_n` bound under `IsDeg3OrUnstructured22Program` + `deg4GateCount ≤ 1` |
| 4 | `wedge22_mem_span_implies_factors_mem_span` | `ZeroCutAndFactorization.lean` | Exterior factorization rigidity at `min_rank ≥ 4s + 6` |
| 5 | `peel_alt2_span_to_min_rank_add` | `ZeroCutAndFactorization.lean` | Generalized alternating-span peeling to `2(mult·s' + bonus) + 2` |
| 6 | `sum_lin_mul_quad_isDegLe2_iff_wedge12` | `ZeroCutAndFactorization.lean` | Exact cubic bridge `IsDegLe 2 (∑ ℓ_i q_i) ↔ ∑ ℓ_i ∧ B_{q_i} = 0` |
| 7 | `factorization_rigidity_s2_rank6_counterexample` | `ZeroCutAndFactorization.lean` | Sharp `6 × 6` `s = 2, min_rank = 6` factorization counterexample |
| 8 | `quotient_dim_deg4_collapse_to_deg3_subspace` | `QuotientDimCollapse.lean` | Core quotient-dim `degQuotDim 3 ≤ t₄` collapse (`4 t₄² + 8 t₄ + 2 d_diff` with `d_diff` drop) |
| 9 | `track36_quotient_dim_deg4_mm` | `QuotientDimCollapse.lean` | Unconditional `2 d₂ + 4 t₄² + 8 t₄` quotient-dim `MM_n` bound |
| 10 | `track36_quotient_dim_deg4_quad_shifted_mm` | `QuotientDimCollapse.lean` | Quad-shifted `d₂ + 4 t₄² + 8 t₄` quotient-dim `MM_n` bound (`d_diff = 0`) |
| 11 | `track36_quotient_dim_deg4_linear_scale` | `QuotientDimCollapse.lean` | Linear-scale quotient-dim extraction under fixed fractional budget gap |
| 12 | `cubicDiffWall_wt_exact` | `QuotientDimCollapse.lean` | Exact weight `2 wt(cubicDiffWall r) + 2^{3r+1} + 2^{2r} = 3 · 2^{4r}` |
| 13 | `wall36A_quotient_dim_2cut_cubic_diff` | `QuotientDimCollapse.lean` | Rim Wall 36A: above-quarter weight & individual hyperplane resistance (`r ≥ 2`) |
| 14 | `separable_polarForm_matsq_outputs_tensor_rank_le` | `HybridAndMatSq.lean` | Output-only bi-polar tensor-rank bridge for `f2MatSq n` |
| 15 | `track36_unstructured_deg4_matsq_quarter_nsq` | `HybridAndMatSq.lean` | `f2MatSq n` `5/4 n²` unstructured `(2, 2)` gate-count bound |
| 16 | `track36_unstructured_deg4_matsq_direct_7_6` | `HybridAndMatSq.lean` | `f2MatSq n` direct `7/6 n²` unstructured `(2, 2)` gate-count bound |
| 17 | `track36_quotient_dim_deg4_matsq_quarter_nsq` | `HybridAndMatSq.lean` | `f2MatSq n` `5/4 n²` quotient-dim `degQuotDim 3 ≤ t₄` bound |
| 18 | `track36_single_deg4_matsq_zero_cut` | `HybridAndMatSq.lean` | `f2MatSq n` zero-cut single deg-4 gate bound (`IsDeg3OrUnstructured22Program`) |
| 19 | `unstructured_deg4_collapse_to_deg3_subspace_on` | `HybridAndMatSq.lean` | Subspace-relativized gate-count collapse (`2 t₄² + 3 t₄`) |
| 20 | `track36_unstructured_deg4_dmix_mm` | `HybridAndMatSq.lean` | `d_mix` upgrade of unstructured `(2, 2)` gate-count `MM_n` bound |
| 21 | `track36_quotient_dim_deg4_quad_shifted_dmix_mm` | `HybridAndMatSq.lean` | `d_mix` upgrade of quad-shifted quotient-dim `MM_n` bound |
| 22 | `lin_mul_in_deg2PureB_cross_polar_rank_le_two` | `HybridAndMatSq.lean` | Rank-`≤ 2` cross-polar lemma for `L * v ∈ deg2PureBSubmodule` |
| 23 | `lin_mul_in_deg2PureA_cross_polar_rank_le_two` | `HybridAndMatSq.lean` | Rank-`≤ 2` cross-polar lemma for `L * v ∈ deg2PureASubmodule` |
| 24 | `deg3_pureB_affine_stepped_peeling` | `HybridAndMatSq.lean` | Coset-Dickson peeling for `Deg3 + Pure_B + (1, 3)+` |
| 25 | `deg3_pureA_affine_stepped_peeling` | `HybridAndMatSq.lean` | Coset-Dickson peeling for `Deg3 + Pure_A + (1, 3)+` |
| 26 | `track36_pureB_prep_and_affine_stepped_mm` | `HybridAndMatSq.lean` | Unified `Pure_B` preprocessing + `(1, 3)+` affine-stepped `MM_n` bound |
| 27 | `track36_pureA_prep_and_affine_stepped_mm` | `HybridAndMatSq.lean` | Unified `Pure_A` preprocessing + `(1, 3)+` affine-stepped `MM_n` bound |
| 28 | `track36_deg3_or_affine_stepped_dmix_mm` | `HybridAndMatSq.lean` | Two-sided `d_mix` bound under `IsDeg3ClosedOnGoodGates` + `IsAffineSteppedAbove 3` |
| 29 | `peel_affine_stepped_to_22_program` | `HybridAndMatSq.lean` | Hybrid `(2, 2) + (1, 3)+` pre-collapse compiler (`→ Pure (2, 2)` on `V_aff`) |
| 30 | `track36_hybrid_22_and_affine_stepped_mm` | `HybridAndMatSq.lean` | Hybrid `(2, 2) + (1, 3)+` gate-count `MM_n` bound |
| 31 | `track36_hybrid_22_and_affine_stepped_quotient_dim_mm` | `HybridAndMatSq.lean` | Hybrid `(2, 2) + (1, 3)+` quotient-dim `MM_n` bound |
| 32 | `track36_hybrid_22_and_affine_stepped_matsq_quarter_nsq` | `HybridAndMatSq.lean` | Hybrid `(2, 2) + (1, 3)+` gate-count `f2MatSq n` (`5/4 n²`) bound |
| 33 | `track36_hybrid_22_and_affine_stepped_quotient_dim_matsq` | `HybridAndMatSq.lean` | Hybrid `(2, 2) + (1, 3)+` quotient-dim `f2MatSq n` (`5/4 n²`) bound |
| 34 | `isFiveFormSyzygyOn_of_koszul` | `Deg5Koszul.lean` | Converse: every Koszul-trivial 3-form tuple is a 5-form syzygy |
| 35 | `f2Deriv_five_quad_mul_cubic` | `Deg5Koszul.lean` | Exact `(2, 3)` degree-5 Boolean derivative bridge `D⁵(q · c) = B_q ∧ T_c` |
| 36 | `sum_quad_mul_cubic_isDegLe4_iff_syzygy` | `Deg5Koszul.lean` | Exact sum equivalence `IsDegLe 4 (∑ q_i c_i) ↔ IsFiveFormSyzygyOn ω τ` |
| 37 | `local_vanish_3form_eq_zero` | `Deg5Koszul.lean` | Local-to-zero 3-form rigidity at `min_rank ≥ 3s + 1` |
| 38 | `exterior_5form_koszul_rigidity_on` | `Deg5Koszul.lean` | Coordinate-free general-`s` degree-5 exterior Koszul rigidity (`6s + 2`) |
| 39 | `exterior_5form_koszul_rigidity_s1` | `Deg5Koszul.lean` | Sharp `s = 1` degree-5 Hard Lefschetz rigidity over `𝔽₂` (`rank ≥ 8`) |
| 40 | `exterior_5form_koszul_rigidity_s2` | `Deg5Koszul.lean` | Sharp `s = 2` degree-5 Koszul rigidity (`min_rank ≥ 14`) |
| 41 | `finrank_fiveFormSyzygySubmodule_eq` | `Deg5Koszul.lean` | Exact 5-form syzygy dimension `dim(E) · s(s + 1)/2` at `min_rank ≥ 6s + 2` |
| 42 | `galois_deg5_obstruction_family_general_s` | `Deg5Koszul.lean` | Universal sharp Galois obstruction family `𝔽_{2^s}^6` at `min_rank = 6s` |
| 43 | `deg5_s1_f2_6_counterexample_rank6` | `Deg5Koszul.lean` | Sharp `s = 1` primitive 3-form counterexample on `𝔽₂^6` (`rank = 6`) |
| 44 | `deg5_s2_f4_6_counterexample_rank12` | `Deg5Koszul.lean` | Sharp `s = 2` counterexample on `𝔽₄^6 ≅ 𝔽₂^{12}` (`min_rank = 12`) |
| 45 | `deg5_s3_f8_6_counterexample_rank18` | `Deg5Koszul.lean` | Sharp `s = 3` counterexample on `𝔽₈^6 ≅ 𝔽₂^{18}` (`min_rank = 18`) |
| 46 | `exterior_5form_koszul_threshold_exact_dichotomy` | `Deg5Koszul.lean` | Pointwise-sharp degree-5 threshold dichotomy (`6s` vs `6s + 2`) for every `s ≥ 1` |
