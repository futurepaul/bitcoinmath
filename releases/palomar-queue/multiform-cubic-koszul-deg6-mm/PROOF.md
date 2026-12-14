# Mathematical Proof Exposition & 26-Theorem Concordance for `multiform-cubic-koszul-deg6-mm`

This document presents the self-contained mathematical architecture formalized in `MultiformCubicKoszul/` and exported through [`Solution.lean`](./Solution.lean) against [`Challenge.lean`](./Challenge.lean) (`26` headline theorems, `52` audited definitions/structures/non-`Prop` projections plus `2` `Prop` structure projections, zero `sorry` in `Solution.lean` and `MultiformCubicKoszul/`, strictly standard foundations `[propext, Classical.choice, Quot.sound]`, and independently cross-checked by [`verify_track42.py`](./verify_track42.py)).

---

## 1. Foundations & Embedded Symplectic / `MM_n` Backend (`Defs.lean` through `CubicWedgeCubicBase.lean`)

Over $\mathbb{F}_2 = \mathrm{ZMod}\; 2$, permutations act trivially on alternating forms, so the exterior algebra $\Lambda^*(E)$ is sign-free and commutative, $\omega \wedge \omega = 0$ for every alternating 2-form $\omega \in \Lambda^2(E)$, and every Boolean function $f : E \to \mathbb{F}_2$ satisfies $f^2 = f$. The package embeds a self-contained pure-Mathlib4 foundation (`Defs.lean`, `MMBase.lean`, `RM3Core.lean`, `CoupledDiagonalBase.lean`, `SympPeelingBase.lean`, `ExtAlg.lean`, `AdaptedExtSplit.lean`, `AllSKDichotomy.lean`, `ConstDegDCollapse.lean`, `CubicWedgeCubicBase.lean`) supplying:

1. **Alternating forms, shuffle wedge product, & interior contraction (`Defs.lean`, `ExtAlg.lean`):**
   - `AltFormOn E m := AlternatingMap (ZMod 2) E (ZMod 2) (Fin m)` and `wedgeAlt` summing $\alpha(v|_S)\beta(v|_{S^c})$ over $p$-subsets $S \subseteq \mathrm{Fin}(p + q)$, with `linToAlt1`, `alt2ToAltForm`, `wedgeLeftAlt3`, `multiWedgeAlt3`, and interior contraction `contractAlt3 τ v : Alt2FormOn E` defined by $(x, y) \mapsto \tau(v, x, y)$.
2. **All-`(s, k)` exterior symplectic Koszul rigidity (`AllSKDichotomy.lean`):**
   - Whenever $\omega : \mathrm{Fin}\; s \to \mathrm{Alt2FormOn}\; E$ has minimum nonzero symplectic rank $\ge 2ks + 2$ ($s \ge 1, k \ge 1$), any syzygy $\sum_i \omega_i \wedge \tau_i = 0$ in $\Lambda^{k+2}(E)$ satisfies $k = 1 \Rightarrow \forall i, \tau_i = 0$ and for $k \ge 2$ admits symmetric $(k - 2)$-forms $A_{ij} = A_{ji}$ with $\tau_i = \sum_j A_{ij} \wedge \omega_j$.
3. **Boolean derivative product law, downward `(2, k)` collapse, & `MM_n` / `f2MatSq` extraction (`MMBase.lean`, `RM3Core.lean`, `CoupledDiagonalBase.lean`, `SympPeelingBase.lean`, `ConstDegDCollapse.lean`, `CubicWedgeCubicBase.lean`):**
   - `f2DerivIter_mul_eq_wedgeAlt` and `f2DerivIter_six_cubic_mul_cubic`, `downward_koszul_collapse_to_deg3`, `cubic_wedge_cubic_wall_4_to_9` ($\dim \ker(\tau \wedge \cdot) \ge 2$ for every $4 \le N \le 9$ and nonzero $\tau \in \Lambda^3(\mathbb{F}_2^N)$), `galois_det3_contraction_rank_exact`, `peel_alt2_span_to_min_rank_add`, `deg3_non_erasure_one_cut_peeling`, and the polarized `MM_n` / `f2MatSq` tensor-rank extractors.

---

## 2. Front A — Sharpened Single-Form `Λ³ ∧ Λ³ → Λ⁶` Rigidity (`14`) & Exact Minimal Dimension `N = 10` (`SingleForm14.lean`)

### 2.1 Sufficient Single-Form Rigidity at Contraction Rank `14` (`cubic_wedge_cubic_koszul_rigidity_14`, `cubic_mul_cubic_deg5_koszul_rigidity_14`)

**Theorem (`cubic_wedge_cubic_koszul_rigidity_14`).** Let $E$ be a finite-dimensional vector space over $\mathbb{F}_2$, and let $\tau \in \Lambda^3(E)$ be nonzero ($\tau \ne 0$) with uniform nonzero contraction rank
$$\forall v \in E \setminus \{0\}, \qquad \operatorname{rank}(\iota_v \tau) \ge 14.$$
Then every $u \in \Lambda^3(E)$ satisfying $\tau \wedge u = 0$ in $\Lambda^6(E)$ satisfies $u = 0 \lor u = \tau$, and hence $\dim_{\mathbb{F}_2} \ker(\tau \wedge \cdot) = 1$.

*Proof (matching `SingleForm14.lean`):*
1. **Double-Contraction Reduction on a Codimension-$\le 2$ Subspace (`hpair`):**
   Fix any linearly independent pair $v, w \in E$ ($v \ne 0$, $w \ne 0$, $w \ne v$), and define
   $$H_{v, w} := \ker((\iota_v \tau)(w)) \cap \ker((\iota_v u)(w)) \le E, \qquad \operatorname{codim}_E(H_{v, w}) \le 2.$$
   By `contractAlt3_double_wedge33_eq_zero`, contracting $\tau \wedge u = 0$ successively at $v$ and $w$ and restricting to $H_{v, w}$ annihilates the two linear-contraction terms, leaving the degree-4 symplectic syzygy in $\Lambda^4(H_{v, w})$:
   $$(\iota_v \tau)|_{H_{v, w}} \wedge (\iota_w u)|_{H_{v, w}} + (\iota_w \tau)|_{H_{v, w}} \wedge (\iota_v u)|_{H_{v, w}} = 0.$$
   Every nonzero $\mathbb{F}_2$-combination of $(\iota_v \tau, \iota_w \tau)$ is $\iota_{a v + b w}\tau$ for $a v + b w \ne 0$, which has rank $\ge 14$ on $E$. Restricting to $H_{v, w}$ ($\operatorname{codim} \le 2$) reduces symplectic rank by at most $2 \cdot 2 = 4$, leaving minimum rank $\ge 14 - 4 = 10 = 2 \cdot 2 \cdot 2 + 2$ on $H_{v, w}$. Applying `exterior_kform_koszul_rigidity_all_s_k` at $(s, k) = (2, 2)$ yields scalars $b, c \in \mathbb{F}_2$ such that
   $$(\iota_v u + b\,\iota_v \tau + c\,\iota_w \tau)|_{H_{v, w}} = 0,$$
   whence $\operatorname{rank}(\iota_v u + b\,\iota_v \tau + c\,\iota_w \tau) \le 2 \cdot \operatorname{codim}_E(H_{v, w}) \le 4$ (`finrank_range_le_two_mul_codim_of_restrict_zero`).
2. **Common Scalar $b_0$ and Elimination of the Cross-Term $c$ (`hkill`, `hall_w`):**
   Fix any $v \ne 0$. Whenever $w_1, w_2 \notin \{0, v\}$ satisfy $w_1 \ne w_2$ and $w_1 \ne v + w_2$ (so $\{v, w_1, w_2\}$ is linearly independent), adding the two rank-$\le 4$ forms via `finrank_range_add_le` gives
   $$\operatorname{rank}(\iota_{(b_1 + b_2) v + c_1 w_1 + c_2 w_2}\tau) \le 4 + 4 = 8 < 14,$$
   forcing $(b_1 + b_2) v + c_1 w_1 + c_2 w_2 = 0$, hence **$b_1 = b_2$ and $c_1 = c_2 = 0$** (`hkill`). Because $\dim E \ge 14 \ge 3$, choose $w_0 \notin \operatorname{span}\{v\}$ and $w_1 \notin \operatorname{span}\{v, w_0\}$, obtaining a common scalar $b_0$ with $c_0 = c_1 = 0$. For every $w \notin \{0, v\}$, applying `hkill` against $w_1$ (if $w \in \{w_0, v + w_0\}$) or against $w_0$ (otherwise) yields the **same** scalar $b_0$ and $c_w = 0$:
   $$\forall w \notin \{0, v\}, \qquad (\iota_v u + b_0\,\iota_v \tau)|_{H_{v, w}} = 0 \qquad (\text{\texttt{hall\_w}}).$$
3. **Forcing Arbitrary $(x, y)$ into $H_{v, w}$ via Four Linear Constraints (`f₄`, `hEq_b0`):**
   Fix arbitrary $x, y \in E$ and define the four linear functionals $f_4 : \mathrm{Fin}\; 4 \to E \to_{\mathbb{F}_2} \mathbb{F}_2$ by
   $$f_4(0)(w) = \tau(v, w, x), \quad f_4(1)(w) = u(v, w, x), \quad f_4(2)(w) = \tau(v, w, y), \quad f_4(3)(w) = u(v, w, y).$$
   Their common kernel $W := \bigcap_{i=0}^3 \ker(f_4(i))$ satisfies $\dim W \ge \dim E - 4 \ge 14 - 4 = 10 > 1 = \dim \operatorname{span}\{v\}$ (`codim_iInf_ker_le`). Pick $w \in W \setminus \operatorname{span}\{v\}$ ($w \ne 0, w \ne v$). Because $f_4(i)(w) = 0$ for all $i : \mathrm{Fin}\; 4$, **both** $x$ and $y$ lie in $H_{v, w} = \ker((\iota_v \tau)(w)) \cap \ker((\iota_v u)(w))$. Evaluating `hall_w w` at $(x, y)$ gives $(\iota_v u)(x, y) + b_0\,(\iota_v \tau)(x, y) = 0$, proving $\iota_v u = b_0\,\iota_v \tau$ on all of $E$ (so $\iota_v u \in \{0, \iota_v \tau\}$ for every $v \in E$).
4. **Global Constancy of $b_0$:**
   Since $\iota_v \tau \ne 0$ for every $v \ne 0$, fix any $v_1 \ne 0$. If $\iota_{v_1} u = 0$, then any $w \ne 0$ with $\iota_w u = \iota_w \tau$ violates $\iota_{v_1 + w} u \in \{0, \iota_{v_1 + w}\tau\}$ against $\iota_{v_1}\tau \ne 0$ and $\iota_w \tau \ne 0$; symmetrically, $\iota_{v_1} u = \iota_{v_1}\tau$ forces $\iota_w u = \iota_w \tau$ for all $w$. Hence $u \in \{0, \tau\}$ and $\dim \ker(\tau \wedge \cdot) = 1$. $\square$

Applying `f2DerivIter_six_cubic_mul_cubic` immediately yields the Boolean degree-6 corollary **`cubic_mul_cubic_deg5_koszul_rigidity_14`**: if $c_1, c_2 \in \mathrm{IsDegLe}\; 3$, $\mathrm{topFormOn}\; 3\; c_1 \ne 0$ has uniform contraction rank $\ge 14$, and $\mathrm{IsDegLe}\; 5\;(c_1 c_2)$, then $\mathrm{IsDegLe}\; 2\; c_2 \lor \mathrm{IsDegLe}\; 2\;(c_1 + c_2)$.

*Note on the sufficient threshold `14`:* The bound `14` is **sufficient** (sharpened from `22`), not proved tight; the true single-form threshold lies in $(6, 14]$, with empirical `coord_0(det)` attaining $\dim \ker = 1$ already at $m = 4$ ($N = 12$, uniform contraction rank $8$).

### 2.2 Infinite Galois `det₃` Family for All `m ≥ 7` & Exact Minimal Dimension `N = 10` (`galois_det3_koszul_rigidity_all_m_ge_7`, `exists_rigid_alt3_f2_10`, `cubic_wedge_cubic_exact_min_dim_10`)

1. **`galois_det3_koszul_rigidity_all_m_ge_7`:** `galois_det3_contraction_rank_exact` (`CubicWedgeCubicBase.lean`) supplies $\tau_m \in \Lambda^3(\mathbb{F}_2^{3m})$ with exact uniform nonzero contraction rank $2m$. For every $m \ge 7$ ($N = 3m \ge 21$), $2m \ge 14$, so `cubic_wedge_cubic_koszul_rigidity_14` yields $\dim \ker(\tau_m \wedge \cdot) = 1$.
2. **`exists_rigid_alt3_f2_10` & `cubic_wedge_cubic_exact_min_dim_10`:**
   Define the explicit 9-term alternating 3-form $\tau_{10} \in \Lambda^3(\mathbb{F}_2^{10})$ supported on bitmasks $[7, 56, 448, 521, 530, 580, 672, 289, 194]$, namely
   $$\tau_{10} = e_{012} + e_{345} + e_{678} + e_{039} + e_{149} + e_{269} + e_{579} + e_{058} + e_{167}.$$
   Given $u \in \Lambda^3(\mathbb{F}_2^{10})$ with $\tau_{10} \wedge u = 0$, set $u' := u + u(\{0,1,2\})\cdot \tau_{10}$, so $u'(\{0,1,2\}) = 0$ and $\tau_{10} \wedge u' = 0$. The explicit 119-step table `tau10Step (i : Fin 119) = (target_i, six_i)` is kernel-checked to satisfy:
   - each `target_i` has popcount 3, `six_i` has popcount 6, `target_i ⊂ six_i`, and `six_i \ target_i ∈ supp(τ₁₀)`;
   - for every other `a ∈ supp(τ₁₀)` with `a ⊂ six_i`, the complementary triple `six_i \ a` is either `{0, 1, 2}` (mask `7`) or `target_j` for some strictly earlier step $j < i$;
   - the 119 triples `target_0, …, target_{118}` together with `{0, 1, 2}` are pairwise distinct, exhausting all $\binom{10}{3} = 120$ 3-subsets of $\mathrm{Fin}\; 10$.
   Strong induction on $i < 119$ proves $u'(\mathrm{target}_i) = 0$ for all $i$, so $u' = 0$, $u \in \{0, \tau_{10}\}$, and $\dim \ker(\tau_{10} \wedge \cdot) = 1$. Combining with `cubic_wedge_cubic_wall_4_to_9` ($\dim \ker \ge 2$ for every $4 \le N \le 9$ and $\tau \ne 0$) establishes $N = 10$ as the **exact minimal ambient dimension** (among $N \ge 4$) of a rigid alternating 3-form over $\mathbb{F}_2$. $\square$

---

## 3. Front B — Multi-Form `Λ¹ ∧ Λ³`, `Λ² ∧ Λ³`, `Λ³ ∧ Λ³` Rigidity & Universal All-`s` `6s` Galois Obstruction (`MultiFormHyperplane.lean`, `MultiFormRigidity.lean`, `GaloisCubicObstruction.lean`)

### 3.1 Exterior Hyperplane Lemmas & Zero-Cut `Λ¹ ∧ Λ³` (`2s + 2`) / `Λ² ∧ Λ³` (`6s + 2`) Rigidity (`MultiFormHyperplane.lean`)

Four coordinate-free hyperplane lemmas underpin all multi-form steps:
- `restrict_ker_zero_of_wedge1_zero`: $p \ne 0$ and $p \wedge \alpha = 0 \implies \alpha|_{\ker p} = 0$.
- `restrict_iInf_ker_zero_of_sum_wedge1_zero`: linearly independent $q_1, \dots, q_k$ with $\sum_b q_b \wedge \alpha_b = 0 \implies \forall b,\; \alpha_b|_{\bigcap_c \ker q_c} = 0$.
- `exists_wedge1_of_restrict_ker_zero` and `exists_sum_wedge1_of_restrict_iInf_ker_zero`: conversely, $\alpha|_{\bigcap_b \ker q_b} = 0 \implies \alpha = \sum_b q_b \wedge \beta_b$ for explicit $(m - 1)$-forms $\beta_b$.

1. **`multiform_lin_wedge_cubic_rigidity` ($\Lambda^1 \wedge \Lambda^3 \to \Lambda^4$ at `2s + 2`):**
   If $E = 0$, every linear functional $\ell_i : E \to \mathbb{F}_2$ vanishes trivially (`MultiFormHyperplane.lean:565–568`). Otherwise, picking any $v_0 \ne 0$ and invoking the uniform contraction-rank hypothesis gives $\dim E \ge 2s + 2 > s$, so we may pick $0 \ne v \in \bigcap_{i=0}^{s-1} \ker \ell_i$. Contracting $\sum_{i=0}^{s-1} \ell_i \wedge \tau_i = 0$ at $v$ (`wedgeAlt_alt1_alt3_cons_of_ker`) yields $\sum_i (\iota_v \tau_i) \wedge \ell_i = 0$ in $\Lambda^3(E)$ with $\min\text{-}\operatorname{rank}(\iota_v \tau) \ge 2s + 2 = 2 \cdot 1 \cdot s + 2$. Applying `exterior_kform_koszul_rigidity_all_s_k` ($k = 1$) forces $\forall i,\; \ell_i = 0$.
2. **`multiform_quad_wedge_cubic_rigidity` ($\Lambda^2 \wedge \Lambda^3 \to \Lambda^5$ at `6s + 2`, zero rank cap on $\omega_i$):**
   If $E = 0$, every alternating 2-form $(\omega_i).\mathrm{bilin}$ vanishes trivially (`MultiFormHyperplane.lean:622–625`). Otherwise, any nonzero vector together with the contraction-rank hypothesis yields $\dim E \ge 6s + 2$:
   - **Step 1 (Contraction onto $H_v$):** For every $v \ne 0$, set $H_v := \bigcap_{i=0}^{s-1} \ker((\omega_i)(v))$ ($\operatorname{codim}_E(H_v) \le s$). Contracting $\sum_i \omega_i \wedge \tau_i = 0$ at $v$ and restricting to $H_v$ kills every $\iota_v \omega_i$, leaving $\sum_i (\omega_i)|_{H_v} \wedge (\iota_v \tau_i)|_{H_v} = 0$ in $\Lambda^4(H_v)$ with $\min\text{-}\operatorname{rank}((\iota_v \tau)|_{H_v}) \ge (6s + 2) - 2s = 4s + 2 = 2 \cdot 2 \cdot s + 2$. Applying `exterior_kform_koszul_rigidity_all_s_k` ($k = 2$) on $H_v$ produces scalars $M(v)_{ab} \in \mathbb{F}_2$ such that for each $a : \mathrm{Fin}\; s$,
     $$\Bigl(\omega_a + \iota_v\!\Bigl(\sum_{b=0}^{s-1} M(v)_{ab}\,\tau_b\Bigr)\Bigr)\Big|_{H_v} = 0.$$
   - **Step 2 (Pigeonhole Injectivity):** Fix $a : \mathrm{Fin}\; s$, define `mFun v := M(v)_a : Fin s → ZMod 2` ($0$ at $v = 0$), and let $\mathrm{BadNe} := \{v \in E : v \ne 0 \land \mathrm{mFun}(v) \ne 0\}$. **`mFun` is injective on `BadNe`**: if distinct $v_1 \ne v_2 \in \mathrm{BadNe}$ shared $\mathrm{mFun}(v_1) = \mathrm{mFun}(v_2) = c \ne 0$, each of $\omega_a + \iota_{v_1}\tau_c$ and $\omega_a + \iota_{v_2}\tau_c$ vanishes on a codimension-$\le s$ subspace ($H_{v_1}$, $H_{v_2}$), hence has rank $\le 2s$. Adding them cancels $\omega_a$ and gives $\operatorname{rank}(\iota_{v_1 + v_2}\tau_c) \le 2s + 2s = 4s < 6s + 2$, contradicting the contraction-rank hypothesis at $v_1 + v_2 \ne 0$. Since $\mathrm{mFun}(\mathrm{BadNe}) \subseteq (\mathrm{Fin}\; s \to \mathbb{F}_2) \setminus \{0\}$, injectivity forces $|\mathrm{BadNe}| \le 2^s - 1$, so $|\mathrm{Bad}| = |\{0\} \cup \mathrm{BadNe}| \le 2^s$.
   - **Step 3 (Avoiding `Bad` for Arbitrary $x, y$):** Fix arbitrary $x, y \in E$ and set $U := \bigcap_{i=0}^{s-1} (\ker((\omega_i)(x)) \cap \ker((\omega_i)(y)))$. By `codim_iInf_ker_le`, $\dim U \ge \dim E - 2s \ge 4s + 2 > s$, so $|U| = 2^{\dim U} > 2^s \ge |\mathrm{Bad}|$. Pick $v \in U \setminus \mathrm{Bad}$: then $v \ne 0$, $\mathrm{mFun}(v) = 0$, and by `alt2_bilin_symm` both $x, y \in H_v$. Evaluating $(\omega_a + 0)|_{H_v} = 0$ at $(x, y)$ gives $\omega_a(x, y) = 0$. Hence $\forall a,\; (\omega_a).\mathrm{bilin} = 0$. $\square$

### 3.2 Multi-Form `Λ³ ∧ Λ³ → Λ⁶` Koszul Rigidity at `9 s² + 9 s + 2` (`MultiFormRigidity.lean`)

**Theorem (`multiform_cubic_wedge_cubic_koszul_rigidity`).** Let $E$ be a finite-dimensional $\mathbb{F}_2$-space, $s \ge 1$, and let $\tau : \mathrm{Fin}\; s \to \Lambda^3(E)$ be **nonzero ($\tau \ne 0$)** (excluding the 0-dimensional space where the rank condition holds vacuously while $\ker = 0$) satisfying
$$\forall c \in \mathbb{F}_2^s \setminus \{0\},\; \forall v \in E \setminus \{0\}, \qquad \operatorname{rank}\!\left(\iota_v \sum_{i=0}^{s-1} c_i \tau_i\right) \ge 9 s^2 + 9 s + 2.$$
Then every syzygy $\sum_{i=0}^{s-1} \tau_i \wedge u_i = 0$ in $\Lambda^6(E)$ satisfies $u_i = \sum_{j=0}^{s-1} C_{ij}\,\tau_j$ for a symmetric scalar matrix $C_{ij} = C_{ji} \in \mathbb{F}_2$, and $\dim_{\mathbb{F}_2} \ker(\mathrm{multiWedgeAlt3}\; \tau) = s(s + 1)/2$.

*Proof (matching `MultiFormRigidity.lean`):*
1. **Pointwise Contraction & Multi-Form Peeling Contradiction (`peelBudget`, `multiform_peeling_contra`):**
   Fix any $v \ne 0$. Contracting $\sum_i \tau_i \wedge u_i = 0$ at $v$ (`contractAlt3_wedge33_apply`) produces the degree-5 syzygy
   $$\sum_{i=0}^{s-1} (\iota_v \tau_i) \wedge u_i + \sum_{i=0}^{s-1} (\iota_v u_i) \wedge \tau_i = 0.$$
   We show that every $\iota_v u_j$ lies in $\operatorname{span}_{\mathbb{F}_2}(\iota_v \tau_0, \dots, \iota_v \tau_{s-1})$. Suppose for contradiction that the quotient $\operatorname{span}(\iota_v \tau, \iota_v u) / \operatorname{span}(\iota_v \tau)$ has positive dimension $p$ ($1 \le p \le s$). Extracting a quotient basis $\zeta_0, \dots, \zeta_{p-1}$ (`reduce_extra_forms_mod_omega`) rewrites the syzygy as $\sum_{i=0}^{s-1} \omega_i \wedge u'_i + \sum_{b=0}^{p-1} \zeta_b \wedge \sigma_b = 0$ with linearly independent nonzero combinations $\sigma_b \in \operatorname{span}(\tau)$. Define the **peeling budget**:
   $$B(s, p) := \sum_{q = p + 1}^{s} 3(s + q),$$
   which satisfies $B(s, s) = 0$ (`peelBudget_self`), the exact one-step recurrence $B(s, p) + 3(s + p) = B(s, p - 1)$ for $1 \le p \le s$ (`peelBudget_step`), antitonicity $p_1 \le p_2 \implies B(s, p_2) \le B(s, p_1)$ (`peelBudget_mono`), and $2 B(s, 0) = 9 s^2 + 3 s$ (`two_mul_peelBudget_zero`). Strong induction on $p$ ($1 \le p \le s$) with invariant $\operatorname{codim}_E(F) \le B(s, p)$ (initially $F = E$, $0 \le B(s, p)$):
   - **High-rank case:** If every nonzero combination of $(\omega_0, \dots, \omega_{s-1}, \zeta_0, \dots, \zeta_{p-1})$ on $F$ has rank $\ge 6(s + p) + 2$, then `exterior_kform_koszul_rigidity_all_s_k` ($s + p$ forms, $k = 3$) expresses $\sigma_0|_F = \sum_{a=0}^{s+p-1} \gamma_a \wedge \Omega_a$. Choosing $0 \ne w \in F \cap \bigcap_a \ker \gamma_a$ gives $\operatorname{rank}((\iota_w \sigma_0)|_F) \le 2(s + p)$, contradicting $\operatorname{rank}(\iota_w \sigma_0) \ge 9s^2 + 9s + 2$.
   - **Low-rank case:** Otherwise some nonzero combination $\eta = \sum a_i \omega_i + \sum d_b \zeta_b$ ($d \ne 0$) has rank $2r < 6(s + p) + 2$, so $r \le 3(s + p)$. Passing to a maximal isotropic subspace $I \le F$ for $\eta$ ($\operatorname{codim}_F(I) \le r \le 3(s + p)$) kills $\eta|_I = 0$, giving $\operatorname{codim}_E(I) \le B(s, p) + 3(s + p) = B(s, p - 1)$ and new quotient dimension $d < p$:
     - **Subcase $1 \le d < p$:** Even if $d$ drops by more than $1$ ($d \le p - 1$), antitonicity `peelBudget_mono` directly yields $\operatorname{codim}_E(I) \le B(s, p - 1) \le B(s, d)$, closing the strong induction on $(d, I)$.
     - **Subcase $d = 0$:** Walking a hyperplane chain from $F$ to $I$ locates the **first hyperplane drop** $F' = \ker q_F \subset F_j$ (`exists_hyperplane_drop`) where all $k \ge 1$ ($k \le p$) remaining extra forms collapse simultaneously into $\operatorname{span}(\omega|_{F'})$. Because $B(s, p - 1) + k \le B(s, 0) + 1$ and $2 B(s, 0) = 9 s^2 + 3 s$, `hyperplane_collapse_step1_cancel_p` cancels $q_F$ via `exterior_kform_koszul_rigidity_all_s_k` ($s$ forms, $k = 3$, threshold $6s + 2$), yielding a degree-4 syzygy $\sum \omega_i|_{F'} \wedge \beta_i + \sum q_b \wedge \sigma_b|_{F'} = 0$ on $F'$ with linearly independent $q_0, \dots, q_{k-1}$. Then `hyperplane_collapse_step2_on_ker` restricts to $K = \bigcap_b \ker q_b \le F'$ ($\operatorname{codim}_{F'}(K) \le k$), applies `exterior_kform_koszul_rigidity_all_s_k` ($s$ forms, $k = 2$, threshold $4s + 2$) on $K$ to cancel $\beta_i$, extracts $\sigma_0|_K = \sum_i \gamma_{i0} \wedge \omega_i|_K$, and chooses $0 \ne w \in K \cap \bigcap_i \ker \gamma_{i0}$ to obtain $\operatorname{rank}((\iota_w \sigma_0)|_K) \le 2s$, contradicting $\operatorname{rank}(\iota_w \sigma_0) \ge 9s^2 + 9s + 2$!
2. **Global Constancy (`multiform_cubic_global_constancy`):**
   Thus $\iota_v u_i = \sum_j c_{ij}(v)\,\iota_v \tau_j$ uniquely for every $v \ne 0$. Applying linearity of $v \mapsto \iota_v$ on $(v, w, v + w)$ together with `linearMap_eq_zero_of_card_vanish_gt_half` proves $c_{ij}(v) = C_{ij}$ is independent of $v \ne 0$, whence $u_i = \sum_j C_{ij}\,\tau_j$ identically.
3. **Symmetry of $C_{ij}$ via Degree-3 Symplectic Rigidity (`multiform_cubic_symm`):**
   Set $D_{ij} := C_{ij} + C_{ji}$ (so $D_{ii} = 0$ and $D_{ij} = D_{ji}$). Substituting $u_i = \sum_j C_{ij}\,\tau_j$ into $\sum_i \tau_i \wedge u_i = 0$ gives $\sum_{i < j} D_{ij}\,(\tau_i \wedge \tau_j) = 0$. Contracting at any $v_0 \ne 0$ yields the degree-5 syzygy
   $$\sum_{i=0}^{s-1} (\iota_{v_0}\tau_i) \wedge \Bigl(\sum_{j=0}^{s-1} D_{ij}\,\tau_j\Bigr) = 0.$$
   Since $\min\text{-}\operatorname{rank}(\iota_{v_0}\tau) \ge 9s^2 + 9s + 2 \ge 6s + 2 = 2 \cdot 3 \cdot s + 2$, applying **`exterior_kform_koszul_rigidity_all_s_k` ($k = 3$)** produces 1-forms $A_{ik}$ ($\ell_{ik} := \mathrm{alt1ToLin}(A_{ik})$) with $\sum_j D_{ij}\,\tau_j = \sum_k \ell_{ik} \wedge (\iota_{v_0}\tau_k)$. If row $D_i \ne 0$, picking $0 \ne w \in \bigcap_{k=0}^{s-1} \ker(\ell_{ik})$ ($\dim E > s$) gives $\operatorname{rank}(\iota_w(\sum_j D_{ij}\tau_j)) \le 2s < 9s^2 + 9s + 2$, contradiction! Hence $C_{ij} = C_{ji}$ for all $i, j$.
4. **Exact Kernel Dimension `s(s + 1)/2`:**
   Linear independence of $\tau_0, \dots, \tau_{s-1}$ makes the map from symmetric $s \times s$ matrices over $\mathbb{F}_2$ (dimension $s(s + 1)/2$ via `card_upper_tri`) to $\ker(\mathrm{multiWedgeAlt3}\; \tau)$ a linear isomorphism. $\square$

### 3.3 Infinite Galois `det₃` Witnesses & Universal All-`s` `6s` Galois Obstruction (`GaloisCubicObstruction.lean`)

1. **`galois_det3_multiform_contraction_rank_exact` & `galois_det3_multiform_koszul_rigidity`:**
   On $V = L^3 \cong \mathbb{F}_2^{3m}$ with $L = \mathrm{GaloisField}\; 2\; m$ ($1 \le s \le m$) and $\mathbb{F}_2$-basis $b$ of $L$, set $\tau_i := b.\mathrm{coord}\; i \circ \det_L$. Every nonzero combination $\sum_i c_i \tau_i$ equals $\lambda \circ \det_L$ for a nonzero $\mathbb{F}_2$-functional $\lambda$, which has exact contraction rank $2m$ at every $v \ne 0$ (`det3_contraction_rank_exact_of_functional`). Whenever $9s^2 + 9s + 2 \le 2m$, `multiform_cubic_wedge_cubic_koszul_rigidity` yields rigidity with exact kernel dimension $s(s + 1)/2$.
2. **`galois_cubic_obstruction_family_all_s` (Universal All-`s` `6s` Obstruction):**
   For every $s \ge 1$, let $L = \mathrm{GaloisField}\; 2\; (3s)$ and $K := \{x \in L : x^{2^s} = x\} \cong \mathbb{F}_{2^s}$ ($[L : K] = 3$). Pick a $K$-basis $b_L$ of $L$ ($|b_L| = 3$), let $\mathrm{lamK} := b_L.\mathrm{coord}\; 0 : L \to_K K$, pick an $\mathbb{F}_2$-basis $b_K$ of $K$ ($|b_K| = s$), and let $\mathrm{lam0} := b_K.\mathrm{coord}\; 0 : K \to_{\mathbb{F}_2} \mathbb{F}_2$. On $V = L^3 \cong \mathbb{F}_2^{9s}$, define:
   $$\tau_i(w) := b_K.\mathrm{coord}\; i\,(\mathrm{lamK}(\det_L w)), \qquad u_i(w) := \mathrm{lam0}\bigl(b_K(i) \cdot U_K(w)\bigr),$$
   where $U_K(w) := \det_K\bigl(b_L.\mathrm{coord}\; j\,(w_a(0))\bigr)$ is the $K$-determinant of the $K$-coordinates of column 0 of $w$.
   - **Exact uniform rank `6s`:** Every nonzero $\sum_i c_i \tau_i$ is $\lambda_c \circ \det_L$ for a nonzero $\mathbb{F}_2$-functional $\lambda_c$ on $L$, hence has exact contraction rank $2 \cdot (3s) = 6s$ for every $c \ne 0$ and every $v \ne 0$.
   - **Exact degree-6 syzygy $\sum_i \tau_i \wedge u_i = 0$:** By the dual-pairing identity $\sum_i b_K.\mathrm{coord}\; i(x)\cdot \mathrm{lam0}(b_K(i) y) = \mathrm{lam0}(x y)$, the $\mathbb{F}_2$-syzygy reduces to $\mathrm{lam0}$ applied to $\sum_{|S|=3} \mathrm{lamK}(\det_L(v|_S)) \cdot U_K(v|_{S^c}) = 0$ in $K$. Cofactor-expanding $\det_L$ along column 0 pairs $(S, r)$ bijectively with $(P = S \setminus \{S_r\},\; q \in P^c)$, producing for each 2-subset $P \subset \mathrm{Fin}\; 6$ the inner sum
     $$\sum_{q \in \mathrm{Fin}\; 4} \mathrm{lamK}\bigl(v(P^c_q)_0 \cdot \mathrm{cof2}(P)\bigr) \cdot U_K\bigl(v(P^c \setminus \{P^c_q\})\bigr).$$
     Because $\mathrm{cof2}(P) \in L$ need not lie in $K$, it cannot in general be pulled outside the $K$-linear functional $\mathrm{lamK} : L \to_K K$. Instead (`hlin`), expanding any $x \in L$ in the $K$-basis $b_L$ as $x = \sum_{j=0}^2 (b_L.\mathrm{coord}\; j\; x)\cdot b_L(j)$ expresses the $K$-linear map $x \mapsto \mathrm{lamK}(x \cdot \mathrm{cof2}(P))$ as
     $$\mathrm{lamK}\bigl(x \cdot \mathrm{cof2}(P)\bigr) = \sum_{j=0}^{2} \mathrm{lamK}\bigl(b_L(j) \cdot \mathrm{cof2}(P)\bigr) \cdot b_L.\mathrm{coord}\; j\,(x),$$
     where each scalar $\mathrm{lamK}(b_L(j) \cdot \mathrm{cof2}(P)) \in K$ factors out of the sum over $q : \mathrm{Fin}\; 4$. For each $j : \mathrm{Fin}\; 3$, the remaining sum $\sum_q b_L.\mathrm{coord}\; j\,(v(P^c_q)_0)\cdot U_K(v(P^c \setminus \{P^c_q\}))$ is the cofactor expansion of a $4 \times 4$ determinant over $K$ with column $j$ repeated (`det4_repeated_col_sum_zero`), hence vanishes identically in $K$.
   - **Strict non-Koszulness:** Picking $k_0 \in K$ with $\mathrm{lam0}(b_K(0)\cdot k_0) = 1$ and evaluating on $((k_0\cdot b_L(0), 0, 0), (b_L(1), 0, 0), (b_L(2), 0, 0))$ gives $\det_L = 0$ (all $\tau_i = 0$) while $U_K = k_0$ and $u_0 = 1$, proving $\neg \exists C,\; \forall i,\; u_i = \sum_j C_{ij}\,\tau_j$. $\square$

Packaging Front A (`14`) and Front B (`9 s² + 9 s + 2` vs `6s`) yields **`multiform_cubic_koszul_bounds_all_s`**, bracketing the true contraction-rank threshold in $(6, 14]$ for $s = 1$ and $(6s, 9s^2 + 9s + 2]$ for $s \ge 2$.

---

## 4. Front C — Zero-Cut `(3, 3) → 3` & Hybrid `(2, 2) + (3, 3)` `MM_n` / `f2MatSq` Collapse + Rim Wall 42A (`Deg6MMCollapse.lean`, `MasterCapstone.lean`)

### 4.1 Zero-Cut 3-Stage Boolean Cascade (`multiform_cubic_mul_cubic_deg5_collapse`, `multiform_quad_mul_cubic_deg4_collapse`, `multiform_lin_mul_cubic_deg3_collapse`, `multiform_cubic_mul_cubic_deg3_zero_cut_collapse`)

Let $c, d : \mathrm{Fin}\; s \to E \to \mathbb{F}_2$ satisfy $\mathrm{IsDegLe}\; 3$, let the top 3-forms of $c_i$ satisfy uniform contraction rank $\ge \mathrm{cubicKoszulRankBound}\; s$ (`14` if $s \le 1$, `9 s² + 9 s + 2` if $s \ge 2$), and suppose $\sum_i c_i d_i \in \mathrm{IsDegLe}\; 3$:
1. **Stage 1 (`6 → (2, 3)`, `multiform_cubic_mul_cubic_deg5_collapse`):** Since $\sum c_i d_i \in \mathrm{IsDegLe}\; 5$, Front A ($s = 1$) or Front B ($s \ge 2$) yields symmetric $C_{ij} = C_{ji} \in \mathbb{F}_2$ with $\mathrm{topFormOn}\; 3\; d_i = \sum_j C_{ij}\,\mathrm{topFormOn}\; 3\; c_j$ (handling the 0-dimensional space directly with $C = 0, q = d$), so $q_i := d_i + \sum_j C_{ij}\,c_j \in \mathrm{IsDegLe}\; 2$. Using $c_i^2 = c_i$ and $c_i c_j + c_j c_i = 0$ over $\mathbb{F}_2$,
   $$\sum_{i=0}^{s-1} c_i d_i = \sum_{i=0}^{s-1} C_{ii}\,c_i + \sum_{i=0}^{s-1} q_i c_i,$$
   and $d_i = 0 \implies (\forall j,\; C_{ij} = 0) \land q_i = 0$ by linear independence of $\mathrm{topFormOn}\; 3\; c_j$.
2. **Stage 2 (`(2, 3) → (1, 3)`, `multiform_quad_mul_cubic_deg4_collapse`):** Since $\sum q_i c_i = \sum c_i d_i + \sum C_{ii} c_i \in \mathrm{IsDegLe}\; 3 \subseteq \mathrm{IsDegLe}\; 4$ and $6s + 2 \le \mathrm{cubicKoszulRankBound}\; s$, `multiform_quad_wedge_cubic_rigidity` kills $\mathrm{polarForm}\; q_i = 0$, forcing $\forall i,\; \mathrm{IsDegLe}\; 1\; q_i$.
3. **Stage 3 (`(1, 3) → 3`, `multiform_lin_mul_cubic_deg3_collapse`):** Writing $q_i(x) = L_i(x) + e_i$ and invoking `multiform_lin_wedge_cubic_rigidity` ($2s + 2 \le \mathrm{cubicKoszulRankBound}\; s$) forces $\forall i,\; L_i = 0$ globally on $E$. Setting $\mathrm{coeff}_i := C_{ii} + e_i$ gives $\sum_i c_i d_i = \sum_i \mathrm{coeff}_i\,c_i$ identically on **all of $E$** with **zero cuts** and $d_i = 0 \implies \mathrm{coeff}_i = 0$ (`multiform_cubic_mul_cubic_deg3_zero_cut_collapse`). $\square$

### 4.2 Zero-Cut Pure `(3, 3)` `MM_n` & `f2MatSq` Extraction (`deg6_cubic_cubic_zero_cut_collapse_to_deg3`, `track42_deg6_cubic_cubic_mm`, `track42_deg6_cubic_cubic_matsq_quarter_nsq`)

Under `IsDeg3OrHighRankCubicCubicProgram P`, every non-good gate $g \in G := \{g \mid \neg \mathrm{IsGoodDeg3Gate}\; P\; g\}$ has an **existential** earlier-wire $\mathrm{IsDegLe}\; 3$ factorization $c_g \cdot d_g$ whose chosen left cubic operands $\{c_g : g \in G\}$ satisfy uniform contraction rank $\ge \mathrm{cubicKoszulRankBound}\; |G|$ across **every nonzero linear combination**. Any globally `IsDegLe 3` affine wire combination $c_0 + \sum \alpha_j w_j$ supported on wires $< \mathrm{idx}$ splits into good wires plus $\sum_{\kappa \in G} c_\kappa \cdot (\alpha_{N + g_\kappa} d_\kappa)$. By `multiform_cubic_mul_cubic_deg3_zero_cut_collapse`, the `(3, 3)` sum collapses globally on all of $\mathbb{F}_2^N$ to $\sum_{\kappa \in G} \mathrm{coeff}_\kappa \cdot c_\kappa$ with $\mathrm{coeff}_\kappa = 0$ whenever $N + g_\kappa \ge \mathrm{idx}$, allowing strong induction on $\mathrm{idx}$ with **zero subspace cuts**. Rebuilding all good gates via `mkMCProgram` (and zeroing non-good high-degree gates) produces a pure `IsDegLe 3` program $P' : \mathrm{MCProgram}\; N\; m$ on all of $\mathbb{F}_2^N$ satisfying `degQuotDim P' 2 ≤ degQuotDim P 2` that re-expresses every globally `IsDegLe 3` affine wire combination identically on $\mathbb{F}_2^N$. Setting $d_2(C) := \mathrm{degQuotDim}\; C.\mathrm{program}\; 2$ (with truncated natural-number subtraction $\dot{-}$, matching Lean's `ℕ` subtraction) and feeding $P'$ into `deg3_non_erasure_one_cut_peeling` and the `MM_n` / `f2MatSq` extractors yields:
- **`track42_deg6_cubic_cubic_mm`:** whenever `C.computes (f2MM n)` and `IsDeg3OrHighRankCubicCubicProgram C.program`,
  $$R_{\mathbb{F}_2}\!\left(\mathrm{MM}_{n \,\dot{-}\, \lfloor\sqrt{d_2(C)}\rfloor}\right) \;\le\; 3150 \cdot C.\mathrm{mcSize}.$$
- **`track42_deg6_cubic_cubic_matsq_quarter_nsq`:** whenever `C.computes (f2MatSq n)` and `IsDeg3OrHighRankCubicCubicProgram C.program`,
  $$R_{\mathbb{F}_2}\!\left(\mathrm{MM}_{\lfloor n/2 \rfloor \,\dot{-}\, \lfloor\sqrt{d_2(C)}\rfloor}\right) \;\le\; 3150 \cdot C.\mathrm{mcSize}.$$

### 4.3 Hybrid `(1, 3) + (2, 2)` Decoupling & Simultaneous `(2, 2) + (3, 3)` `MM_n` / `f2MatSq` Extraction (`hybrid_lin_cubic_plus_quad_quad_decoupling`, `hybrid_deg6_cubic_and_deg4_quad_collapse`, `hybrid_deg6_cubic_and_deg4_collapse_to_deg3`, `track42_hybrid_deg6_deg4_mm`, `track42_hybrid_deg6_deg4_matsq_quarter_nsq`)

1. **Hybrid `(1, 3) + (2, 2)` Decoupling (`hybrid_lin_cubic_plus_quad_quad_decoupling`):**
   Given $\sum_{i=0}^{s_2 - 1} \omega_i \wedge \eta_i + \sum_{a=0}^{s_6 - 1} L_a \wedge \tau_a = 0$ in $\Lambda^4(W)$ with $\min\text{-}\operatorname{rank}(\omega) \ge 4 s_2 + 2 s_6 + 2$ and uniform contraction rank $\ge 2 s_2 + 2 s_6 + 2$ for $\tau$: if some $L_{a_0} \ne 0$, extract a basis $q'_0, \dots, q'_{k-1}$ ($1 \le k \le s_6$) of $\operatorname{span}(L)$ via `chronological_basis_subset`, rewrite $\sum L_a \wedge \tau_a = \sum q'_b \wedge \sigma'_b$ with $\sigma'_0 \in \operatorname{span}(\tau) \setminus \{0\}$, and invoke `hyperplane_collapse_step2_on_ker` directly on $W$ to produce $K \le W$ ($\operatorname{codim}_W(K) \le k \le s_6$) and $0 \ne w \in K$ with $\operatorname{rank}((\iota_w \sigma'_0)|_K) \le 2 s_2$, whence $\operatorname{rank}(\iota_w \sigma'_0) \le 2 s_2 + 2 s_6 < 2 s_2 + 2 s_6 + 2$, contradiction! Thus $\forall a,\; L_a = 0$.
2. **Simultaneous Boolean Collapse & Circuit Extraction:**
   Applying Stages 1–2 (`cubicKoszulRankBound s₆`), `hybrid_lin_cubic_plus_quad_quad_decoupling`, and `downward_koszul_collapse_to_deg3` ($D = 4$) yields **`hybrid_deg6_cubic_and_deg4_quad_collapse`**: the cubic sector collapses to pure scalars $\sum \mathrm{coeff}_a c_a$ ($d_a = 0 \implies \mathrm{coeff}_a = 0$) while the quadratic sector collapses to $\sum (L_i + e_i) q_i$.
   Under `IsDeg3OrHybridDeg4AndHighRankDeg6Program t₂ t₆ P` — where non-good gates partition into $G_2$ ($|G_2| \le t_2$, existential earlier-wire `(2, 2)` factorizations with zero rank cap) and $G_6$ ($|G_6| \le t_6$, existential earlier-wire `(3, 3)` factorizations whose chosen left cubic operands have uniform contraction rank $\ge \mathrm{hybridCubicRankBound}\; t_2\; t_6$ across every nonzero linear combination) — peeling the $\le t_2$ quadratics via `peel_alt2_span_to_min_rank_add` (`mult = 2, bonus = t₂ + t₆`) plus $\le t_2$ affine-tail cuts produces $W_1$ ($\operatorname{codim} \le 2 t_2^2 + t_2 t_6 + 2 t_2$). Cutting the $\le s_2 \cdot d \le t_2(t_2 + t_6)$ linear multipliers on the quadratic sector yields $W_2 \le W_1$ of total codimension $\le 3 t_2^2 + 2 t_2 t_6 + 2 t_2$ and a rebuilt pure `IsDegLe 3` program $P'$ on $W_2$ with `degQuotDimOn P' 2 W₂ ≤ degQuotDim P 2` that re-expresses every globally `IsDegLe 3` affine wire combination on $W_2$ (`hybrid_deg6_cubic_and_deg4_collapse_to_deg3`). Consequently:
   - **`track42_hybrid_deg6_deg4_mm`:** whenever `C.computes (f2MM n)` and `IsDeg3OrHybridDeg4AndHighRankDeg6Program t₂ t₆ C.program` (again with $d_2(C) := \mathrm{degQuotDim}\; C.\mathrm{program}\; 2$ and truncated $\mathbb{N}$-subtraction $\dot{-}$),
     $$R_{\mathbb{F}_2}\!\left(\mathrm{MM}_{n \,\dot{-}\, \lfloor\sqrt{d_2(C) + (3 t_2^2 + 2 t_2 t_6 + 2 t_2)}\rfloor}\right) \;\le\; 3150 \cdot C.\mathrm{mcSize}.$$
   - **`track42_hybrid_deg6_deg4_matsq_quarter_nsq`:** whenever `C.computes (f2MatSq n)` and `IsDeg3OrHybridDeg4AndHighRankDeg6Program t₂ t₆ C.program`,
     $$R_{\mathbb{F}_2}\!\left(\mathrm{MM}_{\lfloor n/2 \rfloor \,\dot{-}\, \lfloor\sqrt{d_2(C) + (3 t_2^2 + 2 t_2 t_6 + 2 t_2)}\rfloor}\right) \;\le\; 3150 \cdot C.\mathrm{mcSize}.$$

### 4.4 Rim Wall 42A — Unbounded Annihilation Codimension (`low_contraction_rank_cubic_unbounded_kill_codim`)

For any $m \ge 1$, let $\tau_2 \in \Lambda^3(\mathbb{F}_2^{3m})$ be the $s = 1$ Galois $\det_3$ form with exact uniform contraction rank $2m$ (`galois_det3_multiform_contraction_rank_exact 1 m`), and define $\tau := (\det_3 \circ \pi_1) + (\tau_2 \circ \pi_2)$ on $\mathbb{F}_2^{3 + 3m} = \mathbb{F}_2^3 \oplus \mathbb{F}_2^{3m}$:
1. At $v_0 = e_0 \in \mathbb{F}_2^3 \oplus \{0\}$, $\pi_2(v_0) = 0$, so $(\iota_{v_0}\tau)(x, y) = x_1 y_2 + x_2 y_1$ has exact symplectic rank **`2`**.
2. For **any** subspace $W \le \mathbb{F}_2^{3 + 3m}$ with $\operatorname{codim}(W) < m$, let $U := W.\mathrm{comap}\; \iota_2 \le \mathbb{F}_2^{3m}$. By Grassmann's formula on $W \cap \operatorname{range}(\iota_2)$, $3m - \dim U \le \operatorname{codim}(W) < m$, so $\dim U > 2m > 0$. Picking $0 \ne u \in U$, restricting $\iota_u \tau_2$ (rank $2m$) to $U$ retains rank $\ge 2m - 2(3m - \dim U) \ge 2 > 0$, yielding $y, z \in U$ with $\tau(\iota_2 u, \iota_2 y, \iota_2 z) = \tau_2(u, y, z) \ne 0$, hence $\tau|_W \ne 0$.

Thus, even though individual decomposable cubics such as $e_0 \wedge e_1 \wedge e_2$ vanish on a single hyperplane, Rim Wall 42A disproves any **universal** $O(1)$-cut annihilation guarantee for cubics possessing a rank-2 contraction. $\square$

### 4.5 Zero-Hypothesis Master Capstone (`MasterCapstone.lean`)

**`track42_master_capstone`** bundles in a single zero-hypothesis theorem: Front A (`galois_det3_koszul_rigidity_all_m_ge_7` and exact `N = 9 → 10` minimal dimension), Front B (`galois_det3_multiform_koszul_rigidity` and `galois_cubic_obstruction_family_all_s` for all $s \ge 1$), and Front C (all four `MM_n` / `f2MatSq` extraction bounds plus `low_contraction_rank_cubic_unbounded_kill_codim`).

---

## 5. Complete 26-Theorem Concordance

| # | Section | Lean Declaration (in `Solution.lean` / `Challenge.lean`) | Proof Module |
|---:|---|---|---|
| 1 | §2.1 | `MultiformCubicKoszul.cubic_wedge_cubic_koszul_rigidity_14` | `SingleForm14.lean` |
| 2 | §2.1 | `MultiformCubicKoszul.cubic_mul_cubic_deg5_koszul_rigidity_14` | `SingleForm14.lean` |
| 3 | §2.2 | `MultiformCubicKoszul.galois_det3_koszul_rigidity_all_m_ge_7` | `SingleForm14.lean` |
| 4 | §2.2 | `MultiformCubicKoszul.exists_rigid_alt3_f2_10` | `SingleForm14.lean` |
| 5 | §2.2 | `MultiformCubicKoszul.cubic_wedge_cubic_exact_min_dim_10` | `SingleForm14.lean` |
| 6 | §3.1 | `MultiformCubicKoszul.multiform_lin_wedge_cubic_rigidity` | `MultiFormHyperplane.lean` |
| 7 | §3.1 | `MultiformCubicKoszul.multiform_quad_wedge_cubic_rigidity` | `MultiFormHyperplane.lean` |
| 8 | §3.2 | `MultiformCubicKoszul.multiform_cubic_wedge_cubic_koszul_rigidity` | `MultiFormRigidity.lean` |
| 9 | §3.3 | `MultiformCubicKoszul.galois_det3_multiform_contraction_rank_exact` | `GaloisCubicObstruction.lean` |
| 10 | §3.3 | `MultiformCubicKoszul.galois_det3_multiform_koszul_rigidity` | `GaloisCubicObstruction.lean` |
| 11 | §3.3 | `MultiformCubicKoszul.galois_cubic_obstruction_family_all_s` | `GaloisCubicObstruction.lean` |
| 12 | §3.3 | `MultiformCubicKoszul.multiform_cubic_koszul_bounds_all_s` | `GaloisCubicObstruction.lean` |
| 13 | §4.1 | `MultiformCubicKoszul.multiform_cubic_mul_cubic_deg5_collapse` | `Deg6MMCollapse.lean` |
| 14 | §4.1 | `MultiformCubicKoszul.multiform_quad_mul_cubic_deg4_collapse` | `Deg6MMCollapse.lean` |
| 15 | §4.1 | `MultiformCubicKoszul.multiform_lin_mul_cubic_deg3_collapse` | `Deg6MMCollapse.lean` |
| 16 | §4.1 | `MultiformCubicKoszul.multiform_cubic_mul_cubic_deg3_zero_cut_collapse` | `Deg6MMCollapse.lean` |
| 17 | §4.3 | `MultiformCubicKoszul.hybrid_lin_cubic_plus_quad_quad_decoupling` | `Deg6MMCollapse.lean` |
| 18 | §4.3 | `MultiformCubicKoszul.hybrid_deg6_cubic_and_deg4_quad_collapse` | `Deg6MMCollapse.lean` |
| 19 | §4.2 | `MultiformCubicKoszul.deg6_cubic_cubic_zero_cut_collapse_to_deg3` | `Deg6MMCollapse.lean` |
| 20 | §4.2 | `MultiformCubicKoszul.track42_deg6_cubic_cubic_mm` | `Deg6MMCollapse.lean` |
| 21 | §4.2 | `MultiformCubicKoszul.track42_deg6_cubic_cubic_matsq_quarter_nsq` | `Deg6MMCollapse.lean` |
| 22 | §4.3 | `MultiformCubicKoszul.hybrid_deg6_cubic_and_deg4_collapse_to_deg3` | `Deg6MMCollapse.lean` |
| 23 | §4.3 | `MultiformCubicKoszul.track42_hybrid_deg6_deg4_mm` | `Deg6MMCollapse.lean` |
| 24 | §4.3 | `MultiformCubicKoszul.track42_hybrid_deg6_deg4_matsq_quarter_nsq` | `Deg6MMCollapse.lean` |
| 25 | §4.4 | `MultiformCubicKoszul.low_contraction_rank_cubic_unbounded_kill_codim` | `Deg6MMCollapse.lean` |
| 26 | §4.5 | `MultiformCubicKoszul.track42_master_capstone` | `MasterCapstone.lean` |
