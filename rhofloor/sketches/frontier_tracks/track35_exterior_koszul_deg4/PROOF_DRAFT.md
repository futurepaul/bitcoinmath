# Track 35 Mathematical Proof Draft: Exterior 4-Form Koszul Rigidity Over `𝔽₂`, Galois Obstructions `𝔽_{2^s}^4`, Unstructured `(2, 2)` Degree-4 `MM_n` Collapse, & Exact `4r² + 8r + 2` `polarForm` Rank

This document records the complete mathematical architecture formalized in [`RhoFloor/Frontier/Track35.lean`](../../../RhoFloor/Frontier/Track35.lean) and independently verified in [`verify_track35.py`](verify_track35.py).

---

## Section 1. Exterior 2-Forms, 4-Forms, & the Exact Algebraic Bridge

Let $E$ be a finite-dimensional vector space over $\mathbb{F}_2$. An alternating 2-form on $E$ is a bilinear map $\omega : E \times E \to \mathbb{F}_2$ satisfying $\omega(x, x) = 0$ for all $x \in E$ (hence $\omega(x, y) = \omega(y, x)$ in characteristic 2). Its symplectic rank is $\operatorname{rank}(\omega) := \dim_{\mathbb{F}_2} \operatorname{im}(x \mapsto \omega(x, \cdot))$, which is always even.

### Wedge Products and Contraction Leibniz Rule

For $\alpha \in E^*$ and $\omega, u \in \Lambda^2(E)$, define the 3-form and 4-form evaluations:
$$(\alpha \wedge \omega)(v_1, v_2, v_3) := \alpha(v_1)\omega(v_2, v_3) + \alpha(v_2)\omega(v_3, v_1) + \alpha(v_3)\omega(v_1, v_2),$$
$$(\omega \wedge u)(v_1, v_2, v_3, v_4) := \omega(v_1, v_2)u(v_3, v_4) + \omega(v_1, v_3)u(v_2, v_4) + \omega(v_1, v_4)u(v_2, v_3) + u(v_1, v_2)\omega(v_3, v_4) + u(v_1, v_3)\omega(v_2, v_4) + u(v_1, v_4)\omega(v_2, v_3).$$
Over $\mathbb{F}_2$, $\omega \wedge u = u \wedge \omega$, $\omega \wedge \omega = 0$, and contracting with $v \in E$ obeys the exact graded Leibniz rule:
$$(\omega \wedge u)(v, v_1, v_2, v_3) = ((\iota_v \omega) \wedge u + (\iota_v u) \wedge \omega)(v_1, v_2, v_3),$$
where $\iota_v \omega := \omega(v, \cdot) \in E^*$.

### Exact Algebraic Bridge (`quad_mul_deg4_part_eq_wedge`, `sum_quad_mul_isDegLe3_iff_syzygy`)

For any function $f : E \to \mathbb{F}_2$, let $D_a f(x) := f(x + a) + f(x)$ be the discrete directional derivative, and $D_{v_1, \dots, v_k} f$ its $k$-fold iteration. Then $f \in \mathrm{RM}(d)$ (`IsDegLe d f`) iff $D_{v_1, \dots, v_{d+1}} f \equiv 0$.

For any two quadratics $q_1, q_2$ (`IsDegLe 2`) with alternating bilinear polar forms $\omega_i(x, y) := q_i(x + y) + q_i(x) + q_i(y) + q_i(0)$:
1. $D_{a, b} q_i(x) = \omega_i(a, b)$ (constant in $x$) and $D_{a, b, c} q_i \equiv 0$.
2. Applying the symmetric product rule $D_a(f g)(x) = D_a f(x) \cdot g(x) + f(x) \cdot D_a g(x) + D_a f(x) \cdot D_a g(x)$ four times kills every term with $\ge 3$ derivatives on one factor or $\le 1$ derivative on a factor, leaving precisely the $\binom{4}{2} = 6$ ways to distribute 2 derivatives to $q_1$ and 2 derivatives to $q_2$:
   $$D_{v_1, v_2, v_3, v_4}(q_1 \cdot q_2)(x) = (\omega_1 \wedge \omega_2)(v_1, v_2, v_3, v_4).$$
3. By additivity of $D_{v_1, v_2, v_3, v_4}$:
   $$\sum_{i=1}^s q_i r_i \in \mathrm{RM}(3) \iff \sum_{i=1}^s \omega_i \wedge u_i = 0 \quad \text{in } \Lambda^4(E).$$

---

## Section 2. Elementary Proof of General-`s` Koszul Rigidity (`4s + 2`) & Sharp Galois Family `𝔽_{2^s}^4`

Rather than relying on Kronecker canonical forms or algebraic closures, we prove general-$s$ Koszul rigidity over $\mathbb{F}_2$ at the **exact sharp threshold $4s + 2$** from three short linear-algebra lemmas, each requiring only $\operatorname{min\_rank} \ge 2s + 2$ (cf. Crispin Quiñonez–Lundqvist–Nenashev 2018, `arXiv:1803.08918`, for related syzygy questions in the generic complex skew-symmetric pencil setting; we make no unverified global priority claim for the positive binary theorem).

### Core Rank-Drop Lemma (`finrank_range_restrict_ge`, `finrank_range_le_two_mul_codim_of_vanish`)
If $H \le E$ has codimension $d = \dim E - \dim H$ and $\omega \in \Lambda^2(E)$, then restricting $\omega$ to $H \times H$ drops its rank by at most $2d$:
$$\operatorname{rank}(\omega|_H) \;\ge\; \operatorname{rank}(\omega) - 2d.$$
In particular, if $\omega|_H = 0$, then $\operatorname{rank}(\omega) \le 2d$.

### Lemma L1 — 3-Form Contraction Rigidity at `2s + 2` (`exterior_threeForm_contraction_rigidity`)
**Claim:** Let $\Omega_1, \dots, \Omega_s \in \Lambda^2(H)$ satisfy $\operatorname{rank}(\sum c_i \Omega_i) \ge 2s + 2$ for all $c \in \mathbb{F}_2^s \setminus \{0\}$. If $\alpha_1, \dots, \alpha_s \in H^*$ satisfy $\sum_{i=1}^s \alpha_i \wedge \Omega_i = 0$ in $\Lambda^3(H)$, then $\alpha_1 = \dots = \alpha_s = 0$.

**Proof:** Suppose $\alpha \ne 0$. Choose a basis $\beta_1, \dots, \beta_r$ ($1 \le r \le s$) of $\operatorname{span}(\alpha_1, \dots, \alpha_s)$, write $\alpha_i = \sum_{j=1}^r M_{ij} \beta_j$, and rewrite
$$0 = \sum_{i=1}^s \alpha_i \wedge \Omega_i = \sum_{j=1}^r \beta_j \wedge \widetilde{\Omega}_j, \qquad \widetilde{\Omega}_j := \sum_{i=1}^s M_{ij} \Omega_i.$$
Since $\beta_1 \in \operatorname{span}(\alpha_i)$ is nonzero, some $M_{i, 1} \ne 0$, so $\widetilde{\Omega}_1$ is a nonzero linear combination of $\Omega_1, \dots, \Omega_s$, hence $\operatorname{rank}(\widetilde{\Omega}_1) \ge 2s + 2$.
By linear independence of $\beta_1, \dots, \beta_r$, choose $w \in H$ with $\beta_1(w) = 1$ and $\beta_2(w) = \dots = \beta_r(w) = 0$. Let $K := \bigcap_{j=1}^r \ker(\beta_j) \le H$, which has $\operatorname{codim}_H(K) \le r \le s$. For any $x, y \in K$:
$$0 = \sum_{j=1}^r (\beta_j \wedge \widetilde{\Omega}_j)(w, x, y) = \beta_1(w) \widetilde{\Omega}_1(x, y) = \widetilde{\Omega}_1(x, y).$$
Thus $\widetilde{\Omega}_1|_K = 0$, forcing $\operatorname{rank}(\widetilde{\Omega}_1) \le 2 \operatorname{codim}_H(K) \le 2s < 2s + 2$, contradiction. $\square$

### Lemma L2 — Local-to-Global Linear Span at `2s + 2` (`local_span_implies_global_span`)
**Claim:** Let $\omega_1, \dots, \omega_s, u \in \Lambda^2(E)$ with $\operatorname{min\_rank}(\omega_1, \dots, \omega_s) \ge 2s + 2$. Suppose that for EVERY $v \in E$, $\iota_v u \in \operatorname{span}(\iota_v \omega_1, \dots, \iota_v \omega_s)$ in $E^*$. Then $u \in \operatorname{span}(\omega_1, \dots, \omega_s)$.

*(Literature note: Clément de Seguins Pazzis (2014), Theorem 1.4 (`arXiv:1406.3367`), establishes finite-field algebraic reflexivity under the stronger bound $\operatorname{min\_rank} > 2s - 2$; below is Track 35's self-contained elementary binary two-preimage union-bound proof at $2s + 2$, which suffices for our `4s + 2` rigidity theorem.)*

**Proof (matching `Track35.lean:L1367–L1605`):** For $s = 0$, $\iota_v u = 0$ for all $v$ forces $u = 0$. Assume $s \ge 1$, let $N := \dim_{\mathbb{F}_2} E \ge 2s + 2$, and for $c \in \mathbb{F}_2^s$ write $T_c := \sum_{j=1}^s c_j \omega_j : E \to E^*$ and $S_v := \operatorname{span}(\iota_v \omega_1, \dots, \iota_v \omega_s) \le E^*$ ($\dim S_v \le s$). Call $v \in E$ *regular* if $\iota_v \omega_1, \dots, \iota_v \omega_s$ are linearly independent (equivalently $T_c(v) \ne 0$ for all $c \ne 0$); on regular $v$, the coefficients $a(v) \in \mathbb{F}_2^s$ satisfying $\iota_v u = \sum_j a_j(v) \iota_v \omega_j$ are unique.
1. **Two-preimage union bound:** Fix any two regular vectors $v_1, v_2 \in E$. For each $c \in \mathbb{F}_2^s \setminus \{0\}$ and $i \in \{1, 2\}$, since $\dim \ker(T_c) \le N - (2s + 2)$ and $\dim S_{v_i} \le s$, the preimage $T_c^{-1}(S_{v_i}) \le E$ has dimension $\le \dim \ker(T_c) + \dim S_{v_i} \le N - (s + 2)$, hence cardinality $\le 2^{N - (s + 2)}$. Taking the union over all $2^s - 1$ nonzero $c$ for both $v_1$ and $v_2$,
   $$\mathrm{bad} := \bigcup_{c \ne 0} T_c^{-1}(S_{v_1}) \;\cup\; \bigcup_{c \ne 0} T_c^{-1}(S_{v_2})$$
   satisfies
   $$|\mathrm{bad}| \;\le\; 2 (2^s - 1) \cdot 2^{N - (s + 2)} \;<\; 2 \cdot 2^s \cdot 2^{N - (s + 2)} \;=\; 2^{N - 1} \;<\; 2^N = |E|.$$
   Thus there exists $w \in E \setminus \mathrm{bad}$. Because $0 \in S_{v_1}$, $T_c(w) \notin S_{v_1}$ implies $T_c(w) \ne 0$ for all $c \ne 0$, so $w$ is automatically regular, and simultaneously $S_{v_1} \cap S_w = \{0\}$ and $S_{v_2} \cap S_w = \{0\}$.
2. **Constancy on regular vectors:** For each $i \in \{1, 2\}$, the hypothesis at $v_i + w$ supplies some $b \in \mathbb{F}_2^s$ with $\iota_{v_i + w} u = \sum_j b_j (\iota_{v_i} \omega_j + \iota_w \omega_j)$ (no regularity assumption on $v_i + w$ is needed!). Subtracting $\iota_{v_i} u + \iota_w u = \sum_j a_j(v_i) \iota_{v_i} \omega_j + \sum_j a_j(w) \iota_w \omega_j$ gives
   $$\sum_j \big(b_j + a_j(v_i)\big) \iota_{v_i} \omega_j \;=\; \sum_j \big(b_j + a_j(w)\big) \iota_w \omega_j \;\in\; S_{v_i} \cap S_w = \{0\}.$$
   Linear independence at both regular vectors $v_i$ and $w$ forces $a(v_i) = b = a(w)$, hence $a(v_1) = a(w) = a(v_2)$. Thus $a(v) \equiv a^*$ is constant across all regular $v$.
3. **Regular density $> \frac{1}{2}$:** The non-regular set $\mathrm{nonReg} = \bigcup_{c \ne 0} \ker(T_c)$ satisfies
   $$|\mathrm{nonReg}| \;\le\; (2^s - 1) \cdot 2^{N - (2s + 2)} \;<\; 2^s \cdot 2^{N - (2s + 2)} \;=\; 2^{N - s - 2} \;\le\; 2^{N - 1},$$
   so $|\mathrm{Reg}| = 2^N - |\mathrm{nonReg}| > 2^{N - 1}$. By pigeonhole on $\mathrm{Reg} \cap (x + \mathrm{Reg})$, every $x \in E$ writes as $x = v_1 + v_2$ with $v_1, v_2 \in \mathrm{Reg}$, yielding $\iota_x u = \iota_{v_1} u + \iota_{v_2} u = \sum_j a^*_j \iota_x \omega_j$ for all $x \in E$, i.e. $u = \sum_j a^*_j \omega_j$. $\square$

### Lemma L3 — Wedge-Pair Symmetry at `2s + 2` (`exterior_wedge_pair_symmetric_of_sum_zero`)
**Claim:** Under $\operatorname{min\_rank}(\omega_1, \dots, \omega_s) \ge 2s + 2$, if $\sum_{i, j} A_{ij} (\omega_i \wedge \omega_j) = 0$, then $A_{ij} = A_{ji}$ for all $i, j$.

**Proof:** Rewrite with $B_{ij} := A_{ij} + A_{ji}$ (symmetric, zero diagonal). Contracting with any regular $v_0 \in E$ (which exists since $|\mathrm{Reg}| > |E|/2$) gives
$$0 = \sum_{i, j} A_{ij} \big((\iota_{v_0} \omega_i) \wedge \omega_j + (\iota_{v_0} \omega_j) \wedge \omega_i\big) = \sum_{k=1}^s (\iota_{v_0} \omega_k) \wedge \Big(\sum_{\ell=1}^s B_{k \ell} \omega_\ell\Big).$$
Pick a dual vector $w \in E$ with $(\iota_{v_0} \omega_k)(w) = 1$ and $(\iota_{v_0} \omega_r)(w) = 0$ for $r \ne k$, and restrict to $K := \bigcap_r \ker(\iota_{v_0} \omega_r)$ ($\operatorname{codim}(K) \le s$). Then $\big(\sum_\ell B_{k \ell} \omega_\ell\big)\big|_K = 0$, so its rank is $\le 2s < 2s + 2$, forcing $\sum_\ell B_{k \ell} \omega_\ell = 0$, hence $B_{k \ell} = 0$ for all $\ell$, i.e. $A_{k \ell} = A_{\ell k}$. $\square$

### Proof of General-`s` Koszul Rigidity (`exterior_4form_koszul_rigidity_on`, `B2.3`)
Assume $\operatorname{min\_rank}(\omega_1, \dots, \omega_s) \ge 4s + 2$ and $\sum_{i=1}^s \omega_i \wedge u_i = 0$:
1. Fix any $v \in E$, and let $H_v := \bigcap_{j=1}^s \ker(\iota_v \omega_j)$ ($\operatorname{codim}(H_v) \le s$).
2. Restricting to $H_v$ drops the rank of every nonzero $\sum c_i \omega_i$ by at most $2s$, leaving $\operatorname{rank}((\sum c_i \omega_i)|_{H_v}) \ge (4s + 2) - 2s = 2s + 2$.
3. Contracting the 4-form syzygy with $v$ and restricting to $H_v$ kills every $\iota_v \omega_i$, yielding
   $$\sum_{i=1}^s (\iota_v u_i)|_{H_v} \wedge (\omega_i|_{H_v}) = 0 \quad \text{in } \Lambda^3(H_v).$$
4. By **Lemma L1**, $(\iota_v u_i)|_{H_v} = 0$ for every $i$, i.e. $\bigcap_j \ker(\iota_v \omega_j) \le \ker(\iota_v u_i)$. By finite-dimensional duality, $\iota_v u_i \in \operatorname{span}(\iota_v \omega_1, \dots, \iota_v \omega_s)$ for every $v \in E$.
5. By **Lemma L2**, for each $i$ there exist $A_{ij} \in \mathbb{F}_2$ with $u_i = \sum_{j=1}^s A_{ij} \omega_j$.
6. Substituting into $0 = \sum_i \omega_i \wedge u_i = \sum_{i, j} A_{ij} (\omega_i \wedge \omega_j)$ and applying **Lemma L3** forces $A_{ij} = A_{ji}$. $\square$

Moreover, since $\omega_1, \dots, \omega_s$ are linearly independent, the symmetric-matrix map $A \mapsto (\sum_j A_{ij} \omega_j)_i$ is an isomorphism onto the syzygy kernel, giving exact dimension $\frac{s(s+1)}{2}$ (`finrank_syzygySubmodule_eq`).

### Universal Sharp Galois Obstruction Family `𝔽_{2^s}^4` (`galois_obstruction_family_general_s`)
*(Literature note: Timothy Hodges, Christophe Petit, & Jacob Schlather (2014), First Fall Degree and Weil Descent, Finite Fields Appl. 30, Def. 2.1, Thms 3.3 & 5.1, gives the Weil-descent precedent for nontrivial degree-4 relations in $\mathbb{F}_{2^s}^4$; here we construct an explicit witness for every $s \ge 1$ matching our sharp $4s + 2$ positive theorem.)*

For any $s \ge 1$, let $K := \mathbb{F}_{2^s}$ (`GaloisField 2 s`) and $V := K^4 \cong \mathbb{F}_2^{4s}$. Fix an $\mathbb{F}_2$-basis $b_0, \dots, b_{s-1}$ of $K$ with coordinate functionals $\lambda_0, \dots, \lambda_{s-1} : K \to \mathbb{F}_2$, and set $\tau := \lambda_0$. Define two $K$-alternating 2-forms on $V$:
$$\Omega(x, y) := (x_0 y_1 + x_1 y_0) + (x_2 y_3 + x_3 y_2), \qquad \Omega'(x, y) := x_0 y_2 + x_2 y_0.$$
Set $\omega_i := \lambda_i \circ \Omega \in \Lambda^2_{\mathbb{F}_2}(V)$ and $u_i(x, y) := \tau(b_i \cdot \Omega'(x, y)) \in \Lambda^2_{\mathbb{F}_2}(V)$.
1. **Exact `min_rank = 4s`:** For any $c \in \mathbb{F}_2^s \setminus \{0\}$, the linear functional $\mu := \sum_i c_i \lambda_i : K \to \mathbb{F}_2$ is nonzero; since $\Omega$ is $K$-nondegenerate, for any $x \ne 0$ choosing $y$ with $\Omega(x, y) \in K \setminus \ker \mu$ gives $(\sum c_i \omega_i)(x, y) = 1$, so $\ker(\sum c_i \omega_i) = 0$ and $\operatorname{rank}(\sum c_i \omega_i) = 4s$.
2. **Exact 4-Form Syzygy:** Because $\sum_i \lambda_i(a) b_i = a$ for all $a \in K$:
   $$\sum_{i=0}^{s-1} (\omega_i \wedge u_i)(v_1, v_2, v_3, v_4) = \tau\!\Big(\sum_{\text{3 pairings}} \big(\Omega(v_a, v_b)\Omega'(v_c, v_d) + \Omega'(v_a, v_b)\Omega(v_c, v_d)\big)\Big) = \tau(0) = 0,$$
   where the 6-term $K$-polynomial identity $\Omega \wedge_K \Omega' \equiv 0$ holds identically in characteristic 2.
3. **Non-Koszul:** Evaluating at $e_0 = (1,0,0,0), e_1 = (0,1,0,0), e_2 = (0,0,1,0)$ gives $u_0(e_0, e_2) = \tau(b_0) = 1$ (so $u_0 \ne 0$), while $e_1 \in \ker(u_0)$ (so $u_0$ is singular, $\operatorname{rank}(u_0) < 4s$; in fact $\operatorname{rank}(u_0) = 2s$, as also verified directly in `verify_track35.py` for $s = 1, 2, 3, 4$). Since every nonzero combination of $\omega_0, \dots, \omega_{s-1}$ has full rank $4s$, $u_0 \notin \operatorname{span}(\omega_0, \dots, \omega_{s-1})$, proving $\neg \mathrm{IsKoszulSyzygy}(\omega, u)$. $\square$

---

## Section 3. Unstructured Arbitrary-Rank `(2, 2)` Degree-4 `MM_n` Collapse (`B2.4` Gate-Count Variant)

Let $P : \mathrm{MCProgram}\; N\; m$ satisfy the exact two-branch semantic predicate `IsDeg3OrUnstructured22Program P` ([Track35.lean:L3025–L3036](../../../RhoFloor/Frontier/Track35.lean#L3025-L3036)): every gate $g < m$ admits an equivalent earlier-wire factorization $u \cdot v$ through wires $< N + g$ that is **EITHER** (a) a degree-$\le 3$ output whose **both** operands $u, v$ also have degree $\le 3$, **OR** (b) a product of two degree-$\le 2$ operands $u, v$ with genuinely unrestricted symplectic rank. Quartic wires may feed later AND gates when such an equivalent factorization exists, whereas arbitrary nonlinear quartic reuse producing a cubic without a degree-$\le 3$ earlier-wire factorization is excluded (concrete 4-bit boundary witness: $A = ab$, $B = cd$, $G = AB$, $H = (G + 1 + A)(c + d + B) = c + d + cd + abc + abd$).

Assume `deg4GateCount P ≤ t₄`, i.e., $P$ has at most $t_4$ degree-$>3$ gates $G_4 = \{g_0 < g_1 < \dots < g_{k-1}\}$ ($k \le t_4$). (Note: this is the gate-count variant of `B2.4`; Blueprint B's quotient-dimension variant `degQuotDim P 3 ≤ t₄` remains open.)

### Step 1: Iterative Low-Rank Alternating-Span Peeling (`peel_alt2_span_to_min_rank`)
Collect all $2k \le 2 t_4$ quadratic operands $\mathrm{op}_\kappa$ ($\kappa < 2k$, ordered chronologically) and their alternating polar forms $B_\kappa \in \Lambda^2(\mathbb{F}_2^N)$. Starting on $V = \mathbb{F}_2^N$ with $s_0 = \dim \operatorname{span}\{B_\kappa\} \le 2 t_4$:
- While some nonzero $\Omega$ in the restricted span on $V$ has $\operatorname{rank}(\Omega) < 2 s + 2$ (hence $\le 2s$ by evenness), restrict to an isotropic subspace $I_V \le V$ of $\Omega$ of codimension $\le s$ (`Track23.alternating_exists_isotropic_codim_le`), strictly dropping the span dimension $s \mapsto s_1 \le s - 1$.
- By the triangular identity $\frac{s_1(s_1+1)}{2} + s \le \frac{s(s+1)}{2}$, the process terminates at a subspace $V^* \le \mathbb{F}_2^N$ of codimension
  $$\operatorname{codim}(V^*) \;\le\; \frac{s_0(s_0 + 1)}{2} \;\le\; \frac{(2 t_4)(2 t_4 + 1)}{2} \;=\; 2 t_4^2 + t_4$$
  on which EVERY nonzero restricted span element has rank $\ge 2 s^* + 2$ (where $s^*$ is the remaining span dimension on $V^*$).

### Step 2: Chronological Basis Selection & Affine-Tail Cuts (`chronological_basis_subset`)
Select the greedy chronological basis $J := \{a < 2k \mid B_a|_{V^*} \notin \operatorname{span}_{j < a} B_j|_{V^*}\}$ ($|J| = s^*$). Every operand satisfies $B_\kappa|_{V^*} = \sum_{a \in J, a \le \kappa} \lambda_{\kappa, a} B_a|_{V^*}$. Since $\operatorname{polarForm}(\mathrm{op}_\kappa + \sum_{a \in J} \lambda_{\kappa, a} \mathrm{op}_a) = 0$ on $V^*$, there exist linear forms $L_\kappa \in (V^*)^*$ and constants $c_\kappa \in \mathbb{F}_2$ with
$$\mathrm{op}_\kappa(z) = L_\kappa(z) + c_\kappa + \sum_{a \in J,\; a \le \kappa} \lambda_{\kappa, a} \mathrm{op}_a(z) \qquad (\forall z \in V^*).$$
Cutting to $W_1 := \bigcap_{\kappa < 2k} \ker(L_\kappa) \le V^*$ adds at most $2k \le 2 t_4$ cuts, giving total codimension upper bound
$$\operatorname{codim}(W_1) \;\le\; (2 t_4^2 + t_4) + 2 t_4 \;=\; 2 t_4^2 + 3 t_4 \;\le\; 4 t_4^2 + 2 t_4.$$
(This $2 t_4^2 + 3 t_4$ bound improves $4 t_4^2 + 2 t_4$, though it is not claimed optimal; e.g., at $t_4 = 1$, $0$ cuts suffice vs. $5$.) Crucially, on $W_1$, every linear tail $L_\kappa$ vanishes, preventing cubic cross-terms $L_\kappa \cdot \mathrm{op}_a$ when multiplying operands.

### Step 3: Chronological Degree-4 Elimination (`deg4_bad_sum_eq_linear_on_W1` + strong induction)
We prove by strong induction on wire index $\mathrm{idx} \le N + m$: *every affine combination $c_0 + \sum_{j < \mathrm{idx}} \alpha_j w_j$ that has `IsDegLe 3` on $V^*$ equals on $W_1$ an affine combination of ONLY `IsDegLe 3` wires $< \mathrm{idx}$.*
1. Split the sum into `IsDegLe 3` wires and bad $G_4$ gates $p$ with $N + g_p < \mathrm{idx}$. The bad sum $\sum_p \alpha^{\text{bad}}_p \mathrm{op}_{2p} \mathrm{op}_{2p+1}$ has `IsDegLe 3` on $V^*$.
2. By the **Algebraic Bridge**, $\sum_p \alpha^{\text{bad}}_p B_{2p}|_{V^*} \wedge B_{2p+1}|_{V^*} = 0$ in $\Lambda^4(V^*)$.
3. Expanding in the basis $\{B_a|_{V^*} \mid a \in J\}$ gives $\sum_{a, b \in J} M_{a, b} (B_a|_{V^*} \wedge B_b|_{V^*}) = 0$, where $M_{a, b} := \sum_p \alpha^{\text{bad}}_p \lambda_{2p, a} \lambda_{2p+1, b}$.
4. Because $\operatorname{min\_rank}(\{B_a|_{V^*} \mid a \in J\}) \ge 2|J| + 2$, **Lemma L3** forces $M_{a, b} = M_{b, a}$.
5. Evaluating on $W_1$ (where every $L_\kappa = 0$), symmetric cross-terms cancel over $\mathbb{F}_2$ (`sum_symm_quad_zmod2`: $\sum_{a, b \in J} M_{a, b} y_a y_b = \sum_{a \in J} M_{a, a} y_a$), collapsing the entire degree-4 sum on $W_1$ to $c_{\text{bad}} + \sum_{a \in J} \eta_a \mathrm{op}_a$.
6. By chronological support of $\lambda$, every $a \in J$ with $\eta_a \ne 0$ belongs to a gate $g = \operatorname{gateOf}(a)$ strictly before $\mathrm{idx}$ ($N + g < \mathrm{idx}$), and $\mathrm{op}_a$ is an affine combination of wires $< N + g$ with `IsDegLe 2` (hence `IsDegLe 3`). Applying the induction hypothesis replaces every $\mathrm{op}_a$ on $W_1$ by `IsDegLe 3` wires $< N + g < \mathrm{idx}$. $\square$

### Step 4: Pure Degree-3 Rebuild & `Track23` Handoff
Using the elimination oracle on every non-$G_4$ gate's operands (and replacing every $G_4$ gate by $0 \cdot 0$) yields a pure degree-3 program $P' : \mathrm{MCProgram}\; N\; m$ on $W_1$ with $\operatorname{degQuotDimOn}(P', 2, W_1) \le \operatorname{degQuotDim}(P, 2)$ that reproduces every globally `IsDegLe 3` affine wire combination of $P$ (in particular every quadratic output $(A B)_{ij}$ of an $\mathrm{MM}_n$ circuit). Feeding $P'$ into `Track23.deg3_non_erasure_one_cut_peeling` ($W_2 \le W_1$, additional codim $\le d_2(P)$, separable span $\le 3150 m$) and `separable_polarForm_outputs_on_subspace_tensor_rank_le` yields:
$$R_{\mathbb{F}_2}\!\left(\mathrm{MM}_{n - \lfloor\sqrt{d_2(C) + 2 t_4^2 + 3 t_4}\rfloor}\right) \;\le\; 3150 \cdot \mathrm{mcSize}(C),$$
where $d_2(C) = \operatorname{degQuotDim}(C.\mathrm{program}, 2)$ counts **all wires modulo degree-$\le 2$ functions** (including quartic classes as well as cubic classes). Whenever $d_2(C) + 2 t_4^2 + 3 t_4 \le (1 - \varepsilon) n^2$ for fixed $\varepsilon > 0$ (`track35_unstructured_deg4_mm_linear_scale`), this yields linear-scale extraction $c = \Omega(n)$.

---

## Section 4. Degree-4 Gate Anatomy & Exact `4r² + 8r + 2` `polarForm` Wall (`B2.1`)

For $r \ge 1$, let $q_r(u) := \sum_{i=0}^{r-1} u_{2i} u_{2i+1}$ be the canonical Dickson-form symplectic bent quadratic on $\mathbb{F}_2^{2r}$ (cf. Carlet), and let $f_r(x_1, x_2) := q_r(x_1) q_r(x_2)$ (`disjointBentQuartic r`) be the **product of two disjoint bent quadratics** on $\mathbb{F}_2^{4r}$ (note $f_r$ itself is not bent).

1. **Exact Weight & Bias:** By induction on $r$, $\operatorname{walshZ2}(q_r) = 2^r$, so $\operatorname{wt}(q_r) = 2^{2r-1} - 2^{r-1}$. Splitting $\mathbb{F}_2^{4r} \simeq \mathbb{F}_2^{2r} \times \mathbb{F}_2^{2r}$ gives $\operatorname{wt}(f_r) = (2^{2r-1} - 2^{r-1})^2 < 2^{4r-2}$ and $2 \operatorname{walshZ2}(f_r) = 2^{4r} + 2^{3r+1} - 2^{2r} > 2^{4r}$.
2. **Exact 7-Block `polarForm` Decomposition (`4r² + 8r + 2`):** Letting $\pi : \mathrm{Fin}(2r) \to \mathrm{Fin}(2r)$ be the partner involution $2i \leftrightarrow 2i+1$, we have $\operatorname{polarForm}(q_r)(u, v) = \sum_{j=0}^{2r-1} u_j v_{\pi(j)}$. Expanding $f_r(x + y) + f_r(x) + f_r(y) + f_r(0)$ over $\mathbb{F}_2$ produces exactly $1 + 1 + 2r + 2r + 2r + 2r + 4r^2 = 4r^2 + 8r + 2$ separable terms:
   $$\begin{aligned}
   \operatorname{polarForm}(f_r)((x_1, x_2), (y_1, y_2))
   &= q_r(x_1)\,q_r(y_2) + q_r(x_2)\,q_r(y_1) \\
   &\quad + \sum_{k} \big(q_r(x_1) x_{2, k}\big)\,y_{2, \pi(k)} + \sum_{j} \big(q_r(x_2) x_{1, j}\big)\,y_{1, \pi(j)} \\
   &\quad + \sum_{j} x_{1, j}\,\big(q_r(y_2) y_{1, \pi(j)}\big) + \sum_{k} x_{2, k}\,\big(q_r(y_1) y_{2, \pi(k)}\big) \\
   &\quad + \sum_{j, k} (x_{1, j} x_{2, k})\,(y_{1, \pi(j)} y_{2, \pi(k)}).
   \end{aligned}$$
3. **Exact Lower Bound (`linearIndependent_quarticPolarG`, `linearIndependent_quarticPolarH`):** Evaluating any vanishing linear combination $\sum c_t G_t \equiv 0$ successively at the sparse weight-$\le 3$ test points $(e_j, 0)$, $(0, e_k)$, $(e_j, e_k)$, $(e_0 + e_1, 0)$, $(0, e_0 + e_1)$, $(e_0 + e_1, e_k)$, and $(e_j, e_0 + e_1)$ kills the 7 coefficient blocks in triangular order (blocks 5, 6 $\to$ block 7 $\to$ blocks 1, 2 $\to$ blocks 3, 4), proving linear independence of $\{G_t\}$. Because the right factors satisfy $H_t(y_1, y_2) = G_{\sigma(t)}(\pi(y_2), \pi(y_1))$ for an explicit involution $\sigma$ of the index type and the bijection $(y_1, y_2) \mapsto (\pi(y_2), \pi(y_1))$, $\{H_t\}$ is automatically linearly independent as well. By `separable_rank_ge_of_linearIndependent`, no separable representation has fewer than $4r^2 + 8r + 2$ terms. $\square$
