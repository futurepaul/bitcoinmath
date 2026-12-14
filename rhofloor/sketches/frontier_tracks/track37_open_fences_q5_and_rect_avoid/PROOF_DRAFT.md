# Track 37 Proof Draft — Open Fences #5 & #6: Universal Rectangular Avoidance (`minAvoidCodim(3, b, K) = b`), `𝔽_q` `W* + ℓ_4` & `𝔽₂` Karamata–Corrádi Hyperbolic Sheet Covers, and Upgraded `𝔽₄`-Sound `Res(⊕)`

This document presents the self-contained mathematical proofs formalized unconditionally in [`RhoFloor/Frontier/Track37Rect.lean`](../../../RhoFloor/Frontier/Track37Rect.lean) (Section 1: Front B) and [`RhoFloor/Frontier/Track37.lean`](../../../RhoFloor/Frontier/Track37.lean) (Sections 2–3: Front A & Front C).

---

## Section 1 (Front B) — Universal Rectangular Matrix-Product Avoidance `minAvoidCodim(m, b, K) ≥ b - m + 3` & Exact `minAvoidCodim(3, b, K) = b`

### 1.1 Setup and Statement
Let $K$ be **any** field (finite or infinite, arbitrary characteristic, including $\mathbb{F}_2$ and $\mathbb{F}_4$), and let $3 \le m < b$ with excess columns $d := b - m \ge 1$. Consider the bilinear matrix-product map
$$\Phi_{m, b} : K^{m \times b} \times K^{m \times b} \longrightarrow K^{m \times m}, \qquad \Phi_{m, b}(X, Y) = X Y^\top.$$
Define $\mathrm{minAvoidCodim}(m, b, K)$ as the minimum codimension $c$ of an affine sheet $z_0 + W \subseteq (K^{m \times b})^2$ ($\dim_K W = 2mb - c$) whose image misses at least one target matrix $T \in K^{m \times m}$.

**Theorem 1.1 (`matmul_surjective_of_codim_le_b_sub_m_add_2`).** *For every field $K$ and all $3 \le m < b$, every affine sheet $z_0 + W \subseteq (K^{m \times b})^2$ of codimension $\le b - m + 2$ maps surjectively onto $K^{m \times m}$ under $(X, Y) \mapsto X Y^\top$.*

**Corollary 1.2 (`matmul_m3_rect_exact_min_avoid_codim`, `matmul_35_exact_min_avoid_codim`).** *For every field $K$ and every $b \ge 4$,*
$$\mathrm{minAvoidCodim}(3, b, K) \;=\; b.$$
*In particular, $\mathrm{minAvoidCodim}(3, 5, K) = 5$ (closing Open Fence #5).*

*Proof of Corollary 1.2.* Lower bound: Theorem 1.1 at $m = 3$ rules out codimension $\le b - 3 + 2 = b - 1$. Upper bound: `Track20.matmul_rect_zero_row_avoiding_witness` pins row $0$ of $X$ to $0$ (codimension $b$), forcing row $0$ of $X Y^\top$ to be $0$ and avoiding any target with nonzero first row. $\square$

**Corollary 1.3 (`matmul_rect_sheet_cover_lb_m3`, `matmul_45_min_avoid_codim_bracket_4_5`, `matmul_67_min_avoid_codim_bracket_4_6`).**
- Over any finite field $\mathbb{F}_q$ and $3 \le m < b$, every avoiding affine sheet cover of $(\mathbb{F}_q^{m \times b})^2$ has cardinality $\ge q^{b - m + 3}$ (union bound over sheets of dimension $\le 2mb - (b - m + 3)$).
- Over every field $K$, $\mathrm{minAvoidCodim}(4, 5, K) \in [4, 5]$ (upper bound by zero-row witness) and $\mathrm{minAvoidCodim}(6, 7, K) \in [4, 6]$ (upper bound by Track 20's upper-triangular $s(s + 1) = 6$ witness with $s = 2$).

### 1.2 Proof Architecture of Theorem 1.1
The proof splits cleanly into square $\mathrm{GL}_m$ primitives, left/right slice reductions, and coupled rank-1 / Schur-complement elimination — with **zero** field-size or characteristic hypotheses.

#### Step 1: General-$m \ge 3$ $\mathrm{GL}_m$ Codim-1 Surjectivity (`matmul_mm_codim1_surjective`)
1. **$\mathrm{GL}_m$ hits every affine hyperplane (`glm_hits_codim1`):** Every nonzero linear functional $\ell(A) = \mathrm{tr}(P^\top A)$ on $K^{m \times m}$ ($m \ge 2$) takes every value in $K$ on $\mathrm{GL}_m(K)$: by Gaussian equivalence $P = U \mathrm{diag}(I_r, 0) V$ ($r \ge 1$), it suffices to hit every scalar $c \in K$ as $\sum_{i=1}^r A_{ii}$ for $A \in \mathrm{GL}_m(K)$, achieved explicitly by a cyclic permutation matrix modified in entry $(1, 1)$ (or diagonal shift when $r \ge 2$).
2. **Transvection-slope rigidity & characteristic-free companion unit (`trace_inv_add_trace_surjective_glm`):** For any $m \ge 3$, $A, B \in K^{m \times m}$ with $(A, B) \neq (0, 0)$, the map $G \mapsto \mathrm{tr}(A G^{-1} + B G)$ on $\mathrm{GL}_m(K)$ is surjective onto $K$:
   - If either $A$ or $B$ is zero, reduce immediately to `glm_hits_codim1` (using $G \mapsto G^{-1}$).
   - If $B$ is not a scalar multiple of $A^\top$ (or more generally if for some transvection $I + t E_{ij}$, the linear/reciprocal coefficients fail to cancel), varying $t \in K$ yields a non-constant affine or Möbius function whose denominator is never identically zero, hitting every $c \in K$ except possibly one pole value; for $m \ge 3$, the characteristic-free $m \times m$ companion unit
     $$C_0 \;=\; \begin{pmatrix} 0 & 1 & 0 & \cdots & 0 \\ 0 & 0 & 1 & \cdots & 0 \\ \vdots & & & \ddots & \vdots \\ 0 & 0 & 0 & \cdots & 1 \\ 1 & 1 & 0 & \cdots & 0 \end{pmatrix} \in \mathrm{GL}_m(K)$$
     (having $\det C_0 = \pm 1$, $\mathrm{tr}(C_0) = 0$, and $\mathrm{tr}(C_0^{-1}) = -1$ over **every** field $K$, including $\mathrm{char}\,K = 2$!) separates $\mathrm{tr}(C_0)$ from $\mathrm{tr}(C_0^{-1})$ and breaks every remaining scalar-locked residue class.
3. **Square codim-1 surjectivity (`matmul_mm_codim1_surjective`, `Track37Rect.lean:L701-L715`):** Given one linear constraint $\langle A, X \rangle + \langle B, Y \rangle = c$ (where $\langle M, N \rangle = \mathrm{matDot}(M, N) = \mathrm{tr}(M^\top N)$) on $(X, Y) \in (K^{m \times m})^2$ with $(A, B) \neq (0, 0)$ and target $T \in K^{m \times m}$:
   - **Case 1 ($A \neq 0$ or $(T B)^\top \neq 0$):** By Step 2 (`trace_inv_add_trace_surjective_glm`), pick $P \in \mathrm{GL}_m(K)$ with $\langle A, P \rangle + \langle (T B)^\top, P^{-1} \rangle = c$, and set $X = P$, $Y = (P^{-1} T)^\top$. Then $X Y^\top = P (P^{-1} T) = T$ and $\langle B, Y \rangle = \langle (T B)^\top, P^{-1} \rangle$, so $\langle A, X \rangle + \langle B, Y \rangle = c$.
   - **Case 2 ($A = 0$ and $(T B)^\top = 0$):** Then $B \neq 0$. By Step 1 (`glm_hits_codim1`), pick $P \in \mathrm{GL}_m(K)$ with $\langle B, P \rangle = c$, and set $Y = P$, $X = T (P^{-1})^\top$. Then $X Y^\top = T (P^{-1})^\top P^\top = T (P P^{-1})^\top = T$ and $\langle A, X \rangle + \langle B, Y \rangle = 0 + \langle B, P \rangle = c$.

#### Step 2: Left-Split & Right-Split Reduction (`matmul_surjective_from_left_split_m3`)
Let $D_Y = \{ Y \in K^{m \times b} : (0, Y) \in W \}$ and $D_X = \{ X \in K^{m \times b} : (X, 0) \in W \}$.
- If $\mathrm{codim}(W) \le d + 1$, delegate directly to `Track20.matmul_surjective_of_codim_le_b_sub_m_add_one`.
- Suppose $\mathrm{codim}(D_Y) \le d = b - m$ (the case $\mathrm{codim}(D_X) \le d$ follows symmetrically via $(X, Y) \mapsto (Y, X)$ and $T \mapsto T^\top$). Projecting $W$ onto its $X$-coordinate $W_X = \pi_1(W) \le K^{m \times b}$ gives $\mathrm{codim}(W_X) = \mathrm{codim}(W) - \mathrm{codim}(D_Y) \le d + 2$. By `full_row_rank_of_codim_le_b_sub_m_add_2`, any affine subspace $X_0 + W_X \subseteq K^{m \times b}$ of codimension $\le d + 2$ with $m \ge 3$ either yields a full-row-rank $X \in X_0 + W_X$ whose right-inverse $X_R$ and kernel complement $Z \in (\ker X)^\top$ absorb all $\le d$ constraints on the $Y$-fiber $Y_0 + D_Y$, or reduces to at most a codimension-1 constraint on an $m \times m$ square block, closed by Step 1.

#### Step 3: Coupled Case (`codim(D_X) ≥ d + 1` and `codim(D_Y) ≥ d + 1`, `matmul_case_rank_ge_d_add_1_U` & `matmul_case2_alpha`)
When both $\mathrm{codim}(D_X) \ge d + 1$ and $\mathrm{codim}(D_Y) \ge d + 1$ inside a codimension $d + 2$ sheet $W$:
- Express $W$ as the kernel of $d + 2$ linearly independent functionals $(U_r, V_r) \in (K^{m \times b})^2$ ($r = 0, \dots, d + 1$):
  $$\langle U_r, X \rangle + \langle V_r, Y \rangle = c_r.$$
- Evaluate the $U$-block (or symmetrically the $V$-block) on a linearly independent $d$-tuple $n = (n_0, \dots, n_{d-1})$ spanning a $d$-dimensional subspace $N \le K^b$:
  - **Rank $d + 2$ on $N$ (`matmul_case_rank_ge_d_add_1_U`, Case 1):** Extending $n$ to $P \in \mathrm{GL}_b(K)$ and setting $\tilde{Y} = [0 \mid I_m]$, $\tilde{X} = [X_{\text{free}} \mid T]$ solves all $d + 2$ linear constraints directly using the $d m \ge d + 2$ free coordinates of $X_{\text{free}}$.
  - **Rank $d + 1$ on $N$ (`matmul_case2_alpha`):** Row-reducing puts the first $d + 1$ constraints in full rank on $N$ and zeroes out the $N$-evaluation of $U'_{d+1}$. Using `exists_avoiding_d_subspace_rank_d_add_1` whenever $U'_{d+1} = 0$ ensures the $(d + 1)$-th constraint induces a **nonzero codimension-1** constraint on the complementary $(m, m)$ square block, solved directly by `matmul_mm_codim1_surjective`, after which the $d m$ free $N$-columns of $X$ absorb the first $d + 1$ constraints.
  - **Rank $\le d$ on every $N$ for both $U$ and $V$:** Pointwise rank-1 rigidity (`rank_one_rigidity_general`) forces all $U_r$ (and all $V_r$) into common 1-row families $u \otimes w_r^\top$ and $v \otimes z_r^\top$, where the constraints leave full surjectivity onto $K^{m \times m}$.
- Every subcase produces $w \in W$ with $(z_0 + w)_1 (z_0 + w)_2^\top = T$, completing Theorem 1.1 unconditionally over every field $K$. $\square$

---

## Section 2 (Front A) — Odd-$b$ Hyperbolic Zero-Fiber & Full-Cube Covers Over $\mathbb{F}_q$ and $\mathbb{F}_2$

### 2.1 Universal $\mathbb{F}_q$ ($q \ge 3$) $Q_5$ Concentration-Subspace $W^* + \ell_4$ Obstruction

Let $K = \mathbb{F}_q$ ($q \ge 3$), $V = K^5 \times K^5$, and $Q_5(x, y) = \sum_{i=0}^4 x_i y_i$. By Track 20's affine-to-linear lift (`hyperbolic_affine_sheet_lifts_to_linear`, valid for all $q \ge 3$) and maximal linear extension, any original affine cover $I$ of $Q_5^{-1}(0)$ of size $|I|$ yields a deduplicated family $S$ of $M := |S| \le |I|$ maximal ($5$-dimensional) totally singular linear subspaces covering $Q_5^{-1}(0)$. Thus proving $M \ge M_0 + 1$ for every deduplicated maximal linear cover $S$ immediately yields $|I| \ge M \ge M_0 + 1$ for every original affine cover $I$. Set $c := M - q^4$.

**Theorem 2.1 (`hyperbolic_b5_fq_wstar_obstruction`, `Track37.lean:L671`).** *Let $S$ be a deduplicated family of 5-dimensional totally singular linear subspaces covering $Q_5^{-1}(0)$ with $M = |S|$, $c = M - q^4 \ge 2$, and suppose the concentration trigger holds:*
$$2\bigl((c - 1)^2 (q^5 - 1) + (c - 1)(q^4 - 1)\bigr) \;<\; M(M - 2)(q - 1).$$
*Then the exported Lean theorem proves the existence of integers $g', \ell', \ell_4 \in \mathbb{N}$ with $g' + \ell' = M$, $\ell_4 \le \ell'$, and:*
$$(q - 1)\,\ell'(\ell' - 1) \;\le\; (c - 1)\bigl(\ell'(q^2 - 1) + \ell_4 (q^4 - q^2)\bigr), \tag{I1}$$
$$(q - 1)\bigl(g'(g' - 1) + \ell'(\ell' - 1)\bigr) + \ell_4(\ell_4 - 1)(q^3 - q) \;\le\; c(c - 1)(q^5 - 1). \tag{I2}$$

*(Scope note: the geometric extraction of the 5-dimensional concentration subspace $W^*$ with $m(p) = c$ on $W^* \setminus \{0\}$ and $m(p) = 1$ outside $W^*$ is proved internally in the private helper `fq_q5_extract_wstar`; the public theorem `hyperbolic_b5_fq_wstar_obstruction` exports the numerical incidence inequalities (I1)–(I2) directly.)*

*Proof sketch.*
- **Extracting $W^*$ (`fq_q5_extract_wstar`):** Every pair of distinct sheets $U_1, U_2 \in S$ in the same hyperbolic family intersects in odd dimension $\ge 1$, contributing $\ge q - 1$ nonzero points, giving $\sum_{p \neq 0} m(p)(m(p) - 1) \ge \frac{1}{2} M(M - 2)(q - 1)$. Since $|Q_5^{-1}(0) \setminus \{0\}| = q^4(q^5 + q - 1) - 1 = (q^4 + 1)(q^5 - 1)$, the exact total excess over nonzero points is
  $$\sum_{p \in Q_5^{-1}(0) \setminus \{0\}} (m(p) - 1) \;=\; (M - q^4 - 1)(q^5 - 1) \;=\; (c - 1)(q^5 - 1).$$
  Under the concentration trigger, if the high-multiplicity locus did not contain a 5-dim totally singular subspace, bounding $m(p)$ off a maximal totally singular subspace forces $\sum_{p \neq 0} m(p)(m(p) - 1) \le (c - 1)^2 (q^5 - 1) + (c - 1)(q^4 - 1)$, contradicting the parity lower bound $\frac{1}{2} M(M - 2)(q - 1)$. Moreover, every pairwise intersection $U_1 \cap U_2$ ($U_1 \neq U_2$) lies inside $W^*$ (`hinter_in_Wstar`), since any $m(p) \ge 2$ outside $W^*$ would drop the excess inside $W^*$ below the trigger threshold.
- **Deriving (I1) & (I2):**
  - Since every $U \in L'$ has even $\dim(U \cap W^*) \in \{0, 2, 4\}$ (note $W^* \notin S$, else $\dim(U \cap W^*) \le 4$ for all $U \neq W^*$ and $c - 1$ remaining sheets, handled directly), counting incidences $(p, U) \in (W^* \setminus \{0\}) \times L'$ and ordered pairs $(U_1, U_2)$ in $L'$ (each sharing $\ge q - 1$ points in $W^* \setminus \{0\}$ by hyperbolic parity + $U_1 \cap U_2 \subseteq W^*$), we get
    $$(q - 1)\ell'(\ell' - 1) \;\le\; \sum_{p \in W^* \setminus \{0\}} m_{L'}(p)(m_{L'}(p) - 1) \;\le\; (c - 1) \sum_{U \in L'} |U \cap W^* \setminus \{0\}| \;\le\; (c - 1)\bigl(\ell'(q^2 - 1) + \ell_4 (q^4 - q^2)\bigr),$$
    which is (I1).
  - For (I2), any two distinct $U_1, U_2 \in L_4$ have $\dim(U_1 \cap W^*) = \dim(U_2 \cap W^*) = 4$ inside the 5-dim space $W^*$, forcing $\dim(U_1 \cap U_2 \cap W^*) \ge 4 + 4 - 5 = 3$, so they share $\ge q^3 - 1 = (q - 1) + (q^3 - q)$ nonzero points of $W^* \setminus \{0\}$! Summing over all same-parity ordered pairs in $G'$ and $L'$ yields (I2) against $\sum_{p \in W^* \setminus \{0\}} m(p)(m(p) - 1) = c(c - 1)(q^5 - 1)$. $\square$

**Algebraic Elimination (`fq_q5_wstar_disc_contra`):**
For any integer tangent pivot $a \ge 1$, the convex tangent identity $\ell_4(\ell_4 - 1) - \bigl((2a - 1)\ell_4 - a^2\bigr) = (\ell_4 - a)^2 \ge 0$ holds unconditionally for ALL $\ell_4 \in \mathbb{Z}$. Substituting $\ell_4(\ell_4 - 1) \ge (2a - 1)\ell_4 - a^2$ into (I2), multiplying by $\mathrm{den} := (c - 1)(q^4 - q^2) > 0$, eliminating $\mathrm{den} \cdot \ell_4$ linearly via (I1), and substituting $g' = M - \ell'$ yields a **single** convex quadratic $A (\ell')^2 + B \ell' + C \le 0$ holding for ALL $\ell' \in \mathbb{Z}$ (zero case split!), where:
$$t_1 = \mathrm{den}(q - 1),\quad t_2 = (q^3 - q)(2a - 1),\quad A = 2 t_1 + t_2 (q - 1) > 0,$$
$$B = -2 M t_1 - t_2\bigl((q - 1) + (c - 1)(q^2 - 1)\bigr),\quad C = t_1 M(M - 1) - \mathrm{den}(q^3 - q) a^2 - \mathrm{den}\,c(c - 1)(q^5 - 1).$$
Whenever $A > 0$ and $B^2 < 4 A C$, we obtain $0 \ge 4A(A(\ell')^2 + B\ell' + C) = (2A\ell' + B)^2 + (4AC - B^2) > 0$, contradiction! Combined with Track 31's convex quadratic ruling out $q^4 + 1 \le |S| \le M - 1$, four explicit integer tangent-pivot certificates prove:
- **$q = 4, M = 267, a = 9$:** `hyperbolic_b5_f4_cover_ge_268` ($|I| \ge 268$, narrowing $[267, 274] \to [268, 274]$),
- **$q = 5, M = 642, a = 19$:** `hyperbolic_b5_f5_cover_ge_643` ($|I| \ge 643$, narrowing $[642, 653] \to [643, 653]$),
- **$q = 9, M = 6616, a = 130$:** `hyperbolic_b5_f9_cover_ge_6617` ($|I| \ge 6617$, up from Track 31's $6616$),
- **$q = 13, M = 28677, a = 100$:** `hyperbolic_b5_f13_cover_ge_28678` ($|I| \ge 28678$, up from Track 31's $28677$).

*(Honest rim note: at $q = 3, M = 88$, the $W^* + \ell_4$ inequalities still admit integer solutions, so $\mathbb{F}_3\ Q_5 \in [88, 91]$ remains open.)*

---

### 2.2 $\mathbb{F}_2$ Affine Maximal Extension, Corrádi Engine, & Super-Constant Growth $2^{2k} < 10 s^3$

Over $\mathbb{F}_2$, affine-to-linear lifting fails, so every sheet $z_\alpha + W_\alpha \subseteq Q_b^{-1}(0)$ must be analyzed genuinely affinely.

1. **Universal $\mathbb{F}_2$ Maximal Extension (`hyperbolic_f2_affine_sheet_extends_to_dim_b`):**
   Given $z + W \subseteq Q_b^{-1}(0)$, we have $Q_b(z) = 0$, so $\mathrm{span}\{z\}$ extends to a $b$-dim totally singular linear subspace $W_{\mathrm{ref}} \ni z$. Constructing a hyperbolic-symplectic basis $(e_i, f'_j)$ around $W_{\mathrm{ref}}$ yields a linear automorphism $\Phi : V \xrightarrow{\sim} V$ satisfying $Q_b(z + \Phi(w)) = Q_b(w)$ for all $w \in V$ (`exists_shift_equiv_f2`). Extending $\Phi^{-1}(W)$ to a $b$-dim totally singular subspace $W_2$ and mapping back via $W' = \Phi(W_2)$ gives $W \le W'$, $\dim W' = b$, and $z + W' \subseteq Q_b^{-1}(0)$.
2. **Canonical Dim-$b$ Odd-Cover Invariants (`f2_odd_cover_core`):**
   For $b = 2k + 1$, $K_2 = 2^{2k}$, $n = |I|$, $s = n - K_2 \ge 1$, and $F_0 = Q_b^{-1}(0)$ ($|F_0| = K_2 (2 K_2 + 1)$), extending all sheets to dim $b$ yields:
   - Total excess: $\sum_{p \in F_0} (m(p) - 1) = (2s - 1) K_2$.
   - Pairwise codegree cap: for all distinct $p \neq q \in F_0$, $|\{\alpha \in I : p, q \in z_\alpha + W_\alpha\}| \le s$ (since $q - p \neq 0$ lies in $W_\alpha$, bounded by Track 31's directional ceiling $K_2 + c(v) \le n$).
   - Shift-parity $\phi$-weight lower bound: defining
     $$\phi(m) \;:=\; \frac{3 m^2 - 2 m - (m \bmod 2)}{2} \;=\; \max_{g + \ell = m}\bigl(g(g - 1) + \ell(\ell - 1) + 4 g \ell\bigr),$$
     every ordered pair of distinct sheets contributes $\ge 2$ weighted incidences (weight $1$ if same-parity intersection $\dim \ge 1$, weight $2$ if opposite-parity intersection $\dim \ge 0$), yielding
     $$2 n (n - 1) \;\le\; \sum_{p \in F_0} \phi(m(p)).$$
   - Single-point even-pair upper bound: letting $\mathrm{ep}(M) = \binom{\lfloor M/2 \rfloor}{2} + \binom{\lceil M/2 \rceil}{2}$ (so $4\,\mathrm{ep}(M) \ge M(M - 2)$), counting same-parity pairs through $p_0$ that must meet again at some $q \neq p_0$ (at most $s$ sheets per $q$) yields
     $$2\,\mathrm{ep}(m(p_0)) \;\le\; s\bigl((2s - 1) K_2 - (m(p_0) - 1)\bigr).$$
3. **Corrádi Incidence Inequalities (`corradi_subset_bounds`):**
   For any $H \subseteq F_0$ of size $h$ with multiplicity sum $S_H = \sum_{p \in H} m(p)$ and pairwise codegree $\le s$, let $d_\alpha = |H \cap (z_\alpha + W_\alpha)|$. Then $\sum_\alpha d_\alpha = S_H$ and $\sum_\alpha d_\alpha(d_\alpha - 1) \le s h (h - 1)$:
   - **Quadratic Corrádi (Cauchy–Schwarz):** $S_H^2 \le n \sum_\alpha d_\alpha^2 = n \sum_\alpha d_\alpha(d_\alpha - 1) + n S_H$, so
     $$S_H^2 - n S_H \;\le\; s n h (h - 1).$$
   - **Linear Corrádi:** Since $2(d - 1) \le d(d - 1)$ for every integer $d \ge 0$, summing over $\alpha \in I$ gives
     $$2(S_H - n) \;\le\; s h (h - 1).$$
4. **Super-Constant All-Affine Bound (`ip_f2_odd_affine_cover_cube_lb`, `Track37.lean:L2179-L2278`):**
   Let $t = 2^k$ ($K_2 = t^2$) and suppose $10 s^3 \le t^2$ (with $s \ge 3$ from Track 31).
   - From $4\,\mathrm{ep}(m) \ge m(m - 2)$ and $2\,\mathrm{ep}(m) \le s(2s - 1) t^2$, every point satisfies $m(p) \le 2 s t$.
   - Split $F_0 = H \sqcup L$ at the exact threshold **`B := ⌊√(2 s n)⌋`** (`B² ≤ 2 s n ≤ (B + 1)²`), where $H = \{ p \in F_0 : m(p) \ge B + 1 \}$ and $L = \{ p \in F_0 : m(p) \le B \}$:
     - **Heavy points $H$ (`corradi_heavy_sum_le`):** Since $(B + 1)|H| \le S_H$ and $2 s n \le (B + 1)^2$, Quadratic Corrádi $S_H^2 - n S_H \le s n |H|(|H| - 1) \le \frac{1}{2} S_H^2$ yields **`S_H = ∑_{p ∈ H} m(p) ≤ 2 n`**. Since $2 \phi(m) \le 3 m^2 \le 6 s t \cdot m$, summing over $H$ gives
       $$\sum_{p \in H} 2 \phi(m(p)) \;\le\; 6 s t \cdot S_H \;\le\; 12 s t n.$$
     - **Light points $L$:** For every integer $1 \le m \le B$, we have the sharp bound **`2 φ(m) = 3 m² - 2 m - (m mod 2) ≤ (3 B + 2)(m - 1)`** (trivial at $m = 1$, and for $2 \le m \le B$, $(3B + 2)(m - 1) - (3m^2 - 2m) = 3(B - m)(m - 1) + (m - 2) \ge 0$, tight at $m = B = 2$ where $8 = 8$). Summing over $L$ gives
       $$\sum_{p \in L} 2 \phi(m(p)) \;\le\; (3 B + 2) \sum_{p \in F_0} (m(p) - 1) \;=\; (3 B + 2)(2 s - 1) K_2.$$
   - Combining both parts against $4 n (n - 1) \le \sum_{p \in F_0} 2 \phi(m(p))$ yields
     $$4 n (n - 1) \;\le\; 12 s t n + (3 B + 2)(2 s - 1) K_2,$$
     which contradicts $B^2 \le 2 s n$ and $10 s^3 \le t^2$ (`f2_cube_lb_arith_contra` / `f2_cube_lb_poly_contra`), proving unconditionally for all $k \ge 2$:
     $$2^{2k} \;<\; 10\bigl(|I| - 2^{2k}\bigr)^3.$$

### 2.3 Pure-$\mathbb{Z}$ Discrete Karamata–Corrádi Upgrades at $b = 7$ and $b = 9$

Define the forward difference $\Delta\phi(m) := \phi(m + 1) - \phi(m) = 3m + (m \bmod 2)$, which is **non-decreasing** in $m \in \mathbb{N}$. Consequently, for all $x, u \in \mathbb{N}$:
$$\Delta\phi(x) \cdot (u - x) \;\le\; \phi(u) - \phi(x) \quad\text{in }\mathbb{Z}.$$
Sorting $x_0 \ge x_1 \ge \dots \ge x_{N-1} \ge 1$ in non-increasing order, pure-$\mathbb{Z}$ Abel summation (`karamata_phiW_le`, `karamata_list_contra`) proves that for ANY list $u = [u_0, \dots, u_{L-1}]$ (padded with $1$'s to length $N$) satisfying $\sum (u_i - 1) = D = \sum (x_i - 1)$ and prefix domination $\sum_{i \le k} x_i \le \sum_{i \le k} u_i$ for all $k < L - 1$:
$$\sum_{i=0}^{N-1} \phi(x_i) \;\le\; \sum_{j=0}^{L-1} \phi(u_j).$$
*(At $k \ge L - 1$, prefix domination holds automatically because $\sum_{i \le k} (x_i - 1) \le D = \sum_{j=0}^{L-1} (u_j - 1)$.)*

- **$b = 7, n = 67$ (`ip_f2_b7_affine_cover_ge_68`, $s = 3, D = 320, 2n(n - 1) = 8844$):**
  - Single-point ceiling: $2\,\mathrm{ep}(42) = 840 > 837 = 3(320 - 41) \implies x_i \le 41$.
  - **Case 1 ($x_0 + x_1 \le 63$):** Every prefix $k \in [2, 21]$ of
    $$u_7 \;=\; [41, 22, 18] + [14]^{12} + [13]^7 + [3]$$
    violates Quadratic or Linear Corrádi at $B + 1$, while $\sum \phi(u_7) = 8702 < 8844$. Contradiction!
  - **Case 2 ($x_0 + x_1 \ge 64$):** Linear Corrádi at $h = 2, 3$ forces $x_0 + x_1 \le 70$ and $x_0 + x_1 + x_2 \le 76 \implies x_2 \le 12$. Direct convexity (`pair_phiW_le_3712`) gives $\phi(x_0) + \phi(x_1) \le \phi(41) + \phi(29) = 3712$, while $11\,\phi(m) \le 204(m - 1)$ for all $1 \le m \le 12$ gives $11 \sum_{i \ge 2} \phi(x_i) \le 204 \cdot (320 - 62) = 52632$, so $11 \sum \phi(x_i) \le 11 \cdot 3712 + 52632 = 93464 < 97284 = 11 \cdot 8844$. Contradiction!
  - Hence $|I| \ge 68$, and lifting to the full 14-bit cube via `ip_f2_full_cube_cover_ge_of_zero_fiber` ($+ (2^7 - 1) = +127$ sheets for $Q_7^{-1}(1)$) gives $|I_{\text{cube}}| \ge 195$ (`ip_f2_b7_full_cube_cover_ge_195`).
- **$b = 9, n = 259, 260$ (`ip_f2_b9_affine_cover_ge_261`):**
  - **$n = 259$ ($s = 3, D = 1280, 2n(n - 1) = 133644$):** Single-point ceiling $x_i \le 132$, majorizer $u_{259} = [132, 132] + [26]^{32} + [25]^9 + [3]$ has $\sum \phi(u_{259}) = 91842 < 133644$ and violates Corrádi at every prefix $k \in [1, 42]$.
  - **$n = 260$ ($s = 4, D = 1792, 2n(n - 1) = 134680$):** Single-point ceiling $x_i \le 134$, majorizer $u_{260} = [134, 133] + [31]^{30} + [30]^{21} + [19]$ has $\sum \phi(u_{260}) = 123742 < 134680$ and violates Corrádi at every prefix $k \in [1, 52]$.
  - Hence $|I| \ge 261$, lifting the full 18-bit cube to $|I_{\text{cube}}| \ge 772$ (`ip_f2_b9_full_cube_cover_ge_772`).

### 2.4 $Q_5$ Hypothetical 19-Sheet Multiplicity Window & $Q_3$ Non-Linear 6-Sheet `[WALL]`

- **`ip_f2_b5_affine19_mult_window` (`Track37.lean:L2960`):**
  1. **Unconditional upper ceiling (`≤ 18`, before extension):** If any point $p \in Q_5^{-1}(0)$ lay in all $19$ affine sheets, shifting by the automorphism $\Phi$ with $Q_5(p + \Phi(w)) = Q_5(w)$ maps all $19$ sheets to linear subspaces covering $Q_5^{-1}(0)$, contradicting `Track31.ip_f2_b5_linear_cover_exact_20`. Hence $\max_p m(p) \le 18$.
  2. **Lower ceiling for dimension-5 covers (`≥ 6`, requiring $\forall \alpha \in I,\, \dim W_\alpha = 5$):** Assuming every sheet has dimension $5$ (which any affine cover can be extended to via `hyperbolic_f2_affine_sheet_extends_to_dim_b`), if every point satisfied $m(p) \le 5$, then $\phi(m) \le 8(m - 1)$ for all $m \in \{1, 2, 3, 4, 5\}$ implies $684 = 2 \cdot 19 \cdot 18 \le \sum \phi(m(p)) \le 8 \cdot 80 = 640$, contradiction. Hence $\max_p m(p) \ge 6$.
- **`q3_f2_nonlinear_cover_6_wall` (`[WALL]`, `Track37.lean:L3091`):**
  In $V = \mathbb{F}_2^3 \times \mathbb{F}_2^3$, we exhibit 6 explicit maximal 3-dim affine sheets $z_i + W_i \subseteq Q_3^{-1}(0)$ (with $W_i = \ker(\text{polar against } B_{i,0}, B_{i,1}, B_{i,2})$). The exported Lean theorem verifies via kernel `decide` that:
  - all 6 sheets have $\dim W_i = 3$ and lie inside $Q_3^{-1}(0)$;
  - all points of $Q_3^{-1}(0)$ are covered; and
  - every point of $Q_3^{-1}(0)$ has multiplicity $m(p) \le 3 < 6$ (no common point).
  Independent exhaustive enumeration on the exact same 6 sheets in `verify_track37.py` further confirms the exact multiplicity histogram $\{1: 30,\, 3: 6\}$ and tight $\phi$-weight $\sum_{p \in Q_3^{-1}(0)} \phi(m(p)) = 6 \cdot \phi(3) = 60 = 2 \cdot 6 \cdot 5$ (not exported as separate Lean conjuncts). This proves that $\phi$-tightness alone cannot force a single common point for affine covers over $\mathbb{F}_2$.

---

## Section 3 (Front C) — Wiring Fronts A & B into Non-Vacuous $\mathbb{F}_4$-Sound $\mathrm{Res}(\oplus)$

1. **`res_xor_f4_tblock_q5_seam_cover_ge_268`:** Plugging `hyperbolic_b5_f4_cover_ge_268` ($L = 268$) into `Track31.hyperbolic_prod_cover_lb_general` over $K = \mathbb{F}_4$ ($4^{5-1} + 1 = 257$) upgrades first-capture fiber-confined $t$-block $Q_5$ seam steps from $267 \cdot 257^{t - 1}$ to **$\ge 268 \cdot 257^{t - 1}$**, paired explicitly with `Track31.exists_satisfiable_confined_tblock_seam_refutation` at $b = 5$ ($n = 20t + 1$) certifying 100% non-vacuity.
2. **`res_xor_f4_rect_matmul_m3_upgraded_width_and_count`:** For every $3 \le m < b$:
   - Every $\mathbb{F}_4$-sound input clause $C$ for `rectMatmulUnsatPoly` with `(sheet F4 C).Nonempty` avoids the $\mathbb{F}_4$-variety fiber $T_0 = \omega E_{0,0}$. By `matmul_surjective_of_codim_le_b_sub_m_add_2`, its $\mathbb{F}_4$-codimension (and hence literal width `C.length`) is **$\ge b - m + 3$**.
   - By base-change codimension invariance (`Track31.sheet_eq_affine_and_codim_invariance`) and Boolean-cube covering (`Track31.refutation_inputClauses_cover_bool`), every `GhostRefutation` contains **$\ge 2^{b - m + 3}$** input-clause line indices (from avoiding codimension alone).
   - Every $\mathbb{F}_4$-domain cover by clauses avoiding clause-dependent targets $T_\alpha$ has cardinality **$\ge 4^{b - m + 3}$** via `matmul_rect_sheet_cover_lb_m3`.
3. **Specializations (`res_xor_f4_matmul_m3_exact_threshold`, `res_xor_f4_matmul_35_exact_lb`, `res_xor_f4_matmul_45_upgraded_lb`):**
   - $m = 3, b \ge 4$: exact avoiding codimension $= b$ paired with lower bounds on width $\ge b$ (for nonempty $\mathbb{F}_4$-sheet), $\ge 2^b$ Boolean input-line indices, and $\ge 4^b$ $\mathbb{F}_4$-domain avoiding covers.
   - $(3, 5)$: lower bounds **`5 / 32 / 1024`** (was `4 / 16 / 256`, derived from exact $\mathrm{minAvoidCodim}(3, 5, \mathbb{F}_4) = 5$).
   - $(4, 5)$: upgraded lower bounds **`4 / 16 / 256`** (was `3 / 8 / 64`).
   *(Lower bounds only; matching upper-bound sheet covers or $\mathrm{Res}(\oplus)$ refutations are not claimed in Track 37.)*
