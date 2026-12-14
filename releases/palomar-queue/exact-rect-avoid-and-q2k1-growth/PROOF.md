# Mathematical Proof Exposition & 25-Theorem Concordance (`exact-rect-avoid-and-q2k1-growth`)

This document presents the self-contained mathematical proofs formalized unconditionally in Lean 4.36.0 over pure Mathlib4 v4.36.0 across:
- [`RectAvoidAndHyperbolicGrowth/ExactRectAvoid.lean`](./RectAvoidAndHyperbolicGrowth/ExactRectAvoid.lean) (Section 1: Front B — Universal Rectangular Matrix-Product Avoidance, `6` headline theorems),
- [`RectAvoidAndHyperbolicGrowth/FqQ5WStar.lean`](./RectAvoidAndHyperbolicGrowth/FqQ5WStar.lean) (Section 2.1: Front A — Universal $\mathbb{F}_q$ $Q_5$ Concentration-Subspace $W^* + \ell_4$ Obstruction & Finite-Field Jumps, `5` headline theorems),
- [`RectAvoidAndHyperbolicGrowth/F2OddGrowthAndKaramata.lean`](./RectAvoidAndHyperbolicGrowth/F2OddGrowthAndKaramata.lean) (Sections 2.2–2.4: Front A — $\mathbb{F}_2$ Affine Extension, Corrádi Incidence Engine, Super-Constant Odd-$b$ Growth, Karamata–Corrádi Upgrades at $Q_7$ & $Q_9$, $Q_5$ 19-Sheet Window, & $Q_3$ Non-Linear Wall, `9` headline theorems), and
- [`RectAvoidAndHyperbolicGrowth/F4ResXorUpgrades.lean`](./RectAvoidAndHyperbolicGrowth/F4ResXorUpgrades.lean) (Section 3: Front C — Upgraded Non-Vacuous $\mathbb{F}_4$-Sound $\mathrm{Res}(\oplus)$ Seam Conservation & Rectangular Lower Bounds, `5` headline theorems),

all exported under exact `Challenge.lean` signatures in [`Solution.lean`](./Solution.lean) (`25` headline theorems total).

---

## Section 1 (Front B) — Universal Rectangular Matrix-Product Avoidance $\mathrm{minAvoidCodim}(m, b, K) \ge b - m + 3$ & Exact $\mathrm{minAvoidCodim}(3, b, K) = b$

### 1.1 Setup and Statements
Let $K$ be **any** field (finite or infinite, arbitrary characteristic, including $\mathbb{F}_2$ and $\mathbb{F}_4$), and let $3 \le m < b$ with excess columns $d := b - m \ge 1$. Consider the bilinear matrix-product map
$$\Phi_{m, b} : K^{m \times b} \times K^{m \times b} \longrightarrow K^{m \times m}, \qquad \Phi_{m, b}(X, Y) = X Y^\top.$$
Define $\mathrm{minAvoidCodim}(m, b, K)$ as the minimum codimension $c$ of an affine sheet $z_0 + W \subseteq (K^{m \times b})^2$ ($\dim_K W = 2mb - c$) whose image misses at least one target matrix $T \in K^{m \times m}$.

**Theorem 1.1 (`matmul_surjective_of_codim_le_b_sub_m_add_2`).** *For every field $K$ and all $3 \le m < b$, every affine sheet $z_0 + W \subseteq (K^{m \times b})^2$ of codimension $\le b - m + 2$ ($\dim_K W \ge 2mb - (b - m + 2)$) maps surjectively onto $K^{m \times m}$ under $(X, Y) \mapsto X Y^\top$.*

**Corollary 1.2 (`matmul_m3_rect_exact_min_avoid_codim`, `matmul_35_exact_min_avoid_codim`).** *For every field $K$ and every $b \ge 4$, the avoiding codimension is exact:*
$$\mathrm{minAvoidCodim}(3, b, K) \;=\; b.$$
*In particular, $\mathrm{minAvoidCodim}(3, 5, K) = 5$ over every field $K$.*

*Proof of Corollary 1.2.* Lower bound: Theorem 1.1 at $m = 3$ rules out codimension $\le b - 3 + 2 = b - 1$. Upper bound: `Proofs.matmul_rect_zero_row_avoiding_witness` (in `Track20Rect.lean`) pins row $0$ of $X$ to $0$ (codimension $b$), forcing row $0$ of $X Y^\top$ to be $0$ and avoiding any target with nonzero first row. $\square$

**Corollary 1.3 (`matmul_rect_sheet_cover_lb_m3`, `matmul_45_min_avoid_codim_bracket_4_5`, `matmul_67_min_avoid_codim_bracket_4_6`).**
- Over any finite field $\mathbb{F}_q$ and $3 \le m < b$, every affine sheet cover of $(\mathbb{F}_q^{m \times b})^2$ whose sheets each avoid at least one target matrix $T_\alpha \in \mathbb{F}_q^{m \times m}$ satisfies the lower bound $|I| \ge q^{b - m + 3}$ (union bound over sheets of dimension $\le 2mb - (b - m + 3)$; at $m = 3$ this yields the lower bound $|I| \ge q^b$, with no matching upper-bound sheet-cover construction claimed here).
- Over every field $K$, $\mathrm{minAvoidCodim}(4, 5, K) \in [4, 5]$ (upper bound by the zero-row witness) and $\mathrm{minAvoidCodim}(6, 7, K) \in [4, 6]$ (upper bound by the upper-triangular $s(s + 1) = 6$ witness in `Track20Rect.lean` at $s = 2$).

### 1.2 Proof Architecture of Theorem 1.1
The proof splits cleanly into square $\mathrm{GL}_m$ primitives, left/right slice reductions, and coupled rank-1 / Schur-complement elimination — with **zero** field-size or characteristic hypotheses.

#### Step 1: General-$m \ge 3$ $\mathrm{GL}_m$ Codim-1 Surjectivity (`matmul_mm_codim1_surjective`)
1. **$\mathrm{GL}_m$ hits every affine hyperplane (`glm_hits_codim1`):** Every nonzero linear functional $\ell(A) = \mathrm{tr}(P^\top A)$ on $K^{m \times m}$ ($m \ge 2$) takes every value in $K$ on $\mathrm{GL}_m(K)$: by Gaussian equivalence $P = U\,\mathrm{diag}(I_r, 0)\,V$ ($r \ge 1$), it suffices to hit every scalar $c \in K$ as $\sum_{i=1}^r A_{ii}$ for $A \in \mathrm{GL}_m(K)$, achieved explicitly by a cyclic permutation matrix modified in entry $(1, 1)$ (or diagonal shift when $r \ge 2$).
2. **Transvection-slope rigidity & $3 \times 3$ companion block (`trace_inv_add_trace_surjective_glm`, `ExactRectAvoid.lean:521–699`):** For any $m \ge 3$ and $A, B \in K^{m \times m}$ with $(A, B) \neq (0, 0)$, the map $P \mapsto \langle A, P \rangle + \langle B, P^{-1} \rangle$ on $\mathrm{GL}_m(K)$ is surjective onto $K$:
   - For any $P_0 \in \mathrm{GL}_m(K)$ and $i \neq j$, right-multiplying by the transvection $T_{ij}(t) = I + t E_{ij}$ (whose inverse is $T_{ij}(t)^{-1} = I - t E_{ij}$) makes $t \mapsto \langle A, P_0 T_{ij}(t) \rangle + \langle B, T_{ij}(t)^{-1} P_0^{-1} \rangle$ an exact **affine linear function of $t$** with slope $\mathrm{slope}(P_0, i, j) = (A^\top P_0 - P_0^{-1} B^\top)_{j, i}$ (zero poles). Whenever $\mathrm{slope}(P_0, i, j) \neq 0$ for some $(P_0, i, j)$ ($i \neq j$), solving linearly for $t \in K$ hits every target $c \in K$ immediately.
   - In the remaining zero-slope case ($\mathrm{slope}(P_0, i, j) = 0$ for all $P_0 \in \mathrm{GL}_m(K)$ and all $i \neq j$), testing $P_0 = I$ and $P_0 = I + E_{ab}$ (using $m \ge 3$ to pick a third index) forces $A = \lambda I_m$ and $B = -\lambda I_m$ for a scalar $\lambda \in K$. Taking the characteristic-free $3 \times 3$ companion block
     $$C_0 \;=\; \begin{pmatrix} 0 & 1 & 0 \\ 0 & 0 & 1 \\ 1 & 1 & 0 \end{pmatrix}, \qquad C_0^{-1} \;=\; \begin{pmatrix} -1 & 0 & 1 \\ 1 & 0 & 0 \\ 0 & 1 & 0 \end{pmatrix}$$
     extended by the identity $I_{m - 3}$ to $P_0 = \mathrm{diag}(C_0, I_{m - 3}) \in \mathrm{GL}_m(K)$ and evaluating the off-diagonal zero-slope condition at $(i, j) = (1, 0)$ gives $\lambda (P_0)_{0, 1} + \lambda (P_0^{-1})_{0, 1} = \lambda \cdot 1 + \lambda \cdot 0 = \lambda = 0$, contradicting $(A, B) \neq (0, 0)$.
3. **Square codim-1 surjectivity (`matmul_mm_codim1_surjective`, `ExactRectAvoid.lean`):** Given one linear constraint $\langle A, X \rangle + \langle B, Y \rangle = c$ (where $\langle M, N \rangle = \mathrm{matDot}(M, N) = \mathrm{tr}(M^\top N)$) on $(X, Y) \in (K^{m \times m})^2$ with $(A, B) \neq (0, 0)$ and target $T \in K^{m \times m}$:
   - **Case 1 ($A \neq 0$ or $(T B)^\top \neq 0$):** By Step 2 (`trace_inv_add_trace_surjective_glm`), pick $P \in \mathrm{GL}_m(K)$ with $\langle A, P \rangle + \langle (T B)^\top, P^{-1} \rangle = c$, and set $X = P$, $Y = (P^{-1} T)^\top$. Then $X Y^\top = P (P^{-1} T) = T$ and $\langle B, Y \rangle = \langle (T B)^\top, P^{-1} \rangle$, so $\langle A, X \rangle + \langle B, Y \rangle = c$.
   - **Case 2 ($A = 0$ and $(T B)^\top = 0$):** Then $B \neq 0$. By Step 1 (`glm_hits_codim1`), pick $P \in \mathrm{GL}_m(K)$ with $\langle B, P \rangle = c$, and set $Y = P$, $X = T (P^{-1})^\top$. Then $X Y^\top = T (P^{-1})^\top P^\top = T (P P^{-1})^\top = T$ and $\langle A, X \rangle + \langle B, Y \rangle = 0 + \langle B, P \rangle = c$.

#### Step 2: Left-Split & Right-Split Reduction (`matmul_surjective_from_left_split_m3`)
Let $D_Y = \{ Y \in K^{m \times b} : (0, Y) \in W \}$ and $D_X = \{ X \in K^{m \times b} : (X, 0) \in W \}$.
- If $\mathrm{codim}(W) \le d + 1$, delegate directly to `matmul_surjective_of_codim_le_b_sub_m_add_one` (`Track20Rect.lean`).
- Suppose $\mathrm{codim}(D_Y) \le d = b - m$ (the case $\mathrm{codim}(D_X) \le d$ follows symmetrically via $(X, Y) \mapsto (Y, X)$ and $T \mapsto T^\top$). Projecting $W$ onto its $X$-coordinate $W_X = \pi_1(W) \le K^{m \times b}$ gives $\mathrm{codim}(W_X) = \mathrm{codim}(W) - \mathrm{codim}(D_Y) \le d + 2$. By `full_row_rank_of_codim_le_b_sub_m_add_2`, any affine subspace $X_0 + W_X \subseteq K^{m \times b}$ of codimension $\le d + 2$ with $m \ge 3$ either yields a full-row-rank $X \in X_0 + W_X$ whose right-inverse $X_R$ and kernel complement $Z \in (\ker X)^\top$ absorb all $\le d$ constraints on the $Y$-fiber $Y_0 + D_Y$, or reduces to at most a codimension-1 constraint on an $m \times m$ square block, closed by Step 1.

#### Step 3: Coupled Case ($\mathrm{codim}(D_X) \ge d + 1$ and $\mathrm{codim}(D_Y) \ge d + 1$, `matmul_case_rank_ge_d_add_1_U` & `matmul_case2_alpha`)
When both $\mathrm{codim}(D_X) \ge d + 1$ and $\mathrm{codim}(D_Y) \ge d + 1$ inside a codimension $d + 2$ sheet $W$:
- Express $W$ as the kernel of $d + 2$ linearly independent functionals $(U_r, V_r) \in (K^{m \times b})^2$ ($r = 0, \dots, d + 1$):
  $$\langle U_r, X \rangle + \langle V_r, Y \rangle = c_r.$$
- Evaluate the $U$-block (or symmetrically the $V$-block) on a linearly independent $d$-tuple $n = (n_0, \dots, n_{d-1})$ spanning a $d$-dimensional subspace $N \le K^b$:
  - **Rank $d + 2$ on $N$ (`matmul_case_rank_ge_d_add_1_U`, Case 1):** Extending $n$ to $P \in \mathrm{GL}_b(K)$ and setting $\tilde{Y} = [0 \mid I_m]$, $\tilde{X} = [X_{\text{free}} \mid T]$ solves all $d + 2$ linear constraints directly using the $d m \ge d + 2$ free coordinates of $X_{\text{free}}$.
  - **Rank $d + 1$ on $N$ (`matmul_case2_alpha`):** Row-reducing puts the first $d + 1$ constraints in full rank on $N$ and zeroes out the $N$-evaluation of $U'_{d+1}$. Using `exists_avoiding_d_subspace_rank_d_add_1` whenever $U'_{d+1} = 0$ ensures the $(d + 1)$-th constraint induces a **nonzero codimension-1** constraint on the complementary $(m, m)$ square block, solved directly by `matmul_mm_codim1_surjective`, after which the $d m$ free $N$-columns of $X$ absorb the first $d + 1$ constraints.
  - **Rank $\le d$ on every $N$ for both $U$ and $V$:** Pointwise rank-1 rigidity (`rank_one_rigidity_general`) forces all $U_r$ (and all $V_r$) into common 1-row families $u \otimes w_r^\top$ and $v \otimes z_r^\top$, where `codim_le_b_sub_1_kb_hits_nonzero` and `schur_extend_mb` preserve full surjectivity onto $K^{m \times m}$.
- Every subcase produces $w \in W$ with $(z_0 + w)_1 (z_0 + w)_2^\top = T$, completing Theorem 1.1 unconditionally over every field $K$. $\square$

---

## Section 2 (Front A) — Odd-$b$ Hyperbolic Zero-Fiber & Full-Cube Covers Over $\mathbb{F}_q$ and $\mathbb{F}_2$

### 2.1 Universal $\mathbb{F}_q$ ($q \ge 3$) $Q_5$ Concentration-Subspace $W^* + \ell_4$ Obstruction

Let $K = \mathbb{F}_q$ ($q \ge 3$), $V = K^5 \times K^5$, and $Q_5(x, y) = \sum_{i=0}^4 x_i y_i$. By the $q \ge 3$ affine-to-linear lift (`hyperbolic_affine_sheet_lifts_to_linear` in `Track20Hyperbolic.lean`) and maximal linear extension, any original affine cover $I$ of $Q_5^{-1}(0)$ of size $|I|$ yields a deduplicated family $S$ of $M := |S| \le |I|$ maximal ($5$-dimensional) totally singular linear subspaces covering $Q_5^{-1}(0)$. Thus proving $M \ge M_0 + 1$ for every deduplicated maximal linear cover $S$ immediately yields $|I| \ge M \ge M_0 + 1$ for every original affine cover $I$. Set $c := M - q^4$.

**Theorem 2.1 (`hyperbolic_b5_fq_wstar_obstruction`, `FqQ5WStar.lean`).** *Let $S$ be a deduplicated family of 5-dimensional totally singular linear subspaces covering $Q_5^{-1}(0)$ with $M = |S|$, $c = M - q^4 \ge 2$, and suppose the concentration trigger holds:*
$$2\bigl((c - 1)^2 (q^5 - 1) + (c - 1)(q^4 - 1)\bigr) \;<\; M(M - 2)(q - 1).$$
*Then there exist natural numbers $g', \ell', \ell_4 \in \mathbb{N}$ with $g' + \ell' = M$, $\ell_4 \le \ell'$, and:*
$$(q - 1)\,\ell'(\ell' - 1) \;\le\; (c - 1)\bigl(\ell'(q^2 - 1) + \ell_4 (q^4 - q^2)\bigr), \tag{I1}$$
$$(q - 1)\bigl(g'(g' - 1) + \ell'(\ell' - 1)\bigr) + \ell_4(\ell_4 - 1)(q^3 - q) \;\le\; c(c - 1)(q^5 - 1). \tag{I2}$$

*(Scope qualification: the geometric extraction of the 5-dimensional concentration subspace $W^*$ with $m(p) = c$ on $W^* \setminus \{0\}$ and $m(p) = 1$ outside $W^*$ is proved internally in the private helper `fq_q5_extract_wstar`; the public theorem `hyperbolic_b5_fq_wstar_obstruction` exports the numerical coupled incidence inequalities (I1)–(I2) on the deduplicated linear cover $S$, while the finite-field cover theorems distinguish original affine cover size $|I|$ from deduplicated $M = |S| \le |I|$.)*

*Proof sketch.*
- **Extracting $W^*$ (`fq_q5_extract_wstar`):** Every pair of distinct sheets $U_1, U_2 \in S$ in the same hyperbolic family intersects in odd dimension $\ge 1$ (`hyperbolic_max_ts_inter_parity` in `OddHyperbolicCovers.lean`), contributing $\ge q - 1$ nonzero points and giving $\sum_{p \neq 0} m(p)(m(p) - 1) \ge \frac{1}{2} M(M - 2)(q - 1)$. Since $|Q_5^{-1}(0) \setminus \{0\}| = q^4(q^5 + q - 1) - 1 = (q^4 + 1)(q^5 - 1)$, the exact total excess over nonzero points is
  $$\sum_{p \in Q_5^{-1}(0) \setminus \{0\}} (m(p) - 1) \;=\; (M - q^4 - 1)(q^5 - 1) \;=\; (c - 1)(q^5 - 1).$$
  Under the concentration trigger, if the high-multiplicity locus did not contain a 5-dim totally singular subspace, bounding $m(p)$ off a maximal totally singular subspace forces $\sum_{p \neq 0} m(p)(m(p) - 1) \le (c - 1)^2 (q^5 - 1) + (c - 1)(q^4 - 1)$, contradicting $\frac{1}{2} M(M - 2)(q - 1)$. Moreover, every pairwise intersection $U_1 \cap U_2$ ($U_1 \neq U_2$) lies inside $W^*$, since any $m(p) \ge 2$ outside $W^*$ would drop the excess inside $W^*$ below the trigger threshold.
- **Deriving (I1) & (I2):**
  - Splitting $S = G' \sqcup L'$ by parity of $\dim(U \cap W^*)$ (with $L_4 = \{ U \in L' : \dim(U \cap W^*) = 4 \}$), every $U \in L'$ has even $\dim(U \cap W^*) \in \{0, 2, 4\}$. Counting incidences $(p, U) \in (W^* \setminus \{0\}) \times L'$ and ordered pairs $(U_1, U_2)$ in $L'$ (each sharing $\ge q - 1$ points in $W^* \setminus \{0\}$ by hyperbolic parity and $U_1 \cap U_2 \subseteq W^*$) gives
    $$(q - 1)\ell'(\ell' - 1) \;\le\; \sum_{p \in W^* \setminus \{0\}} m_{L'}(p)(m_{L'}(p) - 1) \;\le\; (c - 1) \sum_{U \in L'} |U \cap W^* \setminus \{0\}| \;\le\; (c - 1)\bigl(\ell'(q^2 - 1) + \ell_4 (q^4 - q^2)\bigr),$$
    which is (I1).
  - For (I2), any two distinct $U_1, U_2 \in L_4$ have $\dim(U_1 \cap W^*) = \dim(U_2 \cap W^*) = 4$ inside the 5-dim space $W^*$, forcing $\dim(U_1 \cap U_2 \cap W^*) \ge 4 + 4 - 5 = 3$, so they share $\ge q^3 - 1 = (q - 1) + (q^3 - q)$ nonzero points of $W^* \setminus \{0\}$. Summing over all same-parity ordered pairs in $G'$ and $L'$ yields (I2) against $\sum_{p \in W^* \setminus \{0\}} m(p)(m(p) - 1) = c(c - 1)(q^5 - 1)$. $\square$

**Algebraic Elimination (`fq_q5_wstar_disc_contra`):**
For any integer tangent pivot $a \ge 1$, the convex tangent identity $\ell_4(\ell_4 - 1) - \bigl((2a - 1)\ell_4 - a^2\bigr) = (\ell_4 - a)^2 \ge 0$ holds unconditionally for all $\ell_4 \in \mathbb{Z}$. Substituting $\ell_4(\ell_4 - 1) \ge (2a - 1)\ell_4 - a^2$ into (I2), multiplying by $\mathrm{den} := (c - 1)(q^4 - q^2) > 0$, eliminating $\mathrm{den} \cdot \ell_4$ linearly via (I1), and substituting $g' = M - \ell'$ yields a necessary convex quadratic inequality $A (\ell')^2 + B \ell' + C \le 0$ that must be satisfied by any feasible incidence witness $(g', \ell', \ell_4)$ from Theorem 2.1 (with zero case split on $\ell_4$), where:
$$t_1 = \mathrm{den}(q - 1),\quad t_2 = (q^3 - q)(2a - 1),\quad A = 2 t_1 + t_2 (q - 1) > 0,$$
$$B = -2 M t_1 - t_2\bigl((q - 1) + (c - 1)(q^2 - 1)\bigr),\quad C = t_1 M(M - 1) - \mathrm{den}(q^3 - q) a^2 - \mathrm{den}\,c(c - 1)(q^5 - 1).$$
Whenever $A > 0$ and $B^2 < 4 A C$, every $\ell' \in \mathbb{Z}$ satisfies $4A(A(\ell')^2 + B\ell' + C) = (2A\ell' + B)^2 + (4AC - B^2) > 0$, excluding every feasible witness $(g', \ell', \ell_4)$. Combined with the convex quadratic inequality `hyperbolic_odd_fq_linear_cover_ineq` ruling out $q^4 + 1 \le |S| \le M - 1$, four integer tangent-pivot certificates prove the following all-affine cover lower bounds:
- **$q = 4, M = 267, a = 9$:** `hyperbolic_b5_f4_cover_ge_268` ($|I| \ge 268$, narrowing $[267, 274] \to [268, 274]$),
- **$q = 5, M = 642, a = 19$:** `hyperbolic_b5_f5_cover_ge_643` ($|I| \ge 643$, narrowing $[642, 653] \to [643, 653]$),
- **$q = 9, M = 6616, a = 130$:** `hyperbolic_b5_f9_cover_ge_6617` ($|I| \ge 6617$, up from $6616$),
- **$q = 13, M = 28677, a = 100$:** `hyperbolic_b5_f13_cover_ge_28678` ($|I| \ge 28678$, up from $28677$).

*(Honest rim note: at $q = 3, M = 88$, the $W^* + \ell_4$ inequalities still allow integer solutions, so $\mathbb{F}_3\ Q_5 \in [88, 91]$ remains open.)*

---

### 2.2 $\mathbb{F}_2$ Affine Maximal Extension, Corrádi Engine, & Super-Constant Growth $2^{2k} < 10 s^3$

Over $\mathbb{F}_2$, affine-to-linear lifting fails, so every sheet $z_\alpha + W_\alpha \subseteq Q_b^{-1}(0)$ must be analyzed genuinely affinely.

1. **Universal $\mathbb{F}_2$ Maximal Extension (`hyperbolic_f2_affine_sheet_extends_to_dim_b`):**
   Given $z + W \subseteq Q_b^{-1}(0)$, we have $Q_b(z) = 0$, so $\mathrm{span}\{z\}$ extends to a $b$-dim totally singular linear subspace $W_{\mathrm{ref}} \ni z$. Constructing a hyperbolic-symplectic basis $(e_i, f'_j)$ around $W_{\mathrm{ref}}$ yields a linear automorphism $\Phi : V \xrightarrow{\sim} V$ satisfying $Q_b(z + \Phi(w)) = Q_b(w)$ for all $w \in V$ (`exists_shift_equiv_f2`). Extending $\Phi^{-1}(W)$ to a $b$-dim totally singular subspace $W_2$ and mapping back via $W' = \Phi(W_2)$ gives $W \le W'$, $\dim W' = b$, and $z + W' \subseteq Q_b^{-1}(0)$.
2. **Canonical Dim-$b$ Odd-Cover Invariants (`f2_odd_cover_core`):**
   For $b = 2k + 1$, $K_2 = 2^{2k}$, $n = |I|$, $s = n - K_2 \ge 1$, and $F_0 = Q_b^{-1}(0)$ ($|F_0| = K_2 (2 K_2 + 1)$), extending all sheets to dim $b$ yields:
   - Total excess: $\sum_{p \in F_0} (m(p) - 1) = (2s - 1) K_2$.
   - Pairwise codegree cap: for all distinct $p \neq q \in F_0$, $|\{\alpha \in I : p, q \in z_\alpha + W_\alpha\}| \le s$ (since $q - p \neq 0$ lies in $W_\alpha$, bounded by the directional ceiling $K_2 + c(v) \le n$).
   - Shift-parity $\phi$-weight lower bound: defining
     $$\phi(m) \;:=\; \frac{3 m^2 - 2 m - (m \bmod 2)}{2} \;=\; \max_{g + \ell = m}\bigl(g(g - 1) + \ell(\ell - 1) + 4 g \ell\bigr),$$
     every ordered pair of distinct sheets contributes $\ge 2$ weighted incidences (weight $1$ if same-parity intersection $\dim \ge 1$, weight $2$ if opposite-parity intersection $\dim \ge 0$), yielding
     $$2 n (n - 1) \;\le\; \sum_{p \in F_0} \phi(m(p)).$$
   - Single-point even-pair upper bound: letting $\mathrm{ep}(M) = \binom{\lfloor M/2 \rfloor}{2} + \binom{\lceil M/2 \rceil}{2}$ (so $4\,\mathrm{ep}(M) \ge M(M - 2)$), counting same-parity pairs through $p_0$ that must meet again at some $q \neq p_0$ (at most $s$ sheets per $q$) yields
     $$2\,\mathrm{ep}(m(p_0)) \;\le\; s\bigl((2s - 1) K_2 - (m(p_0) - 1)\bigr).$$
3. **Corrádi Incidence Inequalities (`corradi_subset_bounds`, cf. Corrádi 1969):**
   For any $H \subseteq F_0$ of size $h$ with multiplicity sum $S_H = \sum_{p \in H} m(p)$ and pairwise codegree $\le s$, let $d_\alpha = |H \cap (z_\alpha + W_\alpha)|$. Then $\sum_\alpha d_\alpha = S_H$ and $\sum_\alpha d_\alpha(d_\alpha - 1) \le s h (h - 1)$:
   - **Quadratic Corrádi (Cauchy–Schwarz):** $S_H^2 \le n \sum_\alpha d_\alpha^2 = n \sum_\alpha d_\alpha(d_\alpha - 1) + n S_H$, so
     $$S_H^2 - n S_H \;\le\; s n h (h - 1).$$
   - **Linear Corrádi:** Since $2(d - 1) \le d(d - 1)$ for every integer $d \ge 0$, summing over $\alpha \in I$ gives
     $$2(S_H - n) \;\le\; s h (h - 1).$$
4. **Super-Constant All-Affine Lower Bound (`ip_f2_odd_affine_cover_cube_lb`, `F2OddGrowthAndKaramata.lean`):**
   Let $t = 2^k$ ($K_2 = t^2$) and suppose $10 s^3 \le t^2$ (with $s \ge 3$ from `ip_f2_odd_affine_cover_ge_2pow2k_add_3`).
   - From $4\,\mathrm{ep}(m) \ge m(m - 2)$ and $2\,\mathrm{ep}(m) \le s(2s - 1) t^2$, every point satisfies $m(p) \le 2 s t$.
   - Split $F_0 = H \sqcup L$ at the exact threshold **`B := ⌊√(2 s n)⌋`** ($B^2 \le 2 s n \le (B + 1)^2$), where $H = \{ p \in F_0 : m(p) \ge B + 1 \}$ and $L = \{ p \in F_0 : m(p) \le B \}$:
     - **Heavy points $H$ (`corradi_heavy_sum_le`):** Since $(B + 1)|H| \le S_H$ and $2 s n \le (B + 1)^2$, Quadratic Corrádi $S_H^2 - n S_H \le s n |H|(|H| - 1) \le \frac{1}{2} S_H^2$ yields **`S_H = ∑_{p ∈ H} m(p) ≤ 2 n`**. Since $2 \phi(m) \le 3 m^2 \le 6 s t \cdot m$, summing over $H$ gives
       $$\sum_{p \in H} 2 \phi(m(p)) \;\le\; 6 s t \cdot S_H \;\le\; 12 s t n.$$
     - **Light points $L$:** For every integer $1 \le m \le B$, we have the sharp bound **`2 φ(m) = 3 m² - 2 m - (m mod 2) ≤ (3 B + 2)(m - 1)`** (trivial at $m = 1$, and for $2 \le m \le B$, $(3B + 2)(m - 1) - (3m^2 - 2m) = 3(B - m)(m - 1) + (m - 2) \ge 0$, tight at $m = B = 2$ where $8 = 8$). Summing over $L$ gives
       $$\sum_{p \in L} 2 \phi(m(p)) \;\le\; (3 B + 2) \sum_{p \in F_0} (m(p) - 1) \;=\; (3 B + 2)(2 s - 1) K_2.$$
   - Combining both parts against $4 n (n - 1) \le \sum_{p \in F_0} 2 \phi(m(p))$ yields
     $$4 n (n - 1) \;\le\; 12 s t n + (3 B + 2)(2 s - 1) K_2,$$
     which contradicts $B^2 \le 2 s n$ and $10 s^3 \le t^2$ (`f2_cube_lb_arith_contra` / `f2_cube_lb_poly_contra`), proving unconditionally for all $k \ge 2$:
     $$2^{2k} \;<\; 10\bigl(|I| - 2^{2k}\bigr)^3 \quad\Longrightarrow\quad \mathrm{cover}_{\mathrm{aff}}\bigl(Q_{2k+1}^{-1}(0), \mathbb{F}_2\bigr) \;\ge\; 2^{2k} + \Omega\bigl(2^{(2/3)k}\bigr).$$

### 2.3 Pure-$\mathbb{Z}$ Discrete Karamata–Corrádi Upgrades at $b = 7$ and $b = 9$

Define the forward difference $\Delta\phi(m) := \phi(m + 1) - \phi(m) = 3m + (m \bmod 2)$, which is **non-decreasing** in $m \in \mathbb{N}$. Consequently, for all $x, u \in \mathbb{N}$:
$$\Delta\phi(x) \cdot (u - x) \;\le\; \phi(u) - \phi(x) \quad\text{in }\mathbb{Z}.$$
Sorting $x_0 \ge x_1 \ge \dots \ge x_{N-1} \ge 1$ in non-increasing order, pure-$\mathbb{Z}$ Abel summation (`karamata_phiW_le`, `karamata_list_contra`, discrete form of Karamata 1932) proves that for any list $u = [u_0, \dots, u_{L-1}]$ (padded with $1$'s to length $N$) satisfying $\sum (u_i - 1) = D = \sum (x_i - 1)$ and prefix domination $\sum_{i \le k} x_i \le \sum_{i \le k} u_i$ for all $k < L - 1$:
$$\sum_{i=0}^{N-1} \phi(x_i) \;\le\; \sum_{j=0}^{L-1} \phi(u_j).$$
*(At $k \ge L - 1$, prefix domination holds automatically because $\sum_{i \le k} (x_i - 1) \le D = \sum_{j=0}^{L-1} (u_j - 1)$.)*

- **$b = 7, n = 67$ (`ip_f2_b7_affine_cover_ge_68`, $s = 3, D = 320, 2n(n - 1) = 8844$):**
  - Single-point ceiling: $2\,\mathrm{ep}(42) = 840 > 837 = 3(320 - 41) \implies x_i \le 41$.
  - **Case 1 ($x_0 + x_1 \le 63$):** Every prefix $k \in [2, 21]$ of
    $$u_7 \;=\; [41, 22, 18] + [14]^{12} + [13]^7 + [3]$$
    violates Quadratic or Linear Corrádi at $B + 1$, while $\sum \phi(u_7) = 8702 < 8844$. Contradiction.
  - **Case 2 ($x_0 + x_1 \ge 64$):** Linear Corrádi at $h = 2, 3$ forces $x_0 + x_1 \le 70$ and $x_0 + x_1 + x_2 \le 76 \implies x_2 \le 12$. Direct convexity (`pair_phiW_le_3712`) gives $\phi(x_0) + \phi(x_1) \le \phi(41) + \phi(29) = 3712$, while $11\,\phi(m) \le 204(m - 1)$ for all $1 \le m \le 12$ gives $11 \sum_{i \ge 2} \phi(x_i) \le 204 \cdot (320 - 62) = 52632$, so $11 \sum \phi(x_i) \le 11 \cdot 3712 + 52632 = 93464 < 97284 = 11 \cdot 8844$. Contradiction.
  - Hence $|I| \ge 68$, and lifting to the full 14-bit cube via `ip_f2_full_cube_cover_ge_of_zero_fiber` ($+ (2^7 - 1) = +127$ sheets for $Q_7^{-1}(1)$) gives $|I_{\text{cube}}| \ge 195$ (`ip_f2_b7_full_cube_cover_ge_195`).
- **$b = 9, n = 259, 260$ (`ip_f2_b9_affine_cover_ge_261`):**
  - **$n = 259$ ($s = 3, D = 1280, 2n(n - 1) = 133644$):** Single-point ceiling $x_i \le 132$, majorizer $u_{259} = [132, 132] + [26]^{32} + [25]^9 + [3]$ has $\sum \phi(u_{259}) = 91842 < 133644$ and violates Corrádi at every prefix $k \in [1, 42]$.
  - **$n = 260$ ($s = 4, D = 1792, 2n(n - 1) = 134680$):** Single-point ceiling $x_i \le 134$, majorizer $u_{260} = [134, 133] + [31]^{30} + [30]^{21} + [19]$ has $\sum \phi(u_{260}) = 123742 < 134680$ and violates Corrádi at every prefix $k \in [1, 52]$.
  - Hence $|I| \ge 261$, lifting the full 18-bit cube to $|I_{\text{cube}}| \ge 772$ (`ip_f2_b9_full_cube_cover_ge_772`).

### 2.4 $Q_5$ Hypothetical 19-Sheet Multiplicity Window & $Q_3$ Non-Linear 6-Sheet Wall

- **`ip_f2_b5_affine19_mult_window` (`F2OddGrowthAndKaramata.lean`):**
  1. **Unconditional upper ceiling ($\le 18$, before extension):** If any point $p \in Q_5^{-1}(0)$ lay in all $19$ affine sheets, shifting by the automorphism $\Phi$ with $Q_5(p + \Phi(w)) = Q_5(w)$ maps all $19$ sheets to linear subspaces covering $Q_5^{-1}(0)$, contradicting `ip_f2_b5_linear_cover_exact_20` (`OddHyperbolicCovers.lean`). Hence $\max_p m(p) \le 18$.
  2. **Lower ceiling for dimension-5 covers ($\ge 6$, requiring $\forall \alpha \in I,\, \dim W_\alpha = 5$):** Assuming every sheet has dimension $5$ (achievable from any affine cover via `hyperbolic_f2_affine_sheet_extends_to_dim_b`), if every point satisfied $m(p) \le 5$, then $\phi(m) \le 8(m - 1)$ for all $m \in \{1, 2, 3, 4, 5\}$ implies $684 = 2 \cdot 19 \cdot 18 \le \sum \phi(m(p)) \le 8 \cdot 80 = 640$, contradiction. Hence $\max_p m(p) \ge 6$.
- **`q3_f2_nonlinear_cover_6_wall` (`F2OddGrowthAndKaramata.lean`):**
  In $V = \mathbb{F}_2^3 \times \mathbb{F}_2^3$, we exhibit 6 explicit maximal 3-dim affine sheets $z_i + W_i \subseteq Q_3^{-1}(0)$ (with $W_i = \ker(\text{polar against } B_{i,0}, B_{i,1}, B_{i,2})$). The exported Lean theorem verifies inside the kernel via `decide` that:
  - all 6 sheets have $\dim W_i = 3$ and lie inside $Q_3^{-1}(0)$;
  - all 36 points of $Q_3^{-1}(0)$ are covered; and
  - every point of $Q_3^{-1}(0)$ has multiplicity $m(p) \le 3 < 6$ (no common point).
  Independent exhaustive enumeration on the exact same 6 sheets in [`verify_track37.py`](./verify_track37.py) further confirms the exact multiplicity histogram $\{1: 30,\, 3: 6\}$ and tight $\phi$-weight $\sum_{p \in Q_3^{-1}(0)} \phi(m(p)) = 6 \cdot \phi(3) = 60 = 2 \cdot 6 \cdot 5$ (not exported as separate Lean conjuncts). This proves that $\phi$-tightness alone cannot force a single common point for affine covers over $\mathbb{F}_2$.

---

## Section 3 (Front C) — Upgraded Non-Vacuous $\mathbb{F}_4$-Sound $\mathrm{Res}(\oplus)$ Lower Bounds

1. **`res_xor_f4_tblock_q5_seam_cover_ge_268` (`F4ResXorUpgrades.lean`):** Plugging `hyperbolic_b5_f4_cover_ge_268` ($L = 268$) into `hyperbolic_prod_cover_lb_general` (`F4ResXorSeam.lean`) over $K = \mathbb{F}_4$ ($4^{5-1} + 1 = 257$) upgrades first-capture fiber-confined $t$-block $Q_5$ seam steps from $267 \cdot 257^{t - 1}$ to **$\ge 268 \cdot 257^{t - 1}$**, paired explicitly with `exists_satisfiable_confined_tblock_seam_refutation` at $b = 5$ ($n = 20t + 1$) certifying simultaneous satisfiability of all hypotheses inside the Lean kernel.
2. **`res_xor_f4_rect_matmul_m3_upgraded_width_and_count` (`F4ResXorUpgrades.lean`):** For every $3 \le m < b$:
   - Every $\mathbb{F}_4$-sound input clause $C$ for `rectMatmulUnsatPoly` with `(sheet F4 C).Nonempty` avoids the $\mathbb{F}_4$-variety fiber $T_0 = \omega E_{0,0}$. By `matmul_surjective_of_codim_le_b_sub_m_add_2`, its $\mathbb{F}_4$-codimension (and hence literal width `C.length`) is **$\ge b - m + 3$**.
   - By base-change codimension invariance (`sheet_eq_affine_and_codim_invariance`) and Boolean-cube covering (`refutation_inputClauses_cover_bool`), every `GhostRefutation` contains **$\ge 2^{b - m + 3}$** input-clause line indices (derived purely from avoiding codimension; on `rectMatmulUnsatPoly`, which depends only on the zeroth rows $(X Y^\top)_{0,0}$, the monochromatic cube-cover bound gives the stronger $3 \cdot 2^{b - 1}$).
   - Every $\mathbb{F}_4$-domain cover by clauses avoiding clause-dependent targets $T_\alpha$ has cardinality **$\ge 4^{b - m + 3}$** via `matmul_rect_sheet_cover_lb_m3`.
3. **Specializations (`res_xor_f4_matmul_m3_exact_threshold`, `res_xor_f4_matmul_35_exact_lb`, `res_xor_f4_matmul_45_upgraded_lb`):**
   - $m = 3, b \ge 4$: lower bounds on width $\ge b$ (for nonempty $\mathbb{F}_4$-sheet), $\ge 2^b$ Boolean input-line indices, and $\ge 4^b$ $\mathbb{F}_4$-domain avoiding covers, paired with the exact avoiding-codimension witness $\mathrm{minAvoidCodim}(3, b, \mathbb{F}_4) = b$.
   - $(3, 5)$: lower bounds **`5 / 32 / 1024`** (was `4 / 16 / 256`), derived from exact $\mathrm{minAvoidCodim}(3, 5, \mathbb{F}_4) = 5$.
   - $(4, 5)$: lower bounds **`4 / 16 / 256`** (was `3 / 8 / 64`).
   *(Lower bounds only; no matching upper-bound sheet covers or $\mathrm{Res}(\oplus)$ refutations are claimed here.)*

---

## Section 4 — Complete 25-Theorem Concordance

| # | Section | Exported Declaration (`Solution.lean`) | Proof Module | Result Summary |
|---:|---|---|---|---|
| 1 | 1.1–1.2 | `RectAvoidAndHyperbolicGrowth.matmul_surjective_of_codim_le_b_sub_m_add_2` | `ExactRectAvoid.lean` | Universal rectangular codim-`(b - m + 2)` surjectivity (`3 ≤ m < b`, every field `K`) |
| 2 | 1.1 | `RectAvoidAndHyperbolicGrowth.matmul_m3_rect_exact_min_avoid_codim` | `ExactRectAvoid.lean` | Exact `minAvoidCodim(3, b, K) = b` for all `b ≥ 4` and every field `K` |
| 3 | 1.1 | `RectAvoidAndHyperbolicGrowth.matmul_rect_sheet_cover_lb_m3` | `ExactRectAvoid.lean` | Finite-field avoiding sheet-cover lower bound `≥ |K|^{b - m + 3}` (`3 ≤ m < b`) |
| 4 | 1.1 | `RectAvoidAndHyperbolicGrowth.matmul_35_exact_min_avoid_codim` | `ExactRectAvoid.lean` | Exact `minAvoidCodim(3, 5, K) = 5` over every field `K` |
| 5 | 1.1 | `RectAvoidAndHyperbolicGrowth.matmul_45_min_avoid_codim_bracket_4_5` | `ExactRectAvoid.lean` | Tightened bracket `minAvoidCodim(4, 5, K) ∈ [4, 5]` over every field `K` |
| 6 | 1.1 | `RectAvoidAndHyperbolicGrowth.matmul_67_min_avoid_codim_bracket_4_6` | `ExactRectAvoid.lean` | Tightened bracket `minAvoidCodim(6, 7, K) ∈ [4, 6]` over every field `K` |
| 7 | 2.1 | `RectAvoidAndHyperbolicGrowth.hyperbolic_b5_fq_wstar_obstruction` | `FqQ5WStar.lean` | Universal `𝔽_q` `Q_5` `W* + ℓ_4` numerical coupled incidence inequalities on deduplicated `S` |
| 8 | 2.1 | `RectAvoidAndHyperbolicGrowth.hyperbolic_b5_f4_cover_ge_268` | `FqQ5WStar.lean` | `𝔽₄` `Q_5⁻¹(0)` all-affine cover lower bound `≥ 268` (`[268, 274]`) |
| 9 | 2.1 | `RectAvoidAndHyperbolicGrowth.hyperbolic_b5_f5_cover_ge_643` | `FqQ5WStar.lean` | `𝔽₅` `Q_5⁻¹(0)` all-affine cover lower bound `≥ 643` (`[643, 653]`) |
| 10 | 2.1 | `RectAvoidAndHyperbolicGrowth.hyperbolic_b5_f9_cover_ge_6617` | `FqQ5WStar.lean` | `𝔽₉` `Q_5⁻¹(0)` all-affine cover lower bound `≥ 6617` |
| 11 | 2.1 | `RectAvoidAndHyperbolicGrowth.hyperbolic_b5_f13_cover_ge_28678` | `FqQ5WStar.lean` | `𝔽₁₃` `Q_5⁻¹(0)` all-affine cover lower bound `≥ 28678` |
| 12 | 2.2 | `RectAvoidAndHyperbolicGrowth.hyperbolic_f2_affine_sheet_extends_to_dim_b` | `F2OddGrowthAndKaramata.lean` | Universal `𝔽₂` affine sheet maximal extension to dimension `b` inside `Q_b⁻¹(0)` |
| 13 | 2.2 | `RectAvoidAndHyperbolicGrowth.corradi_subset_bounds` | `F2OddGrowthAndKaramata.lean` | Quadratic & Linear Corrádi incidence inequalities over `ℤ` |
| 14 | 2.2 | `RectAvoidAndHyperbolicGrowth.ip_f2_odd_affine_cover_cube_lb` | `F2OddGrowthAndKaramata.lean` | Super-constant all-affine `𝔽₂` odd-`b` bound `2^{2k} < 10(|I| - 2^{2k})³` (`k ≥ 2`) |
| 15 | 2.3 | `RectAvoidAndHyperbolicGrowth.ip_f2_b7_affine_cover_ge_68` | `F2OddGrowthAndKaramata.lean` | `Q_7⁻¹(0)` all-affine cover lower bound `≥ 68` over `𝔽₂` (`[68, 82]`) |
| 16 | 2.3 | `RectAvoidAndHyperbolicGrowth.ip_f2_b7_full_cube_cover_ge_195` | `F2OddGrowthAndKaramata.lean` | Full 14-bit cube `Q_7` monochromatic cover lower bound `≥ 195` (`[195, 209]`) |
| 17 | 2.3 | `RectAvoidAndHyperbolicGrowth.ip_f2_b9_affine_cover_ge_261` | `F2OddGrowthAndKaramata.lean` | `Q_9⁻¹(0)` all-affine cover lower bound `≥ 261` over `𝔽₂` (`[261, 274]`) |
| 18 | 2.3 | `RectAvoidAndHyperbolicGrowth.ip_f2_b9_full_cube_cover_ge_772` | `F2OddGrowthAndKaramata.lean` | Full 18-bit cube `Q_9` monochromatic cover lower bound `≥ 772` (`[772, 785]`) |
| 19 | 2.4 | `RectAvoidAndHyperbolicGrowth.ip_f2_b5_affine19_mult_window` | `F2OddGrowthAndKaramata.lean` | `Q_5` 19-sheet affine multiplicity window (`≤ 18` unconditional; `≥ 6` for dim-5 sheets) |
| 20 | 2.4 | `RectAvoidAndHyperbolicGrowth.q3_f2_nonlinear_cover_6_wall` | `F2OddGrowthAndKaramata.lean` | Kernel-verified 6-sheet dim-3 non-linear `Q_3⁻¹(0)` cover with multiplicity `≤ 3` |
| 21 | 3 | `RectAvoidAndHyperbolicGrowth.res_xor_f4_tblock_q5_seam_cover_ge_268` | `F4ResXorUpgrades.lean` | Non-vacuous `t`-block `Q_5` `𝔽₄`-sound `Res(⊕)` seam cover `≥ 268 · 257^{t - 1}` |
| 22 | 3 | `RectAvoidAndHyperbolicGrowth.res_xor_f4_rect_matmul_m3_upgraded_width_and_count` | `F4ResXorUpgrades.lean` | General-`(m, b)` (`3 ≤ m < b`) `𝔽₄`-sound `Res(⊕)` width/count/cover lower bounds |
| 23 | 3 | `RectAvoidAndHyperbolicGrowth.res_xor_f4_matmul_m3_exact_threshold` | `F4ResXorUpgrades.lean` | `m = 3` (`b ≥ 4`) `𝔽₄`-sound `Res(⊕)` lower bounds paired with exact avoiding codim `= b` |
| 24 | 3 | `RectAvoidAndHyperbolicGrowth.res_xor_f4_matmul_35_exact_lb` | `F4ResXorUpgrades.lean` | Concrete `(3, 5)` `𝔽₄`-sound `Res(⊕)` lower bounds (`5 / 32 / 1,024`) |
| 25 | 3 | `RectAvoidAndHyperbolicGrowth.res_xor_f4_matmul_45_upgraded_lb` | `F4ResXorUpgrades.lean` | Concrete `(4, 5)` `𝔽₄`-sound `Res(⊕)` lower bounds (`4 / 16 / 256`) |

---

## References

1. R. C. Bose and R. C. Burton, *A characterization of flat spaces in a finite geometry and the uniqueness of the Hamming and the MacDonald codes*, *J. Combin. Theory* **1**(1) (June 1966), pp. 96–104 ([DOI](https://doi.org/10.1016/S0021-9800(66)80007-8)).
2. K. Corrádi, *Problem at the Schweitzer Competition* (*Mat. Lapok* **20**, 1969, pp. 159–162).
3. J. Eisfeld, L. Storme, and P. Sziklai, *Minimal Covers of the Klein Quadric*, *J. Combin. Theory Ser. A* **95**(1) (July 2001), pp. 145–157 ([DOI](https://doi.org/10.1006/jcta.2000.3157)).
4. D. Itsykson and D. Sokolov, *Resolution over linear equations modulo two*, *Annals of Pure and Applied Logic* **171**(1) (2020), 102722 ([DOI](https://doi.org/10.1016/j.apal.2019.102722)).
5. J. Karamata, *Sur une inégalité relative aux fonctions convexes*, *Publ. Math. Univ. Belgrade* **1** (1932), pp. 145–148.
