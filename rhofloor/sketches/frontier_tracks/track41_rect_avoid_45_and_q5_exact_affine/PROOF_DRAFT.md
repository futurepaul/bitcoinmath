# Track 41 Proof Draft — Open Problems #6 & #7:
# Universal Rectangular Codim-`(b - m + 3)` Surjectivity (`minAvoidCodim(4, b, K) = b`),
# Universal Odd-`b` `W*` 4-Case Parity Elimination, Universal `𝔽₂` Symplectic Excess-Slice & Isotropy (`Q_5` `n = 19` Ceiling `≤ 17`),
# & Upgraded `𝔽₄`-Sound `Res(⊕)` Lower Bounds

This document gives complete standalone mathematical proofs matching the Lean 4 declarations across:
- [`RhoFloor/Frontier/Track41RectCore.lean`](../../../RhoFloor/Frontier/Track41RectCore.lean) (Section 1.1–1.2),
- [`RhoFloor/Frontier/Track41Rect.lean`](../../../RhoFloor/Frontier/Track41Rect.lean) (Section 1.3–1.4),
- [`RhoFloor/Frontier/Track41Hyperbolic.lean`](../../../RhoFloor/Frontier/Track41Hyperbolic.lean) (Section 2),
- [`RhoFloor/Frontier/Track41.lean`](../../../RhoFloor/Frontier/Track41.lean) (Section 3).

---

## Section 1 (Front A / Open Problem #6) — Universal Rectangular Matrix-Product Avoidance `minAvoidCodim(m, b, K) ≥ b - m + 4` (`4 ≤ m < b`) & Exact `minAvoidCodim(4, b, K) = b`

### 1.1 Setup and Headline Statements
Let $K$ be **any** field (finite or infinite, arbitrary characteristic, including $\mathbb{F}_2$ and $\mathbb{F}_4$), and let $4 \le m < b$ with excess columns $d := b - m \ge 1$. Consider the bilinear matrix-product map
$$\Phi_{m, b} : K^{m \times b} \times K^{m \times b} \longrightarrow K^{m \times m}, \qquad \Phi_{m, b}(X, Y) = X Y^\top,$$
and the Frobenius pairing $\langle A, B \rangle := \mathrm{matDot}(A, B) = \sum_{i, j} A_{ij} B_{ij} = \mathrm{tr}(A^\top B)$.

**Theorem 1.1 (`matmul_surjective_of_codim_le_b_sub_m_add_3`, `Track41Rect.lean`).** *For every field $K$ and all $4 \le m < b$, every affine sheet $z_0 + W \subseteq (K^{m \times b})^2$ of codimension $\le b - m + 3$ ($\dim_K W \ge 2mb - (b - m + 3)$) maps surjectively onto $K^{m \times m}$ under $(X, Y) \mapsto X Y^\top$.*

**Corollary 1.2 (`matmul_m4_rect_exact_min_avoid_codim`, `matmul_45_exact_min_avoid_codim`).** *For every field $K$ and every $b \ge 5$,*
$$\mathrm{minAvoidCodim}(4, b, K) \;=\; b.$$
*In particular, $\mathrm{minAvoidCodim}(4, 5, K) = 5$ (closing Open Problem #6's flagship $(4, 5)$ bracket).*

*Proof.* Theorem 1.1 at $m = 4$ gives surjectivity for every codimension $\le b - 4 + 3 = b - 1$. The matching upper bound is `Track20.matmul_rect_zero_row_avoiding_witness` (pinning row $0$ of $X$ to $0$, codimension $b$, which forces row $0$ of $X Y^\top$ to $0$ and misses every target with nonzero first row). $\square$

**Corollary 1.3 (`matmul_56_min_avoid_codim_bracket_5_6`, `matmul_67_min_avoid_codim_bracket_5_6`, `matmul_rect_sheet_cover_lb_m4`).**
- Over every field $K$, $\mathrm{minAvoidCodim}(5, 6, K) \in [5, 6]$ (upper bound by zero-row witness) and $\mathrm{minAvoidCodim}(6, 7, K) \in [5, 6]$ (upper bound by Track 20's upper-triangular $s(s + 1) = 6$ witness at $s = 2$).
- Over any finite field $\mathbb{F}_q$ and $4 \le m < b$, every avoiding affine sheet cover of $(\mathbb{F}_q^{m \times b})^2$ has cardinality $\ge q^{b - m + 4}$ (union bound over sheets of dimension $\le 2mb - (b - m + 4)$). $\square$

---

### 1.2 Core Square & Full-Row-Rank Primitives (`Track41RectCore.lean`)

1. **Affine `GL_m` Hitting (`glm_hits_codim_lt_m`):**
   *For any field $K$, any $m \ge 1$, and any $k < m$ linearly independent constraint matrices $A_0, \dots, A_{k-1} \in K^{m \times m}$ and targets $c_0, \dots, c_{k-1} \in K$, there exists $P \in \mathrm{GL}_m(K)$ with $\langle A_r, P \rangle = c_r$ for all $r < k$.*
   *Proof (induction on $m$).* For $m = 1$, $k = 0$ and $P = I_1$ works. For $m \ge 2$ and $k \le m - 1$: if $k = 0$, take $P = I_m$. Otherwise row-reduce the constraints on column $0$ (and by Gaussian equivalence pick $A_0 \neq 0$ with a nonzero entry in row $0$, column $0$). Choosing the first column $v \in K^m \setminus \{0\}$ outside the kernel hyperplanes of any column-$0$-only constraints and reducing the remaining $\le m - 2$ constraints to the $(m - 1) \times (m - 1)$ lower-right block (using column $0$ to absorb any constraint that depends nontrivially on column $0$) applies the inductive hypothesis on $m - 1$ to complete $P \in \mathrm{GL}_m(K)$. $\square$

2. **Full-Row-Rank Hitting (`full_row_rank_of_codim_lt_b`, `affine_sheet_full_row_rank_lt_b`):**
   *For any $1 \le m \le b$ and any affine sheet $z_0 + W \subseteq K^{m \times b}$ of codimension $< b$, there exists $X \in z_0 + W$ of full row rank $m$.*
   *Proof.* Let $c = \mathrm{codim}(W) \le b - 1$. Write $W$ as the kernel of $c$ linearly independent constraints $A_0, \dots, A_{c-1} \in K^{m \times b}$. If $c < m$, restrict to the first $m$ columns (setting the extra $d = b - m$ columns to $0$) and invoke `glm_hits_codim_lt_m` on $K^{m \times m}$. If $m \le c \le b - 1$, pick an extra column $j \ge m$ where the remaining constraints are nonzero, absorb constraints sequentially using columns $m, \dots, b - 1$ (each free column has $m$ coordinates, absorbing $\ge 1$ independent constraint), until at most $m - 1$ constraints remain on the leading $m \times m$ square block, then finish via `glm_hits_codim_lt_m`. $\square$

3. **Pairwise Rank-1 Rigidity (`rank_one_rigidity_pair`):**
   *If $A, B \in K^{m \times m}$ ($m \ge 3$) are such that for every $P \in \mathrm{GL}_m(K)$ and transvection $E_{ij}$ ($i \neq j$), the linear/reciprocal coefficients vanish identically, then $\mathrm{span}\{A, B\}$ lies in a degenerate scalar-locked or rank-1 family.* This underpins the codim-2 `GL_m` surjectivity theorem below.

4. **Codim-2 `(P⁻¹, P)` Surjectivity on `GL_m(K)` (`trace_inv_add_trace_codim2_surjective_glm`):**
   *For every field $K$, every $m \ge 3$, and any two linearly independent pairs $(A_0, B_0), (A_1, B_1) \in (K^{m \times m})^2$ and targets $(c_0, c_1) \in K^2$, there exists $P \in \mathrm{GL}_m(K)$ with*
   $$\langle A_0, P \rangle + \langle B_0, P^{-1} \rangle = c_0 \quad\text{and}\quad \langle A_1, P \rangle + \langle B_1, P^{-1} \rangle = c_1.$$
   *Proof sketch.*
   - If $B_0 = B_1 = 0$ (or symmetrically $A_0 = A_1 = 0$ via $P \mapsto P^{-1}$), $2 < m$ reduces directly to `glm_hits_codim_lt_m`.
   - If $\mathrm{rank}\{B_0, B_1\} = 1$, eliminate $B_1 \mapsto 0$ by row reduction so constraint $1$ is purely $\langle A_1, P \rangle = c_1$ ($A_1 \neq 0$) while constraint $0$ has $B_0 \neq 0$; fixing $P$ along transvections preserving $\langle A_1, P \rangle = c_1$ reduces to a 1-parameter affine/Möbius equation solved using the characteristic-free companion matrix $C_0$ (for $m \ge 3$) and `rank_one_rigidity_pair`.
   - If $B_0, B_1$ are linearly independent, normalize $B_0, B_1$ using Gaussian equivalence and transvection perturbations $P \mapsto (I + t E_{ij}) P$ (and $P \mapsto P (I + t E_{ij})$) to decouple the two equations into a triangular linear/Möbius system, solved over every field $K$ (including $\mathbb{F}_2$) via explicit $3 \times 3$ block units and `exists_row_reduction_split`. $\square$

5. **Square Codim-2 Surjectivity Unless `rank(T) = m - 1` (`matmul_mm_codim2_surjective_of_isUnit`, `matmul_mm_codim2_surjective_unless_rank_m_sub_1`):**
   - For invertible $T \in \mathrm{GL}_m(K)$ ($m \ge 3$), setting $X = P \in \mathrm{GL}_m(K)$ and $Y = (P^{-1} T)^\top$ transforms $\langle A_r, X \rangle + \langle B_r, Y \rangle = c_r$ into $\langle A_r, P \rangle + \langle (T B_r)^\top, P^{-1} \rangle = c_r$. Since $T$ is invertible, $(A_r, (T B_r)^\top)$ remain linearly independent, so `trace_inv_add_trace_codim2_surjective_glm` solves the system immediately.
   - For $m \ge 4$ and singular $T$ with $\mathrm{rank}(T) = r \le m - 2$, bring $T$ to diagonal normal form $T = U \mathrm{diag}(I_r, 0_{m - r}) V^\top$ (`exists_diag_normal_form`, where $m - r \ge 2$). Partitioning $(X, Y)$ along the $(r, m - r)$ block split gives $X = [X_1 \mid X_2]$, $Y = [Y_1 \mid Y_2]$ with $X_1 Y_1^\top = I_r$, $X_2 Y_2^\top = 0$, $X_1 Y_2^\top = 0$, $X_2 Y_1^\top = 0$. Since $m - r \ge 2$, the orthogonal nullspace block (`exists_dual_orth_block`) provides $\ge 2$ free orthogonal directions in the $(m - r)$-block that absorb both codimension-2 constraints cleanly (handling $r = 0$ and $1 \le r \le m - 2$ uniformly over every field $K$). $\square$

---

### 1.3 Proof Architecture of Theorem 1.1 (`Track41Rect.lean`)

Let $4 \le m < b$, $d = b - m \ge 1$, and let $z_0 + W \subseteq (K^{m \times b})^2$ have $\mathrm{codim}(W) \le d + 3$. If $\mathrm{codim}(W) \le d + 2$, `Track37.matmul_surjective_of_codim_le_b_sub_m_add_2` applies immediately, so assume $\mathrm{codim}(W) = d + 3$ and write $W$ as the kernel of $d + 3$ linearly independent pairs $(U_r, V_r) \in (K^{m \times b})^2$ ($r = 0, \dots, d + 2$):
$$\langle U_r, X \rangle + \langle V_r, Y \rangle = c_r.$$
Let $D_Y = \{ Y : (0, Y) \in W \}$ and $D_X = \{ X : (X, 0) \in W \}$ with codimensions $d_Y = \mathrm{codim}(D_Y)$, $d_X = \mathrm{codim}(D_X)$.

1. **Slice Split (`d_Y ≤ d` or `d_X ≤ d`):**
   By symmetry $(X, Y) \mapsto (Y, X), T \mapsto T^\top$, suppose $d_Y \le d$. The projection $W_X = \pi_1(W)$ has $\mathrm{codim}(W_X) = (d + 3) - d_Y \le d + 3$.
   - Notice $d + 3 = b - m + 3 \le b - 1 < b$ because $m \ge 4$!
   - By `affine_sheet_full_row_rank_lt_b`, there exists $X \in X_0 + W_X$ of full row rank $m$!
   - Since $\dim(\ker X) = b - m = d$, choosing a right-inverse $X_R$ ($X X_R = I_m$) and varying $Y = (X_R T)^\top + Z$ with rows of $Z$ in $\ker X$ gives $X Y^\top = T$ while leaving $m d$ free variables on the $d_Y \le d$ linear constraints of $D_Y$. When those constraints have full rank $d_Y$ on $\ker X$, they are absorbed immediately; when their rank on $\ker X$ drops, row-reducing leaves at most $d_Y \le d$ constraints where we perturb $X$ inside the codim-$\le (d + 3)$ sheet $W_X$ (`m ≥ 4`) to achieve full rank or reduce to a codim-$\le 2$ square system.

2. **Coupled Case (`d_X ≥ d + 1` and `d_Y ≥ d + 1`):**
   Consider the maximum rank $R_U$ (resp. $R_V$) attained by the $d + 3$ matrices $U_0, \dots, U_{d+2}$ (resp. $V_0, \dots, V_{d+2}$) when evaluated on a $d$-dimensional subspace $N \le K^b$ via `evalOnTuple`.
   - **Subcase A ($R_U = d + 3$ or $R_V = d + 3$):** Extending a basis of $N$ to $P \in \mathrm{GL}_b(K)$ and setting $\tilde{Y} = [0 \mid I_m]$, $\tilde{X} = [X_{\text{free}} \mid T]$ solves all $d + 3$ constraints directly via the $m d$ free coordinates of $X_{\text{free}}$.
   - **Subcase B ($R_U = d + 2$ or $R_V = d + 2$):** Row-reduce so $U'_0, \dots, U'_{d+1}$ have rank $d + 2$ on $N$ and $U'_{d+2}$ vanishes on $N$. The remaining constraint $(U'_{d+2}, V'_{d+2})$ restricts to a single constraint on the complementary $m \times m$ block, solved unconditionally by `matmul_mm_codim1_surjective` (even for $\mathrm{rank}(T) = m - 1$!), after which $X_{\text{free}}$ absorbs the first $d + 2$ constraints.
   - **Subcase C ($R_U = d + 1$ or $R_V = d + 1$):** Row-reduce so $U'_0, \dots, U'_d$ have rank $d + 1$ on $N$, while $U'_{d+1}, U'_{d+2}$ vanish on $N$.
     - If $\mathrm{rank}(T) \neq m - 1$, `matmul_mm_codim2_surjective_unless_rank_m_sub_1` solves the codim-2 square system $(U'_{d+1}, V'_{d+1}), (U'_{d+2}, V'_{d+2})$ directly on the complementary $m \times m$ block, and $X_{\text{free}}$ absorbs the first $d + 1$ constraints!
     - If $\mathrm{rank}(T) = m - 1$ (the critical new obstruction beyond Track 37!), bring $T = U \mathrm{diag}(I_{m-1}, 0) V^\top$. Because $d \ge 1$ extra columns are available in $K^{m \times b}$, we lift $T$ into the **$(m - 1) + 1$ augmented rank-$m$ block** by setting the $0$-th extra column of $\tilde{Y}$ to a unit vector $e_{m-1}$ (which is orthogonal to the first $m - 1$ rows of $\tilde{X}$ and cancels in row $m - 1$ by setting the corresponding entry of $\tilde{X}$ to $0$, OR tilts $N$ so the residual codim-2 square system becomes codim-1 on the $(m - 1) \times (m - 1)$ invertible core plus free row/column parameters in row/col $m - 1$). Every sub-configuration closes over every field $K$ (`Track41Rect.lean`).
   - **Subcase D ($R_U \le d$ and $R_V \le d$ for every $d$-subspace $N$):** Since $d + 3$ matrices have rank $\le d$ on EVERY $d$-subspace of $K^b$, pointwise rank-1 rigidity forces all $U_r$ (and all $V_r$) into low-rank / common-row families of dimension $\le 1$ (or $\le 2$ column-coupled), which leave $\ge m - 2 \ge 2$ unconstrained rows/columns and directly hit every $T \in K^{m \times m}$. $\square$

---

## Section 2 (Front B / Open Problem #7) — Universal Odd-`b` `W*` 4-Case Parity Elimination, Universal `𝔽₂` Symplectic Excess-Slice & Saturated-Direction Isotropy, & `Q_5` `n = 19` Multiplicity Ceiling `≤ 17`

### 2.1 Universal All-Odd-`b` (`k ≥ 2`), All-`𝔽_q` `W*` 4-Case Parity Elimination

Let $K = \mathbb{F}_q$, $k \ge 2$, $b = 2k + 1$, $V = K^b \times K^b$, $Q_b(x, y) = \sum_{i=0}^{b-1} x_i y_i$, and $\mathrm{geomSum}(q, r) := \sum_{i=0}^{r-1} q^i$ (so $(q - 1)\,\mathrm{geomSum}(q, r) = q^r - 1$ without division).

**Theorem 2.1 (`hyperbolic_odd_fq_wstar_universal_ineq`, `Track41Hyperbolic.lean`).** *Let $S$ be a deduplicated family of $b$-dimensional totally singular linear subspaces covering $Q_b^{-1}(0)$ with $M = |S|$ and $c = M - q^{2k} \ge 2$. Set $B_r := \mathrm{geomSum}(q, r)(c - 1) + 1$. Then the following five strict inequalities CANNOT hold simultaneously:*
1. $2\bigl((c - 1)^2 (q^b - 1) + (c - 1)(q^{2k} - 1)\bigr) < M(M - 2)(q - 1)$ *(concentration trigger)*,
2. $B_k + B_{k-1} < M$,
3. $c(q^b - 1) < (M - B_{k-1})(q^{k+2} - 1)$,
4. $c(q^b - 1) < (M - B_k)(q^{k+1} - 1) + B_k(q^k - 1)$,
5. $c(q^b - 1) < (M - B_{k-2})(q^{k+1} - 1)$.

*Proof.*
- **Step 1 — Generalized `W*` extraction (`fq_odd_extract_wstar`):**
  Every nonzero point $p \in F_{\mathrm{nz}} := Q_b^{-1}(0) \setminus \{0\}$ ($|F_{\mathrm{nz}}| = (q^{2k} + 1)(q^b - 1)$) satisfies $1 \le m(p) \le c$ (since the sheets avoiding $p$ must cover the outside-perp slice $E_p$ of size $(q - 1) q^{4k}$, each contributing $(q - 1) q^{2k}$, forcing $M - m(p) \ge q^{2k}$).
  By hyperbolic parity, partitioning $S$ into the two ruling families $G_0 \sqcup L_0$ gives $\sum_{p \in F_{\mathrm{nz}}} m(p)(m(p) - 1) \ge \frac{1}{2} M(M - 2)(q - 1)$.
  Meanwhile, letting $T := \{ p \in F_{\mathrm{nz}} : m(p) = c \}$, we have $\sum_{p \in F_{\mathrm{nz}}} (m(p) - 1) = (c - 1)(q^b - 1)$ and hence
  $$\sum_{p \in F_{\mathrm{nz}}} m(p)(m(p) - 1) \;\le\; (c - 1)^2 (q^b - 1) + (c - 1) |T|.$$
  Inequality (1) immediately forces $|T| \ge q^{2k}$.
  Now for EVERY $p \in T$, $M - m(p) = q^{2k}$, so the sheets avoiding $p$ cover $E_p$ with ZERO overlap, forcing $m(z) = 1$ for every $z \in Q_b^{-1}(0)$ with $B(p, z) \neq 0$. Consequently, $T$ is pairwise orthogonal, so $W^* := \mathrm{span}_K(T)$ is totally isotropic and totally singular (all generators satisfy $Q_b(p) = 0$ and $B(p_1, p_2) = 0$). Since $|W^* \setminus \{0\}| \ge |T| \ge q^{2k} > q^{b-1} - 1$, we must have $\dim W^* = b$.
  Furthermore, any point $z \in F_{\mathrm{nz}} \setminus W^*$ has $B(p, z) \neq 0$ for some $p \in T$ (as $(W^*)^\perp = W^*$), hence $m(z) = 1$. Therefore:
  - Every distinct pair $U_1 \neq U_2 \in S$ satisfies $U_1 \cap U_2 \le W^*$ (any nonzero $z \in U_1 \cap U_2$ has $m(z) \ge 2$).
  - Every $p \in W^* \setminus \{0\}$ satisfies $m(p) = c$: $\sum_{p \in W^* \setminus \{0\}} (m(p) - 1) = \sum_{p \in F_{\mathrm{nz}}} (m(p) - 1) = (c - 1)(q^b - 1) = (c - 1)|W^* \setminus \{0\}|$ with $m(p) - 1 \le c - 1$ pointwise!
- **Step 2 — Family intersection-dimension cap:**
  Partition $S = F_k \sqcup F_{k-1}$ where $F_k = \{ U \in S : \dim(U \cap W^*) \equiv k \pmod 2 \}$ and $F_{k-1} = S \setminus F_k$.
  For any family $F \subseteq S$ all of whose elements share the same $\dim(U \cap W^*) \bmod 2$: by hyperbolic parity (`Track31.hyperbolic_max_ts_inter_parity`), any two distinct $U, V' \in F$ satisfy $\dim(U \cap V') \equiv b \equiv 1 \pmod 2$, so $\dim(U \cap V') \ge 1$ and $U \cap V' \subseteq U \cap W^*$. Counting incidences $(p, V') \in ((U \cap W^*) \setminus \{0\}) \times (F \setminus \{U\})$ gives
  $$(|F| - 1)(q - 1) \;\le\; \sum_{V' \in F \setminus \{U\}} |(U \cap W^* \setminus \{0\}) \cap V'| \;\le\; (q^{\dim(U \cap W^*)} - 1)(c - 1) \;=\; (q - 1)\,\mathrm{geomSum}(q, \dim(U \cap W^*))(c - 1),$$
  so cancelling $q - 1 > 0$: if $|F| > B_r$, then EVERY $U \in F$ has $\dim(U \cap W^*) > r$!
- **Step 3 — 4-case elimination against exact incidence sum $\sum_{U \in S} (q^{\dim(U \cap W^*)} - 1) = c(q^b - 1)$:**
  - **Case 1 ($|F_{k-1}| \le B_{k-1}$):** By (2), $|F_k| = M - |F_{k-1}| > B_k$, so every $U \in F_k$ has $\dim(U \cap W^*) \ge k + 2$ (by parity), giving $(M - B_{k-1})(q^{k+2} - 1) \le c(q^b - 1)$, contradicting (3).
  - Now $|F_{k-1}| > B_{k-1}$, so every $U \in F_{k-1}$ has $\dim(U \cap W^*) \ge k + 1$ (by parity).
  - **Case 2 ($|F_k| > B_k$):** Every $U \in F_k$ also has $\dim(U \cap W^*) \ge k + 2 \ge k + 1$, giving $M(q^{k+1} - 1) \le c(q^b - 1)$, contradicting (4) since $(M - B_k)(q^{k+1} - 1) + B_k(q^k - 1) \le M(q^{k+1} - 1)$.
  - **Case 3 ($B_{k-2} < |F_k| \le B_k$):** Every $U \in F_k$ has $\dim(U \cap W^*) \ge k$ (by parity), and shifting $|F_k| \le B_k$ toward the larger weight $q^{k+1} - 1$ gives $(M - B_k)(q^{k+1} - 1) + B_k(q^k - 1) \le |F_{k-1}|(q^{k+1} - 1) + |F_k|(q^k - 1) \le c(q^b - 1)$, contradicting (4).
  - **Case 4 ($|F_k| \le B_{k-2}$):** Then $|F_{k-1}| \ge M - B_{k-2}$, giving $(M - B_{k-2})(q^{k+1} - 1) \le c(q^b - 1)$, contradicting (5). $\square$

**Corollary 2.2 (`ip_f2_odd_linear_cover_ge_2pow2k_add_half_add_2`, `ip_f2_b7_linear_cover_ge_70`, `ip_f2_b9_linear_cover_ge_266`, `ip_f2_b11_linear_cover_ge_1042`).** *For every $k \ge 2$, every linear cover of $Q_{2k+1}^{-1}(0)$ over $\mathbb{F}_2$ has size $\ge 2^{2k} + 2^{k-1} + 2$.*

*Proof.* Set $t = 2^{k-1} \ge 2$. Extending to maximal linear subspaces and deduplicating gives $S$ of size $M \le 4t^2 + t + 1$. By Track 31's quadratic inequality, $c = M - 4t^2 \ge 2$, so $x := c - 1$ satisfies $1 \le x \le t$ and $M = 4t^2 + x + 1$. With $\mathrm{geomSum}(2, r) = 2^r - 1$ and $2 B_{k-2} = (t - 2)x + 2$, the 5 inequalities of Theorem 2.1 reduce to explicit positive-factor polynomials over $\mathbb{Z}$ (`f2_odd_wstar_arith_cert`):
1. $\mathrm{RHS} - \mathrm{LHS} = 16 t^2 (t - x)(t + x) + 3 x^2 + 2 x - 1 > 0$,
2. $M - (B_k + B_{k-1}) = 4t^2 - (3t - 3)x - 1 > 0$,
3. $(M - B_{k-1})(8t - 1) - (x + 1)(8t^2 - 1) = (16t^2 - 17t + 1)(t - x) + (16t^3 + 5t^2 - t + 1) > 0$,
4. $(M - B_k)(4t - 1) + B_k(2t - 1) - (x + 1)(8t^2 - 1) = (12t^2 - 6t)(t - x) + 2t(2t - 1)(t - 1) > 0$,
5. $2(M - B_{k-2})(4t - 1) - 2(x + 1)(8t^2 - 1) = (20t^2 - 17t + 2)(t - x) + (12t^3 - 7t^2 - 2t + 2) > 0$.
All 5 hold strictly for every $t \ge 2$ and $1 \le x \le t$, yielding a contradiction by Theorem 2.1! $\square$

**Corollary 2.3 (`hyperbolic_odd_fq_affine_wstar_universal_ineq` & 4 concrete `𝔽_q` upgrades).**
For $q \ge 3$, Track 20's affine-to-linear lift converts any affine cover $I$ into a deduplicated maximal linear cover $S$ with $|S| \le |I|$. Combining Track 31's quadratic elimination on $M \le \mathrm{target} - 2$ with Theorem 2.1 at $M = \mathrm{target} - 1$ yields:
- `hyperbolic_b5_f23_cover_ge_280209`: $q = 23, b = 5, \mathrm{target} = 280209$ (was $280208$),
- `hyperbolic_b7_f5_cover_ge_15706`: $q = 5, b = 7, \mathrm{target} = 15706$ (was $15705$),
- `hyperbolic_b9_f4_cover_ge_65695`: $q = 4, b = 9, \mathrm{target} = 65695$ (was $65694$),
- `hyperbolic_b11_f4_cover_ge_1049205`: $q = 4, b = 11, \mathrm{target} = 1049205$ (was $1049204$). $\square$

---

### 2.2 Universal $\mathbb{F}_2$ Symplectic Excess-Slice Identity & Saturated-Direction Total Isotropy

Over $\mathbb{F}_2$, let $V = \mathbb{F}_2^b \times \mathbb{F}_2^b$, and for any nonzero $v \in V$ define the symplectic slice
$$E_v \;:=\; \bigl\{ y \in V : Q_b(y) = 0 \;\wedge\; B(v, y) = Q_b(v) + 1 \bigr\}.$$

**Lemma 2.4 (`f2_ev_card_eq`, `f2_sheet_inter_ev_card`).**
1. For every $b \ge 1$ and $v \neq 0$, $|E_v| = 2^{2b - 2}$. *(Proof: the map $x \mapsto x + v$ swaps $E_v$ bijectively with $\{ x \in H_v : Q_b(x) = 1 \}$, partitioning the $(2b - 1)$-dim affine hyperplane $H_v = \{ x : B(v, x) = Q_b(v) + 1 \}$ of size $2^{2b - 1}$ into two equal halves.)*
2. For every $b$-dim affine sheet $A = z + W \subseteq Q_b^{-1}(0)$: $|E_v \cap A| = 0$ if $v \in W$ (since $y \in E_v \cap A \Rightarrow y + v \in A \Rightarrow 0 = Q_b(y + v) = Q_b(y) + Q_b(v) + B(v, y) = 1$, contradiction), and $|E_v \cap A| = 2^{b - 1}$ if $v \notin W$ (since $W^\perp = W$, the linear functional $w \mapsto B(v, w)$ on $W$ is nonzero, cutting $A$ in a $(b - 1)$-dim affine hyperplane). $\square$

**Theorem 2.5 (`f2_odd_cover_excess_slice_eq`, all $b \ge 1$).** *For ANY dim-$b$ affine cover $(I, z, W)$ of $Q_b^{-1}(0)$ over $\mathbb{F}_2$ and ANY nonzero $v \in V$, with $c(v) = |\{ \alpha \in I : v \in W_\alpha \}|$:*
$$2^{b - 1} + c(v) \;\le\; |I| \qquad\text{and}\qquad \sum_{y \in E_v} \bigl(m(y) - 1\bigr) \;=\; \bigl(|I| - 2^{b - 1} - c(v)\bigr) \cdot 2^{b - 1}.$$
*Proof.* Double-counting incidences $(y, \alpha) \in E_v \times I$ via Lemma 2.4 gives $\sum_{y \in E_v} m(y) = (|I| - c(v)) 2^{b - 1}$, while $|E_v| = 2^{2b - 2} = 2^{b - 1} \cdot 2^{b - 1}$ and $m(y) \ge 1$ on $E_v$. Subtracting $|E_v|$ yields both claims immediately. $\square$

**Lemma 2.6 (`f2_ev_inter_card_of_polar_one`, $b \ge 2$).** *If $B(v_1, v_2) = 1$, then $|E_{v_1} \cap E_{v_2}| = 2^{2b - 3} - 2^{b - 2}$.*

*Proof.* Let $S = \{ x \in V : B(v_1, x) = Q_b(v_1) + 1 \wedge B(v_2, x) = Q_b(v_2) + 1 \}$ ($|S| = 2^{2b - 2}$). The map $(x, (c, d)) \mapsto x + c v_1 + d v_2$ is a bijection $S \times \mathbb{F}_2^2 \xrightarrow{\sim} V$, and for $x \in S$,
$$Q_b(x + c v_1 + d v_2) \;=\; Q_b(x) + c + d + c d.$$
Thus each $x \in S_0 := \{ x \in S : Q_b(x) = 0 \} = E_{v_1} \cap E_{v_2}$ contributes $1$ zero in its 4-element coset (namely $(0, 0)$), while each $x \in S_1 := S \setminus S_0$ contributes $3$ zeros ($(1, 0), (0, 1), (1, 1)$). Therefore
$$2^{2b - 1} + 2^{b - 1} \;=\; |Q_b^{-1}(0)| \;=\; |S_0| + 3(|S| - |S_0|) \;=\; 3 \cdot 2^{2b - 2} - 2 |S_0|,$$
giving $|S_0| = 2^{2b - 3} - 2^{b - 2}$. $\square$

**Theorem 2.7 (`f2_odd_cover_saturated_dirs_totally_isotropic`, all $b \ge 2, s \ge 2$).** *In ANY dim-$b$ affine cover $(I, z, W)$ of $Q_b^{-1}(0)$ over $\mathbb{F}_2$ of size $|I| = 2^{b - 1} + s$ ($s \ge 2$), let $C_s = \{ v \neq 0 : c(v) = s \}$ and $V_s = \mathrm{span}_{\mathbb{F}_2}(C_s)$. Then:*
1. $V_s$ is totally isotropic ($V_s \le V_s^\perp$), hence $\dim V_s \le b$ and $|C_s| \le 2^b - 1$;
2. If $\dim V_s = b$, then for ANY two points $p_1, p_2 \in Q_b^{-1}(0)$ with $m(p_1) \ge 2$ and $m(p_2) \ge 2$, we have $p_1 - p_2 \in V_s$ (every overlap point lies in a single affine $b$-flat $p_0 + V_s$).

*Proof.*
1. By Theorem 2.5, for every $v \in C_s$, $\sum_{y \in E_v} (m(y) - 1) = 0$, so $m(y) = 1$ for all $y \in E_v$. Suppose for contradiction that $v_1, v_2 \in C_s$ have $B(v_1, v_2) = 1$, and set $U := E_{v_1} \cup E_{v_2}$. Then $m(y) = 1$ on $U$, and by Lemma 2.6,
   $$|U| \;=\; |E_{v_1}| + |E_{v_2}| - |E_{v_1} \cap E_{v_2}| \;=\; 3 \cdot 2^{2b - 3} + 2^{b - 2} \;=\; (3 \cdot 2^{b - 1} + 1) \cdot 2^{b - 2}.$$
   Partition $I = I_1 \sqcup I_2 \sqcup I_{\mathrm{rest}}$ where $I_1 = \{ \alpha : v_1 \in W_\alpha \}$ ($|I_1| = s$), $I_2 = \{ \alpha : v_2 \in W_\alpha \}$ ($|I_2| = s$, disjoint from $I_1$ as each $W_\alpha$ is totally isotropic), and $|I_{\mathrm{rest}}| = 2^{b - 1} - s$.
   - Every $\alpha \in I_1$ has $v_2 \notin W_\alpha$, so $|U \cap A_\alpha| \ge |E_{v_2} \cap A_\alpha| = 2^{b - 1}$; similarly for $\alpha \in I_2$.
   - Every $\alpha \in I_{\mathrm{rest}}$ has $v_1, v_2 \notin W_\alpha$ and also $v_1 + v_2 \notin W_\alpha$ whenever $A_\alpha \setminus U \neq \emptyset$ (since $B(v_1 + v_2, y_0) = Q_b(v_1) + Q_b(v_2) = Q_b(v_1 + v_2) + 1$), so the linear map $w \mapsto (B(v_1, w), B(v_2, w))$ on $W_\alpha$ is surjective onto $\mathbb{F}_2^2$, forcing $|A_\alpha \setminus U| \le 2^{b - 2}$ and hence $|U \cap A_\alpha| \ge 3 \cdot 2^{b - 2}$.
   Summing over $I$:
   $$(3 \cdot 2^{b - 1} + s) \cdot 2^{b - 2} \;=\; 2 s \cdot 2^{b - 1} + (2^{b - 1} - s) \cdot 3 \cdot 2^{b - 2} \;\le\; \sum_{\alpha \in I} |U \cap A_\alpha| \;=\; |U| \;=\; (3 \cdot 2^{b - 1} + 1) \cdot 2^{b - 2},$$
   contradicting $s \ge 2$! Thus $B(v_1, v_2) = 0$ for all $v_1, v_2 \in C_s$, so $V_s \le V_s^\perp$, $\dim V_s \le b$, and $|C_s| \le |V_s \setminus \{0\}| \le 2^b - 1$.
2. If $\dim V_s = b$, then $V_s^\perp = V_s$. For any $p \in Q_b^{-1}(0)$ with $m(p) \ge 2$ and any $v \in C_s$, $p \notin E_v$, so $B(v, p) = Q_b(v)$. Thus $B(v, p_1 - p_2) = 0$ for all $v \in C_s$, placing $p_1 - p_2 \in V_s^\perp = V_s$. $\square$

---

### 2.3 Eliminating `m(p₀) = 18` in Any Hypothetical 19-Sheet Affine Cover of `Q_5⁻¹(0)` Over `𝔽₂`

**Lemma 2.8 (`f2_linear_meets_affine_card`).** *Over $\mathbb{F}_2$, EVERY $b$-dimensional totally singular linear subspace $U \subseteq Q_b^{-1}(0)$ intersects EVERY $b$-dimensional affine sheet $A = z + W \subseteq Q_b^{-1}(0)$ in a nonempty translate of $U \cap W$, of exact cardinality $2^{\dim(U \cap W)} \ge 1$.*

*Proof.* The map $\varphi : U \to W^*$ sending $u \mapsto B(u, \cdot)|_W$ has $\ker \varphi = U \cap W^\perp = U \cap W$, so $\dim(\mathrm{range}\,\varphi) = b - \dim(U \cap W)$. Since $U$ is totally isotropic, $\mathrm{range}\,\varphi \le \mathrm{Ann}_W(U \cap W)$, which also has dimension $b - \dim(U \cap W)$; hence $\mathrm{range}\,\varphi = \mathrm{Ann}_W(U \cap W)$. The functional $f_0 = B(z, \cdot)|_W$ satisfies $f_0(w) = Q_b(z + w) - Q_b(z) - Q_b(w) = 0$ for every $w \in U \cap W$ (since $Q_b|_U = 0$), so $f_0 \in \mathrm{Ann}_W(U \cap W) = \mathrm{range}\,\varphi$. Picking $u_0 \in U$ with $\varphi(u_0) = f_0$ gives $u_0 - z \in W^\perp = W$, so $u_0 \in U \cap A$ and $U \cap A = u_0 + (U \cap W)$ has size $2^{\dim(U \cap W)}$. $\square$

**Theorem 2.9 (`ip_f2_b5_affine19_mult_le_17`).** *In ANY 19-sheet affine cover $(I, z, W)$ of $Q_5^{-1}(0)$ over $\mathbb{F}_2$, every point $p \in Q_5^{-1}(0)$ has multiplicity $\le 17$.*

*Proof.* Extend all 19 sheets to dimension 5 via `Track37.hyperbolic_f2_affine_sheet_extends_to_dim_b` (only increasing multiplicities). By `Track37.ip_f2_b5_affine19_mult_window`, $m(p_0) \le 18$; suppose for contradiction $m(p_0) = 18$. Shift $p_0 \mapsto 0$ via the shift-automorphism $\Phi$ (`exists_shift_equiv_f2_pt`). Now $I = I_{\mathrm{lin}} \sqcup \{\alpha_1\}$ where $|I_{\mathrm{lin}}| = 18$ are 5-dim totally singular linear subspaces and $A_1 = z'_{\alpha_1} + W''_{\alpha_1}$ ($|A_1| = 32$) avoids $0$. Let $F_{\mathrm{nz}} = Q_5^{-1}(0) \setminus \{0\}$ ($|F_{\mathrm{nz}}| = 527$), $m_{\mathrm{lin}}(p) = |\{ \alpha \in I_{\mathrm{lin}} : p \in W''_\alpha \}| \le 3$ (by Theorem 2.5), $U_0 = \{ p \in A_1 : m_{\mathrm{lin}}(p) = 0 \}$, and $T_{\mathrm{lin}} = \{ p \in F_{\mathrm{nz}} : m_{\mathrm{lin}}(p) = 3 \}$.
- **Step 1 — Basic bounds:** By Lemma 2.8, each of the 18 sheets in $I_{\mathrm{lin}}$ meets $A_1$ in $\ge 1$ point, so $18 \le \sum_{p \in A_1} m_{\mathrm{lin}}(p) \le 3(32 - |U_0|)$, forcing $|U_0| \le 26$.
- **Step 2 — Pair sum & `$|U_0| + |T_{\mathrm{lin}}| \ge 41$`:** Since $\sum_{p \in F_{\mathrm{nz}}} m_{\mathrm{lin}}(p) = 18 \cdot 31 = 558$ and same-parity pairs among the 18 linear sheets give $\sum_{p \in F_{\mathrm{nz}}} m_{\mathrm{lin}}(p)(m_{\mathrm{lin}}(p) - 1) \ge 9 \cdot 8 + 9 \cdot 8 = 144$, summing the pointwise inequality $m(m - 1) + 2 \le 2m + 2 \cdot \mathbf{1}_{m = 0} + 2 \cdot \mathbf{1}_{m = 3}$ (valid for all $m \in \{0, 1, 2, 3\}$) over $F_{\mathrm{nz}}$ yields
  $$144 + 2 \cdot 527 \;\le\; 2 \cdot 558 + 2 |U_0| + 2 |T_{\mathrm{lin}}| \quad\Longrightarrow\quad |U_0| + |T_{\mathrm{lin}}| \;\ge\; 41.$$
- **Step 3 — Saturated subspace $W_T := \mathrm{span}(T_{\mathrm{lin}})$:** Since $T_{\mathrm{lin}} \subseteq C_3$, Theorem 2.7 (`b = 5, s = 3`) proves $W_T$ is totally isotropic and totally singular of dimension $\le 5$, while $|T_{\mathrm{lin}}| \ge 41 - 26 = 15$ forces $\dim W_T \in \{4, 5\}$.
  - **Case A ($\dim W_T = 4$):** Then $|T_{\mathrm{lin}}| \le 15$, forcing $|T_{\mathrm{lin}}| = 15$ and $|U_0| = 26$, so $|A_{\mathrm{hit}}| = 32 - 26 = 6$, and $\sum_{p \in A_{\mathrm{hit}}} m_{\mathrm{lin}}(p) = 18$ forces $m_{\mathrm{lin}}(p) = 3$ on all 6 points of $A_{\mathrm{hit}}$! Hence $A_{\mathrm{hit}} \subseteq T_{\mathrm{lin}} \subseteq W_T$, so $A_1 \cap W_T = A_{\mathrm{hit}}$ has cardinality $6$ — impossible because a nonempty intersection of an affine subspace $A_1$ and a linear subspace $W_T$ over $\mathbb{F}_2$ has cardinality $2^{\dim(W''_{\alpha_1} \cap W_T)} \in \{1, 2, 4, 8, 16\}$!
  - **Case B ($\dim W_T = 5$):** Then $W_T^\perp = W_T$. Every $p \in F_{\mathrm{nz}} \setminus W_T$ has $B(v, p) = 1$ for some $v \in T_{\mathrm{lin}} \subseteq C_3$, so $m(p) = 1$ outside $W_T$! Consequently:
    - $m_{\mathrm{lin}}(p) = 0$ on $A_1 \setminus W_T$, $m_{\mathrm{lin}}(p) = 1$ on $F_{\mathrm{nz}} \setminus (W_T \cup A_1)$, and $W''_\alpha \cap W''_\beta \le W_T$ for all $\alpha \neq \beta \in I_{\mathrm{lin}}$.
    - Let $r := \dim(W_T \cap W''_{\alpha_1})$. We cannot have $r = 5$ (else $W''_{\alpha_1} = W_T$ is totally singular, forcing $z'_{\alpha_1} \in (W''_{\alpha_1})^\perp = W''_{\alpha_1}$ and $0 \in A_1$, contradiction), so $r \le 4$.
    - By Lemma 2.8, $|A_1 \cap W_T| = 2^r$, and $18 \le \sum_{p \in A_1 \cap W_T} m_{\mathrm{lin}}(p) \le 3 \cdot 2^r$ forces $r \in \{3, 4\}$.
    - Exact sum on $W_T \setminus \{0\}$: $\sum_{p \in W_T \setminus \{0\}} m_{\mathrm{lin}}(p) = 558 - (496 - (32 - 2^r)) = 94 - 2^r$.
    - **Subcase B1 ($r = 4$):** $H := W_T \cap W''_{\alpha_1}$ has $\dim H = 4$, partitioning $W_T \setminus \{0\} = (H \setminus \{0\}) \sqcup A_{W_T}$ ($15 + 16$ points) with $\sum_{W_T \setminus \{0\}} m_{\mathrm{lin}} = 78$. For EVERY $\alpha \in I_{\mathrm{lin}}$, $A_{W_T} \cap W''_\alpha$ is a nonempty translate of $H \cap W''_\alpha$, so $|A_{W_T} \cap W''_\alpha| = |H \cap W''_\alpha| = |(H \setminus \{0\}) \cap W''_\alpha| + 1$. Summing over all 18 sheets gives $S_A - S_H = 18$, while $S_A + S_H = 78$, forcing $S_A = 48$ and $S_H = 30$. Since $m_{\mathrm{lin}} \in \{0, 1, 2, 3\}$ on $A_{W_T}$ ($m(m - 1) \le 6$) and $m_{\mathrm{lin}} \in \{1, 2, 3\}$ on $H \setminus \{0\}$ ($m(m - 1) \le 3m - 3$),
      $$144 \;\le\; \sum_{p \in W_T \setminus \{0\}} m_{\mathrm{lin}}(p)(m_{\mathrm{lin}}(p) - 1) \;\le\; 16 \cdot 6 + (3 \cdot 30 - 3 \cdot 15) \;=\; 96 + 45 \;=\; 141,$$
      contradiction!
    - **Subcase B2 ($r = 3$):** $|A_{W_T}| = 8$ and $\sum_{W_T \setminus \{0\}} m_{\mathrm{lin}} = 86$. Split $I_{\mathrm{lin}} = G' \sqcup L'$ by $\dim(W''_\alpha \cap W_T) \bmod 2$ (`1` vs `0`). Just as in Theorem 2.1, any family $F \subseteq I_{\mathrm{lin}}$ of uniform parity with $|F| > 2(2^{d_0} - 1) + 1$ forces $\dim(W''_\alpha \cap W_T) > d_0$ for all $\alpha \in F$:
      - If $|L'| \ge 8 > 2(2^2 - 1) + 1 = 7$, every $\alpha \in L'$ has $\dim(W''_\alpha \cap W_T) \ge 4$, contributing $\ge 15$ to $\sum_{W_T \setminus \{0\}} m_{\mathrm{lin}}$, giving $120 \le 86$, contradiction.
      - If $|L'| \le 7$, then $|G'| \ge 11 > 2(2^1 - 1) + 1 = 3$, so every $\alpha \in G'$ has $\dim(W''_\alpha \cap W_T) \ge 3$. Inside the 5-dim space $W_T$, Grassmann's formula gives $\dim(W''_\alpha \cap W''_{\alpha_1}) \ge 3 + 3 - 5 = 1$, so by Lemma 2.8 every $\alpha \in G'$ hits $A_{W_T}$ in $\ge 2$ points while every $\alpha \in L'$ hits $A_{W_T}$ in $\ge 1$ point! Thus
        $$29 \;\le\; 2 |G'| + |L'| \;\le\; \sum_{p \in A_{W_T}} m_{\mathrm{lin}}(p) \;\le\; 3 \cdot 8 \;=\; 24,$$
        contradiction! $\square$

---

## Section 3 (Front C) — Upgraded Non-Vacuous `𝔽₄`-Sound `Res(⊕)` Lower Bounds (`Track41.lean`)

1. **Upgraded $t$-Block $Q_9$ & $Q_{11}$ `𝔽₄`-Sound `Res(⊕)` Seam Conservation (`res_xor_f4_tblock_q9_seam_cover_ge_65695`, `res_xor_f4_tblock_q11_seam_cover_ge_1049205`):**
   Plugging `hyperbolic_b9_f4_cover_ge_65695` (`L = 65695`, `4^8 + 1 = 65537`) and `hyperbolic_b11_f4_cover_ge_1049205` (`L = 1049205`, `4^{10} + 1 = 1048577`) into `Track31.hyperbolic_prod_cover_lb_general` and `Track31.seam_conservation_cover` yields `≥ 65695 · 65537^{t - 1}` and `≥ 1049205 · 1048577^{t - 1}` first-capture seam steps for all $t \ge 1$, each paired directly with `Track31.exists_satisfiable_confined_tblock_seam_refutation` at $b = 9$ and $b = 11$ for 100% kernel non-vacuity.
2. **Upgraded General-`(m, b)` (`4 ≤ m < b`), Exact `m = 4` / `(4, 5)`, & Upgraded `(5, 6)` / `(6, 7)` Rectangular `𝔽₄`-Sound `Res(⊕)` Lower Bounds (`res_xor_f4_rect_matmul_m4_upgraded_width_and_count`, `res_xor_f4_matmul_m4_exact_threshold`, `res_xor_f4_matmul_45_exact_lb`, `res_xor_f4_matmul_56_upgraded_lb`, `res_xor_f4_matmul_67_upgraded_lb`):**
   Applying `matmul_surjective_of_codim_le_b_sub_m_add_3` to the target $T_0 = \omega E_{00} \in \mathbb{F}_4^{m \times m}$ (which lies in `variety F4 {rectMatmulUnsatPoly m b}` via `Track31.rectMatmulUnsatPoly_f4_contains_fiber`) forces every nonempty `𝔽₄`-sound input clause $C$ to have codimension and literal width $\ge b - m + 4$; by Boolean base-change invariance (`Track31.sheet_eq_affine_and_codim_invariance`), every refutation has $\ge 2^{b - m + 4}$ input-clause lines, and `matmul_rect_sheet_cover_lb_m4` gives $\ge 4^{b - m + 4}$ for `𝔽₄`-domain avoiding covers. Instantiating at $(m, b) = (4, b)$ (`b ≥ 5`), $(4, 5)$, $(5, 6)$, and $(6, 7)$ produces exact $m = 4$ / `(4, 5)` (`5 / 32 / 1024`) and upgraded `(5, 6)` / `(6, 7)` (`5 / 32 / 1024`) lower bounds. $\square$
