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

1. **Affine `GL_m` Hitting (`glm_hits_codim_lt_m`, `Track41RectCore.lean:486`):**
   *For any field $K$, any $m \ge 1$, and any $k < m$ linearly independent constraint matrices $A_0, \dots, A_{k-1} \in K^{m \times m}$ and targets $c_0, \dots, c_{k-1} \in K$, there exists $P \in \mathrm{GL}_m(K)$ with $\langle A_r, P \rangle = c_r$ for all $r < k$.*
   *Proof (induction on $m$).* Base $m = 1$ forces $k = 0$ ($P = I_1$). For $m = m' + 1$ with $1 \le k \le m'$ (taking $P = I_{m'+1}$ if $k = 0$):
   - Pick $n \in K^{m'+1}$ with $A_0 n \neq 0$ (`exists_mulVec_ne_zero`), and row-reduce $r \mapsto A_r n$ via $E \in \mathrm{GL}_k(K)$ (`exists_row_reduction_split`) into a linearly independent prefix $A'_0 n, \dots, A'_{t-1} n$ ($1 \le t \le k$, spanning $U_{\mathrm{top}}$ of dimension $t$) and a suffix $A'_r n = 0$ ($t \le r < k$), with transformed RHS $c'_r = \sum_s E_{rs} c_s$.
   - Extend $n$ to row $0$ of $Q \in \mathrm{GL}_{m'+1}(K)$ (`exists_unit_row0`) and set $B_r := A'_r Q^\top$, so column $0$ of $B_r$ equals $A'_r n$ (vanishing for $r \ge t$).
   - Let $B_{\mathrm{bot}} := \mathrm{span}\{B_r : t \le r < k\}$ ($\dim B_{\mathrm{bot}} = k - t$) and $H_{\mathrm{bad}} := \mathrm{span}\{h \in K^{m'+1} : \exists w \neq 0,\ h w^\top \in B_{\mathrm{bot}}\}$. By `col_rank1_span_finrank_le`, $\dim H_{\mathrm{bad}} \le k - t$, so $\dim(U_{\mathrm{top}} + H_{\mathrm{bad}}) \le t + (k - t) = k < m' + 1$.
   - Pick $h \notin U_{\mathrm{top}} + H_{\mathrm{bad}}$ and let $E_h \in K^{(m'+1) \times m'}$ have columns forming a basis of $\ker(h^\top)$. Define $B_{\mathrm{sub}}(r) := E_h^\top (B_{t+r})_{\cdot, 1..m'} \in K^{m' \times m'}$ ($r < k - t$). Any linear combination $M = \sum_r g_r B_{t+r} \in B_{\mathrm{bot}}$ with $E_h^\top M_{\cdot, 1..m'} = 0$ has column $0$ zero and every remaining column in $(\ker(h^\top))^\perp = \mathrm{span}\{h\}$, so $M = h w^\top$; since $h \notin H_{\mathrm{bad}}$, $w = 0$, hence $M = 0$ and $g = 0$. Thus $B_{\mathrm{sub}}$ is linearly independent.
   - Since $k - t \le k - 1 < m'$, the inductive hypothesis supplies $Y \in \mathrm{GL}_{m'}(K)$ with $\langle B_{\mathrm{sub}}(r), Y \rangle = c'_{t+r}$ ($r < k - t$). Setting $X_{\mathrm{base}} := [0 \mid E_h Y]$ satisfies the bottom $k - t$ constraints (column $0$ of $B_{t+r}$ is $0$).
   - Because $h \notin U_{\mathrm{top}}$, the $t + 1$ vectors $A'_0 n, \dots, A'_{t-1} n, h$ are linearly independent; solve via `dot_surj_of_li` for column $0$ $x_0 \in K^{m'+1}$ with $(A'_r n) \cdot x_0 = c'_r - \langle B_r, X_{\mathrm{base}} \rangle$ ($r < t$) and $h \cdot x_0 = 1$.
   - Then $X_{\mathrm{mat}} := [x_0 \mid E_h Y]$ satisfies $h^\top X_{\mathrm{mat}} = [1, 0, \dots, 0]$ while $E_h Y$ has rank $m'$, so $X_{\mathrm{mat}} \in \mathrm{GL}_{m'+1}(K)$; setting $P := X_{\mathrm{mat}} Q \in \mathrm{GL}_{m'+1}(K)$ satisfies $\langle A'_r, P \rangle = \langle B_r, X_{\mathrm{mat}} \rangle = c'_r$ for all $r < k$, and inverting $E$ recovers all original constraints. $\square$

2. **Full-Row-Rank Hitting (`full_row_rank_of_codim_lt_b`, `affine_sheet_full_row_rank_lt_b`, `Track41RectCore.lean:755, 888`):**
   *For any $1 \le m \le b$ and any affine sheet $z_0 + W \subseteq K^{m \times b}$ of codimension $k < b$, there exists $X \in z_0 + W$ of full row rank $m$ (with explicit right inverse $R \in K^{b \times m}$, $X R = I_m$).*
   *Proof (induction on excess columns $d' := b - m$).* Base $d' = 0$ ($k < m$) invokes `glm_hits_codim_lt_m` directly ($R = P^{-1}$). For $d' = d + 1$ ($k < m + d + 1$; if $k = 0$, take $X = [I_m \mid 0], R = [I_m; 0]$):
   - Pick $n \in K^{m+d+1}$ with $A_0 n \neq 0$, row-reduce $r \mapsto A_r n$ via $E \in \mathrm{GL}_k(K)$ into a linearly independent prefix of length $t \in [1, k]$ and a zero suffix of length $k - t$, extend $n$ to row $0$ of $Q \in \mathrm{GL}_{m+d+1}(K)$, and form $B_r := A'_r Q^\top$ (so column $0$ of $B_r$ equals $A'_r n$, vanishing for $r \ge t$).
   - Dropping column $0$ of $B_{t+r}$ yields $k - t$ linearly independent matrices $B_{\mathrm{sub}}(r) \in K^{m \times (m + d)}$ (column $0$ of $B_{t+r}$ is identically $0$) with $k - t \le k - 1 < m + d$.
   - By the inductive hypothesis, obtain $(X_{\mathrm{sub}}, R_{\mathrm{sub}})$ with $X_{\mathrm{sub}} R_{\mathrm{sub}} = I_m$ and $\langle B_{\mathrm{sub}}(r), X_{\mathrm{sub}} \rangle = c'_{t+r}$ ($r < k - t$).
   - Set $X_{\mathrm{base}} := [0 \mid X_{\mathrm{sub}}]$, solve via `dot_surj_of_li` for column $0$ $x_0 \in K^m$ with $(A'_r n) \cdot x_0 = c'_r - \langle B_r, X_{\mathrm{base}} \rangle$ ($r < t$), and return $X := [x_0 \mid X_{\mathrm{sub}}] Q$ and $R := Q^{-1} \begin{bmatrix} 0 \\ R_{\mathrm{sub}} \end{bmatrix}$. Then $X R = X_{\mathrm{sub}} R_{\mathrm{sub}} = I_m$ and $\langle A_r, X \rangle = c_r$ for all $r < k$. $\square$

3. **Pointwise Rank-1 Rigidity (`rank_one_rigidity_pair`, `Track41RectCore.lean:1236`):**
   *For any field $K$, any $m, n \ge 1$, and linearly independent $A_0, A_1 \in K^{m \times n}$, if $\{A_0 u, A_1 u\}$ is linearly dependent for every $u \in K^n$, then there exist a nonzero $a \in K^m$ and linearly independent $w_0, w_1 \in K^n$ with $A_0 = a w_0^\top$ and $A_1 = a w_1^\top$.*
   *Proof.* Pick $u_0$ with $a := A_0 u_0 \neq 0$. If some $u_1$ satisfied $A_0 u_1 \notin \mathrm{span}\{a\}$, then pointwise dependence at $u_0, u_1, u_0 + u_1$ forces $A_1 u_0 = \lambda a$ and $A_1 u_1 = \lambda A_0 u_1$ with the same scalar $\lambda$, and then testing $u_0 + x$ (or $u_1 + x$) forces $A_1 = \lambda A_0$, contradicting linear independence. Hence $\mathrm{range}(A_0) \le \mathrm{span}\{a\}$, so $A_0 = a w_0^\top$; symmetrically $A_1 = a_1 w_1^\top$, and evaluating at a vector where both $w_0 \cdot u \neq 0$ and $w_1 \cdot u \neq 0$ (or at $u_0 + u_1$) forces $a_1 \in \mathrm{span}\{a\}$, yielding $A_1 = a w_1^\top$ with $w_0, w_1$ linearly independent. $\square$

4. **Codim-2 `(P⁻¹, P)` Trace Surjectivity on `GL_m(K)` (`trace_inv_add_trace_codim2_of_li_transvection`, `trace_inv_add_trace_codim2_surjective_glm`, `Track41RectCore.lean:971, 1515`):**
   *For every field $K$, every $m \ge 3$, and any two linearly independent pairs $(A_0, B_0), (A_1, B_1) \in (K^{m \times m})^2$ and targets $(c_0, c_1) \in K^2$, there exists $P \in \mathrm{GL}_m(K)$ with*
   $$\mathrm{tr}(A_0 P^{-1} + B_0 P) = c_0 \quad\text{and}\quad \mathrm{tr}(A_1 P^{-1} + B_1 P) = c_1.$$
   *Proof.* First (`trace_inv_add_trace_codim2_of_li_transvection`, `L971`): for any $P \in \mathrm{GL}_m(K)$ and $u \in K^m$ such that the three vectors $u,\ (B_0 P - P^{-1} A_0) u,\ (B_1 P - P^{-1} A_1) u$ are linearly independent, choose $v \in K^m$ via `dot_surj_of_li` with $u \cdot v = 0$ and $((B_r P - P^{-1} A_r) u) \cdot v = c_r - \mathrm{tr}(A_r P^{-1} + B_r P)$ ($r = 0, 1$). Then the rank-1 transvection $T := I + u v^\top \in \mathrm{GL}_m(K)$ has inverse $T^{-1} = I - u v^\top$, and $Q := P T \in \mathrm{GL}_m(K)$ hits $(c_0, c_1)$ in a single step: $\mathrm{tr}(A_r Q^{-1} + B_r Q) = \mathrm{tr}(A_r P^{-1} + B_r P) + ((B_r P - P^{-1} A_r) u) \cdot v = c_r$. It therefore suffices to construct $(P, u)$ across five exhaustive branches:
   - *Branches 1–2 ($A_0 = A_1 = 0$ or $B_0 = B_1 = 0$):* Since $\mathrm{tr}(M P) = \langle M^\top, P \rangle$ and $2 < m$, invoke `glm_hits_codim_lt_m` directly (inverting $P$ in Branch 2).
   - *Branch 3 ($A_0, A_1$ linearly dependent, not both $0$; `trace_inv_add_trace_codim2_branch3`, `L1424`):* Row-reduce to $(A_0, B_0), (0, B_1)$ with $A_0 \neq 0, B_1 \neq 0$. Pick $u$ with $a := A_0 u \neq 0$ and $\mathrm{range}(B_1) \not\le \mathrm{span}\{u\}$; pick $w_1 \notin B_1^{-1}(\mathrm{span}\{u\}) \cup \mathrm{span}\{a\}$ (`not_mem_two_proper_subspaces`), so $y_1 := B_1 w_1 \notin \mathrm{span}\{u\}$ and $\{w_1, a\}$ is LI. Setting $y_0 := B_0 w_1$, pick $z \notin \mathrm{span}\{u, y_1\}$ if $y_0 \in \mathrm{span}\{u, y_1\}$ and $z := y_1$ otherwise, so $\{u, z\}$ and $\{u, y_0 - z, y_1\}$ are LI. Choose $Q \in \mathrm{GL}_m(K)$ mapping $(w_1, a) \mapsto (u, z)$ (`exists_unit_mapping_li`) and set $P := Q^{-1}$; then $P u = w_1$, $P^{-1} a = z$, and $\{u, (B_0 P - P^{-1} A_0) u, B_1 P u\} = \{u, y_0 - z, y_1\}$ is LI, closing via the transvection lemma.
   - *Branch 4 ($B_0, B_1$ linearly dependent, not both $0$):* Exact $P \mapsto P^{-1}$ symmetry of Branch 3.
   - *Branch 5 (both $\{A_0, A_1\}$ and $\{B_0, B_1\}$ LI):*
     - *Subcase 5a ($\exists u$ with $\{A_0 u, A_1 u\}$ LI):* Pick $w \notin \mathrm{span}\{A_0 u, A_1 u\}$ ($2 < m$). In $K^m / \mathrm{span}\{u\}$ (dimension $m - 1 \ge 2$), apply `exists_li_pair_shift_li` (`L1017`) to the cosets of $(B_0 w, B_1 w)$ to find $(q_0, q_1)$ with both $\{q_0, q_1\}$ and $\{\overline{B_0 w} - q_0, \overline{B_1 w} - q_1\}$ LI; lift to $z_0, z_1 \in K^m$, choose $Q \in \mathrm{GL}_m(K)$ mapping $(w, A_0 u, A_1 u) \mapsto (u, z_0, z_1)$ (`exists_unit_mapping_li`), set $P := Q^{-1}$, and invoke the transvection lemma.
     - *Subcase 5b ($\exists w$ with $\{B_0 w, B_1 w\}$ LI):* Exact $P \mapsto P^{-1}$ symmetry of Subcase 5a.
     - *Subcase 5c (neither 5a nor 5b):* By `rank_one_rigidity_pair`, $A_r = a w_r^\top$ and $B_r = b z_r^\top$ ($a, b \neq 0$, $\{w_0, w_1\}$ LI, $\{z_0, z_1\}$ LI). Since $m \ge 3$, pick $u \notin \mathrm{span}\{b\}$ with $w_0 \cdot u = 1, w_1 \cdot u = 0$, and $w \notin \mathrm{span}\{a\}$ with $z_0 \cdot w = 0, z_1 \cdot w = 1$. Pick $y \notin \mathrm{span}\{u, b\}$, choose $Q \in \mathrm{GL}_m(K)$ mapping $(w, a) \mapsto (u, y)$, and set $P := Q^{-1}$. Then $(B_0 P - P^{-1} A_0) u = -y$ and $(B_1 P - P^{-1} A_1) u = b$, so $\{u, -y, b\}$ is LI, closing via the transvection lemma. $\square$

5. **Square Codim-2 Surjectivity Unless `rank(T) = m - 1` (`matmul_mm_codim2_surjective_of_isUnit`, `matmul_mm_codim2_surjective_unless_rank_m_sub_1`, `Track41RectCore.lean:1836, 2057`, BOTH for `m ≥ 3`):**
   - For invertible $T \in \mathrm{GL}_m(K)$ ($m \ge 3$), setting $X = P \in \mathrm{GL}_m(K)$ and $Y = (P^{-1} T)^\top$ rewrites $\langle A_r, X \rangle + \langle B_r, Y \rangle = c_r$ as $\mathrm{tr}((T B_r) P^{-1} + A_r^\top P) = c_r$; since $T$ is invertible, the pairs $(T B_r, A_r^\top)$ remain LI, so `trace_inv_add_trace_codim2_surjective_glm` solves directly.
   - For any $m \ge 3$ and any $T \in K^{m \times m}$ with $\dim \ker(T) \neq 1$: **Choice A** ($X = P, Y = (P^{-1} T)^\top$) succeeds via `trace_inv_add_trace_codim2_surjective_glm` whenever $\{(T B_0, A_0^\top), (T B_1, A_1^\top)\}$ is LI; **Choice B** ($Y = Q, X = T (Q^{-1})^\top$) succeeds whenever $\{(T^\top A_0, B_0^\top), (T^\top A_1, B_1^\top)\}$ is LI.
   - If both fail, the two linear dependencies produce nonzero combinations $A_* = g_A(0) A_0 + g_A(1) A_1$ (eliminating $B$, with $T^\top A_* = 0$) and $B_* = g_B(0) B_0 + g_B(1) B_1$ (eliminating $A$, with $T B_* = 0$) with invertible $2 \times 2$ mixing matrix $(g_A, g_B)$, reducing the system to $\langle A_*, X \rangle = c_A$ and $\langle B_*, Y \rangle = c_B$. Diagonalize $L T R^\top = D = \mathrm{diag}(I_{r_0}, 0_s)$ (`exists_diag_normal_form`, $r_0 + s = m$). Since $B_* \neq 0$ and $T B_* = 0$, $s \ge 1$; combined with $s \neq 1$, we have **$s \ge 2$** ($r_0 + 2 \le m$). Setting $A' := (L^{-1})^\top A_*$ and $B' := (R^{-1})^\top B_*$, the identities $D^\top A' = 0$ and $D B' = 0$ force rows $0, \dots, r_0 - 1$ of both $A'$ and $B'$ to vanish, so we can pick nonzero rows $u := A'_{i_A}$ and $w := B'_{i_B}$ with $i_A, i_B \ge r_0$. Pick $v \in K^m$ with $u \cdot v = c_A$ and $v \notin \mathrm{span}\{w\}$ ($\dim \ker(u^\top) = m - 1 \ge 2 > 1$), then pick $z \in K^m$ with $w \cdot z = c_B$ and $v \cdot z = 0$. Since $r_0 + 2 \le m$, `exists_dual_orth_block` builds $E_X, E_Y \in K^{r_0 \times m}$ with $E_X E_Y^\top = I_{r_0}$, $E_X z = 0$, and $E_Y v = 0$. **Vertically stacking rows** into $m \times m$ matrices — setting the top $r_0$ rows of $X'$ to $E_X$, row $i_A \ge r_0$ of $X'$ to $v$, and all other rows of $X'$ to $0$, and similarly top $r_0$ rows of $Y'$ to $E_Y$, row $i_B \ge r_0$ of $Y'$ to $z$, and all other rows to $0$ — yields $X' (Y')^\top = D$, $\langle A', X' \rangle = u \cdot v = c_A$, and $\langle B', Y' \rangle = w \cdot z = c_B$; returning $X := L^{-1} X', Y := R^{-1} Y'$ solves the original system. $\square$

---

### 1.3 Proof Architecture of Theorem 1.1 (`Track41Rect.lean`)

Let $4 \le m < b$, $d = b - m \ge 1$, and let $z_0 + W \subseteq (K^{m \times b})^2$ have $\mathrm{codim}(W) \le d + 3$. If $\mathrm{codim}(W) \le d + 2$, `Track37.matmul_surjective_of_codim_le_b_sub_m_add_2` applies immediately, so assume $\mathrm{codim}(W) = d + 3$ and write $W$ as the kernel of $d + 3$ linearly independent pairs $(U_r, V_r) \in (K^{m \times b})^2$ ($r = 0, \dots, d + 2$):
$$\langle U_r, X \rangle + \langle V_r, Y \rangle = c_r.$$
Let $S_U := \mathrm{span}\{U_r\}$ and $S_V := \mathrm{span}\{V_r\}$. `matmul_surjective_of_codim_le_b_sub_m_add_3` (`Track41Rect.lean:3927`) closes all cases in three clean stages:

1. **Unconditional `rank(T) = m - 1` Closure (`matmul_rank_m_sub_1_codim_b_sub_m_add_3`, `Track41Rect.lean:2678`):**
   If $\dim \ker(T) = 1$, diagonalize $L T R^\top = D = \mathrm{diag}(I_{r_0}, 0_1)$ with $r_0 := m - 1 \ge 3$ and transform $(U_r^{(t)}, V_r^{(t)}) := ((L^{-1})^\top U_r, (R^{-1})^\top V_r)$. Split each transformed constraint vertically into top $r_0$ rows $(\mathrm{topU}_r, \mathrm{topV}_r) \in (K^{r_0 \times b})^2$ and bottom row $(\mathrm{botA}_r, \mathrm{botB}_r) \in (K^b)^2$, and seek $X' = \begin{bmatrix} X_1 \\ x^\top \end{bmatrix}, Y' = \begin{bmatrix} Y_1 \\ y^\top \end{bmatrix}$ ($X_1, Y_1 \in K^{r_0 \times b}, x, y \in K^b$) with $X_1 Y_1^\top = I_{r_0}$, $X_1 y = 0$, $Y_1 x = 0$, $x \cdot y = 0$. Row-reduce via $E_1 \in \mathrm{GL}_{d+3}(K)$ on $(\mathrm{topU}, \mathrm{topV})$ into $q_{\mathrm{top}}$ LI top pairs and $k_{\mathrm{bot}} = d + 3 - q_{\mathrm{top}}$ LI pure-bottom pairs $(a_{\mathrm{bot}}, b_{\mathrm{bot}})$:
   - *If $k_{\mathrm{bot}} = 0$:* set $x = y = 0$ and solve the $q_{\mathrm{top}} = d + 3 = (b - r_0) + 2$ constraints on $(r_0, b)$ for target $I_{r_0}$ via Track 37 (`matmul_from_li_constraints_le_b_sub_m_add_2`).
   - *If $k_{\mathrm{bot}} \ge 1$:* row-reduce the pure-bottom pairs on $b_{\mathrm{bot}}$ via $E_2$ into $t$ LI $b$-vectors $(a_{\mathrm{mix}}, b_{\mathrm{mix}})$ and $p_X := k_{\mathrm{bot}} - t$ pure-$X$ bottom vectors $(a_{\mathrm{pure}}, 0)$ ($a_{\mathrm{pure}}$ LI).
     - *Subcase 2a ($p_X = 0$, $t = k_{\mathrm{bot}} \ge 1$; `matmul_rank_m_sub_1_one_side_zero`, `L2443`):* Set $x = 0$. Apply `Track20.row_filtration_hitting_subspace` to $\mathrm{span}(U_1)$ to get $H_1 \le K^b$ ($\dim H_1 \le q_{\mathrm{top}}$). Since $\dim \ker(\mathrm{dotLin}\ b_{\mathrm{bot}}) = b - k_{\mathrm{bot}} = (m - 3) + q_{\mathrm{top}} \ge q_{\mathrm{top}} + 1 > \dim H_1$, pick $y \notin H_1$ with $b_{\mathrm{bot}} \cdot y = c_{\mathrm{bot}}$. Using `exists_hyperplane_dual_pair`, build $E_X, E_Y \in K^{(b-1) \times b}$ ($E_X E_Y^\top = I_{b-1}$, $E_X y = 0$) and parameterize $X_1 = \tilde{X} E_X$, $Y_1 = \tilde{Y} E_Y + \hat{y} y^\top$. Because $y \notin H_1$, the $q_{\mathrm{top}}$ triples $((U_1 E_X^\top, V_1 E_Y^\top), V_1 y)$ remain LI; row-reducing on $V_1 y$ leaves $q_{\mathrm{core}} \le d + 2 = (b - 1) - r_0 + 2$ LI constraints on $(r_0, b - 1)$ for target $I_{r_0}$ (solved by Track 37), after which $\hat{y} \in K^{r_0}$ absorbs the $s_{\mathrm{free}}$ top rows.
     - *Subcase 2b ($t = 0$, $p_X = k_{\mathrm{bot}} \ge 1$):* Exact $(X, Y)$ swap of Subcase 2a ($y = 0$).
     - *Subcase 2c ($p_X \ge 1$ and $t \ge 1$, so $k_{\mathrm{bot}} \ge 2$ and $q_{\mathrm{top}} \le d + 1$):* Build Track 20 hitting subspaces $H_1$ for $S_U^{\mathrm{top}} = \pi_1(S_{\mathrm{top}})$ and $H_2$ for $S_{V0}^{\mathrm{top}} = \{V : (0, V) \in S_{\mathrm{top}}\}$ ($\dim H_1 + \dim H_2 \le q_{\mathrm{top}}$). Pick $x \notin \mathrm{span}(b_{\mathrm{mix}}) + H_2$ with $a_{\mathrm{pure}} \cdot x = c_{\mathrm{pure}}$ ($b - p_X > t + \dim S_{V0}^{\mathrm{top}}$), then pick $y \notin H_1$ with $b_{\mathrm{mix}} \cdot y = c_{\mathrm{mix}} - a_{\mathrm{mix}} \cdot x$ and $x \cdot y = 0$ ($b - (t + 1) > q_{\mathrm{top}} \ge \dim H_1$). Using `exists_orth_complement_dual_pair`, build $E_X, E_Y \in K^{(b-2) \times b}$ ($E_X E_Y^\top = I_{b-2}$, $E_X y = 0$, $E_Y x = 0$) and set $X_1 = \tilde{X} E_X + \hat{x} x^\top$, $Y_1 = \tilde{Y} E_Y + \hat{y} y^\top$. Because $y \notin H_1$ and $x \notin H_2$, the $q_{\mathrm{top}}$ quadruples $((U_1 E_X^\top, V_1 E_Y^\top), (U_1 x, V_1 y))$ remain LI. Row-reducing on $(U_1 x, V_1 y)$ leaves $q_{\mathrm{core}} \le d + 1$ LI constraints on $(r_0, b - 2)$ for target $I_{r_0}$ — solved for $d = 1$ ($b - 2 = r_0$, $q_{\mathrm{core}} \le 2$) by `matmul_mm_codim2_surjective_of_isUnit` ($r_0 \ge 3$), and for $d \ge 2$ ($(b - 2) - r_0 + 2 = d + 1$) by Track 37 — after which $(\hat{x}, \hat{y}) \in (K^{r_0})^2$ absorbs the $s_{\mathrm{free}}$ rows.

2. **Left/Right Split Closure (`dim S_V ≤ d` or `dim S_U ≤ d`; `matmul_surjective_from_left_split_lt_b`, `Track41Rect.lean:82`):**
   Assuming now $\dim \ker(T) \neq 1$: suppose $\dim S_V \le d$ (the case $\dim S_U \le d$ follows by swapping $(X, Y, T) \mapsto (Y, X, T^\top)$).
   - Let $K_Y := \{Y : (0, Y) \in W\}$ and $W_X := \pi_1(W)$. Then $K_Y^\perp = S_V$ has $\dim K_Y^\perp \le d$.
   - Apply `Track20.row_filtration_hitting_subspace` to $K_Y^\perp$ to obtain $H \le K^b$ with $\dim H \le \dim K_Y^\perp \le d$ such that every nonzero $M \in K_Y^\perp$ has a nonzero row in $H$.
   - Project modulo $H$ onto $K^{b'}$ ($b' := b - \dim H \ge m$). Since $\mathrm{codim}(W_X \bmod H) \le \mathrm{codim}(W_X) = (d + 3) - \dim K_Y^\perp = b - m + 3 - \dim K_Y^\perp < b - \dim H = b'$ (using $m \ge 4$), `affine_sheet_full_row_rank_lt_b` produces $w_1 \in W$ such that $X := (z_0 + w_1)_1$ has linearly independent rows modulo $H$.
   - Consequently $\Phi : K_Y \to K^{m \times m}$, $Y \mapsto X Y^\top$ is surjective: any nonzero $M \in (\mathrm{range}\,\Phi)^\perp$ would yield $M^\top X \in K_Y^\perp \setminus \{0\}$, whose nonzero row in $H$ gives a nontrivial linear dependence among the rows of $X$ modulo $H$, contradiction. Choosing $Y_2 \in K_Y$ with $X Y_2^\top = T - X (z_0 + w_1)_2^\top$ yields $w_1 + (0, Y_2) \in W$ hitting $T$.

3. **Coupled Case (`dim ker T ≠ 1`, `dim S_U ≥ d + 1`, `dim S_V ≥ d + 1`; `Track41Rect.lean:3563, 4057`):**
   - **Case 1 ($\exists v \in K^b$ with $\dim(S_U \cdot v) \ge 2$; `matmul_case_rank_ge_d_add_1_U`, `L3563`) — and Case 2 symmetrically on $S_V$:**
     - Let $S_{\mathrm{pureY}} := \{W : (0, W) \in S_{UV}\}$. Since $\dim S_{UV} = d + 3$ and $\dim S_U \ge d + 1$, $\dim S_{\mathrm{pureY}} \le 2$.
     - **Obstruction avoidance (`exists_two_dim_obstruction_for_le_two_dim`, `L3609`):** Construct a subspace $H_2 \le K^b$ with $\dim H_2 \le 2$ such that any $V_* \in S_{\mathrm{pureY}}$ whose rows all lie in a subspace $N \le K^b$ with $N \cap H_2 = \{0\}$ must be $V_* = 0$.
     - **Greedy separation & finite-difference avoidance (`greedy_subspace_separation`, `exists_avoiding_d_subspace_2d`, `L3610, L3624`):** Pick a linearly independent $d$-tuple $n_0$ attaining $\dim(\mathrm{evalOnTuple}(n_0)(S_U)) \ge d + 1$ (selecting $U_{\mathrm{sub}} \subseteq S_U$ of size $d + 1$ with LI evaluations on $n_0$), then perturb $n_0$ via the characteristic-free alternating finite-difference determinant identity (`alt_sum_det_shift_eq_zero`, `L238`) to a linearly independent $d$-tuple $n$ satisfying **both** $\mathrm{span}(n) \cap H_2 = \{0\}$ **and** linear independence of `evalOnTuple n` on $U_{\mathrm{sub}}$.
     - Extend $n$ to the first $d$ rows of $P \in \mathrm{GL}_b(K)$, set $U'_r := U_r P^\top = [U_{L,r} \mid U_{R,r}]$ and $V'_r := V_r P^{-1} = [\,\cdot \mid V_{R,r}]$, and row-reduce via $E \in \mathrm{GL}_{d+3}(K)$ on $U_L$ into a linearly independent prefix of length $\mathrm{rk} \ge d + 1$ and $q := d + 3 - \mathrm{rk} \le 2$ bottom rows $(U_{R,\mathrm{bot}}, V_{R,\mathrm{bot}})$ with $U'_{L,\mathrm{bot}} = 0$.
     - **Residual independence (`hbot_li`, `L3685`):** Any linear relation among the $q$ bottom pairs $(U_{R,\mathrm{bot}}, V_{R,\mathrm{bot}})$ pulls back to $(U_*, V_*) \in S_{UV}$ with $U_* P^\top = [0 \mid 0] = 0$ (so $U_* = 0$ and $V_* \in S_{\mathrm{pureY}}$) and the right $m$ columns of $V_* P^{-1}$ equal to $0$, forcing every row of $V_*$ into $\mathrm{span}(n)$; since $\mathrm{span}(n) \cap H_2 = \{0\}$, the obstruction property forces $V_* = 0$. Thus $(U_{R,\mathrm{bot}}, V_{R,\mathrm{bot}})$ are linearly independent!
     - Solve the $q \le 2$ residual square constraints on $(X_R, Y_R) \in (K^{m \times m})^2$ for target $T$ via $q = 0$ (trivial), `matmul_mm_codim1_surjective` ($q = 1$), or `matmul_mm_codim2_surjective_unless_rank_m_sub_1` ($q = 2$, using $\dim \ker(T) \neq 1$). Finally absorb the first $\mathrm{rk}$ rows via $X_L \in K^{m \times d}$ (`matDot_surj_of_li`) and assemble $X := [X_L \mid X_R] P$, $Y := [0 \mid Y_R] (P^{-1})^\top$.
   - **Case 3 (both $S_U$ and $S_V$ have pointwise rank $\le 1$; `Track41Rect.lean:4076`):**
     By `rank_one_rigidity_subspace`, $U_r = a w_r^\top$ and $V_r = b_v z_r^\top$ for nonzero $a, b_v \in K^m$ and linearly independent pairs $(w_r, z_r) \in (K^b)^2$ with $\dim \mathrm{span}\{w_r\} \ge 2$. Extend $a, b_v$ to row $0$ of $L, R \in \mathrm{GL}_m(K)$ and set $T' := L T R^\top$. Since $d + 3 \le b - 1$ ($m \ge 4$), `kb_hits_nonzero_target_of_codim_le_b_sub_1` (`L1771`) finds nonzero $x_0, y_0 \in K^b$ with $x_0 \cdot y_0 = T'_{00}$ and $w_r \cdot x_0 + z_r \cdot y_0 = c_r$; `schur_extend_mb` extends $(x_0, y_0)$ to $(X', Y') \in (K^{m \times b})^2$ with $X' (Y')^\top = T'$, and $(L^{-1} X', R^{-1} Y')$ solves the original system. $\square$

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
   For any $t \ge 1$, any $\mathbb{F}_4$-sound encoding `(F, Clauses)`, any `GhostRefutation` `pf`, and any $\mathbb{F}_4$-linear projection $\pi : \mathbb{F}_4^n \to (\mathbb{F}_4^b \times \mathbb{F}_4^b)^t$ ($b \in \{9, 11\}$) satisfying both:
   - **variety projection surjectivity:** every $f \in (Q_b^{-1}(0))^t$ lifts to some $z \in \mathrm{variety}_{\mathbb{F}_4}(F)$ with $\pi(z) = f$; and
   - **first-capture confinement:** for every first-capture seam step $u$ of `pf`, every $z \in \mathrm{sheet}_{\mathbb{F}_4}(\mathrm{pf.lines}[u])$ satisfies $Q_b(\pi(z)_i) = 0$ for all $i < t$,
   plugging `hyperbolic_b9_f4_cover_ge_65695` (`L = 65695`, `4^8 + 1 = 65537`) and `hyperbolic_b11_f4_cover_ge_1049205` (`L = 1049205`, `4^{10} + 1 = 1048577`) into `Track31.hyperbolic_prod_cover_lb_general` and `Track31.seam_conservation_cover` yields `≥ 65695 · 65537^{t - 1}` (at $b = 9$) and `≥ 1049205 · 1048577^{t - 1}` (at $b = 11$) first-capture seam steps. (Without first-capture confinement, an unconfined refutation can have as few as a single first-capture seam step; each theorem is therefore paired directly with `Track31.exists_satisfiable_confined_tblock_seam_refutation` at $b = 9$ and $b = 11$ to certify non-vacuity — including `variety (ZMod 2) F = ∅`, variety projection surjectivity, and first-capture confinement — inside the Lean kernel.)
2. **Upgraded General-`(m, b)` (`4 ≤ m < b`), Exact `minAvoidCodim(4, b, F4) = b` / `(4, 5) = 5` Induced Bounds, & Upgraded `(5, 6)` / `(6, 7)` Rectangular `𝔽₄`-Sound `Res(⊕)` Lower Bounds (`res_xor_f4_rect_matmul_m4_upgraded_width_and_count`, `res_xor_f4_matmul_m4_exact_threshold`, `res_xor_f4_matmul_45_exact_lb`, `res_xor_f4_matmul_56_upgraded_lb`, `res_xor_f4_matmul_67_upgraded_lb`):**
   Applying `matmul_surjective_of_codim_le_b_sub_m_add_3` to the target $T_0 = \omega E_{00} \in \mathbb{F}_4^{m \times m}$ (whose fiber $\{(X, Y) \in \mathbb{F}_4^{m \times b} \times \mathbb{F}_4^{m \times b} : X Y^\top = T_0\}$ lies in `variety F4 {rectMatmulUnsatPoly m b}` via `Track31.rectMatmulUnsatPoly_f4_contains_fiber`) forces every `𝔽₄`-sound input clause $C$ with nonempty falsifier sheet `(sheet F4 C).Nonempty` to have codimension and literal width $\ge b - m + 4$; by Boolean base-change invariance (`Track31.sheet_eq_affine_and_codim_invariance`), every refutation has $\ge 2^{b - m + 4}$ input-clause lines, and `matmul_rect_sheet_cover_lb_m4` gives $\ge 4^{b - m + 4}$ for `𝔽₄`-domain avoiding covers. Instantiating at $(m, b) = (4, b)$ (`b ≥ 5`), $(4, 5)$, $(5, 6)$, and $(6, 7)$ pairs exact `minAvoidCodim(4, b, F4) = b` / `minAvoidCodim(4, 5, F4) = 5` with the induced lower bounds `b / 2^b / 4^b` and `5 / 32 / 1024` (and upgraded `5 / 32 / 1024` at `(5, 6)` and `(6, 7)`). These are induced lower bounds only (e.g., `Track31.lean:4569–4575` already gives `≥ 50` on the 10-bit cube, and no matching cover or refutation upper bound is claimed here). $\square$
