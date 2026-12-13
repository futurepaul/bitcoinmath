# Track 12 (`Track 8B`) — Complete Proof Draft

This document records the complete mathematical proofs formalized cleanly in [Track12.lean](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track12.lean) (`8,257` lines, Lean `v4.36.0` + Mathlib4, zero `sorry`, zero custom `axiom`, zero `native_decide`).

---

## Part I — Frontier A: Polarized Orthogonal-Pair Step B (`2√h → √(2h)` Purely Over $\mathbb{F}_2$)

### 1. Where the Overall $\sqrt{2}$ Dimension Gain Comes From (`1/8 → 1/4` Threshold)

In Track 8, given a codimension-$h$ subspace $V \le \mathbb{F}_2^{n\times n} \times \mathbb{F}_2^{n\times n}$, Step B enforced the decoupled product-form condition $(A, 0) \in V$ and $(0, B) \in V$ using independent one-sided cuts on $A$ and $B$, losing $2\lceil\sqrt{h}\rceil$ dimensions ($k = n - 2\lceil\sqrt{h}\rceil$). Track 12 improves the dimension loss by **one overall factor of $\sqrt{2}$** — from $2\lceil\sqrt{h}\rceil$ down to $\lceil\sqrt{2h}\rceil$, purely over $\mathbb{F}_2$ with zero field extension and zero logarithmic overhead — which **doubles** the asymptotic $t/n^2$ threshold from $1/8$ to $1/4$ (for circuit families of size $m = o(n^{9/4})$ under external $R_{\mathbb{F}_2}(\mathrm{MM}_k) \ge k^{9/4}$). This $\sqrt{2}$ improvement is achieved by combining two ingredients:

1. **Polarized constraint splitting** (`polarized_constraint_split`): splitting $h$ coupled constraints into exact budget $h_A + h_B = h$ (instead of projecting $h$ constraints separately onto both $A$ and $B$).
2. **Two-sided simultaneous orthogonal-pair correction** (`stepB_simultaneous_orth_pair_rank_drop` + `stepB_two_sided_correction`): choosing $V_{1A} \perp V_{1B}$ via $g$ and $(g^\top)^{-1}$ in $\mathrm{GL}_n(\mathbb{F}_2)$ so two-sided corrections on $A$ and $B$ annihilate their cross term cleanly.

### 2. Polarized Constraint Splitting (`polarized_constraint_split`, [Track12.lean:5463](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track12.lean#L5463))

Let $\pi_B : V \to \mathbb{F}_2^{n\times n}$ be the projection $(A, B) \mapsto B$. Define:
- $V_A := \{ A \in \mathbb{F}_2^{n\times n} \mid (A, 0) \in V \} \cong \ker \pi_B$, and $H_A := V_A^\perp$ under `matDot`.
- $V_B := \operatorname{im} \pi_B = \{ B \mid \exists A,\ (A, B) \in V \}$, and $H_{B^\top} := (V_B^\top)^\perp$.

By Rank-Nullity on $\pi_B$:
$$\dim V = \dim V_A + \dim V_B = (n^2 - \dim H_A) + (n^2 - \dim H_{B^\top}),$$
so **EXACTLY**:
$$h_A + h_B = \dim H_A + \dim H_{B^\top} = 2n^2 - \dim V = h.$$
Moreover, picking any $\mathbb{F}_2$-linear section $\Lambda : \mathbb{F}_2^{n\times n} \to \mathbb{F}_2^{n\times n}$ of $\pi_B$ on $V_B$ (extended by $0$ on a complement of $V_B$) gives:
- $(A, 0) \in V$ for all $A \in H_A^\perp$, and
- $(\Lambda(B), B) \in V$ for all $B$ with $B^\top \in H_{B^\top}^\perp$.

Therefore, for ANY embeddings $\Phi_A : \mathbb{F}_2^{k_1\times k_2} \to H_A^\perp$, $\Phi_B : \mathbb{F}_2^{k_2\times k_3} \to \{B \mid B^\top \in H_{B^\top}^\perp\}$, and outer projection matrices $P \in \mathbb{F}_2^{k_1\times n}, Q \in \mathbb{F}_2^{n\times k_3}$ satisfying the exact extraction identity
$$P \cdot \bigl(\Phi_A(X)\,\Phi_B(Y)\bigr) \cdot Q = X Y \qquad (\forall X, Y),$$
the **coupled** linear embedding
$$\Phi(X, Y) := \bigl(\Phi_A(X) + \Lambda(\Phi_B(Y)),\ \Phi_B(Y)\bigr)$$
lies **ENTIRELY INSIDE $V$**, and its projected matrix product is:
$$P \cdot \bigl(\Phi_A(X) + \Lambda(\Phi_B(Y))\bigr)\Phi_B(Y) \cdot Q = P\,\Phi_A(X)\,\Phi_B(Y)\,Q + P\bigl(\Lambda(\Phi_B(Y))\,\Phi_B(Y)\bigr)Q = X Y + \underbrace{P\bigl(\Lambda(\Phi_B(Y))\,\Phi_B(Y)\bigr)Q}_{g(Y)}.$$

### 3. Polarized Degree-2 Bridge (`deg2_mc_polarized_f2mmRect_tensor_rank_le`, [Track12.lean:4322](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track12.lean#L4322))

Let $f_{ij}(X, Y) = (XY)_{ij} + g_{ij}(Y)$ be computed by an `IsDegLeProgram 2` circuit of size $m$. For ANY $(X, 0)$ and $(0, Y)$:
$$\mathrm{polarForm}(f_{ij})\bigl((X, 0), (0, Y)\bigr) = f_{ij}(X, Y) + f_{ij}(X, 0) + f_{ij}(0, Y) + f_{ij}(0, 0).$$
Since $g_{ij}$ depends ONLY on $Y$, $g_{ij}(Y) + g_{ij}(0) + g_{ij}(Y) + g_{ij}(0) = 0$ in $\mathbb{F}_2$. Thus the pure-$Y$ perturbation $g(Y)$ **cancels identically**, leaving exact $(XY)_{ij}$ in the span of $m$ rank-$\le 2$ alternating forms (`deg2_program_polarForm_span`), which yields an explicit bilinear decomposition of rank $\le 2m$:
$$R_{\mathbb{F}_2}(\mathrm{MM}_{k_1, k_2, k_3}) \le 2\,\mathrm{mcSize}(C).$$

(We also formalize the standard non-asymptotic cyclic-Kronecker rectangular-to-square symmetrization of Schönhage (1981) / Bürgisser–Clausen–Shokrollahi (1997) in `f2MMTensorRank_cube_le_rect`, [Track12.lean:4299](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track12.lean#L4299): $R_{\mathbb{F}_2}(\mathrm{MM}_{pkq}) \le R_{\mathbb{F}_2}(\mathrm{MM}_{p,k,q})^3$.)

### 4. Simultaneous Orthogonal-Pair `GL_n(𝔽₂)` Counting (`stepB_simultaneous_orth_pair_rank_drop`, [Track12.lean:4860](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track12.lean#L4860))

Let $\mathrm{GL}_2(n) = \{ g \in \mathbb{F}_2^{n\times n} \mid \det g = 1 \}$, and consider the dual bijection $g \mapsto (g^\top)^{-1}$ (`gl2DualEquiv`).
- **Key orthogonality identity (`gl2_col_dot_dual_eq_zero`):** Since $((g^\top)^{-1})^\top g = g^{-1} g = I_n$, column $i$ of $g$ is orthogonal to column $j$ of $(g^\top)^{-1}$ for ALL $i \ne j$.
- Choose $V_{1A} = \operatorname{span}\{\operatorname{col}_0(g), \dots, \operatorname{col}_{a_{2A}-1}(g)\}$ and $V_{1B} = \operatorname{span}\{\operatorname{col}_{a_{2A}}((g^\top)^{-1}), \dots, \operatorname{col}_{a_{2A}+a_{2B}-1}((g^\top)^{-1})\}$, where $a_{2A} + a_{2B} \le n$. Then **$V_{1A} \perp V_{1B}$ holds deterministically for every $g \in \mathrm{GL}_2(n)$!**
- **Exact `ℕ` fiber bound (`gl2_first_cols_in_subspace_card_le`):** By induction on the prefix length $m$ (`card_linIndep_prefix_in_subspace`), for any subspace $K \le \mathbb{F}_2^n$ of dimension $d$:
  $$\bigl|\{g \in \mathrm{GL}_2(n) \mid \forall i < a,\ \operatorname{col}_i(g) \in K\}\bigr| \cdot 2^{a(n-d)} = \prod_{j < a}\bigl(2^d - 2^j\bigr)2^{n-d} \prod_{j \ge a}(2^n - 2^j) \le \prod_{j=0}^{n-1}(2^n - 2^j) = |\mathrm{GL}_2(n)|.$$
  By `gl2DualEquiv` and column permutation (`gl2_dual_shifted_cols_in_subspace_card_le`), the exact same marginal bound holds for columns $[a_{2A}, a_{2A}+a_{2B})$ of $(g^\top)^{-1}$.
- **Simultaneous Union Bound over $\Omega = \mathrm{GL}_2(n) \times (\mathbb{F}_2^n)^{a_{1A}} \times (\mathbb{F}_2^n)^{a_{1B}}$:** For each nonzero $M \in H_A$ of rank $r \ge b_A + 1$, the fiber probability of simultaneously satisfying $M^\top u_i = 0$ ($i < a_{1A}$) and $M v_j = 0$ ($j < a_{2A}$) is $\le 2^{-(a_{1A}+a_{2A})r} \le 2^{-(a_{1A}+a_{2A})(b_A+1)}$. Since $0 \notin \mathrm{Bad}_A$, $|\mathrm{Bad}_A| \le 2^{h_A} - 1 < 2^{h_A}$. Hence whenever $h_A + 1 \le (a_{1A}+a_{2A})(b_A+1)$ and $h_B + 1 \le (a_{1B}+a_{2B})(b_B+1)$:
  $$2\sum_{\omega \in \Omega} \mathrm{cnt}_A(\omega) < |\Omega| \quad\text{and}\quad 2\sum_{\omega \in \Omega} \mathrm{cnt}_B(\omega) < |\Omega| \implies \exists \omega \in \Omega,\ \mathrm{cnt}_A(\omega) + \mathrm{cnt}_B(\omega) = 0.$$
  Thus every **surviving** $M \in H_A$ satisfying both $M^\top U_{1A} = 0$ and $M V_{1A} = 0$ has $\operatorname{rank} M \le b_A$, and symmetrically every surviving $N \in H_{B^\top}$ satisfying both $N^\top U_{1B} = 0$ and $N V_{1B} = 0$ has $\operatorname{rank} N \le b_B$.

### 5. Two-Sided Correction, Essential Role of $V_{1A} \perp V_{1B}$, & Zero-Slack Square Extraction (`polarized_stepB_square_extraction_ceilSqrt2`, [Track12.lean:5706](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track12.lean#L5706))

For each side independently (`stepB_two_sided_correction`, [Track12.lean:5201](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track12.lean#L5201)), choosing a max-rank surviving constraint $M^*$ ($\operatorname{rank} M^* \le b$) produces an outer correction subspace $U$ ($\dim U \le \dim U_1 + b$), an inner forbidden subspace $W$ ($\dim W \le b$), and **two** linear correction maps with distinct supports:
- $\Gamma_1 : \mathrm{dataSubspace}(W^\perp) \to \mathrm{corrSubspace}(U)$ (columns in $U$), and
- $\Gamma_2 : \mathrm{dataSubspace}(W^\perp) \to \mathrm{dataSubspace}(V_1)$ (rows in $V_1$),

such that $A_0 + \Gamma_1(A_0) + \Gamma_2(A_0) \in H^\perp$ for every $A_0 \in \mathrm{dataSubspace}(W^\perp)$.

Setting $\Phi_A(X) = L X S + C_1 + C_2$ (with $C_1 = \Gamma_{A1}(LXS) \in \mathrm{corrSubspace}(U_A)$, $C_2 = \Gamma_{A2}(LXS) \in \mathrm{dataSubspace}(V_{1A})$) and $\Phi_B(Y) = T Y R + D_1 + D_2$ (with $D_1^\top \in \mathrm{corrSubspace}(U_B)$ and $D_2^\top \in \mathrm{dataSubspace}(V_{1B})$, i.e., columns of $D_2$ in $V_{1B}$):
- Choosing $P, L$ with $PL = I_{k_1}$ and rows of $P$ in $U_A^\perp$ kills $P C_1 = 0$, giving $P\,\Phi_A(X) = X S + P C_2$.
- Choosing $R, Q$ with $RQ = I_{k_3}$ and columns of $Q$ in $U_B^\perp$ kills $D_1 Q = 0$, giving $\Phi_B(Y)\,Q = T Y + D_2 Q$.
- Expanding the product gives four terms ([Track12.lean:5692–5696](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track12.lean#L5692-L5696)):
  $$P\bigl(\Phi_A(X)\,\Phi_B(Y)\bigr)Q = X(ST)Y + X(S D_2)Q + P(C_2 T)Y + P(C_2 D_2)Q.$$
  1. Choosing $S, T$ via `exists_inner_dual_lists_gen` with $S T = I_{k_2}$, **rows of $S$ in $(W_A + V_{1B})^\perp$**, and **columns of $T$ in $(W_B + V_{1A})^\perp$** guarantees $S D_2 = 0$ ([Track12.lean:5677–5681](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track12.lean#L5677-L5681)) and $C_2 T = 0$ ([Track12.lean:5682–5686](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track12.lean#L5682-L5686)), costing inner dimension $\dim(W_A + V_{1B}) + \dim(W_B + V_{1A}) \le (b_A + a_{2B}) + (b_B + a_{2A})$.
  2. **The orthogonality $V_{1A} \perp V_{1B}$ is ESSENTIAL to annihilate the correction–correction cross term $C_2 D_2 = 0$** ([Track12.lean:5687–5691](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track12.lean#L5687-L5691)): every row of $C_2$ lies in $V_{1A}$ and every column of $D_2$ lies in $V_{1B}$, so $(C_2 D_2)_{ij} = \langle \mathrm{row}_i(C_2), \mathrm{col}_j(D_2)\rangle = 0$! Without $V_{1A} \perp V_{1B}$, $P(C_2 D_2)Q$ would corrupt $XY$ with an arbitrary bilinear error term.

Now let $M := \lceil\sqrt{2h}\rceil$ (so $2h \le M^2$). Following [Track12.lean:5710–5765](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track12.lean#L5710-L5765), we handle the boundary cases cleanly before dividing by $M$:
- **Case $h = 0$:** Then $M = 0$, $k = n$, $V = \top$; take $\Phi_A = \Phi_B = \mathrm{id}$, $\Lambda = 0$, $P = Q = I_n$.
- **Case $M \ge n$:** Then $k = n - M = 0$ in $\mathbb{N}$; $\mathbb{F}_2^{0\times 0}$ is trivial, so $\Phi_A = \Phi_B = \Lambda = 0$, $P = 0$, $Q = 0$ satisfy all conditions vacuously.
- **Main case $h \ge 1$ and $M < n$ (hence $1 \le M < n$):** Define exact integer floor parameters:
  $$b_A := \lfloor h_A / M \rfloor,\quad b_B := \lfloor h_B / M \rfloor,\quad a_{2A} := b_A,\quad a_{2B} := b_B,\quad a_{1A} := M - b_A,\quad a_{1B} := M - b_B.$$
  Since $M \ge 1$ and $2(h_A + h_B) = 2h \le M^2$, we have $b_A + b_B \le \lfloor (h_A + h_B)/M\rfloor$ and $2(b_A + b_B) \le M$ (in particular $b_A \le M, b_B \le M$, and $a_{2A} + a_{2B} = b_A + b_B \le M < n$). Check all four inequalities with **zero off-by-one slack**:
  1. $a_{1A} + a_{2A} = M \implies (a_{1A}+a_{2A})(b_A + 1) = M(\lfloor h_A/M\rfloor + 1) \ge h_A + 1$.
  2. $a_{1B} + a_{2B} = M \implies (a_{1B}+a_{2B})(b_B + 1) = M(\lfloor h_B/M\rfloor + 1) \ge h_B + 1$.
  3. Outer dimensions: $a_{1A} + b_A = M$ and $a_{1B} + b_B = M$.
  4. Inner dimension: $(b_A + a_{2B}) + (b_B + a_{2A}) = 2(b_A + b_B) \le M$.

Thus $k_1 = k_2 = k_3 = n - M = n - \lceil\sqrt{2h}\rceil$. Plugging in Step A ($h = 2t$, where $t = \mathrm{cubicSpanDim}(P)$ or $\mathrm{degQuotDim}(P, 2)$ for affine-stepped unbounded circuits) yields the unconditional Lean theorems:
$$R_{\mathbb{F}_2}\!\bigl(\mathrm{MM}_{n - \lceil\sqrt{4t}\rceil}\bigr) \le 2\,\mathrm{mcSize}(C)$$
(`track12_deg3_mc_f2mm_ge_half_tensor_rank`, [Track12.lean:6008](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track12.lean#L6008); `track12_affine_stepped_unbounded_tensor_rank_le`, [Track12.lean:6029](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track12.lean#L6029)).

**External consequence (with explicit size hypothesis):** Under an external lower bound $R_{\mathbb{F}_2}(\mathrm{MM}_k) \ge k^{9/4}$ (e.g., OpenAI Act I), letting $m = C.\mathrm{mcSize}$, we have $(n - \lceil\sqrt{4t}\rceil)^{9/4} \le 2m$, so $\lceil\sqrt{4t}\rceil \ge \max(0, n - (2m)^{4/9})$ and therefore (using $\sqrt{4t} \ge \lceil\sqrt{4t}\rceil - 1$ for $t \ge 1$ and checking $t = 0$ directly):
$$t \;\ge\; \frac{1}{4}\bigl(\max(0,\ n - 1 - (2m)^{4/9})\bigr)^2.$$
Hence **for every circuit family of size $m = o(n^{9/4})$** (in particular, all quadratic-size families $m = O(n^2)$), $\liminf_{n\to\infty} t/n^2 \ge 1/4$. (Without a size bound such as $m = o(n^{9/4})$, schoolbook $\mathrm{MM}_n$ has $m = n^3$, all wires degree $\le 2$, and $t = 0$.)

### 6. Frontier A Matching Sharp Walls

- **Product-Form Wall at $h = n^2/2$ (`product_form_annihilation_wall_and_polarized_separation`, [Track12.lean:6231](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track12.lean#L6231)):**
  For $n = 2m$, let $V_{\mathrm{prod}} = \{ (A, B) \mid \forall i < 2m, j < m,\ A_{i, m+j} = B_{j, i} \}$.
  - Codimension is $2m^2 = n^2/2$.
  - Any $(A, 0) \in V_{\mathrm{prod}}$ has right half $A_{:, \ge m} = 0$; any $(0, B) \in V_{\mathrm{prod}}$ has top half $B_{< m, :} = 0$. Hence $AB = 0$ identically.
  - Yet the coupled embedding $A = [X \mid Y^\top], B = \begin{bmatrix}Y \\ 0\end{bmatrix}$ lies inside $V_{\mathrm{prod}}$ and satisfies $AB = XY$ (exact $\mathrm{MM}_{2m, m, 2m}$).
  - Matching converse (`product_form_nonzero_below_half_nsq`, [Track12.lean:6354](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track12.lean#L6354)): by `mat_mul_zero_finrank_sum_le` ($\forall A \in V_A, B \in V_B, AB = 0 \implies \dim V_A + \dim V_B \le n^2$), whenever $2h < n^2$ there always exists $(A, 0), (0, B) \in V$ with $AB \ne 0$.
- **Polarized Annihilation Wall at $h = n^2$ (`polarized_annihilation_threshold_exact`, [Track12.lean:6416](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track12.lean#L6416)):**
  When $\operatorname{codim} V < n^2$, `polarized_constraint_split` gives $\dim V_A + \dim V_B = 2n^2 - h > n^2$, so `mat_mul_zero_finrank_sum_le` yields $A \in V_A, B \in V_B$ with $AB \ne 0$. Setting $p = (A, 0) \in V$ and $q = (\Lambda B, B) \in V$ gives $p_1 q_2 + q_1 p_2 = AB \ne 0$. At $h = n^2$, $V_0 = \{(0, B)\}$ annihilates $p_1 q_2 + q_1 p_2$ identically.

---

## Part II — Frontier B: Structured Degree-4 Peeling, Exact Tightness, & Resistance Theorems

### 1. Regime 1: Bounded-Symplectic-Rank Arbitrary-Depth Peeling (`track12_bounded_rank_deg4_tensor_rank_le`, [Track12.lean:6897](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track12.lean#L6897))

A function $f : E \to \mathbb{F}_2$ has **symplectic half-rank $\le r$** (`HasSympHalfRankLe r f`) if
$$f(x) = \sum_{i < r} \ell_i(x)\,m_i(x) + \alpha(x) + c.$$
How this connects to Dickson's (1901) symplectic classification of quadratic forms over $\mathbb{F}_2$:
- `hasSympHalfRankLe_of_symp_normal_form` ([Track12.lean:6551](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track12.lean#L6551)) proves that any quadratic whose `symplectic_linear_basis` normal form has half-rank $r' \le r$ satisfies `HasSympHalfRankLe r`.
- `hasSympHalfRankLe_polarForm_radical_codim_le` ([Track12.lean:6569](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track12.lean#L6569)) proves that any `HasSympHalfRankLe r` function has polar-form radical of codimension $\le 2r$.
- Combining with `symplectic_linear_basis` (which puts any quadratic on $\mathbb{F}_2^N$ into normal form of half-rank $r'$ where the radical codimension equals $2r'$) shows that on $\mathbb{F}_2^N$, `HasSympHalfRankLe r` coincides with Dickson symplectic half-rank $\le r$.

Linear restriction monotonicity (`HasSympHalfRankLe.comp_linear`) is immediate, and `hasSympHalfRankLe_const_on_codim_le` ([Track12.lean:6601](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track12.lean#L6601)) shows that on $K = (\bigcap_{i < r} \ker \ell_i) \cap \ker \alpha$ (codimension $\le r + 1$), $f$ is identically constant $c$, so $f \cdot g$ collapses to `IsDegLe 2` whenever $g$ has `IsDegLe 2`.

For any $r \ge 1$ and any `IsRankBoundedAbove3 r` program $P$ (every gate exceeding degree 3 has at least one operand of half-rank $\le r$), track the two-level potential:
$$\Phi(V) := 2\,\mathrm{degQuotDimOn}(P, 2, V) + (r - 1)\,\mathrm{degQuotDimOn}(P, 3, V).$$
At the earliest wire $N + g$ failing `IsDegLe 2` on $V$, both inputs $u, v$ are `IsDegLe 2` on $V$:
- **Case 1 (wire is `IsDegLe 3` on $V$):** Step A cuts $\le 2$ dimensions; $d_2$ drops by $\ge 1$, $d_3$ does not increase $\implies \Phi$ drops by $\ge 2$.
- **Case 2 (wire is $\neg\mathrm{IsDegLe}\ 3$ on $V$):** Rank-$\le r$ cut takes $\le r + 1$ dimensions and drops wire $N+g$ to `IsDegLe 2` (hence also `IsDegLe 3`), so BOTH $d_2$ and $d_3$ drop by $\ge 1 \implies \Phi$ drops by $\ge 2 + (r-1) = r + 1$.

By strong induction on $\Phi$ (`potential_peel_deg2_deg3`, [Track12.lean:6652](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track12.lean#L6652)), all wires collapse to `IsDegLe 2` on a subspace of codimension $h \le 2 t_{\ge 3} + (r - 1) t_{\ge 4}$. Composing with Frontier A's `track12_subspace_deg2_tensor_rank_le` yields:
$$R_{\mathbb{F}_2}\!\bigl(\mathrm{MM}_{n - \lceil\sqrt{4 t_{\ge 3} + 2(r-1) t_{\ge 4}}\rceil}\bigr) \le 2\,\mathrm{mcSize}(C).$$
At $r = 1$, $2(r - 1) = 0$: **zero** overhead over degree-3 circuits (`track12_rank1_quartic_same_as_deg3_tensor_rank_le`, [Track12.lean:6913](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track12.lean#L6913)).

### 2. Regime 2: Matrix-Aware Block-Submatrix Pullback (`track12_matrix_block_pullback_mm`, [Track12.lean:6964](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track12.lean#L6964))

Given killer subspaces $R_A, W_A, W_B, C_B \le \mathbb{F}_2^n$ and $k \le \min(n - \dim R_A, n - \dim W_A - \dim W_B, n - \dim C_B)$:
- `exists_outer_proj_right_inv_gen` builds $P, L$ ($PL = I_k$, cols of $L$ in $R_A^\perp$) and $R, Q$ ($RQ = I_k$, rows of $R$ in $C_B^\perp$).
- `exists_inner_dual_lists_gen` (handling $\mathbb{F}_2$ self-orthogonality) builds $S, T$ ($ST = I_k$, rows of $S$ in $W_A^\perp$, cols of $T$ in $W_B^\perp$).

Then $(L X S, T Y R) \in \mathrm{blockMatSubspace}(R_A, W_A, W_B, C_B)$ and $P((LXS)(TYR))Q = XY$ identically, pulling $C$ back to an exact $\mathrm{MM}_k$ circuit of identical `mcSize`. Under the strong sufficient hypothesis that `C.program.pullback Φ` satisfies `IsRankBoundedAbove3 r` for every linear map `Φ` landing in `blockMatSubspace RA WA WB CB`, this composes directly with Regime 1 (`track12_block_plus_rank_bounded_deg4_tensor_rank_le`, [Track12.lean:7127](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track12.lean#L7127)).

**$\Theta(n)$ Separation Witness (`row_localized_quartic_separation`, [Track12.lean:7162](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track12.lean#L7162)):** For $n = 2m, 1 \le s \le 2m$, `rowLocQuad m s A * rowLocQuad m s B` embeds `deg4WallFn (s * m)` via an explicit linear coordinate injection $\iota : \mathbb{F}_2^{4sm} \to \mathrm{Mat}_{2m} \times \mathrm{Mat}_{2m}$ (Lean directly exports resistance to every codim-$< sm$ affine subspace on this embedded $4sm$-coordinate domain, and ambient codim-$< sm$ affine resistance follows immediately by projecting onto the $4sm$ active coordinates), yet taking $R_A = \operatorname{span}\{e_0, \dots, e_{s-1}\}$ ($\dim R_A = s$) kills it identically while preserving exact $\mathrm{MM}_{2m - s}$.

### 3. Regime 3: Exact Per-Gate Tightness & Separated-Quartic Resistance Theorems

1. **Matching Sharp Lower Bound — $c_{4\to 2}(r) = r + 1$ (`deg4_wall_to_deg2_resists_le_r_cuts`, [Track12.lean:7422](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track12.lean#L7422)):**
   On $\mathbb{F}_2^{4r+2}$, let $\widehat{w}_r(z) = (A_r(z_{<4r}) + z_{4r})(B_r(z_{<4r}) + z_{4r+1})$. Suppose $K \le \mathbb{F}_2^{4r+2}$ has codimension $\le r$ ($\dim K \ge 3r + 2$) and $\widehat{w}_r(\cdot + s)|_K$ has `IsDegLe 2`. Let $\pi_K : K \to \mathbb{F}_2^{4r}$ project onto the first $4r$ coordinates, with $Z = \operatorname{im}\pi_K$.
   - *Case 1 ($\dim \ker \pi_K < 2$):* Then $\dim Z \ge 3r + 1$, so $4r - \dim Z < r$. Subtracting the degree-$\le 3$ cross terms shows $A_r B_r(\pi_K \cdot + \pi s)$ has `IsDegLe 3` on $K$, hence (via a linear section of $\pi_K$) on $Z$, contradicting Track 8's `deg4_wall_affine_subspace_resists_lt_r_cuts`.
   - *Case 2 ($\dim \ker \pi_K = 2$):* Then $e_{4r}, e_{4r+1} \in K$ and $\dim Z \ge 3r$. Differentiating along $e_{4r}$ and $e_{4r+1}$ forces BOTH $B_r(\pi_K \cdot + \pi s) + (\cdot + s)_{4r+1}$ and $A_r(\pi_K \cdot + \pi s) + (\cdot + s)_{4r}$ to have `IsDegLe 1`, so $Z$ is totally isotropic for $A_r + B_r = \mathrm{sympQuad}_{4r, 2r}$. By `isotropic_finrank_le_half`, $\dim Z \le 2r < 3r$, contradiction.
2. **Separated Full-Rank $(A, B)$ Resistance vs. Half-$n$ Killing (`separated_full_rank_quartic_dichotomy`, [Track12.lean:7847](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track12.lean#L7847)):**
   For $n = 2m$, `fullMatQuad m` is linearly equivalent to $\mathrm{sympQuad}_{4m^2, 2m^2}$, whose max isotropic dimension is $2m^2 = n^2/2$. Hence for ANY pair of **separate** injective linear maps $\Phi_A, \Phi_B : \mathrm{Mat}_k \to \mathrm{Mat}_{2m}$ with $2k^2 > n^2$, both $\mathrm{fullMatQuad} \circ \Phi_A$ and $\mathrm{fullMatQuad} \circ \Phi_B$ have nonvanishing polar forms, so `sep_prod_not_isDegLe_three` proves exact degree 4 (`¬ IsDegLe 3`). At $k = m = n/2$, the even-index submatrix embedding kills `fullMatQuad` identically while satisfying $P((LXS)(TYR))Q = XY$. *(Note: This theorem is scoped to separate $(\Phi_A(X), \Phi_B(Y))$ embeddings, does not address mixed/polarized embeddings, and leaves the intermediate range $n/2 < k \le n/\sqrt{2}$ open.)*
3. **Existence of Delocalized Resistant Quadratic Against Full-Rank Sandwich Embeddings (`exists_delocalized_separated_quartic_resisting_submatrix_mm`, [Track12.lean:8173](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track12.lean#L8173)):**
   Parameterize homogeneous strictly-upper-triangular quadratics $q_c(v) = \sum_{i < j} c_{ij} v_i v_j$ on $\mathbb{F}_2^{n^2}$. For any injective linear $\Psi : \mathbb{F}_2^d \to \mathbb{F}_2^M$, the linear restriction map $\mathrm{Res}_\Psi : (\mathrm{UpperIdx}_M \to \mathbb{F}_2) \to (\mathrm{UpperIdx}_d \to \mathbb{F}_2)$ is **surjective** (pull back any target $q_t$ via a linear left-inverse of $\Psi$ and take its `polarMatrix`, which matches its `polarForm` by `upperQuad_polarForm_eq_of_isDegLe_two`). Hence for each of the $\le 2^{2kn}$ full-rank pairs $(L, S)$ (with $d = k^2$), the bad set where $q_c(LXS)$ becomes affine has size $\le |\mathcal{C}| / 2^{\binom{k^2}{2}}$. Whenever $2kn < \binom{k^2}{2}$ (nonvacuous for $k \le n$, asymptotically $k \gtrsim (4n)^{1/3}$), the union bound leaves a $c^*$ avoiding every full-rank $(L, S)$, and `sep_prod_not_isDegLe_three` proves $q_{c^*}(LXS) \cdot q_{c^*}(TYR)$ stays exact degree 4 for EVERY full-rank sandwich embedding $(L, S, T, R)$. *(Note: This establishes resistance of a single separated quartic against full-rank sandwich embeddings, not a universal circuit obstruction or impossibility of arbitrary affine restrictions; whether delocalized high-rank quartic circuits can be peeled by more general restrictions remains open.)*

---

## References

- **J. Alman & B. Li** (2026), *Asymptotic Rank Speedup Theorems, Revisited*, CCC 2026 (`LIPIcs.CCC.2026.36`).
- **J. Boyar & M. G. Find** (2014), *Multiplicative Complexity of Vector Valued Boolean Functions*, `arXiv:1407.6169`.
- **P. Bürgisser, M. Clausen, & M. A. Shokrollahi** (1997), *Algebraic Complexity Theory*, Springer (cyclic-Kronecker rectangular-to-square symmetrization).
- **C. Carlet, S. Feukoua, & A. Sălăgean** (2025), *The stability of the algebraic degree of Boolean functions when restricted to affine spaces*, Des. Codes Cryptogr., `doi:10.1007/s10623-025-01702-z`.
- **L. E. Dickson** (1901), *Linear Groups with an Exposition of the Galois Field Theory* (symplectic normal form of quadratic forms over $\mathbb{F}_2$).
- **Y. Obuchi**, `ObuchiYuki/math/.../ADDITIVE.md` (high-part quotient invariant & 4-fiber degree-2 product analysis).
- **OpenAI Act I**, external tensor-rank bound $\omega_{\mathbb{F}_2} = 9/4$ (strictly external; not assumed in Lean).
- **A. Schönhage** (1981), *Partial and total matrix multiplication*, SIAM J. Comput. 10(3), 434–455.
- **V. Strassen** (1986, 1987), *Relative bilinear complexity and matrix multiplication*, J. Reine Angew. Math. 375/376.
- **A. Wigderson & J. Zuiddam** (2025), *Asymptotic Spectra: Theory, Applications and Extensions*, Theorem 11.8, p. 107 (Strassen's shifting theorem for a spanning family).
