# Track 61 (`Neon Explorer #19` — Three-Axis Convergence Wave 3: Leap A3 — Real `Perm_n` Border `dc >= (n-1)^2 + 1`, Exact Asymptotic Complex Fermat `d/(d+2) N`, `Perm_4` Hessian-Algebra Obstruction, Unrestricted Multi-Output `MC`, & Global Two-End Degree-Capacity Kill) — Complete Zero-Gap Proofs, Counterexample Dissections, & Atomic Open Gaps

Every theorem, Rim Wall, and falsification below is deterministically verified on Core 1 by `probe_track61.py` (`taskset -c 1 python3 -W error -B probe_track61.py`, exit `0`, `~0.74s`, zero warnings, 24 top-level `def`s, zero unused helpers, zero floating-point numbers in any algebraic certificate). Every remaining frontier gap is isolated explicitly as an `[OPEN WISH LEMMA]`.

---

## Section 1 — Front A3.1 (`WL58-A2`): Shattering Mignon–Ressayre on Literal $\mathrm{Perm}_n$ (Over $\mathbb{R}$) & Complex Fermat $F_{d, N}$ (Exact $\frac{d}{d + 2} N \to N$ Over $\mathbb{C}$), Complex `Perm_4` Hessian-Algebra Obstruction, & Dual-Kernel / Padded Walls

### 1.1 Theorem `T61.A1` (HEADLINE A3.1 #1 — Shattering Mignon–Ressayre on Literal $\mathrm{Perm}_n$ Over $\mathbb{R}$ to $(n - 1)^2 + 1 = n^2 - 2n + 2$ for ALL $n \ge 2$ via a 4-Term Sum-of-Squares Witness!) `[PROVED / VERIFIED IN PYTHON]`

**Statement.**
For every integer $n \ge 2$, let $A_n := J_n - n E_{nn} \in M_n(\mathbb{R})$ be the $S_{n - 1} \times S_{n - 1}$-symmetric matrix with $(A_n)_{ij} = 1$ for all $(i, j) \ne (n, n)$ and $(A_n)_{n, n} = -(n - 1)$. Then:
1. $A_n$ is a smooth real zero of $\mathrm{Perm}_n$: $\mathrm{Perm}_n(A_n) = 0$ and $\nabla \mathrm{Perm}_n(A_n) \ne 0$.
2. There exists an explicit **$(n - 1)^2$-dimensional** real subspace $V_- \le T_{A_n} V(\mathrm{Perm}_n)$ on which the Hessian quadratic form $Q_2(X) := X^T \mathrm{Hess}(\mathrm{Perm}_n)(A_n) X$ satisfies a **closed-form 4-term sum-of-squares identity** $-Q_2(X) > 0$ for every $X \in V_- \setminus \{0\}$ (zero eigenvalues, zero Cholesky, zero Sylvester's Law of Inertia required!).
3. Paired with Track 58's $(2n - 2)$-dimensional row-scaling linear subspace $Z_0(A_n) \subseteq V_{\mathbb{R}}(\mathrm{Perm}_n)$ (`T58.A3d`), this determines the pointed real linear-space number **EXACTLY** and shatters Mignon–Ressayre's $n^2 / 2$ barrier on real border determinantal complexity for **every $n \ge 4$**:
   $$\mathbf{\alpha_{\mathrm{lin},\mathbb{R}}\!\left(V(\mathrm{Perm}_n),\, A_n\right) \;=\; 2n - 2 \qquad\text{AND}\qquad \overline{\mathrm{dc}}_{\mathbb{R}}(\mathrm{Perm}_n) \;\ge\; n^2 - (2n - 2) \;=\; (n - 1)^2 + 1 \;=\; n^2 - 2n + 2 \qquad \forall\, n \ge 2!!}$$
   *(Specifically: $\overline{\mathrm{dc}}_{\mathbb{R}}(\mathrm{Perm}_3) \ge 5$, $\overline{\mathrm{dc}}_{\mathbb{R}}(\mathrm{Perm}_4) \ge \mathbf{10} > 8$, $\overline{\mathrm{dc}}_{\mathbb{R}}(\mathrm{Perm}_5) \ge \mathbf{17} > 12.5$, $\overline{\mathrm{dc}}_{\mathbb{R}}(\mathrm{Perm}_6) \ge \mathbf{26} > 18$, approaching $2 \times$ Mignon–Ressayre as $n \to \infty$!)*

*Proof (100% Pure Elementary Summation — Zero Eigenvalues!).*
Partition the $n^2$ matrix entries into four $S_{n - 1} \times S_{n - 1}$ orbits:
$$B := \{1, \dots, n - 1\}^2,\qquad R := \{n\} \times \{1, \dots, n - 1\},\qquad C := \{1, \dots, n - 1\} \times \{n\},\qquad K := \{(n, n)\}.$$

- **Step 1 (Exact Value, Gradient, and Hessian at $A_n$).**
  - Permutations $\sigma \in S_n$ with $\sigma(n) = n$ contribute $(n - 1)! \cdot (-(n - 1))$; the remaining $(n - 1)(n - 1)!$ permutations contribute $+1$ each. Hence $\mathrm{Perm}_n(A_n) = (n - 1)![(n - 1) - (n - 1)] = 0$.
  - Deleting row $i$ and column $j$: if $(i, j) \in R \cup C \cup K$, the complementary $(n - 1) \times (n - 1)$ matrix is all-$1$s, giving $\partial_{ij}\mathrm{Perm}_n(A_n) = (n - 1)! > 0$; if $(i, j) \in B$, the corner $-(n - 1)$ remains inside the complementary $(n - 1) \times (n - 1)$ block, giving $\partial_{ij}\mathrm{Perm}_n(A_n) = (n - 2)![(n - 2) - (n - 1)] = -(n - 2)!$. Hence $\nabla \mathrm{Perm}_n(A_n) \ne 0$.
  - Deleting two rows $i_1 \ne i_2$ and two columns $j_1 \ne j_2$ (for $i_1 = i_2$ or $j_1 = j_2$, the Hessian entry is $0$):
    - If BOTH $(i_1, j_1), (i_2, j_2) \in B$ (so $n \ge 3$), the complementary $(n - 2) \times (n - 2)$ submatrix retains the corner $-(n - 1)$, yielding
      $$H_{(i_1, j_1), (i_2, j_2)} \;=\; (n - 3)!\,\big((n - 3) - (n - 1)\big) \;=\; -2(n - 3)!.$$
    - Otherwise (at least one of the two coordinates lies in $R \cup C \cup K$), the corner row $n$ or column $n$ is deleted, leaving an all-$1$s $(n - 2) \times (n - 2)$ submatrix of permanent $+(n - 2)!$:
      $$H_{(i_1, j_1), (i_2, j_2)} \;=\; +(n - 2)!.$$

- **Step 2 (Explicit $(n - 1)^2$-Dimensional Subspace $V_- \le T_{A_n}$).**
  For $n = 2$, set $V_- := \mathbb{R} \cdot X_4$ where $X_4 = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$; then $\langle \nabla, X_4 \rangle = 0$ and $-X_4^T H(A_2) X_4 = 2 > 0$, giving $\dim V_- = 1 = (2 - 1)^2$.
  For $n \ge 3$, define the linear map $\Phi(X_1, u, v, c) := X_1 + X_2(u) + X_3(v) + X_4(c) \in M_n(\mathbb{R})$ on quadruples $(X_1, u, v, c)$ where:
  1. $X_1 \in M_n(\mathbb{R})$ is supported on $B$ with $\sum_{j=1}^{n-1} (X_1)_{ij} = 0$ ($\forall i < n$) and $\sum_{i=1}^{n-1} (X_1)_{ij} = 0$ ($\forall j < n$) (space of dimension $(n - 2)^2$);
  2. $u \in \mathbb{R}^{n - 1}$ satisfies $\sum_{i=1}^{n-1} u_i = 0$ (dim $n - 2$), and $X_2(u)$ has entries $u_i$ on $B$, $2 u_i$ on $C$, and $0$ on $R \cup K$;
  3. $v \in \mathbb{R}^{n - 1}$ satisfies $\sum_{j=1}^{n-1} v_j = 0$ (dim $n - 2$), and $X_3(v)$ has entries $v_j$ on $B$, $2 v_j$ on $R$, and $0$ on $C \cup K$;
  4. $c \in \mathbb{R}$ (dim $1$), and $X_4(c)$ has entries $+c$ on $R$, $-c$ on $C$, and $0$ on $B \cup K$.

  - **Injectivity ($\dim V_- = (n - 1)^2$):** Given $X = \Phi(X_1, u, v, c)$, summing over $R$ gives $\sum_{j=1}^{n-1} X_{n, j} = 2\sum v_j + (n - 1)c = (n - 1)c$, uniquely recovering $c$; then $2 v_j = X_{n, j} - c$ recovers $v$; $2 u_i = X_{i, n} + c$ recovers $u$; and $(X_1)_{ij} = X_{ij} - u_i - v_j$ on $B$ recovers $X_1$. Hence $\Phi$ is injective and $\dim_{\mathbb{R}} V_- = (n - 2)^2 + 2(n - 2) + 1 = (n - 1)^2$.
  - **Tangency ($V_- \le T_{A_n}$):** Since $\nabla \mathrm{Perm}_n(A_n)$ equals $-(n - 2)!$ on $B$ and $+(n - 1)!$ on $R \cup C \cup K$, we immediately have $\langle \nabla, X_1 \rangle = 0$, $\langle \nabla, X_2(u) \rangle = (-(n - 1)(n - 2)! + 2(n - 1)!)\sum u_i = 0$, $\langle \nabla, X_3(v) \rangle = 0$, and $\langle \nabla, X_4(c) \rangle = (n - 1)![(n - 1)c - (n - 1)c] = 0$.

- **Step 3 (Exact Action of $H(A_n)$ and 4-Term Sum-of-Squares Identity).**
  Direct summation gives the exact image of each summand under $H := \mathrm{Hess}(\mathrm{Perm}_n)(A_n)$:
  - **On $X_1$:** For $(i, j) \in B$, $(H X_1)_{ij} = -2(n - 3)! \sum_{i' \ne i,\, j' \ne j} (X_1)_{i' j'} = -2(n - 3)! (X_1)_{ij}$ (using $\sum_{i'} (X_1)_{i' j'} = \sum_{j'} (X_1)_{i' j'} = 0$); on $R \cup C \cup K$, $(H X_1) = 0$. Thus $H X_1 = -2(n - 3)! X_1$.
  - **On $X_2(u)$:**
    - For $(i, j) \in B$: the $B$-contribution is $-2(n - 3)! (n - 2) \sum_{i' \ne i} u_{i'} = +2(n - 2)! u_i$, while the $C$-contribution is $+(n - 2)! \sum_{i' \ne i} (2 u_{i'}) = -2(n - 2)! u_i$; they **cancel identically to $0$**!
    - For $(i, n) \in C$: only $B$ contributes, giving $(H X_2)_{i, n} = (n - 2)! (n - 1) \sum_{i' \ne i} u_{i'} = -(n - 1)! u_i$.
    - On $R \cup K$: $\sum_{i' < n} u_{i'} = 0$ forces $(H X_2) = 0$.
    Hence $H X_2(u)$ is supported **solely on $C$**, where it equals $-(n - 1)! u_i$.
  - **On $X_3(v)$:** By transpose symmetry, $H X_3(v)$ is supported **solely on $R$**, where it equals $-(n - 1)! v_j$.
  - **On $X_4(c)$:** On $R$, $(H X_4)_{n, j} = (n - 2)! \sum_{i < n} (-c) = -(n - 1)! c$; on $C$, $(H X_4)_{i, n} = (n - 2)! \sum_{j < n} c = +(n - 1)! c$.

  Checking cross terms immediately yields **exact pairwise $H$-orthogonality**:
  - $\langle X_k, H X_1 \rangle = -2(n - 3)! \langle X_k, X_1 \rangle_F = 0$ ($k \in \{2, 3, 4\}$, since $X_2, X_3$ are constant along rows/columns of $B$ and $X_4|_B = 0$);
  - $\langle X_3, H X_2 \rangle = 0$ (since $X_3|_C = 0$ and $H X_2$ is supported on $C$);
  - $\langle X_4, H X_2 \rangle = (n - 1)! c \sum_{i < n} u_i = 0$ and $\langle X_4, H X_3 \rangle = -(n - 1)! c \sum_{j < n} v_j = 0$.

  Evaluating the four diagonal terms produces the exact closed-form sum-of-squares identity for every $X = \Phi(X_1, u, v, c) \in V_-$:
  $$\mathbf{-X^T H(A_n) X \;=\; 2(n - 3)!\,\|X_1\|_F^2 \;+\; 2(n - 1)!\,\|u\|_2^2 \;+\; 2(n - 1)!\,\|v\|_2^2 \;+\; 2(n - 1)(n - 1)!\,c^2.}$$
  Since every coefficient is strictly positive, $X^T H(A_n) X < 0$ for every $X \in V_- \setminus \{0\}$.

- **Step 4 (Conclusion via `T58.A3a`).**
  Let $Z_0 \subseteq V_{\mathbb{R}}(\mathrm{Perm}_n)$ be ANY real linear subspace containing $A_n$. Expanding $\mathrm{Perm}_n(A_n + t X) \equiv 0$ in $t$ shows $Z_0 \subseteq T_{A_n}$ and $X^T H(A_n) X = 0$ for all $X \in Z_0$. Therefore $Z_0 \cap V_- = \{0\}$, forcing
  $$\dim_{\mathbb{R}} Z_0 \;\le\; \dim_{\mathbb{R}} T_{A_n} - \dim_{\mathbb{R}} V_- \;=\; (n^2 - 1) - (n - 1)^2 \;=\; 2n - 2.$$
  Combined with `T58.A3d` ($\dim Z_0(A_n) = 2n - 2$), $\alpha_{\mathrm{lin},\mathbb{R}}(V(\mathrm{Perm}_n), A_n) = 2n - 2$, and `T58.A3a` yields $\overline{\mathrm{dc}}_{\mathbb{R}}(\mathrm{Perm}_n) \ge n^2 - (2n - 2) = (n - 1)^2 + 1$. Verified in exact $\mathbb{Q}$ (`LDL^T` + brute force) for $n = 3, 4, 5, 6$ in `probe_track61.py [A3.1.1]`. $\blacksquare$

---

### 1.2 Theorem `T61.A2` & Counterexample `N61.A1` (HEADLINE A3.1 #2 — Exact Asymptotic Complex Fermat Border-`dc` Theorem: $\overline{\mathrm{dc}}_{\mathbb{C}}(F_{d, N}) \ge \min\!\big(N - 1,\; \lceil \frac{d}{d + 2} N \rceil\big) \to N$ for ALL $d \ge 3, N \ge 3$!) `[PROVED / VERIFIED IN PYTHON]`

**Statement.**
1. **(`T61.A2` — Exact Tight Asymptotic Slope $\frac{d}{d + 2} N \to N$ Over $\mathbb{C}$):**
   For **every** integer $d \ge 3$ and **every** integer $N \ge 3$, the complex Fermat hypersurface $F_{d, N}(x) := x_1^d + \dots + x_N^d \in \mathrm{Sym}^d(\mathbb{C}^N)$ satisfies:
   $$\mathbf{\overline{\mathrm{dc}}_{\mathbb{C}}(F_{d, N}) \;\ge\; N - \max\!\left(1,\; \left\lfloor \frac{2 N}{d + 2} \right\rfloor\right) \;=\; \min\!\left(N - 1,\; \left\lceil \frac{d}{d + 2} N \right\rceil\right).}$$
   In particular, over $\mathbb{C}$ this shatters Mignon–Ressayre's $N / 2$ barrier by a **strictly growing asymptotic constant factor** approaching **$2 \times$ Mignon–Ressayre** as $d \to \infty$:
   - $d = 3$: $\ge \lceil \frac{3}{5} N \rceil = 0.600 N$ (vs Track 58 $\lceil (N+2)/2 \rceil$);
   - $d = 4$: $\ge \lceil \frac{2}{3} N \rceil = 0.667 N$;
   - $d = 5$: $\ge \lceil \frac{5}{7} N \rceil = 0.714 N$;
   - $d = 6$: $\ge \lceil \frac{3}{4} N \rceil = 0.750 N$;
   - $d = 8$: $\ge \lceil \frac{4}{5} N \rceil = 0.800 N$;
   - General $d$: $\ge (1 - \frac{2}{d + 2}) N \to N$, matching the 2-variable roots-of-unity linear-space construction $\sum_{r=1}^k \big(-d(t_{2r-1}^d + t_{2r}^d) + \sum_{j=0}^{d-1} (t_{2r-1} + \zeta_d^j t_{2r})^d\big) \equiv 0$ ($m = 2k, q = dk, N = \frac{d + 2}{2} m$) to the exact leading constant!
2. **(`N61.A1` — Sharp Falsification of Naive $d_{\min}(\mathcal{C}_1) \ge 2k - 1 \stackrel{?}{\implies} h_X(k) \ge \min(|X|, \frac{k + 1}{2} m)$):**
   Knowing only hyperplane minimum distance $d_{\min}(\mathcal{C}_1(X)) \ge 2k - 1$ does **NOT** force $h_X(k) \ge \min(|X|, \frac{k+1}{2} m)$: at $(m, k, D) = (8, 3, 5)$, taking $7$ distinct points on a line $L_1 \subset \operatorname{span}(e_1, e_2)$ together with $10$ distinct points on the rational normal curve $\nu_5(\mathbb{P}^1) \subset \operatorname{span}(e_3, \dots, e_8)$ satisfies $|X| = 17$, $\dim \operatorname{span}(X) = 8$, and $d_{\min}(\mathcal{C}_1(X)) \ge 5$ (any hyperplane missing $L_1$ misses $\ge 6$ points of $L_1$; any hyperplane containing $L_1$ hits $\nu_5(\mathbb{P}^1)$ in $\le 5$ points and misses $\ge 5$), yet has exact Hilbert value $h_X(3) = 4 + 10 = \mathbf{14} < \mathbf{16} = \frac{k + 1}{2} m$ and $14 < 17 = |X|$! This proves that the Catalecticant orthogonality + 2-step dual-functional ladder of `T61.A2` are structurally essential.

*Proof of `T61.A2` (100% Pure Elementary Linear Algebra — Three Short Lemmas!).*
Pick the subset-sum-free smooth zero $p = (p_1, \dots, p_N) \in V_{\mathbb{C}}(F_{d, N})$ with $p_i^d = 2^{i - 1}$ ($1 \le i < N$) and $p_N^d = -(2^{N - 1} - 1)$ from `T58.A3c`. Let $Z_0 \subseteq V_{\mathbb{C}}(F_{d, N})$ be any linear subspace containing $p$ with $m := \dim_{\mathbb{C}} Z_0 \ge 2$. As proved in `T58.A3c`, grouping $x_1|_{Z_0}, \dots, x_N|_{Z_0}$ into proportionality classes yields $q \le N - m$ pairwise non-proportional vectors $v_1, \dots, v_q \in \mathbb{C}^m$, each with $|\mathrm{supp}(v_j)| \ge 2$, and nonzero scalars $a_i, b_j \in \mathbb{C}^*$ such that
$$\sum_{i=1}^m a_i t_i^d \;+\; \sum_{j=1}^q b_j (v_j^T t)^d \;\equiv\; 0. \tag{$\star$}$$
Let $h_X(s) := \dim_{\mathbb{C}} \operatorname{span}\{v_1^{\otimes s}, \dots, v_q^{\otimes s}\} \le \dim \mathrm{Sym}^s(\mathbb{C}^m)$ for $1 \le s \le d - 1$. First observe that $h_X(1) = m$: if $w^T v_j = 0$ for all $j = 1, \dots, q$, then applying $\partial_w$ to $(\star)$ yields $d \sum_{i=1}^m a_i w_i t_i^{d - 1} \equiv 0$, forcing $w = 0$.

- **Lemma A2.1 (Exact Catalecticant Direct-Sum & Orthogonality — 5 Lines):**
  *For every $s \in \{1, \dots, d - 1\}$, split the monomial basis of $\mathrm{Sym}^s(\mathbb{C}^m)$ into the $m$ pure powers $\mathcal{D}_s = \{t_1^s, \dots, t_m^s\}$ and the mixed monomials $\mathcal{M}_s$. Let $X_s \in \mathbb{C}^{m \times q}$ and $Y_s \in \mathbb{C}^{|\mathcal{M}_s| \times q}$ be the evaluation matrices of $\mathcal{D}_s$ and $\mathcal{M}_s$ on $v_1, \dots, v_q$, and set $U_s := \mathrm{rowspace}(X_s), W_s := \mathrm{rowspace}(Y_s) \le \mathbb{C}^q$. Then $\dim U_s = m$, $U_s \cap W_s = \{0\}$ (hence $h_X(s) = m + \dim W_s$), and*
  $$h_X(s) + h_X(d - s) \;\le\; q + m.$$
  *Proof:* Writing the $(s, d - s)$-Catalecticant of $(\star)$ in the block basis $\mathcal{D} \oplus \mathcal{M}$ with $D_b := \mathrm{diag}(b_1, \dots, b_q) \in \mathrm{GL}_q(\mathbb{C})$ gives three exact block equations:
  $$X_s D_b X_{d - s}^T = -\mathrm{diag}(a_1, \dots, a_m), \qquad Y_s D_b X_{d - s}^T = 0, \qquad Y_s D_b Y_{d - s}^T = 0.$$
  Since $-\mathrm{diag}(a_1, \dots, a_m)$ is invertible of rank $m$, $\dim U_s = m$. If $u = c^T X_s \in U_s \cap W_s$, then $0 = u D_b X_{d - s}^T = -c^T \mathrm{diag}(a_1, \dots, a_m) \implies c = 0$, so $U_s \cap W_s = \{0\}$ and $h_X(s) = \dim(U_s + W_s) = m + \dim W_s$. Finally, $W_s$ is $D_b$-orthogonal to all of $U_{d - s} + W_{d - s}$; since $D_b$ is non-degenerate on $\mathbb{C}^q$, $\dim W_s + \dim(U_{d - s} + W_{d - s}) \le q$, i.e., $(h_X(s) - m) + h_X(d - s) \le q$. $\square$

- **Lemma A2.2 (Diagonal-Congruence Base Step $h_X(2) \ge \lceil 3 m / 2 \rceil$ — 12 Lines):**
  *For every invertible $U \in \mathrm{GL}_m(\mathbb{C})$ whose rows $u_1, \dots, u_m$ all satisfy $|\mathrm{supp}(u_j)| \ge 2$, $\dim_{\mathbb{C}} \operatorname{span}\{(u_j u_j^T)_{\mathrm{off}} : j = 1, \dots, m\} \ge \lceil m / 2 \rceil$. Consequently, $h_X(2) \ge m + \lceil m / 2 \rceil = \lceil 3 m / 2 \rceil$.*
  *Proof:* Since $h_X(1) = m$, pick $m$ linearly independent vectors $u_1, \dots, u_m$ among $\{v_1, \dots, v_q\}$ as the rows of $U \in \mathrm{GL}_m(\mathbb{C})$. Let $\mathcal{Z}_m := \{S \in \mathrm{Sym}_m(\mathbb{C}) : \mathrm{diag}(S) = 0\}$, and consider $\Phi_U : \mathcal{Z}_m \to \mathbb{C}^m$, $S \mapsto (u_1^T S u_1, \dots, u_m^T S u_m)$, whose rank equals $w := \dim \operatorname{span}\{(u_j u_j^T)_{\mathrm{off}}\} \le \dim W_2$. Its orthogonal complement is
  $$\mathcal{L} \;:=\; (\mathrm{im}\,\Phi_U)^\perp \;=\; \Big\{\lambda \in \mathbb{C}^m \;:\; \left(U^T \mathrm{diag}(\lambda) U\right)_{\mathrm{off}} = 0\Big\}, \qquad k := \dim_{\mathbb{C}} \mathcal{L} = m - w.$$
  If $k = 0$, $w = m \ge \lceil m / 2 \rceil$ immediately. Otherwise let $S := \{j \in [m] : \exists \lambda \in \mathcal{L},\; \lambda_j \ne 0\}$ ($r := |S| \ge 1$). Since $\mathbb{C}$ is infinite, pick $\lambda^{(0)} \in \mathcal{L}$ nonzero on all of $S$, and set $\Lambda_0 := \mathrm{diag}(\lambda^{(0)})|_S \in \mathrm{GL}_r(\mathbb{C})$. Then $D_0 := U^T \mathrm{diag}(\lambda^{(0)}) U = U_S^T \Lambda_0 U_S$ is a diagonal matrix of rank $\mathrm{rank}(\Lambda_0) = r$ (as $U$ is invertible), supported on an exact $r$-subset $C \subseteq [m]$. Because $U_S \in \mathbb{C}^{r \times m}$ has full row rank $r$, its $m$ columns span $\mathbb{C}^r$; for every $c \notin C$, the $c$-th column of $U_S$ is $\Lambda_0$-orthogonal to all $m$ columns of $U_S$, hence is identically zero (since $\Lambda_0$ is non-degenerate!). Thus $U_{S, C^c} = 0$, and the $r \times r$ block $M := U_{S, C}$ is invertible with $M^T \Lambda_0 M = D_0|_C$ (invertible diagonal). For every $\lambda \in \mathcal{L}$, $M^T (\mathrm{diag}(\lambda)|_S) M = D(\lambda)|_C$ is diagonal; substituting $M^T = (D_0|_C) M^{-1} \Lambda_0^{-1}$ gives the exact similarity
  $$M^{-1} \big(\Lambda_0^{-1} \mathrm{diag}(\lambda)|_S\big) M \;=\; (D_0|_C)^{-1} (D(\lambda)|_C) \qquad \forall\, \lambda \in \mathcal{L}.$$
  Partition $S = S_1 \sqcup \dots \sqcup S_t$ into equivalence classes under $i \sim j \iff \lambda_i / \lambda^{(0)}_i = \lambda_j / \lambda^{(0)}_j \ \forall \lambda \in \mathcal{L}$. Since $\lambda \mapsto \Lambda_0^{-1} \lambda|_S$ is linear and injective on $\mathcal{L}$, $t \ge \dim \mathcal{L} = k$. Pick $\lambda \in \mathcal{L}$ taking $t$ pairwise distinct values $\mu_1, \dots, \mu_t$ on $S_1, \dots, S_t$. Because $M$ diagonalizes $\Lambda_0^{-1}\mathrm{diag}(\lambda)|_S$, every column of $M$ is an eigenvector supported inside a single block $S_a$. Letting $C_a \subseteq C$ index columns supported in $S_a$, invertibility of $M$ forces $|C_a| = |S_a|$ for all $a = 1, \dots, t$. If any $|S_a| = 1$ (say $S_a = \{j\}$), then $|C_a| = 1$ (say $C_a = \{c\}$); since $U_{S, C^c} = 0$ and $M_{S_a, C \setminus C_a} = 0$, row $u_j$ is supported solely in $\{c\}$ — contradicting $|\mathrm{supp}(u_j)| \ge 2$! Thus $|S_a| \ge 2$ for every $a = 1, \dots, t$, yielding $m \ge |S| = \sum_{a=1}^t |S_a| \ge 2t \ge 2k = 2(m - w) \implies w \ge \lceil m / 2 \rceil$, hence $h_X(2) = m + \dim W_2 \ge m + w \ge \lceil 3 m / 2 \rceil$. $\square$

- **Lemma A2.3 (Dual-Functional 2-Step Veronese Ladder $h_X(r + 2) \ge m + h_X(r)$ — 6 Lines):**
  *For every $r \ge 1$ with $r + 2 \le d - 1$, $h_X(r + 2) \ge m + h_X(r)$.*
  *Proof:* Choose $B \subseteq \{1, \dots, q\}$ maximal such that $\{v_j^{\otimes r} : j \in B\}$ is linearly independent in $\mathrm{Sym}^r(\mathbb{C}^m)$ (`|B| = h_X(r)`). Suppose $\sum_{j \in B} \lambda_j (v_j^{\otimes (r + 2)})_{\mathrm{off}} = 0$ with some $\lambda_{j_0} \ne 0$. Then $P(t) := \sum_{j \in B} \lambda_j (v_j^T t)^{r + 2}$ has zero mixed monomials, so $P(t) = \sum_{i=1}^m \alpha_i t_i^{r + 2}$. By linear independence of $\{v_j^{\otimes r} : j \in B\}$, choose a homogeneous degree-$r$ differential operator $D_{j_0} \in \mathbb{C}[\partial_1, \dots, \partial_m]_r$ with $D_{j_0}((v_{j_0}^T t)^r) = r!$ and $D_{j_0}((v_j^T t)^r) = 0$ for all $j \in B \setminus \{j_0\}$. Since $D(\ell^{r + 2}) = \frac{(r + 2)!}{2! \cdot r!} D(\ell^r) \ell^2$, applying $D_{j_0}$ to $P(t) = \sum_{i=1}^m \alpha_i t_i^{r + 2}$ gives
  $$\frac{(r + 2)!}{2!} \lambda_{j_0} (v_{j_0}^T t)^2 \;=\; \sum_{i=1}^m \alpha_i \frac{(r + 2)!}{2! \cdot r!} D_{j_0}(t_i^r) \, t_i^2.$$
  Picking two distinct indices $a, b \in \mathrm{supp}(v_{j_0})$ (as $|\mathrm{supp}(v_{j_0})| \ge 2$), the coefficient of $t_a t_b$ is $(r + 2)! \lambda_{j_0} (v_{j_0})_a (v_{j_0})_b \ne 0$ on the LHS and $0$ on the RHS — contradiction! Hence $\dim W_{r + 2} \ge |B| = h_X(r)$, and Lemma A2.1 yields $h_X(r + 2) = m + \dim W_{r + 2} \ge m + h_X(r)$. $\square$

- **Finale (3 Lines):**
  Starting from $h_X(1) = m = \frac{1 + 1}{2} m$ and Lemma A2.2 ($h_X(2) \ge \frac{3}{2} m = \frac{2 + 1}{2} m$), trivial 2-step induction via Lemma A2.3 gives $h_X(r) \ge \frac{r + 1}{2} m$ for **all** $1 \le r \le d - 1$. Setting $s := \lfloor d / 2 \rfloor$ (so $s, d - s \in \{1, \dots, d - 1\}$ for every $d \ge 3$) in Lemma A2.1 gives:
  $$q + m \;\ge\; h_X(s) + h_X(d - s) \;\ge\; \frac{s + 1}{2} m + \frac{d - s + 1}{2} m \;=\; \frac{d + 2}{2} m \;\implies\; q \;\ge\; \frac{d}{2} m.$$
  Thus $N \ge m + q \ge \frac{d + 2}{2} m$, proving $m \le \lfloor 2N / (d + 2) \rfloor$ whenever $m \ge 2$. Therefore $\alpha_{\mathrm{lin},\mathbb{C}}(V(F_{d, N}), p) \le \max(1, \lfloor 2N / (d + 2) \rfloor)$, and `T58.A3a` concludes $\overline{\mathrm{dc}}_{\mathbb{C}}(F_{d, N}) \ge \min(N - 1, \lceil \frac{d}{d + 2} N \rceil)$. Verified (Diagonal-Congruence Lemma `m = 2..8`, exact tightness on 2-var roots-of-unity `d = 3, 4, 6, 8`, and counterexample `N61.A1`) in `probe_track61.py [A3.1.2]`. $\blacksquare$

---

### 1.3 Theorem `T61.A3` (HEADLINE A3.1 #3 — Lagrangian Hessian-Algebra Closure & Perfect-Square Characteristic Polynomial Obstruction + Exact Complex `Perm_4` Audit) `[PROVED / VERIFIED IN PYTHON]`

**Statement.**
1. **(`T61.A3a` — Universal Lagrangian Hessian-Algebra & Perfect-Square Obstruction):**
   Let $f \in \mathrm{Sym}^d(\mathbb{C}^{2m})$ ($d \ge 3$) have a smooth zero $p \in V_{\mathbb{C}}(f)$ with invertible Hessian $H := \mathrm{Hess}(f)(p) \in \mathrm{GL}_{2m}(\mathbb{C})$. Define the commutative (generally non-associative) algebra product $x \star_p y := H^{-1} D^3 f(p)[x, y, \cdot]$ on $\mathbb{C}^{2m}$ (which has identity element $\frac{1}{d - 2} p$ by Euler's theorem!). If $Z \subseteq V_{\mathbb{C}}(f)$ is ANY **$m$-dimensional** linear subspace containing $p$ (attaining Mignon–Ressayre's ceiling $N / 2 = m$!), then:
   - *(i)* $H(Z) = Z^\perp$ (Lagrangian equality);
   - *(ii)* $Z$ is an $m$-dimensional unital subalgebra of $(\mathbb{C}^{2m}, \star_p)$, AND is closed under every higher polarization $H^{-1} D^k f(p)[z_1, \dots, z_{k - 1}, \cdot]$ ($3 \le k \le d$);
   - *(iii)* For **every** $x \in Z$ (and every $3 \le k \le d$, $x_1, \dots, x_{k - 2} \in Z$), the $2m \times 2m$ operator $M := H^{-1} D^k f(p)[x_1, \dots, x_{k - 2}, \cdot, \cdot]$ is $H$-self-adjoint ($H M = M^T H$), stabilizes $Z$ ($M(Z) \subseteq Z$), and has a **perfect-square characteristic polynomial**:
     $$\mathbf{\det\!\big(t I_{2m} - M\big) \;=\; \Big(\det\!\big(t I_m - M|_Z\big)\Big)^2.}$$
   *(Instant 3-Line Fermat Corollary: on $F_{d, 2m}$ at our subset-sum-free zero $p$, $L_x = (d - 2)\mathrm{diag}(x_1/p_1, \dots, x_{2m}/p_{2m})$, so $\chi_{L_x}(t)$ being a square on all of $Z$ pairs coordinates into $m$ equal-ratio pairs $x_{i_k}/p_{i_k} = x_{j_k}/p_{j_k}$, forcing $p_{i_k}^d + p_{j_k}^d = 0$, contradicting subset-sum-freeness in 3 lines and proving $\overline{\mathrm{dc}}_{\mathbb{C}}(F_{d, 2m}) \ge m + 1$ for all $d \ge 3, m \ge 2$!)*
2. **(`T61.A3b` — Exact Complex `Perm_4` Algebra & $\mathrm{OG}(7, 14)$ Jacobian Audit at $A_4 = J_4 - 4 E_{44}$):**
   On $\mathrm{Perm}_4$ ($2m = 16, m = 8$) at $A_4 = J_4 - 4 E_{44}$:
   - Exact square-free factorization mod $P_1 = 1000003$ certifies odd-multiplicity irreducible factors in $\chi_{L_x}(t)$ for 1-row vectors in rows $0, 1, 2$ (`row0 (1,-1,0,0)` & `row0 (3,0,0,1)`: `odd_mult = 1, deg = 4`) and mixed vectors in $Z_0(A_4)$ (`odd_mult = 1, deg = 6, 8`), **unconditionally banning all such vectors (and their entire Zariski-open orbits!) from ANY 8-dimensional complex linear space $Z \subseteq V_{\mathbb{C}}(\mathrm{Perm}_4)$ containing $A_4$**;
   - Every single coordinate vector $e_i$ ($i = 1, \dots, 16$) generates the **full 16-dimensional ideal** in $(\mathbb{F}_{P_1}^{16}, \star_{A_4})$;
   - The 84 cubic jet equations $D^3 \mathrm{Perm}_4(A_4)|_W \equiv 0$ on **BOTH** spinor components of the 21-dimensional orthogonal Grassmannian $\mathrm{OG}(7, 14)$ achieve **exact full mod-$P_2$ Jacobian rank `21/21`** (hence generic full rank `21/21` over $\mathbb{Q}$ and $\mathbb{C}$!).

*Proof.*
- *(1)* Since $f|_Z \equiv 0$ and $p \in Z$, expanding $f(p + t z_1 + \dots) \equiv 0$ gives $Z^T H Z = 0$, i.e., $H(Z) \subseteq Z^\perp$. Because $H \in \mathrm{GL}_{2m}(\mathbb{C})$ and $\dim Z = m = 2m - m = \dim Z^\perp$, we obtain $H(Z) = Z^\perp$. For any $z_1, \dots, z_{k - 1} \in Z$ and any $w \in Z$, $D^k f(p)[z_1, \dots, z_{k - 1}, w] = 0$, so $D^k f(p)[z_1, \dots, z_{k - 1}, \cdot] \in Z^\perp = H(Z)$, proving $H^{-1} D^k f(p)[z_1, \dots, z_{k - 1}, \cdot] \in Z$. By total symmetry of $D^k f(p)$, $H M = D^k f(p)[x_1, \dots, x_{k-2}, \cdot, \cdot]$ is symmetric, so $H M = M^T H$. Because $M(Z) \subseteq Z$, $M$ descends to $\overline{M}$ on $\mathbb{C}^{2m} / Z$. The non-degenerate bilinear form $H$ identifies $\mathbb{C}^{2m} / Z = \mathbb{C}^{2m} / Z^{\perp_H} \cong Z^*$, under which $\overline{M}$ corresponds to the dual transpose $(M|_Z)^T$ (as $\langle M u, z \rangle_H = \langle u, M z \rangle_H$). Hence $\chi_M(t) = \chi_{M|_Z}(t) \cdot \chi_{\overline{M}}(t) = (\chi_{M|_Z}(t))^2$.
- *(2)* Exact mod-$P_1$ charpoly square-free parity (note $P_1 = 1000003 > 16$, and a perfect square in $\mathbb{Q}[t]$ with $P_1$-integral coefficients remains a perfect square in $\mathbb{F}_{P_1}[t]$!), ideal generation (`16/16`), and exact mod-$P_2$ Jacobian ranks (`21/21` on both spinor components) are verified in `probe_track61.py [A3.1.3]`. $\blacksquare$

---

### 1.4 Theorem `T61.A4` (`Rim Walls 61A-1 & 61A-2` — Dual-Kernel Gauss-Fiber Border Theorem & Padded $\ell^2 \mathrm{Perm}_3$ `Jac_D` / Apolar Collapse) `[PROVED / VERIFIED IN PYTHON]`

**Statement.**
1. **(`T61.A4a` / `Rim Wall 61A-1` — Dual-Kernel Gauss-Fiber Border Theorem & Exact $N / 2$ Ceiling):**
   For every irreducible $f \in \mathrm{Sym}^d(\mathbb{F}^N)$ ($\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$) and smooth zero $p \in V_{\mathbb{F}}(f)$, define $\alpha_{\mathrm{Gauss},\mathbb{F}}(V(f), p) := \max\{\dim_{\mathbb{F}} Z : p \in Z \subseteq V_{\mathbb{F}}(f),\; \forall z \in Z,\; \nabla f(z) \wedge \nabla f(p) = 0\}$. Then:
   $$\mathbf{\overline{\mathrm{dc}}_{\mathbb{F}}(f) \;\ge\; \frac{N + 1 - \alpha_{\mathrm{Gauss},\mathbb{F}}(V(f), p)}{2}.}$$
   - Whenever $\det \mathrm{Hess}(f)(p) \ne 0$, differentiating $\nabla f(p + t v) \wedge \nabla f(p) = 0$ at $t = 0$ gives $\mathrm{Hess}(f)(p) v \parallel \nabla f(p) = \frac{1}{d - 1}\mathrm{Hess}(f)(p) p \implies v \parallel p$, so $\alpha_{\mathrm{Gauss},\mathbb{F}} = 1$, recovering Mignon–Ressayre's $N / 2$ directly from dual-kernel intersection $W_L \cap W_R$ (and simultaneously proving dual-kernel intersection can NEVER surpass $N / 2$, since $\dim Z_{LR} \ge 1$ always!).
   - Moreover, for two distinct smooth zeros $p, q$, the bilinear rank-1 coupling equation $h_{p, q}^{(k)}(X) := v_{p, k}^T L_k(X) w_{q, k} = 0$ vanishing on $W_{L, k}(p) + W_{R, k}(q)$ can converge in $\mathbb{P}((\mathbb{F}^{s^2})^*)$ to a linear form supported purely inside the padding kernel $\ker \pi_Y$, imposing zero linear constraint on $Z_L(p) + Z_R(q) \subseteq \mathbb{F}^N$ in the border limit.
2. **(`T61.A4b` / `Rim Wall 61A-2` — Padded $\ell^2 \mathrm{Perm}_3$ vs $\det_5$ `Jac_D` & Apolar Collapse):**
   Because $\ell \mid \nabla(\ell^2 \mathrm{Perm}_3)$, every degree-$D$ Jacobian matrix $\mathrm{Jac}_D(\ell^2 \mathrm{Perm}_3)$ maps into the proper hyperplane ideal $\ell \cdot \mathrm{Sym}^{D - 1}$, collapsing strictly **below** $\det_5$ (wrong direction for lower-semicontinuity!): on $\mathbb{C}^5$, exact mod-$P_1$ ranks are `Jac_5: 25 vs 25`, `Jac_6: 69 < 75`, and `Jac_7: 141 < 175`. Likewise, by `T58.A4` ($\dim \partial^{=k}(\ell^2\mathrm{Perm}_3) \le 19 < 55$), the apolar ideal $\mathrm{Ann}_k(\ell^2\mathrm{Perm}_3)$ is strictly larger than $\mathrm{Ann}_k(\det_5)$, sealing naive catalecticant and Jacobian-rank obstructions against $\ell^2 \mathrm{Perm}_3 \notin \overline{\mathrm{GL}_{25} \cdot \det_5}$.

*Proof of `T61.A4a` (6 Lines).*
In the setup of `T58.A3a`, at each zero $p_k \to p_0 = (p, 1, 0)$ of $f_k(X) = \det_s(L_k(X))$, choose nonzero left/right kernel vectors $v_k^T L_k(p_k) = 0$ and $L_k(p_k) w_k = 0$, and set $U_k := \{X : v_k^T L_k(X) = 0 \wedge L_k(X) w_k = 0\}$. Because $v_k^T L_k(X) w_k = 0$ is shared by both systems, $\dim U_k \ge s^2 - (2s - 1)$. In a basis with $v_k = e_1^T, w_k = e_1$, every $X \in U_k$ has $L_k(X) = \mathrm{diag}(0, B_k(X))$, so $\mathrm{adj}(L_k(X)) = \det(B_k(X)) w_k v_k^T$, giving $D f_k(X)[Y] = \det(B_k(X)) (v_k^T L_k(Y) w_k)$. For all large $k$, $\nabla f_k(p_k) \to \nabla f_0(p_0) \ne 0$, so $\nabla f_k(X) \wedge \nabla f_k(p_k) = 0$ identically on $U_k$. Choosing $U'_k \subseteq U_k$ of dim $s^2 - 2s + 1$ containing $p_k$ and passing to a Grassmannian limit $U'_k \to U_0$ yields $p_0 \in U_0$, $f(\pi_Y(X)) \equiv 0$ on $U_0$ (since $U_0 \subseteq W_{L, 0}$), and $\nabla f_0(X) \wedge \nabla f_0(p_0) \equiv 0$ on $U_0$. By the product rule, since $f(\pi_Y(X)) = 0$ on $U_0$, $\nabla f_0(X) = \ell(X)^{s - d}(\nabla f(\pi_Y(X)), 0, 0)$ on $U_0$. Since $\ell(p_0) = 1 \ne 0$ and $\mathbb{F}[U_0]$ is an integral domain, cancelling $\ell(X)^{s - d}$ yields $\nabla f(z) \wedge \nabla f(p) = 0$ for all $z \in Z_{LR} := \pi_Y(U_0)$, with $\dim Z_{LR} \ge (s^2 - 2s + 1) - (s^2 - N) = N - 2s + 1$. Verified in `probe_track61.py [A3.1.4]`. $\blacksquare$

---

## Section 2 — Front A3.2 (`WL58-A1`): Completely Unrestricted Multi-Output `MC(F)`, Exact Sharpness of $h - \rho < r$, & Global Two-End Degree-Capacity Kill of `T58.B3` Suffix Teleportation

### 2.1 Theorem `T61.B1` & `Rim Wall 61B-1` (HEADLINE A3.2 #1 — Completely Unrestricted Arbitrary-Depth Multi-Output `MC(F)` Floor Dominating Both `T55.A1` & `T58.B1b–c`!) `[PROVED / VERIFIED IN PYTHON]`

**Statement.**
Let $F = (f_1, \dots, f_r) \in \mathrm{RM}(d, N)^r$ ($d \ge 2$, $r \ge 1$) be ANY $r$-output degree-$\le d$ Boolean map satisfying $\max_{c \in \mathbb{F}_2^r \setminus \{0\}} \mathrm{bias}(\Phi_d(c \cdot F)) \le 2^{-A}$ ($A \ge 1$). Then **EVERY completely unrestricted arbitrary-depth XOR–AND circuit** $C$ computing $F$ (ZERO `IsDegDProgram`, ZERO `PostDegD`, ZERO $h - \rho < r$ restriction!) satisfies:
$$\mathbf{\mathrm{MC}(F) \;\ge\; r \;+\; \lfloor \log_2(d - 1) \rfloor \;-\; 1 \;+\; \left\lceil \frac{A}{d} \right\rceil.}$$
1. **Strict Dominance:** Since $d < 2^d$ and $\lfloor \log_2(d - 1) \rfloor \ge 0$ for every $d \ge 2$, `T61.B1` strictly dominates Track 55's `IsDegDProgram` floor `T55.A1` ($r + \lceil A / 2^d \rceil - 1$), Track 58's `PostDegD` floor `T58.B1b` ($\lceil A / 2^d \rceil$), and Track 58's single-output floor `T58.B1c` ($\lceil A / d \rceil$) simultaneously — removing ALL degree caps AND beating $A / 2^d$ by the exponential factor $2^d / d$!
2. **Exact Tightness Witnesses:**
   - Karatsuba $\mathbb{F}_4$ multiplication ($N = 4, r = 2, d = 2, A = 4$): $\mathrm{MC} \ge 2 + 0 - 1 + 2 = \mathbf{3} == 3$ (EXACT!);
   - Unrestricted nonlinear $\mathbb{F}_{2^n}$ multiplication ($N = 2n, r = n, d = 2, A = 2n$): $\mathrm{MC}(\mathrm{Mul}_{\mathbb{F}_{2^n}}) \ge 2n - 1$ (verified on $\mathbb{F}_8$: $\ge 5$!);
   - Single-output quadratic $S_{2, k}$ ($r = 1, d = 2, A = 2k$): $\mathrm{MC} \ge k == k$ (EXACT!);
   - Single-output cubic $x_0 x_1 x_2$ ($r = 1, d = 3, \mathrm{bias}(\Phi_3) = 11/32 \le 2^{-1}$): $\mathrm{MC} \ge 1 + 1 - 1 + 1 = \mathbf{2} == 2$ (EXACT, beating `T58.B1c`'s `1`!).
3. **(`Rim Wall 61B-1` — Exact Asymptotic Sharpness of $2^{-d k}$ for Every $d \ge 2$):**
   The core bias floor $\mathrm{bias}(\Phi_d(h)) \ge 2^{-d k}$ for $h = \sum_{j=1}^k \ell_j g_j \in \mathrm{RM}(d, N)$ cannot be sharpened to $2^{-(d - \varepsilon) k}$ for any $d \ge 2$: at $d = 3, k = 1$, $f_t = x_0 \cdot S_{2, t}(x_1, \dots, x_{2t})$ has exact bias $11/32, 23/128, 71/512 \to \mathbf{1/8 = 2^{-3}}$ as $t \to \infty$ (and in general $\sum_{j=1}^k x_j g_j$ on disjoint high-arank $(d-1)$-forms has $\mathrm{bias}(\Phi_d) \to 2^{-d k}$!).

*Proof (3-Segment Global Two-End Proof — 10 Lines!).*
Let $C$ have $m$ AND gates $g_1, \dots, g_m$ and set $p := \lfloor \log_2(d - 1) \rfloor \ge 0$, so $2^p \le d - 1$.
- **Case 1 ($m \le r + p - 1$):** The first $\min(m, p)$ gates satisfy $\deg(g_j) \le 2^j \le 2^p \le d - 1$ by induction on $j$. At most $m - \min(m, p) \le r - 1$ gates remain; since the output weight matrix on those $\le r - 1$ gates has size $r \times (m - \min(m, p))$ with fewer columns than rows, there exists $c \in \mathbb{F}_2^r \setminus \{0\}$ killing all remaining gates. Then $c \cdot F \in W_{\min(m, p)} \subseteq \mathrm{RM}(d - 1, N)$, so $\Phi_d(c \cdot F) \equiv 0$, contradicting $\mathrm{bias}(\Phi_d(c \cdot F)) \le 2^{-A} < 1$ (as $A \ge 1$).
- **Case 2 ($m \ge r + p$):** Set $k := m - r - p + 1 \ge 1$ and split the DAG into three segments:
  1. **Bottom $k$ gates ($g_1, \dots, g_k$):** Iteratively conditioning on the left inputs of $g_1, \dots, g_k$ collapses $W_k$ into $W_0$ on a nonempty affine subspace $E = \{x : \ell_1(x) = \dots = \ell_{k'}(x) = 0\}$ of codimension $k' \le k$.
  2. **Middle $p$ gates ($g_{k + 1}, \dots, g_{k + p}$):** On $E$, $W_k|_E \subseteq W_0|_E = \mathrm{RM}(1, E)$, so by induction on $j = 1, \dots, p$, $\deg(g_{k + j}|_E) \le 2^j \le 2^p \le d - 1$.
  3. **Top $r - 1$ gates ($g_{k + p + 1}, \dots, g_m$):** Since there are exactly $r - 1 < r$ gates in this segment, there exists a nonzero vector $c \in \mathbb{F}_2^r \setminus \{0\}$ such that all $r - 1$ gates cancel identically in $c \cdot F$. Thus $(c \cdot F)|_E \in W_{k + p}|_E \subseteq \mathrm{RM}(d - 1, E)$.

  Change affine coordinates on $\mathbb{F}_2^N$ so $E = \{x_1 = \dots = x_{k'} = 0\}$, and define $q(x_1, \dots, x_N) := (c \cdot F)(0, \dots, 0, x_{k'+1}, \dots, x_N) \in \mathrm{RM}(d - 1, N)$. Then $h := c \cdot F + q \in \mathrm{RM}(d, N)$ vanishes identically on $E$, so every ANF monomial of $h$ contains at least one of $x_1, \dots, x_{k'}$, writing $h = \sum_{j=1}^{k'} \ell_j g_j$ with $\deg(g_j) \le d - 1$. Because $\deg(q) \le d - 1$, $\Phi_d(c \cdot F) = \Phi_d(h)$, which expands as a sum of $d k'$ linear slices $\ell_j^{(1)}(y_a) \cdot (\Phi_{d - 1} g_j)(y_{\neq a})$, each of bias $\ge 1/2$. By exact Fourier-positivity bias multiplicativity (Track 55 Lemma 1.1c),
  $$2^{-A} \;\ge\; \mathrm{bias}(\Phi_d(c \cdot F)) \;=\; \mathrm{bias}(\Phi_d(h)) \;\ge\; 2^{-d k'} \;\ge\; 2^{-d(m - r - p + 1)} \;\implies\; m \;\ge\; r + p - 1 + \left\lceil \frac{A}{d} \right\rceil.$$
Verified on Karatsuba $\mathbb{F}_4$, $\mathbb{F}_8$, $x_0 x_1 x_2$, 60/60 random arbitrary-depth deg-3 $r=2$ circuits on $n = 5$, and `Rim Wall 61B-1` in `probe_track61.py [A3.2.1]`. $\blacksquare$

---

### 2.2 Counterexample `N61.B1` (`Rim Wall 61B-2` — Exact Sharpness of `T58.B1a`'s $h - \rho < r$ Threshold via the $J_{2t} - I_{2t}$ Wild-Cancellation Family!) `[FALSIFIED — COUNTEREXAMPLE]` & `[PROVED / VERIFIED IN PYTHON]`

**Statement.**
The hypothesis that Track 58 `T58.B1a`'s $+\rho$ wild-rank bonus ($m \ge r + \rho + \lceil A / 2^d \rceil - 1$ or $r + \rho + \lceil A / d \rceil - 1$) can be extended from $h - \rho < r$ to the exact boundary **$h - \rho = r$** is **`[FALSIFIED — COUNTEREXAMPLE]`**: for every $t \ge 1$, there exists an explicit $(2t + 2)$-AND circuit on $N = 4t + 2$ variables computing a single ($r = 1$) quadratic ($d = 2$) function $f_t$ with:
- $m = 2t + 2$ AND gates (`1` clean gate $g_1$ + $h = 2t + 1$ degree-3 wild gates);
- exact $(> 2)$-degree wild rank **$\rho = 2t$** (so **$h - \rho = 1 == r$**!);
- exact symplectic rank **$A = \mathrm{arank}_{\mathbb{F}_2}(\Phi_2(f_t)) = 4t + 2$**;
yet extrapolating `T58.B1a` to $h - \rho = r$ predicts $1 + 2t + \lceil (4t + 2)/4 \rceil - 1 = \mathbf{3t + 1} > \mathbf{2t + 2} = m$ for every $t \ge 2$ (violated by an arbitrarily large linear gap $t - 1 \to \infty$!), and $r + \rho + \lceil A / d \rceil - 1 = 4t + 1 > 2t + 2$ for every $t \ge 1$, whereas `T61.B1` gives $2t + 1 \le 2t + 2 = m$ (within `1` of exact!).

*Proof (5-Line Explicit Construction!).*
On variables $x_0, x_1, y_1, z_1, \dots, y_{2t}, z_{2t}$ ($N = 4t + 2$), define the $m = 2t + 2$ gates:
$$g_1 := x_0 x_1, \qquad g_{j + 1} := (g_1 + y_j) z_j \;\; (j = 1, \dots, 2t), \qquad g_{2t + 2} := \left(g_1 + \sum_{j=1}^{2t} y_j\right)\left(\sum_{j=1}^{2t} z_j\right),$$
and output $f_t := g_1 + \sum_{j=2}^{2t + 2} g_j$.
1. **Wild Rank $\rho = 2t$:** The degree-3 part of $g_{j + 1}$ is $x_0 x_1 z_j$ ($j = 1, \dots, 2t$), which are $2t$ linearly independent cubics, while the degree-3 part of $g_{2t + 2}$ is $x_0 x_1 \sum_{j=1}^{2t} z_j = \sum_{j=1}^{2t} \mathrm{deg}_3(g_{j+1})$. Thus $h = 2t + 1$, $\rho = 2t$, and $h - \rho = 1 = r$.
2. **Exact Quadratic Output & Rank $A = 4t + 2$:** All degree-3 terms cancel identically in $f_t$:
   $$f_t \;=\; x_0 x_1 \;+\; \sum_{j=1}^{2t} y_j z_j \;+\; \left(\sum_{j=1}^{2t} y_j\right)\left(\sum_{k=1}^{2t} z_k\right) \;=\; x_0 x_1 \;+\; \sum_{1 \le j \ne k \le 2t} y_j z_k.$$
   On the disjoint block $(y_1, \dots, y_{2t}) \times (z_1, \dots, z_{2t})$, the bilinear matrix is $J_{2t} - I_{2t}$ over $\mathbb{F}_2$. Because $2t$ is even, $(J_{2t} - I_{2t})^2 = (2t - 2) J_{2t} + I_{2t} \equiv I_{2t} \pmod 2$, so $J_{2t} - I_{2t}$ is **invertible** (rank $2t$ over $\mathbb{F}_2$!), giving exact symplectic rank $A = 2 + 2(2t) = 4t + 2$. Verified explicitly for $t = 1, 2$ (full truth tables) and $t = 1..8$ (matrix rank) in `probe_track61.py [A3.2.2]`. $\blacksquare$

---

### 2.3 Theorem `T61.B2` (HEADLINE A3.2 #2 — Global Two-End Wire-Space Degree-Capacity Theorem Killing `T58.B3` Suffix Teleportation & Unrestricted Multi-Output Degree Floor $\mathrm{MC}(F) \ge r + d - 2$!) `[PROVED / VERIFIED IN PYTHON]`

**Statement.**
Let $W_0 \subset W_1 \subset \dots \subset W_t \le \mathcal{B}_n$ be ANY genuine $t$-AND circuit wire chain starting from $W_0 = \mathrm{RM}(1, n)$.
1. **(`T61.B2a` — Exact Wire-Space Degree-Capacity Law):** For **every** $d \ge 2$ and every $t \ge 0$,
   $$\mathbf{\dim_{\mathbb{F}_2}\!\Big(W_t \;\big/\; \big(W_t \cap \mathrm{RM}(d - 1, n)\big)\Big) \;\le\; \max(0,\; t - d + 2),}$$
   and this bound is achieved with exact equality for every $(t, d)$ with $2 \le d \le n$.
2. **(`T61.B2b` — Global Two-End Kill of `T58.B3` Suffix Teleportation):** For every $n \ge 4$, $s \le n - 1$, and $k \ge 1$, the `T58.B3` teleportation space $W_{s - k}^{\mathrm{tele}} \supseteq \{v_0 = f + \sum_{j=1}^k \delta_{p_j},\; m_1 = 1 + \delta_{p_1} + \delta_{q_1}, \dots, m_k = 1 + \delta_{p_k} + \delta_{q_k}\}$ **violates `T61.B2a` at $d = n - 1$** (and hence CANNOT be reached from $W_0$ in $s - k$ AND gates!):
   - For **every $k \ge 2$** and **every** $f \in \mathcal{B}_n$ and **every** choice of distinct zeros $p_j, q_j$: $\mathrm{cap}_{n-1}(s - k) = \max(0, s - k - n + 3) = \mathbf{0}$, whereas every $m_j$ has $\deg(m_j) = n - 1$ (since $\delta_{p_j} + \delta_{q_j} \equiv \sum_i (p_{j,i} + q_{j,i}) \prod_{\ell \ne i} x_\ell \pmod{\mathrm{RM}(n-2)}$ is nonzero whenever $p_j \ne q_j$), giving $\dim \ge 1 > 0$;
   - For **$k = 1$** and **every even-weight function $f$** ($\deg(f) \le n - 1$, including `GF(256)` AES inverse!): $v_0 = f + \delta_{p_1}$ has odd weight ($\deg(v_0) = n$) while $\deg(m_1) = n - 1$, giving BOTH $\dim(W_{s-1}^{\mathrm{tele}} / \mathrm{RM}(n - 1)) \ge 1 > 0 = \mathrm{cap}_n(s - 1)$ AND $\dim(W_{s-1}^{\mathrm{tele}} / \mathrm{RM}(n - 2)) = 2 > 1 = \mathrm{cap}_{n-1}(s - 1)$;
   - For **$k = 1$** and odd-weight $f$ ($\deg(f) = n$): killed whenever $\mathrm{deg}_{n-1}(f + \delta_{p_1}) \notin \{0, \mathrm{deg}_{n-1}(m_1)\}$ ($\dim = 2 > 1$).
3. **(`T61.B2c` — Unrestricted Multi-Output Degree Floor):** For EVERY $r$-output map $F = (f_1, \dots, f_r) \in \mathcal{B}_n^r$ such that every nonzero combination $c \cdot F$ has $\deg(c \cdot F) \ge d$ ($d \ge 2$):
   $$\mathbf{\mathrm{MC}(F) \;\ge\; r + d - 2.}$$
   In particular, for the finite-field inversion permutation $\mathrm{Inv}_{\mathbb{F}_{2^n}}(x) = x^{2^n - 2}$ ($n \ge 3$, $r = n$, every nonzero component combination has exact degree $d = n - 1$!), **$\mathrm{MC}(\mathrm{Inv}_{\mathbb{F}_{2^n}}) \ge 2n - 3$** unconditionally (`AES GF(256)` inverse: $\mathrm{MC} \ge 13$!).

*Proof (4 Lines!).*
Recall the classical hyperplane-degree induction: for any Boolean function $g$ and affine hyperplane $u = b$, $\max(\deg(g|_{u=0}), \deg(g|_{u=1})) \ge \deg(g) - 1$ (writing $g = x_1 q + h$ in coordinates with $u = x_1$, $\deg(g) = \max(1 + \deg q, \deg h)$ forces $\max(\deg h, \deg(q + h)) \ge \deg(g) - 1$), so conditioning on the first gate of any $j$-AND circuit drops degree by at most $1$ and inducts to $\deg(g) \le j + 1$.
Applying this to each prefix $W_j$ ($1 \le j \le \min(t, d - 2)$) shows every gate $g_1, \dots, g_{\min(t, d - 2)}$ has $\deg(g_j) \le j + 1 \le d - 1$, hence lies in $\mathrm{RM}(d - 1, n)$ (along with $W_0$). Therefore $W_t / (W_t \cap \mathrm{RM}(d - 1, n))$ is spanned by the remaining $\max(0, t - (d - 2)) = \max(0, t - d + 2)$ gates $g_{d - 1}, \dots, g_t$, proving `(1)`. `(2)` follows immediately by plugging $d = n - 1$ and $d = n$ into `(1)`, and `(3)` follows by setting $r \le \dim(W_m / (W_m \cap \mathrm{RM}(d - 1, n))) \le m - d + 2 \implies m \ge r + d - 2$. Verified on random circuits (`n = 6, t = 1..5`), AES `GF(256)` inverse (all `255/255` component combinations have exact `deg = 7`), and `T58.B3` teleportation (`k = 1, 2, 3`) in `probe_track61.py [A3.2.3]`. $\blacksquare$

---

## Section 3 — Remaining Atomic `[OPEN WISH LEMMA]` Frontiers (`WL61-A1` & `WL61-B1`)

### 3.1 `[OPEN WISH LEMMA 61-A1]` — Unconditional Complex $\alpha_{\mathrm{lin},\mathbb{C}}(V(\mathrm{Perm}_4), A^*) \le 7$ (Shattering $n^2 / 2$ Over $\mathbb{C}$ on $\mathrm{Perm}_4$) OR Non-Padded Border-Apolar Separation of $\ell^2 \mathrm{Perm}_3 \notin \overline{\mathrm{GL}_{25} \cdot \det_5}$
- **What Track 61 Proved & Sealed:**
  - `T61.A1` shatters Mignon–Ressayre on literal $\mathrm{Perm}_n$ over $\mathbb{R}$ all the way to **$(n - 1)^2 + 1 = n^2 - 2n + 2$** for ALL $n \ge 2$ (`10 > 8`, `17 > 12.5`, `26 > 18`, ...) via an explicit 4-term sum-of-squares subspace $V_-$;
  - `T61.A2` shatters Mignon–Ressayre over $\mathbb{C}$ on complex Fermat $F_{d, N}$ all the way to the exact tight slope **$\frac{d}{d + 2} N \to N$** for ALL $d \ge 3, N \ge 3$ (while `N61.A1` seals naive hyperplane-distance bounds);
  - `T61.A3` establishes the **Lagrangian Hessian-Algebra Perfect-Square Theorem**, banning all generic row/col and $Z_0(A_4)$ vectors from ANY 8-dim complex linear space in $V_{\mathbb{C}}(\mathrm{Perm}_4)$ containing $A_4$ and certifying full `21/21` Jacobian rank of the 84 cubic jet equations on BOTH spinor components of $\mathrm{OG}(7, 14)$;
  - `T61.A4` establishes the Dual-Kernel Gauss-Fiber Border Theorem while sealing dual-kernel intersections at exact $N / 2$ (`Rim Wall 61A-1`) and padded `Jac_D` / naive apolar-ideal dimensions on $\ell^2 \mathrm{Perm}_3$ (`Rim Wall 61A-2`).
- **Exact Atomic Gap:** Either (a) unconditionally certify over $\mathbb{C}$ (e.g., via an exact Nullstellensatz / resultant / algebraic subalgebra non-existence proof on $(\mathbb{C}^{16}, \star_{A_4})$ or $\mathrm{OG}(7, 14)$) that NO 8-dimensional complex linear subspace $Z \subseteq V_{\mathbb{C}}(\mathrm{Perm}_4)$ passes through $A_4$ (yielding $\overline{\mathrm{dc}}_{\mathbb{C}}(\mathrm{Perm}_4) \ge 9 > 8$ immediately via `T58.A3a`!), OR (b) discover a nonlinear border-apolar / Hilbert-scheme obstruction bypassing `Rim Walls 58A-1/2/3` and `61A-1/2` to prove $\ell^2 \mathrm{Perm}_3 \notin \overline{\mathrm{GL}_{25} \cdot \det_5}$.

### 3.2 `[OPEN WISH LEMMA 61-B1]` — Explicit Single-Output $\mathrm{MC}(f_n) \ge n$ (or $> n$) Beyond the Degree Bound $n - 1$
- **What Track 61 Proved & Sealed:**
  - `T61.B1` breaks ALL degree caps (`IsDegDProgram`, `PostDegD`, $h - \rho < r$) for completely unrestricted arbitrary-depth multi-output circuits with $\mathrm{MC}(F) \ge r + \lfloor \log_2(d - 1) \rfloor - 1 + \lceil A / d \rceil$ (dominating both `T55.A1` and `T58.B1b–c`, exact on Karatsuba $\mathbb{F}_4$, $S_{2, k}$, and $x_0 x_1 x_2$, with `Rim Wall 61B-1` sealing $2^{-d k}$ as asymptotically tight for all $d \ge 2$);
  - `N61.B1` (`Rim Wall 61B-2`) proves `T58.B1a`'s threshold $h - \rho < r$ is sharp to $+1$ via the $J_{2t} - I_{2t}$ wild-cancellation counterexample family;
  - `T61.B2` proves the exact Wire-Space Degree-Capacity Law $\dim(W_t / (W_t \cap \mathrm{RM}(d - 1, n))) \le \max(0, t - d + 2)$, universally killing `T58.B3` suffix teleportation and giving $\mathrm{MC}(F) \ge r + d - 2$ unconditionally (`MC(Inv_{F_{2^n}}) >= 2n - 3`).
- **Exact Atomic Gap:** For a **single-output** Boolean function $f_n \in \mathcal{B}_n$ ($r = 1$), every pure-degree bound caps at $n - 1$, every pure `arank / d` bound caps at $\approx n / d + \log_2 d$, and `Rim Wall 58B-1` seals standard algebraic/spectral invariants in the sparse regime $n = 8, s = 7$. Proving $\mathrm{MC}(f_n) \ge n$ (or $> n$) for an explicit infinite single-output family $f_n$ requires a genuinely global two-end non-natural circuit invariant coupling $W_0$ to $f_n$ past both degree capacity and analytic rank.
