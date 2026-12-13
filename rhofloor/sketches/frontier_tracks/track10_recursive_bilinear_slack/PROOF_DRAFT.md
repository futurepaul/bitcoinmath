# Track 10 Complete Mathematical Proof Draft — Adaptive Bilinear Surjectivity at Sharp Width $b = m + 2r$

This document records the complete, self-contained proof of **Adaptive Bilinear Surjectivity at Sharp Width $b = m + 2r$** over every field $K$, together with its companion sharpness walls, target-independent upper bound, and encoding-density lower bound, directly mirroring the Lean 4 formalization in [`RhoFloor/Frontier/Track10.lean`](../../../RhoFloor/Frontier/Track10.lean).

---

## 1. Setup: Nondegenerate Bilinear Pairings

Let $K$ be any field, and let $E, F$ be finite-dimensional $K$-vector spaces of common dimension $\dim_K E = \dim_K F = b$. Let $B : E \times F \to K$ be a **nondegenerate bilinear pairing**:
- $(\forall y \in F,\ B(x, y) = 0) \implies x = 0$,
- $(\forall x \in E,\ B(x, y) = 0) \implies y = 0$.

For any subspaces $U \subseteq E$ and $V \subseteq F$, define their orthogonal complements (annihilators):
$$U^\perp := \{ y \in F : \forall u \in U,\ B(u, y) = 0 \} \subseteq F, \qquad V^\perp := \{ x \in E : \forall v \in V,\ B(x, v) = 0 \} \subseteq E.$$

**Lemma 1.1 (Annihilator Duality).**
1. $\dim_K U + \dim_K U^\perp = b$ and $\dim_K V + \dim_K V^\perp = b$.
2. $(U^\perp)^\perp = U$ and $(V^\perp)^\perp = V$.
3. For any $x \in E$ and $U \subseteq E$: $x \notin U \iff \exists \eta \in U^\perp,\ B(x, \eta) = 1$.
4. Symmetrically, for any $y \in F$ and $V \subseteq F$: $y \notin V \iff \exists \xi \in V^\perp,\ B(\xi, y) = 1$.

*Proof.* The induced maps $E \to F^*$ ($x \mapsto B(x, \cdot)$) and $F \to E^*$ ($y \mapsto B(\cdot, y)$) are injective by nondegeneracy, hence linear isomorphisms since $\dim E = \dim F = b$. Restricting $F \xrightarrow{\sim} E^*$ to $U$ yields a surjection $F \twoheadrightarrow U^*$ with kernel $U^\perp$, giving $\dim U^\perp = b - \dim U$. Double inclusion $U \subseteq (U^\perp)^\perp$ with equal dimension gives $(U^\perp)^\perp = U$. Finally, if $x \notin U = (U^\perp)^\perp$, there is $\eta_0 \in U^\perp$ with $B(x, \eta_0) \ne 0$; scaling by $B(x, \eta_0)^{-1}$ gives $\eta \in U^\perp$ with $B(x, \eta) = 1$. $\square$

---

## 2. Main Theorem (`[ADVANCE 1]`): Adaptive Bilinear Surjectivity at $b \ge m + 2r$

**Theorem 2.1 (Sharp Adaptive Bilinear Surjectivity).**
Let $K$ be any field, $m, r, b \in \mathbb{N}$ with $b \ge m + 2r$, and let $B : E \times F \to K$ be a nondegenerate bilinear pairing with $\dim_K E = \dim_K F = b$.
For each $i \in \mathrm{Fin}\, m$, let $L_i = u_i + U_i \subseteq E$ be a nonempty affine subspace with $\dim_K U_i \ge b - r$.
For each $j \in \mathrm{Fin}\, m$, let $R_j = v_j + V_j \subseteq F$ be a nonempty affine subspace with $\dim_K V_j \ge b - r$.
Then for **every** target matrix $T \in K^{m \times m}$, there exist $x : \mathrm{Fin}\, m \to E$ and $y : \mathrm{Fin}\, m \to F$ such that:
$$\forall i,\ x_i \in L_i, \qquad \forall j,\ y_j \in R_j, \qquad \forall i, j,\ B(x_i, y_j) = T_{i,j}.$$

### Proof Architecture

We argue by induction on $m$.
- **Base case $m = 0$:** Vacuously true.
- **Inductive step ($m \ge 1$):** Split into two cases:
  - **Case A ($T = 0$):** Solved directly by **Proposition 2.2** below.
  - **Case B ($T \ne 0$):** Reduced to $(m - 1, r, b - 1)$ by **Schur-Complement Peeling** (**Lemma 2.5** below).

---

### Part I: Closing the Zero-Target Case $T = 0$ (Proposition 2.2)

For $T = 0$, it suffices to construct a linear subspace $W \subseteq E$ such that:
$$\forall i \in \mathrm{Fin}\, m,\ W \cap L_i \ne \emptyset \qquad \text{and} \qquad \forall j \in \mathrm{Fin}\, m,\ W^\perp \cap R_j \ne \emptyset.$$
Indeed, picking any $x_i \in W \cap L_i$ and $y_j \in W^\perp \cap R_j$ immediately gives $B(x_i, y_j) = 0$ for all $i, j$.
Note that $W \cap (u_i + U_i) \ne \emptyset \iff u_i \in W + U_i$, and $W^\perp \cap (v_j + V_j) \ne \emptyset \iff v_j \in W^\perp + V_j$.
If $r = 0$, then $U_i = E$ and $V_j = F$, so $0 \in L_i$ and $0 \in R_j$, and $x_i = 0, y_j = 0$ solves $T = 0$ trivially. Thus assume $r \ge 1$ and $m \ge 1$.
Let $N_j := V_j^\perp \subseteq E$ ($\dim N_j \le r$) and $M_i := U_i^\perp \subseteq F$ ($\dim M_i \le r$).

#### Subcase I.1: Infinite Field $K$
We construct $w_1, \dots, w_r \in E$ inductively with $W_t := \mathrm{span}\{w_1, \dots, w_t\}$ ($\dim W_t \le t$) such that:
1. $W_t \cap N_j = \{0\}$ for all $j \in \mathrm{Fin}\, m$, and
2. For all $i \in \mathrm{Fin}\, m$, $\dim(U_i + W_t) \ge \min(b, \dim U_i + t)$.

At step $t$ (given $W_{t-1}$ with $t - 1 < r$):
- Each $N_j + W_{t-1}$ has dimension $\le r + (t - 1) \le 2r - 1 < 2r + 1 \le b$, hence is a proper subspace of $E$.
- Each $U_i + W_{t-1}$ with $U_i + W_{t-1} \ne E$ is a proper subspace of $E$.
Since $K$ is infinite, $E$ is not a finite union of proper subspaces, so there exists $w_t \in E$ outside every $N_j + W_{t-1}$ and every proper $U_i + W_{t-1}$. Setting $W_t = W_{t-1} + K w_t$ maintains (1) and increases $\dim(U_i + W_{t-1})$ by $1$ whenever $U_i + W_{t-1} \ne E$.
At $t = r$, since $\dim U_i \ge b - r$, we have $\dim(U_i + W_r) = b$, i.e. $U_i + W_r = E$, so $W_r \cap L_i \ne \emptyset$. Moreover $W_r \cap N_j = \{0\} \implies W_r^\perp + V_j = (W_r \cap N_j)^\perp = F$, so $W_r^\perp \cap R_j \ne \emptyset$. $\square$

#### Subcase I.2: Finite Field $|K| = q \ge 2$ and $m \le 3$
We inductively select $x_0 \in L_0, \dots, x_{m-1} \in L_{m-1}$ such that $W_k := \mathrm{span}\{x_0, \dots, x_{k-1}\}$ satisfies $W_k \cap N_j = \{0\}$ for all $j \in \mathrm{Fin}\, m$.
At step $k$ ($0 \le k < m$, so $\dim W_k \le k \le m - 1$):
- If $0 \in L_k$, pick $x_k = 0 \in L_k$; then $W_{k+1} = W_k$ preserves $W_{k+1} \cap N_j = \{0\}$.
- If $0 \notin L_k$, let $S_j := N_j + W_k$ ($\dim S_j \le r + k$). For each $j$, if $S_j \cap L_k \ne \emptyset$, pick $z \in S_j \cap L_k$. Since $0 \notin L_k = z + U_k$, we have $z \notin U_k$, so $S_j \cap U_k \subsetneq S_j$ has dimension $\le \dim S_j - 1 \le r + k - 1$ (and $S_j \cap L_k = z + (S_j \cap U_k)$). Therefore:
  $$|S_j \cap L_k| \le q^{r + k - 1} \le q^{r + m - 2}.$$
  Summing over all $j \in \mathrm{Fin}\, m$:
  $$\left|\bigcup_{j=0}^{m-1} (S_j \cap L_k)\right| \le m \cdot q^{r + m - 2} < q^2 \cdot q^{r + m - 2} = q^{m + r} \le |L_k|,$$
  since $m \le 3 < 4 \le q^2$!
  Hence there exists $x_k \in L_k \setminus \bigcup_j (N_j + W_k)$, and setting $W_{k+1} = W_k + K x_k$ maintains $W_{k+1} \cap N_j = \{0\}$.
At $k = m$, $W_m$ satisfies $x_i \in W_m \cap L_i$ and $W_m \cap N_j = \{0\} \implies W_m^\perp \cap R_j \ne \emptyset$. $\square$

#### Subcase I.3: Finite Field $|K| = q \ge 2$ and $m \ge 4$ (and $r \ge 1$)
Set $a := \lfloor m / 2 \rfloor \ge 2$, $c := m - a = \lceil m / 2 \rceil \ge 2$, and $d := r + a$.
Consider the finite sample space $\Omega := (\mathrm{Fin}\, d \to E)$ of size $|\Omega| = q^{b d}$. For each $\vec{w} \in \Omega$, let $W(\vec{w}) := \mathrm{span}_K\{\vec{w}(t) : t \in \mathrm{Fin}\, d\}$.
Define the bad sets:
$$A_i := \{ \vec{w} \in \Omega : W(\vec{w}) \cap L_i = \emptyset \}, \qquad B_j := \{ \vec{w} \in \Omega : W(\vec{w})^\perp \cap R_j = \emptyset \}.$$

- **Bounding $|A_i|$:** If $0 \in L_i$, $A_i = \emptyset$. Otherwise $u_i \notin U_i$, so $\dim M_i \ge 1$ and $P_i := \{ \eta \in M_i : B(u_i, \eta) = 1 \}$ is an affine hyperplane of $M_i$ of size $|P_i| = q^{\dim M_i - 1} \le q^{r - 1}$. By Lemma 1.1(3), if $\vec{w} \in A_i$ (so $u_i \notin W(\vec{w}) + U_i$), there exists $\eta \in (W(\vec{w}) + U_i)^\perp = W(\vec{w})^\perp \cap M_i$ with $B(u_i, \eta) = 1$, i.e. $\eta \in P_i$ and $\forall t,\ B(\vec{w}(t), \eta) = 0$. Since every $\eta \in P_i$ is nonzero, $\{w \in E : B(w, \eta) = 0\}$ has size $q^{b - 1}$, so:
  $$|A_i| \le |P_i| \cdot (q^{b - 1})^d \le q^{r - 1 + d(b - 1)} = q^{b d - (a + 1)}.$$

- **Bounding $|B_j|$:** If $0 \in R_j$, $B_j = \emptyset$. Otherwise $v_j \notin V_j$, so $\dim N_j \ge 1$ and $Q_j := \{ \xi \in N_j : B(\xi, v_j) = 1 \}$ has size $|Q_j| = q^{\dim N_j - 1} \le q^{r - 1}$. By Lemma 1.1(4), if $\vec{w} \in B_j$ (so $v_j \notin W(\vec{w})^\perp + V_j$), there exists $\xi \in (W(\vec{w})^\perp + V_j)^\perp = W(\vec{w}) \cap N_j$ with $B(\xi, v_j) = 1$, i.e. $\xi \in Q_j$ and $\xi \in W(\vec{w})$. Since $\xi \ne 0$, $\xi \in W(\vec{w})$ iff there exists a nonzero coefficient vector $\gamma \in (\mathrm{Fin}\, d \to K) \setminus \{0\}$ with $\sum_t \gamma(t) \vec{w}(t) = \xi$. For each fixed $\gamma \ne 0$, the linear map $\vec{w} \mapsto \sum_t \gamma(t) \vec{w}(t)$ is surjective onto $E$, so its fiber over $\xi$ has cardinality $q^{b(d - 1)}$. Since there are $q^d - 1$ nonzero $\gamma$'s:
  $$|B_j| \le |Q_j| \cdot (q^d - 1) \cdot q^{b(d - 1)} \le q^{r - 1} (q^d - 1) q^{b(d - 1)} < q^{r - 1 + d + b(d - 1)} = q^{b d - (b - d - r + 1)} \le q^{b d - (c + 1)},$$
  using $b - d - r + 1 \ge (m + 2r) - (r + a) - r + 1 = c + 1$ and $q^d - 1 < q^d$!

- **Comparing the union bound with $|\Omega| = q^{b d}$:**
  Note that $A_i, B_j$ satisfy:
  $$\left|\bigcup_{i} A_i \cup \bigcup_{j} B_j\right| \le \sum_i |A_i| + \sum_j |B_j| < m \cdot q^{b d - (a + 1)} + m \cdot q^{b d - (c + 1)},$$
  where the strict inequality holds because $m \ge 1$ and every $B_j$ satisfies $|B_j| < q^{b d - (c + 1)}$ (even when $B_j = \emptyset$, since $0 < q^{b d - (c + 1)}$!).
  Multiplying by $q^{c + 1}$, it suffices to verify in $\mathbb{N}$ that:
  $$m \cdot (q^{c - a} + 1) \le q^{c + 1}.$$
  - If $m = 2a$ ($c = a \ge 2$): $2a \cdot 2 = 4a \le 2^{a + 1} \le q^{a + 1}$ (since $a \le 2^{a - 1}$ for all $a \ge 1$).
  - If $m = 2a + 1$ ($c = a + 1$, $a \ge 2$): $(2a + 1)(q + 1) \le q^{a + 2}$ (at $a = 2$: $5(q+1) \le q^4$ for all $q \ge 2$; by induction, $2(q+1) \le q^{a+2}$ so $(2a+3)(q+1) \le 2 q^{a+2} \le q^{a+3}$).
  Hence there exists $\vec{w} \in \Omega \setminus (\bigcup_i A_i \cup \bigcup_j B_j)$, giving $W(\vec{w}) \cap L_i \ne \emptyset$ and $W(\vec{w})^\perp \cap R_j \ne \emptyset$ for all $i, j$! $\square$

---

### Part II: Schur-Complement Peeling for $T \ne 0$ (Lemma 2.5)

Suppose $m \ge 1$ and $T_{i_0, j_0} = \lambda \ne 0$.
1. **Choosing $x_{i_0} \in L_{i_0} \setminus \bigcup_{j} N_j$:**
   - If $K$ is finite ($|K| = q \ge 2$): $|L_{i_0}| \ge q^{b - r} \ge q^{m + r}$, while $|\bigcup_j N_j| \le m \cdot q^r < q^m \cdot q^r = q^{m + r}$ since $m < 2^m \le q^m$ for all $m \ge 1$.
   - If $K$ is infinite: $\dim U_{i_0} \ge m + r > r \ge \dim N_j$, so $(N_j - u_{i_0}) \cap U_{i_0}$ are finitely many proper affine subspaces of $U_{i_0}$ and cannot cover $U_{i_0}$.
2. **Choosing $y_{j_0} \in R_{j_0}^* \setminus \bigcup_{i \ne i_0} M_i$:**
   Since $x_{i_0} \notin N_{j_0} = V_{j_0}^\perp$, the linear map $v \mapsto B(x_{i_0}, v)$ on $V_{j_0}$ is surjective onto $K$. Thus $R_{j_0}^* := \{ y \in R_{j_0} : B(x_{i_0}, y) = \lambda \}$ is a nonempty affine subspace of direction $V_{j_0}^* = V_{j_0} \cap \ker B(x_{i_0}, \cdot)$ of dimension $\dim V_{j_0} - 1 \ge b - r - 1 \ge (m - 1) + r$.
   - If $m = 1$: the index set $\{i \ne i_0\}$ is empty, so any $y_{j_0} \in R_{j_0}^*$ works.
   - If $m \ge 2$ and $K$ is finite: $|R_{j_0}^*| \ge q^{m - 1 + r} > (m - 1) q^r \ge |\bigcup_{i \ne i_0} M_i|$ since $m - 1 < 2^{m - 1} \le q^{m - 1}$.
   - If $m \ge 2$ and $K$ is infinite: $\dim V_{j_0}^* \ge (m - 1) + r > r \ge \dim M_i$, so $R_{j_0}^*$ is not covered by $\bigcup_{i \ne i_0} M_i$.
3. **Nondegenerate Restricted Pairing & Shifted Affine Constraints:**
   Define $E' := \{ x \in E : B(x, y_{j_0}) = 0 \}$ and $F' := \{ y \in F : B(x_{i_0}, y) = 0 \}$.
   Since $B(x_{i_0}, y_{j_0}) = \lambda \ne 0$, both functionals are nonzero, so $\dim E' = \dim F' = b - 1 \ge (m - 1) + 2r$.
   Moreover $B|_{E' \times F'}$ is nondegenerate: any $y \in F$ decomposes as $y = (B(x_{i_0}, y)/\lambda) y_{j_0} + y'$ with $y' \in F'$, so $x' \in E'$ orthogonal to $F'$ is orthogonal to all of $F$, hence $x' = 0$ (and symmetrically for $y' \in F'$).
   For each $i \ne i_0$, since $y_{j_0} \notin M_i = U_i^\perp$, there exists $u^*_i \in U_i$ with $B(u_i + u^*_i, y_{j_0}) = T_{i, j_0}$. Set $u'_i := (u_i + u^*_i) - (T_{i, j_0}/\lambda) x_{i_0} \in E'$ and $U'_i := U_i \cap E'$ ($\dim U'_i = \dim U_i - 1 \ge (b - 1) - r$).
   Symmetrically, for each $j \ne j_0$, since $x_{i_0} \notin N_j$, we get $v'_j \in F'$ and $V'_j := V_j \cap F'$ ($\dim V'_j \ge (b - 1) - r$).
4. **Inductive Reconstruction:**
   Apply the induction hypothesis on $(E', F', B|_{E' \times F'})$ to the $(m - 1) \times (m - 1)$ Schur complement $T'_{i, j} := T_{i, j} - T_{i, j_0} T_{i_0, j} / \lambda$ to obtain $x'_i \in u'_i + U'_i$ ($i \ne i_0$) and $y'_j \in v'_j + V'_j$ ($j \ne j_0$).
   Set $x_i := (T_{i, j_0}/\lambda) x_{i_0} + x'_i \in L_i$ ($i \ne i_0$) and $y_j := (T_{i_0, j}/\lambda) y_{j_0} + y'_j \in R_j$ ($j \ne j_0$).
   Direct bilinearity gives $B(x_i, y_j) = T_{i, j}$ for all $i, j \in \mathrm{Fin}\, m$! $\square$

---

## 3. Companion Theorems, Walls, and Encoding-Density Corollaries

1. **Global Affine Systems & Base Change $\mathbb{F}_2 \to K$:**
   If $A(X, Y) = c$ is a nonempty global affine system over $\mathbb{F}_2$ (with particular solution $(X_0, Y_0)$) whose individual left/right row column-blocks all have $\mathbb{F}_2$-rank $\le r$, then over **every** field extension $K / \mathbb{F}_2$ (e.g. $K = \mathbb{F}_2$ or $\mathbb{F}_4$), the independent-row kernels $U_i = \ker(A_{L,i,K})$ and $V_j = \ker(A_{R,j,K})$ have dimension $\ge b - r$, so Theorem 2.1 yields surjectivity onto all $T \in K^{m \times m}$ at $b \ge m + 2r$.

2. **Target-Independent Fixed-$X$ Upper Bound (`[ADVANCE 2]`):**
   Over a finite field $|K| = q$, if $m \cdot q^{r + m - 1} - (m - 1) < q^{b - r}$ (in particular whenever $m \le q$ at $b \ge m + 2r$, or whenever $b \ge m + 2r + \lceil \log_q m \rceil$), a single target-independent $X \in \prod_i L_i$ exists with $\mathrm{rank}(X) = m$ and $\mathrm{rowspan}(X) \cap N_j = \{0\}$ for all $j$, so every target $T \in K^{m \times m}$ is attained using the **same** $X$.

3. **Sharp Width Wall at $b = m + 2r - 1$ (`[WALL 1]`):**
   For every field $K$, $m \ge 1, r \ge 0$, $b = m + 2r - 1$, putting $x_{i, t} = 0$ ($t < r$) on every left row and $y_{j, t} = 0$ ($t \ge b - r$) on every right row forces $X Y^\top$ to factor through the $m - 1$ middle coordinates, so $\mathrm{rank}(X Y^\top) \le m - 1 < m = \mathrm{rank}(I_m)$, missing $I_m$.

4. **Adaptive vs. Target-Independent Separation Wall at $b = m + 2r$ (`[WALL 2]`):**
   For every finite field $K$ of size $q$ with $m = q + 1, r = 1, b = q + 3$, setting $L_i = \{x : x_{b-1} = 0\}$ and $R_j = \ell_j^\perp$ where $\ell_1, \dots, \ell_{q+1}$ are the $q + 1$ lines of the $2$-plane $\mathrm{span}\{e_0, e_1\} \subseteq U$, **no** fixed $X \in \prod L_i$ hits all targets $T \in K^{m \times m}$ (every $m$-subspace of the $(m+1)$-space $U$ meets the $2$-plane in a nonzero vector, hitting some $\ell_{j_0}$), whereas adaptive $X(T)$ hits all targets by Theorem 2.1.

5. **`2^{r+1}` Sheet-Cover Lower Bound (`[ADVANCE 3]`):**
   For $m \ge 1$ and $b \ge m + 2r$, any nonempty binary affine sheet $W = \{(X, Y) : A(X, Y) = c\}$ avoiding a fiber $\{X Y^\top = T\}$ over an extension $K / \mathbb{F}_2$ must have some individual row block of $\mathbb{F}_2$-rank $\ge r + 1$, hence $\mathrm{rank}(A) \ge r + 1$ and $|W| \le 2^{2mb - (r+1)}$. Choosing the maximal admissible $r = \lfloor (b - m)/2 \rfloor$ (so $b \ge m + 2r$), any finite family of such sheets covering the Boolean cube $(\mathbb{F}_2^{m \times b})^2$ over a fixed extension $K / \mathbb{F}_2$ with possibly sheet-dependent avoided fibers $T_\alpha$ (as formalized in `bilinear_ksound_affine_cover_lower_bound`; applying the per-sheet bound `bilinear_ksound_sheet_rank_and_card` separately before summing densities yields the same lower bound when $K_\alpha / \mathbb{F}_2$ also varies by sheet) has cardinality $\ge 2^{\lfloor (b - m)/2 \rfloor + 1}$. *(This lower bound is not claimed to be pointwise tight: e.g., at $m = 1, r = 1, b = 3, K = \mathbb{F}_2$, any fiber-avoiding affine sheet makes $x \cdot y$ constant and is totally isotropic of dimension $\le 3$, forcing $\ge 8$ sheets whereas the bound gives $4$.)*
