# Alien Hunter #5B — Higher Algebraic, Homological, & Geometric Proofs

> **Scope:** Complete algebraic proofs, exact counterexamples, and asymptotic ceiling theorems backing every experiment in [probe_alien5b.py](probe_alien5b.py) (summarized in [ALIEN_HUNT_5B.md](ALIEN_HUNT_5B.md)). Every engine is audited strictly against the **Dual-Escape Mandate (Rule #0)**: (a) escaping the $O(n)$ linear-dimension ceiling, AND (b) resisting 4–5 gate unrestricted fan-out scramblers (`MC4_KILLER_6`, `FANOUT_MC4..5`), `AND_n`, `QUAD_MAX`, and `RAND`.

---

## Part 1 — Engine 5B-1: Non-Linear Algebraic Gromov Waists

Let $f : \mathbb{F}_2^n \to \mathbb{F}_2$ and $\mathrm{RM}(d, n)$ denote the $\mathbb{F}_2$-space of Boolean polynomials of algebraic degree $\le d$. For any allowed family $\mathcal{F} \subseteq \{g : \mathbb{F}_2^n \to \mathbb{F}_2\}$ of foliation coordinates, define the **$\mathcal{F}$-to-degree-$r$ algebraic Gromov waist**:
$$\mathrm{waist}_{\mathcal{F} \to r}(f) := \min\Big\{ k \ge 0 : \exists\, q_1, \dots, q_k \in \mathcal{F},\; \forall c \in \mathbb{F}_2^k,\; \exists\, p_c \in \mathrm{RM}(r, n) \text{ with } f|_{F_c} = p_c|_{F_c} \Big\},$$
where $F_c := \{x \in \mathbb{F}_2^n : q_j(x) = c_j \;\forall j \in [k]\}$. We study four nested families targeting quadratic fibers ($r = 2$):
1. **Linear (`waist_quad` / `w_lin`):** $\mathcal{F} = \mathrm{RM}(1, n)$ (Alien Hunter #4B baseline).
2. **Symplectic-Rank-$\le 1$ Quadratic (`waist_{SR1->Q}`):** $\mathcal{F} = \{u v \oplus \ell : u, v, \ell \in \mathrm{RM}(1, n)\}$ (quadratics whose alternating bilinear form has rank $\le 2$, i.e., a single `AND` gate plus an affine shift).
3. **General Quadratic (`waist_{Q->Q}`):** $\mathcal{F} = \mathrm{RM}(2, n)$ (arbitrary quadratic forms).
4. **Triangular-Quadratic (`waist_{\triangle Q -> Q}`):** sequences $(h_1, \dots, h_k)$ where $h_1 \in \mathrm{RM}(2, n)$ and for each $j \ge 2$, $h_j$ restricts to a quadratic polynomial on every simultaneous fiber of $(h_1, \dots, h_{j-1})$.

### Lemma 1.1 (Global Algebraic Equivalence & $k = 1$ Factorization Identity)
For any $q_1, \dots, q_k : \mathbb{F}_2^n \to \mathbb{F}_2$, the function $f$ restricts to $\mathrm{RM}(r, n)$ on every fiber $F_c$ ($c \in \mathbb{F}_2^k$) if and only if
$$f(x) = \sum_{S \subseteq [k]} h_S(x) \prod_{j \in S} q_j(x) \qquad \text{for some } h_S \in \mathrm{RM}(r, n).$$
In particular, for $k = 1$ and $r = 2$:
$$\mathrm{waist}_{Q \to Q}(f) \le 1 \;\iff\; \exists\, q, A \in \mathrm{RM}(2, n) \text{ such that } f \equiv q \cdot A \pmod{\mathrm{RM}(2, n)},$$
and $\mathrm{waist}_{\mathrm{SR1} \to Q}(f) \le 1$ holds iff such a factorization exists with $q = u v \oplus \ell$ of symplectic rank $\le 1$.

*Proof.* ($\Rightarrow$) If $f|_{F_c} = p_c|_{F_c}$ with $p_c \in \mathrm{RM}(r, n)$, then globally $f(x) = \sum_{c \in \mathbb{F}_2^k} \big(\prod_{j=1}^k (q_j(x) \oplus c_j \oplus 1)\big) p_c(x)$; expanding the products over $S \subseteq [k]$ yields $h_S = \sum_c \varepsilon_{c, S} p_c \in \mathrm{RM}(r, n)$. ($\Leftarrow$) Substituting $q_j(x) = c_j$ into $\sum_S h_S(x) \prod_{j \in S} q_j(x)$ immediately gives a linear combination of $h_S \in \mathrm{RM}(r, n)$. For $k = 1$, $f = (1 \oplus q) B \oplus q C = q (B \oplus C) \oplus B \equiv q A \pmod{\mathrm{RM}(2, n)}$ with $A = B \oplus C \in \mathrm{RM}(2, n)$. $\square$

---

### Theorem 5B-1A (Universal Foliation-Codimension $O(n)$ Ceiling)
For **every** foliation family $\mathcal{F}$ containing the linear coordinate forms ($\mathrm{RM}(1, n) \subseteq \mathcal{F}$ — including linear, SR1, general quadratic, degree-$\le d$, and triangular-quadratic foliations) and **every** Boolean function $f : \mathbb{F}_2^n \to \mathbb{F}_2$:
$$\mathrm{waist}_{\triangle Q \to Q}(f) \le \mathrm{waist}_{Q \to Q}(f) \le \mathrm{waist}_{\mathrm{SR1} \to Q}(f) \le \mathrm{waist}_{\mathrm{quad}}(f) \le n - 2,$$
$$\mathrm{waist}_{\mathcal{F} \to \mathrm{Aff}}(f) \le \mathrm{waist}_{\mathrm{aff}}(f) \le n - 1.$$

*Proof.* Choosing $q_1 = x_1, \dots, q_{n-2} = x_{n-2} \in \mathrm{RM}(1, n) \subseteq \mathcal{F}$ partitions $\mathbb{F}_2^n$ into $2^{n-2}$ affine $2$-planes (in $(x_{n-1}, x_n)$), on each of which every Boolean function has degree $\le 2$. Likewise $q_1 = x_1, \dots, q_{n-1} = x_{n-1}$ yields $1$-dimensional lines, on each of which every function is affine. Thus **no pure fiber-count foliation waist can ever escape the $O(n)$ ceiling**. $\square$

---

### Theorem 5B-1B (Exact Five-Symmetry Invariance & 2x `AND_n` vs. `RAND_n` Separation)
1. **Golden Symmetries & Exact Dummy-Wire Stabilization:** $\mathrm{waist}_{\mathrm{SR1} \to Q}(f)$, $\mathrm{waist}_{Q \to Q}(f)$, and $\mathrm{waist}_{\triangle Q \to Q}(f)$ are **100% invariant** under `+LIN`, `+QUAD`, $\mathrm{GL}_n(\mathbb{F}_2)$, input translations, AND dummy-wire extension $f_{\mathrm{ext}}(x_1, \dots, x_n, x_{n+1}) = f(x_1, \dots, x_n)$.
2. **Exact 2x Asymptotic Split (`AND_n` vs. `RAND_n`):**
   $$\mathrm{waist}_{Q \to Q}(f) \ge \left\lceil \frac{\deg(f) - 2}{2} \right\rceil, \qquad \mathrm{waist}_{Q \to Q}(\mathrm{AND}_n) = \mathrm{waist}_{\mathrm{SR1} \to Q}(\mathrm{AND}_n) = \left\lceil \frac{n - 2}{2} \right\rceil,$$
   whereas for a uniformly random $n$-bit function $f_{\mathrm{rand}}$, with probability $1 - o(1)$,
   $$\mathrm{waist}_{Q \to Q}(f_{\mathrm{rand}}) \ge n - 2\log_2 n - O(1), \qquad \mathrm{waist}_{\triangle Q \to Q}(f_{\mathrm{rand}}) \ge n - 2\log_2 n - O(1).$$

*Proof.*
1. $\mathrm{AGL}_n(\mathbb{F}_2)$ preserves symplectic rank and $\mathrm{RM}(2, n)$; adding $q_0 \in \mathrm{RM}(2, n)$ shifts each fiber polynomial $p_c \mapsto p_c \oplus q_0 \in \mathrm{RM}(2, n)$. For dummy-wire stabilization: any foliation $(q_1(x), \dots, q_k(x))$ for $f$ lifts identically to $f_{\mathrm{ext}}$, giving $\mathrm{waist}(f_{\mathrm{ext}}) \le \mathrm{waist}(f)$. Conversely, given $(q_1(x, x_{n+1}), \dots, q_k(x, x_{n+1}))$ flattening $f_{\mathrm{ext}}$ to $\mathrm{RM}(2, n + 1)$ on all fibers $F_c \subset \mathbb{F}_2^{n+1}$, **restrict to the hyperplane $x_{n+1} = 0$**: each $\bar{q}_j(x) := q_j(x, 0)$ lies in the same class (restricting a symplectic-rank-$\le 1$ form $u(x, x_{n+1})v(x, x_{n+1}) \oplus \ell(x, x_{n+1})$ to $x_{n+1} = 0$ preserves symplectic rank $\le 1$!), and every fiber $\bar{F}_c = \{\bar{q}_j(x) = c_j\}$ satisfies $\bar{F}_c \times \{0\} \subseteq F_c$, so $f|_{\bar{F}_c} = p_c(\cdot, 0)|_{\bar{F}_c}$ with $p_c(\cdot, 0) \in \mathrm{RM}(2, n)$. Hence $\mathrm{waist}(f_{\mathrm{ext}}) = \mathrm{waist}(f)$.
2. By Lemma 1.1, $f = \sum_{S \subseteq [k]} h_S \prod_{j \in S} q_j$ has degree $\le 2k + 2$, giving $k \ge \lceil (\deg(f) - 2)/2 \rceil$. For $\mathrm{AND}_n = x_1 \cdots x_n$, set $k = \lceil (n - 2)/2 \rceil$ and pair variables via rank-1 quadratics $q_j = x_{2j-1} x_{2j}$ ($j = 1, \dots, k$): on every fiber $c \ne 1^k$, $\mathrm{AND}_n|_{F_c} \equiv 0$, while on $c = 1^k$, $x_1 = \dots = x_{2k} = 1$ leaves at most $2$ free variables, so $\mathrm{AND}_n|_{F_{1^k}}$ has degree $\le 2$. For counting: a $k$-step triangular-quadratic foliation specifies $1 + 2 + \dots + 2^{k-1} = 2^k - 1$ quadratics for $(h_1, \dots, h_k)$ and $2^k$ quadratics for the fiber functions $p_c$, totaling $(2^{k+1} - 1)\binom{n+1}{2} + 2^{k+1}$ bits. Covering $2^{2^n}$ functions requires $2^{k+1} \cdot \frac{n^2 + n + 2}{2} \ge 2^n$, forcing $k \ge n - 2\log_2 n - O(1)$. $\square$

*(Whereas Alien Hunter #4B's linear `waist_quad` tied `AND_n = RAND_n = n - 2`, quadratic waist cleanly splits `AND_n` ($\approx n/2$) from `RAND_n` ($\approx n - 2\log_2 n$) by a factor of $2$!)*

---

### Theorem 5B-1C (Exponential-Strata Inversion Trap for Weighted Algebraic Waists)
Define two complexity-weighted non-linear waists that charge **not** codimension $k$, but the total count of algebraic strata:
1. **Bézout Quadratic-Monomial Waist:** $W_{\mathrm{Bez}}(f) := \min\big\{ k + |\{S \subseteq [k] : h_S \not\equiv 0\}| : f = \sum_{S \subseteq [k]} h_S \prod_{j \in S} q_j,\; q_j \in \mathrm{RM}(2, n),\; h_S \in \mathrm{RM}(1, n)\big\}$.
2. **Affine-Piecewise Quadratic Partition Waist:** $\mathrm{apw}_{\mathrm{quad}}(f) := \min\big\{ M : \mathbb{F}_2^n = \bigsqcup_{i=1}^M A_i,\; A_i \text{ affine},\; \deg(f|_{A_i}) \le 2\big\}$.

Then **both** invariants break $O(n)$ exponentially on random functions, **yet neither can prove an $\omega(n)$ lower bound on $\mathrm{MC}(f)$**:
$$W_{\mathrm{Bez}}(f_{\mathrm{rand}}) = \Omega\!\left(\frac{2^n}{n^2}\right), \quad \mathrm{apw}_{\mathrm{quad}}(f_{\mathrm{rand}}) = \Omega\!\left(\frac{2^n}{n^2}\right),$$
$$\text{while for every } s\text{-AND fan-out circuit:} \quad W_{\mathrm{Bez}}(f) \le 2^s + s, \quad \mathrm{apw}_{\mathrm{quad}}(f) \le 3^{s - 1}.$$

*Proof.*
- **Random lower bounds:** Choosing $k$ quadratics ($k \binom{n+1}{2}$ bits) and $M$ active monomials $(S, h_S)$ ($M(k + n + 1)$ bits) covers at most $2^{k n^2 + M(k + n + 1)}$ functions, forcing $\max(k, M) = \Omega(2^n / n^2)$ (since $W_{\mathrm{Bez}} \le n + 2^n$). Likewise each affine subspace $A_i$ plus quadratic $p_i \in \mathrm{RM}(2, n)$ takes $O(n^2)$ bits, so $M \cdot O(n^2) \ge 2^n \implies \mathrm{apw}_{\mathrm{quad}}(f_{\mathrm{rand}}) = \Omega(2^n / n^2)$.
- **Fan-out upper bounds:** For any $s$-AND circuit with gates $g_1, \dots, g_s$, each gate $g_j = u_j v_j$ partitions any affine piece on which $g_1, \dots, g_{j-1}$ are constant into **3 disjoint affine subspaces**: $\{u_j = 0\}$ ($g_j = 0$), $\{u_j = 1, v_j = 0\}$ ($g_j = 0$), and $\{u_j = 1, v_j = 1\}$ ($g_j = 1$). Inductively, the first $s - 1$ gates partition $\mathbb{F}_2^n$ into $\le 3^{s-1}$ disjoint affine subspaces on each of which $g_1, \dots, g_{s-1}$ are constant and hence $g_s$ (and $f$) is quadratic, proving $\mathrm{apw}_{\mathrm{quad}}(f) \le 3^{s-1}$. Similarly, fixing one linear input per gate for $g_1, \dots, g_s$ gives $k \le s$ linear/quadratic forms with at most $2^s$ active monomials, so $W_{\mathrm{Bez}}(f) \le s + 2^s$.
- **Inversion collapse:** Inverting $\phi(s) = 3^{s-1}$ or $2^s + s$ against the maximum possible value $O(2^n / n^2)$ immediately yields $\mathrm{MC}(f) \ge \log_3(\Omega(2^n / n^2)) = O(n)$. $\square$

---

### Theorem 5B-1E (Constructive Symplectic-Rank-1 Quadratic Foliation Wall — Exact `MC <= 3 => waist_{SR1->Q} <= 1`)
Let $f : \mathbb{F}_2^n \to \mathbb{F}_2$ ($n \ge 1$) be computed by an **arbitrary unrestricted fan-out circuit** (free `XOR`, `NOT`, constants) with $\mathrm{MC}(f) \le 3$ `AND` gates $g_1, g_2, g_3$. Then there exists an **explicit, closed-form symplectic-rank-$\le 1$ quadratic form** $q_1 = u v \oplus \ell \in \mathrm{RM}(2, n)$ such that $f|_{q_1 = 0}$ and $f|_{q_1 = 1}$ both lie in $\mathrm{RM}(2, n)$. Equivalently:
$$\mathrm{MC}(f) \le 3 \implies \mathrm{waist}_{Q \to Q}(f) \le \mathrm{waist}_{\mathrm{SR1} \to Q}(f) \le 1,$$
and conversely $\mathrm{waist}_{\mathrm{SR1} \to Q}(f) \ge 2 \implies \mathrm{MC}(f) \ge 4$.

*Proof.* Write the three gates and output in complete generality with $a_i, b_i, c_1, d_1, \alpha_i \in \mathbb{F}_2$ and affine forms $u_i, v_i, \ell \in \mathrm{RM}(1, n)$:
$$g_1 = u_1 v_1, \qquad g_2 = (a_1 g_1 \oplus u_2)(b_1 g_1 \oplus v_2) = u_2 v_2 \oplus g_1(a_1 v_2 \oplus b_1 u_2 \oplus a_1 b_1),$$
$$g_3 = (a_2 g_2 \oplus c_1 g_1 \oplus u_3)(b_2 g_2 \oplus d_1 g_1 \oplus v_3), \qquad f = \alpha_1 g_1 \oplus \alpha_2 g_2 \oplus \alpha_3 g_3 \oplus \ell.$$
Since $g_1$ has symplectic rank $\le 1$, if $\alpha_3 = 0$ or $a_2 = b_2 = 0$, setting **$q_1 := g_1$** makes $g_1$ constant and hence $g_2, g_3, f$ all quadratic on both fibers $q_1 \in \{0, 1\}$. Assume therefore $\alpha_3 = 1$ and $(a_2, b_2) \ne (0, 0)$.

- **Case 1 ($a_2 = b_2 = 1$):** Using $g_2^2 = g_2$, expand
  $$g_3 = g_2\big((c_1 \oplus d_1) g_1 \oplus W\big) \oplus (c_1 g_1 \oplus u_3)(d_1 g_1 \oplus v_3), \qquad W := 1 \oplus u_3 \oplus v_3 \in \mathrm{RM}(1, n).$$
  - If $c_1 \oplus d_1 = 1$: set **$q_1 := g_1 \oplus W$** (symplectic rank $\le 1$!). On the fiber $q_1 = c \in \{0, 1\}$, we have $g_1 = W \oplus c \in \mathrm{RM}(1, n)$, which makes $g_2$ quadratic, $(c_1 g_1 \oplus u_3)(d_1 g_1 \oplus v_3)$ quadratic, AND $g_2(g_1 \oplus W) = c\, g_2$ quadratic! Hence $f$ is quadratic on both fibers.
  - If $c_1 \oplus d_1 = 0$ ($c_1 = d_1$): the second term simplifies via $g_1^2 = g_1$ to $c_1 g_1 W \oplus u_3 v_3$, so $g_3 = W(g_2 \oplus c_1 g_1) \oplus u_3 v_3$, reducing identically to Case 2a below with $v_3 \leftarrow W$.

- **Case 2 ($a_2 = 1, b_2 = 0$, symmetric to $a_2 = 0, b_2 = 1$):** $g_3 = (g_2 \oplus c_1 g_1 \oplus u_3)(d_1 g_1 \oplus v_3)$.
  - **Subcase 2b ($d_1 = 1$):** Set **$q_1 := g_1 \oplus v_3$** (symplectic rank $\le 1$!). On $q_1 = c \in \{0, 1\}$, $g_1 = v_3 \oplus c$ is affine, so $g_2$ is quadratic and $g_3 = c(g_2 \oplus c_1(v_3 \oplus c) \oplus u_3)$ is quadratic on both fibers!
  - **Subcase 2a ($d_1 = 0$):** Here $g_3 = (g_2 \oplus c_1 g_1 \oplus u_3) v_3$. Set the affine form $w := v_3 \oplus \alpha_2$. Since $v_3 = w \oplus \alpha_2$ and $g_1, u_3 v_3, \ell \in \mathrm{RM}(2, n)$,
    $$f \equiv w \cdot (g_2 \oplus c_1 g_1) \pmod{\mathrm{RM}(2, n)}.$$
    Now exhaust the four possibilities for $(a_1, b_1) \in \mathbb{F}_2^2$:
    1. $(a_1, b_1) = (0, 0)$: $g_2 = u_2 v_2 \in \mathrm{RM}(2, n)$. Set **$q_1 := w$** (linear, symplectic rank $0$). On $w = 0$, $f \equiv 0$; on $w = 1$, $f \equiv u_2 v_2 \oplus c_1 g_1 \in \mathrm{RM}(2, n)$.
    2. $(a_1, b_1) = (1, 0)$ (symmetric to $(0, 1)$): $g_2 = (g_1 \oplus u_2) v_2$, so $f \equiv w v_2 u_2 \oplus g_1 w(v_2 \oplus c_1) \pmod{\mathrm{RM}(2, n)}$. Set **$q_1 := w (v_2 \oplus c_1)$** (symplectic rank $\le 1$!).
       - On $q_1 = 1$: $w = 1$ and $v_2 = 1 \oplus c_1$ are both constant, so $f \equiv (1 \oplus c_1) u_2 \oplus g_1 \in \mathrm{RM}(2, n)$.
       - On $q_1 = 0$: $w(v_2 \oplus c_1) = 0 \implies w v_2 = c_1 w$, so $f \equiv c_1 w u_2 \oplus 0 \in \mathrm{RM}(2, n)$!
    3. $(a_1, b_1) = (1, 1)$: $g_2 = u_2 v_2 \oplus g_1 (1 \oplus u_2 \oplus v_2)$, so $f \equiv w u_2 v_2 \oplus g_1 w (1 \oplus c_1 \oplus u_2 \oplus v_2) \pmod{\mathrm{RM}(2, n)}$. Set **$q_1 := w (1 \oplus c_1 \oplus u_2 \oplus v_2)$** (symplectic rank $\le 1$!).
       - On $q_1 = 1$: $w = 1$ and $u_2 \oplus v_2 = c_1$ (hence $u_2 v_2 = (1 \oplus c_1) u_2$ is affine!), so $f \equiv (1 \oplus c_1) u_2 \oplus g_1 \in \mathrm{RM}(2, n)$.
       - On $q_1 = 0$: $w(1 \oplus c_1 \oplus u_2 \oplus v_2) = 0 \implies w u_2 = w(v_2 \oplus 1 \oplus c_1) \implies w u_2 v_2 = w(v_2 \oplus 1 \oplus c_1) v_2 = c_1 w v_2 \in \mathrm{RM}(2, n)$, so $f \equiv c_1 w v_2 \in \mathrm{RM}(2, n)$!

In every case $q_1$ has symplectic rank $\le 1$ and flattens $f$ to $\mathrm{RM}(2, n)$ on both fibers. $\square$

*(Verified constructively in Section 1D of [probe_alien5b.py](probe_alien5b.py) with **`0 / 600` failures** across $250$ DAGs at $n = 5$, $250$ at $n = 6$, and $100$ at $n = 7$.)*

---

### Theorem 5B-1D (Triangular-Quadratic Slope-1 Fan-Out Wall — Halving `2s - 5` to `s - 2`)
For every $n \ge 1$ and every unrestricted fan-out circuit with $\mathrm{MC}(f) = s \ge 3$:
$$\mathrm{waist}_{\triangle Q \to Q}(f) \le s - 2.$$

*Proof.* Take the first $s - 3$ triangular-quadratic coordinates to be the circuit's own first $s - 3$ `AND` gate outputs $(h_1, \dots, h_{s-3}) = (g_1, \dots, g_{s-3})$ (on each fiber of $(g_1, \dots, g_{j-1})$, $g_j$ is a rank-1 quadratic in $x$, so this is a valid triangular-quadratic foliation). On every simultaneous fiber $c \in \mathbb{F}_2^{s-3}$, the gates $g_1, \dots, g_{s-3}$ are constants, leaving a 3-`AND`-gate circuit $(g_{s-2}, g_{s-1}, g_s)$. Applying Theorem 5B-1E separately on each fiber $c$ produces a single quadratic form $q_{s-2, c} \in \mathrm{RM}(2, n)$ flattening $f|_{F_c}$ to $\mathrm{RM}(2, n)$ on both sub-fibers. Total steps: $(s - 3) + 1 = s - 2$. $\square$

---

### Corollary 5B-1F (Sharpness at `MC = 3 -> 4`, Five-Line Proof of `MC(MAJ_6) >= 4`, & Exactness of `MC4_KILLER_6`)
1. **Five-Line Proof of $\mathrm{MC}(\mathrm{MAJ}_6) \ge 4$:** Suppose $\mathrm{waist}_{\mathrm{SR1} \to Q}(\mathrm{MAJ}_6) \le 1$. By Lemma 1.1, $\mathrm{MAJ}_6 \equiv (u v \oplus \ell) A \pmod{\mathrm{RM}(2, 6)}$, so its degree-4 top form $\sigma_4(x_0, \dots, x_5) = \sum_{|S|=4} x_S$ must satisfy $\sigma_4 = (u \wedge v) \wedge A_2$ in $\bigwedge^4(\mathbb{F}_2^6)^*$, forcing $\sigma_4|_{u = 0} \equiv 0$ (i.e., $\deg(\mathrm{MAJ}_6|_{u=0}) \le 3$ on the hyperplane $u = 0$). However, for **every** nonzero linear form $u = \sum_{i \in S} x_i$ on $\mathbb{F}_2^6$, substituting $x_k = \sum_{i \in S \setminus \{k\}} x_i$ into $\sigma_4$ leaves a nonzero degree-4 term (specifically for $|S| = 6$, $\sigma_4(x_0..x_4) \oplus 4\,\sigma_4(x_0..x_4) \equiv \sigma_4(x_0..x_4) \ne 0 \pmod 2$; verified `0 / 63` hyperplane degree drops in Section 1C!). Hence $\mathrm{waist}_{\mathrm{SR1} \to Q}(\mathrm{MAJ}_6) \ge 2$, and Theorem 5B-1E forces $\mathrm{MC}(\mathrm{MAJ}_6) \ge 4$.
2. **Strict Triple Hierarchy on `MAJ_6` (`1 < >=2 < 3`):** On $\mathrm{MAJ}_6$, the symplectic-rank-**2** quadratic $q = \sigma_2(x_0, x_1, x_2, x_3)$ flattens $\mathrm{MAJ}_6$ to $x_0 x_1$ on $\{q = 0\}$ and $x_4 x_5 \oplus (x_0 \oplus x_1 \oplus x_2 \oplus x_3)(x_4 \oplus x_5)$ on $\{q = 1\}$, proving:
   $$\mathrm{waist}_{Q \to Q}(\mathrm{MAJ}_6) = 1 \;<\; \mathrm{waist}_{\mathrm{SR1} \to Q}(\mathrm{MAJ}_6) \ge 2 \;<\; \mathrm{waist}_{\mathrm{quad}}(\mathrm{MAJ}_6) = 3.$$
3. **Tightness of Theorem 5B-1E & Irreducibility of `MC4_KILLER_6`:** Exhaustive search over all $2^{21} - 1$ quadratics on $n = 6$ (Section 1C) finds a symplectic-rank-2 witness (`wit=(11831, 5)`) giving $\mathrm{waist}_{Q \to Q}(\mathrm{MC4\_KILLER\_6}) = 1$, **zero** symplectic-rank-$\le 1$ witnesses (`0 / 41,664`), and exact linear waist $\mathrm{waist}_{\mathrm{quad}}(\mathrm{MC4\_KILLER\_6}) = 2$. Hence $\mathrm{waist}_{\mathrm{SR1} \to Q}(\mathrm{MC4\_KILLER\_6}) = 2$, proving via Theorem 5B-1E that $\mathrm{MC}(\mathrm{MC4\_KILLER\_6}) = 4$ is **exact** (irreducible to 3 gates) and proving Theorem 5B-1E is sharp at `MC = 3 -> 4`.

---

## Part 2 — Engine 5B-2: $A_\infty$-Algebras, Higher Massey Products, & Golod / Poincaré Obstructions

### Theorem 5B-2A (Étale Collapse of Unhomogenized Boolean Quotients $R / (B + I)$)
Let $R = \Bbbk[x_1, \dots, x_n]$ over any field $\Bbbk$, let $B = \langle x_1^2 - x_1, \dots, x_n^2 - x_n \rangle$ be the unhomogenized Boolean hypercube ideal, and let $I \subseteq R$ be **any** ideal (circuit ideal, NP witness ideal `3-SAT`/`3-COL`/`CLIQUE`/`Tseitin`, or arbitrary polynomial ideal). Set $Q := R / (B + I)$ and $V(I) := \{a \in \{0, 1\}^n : g(a) = 0 \;\forall g \in I\}$. Then:
1. $Q \cong \prod_{a \in V(I)} \Bbbk_a$ is a finite **étale (semisimple) $\Bbbk$-algebra**;
2. At every maximal ideal $\mathfrak{m}_a = (x_1 - a_1, \dots, x_n - a_n)$ with $a \in V(I)$, the localized Koszul CDGA $K^R(x - a) \otimes_R Q_{\mathfrak{m}_a} \cong \bigwedge^\bullet \Bbbk^n$ has **identically zero differential**, Betti numbers $\beta_k = \binom{n}{k}$, is **100% formal**, and has **all higher $A_\infty$-operations $m_k \equiv 0$ ($k \ge 3$) and all Massey products identically zero**.

*Proof.* By the Chinese Remainder Theorem, $R / B \cong \prod_{a \in \{0, 1\}^n} R / \mathfrak{m}_a \cong \prod_{a \in \{0, 1\}^n} \Bbbk_a$. Every quotient of a finite product of fields is the sub-product over the vanishing locus $V(I)$. Localizing at $\mathfrak{m}_a$ kills all factors $b \ne a$ and leaves $Q_{\mathfrak{m}_a} \cong R / \mathfrak{m}_a \cong \Bbbk$, on which $x_i - a_i$ acts by $0$. Thus the Koszul complex $K(Q_{\mathfrak{m}_a})$ is the exterior algebra $\bigwedge^\bullet \Bbbk^n$ with $\partial \equiv 0$, which is strictly formal with zero Massey products. $\square$

---

### The Canonical Non-Étale Lift: Artinian Projective Reduction $A(V)$ & Exact Koszul CDGA Setup
To obtain non-trivial homological obstructions from a Boolean variety $V \subseteq \{0, 1\}^n$, embed $V \hookrightarrow \mathbb{P}^n(\Bbbk)$ via $a \mapsto [1 : a_1 : \dots : a_n]$, form the homogeneous vanishing ideal $I_{\mathrm{hom}}(V) \subset S = \Bbbk[x_0, x_1, \dots, x_n]$ (which contains $x_i^2 - x_i x_0$), and mod out the regular non-zerodivisor $x_0$:
$$A(V) := S / \big(I_{\mathrm{hom}}(V) + \langle x_0 \rangle\big) \cong \Bbbk[x_1, \dots, x_n] / \mathrm{in}_{\mathrm{deg}}(I(V)).$$
Because $x_0$ is a non-zerodivisor on $S / I_{\mathrm{hom}}(V)$, the graded Betti numbers, Koszul homology $H_{p, j}(K(A(V))) \cong \mathrm{Tor}_p^{\Bbbk[x]}(A(V), \Bbbk)_j$, and all higher Massey products of $S / I_{\mathrm{hom}}(V)$ coincide **identically** with those of the finite-dimensional Artinian graded $\Bbbk$-algebra $A(V)$ (whose Hilbert function $H_{A(V)}(d) = \dim(\mathrm{RM}(d, n)|_V) - \dim(\mathrm{RM}(d-1, n)|_V)$ sums to $|V|$).

**Symmetries:**
- For $V = f^{-1}(1)$: $A(V)$ is **100% $\mathrm{AGL}_n(\mathbb{F}_2)$-invariant** (affine transformations lift to linear automorphisms of $\mathbb{P}^n$ fixing $x_0$).
- For $V = \mathrm{Graph}(f) = \{(x, f(x)) : x \in \mathbb{F}_2^n\} \subset \mathbb{F}_2^{n+1}$: $A(\mathrm{Graph}(f))$ is **100% $\mathrm{AGL}_n(\mathbb{F}_2)$ AND `+LIN` invariant** (the shift $f \mapsto f \oplus \ell$ lifts to the invertible affine map $(x, y) \mapsto (x, y \oplus \ell(x))$ in $\mathrm{AGL}_{n+1}(\mathbb{F}_2)$!).

**Exact Sign Convention for Triple Massey Products in $K(A) = A \otimes_\Bbbk \bigwedge^\bullet(e_1, \dots, e_n)$:**
With $\partial(a \otimes e_{i_1} \wedge \dots \wedge e_{i_p}) = \sum_{r=1}^p (-1)^{r-1} (a x_{i_r}) \otimes e_{i_1} \wedge \dots \wedge \widehat{e_{i_r}} \wedge \dots \wedge e_{i_p}$ and Koszul Leibniz rule $\partial(u \cdot v) = (\partial u) v + (-1)^{|u|} u (\partial v)$, given cycles $\alpha \in Z_{p, j_1}, \beta \in Z_{q, j_2}, \gamma \in Z_{r, j_3}$ with $[\alpha][\beta] = 0$ and $[\beta][\gamma] = 0$, choose $u \in K_{p+q+1, j_1+j_2}$ and $v \in K_{q+r+1, j_2+j_3}$ satisfying $\partial u = \alpha \beta$ and $\partial v = \beta \gamma$. Then:
$$z := u \cdot \gamma - (-1)^p \alpha \cdot v \in K_{p+q+r+1, \, j_1+j_2+j_3}$$
satisfies $\partial z = (\partial u)\gamma - (-1)^p (-1)^p \alpha (\partial v) = \alpha \beta \gamma - \alpha \beta \gamma = 0$. Changing $u, v$ by cycles or $\alpha, \beta, \gamma$ by boundaries shifts $[z]$ inside the exact **indeterminacy subspace**:
$$\mathcal{I}(\alpha, \beta, \gamma) := [\alpha] \cdot H_{q+r+1, \, j_2+j_3}(K(A)) + H_{p+q+1, \, j_1+j_2}(K(A)) \cdot [\gamma].$$
We say $\langle [\alpha], [\beta], [\gamma] \rangle$ is **strictly non-vanishing** iff $[z] \notin \mathcal{I}(\alpha, \beta, \gamma)$, and define `m3_rk` to be the sum over all target degrees $j$ of the $\Bbbk$-dimension of the span of all strictly non-vanishing triple Massey classes from $H_1 \times H_1 \times H_1 \to H_{4, j}$.

---

### Theorem 5B-2B (3-Clause `2-SAT` Explicit Non-Formality Witness Over Every Field $\Bbbk$)
Consider the trivial 3-clause `2-SAT` path formula $\Phi_{P_4}(x_0, x_1, x_2, x_3) = (\neg x_0 \lor \neg x_1) \land (\neg x_1 \lor \neg x_2) \land (\neg x_2 \lor \neg x_3)$. Its Artinian projective reduction over **any** field $\Bbbk$ ($\mathbb{F}_2$ or $\mathbb{Q}$) is the 8-dimensional graded algebra
$$A_{P_4} = \Bbbk[x_0, x_1, x_2, x_3] / \langle x_0^2, x_1^2, x_2^2, x_3^2, x_0 x_1, x_1 x_2, x_2 x_3 \rangle,$$
with Hilbert series $H = [1, 4, 3]$ (basis $\{1;\; x_0, x_1, x_2, x_3;\; x_0 x_2, x_0 x_3, x_1 x_3\}$) and Betti table $\beta = [1, 7, 13, 10, 3]$. Then $K(A_{P_4})$ is **strictly non-formal over every field $\Bbbk$**, witnessed by the explicit non-vanishing triple Massey product in $H_{4, 6}(K(A_{P_4}))$:
$$\big\langle [x_0 e_0],\; [x_2 e_1],\; [x_3 e_3] \big\rangle = \big[ x_0 x_3 \, e_0 \wedge e_1 \wedge e_2 \wedge e_3 \big] \;\not\equiv\; 0 \pmod{\mathcal{I}}.$$

*Proof.* Set $\alpha = x_0 e_0$, $\beta = x_2 e_1$ (note $[x_2 e_1] = [x_1 e_2]$ since $\partial(e_1 \wedge e_2) = x_1 e_2 - x_2 e_1$), and $\gamma = x_3 e_3$ in $K_{1, 2}$.
1. **Cycles:** $\partial(\alpha) = x_0^2 = 0$, $\partial(\beta) = x_2 x_1 = 0$, $\partial(\gamma) = x_3^2 = 0$ in $A_{P_4}$.
2. **Defining chains:**
   - $\alpha \cdot \beta = x_0 x_2 \, e_0 \wedge e_1$. Take $u := x_0 \, e_0 \wedge e_1 \wedge e_2 \in K_{3, 4}$:
     $$\partial(u) = x_0^2 e_1 \wedge e_2 - x_0 x_1 e_0 \wedge e_2 + x_0 x_2 e_0 \wedge e_1 = x_0 x_2 \, e_0 \wedge e_1 = \alpha \cdot \beta.$$
   - $\beta \cdot \gamma = x_2 x_3 \, e_1 \wedge e_3 = 0$ already at the chain level, so take $v := 0$.
3. **Massey cycle:** With $p = 1$, $z = u \cdot \gamma - (-1)^1 \alpha \cdot v = (x_0 e_0 \wedge e_1 \wedge e_2)(x_3 e_3) = +1 \cdot (x_0 x_3) \, e_0 \wedge e_1 \wedge e_2 \wedge e_3 \in K_{4, 6}$. Because $K_{5, 6} = 0$ (only 4 exterior generators), $H_{4, 6}(K(A_{P_4})) = A_2 \cdot e_{0123}$ is $3$-dimensional with basis $\{x_0 x_2, x_0 x_3, x_1 x_3\} \cdot e_{0123}$, and $z \ne 0$.
4. **Exact indeterminacy $\mathcal{I} = [\alpha] \cdot H_{3, 4} + H_{3, 4} \cdot [\gamma]$:**
   - To contribute to $K_{4, 6}$ when multiplied on the left by $\alpha = x_0 e_0$, a cycle $c \in Z_{3, 4} \subseteq A_1 \otimes \bigwedge^3$ must have coefficient $a \in A_1$ on $e_1 \wedge e_2 \wedge e_3$ satisfying $a x_1 = a x_2 = a x_3 = 0$ in $A_2$. Testing $a \in \mathrm{span}(x_0, x_1, x_2, x_3)$ forces $a \in \Bbbk \cdot x_2$ (since $x_0 x_3 \ne 0$, $x_1 x_3 \ne 0$, and $x_3 x_1 \ne 0$, whereas $x_2 x_1 = x_2^2 = x_2 x_3 = 0$). Multiplying by $\alpha = x_0 e_0$ yields $\Bbbk \cdot (x_0 x_2) e_{0123}$.
   - Symmetrically, to contribute when multiplied on the right by $\gamma = x_3 e_3$, a cycle $c \in Z_{3, 4}$ on $e_0 \wedge e_1 \wedge e_2$ must have $a x_0 = a x_1 = a x_2 = 0$, forcing $a \in \Bbbk \cdot x_1$, which yields $\Bbbk \cdot (x_1 x_3) e_{0123}$.
   - Hence $\mathcal{I} = \mathrm{span}_\Bbbk\{ x_0 x_2 \, e_{0123},\; x_1 x_3 \, e_{0123} \}$, which strictly excludes $z = x_0 x_3 \, e_{0123}$ over **every** field $\Bbbk$! $\square$

*(Verified over exact `fractions.Fraction` ($\mathbb{Q}$), $\mathbb{F}_{10007}$, and $\mathbb{F}_2$ in Section 2E of [probe_alien5b.py](probe_alien5b.py).)*

---

### Theorem 5B-2C (CDGA Künneth Dummy-Wire Formality Preservation)
For any $V \subseteq \{0, 1\}^n$, adding a dummy wire replaces $V$ by $V \times \{0, 1\} \subseteq \{0, 1\}^{n+1}$ and produces an algebra isomorphism $A(V \times \{0, 1\}) \cong A(V) \otimes_\Bbbk E_1$, where $E_1 = \Bbbk[y]/\langle y^2 \rangle$. Since $K(E_1)$ is a strictly formal complete-intersection CDGA ($H_*(K(E_1)) = \Bbbk[0] \oplus \Bbbk[1, \deg 2]$ with zero differential on $H_*$), the CDGA Künneth isomorphism $K(A(V) \otimes E_1) \cong K(A(V)) \otimes K(E_1)$ preserves the vanishing of all triple Massey products identically:
$$\mathrm{m3\_rk}(A(V \times \{0, 1\})) = 0 \;\iff\; \mathrm{m3\_rk}(A(V)) = 0.$$

*Proof.* Every polynomial $P(x, y) = P_0(x) + y P_1(x)$ vanishes on $V \times \{0, 1\}$ iff $P_0, P_1 \in I(V)$, so $\mathrm{in}_{\mathrm{deg}}(I(V \times \{0, 1\})) = \mathrm{in}_{\mathrm{deg}}(I(V)) \otimes E_1 + A(V) \otimes \langle y^2 \rangle$, giving $A(V \times \{0, 1\}) \cong A(V) \otimes_\Bbbk E_1$. By Künneth, $H_1(K(A \otimes E_1)) = (H_1(K(A)) \otimes 1) \oplus (1 \otimes [y e_y])$. Because $y e_y$ is a strict cycle whose square $(y e_y)^2 = 0$ vanishes at the chain level and commutes with all chains in $K(A)$, any triple Massey product involving $[y e_y]$ reduces via the derivation property to $0$ modulo indeterminacy, while triples purely in $H_1(K(A)) \otimes 1$ compute the exact Massey products of $K(A)$ tensored with $1$. (Verified numerically on `2-SAT P_4`: `m3_rk = 1` at $n = 4$ and `m3_rk = 1` on $P_4 \times \{0, 1\}$ at $n = 5$!) $\square$

---

### Theorem 5B-2D (Exact `MC <= 2 => Zero Triple Massey Products` for ALL $n \ge 1$, Sharp at `MC = 3`)
For **every** $n \ge 1$ and **every** Boolean function $f : \mathbb{F}_2^n \to \mathbb{F}_2$ with $\mathrm{MC}(f) \le 2$, BOTH the variety ring $A(f^{-1}(1))$ (and $A(f^{-1}(0))$) AND the $\mathrm{AGL}_n + \mathrm{+LIN}$-invariant graph ring $A(\mathrm{Graph}(f))$ have **zero non-vanishing triple Massey products** (`m3_rk == 0`) over $\mathbb{F}_2$. This wall is **razor-sharp at `MC = 3`**.

*Proof.* Any $\mathrm{MC} \le 2$ circuit $g_1 = u_1 v_1$, $g_2 = (a g_1 \oplus u_2)(b g_1 \oplus v_2)$, $f = c_1 g_1 \oplus c_2 g_2 \oplus \ell$ depends on at most $5$ affine forms ($u_1, v_1, u_2, v_2, \ell$). Modulo $\mathrm{AGL}_n(\mathbb{F}_2)$ and dummy variables (handled by Theorem 5B-2C):
1. **Quadratic case ($\deg f \le 2$, rank $\le 2$):** By Dickson's theorem, $f$ reduces to one of $8$ normal forms on $n \le 5$ variables ($0, x_0, x_0 x_1, x_0 x_1 \oplus 1, x_0 x_1 \oplus x_2, x_0 x_1 \oplus x_2 x_3, x_0 x_1 \oplus x_2 x_3 \oplus 1, x_0 x_1 \oplus x_2 x_3 \oplus x_4$).
2. **Cubic case ($\deg f = 3$):** WLOG $g_1 = x_0 x_1$, $a = 1$, so $g_2 = x_0 x_1 w \oplus u_2 (w \oplus b)$ where $w = v_2 \oplus b u_2 \oplus b$ is linearly independent of $1, x_0, x_1$; set $w = x_2$. If $u_2$ introduces a new variable $x_3$, setting $x_3 \leftarrow u_2$ and shifting $x_2 \leftarrow x_2 \oplus b \oplus c_1$ reduces $f$ to **Case B1**: $x_0 x_1 x_2 \oplus x_2 x_3 \oplus \ell(x_0, \dots, x_4)$ ($64$ choices on $n = 5$; $32$ up to `+LIN` on $\mathrm{Graph}(f)$). If $u_2$ lies in $\mathrm{span}(1, x_0, x_1, x_2)$, $f$ reduces to **Case B2**: $x_0 x_1 x_2 \oplus q(x_0, x_1, x_2) \oplus \ell(x_0, \dots, x_3)$ ($256$ choices on $n = 4$; $128$ up to `+LIN`).

Exhaustive computation in Section 2C of [probe_alien5b.py](probe_alien5b.py) confirms **`0 / 328` variety failures** and **`0 / 168` graph failures**. By Theorem 5B-2C, `m3_rk == 0` holds for every $n \ge 1$.

**Sharpness & Saturation Kills at `MC = 3, 4`:**
- In $A(f^{-1}(b))$ at $n = 6$: `FANOUT_MC=3` already hits `m3_rk = 6` (`2 / 15`), and `FANOUT_MC=4` hits **`m3_rk = 27`** (`5 / 15`), matching `GF_INV_6` (`30`) and beating balanced `RAND_6`'s median (`12`)!
- In $\mathrm{AGL}_5 + \mathrm{+LIN}$-invariant $A(\mathrm{Graph}(f))$: `Graph(MC=3)` hits **`m3_rk = 18`** (`4 / 20`) and `Graph(MC=4)` hits `19` (`7 / 20`), vs. `Graph(GF_INV_5) = 20`.
- In the full circuit-trace Artinian ring $A(\mathrm{Graph}(C)) \subset \mathbb{F}_2^{n+s}$: Track 54's raw complete-intersection formality shatters at $s = 3$ gates (`CircuitTrace(n=4, s=3, dim=7)`: `7 / 10` nonzero, hitting **`m3_rk = 32`**!).
- **Characteristic-2 Torsion:** Comparing $\mathbb{F}_2$ vs. $\mathbb{F}_{10007} \approx \mathbb{Q}$ (Section 2E) reveals genuine $\mathbb{Z}$-torsion on `MC4_KILLER_6 (1)` ($\beta_{\mathbb{F}_2} = [1, 12, 52, 102, 100, 48, 9]$, `cup = 36` vs. $\beta_{\mathbb{Q}} = [1, 12, 46, 96, 100, 48, 9]$, `cup = 30`, $\Delta \beta_2 = \Delta \beta_3 = +6$), while `2-SAT P_4` and `2-SAT (6v)` match identically in both characteristics.
- **Poincaré Series & Backelin Rationality:** Minimal free resolutions up to $t^4$ confirm the exact Serre–Golod identity $\mathrm{Golod}[3] - P_A[3] = \mathrm{cup}_{11}$ to `0` error across all tested rings, AND verify that non-formal monomial witness rings still obey Backelin's (1981) rationality theorem: $P_{P_4}(t) = \frac{1}{(1-t)(1-3t)} = 1 + 4t + 13t^2 + 40t^3 + 121t^4 + \dots$, $P_{C_5}(t) = \frac{1}{1 - 5t + 5t^2} = 1 + 5t + 20t^2 + 75t^3 + 275t^4 + \dots$, and $P_{3\text{-COL } P_3}(t) = \frac{1}{(1-t)(1-5t)} = 1 + 6t + 31t^2 + 156t^3 + 781t^4 + \dots$. $\square$

---

## Part 3 — Engine 5B-3 (Wild Outsider #10): CAT(0) Cube-Complex Curvature & Intrinsic Gromov $\delta$-Hyperbolicity

Given any solution set $V \subseteq \{0, 1\}^N$ (of an NP witness relation $R(x, w)$ or a Boolean level set $f^{-1}(b)$), let $\mathcal{Q}(V) \subseteq Q_N$ be the induced cube subcomplex (all $d$-dimensional subcubes whose $2^d$ vertices lie in $V$). For graph $k$-coloring, let $\mathcal{C}_{\mathrm{col}}(G)$ be the **Glauber recoloring cube complex** (vertices = proper $k$-colorings; $d$-cubes = $d$ vertices simultaneously independently recolorable). By **Gromov's CAT(0) Theorem (1987)**, a finite cube complex $X$ is CAT(0) iff (i) $\pi_1(X) = 0$ (in particular $\beta_1(X) = 0$), and (ii) every vertex link $\mathrm{lk}(v, X)$ is a flag simplicial complex (zero empty $d$-cliques; in dimension $3$, `link3 == 0`). Equivalently, by **Chepoi (2000)**, its 1-skeleton is a **median graph** (`medV == 0`). Independently, the **intrinsic Gromov $\delta$-hyperbolicity** of the largest connected component $G$ with shortest-path metric $d_G$ is:
$$\delta(G) := \frac{1}{2} \max_{a, b, c, d \in G} \Big( d_G(a,b) + d_G(c,d) - \max\big(d_G(a,c)+d_G(b,d),\; d_G(a,d)+d_G(b,c)\big) \Big).$$

### Theorem 5B-3A (`2-SAT` CAT(0) Median Rigidity & Quadratic Zero-Link-Violation Theorem)
1. **(Schaefer / Bandelt–Chepoi):** Every `2-SAT` solution cube complex $\mathcal{Q}(\mathrm{Sol}(\Phi))$ is a **CAT(0) median cube complex**: `link_d == 0` for all $d \ge 3$, `medV == 0`, and $\pi_1 = \beta_1 = 0$ — sharply contrasting Engine 5B-2 where `2-SAT P_4` was already non-formal!
2. **(Quadratic Zero-Link-Violation Theorem):** For **every** degree-$\le 2$ Boolean function $f : \mathbb{F}_2^n \to \mathbb{F}_2$ (including `LIN`, `AND_2`, and all bent functions `QUAD_MAX`) and **both** $b \in \{0, 1\}$, the induced cube complex $\mathcal{Q}(f^{-1}(b))$ has **zero Gromov Link-Condition violations in every dimension $d \ge 3$** (`link_d == 0`).

*Proof of (2).* A dimension-$d$ link violation at $v \in f^{-1}(b)$ in directions $i_1, \dots, i_d$ means that on the $d$-dimensional subcube $C = v + \mathrm{span}(e_{i_1}, \dots, e_{i_d})$, the function $f|_C$ takes the value $b$ on exactly $2^d - 1$ vertices and $1 \oplus b$ on the single opposite corner $v \oplus e_{i_1} \oplus \dots \oplus e_{i_d}$. Therefore $\mathrm{wt}(f|_C \oplus b) = 1$ (odd!), which forces $\deg(f|_C) = d \ge 3$, contradicting $\deg(f) \le 2$. $\square$

---

### Theorem 5B-3B (Explicit Exponential $O(n)$-Ceiling Escape via Danzer–Klee Coils-in-the-Box)
For every odd $n \ge 3$ (and every even $n \ge 4$), there exists an explicit induced cube subcomplex $C_n \subset Q_n$ (a chordless cycle of length $L_n$) satisfying:
$$L_n = 6 \cdot 2^{(n-3)/2} \;\; (n \text{ odd}), \qquad \delta(C_n) = \left\lfloor \frac{L_n}{4} \right\rfloor = \frac{3}{2} \cdot 2^{(n-3)/2} = \Omega(2^{n/2}) \gg \omega(n).$$

*Proof.* Start with the chordless 6-cycle $C_3 = (000, 001, 011, 111, 110, 100)$ in $Q_3$ ($L_3 = 6$). Inductively, given any chordless cycle $C_n = (v_0, v_1, \dots, v_{L-1})$ in $Q_n$ ($L \ge 6$), delete the last vertex $v_{L-1}$ to obtain a chordless path $P = (v_0, \dots, v_{L-2})$ of $L - 1$ vertices whose endpoints $v_0$ and $v_{L-2}$ are non-adjacent in $Q_n$ (since $C_n$ is chordless and $L \ge 6$). Define the cycle $C_{n+2}$ in $Q_{n+2}$ (prefixing two bits $(a, b)$):
$$(0, 0, v_0) \to \dots \to (0, 0, v_{L-2}) \to (0, 1, v_{L-2}) \to (1, 1, v_{L-2}) \to \dots \to (1, 1, v_0) \to (1, 0, v_0) \to (0, 0, v_0).$$
Its length is $(L - 1) + 1 + (L - 1) + 1 = 2L$. It has **zero chords**: layers $(0, 0)$ and $(1, 1)$ differ in both prefix bits (Hamming distance $\ge 2$); bridge $(0, 1, v_{L-2})$ is adjacent solely to $(0, 0, v_{L-2})$ and $(1, 1, v_{L-2})$ (every other vertex in layers $(0,0)$ or $(1,1)$ differs in $v_i \ne v_{L-2}$ plus one prefix bit, distance $\ge 2$, and the opposite bridge $(1, 0, v_0)$ differs in both prefix bits); symmetrically for $(1, 0, v_0)$. Finally, on any even cycle $C_{2m}$ of length $L = 2m$, taking $4$ equally spaced vertices $(0, \lfloor m/2 \rfloor, m, m + \lfloor m/2 \rfloor)$ yields $2\delta(C_{2m}) = 2m - 2\lceil m/2 \rceil = 2\lfloor m/2 \rfloor \implies \delta(C_L) = \lfloor L/4 \rfloor$. $\square$

*(Verified explicitly in Section 3C of [probe_alien5b.py](probe_alien5b.py): $Q_3: \delta = 1.0$, $Q_5: 3.0$, $Q_7: 6.0$, **$Q_9: 12.0 > 9$**, **$Q_{11}: 24.0 > 11$**, plus optimal $Q_6$ coil $L = 26, \delta = 6.0 \to$ doubled $Q_8$ coil $L = 52, \delta = 13.0 > 8$!)*

---

### Theorem 5B-3C (Pairwise-CSP Link-Condition Theorem & Single-Edge $C_6$ Non-CAT(0) Collapse of `3-COL`)
1. For **every** graph $G$ and every $k \ge 1$, the Glauber recoloring cube complex $\mathcal{C}_{k\text{-col}}(G)$ satisfies **Gromov's Link Condition identically in every dimension $d \ge 3$** (`link_d == 0`).
2. Yet even for a **single edge $K_2$** (and every tree $P_n$, $n \ge 2$), $\mathcal{C}_{3\text{-col}}(K_2) \cong C_6$ is a hollow 6-cycle (`b1 = 1, delta = 1.0`; on $P_4$, `b1 = 1, delta = 3.0`), violating CAT(0) simple-connectivity trivially — while frustrated hard instances (`3-COL Prism`, `4-COL K_4`) **freeze** into isolated singletons (`b1 = 0, delta = 0.0`)!

*Proof.*
1. Suppose at proper coloring $c$, $d \ge 3$ distinct vertices $v_1, \dots, v_d$ have valid single-vertex recolorings $c_1, \dots, c_d$ such that every pair $(v_r, v_s)$ recolors simultaneously to a proper coloring. Because graph coloring constraints are strictly **binary** (edges $\{u, w\} \in E(G)$), changing all $d$ vertices simultaneously preserves properness on every edge $\{u, w\}$: if both $u, w \in \{v_1, \dots, v_d\}$, pairwise compatibility holds; if only $u \in \{v_1, \dots, v_d\}$, single-vertex compatibility holds; if neither, $c$ is already proper. Hence the full $d$-cube exists, proving `link_d == 0`.
2. On $K_2 = (\{0, 1\}, \{(0, 1)\})$, the $6$ proper 3-colorings form the alternating 6-cycle $(0,1)-(2,1)-(2,0)-(1,0)-(1,2)-(0,2)-(0,1)$ with zero 2-cubes, so $\beta_1 = 1$. On the triangular prism $K_3 \square K_2$, every vertex in every proper 3-coloring has neighbors of both remaining colors, so **zero** single-vertex recolorings exist (`comp = 12, big = 1, b1 = 0, delta = 0.0`). $\square$

---

### Rule #0(b) Autopsy on Boolean Solution Manifolds & Remark 5B-3D (Derived Rouquier Dimension Ceiling)
1. **Immediate `MC = 2` & `MC4_KILLER_6` Saturation + Coordinate Basis Leak:**
   - Although `MC4_KILLER_6 (1)` ($|V| = 16$) happens to be a forest (`b1 = 0, link3 = 0, medV = 0, delta = 0.0`), its complement **`1 ^ MC4_KILLER_6`** (still `MC = 4`!) immediately explodes to **`link3 = 46`, `b1 = 1`, `medV = 2698`, `delta = 3.0`** — crushing `CLIQUE_K4` (`link3 = 4, b1 = 0, medV = 32, delta = 2.0`), `MAJ_6` (`link3 = 20, b1 = 0, medV = 20, delta = 2.0`), `GF_INV_6` (`link3 = 0, medV = 1281, delta = 3.0`), and `RAND_1_6` (`link3 = 2, medV = 450, delta = 2.0`).
   - Even **`NAND_3 = 1 ^ x_0 x_1 x_2` (`MC = 2`)** already hits `link3 = 1` (`NAND_6` hits `link3 = 20`).
   - Worse, Hamming-1 cube complexes are **NOT $\mathrm{GL}_n(\mathbb{F}_2)$-invariant**: `Tseitin K_4` is a 3-dimensional affine subspace ($\mathrm{GL}_6$-equivalent to the 3-cube $Q_3$ with `big = 8, comp = 1`), yet in its natural edge-coordinate basis it shatters into `8` isolated points (`big = 1, comp = 8`)!
2. **Remark 5B-3D (Why Derived-Category Rouquier Dimension Over $\Lambda_N$ Also Hits the $O(N)$ Wall):**
   Had we selected the alternate Wild Outsider candidate — **Rouquier dimension / generation time** of the bipartite NP witness correspondence bimodule $M_R$ in the triangulated stable module category $\underline{\mathrm{mod}}(\Lambda_N)$ over the Frobenius hypercube tangent-cone algebra $\Lambda_N = \mathbb{F}_2[x_1, \dots, x_N]/\langle x_i^2 \rangle$ (note: over the unhomogenized ring $R/B$, semisimplicity collapses Rouquier dimension identically to `0`!) — it would **still fail Rule #0(a)**. Because $\mathrm{rad}(\Lambda_N) = \langle x_1, \dots, x_N \rangle$ satisfies $\mathrm{rad}^{N+1}(\Lambda_N) = 0$ (Loewy length $\ell\ell(\Lambda_N) = N + 1$), the radical filtration $0 = J^{N+1} M \subset J^N M \subset \dots \subset J M \subset M$ generates **every** module $M$ from semisimple $\mathbb{F}_2$ in at most $N$ exact triangles, proving $\mathrm{dim}_{\mathrm{Rouq}}(\underline{\mathrm{mod}}(\Lambda_N)) \le N = O(N)$ (Rouquier 2008, Prop. 7.37).
