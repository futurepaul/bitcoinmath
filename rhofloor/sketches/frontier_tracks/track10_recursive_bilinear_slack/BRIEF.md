# Track 10 Brief — Adaptive Bilinear Surjectivity at Sharp Width $b = m + 2r$

**Date:** 13 December 2026
**Verdict:** **`[ADVANCE — FENCE CLOSED COMPLETELY!]`**
Over **every field $K$** (finite $\mathbb{F}_q$ for every prime power $q \ge 2$, including $\mathbb{F}_2$ and $\mathbb{F}_4$, as well as every infinite field!), for **every $m, r \in \mathbb{N}$** and **every width $b \ge m + 2r$**, adaptive bilinear surjectivity **ALWAYS HOLDS** onto all $m \times m$ target matrices $T \in K^{m \times m}$ — completely eliminating the $\lceil \log_q m \rceil$ slack gap!

---

## 1. Exact Summary of Findings

1. **Fast Eraser Verdict (Zero Counterexamples Found):**
   - **Exhaustive $m = 3, r = 1, b = 5$ over $\mathbb{F}_2$** (`eraser_m3_exhaustive.py`, `0.04s`): All $1{,}065$ $\mathrm{GL}_5(\mathbb{F}_2)$-orbits of left/right normal triples $(a_1, a_2, a_3; b_1, b_2, b_3)$, across all $64$ affine offset combinations $(\alpha, \beta)$ and all $512$ targets $T \in \mathbb{F}_2^{3 \times 3}$, are **100% surjective** ($0$ counterexamples). Only $1$ orbit out of $1{,}065$ lacks a homogeneous universal anchor (the Test 10 $2$-plane cover); the minimum number of valid $X$'s over all orbits/offsets/targets is $624$ (out of $4{,}096$).
   - **Adversarial & Subspace-Cover Hunts** (`hunt_counterexample.py`, `find_tightest_m3_m4.py`): Zero counterexamples across:
     - $m = 4, r = 1, b = 6$ over $\mathbb{F}_2$ ($500$ random + $10$ structured subspace-cover families $\times$ $29$ offset combos $\times$ $18$ targets) and over $\mathbb{F}_3$ ($\mathrm{PG}(1,3)$ $4$-line covers);
     - $m = 7, r = 1, b = 9$ over $\mathbb{F}_2$ (single and double Fano-plane covers, homogeneous & inhomogeneous);
     - $m = 3, 4, 5$ at $r = 2, b = m + 4$ over $\mathbb{F}_2$ (including full $\mathbb{F}_2^4$ $2$-spreads from $\mathrm{PG}(1, 4)$).
   - **Direct Constructive Proof Verification** (`verify_proof_algorithm.py`, `0.15s`): $400/400$ executions of our exact Schur-complement peeling + zero-target solver passed with 100% exact verification across $m \in [1, 9]$, $r \in [0, 6]$, including maximally inhomogeneous $T = 0$ stress tests.

2. **How Paul's Target-Rank Recursion Insight Fared — IT CRACKED THE PROBLEM WIDE OPEN!**
   - Naive row-combination reduction ($x_3 = x_1 + x_2$) fails when rows $L_i$ live in *different* affine subspaces.
   - **What DOES work — Adaptive Schur-Complement Peeling on Nonzero Entries of $T$!**
     Whenever $T \ne 0$ (say $\lambda = T_{i_0, j_0} \ne 0$):
     1. Pick $x_{i_0} \in L_{i_0} \setminus \bigcup_{j=1}^m V_j^\perp$ (always exists because $m \cdot q^r < q^{m + r} \le |L_{i_0}|$ since $m < 2^m \le q^m$ for all $m \ge 1, q \ge 2$!).
     2. Pick $y_{j_0} \in \{y \in R_{j_0} : \langle x_{i_0}, y \rangle = \lambda\} \setminus \bigcup_{i \ne i_0} U_i^\perp$ (always exists because $(m - 1) \cdot q^r < q^{m - 1 + r}$ since $m - 1 < 2^{m - 1} \le q^{m - 1}$ for all $m \ge 2$!).
     3. Restrict to the orthogonal complements $E' = y_{j_0}^\perp$ and $F' = x_{i_0}^\perp$ (both of dimension $b - 1 \ge (m - 1) + 2r$, with nondegenerate restricted pairing!), shift $L_i, R_j$ into $E', F'$ keeping codimension $\le r$ unchanged, and replace $T$ by the $(m - 1) \times (m - 1)$ **Schur complement** $T'_{i,j} = T_{i,j} - T_{i, j_0} T_{i_0, j} / \lambda$!
   - After exactly $\rho = \mathrm{rank}(T)$ peeling steps, the problem reduces — **with zero slack loss!** — to solving the **single target $T' = 0$** at size $m' = m - \rho$ and width $b' = b - \rho \ge m' + 2r$!
   - **Closing the $T = 0$ Base Case (all fields $K$, all $m, r$):**
     We need a subspace $W \subseteq E$ meeting every $L_i$ whose orthogonal complement $W^\perp \subseteq F$ meets every $R_j$:
     - **Infinite field $K$:** $r$-step inductive construction of $\dim W = r$ transverse to every $U_i$ and disjoint from every $V_j^\perp$.
     - **Finite field $\mathbb{F}_q$, $m \le 3$:** Greedy construction $x_1, \dots, x_m$: if $0 \in L_k$ pick $x_k = 0$; if $0 \notin L_k$, every linear subspace $S_j = N_j + W_{k-1}$ intersects $L_k$ in at most $q^{r + k - 2}$ points (strictly less than $|S_j|$!), so $m \cdot q^{r + m - 2} < q^{m + r}$ holds whenever $m < q^2$ (in particular all $m \le 3$ for all $q \ge 2$!).
     - **Finite field $\mathbb{F}_q$, $m \ge 4$:** Elementary counting over $E^d$ with $d = r + \lfloor m/2 \rfloor$ (no Grassmannians or $q$-binomials needed!). The bad-tuple fraction is strictly less than $m q^{-1 - \lfloor m/2 \rfloor} + m q^{-1 - \lceil m/2 \rceil} \le 1$ (strict due to $q^d - 1 < q^d$ on the right side!), holding for every $m \ge 4$ and every $q \ge 2$!

3. **Sharp Separation & Encoding-Density Corollaries:**
   - **Sharpness Wall (`[WALL 1]`):** At $b = m + 2r - 1$, killing the first $r$ coordinates on every left row and the last $r$ on every right row caps $\mathrm{rank}(X Y^\top) \le m - 1$, missing $I_m$ over every field $K$.
   - **Adaptive vs. Target-Independent Separation Wall (`[WALL 2]`):** At $b = m + 2r$, a *target-independent* fixed $X$ always exists when $m \le q$ (and in general whenever $m \le q^{b - m - 2r + 1}$, hence whenever $b \ge m + 2r + \lceil \log_q m \rceil$), **BUT FAILS** for every finite field $\mathbb{F}_q$ at $m = q + 1, r = 1, b = q + 3$ (the projective line $\mathrm{PG}(1, q)$ inside a $2$-plane of $U$ forces every $m$-subspace $W \subseteq U$ to hit some right normal!). Thus adaptivity $X = X(T)$ is *provably necessary* to close the $\lceil \log_q m \rceil$ gap!
   - **`2^{r + 1}` Encoding-Density Lower Bound (`[ADVANCE 3]`):** For any $m \ge 1$ and $b \ge m + 2r$, any nonempty binary affine sheet on $(\mathbb{F}_2^{m \times b})^2$ whose $K$-extension avoids a matrix fiber $X Y^\top = T$ over an extension $K / \mathbb{F}_2$ (e.g. $\mathbb{F}_4$) has some individual row block of rank $\ge r + 1$, hence total rank $\ge r + 1$ and Boolean density $\le 2^{-(r + 1)}$. Choosing the maximal admissible $r = \lfloor (b - m)/2 \rfloor$, any cover of the Boolean cube by such sheets over a fixed extension $K / \mathbb{F}_2$ (with possibly sheet-dependent avoided fibers $T_\alpha$; the same density sum also extends immediately if each sheet uses its own extension $K_\alpha / \mathbb{F}_2$) requires **at least $2^{\lfloor (b - m)/2 \rfloor + 1}$ sheets** — eliminating the $\sqrt{m}$ loss from the logarithmic slack! *(Note: this lower bound is valid but not claimed pointwise tight — e.g., at $m = 1, r = 1, b = 3, K = \mathbb{F}_2$, totally isotropic subspace dimension forces $\ge 8$ sheets while the bound gives $4$.)*

## 2. Sharpest Remaining Fence After Track 10

The algebraic surjectivity fence at $b = m + 2r$ is now **100% sealed (proved sharp to the exact integer $b = m + 2r$ vs. $b = m + 2r - 1$)**. The next frontier fence sits one layer up in proof complexity:
- Moving from an **encoding/axiom-sheet cover bound** ($2^{\lfloor (b - m)/2 \rfloor + 1}$ for avoiding matrix fibers) to a **DAG proof-length lower bound** for `Res(⊕)` or depth-$3.5$ `AC⁰[2]`-Frege (`DNF(PC_b)`) on an unsatisfiable outer formula composed with shared-row bilinear products $X Y^\top$, controlling proof-line reuse beyond static sheet density.
