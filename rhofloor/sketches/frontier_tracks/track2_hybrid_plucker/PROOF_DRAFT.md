# Track 2 Proof Draft (Revised) — Negation-Trace Degree Floors, Diagonal Cross-Ratio Linearization, and Doubling-Graph Biclique Forcing on Prime-Order Elliptic Curves

**Scope & Honest Framing:** This manuscript proves algebraic restrictions on **exact** piecewise-rational representations of the elliptic curve discrete logarithm on prime-order elliptic curves over $\mathbb{F}_p$. It gives **no running-time bound** for general ECDLP algorithms and **no unconditional unrestricted-router impossibility** beyond the classical square-root range $B = \Theta(\sqrt{n})$. Selected finite examples, counterexamples, and concrete `secp256k1` numerical inequalities are checked by pure-stdlib Python scripts (finite checks do not prove universal theorems); where unrestricted routing hits an open incidence obstacle or finite counterexample, that boundary is stated explicitly.

**Reproducible Verification Script (pure Python 3.9+ stdlib, exact $\mathbb{F}_p$ arithmetic, `0.08s`, zero bytecode writes):**
- [eraser4_overnight_audit.py](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track2_hybrid_plucker/eraser4_overnight_audit.py) (plus prior exploratory scripts [eraser1](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track2_hybrid_plucker/eraser1_adversarial_cheat_wall.py)–[eraser3](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track2_hybrid_plucker/eraser3_round2_loops_and_jenga.py) and independent referee checks [astra_checks.py](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track2_hybrid_plucker/astra_checks.py)).

---

## 0. Setup, Notation, and Circuit Models

Let $p \ge 5$ be prime and let $E : y^2 = g(x) := x^3 + a x + b$ ($a, b \in \mathbb{F}_p$, $4a^3 + 27b^2 \not\equiv 0 \pmod p$) be a smooth short Weierstrass elliptic curve over $\mathbb{F}_p$ with odd prime group order $n = |E(\mathbb{F}_p)| > 3$ and generator $G \in E(\mathbb{F}_p) \setminus \{O\}$. (For Bitcoin's `secp256k1`, $a = 0$, $b = 7$, $p = 2^{256} - 2^{32} - 977$, and $n = \text{0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141} < p$.) For each $P \in E(\mathbb{F}_p) \setminus \{O\}$, let $k(P) \in \{1, \dots, n - 1\}$ denote its discrete logarithm ($P = k(P) \cdot G$). Let $\iota : E \to E$ denote the negation involution $\iota(x, y) = (x, -y)$. Because $n$ is odd, $E(\mathbb{F}_p)$ has no affine $2$-torsion points ($y \neq 0$ for every $P \in E(\mathbb{F}_p) \setminus \{O\}$), so $\iota$ acts fixed-point-freely on $E(\mathbb{F}_p) \setminus \{O\}$ with $k(\iota(P)) = n - k(P)$.

Let $\mathbb{F}_p(E)$ be the function field of $E / \mathbb{F}_p$. Define the **pole degree** $\deg_{\mathrm{ff}}(w)$ of $w \in \mathbb{F}_p(E)$ by:
- $\deg_{\mathrm{ff}}(w) := 0$ if $w \in \mathbb{F}_p$ is constant;
- $\deg_{\mathrm{ff}}(w) := \deg D_\infty(w) = [\mathbb{F}_p(E) : \mathbb{F}_p(w)]$ if $w \in \mathbb{F}_p(E) \setminus \mathbb{F}_p$ is non-constant, where $D_\infty(w)$ is the pole divisor of $w$ over $\bar{\mathbb{F}}_p$.

On any smooth Weierstrass elliptic curve $E / \mathbb{F}_p$:
1. Every non-constant $w \in \mathbb{F}_p(E)$ satisfies $\deg_{\mathrm{ff}}(w) \ge 2$ (a genus-$1$ curve has no degree-$1$ map to $\mathbb{P}^1$). In particular, $\deg_{\mathrm{ff}}(x) = 2$ and $\deg_{\mathrm{ff}}(y) = 3$.
2. For any bivariate polynomial $P(X, Y) \in \mathbb{F}_p[X, Y]$ of total degree $D \ge 0$, its restriction to $E$ has poles only at $O$, with $\mathrm{ord}_O(x^u y^v) = -(2u + 3v) \ge -3(u + v) \ge -3D$, so $\deg_{\mathrm{ff}}(P|_E) \le 3D$.

We study two closely related exact routed algebraic circuit models with $B \ge 1$ buckets:
- **Independent-branch routed rational bank (`FullBitRoutedRatBank(p, B)`):** an arbitrary routing function $\mathrm{route} : E(\mathbb{F}_p) \setminus \{O\} \to \{1, \dots, B\}$ and $B$ rational functions $f_j = P_j / Q_j$ ($P_j, Q_j \in \mathbb{F}_p[X, Y]$), with $Q_j(x, y) \neq 0$ at every $P = (x, y) \in \mathrm{route}^{-1}(j)$. Its **actual branch degree** is $D_{\mathrm{branch}} := \max_{j} \max(\deg P_j, \deg Q_j)$ (total bivariate degree of the final branch numerator and denominator). *(In `RhoFloor/LSBStripAlgebraBridgeFloor.lean`, polynomial-pair branches correspond to `FullBitRoutedRatBank`, while `FullBitRoutedRatCircuit` stores compiled arithmetic expressions.)*
- **Shared-wire routed rational circuit (`SharedWireRoutedRatCircuit(p, S, B)`):** an arbitrary routing function $\mathrm{route} : E(\mathbb{F}_p) \setminus \{O\} \to \{1, \dots, B\}$, $S$ shared rational functions $w_1, \dots, w_S \in \mathbb{F}_p(E)$ defined on all of $E(\mathbb{F}_p) \setminus \{O\}$, and per-bucket projective-rational combiners
  $$f_j(P) \;=\; \frac{c_{j,0} + \sum_{r=1}^S a_{j,r}\, w_r(P)}{d_{j,0} + \sum_{r=1}^S b_{j,r}\, w_r(P)} \pmod p,$$
  with nonzero denominator on every $P \in \mathrm{route}^{-1}(j)$. The circuit is **affine** if $b_{j,r} = 0$ and $d_{j,0} = 1$ for all $j, r$.

A circuit **solves exact ECDLP** if $f_{\mathrm{route}(P)}(P) = (k(P) \bmod p)$ for every $P \in E(\mathbb{F}_p) \setminus \{O\}$. A bucket $j$ is **used** if $\mathrm{route}^{-1}(j) \neq \emptyset$. A router is **$x$-only** (sign-invariant) if $\mathrm{route}(x, y) = \mathrm{route}(x, -y)$ for every $(x, y) \in E(\mathbb{F}_p) \setminus \{O\}$.

**Arithmetic depth model (when depth corollaries are stated):** If a branch $f_j$ is compiled from a binary arithmetic expression tree over $\{+, -, \times, /\}$ with leaves in $\{X, Y\} \cup \mathbb{F}_p$ of depth $h_j$, then the standard rational degree-doubling induction gives $\max(\deg P_j, \deg Q_j) \le 2^{h_j}$, so $D_{\mathrm{branch}} \le 2^{\max_j h_j}$. Depth lower bounds below apply strictly to this compiled binary expression depth via the *actual* degree $D_{\mathrm{branch}}$ (or the actual polynomial wire degree $D_w$ in Corollary 3B, since a Möbius map of a polynomial wire $w$ has $\max(\deg P_j, \deg Q_j) \le \deg w$).

---

## 1. Doubling-Loop Pair Multiplicity & Kővári–Sós–Turán Biclique Forcing

### Lemma 1.1 (Doubling Pole-Degree Gap — Affine & Möbius, $S = 1$)
Let $E / \mathbb{F}_p$ ($p \ge 5$) be a smooth elliptic curve and let $w \in \mathbb{F}_p(E) \setminus \mathbb{F}_p$ have pole degree $d = \deg_{\mathrm{ff}}(w) \ge 2$. Let $M_a(t) = \frac{c_a + a_1 t}{d_a + b_1 t}$ and $M_b(t) = \frac{c_b + a_2 t}{d_b + b_2 t}$ be invertible Möbius maps over $\mathbb{F}_p$ ($a_1 d_a - b_1 c_a \neq 0$, $a_2 d_b - b_2 c_b \neq 0$). Then the set of affine points $P \in E(\mathbb{F}_p)$ at which $w(P)$, $w(2P)$, $M_a(w(P))$, and $M_b(w(2P))$ are defined and satisfy
$$M_b\bigl(w(2P)\bigr) \;=\; 2\, M_a\bigl(w(P)\bigr)$$
has cardinality **at most $5 d$**. Moreover:
1. For any non-constant polynomial $v \in \mathbb{F}_p[E]$ with $D_\infty(v) = d(O)$ and any **invertible** affine maps $M_a, M_b$, the cardinality is **at most $4 d$** (in particular, **at most $8$** for $v = x$ and **at most $12$** for $v = y$).
2. For $w = x$ ($d = 2$) and general invertible Möbius maps $M_a, M_b$, the cardinality is **at most $10$**.
3. If $E(\mathbb{F}_p)$ has odd prime order $n$ and $P$ is restricted to the lower half $\Omega_- := \{k G : 1 \le k \le (n - 1)/2\}$, then for $w = x$ the cardinality in $\Omega_-$ is **at most $4$** (affine) and **at most $5$** (Möbius).

**Proof.**
Because $p \ge 5$ and $M_a, M_b \in \mathrm{PGL}_2(\mathbb{F}_p)$, the composition $M := M_b^{-1} \circ (t \mapsto 2t) \circ M_a$ is an invertible Möbius map $M(t) = \frac{\alpha t + \beta}{\gamma t + \delta}$ ($\alpha \delta - \beta \gamma \neq 0$). Consider the rational function
$$G(P) \;:=\; M_b\bigl(w(2P)\bigr) - 2\, M_a\bigl(w(P)\bigr) \;\in\; \mathbb{F}_p(E),$$
or equivalently the cleared function $F(P) := (\gamma w(P) + \delta) w(2P) - (\alpha w(P) + \beta) \in \mathbb{F}_p(E)$, which vanishes **at** every candidate point $P$.

Because $p \neq 2$, multiplication by $2$ is a finite separable endomorphism $[2] : E \to E$ of degree $\deg([2]) = 4$ (Silverman, *AEC*, Thm. III.6.2(d); valid on every smooth elliptic curve, including CM curves). By multiplicativity of degrees of finite morphisms (which holds even if $w$ is inseparable),
$$\deg_{\mathrm{ff}}(w \circ [2]) \;=\; \deg([2]) \cdot \deg_{\mathrm{ff}}(w) \;=\; 4 d.$$
Since $M \in \mathrm{PGL}_2(\mathbb{F}_p)$ is invertible, $\mathbb{F}_p(M \circ w) = \mathbb{F}_p(w)$ and hence $\deg_{\mathrm{ff}}(M \circ w) = d < 4d = \deg_{\mathrm{ff}}(w \circ [2])$. Thus $w \circ [2] \neq M \circ w$ in $\mathbb{F}_p(E)$, so $F \not\equiv 0$ (and $G \not\equiv 0$) in $\mathbb{F}_p(E)$.

Bounding the pole divisor over $\bar{\mathbb{F}}_p$, $D_\infty(F) \le D_\infty(w \circ [2]) + D_\infty(w)$ has degree $\le 4d + d = 5d$. Since a nonzero function in $\mathbb{F}_p(E)$ has the same number of zeros as poles (counted with multiplicity on $E(\bar{\mathbb{F}}_p)$), $F$ has at most $5d$ zeros in $E(\mathbb{F}_p)$.
1. If $D_\infty(v) = d(O)$ and $M_a, M_b$ are affine, then $\gamma = 0$ and $\delta \neq 0$. The pullback $[2]^*(d(O)) = d \sum_{T \in E[2]} (T)$ dominates $d(O)$, so $D_\infty(F) \le d \sum_{T \in E[2]} (T)$ has degree $4d$ (giving $8$ for $v = x$ and $12$ for $v = y$).
2. For $w = x$ and $\gamma \neq 0$, $D_\infty((\gamma x + \delta)(x \circ [2])) \le 4(O) + 2 \sum_{T \in E[2] \setminus \{O\}} (T)$ has degree $4 + 6 = 10$ (inequality rather than equality in general, since a zero of $\gamma x + \delta$ at a geometric $2$-torsion point $T \neq O$ can cancel poles, as on $y^2 = x^3 - x$ with $\gamma = 1, \delta = 0, T = (0, 0)$; equality holds when $n$ is odd because $E(\mathbb{F}_p)$ has no rational $2$-torsion).
3. For $w = x$ on odd-order $E(\mathbb{F}_p)$, both $x(P)$ and $x(2P)$ are invariant under $\iota(P) = -P$, so $F(-P) = F(P)$: the zeros in $E(\mathbb{F}_p) \setminus \{O\}$ occur in opposite pairs $\{P, -P\}$, and at most one member of each pair lies in $\Omega_-$, halving the bounds $8, 10$ to **$4$ (affine)** and **$5$ (Möbius)** in $\Omega_-$. $\blacksquare$

---

### Lemma 1.2 (Self-Contained Kővári–Sós–Turán Biclique Forcing)
Let $G = (L \sqcup R, E)$ be a simple bipartite graph with $|L| = |R| = B \ge 1$ and $|E| = e$. For integers $r, t \ge 2$, if
$$e \;\ge\; (t - 1)^{1/r}\, B^{2 - 1/r} + (r - 1)\, B,$$
then $G$ contains a complete bipartite subgraph $K_{r, t}$ with $r$ vertices in $L$ and $t$ vertices in $R$.

**Proof.**
Assume for contradiction that $G$ contains no such $K_{r, t}$. Count $r$-stars centered in $R$: $S_r := \sum_{v \in R} \binom{d_R(v)}{r}$. Since every $r$-subset of $L$ has at most $t - 1$ common neighbors in $R$ and $\binom{B}{r} < B^r / r!$ for $B \ge 1, r \ge 2$,
$$S_r \;\le\; (t - 1) \binom{B}{r} \;<\; (t - 1)\, \frac{B^r}{r!}.$$
Define $\phi_r(x) := \frac{1}{r!} \prod_{j=0}^{r-1} ((x - (r - 1)) + j)$ for $x \ge r - 1$ and $\phi_r(x) := 0$ for $0 \le x < r - 1$. Above $r - 1$, $\phi_r$ is a polynomial in $x - (r - 1)$ with nonnegative coefficients and nonnegative right derivative at $r - 1$, so $\phi_r$ is convex on $[0, \infty)$ and satisfies $\phi_r(m) = \binom{m}{r}$ for all $m \in \mathbb{Z}_{\ge 0}$. By assumption $e / B > r - 1$, so Jensen's inequality gives
$$S_r \;=\; \sum_{v \in R} \phi_r(d_R(v)) \;\ge\; B\, \phi_r(e/B) \;\ge\; \frac{B}{r!} \left(\frac{e}{B} - (r - 1)\right)^r.$$
Combining the upper and lower bounds on $S_r$ and canceling $r!$ gives $B(e/B - (r - 1))^r < (t - 1) B^r$, hence $e < (t - 1)^{1/r} B^{2 - 1/r} + (r - 1) B$, contradiction. $\blacksquare$

---

### Theorem 1 (Conditional Doubling-Graph Biclique Forcing for $S = 1$)
Let $E / \mathbb{F}_p$ ($p \ge 5$) have odd prime order $n < p$ and generator $G$. Suppose a `SharedWireRoutedRatCircuit(p, 1, B)` with non-constant wire $w \in \mathbb{F}_p(E)$ ($d = \deg_{\mathrm{ff}}(w) \ge 2$) solves exact ECDLP on $E(\mathbb{F}_p)$. Assume without loss of generality that the $B$ bucket combiners $M_1, \dots, M_B$ are pairwise distinct (merging identical combiners only decreases $B$). Let $\mu$ be any valid lower-half pair cap from Lemma 1.1 ($\mu \le 5d$; for $w = x$, $\mu = 8$ general / $4$ lower-half affine, and $\mu = 10$ general / $5$ lower-half Möbius).

Define a **partition-valid doubling-linked $K_{r, t}$** in the circuit to consist of $r$ distinct non-constant left buckets $a_1, \dots, a_r \in \{1, \dots, B\}$, $t$ distinct non-constant right buckets $b_1, \dots, b_t \in \{1, \dots, B\}$, and $r \cdot t$ **pairwise distinct** lower-half starting points $P_{i, j} \in \Omega_- = \{k G : 1 \le k \le (n - 1)/2\}$ ($1 \le i \le r, 1 \le j \le t$) such that for every $(i, j)$:
$$\mathrm{route}(P_{i, j}) = a_i, \quad \mathrm{route}(2 P_{i, j}) = b_j, \quad M_{a_i}(w(P_{i, j})) = k(P_{i, j}) \pmod p, \quad M_{b_j}(w(2 P_{i, j})) = 2 k(P_{i, j}) \pmod p.$$
*(Note: $\{a_1, \dots, a_r\}$ and $\{b_1, \dots, b_t\}$ may intersect, and a doubled endpoint $2 P_{i, j}$ may coincide with another start $P_{i', j'}$, in which case the route assignments enforce consistency automatically. We do NOT claim all $2rt$ endpoints are distinct or that the $rt$ resulting doubling equations are linearly independent; e.g., when $L_0 \cap R_0 = \emptyset$ in the affine case, adding $+1$ to all left intercepts and $+2$ to all right intercepts always gives a trivial null vector.)*

Then whenever $Q := \lfloor (n - 1)/2 \rfloor - (2 + \mu(r - 1)) B \ge 0$ and $Q^r \ge \mu^r (t - 1) B^{2r - 1}$ (equivalently $\frac{\lfloor(n-1)/2\rfloor - 2B}{\mu} \ge (t - 1)^{1/r} B^{2 - 1/r} + (r - 1) B$), the circuit **must** contain a partition-valid doubling-linked $K_{r, t}$:
1. **Affine combiners ($r = 3, t = 7$):** raw count $21 > 20$ parameters.
2. **General Möbius combiners ($r = 4, t = 13$):** raw count $52 > 51$ parameters.

**Proof.**
Since $n < p$, the map $k \mapsto (k \bmod p)$ is injective on $\{1, \dots, n - 1\}$, so any constant combiner $M_j$ can match at most one point of $E(\mathbb{F}_p) \setminus \{O\}$. Since $P \mapsto 2P$ is injective on $\Omega_-$ (as $n$ is odd), removing starts $P \in \Omega_-$ where either $M_{\mathrm{route}(P)}$ or $M_{\mathrm{route}(2P)}$ is constant discards at most $2B$ points, leaving a set $\Omega_-^* \subseteq \Omega_-$ of size $\ge \lfloor(n-1)/2\rfloor - 2B$. On $\Omega_-$, $2 k(P) < n$, so $k(2P) = 2 k(P)$ holds with zero wraparound, forcing $M_{\mathrm{route}(2P)}(w(2P)) = 2 M_{\mathrm{route}(P)}(w(P))$. Form the simple bipartite graph $G = (L \sqcup R, E)$ on $L = R = \{1, \dots, B\}$ with edge $(a, b) \in E$ iff some $P \in \Omega_-^*$ has $(\mathrm{route}(P), \mathrm{route}(2P)) = (a, b)$. By Lemma 1.1, each edge represents at most $\mu$ points of $\Omega_-^*$, so $|E| \ge |\Omega_-^*| / \mu \ge (\lfloor(n-1)/2\rfloor - 2B)/\mu$. Lemma 1.2 produces $a_1, \dots, a_r$ and $b_1, \dots, b_t$; picking one witness $P_{i, j} \in \Omega_-^*$ per edge yields $r \cdot t$ pairwise distinct starts since $(\mathrm{route}(P_{i,j}), \mathrm{route}(2P_{i,j})) = (a_i, b_j)$ uniquely determines $(i, j)$. $\blacksquare$

**Exact `secp256k1` Cutoffs for Chosen Sufficient Inequalities (Integer Bisection, `eraser4` §6 — Conditional Pattern Cutoffs, NOT Proved Impossibility Thresholds!):**

| Biclique Grid | Wire & Combiner | Lower-Half Cap $\mu$ | Sufficient-Inequality Cutoff ($\log_2 B_{\max}$) |
|---|---|---:|---:|
| $K_{3, 7}$ ($21 > 20$) | $w = x$, affine (general cap) | `8` | `150.6830` |
| $K_{3, 7}$ ($21 > 20$) | $w = x$, affine (lower-half $x$-even cap) | `4` | `151.2830` |
| $K_{4, 13}$ ($52 > 51$) | $w = x$, Möbius (general cap) | `10` | `143.3039` |
| $K_{4, 13}$ ($52 > 51$) | $w = x$, Möbius (lower-half $x$-even cap) | `5` | `143.8753` |
| $K_{2, 3}$ ($6 > 5$, Prop. 3C) | $w = y$, $x$-only centered affine | `12` | `167.2767` |
| $K_{2, 3}$ ($6 > 5$, Prop. 3C) | $w = y$, $x$-only centered Möbius | `15` | `167.0621` |

---

### Theorem 1B (Generalization to $S \ge 2$ Shared Wires: Counterexamples & Two Valid $[m]$-Repairs)
1. **Doubling-Chain Identity under $[2]$:** Taking $S = 2$ with $w_1 = x$ and $w_2 = x \circ [2]$ yields the bare functional identity $2 w_1(2P) - 2 w_2(P) \equiv 0$ in $\mathbb{F}_p(E)$ and pointwise on $E(\mathbb{F}_p) \setminus \{O\}$ (defeating the bare $[2]$-transition bound without constructing an exact ECDLP solver).
2. **Independent-Denominator Counterexample to Naive $d_{\max} \le 3D$:** Over $y^2 = x^3 + 7 \pmod{43}$ ($n = 31$), neither $x = 0$ nor $x = 1$ occurs on $E(\mathbb{F}_{43})$ (`eraser4` §3), so $w_1 = 1/x$ and $w_2 = 1/(x - 1)$ are degree-$1$ everywhere-defined rational wires whose sum $w_1 + w_2 = (2x - 1)/(x(x - 1))$ has geometric pole degree $4 > 3D = 3$. Thus $d_{\max} \le 3D$ holds for polynomial wires (or wires sharing a common denominator of degree $\le D$), not for arbitrary independent rational wires.
3. **Two Airtight $[m]$-Multiplication Repairs (For Exact Solvers with $n < p$):** Suppose a `SharedWireRoutedRatCircuit(p, S, B)` **solves exact ECDLP** on $E(\mathbb{F}_p)$ ($n < p$), and assume at least one wire is nonconstant (if all wires are constant, exactness with $n < p$ already forces $B \ge n - 1$). Let $W := \mathrm{span}_{\mathbb{F}_p}\{1, w_1, \dots, w_S\} \subset \mathbb{F}_p(E)$, and let $q = S + 1$ (linear combiners) or $q = 2S + 1$ (projective-rational combiners), with $r := q + 1$ and $t := q r + 1$ (so $r t - q(r + t) = 1$). Only **used** nonconstant branches enter the degree comparison below:
   - **Repair (i) — Whole-Span Pole-Degree Bound:** Let $d_{\max} := \max_{g \in W} \deg_{\mathrm{ff}}(g) \ge 2$ (with $\deg_{\mathrm{ff}}(\text{const}) = 0$) and assume $d_{\max} < (p - 1)^2$. Set $m := \lfloor \sqrt{d_{\max}/2} \rfloor + 1$ (linear, $\mu_m := (m^2 + 1) d_{\max} > 0$) or $m := \lfloor \sqrt{d_{\max}} \rfloor + 1$ (rational, $\mu_m := 2(m^2 + 1) d_{\max} > 0$). Then $1 \le m < p$ (so $p \nmid m$ and $\deg([m]) = m^2$). Every used non-constant right branch $f_b$ satisfies $\deg_{\mathrm{ff}}(f_b) \ge 2$, hence $\deg_{\mathrm{ff}}(f_b \circ [m]) \ge 2 m^2 > \deg_{\mathrm{ff}}(f_a)$ for every used left branch $f_a$ (since $\deg_{\mathrm{ff}}(N_a / D_a) \le \deg_{\mathrm{ff}}(N_a) + \deg_{\mathrm{ff}}(D_a) \le 2 d_{\max}$ for rational combiners, and $\le d_{\max}$ for linear combiners). Thus $f_b \circ [m] - m f_a \not\equiv 0$ in $\mathbb{F}_p(E)$ has at most $\mu_m$ zeros in $E(\mathbb{F}_p)$.
   - **Repair (ii) — Cleared Common Denominator for $S$ Rational Wires of Total Degree $\le D$ ($D \ge 1$):** Clearing all $S$ denominators together places every branch numerator and denominator in $L(3 S D \cdot O)$ (or $L(3 D \cdot O)$ for polynomial wires), so every non-constant ratio $f_a = N_a / D_a$ has pole degree $\le H$, where $H := 3 S D \ge 1$ (rational wires) or $H := 3 D \ge 1$ (polynomial wires). Assuming $H < 2(p - 1)^2$ and setting $m := \lfloor \sqrt{H / 2} \rfloor + 1 < p$, every used non-constant $f_b$ satisfies $\deg_{\mathrm{ff}}(f_b \circ [m]) \ge 2 m^2 > H \ge \deg_{\mathrm{ff}}(f_a)$, giving $\mu_m := (m^2 + 1) H > 0$ for **both** linear and rational combiners.
   - **Sufficient KST Condition (Both Repairs):** Assuming $\mu_m > 0$ and $\lfloor(n - 1)/m\rfloor \ge 1$ (i.e., $m \le n - 1$), multiplication by $m$ is injective on $1 \le k \le \lfloor(n - 1)/m\rfloor$ with zero $\bmod n$ wraparound ($k(mP) = m k(P)$). By exactness and $n < p$, removing starts with a constant source or target branch discards at most $2B$ points, and Lemma 1.2 forces a partition-valid $[m]$-linked $K_{r, t}$ whenever
     $$\frac{\lfloor (n - 1)/m \rfloor - 2B}{\mu_m} \;\ge\; (t - 1)^{1/r}\, B^{2 - 1/r} + (r - 1)\, B.$$
     For **fixed** $S$ and $H$ (ignoring $m, \mu_m, t$, and lower-order terms), the asymptotic KST exponent is $r / (2r - 1) = \frac{1}{2} + \frac{1}{2(2S + 3)}$ (linear) and $\frac{1}{2} + \frac{1}{2(4S + 3)}$ (rational) — no uniform improvement is claimed as $S$ or $D$ grows. $\blacksquare$

---

### Proposition 1C (42-Distinct-Endpoint Curve-Only $K_{3, 7}$ Witnesses) & Corollary 1D (Conditional Implication)
**Proposition 1C:** Over $E : y^2 = x^3 + 7$ with $w(P) = x(P)$, the $21$ homogeneous affine doubling equations $c_{b_j, 0} + c_{b_j, 1} x(2 P_{i, j}) = 2 c_{a_i, 0} + 2 c_{a_i, 1} x(P_{i, j})$ together with **strict pairwise distinctness of all $42$ endpoints** $\{P_{i, j}, 2 P_{i, j}\}$ ($P_{i, j} \in \Omega_-$) and $10$ pairwise distinct non-constant lines do **not** forbid nontrivial solutions.

**Constructive Proof (Independently Verified in `eraser4` §1 & `astra_checks.py`):**
Set $P_{i, j} := K_{i, j} \cdot G$ and write each line as $(\text{intercept}, \text{slope})$:
1. **$p = 211$, $n = 199$, $G = (3, 33)$:**
   - $L = [(30, 82), (128, 132), (165, 27)]$,
   - $R = [(156, 1), (6, 18), (171, 19), (195, 34), (20, 73), (15, 149), (140, 178)]$,
   - $K = [[71, 29, 91, 5, 1, 63, 55],\; [97, 27, 25, 41, 19, 21, 45],\; [49, 99, 93, 89, 95, 13, 79]]$.
   All $21$ starts are odd integers in $[1, 99]$, all $42$ endpoints $\{K_{i,j} G, 2 K_{i,j} G\}$ are pairwise distinct, all $21$ doubling equations hold with exact matrix rank `18 / 20`, and all $42$ assigned outputs $c_{a_i,0} + c_{a_i,1} x(P_{ij})$ and $2(\cdot)$ are pairwise distinct in $[1, 198]$ with all left outputs in $[1, 99]$ — yet the first left output is $94 \neq 71$, confirming this is a **curve-only** (non-ECDLP) configuration.
2. **$p = 97$, $n = 79$, $G = (1, 28)$:**
   - $L = [(15, 41), (64, 66), (82, 14)]$,
   - $R = [(59, 1), (62, 2), (26, 15), (1, 16), (37, 24), (19, 36), (4, 38)]$,
   - $K = [[29, 3, 5, 21, 37, 36, 15],\; [27, 39, 20, 28, 16, 33, 1],\; [11, 17, 13, 9, 35, 25, 31]]$.
   All $42$ endpoints are pairwise distinct, all $21$ equations hold, and matrix rank is `18 / 20` (first assigned output $12 \neq 29$). $\blacksquare$

*(Scope remark: Proposition 1C shows that the homogeneous doubling equations and 42-endpoint distinctness alone do not rule out all $K_{3,7}$ configurations on all curves; it does not prove that a proof for a specific large curve must use a particular extra tool, nor does it establish a difficulty ordering relative to single-line bounds. On the four small curves $y^2 = x^3 + 7$ at $p \in \{43, 79, 97, 211\}$ with our chosen generators, exact enumeration in `eraser4` §2 yields lower-half single-line maxima `3, 5, 4, 5` (all $< 7$), certifying the absence of partition-valid true-ECDLP $K_{3, 7}$'s on those four small instances.)*

**Corollary 1D (Conditional Contrapositive):** If $(E, G, w)$ admits no partition-valid doubling-linked $K_{3, 7}$ (resp. $K_{4, 13}$), then no exact $S = 1$ affine (resp. Möbius) circuit using $w$ exists for any $B$ satisfying the threshold of Theorem 1. The required incidence-free hypothesis remains **unproved** for cryptographic curves such as `secp256k1`.

---

## 2. Exact Diagonal Cross-Ratio Linearization (`R_1`) & Concrete Solo-Bucket Obstruction

### Theorem 2A (Explicit Diagonal Basis of the Single-Bucket Cross-Ratio Operator $\mathcal{R}_S$)
Let $S = \{P_1, \dots, P_M\} \subset E(\mathbb{F}_p) \setminus \{O\}$ ($M \ge 4$) be any bucket whose discrete logs $k_t := (k(P_t) \bmod p)$ are pairwise distinct in $\mathbb{F}_p$ (automatic whenever $n \le p$). Identify $\mathbb{F}_p^M / \mathbf{1} \cong \mathbb{F}_p^{M - 1}$ via shifted coordinates $u_t := w(P_t) - w(P_1)$ for $t \in \{2, \dots, M\}$ ($u_1 := 0$), and represent $\mathrm{Sym}^2(\mathbb{F}_p^{M - 1})$ in symmetric-matrix coordinates $z_{rs} = z_{sr}$ ($2 \le r \le s \le M$, representing $u_r u_s$; in odd characteristic $p \ge 5$, switching to a monomial basis rescales off-diagonal entries by $2$ without changing rank). Define the 2-anchor cross-ratio linear operator
$$\mathcal{R}_S : \mathrm{Sym}^2(\mathbb{F}_p^{M - 1}) \longrightarrow \mathbb{F}_p^{\binom{M - 2}{2}}$$
whose $(i, j)$-th row ($3 \le i < j \le M$) is the linearized cross-ratio constraint for $(P_1, P_2, P_i, P_j)$:
$$(k_1 - k_j)(k_2 - k_i)\,(w(P_1) - w(P_i))(w(P_2) - w(P_j)) \;-\; (k_1 - k_i)(k_2 - k_j)\,(w(P_1) - w(P_j))(w(P_2) - w(P_i)) \;=\; 0.$$
Then:
1. In the coordinates $z_{rs}$ ($u_r u_s$), the $(i, j)$-th row equals **identically**:
   $$(k_1 - k_2)(k_j - k_i)\, z_{i j} \;-\; (k_1 - k_j)(k_2 - k_i)\, z_{2 i} \;+\; (k_1 - k_i)(k_2 - k_j)\, z_{2 j} \;=\; 0.$$
2. Consequently, **unconditionally for every $M \ge 4$ and every distinct $k_1, \dots, k_M \in \mathbb{F}_p$**, the $\binom{M - 2}{2} \times \binom{M - 2}{2}$ submatrix on the pivot coordinates $\{z_{ij} : 3 \le i < j \le M\}$ is strictly diagonal with nonzero diagonal entries $(k_1 - k_2)(k_j - k_i)$, giving
   $$\mathrm{rank}(\mathcal{R}_S) \;=\; \binom{M - 2}{2} \qquad \text{and} \qquad \dim \ker(\mathcal{R}_S) \;=\; \binom{M}{2} - \binom{M - 2}{2} \;=\; 2M - 3.$$
3. Let $V_D \subset \mathbb{F}_p(E)$ be the subspace of restrictions to $E$ of bivariate polynomials of total degree $\le D$ ($\dim(V_D / \mathbb{F}_p) = 3D - 1$ for $D \ge 1$), and let $\mathrm{ev}_S : V_D / \mathbb{F}_p \to \mathbb{F}_p^M / \mathbf{1}$ be evaluation modulo constants. If an exact Möbius combiner $k(P) = M(w(P))$ holds on $S$ for $w \in V_D$, then distinct labels force $M$ invertible and $w(P_1), \dots, w(P_M)$ distinct, so the nonzero class $[w] \in V_D / \mathbb{F}_p$ has nonzero symmetric square $[w] \odot [w] \in \ker(\mathcal{R}_S \circ \mathrm{Sym}^2(\mathrm{ev}_S))$. Hence, whenever any subset $\mathcal{B}_0$ of buckets has $\bigcap_{S \in \mathcal{B}_0} \ker(\mathcal{R}_S \circ \mathrm{Sym}^2(\mathrm{ev}_S)) = \{0\}$, no wire $w \in V_D$ admits exact per-bucket Möbius combiners on $\mathcal{B}_0$. *(Note: conversely, a nonzero common kernel need not contain a rank-$1$ element $[w] \odot [w]$; and for a single bucket $S$ to achieve full column rank on $\mathrm{Sym}^2(V_D / \mathbb{F}_p)$, dimension counting $\binom{M - 2}{2} \ge \binom{3D}{2}$ necessitates $M \ge 3D + 2$.)*

**Proof.**
Write $A := (k_1 - k_j)(k_2 - k_i)$ and $C := (k_1 - k_i)(k_2 - k_j)$. Substituting $w(P_1) - w(P_i) = -u_i$, $w(P_2) - w(P_j) = u_2 - u_j$, $w(P_1) - w(P_j) = -u_j$, $w(P_2) - w(P_i) = u_2 - u_i$ yields
$$A(-u_i)(u_2 - u_j) - C(-u_j)(u_2 - u_i) \;=\; (A - C)\, u_i u_j - A\, u_2 u_i + C\, u_2 u_j,$$
with $A - C = (k_1 k_2 - k_1 k_i - k_2 k_j + k_i k_j) - (k_1 k_2 - k_1 k_j - k_2 k_i + k_i k_j) = (k_1 - k_2)(k_j - k_i) \neq 0$. Combining the upper and lower bounds gives surjectivity of rank $\binom{M - 2}{2}$ and nullity $\binom{M}{2} - \binom{M - 2}{2} = 2M - 3$. For part (3), cross-ratio invariance of $\mathrm{PGL}_2(\mathbb{F}_p)$ puts $[w] \odot [w]$ in $\ker(\mathcal{R}_S \circ \mathrm{Sym}^2(\mathrm{ev}_S))$, and $[w] \odot [w] \neq 0$ because for any nonzero $v \in V_D / \mathbb{F}_p$, choosing a linear functional $\ell : V_D / \mathbb{F}_p \to \mathbb{F}_p$ with $\ell(v) = 1$ gives $\mathrm{Sym}^2(\ell)(v \odot v) = \ell(v)^2 = 1 \neq 0$. $\blacksquare$

*(Geometric remark — Rational Normal Curve Ideal: Modulo translation and projective scaling, inverse Möbius images have coordinates proportional to $(k_i - k_1)/(\gamma k_i + \delta)$ ($i = 2, \dots, M$). Clearing denominators yields the degree-$(M-2)$ binary forms $(k_i - k_1)\prod_{2 \le s \le M, s \neq i} (\gamma k_s + \delta)$, which form a basis of binary forms of degree $M - 2$ (evaluating at $[1 : -k_i]$), embedding $\mathbb{P}^1$ as a rational normal curve in $\mathbb{P}^{M-2}$. Its quadratic coordinate ring has dimension $2(M - 2) + 1 = 2M - 3$, so the $\binom{M - 2}{2}$ anchored rows of $\mathcal{R}_S$ span **all** quadrics vanishing on the rational normal curve — even over $\bar{\mathbb{F}}_p$ — and adding additional anchor choices cannot raise the rank.)*

---

### Proposition 2B (Concrete Eight-Point Solo-Bucket Obstruction)
On $E : y^2 = x^3 + 7$ over $\mathbb{F}_{211}$ ($n = 199$, $G = (3, 33)$), the invertible Möbius map
$$M(t) \;=\; \frac{t + 190}{7 t + 147} \qquad (\det = 147 - 7 \cdot 190 \equiv 83 \not\equiv 0 \pmod{211})$$
matches $M(x(k G)) = k \pmod{211}$ with nonzero denominators on the **eight-point** bucket
$$S^* \;=\; \{k G : k \in \{21, 55, 108, 127, 136, 147, 154, 158\}\}.$$
At $D = 1$ ($\dim \mathrm{Sym}^2(V_1 / \mathbb{F}_{211}) = 3$), even though $M = 8 \ge 3(1) + 2 = 5$ and the ambient operator $\mathcal{R}_{S^*}$ has full rank $\binom{8 - 2}{2} = 15$, the evaluated operator $\mathcal{R}_{S^*} \circ \mathrm{Sym}^2(\mathrm{ev}_{S^*})$ drops rank to **`2 / 3`** (annihilating $x \odot x$), whereas the initial-interval control bucket $\{k G : 1 \le k \le 8\}$ achieves full rank **`3 / 3`** (`eraser4` §4).

**Exact Scope:** This finite witness rules out any uniform single-bucket lower bound $D \ge c M$ with $c > 1/8$ that includes this instance. *(Remark: Naive marginal Poisson occupancy heuristics suggest that large curves might harbor single Möbius buckets of size $\sim \Theta(\log p / \log\log p)$, which motivates care when framing single-bucket or near-interpolation conjectures; however, we prove NO asymptotic covering theorem and NO refutation of `Blueprint1`.)*

---

## 3. Unconditional $x$-Only Non-Antisymmetric Degree Floors (`n - 1 ≤ 6 B D`) & Shifted Odd Remainder

### Theorem 3A (Unconditional $x$-Only Non-Antisymmetric Rational-Branch Floor — $S = \infty$, Arbitrary $B$)
Let $p \ge 5$ be prime and let $E : y^2 = g(x) := x^3 + a x + b$ be a smooth short Weierstrass curve over $\mathbb{F}_p$ of odd prime order $n \le p$ with generator $G$. Let $C$ be an $x$-only `FullBitRoutedRatBank(p, B)` solving exact ECDLP on $E(\mathbb{F}_p)$ with actual branch degree $D = D_{\mathrm{branch}} \ge 1$ ($f_j = P_j / Q_j$, $\max(\deg P_j, \deg Q_j) \le D$). Assume that for every used bucket $j$, $f_j$ is **not identically $n$-antisymmetric** in $\mathbb{F}_p(E)$:
$$f_j + f_j^\iota \;\not\equiv\; n \quad \text{in } \mathbb{F}_p(E), \qquad \text{where } f_j^\iota(X, Y) := f_j(X, -Y).$$
*(Equivalently, $f_j$ is not of the exceptional form $\frac{n}{2} + Y R(X)$ with $R \in \mathbb{F}_p(X)$.)*

Then every used bucket $j$ contains **at most $6 D$** curve points (and **at most $3 D$** curve points if $Q_j = 1$ is polynomial), forcing unconditionally:
$$\boxed{n - 1 \;\le\; 6\, B\, D} \qquad (\text{and } n - 1 \le 3\, B\, D \text{ for polynomial branches}).$$

**Proof (Function-Field Proof & Equivalent Univariate Verification).**
Fix any used bucket $j \in \{1, \dots, B\}$. Because $\mathrm{route}(x, -y) = \mathrm{route}(x, y)$ and $n$ is odd (so $y \neq 0$ for every affine point), every point $P = (x, y) = k G$ in bucket $j$ is paired with $\iota(P) = (x, -y) = (n - k) G$ in the same bucket $j$. Exactness gives $Q_j(P) \neq 0$, $Q_j(\iota(P)) \neq 0$, and $f_j(P) + f_j(\iota(P)) = k + (n - k) = n \pmod p$.

*Short function-field proof:* Define $H_j := P_j Q_j^\iota + P_j^\iota Q_j - n Q_j Q_j^\iota \in \mathbb{F}_p[X, Y]$. Then $\deg H_j \le 2D$ (and $\deg H_j \le D$ if $Q_j = 1$). Clearing the nonzero denominator $Q_j(P) Q_j(\iota(P))$ shows that $H_j(P) = 0$ for every $P \in \mathrm{route}^{-1}(j)$. Because $Q_j$ and $Q_j^\iota$ are nonzero in $\mathbb{F}_p(E)$ (as bucket $j$ is used), $H_j / (Q_j Q_j^\iota) = f_j + f_j^\iota - n \not\equiv 0$ in $\mathbb{F}_p(E)$, so $H_j|_E$ is a nonzero regular function on $E \setminus \{O\}$. Its only pole is at $O$, of order at most $3 \deg H_j \le 6D$ (or $\le 3D$ when $Q_j = 1$). Hence $H_j|_E$ has at most $6D$ (resp. $3D$) zeros on $E(\mathbb{F}_p) \setminus \{O\}$.

*Equivalent univariate check (for $x$-root counting):* Reducing $P_j \equiv P_A(X) + Y P_B(X)$ and $Q_j \equiv Q_A(X) + Y Q_B(X) \pmod{Y^2 - g(X)}$ gives $\deg P_A, \deg Q_A \le \lfloor 3D/2 \rfloor$ and $\deg P_B, \deg Q_B \le \lfloor (3D - 3)/2 \rfloor$ (when nonzero). Then $H_j$ reduces to the nonzero univariate polynomial $Q_A(2 P_A - n Q_A) - g(X) Q_B(2 P_B - n Q_B) \in \mathbb{F}_p[X]$ of degree $\le \max(2\lfloor 3D/2 \rfloor, 3 + 2\lfloor (3D - 3)/2 \rfloor) \le 3D$, which has at most $3D$ roots in $\mathbb{F}_p$, yielding at most $6D$ curve points $(x, \pm y)$.

Summing over all $B$ buckets gives $n - 1 \le 6 B D$ (resp. $3 B D$ for polynomial branches). $\blacksquare$

*(Honest scope remark — why the trace exclusion matters: Any exact $x$-only branch $f_j$ can be recentered branch-by-branch as $\tilde{f}_j := \frac{n}{2} + \frac{f_j - f_j^\iota}{2}$, which agrees with $f_j$ on every assigned point, costs at most $2D$ in rational degree ($D$ for polynomials), and satisfies $\tilde{f}_j + \tilde{f}_j^\iota \equiv n$ identically! Thus Theorem 3A excludes a natural normal form and does not by itself rule out all unrestricted $x$-only circuits.)*

---

### Corollary 3B (Automatic Non-Antisymmetry for $S = 1$ Möbius Combiners of Polynomial Wires with Nonconstant Even Part & Concrete `secp256k1` Bounds)
Let $p \ge 5$, let $E : y^2 = g(x) := x^3 + a x + b$ be smooth over $\mathbb{F}_p$ of odd prime order $n \le p$, and let $C$ be an $x$-only `SharedWireRoutedRatCircuit(p, 1, B)` **solving exact ECDLP on $E(\mathbb{F}_p)$** using a single shared **polynomial** wire $w(X, Y) \in \mathbb{F}_p[X, Y]$ of actual total degree $D_w \ge 1$. Write $w(X, Y) \equiv A(X) + Y C(X) \pmod{Y^2 - g(X)}$ uniquely with $A, C \in \mathbb{F}_p[X]$. Assume **$A(X)$ is nonconstant** ($\deg A \ge 1$, i.e., $w$ is not a shifted pure $y$-odd polynomial). Then:
1. Every used bucket combiner $f_j = \frac{c_j + a_j w}{d_j + b_j w}$ is **automatically** non-$n$-antisymmetric in $\mathbb{F}_p(E)$ (and has actual branch degree $\le D_w$), forcing unconditionally:
   $$n - 1 \;\le\; 6\, B\, D_w \qquad (\text{and } n - 1 \le 2 B \deg A \le 3\, B\, D_w \text{ if all combiners are affine}).$$
2. **Concrete Bitcoin `secp256k1` Bounds at $B = 2^{160}$:** Since $n - 1 > 3 \cdot 2^{254} = 6 \cdot 2^{160} \cdot 2^{93} = 3 \cdot 2^{160} \cdot 2^{94}$, every such exact circuit at $B = 2^{160}$ requires:
   - **$D_w > 2^{93}$** (arbitrary per-bucket Möbius combiners) and **$D_w > 2^{94}$** (arbitrary per-bucket affine combiners);
   - Under the compiled binary arithmetic expression model ($D_w \le 2^{\mathrm{depth}(w)}$), **$\mathrm{depth}(w) \ge 94$** (Möbius) and **$\mathrm{depth}(w) \ge 95$** (affine).
3. **Necessity of the Polynomial Hypothesis:** The automatic exclusion **fails** for rational wires. Over $y^2 = x^3 + 7 \pmod{43}$ ($n = 31$), $y = \pm 1$ never occurs on $E(\mathbb{F}_{43})$ (`eraser4` §3), so $w = 1/(1 + y)$ is everywhere-defined with nonconstant even part $1/(1 - (x^3 + 7))$, yet $M(t) = \frac{n}{2} + \frac{1}{t} - 1$ satisfies $M(w) = \frac{n}{2} + y$ identically!
4. **Single-Bucket Sharpness Witness (`6D` attained):** Over $p = 97, n = 79, G = (1, 28)$ on $y^2 = x^3 + 7$, the degree-$1$ wire $w = x + 6y$ and invertible Möbius map $M(t) = (t + 67)/(73t + 18)$ ($\det = 74 \neq 0$) match $k(P)$ on all **$6$** points $k \in \{30, 31, 37, 42, 48, 49\}$ (3 complete opposite pairs, nonzero denominators `11, 7, 41, 79, 55, 43`, verified in `eraser4` §5), attaining $6D_w = 6$ for one bucket. *(This establishes single-bucket tightness, not covering-density sharpness; on the four wires $\{x+y, x^2+y, x+xy, x^2+xy\}$ over $p \in \{43, 79, 97, 211\}$, exact enumeration gives a maximum of `4` complete-pair points per Möbius map.)*

**Proof of (1).**
Fix any used bucket $j$ containing $(x_0, y_0) = k_0 G$. Since $n$ is odd and $n \le p$, $2 k_0 - n \in (-(p - 1), p - 1) \setminus \{0\}$ (as $2 k_0 \neq n$), so $k_0 \not\equiv n - k_0 \pmod p$. Exactness on both $(x_0, \pm y_0)$ forces $f_j(x_0, y_0) \neq f_j(x_0, -y_0)$ with nonzero denominators, hence $a_j d_j - b_j c_j \neq 0$ and $(b_j, d_j) \neq (0, 0)$. The univariate trace numerator of $f_j + f_j^\iota - n$ is
$$H_j(X) \;=\; \alpha_j\bigl(A(X)^2 - g(X) C(X)^2\bigr) + \beta_j A(X) + \gamma_j,$$
with $(\alpha_j, \beta_j, \gamma_j) = (b_j(2 a_j - n b_j),\; 2(a_j d_j + b_j c_j - n b_j d_j),\; d_j(2 c_j - n d_j))$. If $b_j d_j \neq 0$ and $\alpha_j = \gamma_j = 0$, then $2 a_j = n b_j$ and $2 c_j = n d_j$, forcing $2(a_j d_j - b_j c_j) = 0$, contradiction ($p \ge 5$). If $b_j = 0$ (resp. $d_j = 0$), then $d_j \neq 0, a_j \neq 0$ (resp. $b_j \neq 0, c_j \neq 0$), so $\beta_j \neq 0$. Thus $(\alpha_j, \beta_j, \gamma_j) \neq (0, 0, 0)$.

Because $\deg A \ge 1$, the norm $A^2 - g C^2$ has degree $\max(2 \deg A,\; 3 + 2 \deg C)$ (omitting $3 + 2\deg C$ if $C = 0$): its two leading terms have opposite parity (even $\ge 2$ vs. odd $\ge 3$) so they cannot cancel, and its degree is strictly greater than $\deg A \ge 1$. Therefore $1, A, A^2 - g C^2$ are $\mathbb{F}_p$-linearly independent in $\mathbb{F}_p[X]$, forcing $H_j \not\equiv 0$! Theorem 3A then yields $n - 1 \le 6 B D_w$; in the affine case ($b_j = 0 \implies \alpha_j = 0, \beta_j \neq 0$), $\deg H_j = \deg A \le \lfloor 3 D_w / 2 \rfloor$, giving at most $2 \deg A \le 3 D_w$ curve points per bucket. $\blacksquare$

**Honest Comparison with `RhoFloor/XOnlyAndLsbBridgeFloor.lean`:**
Theorem 3A/3B and the $j = 0$ pooled-offset theorem `XOnlyAndLsbBridgeFloor.j0_xonly_pooled_offset_strip_deg_floor` ($n - 1 - K \le 2 K^2 (12 D + 2)$ for $n < p$, giving $D > 2^{250}$ for $K = 1$ and $D > 2^{218}$ for $K = 2^{16}$ at arbitrary $B$; see also `PooledStripBridgeFloor.lean` for the class-scaled affine variant) are **incomparable**:
- `XOnlyAndLsbBridgeFloor` requires **no trace exclusion** and completely removes $B$ when formulas come from a small pool $K$ (with arbitrary per-bucket additive offsets).
- Theorem 3A/3B handles **fresh independent per-bucket Möbius/rational branches** ($K = B$, where `XOnlyAndLsbBridgeFloor` becomes vacuous at $B = 2^{160}$), at the cost of the trace exclusion (which Corollary 3B proves automatic for polynomial wires with nonconstant even part).

---

### Proposition 3C (Shifted Odd Polynomial Wire Remainder — Used Affine & General Möbius Branches)
Let $E / \mathbb{F}_p$ ($p \ge 5$) have odd prime order $n < p$ and let $C$ be an $x$-only `SharedWireRoutedRatCircuit(p, 1, B)` solving exact ECDLP using a shifted pure $y$-odd polynomial wire $w = A_0 + v$ ($A_0 \in \mathbb{F}_p$, $v \in \mathbb{F}_p[E]$ nonconstant with $v^\iota = -v$ and pole divisor $D_\infty(v) = d(O)$, e.g. $v = y$ with $d = 3$).
1. **Used affine branches:** On every used affine branch $f_j = c_{j,0} + c_{j,1} w$, exactness on any opposite pair forces $c_{j,0} + c_{j,1} A_0 = \frac{n}{2} \pmod p$ (matching `XOnlyAndLsbBridgeFloor.xonly_pureOdd_combiner_forces_bias_half_n`, reducing to $c_{j,0} = n/2$ when $A_0 = 0$; unused branches are unconstrained). Every used branch is nonconstant ($c_{j,1} \neq 0$), so on $\Omega_-$ ($k(2P) = 2 k(P)$), every transition between two used affine branches $a \to b$ satisfies
   $$c_{b, 1}\, v(2P) - 2 c_{a, 1}\, v(P) \;=\; \frac{n}{2} \pmod p.$$
   By Lemma 1.1(1), each pair $(a, b)$ has at most $\mu = 4d$ solutions ($\mu = 12$ for $v = y$), and no $2B$ constant-branch subtraction is needed. Assuming all used branches are affine, Lemma 1.2 forces a partition-valid doubling-linked **$K_{2, 3}$** (`6 > 5` raw count) whenever $\frac{\lfloor(n-1)/2\rfloor}{\mu} \ge \sqrt{2} B^{3/2} + B$ (for $v = y$ on `secp256k1`, $\log_2 B_{\max} \approx 167.28 > 160$).
2. **General Möbius branches on shifted odd wires:** On any **used** Möbius branch $M_j$, write $T_j(v) := M_j(A_0 + v) - \frac{n}{2} = \frac{a v + b}{c v + d}$. Its sum at opposite signs is $T_j(v) + T_j(-v) = \frac{2(b d - a c v^2)}{d^2 - c^2 v^2}$. Unless $a c = b d = 0$, this vanishes on at most one pair of wire values $\pm v_0$; distinct labels force $v$ to be injective on the bucket, so at most one opposite pair fits (which can be represented by a centered linear map since $v(P) \neq 0$). When $a c = b d = 0$, invertibility (forced by two distinct labels) gives $T_j(v) = \lambda_j v$ or $T_j(v) = \lambda_j / v$ ($\lambda_j \neq 0$). Thus every used exact Möbius bucket normalizes to a single scalar $\lambda_j \in \mathbb{F}_p^\times$ and a discrete type bit (linear vs. reciprocal). Lemma 1.1 gives $\mu \le 5d$ across mixed types ($\mu = 15$ for $v = y$, giving $\log_2 B_{\max} \approx 167.06 > 160$ on `secp256k1`).
*(Scope note: Nonzero right-hand side $n/2 \pmod p$ for $n \neq p$ does not by itself imply inconsistency; Proposition 3C supplies a necessary biclique pattern, not an unconditional impossibility bound.)* $\blacksquare$

---

## 4. Exact Role of $n \neq p$ vs. Anomalous Curves (Withdrawing the False Universal Diagnostic)

We record strictly what separates non-anomalous curves ($n \neq p$, $n < 2p$) from anomalous curves ($n = p$) — and explicitly correct two overclaims from the initial draft:

1. **Genuine $n \neq p$ separations:**
   - **Full-curve doubling wraparound:** For $n/2 < k < n$, $k(2P) = 2 k(P) - n$ carries a nonzero mod-$p$ wrap term $-n \not\equiv 0 \pmod p$ iff $p \nmid n$ (i.e., $n \neq p$ for $n < 2p$). When $n = p$, although the integer label still wraps modulo $n = p$, the mod-$p$ wrap term $-n$ vanishes so $k(2P) \equiv 2 k(P) \pmod p$ holds across all $p - 1$ points.
   - **Centered odd-wire doubling RHS (Proposition 3C):** $c_{b, 1} v(2P) - 2 c_{a, 1} v(P) = n/2 \pmod p$ has nonzero RHS iff $n \neq p$ (for $0 < n < 2p$).
2. **Closed doubling-orbit holonomy — exact condition and counterexample to universality:**
   Around a doubling orbit of length $L := \mathrm{ord}_n(2)$, telescoping $k(2P) = 2 k(P) - \varepsilon n$ gives $(2^L - 1) k(P_0) \equiv n \sum_{t=0}^{L-1} 2^{L-1-t} \varepsilon_t \pmod p$. Under $n < p$, the left side is nonzero for every $1 \le k < n$ **if and only if $\mathrm{ord}_p(2) \nmid \mathrm{ord}_n(2)$** — NOT universally for all $n \neq p$!
   - **Explicit non-anomalous counterexample (`eraser4` §6):** $E : y^2 = x^3 + x + 54$ over $\mathbb{F}_{127}$ has prime order $n = 113 \neq 127$ and generator $G = (2, 8)$, yet $\mathrm{ord}_{127}(2) = 7 \mid 28 = \mathrm{ord}_{113}(2)$, so both sides vanish identically modulo $127$!
   - **Verified for `secp256k1` specifically:** $\gcd(p - 1, n - 1) = 6$ and $2^6 = 64 \not\equiv 1 \pmod p$ (and directly $2^{n - 1} \not\equiv 1 \pmod p$), hence $\mathrm{ord}_p(2) \nmid (n - 1)$ and therefore $\mathrm{ord}_p(2) \nmid \mathrm{ord}_n(2)$, so the closed-orbit holonomy is genuinely nonzero on `secp256k1`.
3. **Correction on Cross-Ratio $R_1$ (Theorem 2A) and Theorem 3A:**
   - The abstract cross-ratio operator $\mathcal{R}_S$ of Theorem 2A has the exact same rank $\binom{M - 2}{2}$ on non-anomalous and anomalous curves whenever labels are distinct. Evaluating on $(x, y)$ gives `3/3` on BOTH non-anomalous and anomalous test curves, while appending the discrete log coordinate $k$ (or $\varphi = c k$ for any $c \neq 0$) gives `5/6` on **all** six non-anomalous and anomalous test partitions (`eraser4` §4). *(Note: anomalous curves have trace $1 \not\equiv 0 \pmod p$ and are themselves ordinary.)* Thus $R_1$ does not by itself separate $n \neq p$ from $n = p$ in the same coordinate space.
   - Similarly, Theorem 3A and Corollary 3B hold for every odd prime $n \le p$ without needing $n \neq p$; the trace-one $p$-adic lift $\varphi$ is an additional function on the finite group $E(\mathbb{F}_p)$ with no intrinsic low polynomial degree in the original coordinates.

---

## 5. Literature, Prior Art, and Priority Disclaimer (As of December 12, 2026)

- **Doubling lemma & elliptic polynomial interpolation:** Lange & Winterhof (COCOON 2002, §3) treated dense-set polynomial interpolation; in Lange & Winterhof (AAECC 2003, §5, Prop. 2 [assuming $p \ge 7$] and Thm. 5 [assuming $q \ge 7$, specializing to coefficient $6$ in the prime-field range here]), they proved $|S| \le 4 \deg F$ when a single polynomial $F$ interpolates $k$ from $x$ on both $kG$ and $2kG$ ($k \in S \subset [1, \lfloor n/4 \rfloor]$), and $|S|(|S| - 2) \le 6(n - 2)\deg F$ for arbitrary half-range sets. Satoh (WCC 2005 / 2006, §2) explicitly explained the factor $4$ via multiplication by $2$ and treated smaller endomorphisms (including $j = 0$). Theorem 1 combines two *different* branches via Silverman (*AEC*, Thm. III.6.2(d)) and Kővári–Sós–Turán to force bicliques in the routing graph.
- **Multiplicative DLP approximation:** Coppersmith & Shparlinski (2000) studied polynomial approximation of $\mathbb{F}_p^\times$-DLP, and Kopparty, Kothary, & Shankar (Oct 2026, `arXiv:2610.33452`) proved the improved bounds $(1+o(1))\sqrt{Dp}$ generally and $O(p^{2/5})$ for degree $1$. Note that a $3/5$ line-covering bound over $\mathbb{F}_p^\times$ follows there from an actual single-function $O(p^{2/5})$ agreement bound, whereas Theorem 1's $3/5$ only forces a grid pattern without implying impossibility.
- **Cross-ratio quadrics (Theorem 2A):** The ideal of quadrics of a rational normal curve is classical (see Proudfoot & Speyer, Thm. 4, for related background on circuit polynomials over $\mathbb{C}$); Theorem 2A provides an elementary anchored diagonal basis valid over any odd-characteristic field $\mathbb{F}_p$.
- **Anomalous curves & late-2026 ECDLP algorithms:** Semaev, Satoh–Araki, and Smart (1999) developed trace-one attacks on anomalous curves (Silverman, *AEC*, §XI.6; Smart used the $p$-adic lift). Recent 2026 classical subexponential ECDLP papers — Akshima et al. (`ePrint 2026/3187`), Kaarelson (`fast-ecdlp`), Liu, Zhang, & Ren (`ePrint 2026/3020`), and Saroha (`ePrint 2026/3145`, with Liu–Zhang–Ren and Saroha also discussing contraction assumptions) — study asymptotic running times under a different complexity measure and neither supply the missing $K_{3,7}$ incidence theorem nor conflict with Theorem 3A/3B.
- **Priority disclaimer:** While we did not locate an exact published statement combining Theorem 3A's trace-excluded independently routed bound with Corollary 3B's automatic polynomial Möbius exclusion, both arguments are elementary and **priority is unconfirmed pending deeper literature review**.
