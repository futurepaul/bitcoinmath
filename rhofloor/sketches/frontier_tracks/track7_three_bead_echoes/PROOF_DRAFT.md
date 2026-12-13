# Track 7 Proof Draft — Three-Bead Echoes ($E_3(S)$), Translate-Incidence Anatomy, Paul's Triangle-Flip & Oriented Parabola Geometry, & Three Rim Walls

**Companion Lean 4 Formalization:** [Track7.lean](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track7.lean)  
**Companion Lean Audit:** [TRACK7_LEAN_STATUS.md](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/TRACK7_LEAN_STATUS.md)  
**Reproducible Python Erasers:**
- [eraser1_e3_and_triangles.py](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track7_three_bead_echoes/eraser1_e3_and_triangles.py)
- [eraser2_translates_and_walls.py](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track7_three_bead_echoes/eraser2_translates_and_walls.py)
- [eraser3_oriented_incidence_check.py](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track7_three_bead_echoes/eraser3_oriented_incidence_check.py)

---

## 0. Executive Summary (Advances vs. Walls vs. The Sharpest Fence)

Track 7 asks whether the **additive triple energy**
$$E_3(S) = \#\big\{(k_1, k_2, k_3, k_4, k_5, k_6) \in S^6 : k_1 + k_2 + k_3 = k_4 + k_5 + k_6\big\}$$
of a lower-half scalar set $S \subset \{1, \dots, \lfloor (n-1)/2 \rfloor\}$ lying on a single non-constant affine line $x(k G) = c k + d$ ($c \neq 0$) on a prime-order elliptic curve $E(\mathbb{F}_p)$ ($n \le p$) obeys a power saving $E_3(S) \ll M^{4 - 2\varepsilon}$ ($M = |S|$). By Cauchy–Schwarz ($M^6 \le 3 n \cdot E_3(S)$), any such saving immediately breaks the square-root barrier to $M \ll n^{1/(2+2\varepsilon)}$ and forces any unrestricted affine-function bank covering the lower half to use $B \gg n^{1 - 1/(2+2\varepsilon)} > \sqrt{n}$ branches.

We investigated Track 7 analytically, computationally across the 18 sampled prime-order curves $y^2 = x^3 + 7$ ($43 \le p < 2500$, $n \ge 31$, $n \le p$, one generator per curve), and formally in Lean 4, centering directly on **Paul's triangle-flip intuition**. The investigation produced **two major algebraic/combinatorial Advances**, **three sharp Rim Walls**, and isolated the **single sharpest remaining Fence**:

1. **`[ADVANCE 1]` Unconditional $E_3(S) \to M \ll n^{1/(2+2\varepsilon)} \to B \gg n^{1-1/(2+2\varepsilon)}$ Pipeline & Popular-Translate Anatomy (Lean-Verified):**
   - Exact lower-half Cauchy bound $2 M^6 \le 3 n \cdot E_3(S)$ (hence $M^6 \le 3 n \cdot E_3(S)$).
   - Ordered pair-sum representation cap $r_{S+S}(s) \le 5$ (including diagonal doubles) directly from Track 2's unordered cap $\le 2$, giving the exact translate-incidence reduction
     $$E_3(S) \le 25 \cdot E(S, S+S) \le 25 \sum_{a \in A} J_a, \qquad J_a = \#\{(s, t) \in T^2 : a + s - t \in C\}$$
     in $\mathbb{F}_p \times E(\mathbb{F}_p)$.
   - **Unconditional $K_{2, 5}$-free curve-translate cap:** Two distinct translates $C + d_1$ and $C + d_2$ of $C = \{(x(P), P) : P \neq \mathcal{O}\}$ intersect in **at most $4$ points** (sharper than $x$-only Semaev's Bézout $16$, observed $7$).
   - **Unconditional $O(M^3)$ elimination of all in-$A$ translates ($t - a \in A$):** Every $b \in A$ automatically attains maximum multiplicity $\mu(b) = |A| = M$, yet KST on the $K_{2, 5}$-free translate graph forces
     $$\sum_{b \in A} M \cdot |T \cap (C + b)| \le 3 M^3$$
     — beating $M^4$ by a full power of $M$ with zero extra hypotheses!
   - **Exact non-$S$ integer-difference multiplicity reduction:** $E_3(S) \le 25\big(M^3 + \mu_{\mathrm{out}} \cdot M |S + S|\big) \le 25\big(M^3 + \mu_{\mathrm{out}} M^3\big)$ where $\mu_{\mathrm{out}} = \max_{d \notin S} |(S + S) \cap (S + d)|$ is the integer difference multiplicity (`e3_le_25_mul_cube_plus_mu_out`; under the injective lower-half embedding $k \mapsto (c k + d, k G)$ on $S$ and $s \mapsto (c s + 2 d, s G)$ on $S + S$, this coincides with ambient shifts $d_{\mathrm{grp}} = (c d + d_{\mathrm{line}}, d G) \notin A$).
   - **Exact integer-cleared conditional pipeline:** Any $E_3(S)^q \le C M^{4q - r}$ ($q \ge 1, r \le 4q$) forces $M^{2q + r} \le (3 n)^q C$ and affine-bank branch floor $((n - 1)/2)^{2q + r} \le (3 n)^q C B^{2q + r}$ (for fixed $r > 0$ and uniform $C$, this strictly beats $\sqrt{n}$, e.g. $\varepsilon = 1/6 \implies M \ll n^{3/7}$ and $B \gg n^{4/7}$; $r = 0$ recovers the $\sqrt{n}$ ceiling).

2. **`[ADVANCE 2]` Paul's Triangle-Flip, Collinearity, Oriented Parabola Determinant, & Curvature-Slope Theorems (Over ANY Field $K$):**
   - **Real curve ($y^2 = x^3 + b$, $b > 0$, prose calculus + Lean numerator sign):** On the upper branch $y = \sqrt{x^3 + b}$, elementary calculus gives $y'' = \frac{3x(x^3 + 4b)}{4y^3}$, so $x = 0$ (the 3-torsion flex $(0, \pm\sqrt{b})$) separates the concave cap ($x < 0$, $\Delta < 0$) from the convex wing ($x > 0$, $\Delta > 0$). Inside Lean, `real_secp_inflection_sign` formally certifies the algebraic sign change of the numerator $3x(x^3 + 4b)$ assuming $b > 0$ and $x^3 + b > 0$ (while differentiation, concavity, and chord inequalities are standard real calculus context).
   - **Over any field $K$ (Lean-verified):** For nonsingular affine points on $y^2 = x^3 + a x + b$:
     - **3-point collinearity:** For pairwise distinct $x$-coordinates, $\Delta(P_1, P_2, P_3) := \det \begin{pmatrix} 1 & x_1 & y_1 \\ 1 & x_2 & y_2 \\ 1 & x_3 & y_3 \end{pmatrix} = 0 \iff P_1 + P_2 + P_3 = \mathcal{O}$. Negating all three points negates $\Delta$; flipping one vertex $y_1 \mapsto -y_1$ shifts $\Delta$ by $+2(x_2 - x_3) y_1$, strictly nonzero when $\mathrm{char}\,K \neq 2$, $x_2 \neq x_3$, and $y_1 \neq 0$.
     - **4-point oriented parabola determinant:** When all four $x$-coordinates $x_1, x_2, x_3, x_H$ are pairwise distinct (`parabolaDet4_eq_zero_iff_sum_eq`),
       $$\det \begin{pmatrix} 1 & x_1 & x_1^2 & y_1 \\ 1 & x_2 & x_2^2 & y_2 \\ 1 & x_3 & x_3^2 & y_3 \\ 1 & x_H & x_H^2 & -y_H \end{pmatrix} = 0 \iff P_1 + P_2 + P_3 = P_H.$$
       (Empirical check in `eraser3`: across 536 lower-half lines with $M \ge 5$, $p \le 1500$, testing ordered signed-sum triples in one direction finds 282 $x$-only Semaev $f_4$ hits vs. 17 true collisions, with all 265 reported false positives failing the oriented determinant test; note that unrestricted determinant evaluation without distinctness filters also produces 224 degenerate zeroes where two rows coincide.)
     - **Universal triangle-curvature / chord-slope identity:** For nonsingular affine points with pairwise distinct $x_1, x_2, x_3$, $x_1 \neq x_H$, and balancing sum $P_1 + P_2 + P_3 = P_H$ (`paul_triangle_curvature_slope_identity`),
       $$\Delta(P_1, P_2, P_3) \cdot \big(\lambda(P_1, -P_H) + \lambda(P_2, P_3)\big) = V(x_1, x_2, x_3) := (x_2 - x_1)(x_3 - x_1)(x_3 - x_2).$$
     - **Exact line curvature quadratic & hook-membership rigidity:** On $x(kG) = c k + d$ with fixed hook $H$ ($X_H = c H + 3d$), Paul's normalized curvature $\alpha = \Delta / V$ satisfies $(2 x_1 + x_H - X_H)\alpha^2 - 2\lambda(P_1, -P_H)\alpha + 1 = 0$ (`paul_parabola_curvature_quadratic`), and under $\mathrm{char}\,K \neq 2$ and explicit pairwise distinctness with $x_i \neq x_H, u_1 \neq x_H$, `paul_curvature_injective_on_hook` proves $u_1 \in \{x_1, x_2, x_3\}$ (giving unordered-set injectivity on balancing triples at hook $H$ by applying the lemma to each of $u_1, u_2, u_3$)!

3. **Three Sharp Rim Walls (Lean-Verified Core + Empirical Context Distinguished):**
   - **`[WALL 1]` Disjoint Triple-Echo Witness ($p = 433, n = 397, G = (1, 21)$):** Lean (`wall1_disjoint_triple_echo_433`) verifies that on $x(kG) = 331 k + 427$, lower-half $S = \{15, 26, 119, 129, 139, 140\}$ contains disjoint triples $(15, 129, 140)$ and $(26, 119, 139)$ summing to $284$, with $E_3(S) = 1512$, $E(S, S+S) = 350$, non-collinear $\Delta = 403, 389$, `parabolaDet4 = 0`, and distinct curvatures $\alpha = 303 \neq 314$. *(Empirical check in `eraser1` separately confirms the decomposition $996 + 444 + 72 = 1512$ and $\sum_a J_a = 350$.)* **Kills absolute exclusion claims.**
   - **`[WALL 2]` Combinatorial Sidon / Singer Wall:** Lean (`sidon_dense_e3_wall`, `wall2_singer_q7_sidon_witness`) proves $M^6 \le 3 L \cdot E_3(S)$ for any $S \subseteq \{1, \dots, L\}$ and certifies the finite Singer witness for $q = 7$ ($L = 57, M = 8$) with strict Sidon unordered distinct-pair cap $\le 1$ and positive-difference cap $\le 1$, yet $E_3 = 3326 > \frac{4}{5} M^4$. *(Classical Singer difference sets give a dense infinite family with $M = q + 1 \approx \sqrt{L}$; empirical checks in `eraser2` separately observe $\mu_{\mathrm{out}} = 4$ at $q = 7$ and $E_3/M^4 \approx 0.66, \mu_{\mathrm{out}}/M \approx 0.50$ at $q = 23, M = 24$.)* **Together with classical dense Singer sets, this seals any purely additive-combinatorial argument using only pair/difference multiplicity bounds.**
   - **`[WALL 3]` Cyclic-Subgroup / Full-Curve Wall in $\mathbb{F}_p \times E(\mathbb{F}_p)$:** For any prime $p \ge 5$ and odd-order point $G$ of order $n \ge 3$, Lean (`wall3_full_curve_e3_wall`) proves that the cyclic-subgroup graph $C = \{(x(kG), kG) : 1 \le k < n\}$ ($|C| = n - 1$; the full curve graph when $G$ generates $E(\mathbb{F}_p)$) satisfies BOTH $r_{C+C}(u, Q) \le 5$ ordered AND $|(C + d_1) \cap (C + d_2)| \le 4$, yet unconditionally obeys $(n - 1)^6 \le p \cdot n \cdot E_3(C)$. Whenever $n \asymp p$ (e.g., prime-order curves), this forces $E_3(C) \gtrsim |C|^4$ *(empirical checks give $E_3(C)/M^4 \in [0.81, 0.9108]$ on $p = 43, 79, 97$, attaining $0.9108$ at $p = 79$, and $J_a(C)/M^3 \approx 0.15$)*. **Kills any curve-incidence argument in $\mathbb{F}_p \times E(\mathbb{F}_p)$ that does not use the small-set regime $M \ll p^{1 - \delta}$ or the 1D line structure.**

4. **The Sharpest Remaining Fence (Exact Linearization Diagnosis):**
   - Although Paul's $(x, y)$-orientation drops the $4 \times 4$ parabola equation down to `d_lin = 4` ($\mathbb{P}^3$ for $(P_1, P_2, P_3)$ vs. $-P_H$), `d_lin = 3` ($\mathbb{P}^2$ when $P_1$ is fixed), and `d_lin = 6` ($\mathrm{Gr}(2,4)$ for $(P_1, P_2)$ vs. $(P_3, -P_H)$), those three pairings have unbalanced/sparse cardinalities ($M^3$ planes with 1 incidence each, or $M^2$ lines with $\le 2$ incidences per point) and sit strictly below Rudnev / Szemerédi–Trotter thresholds.
   - In the **balanced $M^2 \times M^2 \to M^3$ translate regime** ($J_a$ and $\sum_{d \notin A} \mu(d) N_d$), Paul's $(x, y)$-orientation improves $x$-only Semaev from `d_lin = 9` ($K_{2, 17}$-free) down to **`d_lin = 7` ($K_{2, 5}$-free)** — even after restricting to the 1D subgroup slice $H_c = \{(c k, k G)\}$! Because `d_lin = 7 > 4`, Rudnev's $\mathbb{P}^3$ point-plane theorem still cannot fire directly.
   - Furthermore, Cauchy–Schwarz on $\sum_{d \notin A} \mu(d) N_d$ using only the $K_{2, 5}$-free cap $|(C + d_1) \cap (C + d_2)| \le 4$ yields $E(A, T) \le I \le \sqrt{E(A, T)} \cdot \sqrt{4 |T|^2 + \sum N_d}$, closing cleanly right back at the exact $M^4$ ceiling!
   - **Real Fence:** Beat $O(N^{3/2})$ to $O(N^{3/2 - \delta})$ for the **oriented 2-parameter curve-translate family** $C + d$ (`d_lin = 7`, $K_{2, 5}$-free) in $\mathbb{F}_p \times E(\mathbb{F}_p)$ in the small-set regime $N = |T| \approx p$ (ambient size $p^2 \approx N^2$), OR directly prove $\mu_{\mathrm{out}} = \max_{d \notin A} |(A + A) \cap (A + d)| \ll M^{1 - 2\varepsilon}$ using the elliptic curve group law on $x(kG) = c k + d$.

---

## 1. Mathematical Proofs of `[ADVANCE 1]` (Master Pipeline & Translate Anatomy)

### 1.1 Exact Cauchy Lower Bound
Let $S \subseteq \{1, \dots, \lfloor (n-1)/2 \rfloor\}$ have size $M = |S|$. Every ordered triple $(k_1, k_2, k_3) \in S^3$ has integer sum
$$3 \le k_1 + k_2 + k_3 \le 3 \lfloor (n - 1)/2 \rfloor,$$
an interval $I$ of length $|I| = 3 \lfloor (n-1)/2 \rfloor - 2 \le \frac{3n}{2}$. Since $\sum_{H \in I} r_3(S, H) = M^3$ and $\sum_{H \in I} r_3(S, H)^2 = E_3(S)$, Cauchy–Schwarz yields
$$M^6 = \left(\sum_{H \in I} r_3(S, H)\right)^2 \le |I| \cdot E_3(S) \implies 2 M^6 \le 3 n \cdot E_3(S)$$
(Lean: `e3_cauchy_lower_bound`).

### 1.2 Pair-Sum Cap $\le 5$ and Translate-Incidence Reduction
On a lower-half line $x(k G) = c k + d$ ($c \neq 0$, $n \le p$), `elliptic_almost_sidon_sum_rep_le_two` bounds unordered distinct pairs $k_1 < k_2$ summing to $s$ by $\le 2$. Splitting ordered pairs $(k_1, k_2) \in S^2$ with $k_1 + k_2 = s$ into $k_1 < k_2$ ($\le 2$), $k_1 = k_2$ ($\le 1$), and $k_1 > k_2$ ($\le 2$) yields $r_{S+S}^{\mathrm{ord}}(s) \le 5$ (`elliptic_almost_sidon_ordered_sum_rep_le_five`).

For every 6-tuple $(k_1, k_2, k_3, k_4, k_5, k_6) \in S^6$ with $k_1 + k_2 + k_3 = k_4 + k_5 + k_6$, putting $s = k_2 + k_3 \in T_{\mathbb{N}} = S + S$ and $t = k_5 + k_6 \in T_{\mathbb{N}}$ yields an additive quadruple $k_1 + s = k_4 + t$ whose fiber has size at most $5 \times 5 = 25$. Hence
$$E_3(S) \le 25 \cdot E(S, S + S) \qquad (\text{Lean: } \texttt{e3\_le\_25\_mul\_E\_ST}).$$
Embedding $k \mapsto (x(kG), kG) = (c k + d, k G)$ on $S$ and $s \mapsto (c s + 2 d, s G)$ on $S + S$ into $\mathbb{F}_p \times E(\mathbb{F}_p)$ is injective on both $S$ and $S + S$ (because $1 \le s < n$ has no wraparound modulo $n$, and $a_1 + s_{\mathrm{grp}} = (c(k_1 + s) + 3d, (k_1 + s)G)$), sending every $k_1 + s = k_4 + t$ to $a_1 + s_{\mathrm{grp}} - t_{\mathrm{grp}} = a_4 \in A \subseteq C$, yielding
$$E_3(S) \le 25 \sum_{a \in A} J_a \qquad (\text{Lean: } \texttt{e3\_le\_25\_mul\_sum\_J\_a}).$$

### 1.3 Unconditional $K_{2, 5}$-Free Curve-Translate Cap and In-$A$ Elimination
Suppose $z \in (C + d_1) \cap (C + d_2)$ for $d_1 \neq d_2$ in $\mathbb{F}_p \times E(\mathbb{F}_p)$. Writing $z - d_1 = (x(P), P)$ and $z - d_2 = (x(Q), Q)$ gives $Q = P + R$ and $x(P + R) = x(P) + \gamma$ where $(\gamma, R) = d_1 - d_2 \neq (0, \mathcal{O})$. If $R = \mathcal{O}$, then $\gamma = 0$, impossible. Otherwise $R = s G$ ($1 \le s < n$), and Semaev's degree-$\le 4$ polynomial `shiftAddSemaevPoly` (unconditionally nonzero for $p \ge 5$ and odd $n$ by even-vs-odd degree parity of $H^2 = 4 y_R^2 g(X)$) bounds the number of solutions by **at most $4$** (`curve_translate_inter_le_four`).

Consequently, for any sets $A, T \subseteq \mathbb{F}_p \times E(\mathbb{F}_p)$ with $|T| \le M^2$ ($M = |A|$), setting $N_d = |T \cap (C + d)|$ and $S_N = \sum_{d \in A} N_d$, double-counting by $s \in T$ gives
$$S_N^2 \le |T| \sum_{s \in T} \deg_A(s)^2 = |T|\left(S_N + \sum_{d_1 \neq d_2 \in A} |T \cap (C + d_1) \cap (C + d_2)|\right) \le |T|(S_N + 4 M^2).$$
If $S_N > 3 M^2$, then $S_N^2 > 3 M^2 S_N = M^2 S_N + 2 M^2 S_N > M^2 S_N + 6 M^4 \ge |T|(S_N + 4 M^2)$, a contradiction. Hence $S_N \le 3 M^2$ and
$$\sum_{d \in A} M \cdot |T \cap (C + d)| \le 3 M^3 \qquad (\text{Lean: } \texttt{sum\_J\_inA\_le\_three\_mul\_cube}).$$
Similarly, splitting $E(S, T) = \sum_{\delta} \mu(\delta)^2$ into $\delta \in S$ (where $|S| = M$ translates each have $\mu(\delta) \le M$, total $\le M^3$) and $\delta \notin S$ (where $\mu(\delta) \le \mu_{\mathrm{out}}$ and $\sum_{\delta} \mu(\delta) = M |T|$) yields
$$E_3(S) \le 25\big(M^3 + \mu_{\mathrm{out}} \cdot M |T|\big) \le 25\big(M^3 + \mu_{\mathrm{out}} M^3\big) \qquad (\text{Lean: } \texttt{e3\_le\_25\_mul\_cube\_plus\_mu\_out}).$$

### 1.4 Conditional Pipeline to Sub-$\sqrt{n}$ Lines and Super-$\sqrt{n}$ Banks
If $E_3(S)^q \le C \cdot M^{4q - r}$ ($q \ge 1, r \le 4q$), raising $M^6 \le 3 n \cdot E_3(S)$ to the $q$-th power gives $M^{6q} \le (3 n)^q C M^{4q - r}$, so cancelling $M^{4q - r}$ yields $M^{2q + r} \le (3 n)^q C$ (`conditional_e3_saving_line_cap`). For an affine bank of $B$ branches covering the lower half $\{1, \dots, (n-1)/2\}$, every constant branch ($c_j = 0$) hits at most $1$ lower-half scalar (since $x(kG) = x(k'G) \implies k = k'$ or $k + k' = n$), so every branch satisfies $M_j^{2q + r} \le (3n)^q C$ (for $C \ge 1, n \ge 3$), forcing
$$\left\lfloor \frac{n - 1}{2} \right\rfloor^{2q + r} \le (3 n)^q C \cdot B^{2q + r} \qquad (\text{Lean: } \texttt{conditional\_e3\_saving\_affine\_bank\_floor}).$$

---

## 2. Mathematical Proofs of `[ADVANCE 2]` (Paul's Triangle-Flip & Oriented Parabola Geometry)

### 2.1 3-Point Collinearity & Orientation Flips
Over any field $K$, define $\Delta(P_1, P_2, P_3) = (x_2 - x_1)(y_3 - y_1) - (x_3 - x_1)(y_2 - y_1) = \det \begin{pmatrix} 1 & x_1 & y_1 \\ 1 & x_2 & y_2 \\ 1 & x_3 & y_3 \end{pmatrix}$ (`triDet_eq_det3`).
- Negating all three points flips the sign: $\Delta(-P_1, -P_2, -P_3) = -\Delta(P_1, P_2, P_3)$ (`triDet_neg_all`).
- Flipping $P_1 \mapsto -P_1$ shifts $\Delta$ by $+2(x_2 - x_3) y_1$ (`triDet_flip_one`), strictly nonzero whenever $\mathrm{char}\,K \neq 2$, $x_2 \neq x_3$, $y_1 \neq 0$ (`triDet_flip_one_ne`).
- For affine points $P_1, P_2, P_3$ on $y^2 = x^3 + a x + b$ with pairwise distinct $x$-coordinates, $\Delta(P_1, P_2, P_3) = 0 \iff P_1 + P_2 + P_3 = \mathcal{O}$ (`triDet_eq_zero_iff_add_eq_zero`).

### 2.2 4-Point Oriented Parabola Determinant & Universal Curvature Identity
Let $V(x_1, x_2, x_3) = (x_2 - x_1)(x_3 - x_1)(x_3 - x_2)$. For pairwise distinct $x_1, x_2, x_3$, let $y = \alpha x^2 + \beta x + \gamma$ be the unique quadratic interpolating $(x_1, y_1), (x_2, y_2), (x_3, y_3)$, where $\alpha = \Delta(P_1, P_2, P_3) / V(x_1, x_2, x_3)$. Expanding along column 4 gives the exact identity
$$\operatorname{parabolaDet4}(P_1, P_2, P_3, P_4) = V(x_1, x_2, x_3) \cdot \big(y_4 - (\alpha x_4^2 + \beta x_4 + \gamma)\big) \qquad (\texttt{parabolaDet4\_eq\_vand3\_mul\_sub}).$$

To prove $\operatorname{parabolaDet4}(P_1, P_2, P_3, -P_H) = 0 \iff P_1 + P_2 + P_3 = P_H$ uniformly over **every** field $K$ for nonsingular affine points with all four $x$-coordinates pairwise distinct (handling intermediate collisions such as $P_2 + P_3 = P_1$; the forward interpolation lemma also handles $P_H = -P_1$, whereas the equivalence excludes $x_H = x_1$ since two identical rows make the determinant vanish automatically):
- Let $Q = P_2 + P_3 = (x_Q, y_Q)$ via chord slope $\ell_B = (y_2 - y_3)/(x_2 - x_3)$, and let $\ell_A$ be the chord/tangent slope computing $P_1 + Q = P_H$.
- The unified polynomial
  $$F(x, y) := (x^2 + x x_Q + x_Q^2 + a) - (\ell_A + \ell_B) y + (\ell_B - \ell_A) y_Q + \ell_A \ell_B (x - x_Q)$$
  satisfies $(x - x_Q) F(x, y) = \big(y - y_Q - \ell_A(x - x_Q)\big)\big(y + y_Q - \ell_B(x - x_Q)\big)$ on $E$, vanishes at ALL four points $P_1, P_2, P_3, -P_H$ (even when $x_i = x_Q$, where the corresponding line becomes tangent to $E$!), and has $\ell_A + \ell_B \neq 0$ (otherwise $F$ would be a monic quadratic in $x$ with 3 distinct roots $x_1, x_2, x_3$).
- Dividing by $\ell_A + \ell_B$ yields the exact parabola $y = \alpha x^2 + \beta x + \gamma$ with $\alpha = (\ell_A + \ell_B)^{-1} \neq 0$ and the exact Vieta relation $\alpha^2 (x_1 + x_2 + x_3 + x_H) + 2 \alpha \beta = 1$ (`exists_parabola_of_sum_eq`).
- Conversely, if $\operatorname{parabolaDet4}(P_1, P_2, P_3, -P_H) = 0$, then Euler–Lagrange Vieta (`quartic_vieta_sum_four_roots`) on $(\alpha x^2 + \beta x + \gamma)^2 - (x^3 + ax + b)$ forces $\alpha^2 (x_1 + x_2 + x_3 + x_H) + 2 \alpha \beta = 1$, hence $\alpha \neq 0$, hence $P_H' := P_1 + P_2 + P_3 \neq \mathcal{O}$; uniqueness of the parabola through $P_1, P_2, P_3$ then forces $x_H' = x_H$ and $y_H' = y_H$ (`parabolaDet4_eq_zero_iff_sum_eq`).
- Adding the two secant slopes on the parabola gives
  $$\lambda(P_1, -P_H) + \lambda(P_2, P_3) = \alpha(x_1 + x_2 + x_3 + x_H) + 2\beta = \frac{1}{\alpha},$$
  proving $\Delta(P_1, P_2, P_3)\big(\lambda(P_1, -P_H) + \lambda(P_2, P_3)\big) = V(x_1, x_2, x_3)$ (`paul_triangle_curvature_slope_identity`), the line curvature quadratic $(2 x_1 + x_H - X_H)\alpha^2 - 2\lambda(P_1, -P_H)\alpha + 1 = 0$ (`paul_parabola_curvature_quadratic`), and strict hook-injectivity of $\alpha$ (`paul_curvature_injective_on_hook`)!

---

## 3. Empirical Evidence Across Prime Curves $p \in [43, 2500]$

Running [eraser2_translates_and_walls.py](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track7_three_bead_echoes/eraser2_translates_and_walls.py) across the **18** sampled prime-order curves $y^2 = x^3 + 7$ with $43 \le p < 2500$, $n \ge 31$, $n \le p$ (one generator per curve, scanning maximum-hit lines only — 82 lines total; note that the smaller curve $p = 13, n = 7$ is outside this sample) shows:

| Max line size $M$ | Curves / max-hit lines | Max $E_3 / M^4$ | Max $E_3^{\mathrm{nt}} / M^4$ | Max $\mu_{\mathrm{out}}$ | Max $\mu_{\mathrm{out}}/M$ | Max $J_{\mathrm{in}} / M^3$ | Max $J_{\mathrm{out}} / M^3$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 3 | 10 | 1.2222 | 0.0741 | 2 | 0.667 | 1.111 | 0.741 |
| 4 | 10 | 1.5625 | 0.5625 | 2 | 0.500 | 1.062 | 0.562 |
| 5 | 23 | 1.0640 | 0.1920 | 3 | 0.600 | 1.040 | 0.592 |
| 6 | 21 | 0.9444 | 0.1759 | 3 | 0.500 | 1.000 | 0.574 |
| 7 | 17 | 0.7076 | 0.0225 | 2 | 0.286 | 1.020 | 0.507 |
| 9 (`p = 1831`) | 1 | **0.5693** | **0.0082** | **2** | **0.222** | **1.000** | **0.486** |

On actual elliptic curve lines, $E_3(S)$ is overwhelmingly dominated by the trivial diagonal $6 M^3 - 9 M^2 + 4 M$ ($98.6\%$ of $E_3$ at $M = 9$!), $E_3 / M^4$ decays as $\approx 6 / M$, average $J_a \approx 1.5 M^2 \ll M^3$, and $\mu_{\mathrm{out}} \le 3$ across every maximal line tested.

Contrast this sharply with the **two Walls** that still maintain $E_3 \asymp M^4$:
- **Singer strict-Sidon sets (`[WALL 2]`):** At $q = 23$ ($N = 553$, $M = 24$), $r_{S+S} \le 1$, $r_{S-S} \le 1$, yet $E_3 / M^4 = 0.6596$, $\mu_{\mathrm{out}} / M = 0.500$, and $r_{3, \max} / M = 1.250$.
- **Full curve $A = C \subset \mathbb{F}_p \times E(\mathbb{F}_p)$ (`[WALL 3]`):** At $p = 97$ ($n = 79$, $M = 78$), $r_{C+C}^{\mathrm{unord}} \le 2$, $|(C + d_1) \cap (C + d_2)| \le 4$, yet $E_3(C) / M^4 = 0.8724$ and $J_a(C) / M^3 = 0.1444$.

---

## 4. Exact Linearization Dimensions & Why the Fence Survives

From [eraser1_e3_and_triangles.py](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track7_three_bead_echoes/eraser1_e3_and_triangles.py) (exact ranks over $\mathbb{F}_{43}$):

| Formulation | Left vs. Right Pairing | Exact `d_lin` | Cardinality Balance | Verdict |
|---|---|---:|---|---|
| 1-fixed $P_1$ slope-plane det | $(P_2, P_3)$ vs. $(-P_H)$ | **3** ($\mathbb{P}^2$) | $M^2$ lines vs. $M^2$ pts, $\le 2$ lines/pt | Too sparse for Szemerédi–Trotter |
| $4 \times 4$ oriented parabola det | $(P_1, P_2, P_3)$ vs. $(-P_H)$ | **4** ($\mathbb{P}^3$) | $M^3$ planes vs. $M^2$ pts, $1$ pt/plane | Too sparse for Rudnev $\mathbb{P}^3$ |
| $4 \times 4$ Plücker Laplace split | $(P_1, P_2)$ vs. $(P_3, -P_H)$ | **6** ($\mathrm{Gr}(2,4)$) | $M^2$ lines vs. $M^3$ lines, $I = M^3$ | Trivial regime + $> 4$ |
| **Oriented $(x,y)$ translate chord** | $s = (u, Q)$ vs. $d = (\gamma, W)$ | **7** ($\mathbb{P}^6$) | **$M^2$ vs. $M^2$, $I \asymp M^3$** | **Balanced, $K_{2, 5}$-free, still $> 4$!** |
| Same chord restricted to 1D $H_c$ | $(ck, kG)$ vs. $(cm, mG)$ | **7** ($\mathbb{P}^6$) | **$M^2$ vs. $M^2$, $I \asymp M^3$** | **No rank drop on $H_c$!** |
| $x$-only Semaev $f_3$ | $(u, x_Q)$ vs. $(\gamma, x_W)$ | **9** ($\mathbb{P}^8$) | $M^2$ vs. $M^2$, $I \asymp M^3$ | Worse ($K_{2, 17}$-free, 16.6$\times$ echo noise) |

**The Sharpest Open Fence:** Any proof of $E_3(S) \ll M^{4 - 2\varepsilon}$ must simultaneously:
1. Avoid pure pair/difference combinatorics (`[WALL 2]`),
2. Exploit the small-set regime $M \ll p^{1 - \delta}$ or the 1D line constraint $A \subset L_{c, d}$ (`[WALL 3]`),
3. Surpass the `d_lin = 7` / $K_{2, 5}$-free incidence ceiling (either via finite-field incidence geometry beyond Rudnev's $\mathbb{P}^3$ ceiling for the oriented curve-translate family $C + d$, or via an intrinsic elliptic curve argument bounding $\mu_{\mathrm{out}} = \max_{d \notin A} |(A + A) \cap (A + d)| \ll M^{1 - 2\varepsilon}$).
