# Track 18 Proof Draft: Elementary Zero-Étale-Cohomology Proof of Sharp Weil Exponential-Sum Bounds on Smooth Elliptic Curves & `secp256k1`

This proof draft documents the verified, zero-`sorry` Lean 4 formalization in [`RhoFloor/Frontier/Track18.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track18.lean), noting explicitly where auxiliary classical remarks exceed the formalized inequalities.

---

## Setup & Notation

Let $p \ge 5$ be a prime, $F = \mathbb{F}_p = \mathrm{ZMod}\, p$, and $E : y^2 = H(x) = x^3 + ax + b$ a smooth short Weierstrass elliptic curve over $F$ with discriminant $\Delta = -16(4a^3 + 27b^2) \ne 0$. Let $L = \overline{\mathbb{F}_p} = \mathrm{AlgebraicClosure}(\mathrm{ZMod}\, p)$ and $\iota : F \hookrightarrow L$ be the canonical embedding.

For any field $K$ and $a, b \in K$, let $A_K = \mathrm{EllipticCoordRing}\, K\, 1\, a\, b \cong K[x,y]/(y^2 - x^3 - ax - b)$ represented concretely as pairs $(f, g) \in K[X] \times K[X]$ with multiplication
$$(f_1, g_1)(f_2, g_2) = (f_1 f_2 + H g_1 g_2,\; f_1 g_2 + g_1 f_2),$$
norm $\mathrm{normPoly}(f, g) = f^2 - H g^2 \in K[X]$, and pole order $\deg_\infty(u) = \deg(\mathrm{normPoly}(u)) \in \mathbb{N} \cup \{-\infty\}$.

The canonical pole-order $K$-basis $\{e_n : n \ne 1\}$ of $A_K$ is:
$$e_0 = (1, 0), \qquad e_{2m} = (X^m, 0) \; (m \ge 1), \qquad e_{2m+3} = (0, X^m) \; (m \ge 0),$$
with $e_1 := 0$ and $\mathrm{coeffE}(u, 1) := 0$. Every $u \in A_K$ with $\deg_\infty(u) \le M$ expands uniquely as $u = \sum_{k \in [0, M] \setminus \{1\}} \mathrm{coeffE}(u, k)\, e_k$.

For $m \ge 1$ and $(\xi, \eta) \in F^2$, define the degree-$m$ exponential sum
$$S_m(\xi, \eta) = \sum_{(x, y) \in E_{\mathrm{aff}}(\mathbb{F}_{p^m})} \psi_p\!\left(\mathrm{Tr}_{\mathbb{F}_{p^m}/\mathbb{F}_p}(\xi x + \eta y)\right),$$
where $\psi_p(t) = \exp(2\pi i t / p)$ (`ZMod.stdAddChar`).

---

## Part 1: Elementary $A/(f)$ Matrix-Trace Theorem (Section 3 of `Track18.lean`)

### Lemma 1.1 (Short-Exact-Sequence Trace Additivity — `linearMap_trace_exact_seq`)
Let $0 \to U \xrightarrow{i} V \xrightarrow{\pi} W \to 0$ be an exact sequence of vector spaces over a field $K$ with $\dim_K U, \dim_K W < \infty$, and let $T_U, T_V, T_W$ be $K$-linear endomorphisms satisfying $T_V \circ i = i \circ T_U$ and $T_W \circ \pi = \pi \circ T_V$. Picking a basis $\{u_a\}$ of $U$, a basis $\{w_b\}$ of $W$, and a section $s(w_b) \in V$ gives a block-upper-triangular basis $\{i(u_a)\} \sqcup \{s(w_b)\}$ of $V$, whence
$$\mathrm{Tr}_K(T_V) = \mathrm{Tr}_K(T_U) + \mathrm{Tr}_K(T_W).$$

### Proposition 1.2 (Canonical Basis of $A_K/(f)$ & Principal-Product Additivity — `quotBasis`, `quotTrace_mul`)
Let $f \in A_K$ be monic of degree $D \ge 2$ (`IsMonicDeg f D`, i.e., $\deg_\infty f = D$ and $\mathrm{coeffE}(f, D) = 1$).
1. The image of $B_D = \{e_k : k \in I_D\}$, where $I_D = \{0, 2, 3, \dots, D-1, D+1\}$, is a $K$-basis of $A_K/(f)$ of cardinality $D$. (Since every nonzero multiple $f q$ has $\deg_\infty(f q) = D + \deg_\infty(q) \in \{D, D+2, D+3, \dots\} = (\mathbb{N} \setminus \{1\}) \setminus I_D$, the complement of $I_D$ inside the pole semigroup $\mathbb{N} \setminus \{1\}$.)
2. Define $\mathrm{quotTrace}(f, g) := \mathrm{Tr}_K(M_g \mid_{A_K/(f)})$ for $f \ne 0$, where $M_g(u) = g u \bmod (f)$.
3. For any $f_1, f_2 \in A_K \setminus \{0\}$, the sequence
   $$0 \longrightarrow A_K/(f_2) \xrightarrow{\;\cdot f_1\;} A_K/(f_1 f_2) \longrightarrow A_K/(f_1) \longrightarrow 0$$
   is exact and intertwines $M_g$, so by Lemma 1.1:
   $$\mathrm{quotTrace}(f_1 f_2, g) = \mathrm{quotTrace}(f_1, g) + \mathrm{quotTrace}(f_2, g).$$

### Theorem 1.3 (Universal $a,b$-Free Trace Formulas — `quotTrace_X`, `quotTrace_Y`)
Let $f \in A_K$ satisfy `IsMonicDeg f D` ($D \ge 2$), and write $c_k := \mathrm{coeffE}(f, k)$ (with $c_1 = 0$). Then **for all $D \ge 2$ and all $a, b \in K$ (with ZERO $a, b$ terms!)**:
$$\mathrm{quotTrace}(f, e_2) = -2 c_{D-2} + c_{D-1}^2,$$
$$\mathrm{quotTrace}(f, e_3) = \bigl(\text{if } D = 2 \text{ then } 0 \text{ else } -3 c_{D-3}\bigr) + 3 c_{D-2} c_{D-1} - c_{D-1}^3.$$

*Proof sketch.*
- **For $M_x = M_{e_2}$:** Multiplication by $e_2 = (X, 0)$ satisfies $\mathrm{coeffE}(e_2 u, m) = \mathrm{coeffE}(u, m-2)$ for all $m \ge 2$. Computing the diagonal entry $[e_k]$ of $e_2 e_k \bmod (f)$ for $k \in I_D$:
  - $k \in I_D$ with $k + 2 \in I_D$: $e_2 e_k = e_{k+2}$ has diagonal entry $0$.
  - $k = D - 2$ (exists iff $D \ge 4$, or $D = 2$ with $k = 0$): $e_2 e_{D-2} - f$ has $\deg_\infty < D$, giving diagonal entry $-c_{D-2}$.
  - $k = D - 1$ (if $D \ge 3$): $e_2 e_{D-1} = e_{D+1} \in B_D$, diagonal entry $0$.
  - $k = D + 1$: Form $u_0 := e_2 e_{D+1} - (e_3 - c_{D-1} e_2) f$ and then $r := u_0 - ([e_D]\, u_0)\, f$ (matching `Track18.lean:5315`). Since $\mathrm{coeffE}(e_3 f, m) = c_{m-3}$ for $m \ge \max(D, 3)$, $u_0$ already eliminates all basis indices $> D + 1$ and leaves $[e_{D+1}]\, u_0 = -c_{D-2} + c_{D-1}^2$, while subtracting $([e_D]\, u_0)\, f$ cancels the $e_D$ term without altering $[e_{D+1}]$, giving diagonal entry $-c_{D-2} + c_{D-1}^2$.
  - Summing gives $-2 c_{D-2} + c_{D-1}^2$ for all $D \ge 2$.
- **For $M_y = M_{e_3}$:** Multiplication by $e_3 = (0, 1)$ satisfies $\mathrm{coeffE}(e_3 u, m) = \mathrm{coeffE}(u, m-3)$ for all $m \ge \max(D, 3)$ whenever $\deg_\infty(u) \le D$ (`coeffE_eBasis3_mul_of_ge`) because the $a X$ and $b$ terms in $H(X) u_{\mathrm{snd}}$ shift degree by $-4$ and $-6$, so they only probe coefficients of $u$ at indices $m + 1 > D$ and $m + 3 > D$ (which are zero!). Reducing $e_3 e_k \bmod (f)$ for the at most three contributing basis elements $k \in \{D-3, D-1, D+1\}$ gives diagonal entries $-c_{D-3}$, $-c_{D-3} + c_{D-2} c_{D-1}$, and $-c_{D-3} + 2 c_{D-2} c_{D-1} - c_{D-1}^3$ (for $D \ge 3$, with $c_1 = 0$ handling $D = 4$; and $-c_1^3 = 0$ for $D = 2$). Summing yields the exact closed form. $\square$

---

## Part 2: Elementary Ideal Factorization & Point-Sum Trace Equivalence (Section 4A–4B of `Track18.lean`)

Let $W = (\mathrm{shortWeierstrass}\, a\, b).\mathrm{toAffine}$ over a field $K$. Define the canonical $K$-algebra isomorphism $\mathrm{toCoordRing} : A_K \xrightarrow{\sim} W.\mathrm{CoordinateRing}$ sending $(f, g) \mapsto f(X) + g(X) Y$. For every affine nonsingular point $P = (x_P, y_P) \in \mathrm{AffPt}(a, b)$, let $\mathfrak{m}_P = \langle X - x_P, Y - y_P \rangle$ (`ptIdeal P`, maximal in $W.\mathrm{CoordinateRing}$ via `quotientXYIdealEquiv`). For an effective affine divisor $D : \mathrm{Multiset}(\mathrm{AffPt}(a, b))$, define $I(D) = \prod_{P \in D} \mathfrak{m}_P$ (`divIdeal D`) and $\mathrm{divSum}(D) = \sum_{P \in D} P \in E(K)$.

### Theorem 2.1 (Unique Ideal Factorization — `AffPt.divIdeal_injective`)
$I(D_1) = I(D_2) \implies D_1 = D_2$.

*Proof.* Induction on $|D_1|$: if $P \in D_1$, then $I(D_2) = I(D_1) \subseteq \mathfrak{m}_P$; primality and maximality of the $\mathfrak{m}_Q$ force $P \in D_2$. Multiplying both sides by $\mathfrak{m}_{-P}$ produces the principal ideal $\mathfrak{m}_{-P} \mathfrak{m}_P = (X - x_P)$ (`XYIdeal_neg_mul`), which cancels in the integral domain $W.\mathrm{CoordinateRing}$. $\square$

### Theorem 2.2 (Forward Construction & Point-Sum Trace Equivalence — `AffPt.exists_monic_of_divSum_eq_zero`)
For every effective affine divisor $D$ over any field $K$ with $\mathrm{divSum}(D) = O$, there exists a monic $f \in A_K$ of $\deg_\infty f = |D|$ such that $(f) = I(D)$ and
$$\mathrm{quotTrace}(f, e_2) = \sum_{P \in D} P.x, \qquad \mathrm{quotTrace}(f, e_3) = \sum_{P \in D} P.y.$$

*Proof.* Strong induction on $|D|$:
- $|D| = 0$: $f = 1$, traces $0$.
- $|D| = 1$: impossible since $P \ne O$.
- $|D| = 2$: $D = \{P, -P\}$, take $f = X - x_P$; by Theorem 1.3, $\mathrm{Tr}_x = 2 x_P = P.x + (-P).x$ and $\mathrm{Tr}_y = 0 = P.y + (-P).y$.
- $|D| \ge 3$: pick $P, Q \in D$, writing $D = P + Q + S'$.
  - If $P + Q = O$, then $Q = -P$ and $\mathrm{divSum}(S') = O$; multiply the IH generator $f'$ for $S'$ by $X - x_P$ and apply `quotTrace_mul`.
  - If $P + Q = R \ne O$, then $\mathrm{divSum}(R + S') = O$ has size $|D| - 1$; by IH, $I(R + S') = (f'')$ with the right degree and traces. Mathlib's `Point.toClass_eq_zero` gives a nonzero principal generator $f_0$ of $I(D)$, and `XYIdeal_mul_XYIdeal` gives $(X - x_R) I(P + Q) = (Y - L_{P,Q}(X)) \mathfrak{m}_R$, hence
    $$\bigl((X - x_R) f_0\bigr) = \bigl((Y - L_{P,Q}(X)) f''\bigr).$$
    Applying `quotTrace_mul` and Theorem 1.3 to $X - x_R$ (traces $(2 x_R, 0)$) and $Y - \ell X - \mu$ (traces $(\ell^2, \ell^3 + 3\mu)$) transfers both $\deg_\infty f_0 = |D|$ and exact point-sum traces to $f_0$, then normalizing the leading coefficient to $1$ finishes the step. $\square$

### Theorem 2.3 (Surjective Principal-Ideal Factorization over Algebraically Closed $L$ — `AffPt.exists_divIdeal_eq_span`)
Let $L$ be algebraically closed with $2 \ne 0$ and $\Delta \ne 0$. For every nonzero $f \in A_L$, there exists $D : \mathrm{Multiset}(\mathrm{AffPt}_L)$ with $(f) = I(D)$, $\deg_\infty f = |D|$, and $\mathrm{divSum}(D) = O$.

*Proof.* Strong induction on $n$ for pairs $(Q, h)$ with $\deg_\infty h = n + 1$ and $h \in \mathfrak{m}_Q$, producing $D'$ of size $n$ with $(h) = \mathfrak{m}_Q I(D')$:
- $n = 0$: impossible since $\deg_\infty h \ne 1$.
- $n = 1$: $\deg_\infty h = 2$ forces $h = c(X - x_Q)$, so $(h) = \mathfrak{m}_Q \mathfrak{m}_{-Q}$.
- $n \ge 2$: $(X - x_Q) \mid \mathrm{normPoly}(h)$ with quotient $r$ of degree $n \ge 2$; pick a root $x_1 \in L$ of $r$.
  - If $x_1 \ne x_Q$: pick $P$ with $P.x = x_1$, $h \in \mathfrak{m}_P$. Then $\mathfrak{m}_P, \mathfrak{m}_Q$ are comaximal ($x_Q - x_P \ne 0$), so $h \in \mathfrak{m}_P \mathfrak{m}_Q$. Using `XYIdeal_mul_XYIdeal`, $(X - x_R) h = (Y - L_{P,Q}) h'$ with $R = P + Q$, $h' \in \mathfrak{m}_R$, and $\deg_\infty h' = n$, descending by IH!
  - If $x_1 = x_Q$: then $(X - x_Q)^2 \mid \mathrm{normPoly}(h)$.
    - If $y_Q = 0$ (smooth 2-torsion): $H(x_Q) = 0$ and smoothness gives $H'(x_Q) = 3 x_Q^2 + a \ne 0$, forcing $(X - x_Q) \mid h_{\mathrm{fst}}$ and $(X - x_Q) \mid h_{\mathrm{snd}}$, so $h = (X - x_Q) h'$ with $\deg_\infty h' = n - 1$, descending by IH.
    - If $y_Q \ne 0$ and $h(-Q) = 0$: since $2 y_Q \ne 0$, $(X - x_Q)$ divides both $h_{\mathrm{fst}}$ and $h_{\mathrm{snd}}$, descending by $h = (X - x_Q) h'$.
    - If $y_Q \ne 0$ and $h(-Q) \ne 0$: let $L(X) = y_Q + \ell(X - x_Q)$ with $\ell = (3 x_Q^2 + a)/(2 y_Q)$. The pure polynomial identities
      $$2 y_Q (Y - L(X)) = (X + 2 x_Q)(X - x_Q)^2 - (Y - y_Q)^2 \in \mathfrak{m}_Q^2,$$
      $$H(X) - L(X)^2 = (X - x_Q)^2(X + 2 x_Q - \ell^2)$$
      show $(X - x_Q)^2 \mid (h_{\mathrm{fst}} + h_{\mathrm{snd}} L(X))$, hence $h \in \mathfrak{m}_Q^2$ (`mem_ptIdeal_sq_of_sq_dvd_normPoly`, zero derivatives!), and the tangent line at $Q$ with $R = 2Q \ne O$ descends to $\deg_\infty h' = n$ by IH.
Finally, `Point.toClass_eq_zero` yields $\mathrm{divSum}(D) = O$. $\square$

---

## Part 3: Frobenius Descent, Exact Bijection, & Vanishing $c_d = 0$ (Section 4C of `Track18.lean`)

Let $\mathrm{Frob} : L \xrightarrow{\sim} L$ ($z \mapsto z^p$) act on $\mathrm{AffPt}_L$, $A_L$, and $W_L.\mathrm{CoordinateRing}$.
- **Frobenius Descent (`frob_descent_monic`):** For monic $f \in A_L$ of degree $D$ with $(f) = I(M)$, $\mathrm{Frob}(M) = M \iff I(\mathrm{Frob}(M)) = I(M) \iff (\mathrm{Frob}(f)) = (f) \iff \mathrm{Frob}(f) = f \iff f \in A_F$ (uniqueness of monic generator `eq_of_isMonicDeg_of_span_eq`).
- **Exact Bijection (`divEquivParam`):** For every $d \ge 1$, the set $\mathrm{FrobInvDiv}(d)$ of Frobenius-invariant effective affine divisors $D$ of degree $d$ is in explicit bijection with
  $$\mathrm{MonicDeg}(a, b, d) \;\sqcup\; \bigsqcup_{Q \in E_{\mathrm{aff}}(F)} \mathrm{MonicDegVanish}(a, b, d+1, -Q)$$
  via $D \mapsto f_0$ when $\mathrm{divSum}(D) = O$ (necessarily $d \ge 2$), and $D \mapsto (Q, f_0)$ where $(f_0) = I((-Q) + D)$ when $\mathrm{divSum}(D) = Q \in E_{\mathrm{aff}}(F)$.
- **Coordinate-Sum Preservation (`divCoordSum_eq_paramSum`):** By Theorem 2.2,
  $$\sum_{P \in D} P.x = \begin{cases} \mathrm{Tr}_x(f_0) & Q = O, \\ \mathrm{Tr}_x(f_0) - Q.x & Q \in E_{\mathrm{aff}}(F), \end{cases} \qquad \sum_{P \in D} P.y = \begin{cases} \mathrm{Tr}_y(f_0) & Q = O, \\ \mathrm{Tr}_y(f_0) + Q.y & Q \in E_{\mathrm{aff}}(F). \end{cases}$$

Define the degree-$d$ divisor character sum $c_d := \sum_{D \in \mathrm{FrobInvDiv}(d)} \psi_p\!\left(\xi \sum_{P \in D} P.x + \eta \sum_{P \in D} P.y\right)$ (`divCharSum`), with $c_0 = 1$.

### Theorem 3.1 (Complete Fence 1 Vanishing — `divCharSum_eq_zero_of_eta_ne_zero`, `divCharSum_eq_zero_of_eta_eq_zero`)
For every prime $p \ge 5$ and smooth $E / \mathbb{F}_p$:
1. If $\eta \ne 0$, then $c_d = 0$ for **all $d \ge 5$**.
2. If $\eta = 0$ and $\xi \ne 0$, then $c_d = 0$ for **all $d \ge 4$**.

*Proof.* Using `divEquivParam` and Theorem 1.3, apply bijective linear shifts over $t \in \mathbb{F}_p$ (`sum_stdAddChar_shift_eq_zero`):
- $\eta \ne 0, d \ge 5$:
  - On $\mathrm{MonicDeg}(d)$: $f \mapsto f + t e_{d-3}$ ($d - 3 \ge 2$) shifts $\mathrm{Tr}_x$ by $0$ and $\mathrm{Tr}_y$ by $-3t$, so the character phase shifts by $-3\eta t$ ($-3\eta \ne 0$).
  - On $\mathrm{MonicDegVanish}(d+1, -Q)$: $f \mapsto f + t(e_{d-2} - e_{d-2}(-Q))$ ($d - 2 \ge 3$) preserves vanishing at $-Q$, leaves $c_d, c_{d-1}$ unchanged, and shifts $c_{d-2}$ by $+t$, shifting the phase by $-3\eta t$.
- $\eta = 0, \xi \ne 0, d \ge 4$:
  - On $\mathrm{MonicDeg}(d)$: $f \mapsto f + t e_{d-2}$ ($d - 2 \ge 2$) shifts $\mathrm{Tr}_x$ by $-2t$, shifting the phase by $-2\xi t$ ($-2\xi \ne 0$).
  - On $\mathrm{MonicDegVanish}(d+1, -Q)$: $f \mapsto f + t(e_{d-1} - e_{d-1}(-Q))$ ($d - 1 \ge 3$) shifts the phase by $-2\xi t$.
In every branch, averaging over $t \in \mathbb{F}_p$ annihilates the sum. $\square$

---

## Part 4: Finite Euler Product, Newton's Identities, & `L`-Polynomial Roots (Section 5 of `Track18.lean`)

1. **Fixed Subfields & Orbit Representation (`twistedEllipticSumSeq_eq_fixPt_sum`):**
   For every $m \ge 1$, $K_m = \{z \in L : z^{p^m} = z\}$ is a subfield of $L$ of exact cardinality $p^m$ (since $X^{p^m} - X$ has derivative $-1$, hence is separable and splits over $L$), isomorphic as a $\mathbb{F}_p$-algebra to $\mathrm{GaloisField}\, p\, m$ (`GaloisField.algEquivGaloisFieldOfFintype`). Smoothness identifies $E_{\mathrm{aff}}(K_m)$ with $\mathrm{FixPt}(m) = \{P \in \mathrm{AffPt}_L : \mathrm{Frob}^m(P) = P\}$, so
   $$S_m(\xi, \eta) = \sum_{P \in \mathrm{FixPt}(m)} \psi_p\!\left(\sum_{i=0}^{m-1} (\xi P.x + \eta P.y)^{p^i}\right).$$
2. **Closed Points & Finite Truncated Euler Product (`divCharSum_newton_rec`):**
   For any $N \ge 1$, let $\mathcal{P}_{\le N}$ (`placesLe`) be the finite set of Frobenius orbits $\mathfrak{p}$ of cardinality $\deg \mathfrak{p} \le N$, with character value $\chi(\mathfrak{p}) = \psi_p(\sum_{Q \in \mathfrak{p}} (\xi Q.x + \eta Q.y))$. Define the single-place formal series $G_{\mathfrak{p}}(T) = \sum_{m \ge 0} \chi(\mathfrak{p})^m T^{m \deg \mathfrak{p}} \in \mathbb{C}\llbracket T \rrbracket$ (`geomStepSeries`) and the formal logarithmic-derivative operator $\Theta(F)_n = n F_n$ (`eulerOp`), which satisfies the Leibniz rule $\Theta(FG) = \Theta(F)G + F\Theta(G)$ and
   $$\Theta(G_{\mathfrak{p}}) = H_{\mathfrak{p}} \cdot G_{\mathfrak{p}}, \qquad (H_{\mathfrak{p}})_n = \mathbf{1}_{n \ne 0,\, \deg\mathfrak{p} \mid n}\, (\deg\mathfrak{p}) \chi(\mathfrak{p})^{n/\deg\mathfrak{p}}.$$
   Setting $F_N = \prod_{\mathfrak{p} \in \mathcal{P}_{\le N}} G_{\mathfrak{p}}$, we prove by finite induction on subsets $s \subseteq \mathcal{P}_{\le N}$ (plus the Pigeonhole Principle for $d \le N$) that $(F_N)_d = c_d$ for all $0 \le d \le N$, and by orbit-partitioning $\mathrm{FixPt}(k)$ that $(\sum_{\mathfrak{p} \in \mathcal{P}_{\le N}} H_{\mathfrak{p}})_k = S_k(\xi, \eta)$ for all $1 \le k \le N$. Equating the $d$-th coefficient of $\Theta(F_d) = (\sum H_{\mathfrak{p}}) F_d$ gives **Newton's identities**:
   $$d\, c_d = \sum_{k=1}^d S_k(\xi, \eta)\, c_{d-k} \qquad (\forall d \ge 1).$$
3. **Algebraic Root Extraction (`exists_roots_of_newton_rec`, `exists_Lpoly_roots_of_eta_*`):**
   Given $c_0 = 1$ and $c_d = 0$ for all $d > D_{\max}$, the monic reciprocal polynomial $P_{\mathrm{rev}}(Z) = \sum_{d=0}^{D_{\max}} c_d Z^{D_{\max}-d} \in \mathbb{C}[Z]$ splits over $\mathbb{C}$ into its root multiset $R$ of cardinality $D_{\max}$, giving $\sum_{d=0}^{D_{\max}} c_d T^d = \prod_{\omega \in R} (1 - \omega T)$ in $\mathbb{C}\llbracket T \rrbracket$. Applying $\Theta$ yields the identical Newton recurrence for $T_k := -\sum_{\omega \in R} \omega^k$; strong induction on $m$ using $c_0 = 1$ forces
   $$S_m(\xi, \eta) = -\sum_{\omega \in R} \omega^m \qquad (\forall m \ge 1),$$
   with $|R| \le 4$ for $\eta \ne 0$ and $|R| \le 3$ for $\eta = 0, \xi \ne 0$.

---

## Part 5: Unified Fence 2 & Grand Unconditional Assembly (Sections 1, 2, 6 of `Track18.lean`)

1. **Unified Artin–Schreier Curve Ring (`ArtinSchreierEllipticRing` with $m_\infty \in \{2, 3\}$):**
   Over any extension $K / \mathbb{F}_p$ of cardinality $Q^2$ ($Q = p^k$, $k \ge 3$), consider the Artin–Schreier cover $t^p - t = \xi x + \eta y + c$ of $E$:
   - If $\eta \ne 0$: $m_\infty = 3$, $\deg_\infty(x) = 2p, \deg_\infty(y) = 3p, \deg_\infty(t) = 3$; semigroup $\{p d + 3 r : d \ne 1, 0 \le r < p\}$ has exactly $g = 2p - 1$ gaps with max gap $4p - 3 = 2g - 1$.
   - If $\eta = 0, \xi \ne 0$: $m_\infty = 2$, $\deg_\infty(x) = 2p, \deg_\infty(y) = 3p, \deg_\infty(t) = 2$; in Lean, we define the proposed gap set `asEllGaps2 p` of cardinality $g = (3p - 1)/2$ (`asEllGaps2_card_eq`), prove every degree outside `asEllGaps2 p` is attained in the pole semigroup `{p d + 2 r : d ≠ 1, 0 ≤ r < p}`, and deduce the Riemann–Roch dimension lower bound $\mathrm{finrank}\, F\, (L\, m) \ge m + 1 - g$ (`asEll2_finrank_ge`). (Classically `asEllGaps2 p` is the exact gap set with max gap $3p - 2 = 2g - 1$; unlike the $m_\infty = 3$ branch, the converse gap exclusion and max-gap equality are not needed for the Bombieri upper bound and are not separately formalized for $m_\infty = 2$.)
   In both cases $g \le 2p - 1$, $g^2 + 3g + 1 < 4p^2 + 2p \le p^3 \le Q$, and the unified Bombieri–Stepanov engine + Galois-norm Bézout lemma (`artinSchreier_elliptic_affine_le`) yields $N_j \le Q^2 + (4p - 1) Q$ for all $j \in \mathbb{F}_p$, while the genus-1 quadratic-twist lower bound (`bombieri_elliptic_affine_lower`) gives $\sum_j N_j = p |E_{\mathrm{aff}}(K)| \ge p (Q^2 - 3Q)$. Together with additive Hilbert 90 for all $m \ge 1$ (including $p \mid 2k$), `twistedEllipticSumSeq_fence2_twists` discharges all 5 Fence 2 twist obligations for every $(\xi, \eta) \ne (0, 0)$ and every $k \ge 3$.

2. **Cesàro Power-Sum Descent (`bombieri_stepanov_langSheaf_master_assembly`):**
   Combining Fence 1 (`R.card ≤ D`, $D \in \{3, 4\}$, $S_m = -\sum_{\omega \in R} \omega^m$) with Fence 2 ($d_0 = 2, k_0 = 3$) forces $|\omega| \le \sqrt{p}$ for every $\omega \in R$, and hence:
   $$\|S_m(\xi, \eta)\| \le D \cdot p^{m/2} \quad (\forall m \ge 1), \qquad \|S_1(\xi, \eta)\| \le D \cdot \sqrt{p},$$
   with $D = 4$ for $\eta \ne 0$ (`elliptic_expSum_sharp_weil_eta_ne_zero`) and $D = 3$ for $\eta = 0, \xi \ne 0$ (`elliptic_expSum_sharp_weil_eta_eq_zero`).

3. **Cofactor-1 / NIST $a = -3$ / Bitcoin `secp256k1` Specialization (`cofactor_one_expSum_sharp_weil`, `nist_type_a_neg3_expSum_sharp_weil`, `secp256k1_expSum_sharp_weil`):**
   Given prime group order $n$, $G \ne 0$, $n \cdot G = 0$, **and** the two explicit Hasse-margin hypotheses $p + 1 \le 2n$ and $4p < (2n - (p + 1))^2$ (note that prime order and cofactor $1$ alone do not automatically imply $p + 1 \le 2n$; for instance, $y^2 = x^3 + 4$ over $\mathbb{F}_7$ is smooth with prime order $n = 3$ yet $p + 1 = 8 > 6 = 2n$), Hasse's upper bound $|E(\mathbb{F}_p)| \le p + 1 + 2\sqrt{p} < 2n$ together with $n \mid |E(\mathbb{F}_p)|$ forces $|E(\mathbb{F}_p)| = n$, so $k \mapsto k \cdot G$ bijects $(\mathbb{Z}/n\mathbb{Z}) \setminus \{0\}$ onto $E_{\mathrm{aff}}(\mathbb{F}_p)$ and transfers the sharp Weil bound directly to the literal exponential sum over $k \in (\mathbb{Z}/n\mathbb{Z}) \setminus \{0\}$. For Bitcoin's literal `secp256k1`, both Hasse margins are discharged unconditionally by `norm_num`. $\square$
