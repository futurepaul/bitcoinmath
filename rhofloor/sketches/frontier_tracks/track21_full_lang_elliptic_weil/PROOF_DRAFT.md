# Track 21 Proof Draft: Elementary Unconditional Proof of Full `E1` Lang-Twisted Sharp Weil Bounds on Smooth Elliptic Curves and `secp256k1`

This document summarizes the elementary mathematical proof formalized in [`RhoFloor/Frontier/Track21.lean`](../../../RhoFloor/Frontier/Track21.lean) (zero étale cohomology, zero external `L`-series hypotheses), formalizing the classical sharp group-character-twisted elliptic Weil bounds (Kohel & Shparlinski 2000, Theorem 1; using an elementary multi-pole adaptation of Bombieri 1973/1974, Séminaire Bourbaki Exp. 430).

---

## Setup and Notation

Let $p \ge 5$ be prime, $a, b \in \mathbb{F}_p$ with smooth discriminant $\Delta = -16(4a^3 + 27b^2) \neq 0$, and $E : y^2 = x^3 + ax + b$ over $\mathbb{F}_p$. Denote $n := |E(\mathbb{F}_p)|$, $\psi_p(u) := \exp(2\pi i (u \bmod p)/p)$, and let $\chi : E(\mathbb{F}_p) \to \mathbb{C}^\times$ be **any** additive group character (`AddChar E(𝔽_p) ℂ`). For every $m \ge 1$, let $K_m = \mathbb{F}_{p^m}$, let $\mathrm{Frob}_p : E(K_m) \to E(K_m)$ be the $p$-power Frobenius, let $\mathrm{Tr}_m(P) := \sum_{i=0}^{m-1} \mathrm{Frob}_p^i(P) \in E(\mathbb{F}_p)$ be the elliptic trace, and define
$$S_m(\chi, \xi, \eta) := \sum_{P \in E_{\mathrm{aff}}(K_m)} \chi\bigl(\mathrm{Tr}_m(P)\bigr)\,\psi_p\!\Bigl(\mathrm{Tr}_{K_m/\mathbb{F}_p}\bigl(\xi x(P) + \eta y(P)\bigr)\Bigr).$$

---

## Stage 1: Unconditional Fence 1 Discharge and All-$m$ Lang Exactness (Every Character $\chi$)

### 1.1 Lang-Twisted Divisor Sums and Fiber-Constant Cancellation
For $d \ge 0$, let $\mathrm{FrobInvDiv}(d)$ be the set of Frobenius-invariant effective affine divisors $D$ of degree $d$ on $E(\overline{\mathbb{F}}_p)$. Since $D$ is $\mathrm{Frob}_p$-invariant, its elliptic-curve sum $\mathrm{divSum}(D) := \sum_{P \in D} P$ lies in $E(\mathbb{F}_p)$, and its coordinate sums $\sum_{P \in D} x(P), \sum_{P \in D} y(P)$ lie in $\mathbb{F}_p$. Define
$$c_d(\chi, \xi, \eta) := \sum_{D \in \mathrm{FrobInvDiv}(d)} \chi\bigl(\mathrm{divSum}(D)\bigr)\,\psi_p\!\left(\xi\sum_{P \in D} x(P) + \eta\sum_{P \in D} y(P)\right), \qquad c_0 = 1.$$

By the Riemann–Roch divisor parameterization (`divEquivParam`), for every $d \ge 1$ the set $\mathrm{FrobInvDiv}(d)$ partitions cleanly into $n$ fibers indexed by $Q = \mathrm{divSum}(D) \in E(\mathbb{F}_p)$:
- The $Q = O$ fiber is in bijection with monic functions $f \in L(dO) \setminus L((d-1)O)$ (a $p^{d-1}$-element affine space for $d \ge 2$, empty for $d = 1$), with $\sum_{P \in D} x(P) = \mathrm{Tr}_{E_0/(f)}(x)$ and $\sum_{P \in D} y(P) = \mathrm{Tr}_{E_0/(f)}(y)$.
- Each affine fiber $Q \in E_{\mathrm{aff}}(\mathbb{F}_p)$ is in bijection with monic functions $f \in L((d+1)O) \setminus L(dO)$ vanishing at $-Q$ (an affine space of size $p^{d-1}$ for every $d \ge 1$), with $\sum_{P \in D} x(P) = \mathrm{Tr}_{E_0/(f)}(x) - x(Q)$ and $\sum_{P \in D} y(P) = \mathrm{Tr}_{E_0/(f)}(y) + y(Q)$.

**Key Structural Observation (Fiber-Constant Cancellation):** Because $\mathrm{divSum}(D) = Q$ is **constant** across the entire $Q$-fiber, the character value $\chi(Q)$ pulls **outside** the inner sum over monic generators $f$. On the $O$-fiber ($D = d$), applying the additive shift $f \mapsto f + t\cdot e_{D-r}$ ($r = 3$ when $\eta \neq 0$, shifting the $y$-trace by $-3t$; $r = 2$ when $\eta = 0, \xi \neq 0$, shifting the $x$-trace by $-2t$) preserves monicity of degree $D$. On each affine $Q$-fiber ($D = d + 1$), Lean applies the compensated shift
$$f \longmapsto f + t\bigl(e_{D-r} - e_{D-r}(-Q)\bigr)$$
(`Track21.lean:5971–5999` and `6076–6104`), whose constant-term adjustment preserves the vanishing condition $f(-Q) = 0$ without altering the trace-determining top coefficients $c_{D-1}, c_{D-2}, c_{D-3}$ (for $D \ge 6$ when $r = 3$, and $D \ge 5$ when $r = 2$). Using $\gcd(6, p) = 1$, every $Q$-fiber cancels identically:
- **`langDivCharSum_eq_zero_of_eta_ne_zero`:** $\eta \neq 0 \implies c_d(\chi, \xi, \eta) = 0$ for all $d \ge 5$.
- **`langDivCharSum_eq_zero_of_eta_eq_zero`:** $\eta = 0, \xi \neq 0 \implies c_d(\chi, \xi, 0) = 0$ for all $d \ge 4$.
- **`langDivCharSum_one_of_zero_zero` & `langDivCharSum_eq_zero_of_zero_zero`:** When $\xi = \eta = 0$ and $\chi \neq 1$, the $O$-fiber is empty at $d = 1$ while each affine fiber has size $1$, giving $c_1(\chi, 0, 0) = \sum_{Q \in E_{\mathrm{aff}}(\mathbb{F}_p)} \chi(Q) = -\chi(O) = -1$; for $d \ge 2$, every fiber $Q \in E(\mathbb{F}_p)$ has exact size $p^{d-1}$, so $c_d(\chi, 0, 0) = p^{d-1}\sum_{Q \in E(\mathbb{F}_p)} \chi(Q) = 0$.

### 1.2 Twisted Euler Product, Newton's Identities, and Reciprocal Roots
For a Frobenius orbit (closed affine point) $\mathfrak{p} = \{P, \mathrm{Frob}_p(P), \dots, \mathrm{Frob}_p^{r-1}(P)\}$ of degree $r$, its elliptic sum is $\sum_{Q \in \mathfrak{p}} Q = \mathrm{Tr}_r(P) \in E(\mathbb{F}_p)$ and its coordinate sums are $\mathrm{Tr}_{\mathbb{F}_{p^r}/\mathbb{F}_p}(x(P))$ and $\mathrm{Tr}_{\mathbb{F}_{p^r}/\mathbb{F}_p}(y(P))$. Hence the weight $w(D) := \chi(\mathrm{divSum}(D))\,\psi_p(\xi\sum x + \eta\sum y)$ is **strictly multiplicative** over closed points $\mathfrak{p}$.

Expanding the finite truncated Euler product $\prod_{\deg \mathfrak{p} \le d} (1 - w(\mathfrak{p}) T^{\deg \mathfrak{p}})^{-1}$ in `PowerSeries ℂ` and applying the logarithmic-derivative operator `eulerOp` yields the **exact twisted Newton identities** (`langDivCharSum_newton_rec`):
$$d \cdot c_d(\chi, \xi, \eta) = \sum_{k=1}^d S_k(\chi, \xi, \eta) \cdot c_{d-k}(\chi, \xi, \eta) \qquad (\forall d \ge 1).$$

Factoring the reversal $X^D L(1/X) = \sum_{j=0}^{D} c_j X^{D-j}$ of the terminating $L$-polynomial $L(T) = \sum_{j=0}^{D} c_j T^j$ over the algebraically closed field $\mathbb{C}$ (`Track21.lean:8087–8118`) unconditionally discharges Fence 1 for **every** character $\chi$:
- **`exists_lang_Lpoly_roots_of_eta_ne_zero`:** $\eta \neq 0 \implies \exists R \subset \mathbb{C}$ (multiset), $|R| \le 4$, $S_m(\chi, \xi, \eta) = -\sum_{\omega \in R} \omega^m$ for all $m \ge 1$.
- **`exists_lang_Lpoly_roots_of_eta_eq_zero`:** $\eta = 0, \xi \neq 0 \implies \exists R \subset \mathbb{C}$, $|R| \le 3$, $S_m(\chi, \xi, 0) = -\sum_{\omega \in R} \omega^m$ for all $m \ge 1$.
- **`langEllipticSumSeq_eq_neg_one_of_nontriv`:** $\xi = \eta = 0, \chi \neq 1 \implies S_m(\chi, 0, 0) = -1$ for all $m \ge 1$ (by strong induction on $m$ using $c_1 = -1$ and $c_d = 0$ for $d \ge 2$).

### 1.3 Corollary: Unconditional All-$m$ Exact Lang Sequence (`lang_exact_sequence_all_smooth_all_m`)
For every finite extension $K/\mathbb{F}_p$ of degree $m \ge 1$, the trace homomorphism $\mathrm{Tr}_m : E(K) \to E(\mathbb{F}_p)$ is **surjective**: if its image $H \le E(\mathbb{F}_p)$ were proper, Pontryagin duality (`exists_nontriv_addChar_trivial_on`) would give a nontrivial character $\chi \neq 1$ trivial on $H$, forcing $S_m(\chi, 0, 0) = |E_{\mathrm{aff}}(K)| \ge 0$, contradicting $S_m(\chi, 0, 0) = -1$! Since $\ker(L) = E(\mathbb{F}_p)$ has size $n = |E(\mathbb{F}_p)|$ and $\mathrm{im}(L) \subseteq \ker(\mathrm{Tr}_m)$ where $L(Q) := \mathrm{Frob}_p(Q) - Q$ is the Lang isogeny, comparing cardinalities gives exactness
$$0 \longrightarrow E(\mathbb{F}_p) \longrightarrow E(K) \xrightarrow{\;L\;} E(K) \xrightarrow{\;\mathrm{Tr}_m\;} E(\mathbb{F}_p) \longrightarrow 0$$
for **all** $m \ge 1$ (including $n \mid m$, $p \mid m$, and curves with arbitrary 2-torsion). Picking a section $R : E(\mathbb{F}_p) \to E(K)$ with $\mathrm{Tr}_m(R(P_0)) = P_0$ yields the exact coset-averaging identity:
$$\sum_{P \in E(K)} f(P)\,\chi(\mathrm{Tr}_m(P)) = \frac{1}{n}\sum_{P_0 \in E(\mathbb{F}_p)} \chi(P_0)\sum_{Q \in E(K)} f\bigl(L(Q) + R(P_0)\bigr).$$

---

## Stage 2: Unconditional Multi-Pole Bombieri–Stepanov Engine and Full `E1` Closure

### 2.1 Abstract Multi-Pole Bombieri–Stepanov Theorem (`multiPole_bombieri_point_bound`)
Let $K$ be a finite field of order $Q^2$ ($Q = p^k$), $L/K$ a field extension in which $r \mapsto r^Q$ is surjective (e.g. $L = \overline{K}$), $R$ a $K$-algebra, $\mathrm{emb} : R \hookrightarrow R_L$ an injective $K$-algebra map into an $L$-algebra $R_L$, and $V : R_L \to \mathbb{Z} \cup \{\infty\}$ a valuation (`MultiPoleVal`, measuring the order at a **single** pole $P_1 \in S_\infty$). Suppose $V_1, V_2, V_3, V_{12} \le R$ are finite-dimensional $K$-subspaces satisfying:
1. $V_1^Q \cdot V_2 \subseteq V_3$ and $V_1 \cdot V_2^Q \subseteq V_{12}$,
2. $\dim_K V_3 < (\dim_K V_1)(\dim_K V_2)$,
3. $K$-linear independence in $V_1$ lifts to $L$-linear independence in $R_L$,
4. **Bounded Valuation Window:** every nonzero $x \in \mathrm{span}_L(\mathrm{emb}(V_1))$ satisfies $A \le V(x) \le B$ with **$B - A < Q$**.

Then there exists a nonzero $W \in V_{12}$ vanishing at every $K$-algebra homomorphism $P : R \to K$! Indeed:
- Condition (2) gives a nonzero $K$-linear relation $\sum_{i,j} c_{ij} u_i^Q v_j = 0$ in $V_3$.
- Define $W := \sum_{i,j} c_{ij}^Q u_i v_j^Q \in V_{12}$. For every $P : R \to K$, since $a^{Q^2} = a$ on $K$, we have $P(W) = P(\sum c_{ij} u_i^Q v_j)^Q = 0$.
- If $W = 0$, lift to $R_L$ and group by $i$: setting $g_i := \sum_j c_{ij} v_j$, we have $W = \sum_i u_i g_i^Q = 0$ with not all $g_i = 0$ (since the $v_j$ are linearly independent and the coefficient matrix $(c_{ij})$ is nonzero). Gaussian elimination on the valuation $V$ (`exists_distinct_val_basis`) produces a basis $\{w_r\}$ of $\mathrm{span}_L(\mathrm{emb}(V_1))$ with **pairwise distinct** $V$-values inside $[A, B]$; write $u_i = \sum_r M_{ir} w_r$ with invertible/full-rank change-of-basis matrix $M$, and use surjectivity of $r \mapsto r^Q$ on $L$ to choose entrywise $Q$-th roots $C_{ir} \in L$ with $C_{ir}^Q = M_{ir}$. Then
  $$W = \sum_r w_r \Bigl(\sum_i C_{ir} g_i\Bigr)^Q = 0.$$
  Since $B - A < Q$, the values $V(w_r)$ remain pairwise distinct **modulo $Q$**, whereas $V((\sum_i C_{ir} g_i)^Q) \equiv 0 \pmod{Q}$. By the strict ultrametric triangle inequality (`frob_linIndep_distinct_val`, `frob_linIndep_changeOfBasis`, `Track21.lean:8905–9146`), every transformed coefficient $\sum_i C_{ir} g_i$ must vanish, and invertibility of the Frobenius-rooted change of basis forces every $g_i = 0$ — contradiction!

Hence if every nonzero $W \in V_{12}$ has at most $D_{\mathrm{zero}}$ zeros in a set $S$ of $K$-rational homomorphisms, then $|S| \le D_{\mathrm{zero}}$.

### 2.2 Formal Laurent Embeddings on $E$ and Artin–Schreier Valuation
For $K = \mathbb{F}_{p^{2k}}$ and $L = \overline{K}$, we construct explicit $L$-algebra embeddings $\iota_P : F(E_L) \hookrightarrow L((u))$ at every point $P \in E(L)$ (Sections 6B-1 and 6B-2):
- At $P = O$, we construct the unique formal power series $W(T) = 1 - aT^2 - bT^3 + O(T^4) \in L[[T]]$ solving $W^3 - W^2 + aT^2 W + bT^3 = 0$, set $w(u) = W(u^2)$, $x_O = u^{-2} w(u)$ ($v_O(x_O) = -2$), and $y_O = +u^{-3} w(u)$ ($v_O(y_O) = -3$) (`Track21.lean:9158–9176, 9506–9514`).
- At an arbitrary affine point $S = (x_0, y_0) \in E_{\mathrm{aff}}(L)$, Lean constructs the local expansion directly by translating the universal Laurent point $P_u = (x_O, y_O)$ by $S$ (`add_const_laurent_orders`, `Track21.lean:9766, 10952–10974`), giving $v_S(x - x_0) = 1$ when $y_0 \neq 0$ and $v_S(x - x_0) = 2, v_S(y) = 1$ at 2-torsion points ($y_0 = 0$).
- **`product_formula_elliptic` & `product_formula_le_zero`:** For every nonzero $f \in F(E_L)$, $\sum_{P \in E(L)} v_P(f) = 0$. In particular, if $f$ has poles only in a finite set $S_\infty$ of size $n$ with $v_P(f) \ge -d$ on $S_\infty$, then $v_P(f) \le (n - 1)d$ at every $P \in S_\infty$, and the total zero count outside $S_\infty$ is at most $n \cdot d$.

For any $P_1 \in S_\infty$ and any $\alpha \in F(E_L)$ with $v_{P_1}(\alpha) = -m_\infty$ where $m_\infty \in \{2, 3\}$ ($\gcd(p, m_\infty) = 1$), we form the Artin–Schreier ring $\mathrm{ASRing}_p(\alpha) := F(E_L)[t]/(t^p - t - \alpha)$ (Section 6C-1):
- Each term $c_r t^r$ ($r \in \{0, \dots, p-1\}$) has valuation $p\cdot v_{P_1}(c_r) - m_\infty r$, which are pairwise distinct modulo $p$ since $\gcd(p, m_\infty) = 1$!
- Thus $V(\sum c_r t^r) := \min_r (p\cdot v_{P_1}(c_r) - m_\infty r)$ defines a genuine multiplicative valuation (`asMultiPoleVal`), invariant under the Galois automorphisms $\sigma_j : t \mapsto t + j$ (`asVal_asAut`), and the Galois norm $N(W) = \prod_{j \in \mathbb{F}_p} \sigma_j(W)$ lies in $F(E_L)$ (`exists_asNorm`).
- **`artinSchreier_rr_dim_sum`:** For $M \ge m_\infty(p - 1) + p$,
  $$\sum_{r=0}^{p-1} \left\lfloor \frac{M - m_\infty r}{p} \right\rfloor = M - (m_\infty + 1)\frac{p - 1}{2},$$
  so multiplying by $n = |S_\infty|$ gives the exact formalized space-dimension formula $\dim_K L_C(M D_\infty) = n M + 1 - g$ with arithmetic parameter $g := 1 + n(m_\infty + 1)\frac{p-1}{2}$ (which coincides mathematically with the geometric genus of the smooth projective normalization via Riemann–Hurwitz, though Lean only needs and formalizes the direct-sum dimension calculation itself).

### 2.3 The Rational Function $f_{P_0, c}(Q) = \xi x(L(Q) + R_0) + \eta y(L(Q) + R_0) + c$ and Explicit Denominator $H$
In Section 6B-3, using the generic point $(X, Y) \in E(F(E_K))$, we prove (`exists_langRatFn_spec`) that $f_{P_0, c} \in F(E_K)$ satisfies:
- At every $P \in S_\infty := \{P \in E(L) : L(P) + R_0 = O\}$ (a set of size $n = |E(\mathbb{F}_p)|$), $v_P(f_{P_0, c}) = -m_\infty$ where $m_\infty = 3$ if $\eta \neq 0$ and $m_\infty = 2$ if $\eta = 0, \xi \neq 0$ (via `lang_laurent_orders` and `add_const_laurent_orders`).
- At every $P \notin S_\infty$, $f_{P_0, c}$ is regular ($v_P \ge 0$) with constant term $\xi x(L(P) + R_0) + \eta y(L(P) + R_0) + c$.

In Section 6C-2a, using the Galois descent lemma `frobQ_descent_monic` (descending $\mathrm{Gal}(L/K)$-invariant principal ideals on $E_L$ to $E_0(K)$ without requiring $S_\infty$ to be $K$-rational!), we construct (`exists_multiPole_H_and_NP0`):
- A point $Q_\Sigma \in E(K)$ (equal to $\sum_{P \in S_\infty} P \in E(K)$) and a nonzero denominator $H \in E_0(K)$ whose affine zeros are precisely $(S_\infty \setminus \{O\}) + \mathbf{1}_{Q_\Sigma \neq O} \cdot (-Q_\Sigma)$ (simple zeros, or double if $-Q_\Sigma \in S_\infty$) and whose pole order at $O$ is $n - \mathbf{1}_{R_0 = O} + \mathbf{1}_{Q_\Sigma \neq O}$.
- A numerator $N_{P_0} \in E_0(K)$ satisfying $N_{P_0} = H^{m_\infty} f_{P_0, c}$ in $F(E_K)$, $\deg_\infty(N_{P_0}) \le m_\infty(n + \mathbf{1}_{Q_\Sigma \neq O})$, and $v_{-Q_\Sigma}(N_{P_0}) \ge m_\infty$ when $Q_\Sigma \neq O$.

### 2.4 Concrete Curve Space, Exact Riemann–Roch, Bézout Count, and Point Bound
In Section 6C-2b, set $A_H := E_0(K)[1/H]$, $f_{A_H} := N_{P_0}/H^{m_\infty} \in A_H$, and $R := A_H[t]/(t^p - t - f_{A_H})$, with injective $K$-algebra embedding $\mathrm{emb} : R \hookrightarrow \mathrm{ASRing}_p(f_{P_0, c})$.
- Define the elliptic Riemann–Roch spaces $L_E(d S_\infty) := \{w / H^d : w \in E_0(K),\; \deg_\infty(w) \le d(n + \delta),\; v_{-Q_\Sigma}(w) \ge d \text{ if } Q_\Sigma \neq O\} \le A_H$. Using triangular $d$-jet surjectivity at $-Q_\Sigma$ (`jetMap_surjective`), we prove exact dimension $\dim_K L_E(d S_\infty) = d\cdot n$ for every $d \ge 1$ (`MPSetup.LE_finite_and_finrank`).
- Define the cover Riemann–Roch spaces $L_C(M D_\infty) := \bigoplus_{r=0}^{p-1} L_E\!\left(\lfloor(M - m_\infty r)/p\rfloor S_\infty\right) t^r \le R$. For $M \ge m_\infty(p - 1) + p$, `artinSchreier_rr_dim_sum` yields exact dimension (`MPSetup.LC_finite_and_finrank`):
  $$\dim_K L_C(M D_\infty) = nM + 1 - g, \qquad g = 1 + n(m_\infty + 1)\frac{p - 1}{2}.$$
- Using `product_formula_le_zero`, every nonzero $x \in \mathrm{span}_L(\mathrm{emb}(L_C(M D_\infty)))$ satisfies the exact valuation window (`MPSetup.LC_window`):
  $$-M \le V(x) \le (n - 1)M,$$
  of total width $n M$.
- **Galois-Norm Bézout Zero Count (`MPSetup.galois_norm_bezout`):** For any nonzero $W \in L_C(M D_\infty)$, its Galois norm $N \in F(E_L) \setminus \{0\}$ has poles only on $S_\infty$ of order $\le M$ (`MPSetup.galois_norm_poles_and_reg`). At each good affine point $Q \in E(K) \setminus \{O, -Q_\Sigma\}$ with $L(Q) + R_0 \neq O$, Hensel lifting of $t^p - t = f_{P_0, c}$ to $L[[u]]$ (`MPSetup.nonpole_lift`) shows that distinct $K$-rational solutions $(Q, t_1), \dots, (Q, t_r)$ where $W$ vanishes correspond to distinct Galois shifts $\sigma_{j_i}(W)$ whose constant terms vanish at $Q$, forcing $v_Q(N) \ge r$ (`MPSetup.galois_norm_fiber_le`). Summing over all $Q$ and applying `product_formula_elliptic` gives at most $n \cdot M$ good zeros!
- **Choosing $m_1 = \lfloor(Q - 1)/n\rfloor$ and $m_2 = \lfloor(Q + 2g)/n\rfloor + 1$:** When $Q = p^k \ge 2n(m_\infty(p-1) + p + 2g + 4) + 2(g + n)^2 + 2n + 4$, the pure integer lemma `multiPole_bombieri_dim_arith` verifies $n m_1 < Q$ (preserving the window width $(n-1)m_1 - (-m_1) = n m_1 < Q$), exact dimension inequality $(n m_1 + 1 - g)(n m_2 + 1 - g) > n(Q m_1 + m_2) + 1 - g$, and $n(m_1 + Q m_2) \le Q^2 + (2g + n + 1)Q$. Adding the at most $2p$ excluded fiber points above $Q \in \{O, -Q_\Sigma\}$ proves **`multiPole_lang_artinSchreier_affine_le`**:
  $$N(R_0, c) \le Q^2 + (2g + n + 2p + 1)Q.$$

### 2.5 Galois-Twist Cancellation, Root Descent, and `secp256k1`
In Section 6D, for $K = \mathbb{F}_{p^{2k}}$ ($k \ge k_0$), let $\theta \in K$ satisfy $\mathrm{Tr}_{K/\mathbb{F}_p}(\theta) = 1$ (from `additive_hilbert90_all_m`), set $c(j) := -j\theta$, and define $N(P_0, j)$ for $(P_0, j) \in E(\mathbb{F}_p) \times \mathbb{F}_p$ to be the number of solutions $(Q, t) \in E(K) \times K$ to $L(Q) + R(P_0) \neq O$ and $t^p - t = \xi x(L(Q) + R(P_0)) + \eta y(L(Q) + R(P_0)) + c(j)$.
- By `langEllipticCharSum_twist_double_count`:
  $$\sum_{(P_0, j)} N(P_0, j) = n p \cdot |E_{\mathrm{aff}}(K)|, \qquad S_{2k}(\chi, \xi, \eta) = \frac{1}{np}\sum_{(P_0, j)} N(P_0, j)\,\chi(P_0)\psi_p(j).$$
- Because $\sum_{j \in \mathbb{F}_p} \psi_p(j) = 0$, the product character $\Psi(P_0, j) = \chi(P_0)\psi_p(j)$ has unit modulus and zero sum over $E(\mathbb{F}_p) \times \mathbb{F}_p$ for **every** $\chi$ (both $\chi = 1$ and $\chi \neq 1$).
- Combining the uniform upper bound $N(P_0, j) \le Q^2 + (2g + n + 2p + 1)Q$ (`multiPole_lang_artinSchreier_affine_le`) with the Bombieri lower bound $|E_{\mathrm{aff}}(K)| \ge Q^2 - 3Q$ (`EllipticCoordRing.bombieri_elliptic_affine_lower`) discharges **all five twist obligations** (`langEllipticSumSeq_fence2_twists`) of `bombieri_stepanov_langSheaf_master_assembly` at $d_0 = 2$.
- Feeding Stage 1 (`exists_lang_Lpoly_roots_*`) and Stage 2 (`langEllipticSumSeq_fence2_twists`) into `bombieri_stepanov_langSheaf_master_assembly` proves $|\omega| \le \sqrt{p}$ for every root $\omega \in R$, immediately establishing **`elliptic_lang_expSum_sharp_weil_eta_ne_zero`** ($\le 4 p^{m/2}$) and **`elliptic_lang_expSum_sharp_weil_eta_eq_zero`** ($\le 3 p^{m/2}$) for all $m \ge 1$ and every character $\chi$.
- Finally, for cofactor-1 prime-order curves satisfying the explicit Hasse margins $p + 1 \le 2n$ and $4p < (2n - (p+1))^2$, `shortWeierstrass_cofactor_one_addEquiv` constructs the explicit `AddEquiv` $e : \mathbb{Z}/n\mathbb{Z} \xrightarrow{\sim} E(\mathbb{F}_p)$, $k \mapsto k\cdot G$. For any $\alpha \in \mathbb{Z}/n\mathbb{Z}$, specializing $\chi_\alpha(P) := \exp(2\pi i (\alpha \cdot e^{-1}(P))/n)$ yields **`cofactor_one_full_E1_sharp_weil`**, **`nist_type_a_neg3_full_E1_sharp_weil`**, and (instantiating `RhoFloor.Secp256k1`) **`secp256k1_full_E1_sharp_weil`** for **every** $(\alpha, \xi, \eta)$ with $(\xi, \eta) \neq (0, 0)$. For canonical generator records (`Track11.secp256k1FixedGen` and generic `Track11.weierstrassGroupToFixedGen`), this discharges `Track6.HasLangSheafEllipticBound` directly via a four-step syntactic adapter (reindexing `ZMod n` $\leftrightarrow$ `Icc 1 (n - 1)`, converting `Complex.exp` $\leftrightarrow$ `ZMod.stdAddChar`, commuting character factors / distributing the conditional coefficient, and matching coordinate projections — independently verified via stdin in Review #1; note that arbitrary non-group-generated `PrimeWeierstrassFixedGen` records can violate `E1` by flipping ordinate signs). For `NIST P-521`, the group-character theorems are unconditional, whereas scalar-indexed `E1` via the cofactor-1 wrapper requires `Fact p521_n.Prime` (supplied in `bitcoinmath` by Ben Carman's `P521UnconditionalECPP.p521_n_prime`, not imported in this standalone module). $\blacksquare$
