# Track 32 Proof Draft — Multi-Child BIP-32 `r`-Pole Genus-1 `E1` Sharp Weil Bounds & Unconditional `r`-Child XOR-Parity Circuit Floors

This document records the complete mathematical proofs formalized with zero `sorry`, zero custom axioms, default `maxRecDepth` / `maxHeartbeats`, and zero unproved hypotheses in [`RhoFloor/Frontier/Track32.lean`](../../../RhoFloor/Frontier/Track32.lean) (with literal `NIST P-521` primality wired to **Ben Carman's** unconditional ECPP proof `RhoFloor/P521UnconditionalECPP.lean`, PR #2, commit `b46194d`).

---

## Section 1 (Front A, Stage 1): Translation Automorphisms, Purely Algebraic Shift-Invariance, & Fence 1 (`L`-Polynomial Engine)

### 1.1 Setting & Multi-Pole Conductor Degree Bound
Let $p \ge 5$ be a prime, $E : y^2 = x^3 + ax + b$ a smooth short Weierstrass elliptic curve over $\mathbb{F}_p$ ($\Delta = -16(4a^3 + 27b^2) \neq 0$), and $S : \mathrm{Fin}\, r \to E(\mathbb{F}_p)$ an **injective** tuple of $r \ge 1$ distinct $\mathbb{F}_p$-rational shifts. Given weights $\xi, \eta : \mathrm{Fin}\, r \to \mathbb{F}_p$ not all $(0, 0)$, define the active-pole order
$$d_j := \begin{cases} 3 & \text{if } \eta_j \neq 0, \\ 2 & \text{if } \eta_j = 0 \wedge \xi_j \neq 0, \\ 0 & \text{if } \xi_j = \eta_j = 0, \end{cases}$$
and let $m_y := \#\{j : \eta_j \neq 0\}$, $m_x := \#\{j : \eta_j = 0 \wedge \xi_j \neq 0\}$, so $t := m_y + m_x \ge 1$. The total Artin–Schreier conductor degree bound is
$$D_0 := \sum_{j : d_j > 0} (d_j + 1) = 4 m_y + 3 m_x \qquad (\texttt{rPoleDeg\_eq\_four\_three}).$$
For any finite extension $L/\mathbb{F}_p$ (of degree $m$) and any $P \in U(L) := E(L) \setminus \{-S_j : d_j > 0\}$, every **active** translated point $P + S_j$ ($d_j > 0$) is affine. *(Note on inactive shifts: if some index $j$ has $\xi_j = \eta_j = 0$, the point $P = -S_j$ may still belong to $U(L)$ and hit $\infty$ at index $j$, where its contribution to the weighted sum is identically $0$ under our convention totalizing coordinates at $\infty$ to $0$. When the caller instead excludes ALL $r$ shifts $\{-S_1, \dots, -S_r\}$, each of the $r - (m_y + m_x)$ inactive shifts omits at most one point of modulus $1$, contributing the explicit additive error $+(r - m_y - m_x)$ in `elliptic_rPole_lang_expSum_sharp_weil`.)* Thus on $U(L)$ we have the well-defined $\mathbb{F}_p$-linear trace sum
$$f(P) := \sum_{j : d_j > 0} \bigl(\xi_j\, x(P + S_j) + \eta_j\, y(P + S_j)\bigr) \in L,$$
and the $m$-th multi-pole Lang character sum
$$S_m := \sum_{P \in U(\mathbb{F}_{p^m})} \chi_{\text{Lang}}(P)\, \psi_p\!\bigl(\mathrm{Tr}_{\mathbb{F}_{p^m}/\mathbb{F}_p}(f(P))\bigr),$$
where $\chi_{\text{Lang}} : E(\mathbb{F}_{p^m}) \to \mathbb{C}^\times$ is the character $\chi \circ N_{m/1}$ pulled back from an arbitrary additive group character $\chi : E(\mathbb{F}_p) \to \mathbb{C}^\times$ via the elliptic trace/norm $N_{m/1}(P) = \sum_{i=0}^{m-1} \mathrm{Frob}^i(P)$.

### 1.2 Translation Automorphism `τField` (`exists_translation_aut`)
Over any field $L$ with $\mathrm{char}(L) \neq 2$ and any $Q_0 \in E(L)$, the elliptic addition formulas define rational functions $X_{\text{tr}}, Y_{\text{tr}} \in \mathrm{Frac}(\mathrm{EllipticCoordRing}(L, 1, a, b))$ representing $P \mapsto P + Q_0$, inducing an $L$-algebra automorphism $\tau_{Q_0}$ of the function field $K(E)$ with inverse $\tau_{-Q_0}$:
- For $Q_0 = \infty$: $\tau_\infty = \mathrm{id}$.
- For $Q_0 = (x_0, y_0)$ affine: setting $\lambda = (Y - y_0)/(X - x_0)$ in $K(E)$, $X_{\text{tr}} = \lambda^2 - X - x_0$ and $Y_{\text{tr}} = \lambda(x_0 - X_{\text{tr}}) - y_0$ satisfy $Y_{\text{tr}}^2 = X_{\text{tr}}^3 + a X_{\text{tr}} + b$ identically.
- For every point $P \in E(L)$ and every $z \in K(E)$, the local Laurent expansion embedding $\iota_P : K(E) \hookrightarrow L((u))$ (from Track 21) is **strictly equivariant**:
  $$\iota_P(\tau_{Q_0}(z)) = \iota_{P + Q_0}(z) \qquad (\texttt{exists\_translation\_aut}).$$
Consequently, for $P_0 = -S_j$, using Track 21's exact sign convention at $\infty$ (`Track21.lean:9510`),
$$\iota_{-S_j}(\tau_{S_j}(X)) = \iota_\infty(X) = u^{-2} + O(u^0), \qquad \iota_{-S_j}(\tau_{S_j}(Y)) = \iota_\infty(Y) = +u^{-3} + O(u^{-1}),$$
showing directly that $\xi_j \tau_{S_j}(X) + \eta_j \tau_{S_j}(Y)$ has a pole of exact order $d_j \in \{2, 3\}$ at $-S_j$ and is regular everywhere else on $E$.

### 1.3 Purely Algebraic Shift-Invariance via `quotTrace_X` & `quotTrace_Y` (`shifted_divCoordSum_eq_of_val_sub_ge`)
To prove Fence 1 without differentials or the Weil residue theorem, let $S_0 \in E(L)$, let $d_0 \in \{2, 3\}$ (with $\eta = 0$ if $d_0 = 2$), and let $D_1, D_2$ be two effective divisors supported away from $-S_0$ with the same degree $d$ and the same elliptic-group sum, so $D_1 - D_2 = \mathrm{div}(g)$ for a rational function $g \in K(E)^\times$ normalized at $-S_0$ with
$$\mathrm{ord}_{-S_0}(g - 1) \ge d_0 + 1.$$
Applying the translation automorphism $\tau_{-S_0}$ moves the pole $-S_0$ back to $\infty$: the shifted divisors $D_1 + S_0$ and $D_2 + S_0$ are supported on $E \setminus \{\infty\}$ with principal divisor $\mathrm{div}(\tau_{-S_0}(g))$ where $\mathrm{ord}_\infty(\tau_{-S_0}(g) - 1) \ge d_0 + 1$. Invoking Track 21's purely algebraic quotient-trace formulas (`quotTrace_X`, `quotTrace_Y`) on $E \setminus \{\infty\}$ immediately yields
$$\sum_{P \in D_1} \bigl(\xi x(P + S_0) + \eta y(P + S_0)\bigr) = \sum_{P \in D_2} \bigl(\xi x(P + S_0) + \eta y(P + S_0)\bigr).$$
This applies independently at every finite active pole $-S_j$ ($j \neq 0$): perturbing a defining equation by an element vanishing to order $\ge \mathrm{mult}_{E_{\mathrm{ex}}}(-S_j) + (d_j + 1)$ at $-S_j$ leaves the finite-pole sum at $-S_j$ completely unchanged!

### 1.4 Closed-Point Euler Product, Newton Recurrence, & Monic-Perturbation Vanishing `c_d = 0` for `d > 4 m_y + 3 m_x`
First restrict to the $t = m_y + m_x \ge 1$ active shifts and translate $P \mapsto P - S_{j_*}$ so that $S_0 = 0$ (putting the distinguished active pole $-S_0 = \infty$ at infinity with order $d_0 \in \{2, 3\}$, while the remaining $t - 1$ active poles $-S_j$ are distinct affine points). Let $\mathcal{D}_d(U)$ be the set of Frobenius-invariant effective divisors of degree $d$ supported on $U = E \setminus \{-S_j\}$, and define
$$c_d := \sum_{D \in \mathcal{D}_d(U)} \chi(\mathrm{sum}(D))\, \psi_p\!\left(\sum_{P \in D} f(P)\right) \qquad (c_0 = 1).$$
1. **Euler product & Newton recurrence (`multiPoleDivCharSum_newton_rec`):** Factoring each $D \in \mathcal{D}_d(U)$ uniquely into closed points (Frobenius orbits) on $U$ gives
   $$\sum_{d=0}^{\infty} c_d T^d = \prod_{\mathfrak{p} \subset U} \bigl(1 - \chi_{\mathfrak{p}} T^{\deg \mathfrak{p}}\bigr)^{-1},$$
   whose logarithmic derivative yields Newton's exact identities $d c_d = \sum_{k=1}^d S_k c_{d-k}$ for all $d \ge 1$.
2. **Exact vanishing for $d > D_0 = 4 m_y + 3 m_x$ via explicit monic perturbations (`multiPole_shift_core`, `multiPoleDivCharSum_eq_zero_of_gt`):**
   Parametrize $\mathcal{D}_d$ via Track 21's bijection `divEquivParam` into two disjoint pieces (on `Sum.inl`, $\chi(\mathrm{divSum}(D)) = \chi(0) = 1$ is constant globally; on `Sum.inr`, $\chi(\mathrm{divSum}(D)) = \chi(Q)$ is constant within each fixed-$Q$ fiber):
   - **`Sum.inl f` (`Q = 0`, $f \in \mathrm{MonicDeg}(a, b, d)$):** degree-$d$ monic coordinate-ring functions (`E_ex = 0`, $\chi(0) = 1$);
   - **`Sum.inr ⟨Q, f⟩` ($Q \in E(\mathbb{F}_p) \setminus \{\infty\}$, $f \in \mathrm{MonicDegVanish}(a, b, d + 1, -Q)$):** degree-$(d + 1)$ monic functions forced to vanish at $-Q$ (`E_ex = {-Q}`, $\chi(Q)$ constant on the fiber over $Q$).

   Let $B_{\mathrm{fin}} := \sum_{j \neq 0} (d_j + 1)[-S_j]$ (cardinality $D_0 - (d_0 + 1)$), and set $B = B_{\mathrm{fin}}$ (in `Sum.inl`) or $B = [-Q] + B_{\mathrm{fin}}$ (in `Sum.inr`). Since $d > D_0$, we have $\deg(B) + 2 \le N - d_0$ (where $N = d$ or $d + 1$). By `exists_monic_with_base_vanishing`, there exists a monic coordinate-ring element $v$ of exact norm-degree $N - d_0$ vanishing to order $\ge \mathrm{mult}_{E_{\mathrm{ex}}}(-S_j) + (d_j + 1)$ at EVERY finite pole $-S_j$ ($j \neq 0$) — and vanishing at $-Q$ in the `Sum.inr` case.

   For every scalar $t_s \in \mathbb{F}_p$, adding $t_s \cdot v$ defines a **bijection** `shift t_s : f ↦ f + t_s • v` (with explicit inverse `shift (-t_s)`) on the pole-avoiding locus `Good1` / `GoodQ`:
   - At every finite pole $-S_j$ ($j \neq 0$), `f` does not vanish at $-S_j$ (above `E_ex`) while `v` vanishes to order $\ge \mathrm{mult}_{E_{\mathrm{ex}}}(-S_j) + (d_j + 1)$, so `(f + t_s • v)/f - 1` has order $\ge d_j + 1$ at $-S_j$. By `shifted_divCoordSum_eq_of_val_sub_ge`, **every finite-pole coordinate sum is strictly invariant** under `f ↦ f + t_s • v`!
   - At the distinguished pole $-S_0 = \infty$, adding $t_s \cdot v$ (of exact degree $N - d_0$) shifts the $(N - d_0)$-th coefficient of $f$ by $t_s$, shifting the `∞` trace sum via `quotTrace_X` / `quotTrace_Y` by the exact linear increment $c_0 \cdot t_s$ where
     $$c_0 := \begin{cases} -3\eta_0 & \text{if } \eta_0 \neq 0, \\ -2\xi_0 & \text{if } \eta_0 = 0 \wedge \xi_0 \neq 0 \end{cases} \qquad (\texttt{Track32.lean:1456, 1665}).$$
     Because $p \ge 5$, both $-3 \neq 0$ and $-2 \neq 0$ in $\mathbb{F}_p$, so $c_0 \neq 0$!
   - Therefore `multiPoleDivTrace (shift t_s f) = multiPoleDivTrace f + c₀ * t_s`, and `sum_stdAddChar_shift_eq_zero` immediately forces every fiber sum—hence both `hpart1` and `hpart2`, and thus $c_d$ itself—to vanish identically!
3. **`L`-polynomial root extraction (`exists_multiPole_Lpoly_roots`):** Since $L(T) = \sum_{d=0}^{D_0} c_d T^d$ has degree $\le D_0$ with $L(0) = 1$, factoring $L(T) = \prod_{\omega \in R} (1 - \omega T)$ over $\mathbb{C}$ yields a finite multiset $R$ of cardinality **$|R| \le D_0 = 4 m_y + 3 m_x$** such that
   $$S_m = -\sum_{\omega \in R} \omega^m \qquad \forall m \ge 1.$$

---

## Section 2 (Front A, Stage 2): Multi-Pole Bombieri–Stepanov Engine (Fence 2) & Sharp Weil Assembly

### 2.1 The `r`-Pole Lang–Artin–Schreier Rational Function & Single-Denominator Balancing (`exists_rPole_langRatFn_spec`, `exists_rPole_SInf_and_H`)
Fix a finite extension $K = \mathbb{F}_{p^m}$ ($q = p^m$) and the **Lang isogeny $\mathcal{L} := \mathrm{Frob}_p - \mathrm{id} : E \to E$** (`langPtK`, matching `Track21.lean:6320–6325`), whose kernel is $E(\mathbb{F}_p)$ of cardinality $n := |E(\mathbb{F}_p)|$. For any twist $R_0 \in E(K)$ and additive shift $c \in K$, consider the pulled-back Artin–Schreier equation on $E$:
$$Z^p - Z = F_{R_0, c}(Q) := f\bigl(\mathcal{L}(Q) + R_0\bigr) + c.$$
We construct $F_{R_0, c} \in K(E)$ (`exists_rPole_langRatFn_spec`) with the following exact divisor structure:
- Its poles over $\overline{K}$ are the $N := t \cdot n$ distinct points in $S_\infty := \{Q \in E(\overline{K}) : \exists j,\, \mathcal{L}(Q) + R_0 + S_j = 0\}$ (having exact pole orders $d_j \in \{2, 3\}$ and maximum order $m_{\max} \in \{2, 3\}$, coprime to $p$ since $p \ge 5$).
- Let $S_\infty^{\mathrm{aff}} := S_\infty \setminus \{\infty\}$ be the multiset of finite poles and $Q_\Sigma := \mathrm{divSum}(S_\infty^{\mathrm{aff}}) \in E(K)$ (Frobenius-fixed over $K$, hence $K$-rational). To realize the pole-clearing denominator as a **principal coordinate-ring function $H \in \mathrm{EllipticCoordRing}(K, 1, a, b)$**, we form the balanced affine divisor (`Track32.lean:2244–2256`):
  $$D_H := \begin{cases} S_\infty^{\mathrm{aff}} & \text{if } Q_\Sigma = 0, \\ [-Q_\Sigma] + S_\infty^{\mathrm{aff}} & \text{if } Q_\Sigma \neq 0, \end{cases}$$
  so $\mathrm{divSum}(D_H) = 0$ unconditionally! This yields a single $K$-rational denominator $H$ with exact zeros on $D_H$ (and pole at $\infty$), together with the integral numerator $NP_0 = H^{m_{\max}} F_{R_0, c}$ vanishing to order $\ge m_{\max}$ at $-Q_\Sigma$ whenever $Q_\Sigma \neq 0$.

### 2.2 Bundled `RMPSetup` Multi-Pole Stepanov Bound (`rPole_lang_artinSchreier_affine_le`)
Over a sufficiently large **even-degree** extension $K = \mathbb{F}_{p^{2k}}$ ($q = (p^k)^2$, $k \ge k_0$), the bundled structure `RMPSetup` extends Track 21's Bombieri–Stepanov engine to all $t \cdot n$ poles of mixed orders $\{2, 3\}$:
1. Working in the Artin–Schreier ring $R = A_H[Z]/(Z^p - Z - F_{R_0, c})$ (where $A_H$ is the localization at $H$), we construct Riemann–Roch filtration spaces controlled simultaneously at all poles in $S_\infty$ via $H$, and define the **good evaluation locus** (`Track32.lean:3310–3317`)
   $$\mathrm{Pts}_{\mathrm{good}} := \{(Q, z) \in \mathrm{Pts} : Q \neq 0 \wedge Q \neq -Q_\Sigma\}.$$
   Because each excluded base point $Q \in \{0, -Q_\Sigma\}$ has at most $p$ Artin–Schreier lifts $z \in K$ satisfying $z^p - z = F_{R_0, c}(Q)$, the excluded points incur a separate charge of at most $2p$:
   $$|\mathrm{Pts}| \le |\mathrm{Pts}_{\mathrm{good}}| + 2p \qquad (\texttt{Pts\_bad\_le}).$$
2. Dimension counting (`artinSchreier_rr_dim_sum`, `rPole_dim_arith`) yields a nonzero Stepanov auxiliary element $u \in R$ whose Frobenius-composite $\Phi(u)$ vanishes to high order at every point of $\mathrm{Pts}_{\mathrm{good}}$; taking the Galois norm (`galois_norm_bezout`, `galois_norm_fiber_le`) bounds $|\mathrm{Pts}_{\mathrm{good}}|$, giving
   $$|\mathrm{Pts}| \le q + (2 g + N + 2 p + 1)\sqrt{q}, \qquad g := 1 + N (m_{\max} + 1)\frac{p - 1}{2}.$$

### 2.3 Additive Hilbert 90 Double-Counting & Root-Descent to ALL `m ≥ 1` (`multiPoleLangSumSeq_fence2_twists`, `elliptic_rPole_lang_expSum_sharp_weil`)
1. **Additive Hilbert 90 twist shifts (`multiPoleLangCharSum_twist_double_count`, `Track32.lean:3955–3961`):** Over $K = \mathbb{F}_{p^m}$, shifting $F$ by a naive constant $c \in \mathbb{F}_p$ collapses whenever $p \mid m$ (since $\mathrm{Tr}_{K/\mathbb{F}_p}(c) = m c = 0$). Instead, we pick a fixed element $\theta \in K$ with $\mathrm{Tr}_{K/\mathbb{F}_p}(\theta) = 1$ (from `additive_hilbert90_all_m`) and define the shift map $c_{\mathrm{of}}(j) := -(j \cdot \theta)$ for $j \in \mathbb{F}_p$. Then $\mathrm{Tr}_{K/\mathbb{F}_p}(F(Q) + c_{\mathrm{of}}(j)) = \mathrm{Tr}_{K/\mathbb{F}_p}(F(Q)) - j$, which vanishes iff $j = \mathrm{Tr}_{K/\mathbb{F}_p}(F(Q))$, giving an exact $p$-to-$1$ fiber count for EVERY $m \ge 1$!
2. **Even-degree twist discharge (`multiPoleLangSumSeq_fence2_twists`):** Double-counting over $(P_0, j) \in E(\mathbb{F}_p) \times \mathbb{F}_p$ (using `lang_exact_sequence_all_smooth_all_m` for the `R(P_0)` coset representatives and `rPole_lang_artinSchreier_affine_le` for each upper bound) supplies the uniform $O(p^k)$ twist bounds for all sufficiently large **even** extension degrees $m = 2k$ ($k \ge k_0$).
3. **Root-descent to EVERY $m \ge 1$ (`elliptic_rPole_lang_expSum_sharp_weil_normalized`):** Feeding the Fence 1 multiset $R$ ($|R| \le D_0$, $S_m = -\sum_{\omega \in R} \omega^m$) and the even-degree ($d_0 = 2$) Fence 2 twist bounds into Track 21's root-descent theorem `bombieri_stepanov_langSheaf_master_assembly` forces $|\omega| \le \sqrt{p}$ for EVERY $\omega \in R$—and hence recovers $|S_m| \le (4 m_y + 3 m_x) p^{m/2}$ for **ALL $m \ge 1$**, including $m = 1$!
4. **Sharp Weil Assembly (`elliptic_rPole_lang_expSum_sharp_weil`, `cofactor_one_rPole_E1_sharp_weil`, `secp256k1_rPole_E1_sharp_weil`, `p521_rPole_E1_sharp_weil`):**
   - **Active-pole exclusion:** $|S_r^{\text{active}}(\alpha; s; \xi, \eta)| \le (4 m_y + 3 m_x)\sqrt{p}$.
   - **All-$r$ shift exclusion:** $|S_r^{\text{all-}r}(\alpha; s; \xi, \eta)| \le (4 m_y + 3 m_x)\sqrt{p} + (r - m_y - m_x)$ (hence $\le 4r\sqrt{p}$ general, $\le 3r\sqrt{p}$ for $x$-only weights).
   - Zero-hypothesis wiring to literal `Secp256k1` and literal `NIST P-521` (Ben Carman's `P521UnconditionalECPP.p521_n_prime`, PR #2, commit `b46194d`).

---

## Section 3 (Front B): Multi-Child BIP-32 Quantitative XOR-Bias & Exponential XOR-Parity Circuit Floors

### 3.1 `r`-Child XOR-Parity Sign Factorization & Product-Sine Spectrum (`multichild_sineProd_fourier_le`)
For any coordinate projection $f : \mathbb{Z}/n\mathbb{Z} \to \mathbb{F}_p$ with $f(0) = 0$ satisfying `HasRPoleCoordBound f C_pole` ($C_{\text{pole}} = 4$ for $y$, $C_{\text{pole}} = 3$ for $x$, discharged unconditionally by `cofactor_one_hasRPoleCoordBound`) and any injective shift tuple $s : \mathrm{Fin}\, r \to \mathbb{Z}/n\mathbb{Z}$ ($r \ge 1$), define
$$\mathrm{bip32XorParity}(s, f)(k) := \bigoplus_{j=1}^r \bigl(f(k + s_j) \bmod 2 = 1\bigr).$$
By `boolSign_finXor`, the $\pm 1$ sign factors as $\prod_{j=1}^r (-1)^{f(k + s_j) \bmod 2}$.

Using Track 22's anti-aliased odd sine mask $s_p(u) = (-1)^{u \bmod 2} \sin(\pi u / p) = \frac{i}{2}\psi_p(\frac{p-1}{2} u) - \frac{i}{2}\psi_p(-\frac{p-1}{2} u)$ ($s_p(0) = 0$, $|c_+| + |c_-| = 1$), consider the **product witness**
$$W(k) := \prod_{j=1}^r s_p(f(k + s_j)).$$
1. **Sign alignment:** For every $k \in \mathbb{Z}/n\mathbb{Z}$, $W(k) \cdot (-1)^{\mathrm{bip32XorParity}(s, f)(k)} = \prod_{j=1}^r |\sin(\pi f(k + s_j) / p)| \ge 0$, with $W(k) = 0$ outside $U = \{k : \forall j,\, k + s_j \neq 0\}$.
2. **$2^r$-term product expansion (coefficient mass $1$):** Expanding the product of $r$ two-term exponential sums yields
   $$\widehat{W}(\alpha) = \sum_{\varepsilon \in \{\pm 1\}^r} \left(\prod_{j=1}^r \frac{i\varepsilon_j}{2}\right) \sum_{k \in U} \psi_p\!\left(\sum_{j=1}^r \varepsilon_j \frac{p-1}{2}\, f(k + s_j)\right) \psi_n(\alpha k).$$
   Every term $\varepsilon \in \{\pm 1\}^r$ has all $r$ frequencies nonzero mod $p$, so Front A bounds each inner sum by $C_{\text{pole}} r \sqrt{p}$. Because the product-expansion coefficient mass is $\sum_{\varepsilon} \prod_j |\frac{i\varepsilon_j}{2}| = (1/2 + 1/2)^r = 1$, triangle inequality gives **for ALL $\alpha \in \mathbb{Z}/n\mathbb{Z}$**:
   $$|\widehat{W}(\alpha)| \le C_{\text{pole}}\, r\, \sqrt{p} \qquad (\texttt{multichild\_sineProd\_fourier\_le}).$$
   At $\alpha = 0$ and $r = 2$, dividing by $n$ gives the explicit pairwise smooth `y`-correlations **`< 2^{-124}`** on `secp256k1` and **`< 2^{-257}`** on `NIST P-521` (`secp256k1_and_p521_multichild_independence`).

### 3.2 Direct Unweighted `±1` XOR-Parity Spectral Bound (`multichild_raw_xor_fourier_and_opNorm`)
Expanding the sharp parity function $\mathrm{oddParitySign}_p(u)$ directly as a discrete Fourier sum of $\ell^1$ norm $\le \frac{2}{\pi}\ln p + 1$ (Track 22) over the $r$ factors—accounting for at most $r(1 + z_{\text{cnt}})$ points where some $k + s_j = 0$ or $f(k + s_j) = 0$ ($z_{\text{cnt}} = 0$ for $y$ by `odd_order_affPointY_ne_zero`; $z_{\text{cnt}} \le 2$ for $x$ by `affPointX_zero_card_le_two`)—gives
$$\|M_{\text{raw XOR}}\|_{\text{op}} \le r(1 + z_{\text{cnt}}) + C_{\text{pole}}\, r\, \sqrt{p}\, \left(\frac{2}{\pi}\ln p + 1\right)^r.$$
This is a quantitative spectral/XOR-bias ceiling (not exact statistical independence, which is impossible for nonconstant Boolean functions over a prime-order group); for `y_parity` it stays nontrivial ($< n$) for $r \le 17$ on `secp256k1` and $r \le 32$ on `NIST P-521`, becoming trivial ($\ge n$) by $r = 18$ and $r = 33$ respectively (and at $r = n$ the all-shift XOR is constant).

### 3.3 Subset-Sum Minorant Error Budget & Universal Master Floors (`multichild_bip32_xor_master_floors`)
To remove the $(\ln p)^r$ factor for circuit and sign-rank lower bounds, pair the smooth witness $W(k)$ with the product of Track 22's smooth minorant $L_{M_0}(\theta) = \mu - \delta(\theta)$ ($\mu := \mu_{M_0} = \frac{2}{\pi}(1 - \frac{1}{2M_0 + 1})$, $\delta(\theta) = \sum_{m=1}^{M_0} \frac{4}{\pi(4m^2 - 1)}\cos(2m\theta)$, coordinate-domain Fourier mass $\|\delta\|_{L^1} = \mu$):
$$m(k) := \prod_{j=1}^r L_{M_0}\!\left(\frac{\pi f(k + s_j)}{p}\right) = \mu^r + w_{\mathrm{err}}(k) \le |W(k)|,$$
where expanding via `Finset.prod_add` expresses the oscillatory residual as
$$w_{\mathrm{err}}(k) = \sum_{\emptyset \neq J \subseteq \mathrm{Fin}\, r} \mu^{r - |J|} \prod_{j \in J} \bigl(-\delta_j(k)\bigr).$$
For each nonempty subset $J$ of size $t = |J| \ge 1$ (`multichild_oscProd_fourier_le`), the at most $t$ bad points contribute $\le \mu^t \cdot t$ and Front A with $t$ active poles bounds the remaining sum by $\le \mu^t \cdot C_{\text{pole}} t \sqrt{p}$. Summing over all $2^r - 1$ nonempty subsets $J$ gives
$$B_E := \mu^r\, r\, 2^{r-1} (C_{\text{pole}} \sqrt{p} + 1) \ge \max_\alpha |\widehat{w_{\mathrm{err}}}(\alpha)|.$$
Feeding $(\mu^r, B_M, B_E) = (\mu^r, C_{\text{pole}} r \sqrt{p}, \mu^r r 2^{r-1}(C_{\text{pole}} \sqrt{p} + 1))$ into Track 22's weighted Forster, `UPP`, and nuclear-norm staircase theorems yields the universal symbolic master theorem **`multichild_bip32_xor_master_floors`** (`Track32.lean:4952–4970`) for **ALL $r \ge 1$** and any $2^b \le n$:
1. **Full-group `ZMod n`:** $\mu^r n \le \operatorname{signRank}(F_{\mathrm{full}})\cdot (B_M + B_E)$ and $\lceil \log_2(\operatorname{signRank}(F_{\mathrm{full}})) \rceil \le P.\mathrm{depth}$ for every `UPPProtocol` computing $F_{\mathrm{full}}$.
2. **Bit-cube `Cube b`:** $\mu^r 2^b \le \operatorname{signRank}(F_{\mathrm{cube}})\cdot (B_M + B_E)$ and $\lceil \log_2(\operatorname{signRank}(F_{\mathrm{cube}})) \rceil \le P.\mathrm{depth}$.
3. **Integer-weight top threshold circuits (`ThrOfLTF`):** Under the explicit gap hypothesis **`B_M + B_E < μ^r 2^b`**, every `ThrOfLTF` circuit $C$ computing $F_{\mathrm{cube}}$ obeys the exact non-strict inequality
   $$\mu^r 2^b - B_E \le C.\mathrm{weightSum} \cdot \bigl(\mathrm{stairConst}(2^b) + 1\bigr) \cdot B_M.$$

**Asymptotic scaling per additional child:** Because $B_E / \mu^r = r \cdot 2^{r-1} (C_{\text{pole}}\sqrt{p} + 1)$ dominates $B_M / \mu^r = C_{\text{pole}} r \sqrt{p} / \mu^r$ (since $2 > 1/\mu \approx 1.571$), increasing $r \to r + 1$ multiplies the dominant denominator ratio by $2(r + 1)/r$, so the sign-rank exponent drops by **slightly more than $1$ bit per additional child** ($1 + \log_2(1 + 1/r)$ bits, e.g. $\approx 1.044$ bits from $r = 32$ to $r = 33$, while the `THR_W` denominator scales like $\mu^{-r} r$ losing $\approx 0.652$ bits per child until $B_E$ approaches $\mu^r 2^b$).

### 3.4 Polymorphic Numeric Certificate Transfer, `MAJ` / Muroga `THR_s ∘ THR` Floors, & Public-Key / MuSig2 Transport
Setting $M_0 = 1000$ ($0.6362 < \mu_{1000} < 0.6364$), the polymorphic helper `multichild_numeric_cert_transfer` abstracts the 256/521-bit curve primes so that each of the 24 concrete `(curve, coord, r ∈ {2, 3, 4, 8, 16, 32})` flagships (`secp256k1_multichild_bip32_yParity_floors`, `secp256k1_multichild_bip32_xLsb_floors`, `p521_multichild_bip32_yParity_floors`, `p521_multichild_bip32_xLsb_floors`) reduces to four rational `norm_num` inequalities (`hcert_f`, `hcert_c`, `hcert_w`, `hcert_be`). From the `ThrOfLTF` weight-sum floor, `multichild_numeric_cert_transfer` then derives BOTH the `MajOfLTF` gate floor (`2^{w\_exp} < s`, since `MajOfLTF` embeds into `ThrOfLTF` with weight sum $s$) AND the unrestricted `RealThrOfLTF` (`THR_s ∘ THR`) gate floor ($s_{\mathrm{thr}} \le s$) via the 10 exact kernel-verified integer Muroga certificates `murogaWeightBound_track32_certs` ($s \in \{46, 51, 53, 55, 56, 93, 97, 99, 100, 101\}$).

Finally, `cofactor_one_multichild_xpub_and_musig2_transport` constructs the explicit group bijections $e : \mathbb{Z}/n\mathbb{Z} \xrightarrow{\sim} E(\mathbb{F}_p)$ ($k \mapsto k \cdot G$) and $P \mapsto c \cdot e^{-1}(P)$ ($c \neq 0$) on both full-group and `Cube w`-restricted public-key subsets, invoking `Track27.bijection_transport_floors` to transport **all 7 components** of any supplied `MultiChildConcreteFloors` tuple verbatim onto public-key `xpub` BIP-32 chains and fixed-coefficient MuSig2/FROST multi-nonce XOR parity. The named literal flagship `secp256k1_and_p521_multichild_xpub_and_musig2_floors` explicitly instantiates this transport at `r = 2` on literal `secp256k1` and `NIST P-521` (exporting full sign-rank, full `UPP`, & restricted `RealThrOfLTF` gate count for `xpub`, and full sign-rank & full `UPP` for MuSig2/FROST; all 7 components for every $r \in \{2, 3, 4, 8, 16, 32\}$ follow identically by composition).
