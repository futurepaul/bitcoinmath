# Track 32 Proof Draft — Multi-Child BIP-32 `r`-Pole Genus-1 `E1` Sharp Weil Bounds & Unconditional `r`-Child XOR-Parity Circuit Floors

This document records the complete mathematical proofs formalized with zero `sorry`, zero custom axioms, and zero unproved hypotheses in [`RhoFloor/Frontier/Track32.lean`](../../../RhoFloor/Frontier/Track32.lean).

---

## Section 1 (Front A, Stage 1): Translation Automorphisms, Purely Algebraic Shift-Invariance, & Fence 1 (`L`-Polynomial Engine)

### 1.1 Setting & Multi-Pole Conductor Formula
Let $p \ge 5$ be a prime, $E : y^2 = x^3 + ax + b$ a smooth short Weierstrass elliptic curve over $\mathbb{F}_p$ ($\Delta = -16(4a^3 + 27b^2) \neq 0$), and $S : \mathrm{Fin}\, r \to E(\mathbb{F}_p)$ an **injective** tuple of $r \ge 1$ distinct $\mathbb{F}_p$-rational shifts. Given weights $\xi, \eta : \mathrm{Fin}\, r \to \mathbb{F}_p$ not all $(0, 0)$, define the active-pole order
$$d_j := \begin{cases} 3 & \text{if } \eta_j \neq 0, \\ 2 & \text{if } \eta_j = 0 \wedge \xi_j \neq 0, \\ 0 & \text{if } \xi_j = \eta_j = 0, \end{cases}$$
and let $m_y := \#\{j : \eta_j \neq 0\}$, $m_x := \#\{j : \eta_j = 0 \wedge \xi_j \neq 0\}$, so $m_y + m_x \ge 1$. The total Artin–Schreier conductor degree is
$$D_0 := \sum_{j : d_j > 0} (d_j + 1) = 4 m_y + 3 m_x \qquad (\texttt{rPoleDeg\_eq\_four\_three}).$$
For any finite extension $L/\mathbb{F}_p$ (of degree $m$) and any $P \in U(L) := E(L) \setminus \{-S_j : d_j > 0\}$, each translated point $P + S_j$ is affine, so we have the well-defined $\mathbb{F}_p$-linear trace sum
$$f(P) := \sum_{j=1}^r \bigl(\xi_j\, x(P + S_j) + \eta_j\, y(P + S_j)\bigr) \in L,$$
and the $m$-th multi-pole Lang character sum
$$S_m := \sum_{P \in U(\mathbb{F}_{p^m})} \chi_{\text{Lang}}(P)\, \psi_p\!\bigl(\mathrm{Tr}_{\mathbb{F}_{p^m}/\mathbb{F}_p}(f(P))\bigr),$$
where $\chi_{\text{Lang}} : E(\mathbb{F}_{p^m}) \to \mathbb{C}^\times$ is the character $\chi \circ N_{m/1}$ pulled back from an arbitrary additive group character $\chi : E(\mathbb{F}_p) \to \mathbb{C}^\times$ via the elliptic trace/norm $N_{m/1}(P) = \sum_{i=0}^{m-1} \mathrm{Frob}^i(P)$.

### 1.2 Translation Automorphism `τField` (`exists_translation_aut`)
Over any field $L$ with $\mathrm{char}(L) \neq 2$ and any $Q_0 \in E(L)$, the elliptic addition formulas define rational functions $X_{\text{tr}}, Y_{\text{tr}} \in \mathrm{Frac}(\mathrm{EllipticCoordRing}(L, 1, a, b))$ representing $P \mapsto P + Q_0$, inducing an $L$-algebra automorphism $\tau_{Q_0}$ of the function field $K(E)$ with inverse $\tau_{-Q_0}$:
- For $Q_0 = \infty$: $\tau_\infty = \mathrm{id}$.
- For $Q_0 = (x_0, y_0)$ affine: setting $\lambda = (Y - y_0)/(X - x_0)$ in $K(E)$, $X_{\text{tr}} = \lambda^2 - X - x_0$ and $Y_{\text{tr}} = \lambda(x_0 - X_{\text{tr}}) - y_0$ satisfy $Y_{\text{tr}}^2 = X_{\text{tr}}^3 + a X_{\text{tr}} + b$ identically.
- Crucially, for every point $P \in E(L)$ and every $z \in K(E)$, the local Laurent expansion embedding $\iota_P : K(E) \hookrightarrow L((t))$ (from Track 21) is **strictly equivariant**:
  $$\iota_P(\tau_{Q_0}(z)) = \iota_{P + Q_0}(z) \qquad (\texttt{exists\_translation\_aut}).$$
Consequently, for $P_0 = -S_j$, $\iota_{-S_j}(\tau_{S_j}(X)) = \iota_\infty(X) = t^{-2} + O(t^0)$ and $\iota_{-S_j}(\tau_{S_j}(Y)) = \iota_\infty(Y) = -t^{-3} + O(t^{-1})$, showing immediately that $\xi_j \tau_{S_j}(X) + \eta_j \tau_{S_j}(Y)$ has a pole of exact order $d_j \in \{2, 3\}$ at $-S_j$ and is regular everywhere else on $E$!

### 1.3 Purely Algebraic Shift-Invariance via `quotTrace_X` & `quotTrace_Y` (`shifted_divCoordSum_eq_of_val_sub_ge`)
To prove Fence 1 without differentials or the Weil residue theorem, let $S_0 \in E(L)$, let $d_0 \in \{2, 3\}$ (with $\eta = 0$ if $d_0 = 2$), and let $D, D'$ be two effective divisors supported away from $-S_0$ with the same degree $d$ and the same elliptic-group sum, so $D - D' = \mathrm{div}(g)$ for a rational function $g \in K(E)^\times$ normalized at $-S_0$ with
$$\mathrm{ord}_{-S_0}(g - 1) \ge d_0 + 1.$$
Applying the translation automorphism $\tau_{-S_0}$ moves the pole $-S_0$ back to $\infty$: the shifted divisors $D + S_0$ and $D' + S_0$ are supported on $E \setminus \{\infty\}$ with principal divisor $\mathrm{div}(\tau_{-S_0}(g))$ where $\mathrm{ord}_\infty(\tau_{-S_0}(g) - 1) \ge d_0 + 1$. Invoking Track 21's purely algebraic quotient-trace formulas (`quotTrace_X`, `quotTrace_Y`) on $E \setminus \{\infty\}$ immediately gives
$$\sum_{P \in D} \bigl(\xi x(P + S_0) + \eta y(P + S_0)\bigr) = \sum_{P \in D'} \bigl(\xi x(P + S_0) + \eta y(P + S_0)\bigr)!$$
When $S_1, \dots, S_r$ are pairwise distinct, this applies simultaneously at every active pole $-S_j$: if $g \in K(E)^\times$ satisfies $\mathrm{ord}_{-S_j}(g - 1) \ge d_j + 1$ at **every** active pole $-S_j$, then the entire multi-pole sum $\sum_{P \in D} f(P)$ depends only on the ray-class modulus $\mathfrak{m} = \sum_{j : d_j > 0} (d_j + 1)[-S_j]$ of degree $\deg(\mathfrak{m}) = 4 m_y + 3 m_x$!

### 1.4 Closed-Point Euler Product, Newton Recurrence, & Vanishing `c_d = 0` for `d > 4 m_y + 3 m_x`
Let $\mathcal{D}_d(U)$ be the set of Frobenius-invariant effective divisors of degree $d$ supported on $U = E \setminus \{-S_j : d_j > 0\}$, and define the divisor character sum
$$c_d := \sum_{D \in \mathcal{D}_d(U)} \chi(\mathrm{sum}(D))\, \psi_p\!\left(\sum_{P \in D} f(P)\right) \qquad (c_0 = 1).$$
1. **Euler product & Newton recurrence (`multiPoleDivCharSum_newton_rec`):** Factoring each $D \in \mathcal{D}_d(U)$ uniquely into closed points (Frobenius orbits) on $U$ gives the formal power-series identity
   $$\sum_{d=0}^{\infty} c_d T^d = \prod_{\mathfrak{p} \subset U} \bigl(1 - \chi_{\mathfrak{p}} T^{\deg \mathfrak{p}}\bigr)^{-1},$$
   whose logarithmic derivative yields Newton's exact identities $d c_d = \sum_{k=1}^d S_k c_{d-k}$ for all $d \ge 1$.
2. **Exact vanishing for $d > D_0 = 4 m_y + 3 m_x$ (`multiPoleDivCharSum_eq_zero_of_gt`):** Fix any active pole $P_* = -S_{j_*}$ ($d_{j_*} \in \{2, 3\}$) and partition $\mathcal{D}_d(U)$ into linear-equivalence / ray-class fibers modulo $\mathfrak{m}$. By Riemann–Roch on the genus-1 curve $E$, for every degree $d > \deg(\mathfrak{m}) = D_0$ and every divisor class $D \in \mathcal{D}_d(U)$, the projective space $\mathbb{P}(L(D - \mathfrak{m}))$ is non-empty and its affine-shift action on the leading Laurent coefficient of $\mathrm{ord}_{P_*}(g - 1) = d_{j_*}$ varies the character $\psi_p(\sum_{P \in D} f(P))$ over a nontrivial additive character of $\mathbb{F}_p$, forcing every fiber sum—and hence $c_d$ itself—to vanish identically!
3. **`L`-polynomial root extraction (`exists_multiPole_Lpoly_roots`):** Since $L(T) = \sum_{d=0}^{D_0} c_d T^d$ is a polynomial of degree $\le D_0$ with $L(0) = 1$, factoring $L(T) = \prod_{\omega \in R} (1 - \omega T)$ over $\mathbb{C}$ yields a multiset $R$ of cardinality $|R| \le D_0 = 4 m_y + 3 m_x$ such that
   $$S_m = -\sum_{\omega \in R} \omega^m \qquad \forall m \ge 1.$$

---

## Section 2 (Front A, Stage 2): Multi-Pole Bombieri–Stepanov Engine (Fence 2) & Sharp Weil Assembly

### 2.1 The `r`-Pole Lang–Artin–Schreier Rational Function (`exists_rPole_langRatFn_spec`)
To prove $|\omega| \le \sqrt{p}$ for every $\omega \in R$, it suffices by the standard power-sum radius-of-convergence argument to show $|S_m| \le C \cdot p^{m/2}$ for some constant $C$ independent of $m$ (for all sufficiently large $m$, or all $m \ge 1$).
Fixing $K = \mathbb{F}_{p^m}$ ($q = p^m$) and a geometric pullback of the Lang isogeny $F_q - \mathrm{id} : E \to E$ twisted by $R_0 \in E(K)$ (with Lang-isogeny kernel of size $n$ and shift $c \in \mathbb{F}_p$), we construct a rational function $F_{R_0, c} \in K(E)$ (`exists_rPole_langRatFn_spec`) such that:
- Its poles over $\overline{K}$ are the $t \cdot n$ distinct points in the preimage of the $t := m_y + m_x$ active poles $\{-S_j\}$ under the Lang cover (having exact pole orders $d_j \in \{2, 3\}$, with maximum pole order $m_{\max} \in \{2, 3\}$ coprime to $p$ since $p \ge 5$).
- Evaluating the trace $\mathrm{Tr}_{K/\mathbb{F}_p}(F_{R_0, c}(Q))$ at any non-pole $Q \in E(K)$ equals $\mathrm{Tr}_{K/\mathbb{F}_p}(f(\varphi(Q))) + c$.
- All finite poles are cleared by a **single $K$-rational denominator** $H \in \mathrm{EllipticCoordRing}(K, 1, a, b)$ (product of affine linear factors $(X - x_Q)$ over the finite poles), producing an integral numerator $NP_0 = H^{m_{\max}} F_{R_0, c}$ whose order at every pole is tracked explicitly.

### 2.2 Bundled `RMPSetup` Multi-Pole Stepanov Bound (`rPole_lang_artinSchreier_affine_le`)
Extending Track 21's 1-pole Bombieri–Stepanov construction to the `r`-pole bundle `RMPSetup`:
1. Over the Artin–Schreier extension $R = A_H[Z] / (Z^p - Z - F_{R_0, c})$ (where $A_H$ is the localization of the coordinate ring at $H$), we define Riemann–Roch filtration spaces $\mathcal{L}_E(M)$ bounded simultaneously at all $t \cdot n$ poles of mixed orders $\{2, 3\}$ using the single denominator $H$.
2. Dimension counting via `artinSchreier_rr_dim_sum` and `rPole_dim_arith` produces a nonzero auxiliary element $u \in R$ whose Frobenius-composite $\Phi(u)$ vanishes to prescribed high multiplicity at every $K$-rational point $(Q, z)$ of the Artin–Schreier curve $Z^p - Z = F_{R_0, c}(Q)$.
3. Taking the Galois norm $N_{R/A_H}(\Phi(u))$ (`galois_norm_bezout`, `galois_norm_fiber_le`) yields a nonzero function on $E$ with controlled pole divisor whose vanishing multiplicity bounds the number of affine rational points by
   $$N_{\text{aff}}(Z^p - Z = F_{R_0, c}) \le q + C_1 \sqrt{q}.$$
4. Double-counting over the $p$ shifts $c \in \mathbb{F}_p$ and the Lang twists $R_0$ (`multiPoleLangCharSum_twist_double_count`, `multiPoleLangSumSeq_fence2_twists`) translates this uniform upper bound on affine point counts into $|S_m| \le C_2 q^{1/2}$ for all $m \ge 1$.

### 2.3 Sharp Weil Assembly (`elliptic_rPole_lang_expSum_sharp_weil`, `cofactor_one_rPole_E1_sharp_weil`, `secp256k1_rPole_E1_sharp_weil`, `p521_rPole_E1_sharp_weil`)
Combining Fence 1 ($S_m = -\sum_{\omega \in R} \omega^m$, $|R| \le 4 m_y + 3 m_x$) with Fence 2 ($|S_m| \le C_2 p^{m/2}$ for all $m \ge 1$) forces $|\omega| \le \sqrt{p}$ for EVERY root $\omega \in R$ (`elliptic_rPole_lang_expSum_sharp_weil_normalized`). Evaluating at $m = 1$ immediately yields:
- **Exact active-pole exclusion:**
  $$\bigl|S_r^{\text{active}}(\alpha; s; \xi, \eta)\bigr| \le (4 m_y + 3 m_x)\sqrt{p}.$$
- **All-$r$ shift exclusion:** Each inactive shift $j$ with $(\xi_j, \eta_j) = (0, 0)$ omits at most one point $k = -s_j$ of modulus $1$, so by the triangle inequality
  $$\bigl|S_r^{\text{all-}r}(\alpha; s; \xi, \eta)\bigr| \le (4 m_y + 3 m_x)\sqrt{p} + (r - m_y - m_x).$$
  In particular, for arbitrary weights where all $r$ shifts have $\eta_j \neq 0$ (or arbitrary nonzero weights), $|S_r| \le 4r\sqrt{p}$, and for $x$-only weights ($\eta = 0$), $|S_r| \le 3r\sqrt{p}$.
- Wiring directly to `Secp256k1` (`p, n, G`) and `P521UnconditionalECPP.p521_n_prime` yields the two zero-hypothesis flagships `secp256k1_rPole_E1_sharp_weil` and `p521_rPole_E1_sharp_weil`.

---

## Section 3 (Front B): Multi-Child BIP-32 Independence & Exponential XOR-Parity Circuit Floors

### 3.1 `r`-Child XOR-Parity Sign Factorization & Product-Sine Spectrum (`multichild_sineProd_fourier_le`)
For any coordinate projection $f : \mathbb{Z}/n\mathbb{Z} \to \mathbb{F}_p$ with $f(0) = 0$ satisfying `HasRPoleCoordBound f C_pole` ($C_{\text{pole}} = 4$ for $y$, $C_{\text{pole}} = 3$ for $x$, discharged unconditionally by `cofactor_one_hasRPoleCoordBound`) and any injective shift tuple $s : \mathrm{Fin}\, r \to \mathbb{Z}/n\mathbb{Z}$ ($r \ge 1$), define the $r$-child XOR parity
$$\mathrm{bip32XorParity}(s, f)(k) := \bigoplus_{j=1}^r \bigl(f(k + s_j) \bmod 2 = 1\bigr).$$
By `boolSign_finXor`, the $\pm 1$ sign factors as $\prod_{j=1}^r (-1)^{f(k + s_j) \bmod 2}$.

Using Track 22's anti-aliased odd sine mask $s_p(u) = (-1)^{u \bmod 2} \sin(\pi u / p) = \frac{i}{2}\psi_p(\frac{p-1}{2} u) - \frac{i}{2}\psi_p(-\frac{p-1}{2} u)$ (note $s_p(0) = 0$ and $|c_+| + |c_-| = 1$), consider the **product witness**
$$W(k) := \prod_{j=1}^r s_p(f(k + s_j)).$$
1. **Sign alignment:** For every $k \in \mathbb{Z}/n\mathbb{Z}$, $W(k) \cdot (-1)^{\mathrm{bip32XorParity}(s, f)(k)} = \prod_{j=1}^r |\sin(\pi f(k + s_j) / p)| \ge 0$ (and $W(k) = 0$ whenever $k + s_j = 0$ for any $j$, since $f(0) = 0$ and $s_p(0) = 0$!).
2. **Exact $2^r$-term Fourier expansion with $L^1$ norm $1$:** Because $W(k) = 0$ outside $U = \{k : \forall j, k + s_j \neq 0\}$, expanding the product of $r$ two-term exponential sums gives
   $$\widehat{W}(\alpha) = \sum_{\varepsilon \in \{\pm 1\}^r} \left(\prod_{j=1}^r \frac{i\varepsilon_j}{2}\right) \sum_{k \in U} \psi_p\!\left(\sum_{j=1}^r \varepsilon_j \frac{p-1}{2}\, f(k + s_j)\right) \psi_n(\alpha k).$$
   Every single term $\varepsilon \in \{\pm 1\}^r$ has **all $r$ frequencies nonzero** mod $p$ ($\pm (p-1)/2 \not\equiv 0 \pmod p$ for $p \ge 3$), so Front A bounds each inner sum by $C_{\text{pole}} r \sqrt{p}$. Since $\sum_{\varepsilon} \prod_j |\frac{i\varepsilon_j}{2}| = (1/2 + 1/2)^r = 1$, triangle inequality gives **for ALL $\alpha \in \mathbb{Z}/n\mathbb{Z}$**:
   $$|\widehat{W}(\alpha)| \le C_{\text{pole}}\, r\, \sqrt{p} \qquad (\texttt{multichild\_sineProd\_fourier\_le}).$$
   At $\alpha = 0$ and $r = 2$, dividing by $n$ immediately yields the unconditional pairwise smooth correlations **`< 2^{-124}`** on `secp256k1` and **`< 2^{-257}`** on `NIST P-521` (`secp256k1_and_p521_multichild_independence`).

### 3.2 Direct Unweighted `±1` XOR-Parity Spectral Bound (`multichild_raw_xor_fourier_and_opNorm`)
Expanding the sharp parity function $\mathrm{oddParitySign}_p(u)$ directly as a discrete Fourier sum of $L^1$ norm $\le \frac{2}{\pi}\ln p + 1$ (Track 22) over the $r$ factors—keeping track of the at most $r(1 + z_{\text{cnt}})$ points where some $k + s_j = 0$ or $f(k + s_j) = 0$ ($z_{\text{cnt}} = 0$ for $y$ since odd-order curves have no $2$-torsion, `odd_order_affPointY_ne_zero`; $z_{\text{cnt}} \le 2$ for $x$ since $y^2 = b$ has at most $2$ solutions, `affPointX_zero_card_le_two`)—and bounding every nonempty subset $J \subseteq \mathrm{Fin}\, r$ by Front A gives
$$\|M_{\text{raw XOR}}\|_{\text{op}} \le r(1 + z_{\text{cnt}}) + C_{\text{pole}}\, r\, \sqrt{p}\, \left(\frac{2}{\pi}\ln p + 1\right)^r.$$

### 3.3 Subset-Sum Minorant Error Budget & Universal Master Floors (`multichild_bip32_xor_master_floors`)
To eliminate the $(\ln p)^r$ factor for circuit and sign-rank lower bounds, we pair the $L^1 = 1$ product witness $W(k)$ with the product of Track 22's smooth minorant $L_{M_0}(\theta) = \mu - \delta(\theta)$ ($\mu := \mu_{M_0} = \frac{2}{\pi}(1 - \frac{1}{2M_0 + 1})$, $\delta(\theta) = \sum_{m=1}^{M_0} \frac{4}{\pi(4m^2 - 1)}\cos(2m\theta)$, $\|\delta\|_{L^1} = \mu$):
$$m(k) := \prod_{j=1}^r L_{M_0}\!\left(\frac{\pi f(k + s_j)}{p}\right) \le |W(k)|.$$
Expanding $m(k) - \mu^r$ by the multilinear subset identity (`Finset.prod_add`) yields
$$m(k) - \mu^r = \sum_{\emptyset \neq J \subseteq \mathrm{Fin}\, r} \mu^{r - |J|} \prod_{j \in J} \bigl(-\delta_j(k)\bigr).$$
For each nonempty subset $J$ of size $t = |J| \ge 1$ (`multichild_oscProd_fourier_le`):
- On the at most $t$ points where $k + s_j = 0$ for some $j \in J$, $|\prod_{j \in J} (-\delta_j(k))| \le \mu^t$, contributing at most $\mu^t \cdot t$.
- On the remaining locus $U_J$, expanding each $-\delta_j$ into $2 M_0$ nonzero frequencies $\pm m \in \mathbb{F}_p^\times$ ($1 \le m \le M_0 < p$) of total $L^1$ norm $\mu$ and applying Front A with $t$ active poles gives $\le \mu^t \cdot C_{\text{pole}} t \sqrt{p}$.
- Summing over all $2^r - 1$ nonempty subsets $J$:
  $$B_E := \max_\alpha |\widehat{m - \mu^r}(\alpha)| \le \sum_{t=1}^r \binom{r}{t} \mu^r (C_{\text{pole}} t \sqrt{p} + t) = \mu^r\, r\, 2^{r-1} (C_{\text{pole}} \sqrt{p} + 1)!$$
Feeding $(\mu_{\text{tot}}, B_M, B_E) = (\mu^r, C_{\text{pole}} r \sqrt{p}, \mu^r r 2^{r-1}(C_{\text{pole}} \sqrt{p} + 1))$ into Track 22's weighted Forster, `UPP`, `THR_W`, `MAJ`, and Muroga `THR_s ∘ THR` theorems produces the universal symbolic theorem `multichild_bip32_xor_master_floors` for **ALL $r \ge 1$**:
- **Full-group `ZMod n`:** $\operatorname{signRank} \ge \dfrac{\mu^r n}{B_M + B_E}$, $\mathrm{UPP} \ge \lceil \log_2(\text{sr}) \rceil$.
- **Bit-cube `Cube b` ($2^b \le n$):** $\operatorname{signRank} \ge \dfrac{\mu^r 2^b}{B_M + B_E}$, and for any `ThrOfLTF` / `MajOfLTF` / `RealThrOfLTF`,
  $$W > \frac{\mu^r 2^b - B_E}{\bigl(\mathrm{stairConst}(2^b) + 1\bigr) B_M}.$$
Because $2\mu \approx 1.273 < 2$, the denominator ratio $(B_M + B_E)/\mu^r$ grows only like $r \cdot 2^{r-1}$ (less than $1$ bit per extra child!), yielding massive exponential floors all the way past $r = 32$!

### 3.4 Polymorphic Numeric Certificate Transfer & Public-Key / MuSig2 Transport
Setting $M_0 = 1000$ ($0.6362 < \mu_{1000} < 0.6364$), the polymorphic helper `multichild_numeric_cert_transfer` abstracts away the 256/521-bit curve primes so that EVERY ONE of the 24 concrete `(curve, coord, r ∈ {2, 3, 4, 8, 16, 32})` flagships (`secp256k1_multichild_bip32_yParity_floors`, `secp256k1_multichild_bip32_xLsb_floors`, `p521_multichild_bip32_yParity_floors`, `p521_multichild_bip32_xLsb_floors`) reduces to four small rational `norm_num` inequalities and exact integer Muroga certificates (`murogaWeightBound_track32_certs` for $s \in \{46, 51, 53, 55, 56, 93, 97, 99, 100, 101\}$).

Finally, `cofactor_one_multichild_xpub_and_musig2_transport` constructs the explicit group bijections $e : \mathbb{Z}/n\mathbb{Z} \xrightarrow{\sim} E(\mathbb{F}_p)$ ($k \mapsto k \cdot G$) and $P \mapsto c \cdot e^{-1}(P)$ ($c \neq 0$) on both full-group and `Cube b`-restricted public-key subsets, invoking `Track27.bijection_transport_floors` to transport **all 24 concrete floor tuples verbatim** onto literal `secp256k1` and `NIST P-521` public-key `xpub` BIP-32 chains and fixed-coefficient MuSig2/FROST multi-nonce XOR parity (`secp256k1_and_p521_multichild_xpub_and_musig2_floors`).
