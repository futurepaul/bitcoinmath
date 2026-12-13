# Track 11 Proof Summary (`Track 6B`): Concrete `secp256k1` Group Wiring & Bombieri–Stepanov Steps 2–3

This document summarizes the mathematical proofs formalized in [`RhoFloor/Frontier/Track11.lean`](../../../RhoFloor/Frontier/Track11.lean) (`3,890` lines, exit code `0`, `0` errors, `0` warnings, `0` `sorry`, `0` custom `axiom`, `0` `native_decide`, all 30 headline theorems audited strictly on `[propext, Classical.choice, Quot.sound]`).

---

## Section 1. Unconditional Hasse Bound, Cofactor-1 Certificate, & Concrete `secp256k1` Wiring (Front 1)

### Theorem 1.1 (Hasse's Theorem & Cofactor-1 Certificate on Mathlib's `WeierstrassCurve.Affine.Point`)
Let $p \ge 5$ and $n \ge 3$ be primes, $W : y^2 = x^3 + a x + b$ a smooth short Weierstrass curve over $\mathbb{F}_p$ ($\Delta = -16(4a^3 + 27b^2) \ne 0$), and $G \in W(\mathbb{F}_p)$ with $G \ne \mathcal{O}$ and $n G = \mathcal{O}$.
1. **Point count (`shortWeierstrass_card_eq_sum_quadraticChar`):** Counting `O` plus the fiber $\{y \in \mathbb{F}_p : y^2 = x^3 + ax + b\}$ of size $1 + \chi(x^3 + ax + b)$ over each $x \in \mathbb{F}_p$ yields $|W(\mathbb{F}_p)| = p + 1 + \sum_{x \in \mathbb{F}_p} \chi(x^3 + ax + b)$.
2. **Hasse's Theorem (`shortWeierstrass_hasse_bound`):** Since $H(X) = X^3 + a X + b$ is monic of odd degree $3$, it is not a square in $\mathbb{F}_p[X]$ (`cubic_monic_deg3_not_isSquare`). Applying `WeilCharSumEngine.norm_sum_quadraticChar_eval_le` yields
   $$\bigl||W(\mathbb{F}_p)| - (p + 1)\bigr| \le (3 - 1)\sqrt{p} = 2\sqrt{p}.$$
3. **Cofactor `h = 1` & Cubic Non-Vanishing (`shortWeierstrass_cofactor_one_of_hasse`):** Since $n$ is prime, $G \ne \mathcal{O}$, and $n G = \mathcal{O}$, $\mathrm{ord}(G) = n \mid |W(\mathbb{F}_p)|$. Writing $|W(\mathbb{F}_p)| = h n$, the inequality $p + 1 + 2\sqrt{p} < 2n$ (checked algebraically in $\mathbb{N}$ as $p + 1 \le 2n$ and $4p < (2n - p - 1)^2$) forces $h = 1$, hence $|W(\mathbb{F}_p)| = n$ and $\langle G \rangle = W(\mathbb{F}_p)$. If $x^3 + ax + b = 0$ had a root $x \in \mathbb{F}_p$, then $(x, 0)$ would have exact order $2 \mid n$, contradicting odd prime $n \ge 3$.

### Theorem 1.2 (Real Group-Law 4-Element Shift Fiber & Concrete `secp256k1` Bridge)
Fix $c \in \mathbb{F}_p^\times$ and $d \in (\mathbb{Z}/n\mathbb{Z})^\times$, and let $R = d G = (x_R, y_R)$ ($y_R \ne 0$). For every $k_1 \in [1, n - 1]$ such that $k_2 = k_1 + d \pmod n$ is nonzero and $x(k_2 G) = x(k_1 G) + c$, let $P = k_1 G = (x, y)$:
- **Chord case ($x \ne x_R$):** Setting $\lambda = (y - y_R)/(x - x_R)$ in $\lambda^2 - x - x_R = x + c$ gives $(y - y_R)^2 = (2x + x_R + c)(x - x_R)^2$, hence $2 y y_R = F(x)$ (the exact cubic of `FixedGenWeilTransferFloor.weierstrass_shift_q4_universal`). Squaring and dividing by $(x - x_R)^2 \ne 0$ gives $Q_4(x; x_R) = 0$.
- **Doubling case ($x = x_R$):** Since $k_2 G \ne \mathcal{O}$, $y \ne -y_R$, so $P = R$. The universal identities $F(x_R) = 2(x_R^3 + a x_R + b) = 2 y_R^2$ and $Q_4(x_R; x_R) = (3x_R^2 + a)^2 - 4(x_R^3 + a x_R + b)(3x_R + c)$ show that BOTH $2 y y_R = F(x)$ AND $Q_4(x; x_R) = 0$ STILL hold at $P = R$!

Because $2 y_R \ne 0$, $y = F(x)/(2 y_R)$ is uniquely determined by $x$ for *every* $k_1 \in S$, so $k_1 \mapsto x(k_1 G)$ injects $S$ into the roots of the monic degree-4 polynomial `shiftQ4Poly`, proving $|S| \le 4$ (`shortWeierstrass_shift_fiber_le_four`). This assembles `weierstrassGroupToFixedGen` and instantiates Bitcoin's **`secp256k1`** (`secp256k1_card_eq_n`, `secp256k1_cubic_no_root`, `secp256k1_all_points_unique_smul_G`, `secp256k1FixedGen`, and `secp256k1_concrete_G_weil_transfer_floor`, which eliminates the abstract `E` record while explicitly retaining its five analytic Weil/Lang-sheaf hypotheses). $\square$

---

## Section 2. Pure-Abscissa `E1` (`3√p`) & `G4` (`12√p` / `9√p`) Discharge

### Theorem 2.1 (Universal Smooth Shifted-Cubic Non-Squareness — `smooth_shifted_cubic_prod_not_isSquare`)
For every prime $p \ge 5$, smooth depressed cubic $H_1(X) = X^3 + a X + b$ ($4a^3 + 27b^2 \ne 0$), and $c \ne 0$, put $H_2(X) := H_1(X + c)$. The explicit polynomial identity
$$-(18a X - 27b) H_1(X) + (6a X^2 - 9b X + 4a^2) H_1'(X) = 4a^3 + 27b^2 \ne 0$$
proves $H_1$ is separable, hence squarefree. If $H_1 H_2 = g^2$, squarefreeness forces $H_1 \mid g$, hence $H_2 = H_1 q^2$ with $\deg q = 0$ and $q^2 = 1$, forcing $H_2 = H_1$; comparing the $X^2$-coefficient gives $3c = 0$, contradiction. Thus $H_1 H_2$ is monic of degree $6$ and not a square in $\mathbb{F}_p[X]$.

Given any smooth `PrimeWeierstrassFixedGen p n` record `E` (supplied concretely for `secp256k1` by `secp256k1FixedGen`, and more generally by `weierstrassGroupToFixedGen` whenever a prime-order generator `G` satisfies $p + 1 + 2\sqrt{p} < 2n$), using the exact 2-to-1 abscissa sum identity $\sum_{k=1}^{n-1} F(x(kG)) = \sum_{x \in \mathbb{F}_p}(1 + \chi(H_1(x))) F(x)$ and `WeilCharSumEngine.norm_sum_quadraticChar_eval_mul_stdAddChar_le`:
- **Exact `E1` at $\alpha = 0, \eta = 0, \xi \ne 0$ (`langSheafElliptic_alpha0_eta0_unconditional`):** $\|\sum_{k=1}^{n-1} e_p(\xi x(kG))\| \le 3\sqrt{p}$.
- **Exact `G4` at $\alpha = \beta = \eta_1 = \eta_2 = 0, \xi \ne 0$ (`langSheafGenus4_alpha0_beta0_eta0_unconditional`):** Expanding $(1 + \chi(H_1(x)))(1 + \chi(H_2(x))) = 1 + \chi(H_1(x)) + \chi(H_2(x)) + \chi(H_1(x)H_2(x))$ gives $0 + 3\sqrt{p} + 3\sqrt{p} + 6\sqrt{p} = \mathbf{12\sqrt{p}}$.
- **2-shift pair count (`langSheafGenus4_pointCount_unconditional`):** At $\xi = 0$, $|N_c - p| \le 2\sqrt{p} + 2\sqrt{p} + 5\sqrt{p} = 9\sqrt{p}$. $\square$

---

## Section 3. Bombieri's (1973) Auxiliary-Function Engine, Concrete Genus-1 Instantiation, & Lang–Frobenius–Trace Sequence

### Theorem 3.1 (Bombieri 1973 for Arbitrary Genus $g$ — `BombieriCurveRing.bombieri_stepanov_point_bound_any_genus`)
Let $F$ be a finite field of characteristic $p$ with $|F| = Q^2$ ($Q = p^k$, $k \ge 1$), and let $R$ be an $F$-algebra integral domain with a pole-degree function $\deg_\infty : R \to \mathbb{N} \cup \{-\infty\}$ satisfying the ultrametric triangle inequality, multiplicativity, $\deg_\infty(c) = 0$ ($c \in F^\times$), and degree-1 residue field at $\infty$ (`degInf_cancel`). Put $\mathcal{L}(m) = \{a \in R : \deg_\infty(a) \le m\}$.
1. **Weierstrass non-gap basis (`exists_distinct_degInf_basis`):** Choosing one element $u_d$ for each non-gap $d \in S_m = \{d \le m : \exists a,\ \deg_\infty a = d\}$ gives a basis of $\mathcal{L}(m)$ with strictly distinct degrees and $\dim_F \mathcal{L}(m) = |S_m| \le m + 1$.
2. **Ultrametric Frobenius linear independence (`bombieri_frob_linIndep`):** If $u_i$ have distinct degrees $d_i < Q$, then the degrees $d_i + Q \deg_\infty(g_i)$ are pairwise distinct modulo $Q$, so $\sum_i u_i g_i^Q = 0 \implies \forall i,\ g_i = 0$ (zero Hasse derivatives!).
3. **Auxiliary function & point count:** For $Q > g^2 + 3g + 1$, take $D = Q - 1$, $L = Q + 2g$, $M = Q D + L = Q^2 + 2g$. Assuming Riemann–Roch lower bounds $\dim \mathcal{L}(D) \ge Q - g$ and $\dim \mathcal{L}(L) \ge Q + g + 1$, we have $(Q - g)(Q + g + 1) > Q^2 + 2g + 1 \ge \dim \mathcal{L}(M)$, yielding a nonzero matrix $(a_{ij})$ with $\sum_{i,j} a_{ij} u_i^Q v_j = 0$. Setting $W := \sum_i u_i (\sum_j a_{ij} v_j)^Q \in \mathcal{L}(D + Q L)$ gives:
   - $W \ne 0$ (by ultrametric Frobenius linear independence),
   - $\deg_\infty(W) \le D + Q L = Q^2 + (2g + 1) Q - 1$,
   - For every $F$-algebra homomorphism $P : R \to_F F$, $(P(W))^Q = P(\sum_{i,j} a_{ij} u_i^Q v_j) = 0$ (using $x^{Q^2} = x$ on $F$), hence $P(W) = 0$!
   By Bezout zero-counting, $|S| \le Q^2 + (2g + 1) Q - 1$. $\square$

### Theorem 3.2 (Concrete Genus-1 Elliptic Instantiation — `EllipticCoordRing.bombieri_elliptic_card_bounds`)
On the explicit coordinate ring $R_{c_{\mathrm{lead}}} = F[X] \times F[X]$ representing $F[X][Y]/(Y^2 - H(X))$ ($H(X) = c_{\mathrm{lead}}(X^3 + a X + b)$, $c_{\mathrm{lead}} \ne 0$), define $N(f, g) = f^2 - H g^2 \in F[X]$. Because $\deg(f^2)$ is even and $\deg(H g^2)$ is odd, $\deg_\infty(u) := \deg(N(u)) = \max(2\deg f, 2\deg g + 3)$ immediately makes $R_{c_{\mathrm{lead}}}$ an integral domain satisfying all `BombieriCurveRing` axioms with exact non-gaps $\{0, 2, 3, \dots, m\}$, hence $\dim_F \mathcal{L}(m) = m$ for all $m \ge 1$ (`ellBombieri_finrank_eq`). Moreover, if both $(x, y)$ and $(x, -y)$ ($y \ne 0$) kill $W = (f, g)$, then $(X - x) \mid f, g$, so $(X - x)^2 \mid N(W)$, proving Bezout zero-counting via `card_roots'`. Applying Theorem 3.1 to both $c_{\mathrm{lead}} = 1$ ($E$) and a non-square $c_{\mathrm{lead}} = d$ ($E_d$), and using $|E_{\mathrm{aff}}(F)| + |E_{d,\mathrm{aff}}(F)| = 2|F|$, gives $\bigl||E(\mathbb{F}_{p^{2k}})| - (p^{2k} + 1)\bigr| \le 3 p^k$ directly for all prime $p \ge 5$, $k \ge 1$, $p^k \ge 6$, and smooth $(a, b)$ ($\Delta \ne 0$). $\square$

### Theorem 3.3 (Exact Lang–Frobenius–Trace Sequence, `(U_z, B_z)` Bridge, & Galois-Twist Cancellation)
Over any finite extension $K/\mathbb{F}_p$ ($|K| = p^m$), Frobenius defines `frobPt : W(K) →+ W(K)`, the Lang isogeny `langPt := frobPt - id`, and `tracePt m := ∑_{i < m} frobPt^[i]`.
1. **Exact kernel (`ker_langPt_eq_range_baseChange`):** `ker langPt = W(𝔽_p)` via `frob_fix_iff_mem_zmod` ($X^p - X$ has at most $p$ roots).
2. **Exact sequence (`lang_exact_sequence_of_not_dvd`):** Whenever $|W(\mathbb{F}_p)| = n$ is prime and $n \nmid m$, $m \cdot \mathrm{id}$ is bijective on $W(\mathbb{F}_p)$, forcing $\mathrm{im}(\mathrm{Tr}_m) = W(\mathbb{F}_p)$, $|\mathrm{im}(L)| = |W(K)|/n = |\ker(\mathrm{Tr}_m)|$, hence $\mathrm{im}(L) = \ker(\mathrm{Tr}_m)$ and exact Lang fiber counts $|\{Q \in W(K) : L(Q) = P - R_0\}| = n \cdot \mathbf{1}[\mathrm{Tr}_m(P) = m R_0]$.
3. **Bridge to Track 6's `(U_z, B_z)` (`langPt_bridge_to_langPolyU_and_B`):** Connects `langPt Q = .some z y_z _` to `bsLangPolyU` and `bsLangPolyB` on Mathlib's `WeierstrassCurve.Affine.Point` over every extension $K/\mathbb{F}_p$, requiring $Y^p \ne Y$ in both directions: the forward direction proves $U_z(Y) = 0$ and the ordinate formula $y_z = ((W^p + W)/(Y^p - Y))(Y^p - z) - W^p$ (without asserting existence of a $B_z$ root in $K$), while the reverse direction requires $U_z(Y) = 0$, a root $S \in K$ of $B_z(S) = 0$, and $H(z) \ne 0$ to construct $Q \in W(K)$ with $x(Q) = Y$ and $\mathrm{langPt}(Q) = (z, S^p - S)$.
4. **Galois-twist cancellation (`galois_twist_upper_to_charSum_and_lower`):** For any real twist counts $N(g) \le M$ ($g \in \iota$) and nontrivial unit character $\chi$ ($\sum_g \chi(g) = 0$), writing $\sum N(g)\chi(g) = -\sum (M - N(g))\chi(g)$ gives $\|\sum N(g)\chi(g)\| \le |\iota| M - \sum N(g)$ AND $N(g_0) \ge \sum N(g) - (|\iota| - 1) M$ for every $g_0 \in \iota$. $\square$

---

## Section 4. Bombieri–Stepanov Step 3 Power-Sum Root Descent & Master Assembly

### Theorem 4.1 (Two-Sided Cesàro & One-Sided Dirichlet Simultaneous Approximation Descent)
Let $R$ be a finite multiset in $\mathbb{C}$, $p \ge 1$, $d_0 \ge 1$, $A \in \mathbb{R}$, $k_0 \in \mathbb{N}$.
1. **Two-sided Cesàro (`norm_le_sqrt_of_power_sum_arithProg_bound`):** If $\|\sum_{\omega \in R} \omega^{d_0 k}\| \le A (\sqrt{p})^{d_0 k}$ for all $k \ge k_0$, then $\forall \omega \in R,\ \|\omega\| \le \sqrt{p}$ and $\|\sum_{\omega \in R} \omega\| \le |R| \sqrt{p}$.
2. **One-sided Dirichlet simultaneous approximation (`norm_le_sqrt_of_one_sided_power_sum_bound`):** Even if only the **one-sided** bound $\mathrm{Re}(\sum_{\omega \in R} \omega^{d_0 k}) \le A (\sqrt{p})^{d_0 k}$ holds for all $k \ge k_0$, we STILL get $\forall \omega \in R,\ \|\omega\| \le \sqrt{p}$ and $\|\sum_{\omega \in R} \omega\| \le |R|\sqrt{p}$!
   *Proof:* Suppose $M := \max_{\omega \in R} \|\omega\| > \sqrt{p}$, split $R = S + T$ into maximal-radius roots ($\|\omega\| = M$) and strictly smaller roots ($\|\omega\| \le M' < M$). Partition $[-1, 1]^2 \subset \mathbb{C}$ into an $11 \times 11$ grid of side $1/5$: any two unit-modulus numbers in the same cell differ by at most $\sqrt{2}/5 < 1/2$. For any large $K_{\mathrm{big}} \ge \max(1, k_0)$, pigeonhole on the $121^{|S|}$ grid cells for $t \mapsto (u_\omega^{K_{\mathrm{big}} t})_{\omega \in S}$ ($u_\omega = \omega^{d_0}/M^{d_0}$) produces $s \ge 1$ such that at $k = K_{\mathrm{big}} s \ge k_0$, every $\omega \in S$ satisfies $\|u_\omega^k - 1\| \le 1/2$, hence $\mathrm{Re}(u_\omega^k) \ge 1/2$. Dividing $\mathrm{Re}(\sum \omega^{d_0 k}) \le A(\sqrt{p})^{d_0 k}$ by $M^{d_0 k}$ gives $1/2 \le (|T| + |A| + 1)\,\rho^{K_{\mathrm{big}}}$ where $\rho = \max(M'/M, \sqrt{p}/M) < 1$, impossible for large $K_{\mathrm{big}}$.
3. **Master Assembly (`bombieri_stepanov_langSheaf_master_assembly`):** Combines `galois_twist_upper_to_charSum_and_lower` and Theorem 4.1 to prove $\|S(1)\| \le D\sqrt{p}$ with zero constant loss from Fence 1 (`L`-polynomial degree $\le D$) and all five twist-family obligations in Fence 2 across every $k \ge k_0$ (including extension degrees where $n \mid d_0 k$, which are excluded by `lang_exact_sequence_of_not_dvd`): individual twist upper bounds $N(g) \le (\sqrt{p})^{2 d_0 k} + C(\sqrt{p})^{d_0 k}$, uniform aggregate lower bound $|\iota|((\sqrt{p})^{2 d_0 k} - C_0(\sqrt{p})^{d_0 k}) \le \sum_g N(g)$, unit-modulus zero-sum character ($\|\chi(g)\| = 1, \sum_g \chi(g) = 0$), and exact normalized Fourier representation $S(d_0 k) = |\iota|^{-1}\sum_g N(g)\chi(g)$. $\square$
