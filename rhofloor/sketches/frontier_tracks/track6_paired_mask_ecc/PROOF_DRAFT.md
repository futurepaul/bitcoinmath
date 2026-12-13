# Track 6 Proof Summary: Anti-Aliased Paired-Mask `secp256k1` Floors, Raph-Levien Plateau, Anti-Aliasing Conservation Walls & Bombieri–Stepanov `(U_z, B_z)` Foundation

This document is a **concise mathematical summary** of the core witness constructions, character-sum reductions, anti-aliasing conservation walls, and Bombieri–Stepanov `(U_z, B_z)` algebraic proofs formalized in [`RhoFloor/Frontier/Track6.lean`](../../../RhoFloor/Frontier/Track6.lean) (`8,117` lines, exit code `0`, zero `sorry`, zero custom `axiom`, zero `native_decide`, zero warnings). For the complete machine-checked proofs of the inherited two-party Gram / Forster sign-rank, weighted bias-aware staircase / Muroga threshold, `d`-party box-norm / circuit transfer, and compressed-key inheritance steps, see [`RhoFloor/Frontier/Track6.lean`](../../../RhoFloor/Frontier/Track6.lean) directly.

> **Explicit Model & Hypothesis Boundary:** Every curve-observable theorem in `Track6.lean` works over the abstract fixed-generator enumeration record `E : PrimeWeierstrassFixedGen p n` (imported from `RhoFloor.FixedGenWeilTransferFloor`, which abstracts symmetry, coverage, cubic non-vanishing on $\mathbb{F}_p$, and the 4-element shift fiber; not yet wired to the literal group homomorphism $k \mapsto kG$ on Bitcoin's concrete generator `G`), and `secp256k1_langPolyU_B_foundation` takes `E`, `(ha0 : E.a_c = 0)`, `(hb7 : E.b_c = 7)` explicitly. Every analytic curve exponential-sum bound (`HasLangSheafGenus4Bound`, `HasLangSheafEllipticBound`, `HasLangSheaf4ShiftBound`) is taken strictly as an explicit theorem hypothesis.

---

## Section 1. Paired-Sine & Raph-Levien `c = 1/10` Witnesses and Exact `|T|` Minorants

Let $E$ be a `PrimeWeierstrassFixedGen p n` ($p \ge 5, n \ge 3$ odd primes) with Weierstrass cubic $H(x) := x^3 + a_c x + b_c$ and valid-abscissa set $V = \{x \in \mathbb{F}_p : \chi(H(x)) = 1\}$, where $\chi = \texttt{quadraticChar}\ (\mathbb{Z}/p\mathbb{Z})$.

### Definition 1.1 (Single-Modulus Sine Mask, Paired-Sine Witness & Raph-Levien `c = 1/10` Plateau)
For any odd integer $q \ge 3$ and $t \in \mathbb{Z}/q\mathbb{Z}$, define:
$$s_q(t) := -\sin\!\left(\frac{2\pi ((q - 1)/2) t_{\mathrm{val}}}{q}\right).$$
By `FixedGenWeilTransferFloor.fixed_gen_sin_sign_eq_lsb`, for $1 \le k \le q - 1$, $s_q(k) = (-1)^k \sin(\pi k/q)$ with $\sin(\pi k/q) > 0$, and $s_q(0) = 0$. In complex exponentials on $\mathbb{Z}/q\mathbb{Z}$:
$$s_q(t) = \frac{i}{2}\, e_q(\alpha_* t) - \frac{i}{2}\, e_q(-\alpha_* t), \qquad \alpha_* = \frac{q - 1}{2} \in (\mathbb{Z}/q\mathbb{Z})^\times,$$
so its lifted-mask Fourier $\ell_1$ norm on $\mathbb{Z}/q\mathbb{Z}$ is $\|s_q\|_A = 1$ with zero DC mode.

For odd $q \ge 5$, define the **Raph-Levien `c = 1/10` 2-harmonic plateau mask** on $\mathbb{Z}/q\mathbb{Z}$:
$$r_q(t) := s_q(t)\left(\frac{11}{10} + \frac{1}{5}\cos\!\left(\frac{2\pi t_{\mathrm{val}}}{q}\right)\right) = (-1)^{t_{\mathrm{val}}}\!\left(\sin\frac{\pi t_{\mathrm{val}}}{q} + \frac{1}{10}\sin\frac{3\pi t_{\mathrm{val}}}{q}\right).$$
- **Exact peak bound (`raphLevien_c01_abs_le`, `plateauMask_abs_le`):** Writing $u = \sin\theta$, $\cos(2\theta) = 1 - 2u^2$ yields the algebraic identity
  $$\left(\frac{9}{10}\right)^2 - u^2\left(\frac{13}{10} - \frac{2}{5}u^2\right)^2 = \frac{1}{100}(1 - u^2)\bigl(9 + 56(1 - u^2) + 16(1 - u^2)^2\bigr) \ge 0,$$
  proving $|r_q(t)| \le \frac{9}{10}$ (with the continuous peak $\frac{9}{10}$ attained at $\theta = \pi/2$; on the finite odd-modulus grid $\theta = \pi t_{\mathrm{val}}/q$ omits $\pi/2$ and stays strictly below $\frac{9}{10}$).
- **Exact 4-exponential expansion (`plateauMask_eq_exp`):** Using $\alpha_* + 1 = -\alpha_*$ in $\mathbb{Z}/q\mathbb{Z}$ and $\alpha_3 := \alpha_* - 1 \ne 0$ ($q \ge 5$),
  $$r_q(t) = \frac{i}{2}e_q(\alpha_* t) - \frac{i}{2}e_q(-\alpha_* t) + \frac{i}{20}e_q(\alpha_3 t) - \frac{i}{20}e_q(-\alpha_3 t),$$
  with exact lifted-mask Fourier $\ell_1$ norm $\|r_q\|_A = \frac{1}{2} + \frac{1}{2} + \frac{1}{20} + \frac{1}{20} = \frac{11}{10}$ and all four frequencies nonzero.

On $E$, define the two BIP-340 witnesses $T_E, T_{1/10} : \mathbb{F}_p \to \mathbb{R}$ supported on $V$ ($0$ off $V$):
$$T_E(x) := s_n(k_{\mathrm{ev}}(x))\, s_p(y(k_{\mathrm{ev}}(x))), \qquad T_{1/10}(x) := r_n(k_{\mathrm{ev}}(x))\, r_p(y(k_{\mathrm{ev}}(x))).$$
Both are invariant under opposite lifts $k \mapsto n - k$ (since $s_n, r_n, s_p, r_p$ are odd) and agree in sign with $g_{\mathrm{ev}}(x) = \texttt{E.yEvenLsb}\ x$ at every $x \in V$. Note carefully the domain distinction: $\|s_n \otimes s_p\|_A = 1$ and $\|r_n \otimes r_p\|_A = (11/10)^2 = 1.21$ are Fourier $\ell_1$ norms of the **lifted masks** on $\mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/p\mathbb{Z}$ (replacing Track 1's lifted-mask $\ell_1$ norm $L_c(n) L_c(p) \approx 113.7974^2 = 12,949.85$), whereas all curve-sum and interval-completion averages take place in the **$x$-domain** $\mathbb{Z}/p\mathbb{Z}$.

### Lemma 1.2 (Symbolic `|sin|` Minorant $L_{M_0}$, Raph-Levien Minorant $Q_{M_0}$, & Variance Bounds)
Fix $M_0 \ge 1$ with $M_0 + 1 < \min(n, p)$. Set:
$$c(M_0) := \frac{2}{\pi}\!\left(1 - \frac{1}{2M_0 + 1}\right), \quad A_{M_0}(\theta) := \frac{4}{\pi}\sum_{m=1}^{M_0}\frac{\cos(2m\theta)}{4m^2 - 1}, \quad L_{M_0}(\theta) := c(M_0) - A_{M_0}(\theta).$$
1. **Pure Paired-Sine Minorant (`absSinMinorant_bounds`, `pairedSine_pointwise_identities`):**
   $0 \le L_{M_0}(\theta) \le |\sin\theta|$ pointwise, so on every $x \in V$ (writing $\theta_k = \pi k/n, \theta_y = \pi y/p$), $|T_E(x)| \ge L_{M_0}(\theta_k)L_{M_0}(\theta_y) = c(M_0)^2 + D_{M_0}(x)$, giving **for all $x \in \mathbb{F}_p$**:
   $$|T_E(x)| \ge \frac{c(M_0)^2}{2} + \frac{c(M_0)^2}{2}\chi(H(x)) + D_{M_0}(x).$$
   Moreover, $L^2 \le T_E(x)^2 = \frac{1}{4}\mathbf{1}_V(x) + D_{\mathrm{sq}}(x)$ gives the 1-line variance bound
   $$D_{M_0}(x)^2 \le \left(\frac{1}{4} - c(M_0)^4\right)\mathbf{1}_V(x) + D_{\mathrm{sq}}(x) - 2c(M_0)^2 D_{M_0}(x),$$
   while $|D_{M_0}(x)| \le 1 - c(M_0)^2$ gives $D_{M_0}(x)^2 \le (1 - c(M_0)^2)^2 \mathbf{1}_V(x)$ without $D_{\mathrm{sq}}$.
2. **Raph-Levien `c = 1/10` Minorant (`plateauAbsMinorant_eq_prod`, `plateauAbsCoeff_nonneg_and_sum`, `plateau_pointwise_identities`):**
   Define $Q_{M_0}(\theta) := \left(\frac{11}{10} + \frac{1}{5}\cos(2\theta)\right)L_{M_0}(\theta)$. Expanding $2\cos(2\theta)\cos(2m\theta) = \cos(2(m+1)\theta) + \cos(2(m-1)\theta)$ yields
   $$Q_{M_0}(\theta) = \mu_Q(M_0) - \sum_{k=1}^{M_0 + 1} q_k \cos(2k\theta), \qquad \mu_Q(M_0) := \frac{11}{10}c(M_0) - \frac{1}{10}\cdot\frac{4}{3\pi} \in [0.65780, 0.65781]\ \ (M_0 = 10000).$$
   Every $q_k \ge 0$ (even at $k = 1$, since $\frac{11}{10}\cdot\frac{4}{3\pi} - \frac{1}{5}\cdot\frac{2}{\pi} = \frac{16}{15\pi} > 0$), and evaluating at $\theta = 0$ ($Q_{M_0}(0) = 0$) gives **exact** $\ell_1$ sum $\sum_{k=1}^{M_0+1} q_k = \mu_Q(M_0)$! Pointwise for all $x \in \mathbb{F}_p$:
   - $|T_{1/10}(x)| \le \frac{81}{100}\mathbf{1}_V(x)$;
   - $|T_{1/10}(x)| \ge \frac{\mu_Q(M_0)^2}{2} + \frac{\mu_Q(M_0)^2}{2}\chi(H(x)) + D_Q(x)$ (with whole-box constant $\frac{\mu_Q(10000)^2}{2} > 0.21635$ vs $0.20264$ for pure sine);
   - Since $0 \le Q(\theta_k)Q(\theta_y) \le 0.81$ and $0.81 - \mu_Q^2 \approx 0.3773 < \mu_Q^2 \approx 0.4327$, we get $|D_Q(x)| \le \mu_Q^2 \mathbf{1}_V(x)$, cutting the `G4`-only diagonal of $D_Q^2$ from $(1 - c^2)^2 \approx 0.3537$ to $\mu_Q^4 \approx 0.1872$!

---

## Section 2. Lifted Character-Sum Bounds & Certified `secp256k1` Floors

### Theorem 2.1 (Complete 2-Shift, Single-Sum, & 4-Shift Bounds)
1. **Under `hG4 : HasLangSheafGenus4Bound E` ($c \ne 0$, any $\xi \in \mathbb{F}_p$):**
   - Pure paired sine (`complete_pairedSine_corr_le`, `complete_pairedAbsDev_corr_le`):
     $$\left|\sum_x e_p(\xi x) T_E(x) T_E(x+c)\right| \le \frac{7}{2}\sqrt{p}, \qquad \left|\sum_x e_p(\xi x) D_{M_0}(x) D_{M_0}(x+c)\right| \le 31\, c(M_0)^4\sqrt{p}.$$
   - Raph-Levien `c = 1/10` (`complete_plateau_corr_le`, `complete_plateauAbsDev_corr_le`):
     $$\left|\sum_x e_p(\xi x) T_{1/10}(x) T_{1/10}(x+c)\right| \le \frac{7}{2}\left(\frac{121}{100}\right)^2\sqrt{p}, \qquad \left|\sum_x e_p(\xi x) D_Q(x) D_Q(x+c)\right| \le 31\, \mu_Q(M_0)^4\sqrt{p}.$$
2. **Under `hE1 : HasLangSheafEllipticBound E` (any $\xi \in \mathbb{F}_p$):**
   $$\left|\sum_x e_p(\xi x) T_E(x)\right| \le 2\sqrt{p}, \qquad \left|\sum_x e_p(\xi x) D_{\mathrm{sq}}(x)\right| \le \frac{11}{8}\sqrt{p}, \qquad \left|\sum_x e_p(\xi x) D_{M_0}(x)\right| \le \frac{11}{2} c(M_0)^2\sqrt{p}.$$
3. **Under `h4 : HasLangSheaf4ShiftBound E` (4 distinct shifts $s : \mathrm{Fin}\,4 \to \mathbb{F}_p$, any $\xi \in \mathbb{F}_p$):**
   - Pure paired sine (`complete_4shift_pairedSine_corr_le`): $\le \frac{13}{2}\sqrt{p}$.
   - Raph-Levien `c = 1/10` (`complete_4shift_plateau_corr_le`): $\le \frac{13}{2}\left(\frac{121}{100}\right)^4\sqrt{p}$.

### Theorem 2.2 (Certified `secp256k1` Floors Formalized in `Track6.lean`)
Combining Theorem 2.1 with frequency-split interval completion (`indicatorFourierSum_freqSplit_le`), weighted Forster sign-rank, bias-aware staircase/Muroga bounds, and the peak-scaled mixed-radix 3-party box-norm inequality (`mixedRadixD_boxDNormPow_le_bound`, where $|g| \le B$ scales 3-party collisions by $B^8$) gives the following exact Lean-certified floors on `secp256k1`:
1. **Pure paired sine, `G4` ONLY (zero `E1`, `secp256k1_pairedSine_G4_only_floors`):** `signRank ≥ 65,250,000` on `(197, 58)` (outward-rounded Python: `65,314,599`), `THR_W ∘ RealLTF ≥ 5,200,000` and `THR_s ∘ THR ≥ 16` on `(196, 59)`.
2. **Raph-Levien `c = 1/10`, `G4` ONLY (zero `E1`, `secp256k1_raphLevien_G4_only_floors`):** on `(197, 58)`, **`signRank ≥ 73,800,000`**, **`THR_W ∘ RealLTF ≥ 5,650,000`**, **`THR_s ∘ THR ≥ 16`**!
3. **Pure paired sine, `G4 + E1` (`secp256k1_pairedSine_G4E1_floors` & `secp256k1_compressedKey_pairedSine_floors`):** on `(197, 58)` (and compressed key `(x, y_parity)` with `y_parity` on either party), **`signRank ≥ 85,800,000`** (outward-rounded Python: `85,846,410`), **`THR_W ∘ RealLTF ≥ 7,750,000`**, **`THR_s ∘ THR ≥ 17`** (since `M(16) ≤ 7,021,936 < 7,750,000`).
4. **Pure paired sine 4-shift, `4-shift + G4` (BOTH `HasLangSheaf4ShiftBound` AND `HasLangSheafGenus4Bound`, zero `E1`, `secp256k1_pairedSine_4shift_floors`):** on `(47, 47, 161)`, $\|T_E\|_{\square^3} \le 2/105$, yielding `MAJ ∘ Poly₂ ≥ 11`, `SYM ∘ AND₂ ≥ 113`, `3-NOF ≥ 4`.
5. **Raph-Levien `c = 1/10` 4-shift, `4-shift + G4` (BOTH `HasLangSheaf4ShiftBound` AND `HasLangSheafGenus4Bound`, zero `E1`, `secp256k1_raphLevien_4shift_floors` & `secp256k1_compressedKey_4shift_floors`):**
   - On `(46, 46, 163)`: $B^8 = 0.81^8 \approx 0.1853$ cuts collisions by $5.4\times$, giving $\|T_{1/10}\|_{\square^3} \le 67/4000 = 0.01675$ and **`MAJ ∘ Poly₂ ≥ 13`**, **`SYM ∘ AND₂ ≥ 166`**, **`3-NOF ≥ 4`** — inherited identically by compressed Bitcoin keys `(x, y_parity)` regardless of which party `j₀ : Fin 3` holds `y_parity`!
   - On `(47, 47, 161)`: $\|T_{1/10}\|_{\square^3} \le 19/1000 = 0.019$, giving **`MAJ ∘ Poly₂ ≥ 12`**, **`SYM ∘ AND₂ ≥ 129`**, **`3-NOF ≥ 4`**.
6. **Bonus `g_min` single-cosine witness, `G4 + E1` (`secp256k1_cosine_gMin_floors`):** on `(197, 58)`, **`signRank ≥ 132,300,000`** (outward-rounded Python: `132,423,775`), **`THR_W ∘ RealLTF ≥ 10,390,000`** (outward-rounded Python: `10,400,451`), **`THR_s ∘ THR ≥ 17`**.

---

## Section 3. Two Unconditional Anti-Aliasing Conservation Walls & Their Exact Scope

### Theorem 3.1 (Wall 6A — Exact Finite-$q$ Uniform-Grid Light-to-Fourier-Mass Optimality)
Let $m \ge 3$ be odd and $w : \mathbb{Z}/m\mathbb{Z} \to \mathbb{R}$ satisfy $w(0) = 0$ and $(-1)^{k_{\mathrm{val}}} w(k) \ge 0$ for $k \ne 0$. Then (`wall6A_1d_oddSine_light_to_L1_optimal`):
$$\frac{1}{m}\sum_{k \in \mathbb{Z}/m\mathbb{Z}} |w(k)| \le \|w\|_A \cdot \frac{\cot(\pi/(2m))}{m},$$
and in 2D (`wall6A_2d_pairedSine_light_to_L1_optimal`), for odd $n, p \ge 3$ and any (possibly non-separable) $W : \mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/p\mathbb{Z} \to \mathbb{R}$ vanishing on both axes ($k = 0 \vee y = 0$) and agreeing with $(-1)^{k_{\mathrm{val}} + y_{\mathrm{val}}}$:
$$\frac{1}{np}\sum_{k, y} |W(k, y)| \le \|W\|_A \cdot \frac{\cot(\pi/(2n))}{n}\cdot \frac{\cot(\pi/(2p))}{p},$$
with **exact equality** attained by $s_m$ (1D) and $s_n \otimes s_p$ (2D) and their positive scalar multiples.
*Proof sketch:* Exact geometric-sum evaluation gives $\sum_{t \ne 0} (-1)^t e_m(\alpha t) = -i\tan(\pi \alpha_{\mathrm{val}}/m)$ (`oddParitySign_exp_sum_exact`), whose modulus is bounded by $\cot(\pi/(2m))$ and saturated at $\alpha = \pm (m-1)/2$. Expand $|w| = w \cdot \texttt{oddParitySign}$ in Fourier modes and apply the triangle inequality. $\square$

*Scope remark:* Wall 6A bounds the uniform-grid $\mathbb{E}[|W|]/\|W\|_A$ ratio alone; concrete circuit certificates also depend on peak amplitude $B$, Gram diagonals, and $B^8$ collision terms — which is precisely why the $c = 1/10$ plateau improves `G4`-only and 4-shift circuit floors in Theorem 2.2!

### Theorem 3.2 (Wall 6B — Zero-Crossing Flattening Wall)
For every finite cyclic group $\mathbb{Z}/m\mathbb{Z}$ and every $w : \mathbb{Z}/m\mathbb{Z} \to \mathbb{R}$ with $w(0) = 0$ (automatic for odd masks), Fourier inversion at $0$ gives $0 = |w(0)| = \widehat{|w|}(0) + \sum_{\alpha \ne 0} \widehat{|w|}(\alpha)$, hence (`wall6B_zeroCrossing_flattening_wall`):
$$\sum_{\alpha \ne 0} \bigl|\widehat{|w|}(\alpha)\bigr| \ge \frac{1}{m}\sum_{t \in \mathbb{Z}/m\mathbb{Z}} |w(t)|. \qquad \square$$

---

## Section 4. Bombieri–Stepanov Lang-Isogeny `(U_z, B_z)` Algebraic Foundation (100% Unconditional)

Let $p \ge 3$ be an odd prime, $K$ any field of characteristic $p$, and $a, b \in K$ with $a^p = a, b^p = b$. Define:
$$H(X) := X^3 + a X + b, \qquad D(X) := X^p - X,$$
$$U_z(X) := H(X)\bigl(H(X)^{(p-1)/2} + 1\bigr)^2 - (z + X^p + X) D(X)^2, \qquad B_z(S) := (S^p - S)^2 - H(z).$$

### Theorem 4.1 (Exact Degree $2p + 1$ & Monicity — `langPolyU_monic_and_natDegree`)
For every odd prime $p \ge 3$, $a^p = a, b^p = b$, and $z \in K$, $U_z(X)$ is **monic of exact degree $2p + 1$**: subtracting $(z + X^p + X)(X^p - X)^2$ from $H(X)^p + 2H(X)^{(p+1)/2} + H(X)$ cancels $X^{3p}$ and $X^3$ identically, leaving $X^{2p+1}$ plus terms of degree $\le \max(2p, 3(p+1)/2, p+2) \le 2p$. $\square$

### Theorem 4.2 (`𝔽_p`-Fixed-Factor Stripping Down to Degree $n$ — `langPolyU_double_root_of_nonsquare`, `langPolyU_fixed_factor_strip_deg_n`)
Over $\mathbb{F}_p$: every $y \in \mathbb{F}_p$ satisfies $D(y) = 0$, so $U_z(y) = H(y)(H(y)^{(p-1)/2} + 1)^2$ is $z$-independent; whenever $H(y)$ is a non-square in $\mathbb{F}_p$, $(X - y) \mid D(X)$ and $(X - y) \mid (H(X)^{(p-1)/2} + 1)$, so $(X - y)^2 \mid U_z(X)$ (root multiplicity **at least two**; e.g., $\mathbb{F}_7, H = X^3 + 3, n = 13, z = y = 0$ gives a triple root). On any odd-order `E : PrimeWeierstrassFixedGen p n` ($p \ge 5$), $F_{\mathrm{ns}}(X) := \prod_{\neg \mathrm{isValidX}\,y}(X - y)^2$ has degree $2p + 1 - n$ and divides $U_z(X)$, leaving a monic primitive Lang-fiber polynomial $U_z^{\mathrm{prim}}(X)$ of **exact degree $n$**. $\square$

### Theorem 4.3 (Lang-Isogeny Clearing Identity — `langPolyU_iff_lang_x_eq`)
For any $P = (Y, W) \in K^2$ with $W^2 = H(Y)$ and $Y^p \ne Y$, $W^p = W \cdot H(Y)^{(p-1)/2}$, so the chord slope between $\mathrm{Frob}(P)$ and $-P$ is $\lambda = W(H(Y)^{(p-1)/2} + 1)/(Y^p - Y)$, and clearing $(Y^p - Y)^2 \ne 0$ gives $x(\mathrm{Frob}(P) - P) = \lambda^2 - Y^p - Y = z \iff U_z(Y) = 0$. $\square$

### Theorem 4.4 (Universal Ordinate-Square Identity & Twist Killing under $H(z) \ne 0$ — `langPolyU_ordinate_square_identity`, `langPolyU_admits_twist_roots`, `langPolyB_kills_all_twist_leakage`)
Let $Y, z \in K$ satisfy $Y^p \ne Y$ and $U_z(Y) = 0$, and put $\lambda_0 := (H(Y)^{(p-1)/2} + 1)/(Y^p - Y)$ and $R := \lambda_0(Y^p - z) - H(Y)^{(p-1)/2} \in K$.
1. **Universal Ordinate-Square Identity:** Eliminating $a, b, z, H(Y)^{(p-1)/2}$ via $H(Y^p) - H(Y) = ((Y^p)^2 + Y^p Y + Y^2 + a)(Y^p - Y)$ and $U_z(Y) = 0$ yields the exact ring identity **$H(Y) \cdot R^2 = H(z)$**.
2. **Quadratic-Twist Leakage of $U_z$ Alone (for $H(z) \ne 0$):** If $H(Y)$ is a non-square in $K$ ($Y^p \ne Y$), setting $z := H(Y)\lambda_0^2 - Y^p - Y$ gives $U_z(Y) = 0$, and whenever **$H(z) \ne 0$**, $H(z) = H(Y) R^2$ is also a non-square in $K$.
3. **100% Quadratic-Twist Killing by $B_z(S) = 0$ (for $H(z) \ne 0$):** If $U_z(Y) = 0$, $Y^p \ne Y$, $B_z(S) = 0$, and **$H(z) \ne 0$**, then $y_0 := S^p - S \ne 0$ and $R \ne 0$ (from $H(Y) R^2 = H(z) \ne 0$), so $W := y_0 / R \in K$ satisfies $W^2 = H(Y)$, $x(\mathrm{Frob}(Y, W) - (Y, W)) = z$, and exact $y(\mathrm{Frob}(Y, W) - (Y, W)) = S^p - S$.
*(Necessity of $H(z) \ne 0$: over $\mathbb{F}_{25} = \mathbb{F}_5[t]/(t^2 - 2)$ with $H(X) = X^3 + 1$, Astra noted the degenerate root $Y = 4 + 2t, z = 3 + 2t$ where $R = H(z) = 0$, confirming that $H(z) \ne 0$ is sharp.)* $\square$
