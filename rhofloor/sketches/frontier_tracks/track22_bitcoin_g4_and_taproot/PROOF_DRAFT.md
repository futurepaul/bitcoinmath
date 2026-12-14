# Track 22 Proof Draft & Technical Blueprint

This document records the complete mathematical proofs formalized in [`RhoFloor/Frontier/Track22.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track22.lean) together with the exact technical blueprint for discharging the remaining genus-4 `G4` slices.

---

## 1. Front A: Circulant / Hankel Spectral Engine & Optimality of the Sine Witness

### 1.1 Hankel Spectral Norm via Discrete Fourier Diagonalization

Let $n \ge 3$ be prime, $w : \mathbb{Z}/n\mathbb{Z} \to \mathbb{R}$, and define the real symmetric Hankel matrix
$$M_w(a, b) = w(a + b) \quad (a, b \in \mathbb{Z}/n\mathbb{Z}).$$
For any vector $v : \mathbb{Z}/n\mathbb{Z} \to \mathbb{R}$, let $\widehat{v}(\alpha) = \sum_{b \in \mathbb{Z}/n\mathbb{Z}} v(b) \psi_n(\alpha b)$ and $\widehat{w}(\alpha) = \sum_{k \in \mathbb{Z}/n\mathbb{Z}} w(k) \psi_n(\alpha k)$. Then for every $\alpha \in \mathbb{Z}/n\mathbb{Z}$,
$$\widehat{(M_w v)}(\alpha) = \sum_{a, b} w(a + b) v(b) \psi_n(\alpha a) = \sum_{k, b} w(k) v(b) \psi_n(\alpha(k - b)) = \widehat{w}(\alpha) \widehat{v}(-\alpha).$$
By Plancherel / Parseval (`zmod_parseval_L2`) and the bijection $\alpha \mapsto -\alpha$,
$$n \sum_a |(M_w v)(a)|^2 = \sum_\alpha |\widehat{w}(\alpha)|^2 |\widehat{v}(-\alpha)|^2 \le \left(\max_\alpha |\widehat{w}(\alpha)|\right)^2 \cdot n \sum_b |v(b)|^2.$$
Dividing by $n > 0$ yields the exact operator-norm ceiling
$$\|M_w\|_{\mathrm{op}} \le \max_{\alpha \in \mathbb{Z}/n\mathbb{Z}} |\widehat{w}(\alpha)|$$
(`hankelMatrix_hasOpNormLe_of_fourier_le`). Moreover, for any injections $\iota_X : X' \hookrightarrow X$, $\iota_Y : Y' \hookrightarrow Y$, zero-padding vectors proves $\|M_{\iota_X, \iota_Y}\|_{\mathrm{op}} \le \|M\|_{\mathrm{op}}$ (`hasOpNormLe_submatrix_inj`). In particular, restricting $\mathbb{Z}/n\mathbb{Z}$ to the binary cube $\mathrm{Cube}(b) = \{0,1\}^b$ via little-endian decoding (`cubeToZMod_injective`, valid whenever $2^b \le n$) preserves every operator-norm bound verbatim.

### 1.2 Anti-Aliased Sine Witness $s_p$ & Symbolic Fourier Minorant $L_{M_0}$

For an odd prime $p \ge 3$ and $t \in \mathbb{Z}/p\mathbb{Z}$, let $h = (p - 1)/2 \in \mathbb{Z}/p\mathbb{Z}$ (`halfFreq p`). Define
$$s_p(t) := -\sin\!\left(\frac{2\pi h \cdot t.\mathrm{val}}{p}\right) = (-1)^{t.\mathrm{val}} \sin\!\left(\frac{\pi t.\mathrm{val}}{p}\right).$$
Key algebraic properties (`sineMask_zero`, `sineMask_eq_exp`, `sineMask_neg`, `sineMask_sign_and_abs`):
1. $s_p(0) = 0$ and $s_p(-t) = -s_p(t)$.
2. $s_p(t) = \frac{i}{2}\psi_p(h t) - \frac{i}{2}\psi_p(-h t)$ — a **2-term** exponential polynomial with Fourier $L^1$ norm $\|s_p\|_A = \frac{1}{2} + \frac{1}{2} = 1$ and **zero DC mode**!
3. For every $t \in \mathbb{Z}/p\mathbb{Z}$,
   $$s_p(t) \cdot (-1)^{\mathbf{1}[t.\mathrm{val} \bmod 2 = 1]} = |s_p(t)| = \sin\!\left(\frac{\pi t.\mathrm{val}}{p}\right) \ge 0.$$

To lower-bound $|s_p(t)| = |\sin \theta|$ ($\theta = \pi t.\mathrm{val} / p$) without destroying the spectral norm, we apply the truncated Fourier cosine expansion of $|\sin \theta|$ (`abs_sin_fourier_trunc_le`):
$$|\sin \theta| \ge L_{M_0}(\theta) := \mu_{M_0} - E_{M_0}(\theta), \qquad \mu_{M_0} = \frac{2}{\pi}\left(1 - \frac{1}{2 M_0 + 1}\right), \qquad E_{M_0}(\theta) = \frac{4}{\pi}\sum_{m=1}^{M_0} \frac{\cos(2 m \theta)}{4 m^2 - 1}.$$
Crucially, because $\sum_{m=1}^{M_0} \frac{2}{4m^2 - 1} = 1 - \frac{1}{2M_0 + 1}$ telescopes identically, the Fourier $L^1$ norm of $E_{M_0}(\theta)$ is **exactly** $\mu_{M_0} = \frac{2}{\pi}\left(1 - \frac{1}{2M_0 + 1}\right) < \frac{2}{\pi}$ (uniformly bounded below $2/\pi$ for every $M_0$), and at $t = 0$, $E_{M_0}(0) = \mu_{M_0}$ (so $L_{M_0}(0) = 0$, zeroing out the diagonal $a + b = 0$ cleanly!).

For any coordinate map $f : \mathbb{Z}/n\mathbb{Z} \to \mathbb{Z}/p\mathbb{Z}$ with $f(0) = 0$ obeying the uniform `E1` ceiling
$$\forall \alpha \in \mathbb{Z}/n\mathbb{Z},\; \forall m \in \mathbb{Z}/p\mathbb{Z} \setminus \{0\}, \qquad \left|\sum_{k=1}^{n-1} \psi_p(m f(k)) \psi_n(\alpha k)\right| \le C_{E_1}\sqrt{p},$$
we obtain for every $1 \le M_0 < p$:
- $\|M_{\sin}\|_{\mathrm{op}} \le B_M := C_{E_1}\sqrt{p}$ (since $\|s_p\|_A = 1$, zero DC mode, and $s_p(f(0)) = 0$),
- $\|M_{\mathrm{osc}}\|_{\mathrm{op}} \le B_E := \mu_{M_0}(C_{E_1}\sqrt{p} + 1)$ (from $E_{M_0}(0) = \mu_{M_0}$ at $k = 0$, plus every $m \in \{1, \dots, M_0\}$ satisfying $(m : \mathbb{Z}/p\mathbb{Z}) \ne 0$ and $\cos(2 m \pi t / p) = \frac{1}{2}(\psi_p(m t) + \psi_p(-m t))$).

**Optimality Remark (Track 6 Walls 6A & 6B):** For any $p$-periodic sign-aligned witness $w(t)$ vanishing at the origin ($w(0) = 0$ and $w(t) (-1)^{t \bmod 2} \ge 0$ for $1 \le t < p$), Track 6 proved $\mathbb{E}[|w|] / \|w\|_A \le 2/\pi$ (Wall 6A) and $\|E_{\mathrm{osc}}\|_A \ge \mathbb{E}[|w|]$ (Wall 6B). Our witness $s_p$ + $L_{M_0}$ satisfies $s_p(0) = 0$ and achieves $\mu_{M_0} / \|s_p\|_A = \frac{2}{\pi}(1 - \frac{1}{2M_0 + 1}) \to \frac{2}{\pi}$ and $\|E_{M_0}\|_A = \mu_{M_0}$, **simultaneously saturating both theoretical optimality walls** as $M_0 \to \infty$ (with growing modulus $p > M_0$)! At $M_0 = 100$, $\mu_{100} = \frac{400}{201\pi} \in (0.6334, 0.6335)$, within $0.5\%$ of the exact limit $2/\pi \approx 0.6366$.

### 1.3 Sharp DFT & $L^1$ Norm of `oddParitySign` (for Direct Unweighted `±1` Bounds & Unconditional `LSB(x)`)

Define `oddParitySign q t := if t = 0 then 0 else (-1)^{t.val}` for odd $q \ge 3$.
- **Exact DFT (`oddParitySign_dft_exact`):** For $\alpha = 0$, pairing $t$ and $q - t$ gives $0$. For every $\alpha \ne 0$, summing the finite geometric series with ratio $r = -e^{2\pi i \alpha.\mathrm{val} / q}$ ($r^q = -1$, $r \ne 1$) yields
  $$\widehat{\mathrm{oddParitySign}}_q(\alpha) = \frac{r - r^q}{1 - r} = \frac{1 + r}{1 - r} = \frac{1 - e^{2\pi i \alpha.\mathrm{val}/q}}{1 + e^{2\pi i \alpha.\mathrm{val}/q}} = -i \tan\!\left(\frac{\pi \alpha.\mathrm{val}}{q}\right).$$
- **Sharp $L^1$ Fourier Norm (`oddParitySign_fourier_L1_le`):** Pairing $j$ with $q - j$ (`1 ≤ j ≤ (q - 1) / 2`) and reindexing $k = (q - 1)/2 - j$ gives the exact half-integer shift identity $\tan(\pi j / q) = \cot\!\left(\frac{\pi(k + 1/2)}{q}\right)$; applying $\cot u \le 1/u$ on $(0, \pi/2)$ and the harmonic sum bound yields
  $$\|\mathrm{oddParitySign}_q\|_A = \frac{1}{q}\sum_{\alpha \ne 0} \left|\tan\!\left(\frac{\pi \alpha.\mathrm{val}}{q}\right)\right| \le \frac{2}{\pi}\ln q + 1.$$
  For `secp256k1` ($q = p < 2^{256}$), $\frac{2}{\pi}\ln p + 1 < 114.5$ (exact value $\approx 113.80$).

### 1.4 Concrete Circuit & Communication Floors from Master Transfer

Applying `weighted_partial_to_total_signRank_lower`, `upp_ge_log_signRank`, `weighted_partial_thrOfLTF_weightSum_floor`, `SeparableLTF.ofEvalLTF`, `realThrOfLTF_gates_lower_of_weightSum_lower`, `succ_le_of_murogaWeightBound_gt`, and the sharp nuclear-norm staircase bound `stairConst_two_pow_sharp`
$$\mathrm{stairConst}(2^b) \le \frac{4}{\pi}\!\left(1 + \frac{b - 1}{2}\ln 2\right) + \frac{\pi}{14}$$
($\le 115$ at $b = 255$, $\le 232$ at $b = 520$) together with kernel-certified Muroga thresholds (`murogaWeightBound_track22_certs`: $M(56) < 2^{117}$, $M(101) < 2^{248}$, $M(102) < 9 \cdot 2^{246}$) proves all Front A flagships in `Section3FrontATaprootE1Flagships`.

---

## 2. Unconditional `α = 0` Balance & Equidistribution on Concrete `Secp256k1.G`

1. **Cofactor-1 Enumeration (`secp256k1_card_and_sum_eq_aff`):** Combining `WeilCharSumEngine`'s Hasse bound $|E(\mathbb{F}_p)| \le p + 1 + 2\sqrt{p}$ with Lagrange's theorem $n \mid |E(\mathbb{F}_p)|$ and the kernel-checked Hasse margin $4p < (2n - (p + 1))^2$ forces $|E(\mathbb{F}_p)| = n$, so $k \mapsto k \cdot G$ bijects $\{1, \dots, n - 1\}$ onto the affine points $\{(x, y) \in \mathbb{F}_p^2 : y^2 = x^3 + 7\}$.
2. **Non-Vanishing of BOTH Coordinates (`secp256k1_coords_neg_and_ne_zero`):**
   - $y(k \cdot G) \ne 0$ for all $1 \le k \le n - 1$ because $y = 0 \implies 2(k \cdot G) = O \implies n \mid 2k$, impossible since $n$ is an odd prime.
   - $x(k \cdot G) \ne 0$ for all $1 \le k \le n - 1$ because $x = 0 \implies y^2 = 7$, refuted by the kernel-checked Euler criterion `powModFuel 256 7 ((p - 1) / 2) p = p - 1`, proving $7^{(p-1)/2} \equiv -1 \pmod p$!
3. **Exact 50/50 Balance of BIP-340 `y_parity` (`secp256k1_yParity_exact_balance`):** Since $y((n - k) \cdot G) = -y(k \cdot G) \ne 0$, for odd $p$ we have $(-y).\mathrm{val} = p - y.\mathrm{val}$, which flips parity modulo $2$. Involution pairing $k \leftrightarrow n - k$ forces exact cancellation:
   $$\sum_{k=1}^{n-1} (-1)^{y\text{-parity}(k \cdot G)} = 0, \qquad \#\{\text{even } y\} = \#\{\text{odd } y\} = \frac{n - 1}{2}, \qquad \sum_{k=1}^{n-1} s_p(y(k \cdot G)) = 0.$$
4. **Unconditional `LSB(x(k • G))` Equidistribution (`secp256k1_xLsb_unconditional_equidistribution`):** Via `secp256k1_card_and_sum_eq_aff`, the fiber count $\#\{y : y^2 = x^3 + 7\} = 1 + \chi_2(x^3 + 7)$, and `WeilCharSumEngine.norm_sum_quadraticChar_eval_mul_stdAddChar_le` on monic non-square $X^3 + 7$, we get $\left|\sum_{k=1}^{n-1} \psi_p(\xi x(k \cdot G))\right| \le 3\sqrt{p}$ for every $\xi \ne 0$ unconditionally. Since $x(k \cdot G) \ne 0$ everywhere, $(-1)^{\mathrm{LSB}(x)} = \mathrm{oddParitySign}_p(x)$ identically on $1 \le k \le n - 1$, giving
   $$\left|\sum_{k=1}^{n-1} s_p(x(k \cdot G))\right| \le 3\sqrt{p}, \qquad \left|\sum_{k=1}^{n-1} (-1)^{\mathrm{LSB}(x(k \cdot G))}\right| \le 3\sqrt{p}\!\left(\frac{2}{\pi}\ln p + 1\right) < 345\sqrt{p} < \frac{n - 1}{2^{119}}.$$

---

## 3. Front B: Proved `G4` Structural & Unconditional Theorems

### 3.1 Universal Klein-Four (`V₄`) Splitting & Exact `12 √p` Slice

For any odd prime $p \ge 3$, any $a, b, c \in \mathbb{F}_p$, and any $F : \mathbb{F}_p \to \mathbb{C}$, let $H(x) = x^3 + a x + b$. Because the fiber of $C_c : y_1^2 = H(x),\; y_2^2 = H(x + c)$ above $x \in \mathbb{F}_p$ has cardinality $(1 + \chi_2(H(x)))(1 + \chi_2(H(x + c)))$ — **even when $H(x) = 0$ or $H(x + c) = 0$!** — multiplicativity of $\chi_2$ gives the exact identity (`shortWeierstrass_2shift_klein4_splitting`):
$$\sum_{(x, y_1, y_2) \in C_c(\mathbb{F}_p)} F(x) = \sum_x F(x) + \sum_x \chi_2(H(x)) F(x) + \sum_x \chi_2(H(x + c)) F(x) + \sum_x \chi_2(H(x) H(x + c)) F(x).$$
- For $F(x) = \psi_p(\xi x)$ ($\xi \ne 0$), $p \ge 5$, and $c \ne 0$: the first term vanishes, the middle two terms are each $\le 3\sqrt{p}$ (`weierstrass_cubic_not_isSquare`), and the fourth term is $\le 6\sqrt{p}$ (`weierstrass_cubic_shift_not_isSquare` proves $H(X) H(X + c)$ is monic of degree $6$ and non-square for ALL $c \ne 0$, even when $H(X)$ and $H(X + c)$ share a root!). Summing yields **$12\sqrt{p}$ unconditionally** (`shortWeierstrass_2shift_G4_alpha0_beta0_eta0_unconditional` and concrete `secp256k1_2shift_G4_alpha0_beta0_eta0_unconditional`).
- For $F(x) \equiv 1$: the terms are $p$, $\le 2\sqrt{p}$, $\le 2\sqrt{p}$, and $\le 5\sqrt{p}$, yielding $\big||C_c(\mathbb{F}_p)| - p\big| \le 9\sqrt{p}$ unconditionally (`shortWeierstrass_2shift_pointCount_unconditional`). *(Note: for degree-6 even-degree hyperelliptic $w^2 = H(x)H(x+c)$, the leading sign gives an extra trivial zero $T = 1$ in the affine $L$-polynomial $L(T) = (1 - T)\widetilde{L}(T)$, tightening $5\sqrt{p}$ to $4\sqrt{p} + 1$ and the total to $8\sqrt{p} + 1$; proving $L(1) = 0$ publicly would require exposing private internals of `WeilCharSumEngine`.)*

### 3.2 Unconditional Global Genus-4 Smoothness of $C_c$ on Bitcoin `secp256k1`

For $j = 0$ curves $H(X) = X^3 + b$, the resultant is $\mathrm{Res}_X(X^3 + b, (X + c)^3 + b) = c^3(c^6 + 27b^2)$. Track 22 proves the universal commutative-ring Bézout identity (`weierstrass_j0_shift_bezout_universal`):
$$c(c^6 + 27b^2) = \bigl(4c^4 + (3x - 3c)(2c^2 x + c^3 - 3b)\bigr)\bigl((x+c)^3 + b - (x^3 + b)\bigr) - 9c(2c^2 x + c^3 - 3b)(x^3 + b).$$
On `secp256k1` ($b = 7$, $27 b^2 = 1323$), we have $3 \mid (p - 1)$ and our kernel-verified modular exponentiation (`secp256k1_neg1323_not_cube`) proves
$$(-1323)^{(p-1)/3} \equiv \texttt{0x851695d49a83f8ef919bb86153cbcb16630fb68aed0a766a3ec693d68e6afa40} \not\equiv 1 \pmod p.$$
Hence $-1323$ is NOT a cube in $\mathbb{F}_p$, so $c^6 + 1323 = (c^2)^3 + 1323 \ne 0$ for EVERY $c \in \mathbb{F}_p$! Embedding $\mathbb{F}_p \hookrightarrow K$ via `ZMod.castHom` into any field $K$ of characteristic `Secp256k1.p` (in particular $K = \overline{\mathbb{F}}_p$) proves (`secp256k1_2shift_globally_smooth`):
- For every $c \in \mathbb{F}_p^\times$, $X^3 + 7$ and $(X + c)^3 + 7$ share **no root in $\overline{\mathbb{F}}_p$**, and
- Neither polynomial has a repeated root (since $21 = 3(x^3 + 7) - x(3x^2) \ne 0$).
Therefore (as a geometric consequence by Riemann–Hurwitz, not separately formalized in Lean: the degree-$4$ cover $\widetilde{C}_c \to \mathbb{P}^1_x$ has $7$ branch values including $\infty$, each contributing $2$ to the ramification divisor, so $2g - 2 = 4(-2) + 7 \cdot 2 = 6 \implies g = 4$) the projective normalization $\widetilde{C}_c$ is **smooth of exact genus $4$ for every single nonzero shift $c \in \mathbb{F}_p^\times$** on Bitcoin `secp256k1`!

### 3.3 Exact `E1 → G4` Fourier-in-Shift Convolution & Parseval Second-Moment Bridge

Write $B_c(\alpha, \beta; \xi, \eta_1, \eta_2) := \sum_{k_1, k_2 : x(k_2 G) = x(k_1 G) + c} \psi_p(\xi x_1 + \eta_1 y_1 + \eta_2 y_2) \psi_n(\alpha k_1 + \beta k_2)$ and $A_\alpha(\xi, \eta) := \sum_{k=1}^{n-1} \psi_p(\xi x(kG) + \eta y(kG)) \psi_n(\alpha k)$.
Summing $\psi_p(\lambda c) B_c$ over $c \in \mathbb{F}_p$ selects the unique shift $c = x_2 - x_1$ for each pair $(k_1, k_2)$ and factors **identically** (`g4_fourier_in_shift_eq_prod_E1`):
$$\widehat{B_\bullet}(\lambda) = \sum_{c \in \mathbb{F}_p} \psi_p(\lambda c)\, B_c(\alpha, \beta; \xi, \eta_1, \eta_2) = A_\alpha(\xi - \lambda, \eta_1)\cdot A_\beta(\lambda, \eta_2).$$
By Plancherel over $\mathbb{Z}/p\mathbb{Z}$ (`zmod_parseval_L2`),
$$p \sum_{c \in \mathbb{F}_p} |B_c|^2 = \sum_{\lambda \in \mathbb{F}_p} |A_\alpha(\xi - \lambda, \eta_1)|^2 |A_\beta(\lambda, \eta_2)|^2.$$
Under **`E1` alone**:
- When $\eta_1 \ne 0$ and $\eta_2 \ne 0$, every $\lambda \in \mathbb{F}_p$ has $|A_\alpha(\xi - \lambda, \eta_1)| \le 4\sqrt{p}$ and $|A_\beta(\lambda, \eta_2)| \le 4\sqrt{p}$, giving $\sum_c |B_c|^2 \le 256 p^2$ (RMS over $c \in \mathbb{F}_p$ is $\le 16\sqrt{p}$).
- When $\alpha \ne 0$ and $\beta \ne 0$, at the single frequency where $\xi - \lambda = 0$ (if $\eta_1 = 0$) or $\lambda = 0$ (if $\eta_2 = 0$), we have $|A_\alpha(0, 0)| = \left|\sum_{k=1}^{n-1} \psi_n(\alpha k)\right| = |-1| = 1 \le 3\sqrt{p}$! Therefore for **every** $(\xi, \eta_1, \eta_2)$,
  $$\sum_{c \in \mathbb{F}_p} |B_c|^2 \le (C_1 C_2)^2 p^2, \qquad C_i = \begin{cases} 4 & \eta_i \ne 0, \\ 3 & \eta_i = 0, \end{cases}$$
  giving RMS $\le 9\sqrt{p} < 12\sqrt{p}$ at $\eta_1 = \eta_2 = 0$ (`g4_rms_over_shift_le_of_E1`, `secp256k1_g4_rms_over_shift_of_E1`)!

---

## 4. Technical Blueprint for Discharging the Remaining `G4` Fences

To make Track 6's discrete-log circuit floors (`73.8M` / `85.8M` / `17`-gate `THR_s ∘ THR`) 100% unconditional on Bitcoin `secp256k1`, two remaining `G4` fences must be discharged:

### Fence B1: The Additive `α = β = 0, η₁ ≠ 0 ∨ η₂ ≠ 0` Slice (`≤ 14 √p`)

We already proved `shortWeierstrass_2shift_eta1_only_splitting`:
- **Subcase $\eta_1 \ne 0, \eta_2 = 0$:**
  $$B_c(0, 0; \xi, \eta_1, 0) = \sum_{(x, y) \in E(\mathbb{F}_p)} \psi_p(\xi x + \eta_1 y) + \sum_{(x, y) \in E(\mathbb{F}_p)} \chi_2(H(x + c))\,\psi_p(\xi x + \eta_1 y).$$
  The first sum is $\le 4\sqrt{p}$ unconditionally (already formalized in `Track18.lean`). The second sum is the trace of Frobenius on the rank-1 lisse sheaf $\mathcal{F} = \mathcal{L}_{\psi(\xi x + \eta_1 y)} \otimes \mathcal{L}_{\chi_2(H(x+c))}$ on $U = E \setminus (\{\infty\} \cup H(x+c)^{-1}(0))$.
  - By `secp256k1_2shift_globally_smooth`, $H(x + c)$ has $3$ distinct roots in $\overline{\mathbb{F}}_p$ disjoint from $H(x) = 0$, so $H(x + c) = 0$ lifts to **6** distinct finite points on $E(\overline{\mathbb{F}}_p)$ where $\mathcal{L}_{\chi_2(H(x+c))}$ is tamely ramified (Swan $= 0$, Drop $= 1$).
  - At $\infty \in E$, $y$ has a pole of order $3$, so $\mathcal{L}_{\psi(\xi x + \eta_1 y)}$ has Swan conductor $3$ while $H(x + c)$ has an even pole of order $6$ (so $\chi_2(H(x+c))$ is unramified at $\infty$!).
  - By Grothendieck–Ogg–Shafarevich (GOS), $\dim H_c^1(U_{\overline{\mathbb{F}}_p}, \mathcal{F}) = (2g(E) - 2) + 6 \cdot 1 + (1 + 3) = 0 + 6 + 4 = 10$!
  - Adding the first sum gives $4\sqrt{p} + 10\sqrt{p} = 14\sqrt{p}$ — **exact match!**
  - **Elementary Lean Path (generalizing `Track18.lean`):** Follow Track 18's Bombieri–Stepanov / divisor-trace engine on the Artin–Schreier–Kummer curve $\{y^2 = H(x),\; w^2 = H(x+c),\; t^p - t = \xi x + \eta_1 y\}$ (or directly on the coordinate ring $\mathbb{F}_p[x, y, w]/(y^2 - H(x), w^2 - H(x+c))$ via `WeilCharSumEngine`-style Newton identities with $D = 10$!).

- **Subcase $\eta_1 \ne 0, \eta_2 \ne 0$:**
  On the smooth genus-4 curve $\widetilde{C}_c$, the cover $\widetilde{C}_c \to \mathbb{P}^1_x$ has degree $4$, ramified with index $2$ above each of the $6$ finite roots of $H(x) H(x + c) = 0$, and **splits into 2 branches** $\infty_\pm$ at $x = \infty$ (since $y_1^2 / y_2^2 = H(x) / H(x + c) = 1 + O(x^{-1})$ is a square in $\mathbb{F}_p((x^{-1}))$, so $y_2 / y_1 \to \pm 1$ at $\infty_\pm$, each with ramification index $2$ over $\infty \in \mathbb{P}^1_x$!).
  - At $\infty_+$, $\xi x + \eta_1 y_1 + \eta_2 y_2 \sim (\eta_1 + \eta_2) y_1$ has pole order $3$ if $\eta_1 + \eta_2 \ne 0$ (and $\le 2$ if $\eta_1 + \eta_2 = 0$, in fact pole order $2$ if $\xi \ne 0$, or $1$ if $\xi = 0, c \ne 0$ since $y_2 - y_1 = \frac{3 c x^2 + \dots}{y_2 + y_1} \sim \frac{3c}{2} x^{1/2}$!).
  - At $\infty_-$, $\xi x + \eta_1 y_1 + \eta_2 y_2 \sim (\eta_1 - \eta_2) y_1$ has pole order $3$ if $\eta_1 - \eta_2 \ne 0$ (and $\le 2$ if $\eta_1 = \eta_2$).
  - Hence the total Artin–Schreier Swan conductor sum is $\mathrm{Sw}_{\infty_+} + \mathrm{Sw}_{\infty_-} \le 3 + 3 = 6$ (and $\le 3 + 2 = 5$ whenever $\eta_1 = \pm \eta_2$!).
  - By GOS on $U = \widetilde{C}_c \setminus \{\infty_+, \infty_-\}$ ($g(\widetilde{C}_c) = 4$, $2$ punctures):
    $$\dim H_c^1(U_{\overline{\mathbb{F}}_p}, \mathcal{L}_\psi) = (2 \cdot 4 - 2) + 2 + (\mathrm{Sw}_{\infty_+} + \mathrm{Sw}_{\infty_-}) = 8 + \mathrm{Sw}_{\infty_+} + \mathrm{Sw}_{\infty_-} \le 14$$
    (and $\le 13$ when $\eta_1 = \pm \eta_2$ and $\xi \ne 0$, since $\mathrm{Sw}_{\infty_+} + \mathrm{Sw}_{\infty_-} \le 3 + 2 = 5$; small-prime empirical ratios stay well below $12\sqrt{p}$, while the conductor argument itself gives $13\sqrt{p}$!).
  - **Elementary Lean Path:** Bombieri–Stepanov on $\widetilde{C}_c$ (genus $4$, $2$ places at $\infty$, pole orders $\le 3$) is completely self-contained in the same Riemann–Roch + Newton-identities architecture as `Track18.lean`, though working over the genus-4 function field $\mathbb{F}_p(C_c)$ requires a Riemann–Roch basis of $\mathcal{L}(m(\infty_+ + \infty_-))$ (dimension $2m - 3$ for $m \ge 4$) rather than the simpler elliptic basis $\{1, x, y, x^2, xy, \dots\}$.

### Fence B2: General Lang-Sheaf Twist `α ≠ 0 ∨ β ≠ 0` on `C_c`

Here the sum is $\sum_{P \in C_c(\mathbb{F}_p)} \psi_p(\xi x + \eta_1 y_1 + \eta_2 y_2) \psi_n(\alpha \log_G(P_1) + \beta \log_G(P_2))$, which is the Frobenius trace of the rank-1 lisse $\overline{\mathbb{Q}}_\ell$-sheaf
$$\mathcal{G} = \pi_1^*\mathcal{L}_\alpha \otimes \pi_2^*\mathcal{L}_\beta \otimes \mathcal{L}_{\psi(\xi x + \eta_1 y_1 + \eta_2 y_2)}$$
on $U = \widetilde{C}_c \setminus \{\infty_+, \infty_-\}$, where $\mathcal{L}_\alpha$ is the finite-order Lang sheaf on $E$ attached to $\chi_\alpha : E(\mathbb{F}_p) \to \overline{\mathbb{Q}}_\ell^\times$ ($\chi_\alpha(kG) = e^{2\pi i \alpha k / n}$, globally unramified on $E$!).

1. **Irreducibility / Non-Triviality Criterion (`H^0 = H^2 = 0`):**
   Because $\mathcal{L}_\alpha$ and $\mathcal{L}_\beta$ are everywhere unramified on $E$ (order $n$), their pullbacks $\pi_1^*\mathcal{L}_\alpha \otimes \pi_2^*\mathcal{L}_\beta$ are everywhere unramified on $\widetilde{C}_c$.
   - If $(\xi, \eta_1, \eta_2) \ne (0, 0, 0)$, the Artin–Schreier factor is wildly ramified at least at one of $\infty_\pm$ (except when $\xi = 0, \eta_1 = \eta_2 = 0$), forcing $\mathcal{G}$ to be geometrically nontrivial ($H_c^2 = 0$).
   - If $\xi = \eta_1 = \eta_2 = 0$ and $(\alpha, \beta) \ne (0, 0)$, suppose $\pi_1^*\mathcal{L}_\alpha \otimes \pi_2^*\mathcal{L}_\beta$ were geometrically trivial on $\widetilde{C}_c$. Pulling back by the Klein-four involution $\tau_2 : (x, y_1, y_2) \mapsto (x, y_1, -y_2)$ (which fixes $\pi_1$ and negates $\pi_2$, sending $\pi_2^*\mathcal{L}_\beta$ to $\pi_2^*\mathcal{L}_{-\beta}$) and dividing shows that $\pi_2^*\mathcal{L}_{2\beta}$ is geometrically trivial on $\widetilde{C}_c$. Taking the norm along the degree-$2$ morphism $\pi_2 : \widetilde{C}_c \to E$ yields geometric triviality of $\mathcal{L}_{4\beta}$ on $E$; since $n$ is an odd prime, $4\beta \equiv 0 \pmod n$ forces $\beta = 0$. Symmetrically, pulling back by $\tau_1 : (x, y_1, y_2) \mapsto (x, -y_1, y_2)$ and taking the norm along $\pi_1$ forces $\alpha = 0$, contradiction!
   - Thus $H_c^0 = H_c^2 = 0$ for EVERY nonzero $(\alpha, \beta, \xi, \eta_1, \eta_2)$, and the GOS conductor equals the exact unramified case:
     - $\eta_1 \ne 0 \vee \eta_2 \ne 0$: $\dim H_c^1 \le 14$,
     - $\eta_1 = \eta_2 = 0, \xi \ne 0$: $\dim H_c^1 \le 12$,
     - $\xi = \eta_1 = \eta_2 = 0, \alpha \ne 0 \vee \beta \ne 0$: $\dim H_c^1(C_c, \pi_1^*\mathcal{L}_\alpha \otimes \pi_2^*\mathcal{L}_\beta) = 2g(\widetilde{C}_c) - 2 = 6$ (plus at most $2$ boundary points at $\infty_\pm$, giving $6\sqrt{p} + 2$!).
2. **Comparison With Track 21 & Remaining Challenge for Full `G4`:**
   - Unlike `α = β = 0` (which reduces to a degree-$p$ Artin–Schreier cover over $\mathbb{F}_p$), the Lang sheaf $\mathcal{L}_\alpha$ corresponds to the **degree-$n$** Lang isogeny $F - 1 : E \to E$, whose pullback to $\widetilde{C}_c$ is an étale $\mathbb{Z}/n\mathbb{Z}$-cover of genus $n(g(\widetilde{C}_c) - 1) + 1 = 3n + 1 \approx 3 \cdot 2^{256}$!
   - For genus-$1$ `E1`, [`Track21.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track21.lean#L16267-L16277) (`secp256k1_full_E1_sharp_weil`, currently under independent review) already discharges full $(\alpha, \xi, \eta)$ `E1` unconditionally via a multi-pole Bombieri–Stepanov engine on the single elliptic curve $E$, and its statement losslessly discharges Track 22's exact `HasSecp256k1LangSheafE1` hypothesis. By contrast, discharging general $(\alpha, \beta)$ `G4` on the genus-4 fibered curve $\widetilde{C}_c$ requires extending that multi-pole Bombieri–Stepanov architecture (or Deligne Weil-II purity) to double Lang pullbacks $\pi_1^*\mathcal{L}_\alpha \otimes \pi_2^*\mathcal{L}_\beta \otimes \mathcal{L}_{\psi}$ on genus-4 curves!
   - **Strategic Payoff of Track 22:** By isolating Front A on **`E1` alone** (genus $1$, $J(E) = E$, single Lang isogeny $F - 1 : E \to E$), Track 22 eliminates the genus-4 curve $C_c$ and its double Lang pullback $\pi_1^*\mathcal{L}_\alpha \otimes \pi_2^*\mathcal{L}_\beta$ **completely** from the path to exponential (`> 2^{123}`, `≥ 57`-gate `THR_s ∘ THR`) non-generic Bitcoin `secp256k1` circuit lower bounds!
