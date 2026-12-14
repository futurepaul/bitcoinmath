# Track 33 Proof Architecture — 1-Term Rational Lyapunov Riesz–Weil Engine & Bitcoin `secp256k1` / `NIST P-521` Unconditional Lower Bounds

This document summarizes the exact mathematical proof chain formalized across [Track33Core.lean](../../../RhoFloor/Frontier/Track33Core.lean) (Sections 0–3, using finite sums throughout with no `MeasureTheory` lemmas invoked; both Lean modules import `Mathlib`) and [Track33.lean](../../../RhoFloor/Frontier/Track33.lean) (Sections 4–5), independently checked by [verify_track33.py](verify_track33.py).

---

## Section 1 (`A1.1`): Finite-Sum Discrete Trapezoidal Reproducing Kernel

Let $e(\theta) := \exp(2\pi i \theta)$ (`eCircle`). For $R \ge 1$, the discrete Fejér kernel (`fejerKernel`) satisfies (`fejerKernel_eq_normSq_div`, `norm_fejerKernel_eq_re`):
$$
K_R(\varphi) := \sum_{|k| < R} \left(1 - \frac{|k|}{R}\right) e(k\varphi) = \frac{1}{R}\left|\sum_{r=0}^{R-1} e(r\varphi)\right|^2 \ge 0.
$$
For $0 < B < A$, center shift $c$, and grid size $M$, define (`trapKernel`)
$$
T_{A,B,c}(\varphi) := e(c\varphi) \cdot \frac{A K_A(\varphi) - B K_B(\varphi)}{A - B}.
$$
Its Fourier coefficients $\widehat{T}_{A,B,c}(n)$ equal $1$ identically for all $c - B \le n \le c + B$ and vanish for $|n - c| \ge A$. Consequently, if $c \le B$, $N \le c + B + 1$, $c + A \le M$, and $A + N \le M + c + 1$, every trigonometric polynomial $P(\theta) = \sum_{x < N} a_x e(x\theta)$ satisfies the **exact zero-aliasing discrete reproducing identity** (`trapezoidal_exact_reproduction_general`, specialized to subset Riesz products in `trapezoidal_exact_reproduction_subset`):
$$
P(\theta) = \frac{1}{M} \sum_{t=0}^{M-1} P\!\left(\frac{t}{M}\right) T_{A,B,c}\!\left(\theta - \frac{t}{M}\right).
$$
Summing over $\theta = \xi / p$ ($\xi \in \mathrm{Fin}\,p$) and applying finite orthogonality of $K_R(\xi/p - \varphi)$ (`fejerKernel_prime_avg_le` and `trapezoidal_prime_L1_bound`, valid for $B \le p$ and $A < 2p$ via finite sums alone) gives (`trigPoly_modulus_L1_le_grid_L1`):
$$
\frac{1}{p} \sum_{\xi=0}^{p-1} \left|P\!\left(\frac{\xi}{p}\right)\right|
\le \left(\frac{A}{A - B}\left(1 + 2\max\!\left(0, 1 - \frac{p}{A}\right)\right) + \frac{B}{A - B}\right)
    \cdot \frac{1}{M}\sum_{t=0}^{M-1} \left|P\!\left(\frac{t}{M}\right)\right|.
$$
Specializing (certified in Lean from `800000 * (2^{m+1} - q) ≤ 2^{m+1}` via `K_half_le_of_gap` and `K_full_le_of_gap`):
- **Half-cube** ($2^m < p < 2^{m+1}$, $A = 2^{m+1}$, $B = 2^{m-1}$, $M = 4 \cdot 2^m$): $K_{\mathrm{half}} = \frac{5}{3} + \frac{8}{3}(1 - p / 2^{m+1}) \le \frac{500001}{300000} = 1.66667$ on literal `secp256k1` ($p, n$) and `NIST P-521` ($p, n$).
- **Full-cube** ($N \le 2^{m+1}$, $A = 2^{m+1}$, $B = 2^m$, $M = 2^{m+2}$): $K_{\mathrm{full}} = 3 + 4(1 - p / 2^{m+1}) \le \frac{3000005}{1000000} = 3.000005$ (actual exact values on `secp256k1` and `NIST P-521` are $< 3.0000000001$).

---

## Section 2 (`A1.2` + `A2.1`): 1-Term Rational Lyapunov Certificate & Uniform Subset Riesz Bound

For any bit-subset $S \subseteq \mathrm{Fin}\,m$ and mask $a : \mathrm{Fin}\,m \to \mathrm{Bool}$, the subset Riesz product (`subsetRieszProd`) is
$$
R_{S, a}(\theta) := \prod_{j \in S} \left(1 + (-1)^{a_j} e(2^j \theta)\right), \qquad
|R_{S, a}(\theta)| = \prod_{j \in S} 2 |\mathrm{trig}_{a_j}(\pi 2^j \theta)|
$$
(cosine if $a_j = 0$, sine if $a_j = 1$; proved in `norm_one_add_sign_eCircle`). On the circle, define the 1-term Lyapunov weight $w(\theta) := 1 + \frac{2}{7} |\sin(\pi\theta)|$ (`lyapunovW`) and transfer upper bound $\lambda := \frac{53}{40}$.

1. **Active step ($j \in S$, `lyapunov_transfer_step`):** Writing $u = |\cos(\pi\theta/2)|$, $v = |\sin(\pi\theta/2)|$, $s = |\sin(\pi\theta)| = 2uv \in [0, 1]$, we have $u + v = \sqrt{1 + s}$ and $\frac{1}{2}\big(2u\,w(\theta/2) + 2v\,w(\theta/2 + 1/2)\big) \le \sqrt{1+s} + \frac{2}{7}$. The inequality $\sqrt{1+s} + \frac{2}{7} \le \frac{53}{40}(1 + \frac{2}{7} s)$ follows immediately from the positive-definite rational quadratic:
   $$
   \left(\frac{291}{280} + \frac{106}{280} s\right)^2 - (1 + s) = \frac{11236 s^2 - 16708 s + 6281}{78400} > 0
   $$
   whose discriminant is $(-16708)^2 - 4(11236)(6281) = -3{,}136{,}000 < 0$.
2. **Skipped / Gap step ($j \notin S$, `lyapunov_gap_avg_le` & `lyapunov_post_gap_step`):** A pure halving step replaces $w(\theta)$ by $\frac{1}{2}(w(\theta/2) + w(\theta/2 + 1/2)) = 1 + \frac{1}{7}(u + v) \le 1 + \frac{283}{1400} = \frac{1683}{1400} =: M_{\mathrm{gap}}$ (using $\sqrt{2} \le 283/200$), and the post-gap active step inequality $(u + v) \cdot M_{\mathrm{gap}} \le \frac{53}{40}(1 + \frac{2}{7} s)$ is verified as a strictly positive quadratic in $t = 1 - s \ge 0$.
3. **Dyadic Induction & Shifted Arbitrary-Subset Bound:** Pairing $t$ and $t + q \cdot 2^{k-1}$ on $\mathrm{Fin}(q \cdot 2^m)$ yields:
   - **Tight full-cube `q = 4` bound** (`walsh_riesz_q4_dyadic_L1_le`): prefactor $1 + \frac{2}{7}\frac{1 + \sqrt{2}}{4} \le \frac{164143}{140000} \approx 1.17245$, giving $\frac{1}{4\cdot 2^m}\sum_t |F_a(t / 4\cdot 2^m)| \le \frac{164143}{140000} (53/40)^m$.
   - **Uniform arbitrary-subset shifted bound** (`subset_riesz_shifted_dyadic_L1_le`): for EVERY $S \subseteq \mathrm{Fin}\,m$, $q \ge 1$, mask $a$, and shift $\alpha \in \mathbb{R}$,
     $$
     \frac{1}{q \cdot 2^m} \sum_{t=0}^{q\cdot 2^m - 1} \left|R_{S, a}\!\left(\frac{\alpha + t}{q \cdot 2^m}\right)\right| \le \frac{9}{7} \left(\frac{53}{40}\right)^{|S|}.
     $$
   - **Elementary even-grid Dirichlet `L¹` bound** (`discrete_dirichlet_even_grid_L1_le`): for any $H \ge 1$ and $Q \le 2H$, $\frac{1}{2H}\sum_{t < 2H} |\sum_{v < Q} e(v t / 2H)| \le \frac{2}{\pi}\ln(2H) + 2$, proved using `norm_dirichlet_le_inv_abs_sin`, the sharp reciprocal-sine inequality **`inv_sin_le_inv_add_div_three`** ($\frac{1}{\sin x} \le \frac{1}{x} + \frac{x}{3}$ on $(0, \pi/2]$, derived from $\sin x > x - x^3/6$ and $(1 + x^2/3)(x - x^3/6) - x = x^3(3 - x^2)/18 \ge 0$; note that Jordan's inequality $\sin x \ge \frac{2}{\pi} x$ alone would only give leading coefficient $1$ instead of $\frac{2}{\pi}$), and the harmonic sum bound **`harmonic_sum_le_log_add_one`** ($\sum_{t=1}^{H-1} 1/t \le \ln H + 1$).

---

## Section 3 (`A1.3`): Linear-Subspace Collapse, Weighted Minorants, & Smooth Cubic Shift Non-Squareness

1. **Linear-Subspace Collapse (`mc_affine_subspace_collapse`; cf. Schnorr 1988, Boyar–Peralta–Pochuev 2000, Boyar–Find 2015 Prop. 1.4):**
   Inducting on the `AND` gates of an arbitrary-depth `MCCircuit m 1` with $k$ AND gates (`mcProgram_linearSubspace_collapse`): at each gate $L(x) \wedge R(x)$ where $L(x) = \langle \ell, x \rangle + c_0$ on the current linear subspace $K^\perp$, adding $\ell$ to $K$ restricts to the homogeneous linear subspace $(K + \mathbb{F}_2 \ell)^\perp \subseteq K^\perp$ on which $\langle \ell, x \rangle = 0$ and hence $L(x) = c_0$ is constant, forcing the gate output $c_0 \cdot R(x)$ to be affine! After $k$ gates, every wire — and hence the output — agrees with an affine function $\langle a, x \rangle + b$ on the **linear subspace** $K^\perp = \{x \in \mathbb{F}_2^m : \forall w \in K, \langle w, x \rangle = 0\}$ with $\dim_{\mathbb{F}_2}(K) \le k$ and $|K^\perp| = 2^{m - \dim K} \ge 2^{m - k}$. Because $K^\perp$ is a linear subspace (zero translation shift), its exact indicator is (`linearSubspace_indicator`)
   $$
   \mathbf{1}_{K^\perp}(x) = \frac{1}{|K|} \sum_{w \in K} (-1)^{\langle w, x \rangle}.
   $$
2. **Weighted Minorant `MC` Criterion (`mc_lower_of_weighted_minorant`):**
   On a promise index set $S_{\mathrm{idx}}$ with projection $\pi : S_{\mathrm{idx}} \to \{0, 1\}^m$, suppose real weights $W_{\mathrm{agree}}, W_{\mathrm{minor}}$ satisfy the explicit pointwise circuit-agreement minorant inequality $(-1)^{C(\pi(i))} W_{\mathrm{agree}}(i) \ge W_{\mathrm{minor}}(i)$ for every $i \in S_{\mathrm{idx}}$ (which follows from $C(\pi(i)) = f(i)$ and $(-1)^{f(i)} W_{\mathrm{agree}}(i) \ge W_{\mathrm{minor}}(i)$). If $|\sum_{i \in S_{\mathrm{idx}}} (-1)^{\langle u, \pi(i)\rangle} W_{\mathrm{agree}}(i)| \le E_{\mathrm{agree}}$ for all masks $u$ and $\sum_{i \in S_{\mathrm{idx}}} \mathbf{1}_{K^\perp}(\pi(i)) W_{\mathrm{minor}}(i) \ge c_{\mathrm{dc}} \frac{2^m}{2^{\dim K}} - E_{\mathrm{minor}}$ for every linear subspace $K \le \mathbb{F}_2^m$, then multiplying the pointwise inequality by $\mathbf{1}_{K^\perp}(\pi(i)) \ge 0$, using $C(\pi(i)) = \langle a, \pi(i) \rangle + b$ on $K^\perp$, and expanding $\mathbf{1}_{K^\perp}$ gives
   $$
   c_{\mathrm{dc}} \cdot 2^m \le 2^{\mathrm{mcSize}(C)} (E_{\mathrm{agree}} + E_{\mathrm{minor}}).
   $$
3. **Log-Free Minorants:**
   - **Taproot Symmetric ECDLP** (`taproot_cos_sq_minorant`): for $1 \le k < n$, $(-1)^{\mathbf{1}_{n < 4k < 3n}} \cos(2\pi k / n) \ge \cos^2(2\pi k / n) = \frac{1}{2} + \frac{1}{4} e(2k/n) + \frac{1}{4} e(-2k/n)$.
   - **BIP-340 / Even-`y` `lift_x(x) ↦ lsb(k)`** (`sineMask_eq_stdAddChar`, `sineMask_mul_lsb_eq_sin`, `sin_sq_le_sin_and_eCircle`): with `sineMask q t := (-1)^{t \bmod 2} \sin(\pi t / q) = \frac{1}{2i}(e(\frac{q+1}{2} t / q) - e(-\frac{q+1}{2} t / q))`, for every $k \in (\mathbb{Z}/n\mathbb{Z}) \setminus \{0\}$ with $(x, y) = kG$, the **4-character agreement weight** `W_agree k = sineMask n k * sineMask p y` satisfies `bip340_sign(x) * W_agree k = sin(πk/n) sin(πy/p) ≥ W_minor k := sin²(πk/n) sin²(πy/p)`, where the **9-character squared minorant** `W_minor k` expands into 1 DC term ($\frac{1}{4}$) plus 8 nonzero-frequency characters — eliminating both $\ln p$ and $\ln n$ and needing zero `G4`.
   - **Scalar-mult LSB & MSB** (`cofactor_one_smul_x_lsb_mc_bound`, `cofactor_one_smul_x_msb_mc_bound`): `sineMask p x` (LSB) and `sin(2πx/p)` with tiny wraparound window $x \in [p/2, 2^m)$ of size $\le 2^{m+1} - p$ (MSB) both avoid $\ln p$ completely.
   - **Scalar-mult EVERY bit $j$** (`bit_j_shifted_sin_minorant`, `cofactor_one_smul_x_any_bit_mc_bound`): $(-1)^{\lfloor x / 2^j \rfloor \bmod 2} \sin\!\left(\frac{2\pi(x + 1/2)}{2^{j+1}}\right) \ge \sin^2\!\left(\frac{2\pi(x + 1/2)}{2^{j+1}}\right)$, needing only a single shifted-geometric `L¹` factor $\ln p + 3$ (`shifted_geometric_modulus_L1_le`).
4. **Smooth Cubic Shift-Product Non-Squareness (`smooth_cubic_shift_prod_not_isSquare`):**
   For any prime $p \ge 5$, smooth short Weierstrass cubic $H(X) = X^3 + aX + b$ ($4a^3 + 27b^2 \neq 0$), and distinct shifts $c_1 \neq c_2 \in \mathbb{F}_p$, $H(X + c_1) H(X + c_2)$ is monic of degree $6$ and **never a square** in $\mathbb{F}_p[X]$ (if $H(X + c_1) H(X + c_2) = Q^2$, unique factorization + separability of $H$ forces $H(X + c_1) = H(X + c_2)$, whose $X^2$-coefficient gives $3(c_1 - c_2) = 0$, contradiction for $p \ge 5$).

---

## Section 4 (`A1.4`): Zero-Hypothesis Unconditional `secp256k1` & `NIST P-521` Flagships

- **Zero-Hypothesis `NIST P-521` Full `E1` Sharp Weil (`p521_full_E1_sharp_weil`):** wires Ben Carman's unconditional `P521UnconditionalECPP` / `P521UnconditionalWeil` facts directly into `Track21.nist_type_a_neg3_full_E1_sharp_weil`, yielding the exact `≤ 4√p` / `≤ 3√p` bound for ALL $(\alpha, \xi, \eta) \in \mathbb{Z}/n\mathbb{Z} \times \mathbb{F}_p \times \mathbb{F}_p$ with $(\xi, \eta) \neq (0, 0)$.
- **Finite Fourier Transfer + Rational Power Bounds:** All 256-bit and 521-bit bounds are proved by factoring $(53/40)^m$ through small powers (`pow_53_40_16_le`, `pow_53_40_128_le`), avoiding giant numeral expansion in `ring`:
  - `secpC = (500001/300000) * (164143/140000) * (40/53) * (39101/40000)^2 ≈ 1.40924` ($\sqrt{p}\cdot L^1 \le \text{secpC}\cdot 2^{232}$),
  - `p521C = (14143/10000) * (500001/300000) * (164143/140000) * (53/40)^8 * (39101/40000)^4 ≈ 23.9731` ($\sqrt{p}\cdot L^1 \le \text{p521C}\cdot 2^{468}$).
- Instantiating the universal cofactor-1 theorems on literal `secp256k1` and `NIST P-521` yields all 14 single-output zero-hypothesis flagships (`MC ≥ 21/46`, `MAJ ∘ XOR > 2^{20.92}/2^{45.83}`, Taproot `MC ≥ 19/44`, BIP-340 / even-`y` `lift_x` `MC ≥ 18/43`, LSB `MC ≥ 20/45`, MSB `MC ≥ 20/45`, EVERY bit `MC ≥ 12/36`).

---

## Section 5 (`A2.1`, `A2.2`, & Unified Master Capstone)

### 5.1 Arbitrary Bit-Partition `signRank` & `UPP` (`A2.1`)
For ANY subset $S \subseteq \mathrm{Fin}\,m$ of size $s$ and complement $S^c$ of size $t = m - s$, let `PartitionLeft S` ($|X| = 2^s$) and `PartitionRight S` ($|Y| = 2^t$) hold Alice's and Bob's bits, merged by `bitDecode_mergePartitionBits` (`bitDecode(merge(u, v)) = bitDecode u + bitDecode v`). For the `boolSignMatrix` $M$ of `isValidX`:
- Diagonal Gram entry: $G(v, v) = 2^s$.
- Off-diagonal Gram entry ($v_1 \neq v_2$, `arbitrary_bit_partition_gram_offdiag_le`): $c_1 \neq c_2 \in \mathbb{F}_p$, so $G(v_1, v_2) = \sum_{u \in X} \chi_2(H(u + c_1) H(u + c_2))$. By `smooth_cubic_shift_prod_not_isSquare`, `WeilCharSumEngine` (`≤ 6√p`), and `modulus_subset_riesz_L1_le` (`K_half * (9/7) * (53/40)^s`), every off-diagonal entry satisfies $|G(v_1, v_2)| \le 6 \sqrt{p}\, K_{\mathrm{half}} \cdot \frac{9}{7} (53/40)^s$.
- By the Gershgorin operator-norm bound (`hasOpNormLe_of_gram_rowSum_le`, `hasOpNormLe_of_signMatrix_offdiag_le`), `HasOpNormLe M √R` where $R = 2^s + 2^t \cdot 6 \sqrt{p}\, K_{\mathrm{half}} \cdot \frac{9}{7} (53/40)^s$.
- `ForsterSignRankFloor.forster_signRank_lower_bound_signRank` gives $2^m \le \mathrm{signRank}(M)^2 \cdot R$:
  - `secp256k1` ($m=255, s=242, t=13$, using `pow_53_40_242_le`): $53^2 R < 2^{255}$ ($\sqrt{2^{255}/R} \approx 53.04104 > 53$) $\implies \mathbf{54 \le \mathrm{signRank}(M)}$, and `ForsterSignRankFloor.upp_ge_log_signRank` certifies $\mathbf{6 \le P.\mathrm{depth}}$.
  - `NIST P-521` ($m=520, s=491, t=29$, using `pow_53_40_491_le`): $11759^2 R < 2^{520}$ ($\sqrt{2^{520}/R} \approx 11759.00366 > 11759$) $\implies \mathbf{11760 \le \mathrm{signRank}(M)}$, and `ForsterSignRankFloor.upp_ge_log_signRank` certifies $\mathbf{14 \le P.\mathrm{depth}}$.

### 5.2 Truncated Multi-Output `k ↦ x_{0..d-1}(kG)` via `Track25` (`A2.2`)
For any nonzero $c \in \mathbb{F}_2^d$, the low-$d$-bit character $g_{\mathrm{nat}}(x) = (-1)^{\langle c, x_{0..d-1}\rangle}$ is periodic modulo $2^d$ with mean $0$ on each $2^d$-block. Picking $Q$ with $p \le Q \cdot 2^d \le 2^{m+1}$ (`Q = 2^234 - 2^10`, tail `977` for `secp256k1` at `d = 22`; `Q = 2^440`, tail `1` for `NIST P-521` at `d = 81`):
- On $[0, Q \cdot 2^d)$, $\sum_{x < Q \cdot 2^d} g_{\mathrm{nat}}(x) e(x\varphi) = F_c(\varphi) \cdot D_Q(2^d \varphi)$ factors identically (`low_d_block_factorized_L1_le`).
- Transferring onto $\mathrm{Fin}\,2^{m+2}$ via `trigPoly_modulus_L1_le_grid_L1` (`K_full ≤ 3000005 / 1000000 = 3.000005` via `K_full_le_of_gap`) and splitting $t = t_0 + r L$ ($L = 2^{m+2-d}$) decouples the outer Dirichlet average (`discrete_dirichlet_even_grid_L1_le`: $\le \frac{2}{\pi}\ln L + 2$) from the inner shifted Riesz average (`subset_riesz_shifted_dyadic_L1_le`: $\le \frac{9}{7}(53/40)^d$).
- Adding the trivial tail bound $\le Q \cdot 2^d - p$ (`cofactor_one_low_d_block_walsh_le`, `track25_indep_and_bias_of_walsh_le`) gives uniform Walsh bias $< 2^{-3}$ (`m_bias = 3`: `0.101289 < 0.125` on `secp256k1`, `0.096280 < 0.125` on `NIST P-521`) AND affine linear independence simultaneously, feeding `Track25.sharing_mcCircuit_ge_d_add_m` and `Track25.sharing_b2Circuit_nl_ge_d_add_m`:
  - `secp256k1` (`d = 22, m_bias = 3`): **`MC ≥ 25`** (`secp256k1_smul_low22_mc_ge_25`) and **`C_{B₂}^{nl} ≥ 25`** (`secp256k1_smul_low22_b2_nl_ge_25`).
  - `NIST P-521` (`d = 81, m_bias = 3`): **`MC ≥ 84`** (`p521_smul_low81_mc_ge_84`) and **`C_{B₂}^{nl} ≥ 84`** (`p521_smul_low81_b2_nl_ge_84`).
