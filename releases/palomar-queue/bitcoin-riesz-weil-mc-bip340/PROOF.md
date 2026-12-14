# Mathematical Architecture & 62-Theorem Concordance for `bitcoin-riesz-weil-mc-bip340`

This document records the complete mathematical proof architecture formalized unconditionally in pure Mathlib4 (`RieszWeilMC/` and [`Solution.lean`](./Solution.lean)), audited against [`Challenge.lean`](./Challenge.lean) by [`Audit.lean`](./Audit.lean), and independently cross-checked by [`verify_track33.py`](./verify_track33.py).

---

## 1. Finite-Sum Discrete Trapezoidal Reproducing Kernel (`RieszWeilMC/RieszLyapunovEngine.lean`)

Let $e(\theta) := \exp(2\pi i \theta)$ (`eCircle`). For $R \ge 1$, the discrete Fejér kernel (`fejerKernel`) satisfies (`fejerKernel_eq_normSq_div`, `norm_fejerKernel_eq_re`):
$$
K_R(\varphi) := \sum_{|k| < R} \left(1 - \frac{|k|}{R}\right) e(k\varphi) = \frac{1}{R}\left|\sum_{r=0}^{R-1} e(r\varphi)\right|^2 \ge 0.
$$
All proofs in the Track 33 engine (`RieszLyapunovEngine.lean`, `CollapseAndMinorants.lean`, `SingleOutputFloors.lean`, `SignRankAndMultiOutput.lean`) use strictly finite sums and invoke zero `MeasureTheory` lemmas (note that embedded `WeilCharSumEngine.lean` and modules importing `Mathlib` import standard Mathlib complex-analysis modules that transitively pull `Mathlib.MeasureTheory.*`).

For $0 < B < A$, center shift $c$, and grid size $M$, define the shifted trapezoidal kernel (`trapKernel`):
$$
T_{A,B,c}(\varphi) := e(c\varphi) \cdot \frac{A K_A(\varphi) - B K_B(\varphi)}{A - B}.
$$
Its Fourier coefficients equal $1$ identically for $c - B \le n \le c + B$ and vanish for $|n - c| \ge A$. Whenever $c \le B$, $N \le c + B + 1$, $c + A \le M$, and $A + N \le M + c + 1$, every degree-$< N$ trigonometric polynomial $P(\theta) = \sum_{x < N} a_x e(x\theta)$ satisfies exact zero-aliasing discrete reproduction (`trapezoidal_exact_reproduction_general`, specialized to arbitrary-subset Riesz products in `trapezoidal_exact_reproduction_subset`):
$$
P(\theta) = \frac{1}{M} \sum_{t=0}^{M-1} P\!\left(\frac{t}{M}\right) T_{A,B,c}\!\left(\theta - \frac{t}{M}\right).
$$
Summing over $\theta = \xi / p$ ($\xi \in \mathrm{Fin}\,p$) via finite orthogonality (`fejerKernel_prime_avg_le`, `trapezoidal_prime_L1_bound`, valid for $B \le p$ and $A < 2p$) yields `trigPoly_modulus_L1_le_grid_L1`:
$$
\frac{1}{p} \sum_{\xi=0}^{p-1} \left|P\!\left(\frac{\xi}{p}\right)\right|
\le \left(\frac{A}{A - B}\left(1 + 2\max\!\left(0, 1 - \frac{p}{A}\right)\right) + \frac{B}{A - B}\right)
    \cdot \frac{1}{M}\sum_{t=0}^{M-1} \left|P\!\left(\frac{t}{M}\right)\right|.
$$
On literal `secp256k1` ($p, n$) and `NIST P-521` ($p, n$), `800000 * (2^{m+1} - q) ≤ 2^{m+1}` gives:
- **Half-cube** ($2^m < q < 2^{m+1}$, $A = 2^{m+1}$, $B = 2^{m-1}$, $M = 4 \cdot 2^m$): $K_{\mathrm{half}} = \frac{5}{3} + \frac{8}{3}(1 - q / 2^{m+1}) \le \frac{500001}{300000}$.
- **Full-cube** ($N \le 2^{m+1}$, $A = 2^{m+1}$, $B = 2^m$, $M = 2^{m+2}$): $K_{\mathrm{full}} = 3 + 4(1 - q / 2^{m+1}) \le \frac{3000005}{1000000}$.

---

## 2. 1-Term Rational Lyapunov Riesz–Weil Transfer & Discrete Dirichlet `L¹` (`RieszWeilMC/RieszLyapunovEngine.lean`)

For any bit-subset $S \subseteq \mathrm{Fin}\,m$ and mask $a : \mathrm{Fin}\,m \to \mathrm{Bool}$, the subset Riesz product (`subsetRieszProd`) satisfies
$$
R_{S, a}(\theta) := \prod_{j \in S} \left(1 + (-1)^{a_j} e(2^j \theta)\right), \qquad
|R_{S, a}(\theta)| = \prod_{j \in S} 2 |\mathrm{trig}_{a_j}(\pi 2^j \theta)|,
$$
and `walshRieszSum a θ = subsetRieszProd Finset.univ a θ` (`walshRieszSum_eq_subsetRieszProd_univ`, `subsetRieszProd_eq_trigPoly`). Internally, using the 1-term rational Lyapunov weight $w(\theta) := 1 + \frac{2}{7}|\sin(\pi\theta)|$ (excluded from `Challenge.lean`) with transfer upper bound $\lambda := \frac{53}{40} = 1.325$ (adapting Fouvry & Mauduit 1996):
1. **Active step ($j \in S$):** Setting $u = |\cos(\pi\theta/2)|$, $v = |\sin(\pi\theta/2)|$, $s = |\sin(\pi\theta)| = 2uv \in [0, 1]$, we have $u + v = \sqrt{1 + s}$ and $\sqrt{1 + s} + \frac{2}{7} \le \frac{53}{40}(1 + \frac{2}{7} s)$ from the positive-definite rational quadratic $(11236 s^2 - 16708 s + 6281)/78400 > 0$ (discriminant $-3{,}136{,}000 < 0$).
2. **Gap step ($j \notin S$):** A halving step replaces $w(\theta)$ by $\frac{1}{2}(w(\theta/2) + w(\theta/2 + 1/2)) \le 1 + \frac{283}{1400} = \frac{1683}{1400} =: M_{\mathrm{gap}}$ (via $\sqrt{2} \le 283/200$), and the post-gap active step $(u + v) M_{\mathrm{gap}} \le \frac{53}{40}(1 + \frac{2}{7} s)$ reduces to a strictly positive polynomial in $t = 1 - s \ge 0$.
3. **Exported weight-free bounds:**
   - **Uniform arbitrary-subset shifted dyadic bound** (`subset_riesz_shifted_dyadic_L1_le`, `subset_riesz_dyadic_L1_le`): $\le \frac{9}{7}(\frac{53}{40})^{|S|}$ for ALL $S \subseteq \mathrm{Fin}\,m$, $q \ge 1$, mask $a$, and shift $\alpha \in \mathbb{R}$.
   - **Tight `q = 4` full-cube bound** (`walsh_riesz_q4_dyadic_L1_le`): $\le \frac{164143}{140000}(\frac{53}{40})^m$ (via $1 + \frac{2}{7}\frac{1 + \sqrt{2}}{4} \le \frac{164143}{140000}$).
   - **Prime-modulus transfers** (`modulus_walsh_riesz_L1_le_tight`, `modulus_subset_riesz_L1_le`).
   - **Discrete Dirichlet & shifted geometric `L¹`** (`discrete_dirichlet_even_grid_L1_le`: $\le \frac{2}{\pi}\ln(2H) + 2$ using $\frac{1}{\sin x} \le \frac{1}{x} + \frac{x}{3}$ on $(0, \pi/2]$ and $\sum_{t=1}^{H-1} 1/t \le \ln H + 1$; `shifted_geometric_modulus_L1_le`: $\le \ln p + 3$).

---

## 3. Linear-Subspace Collapse, Log-Free Minorants, & Smooth Cubic Shift Non-Squareness (`RieszWeilMC/CollapseAndMinorants.lean`)

1. **Linear-Subspace Collapse (`mc_affine_subspace_collapse`):** Inducting on the `AND` gates of an unrestricted arbitrary-depth `MCCircuit m 1` (Schnorr 1988; Boyar–Peralta–Pochuev 2000; Boyar–Find 2015, p. 4, the affine-subspace collapse immediately preceding Proposition 1.4, which states the resulting nonlinearity bound): at each gate $L(x) \wedge R(x)$ with $L(x) = \langle \ell, x \rangle + c_0$ on $K^\perp$, adding $\ell$ to $K$ restricts to $(K + \mathbb{F}_2 \ell)^\perp$ where $L$ is constant, forcing the gate output to be affine. After $k = \mathrm{mcSize}(C)$ gates, $C$ agrees with $\langle a, x \rangle + b$ on $K^\perp$ with $\dim_{\mathbb{F}_2} K \le k$ and indicator $\mathbf{1}_{K^\perp}(x) = |K|^{-1}\sum_{w \in K} (-1)^{\langle w, x \rangle}$. This yields `mc_lower_of_walsh_flat`, `mc_lower_of_weighted_minorant`, and `maj_poly1_lower_of_walsh_flat`.
2. **Paired-Sine $\sin^2$ Minorant for Even-`y` BIP-340 `lift_x` (`sineMask_eq_stdAddChar`, `sineMask_mul_lsb_eq_sin`, `sin_sq_le_sin_and_eCircle`):**
   With $\mathrm{sineMask}\ q\ t = (-1)^{t \bmod 2} \sin(\pi t / q) = \frac{i}{2}(\psi_q(\frac{q-1}{2} t) - \psi_q(-\frac{q-1}{2} t))$, the **4-character agreement weight** $W_{\mathrm{agree}}(k) = \mathrm{sineMask}\ n\ k \cdot \mathrm{sineMask}\ p\ y$ cancels the negation parity flip between $(k, y)$ and $(n - k, p - y)$ and satisfies $\mathrm{bip340\_sign}(x)\cdot W_{\mathrm{agree}}(k) = \sin(\pi k/n)\sin(\pi y/p) \ge W_{\mathrm{minor}}(k) := \sin^2(\pi k/n)\sin^2(\pi y/p)$. The **9-character squared minorant** expands into 1 DC constant term ($\frac{1}{4}$) plus 8 non-DC characters: **6 with $\eta \neq 0$** (modes $(0, \pm 1)$ and $(\pm 1, \pm 1)$, bounded by $4\sqrt{p}$) and **2 with $\eta = 0, \alpha \neq 0$** (modes $(\pm 1, 0)$, bounded by $3\sqrt{p}$ at $\xi \neq 0$ and $|-1| = 1$ at $\xi = 0$). Both $\ln p$ and $\ln n$ are eliminated with **zero `G4` assumption**.
3. **Taproot Symmetric $\cos^2$ & Bit-$j$ Shifted-Sine Minorants (`taproot_cos_sq_minorant`, `bit_j_shifted_sin_minorant`):** Zero-log $\cos^2(2\pi k/n)$ minorant for Taproot symmetric ECDLP, zero-log `sineMask` / $\sin(2\pi x/p)$ minorants for LSB and MSB of $x(kG)$, and single-log $\sin(2\pi(x + 1/2)/2^{j+1})$ minorant for every bit $j$.
4. **Universal Smooth Cubic Shift Non-Squareness (`smooth_cubic_shift_prod_not_isSquare`):** For every prime $p \ge 5$, smooth cubic $H(X) = X^3 + aX + b$ ($4a^3 + 27b^2 \neq 0$), and $c_1 \neq c_2 \in \mathbb{F}_p$, $H(X + c_1) H(X + c_2)$ is monic of degree $6$ and never a square in $\mathbb{F}_p[X]$.

---

## 4. Zero-Hypothesis `secp256k1` & `NIST P-521` Flagships (`SingleOutputFloors.lean` & `SignRankAndMultiOutput.lean`)

- **Zero-Hypothesis Full `E1` Sharp Weil on `NIST P-521` (`p521_full_E1_sharp_weil`, `p521_pure_lang_eq_neg_one`):** Wires Ben Carman's 27-step ECPP certificate (`RieszWeilMC/ECPP.lean`, `RieszWeilMC/P521.lean`) directly into `nist_type_a_neg3_full_E1_sharp_weil_impl` (`RieszWeilMC/LangWeilStage2B.lean`), matching `secp256k1` with `≤ 4√p` ($\eta \neq 0$) and `≤ 3√p` ($\eta = 0, \xi \neq 0$) unconditionally.
- **Single-Output Flagships (14 Concrete Floors + 2 Clean Walsh-Flatness Ceilings):** All 255-bit (`secp256k1`) and 520-bit (`NIST P-521`) floors discharge via small-power rational certificates (`pow_53_40_16_le`, `pow_53_40_128_le`): `isValidX` `MC ≥ 21 / 46`, `MAJ ∘ XOR > 1,984,197 (> 2^{20.92}) / > 6.26 × 10^{13} (> 2^{45.83})`, Taproot sym ECDLP `MC ≥ 19 / 44`, even-`y` BIP-340 `lift_x` `MC ≥ 18 / 43`, scalar-mult LSB `MC ≥ 20 / 45`, MSB `MC ≥ 20 / 45`, EVERY bit `j` `MC ≥ 12 / 36`.
- **Arbitrary Bit-Partition `signRank` & `UPP` (`arbitrary_bit_partition_gram_offdiag_le` + 4 Concrete Floors):** For ANY subset $S \subseteq \mathrm{Fin}\,m$ (`|S| = 242` on `secp256k1`, `|S| = 491` on `NIST P-521`), off-diagonal Gram entries satisfy $|G(v_1, v_2)| \le 6\sqrt{p}\,K_{\mathrm{half}}\frac{9}{7}(\frac{53}{40})^{|S|}$ via `smooth_cubic_shift_prod_not_isSquare` + Stepanov–Weil (`WeilCharSumEngine.lean`) + `modulus_subset_riesz_L1_le`. Gershgorin row sums + Forster (`ForsterSignRank.lean`) + Paturi–Simon (`upp_ge_log_signRank`) yield `signRank ≥ 54`, `UPP.depth ≥ 6` (`secp256k1`) and `signRank ≥ 11760`, `UPP.depth ≥ 14` (`NIST P-521`).
- **Truncated Multi-Output `k ↦ x_{0..d-1}(kG)` (`low_d_block_factorized_L1_le`, `cofactor_one_low_d_block_walsh_le` + 4 Concrete Floors):** Exact block factorization + 2D dyadic grid split (`t = t_0 + r L`) + `subset_riesz_shifted_dyadic_L1_le` + `discrete_dirichlet_even_grid_L1_le` establish uniform Walsh bias $< 2^{-3}$ and affine linear independence simultaneously, feeding `sharing_mcCircuit_ge_d_add_m` & `sharing_b2Circuit_nl_ge_d_add_m` (`BiasSharingTheorem.lean`) to certify `MC, C_{B₂}^{nl} ≥ 25` at $d = 22$ (`secp256k1`) and `≥ 84` at $d = 81$ (`NIST P-521`).

---

## 5. Complete 62-Theorem Concordance (`Challenge.lean` ↔ `Solution.lean` ↔ `comparator.json` ↔ `Audit.lean`)

| # | Public Declaration in `Solution.lean` (Namespace `RieszWeilMC`) | Proof Module | Summary |
|---:|---|---|---|
| 1 | `walshRieszSum_eq_subsetRieszProd_univ` | `RieszLyapunovEngine.lean` | Exact Riesz product factorization `F_a(θ) = R_{univ, a}(θ)` |
| 2 | `subsetRieszProd_eq_trigPoly` | `RieszLyapunovEngine.lean` | Trigonometric polynomial expansion of subset Riesz products `R_{S, a}` |
| 3 | `fejerKernel_eq_normSq_div` | `RieszLyapunovEngine.lean` | Exact Fejér identity `K_R(φ) = \|∑_{r < R} e(r φ)\|² / R` |
| 4 | `norm_fejerKernel_eq_re` | `RieszLyapunovEngine.lean` | Nonnegativity & `‖K_R(φ)‖ = Re(K_R(φ))` |
| 5 | `fejerKernel_prime_avg_le` | `RieszLyapunovEngine.lean` | Prime-modulus Fejér average bound via finite sums |
| 6 | `trapezoidal_prime_L1_bound` | `RieszLyapunovEngine.lean` | Prime-modulus `L¹` constant for `trapKernel A B c` |
| 7 | `trapezoidal_exact_reproduction_general` | `RieszLyapunovEngine.lean` | Zero-aliasing discrete reproduction for general degree-`< N` trig polys |
| 8 | `trapezoidal_exact_reproduction_subset` | `RieszLyapunovEngine.lean` | Zero-aliasing discrete reproduction for subset Riesz products `R_{S, a}` |
| 9 | `trigPoly_modulus_L1_le_grid_L1` | `RieszLyapunovEngine.lean` | Master finite-orthogonality modulus-to-grid `L¹` transfer theorem |
| 10 | `subset_riesz_shifted_dyadic_L1_le` | `RieszLyapunovEngine.lean` | Uniform arbitrary-subset shifted dyadic `L¹` bound `≤ (9/7)(53/40)^\|S\|` |
| 11 | `subset_riesz_dyadic_L1_le` | `RieszLyapunovEngine.lean` | Unshifted arbitrary-subset dyadic `L¹` bound `≤ (9/7)(53/40)^\|S\|` |
| 12 | `walsh_riesz_q4_dyadic_L1_le` | `RieszLyapunovEngine.lean` | Tight `q = 4` full-cube dyadic `L¹` bound `≤ (164143/140000)(53/40)^m` |
| 13 | `modulus_walsh_riesz_L1_le_tight` | `RieszLyapunovEngine.lean` | Half-cube prime-modulus Walsh `L¹` bound `≤ K_half (164143/140000)(53/40)^m` |
| 14 | `modulus_subset_riesz_L1_le` | `RieszLyapunovEngine.lean` | Half-cube prime-modulus arbitrary-subset Riesz `L¹` bound |
| 15 | `discrete_dirichlet_even_grid_L1_le` | `RieszLyapunovEngine.lean` | Even-grid discrete Dirichlet `L¹` bound `≤ (2/π) ln(2H) + 2` |
| 16 | `shifted_geometric_modulus_L1_le` | `RieszLyapunovEngine.lean` | Shifted prime-modulus geometric sum `L¹` bound `≤ ln p + 3` |
| 17 | `mc_affine_subspace_collapse` | `CollapseAndMinorants.lean` | Linear-subspace collapse for arbitrary-depth `MCCircuit m 1` |
| 18 | `mc_lower_of_walsh_flat` | `CollapseAndMinorants.lean` | Universal `MC` lower bound from uniform Walsh flatness |
| 19 | `mc_lower_of_weighted_minorant` | `CollapseAndMinorants.lean` | Universal promise-domain weighted minorant `MC` criterion |
| 20 | `maj_poly1_lower_of_walsh_flat` | `CollapseAndMinorants.lean` | Universal `MAJ ∘ XOR` (`ComputedByMajOfPolyDeg 1`) lower bound |
| 21 | `sineMask_eq_stdAddChar` | `CollapseAndMinorants.lean` | Exact 2-character additive expansion of `sineMask q t` |
| 22 | `sineMask_mul_lsb_eq_sin` | `CollapseAndMinorants.lean` | Parity sign cancellation `sineMask q t * (-1)^{t % 2} = sin(πt/q)` |
| 23 | `sin_sq_le_sin_and_eCircle` | `CollapseAndMinorants.lean` | Paired-sine `sin²(πt/q) ≤ sin(πt/q)` minorant & 3-term expansion |
| 24 | `taproot_cos_sq_minorant` | `CollapseAndMinorants.lean` | Log-free `cos²(2πk/n)` minorant for Taproot symmetric ECDLP |
| 25 | `bit_j_shifted_sin_minorant` | `CollapseAndMinorants.lean` | Shifted-sine `sin(2π(x+1/2)/2^{j+1})` minorant for EVERY bit `j` |
| 26 | `smooth_cubic_shift_prod_not_isSquare` | `CollapseAndMinorants.lean` | Smooth Weierstrass cubic shift-product `H(X+c₁)H(X+c₂)` non-squareness |
| 27 | `p521_full_E1_sharp_weil` | `SingleOutputFloors.lean` | Zero-hypothesis full `E1` sharp Weil bound (`≤ 4√p` / `≤ 3√p`) on `NIST P-521` |
| 28 | `p521_pure_lang_eq_neg_one` | `SingleOutputFloors.lean` | Pure Lang character sum `= -1` on literal `NIST P-521` |
| 29 | `cofactor_one_validX_walsh_flat` | `SingleOutputFloors.lean` | Universal curve-membership Walsh flatness (`≤ 3 √p L1p`) |
| 30 | `cofactor_one_taproot_sym_mc_bound` | `SingleOutputFloors.lean` | Universal Taproot symmetric ECDLP `MC` bound (zero log) |
| 31 | `cofactor_one_bip340_lift_x_mc_bound` | `SingleOutputFloors.lean` | Universal even-`y` `lift_x(x) ↦ lsb(k)` `MC` bound (zero `G4`, zero log) |
| 32 | `cofactor_one_smul_x_lsb_mc_bound` | `SingleOutputFloors.lean` | Universal scalar-mult LSB `k ↦ x_0(kG)` `MC` bound (zero log) |
| 33 | `cofactor_one_smul_x_msb_mc_bound` | `SingleOutputFloors.lean` | Universal scalar-mult MSB `k ↦ x_m(kG)` `MC` bound (zero log) |
| 34 | `cofactor_one_smul_x_any_bit_mc_bound` | `SingleOutputFloors.lean` | Universal scalar-mult EVERY bit `j` `k ↦ x_j(kG)` `MC` bound |
| 35 | `secp256k1_isValidX_walsh_flat` | `SingleOutputFloors.lean` | Uniform Walsh flatness of `secp256k1` `isValidSecpX` (`1984197 * \|W\| < 2^255`) |
| 36 | `p521_isValidX_walsh_flat` | `SingleOutputFloors.lean` | Uniform Walsh flatness of `NIST P-521` `isValidP521X` (`62620208638354 * \|W\| < 2^520`) |
| 37 | `secp256k1_isValidX_mc_ge_21` | `SingleOutputFloors.lean` | Bitcoin `secp256k1` `isValidSecpX` (`x < 2^255`): `MC ≥ 21` |
| 38 | `secp256k1_isValidX_maj_xor_gt` | `SingleOutputFloors.lean` | Bitcoin `secp256k1` `isValidSecpX`: `MAJ ∘ XOR > 1,984,197 > 2^{20.92}` |
| 39 | `p521_isValidX_mc_ge_46` | `SingleOutputFloors.lean` | `NIST P-521` `isValidP521X` (`x < 2^520`): `MC ≥ 46` |
| 40 | `p521_isValidX_maj_xor_gt` | `SingleOutputFloors.lean` | `NIST P-521` `isValidP521X`: `MAJ ∘ XOR > 6.26 × 10^{13} > 2^{45.83}` |
| 41 | `secp256k1_taproot_sym_ecdlp_mc_ge_19` | `SingleOutputFloors.lean` | Bitcoin `secp256k1` Taproot symmetric ECDLP: `MC ≥ 19` |
| 42 | `p521_taproot_sym_ecdlp_mc_ge_44` | `SingleOutputFloors.lean` | `NIST P-521` Taproot symmetric ECDLP: `MC ≥ 44` |
| 43 | `secp256k1_bip340_lift_x_mc_ge_18` | `SingleOutputFloors.lean` | Bitcoin `secp256k1` even-`y` BIP-340 `lift_x(x) ↦ lsb(k)` (zero `G4`): `MC ≥ 18` |
| 44 | `p521_bip340_lift_x_mc_ge_43` | `SingleOutputFloors.lean` | `NIST P-521` even-`y` `lift_x(x) ↦ lsb(k)` (zero `G4`): `MC ≥ 43` |
| 45 | `secp256k1_smul_x_lsb_mc_ge_20` | `SingleOutputFloors.lean` | Bitcoin `secp256k1` scalar-mult LSB `k ↦ x_0(kG)`: `MC ≥ 20` |
| 46 | `secp256k1_smul_x_msb_mc_ge_20` | `SingleOutputFloors.lean` | Bitcoin `secp256k1` scalar-mult MSB `k ↦ x_{255}(kG)`: `MC ≥ 20` |
| 47 | `secp256k1_smul_x_any_bit_mc_ge_12` | `SingleOutputFloors.lean` | Bitcoin `secp256k1` scalar-mult EVERY bit `j < 256`: `MC ≥ 12` |
| 48 | `p521_smul_x_lsb_mc_ge_45` | `SingleOutputFloors.lean` | `NIST P-521` scalar-mult LSB `k ↦ x_0(kG)`: `MC ≥ 45` |
| 49 | `p521_smul_x_msb_mc_ge_45` | `SingleOutputFloors.lean` | `NIST P-521` scalar-mult MSB `k ↦ x_{520}(kG)`: `MC ≥ 45` |
| 50 | `p521_smul_x_any_bit_mc_ge_36` | `SingleOutputFloors.lean` | `NIST P-521` scalar-mult EVERY bit `j < 521`: `MC ≥ 36` |
| 51 | `arbitrary_bit_partition_gram_offdiag_le` | `SignRankAndMultiOutput.lean` | Universal arbitrary bit-subset Gram off-diagonal bound |
| 52 | `secp256k1_isValidX_arbitrary_partition_signRank_ge_54` | `SignRankAndMultiOutput.lean` | Bitcoin `secp256k1` arbitrary `(242, 13)` partition: `signRank ≥ 54` |
| 53 | `secp256k1_isValidX_arbitrary_partition_upp_ge_6` | `SignRankAndMultiOutput.lean` | Bitcoin `secp256k1` arbitrary `(242, 13)` partition: `UPPProtocol.depth ≥ 6` |
| 54 | `p521_isValidX_arbitrary_partition_signRank_ge_11760` | `SignRankAndMultiOutput.lean` | `NIST P-521` arbitrary `(491, 29)` partition: `signRank ≥ 11,760` |
| 55 | `p521_isValidX_arbitrary_partition_upp_ge_14` | `SignRankAndMultiOutput.lean` | `NIST P-521` arbitrary `(491, 29)` partition: `UPPProtocol.depth ≥ 14` |
| 56 | `low_d_block_factorized_L1_le` | `SignRankAndMultiOutput.lean` | Factorized low-`d` block `L¹` bound via 2D dyadic grid split |
| 57 | `cofactor_one_low_d_block_walsh_le` | `SignRankAndMultiOutput.lean` | Universal cofactor-1 multi-output `k ↦ x_{0..d-1}(kG)` uniform Walsh bound |
| 58 | `secp256k1_smul_low22_mc_ge_25` | `SignRankAndMultiOutput.lean` | Bitcoin `secp256k1` multi-output `k ↦ x_{0..21}(kG)`: `MC ≥ 25` |
| 59 | `secp256k1_smul_low22_b2_nl_ge_25` | `SignRankAndMultiOutput.lean` | Bitcoin `secp256k1` multi-output `k ↦ x_{0..21}(kG)`: full-`B₂` `C_{B₂}^{nl} ≥ 25` |
| 60 | `p521_smul_low81_mc_ge_84` | `SignRankAndMultiOutput.lean` | `NIST P-521` multi-output `k ↦ x_{0..80}(kG)`: `MC ≥ 84` |
| 61 | `p521_smul_low81_b2_nl_ge_84` | `SignRankAndMultiOutput.lean` | `NIST P-521` multi-output `k ↦ x_{0..80}(kG)`: full-`B₂` `C_{B₂}^{nl} ≥ 84` |
| 62 | `track33_unconditional_bitcoin_p521_master_capstone` | `SignRankAndMultiOutput.lean` | Unified 20-conjunct master capstone bundling all 22 concrete zero-hypothesis floors (incl. standalone LSB and MSB `≥ 20 / 45`) |

---

## 6. Verified Citations & References

1. **É. Fouvry & C. Mauduit**, *"Sommes des chiffres et nombres presque premiers"*, *Mathematische Annalen* **305** (1996), pp. 571–599 (`https://doi.org/10.1007/BF01444238`).
2. **É. Fouvry & C. Mauduit**, *"Méthodes de crible et fonctions sommes des chiffres"*, *Acta Arithmetica* **77** (1996), pp. 339–351 (`https://doi.org/10.4064/aa-77-4-339-351`).
3. **C. P. Schnorr**, *"The multiplicative complexity of Boolean functions"*, *AAECC-6* (1988), LNCS **357**, pp. 45–58 (`https://doi.org/10.1007/3-540-51083-4_47`).
4. **J. Boyar, R. Peralta & D. Pochuev**, *"On the multiplicative complexity of Boolean functions over the basis $(\wedge, \oplus, 1)$"*, *Theoretical Computer Science* **235**(1) (2000), pp. 43–57 (`https://doi.org/10.1016/S0304-3975(99)00182-6`).
5. **J. Boyar & M. G. Find**, *"Cancellation-free circuits in unbounded and bounded depth"*, NIST Technical Publication (2015), p. 4 (`https://tsapps.nist.gov/publication/get_pdf.cfm?pub_id=919080#page=4`; affine-subspace collapse immediately preceding Proposition 1.4, which states the resulting nonlinearity bound).
6. **J. Forster**, *"A linear lower bound on the unbounded error probabilistic communication complexity"*, *Journal of Computer and System Sciences* **65**(4) (2002), pp. 612–625 (`https://doi.org/10.1016/S0022-0000(02)00019-3`).
7. **R. Paturi & J. Simon**, *"Probabilistic communication complexity"*, *Journal of Computer and System Sciences* **33**(1) (1986), pp. 106–123 (`https://doi.org/10.1016/0022-0000(86)90046-2`).
8. **E. Bombieri**, *"Counting points on curves over finite fields (d'après S. A. Stepanov)"*, *Séminaire Bourbaki*, Vol. 15 (1972/1973), Exp. No. 430 (published 1974), pp. 234–241 (`https://www.numdam.org/item/SB_1972-1973__15__234_0/`).
9. **S. A. Stepanov**, *"An elementary proof of the Hasse–Weil theorem for hyperelliptic curves"* / *"Congruences in two unknowns"*, *Izv. Akad. Nauk SSSR Ser. Mat.* **36** (1972), pp. 683–711 (`https://www.mathnet.ru/eng/im2197` / *J. Number Theory* **4** (1972), pp. 118–143, `https://doi.org/10.1016/0022-314X(72)90013-3`).
10. **P. Wuille, J. Nick & T. Ruffing**, *BIP 340: Schnorr Signatures for secp256k1* (`https://bips.dev/340/`), **Certicom Research**, *SEC 2: Recommended Elliptic Curve Domain Parameters (Version 2.0)* (2010) (`https://www.secg.org/sec2-v2.pdf`), & **NIST**, *FIPS 186-4* (2013) (`https://doi.org/10.6028/NIST.FIPS.186-4`).
11. **A. A. Razborov & S. Rudich**, *"Natural Proofs"*, *Journal of Computer and System Sciences* **55**(1) (1997), pp. 24–35 (`https://doi.org/10.1006/jcss.1997.1494`).
12. **B. Carman**, upstream Lean 4 Goldwasser–Kilian ECPP & `NIST P-521` group-order primality infrastructure embedded in `RieszWeilMC/ECPP.lean` and `RieszWeilMC/P521.lean`.
