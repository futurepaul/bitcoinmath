# Track 26 Proof Draft — 100% Unconditional Literal `NIST P-521` Circuit & Router Sweep (Upgrades A2, B9a, B9b)

This document provides the complete mathematical proof blueprint corresponding 1-to-1 with [`RhoFloor/Frontier/Track26.lean`](../../../RhoFloor/Frontier/Track26.lean).

---

## Section 0: Canonical `NIST P-521` Parameters, Exact Order, & No-2-Torsion (`p521_cubic_ne_zero`)

All three Track 26 upgrades operate directly on the canonical FIPS 186-4 / SEC 2 curve `NIST P-521` (`secp521r1`, $y^2 = x^3 - 3x + b$ over $\mathbb{F}_{2^{521}-1}$) defined in `BitcoinPQShrincsVsP521Floor`, with ZERO heavy Era-2 shard imports (43 transitive `RhoFloor` modules total, 0 Era-2 shards):
- Field prime `p521_p = 2^521 - 1` (`BitcoinPQShrincsVsP521Floor.p521_p_prime`, kernel-verified Lucas–Lehmer; P-521 improvements by Ben Carman, PR #1),
- Prime group order `p521_n` (`P521UnconditionalECPP.p521_n_prime`, Ben Carman's PR #2 kernel-verified 27-step Goldwasser–Kilian ECPP),
- Exact base-point order `addOrderOf p521_G = p521_n` and cofactor-1 group cardinality `Fintype.card p521_affCurve.Point = p521_n` (`P521UnconditionalWeil.p521_addOrderOf_G`, `P521UnconditionalWeil.p521_fintype_card_eq_n`, Ben Carman's PR #4).

Moreover, `Track2.swAffCurve p521_p (-3) p521_b` is definitionally identical (`rfl`) to `BitcoinPQShrincsVsP521Floor.p521_affCurve`, so `p521_G_sw : (Track2.swAffCurve p521_p (-3) p521_b).Point := p521_G` plugs directly into `Track2` and our short-Weierstrass generator-averaging engine with zero casts.

**Proposition 0.1 (`p521_cubic_ne_zero`).**
For EVERY $x \in \mathbb{Z}/p_{521}\mathbb{Z}$, $x^3 - 3x + p_{521,b} \ne 0$.
*Proof.* If $x^3 - 3x + b = 0$, then $P = (x, 0)$ is a nonsingular affine point on `p521_affCurve` satisfying $-P = P$ (since $a_1 = a_3 = 0$), hence $2 \cdot P = 0$ and $\mathrm{addOrderOf}\;P = 2$. By Lagrange's theorem, $2 \mid |E(\mathbb{F}_{p_{521}})| = p_{521,n}$, contradicting $p_{521,n} \equiv 1 \pmod{2}$.

This exact no-2-torsion property simultaneously eliminates cubic-root error terms in both Upgrade A2 Part 2 (`p521_chiMat_eq_validIndicator`: exact $\pm 1$ agreement with `swValidSet`) and Upgrade B9a (`p521_boolSign_eq_neg_quadChar`: exact $-\chi_2(x^3 - 3x + b)$ identity on every $x < p_{521}$).

---

## Section 1 (Upgrade A2): Unconditional Generator-Averaged `NIST P-521` `lsb(k)` Floors

To keep the module completely free of Era-2 shards, Section 1 self-containedly formalizes the short-Weierstrass cubic Bézout collision bound (`≤ 4` collinear pairs sharing a fixed non-zero point difference $D$, via degree-4 rational-function intersection) and the Schatten-4 generator-averaging spectral bound (using `Track22.oddParitySign_fourier_L1_le` for the sharp `L¹` Fourier norm of odd-parity `boolSign` on $\mathbb{Z}/n\mathbb{Z}$), wired directly onto literal `p521_G` using `p521_p_prime`, `p521_n_prime`, `p521_addOrderOf_G`, and `p521_fintype_card_eq_n`.

**Theorem 1.1 (`p521_generator_avg_maj_thr_and_signRank_unconditional` & `p521_generator_avg_tc0_depth2_ge_30_unconditional`).**
With ZERO unproved primality, order, cofactor, or Weil hypotheses, we obtain two separate `(p521_n - 1) / 2` (≥ 50%) generator-population bounds (note that their intersection is not bounded below by these separate cardinality statements):
1. At least `(p521_n - 1) / 2` (≥ 50%) of all nonzero generator scalars `α ∈ (ZMod p521_n) \ {0}` simultaneously force:
   - `280,000,000,000,000 < s ∧ 2^48 < s` for every `Depth2MajCircuit 521 s` computing `swLsbAtGen` on `swValidSet 262 259` (ZERO Weil!),
   - `29 ≤ s` for every completely unrestricted `Depth2ThrCircuit 521 s`, and
   - `30 ≤ C.size` for every `TC0Circuit 521 2` (via `tc0Circuit_depth2_to_depth2Thr : ∃ D : Depth2ThrCircuit 521 (C.size - 1), ...`).
2. Separately, at least `(p521_n - 1) / 2` of all nonzero `α` force `2^34 ≤ signRank (boolSignMatrix F)` for every total Boolean extension `F : Fin (2^343) → Fin (2^177) → Bool` agreeing on `swValidSet 343 177` (using `FixedGenWeilTransferFloor.weierstrass_chi_matrix_hasOpNormLe` and `p521_chiMat_eq_validIndicator`).

---

## Section 2 (Upgrade B9a): Single-Key `isValidP521X` Exponential Circuit Floors via Truncated Pólya–Vinogradov + Stepanov–Weil

### 2.1 Truncated Pólya–Vinogradov `L¹` Bound (`sum_norm_indicatorFourierSum_fin_truncated_le`)

Let $p \ge 3$ be an odd prime, $I = \{0, 1, \dots, H - 1\} \subset \mathbb{Z}/p\mathbb{Z}$ with $H \le p$, and let $1 \le K \le \lfloor p/2 \rfloor$ be any integer frequency cutoff.

For every $m \in \{1, \dots, p - 1\}$:
1. By the triangle inequality on $H$ unit-norm terms, $\|\widehat{\mathbf{1}_I}(m)\| \le H$.
2. By exact geometric summation,
   $$\left\|\sum_{k=0}^{H-1} e\!\left(\frac{k m}{p}\right)\right\| = \frac{\left|e(H m / p) - 1\right|}{\left|e(m / p) - 1\right|} \le \frac{2}{2 \sin(\pi m / p)} = \frac{1}{\sin(\pi m / p)}.$$
Hence $\|\widehat{\mathbf{1}_I}(m)\| \le g(m) := \min(H, \sin(\pi m / p)^{-1})$.

Since $g(p - m) = g(m)$, splitting $\{1, \dots, p - 1\} = \{1, \dots, \lfloor p/2 \rfloor\} \sqcup \{\lfloor p/2 \rfloor + 1, \dots, p - 1\}$ yields
$$\sum_{\xi \ne 0} \|\widehat{\mathbf{1}_I}(\xi)\| \le 2 \sum_{m=1}^{\lfloor p/2 \rfloor} g(m).$$
Now split $\{1, \dots, \lfloor p/2 \rfloor\}$ at $K$:
- **Low frequencies ($1 \le m \le K$):** $\sum_{m=1}^K g(m) \le K H$.
- **High frequencies ($K + 1 \le m \le \lfloor p/2 \rfloor$):** For $x = \pi m / p \in (0, \pi/2]$, Taylor's bound $\sin x > x - x^3 / 6$ gives
  $$\frac{1}{\sin x} \le \frac{1}{x - x^3/6} = \frac{1}{x} + \frac{x}{6 - x^2} \le \frac{1}{x} + \frac{2}{7} x \le \frac{p}{\pi m} + \frac{\pi}{7},$$
  because $x < 1.58 \implies x^2 < 2.5 \implies 6 - x^2 \ge 7/2$. For every $m \ge 2$, $\ln((m-1)/m) \le (m-1)/m - 1 = -1/m$, so $1/m \le \ln m - \ln(m - 1)$. Telescoping over $m \in [K+1, \lfloor p/2 \rfloor]$ gives
  $$\sum_{m=K+1}^{\lfloor p/2 \rfloor} \frac{1}{m} \le \ln\!\lfloor p/2 \rfloor - \ln K.$$

Combining both halves and using $2\lfloor p/2 \rfloor \le p$ yields:
$$\sum_{\xi \ne 0} \|\widehat{\mathbf{1}_I}(\xi)\| \le 2 K H + \frac{2}{\pi} p \bigl(\ln\!\lfloor p/2 \rfloor - \ln K\bigr) + \frac{\pi}{7} p.$$

### 2.2 Truncated Weil–Pólya–Vinogradov Character-Sum Bound (`abs_sum_fin_shift_quadraticChar_eval_truncated_le`)

For any monic non-square polynomial $f \in \mathbb{F}_p[X]$ of degree $d$ and any shift $s_0 \in \mathbb{F}_p$, letting $I = s_0 + \{0, \dots, H - 1\} \subset \mathbb{F}_p$ (whose Fourier magnitudes satisfy $\|\widehat{\mathbf{1}_I}(\xi)\| = \|\widehat{\mathbf{1}_{I_0}}(\xi)\|$ by translation invariance), discrete Fourier inversion (`WeilCharSumEngine.fourier_sum_subset_eq`) gives
$$p \sum_{x \in I} \chi_2(f(x)) = H \sum_{x \in \mathbb{F}_p} \chi_2(f(x)) + \sum_{\xi \ne 0} \widehat{\mathbf{1}_I}(-\xi) \sum_{x \in \mathbb{F}_p} \chi_2(f(x))\, e_p(\xi x).$$
Applying `WeilCharSumEngine.norm_sum_quadraticChar_eval_le` ($\le (d - 1)\sqrt{p}$ at $\xi = 0$) and `WeilCharSumEngine.norm_sum_quadraticChar_eval_mul_stdAddChar_le` ($\le d\sqrt{p}$ for $\xi \ne 0$), reindexing $\xi \mapsto -\xi$, and dividing by $p$ yields:
$$\left|\sum_{u=0}^{H-1} \chi_2(f(u + s_0))\right| \le \frac{H}{p}(d - 1)\sqrt{p} + \left(\frac{2 K H}{p} + \frac{2}{\pi}\bigl(\ln\!\lfloor p/2 \rfloor - \ln K\bigr) + \frac{\pi}{7}\right) d \sqrt{p}.$$

### 2.3 Literal `NIST P-521` Gram-Matrix Instantiation ($H = 2^{396}$, $K = 2^{123}$)

Let $p = p_{521} = 2^{521} - 1$, $a = -3$, $b = p_{521,b}$. For every pair of distinct shifts $s_1 \ne s_2 \in \mathbb{F}_p$, `FixedGenWeilTransferFloor.weierstrass_cubic_shift_not_isSquare` guarantees that
$$f_{s_2 - s_1}(X) = \bigl(X^3 - 3X + b\bigr)\bigl((X + (s_2 - s_1))^3 - 3(X + (s_2 - s_1)) + b\bigr)$$
is monic, degree $6$, and not a square in $\mathbb{F}_p[X]$. Evaluating at $X = u + s_1$ recovers the shifted pair product.

Evaluating our truncated bound at $H = 2^{396}$, $K = 2^{123}$ (so $\lfloor p/2 \rfloor = 2^{520} - 1 \le 2^{520}$ and $\ln\lfloor p/2 \rfloor - \ln(2^{123}) \le 397 \ln 2$):
- Zero-frequency coefficient: $5 \cdot 2^{396} / p \le 0.0001$.
- Low-frequency coefficient: $2 \cdot 2^{123} \cdot 2^{396} / p = 2^{520} / (2^{521} - 1) \le 0.5001$.
- High-frequency log coefficient: $(2 / 3.1415) \cdot 397 \cdot 0.6931471808 \le 175.19$.
- Remainder coefficient: $\pi / 7 < 3.1416 / 7 \le 0.45$.
- Total Weil coefficient: $0.0001 + 6(0.5001 + 175.19 + 0.45) = 1056.8407 \le 1056.85$.
- With $\sqrt{p} < \sqrt{2^{521}} \le 1.4143 \cdot 2^{260}$, the pair character sum satisfies $\le 1056.85 \cdot 1.4143 \cdot 2^{260} \le 1494.9 \cdot 2^{260}$.
- Because `p521_cubic_ne_zero` rules out ALL cubic roots in $\mathbb{F}_p$, for BOTH the total sign matrix `p521SplitSignMatrix 396 bSplit` ($b_{\text{split}} \in \{124, 125\}$) AND the partial sign matrix on $V = \mathrm{boxEraseCorner}\;396\;125 = (\mathrm{Fin}\;2^{396} \times \mathrm{Fin}\;2^{125}) \setminus \{(2^{396}-1, 2^{125}-1)\}$ ($|V| = p$), each off-diagonal Gram inner product differs from the character sum ONLY at the single row $u = 2^{396} - 1$, contributing $\le 2 \le 0.1 \cdot 2^{260}$!
- Thus every off-diagonal Gram entry satisfies $|(M^\top M)_{v_1, v_2}| \le 1495 \cdot 2^{260}$.

### 2.4 Spectral Operator Norm, Forster `signRank`, `UPP`, `MAJ_s / THR_W ∘ RealLTF`, and Muroga `THR_s ∘ THR`

By Gram–Gershgorin (`hasOpNormLe_of_gram_offdiag_fin`, wrapping `FixedGenWeilTransferFloor.hasOpNormLe_of_gram_gershgorin`):
- **Strict sub-box `(396, 124)` (`< 2^{520} < p`):**
  $$B_{124}^2 \le 2^{396} + 2^{124} \cdot 1495 \cdot 2^{260} = (4096 + 1495) 2^{384} \le (1.1684)^2 \cdot 2^{396} \implies B_{124} \le 1.1684 \cdot 2^{198}.$$
  Forster's inequality yields $\mathrm{signRank} \ge \sqrt{2^{520}} / B_{124} > 3.94 \times 10^{18} > 2^{61}$, forcing $\mathrm{UPP} \ge 62$.

- **Full Mersenne split `(396, 125)` (`|V| = 2^{521} - 1 = p`):**
  $$B_{125}^2 \le 2^{396} + 2^{125} \cdot 1495 \cdot 2^{260} = (2048 + 1495) 2^{385} \le (1.3153)^2 \cdot 2^{396} \implies B_{125} \le 1.3153 \cdot 2^{198}.$$
  1. **Sign-rank & UPP:** $\mathrm{signRank}(M_{396, 125}) \ge \sqrt{2^{521}} / B_{125} > 4.95 \times 10^{18} > 2^{62}$, forcing $\mathrm{UPP} \ge 63$.
  2. **Unbounded-weight `THR_W ∘ RealLTF` & `MAJ_s ∘ RealLTF` (agreement only on $x < p$):**
     `Track22.stairConst_two_pow_sharp` gives $\mathrm{stairConst}(2^{125}) + 1 \le 57.22$, and $B_{125} \sqrt{2^{521}} < |V|$ directly certifies non-triviality (`partial_thrOfLTF_weightSum_lower_uncond`, derived from `FixedGenWeilTransferFloor.PrimeWeierstrassFixedGen.weighted_partial_thrOfLTF_weightSum_floor_uncond`). On $V = \mathrm{p521ValidBox396\_125}$ ($|V| = p \ge 1.99999 \cdot 2^{520}$) with $\sqrt{2^{521}} \le 1.41422 \cdot 2^{260}$:
     $$W \ge \frac{1.99999 \cdot 2^{62}}{57.22 \cdot 1.3153 \cdot 1.41422} > 86{,}600{,}000{,}000{,}000{,}000 > 2^{56} > 2^{55}.$$
  3. **Completely unrestricted `THR_s ∘ THR` (`Depth2ThrCircuit 521 s` & `TC0Circuit 521 2`):**
     Hadamard–Muroga rounding (`depth2Thr_to_intTop_muroga`) certifies $W \le \mathrm{murogaWeightBound}(s)$. Kernel verification (`murogaWeightBound_32_le_86600T`, via `FixedGenWeilTransferFloor.murogaWeightBound_le_of_pow_lt` with $K = 2{,}645{,}575{,}419{,}004{,}730$) proves the sufficient upper bound
     $$\mathrm{murogaWeightBound}(32) \le 86{,}600{,}000{,}000{,}000{,}000 < \mathrm{murogaWeightBound}(s)$$
     (independently, `verify_track26.py` computes the exact integer value $\mathrm{murogaWeightBound}(32) = 84{,}658{,}413{,}408{,}151{,}360$),
     forcing **`33 ≤ s`** for every `Depth2ThrCircuit 521 s` and **`34 ≤ C.size`** for every `TC0Circuit 521 2`!

---

## Section 3 (Upgrade B9b): Unconditional Literal `NIST P-521` `x`-Only Rational-Bank & Shared-Wire Möbius Routers

Because `p521_affCurve = Track2.swAffCurve p521_p (-3) p521_b` definitionally, wiring `p521_p_prime`, `p521_addOrderOf_G`, `5 ≤ p521_p`, `Odd p521_n`, and `p521_n ≤ p521_p` directly into Track 2's Theorems 3A and Corollary 3B proves unconditionally on literal `NIST P-521`:
- `p521_n - 1 ≤ 6 * B * D` for every exact `x`-only non-`n`-antisymmetric `RoutedRatBank p521_p B`,
- `p521_n - 1 ≤ 3 * B * D` when every branch is polynomial (`den j = 1`),
- `p521_n - 1 ≤ 6 * B * C.wire.totalDegree` (Möbius) and `p521_n - 1 ≤ 2 * B * deg A ≤ 3 * B * C.wire.totalDegree` (affine) for every exact `x`-only single-shared-polynomial-wire circuit with $\deg A \ge 1$ (**ZERO trace-exclusion assumption**!).

Direct kernel verification (`norm_num [p521_n]`) of the integer inequalities:
- $6 \cdot 2^{320} \cdot 2^{198} < p_{521,n} - 1$ and $3 \cdot 2^{320} \cdot 2^{199} < p_{521,n} - 1$ at $B = 2^{320}$ yields **$D > 2^{198}$** (hence $\mathrm{depth} \ge 199$ whenever $D \le 2^{\mathrm{depth}}$) for Möbius/rational banks and **$D > 2^{199}$** (hence $\mathrm{depth} \ge 200$ whenever $D \le 2^{\mathrm{depth}}$) for affine/polynomial banks.
- $6 \cdot 2^{256} \cdot 2^{262} < p_{521,n} - 1$ and $3 \cdot 2^{256} \cdot 2^{263} < p_{521,n} - 1$ at $B = 2^{256}$ yields **$D > 2^{262}$** (hence $\mathrm{depth} \ge 263$ whenever $D \le 2^{\mathrm{depth}}$) for Möbius and **$D > 2^{263}$** (hence $\mathrm{depth} \ge 264$ whenever $D \le 2^{\mathrm{depth}}$) for affine.
