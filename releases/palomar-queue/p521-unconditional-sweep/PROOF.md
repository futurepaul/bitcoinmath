# Mathematical Proof Walkthrough & 20-Theorem Concordance (`p521-unconditional-sweep`)

This document provides the complete mathematical blueprint corresponding 1-to-1 with [`Solution.lean`](./Solution.lean) and the library modules under [`P521Sweep/`](./P521Sweep/).

---

## 0. Canonical `NIST P-521` Parameters, Exact Order, & No-2-Torsion (`p521_cubic_ne_zero`)

All 20 headline theorems operate directly on the canonical FIPS 186-4 / SEC 2 curve `NIST P-521` (`secp521r1`, $y^2 = x^3 - 3x + b_{521}$ over $\mathbb{F}_{p_{521}}$ with $p_{521} = 2^{521} - 1$), with all curve-primality and group-order facts proved unconditionally inside Lean's kernel:

1. **Field prime $p_{521} = 2^{521} - 1$** (`P521Sweep/P521Base.lean: p521_p_prime`): kernel-verified Lucas–Lehmer primality via Mathlib's `lucas_lehmer_sufficiency 521` (predating Ben Carman's PR #1, which contributed MOV/provenance/CM proofs).
2. **Prime subgroup order $p_{521,n}$** (`P521Sweep/P521.lean: p521_n_prime`, `P521Sweep/ECPP.lean`): Ben Carman's 27-step Goldwasser–Kilian ECPP certificate (PR #2) verified directly in Lean's kernel, paired with verified zero-inversion $a = -3$ Jacobian scalar multiplication `p521_n_nsmul_G : p521_n • p521_G = 0`.
3. **Exact base-point order & cofactor-1 cardinality** (`P521Sweep/P521Order.lean: p521_addOrderOf_G`, `p521_fintype_card_eq_n`, following Ben Carman's PR #4): since `p521_n` is prime and `p521_G ≠ 0`, `addOrderOf p521_G = p521_n`. Applying Stepanov–Weil's degree-3 quadratic-character bound (`WeilCharSumEngine.norm_sum_quadraticChar_eval_le`: $|\sum_{x \in \mathbb{F}_p} \chi_2(x^3 - 3x + b)| \le 2\sqrt{p}$) yields Hasse's upper bound $|E(\mathbb{F}_{p_{521}})| \le p_{521} + 1 + 2\sqrt{p_{521}} < 2 p_{521,n}$ (since $p_{521} + 1 \le 2 p_{521,n}$ and $4 p_{521} < (2 p_{521,n} - (p_{521} + 1))^2$). Combined with Lagrange's theorem $p_{521,n} \mid |E(\mathbb{F}_{p_{521}})|$, this forces cofactor $1$: $|E(\mathbb{F}_{p_{521}})| = p_{521,n}$.

> **Finite-Sum Proof Scope vs. Transitive `MeasureTheory` Imports:** All new Track 26 analytical proofs (`P521Sweep/GenAvgFloors.lean`, `P521Sweep/SingleKeyPolyaWeil.lean`, `P521Sweep/RouterFloors.lean`) use strictly finite sums and elementary real inequalities (zero `MeasureTheory` lemmas invoked), while embedded `P521Sweep/WeilCharSumEngine.lean` and `P521Sweep/ForsterMurogaEngine.lean` import standard Mathlib complex-analysis / full `Mathlib` modules that transitively pull `Mathlib.MeasureTheory.*`.

**Proposition 0.1 (`p521_cubic_ne_zero`).**
For every $x \in \mathbb{Z}/p_{521}\mathbb{Z}$, $x^3 - 3x + b_{521} \neq 0$.

*Proof.* If $x^3 - 3x + b_{521} = 0$, then $P = (x, 0)$ is a nonsingular affine point on `p521_affCurve` satisfying $-P = P$ (as $a_1 = a_3 = 0$), hence $2 \cdot P = 0$ and $\mathrm{addOrderOf}(P) = 2$. By Lagrange's theorem, $2 \mid |E(\mathbb{F}_{p_{521}})| = p_{521,n}$, contradicting $p_{521,n} \equiv 1 \pmod{2}$.

This exact no-2-torsion identity simultaneously eliminates cubic-root error terms in both Upgrade A2 Part 2 (exact $\pm 1$ agreement between `chiMat` and `swValidSet`) and Upgrade B9a (exact identity `boolSign (isValidP521XNat x) = -χ₂(x³ - 3x + b)` for all $x < p_{521}$).

---

## 1. Upgrade A2: Unconditional Generator-Averaged `NIST P-521` `lsb(k)` Floors (`P521Sweep/GenAvgFloors.lean`)

Section 1 builds a self-contained short-Weierstrass cubic Bézout collision bound ($\le 4$ pairs sharing a fixed non-zero difference $D = P_2 - P_1$ via a monic degree-4 univariate quartic $Q_4$) and a complex Schatten-4 generator-averaging spectral bound over all $p_{521,n} - 1$ nonzero generator scalars $\alpha \in (\mathbb{Z}/p_{521,n}\mathbb{Z}) \setminus \{0\}$ (representing $G_\alpha = \alpha^{-1} \cdot p_{521,G}$).

Using `oddParitySign_fourier_L1_le` (giving $\|\widehat{\mathrm{oddParitySign}_{p_{521,n}}}\|_{L^1} \le \frac{2}{\pi}\ln p_{521,n} + 1 \le 232$), Jensen's / fourth-moment averaging (`avg_rpow_quarter_le`), and Markov's half-population bound (`markov_half_card_le`), we obtain **two separate** $\ge (p_{521,n} - 1)/2$ ($\ge 50\%$) generator-population bounds (note that their common intersection is not bounded below by these separate cardinality statements):

1. **Population 1 (`≥ 50%` of generators, `(262, 259)` split, zero Weil):**
   - Average spectral operator norm $B_{\mathrm{avg}} \le 232 \cdot 1.57 \cdot 2^{195}$, so at least $(p_{521,n} - 1)/2$ generators satisfy $B(\alpha) \le 2 B_{\mathrm{avg}} \le 729 \cdot 2^{195}$.
   - With `stairConst_two_pow_sharp` giving $\mathrm{stairConst}(2^{259}) + 1 \le 117$ and $|V| = (p_{521,n} - 1)/2 \ge 31 \cdot 2^{515}$, the unconditional partial-matrix weight-sum floor (`partial_thrOfLTF_weightSum_lower_uncond`) forces $W > 290 \times 10^{12} > 2^{48} > 280 \times 10^{12}$.
   - Hence every `Depth2MajCircuit 521 s` requires `280,000,000,000,000 < s ∧ 2^48 < s`, every unrestricted `Depth2ThrCircuit 521 s` requires `29 ≤ s` (since $\mathrm{murogaWeightBound}(28) \le 170 \times 10^{12} < 290 \times 10^{12}$), and every `TC0Circuit 521 2` requires `30 ≤ C.size` (`p521_generator_avg_tc0_depth2_ge_30_unconditional` via `tc0Circuit_depth2_to_depth2Thr`).
2. **Population 2 (`≥ 50%` of generators, separate cardinality bound, `(343, 177)` split):**
   - Combining the Schatten-4 generator-averaged operator norm of `swValidLsbMatrix` with the unconditional `chiMat` spectral bound (`weierstrass_chi_matrix_hasOpNormLe`, via `WeierstrassWeilHelpers.lean`) and exact no-2-torsion agreement (`p521_chiMat_eq_validIndicator`), the weighted partial-to-total Forster sign-rank inequality (`weighted_partial_to_total_signRank_lower`) gives denominator $219 \cdot 2^{218}$ against $\sqrt{2^{520}} = 2^{260} = 2^{42} \cdot 2^{218}$.
   - Since $2^{34} \cdot 219 < 2^{42}$, every total Boolean extension $F : \mathrm{Fin}(2^{343}) \to \mathrm{Fin}(2^{177}) \to \mathrm{Bool}$ agreeing on `swValidSet 343 177` satisfies `2 ^ 34 ≤ signRank (boolSignMatrix F)`.

---

## 2. Upgrade B9a: Truncated Pólya–Vinogradov + Stepanov–Weil & Single-Key `isValidP521X` Floors (`P521Sweep/SingleKeyPolyaWeil.lean`)

### 2.1 Truncated Pólya–Vinogradov `L¹` Bound (`sum_norm_indicatorFourierSum_fin_truncated_le`)

Let $p \ge 3$ be an odd prime, $I_0 = \{0, \dots, H - 1\} \subset \mathbb{Z}/p\mathbb{Z}$ with $H \le p$, and $1 \le K \le \lfloor p/2 \rfloor$ any integer frequency cutoff. For every $1 \le m \le p - 1$, each indicator Fourier coefficient satisfies the dual bound
$$\|\widehat{\mathbf{1}_{I_0}}(m)\| \le g(m) := \min\!\left(H,\; \frac{1}{\sin(\pi m / p)}\right).$$
By reflection symmetry $g(p - m) = g(m)$:
- For low frequencies $1 \le m \le K$: $\sum_{m=1}^K g(m) \le K H$.
- For high frequencies $K + 1 \le m \le \lfloor p/2 \rfloor$: on $(0, \pi/2]$, $\sin x > x - x^3/6$ implies $1/\sin x \le 1/x + \frac{2}{7} x \le \frac{p}{\pi m} + \frac{\pi}{7}$, and $1/m \le \ln m - \ln(m - 1)$ telescopes to $\sum_{m=K+1}^{\lfloor p/2 \rfloor} \frac{1}{m} \le \ln\lfloor p/2 \rfloor - \ln K$.

Combining both halves with $2\lfloor p/2 \rfloor \le p$ yields:
$$\sum_{\xi \neq 0} \|\widehat{\mathbf{1}_{I_0}}(\xi)\| \le 2 K H + \frac{2}{\pi} p \bigl(\ln\!\lfloor p/2 \rfloor - \ln K\bigr) + \frac{\pi}{7} p.$$

### 2.2 Truncated Weil–Pólya–Vinogradov Character-Sum Bound (`abs_sum_fin_shift_quadraticChar_eval_truncated_le`)

Applying discrete Fourier inversion (`WeilCharSumEngine.fourier_sum_subset_eq`) on any shifted interval $I = s_0 + \{0, \dots, H - 1\} \subset \mathbb{F}_p$ and inserting Stepanov–Weil's bounds (`WeilCharSumEngine.norm_sum_quadraticChar_eval_le` at $\xi = 0$ and `norm_sum_quadraticChar_eval_mul_stdAddChar_le` at $\xi \neq 0$) for any monic non-square $f \in \mathbb{F}_p[X]$ of degree $d$ gives:
$$\left|\sum_{u=0}^{H-1} \chi_2(f(u + s_0))\right| \le \frac{H}{p}(d - 1)\sqrt{p} + \left(\frac{2 K H}{p} + \frac{2}{\pi}\bigl(\ln\!\lfloor p/2 \rfloor - \ln K\bigr) + \frac{\pi}{7}\right) d \sqrt{p}.$$

### 2.3 Mersenne `(396, 125)` Instantiation, Forster `signRank`/`UPP`, `MAJ`/`THR_W`, & Muroga `THR_s ∘ THR`

For any distinct shifts $s_1 \neq s_2 \in \mathbb{F}_{p_{521}}$, `weierstrass_cubic_shift_not_isSquare` certifies that $(X^3 - 3X + b)((X + s_2 - s_1)^3 - 3(X + s_2 - s_1) + b)$ is monic, degree $6$, and non-square. Evaluating the truncated bound at $H = 2^{396}$ and $K = 2^{123}$ cuts the Pólya–Vinogradov factor by $> 2\times$ (from $\ln p \approx 361.13$ to $\le 176.15$), bounding every off-diagonal Gram entry by $\le 1495 \cdot 2^{260}$ (using `p521_cubic_ne_zero`, only the single corner row $u = 2^{396} - 1$ can differ from $-\chi_2$, contributing $\le 2 \le 0.1 \cdot 2^{260}$).

By Gram–Gershgorin (`hasOpNormLe_of_gram_gershgorin`):
- **Strict sub-box `(396, 124)` ($< 2^{520} < p_{521}$):** $B_{124} \le 1.1684 \cdot 2^{198}$, giving `signRank > 3.94 × 10^{18} > 2^61` (Forster 2002) and `UPP.depth ≥ 62` (Paturi–Simon 1986).
- **Full Mersenne split `(396, 125)` ($|V| = 2^{521} - 1 = p_{521}$ on `boxEraseCorner 396 125`):** $B_{125} \le 1.3153 \cdot 2^{198}$, giving:
  1. **`signRank > 4.95 × 10^{18} > 2^62`** and **`UPP.depth ≥ 63`**.
  2. With `stairConst_two_pow_sharp` giving $\mathrm{stairConst}(2^{125}) + 1 \le 57.22$, `partial_thrOfLTF_weightSum_lower_uncond` certifies **`W > 86,600,000,000,000,000 > 2^56 > 2^55`** for every `THR_W ∘ RealLTF`, `Depth2MajCircuit 521 s`, `TH_t^s ∘ RealLTF`, and `MAJ_s ∘ RealLTF` agreeing with `isValidP521XBool` on `∀ x < p521_p`.
  3. Hadamard–Muroga rounding (`realLTF_exists_intLTF_muroga`) plus kernel verification `murogaWeightBound_32_le_86600T` ($\mathrm{murogaWeightBound}(32) = 84{,}658{,}413{,}408{,}151{,}360 \le 86.6 \times 10^{15}$) forces **`33 ≤ s`** for every completely unrestricted `Depth2ThrCircuit 521 s` and **`34 ≤ C.size`** for every `TC0Circuit 521 2` agreeing on `∀ x < p521_p`.

---

## 3. Upgrade B9b: Literal `NIST P-521` `x`-Only Rational-Bank & Shared-Polynomial-Wire Routers (`P521Sweep/RouterEngine.lean`, `P521Sweep/RouterFloors.lean`)

Every bivariate polynomial $P(X, Y) \in \mathbb{F}_p[X, Y]$ reduces uniquely modulo $Y^2 - (X^3 + aX + b)$ to $A(X) + Y B(X)$ (`swReduceA`, `swReduceB`) with $2 \deg A \le 3 \deg P$ and, whenever $B \neq 0$, $2 \deg B + 3 \le 3 \deg P$. For any exact `x`-only router (`route (x, y) = route (x, -y)`), pairing $k \cdot G = (x, y)$ with $(n - k) \cdot G = (x, -y)$ inside the same bucket forces the univariate negation-trace numerator polynomial `tracePoly a b n (num j) (den j)` (degree $\le 3 D$, or $\le \frac{3}{2} D$ when `den j = 1`) to vanish at $x(k \cdot G)$. Whenever the branch is not identically $n$-antisymmetric (`tracePoly ≠ 0`), each used bucket holds at most $6 D$ (rational) or $3 D$ (polynomial) nonzero curve points, yielding `n - 1 ≤ 6 B D` and `n - 1 ≤ 3 B D`.

For a single shared polynomial wire $w(X, Y) \equiv A(X) + Y B(X)$ with nonconstant even part $\deg A \ge 1$ over $p \ge 5$, linear independence of $\{1, A, A^2 - g B^2\}$ makes `tracePoly ≠ 0` **automatic** on every used Möbius or affine bucket (`shared_poly_wire_trace_ne_zero_auto`), yielding `n - 1 ≤ 6 B D_w` (Möbius) and `n - 1 ≤ 2 B deg A ≤ 3 B D_w` (affine) with **zero trace-exclusion assumption**.

Instantiating directly on literal `NIST P-521` via `p521_addOrderOf_G` and verifying the exact integer cutoffs (`p521_n_sub_one_gt_router_cutoffs`):
- At `B = 2^320`: Möbius/rational `2^198 < D` (`∀ depth, D ≤ 2^depth → 199 ≤ depth`), affine/polynomial `2^199 < D` (`∀ depth, D ≤ 2^depth → 200 ≤ depth`).
- At `B = 2^256`: Möbius/rational `2^262 < D` (`∀ depth, D ≤ 2^depth → 263 ≤ depth`), shared-wire affine `2^263 < D_w` (`∀ depth, D_w ≤ 2^depth → 264 ≤ depth`).

---

## 4. Verified Bibliographic References

1. **E. Bombieri (1973/1974)**, *"Counting points on curves over finite fields (d'après S. A. Stepanov)"*, *Séminaire Bourbaki*, Vol. 15 (1972/1973), Exp. No. 430, pp. 234–241, `https://www.numdam.org/item/SB_1972-1973__15__234_0/`.
2. **S. A. Stepanov (1972)**, *"Congruences in two unknowns"*, *Izv. Akad. Nauk SSSR Ser. Mat.* **36**(4), pp. 683–711, `https://www.mathnet.ru/eng/im2329`; English translation in *Math. USSR-Izv.* **6**(4), pp. 677–704, `https://doi.org/10.1070/IM1972v006n04ABEH001895`.
3. **J. Forster (2002)**, *"A linear lower bound on the unbounded error probabilistic communication complexity"*, *Journal of Computer and System Sciences* **65**(4), pp. 612–625, `https://doi.org/10.1016/S0022-0000(02)00019-3`.
4. **R. Paturi & J. Simon (1986)**, *"Probabilistic communication complexity"*, *Journal of Computer and System Sciences* **33**(1), pp. 106–123, `https://doi.org/10.1016/0022-0000(86)90046-2`.
5. **S. Muroga, I. Toda & S. Takasu (1961)**, *"Theory of majority decision elements"*, *Journal of the Franklin Institute* **271**(5), pp. 376–418, `https://doi.org/10.1016/0016-0032(61)90702-5`; and **S. Muroga (1971)**, *Threshold Logic and Its Applications*, Wiley-Interscience.
6. **M. Goldmann, J. Håstad & A. Razborov (1992)**, *"Majority gates vs. general weighted threshold gates"*, *Computational Complexity* **2**(4), pp. 277–300, `https://doi.org/10.1007/BF01200426`.
7. **S. Goldwasser & J. Kilian (1986)**, *"Almost all primes can be quickly certified"*, *STOC 1986*, pp. 316–329, `https://doi.org/10.1145/12130.12162`; and **A. O. L. Atkin & F. Morain (1993)**, *"Elliptic curves and primality proving"*, *Mathematics of Computation* **61**(203), pp. 29–68, `https://doi.org/10.1090/S0025-5718-1993-1199989-X`.
8. **Certicom Research (2010)**, *SEC 2: Recommended Elliptic Curve Domain Parameters (Version 2.0)*, `https://www.secg.org/sec2-v2.pdf`.
9. **B. Carman (PRs #1, #2, #4)**, Lean 4 kernel-verified Goldwasser–Kilian ECPP verifier, 27-step `NIST P-521` primality certificate, Lucas–Lehmer `P-521` improvements, and exact `NIST P-521` group-order / cofactor-1 proofs embedded in `P521Sweep/ECPP.lean`, `P521Sweep/P521.lean`, and `P521Sweep/P521Order.lean`.

---

## 5. 20-Theorem Concordance (`Solution.lean` ↔ `Challenge.lean` ↔ `comparator.json`)

| # | Theorem (`P521Sweep.*`) | Upgrade / Section | Proof Module | Foundations |
| :-: | :--- | :--- | :--- | :--- |
| 1 | `p521_cubic_ne_zero` | Core Curve | `P521Sweep/GenAvgFloors.lean` | `[propext, Classical.choice, Quot.sound]` |
| 2 | `p521_generator_avg_maj_thr_and_signRank_unconditional` | Upgrade A2 | `P521Sweep/GenAvgFloors.lean` | `[propext, Classical.choice, Quot.sound]` |
| 3 | `p521_generator_avg_tc0_depth2_ge_30_unconditional` | Upgrade A2 | `P521Sweep/GenAvgFloors.lean` | `[propext, Classical.choice, Quot.sound]` |
| 4 | `sum_norm_indicatorFourierSum_fin_truncated_le` | Upgrade B9a | `P521Sweep/SingleKeyPolyaWeil.lean` | `[propext, Classical.choice, Quot.sound]` |
| 5 | `abs_sum_fin_shift_quadraticChar_eval_truncated_le` | Upgrade B9a | `P521Sweep/SingleKeyPolyaWeil.lean` | `[propext, Classical.choice, Quot.sound]` |
| 6 | `murogaWeightBound_32_le_86600T` | Upgrade B9a | `P521Sweep/SingleKeyPolyaWeil.lean` | `[propext, Classical.choice, Quot.sound]` |
| 7 | `p521_unconditional_singleKey_exp_floors_396_124` | Upgrade B9a | `P521Sweep/SingleKeyPolyaWeil.lean` | `[propext, Classical.choice, Quot.sound]` |
| 8 | `p521_unconditional_singleKey_exp_floors_396_125` | Upgrade B9a | `P521Sweep/SingleKeyPolyaWeil.lean` | `[propext, Classical.choice, Quot.sound]` |
| 9 | `p521_isValidP521X_unbounded_majOfLTF_gt_2pow56` | Upgrade B9a | `P521Sweep/SingleKeyPolyaWeil.lean` | `[propext, Classical.choice, Quot.sound]` |
| 10 | `p521_isValidP521X_unconditional_unrestricted_thrOfThr_ge_33` | Upgrade B9a | `P521Sweep/SingleKeyPolyaWeil.lean` | `[propext, Classical.choice, Quot.sound]` |
| 11 | `p521_n_sub_one_gt_router_cutoffs` | Upgrade B9b | `P521Sweep/RouterFloors.lean` | `[propext]` |
| 12 | `p521_xonly_non_antisym_rat_bank_floor` | Upgrade B9b | `P521Sweep/RouterFloors.lean` | `[propext, Classical.choice, Quot.sound]` |
| 13 | `p521_xonly_non_antisym_poly_bank_floor` | Upgrade B9b | `P521Sweep/RouterFloors.lean` | `[propext, Classical.choice, Quot.sound]` |
| 14 | `p521_xonly_shared_poly_wire_mobius_floor` | Upgrade B9b | `P521Sweep/RouterFloors.lean` | `[propext, Classical.choice, Quot.sound]` |
| 15 | `p521_xonly_shared_poly_wire_affine_floor` | Upgrade B9b | `P521Sweep/RouterFloors.lean` | `[propext, Classical.choice, Quot.sound]` |
| 16 | `p521_xonly_mobius_floor_2pow320` | Upgrade B9b | `P521Sweep/RouterFloors.lean` | `[propext, Classical.choice, Quot.sound]` |
| 17 | `p521_xonly_poly_floor_2pow320` | Upgrade B9b | `P521Sweep/RouterFloors.lean` | `[propext, Classical.choice, Quot.sound]` |
| 18 | `p521_shared_poly_wire_floors_2pow320` | Upgrade B9b | `P521Sweep/RouterFloors.lean` | `[propext, Classical.choice, Quot.sound]` |
| 19 | `p521_xonly_router_floors_2pow256` | Upgrade B9b | `P521Sweep/RouterFloors.lean` | `[propext, Classical.choice, Quot.sound]` |
| 20 | `track26_p521_unconditional_sweep_master` | Master Capstone | `P521Sweep/RouterFloors.lean` | `[propext, Classical.choice, Quot.sound]` |
