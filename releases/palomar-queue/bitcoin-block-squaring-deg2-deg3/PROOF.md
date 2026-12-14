# Mathematical Architecture & 60-Theorem Concordance for `bitcoin-block-squaring-deg2-deg3`

This document records the complete mathematical architecture formalized unconditionally in pure Mathlib4 (`BlockSquaring/` and [`Solution.lean`](./Solution.lean)), audited against [`Challenge.lean`](./Challenge.lean) by [`Audit.lean`](./Audit.lean), and independently cross-checked by [`verify_track34.py`](./verify_track34.py).

---

## 1. Zero-Aliasing Sub-Prime Trapezoidal Kernel & Rational Lyapunov Transfer (`BlockSquaring/KernelAndLyapunov.lean`)

### 1.1 Discrete Fejér & Trapezoidal Reproducing Kernel

For $R \ge 1$ and $\varphi \in \mathbb{R}$, define the discrete Fejér kernel
$$F_R(\varphi) = \frac{1}{R}\sum_{j=-(R-1)}^{R-1} (R - |j|)\,e(j\varphi) = \frac{1}{R}\left|\sum_{u=0}^{R-1} e(u\varphi)\right|^2 \ge 0,$$
where $e(t) = \exp(2\pi i t)$. Because the Dirichlet-squared right-hand side is manifestly nonnegative without ever dividing by $\sin(\pi\varphi)$, `fejerKernel_eq_norm_sq` and `norm_fejerKernel_eq_re` are verified by finite double-sum reindexing (zero explicit `MeasureTheory` usage; note that embedded `BlockSquaring/WeilCharSumEngine.lean` imports standard Mathlib complex-analysis modules that transitively pull `Mathlib.MeasureTheory.*`).

For integers $0 < B < A$ and center shift $c$, define the shifted trapezoidal kernel
$$T_{A,B,c}(\varphi) = e(c\varphi)\,\frac{A\,F_A(\varphi) - B\,F_B(\varphi)}{A - B}.$$
Its Fourier coefficients equal $1$ identically on $|j - c| \le B$ and vanish outside $|j - c| < A$. Choosing $B = 2^{k-1}$, $c = 2^{k-1}$, $A = 2^{k+s-1}$, and $M = 2^{k+s} = 2^s \cdot 2^k$ (for any $s \ge 1$ with $2^{k+s-1} \le p$), every frequency $j \in [0, 2^k - 1]$ satisfies $|j - c| \le B$ and $A + B \le M$, so averaging $T_{A,B,c}(\varphi - t/M)$ against the dyadic Walsh–Riesz sum $W_a(t/M)$ reproduces $W_a(\varphi)$ **exactly** (`trapKernel_reproduces_walshRieszSum`):
$$W_a(\varphi) = \frac{1}{M}\sum_{t=0}^{M-1} T_{A,B,c}\!\left(\varphi - \frac{t}{M}\right) W_a\!\left(\frac{t}{M}\right).$$

**Sub-prime zero-aliasing gain:** Because $A = 2^{k+s-1} \le p$, the only integer multiple $r p$ in $(-A, A)$ is $r = 0$. Therefore, for every shift $\theta \in \mathbb{R}$,
$$\frac{1}{p}\sum_{\xi=0}^{p-1} F_A\!\left(\frac{\xi}{p} - \theta\right) = 1 \quad\text{and}\quad \frac{1}{p}\sum_{\xi=0}^{p-1} F_B\!\left(\frac{\xi}{p} - \theta\right) = 1$$
hold **identically with zero wrap-around error** (`fejerKernel_prime_L1_eq_one`). By the triangle inequality on $T_{A,B,c}$,
$$\frac{1}{p}\sum_{\xi=0}^{p-1}\left|T_{A,B,c}\!\left(\frac{\xi}{p} - \theta\right)\right| \le \frac{A + B}{A - B} = \frac{2^s + 1}{2^s - 1}$$
(`trapKernel_prime_L1_subprime_le`). For our block-squaring widths ($s \in [14, 39]$), $(2^s + 1)/(2^s - 1) = 1 + O(2^{-13})$, yielding a relative improvement over the classical full-cube constant $5/3$ approaching $40\%$ from below:
$$\frac{5/3 - (2^s+1)/(2^s-1)}{5/3} = \frac{2}{5} - \frac{6}{5(2^s - 1)} < 40\%.$$

### 1.2 1-Term & 2-Term Rational Lyapunov Transfer Certificates

For any bit-mask $a : \mathrm{Fin}\ k \to \mathrm{Bool}$, the Walsh–Riesz product $|W_a(\theta)| = \prod_{j=0}^{k-1} |1 + (-1)^{a_j} e(2^j \theta)|$ obeys the Fouvry–Mauduit (1996, *Math. Ann.* 305, pp. 571–599; *Acta Arith.* 77, pp. 339–351) dyadic transfer inequality (`riesz_dyadic_L1_le_of_lyapunov`): if $w : \mathbb{R} \to \mathbb{R}$ satisfies $1 \le w(\theta) \le C_w$ on $[0, 1]$ and
$$|\cos(\pi\theta/2)|\,w(\theta/2) + |\sin(\pi\theta/2)|\,w((\theta+1)/2) \le \lambda\,w(\theta) \quad (\varepsilon = 0),$$
$$|\sin(\pi\theta/2)|\,w(\theta/2) + |\cos(\pi\theta/2)|\,w((\theta+1)/2) \le \lambda\,w(\theta) \quad (\varepsilon = 1),$$
then by induction on $k$, for every $q \ge 1$,
$$\frac{1}{q\cdot 2^k}\sum_{t=0}^{q\cdot 2^k - 1}\left|W_a\!\left(\frac{t}{q\cdot 2^k}\right)\right| \le C_w\,\lambda^k.$$

Writing $u = \sin(\pi\theta/2) \ge 0$, $v = \cos(\pi\theta/2) \ge 0$, $u^2 + v^2 = 1$, $s = \sin(\pi\theta) = 2uv \in [0, 1]$, and $(u + v)^2 = 1 + s$, both transfer branches reduce purely to univariate polynomial nonnegativity on $s \in [0, 1]$:
- **1-term certificate (`lyapunov1_transfer_step` → `walshRiesz_dyadic_L1_le_1term`, `prime_walshRiesz_L1_subprime_1term`):** $w_1(\theta) = 1 + (2/7) s$, $C_{w_1} = 9/7$, $\lambda_1 = 53/40 = 1.325$. The $\varepsilon = 1$ branch reduces to $(11236 s^2 - 16708 s + 6281)/78400 \ge 0$, with exact negative discriminant $-3{,}136{,}000 < 0$.
- **2-term certificate (`lyapunov2_transfer_step` → `walshRiesz_dyadic_L1_le_2term`, `prime_walshRiesz_L1_subprime_2term`):** $w_2(\theta) = 1 + (7/20) s - (7/200) s^2$, $C_{w_2} = 263/200$, $\lambda_2 = 1323/1000 = 1.323$. Clearing denominators by $200{,}000$, the $\varepsilon = 0$ quartic $P_0(s)$ has strictly positive integer Bernstein coefficients on $[0, 1]$, and $16 \cdot P_1(s)$ for $\varepsilon = 1$ has strictly positive integer Bernstein coefficients on both $[0, 1/2]$ and $[1/2, 1]$.

---

## 2. Universal Shift-Bézout & `NIST P-521` / `secp256k1` Global Shift-Smoothness (`BlockSquaring/ShiftSmoothness.lean`)

### 2.1 Universal Polynomial Bézout Identities & 2-Shift Non-Squareness

Over every commutative ring $R$, for $H(x) = x^3 + ax + b$, $H'(x) = 3x^2 + a$, and $Q = 3(2(c^2 + a)x + c^3 + ac - 3b)$:
$$c\left((c^3 + 3ac)^2 + 4a^3 + 27b^2\right) = \left(4(c^2 + a)^2 + (x - c) Q\right)(H(x+c) - H(x)) - 3c\,Q\,H(x),$$
$$4a^3 + 27b^2 = \left(4a^2 + x(6ax - 9b)\right) H'(x) - 3(6ax - 9b)\,H(x).$$
From these universal identities:
1. For **every** prime $p \ge 5$, **every** $(a, b) \in \mathbb{F}_p^2$, and **every** $c \neq 0$, $H(X) H(X + c)$ is monic of degree $6$ and **never a square** in $\mathbb{F}_p[X]$ (`weierstrass_cubic_shift_not_isSquare`), proved directly by comparing the $X^5, X^4, X^3$ coefficients of $(X^3 + \alpha X^2 + \beta X + \gamma)^2$.
2. If $(c^3 + 3ac)^2 + 4a^3 + 27b^2 \neq 0$ for all $c \in \mathbb{F}_p \setminus \{0\}$ and $4a^3 + 27b^2 \neq 0$, then $H$ is **globally shift-smooth** (`GloballyShiftSmooth a b`): over every field extension $K / \mathbb{F}_p$, $H(X)$ has no repeated root and $H(X), H(X + c)$ share no common root for any $c \in \mathbb{F}_p \setminus \{0\}$.

### 2.2 Kernel-Verified Shift-Resultant Nonvanishing on `NIST P-521` & Bitcoin `secp256k1`

- **`NIST P-521` ($p = 2^{521} - 1$, $a = -3$, $b = b_{521}$, primality via Mathlib `lucas_lehmer_sufficiency` in `BlockSquaring/CurvePrimes.lean`):**
  The sextic shift-resultant factor $(c^3 - 9c)^2 - 27(4 - b_{521}^2)$ is **reducible** over $\mathbb{F}_p$: an explicit 521-bit square root $s_0$ satisfies $s_0^2 \equiv 27(4 - b_{521}^2) \pmod p$, factoring the sextic into two conjugate cubics $(c^3 - 9c - s_0)(c^3 - 9c + s_0)$ swapped by $c \mapsto -c$. By Rabin's Frobenius criterion, $g(X) = X^3 - 9X - s_0$ is irreducible over $\mathbb{F}_p$ (has no root in $\mathbb{F}_p$) if $X^{p+1} - X^2 = X^{2^{521}} - X^2$ is invertible modulo $g(X)$. We certify $X^{2^{521}} \bmod g(X)$ inside the Lean kernel via exact **`16 × 32 + 8 + 1 = 521` squarings** (16 checkpoints of 32 squarings, one 8-squaring step, and one 1-squaring step, zero `maxRecDepth`!) plus an explicit degree-2 Bézout inverse $u$ satisfying $u(X)\cdot(v_{17}(X) - X^2) \equiv 1 \pmod{g(X)}$ (`p521_shift_resultant_no_roots`). The identical `16 × 32 + 8 + 1 = 521`-squaring engine certifies $x^3 - 3x + b_{521} \neq 0$ for all $x \in \mathbb{F}_p$ (`p521_cubic_ne_zero`), yielding `p521_2shift_globally_smooth` and `p521_globallyShiftSmooth`.
- **Bitcoin `secp256k1` ($p = 2^{256} - 2^{32} - 977$, $a = 0$, $b = 7$, primality via Pocklington in `BlockSquaring/CurvePrimes.lean`):**
  Here $(c^3)^2 + 27 \cdot 7^2 = (c^2)^3 + 1323$ and $x^3 + 7$. Eight 32-step binary-exponentiation checkpoints prove $(-1323)^{(p-1)/3} \neq 1$ and $(-7)^{(p-1)/3} \neq 1$ in $\mathbb{F}_p$ (`secp256k1_shift_resultant_no_roots`, `secp256k1_cubic_ne_zero`, `secp256k1_2shift_globally_smooth`, `secp256k1_globallyShiftSmooth`).
- **Arbitrary-cardinality products (`shifted_cubic_finset_prod_not_isSquare`):**
  For any globally shift-smooth cubic and any nonempty $S : \mathrm{Finset}\ (\mathrm{ZMod}\ p)$, assuming $\prod_{s \in S} H(X + s) = g(X)^2$ yields a contradiction by picking $s_0 \in S$, choosing an irreducible factor $q \mid H(X + s_0)$, passing to $K = \mathrm{AdjoinRoot}\ q$ with root $r$, and differentiating to get $H'(r + s_0)\prod_{s \in S \setminus \{s_0\}} H(r + s) = 0$.

---

## 3. Iterated Dyadic Block-Squaring (`BlockSquaring/BlockSquaringEngine.lean`)

Define `HasBoolDegLe d q` recursively by iterated discrete derivatives (`d = 0`: constant; `d + 1`: $\forall h,\ \mathrm{HasBoolDegLe}\ d\ (x \mapsto q(x \oplus h) + q(x))$). Splitting $x \in \{0,1\}^{k+r}$ as $x = 2^r v + u$ (`joinBits v u`), for any fixed $u, u' \in \{0,1\}^r$, the block difference $v \mapsto q(v, u) + q(v, u')$ is a single discrete derivative in direction $(0, u \oplus u')$, dropping degree strictly from $d + 1$ to $d$.

Applying Cauchy–Schwarz over $v \in \{0,1\}^k$ (`block_squaring_step`):
$$\left(\frac{1}{2^{k+r}}\left|\sum_x F(x)(-1)^{q(x)}\right|\right)^2 \le \frac{1}{2^r} + \max_{u \neq u'} \frac{1}{2^k}\left|\sum_v F(2^r v + u) F(2^r v + u') (-1)^{q(v, u) + q(v, u')}\right|.$$

- **Base case (`d = 1`, `affine_shifted_cubic_prod_corr_le`):** Any `HasBoolDegLe 1` function is affine ($\langle a, v \rangle + c_0$). Discrete Fourier inversion on $\mathrm{ZMod}\ p$ paired with the Stepanov–Weil bound $\le 3|T|\sqrt{p}$ (`BlockSquaring/WeilCharSumEngine.lean`) and the prime-modulus Walsh–Riesz $L^1$ bound yields $3|T|\sqrt{p}\,L_1\cdot 2^{-k}$.
- **Inductive step (`deg_d_block_squaring_corr_le`):** Starting from $S \subseteq [0, 2^R)$, splitting $r$ low bits replaces $S$ by $S' = (S + 2^R u) \cup (S + 2^R u') \subseteq [0, 2^{R+r})$. Integer division by $2^R$ uniquely recovers $u$ vs. $u'$, so $S'$ is strictly disjoint of size $2|S|$ and remains injective mod $p$ whenever $2^{R + \sum r_i} \le p$.
- **Specializations:**
  - `deg2_block_squaring_corr_le` (universal for all $p \ge 5$ and all $a, b$): $|E|^2 \le 2^{-r} + 6\sqrt{p}\,L_1\,2^{-k}$.
  - `deg3_block_squaring_corr_le` ($rs = [r_1, r_2]$): $|E|^2 \le 2^{-r_1} + \sqrt{2^{-r_2} + 12\sqrt{p}\,L_1\,2^{-k}}$.

---

## 4. Circuit Collapse, Strict Full-Width Tails, & Concrete Floors (`BlockSquaring/CircuitFloors.lean`)

### 4.1 `THR_W ∘ Poly_d` & `MAJ_s ∘ Poly_d` Correlation-to-Size

Under `ComputedByIntThresholdOfPolyDeg d W target`, integer weights $w_i \in \mathbb{Z}$ with $\sum |w_i| \le W$ (including any degree-$0$ constant bias polynomial) satisfy $0 < \text{target}(x)\sum_i w_i(-1)^{q_i(x)}$ at every $x \in \{0,1\}^m$ (strictly positive signed margin, ties excluded). Since this signed sum is a strictly positive integer, it is $\ge 1$ everywhere; averaging over $x$ gives $1 \le W \cdot \varepsilon$, hence $\varepsilon < 1/N \implies W \ge N + 1$ (`intThreshold_polyDeg_nat_ge`), and unweighted `MAJ_s ∘ Poly_d` follows immediately with $w \equiv 1$ (`majOfPolyDeg_nat_ge`).

### 4.2 Helper-AND Collapse With Unlimited Free Terminal ANDs

In a straight-line `MCCircuit m 1`, `mcWireReadByGate P w` is `true` iff wire `w` appears in the left or right affine mask of at least one AND gate in `P`, and `mcCircuitHelperCount C` counts non-terminal helper AND gates whose output wire is read by at least one later AND gate (terminal AND gates feeding only the final XOR output contribute `0` and may be arbitrarily numerous).

By induction on `C.prog` (`mcCircuit_helper_collapse_deg2`), fixing at most $h = \text{mcCircuitHelperCount } C$ affine equations yields an affine subspace $V = \mathrm{affSubspace}\ \mathrm{eqs}$ with exact codimension $2^{|\mathrm{eqs}|}\cdot |V| = 2^m$ on which every helper wire is affine and every terminal AND gate (hence the circuit output) agrees with a single `HasBoolDegLe 2` polynomial $q$. Expanding $2^{|\mathrm{eqs}|} \mathbf{1}_V(x) = \sum_{c \in \{0,1\}^{|\mathrm{eqs}|}} (-1)^{L_c(x)}$ gives $1 < 2^h \cdot \varepsilon_2$, hence $\varepsilon_2 < 2^{-h_0} \implies \mathrm{mcCircuitHelperCount}\ C \ge h_0 + 1$ (`helperGateCount_nat_ge_of_deg2_corr`).

### 4.3 Strict Full-Width Tail & Small-Power Rational Arithmetic

Combining `secp256k1_strict_tail_card` ($2^{256} - p \le 2^{33} \implies \text{tail} \le 2^{-222} \le 2^{-40}$), `p521_strict_tail_card` ($2^{521} - p = 1 \implies \text{tail} \le 2^{-520} \le 2^{-40}$), the four small-power rational certificates
$$\left(\frac{53}{80}\right)^{32} \le 2^{-19}, \quad \left(\frac{53}{80}\right)^{10} \le \frac{1628889}{10^8}, \quad \left(\frac{1323}{2000}\right)^{52} \le 2^{-31}, \quad \left(\frac{1323}{2000}\right)^{10} \le \frac{1604348}{10^8},$$
and $\sqrt{p_{\text{secp}}} \le 2^{128}$, $\sqrt{p_{521}} \le (1415/1000)\cdot 2^{260}$, all 11 concrete correlation bounds and 21 concrete circuit floors discharge cleanly by `norm_num`.

---

## 5. Complete 60-Theorem Concordance (`Challenge.lean` ↔ `Solution.lean` ↔ `comparator.json` ↔ `Audit.lean`)

| # | Public Declaration in `Solution.lean` (Namespace `BlockSquaring`) | Proof Module | Summary |
|---:|---|---|---|
| 1 | `trapKernel_reproduces_walshRieszSum` | `KernelAndLyapunov.lean` | Exact finite-grid reproduction of `walshRieszSum` by `trapKernel` |
| 2 | `trapKernel_prime_L1_subprime_le` | `KernelAndLyapunov.lean` | Exact zero-aliasing sub-prime `L¹` bound `(A + B)/(A - B)` for `A ≤ p` |
| 3 | `walshRiesz_dyadic_L1_le_1term` | `KernelAndLyapunov.lean` | 1-term dyadic-grid Walsh–Riesz `L¹` bound `(9/7)·(53/40)^m` |
| 4 | `walshRiesz_dyadic_L1_le_2term` | `KernelAndLyapunov.lean` | 2-term dyadic-grid Walsh–Riesz `L¹` bound `(263/200)·(1323/1000)^m` |
| 5 | `prime_walshRiesz_L1_subprime_1term` | `KernelAndLyapunov.lean` | Sub-prime prime-modulus Walsh–Riesz `L¹` bound (1-term, `53/40`) |
| 6 | `prime_walshRiesz_L1_subprime_2term` | `KernelAndLyapunov.lean` | Sub-prime prime-modulus Walsh–Riesz `L¹` bound (2-term, `1323/1000`) |
| 7 | `weierstrass_cubic_shift_not_isSquare` | `ShiftSmoothness.lean` | Universal 2-shift non-squareness for all `p ≥ 5`, `(a, b)`, `c ≠ 0` |
| 8 | `p521_shift_resultant_no_roots` | `ShiftSmoothness.lean` | `NIST P-521` shift-resultant nonvanishing via irreducibility of `c³ - 9c ± s₀` |
| 9 | `p521_cubic_ne_zero` | `ShiftSmoothness.lean` | `NIST P-521` zero 2-torsion (`x³ - 3x + b₅₂₁ ≠ 0` in `𝔽_{2⁵²¹-1}`) |
| 10 | `p521_2shift_globally_smooth` | `ShiftSmoothness.lean` | `NIST P-521` global 2-shift smoothness over every field `K` of char `p521_p` |
| 11 | `p521_globallyShiftSmooth` | `ShiftSmoothness.lean` | `GloballyShiftSmooth` instance for `NIST P-521` |
| 12 | `secp256k1_shift_resultant_no_roots` | `ShiftSmoothness.lean` | Bitcoin `secp256k1` shift-resultant nonvanishing (`c⁶ + 27·7² ≠ 0`) |
| 13 | `secp256k1_cubic_ne_zero` | `ShiftSmoothness.lean` | Bitcoin `secp256k1` zero 2-torsion (`x³ + 7 ≠ 0` in `𝔽_p`) |
| 14 | `secp256k1_2shift_globally_smooth` | `ShiftSmoothness.lean` | Bitcoin `secp256k1` global 2-shift smoothness over every field `K` of char `secp256k1_p` |
| 15 | `secp256k1_globallyShiftSmooth` | `ShiftSmoothness.lean` | `GloballyShiftSmooth` instance for Bitcoin `secp256k1` |
| 16 | `shifted_cubic_finset_prod_not_isSquare` | `ShiftSmoothness.lean` | Arbitrary-cardinality `∏_{s ∈ S} H(X + s)` non-squareness via `AdjoinRoot` |
| 17 | `deg2_block_squaring_corr_le` | `BlockSquaringEngine.lean` | Universal degree-`≤ 2` block-squaring correlation bound (`p ≥ 5`) |
| 18 | `deg_d_block_squaring_corr_le` | `BlockSquaringEngine.lean` | General constant-degree-`d` iterated block-squaring correlation bound |
| 19 | `deg3_block_squaring_corr_le` | `BlockSquaringEngine.lean` | Explicit degree-`≤ 3` two-level block-squaring correlation bound |
| 20 | `intThreshold_polyDeg_nat_ge` | `CircuitFloors.lean` | Correlation-to-weight lower bound for `THR_W ∘ Poly_d` |
| 21 | `majOfPolyDeg_nat_ge` | `CircuitFloors.lean` | Correlation-to-fan-in lower bound for `MAJ_s ∘ Poly_d` |
| 22 | `mcCircuit_helper_collapse_deg2` | `CircuitFloors.lean` | Helper-AND structural collapse on `MCCircuit m 1` to `HasBoolDegLe 2` |
| 23 | `helperGateCount_nat_ge_of_deg2_corr` | `CircuitFloors.lean` | Degree-2 non-correlation implies `mcCircuitHelperCount ≥ h₀ + 1` |
| 24 | `isValidSecpXMod_eq_true_iff` | `CircuitFloors.lean` | Exact square characterization of `isValidSecpXMod` |
| 25 | `isValidSecpXStrict_eq_true_iff` | `CircuitFloors.lean` | Exact canonical-range + square characterization of `isValidSecpXStrict` |
| 26 | `isValidP521XMod_eq_true_iff` | `CircuitFloors.lean` | Exact square characterization of `isValidP521XMod` |
| 27 | `isValidP521XStrict_eq_true_iff` | `CircuitFloors.lean` | Exact canonical-range + square characterization of `isValidP521XStrict` |
| 28 | `secp256k1_deg2_corr_1term_255` | `CircuitFloors.lean` | `secp256k1` (`m = 255`, 1-term): deg-`≤ 2` correlation `< 1/61` |
| 29 | `secp256k1_deg2_corr_2term_255` | `CircuitFloors.lean` | `secp256k1` (`m = 255`, 2-term): deg-`≤ 2` correlation `< 1/68` |
| 30 | `secp256k1_deg2_corr_2term_256_strict` | `CircuitFloors.lean` | `secp256k1` (`m = 256` strict, 2-term): deg-`≤ 2` correlation `< 1/78` |
| 31 | `p521_deg2_corr_1term_520` | `CircuitFloors.lean` | `NIST P-521` (`m = 520`, 1-term): deg-`≤ 2` correlation `< 1/13642` |
| 32 | `p521_deg2_corr_2term_520` | `CircuitFloors.lean` | `NIST P-521` (`m = 520`, 2-term): deg-`≤ 2` correlation `< 1/17329` |
| 33 | `p521_deg2_corr_2term_521_strict` | `CircuitFloors.lean` | `NIST P-521` (`m = 521` strict, 2-term): deg-`≤ 2` correlation `< 1/19928` |
| 34 | `secp256k1_deg3_corr_2term_255` | `CircuitFloors.lean` | `secp256k1` (`m = 255`, 2-term): deg-`≤ 3` correlation `< 1/4` |
| 35 | `secp256k1_deg3_corr_2term_256_strict` | `CircuitFloors.lean` | `secp256k1` (`m = 256` strict, 2-term): deg-`≤ 3` correlation `< 1/4` |
| 36 | `p521_deg3_corr_1term_520` | `CircuitFloors.lean` | `NIST P-521` (`m = 520`, 1-term): deg-`≤ 3` correlation `< 1/40` |
| 37 | `p521_deg3_corr_2term_520` | `CircuitFloors.lean` | `NIST P-521` (`m = 520`, 2-term): deg-`≤ 3` correlation `< 1/44` |
| 38 | `p521_deg3_corr_2term_521_strict` | `CircuitFloors.lean` | `NIST P-521` (`m = 521` strict, 2-term): deg-`≤ 3` correlation `< 1/47` |
| 39 | `secp256k1_255_thr_poly2_ge_62` | `CircuitFloors.lean` | `secp256k1` (`m = 255`, 1-term): `THR_W ∘ Poly₂ ≥ 62` |
| 40 | `secp256k1_255_thr_poly2_ge_69` | `CircuitFloors.lean` | `secp256k1` (`m = 255`, 2-term): `THR_W ∘ Poly₂ ≥ 69` |
| 41 | `secp256k1_255_maj_poly2_ge_69` | `CircuitFloors.lean` | `secp256k1` (`m = 255`, 2-term): `MAJ_s ∘ Poly₂ ≥ 69` |
| 42 | `secp256k1_256_strict_thr_poly2_ge_79` | `CircuitFloors.lean` | `secp256k1` (`m = 256` strict, 2-term): `THR_W ∘ Poly₂ ≥ 79` |
| 43 | `secp256k1_256_strict_maj_poly2_ge_79` | `CircuitFloors.lean` | `secp256k1` (`m = 256` strict, 2-term): `MAJ_s ∘ Poly₂ ≥ 79` |
| 44 | `secp256k1_255_helper_ands_ge_6` | `CircuitFloors.lean` | `secp256k1` (`m = 255`, 1-term): `mcCircuitHelperCount ≥ 6` |
| 45 | `secp256k1_255_helper_ands_ge_7` | `CircuitFloors.lean` | `secp256k1` (`m = 255`, 2-term): `mcCircuitHelperCount ≥ 7` |
| 46 | `secp256k1_256_strict_helper_ands_ge_7` | `CircuitFloors.lean` | `secp256k1` (`m = 256` strict, 2-term): `mcCircuitHelperCount ≥ 7` |
| 47 | `secp256k1_255_thr_poly3_ge_5` | `CircuitFloors.lean` | `secp256k1` (`m = 255`, 2-term): `THR_W ∘ Poly₃ ≥ 5` |
| 48 | `secp256k1_256_strict_thr_poly3_ge_5` | `CircuitFloors.lean` | `secp256k1` (`m = 256` strict, 2-term): `THR_W ∘ Poly₃ ≥ 5` |
| 49 | `p521_520_thr_poly2_ge_13643` | `CircuitFloors.lean` | `NIST P-521` (`m = 520`, 1-term): `THR_W ∘ Poly₂ ≥ 13,643` |
| 50 | `p521_520_thr_poly2_ge_17330` | `CircuitFloors.lean` | `NIST P-521` (`m = 520`, 2-term): `THR_W ∘ Poly₂ ≥ 17,330` |
| 51 | `p521_520_maj_poly2_ge_17330` | `CircuitFloors.lean` | `NIST P-521` (`m = 520`, 2-term): `MAJ_s ∘ Poly₂ ≥ 17,330` |
| 52 | `p521_521_strict_thr_poly2_ge_19929` | `CircuitFloors.lean` | `NIST P-521` (`m = 521` strict, 2-term): `THR_W ∘ Poly₂ ≥ 19,929` |
| 53 | `p521_521_strict_maj_poly2_ge_19929` | `CircuitFloors.lean` | `NIST P-521` (`m = 521` strict, 2-term): `MAJ_s ∘ Poly₂ ≥ 19,929` |
| 54 | `p521_520_helper_ands_ge_14` | `CircuitFloors.lean` | `NIST P-521` (`m = 520`, 1-term): `mcCircuitHelperCount ≥ 14` |
| 55 | `p521_520_helper_ands_ge_15` | `CircuitFloors.lean` | `NIST P-521` (`m = 520`, 2-term): `mcCircuitHelperCount ≥ 15` |
| 56 | `p521_521_strict_helper_ands_ge_15` | `CircuitFloors.lean` | `NIST P-521` (`m = 521` strict, 2-term): `mcCircuitHelperCount ≥ 15` |
| 57 | `p521_520_thr_poly3_ge_41` | `CircuitFloors.lean` | `NIST P-521` (`m = 520`, 1-term): `THR_W ∘ Poly₃ ≥ 41` |
| 58 | `p521_520_thr_poly3_ge_45` | `CircuitFloors.lean` | `NIST P-521` (`m = 520`, 2-term): `THR_W ∘ Poly₃ ≥ 45` |
| 59 | `p521_521_strict_thr_poly3_ge_48` | `CircuitFloors.lean` | `NIST P-521` (`m = 521` strict, 2-term): `THR_W ∘ Poly₃ ≥ 48` |
| 60 | `track34_master_capstone` | `CircuitFloors.lean` | Bundled master capstone: both curves' `GloballyShiftSmooth` & zero-2-torsion + strongest 2-term `THR_W ∘ Poly₂`, `THR_W ∘ Poly₃`, and helper-AND floors |

---

## 6. Verified Citations & References

1. **É. Fouvry & C. Mauduit**, *"Sommes des chiffres et nombres presque premiers"*, *Mathematische Annalen* **305** (1996), pp. 571–599 (`https://doi.org/10.1007/BF01444238`).
2. **É. Fouvry & C. Mauduit**, *"Méthodes de crible et fonctions sommes des chiffres"*, *Acta Arithmetica* **77** (1996), pp. 339–351 (`https://doi.org/10.4064/aa-77-4-339-351`).
3. **E. Bombieri**, *"On exponential sums in finite fields"*, *American Journal of Mathematics* **88**(1) (1966), pp. 71–105 (`https://doi.org/10.2307/2373048`).
4. **E. Bombieri**, *"Counting points on curves over finite fields (d'après S. A. Stepanov)"*, *Séminaire Bourbaki*, Vol. 15 (1972/1973), Exp. No. 430, pp. 234–241 (`https://www.numdam.org/item/SB_1972-1973__15__234_0/`).
5. **S. A. Stepanov**, *"On the number of points of a hyperelliptic curve over a finite prime field"*, *Izv. Akad. Nauk SSSR Ser. Mat.* **33** (1969), pp. 1171–1181 (`https://www.mathnet.ru/eng/im2197`).
6. **Certicom Research**, *SEC 2: Recommended Elliptic Curve Domain Parameters (Version 2.0)* (2010) (`https://www.secg.org/sec2-v2.pdf`) & **NIST**, *FIPS 186-4 / Digital Signature Standard (DSS)* (2013) (`https://doi.org/10.6028/NIST.FIPS.186-4`).
7. **A. A. Razborov & S. Rudich**, *"Natural Proofs"*, *Journal of Computer and System Sciences* **55**(1) (1997), pp. 24–35 (`https://doi.org/10.1006/jcss.1997.1494`).
