# Track 34 Proof Draft: Block-Squaring Degree-2, Degree-3, & Constant-Degree-`d` Non-Correlation on Bitcoin `secp256k1` & `NIST P-521`, Helper ANDs (`h ≥ 7 / 15`), & `NIST P-521` Shift-Resultant Nonvanishing (via Irreducibility of Its Two Cubic Factors)

This document records the exact mathematical architecture formalized unconditionally in [`../../../RhoFloor/Frontier/Track34.lean`](../../../RhoFloor/Frontier/Track34.lean) and independently cross-checked by [`verify_track34.py`](verify_track34.py).

---

## 1. Zero-Aliasing Sub-Prime Trapezoidal Kernel & Rational Lyapunov Transfer (`A1.1`–`A1.2`)

### 1.1 Discrete Fejér & Trapezoidal Reproducing Kernel

For `R ≥ 1` and `φ ∈ ℝ`, define the discrete Fejér kernel
$$F_R(\varphi) = \frac{1}{R} \sum_{j=-(R-1)}^{R-1} (R - |j|)\, e(j\varphi) = \frac{1}{R}\left|\sum_{u=0}^{R-1} e(u\varphi)\right|^2 \ge 0,$$
where `e(t) = exp(2π i t)`. Because the right-hand side is manifestly nonnegative without ever dividing by `sin(πφ)`, Lean verifies `fejerKernel_eq_norm_sq` and `0 ≤ (fejerKernel R φ).re` directly by double-sum reindexing.

For integers `0 < B < A` and center shift `c`, define the trapezoidal kernel
$$T_{A,B,c}(\varphi) = e(c\varphi)\,\frac{A\,F_A(\varphi) - B\,F_B(\varphi)}{A - B}.$$
Its Fourier coefficients `t̂(j)` equal `1` identically on `|j - c| ≤ B` and vanish outside `|j - c| < A`. Taking `B = 2^{k-1}`, `c = 2^{k-1}`, `A = 2^{k+s-1}`, and grid size `M = 2^{k+s} = 2^s \cdot 2^k` (for any `s ≥ 1` with `2^{k+s-1} ≤ p`), every frequency `j ∈ [0, 2^k - 1]` satisfies `|j - c| ≤ B` and `A + B ≤ M`, so averaging `T_{A,B,c}(φ - t/M)` against the dyadic Walsh–Riesz sum `W_a(t/M)` reproduces `W_a(φ)` **exactly**:
$$W_a(\varphi) = \frac{1}{M}\sum_{t=0}^{M-1} T_{A,B,c}\!\left(\varphi - \frac{t}{M}\right) W_a\!\left(\frac{t}{M}\right).$$

**Sub-prime zero-aliasing gain:** Because `A = 2^{k+s-1} ≤ p`, the only integer multiple `r p` in `(-A, A)` is `r = 0`. Therefore, for EVERY shift `θ ∈ ℝ`,
$$\frac{1}{p}\sum_{\xi=0}^{p-1} F_A\!\left(\frac{\xi}{p} - \theta\right) = 1 \quad \text{and} \quad \frac{1}{p}\sum_{\xi=0}^{p-1} F_B\!\left(\frac{\xi}{p} - \theta\right) = 1$$
hold **identically with zero wrap-around error** (`fejerKernel_prime_L1_eq_one`). By the triangle inequality on `T_{A,B,c}`,
$$\frac{1}{p}\sum_{\xi=0}^{p-1} \left|T_{A,B,c}\!\left(\frac{\xi}{p} - \theta\right)\right| \le \frac{A + B}{A - B} = \frac{2^s + 1}{2^s - 1}$$
(`trapKernel_prime_L1_subprime_le`). For our block-squaring choices (`s ∈ [14, 39]`), `(2^s + 1)/(2^s - 1) = 1 + O(2^{-13})`, approaching a `40%` reduction below the classical full-cube constant `5/3` from below (`(5/3 - (2^s+1)/(2^s-1)) / (5/3) = 2/5 - 6 / (5(2^s - 1)) < 40%`).

### 1.2 1-Term & 2-Term Rational Lyapunov Transfer Certificates

For any bit-mask `a : Fin k → Bool`, the Walsh–Riesz product `|W_a(θ)| = ∏_{j=0}^{k-1} |1 + (-1)^{a_j} e(2^j θ)|` obeys the Fouvry–Mauduit (1996, *Math. Ann.* 305 / *Acta Arith.* 77) dyadic transfer inequality: if a weight `w : ℝ → ℝ` satisfies `1 ≤ w(θ) ≤ C_w` on `[0, 1]` and
$$|\cos(\pi\theta/2)|\,w(\theta/2) + |\sin(\pi\theta/2)|\,w((\theta+1)/2) \le \lambda\,w(\theta) \quad (\varepsilon = 0),$$
$$|\sin(\pi\theta/2)|\,w(\theta/2) + |\cos(\pi\theta/2)|\,w((\theta+1)/2) \le \lambda\,w(\theta) \quad (\varepsilon = 1),$$
then by induction on `k`, for every `q ≥ 1`,
$$\frac{1}{q \cdot 2^k}\sum_{t=0}^{q\cdot 2^k - 1} \left|W_a\!\left(\frac{t}{q\cdot 2^k}\right)\right| \le C_w\,\lambda^k.$$

With `u = \sin(\pi\theta/2) \ge 0`, `v = \cos(\pi\theta/2) \ge 0`, `u^2 + v^2 = 1`, `s = \sin(\pi\theta) = 2uv \in [0, 1]`, and `(u+v)^2 = 1+s`, both transfer inequalities reduce purely to univariate nonnegativity on `s ∈ [0, 1]`:
- **1-term certificate (`lyapunov1_transfer_step`):** `w₁(θ) = 1 + (2/7) s`, `C_{w_1} = 9/7`, `λ₁ = 53/40 = 1.325`. The hard `ε = 1` branch reduces to `(11236 s² - 16708 s + 6281)/78400 ≥ 0`, whose discriminant is `-3,136,000 < 0`.
- **2-term certificate (`lyapunov2_transfer_step`):** `w₂(θ) = 1 + (7/20) s - (7/200) s²`, `C_{w_2} = 263/200`, `λ₂ = 1323/1000 = 1.323`. Clearing denominators by `200,000`, the `ε = 0` quartic `P₀(s)` has strictly positive integer Bernstein coefficients on `[0, 1]`, and `16 · P₁(s)` for `ε = 1` has strictly positive integer Bernstein coefficients on both subintervals `[0, 1/2]` and `[1/2, 1]`.

---

## 2. Universal Shift-Bézout & `NIST P-521` / `secp256k1` Global Shift-Smoothness (`A3.1`–`A3.2` Algebra)

### 2.1 Universal Polynomial Bézout Identities

Over every commutative ring `R`, for `H(x) = x³ + ax + b`, `H'(x) = 3x² + a`, and `Q = 3(2(c² + a)x + c³ + ac - 3b)`:
$$c\left((c^3 + 3ac)^2 + 4a^3 + 27b^2\right) = \left(4(c^2+a)^2 + (x-c)Q\right)(H(x+c)-H(x)) - 3c\,Q\,H(x),$$
$$4a^3 + 27b^2 = \left(4a^2 + x(6ax - 9b)\right) H'(x) - 3(6ax - 9b)\,H(x).$$
From these two identities (`weierstrass_shift_bezout_universal`, `weierstrass_disc_bezout_universal`):
1. For **every** prime `p ≥ 5`, **every** `(a, b) ∈ 𝔽_p²`, and **every** `c ≠ 0`, `H(X) H(X+c)` is monic of degree `6` and **never a square** in `𝔽_p[X]` (`weierstrass_cubic_shift_not_isSquare`, proved by comparing coefficients `X^5, X^4, X^3` of `(X³ + αX² + βX + γ)²`).
2. If `(c³ + 3ac)² + 4a³ + 27b² ≠ 0` for all `c ∈ 𝔽_p \ {0}` and `4a³ + 27b² ≠ 0`, then `H` is **globally shift-smooth** (`GloballyShiftSmooth a b`): over every field extension `K / 𝔽_p`, `H(X)` has no repeated root and `H(X), H(X+c)` share no common root for any `c ∈ 𝔽_p \ {0}`.

### 2.2 Kernel-Verified Nonvanishing on `NIST P-521` and `secp256k1`

- **`NIST P-521` (`p = 2⁵²¹ - 1`, `a = -3`, `b = p521_b`):**
  The sextic shift-resultant factor `(c³ - 9c)² - 27(4 - b₅₂₁²)` is reducible over `𝔽_p`: because `27(4 - b₅₂₁²) ≡ s₀² (mod p)` for an explicit 521-bit witness `s₀` (checked by one modular squaring), it factors as `(c³ - 9c - s₀)(c³ - 9c + s₀)`, and `c ↦ -c` swaps the two cubics. By Rabin's Frobenius criterion, `g(X) = X³ - 9X - s₀` is irreducible over `𝔽_p` (has no root in `𝔽_p`) if `X^{p+1} - X² = X^{2⁵²¹} - X²` is invertible modulo `g(X)`. We certify `X^{2⁵²¹} mod g(X)` inside the Lean kernel via exact **`16 × 32 + 8 + 1 = 521` squarings** (16 checkpoints of 32 squarings `sqPow2521 ... 5`, one 8-squaring step `sqPow2521 ... 3`, and one final 1-squaring step `sqPow2521 ... 0`, matching `Track34.lean:L1806-L1812`) plus an explicit degree-2 Bézout inverse `u` satisfying `u(X) · (v₁₇(X) - X²) ≡ 1 (mod g(X))` (`p521_shift_resultant_no_roots`). The identical `16 × 32 + 8 + 1 = 521`-squaring engine certifies `x³ - 3x + b₅₂₁ ≠ 0` for all `x ∈ 𝔽_p` (`p521_cubic_ne_zero`).
- **Bitcoin `secp256k1` (`p = 2²⁵⁶ - 2³² - 977`, `a = 0`, `b = 7`):**
  Here `(c³)² + 27·7² = (c²)³ + 1323` and `x³ + 7`. Eight 32-step binary-exponentiation checkpoints prove `(-1323)^{(p-1)/3} ≠ 1` and `(-7)^{(p-1)/3} ≠ 1` in `𝔽_p` (`secp256k1_shift_resultant_no_roots`, `secp256k1_cubic_ne_zero`).
- **Arbitrary-cardinality products (`shifted_cubic_finset_prod_not_isSquare`):**
  For any globally shift-smooth cubic and any nonempty `S : Finset (ZMod p)`, if `∏_{s ∈ S} H(X + s) = g(X)²`, pick any `s₀ ∈ S`, an irreducible factor `q | H(X + s₀)`, and pass to `K = AdjoinRoot q` with root `r`. Then `P'(r) = H'(r + s₀) ∏_{s ∈ S \ {s₀}} H(r + s) = 0`, contradicting either `H'(r + s₀) ≠ 0` or `H(r + s₁) ≠ 0` (`s₁ ≠ s₀`).

---

## 3. Iterated Dyadic Block-Squaring for Degree 2, Degree 3, & Constant Degree `d`

Define `HasBoolDegLe d q` recursively by iterated discrete derivatives (`d = 0`: constant; `d + 1`: `∀ h, HasBoolDegLe d (fun x => q (x ⊕ h) + q x)`). Splitting `x ∈ {0,1}^{k+r}` as `x = 2^r v + u` (`joinBits v u`), for any fixed `u, u' ∈ {0,1}^r`, the block difference `v ↦ q(v, u) + q(v, u')` is a single discrete derivative in the direction `(0, u ⊕ u')`, hence drops degree strictly from `d + 1` to `d` (`hasBoolDegLe_block_diff`).

Applying Cauchy–Schwarz over `v ∈ {0,1}^k` (`block_squaring_step`):
$$\left(\frac{1}{2^{k+r}}\left|\sum_{x} F(x)\,(-1)^{q(x)}\right|\right)^2 \le \frac{1}{2^r} + \max_{u \ne u'} \frac{1}{2^k}\left|\sum_{v} F(2^r v + u) F(2^r v + u')\,(-1)^{q(v,u) + q(v,u')}\right|.$$

- **Base case (`d = 1`, `affine_shifted_cubic_prod_corr_le`):** Any `HasBoolDegLe 1` function is affine (`bitInner mask v + c₀`). Expanding `χ₂(P(2^R v))` via discrete Fourier inversion on `ZMod p`, applying the Stepanov–Weil bound `≤ 3|T|√p` to every frequency `ξ`, and summing `|W_{mask}(-ξ/p)|` via `L1_bound` gives
  $$\frac{1}{2^k}\left|\sum_v \left(\prod_{s \in T} \chi_2(H(2^R v + s))\right)(-1)^{q(v)}\right| \le 3|T|\sqrt{p}\,L_1 \cdot 2^{-k}.$$
- **Inductive step (`deg_d_block_squaring_corr_le`):** Starting from `S ⊆ [0, 2^R)`, splitting off `r` low bits with `u ≠ u' ∈ [0, 2^r)` replaces `S` by `S' = (S + 2^R u) ∪ (S + 2^R u') ⊆ [0, 2^{R+r})`. Because every `s ∈ S` satisfies `s < 2^R`, integer division by `2^R` recovers `u` vs `u'` uniquely — hence the two translates are **always disjoint**, `|S'| = 2|S|`, and all `|S'|` shifts remain pairwise distinct modulo `p` whenever `2^{R + \sum r_i} \le p`.
- **Specializations:**
  - `d = 2` (`deg2_block_squaring_corr_le`, universal for ALL `p ≥ 5` and all `(a, b)`): `|E|² ≤ 2^{-r} + 6\sqrt{p}\,L_1\,2^{-k}`.
  - `d = 3` (`deg3_block_squaring_corr_le`, `rs = [r₁, r₂]`): `|E|² ≤ 2^{-r₁} + \sqrt{2^{-r₂} + 12\sqrt{p}\,L_1\,2^{-k}}`.

---

## 4. Helper-AND Collapse & Concrete `secp256k1` / `NIST P-521` Floors (`A3.3`)

### 4.1 Correlation-to-Size for `THR_W ∘ Poly_d` & `MAJ ∘ Poly_d`

Following `Track34.lean:L3319-L3330`, `ComputedByIntThresholdOfPolyDeg d W target` requires integer weights `w_i ∈ ℤ` with `∑ |w_i| ≤ W` (so any constant bias represented by a degree-`0` constant polynomial counts toward `W`) and strictly positive signed margin `0 < target(x) · ∑_{i < s} w_i (-1)^{q_i(x)}` at every `x ∈ {0,1}^m` (excluding `0` ties). Because the signed sum is a strictly positive integer, it is `≥ 1` at every `x`. Averaging over `x` and applying triangle inequality yields `1 ≤ W · ε` (`intThreshold_polyDeg_ge_of_corr`), so `ε < 1/N ⇒ W ≥ N + 1` (`intThreshold_polyDeg_nat_ge`), and unweighted `MAJ_s ∘ Poly_d` follows directly with `w ≡ 1` (`computedByMajOfPolyDeg_imp_intThreshold`).

### 4.2 Helper-AND Collapse With Unlimited Free Terminal ANDs

In a straight-line `Track25.MCCircuit m 1`, define `mcWireReadByGate P w` to be `true` iff wire `w` appears in the left or right affine mask of at least one AND gate in `P`, and define `mcCircuitHelperCount C` as the number of gates `j < C.mcSize` with `mcWireReadByGate C.prog (m + j) = true` (i.e., non-terminal "helper" AND gates feeding into at least one later AND gate; terminal AND gates feeding only into the final XOR output contribute `0`).

By induction on prefixes `Q` of `C.prog` (`mcProgram_helper_collapse`), we maintain a list `eqs` of affine equations (`eqs.length ≤ h`, exact codimension `2^{|eqs|} · |V| = 2^m` via the involutive halving lemma `card_affSubspace_cons`):
- Every primary wire and every helper wire is affine (`HasBoolDegLe 1`) on `V = affSubspace eqs`.
- At a **helper gate**, its left input is an affine form `L` on `V`: if `L` is constant `c` on `V`, the gate output `c · R` is already affine with `0` equations added; if `L` is non-constant on `V`, appending the single equation `L(x) = 0` halves `|V|` and forces the gate output to `0` (affine).
- At a **terminal gate**, both inputs `L, R` depend only on primary inputs and helper wires (both affine on `V`), so the gate output `L · R` has `HasBoolDegLe 2` with **0 equations added**.

Expanding `2^{|eqs|} · 1_V(x) = ∑_{c ∈ {0,1}^{|eqs|}} (-1)^{L_c(x)}` (`affSubspace_indicator_expand`) expresses `1 = (2^{|eqs|} · |V| / 2^m)` as a sum of `2^{|eqs|} ≤ 2^h` correlations between `F` and degree-`≤ 2` polynomials `q + L_c`, yielding `1 < 2^h · ε₂`, hence `ε₂ < 2^{-h₀} ⇒ mcCircuitHelperCount C ≥ h₀ + 1` (`helperGateCount_nat_ge_of_deg2_corr`).

### 4.3 Strict Full-Width Tail & Small-Power Arithmetic

Using `secp256k1_strict_tail_card` (`2²⁵⁶ - p ≤ 2³³ ⇒ tail ≤ 2⁻²²² ≤ 2⁻⁴⁰`), `p521_strict_tail_card` (`2⁵²¹ - p = 1 ⇒ tail ≤ 2⁻⁵²⁰ ≤ 2⁻⁴⁰`), and the four small-exponent rational certificates
$$(53/80)^{32} \le 2^{-19}, \quad (53/80)^{10} \le \frac{1628889}{10^8}, \quad (1323/2000)^{52} \le 2^{-31}, \quad (1323/2000)^{10} \le \frac{1604348}{10^8},$$
together with `√p_{secp} ≤ 2^{128}` and `√p_{521} ≤ (1415/1000)·2^{260}`, every concrete power cancels symbolically via `numeric_off_diag_le`, reducing all 11 correlation floors to small-exponent rational inequalities checked in milliseconds by `norm_num`.
