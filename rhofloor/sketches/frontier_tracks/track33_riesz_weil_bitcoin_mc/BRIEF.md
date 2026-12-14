# Track 33 Brief — 1-Term Rational Lyapunov Riesz–Weil Engine & Unconditional Arbitrary-Depth Bitcoin `secp256k1` / `NIST P-521` Lower Bounds

## 1. Headline Breakthrough

Track 33 formally bridges **finite-field elliptic Weil character-sum bounds** (`WeilCharSumEngine`, `Track21`, `P521UnconditionalWeil`) directly onto **unrestricted arbitrary-depth Boolean circuit complexity** (`MCCircuit`, full-basis `B2Circuit`, `MAJ ∘ XOR`, and arbitrary-partition unbounded-error `UPP` / `signRank`) on **literal Bitcoin `secp256k1`** and **`NIST P-521`**, with **zero `MeasureTheory`**, **zero unproved primality, group-order, cofactor, Weil, or `G4` hypotheses**, and **zero heavy Era-2 shard imports**.

All 18 headline lower bounds are proved from a single elementary **1-term rational Lyapunov certificate** $w(\theta) = 1 + \frac{2}{7} |\sin(\pi \theta)|$ with contraction eigenvalue $\lambda = \frac{53}{40} = 1.325$ ($\log_2 \lambda \approx 0.405992$, within $0.0026$ of the true Fouvry–Mauduit joint spectral radius $0.403426$), coupled with a **finite-sum discrete trapezoidal reproducing kernel** $T_{A, B, c}$ on $\mathrm{Fin}\,M$, **Schnorr / Boyar–Peralta–Pochuev affine-subspace collapse**, a **paired-sine $\sin^2$ minorant** that eliminates all $\ln p$ and $\ln n$ log losses for BIP-340 `lift_x`, and **`Track25`'s unrestricted non-quadratic bias-sharing theorem** (`MC ≥ d + m` for `m ≥ 3`).

## 2. Complete Summary of Zero-Hypothesis Unconditional Floors

Every row below is kernel-verified in [Track33.lean](../../../RhoFloor/Frontier/Track33.lean) (using the core engine in [Track33Core.lean](../../../RhoFloor/Frontier/Track33Core.lean)) with zero external assumptions beyond Lean's standard `[propext, Classical.choice, Quot.sound]`:

| Target Function (Literal Curve, Zero Unproved Hypotheses) | Model | Blueprint Target | Track 33 Proved (`secp256k1`) | Track 33 Proved (`NIST P-521`) |
|---|---|---:|---:|---:|
| Curve membership `isValidX` (`x ↦ 1_{x³+ax+b ∈ □}`) | Arbitrary-depth `MCCircuit` (`AND/XOR/1`) | `21` / `46` | **`MC ≥ 21`** | **`MC ≥ 46`** |
| Curve membership `isValidX` (`±1` sign) | `MAJ ∘ XOR` (`ComputedByMajOfPolyDeg 1`) | `> 2^{20.92}` / `> 2^{45.83}` | **`> 1,984,197` (`> 2^{20.92}`)** | **`> 2^{45}` (`> 2^{45.83}`)** |
| Taproot symmetric ECDLP (`1_{n/4 < k < 3n/4}` from `x(kG)` alone) | Arbitrary-depth `MCCircuit` | `15` / `38` | **`MC ≥ 19`** | **`MC ≥ 44`** |
| BIP-340 `lift_x(x) ↦ lsb(k)` (`y` even, **ZERO `G4`!**) | Arbitrary-depth `MCCircuit` | `18` / `43` | **`MC ≥ 18`** | **`MC ≥ 43`** |
| Scalar mult LSB `k ↦ x_0(kG)` | Arbitrary-depth `MCCircuit` | `15` / `38` | **`MC ≥ 20`** | **`MC ≥ 45`** |
| Scalar mult MSB `k ↦ x_{m}(kG)` (`m = 255` / `520`) | Arbitrary-depth `MCCircuit` | `15` / `38` | **`MC ≥ 20`** | **`MC ≥ 45`** |
| Scalar mult **EVERY** output bit `k ↦ x_j(kG)` (`∀ j < 256 / 521`) | Arbitrary-depth `MCCircuit` | `9` / `32` | **`MC ≥ 12`** | **`MC ≥ 36`** |
| Arbitrary `(242, 13)` / `(491, 29)` bit-partition `isValidX` | `signRank` (Forster) | `≥ 2^{5.73}` / `≥ 2^{13.52}` | **`signRank ≥ 54`** (`2^{5.755}`) | **`signRank ≥ 11,760`** (`2^{13.522}`) |
| Arbitrary `(242, 13)` / `(491, 29)` bit-partition `isValidX` | `UPPProtocol.depth` (Paturi–Simon) | `7` / `15` (`⌈log₂ SR⌉+1` conv.) | **`depth ≥ 6`** (`⌈log₂ 54⌉`) | **`depth ≥ 14`** (`⌈log₂ 11760⌉`) |
| Truncated multi-output `k ↦ x_{0..d-1}(kG)` (`d = 22` / `81`) | Arbitrary-depth `MCCircuit` & `B2Circuit` | `25` / `84` | **`MC, C_{B₂}^{nl} ≥ 25`** | **`MC, C_{B₂}^{nl} ≥ 84`** |

*(Why several single-output floors beat the original Blueprint targets by `+4` to `+6` ANDs: for Taproot symmetric ECDLP, scalar-mult LSB, and scalar-mult MSB, Track 33 replaced logarithmic indicator Fourier expansions with direct `cos(2πk/n)` / `sin(πx/p)` / `sin(2πx/p)` minorants having `L¹` norm `O(1)` — zero `ln p` / `ln n` loss; for arbitrary bit `j`, the shifted-sine `sin(2π(x + 1/2)/2^{j+1})` minorant gives a single `ln p` instead of `(ln p)²`.)*

## 3. Architectural Innovations

1. **Zero-`MeasureTheory` Discrete Trapezoidal Reproducing Kernel (`A1.1`):**
   Using only finite sums of Fejér kernels $K_R(\varphi) = \sum_{|k| < R} (1 - |k|/R) e(k\varphi) \ge 0$, the centered kernel $T_{A, B, c}(\varphi) = e(c\varphi) (A K_A(\varphi) - B K_B(\varphi)) / (A - B)$ reproduces every trigonometric polynomial of degree $< N$ identically from $\mathrm{Fin}\,M$ onto $\mathrm{Fin}\,p$ with zero aliasing, giving prime-modulus `L¹` constants $K_{\mathrm{half}} \le \frac{5}{3} + \frac{8}{3}(1 - p/2^{m+1}) < 1.666667$ and $K_{\mathrm{full}} \le 3 + 4(1 - p/2^{m+1}) < 3.000001$.
2. **1-Term Rational Lyapunov Transfer & Arbitrary-Subset Gap Certificate (`A1.2` + `A2.1`):**
   With $w(\theta) = 1 + \frac{2}{7} |\sin(\pi\theta)|$ and $\lambda = \frac{53}{40}$, both Ruelle transfer operators satisfy $L_0 w, L_1 w \le \lambda w$ via a single positive-definite rational quadratic $(11236 s^2 - 16708 s + 6281)/78400 > 0$ (discriminant $-3{,}136{,}000 < 0$). An additional gap-$g \ge 1$ polynomial certificate (`M_gap = 1683/1400`) establishes the **uniform arbitrary-subset** shifted Riesz bound `(9/7) * (53/40)^|S|` for **every** $S \subseteq \mathrm{Fin}\,m$, unlocking BOTH arbitrary bit-partition `signRank` (`A2.1`) and 2D grid-split multi-output Fourier `L¹` (`A2.2`).
3. **Paired-Sine $\sin^2$ Minorant for BIP-340 `lift_x` (`A1.3`):**
   On a cofactor-1 curve, every valid $x$ lifts to a unique even-$y$ point $(x, y) = kG$ and its odd-$y$ negation $(x, p - y) = (n - k)G$. The product of parity-weighted sine masks $s_n(k) s_p(y)$ flips sign identically with $\mathrm{lsb}(k)$ on the even-$y$ point AND cancels the negation parity flip at $(n - k, p - y)$, leaving $\sin(\pi k/n)\sin(\pi y/p) \ge \sin^2(\pi k/n)\sin^2(\pi y/p) = \frac{1}{4}(1 - \cos(2\pi k/n))(1 - \cos(2\pi y/p))$. This is a 4-character trigonometric polynomial directly bounded by `Track21`'s sharp `E1` Weil theorem — **eliminating both log factors and needing zero `G4` assumption**.
4. **Cross-Track Synergy (`Track21` × `ForsterSignRankFloor` × `Track25`):**
   - `P521UnconditionalWeil` + `Track21.nist_type_a_neg3_full_E1_sharp_weil` yield zero-hypothesis full `E1` sharp Weil (`≤ 4√p` / `≤ 3√p`) on literal `NIST P-521` (matching `secp256k1`).
   - `smooth_cubic_shift_prod_not_isSquare` + `WeilCharSumEngine` (`≤ 6√p`) + Gershgorin Gram row-sum bound + `ForsterSignRankFloor` yield arbitrary-partition `signRank` and `UPP` floors with **no bit-contiguity restriction**.
   - Factorized low-$d$ block `L¹` + 2D dyadic grid split + `Track25.sharing_mcCircuit_ge_d_add_m` / `sharing_b2Circuit_nl_ge_d_add_m` yield the first unconditional multi-output elliptic-curve `MC` & `C_{B₂}^{nl}` bounds (`≥ 25` on `secp256k1`, `≥ 84` on `NIST P-521`).

## 4. Honest Scope Matrix & Limitations

- **Parseval / Walsh-Flatness Ceiling (`m/2`):** Every single-output `MC` lower bound derived solely from uniform Walsh flatness $\max_a |W_f(a)| \le \varepsilon$ is mathematically capped at $k < \log_2(1/\varepsilon) \le m/2$ (Parseval's identity forces $\max_a |W_f(a)| \ge 2^{-m/2}$). Breaking $m/2$ for single-output `MC` requires non-Walsh methods (higher-degree algebraic or communication barriers).
- **Natural-Proofs Status:** High Walsh flatness is a dense, easily checked property of random Boolean functions (a Razborov–Rudich natural property); accordingly, it yields **exponential** lower bounds for restricted depth-2 models (`MAJ ∘ XOR > 2^{20.92}` / `2^{45.83}`) and **linear $\Omega(m)$** lower bounds for unrestricted arbitrary-depth `MC`, rather than superlinear arbitrary-depth circuit bounds.
- **`UPP` Depth Convention (`6 / 14` vs. Blueprint `7 / 15`):** `ForsterSignRankFloor.upp_ge_log_signRank` proves the exact Paturi–Simon bound `Nat.clog 2 (signRank M) ≤ P.depth` (because a depth-$d$ protocol tree has $\le 2^d$ leaves, each giving a rank-1 nonnegative contribution, so $\mathrm{signRank} \le 2^d$). Thus `signRank ≥ 54` gives `P.depth ≥ Nat.clog 2 54 = 6` and `signRank ≥ 11760` gives `P.depth ≥ Nat.clog 2 11760 = 14`. The Blueprint table used the `+1` Paturi–Simon bit-counting convention $\lceil \log_2 \mathrm{SR} \rceil + 1$ (which counts a final answer bit); under `ForsterSignRankFloor`'s leaf-output protocol tree, `6` and `14` are the exact tight integers.
- **Zero-Input Domain Detail:** For scalar multiplication single-output theorems (`k ↦ x_j(kG)`), the hypothesis constrains `k ≠ 0` (`bitDecode k ≠ 0`), since `0 • G = ∞` has affine coordinate convention `0`; for multi-output `secp256k1SmulLow22` / `p521SmulLow81`, `C.computes` holds on all of `Fin m → Bool` (with `k = 0` mapped to `affPointX 0 = 0`, contributing at most `+1` to the Walsh sum).

## 5. Mathematical Attributions

- **Fouvry & Mauduit (1996)** (*"Sommes des chiffres et nombres presque premiers"*, Math. Ann. 305:571–599; *"Méthodes de crible et fonctions sommes des chiffres"*, Acta Arith. 77:339–351): Foundational $L^1$ exponent for binary Riesz products / Walsh sums over prime moduli.
- **Schnorr (1988)** & **Boyar, Peralta & Pochuev (2000)** (*"On the multiplicative complexity of Boolean functions over the basis $(\wedge, \oplus, 1)$"*, TCS 235(1):43–57): Affine-subspace restriction / collapse for arbitrary-depth `(∧, ⊕, 1)` circuits.
- **Forster (2002)** (*"A linear lower bound on the unbounded error probabilistic communication complexity"*, JCSS 65(4):612–625) & **Paturi–Simon (1986)**: Spectral operator-norm lower bound on `signRank` and logarithmic `UPP` communication bound (formalized in `RhoFloor.ForsterSignRankFloor`).
- **Ben Carman**: Upstream Lean 4 ECPP primality & cofactor-1 Weil infrastructure for `NIST P-521` (`RhoFloor.P521UnconditionalECPP`, `RhoFloor.P521UnconditionalWeil`).
- **Track 21 & Track 25**: Full Lang–Weil `E1` elliptic exponential-sum engine (`RhoFloor.Frontier.Track21`) and unrestricted non-quadratic `MC`/`B2Circuit` bias-sharing theorem (`RhoFloor.Frontier.Track25`).
