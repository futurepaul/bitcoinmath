# Wave 37A (Sketch 51) — Verbatim Telemetry, Proof Architecture, & Full Lean 4.36 Audit

> **Companion Executive Synthesis:** [51-burgess-shortkey-p521-and-ptf-sharp.md](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-fc8511de-6173ab1a58e6db82/sketches/51-burgess-shortkey-p521-and-ptf-sharp.md)
> **Lean 4.36 Module:** [ShortIntervalBurgessAndPtfSharpFloor.lean](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-fc8511de-6173ab1a58e6db82/RhoFloor/ShortIntervalBurgessAndPtfSharpFloor.lean)
> **Reproducible Experiment & Verifier Directory:** [colab-burgess-shortkey-p521/](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-fc8511de-6173ab1a58e6db82/sketches/colab-burgess-shortkey-p521/) (`results.json` = `24 KB < 500 KB`)

---

## 1. Curve Cubic-Splitting & Cubic-Character Audit (Verbatim from `results.json`)

Every odd-order cryptographic prime curve has **0 roots in $\mathbb{F}_p$** and an **irreducible** defining cubic over $\mathbb{F}_p$. Only even-order curves (`Curve25519` cofactor $8$, split control cofactor $4$) acquire $\mathbb{F}_p$-rational roots.

| Curve | Bits | $p \bmod 3$ | $p \bmod 4$ | Cofactor $h$ | Odd Order? | Non-Anomalous? | $\mathbb{F}_p$ Roots | Irreducible? | $(-b)^{(p-1)/3} \bmod p$ (prefix) |
|---|---:|---:|---:|---:|:---:|:---:|---:|:---:|---|
| `secp256k1` | 256 | 1 | 3 | 1 | Yes | Yes | **0** | **Yes** | `0x7ae96a2b657c0710...` (**`== Secp256k1.beta`!**) |
| `callebtc384k1` ($b=10$) | 384 | 1 | 3 | 1 | Yes | Yes | **0** | **Yes** | `0xfd555c6a4f68ff0c...` ($\ne 1$) |
| `roasbeefMain384k1` ($b=7$) | 384 | 1 | 3 | 1 | Yes | Yes | **0** | **Yes** | `0x8f69133105dfa837...` ($\ne 1$) |
| `roasbeefSmallC384k1` ($b=7$) | 384 | 1 | 3 | 1 | Yes | Yes | **0** | **Yes** | `0xeeb4393e5476fcea...` ($\ne 1$) |
| `roasbeefTwistOptB11` ($b=11$) | 384 | 1 | 3 | 1 | Yes | Yes | **0** | **Yes** | `0x42345ce2f7090282...` ($\ne 1$) |
| `roasbeefLeanCert384k1` ($b=7$) | 384 | 1 | 3 | 1 | Yes | Yes | **0** | **Yes** | `0xa837f83d9b196911...` ($\ne 1$) |
| `NIST_P256` | 256 | 1 | 3 | 1 | Yes | Yes | **0** | **Yes** | general cubic ($\gcd(f, X^p-X)=1$) |
| `NIST_P384` | 384 | 2 | 3 | 1 | Yes | Yes | **0** | **Yes** | general cubic ($\gcd(f, X^p-X)=1$) |
| **`NIST_P521` ($p=2^{521}-1$)** | **521** | **1** | **3** | **1** | **Yes** | **Yes** | **0** | **Yes** | Frobenius Bézout inverse kernel-verified in Lean (`P521.frob_bezout_cert`) |
| `Curve25519` (control) | 255 | 1 | 1 | 8 | No | Yes | **1** ($x=0$) | No | — |
| `y^2 = x^3 - x` mod $p_{256}$ (control) | 256 | 1 | 3 | 4 | No | — | **3** ($0,\pm 1$) | No | — |

---

## 2. Short-Interval Character Sums ($H = p^\alpha$, $\alpha \in [0.25, 0.60]$), 2D Spectral/Forster Scans, Multi-Prime Jacobi, & Smart $n = p$ Energy Telemetry

### 2.1 1D Sliding-Window Character Sums: Linear $\chi_p(x)$ vs. Cubic $\chi_p(x^3 + 7)$

| Prime $p$ | $\sqrt{p}\log p$ | $\alpha$ | $H = \lfloor p^\alpha \rceil$ | Windows | $\max|\sum \chi_p(x)|$ | $\max/\sqrt{H}$ (lin) | $\max|\sum \chi_p(x^3+7)|$ | $\max/\sqrt{H}$ (cub) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `1009` | `219.71` | 0.25 | 6 | 1003 | 6 | 2.4495 | 6 | 2.4495 |
| `1009` | `219.71` | 0.40 | 16 | 993 | 12 | 3.0000 | 12 | 3.0000 |
| `1009` | `219.71` | 0.50 | 32 | 977 | 16 | 2.8284 | 16 | 2.8284 |
| `1009` | `219.71` | 0.60 | 63 | 946 | 15 | 1.8898 | 21 | 2.6458 |
| `4003` | `524.81` | 0.25 | 8 | 2140 | 8 | 2.8284 | 8 | 2.8284 |
| `4003` | `524.81` | 0.40 | 28 | 2120 | 16 | 3.0237 | 18 | 3.4017 |
| `4003` | `524.81` | 0.50 | 63 | 2085 | 25 | 3.1497 | 27 | 3.4017 |
| `4003` | `524.81` | 0.60 | 145 | 2003 | 39 | 3.2388 | 35 | 2.9066 |
| `16001` | `1224.52` | 0.25 | 11 | 2325 | 11 | 3.3166 | 11 | 3.3166 |
| `16001` | `1224.52` | 0.40 | 48 | 2288 | 20 | 2.8868 | 28 | 4.0415 |
| `16001` | `1224.52` | 0.50 | 126 | 2210 | 36 | 3.2071 | 32 | 2.8508 |
| `16001` | `1224.52` | 0.60 | 333 | 2003 | 43 | 2.3564 | 57 | 3.1236 |
| `65521` | `2838.75` | 0.25 | 16 | 2763 | 16 | 4.0000 | 12 | 3.0000 |
| `65521` | `2838.75` | 0.30 | 28 | 2751 | 24 | 4.5356 | 16 | 3.0237 |
| `65521` | `2838.75` | 0.35 | 48 | 2731 | 32 | 4.6188 | 28 | 4.0415 |
| `65521` | `2838.75` | 0.40 | 84 | 2695 | 44 | 4.8008 | 34 | 3.7097 |
| `65521` | `2838.75` | 0.50 | 256 | 2523 | 74 | 4.6250 | 56 | 3.5000 |
| `65521` | `2838.75` | 0.60 | 776 | 2003 | 114 | 4.0924 | 96 | 3.4462 |
| `100003` | `3640.77` | 0.25 | 18 | 2985 | 16 | 3.7712 | 12 | 2.8284 |
| `100003` | `3640.77` | 0.30 | 32 | 2971 | 20 | 3.5355 | 18 | 3.1820 |
| `100003` | `3640.77` | 0.35 | 56 | 2947 | 24 | 3.2071 | 22 | 2.9399 |
| `100003` | `3640.77` | 0.40 | 100 | 2903 | 28 | 2.8000 | 28 | 2.8000 |
| `100003` | `3640.77` | 0.50 | 316 | 2687 | 50 | 2.8127 | 38 | 2.1377 |
| `100003` | `3640.77` | 0.60 | 1000 | 2003 | 42 | 1.3282 | 54 | 1.7076 |

### 2.2 2D Spectral Norm & Forster Sign-Rank on $H \times V$ Short-Interval Submatrices ($p = 65521$)

| $\alpha$ | $H = V$ | $\log_p(HV)$ | $\|M_{\text{lin}}\|_{\text{op}}$ | Forster (lin) | $\|M_{\text{cub}}\|_{\text{op}}$ | Forster (cub) | $\max|\text{off-diag Gram}|_{\text{cub}}$ | Gram Forster (cub) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 0.25 | 16 | 0.5000 | 7.166 | 2.233 | 7.027 | 2.277 | 12.0 | 1.143 |
| 0.30 | 28 | 0.6009 | 9.955 | 2.813 | 9.509 | 2.945 | 14.0 | 1.390 |
| 0.35 | 48 | 0.6981 | 12.711 | 3.776 | 13.617 | 3.525 | 22.0 | 1.459 |
| 0.40 | 84 | 0.7991 | 17.196 | 4.885 | 17.707 | 4.744 | 34.0 | 1.558 |
| 0.45 | 147 | 0.9000 | 23.612 | 6.226 | 23.622 | 6.223 | 45.0 | 1.794 |

### 2.3 Multi-Prime Jacobi Matrix $M_{x,q} = (\frac{x}{q})$ Below the $Q$-PV Wall ($Q = 2000$, $V = 64$ primes)

Here $q_1 q_2 \le Q^2$ is squarefree (cubefree), so `CubefreeBurgess` applies directly to the linear Gram sum $\sum_{x=1}^H (\frac{x}{q_1 q_2})$ at $H = Q^{1/2 + 2\delta} \ll Q \log Q$:

| $\alpha$ ($\log_Q H$) | $H$ | Below $Q$ PV Wall? | $\|M_{\text{Jac}}\|_{\text{op}}$ | Forster $\sqrt{HV}/\|M\|_{\text{op}}$ | $\max|\text{off-diag Gram}|$ | Gram Forster |
|---:|---:|:---:|---:|---:|---:|---:|
| 0.40 | 21 | Yes | 16.152 | 2.270 | 21.0 | 1.000 |
| 0.50 | 45 | Yes | 20.338 | 2.639 | 41.0 | 1.047 |
| 0.60 | 96 | Yes | 25.353 | 3.092 | 70.0 | 1.168 |
| 0.75 | 299 | Yes | 36.399 | 3.800 | 153.0 | 1.388 |
| 0.90 | 935 | Yes | 52.859 | 4.628 | 305.0 | 1.723 |

### 2.4 Burgess Threshold Schedule $H = q^{(k+1)/(4k) + \varepsilon}$ (`burgess_beats_polya_vinogradov_threshold`)

| $k$ | Threshold Exponent $(k+1)/(4k)$ | `secp256k1` ($256$b) | `secp384k1` ($384$b) | NIST `P-521` ($521$b) |
|---:|---:|---:|---:|---:|
| 2 | 0.37500 | 96.00 bits | 144.00 bits | 195.38 bits |
| 3 | 0.33333 | 85.33 bits | 128.00 bits | 173.67 bits |
| 4 | 0.31250 | 80.00 bits | 120.00 bits | 162.81 bits |
| 8 | 0.28125 | 72.00 bits | 108.00 bits | 146.53 bits |
| 16 | 0.26562 | 68.00 bits | 102.00 bits | 138.39 bits |
| $\to \infty$ | $0.25 + \varepsilon$ | **64.06 bits** | **96.10 bits** | **130.38 bits** |

### 2.5 Exact Smart Anomalous ($n = p$) vs. Ordinary Curve Additive-Energy Control ($\mathbb{F}_{1009}$)

| Curve over $\mathbb{F}_{1009}$ | $\#E(\mathbb{F}_{1009})$ | Anomalous? | $|F_x|$ ($Y=31$) | $E_2(F_x)$ | $E_2(F_x)/|F_x|^2$ | $|2F_x|/|E|$ | $E_2(F_{\text{key}})$ ($H=32$) | $E_2(X(F_{\text{key}}))/H^2$ |
|---|---:|:---:|---:|---:|---:|---:|---:|---:|
| Ordinary $y^2 = x^3 + 7$ | `1029` | No | 32 | 3704 | `3.6172` | `0.4091` | **`21856`** | `2.8398` |
| **Smart $y^2 = x^3 + x + 79$** | **`1009`** | **Yes** | 44 | 8908 | `4.6012` | `0.6293` | **`21856`** | `2.7461` |

---

## 3. Sharp `3.191539 d √n` PTF Sensitivity & NIST `P-521` Exponential Floor Telemetry

### 3.1 Constants & Sharpening Factors

- Old Gotsman–Linial constant (`PTFSensitivityFloor.lean`): `8.0`
- Exact sharp constant: `8 / √(2π) = 3.1915382432...`
- Lean-certified rational upper bound (`cert_8_div_sqrt_two_pi_lt`): **`476765550 / 149384251 = 3.1915382432... < 3.191539`** (certified directly via Mathlib's `Real.pi_gt_d20`)
- Exact sharpening factor: `√(2π) = 2.50662827...×`
- Old Boolean noise sensitivity constant: `8√2 = 11.3137085...`
- Sharp Boolean noise sensitivity constant (`evalPTF_noiseSensitivity_le_eight_div_sqrt_pi`): **`8 / √π = 4.51351667...`**

### 3.2 Single-Key & Multi-Point PTF Degree Upgrade Table

| Curve | $n$ | $2^b - p$ (tail) | Weil–PV $\log_2 B_{\text{pair}}$ | Active Bits (L+H) | Proved $\mathrm{AS}$ LB | $\mathrm{mad}(n)$ | Old `8` Real / Ceil | **New `3.191539` Real / Ceil** | Exact Finite-$n$ Ceil | Ideal $0.5n$ Old $\to$ New | `Parity`/$m$-pt Old $\to$ New |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `secp256k1` | 256 | `4294968273` | 138.063 (`<139`) | 116 + 116 | **115.0** | 6.376846 | 0.8984 / **1 (vac)** | **2.2520 / 3** | **3** | 1 $\to$ 3 | 2 $\to$ **6** |
| `secp384k1` | 384 | `25454517` | 202.646 (`<204`) | 179 + 179 | **178.0** | 7.812552 | 1.1354 / 2 | **2.8461 / 3** | **3** | 2 $\to$ **4** | 3 $\to$ **7** |
| **NIST `P-521`** | **521** | **`1`** | **271.585 (`<272`)** | **248 + 248** | **247.0** | 9.110397 | 1.3527 / 2 | **3.3906 / 4** | **4** | 2 $\to$ **4** | 3 $\to$ **8** |

### 3.3 NIST `P-521` Single-Key Exponential Floors (`(2^396, 2^124)`, `B_pair = 2^272`)

- Operator norm: $\|M\|_{\text{op}} \le \sqrt{2^{396} + (2^{124}-1)2^{272}} < \sqrt{2^{397}}$
- Margin & Forster sign-rank: $\gamma^{-1}, \mathrm{signRank} \ge \sqrt{2^{520}/2^{397}} = 2^{61.5} = 3{,}260{,}954{,}456{,}333{,}195{,}776 > 2^{61}$ (so $\mathrm{UPP} \ge 62$)
- Elementary dyadic staircase (`p521_single_key_exp_floors_396_124`): $W_{\text{top}}, s > 2^{53}$, Muroga `30 * (⌊√(31^31)⌋ / 2^30) < 2^53` $\implies$ **$s \ge 31$** unrestricted `THR_s ∘ RealLTF`
- Trigonometric staircase (`stairConst(2^124) ≤ 55.774`): $s \ge 58{,}467{,}290{,}345{,}995{,}424 \approx 2^{55.698} > 2^{55}$, Muroga `31 * (⌊√(32^32)⌋ / 2^31) = 31 * 2^49 = 17{,}451{,}448{,}556{,}060{,}672 < 2^{54} < 2^{55}` $\implies$ **$s \ge 32$** unrestricted `THR_s ∘ RealLTF`

---

## 4. Complete Lean 4.36 Audit & Verbatim `#print axioms` Log

### 4.1 Build & Hygiene Verification

- **Build command:** `LEAN_NUM_THREADS=2 lake build RhoFloor.ShortIntervalBurgessAndPtfSharpFloor`
- **Build result:** `Build completed successfully (6110 jobs).` — **0 errors, 0 warnings** (~9 s on local Linux Lean `v4.36.0`).
- **Banned-token grep (`sorry|admit|axiom|native_decide|unsafe|implemented_by|extern`):** **0 hits in executable code** (only 2 doc-comment phrases stating "zero `sorry` and zero `native_decide`").
- **Zero-float exact witness check (`python3 sketches/colab-burgess-shortkey-p521/verify_exact_witnesses.py`):** `ALL 106 EXACT ZERO-FLOAT WITNESS CHECKS PASSED 100%!`
- **Axiom summary across all 117 public theorems:**
  - `103` theorems: `[propext, Classical.choice, Quot.sound]`
  - `2` theorems: `[propext, Quot.sound]`
  - `12` theorems: `[propext]`
  - **0 disallowed axioms (`0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`).**

### 4.2 Verbatim `#print axioms` Output (All 117 Public Theorems)

```text
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.weierstrassCubic_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.weierstrassCubic_natDegree' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.irreducible_of_natDegree_three_no_roots' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.weierstrassCubic_third_root_distinct' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.weierstrassCubic_roots_card_ne_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.sq_fiber_card_mod_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.shortWeierstrassCard_mod_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.shortWeierstrass_cubic_no_roots_of_odd_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.shortWeierstrass_cubic_irreducible_of_odd_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.j0_cubic_no_roots_of_cubic_char_ne_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.j0_cubic_irreducible_of_cubic_char_ne_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.neg_natCast_pow_eq_powModFuel' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.secp256k1_neg7_cubic_char_eq_beta' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.secp256k1_cubic_no_roots' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.secp256k1_cubic_irreducible' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.all_five_secp384k1_cubic_irreducible' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.P521.p_eq_mersenne' depends on axioms: [propext]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.P521.p_mod_3' depends on axioms: [propext]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.P521.p_mod_4' depends on axioms: [propext]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.P521.n_odd' depends on axioms: [propext]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.P521.n_ne_p' depends on axioms: [propext]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.P521.p_pos' depends on axioms: [propext]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.P521.p_lt_two_pow' depends on axioms: [propext]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.P521.discriminant_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.P521.evalTriple_cubMul' depends on axioms: [propext, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.P521.evalTriple_cubPowFuel' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.P521.frob_xp_cert' depends on axioms: [propext]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.P521.frob_bezout_cert' depends on axioms: [propext]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.P521.cubic_no_roots' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.P521.cubic_irreducible' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.smart_anomalous_1009_vs_ordinary' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.gram_opNorm_le_of_offdiag' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.opNorm_le_of_moment_2r' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.bilinear_abs_le_of_hasOpNormLe' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.margin_le_opNorm_div_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.forster_isotropic_signRank_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.MajOfLTF.toThrOfLTF_weightSum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.MajOfLTF.toThrOfLTF_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.rect_sum_abs_le_of_hasOpNormLe' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.separableLTF_corr_le_dyadic' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.thrOfLTF_weightSum_ge_of_opNorm' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.thrOfLTF_weightSum_ge_of_opNorm_right' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.majOfLTF_size_ge_of_opNorm_right' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.burgess_gram_opNorm_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.burgess_beats_polya_vinogradov_threshold' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.burgess_short_interval_floors' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.p521_weil_pv_pair_bound_lt_2pow272' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.p521_single_key_exp_floors_396_124' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.p521_muroga_weight_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.sum_repCount' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.additiveEnergy_sumset_coverage_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.additiveEnergy_sumset_discrepancy_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.flip_apply_same' depends on axioms: [propext]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.flip_apply_ne' depends on axioms: [propext]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.flip_flip' depends on axioms: [propext, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.flip_injective_direction' depends on axioms: [propext]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.cubeCoord_flip_same' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.cubeCoord_flip_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.cubeCoord_cases' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.cubeCoord_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.boolSign_cases' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.boolSign_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.boolSign_ne_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.thresholdSign_cases' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.card_cube' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.averageSensitivity_eq_sum_influence' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.averageSensitivity_eq_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.averageSensitivity_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.mem_sensitiveVertices' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.influence_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.mad_even' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.mad_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.mad_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.mad_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.wallis_mul_central_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.central_sq_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.mad_block_le_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.cert_8_div_sqrt_two_pi_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.cert_8_div_sqrt_two_pi_lt_3191539' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.compensated_coupling_at' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.compensated_coupling_finite_range' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.ptf_averageSensitivity_le_finite_range' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.ptf_averageSensitivity_le_eight_div_sqrt_two_pi' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.ptf_averageSensitivity_le_sharp_rat' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.totalDegree_eval₂_le_of_deg_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.realPolyOfIntPTF_totalDegree_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.realPolyOfIntPTF_threshold_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.evalPTF_averageSensitivity_le_eight_div_sqrt_two_pi' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.evalPTF_averageSensitivity_le_sharp_rat' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.ptf_degree_ge_of_averageSensitivity_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.ptf_degree_ge_of_averageSensitivity_rat' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.noiseSensitivity_eq_fourier' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.noiseSensitivity_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.ptf_noiseSensitivity_inv_nat_le_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.ptf_noiseSensitivity_le_eight_div_sqrt_pi' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.evalPTF_noiseSensitivity_le_eight_div_sqrt_pi' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.parity_averageSensitivity_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.parity_ptf_degree_ge_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.secp256k1_iterAdd_dlog_lsb_ptf_degree_ge_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.secp256k1_compressed_iterAdd_dlog_lsb_ptf_degree_ge_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.valid_edge_sensitive_ptf_degree_floor_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.bitFlip_influence_eq_half_sub_pairSum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.bitFlip_influence_ge_of_pairSum_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.averageSensitivity_ge_of_lowHigh_pairSum_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.ptf_degree_ge_nat_of_sharp_rat' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.parity_256_ptf_degree_ge_6' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.parity_384_ptf_degree_ge_7' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.parity_521_ptf_degree_ge_8' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.secp256k1_compressed_iterAdd_256_ptf_degree_ge_6' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.secp256k1_compressed_iterAdd_521_ptf_degree_ge_8' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.singleKey_secp256k1_ptf_degree_ge_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.singleKey_secp256k1_compressed_ptf_degree_ge_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.singleKey_secp256k1_of_pairSum_ptf_degree_ge_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.singleKey_secp384k1_ptf_degree_ge_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.singleKey_secp384k1_fullSens_ptf_degree_ge_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.singleKey_p521_ptf_degree_ge_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.singleKey_p521_of_pairSum_ptf_degree_ge_4' depends on axioms: [propext, Classical.choice, Quot.sound]
```
