# Wave 33C / Sketch 40 — Complete Verbatim Colab Telemetry, Exact Zero-Float Witnesses & Wave 34 Lean 4 Blueprint

> **Executive Summary & Brutal-Honesty Fence Analysis:** [`40-williams-tc03-and-thrthr-capp.md`](40-williams-tc03-and-thrthr-capp.md)
> **Reproducible Workbench & Compact Data (`80,564 B = 78.68 KB < 500 KB`):** [`colab-williams-tc03/`](colab-williams-tc03/)
> **Colab Execution Provenance:** Single dedicated Google Colab T4 GPU session `w33c-williams-tc03` (`Exp 1: 249.79 s`, `Exp 2: 1.84 s`, `Exp 3: 5.53 s`, `Exp 4: 2.87 s`; total `260.03 s`), cleanly terminated and verified absent via `colab sessions` (sibling sessions `w33a-mul5-cert` and `w33b-bounty4b-size` completely untouched; ZERO local heavy CPU; ZERO edits to `.lean`, `RhoFloor/`, `README.md`, `MAP.md`, or `mac`).
> **Pure-Stdlib Zero-Float Independent Verifier:** `PYTHONDONTWRITEBYTECODE=1 python3 sketches/colab-williams-tc03/verify_exact_witnesses.py` — **`7 / 7 PASS in 0.041 s`** (explicitly asserts `numpy`/`scipy`/`torch`/`mpmath` absent from `sys.modules`; pure `int` & `fractions.Fraction`).

---

## 0. Script & Artifact Inventory

| File | Role | Runtime | Verification |
|---|---|---:|---|
| [`exp1_newman_vs_chebyshev_and_cauchy_rank.py`](colab-williams-tc03/exp1_newman_vs_chebyshev_and_cauchy_rank.py) | `220`-digit `mpmath` Newman/Zolotarev/Chebyshev degree & bit-span + GPU SVD of LTF harmonic law, Cauchy kernels, Dyadic $\gamma_2$, & top-gate shattering | `249.79 s` (T4) | `py_compile` clean (`-W error`) |
| [`exp2_williams_fmm_capp_thrthr.py`](colab-williams-tc03/exp2_williams_fmm_capp_thrthr.py) | Working Muroga-bottom `MAJ_s ∘ THR` `CAPP` (`n=12..24`), Paturi vs Alman–Williams explosion & FMM vote rescue, Fourier phase blowup, RR collapse, & FMM exponents | `1.84 s` (T4) | `py_compile` clean (`-W error`) |
| [`exp3_tc03_flat_spectrum_and_poly_method.py`](colab-williams-tc03/exp3_tc03_flat_spectrum_and_poly_method.py) | 7-family `TC⁰_3` / `secp` SVD (`n=12..20`), exact `IP_{n/2}` & `MOD_3_IP` linear-size circuits, AW composition & galactic $n_0$, WHT $L^2$ profiles, Chen–Tell cliff (`n=64`) | `5.53 s` (T4) | `py_compile` clean (`-W error`) |
| [`exp4_weight_homotopy_and_adversarial_barriers.py`](colab-williams-tc03/exp4_weight_homotopy_and_adversarial_barriers.py) | Weight-homotopy bending failure (`n=12..16`), 2D `B_bot × B_top` heatmap (`n=16, 18`), & unified 8-class spectral/Forster/discrepancy scorecard (`n=18`) | `2.87 s` (T4) | `py_compile` clean (`-W error`) |
| [`verify_exact_witnesses.py`](colab-williams-tc03/verify_exact_witnesses.py) | Pure-stdlib zero-float exact `int`/`Fraction` verifier (7 independent algebraic certificates + `results.json` hygiene) | `0.041 s` (local) | **`7 / 7 PASS`** |
| [`results.json`](colab-williams-tc03/results.json) | Merged compact telemetry from all 4 Colab GPU runs | `78.68 KB` | `< 500 KB` PASS |

---

## 1. Experiment 1 Telemetry — Newman/Zolotarev vs. Chebyshev, Cauchy Rank, & Top-Gate Shattering (`249.79 s`)

### 1.1 Single-Gate Approximation Degree & Expanded-Form Bit-Span (`exp1` §[1A], $\varepsilon = 10^{-3}$, `dps = 220`)

Exact Muroga–Hadamard weight bound $W_{\mathrm{Muroga}}(n) = n \lfloor \lfloor (n+1)^{(n+1)/2} \rfloor / 2^n \rfloor$ matches [`MurogaThrThrFloor.lean`](../RhoFloor/MurogaThrThrFloor.lean) (`murogaWeightBound 2 = 2`, `murogaWeightBound 57 ≤ 2^{119} < murogaWeightBound 58`).

| `n` | Regime | $\log_2(1/\delta)$ | Chebyshev Deg ($\varepsilon = 10^{-3}$) | Zolotarev Deg $d_{\mathrm{Zol}}$ | Newman Deg $d_{\mathrm{New}}$ | Expanded $N_d$ BitSpan | IEEE Float64 Fails? |
|---:|---|---:|---:|---:|---:|---:|---|
| 8 | `UNIT_MAJ` | `4.09` | `98.6` | `8` | `10` | `16.3 b` | No |
| 8 | `MUROGA` | `10.25` | `7,062.0` | `15` | `23` | `76.9 b` | No |
| 12 | `UNIT_MAJ` | `4.64` | `145.1` | `8` | `11` | `18.6 b` | No |
| 12 | `MUROGA` | `16.64` | `591,612.3` | `22` | `38` | `183.0 b` | No |
| 16 | `UNIT_MAJ` | `5.04` | `191.5` | `9` | `12` | `22.7 b` | No |
| 16 | `POLY_N2` | `13.00` | `47,542.3` | `18` | `30` | `117.0 b` | No |
| 16 | `EXP_2N` | `17.00` | `760,578.0` | `23` | `38` | `195.5 b` | No |
| 16 | `MUROGA` | `23.74` | `81,493,518.4` | `30` | `54` | `356.2 b` | No |
| 20 | `EXP_2N` | `21.00` | `12,169,335.6` | `27` | `47` | `283.5 b` | No |
| 20 | `MUROGA` | `31.44` | `1.69 × 10¹⁰` | **`39`** | `71` | `613.1 b` | No |
| 24 | `EXP_2N` | `25.00` | `1.95 × 10⁸` | `32` | `56` | `400.0 b` | No |
| 24 | `MUROGA` | `39.63` | **`4.95 × 10¹²`** | **`49`** | `89` | `971.0 b` | Borderline |
| 32 | `EXP_2N` | `33.00` | `4.98 × 10¹⁰` | `41` | `74` | `676.5 b` | No |
| 32 | `MUROGA` | `57.23` | **`2^{59.8}`** | **`70`** | `128` | **`2,003.1 b`** | **YES** |
| 64 | `UNIT_MAJ` | `7.01` | `748.6` | `11` | `16` | `38.6 b` | No |
| 64 | `POLY_N2` | `19.00` | `3,042,341.1` | `25` | `43` | `237.5 b` | No |
| 64 | `EXP_2N` | `65.00` | **`2^{67.5}`** | **`79`** | `146` | **`2,567.5 b`** | **YES** |
| 64 | `MUROGA` | `138.73` | **`2^{141.3}`** | **`164`** | — | **`11,375.6 b`** | **YES** |

**Exact Zolotarev vs. Gonchar Asymptotic Calibration ($4 \exp(-\pi^2 d / (2\ln(4/\delta)))$):**
- $\log_2(1/\delta) = 5$: $d=5 \to \text{ratio } 1.0123$; $d=10 \to 0.9996$; $d=20 \to 0.9990$; $d=40 \to 0.9980$.
- $\log_2(1/\delta) = 10$: $d=5 \to 1.1148$; $d=10 \to 1.0053$; $d=20 \to \mathbf{1.0000}$; $d=40 \to \mathbf{1.0000}$.

**Exact Multi-Gate Cleared-Denominator Degree $D_{\mathrm{clear}} = s \cdot d_{\mathrm{Zol}}(\delta, 0.05/s)$:**

| `n` | `s` | `UNIT_MAJ` $D_{\mathrm{clear}}$ ($/n$) | `EXP_2N` $D_{\mathrm{clear}}$ ($/n$) | `MUROGA` $D_{\mathrm{clear}}$ ($/n$) |
|---:|---|---:|---:|---:|
| 16 | $n = 16$ | `128` (`8.0×`) | `320` (`20.0×`) | `416` (`26.0×`) |
| 16 | $n^{1.5} = 64$ | `576` (`36.0×`) | `1,472` (`92.0×`) | `1,984` (`124.0×`) |
| 64 | $n = 64$ | `704` (`11.0×`) | `5,184` (`81.0×`) | **`10,816` (`169.0×`)** |
| 64 | $n^{1.25} = 181$ | `2,353` (`36.8×`) | `16,471` (`257.4×`) | **`34,390` (`537.3×`)** |
| 64 | $n^{1.5} = 512$ | `7,168` (`112.0×`) | `51,200` (`800.0×`) | **`107,520` (`1,680.0×`)** |
| 256 | $n = 256$ | `4,096` (`16.0×`) | `92,672` (`362.0×`) | **`279,808` (`1,093.0×`)** |
| 256 | $n^{1.5} = 4,096$ | `81,920` (`320.0×`) | `1,896,448` (`7,408.0×`) | **`5,730,304` (`22,384.0×`)** |

### 1.2 Single-Gate LTF Harmonic SVD, Quantile-Bucketing Invariance, Cauchy Shattering, & Dyadic $\gamma_2$ (`exp1` §[1B])

| `n` (`N`) | Gate / Theoretical Model | `rk90` | `rk99` | `rk999` | `stable_rank` | `rel_frob_err@32` |
|---|---|---:|---:|---:|---:|---:|
| `16 (256)` | Harmonic Lower-Triangular $T_{256}$ | 2 | 21 | 146 | — | — |
| `16 (256)` | `UNIT_MAJ` / `POLY_N2` / `EXP_2N` / **`MUROGA`** | `2, 2, 2, 2` | `5, 18, 19, 16` | `6, 74, 70, 65` | `1.26, 1.22, 1.23, 1.23` | `0.000, 0.068, 0.069, 0.061` |
| `18 (512)` | Harmonic Lower-Triangular $T_{512}$ | 2 | 21 | 182 | — | — |
| `18 (512)` | `UNIT_MAJ` / `POLY_N2` / `EXP_2N` / **`MUROGA`** | `2, 2, 2, 2` | `5, 18, 14, 19` | `7, 113, 79, 111` | `1.26, 1.23, 1.18, 1.23` | `0.000, 0.073, 0.061, 0.073` |
| `20 (1024)` | Harmonic Lower-Triangular $T_{1024}$ | 2 | 21 | 197 | — | — |
| `20 (1024)` | `UNIT_MAJ` / `POLY_N2` / `EXP_2N` / **`MUROGA`** | `2, 2, 2, 2` | `6, 18, 20, 20` | `7, 129, 146, 138` | `1.26, 1.21, 1.23, 1.23` | `0.000, 0.073, 0.077, 0.076` |

- **Quantile-Bucketing Weight Invariance (`40/40` rows strictly `≤ 1/B`):** At `n = 20, N = 1024`:
  - `B = 16` (cap `0.0625`): `UNIT 0.0321`, `POLY 0.0291`, `EXP_2N 0.0302`, **`MUROGA 0.0311`**!
  - `B = 64` (cap `0.0156`): `UNIT 0.0051`, `POLY 0.0070`, `EXP_2N 0.0072`, **`MUROGA 0.0075`**!
- **Positive-Quadrant Cauchy $\frac{1}{u+v}$ vs. Signed-Domain Cauchy $\frac{1}{u+v-i\rho}$ (`N = 512`):**

| $\delta$ or $\rho$ | Pos-Quad $\frac{1}{u+v}$ `rk99 / rk999` | Signed Re $\frac{u+v}{(u+v)^2+\rho^2}$ `rk99 / rk999` | Signed Im $\frac{\rho}{(u+v)^2+\rho^2}$ `rk99 / rk999` |
|---:|---:|---:|---:|
| `1e-1` | `1 / 2` | `16 / 24` | `16 / 23` |
| `1e-2` | `2 / 2` | `149 / 222` | `148 / 221` |
| `1e-3` | `2 / 2` | `398 / 459` | **`506 / 512`** |
| `1e-4` | **`2 / 2`** | **`402 / 461`** | **`507 / 512`** |

- **Dyadic $\gamma_2$-Factorization + JL Sketch (`n = 16, N = 256`, Muroga LTF):** Exact factorization $G = X Y^\top$ (`511` cols) has `exact_err = 0.0e+00`, `gamma2_bound = 8.49 ≤ 9 = n/2 + 1`. JL sketch curve: `r=16 → linf=6.50, rms=1.26`; `r=64 → linf=3.25, rms=0.62`; `r=256 → linf=1.39, rms=0.31, sign_err=0.058`.

### 1.3 Multi-Gate Top-Nonlinearity Shattering (`exp1` §[1C], Muroga Bottom Gates)

| `n` (`N`) | `s` | Top Mode | `S` `rk99` (`st`) | `1[S ≥ Θ]` `rk99` (`st`, blowup) | Top Cauchy Pole `rk99` (blowup) |
|---|---|---|---:|---:|---:|
| `16 (256)` | `16 (n)` | `MAJ_UNIT_TOP` | `109` (`2.3`) | `163` (`2.7`, `1.5×`) | `188` (`1.7×`) |
| `16 (256)` | `16 (n)` | `THR_MUROGA_TOP` | `109` (`2.4`) | `169` (`3.3`, `1.6×`) | `180` (`1.6×`) |
| `18 (512)` | `18 (n)` | `MAJ_UNIT_TOP` | `174` (`1.9`) | `316` (`2.5`, `1.8×`) | `368` (`2.1×`) |
| `18 (512)` | `18 (n)` | `THR_MUROGA_TOP` | `157` (`2.3`) | `326` (`3.0`, `2.1×`) | `373` (`2.4×`) |
| `20 (1024)` | `10 (0.5n)` | `THR_MUROGA_TOP` | `183` (`2.2`) | **`580` (`3.2`, `3.2×`)** | **`624` (`3.4×`)** |
| `20 (1024)` | `20 (n)` | `MAJ_UNIT_TOP` | `307` (`2.8`) | **`654` (`3.3`, `2.1×`)** | **`752` (`2.5×`)** |
| `20 (1024)` | `20 (n)` | `THR_MUROGA_TOP` | `263` (`1.7`) | **`630` (`2.4`, `2.4×`)** | **`732` (`2.8×`)** |
| `20 (1024)` | `40 (2n)` | `THR_MUROGA_TOP` | `323` (`2.5`) | **`664` (`3.5`, `2.1×`)** | **`763` (`2.4×`)** |

---

## 2. Experiment 2 Telemetry — Working Williams `CAPP`, Alman–Williams Explosion, Fourier Blowup, RR, & FMM Exponents (`1.84 s`)

### 2.1 Muroga-Bottom `MAJ_s ∘ THR` Quantile-Bucket `CAPP` (`exp2` §[2A])

| `n` (`N`) | `s` | Buckets `B` | Exact `p` | Bucket `p̃` | `|p̃ - p|` | Gate-Vec Mis (`≤ s/B`) | Smooth Cheb Err (`D=5 / D=15`) |
|---|---:|---:|---:|---:|---:|---:|---|
| `12 (64)` | 12 | `16 / 32` | `0.5999` | `0.5530 / 0.5870` | `0.0469 / 0.0129` | `0.2104 (≤0.75) / 0.0676 (≤0.38)` | `0.0824 / 0.0649` · `0.0720 / 0.0439` |
| `16 (256)` | 16 | `16 / 64` | `0.5951` | `0.5132 / 0.5802` | `0.0819 / 0.0149` | `0.3537 (≤1.00) / 0.0775 (≤0.25)` | `0.0916 / 0.0876` · `0.0741 / 0.0498` |
| `20 (1024)` | 20 | `32 / 128` | `0.5775` | `0.5312 / 0.5673` | `0.0463 / 0.0102` | `0.2554 (≤0.63) / 0.0635 (≤0.16)` | `0.0692 / 0.0595` · `0.0599 / 0.0394` |
| `22 (2048)` | 22 | `32 / 128` | `0.5803` | `0.5252 / 0.5672` | `0.0551 / 0.0131` | `0.2884 (≤0.69) / 0.0773 (≤0.17)` | `0.0742 / 0.0668` · `0.0646 / 0.0454` |

**GPU Batched Williams-FMM Wall-Clock Throughput (`K` outer batches $\times N \times R \times N$):**
- `n = 20` (`1,048,576` inputs, `16 × 256×160×256`): **`0.0029 s`** (`3.6 × 10^8` inputs/s)
- `n = 22` (`4,194,304` inputs, `16 × 512×176×512`): **`0.0030 s`** (`1.4 × 10^9` inputs/s)
- `n = 24` (`16,777,216` inputs, `64 × 512×192×512`): **`0.0082 s`** (`2.0 × 10^9` inputs/s)

### 2.2 Paturi $\Omega(s)$ Wall vs. Alman–Williams `P_AW1` Unbounded Explosion & FMM Rescue (`s = 30`)

- **Jackson-Damped Smooth Chebyshev on Adversarial Zero-Margin `MAJ_{30}` ($S \in \{14, 15\}$):**
  `D=3: 0.4903 | D=5: 0.4859 | D=9: 0.4774 | D=15: 0.4649 | D=25: 0.4441 | D=45: 0.4032 | D=75: 0.3437`!
- **Actual Alman–Williams `P_AW1` (`15`-draw FMM majority vote):**

| Input Distribution | `(t, w)` | Total Deg `t + 2w` | Exact Hit Rate | Max Tail Overshoot | Direct-Sum `CAPP` Err | FMM Vote Acc | FMM `CAPP` Err |
|---|---|---:|---:|---:|---:|---:|---:|
| Zero-Margin (`S ∈ {14, 15}`) | `(6, 5)` | 16 | `0.8284` | `1.00e+00` | `1.01e-01` | `0.9915` | `0.00850` |
| Zero-Margin (`S ∈ {14, 15}`) | `(8, 5)` | 18 | `0.9076` | `1.00e+00` | `2.75e-02` | **`1.0000`** | **`0.00000`** |
| Zero-Margin (`S ∈ {14, 15}`) | `(12, 6)` | 24 | `0.9784` | `1.00e+00` | `1.15e-02` | **`1.0000`** | **`0.00000`** |
| **Mixed Full (`S ∈ [0..30]`)** | **`(6, 5)`** | **16** | **`0.8967`** | **`1.50e+06`** | **`4.75e+03`** | **`0.9965`** | **`0.00350`** |
| **Mixed Full (`S ∈ [0..30]`)** | **`(8, 5)`** | **18** | **`0.9411`** | **`5.78e+05`** | **`6.40e+02`** | **`1.0000`** | **`0.00000`** |
| **Mixed Full (`S ∈ [0..30]`)** | **`(10, 5)`** | **20** | **`0.9468`** | **`1.79e+05`** | **`8.91e+01`** | **`1.0000`** | **`0.00000`** |
| **Mixed Full (`S ∈ [0..30]`)** | **`(10, 6)`** | **22** | **`0.9732`** | **`3.55e+05`** | **`1.75e+02`** | **`1.0000`** | **`0.00000`** |

### 2.3 Top-Gate Fourier-Integral Phase Blowup (`exp2` §[2B], `n = 16, s = 16`, `p_true ≈ 0.70`)

| Top Weight Regime (`W_top`) | $\xi$ | $\xi \cdot W_{\mathrm{top}}$ | `exp(iξS)` `rk99` (`st`) | 64-Node Fourier `CAPP` Err |
|---|---:|---:|---:|---:|
| `UNIT_MAJ_TOP` (`16`) | `3.13e-3` / `3.12e-1` / `1.0` / `3.14` | `0.05` / `5.0` / `16.0` / `50.3` | `1(1.0)` / `82(1.1)` / `181(3.8)` / `198(60.8)` | `0.0923` / `0.0685` / `0.0331` / **`0.0091`** |
| `POLY_TOP_8BIT` (`1,146`) | `4.36e-5` / `4.36e-3` / `0.1` / `3.14` | `0.05` / `5.0` / `114.6` / `3,600` | `1(1.0)` / `86(1.2)` / `194(29.9)` / `191(36.4)` | `0.1992` / `0.1502` / `0.0038` / `0.9397` |
| **`EXP_TOP_20BIT` (`7,858,697`)** | `6.36e-9` / `6.36e-7` / `0.1` / `3.14` | `0.05` / `5.0` / **`7.86e5`** / **`2.47e7`** | `1(1.0)` / `89(1.2)` / **`185(8.3)`** / **`183(17.4)`** | `0.1993` / `0.1647` / **`130.0`** / **`4,090.2`** |

### 2.4 Random-Restriction Survival (`exp2` §[2C], `n = 24`, `250` trials) & Rectangular FMM Exponents (`exp2` §[2D])

- **Random Restrictions (`p = 0.125, n' = 3` vs `p = 0.25, n' = 6`):**
  - `SPARSE_W_2n` (`s=24, W=48`): `surv_prob = 0.125 / 0.246` (`s'/n' = 1.00 / 0.98`)
  - `LEX_SUPERINC_s_n` (`s=24`): `surv_prob = 0.126 / 0.254` (`s'/n' = 1.01 / 1.01`)
  - `DENSE_UNIT_s_n` (`s=24, W=576`): `surv_prob = 0.474 / 0.838` (`s'/n' = 3.79 / 3.35`)
  - **`DENSE_MUROGA_s_n` (`s=24`)**: `surv_prob = 0.416 / 0.744` (**`s'/n' = 3.33 / 2.98`**)
  - **`DENSE_MUROGA_s_2n` (`s=48`)**: `surv_prob = 0.421 / 0.765` (**`s'/n' = 6.73 / 6.12`**)
- **Rectangular FMM Savings Exponents:**

| FMM Regime | $\omega$ | $\alpha$ | $\rho_{\max} = \alpha/2$ | Slope $\frac{1-\alpha}{\omega - 2}$ | `MAJ ∘ THR` $s_{\max}$ Coeff ($\alpha^2/4$) | $\delta(\rho=0.15)$ | $\delta(\rho=0.25)$ | $\delta(\rho=0.50)$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `Schoolbook` | `3.000000` | `0.000000` | `0.00000` | `1.0000` | `0.00000` | `0.5465` | `0.2475` | `0.0000` |
| `Coppersmith_1982` | `2.496000` | `0.172000` | `0.08600` | `1.6694` | `0.00740` | `0.6223` | `0.3736` | `0.0000` |
| `ADWXXZ_2024` | `2.371339` | `0.321334` | `0.16067` | `1.8276` | `0.02581` | `0.6411` | `0.4049` | `0.0000` |
| `BigOSpeedrun_2026_cons` | `2.250000` | `0.321334` | `0.16067` | **`2.7147` (`+48.5%`)** | `0.02581` | `0.6592` | `0.4351` | `0.0000` |
| `BigOSpeedrun_2026_opt` | `2.250000` | `0.500000` | `0.25000` | `2.0000` | `0.06250` | `0.6594` | `0.4353` | `0.0000` |
| `Ideal_omega2` | `2.000000` | `1.000000` | **`0.50000`** | `∞` | **`0.25000` (`9.69×`)** | `0.6965` | `0.4975` | **`0.0000`** |

---

## 3. Experiment 3 Telemetry — Depth-3 `TC⁰_3` Flat-Spectrum Wall, WHT $L^2$ Degree, & Chen–Tell Phase Transition (`5.53 s`)

### 3.1 Bilinear SVD Scaling Across `n = 12..20` (`exp3` §[3A], Exact Size-$(n+1)$ `IP` & `MOD_3_IP` Verified `100%`)

| `n` (`N`) | `TC⁰_3 IP` (`s=n+1`, `flat=1.000`) `rk90` / `Forster` | `TC⁰_3 MOD3_IP` `rk90` | `Sym MOD_3` `rk90` | Toy `secp` (`p`) `rk90` / `Forster` | `TC⁰_3 Sparse(f=3)` `rk90` | `TC⁰_3 Dense(s=n)` `rk90` |
|---|---:|---:|---:|---:|---:|---:|
| `12 (64)` | **`58` (`8.0`)** | `29` | **`3`** | `33` (`p=4091`, `4.1`) | `7` | `23` |
| `14 (128)` | **`116` (`11.3`)** | `56` | **`3`** | `66` (`p=16363`, `5.8`) | `13` | `43` |
| `16 (256)` | **`231` (`16.0`)** | `115` | **`3`** | `131` (`p=65519`, `8.1`) | `24` | `85` |
| `18 (512)` | **`461` (`22.6`)** | `227` | **`3`** | `262` (`p=262139`, `11.5`) | `65` | `144` |
| `20 (1024)` | **`922` (`32.0`)** | `447` | **`3`** | `522` (`p=1048559`, `16.1`) | `42` | `323` |

### 3.2 Exact WHT Optimal $L^2$ Polynomial Degree Profile (`n = 14`, `exp3` §[3B]) & Galactic $n_0$ Crossover

| Benchmark (`n = 14`) | Mean Fourier Deg | `d90` | `d99` | Optimal $L^2$ Err (`D = 4`) | Optimal $L^2$ Err (`D = 7 = n/2`) |
|---|---:|---:|---:|---:|---:|
| `d1_MAJ_14` | `2.93` | 9 | 14 | `0.4521` | `0.3568` |
| `d2_MAJ14_o_MAJ14` | `3.85` | 10 | 14 | `0.5842` | `0.4412` |
| `d3_TC03_Dense_s14` | `4.24` | 9 | 12 | `0.6691` | `0.4509` |
| `d3_TC03_MOD3_IP` | `4.28` | 8 | 10 | `0.6486` | `0.3678` |
| **`d3_TC03_IP_linear`** | **`7.00`** | **9** | **11** | **`0.9541`** | **`0.6287`** |
| **`secp_isValidX_p16363`** | **`7.02`** | **9** | **11** | **`0.9525`** | **`0.6341`** |

- **Asymptotic `MAJ_s ∘ THR` Crossover $n_0$ (minimal $n$ where $\rho(n) < \alpha/2$):**
  - $s = n$: $n_0 = 10^{5.25}$ (`ADWXXZ 2024`), $10^{4.80}$ (`2026 opt`), $10^{4.07}$ (`Ideal ω=2`) — at $n = 10^6$, $\rho = 0.0765 < 0.1607$ (**BEATS $2^n$!**).
  - $s = n^{1.25}$: $n_0 = 10^{7.63}$ (`2024`), $10^{7.03}$ (`2026 opt`), $10^{6.07}$ (`ω=2`).
  - $s = n^{1.50}$: $n_0 = 10^{12.58}$ (`2024`), $10^{11.69}$ (`2026 opt`), $10^{10.27}$ (`ω=2`).
  - $s = n^{1.75}$: $n_0 = 10^{28.46}$ (`2024`), $10^{26.71}$ (`2026 opt`), $10^{23.92}$ (`ω=2`).
  - **$s = n^{2.00}$:** **`NEVER (s >= n^2)`** across ALL FMM exponents including $\omega = 2, \alpha = 1$!

### 3.3 Chen–Tell Sparse-Wire Depth-3 `TC⁰_3` Random-Restriction Phase Transition (`exp3` §[3C], `n = 64, p = 1/8, n' = 8`)

| Wire Exp $\beta$ ($W = n^{1+\beta}$) | Actual Wires `W` | Layer Fan-In `f` | Avg `L1` Surv | Avg `L2` Surv | Eff. Wires / Live Var (`W'/n'`) | **Top-Gate Collapse Prob** |
|---:|---:|---:|---:|---:|---:|---:|
| `0.00` | `112` | 2 | `4.0 / 32` | `2.1 / 16` | `1.11` | **`0.767`** |
| `0.15` | `112` | 8 | `1.9 / 7` | `3.1 / 7` | `1.77` | **`0.630`** |
| **`0.24` (Chen–Tell)** | `190` | 9 | `2.4 / 10` | `3.6 / 10` | `2.45` | **`0.203`** |
| `0.35` | `264` | 12 | `3.6 / 11` | `7.3 / 11` | `5.63` | `0.047` |
| `0.50` | `528` | 16 | `6.0 / 16` | `13.9 / 16` | `14.72` | **`0.000`** |
| `0.75` | `1,485` | 27 | `12.5 / 27` | `26.6 / 27` | `51.12` | **`0.000`** |
| `1.00` | `4,186` | 45 | `27.8 / 46` | `46.0 / 46` | `182.54` | **`0.000`** |

---

## 4. Experiment 4 Telemetry — Weight-Homotopy Bending, 2D Weight-Bit Heatmap, & Unified `n = 18` Scorecard (`2.87 s`)

### 4.1 Weight-Homotopy Polynomial Bending Breakdown (`exp4` §[4A])

| `n` (`2^n`) | Exact `p(0)` | Jumps on 200-Grid | `TV / 2^n` | Lagrange Err `d = 4` | `d = 8` | `d = 12` | `d = 16` |
|---|---:|---:|---:|---:|---:|---:|---:|
| `12 (4,096)` | `0.7900` | `186 / 200` | `0.322` | `5.14e-2` | `1.10e+0` | `3.29e+1` | **`7.20e+2`** |
| `14 (16,384)` | `0.0240` | `183 / 200` | `0.056` | `2.78e-3` | `8.71e-2` | `1.97e+1` | **`3.61e+2`** |
| `16 (65,536)` | `0.3827` | **`200 / 200`** | `0.395` | `5.00e-2` | `1.80e-2` | `6.24e+0` | **`3.61e+2`** |

### 4.2 2D Weight-Bit Heatmap (`B_bot × B_top`, `n = 18, N = 512, s = 18`, `exp4` §[4B])

| `B_bot` | `T1_UNIT` (`log₂ γ₂=7.5`) `S_rk99 / C_rk99` | `T4_16` (`10.2`) `S_rk99 / C_rk99` | `T16_65K` (`22.5`) `S_rk99 / C_rk99` | `T32_4G` (`38.6`) `S_rk99 / C_rk99` | `MUROGA_TOP` (`29.8`) `S_rk99 / C_rk99` |
|---|---|---|---|---|---|
| `B1_UNIT` | `49 / 307` | `35 / 308` | `42 / 299` | `34 / 289` | `40 / 309` |
| `B4_16` | `184 / 332` | `140 / 324` | `145 / 319` | `150 / 327` | `130 / 302` |
| `B16_65K` | `178 / 321` | `164 / 331` | `154 / 319` | `177 / 337` | `168 / 314` |
| **`MUROGA`** | **`185 / 325`** | **`154 / 326`** | **`198 / 340`** | **`195 / 345`** | **`147 / 319`** |

*Key Diagnostic:* Moving `B_bot` across `26+` orders of magnitude (`B4_16 → B16_65K → MUROGA`) produces **zero** growth in `S_rk99` (`130–198`) or `C_rk99` (`302–345`). Meanwhile, moving `B_top` from `T1_UNIT` to `MUROGA_TOP` / `T32_4G` explodes $\log_2 \gamma_2(S)$ from `7.5 → 29.8 → 38.6` (destroying worst-case polynomial/Fourier/$\gamma_2$ analysis even while average-case random-weight `C_stable` stays `2.9–4.9`).

### 4.3 Unified 8-Class Cross-Model Spectral / Forster / Discrepancy Scorecard (`n = 18, N = 512`, `exp4` §[4C])

| Circuit Class & Target | Depth | Gates | `rk90 / 512` (`%`) | `rk99` | `stable_rank` | Lindsey `disc ≤` | Forster `signRank ≥` |
|---|---:|---:|---:|---:|---:|---:|---:|
| `d1_THR_Muroga` | 1 | 1 | `4` (`0.8%`) | 38 | `2.3` | `0.6576` | `1.52` |
| `d2_TC0_MOD3_symmetric` | 2 | 19 | `3` (`0.6%`) | **3** | `2.2` | `0.6680` | `1.50` |
| `d2_MAJ_n_o_THR_Muroga` | 2 | 19 | `130` (`25.4%`) | 320 | `3.0` | `0.5816` | `1.72` |
| `d2_THR_n_o_THR_Muroga` | 2 | 19 | `118` (`23.1%`) | 312 | `2.6` | `0.6207` | `1.61` |
| `d3_TC03_MOD3_IP_linear` | 3 | 19 | `227` (`44.3%`) | 367 | `6.4` | `0.3949` | `2.53` |
| **`d3_TC03_IP_linear_size`** | **3** | **19** | **`461` (`90.0%`)** | **507** | **`511.7`** | **`0.0442`** | **`22.62`** |
| **`secp_isValidX_p262139`** | — | — | **`262` (`51.2%`)** | **395** | **`133.1`** | **`0.0867`** | **`11.53`** |
| `Random_Bool_Reference` | — | — | `261` (`51.0%`) | 395 | `129.5` | `0.0879` | `11.38` |

---

## 5. Pure-Stdlib Zero-Float Exact Certificates (`verify_exact_witnesses.py`, `7/7 PASS` in `0.041 s`)

1. **Check `#1` (Exact Fraction Newman Rational):**
   - $B = 10$ ($1/\delta = 1,024$): exact rational degree `21` achieves exact max error **`< 1 / 4,454`** (`48×` compression; $D_{\mathrm{clear}}(s=10) = 210$).
   - $B = 20$ ($1/\delta = 1,048,576$): exact degree `61` achieves **`< 1 / 256,390`** (`17,189×` compression; $D_{\mathrm{clear}}(s=20) = 1,220$).
   - $B = 40$ ($1/\delta = 1,099,511,627,776$): exact degree `121` achieves **`< 1 / 256,392`** (**`9,086,872,956×`** compression; $D_{\mathrm{clear}}(s=40) = 4,840$).
2. **Check `#2` (Exact Muroga + Dyadic $\gamma_2$ + Quantile-Bucketing):**
   - Cross-checks Lean's `murogaWeightBound 2 = 2`, `murogaWeightBound 57 ≤ 2^{119} < murogaWeightBound 58`.
   - On explicit `n = 10` $> 2^{60}$-weight LTF: `63`-column exact integer factorization $G = X Y^\top$ (`0` error on all `1,024` entries, `max_row_l2_sq = 6 ≤ 6`, `max_col_l2_sq = 4 ≤ 6`), and Quantile-Bucketing mismatches `128 ≤ 256` (`B=4`), `0 ≤ 128` (`B=8`), `0 ≤ 64` (`B=16`).
3. **Check `#3` (Exact `MAJ_5 ∘ THR` Toy `CAPP`, `n = 10`, $> 2^{35}$ weights):**
   - Exact `#SAT = 512` (`p = 1/2`), Quantile-Bucket (`B = 16`) `#SAT = 509` (`p̃ = 509/1024`), exact `CAPP` error **`3/1024 ≪ 5/16`** (`vec_mismatch = 16`, `out_mismatch = 3`).
4. **Check `#4` (Exact Size-$(n+1)$ `TC⁰_3` Circuits & Hadamard Identity):**
   - Exhaustively verifies `100%` ($2^n/2^n$) exactness of our size-$(n+1)$ unit-weight `MAJ ∘ MAJ ∘ MAJ` circuits for BOTH `IP_{n/2}` and `MOD_3_IP` at `n = 4, 6, 8, 10`, AND verifies exact integer **`H_N H_N^\top = N I_N`**!
5. **Check `#5` (Exact Alman–Williams Lagrange Overshoot Witness):**
   - Degree-4 interpolant $L_{[3..7]}$ on `MAJ_{10}`: exact on `{3,4,5,6,7}`, shoots to **`71`** at $S = 0$ and **`56`** at $S = 10$.
   - Degree-10 interpolant $L_{[10..20]}$ on `MAJ_{30}`: exact on `{10..20}`, shoots to **`-16,092,505`** at $S = 0$!
6. **Check `#6` (Exact Fraction Rectangular FMM Inequalities):**
   - Certifies `slope_gain(2.371339 → 9/4) ∈ (1.485, 1.486)`, `rho_ideal / rho_2024 ∈ (3.11, 3.12)`, and `smax_ideal / smax_2024 ∈ (9.68, 9.70)`.
7. **Check `#7` (`results.json` Hygiene):** `80,564 B = 78.68 KB < 500 KB`, all 4 experiment keys present.

---

## 6. Wave 34 Lean 4 Formalization Blueprint (Zero `sorry`, Pure Algebra)

1. **`RhoFloor/TC03FlatSpectrumFenceFloor.lean` (~180 LOC, Highest ROI):**
   - Define `ipLinearTC03 (m : ℕ)` (exact size `2 * m + 1` depth-3 unit-weight `MAJ ∘ MAJ ∘ MAJ` circuit) and `mod3IpLinearTC03 (m : ℕ)`; prove `eval_ipLinearTC03_eq_innerProd` and `eval_mod3IpLinearTC03_eq_mod3` by 5-line induction on `t = ∑ i, (xL i && xR i)`.
   - Reuse `ForsterSignRankFloor`'s Walsh–Hadamard orthogonality (`H * Hᵀ = N • 1`) + elementary trace/Frobenius Eckart–Young projection inequality (`frobSq_sub_rankLe_ge`: for any matrix $A$ of rank $\le R$ and any $H$ with $H H^\top = N I_N$, $\|H - A\|_F^2 \ge N(N - R)$ via projecting onto $\ker(A^\top)$ of dimension $\ge N - R$!) — **zero spectral theorem needed!** Directly proves the unconditional **Bilinear-Rank Fence** $\forall A,\; \mathrm{rank}(A) \le R \implies \frac{1}{N^2}\|H_N - A\|_F^2 \ge 1 - \frac{R}{N}$!
2. **`RhoFloor/QuantileBucketDyadicGamma2Floor.lean` (~220 LOC):**
   - Formalize `quantileBucketSurrogate (a : Fin N → ℝ) (b : Fin N → ℝ) (θ : ℝ) (B : ℕ)` via `Tuple.sort a` (`Mathlib.Data.Fin.Tuple.Sort`, already imported in `KaneWilliamsTC0Floor.lean`!) and prove `quantileBucket_disagree_card_le` ($\le N \cdot \lceil N / B \rceil$, zero dependence on weight magnitude!) and `majOfRealLTF_quantileBucket_capp_err_le` ($\le s / B$ union bound!).
   - Formalize exact integer `dyadicLTFLeft` / `dyadicLTFRight` (`2N - 1` cols) proving `dyadicLTF_mul_eq_exact` and `dyadicLTF_rowNormSq_le` ($\le \lceil \log_2 N \rceil + 1$), giving the exact algorithmic dual to `ForsterSignRankFloor.separableLTF_corr_le`!
3. **`RhoFloor/NewmanZolotarevAndFMMFenceFloor.lean` (~150 LOC):**
   - Formalize rational Newman sign bound `newmanRatErr_le` over `ℚ` / `ℝ`, cleared-denominator total degree `s * d`, the exact rational overshoot witness `L_{[10..20]}(0) = -16092505` (via `norm_num`), and the exact Williams–Le Gall rectangular FMM threshold $\rho_{\max} = \alpha / 2$ connecting to `WilliamsAlgorithmicFloor.williams_ikw_nexp_not_in_class`.
