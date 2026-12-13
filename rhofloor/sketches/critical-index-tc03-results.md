# Wave 34A / Sketch 41 — Complete Verbatim Telemetry, Exact Zero-Float Witnesses & Wave 34B Lean 4 Blueprint

> **Executive Summary & Brutal-Honesty Fence Analysis:** [`41-critical-index-thrthr-and-adaptive-tc03.md`](41-critical-index-thrthr-and-adaptive-tc03.md)
> **Reproducible Workbench & Compact Data (`137,040 B = 133.83 KB < 500 KB`):** [`colab-critical-index-tc03/`](colab-critical-index-tc03/)
> **Local Execution Provenance:** Local Linux multi-core Python (`AMD Ryzen 9 9950X3D`, `Python 3.14.10`, `NumPy 2.5.5`; `Exp 1: 1.68 s`, `Exp 2: 0.43 s`, `Exp 3: 10.65 s`, `Exp 4: 5.09 s`; total `17.85 s`; ZERO Colab sessions opened; ZERO edits to `.lean`, `RhoFloor/`, `README.md`, `MAP.md`, or `mac`; ZERO `lean`/`lake`/`elan` invoked).
> **Pure-Stdlib Zero-Float Independent Verifier:** `PYTHONDONTWRITEBYTECODE=1 python3 sketches/colab-critical-index-tc03/verify_exact_witnesses.py` — **`8 / 8 PASS in 0.074 s`** (explicitly asserts `numpy`/`scipy`/`torch`/`mpmath`/`sympy` absent from `sys.modules`; pure `int` & `fractions.Fraction`).

---

## 0. Script & Artifact Inventory

| File | Role | Runtime | Verification |
|---|---|---:|---|
| [`exp1_servedio_thrthr_working_and_gadgets.py`](colab-critical-index-tc03/exp1_servedio_thrthr_working_and_gadgets.py) | Servedio Critical Index + Quantile-Bucket `CAPP` across 5 top-weight regimes (`n=12..20`), exact $O(s^2 n 2^{n/2})$ 2D-Fenwick covariance (`n=12..24`), & 6-level adversarial correlated-cancellation ladder (`G1`–`G6`) | `1.68 s` | `py_compile -W error` clean |
| [`exp2_thrthr_polytope_and_asymptotics.py`](colab-critical-index-tc03/exp2_thrthr_polytope_and_asymptotics.py) | Sign-pattern polytope cell saturation vs Schläfli (`n=12..18`), linear-in-$M/U$ anti-concentration scaling (`G4`, `G5`), Servedio + FMM asymptotic crossovers, & gadget bilinear SVD | `0.43 s` | `py_compile -W error` clean |
| [`exp3_adaptive_mincut_tc03_rank.py`](colab-critical-index-tc03/exp3_adaptive_mincut_tc03_rank.py) | Spectral Fiedler + multi-start KL + exhaustive global-optimum cut (`n=12..16`) on `IP_{n/2}`, `MOD_3_IP`, `IP + noise`, $d$-regular MCMC expanders (`n=12..20`), & sparse/modular `TC⁰_3` | `10.65 s` | `py_compile -W error` clean |
| [`exp4_tc03_separator_phase_transition_n64.py`](colab-critical-index-tc03/exp4_tc03_separator_phase_transition_n64.py) | Full-scale `n=16..64` sparse-wire `TC⁰_3` phase transition: random vs adaptive (`RandG` & `RegDeg`) restriction, Layer-1 bucket histogram, adaptive vertex separators vs Turán & First-Moment bounds, & `n=64` expander wall | `5.09 s` | `py_compile -W error` clean |
| [`verify_exact_witnesses.py`](colab-critical-index-tc03/verify_exact_witnesses.py) | Pure-stdlib zero-float exact `int`/`Fraction` verifier (8 independent exact algebraic/combinatorial certificates + `results.json` hygiene) | `0.074 s` | **`8 / 8 PASS`** |
| [`results.json`](colab-critical-index-tc03/results.json) | Merged compact telemetry from all 4 runs | `133.83 KB` | `< 500 KB` PASS |

---

## 1. Experiment 1 Telemetry — Servedio Working Regime, 2D-Fenwick Covariance, & 6-Level Adversarial Ladder (`1.68 s`)

### 1.1 Working Regime: Servedio Critical Index + Weight Rounding + Quantile-Bucketing on Random Muroga `THR_s ∘ THR` (`exp1` §[1A], $\tau = 0.25, K_{\max} = 8, \varepsilon = 0.08$)

| `n` (`B`) | `s` | Top Regime | $\log_2 W_{\mathrm{top}}$ | Case | $k^*$ | $W_{\mathrm{round}}$ (`rms/det`) | `CAPP_err` (`top/full`) | `pt_err` (top) | `tail_exp` |
|---|---:|---|---:|---|---:|---:|---:|---:|---:|
| `16 (64)` | 32 | `UNIT` | `5.0` | `A_branch_and_round` | `0` | `800 / 4,512` | `0.0000 / 0.0045` | `0.0000` | — |
| `16 (64)` | 32 | `POLY_s2` | `14.6` | `A_branch_and_round` | `0` | `785 / 4,438` | `0.0026 / 0.0065` | `0.0037` | — |
| `16 (64)` | 32 | `MIXED_HEAD_TAIL` | `16.0` | `A_branch_and_round` | **`4`** | `694 / 3,684` | `0.0011 / 0.0026` | `0.0011` | — |
| `16 (64)` | 32 | `GEOM_HIGH_K` | `38.4` | `B_head_truncation` | `32` | `0 / 0` | `0.0003 / 0.0029` | `0.0357` | `0.1589` |
| `16 (64)` | 32 | **`MUROGA_EXP`** | **`48.0`** | `B_head_truncation` | `32` | `0 / 0` | **`0.0006 / 0.0043`** | `0.0006` | **`0.0065`** |
| `16 (64)` | 48 | `POLY_s2` | `16.3` | `A_branch_and_round` | `0` | `1,172 / 8,148` | `0.0082 / 0.0040` | `0.0082` | — |
| `16 (64)` | 48 | `MIXED_HEAD_TAIL` | `16.4` | `A_branch_and_round` | **`4`** | `1,095 / 7,251` | `0.0002 / 0.0012` | `0.0002` | — |
| `16 (64)` | 48 | **`MUROGA_EXP`** | **`48.7`** | `B_head_truncation` | `48` | `0 / 0` | **`0.0003 / 0.0011`** | `0.0026` | **`0.0093`** |
| `18 (64)` | 36 | `POLY_s2` | `15.1` | `A_branch_and_round` | `0` | `885 / 5,317` | `0.0019 / 0.0004` | `0.0031` | — |
| `18 (64)` | 36 | `MIXED_HEAD_TAIL` | `16.1` | `A_branch_and_round` | **`4`** | `794 / 4,489` | `0.0000 / 0.0005` | `0.0001` | — |
| `18 (64)` | 36 | **`MUROGA_EXP`** | **`48.6`** | `B_head_truncation` | `36` | `0 / 0` | **`0.0023 / 0.0027`** | `0.0023` | **`0.0034`** |
| `20 (128)` | 32 | `UNIT` | `5.0` | `A_branch_and_round` | `0` | `800 / 4,512` | `0.0000 / 0.0010` | `0.0000` | — |
| `20 (128)` | 32 | `POLY_s2` | `14.6` | `A_branch_and_round` | `0` | `786 / 4,456` | `0.0056 / 0.0046` | `0.0059` | — |
| `20 (128)` | 32 | `MIXED_HEAD_TAIL` | `16.0` | `A_branch_and_round` | **`4`** | `695 / 3,675` | `0.0004 / 0.0008` | `0.0005` | — |
| `20 (128)` | 32 | `GEOM_HIGH_K` | `38.4` | `B_head_truncation` | `32` | `0 / 0` | `0.0022 / 0.0029` | `0.0144` | `0.1190` |
| `20 (128)` | 32 | **`MUROGA_EXP`** | **`48.0`** | `B_head_truncation` | `32` | `0 / 0` | **`0.0040 / 0.0044`** | `0.0040` | **`0.0135`** |

### 1.2 Exact Deterministic $O(s^2 n 2^{n/2})$ 2D-Fenwick Covariance Engine (`exp1` §[1B])

| `n` | `s` | $N = 2^{n/2}$ | Domain $2^n$ | `t_fenwick` | `t_bruteforce` | Speedup | Max Abs Err vs Brute Force | $\lambda_{\min}(\Sigma)$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 12 | 12 | 64 | `4,096` | `0.0017 s` | `0.0004 s` | `0.25×` | **`0.00e+00`** | `0.07378` |
| 14 | 14 | 128 | `16,384` | `0.0040 s` | `0.0015 s` | `0.39×` | **`0.00e+00`** | `0.04645` |
| 16 | 16 | 256 | `65,536` | `0.0110 s` | `0.0052 s` | `0.48×` | **`0.00e+00`** | `0.03426` |
| 18 | 12 | 512 | `262,144` | `0.0148 s` | `0.0129 s` | `0.87×` | **`0.00e+00`** | `0.04287` |
| 20 | 12 | 1,024 | `1,048,576` | **`0.0330 s`** | `0.0524 s` | **`1.59×`** | `7.27e-12` (float64) | `0.10967` |
| 22 | 12 | 2,048 | `4,194,304` | **`0.0679 s`** | — | — | Exact int (`0` in Check `#2`) | `0.05944` |
| 24 | 12 | 4,096 | **`16,777,216`** | **`0.1342 s`** | — | — | Exact int | `0.00002` |

### 1.3 6-Level Adversarial Correlated-Cancellation Falsification Ladder (`exp1` §[1C], $M = 10^9, r = 10, U = 1023$)

| `n` | Adversarial Gadget (`s`) | $\dim\ker\Sigma$ | $\lambda_{\min}(\Sigma)$ | $k^*$ (Case) | $\Pr[\text{near }\Theta]$ | `AC_viol` | Naive `CAPP_err` | $\Sigma$-Null `CAPP_err` | Mahal/Spec `CAPP_err` |
|---:|---|---:|---:|---|---:|---:|---:|---:|---:|
| 12 | `G1_Exact_Complement_Masker (20)` | `10` | `0.00000` | `0 (A)` | `1.000` | `0.3×` | **`0.5000`** | **`0.0239`** (RESCUED!) | `0.0239` |
| 12 | `G2_Exact_Telescoping_Head (19)` | `8` | `0.00000` | `19 (B)` | `1.000` | `0.3×` | **`0.3132`** | **`0.0059`** (RESCUED!) | `0.0059` |
| 12 | `G3_Perturbed_FullRank_Comp (20)` | **`0`** | `0.00048` | `0 (A)` | `0.969` | **`167,487×`** | **`0.4829`** | **`0.4829`** | **`0.4863`** |
| 12 | `G4_3Gate_BalMean_Cond (30)` | `9` | `0.00000` | `0 (A)` | `0.623` | **`1,361,853×`** | **`0.2500`** | **`0.2500`** | **`0.2500`** |
| 12 | **`G5_Staircase_SlabUnion (30)`** | **`0`** | **`0.01214`** | **`0 (A)`** | **`0.515`** | **`251,431×`** | **`0.2598`** | **`0.2598`** | **`0.2598`** |
| 12 | `G6_Perturbed_FullRank_Tel (19)` | **`0`** | `0.00057` | `19 (B)` | `0.988` | **`4,669,118×`** | **`0.3152`** | **`0.3152`** | **`0.3115`** |
| 14 | `G1_Exact_Complement_Masker (20)` | `10` | `0.00000` | `0 (A)` | `1.000` | `0.3×` | `0.4946` | **`0.0060`** | `0.0060` |
| 14 | `G2_Exact_Telescoping_Head (19)` | `8` | `0.00000` | `19 (B)` | `1.000` | `0.3×` | `0.3188` | **`0.0035`** | `0.0035` |
| 14 | `G3_Perturbed_FullRank_Comp (20)` | **`0`** | `0.00030` | `0 (A)` | `0.989` | `102,384×` | **`0.4891`** | **`0.4891`** | **`0.4995`** |
| 14 | `G4_3Gate_BalMean_Cond (30)` | `9` | `0.00000` | `0 (A)` | `0.623` | `1,361,853×` | **`0.2527`** | **`0.2527`** | **`0.2473`** |
| 14 | **`G5_Staircase_SlabUnion (30)`** | **`0`** | **`0.01216`** | **`0 (A)`** | **`0.516`** | **`252,210×`** | **`0.2601`** | **`0.2601`** | **`0.2562`** |
| 14 | `G6_Perturbed_FullRank_Tel (19)` | **`0`** | `0.00056` | `19 (B)` | `0.989` | `3,834,273×` | **`0.3212`** | **`0.3212`** | **`0.3237`** |
| 16 | `G1_Exact_Complement_Masker (20)` | `10` | `0.00000` | `0 (A)` | `1.000` | `0.3×` | **`0.5001`** | **`0.0277`** (RESCUED!) | `0.0277` |
| 16 | `G2_Exact_Telescoping_Head (19)` | `8` | `0.00000` | `19 (B)` | `1.000` | `0.3×` | **`0.3175`** | **`0.0021`** (RESCUED!) | `0.0021` |
| 16 | `G3_Perturbed_FullRank_Comp (20)` | **`0`** | `0.00047` | `0 (A)` | `0.988` | **`106,555×`** | **`0.4947`** | **`0.4947`** | **`0.4947`** |
| 16 | `G4_3Gate_BalMean_Cond (30)` | `9` | `0.00000` | `0 (A)` | `0.623` | **`1,361,853×`** | **`0.2500`** | **`0.2500`** | **`0.2500`** |
| 16 | **`G5_Staircase_SlabUnion (30)`** | **`0`** | **`0.01210`** | **`0 (A)`** | **`0.516`** | **`252,160×`** | **`0.2586`** | **`0.2586`** | **`0.2576`** |
| 16 | `G6_Perturbed_FullRank_Tel (19)` | **`0`** | `0.00049` | `19 (B)` | `0.990` | **`3,508,447×`** | **`0.3190`** | **`0.3190`** | **`0.3123`** |

---

## 2. Experiment 2 Telemetry — Polytope Cell Wall, Anti-Concentration Scaling, Asymptotics, & Gadget SVD (`0.43 s`)

### 2.1 Sign-Pattern Polytope Cell Saturation vs. Schläfli Bound (`exp2` §[2A])

| `n` ($2^n$) | $s = 0.25n$ (`log₂/n`) | $s = 0.50n$ (`log₂/n`) | $s = 0.75n$ (`log₂/n`) | $s = 1.00n$ (`% of 2^n`, `log₂/n`) | $s = 1.50n$ (`%`, `log₂/n`) | $s = 2.00n$ (`%`, `log₂/n`) |
|---|---:|---:|---:|---:|---:|---:|
| `12 (4,096)` | `8 (0.250)` | `63 (0.498)` | `379 (0.714)` | `942 (23.0%, 0.823)` | `2,609 (63.7%, 0.946)` | `3,493 (85.3%, 0.981)` |
| `14 (16,384)` | `16 (0.286)` | `128 (0.500)` | `879 (0.699)` | `2,438 (14.9%, 0.804)` | `9,912 (60.5%, 0.948)` | `13,917 (84.9%, 0.983)` |
| `16 (65,536)` | `16 (0.250)` | `256 (0.500)` | `2,329 (0.699)` | `9,945 (15.2%, 0.830)` | `37,360 (57.0%, 0.949)` | `53,045 (80.9%, 0.981)` |
| `18 (262,144)` | `16 (0.222)` | `512 (0.500)` | `8,444 (0.725)` | **`31,186 (11.9%, 0.829)`** | **`148,044 (56.5%, 0.954)`** | **`211,868 (80.8%, 0.983)`** |

### 2.2 Exact Linear-in-$(M/U)$ Anti-Concentration Breakdown (`exp2` §[2B], `n = 16, r = 10`)

| Scale $M / U$ | `Random_Muroga_Control` `Pr[near]` (`AC_viol`) | `G4_3Gate_BalMean` `Pr[near]` (`AC_viol`) | `G5_Staircase_SlabUnion` `Pr[near]` (`AC_viol`) |
|---:|---:|---:|---:|
| `10^2` | `0.00211` (`0.81×`) | `0.62305` (`139.32×`) | `0.51619` (`25.80×`) |
| `10^4` | `0.00000` (`0.00×`) | `0.62305` (`13,931.75×`) | `0.51619` (`2,579.59×`) |
| `10^6` | `0.00000` (`0.00×`) | `0.62305` (**`1,393,175.17×`**) | `0.51619` (**`257,959.46×`**) |
| `10^8` | `0.00005` (`17,685.55×`, discrete median tie) | `0.62305` (**`139,317,516.57×`**) | `0.51619` (**`25,795,945.76×`**) |

### 2.3 Servedio + Quantile-Bucket + FMM Asymptotic Crossover (`exp2` §[2C]) & Gadget Bilinear SVD (`exp2` §[2D])

| Rounding Mode (Asymptotic Ceiling) | Gate Size $s$ | $\rho(n = 10^6)$ | $n_0$ (`ADWXXZ 2024`) | $n_0$ (`2026 opt α=0.5`) | $n_0$ (`Ideal ω=2`) |
|---|---|---:|---:|---:|---:|
| `RMS` ($W_{\mathrm{rnd}} = O(s/\varepsilon)$, $s = o(n^2/\log^2 n)$) | $n^{1.00}$ | `0.3539` | **`10^6.78`** | `10^6.35` | `10^5.65` |
| `RMS` | $n^{1.25}$ | `2.4345` | `10^9.66` | `10^9.08` | `10^8.16` |
| `RMS` | $n^{1.50}$ | `16.1927` | `10^15.59` | `10^14.73` | `10^13.36` |
| `RMS` | $n^{2.00}$ | `670.4` | **`NEVER`** | **`NEVER`** | **`NEVER`** |
| `Det` ($W_{\mathrm{rnd}} = O(s^{3/2}/\varepsilon)$, $s = o(n^{4/3}/\log^{4/3} n)$) | $n^{1.00}$ | `11.1841` | **`10^14.83`** | `10^13.96` | `10^12.59` |
| `Det` | $n^{1.15}$ | `60.0262` | `10^29.50` | `10^27.93` | `10^25.46` |
| `Det` | $n^{1.25}$ | `182.5339` | `10^71.54` | `10^68.14` | `10^62.75` |
| `Det` | $n^{4/3}$ | `459.25` | **`NEVER`** | **`NEVER`** | **`NEVER`** |

- **Gadget Bilinear SVD (`n = 18, N = 512`, `r = 10` micro-gates):** `C_hard_micro_only: rk90 = 10, rk99 = 88, st = 2.06`; `G4: rk90 = 6, rk99 = 63, st = 2.33`; **`G5_Staircase_SlabUnion: rk90 = 24, rk99 = 135 (+53%), st = 2.38`**.

---

## 3. Experiment 3 Telemetry — Adaptive Min-Cut Rank Collapse & Exhaustive Global-Min-Cut Expander Wall (`10.65 s`)

### 3.1 Breaking Sketch 40's Fixed-Split `IP_{n/2}` & `MOD_3_IP` Wall (`exp3` §[3A])

| `n` (`N`) | Family (`s = n + 1`) | Fixed `cut / gf2 / rk90 (flat)` | Adaptive Fiedler+KL `cut / gf2 / exact_rk / rk90` | `rk90` Collapse |
|---|---|---:|---:|---:|
| `12 (64)` | `TC0_3_IP_linear` | `6 / 6 / 58 (1.000)` | **`0 / 0 / 1 / 1`** | **`58.0×`** |
| `12 (64)` | `TC0_3_MOD3_IP_linear` | `6 / 6 / 29 (0.000)` | **`0 / 0 / 3 / 2`** | **`14.5×`** |
| `14 (128)` | `TC0_3_IP_linear` | `7 / 7 / 116 (1.000)` | `1 / 1 / 2 / 2` | `58.0×` |
| `16 (256)` | `TC0_3_IP_linear` | `8 / 8 / 231 (1.000)` | **`0 / 0 / 1 / 1`** | **`231.0×`** |
| `16 (256)` | `TC0_3_MOD3_IP_linear` | `8 / 8 / 115 (0.000)` | **`0 / 0 / 3 / 2`** | **`57.5×`** |
| `18 (512)` | `TC0_3_IP_linear` | `9 / 9 / 461 (1.000)` | `1 / 1 / 2 / 2` | `230.5×` |
| `20 (1024)` | **`TC0_3_IP_linear`** | **`10 / 10 / 922 (1.000)`** | **`0 / 0 / 1 / 1`** | **`922.0×`** |
| `20 (1024)` | **`TC0_3_MOD3_IP_linear`** | **`10 / 10 / 447 (0.000)`** | **`0 / 0 / 3 / 2`** | **`223.5×`** |

### 3.2 `IP_{n/2}` + Random Cross-Noise Sweep (`exp3` §[3B], `n = 20`, exact Graph-Cut Spectrum Identity verified `100%`, `flat_nz = 1.0000` on every row!)

| Noise $\eta$ (`|E|`) | Fixed `cut / gf2` ($\rho_{\mathrm{fix}}$) | Adaptive `cut / gf2 / exact_rk` ($\rho_{\mathrm{adp}}$) | `< ADWXXZ (0.1607)`? |
|---|---:|---:|---|
| `0.0 (10)` | `10 / 10 (0.500)` | **`0 / 0 / 1 (0.000)`** | **YES** |
| `0.1 (12)` | `11 / 10 (0.500)` | **`0 / 0 / 1 (0.000)`** | **YES** |
| `0.2 (14)` | `11 / 10 (0.500)` | **`0 / 0 / 1 (0.000)`** | **YES** |
| `0.3 (16)` | `12 / 10 (0.500)` | **`1 / 1 / 2 (0.050)`** | **YES** |
| `0.5 (20)` | `14 / 10 (0.500)` | **`2 / 2 / 4 (0.100)`** | **YES** |
| `1.0 (30)` | `15 / 10 (0.500)` | `6 / 5 / 32 (0.250)` | **NO** |

### 3.3 Adversarial $d$-Regular Expander Wall: Exhaustive Global Optimum (`n = 16`, ALL `6,435` cuts!) & Fiedler+KL (`n = 20`) (`exp3` §[3C], ALL $\beta = 0$ Linear Layer-1 Wires!)

| `n` | Degree $d$ (`|E|`) | $\lambda_2$ | `rand_cut` | `kl_cut` (`global_opt`) | `rand_gf2` | `kl_gf2` (`global_opt`) | $\rho_{\mathrm{opt}}$ | `rk90` (`flat_nz`) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 16 | `1 (8)` | `1.00` | `4.3` | `0 (0)` | `4.3` | `0 (0/8)` | `0.0000` | `1 (1.000)` |
| 16 | `2 (16)` | `2.00` | `8.3` | `2 (2)` | `5.8` | `1 (1/8)` | `0.0625` | `2 (1.000)` |
| 16 | **`3 (24)`** | `2.54` | `14.0` | `4 (4)` | `6.8` | `4` (**`4/8`**) | **`0.2500`** | `15 (1.000)` |
| 16 | **`4 (32)`** | `2.90` | `17.8` | `8 (8)` | `7.2` | `5` (**`5/8`**) | **`0.3125`** | `29 (1.000)` |
| 16 | `5 (40)` | `3.33` | `21.0` | `12 (12)` | `7.2` | `7` (`5/8`) | `0.3125` | `29 (1.000)` |
| 16 | `6 (48)` | `3.32` | `25.8` | `16 (16)` | `7.4` | `7` (`5/8`) | `0.3125` | `29 (1.000)` |
| 16 | `8 (64)` | `3.80` | `33.9` | `24 (24)` | `7.2` | `7` (`5/8`) | `0.3125` | `29 (1.000)` |
| 20 | `2 (20)` | `2.00` | `10.4` | `2` | `6.9` | `2/10` | `0.1000` | — |
| 20 | **`3 (30)`** | `2.53` | `15.8` | `6` | `8.3` | **`5/10`** | **`0.2500`** | `29 (1.000)` |
| 20 | **`4 (40)`** | `2.92` | `21.5` | `10` | `9.1` | **`6/10`** | **`0.3000`** | `58 (1.000)` |
| 20 | **`6 (60)`** | `3.38` | `31.7` | `18` | `9.1` | **`9/10`** | **`0.4500`** | **`461 (1.000)`** |
| 20 | **`8 (80)`** | `3.96` | `42.4` | `26` | `9.2` | **`10/10`** | **`0.5000`** | **`922 (1.000)`** |

- **2-Community Modular Sparse `TC⁰_3` (`exp3` §[3D], `n = 18`):** At $\beta = 0.50$ (`s1 = 19`), Adaptive Min-Cut cuts `12 → 1`, collapsing `rk90: 9 → 3` (`3.00×`) and `rk99: 34 → 7` (`4.86×`).

---

## 4. Experiment 4 Telemetry — `n = 16..64` Sparse-Wire `TC⁰_3` Phase Transition (`5.09 s`)

### 4.1 Balanced-Layer Sparse `TC⁰_3` (`n = 64, p = 1/8`): Random vs. Adaptive Restriction (`RandG` & `RegDeg`) & Layer-1 Bucket Histogram (`exp4` §[4A])

| $\beta$ | `W` (`s1, f1`) | Cut `fix → adp` | `RandG` Collapse `rr → adp` | `RegDeg` Control `rr → adp` (`L1_surv`) | Layer-1 Bucket Histogram $n_0$ |
|---:|---|---:|---:|---:|---:|
| `0.00` | `112 (32, 2)` | `14 → 0` | `0.568 → 1.000` | `0.552 → 0.503 (4.1)` | `10^2.03` |
| `0.10` | `105 (7, 7)` | `7 → 1` | `0.772 → 1.000` | `0.760 → 1.000 (0.0)` | `10^2.38` |
| `0.20` | `144 (8, 9)` | `8 → 4` | `0.376 → 1.000` | `0.420 → 0.483 (1.7)` | `10^2.84` |
| **`0.24`** | `190 (10, 9)` | `10 → 6` | `0.200 → 1.000` | **`0.140 → 0.263 (1.8)`** | **`10^3.07`** |
| `0.25` | `180 (9, 10)` | `9 → 6` | `0.252 → 1.000` | `0.200 → 0.453 (2.0)` | `10^3.13` |
| **`0.30`** | `220 (10, 11)` | `10 → 8` | `0.076 → 1.000` | **`0.068 → 0.277 (1.6)`** | **`10^3.46`** |
| `0.40` | `351 (13, 13)` | `13 → 11` | `0.060 → 0.650` | `0.068 → 0.137 (3.0)` | `10^4.34` |
| `0.50` | `528 (16, 16)` | `16 → 15` | `0.000 → 0.223` | **`0.004 → 0.007 (5.8)`** | **`10^5.65`** |

### 4.2 Hard Large-$s_1$ Sparse `TC⁰_3` (`n = 64`, `f1 = 2` & `f1 = 3`): Adaptive Min-Cut & Vertex Separator (`exp4` §[4B])

| $f_1$ | $\beta$ | `s1` (`d_avg`) | Cut `fix → adp` (`-Δ%`) | $\rho_{\mathbb{F}_2}$ `fix → adp` | Adaptive Sep $n'/64$ (`frac`) | Turán LB / FM UB | $W_1 / (n')^2$ |
|---:|---:|---|---:|---:|---:|---:|---:|
| 2 | `0.00` | `32 (1.0)` | `18 → 0 (-100%)` | `0.203 → 0.000` | `64/64 (1.000)` | `0.500 / 1.000` | `0.016` |
| 2 | `0.20` | `37 (1.2)` | `16 → 0 (-100%)` | `0.188 → 0.000` | `64/64 (1.000)` | `0.464 / 1.000` | `0.018` |
| 2 | `0.25` | `46 (1.4)` | `20 → 0 (-100%)` | `0.172 → 0.000` | **`64/64 (1.000)`** | `0.410 / 1.000` | **`0.022`** |
| 2 | `0.30` | `56 (1.8)` | `20 → 6 (-70.0%)` | `0.188 → 0.094` | **`60/64 (0.938)`** | `0.364 / 1.000` | **`0.031`** |
| 2 | `0.40` | `84 (2.6)` | `49 → 12 (-75.5%)` | `0.406 → 0.141` | `56/64 (0.875)` | `0.276 / 0.965` | `0.054` |
| 2 | `0.50` | `128 (4.0)` | `60 → 26 (-56.7%)` | `0.375 → 0.266` | `50/64 (0.781)` | `0.200 / 0.879` | `0.102` |
| 3 | `0.25` | `30 (1.4)` | `23 → 3 (-87.0%)` | — | `58/64 (0.906)` | `0.262 / 1.000` | `0.027` |
| 3 | `0.30` | `37 (1.7)` | `27 → 9 (-66.7%)` | — | `58/64 (0.906)` | `0.224 / 0.982` | `0.033` |
| 3 | `0.40` | `56 (2.6)` | `43 → 18 (-58.1%)` | — | `48/64 (0.750)` | `0.160 / 0.896` | `0.073` |
| 3 | `0.50` | `85 (4.0)` | `64 → 34 (-46.9%)` | — | `42/64 (0.656)` | `0.111 / 0.776` | `0.145` |

### 4.3 High-Scale Adversarial $d$-Regular Expander Wall at `n = 64` (`exp4` §[4C], ALL $\beta = 0$!)

| Degree $d$ (`|E|`) | $\lambda_2$ | `cut/n`: `rand → kl` (Cheeger LB) | $\rho_{\mathbb{F}_2}$: `rand → kl` (`rk/32`) | Adaptive Sep $n'/n$ (`Turan / FM UB`) | FMM Thresholds Broken |
|---:|---:|---:|---:|---:|---|
| `2 (64)` | `2.00` | `0.498 → 0.031 (0.000)` | `0.333 → 0.0312 (2/32)` | `0.938 (0.333 / 1.000)` | None |
| `3 (96)` | `2.78` | `0.802 → 0.156 (0.054)` | `0.402 → 0.1406 (9/32)` | `0.844 (0.250 / 0.941)` | Borderline ADWXXZ (`n=32`: `0.1875` breaks!) |
| **`4 (128)`** | `3.28` | `1.004 → 0.344 (0.180)` | `0.440 →` **`0.2969 (19/32)`** | `0.719 (0.200 / 0.879)` | **ADWXXZ & $\alpha=0.5$** |
| `5 (160)` | `3.72` | `1.233 → 0.594 (0.319)` | `0.460 → 0.3438 (22/32)` | `0.656 (0.167 / 0.824)` | ADWXXZ & $\alpha=0.5$ |
| `6 (192)` | `4.18` | `1.508 → 0.688 (0.456)` | `0.474 → 0.3594 (23/32)` | `0.625 (0.143 / 0.775)` | ADWXXZ & $\alpha=0.5$ |
| `8 (256)` | `4.76` | `2.008 → 1.219 (0.810)` | `0.483 →` **`0.4375 (28/32)`** | `0.531 (0.111 / 0.693)` | Near-Full Eckart–Young |
| **`10 (320)`** | `5.38` | `2.550 → 1.531 (1.154)` | `0.492 →` **`0.4844 (31/32)`** | `0.469 (0.091 / 0.627)` | **Near-Full EY (`96.9%`)** |
| **`12 (384)`** | `5.76` | `3.073 → 2.031 (1.561)` | `0.488 →` **`0.5000 (32/32)`** | `0.406 (0.077 / 0.574)` | **100% FULL ECKART–YOUNG!** |
| `16 (512)` | `6.38` | `4.033 → 2.812 (2.406)` | `0.490 → 0.4688 (30/32)` | `0.344 (0.059 / 0.493)` | Full EY |

---

## 5. Pure-Stdlib Zero-Float Exact Certificates (`verify_exact_witnesses.py`, `8/8 PASS` in `0.074 s`)

1. **Check `#1` (Exact Servedio Critical Index & Tail Decay):** At $\tau = 1/4$, certifies $k^* = 4$ (mixed) and $k^* = 16$ (geometric) with exact rational inductive shrinkage $\sigma_{i+1}^2 / \sigma_i^2 < 15/16$ and $\sigma_k^2 / \sigma_0^2 < (15/16)^k$.
2. **Check `#2` (Exact Deterministic 2D-Fenwick Covariance):** At `n = 10`, `s = 6` Muroga LTFs (`36`-bit weights $> 2^{35}$), certifies **`0` exact integer discrepancy** on all `6` 1D counts (`[537, 523, 519, 512, 505, 501]`) and all `36` pairwise joint counts vs. brute force.
3. **Check `#3` (Exact Complement Masker + Rational $\Sigma$-Nullspace Peeling Rescue):** At `n = 10, s = 12, M = 10^9`, certifies $k^*(3/10) = 0$, naive rounding error **`247/512` (`48.2%`)**, and exact rational $\Sigma$-nullspace projection annihilates $M = 10^9$ down to `peeled_max_weight = 16` with **`0` exact discrepancies** across all `1,024` inputs!
4. **Check `#4` (Exact 3-Gate Balanced-Mean Conditional Canceller Barrier):** At `n = 10, s = 18` pure single bottom LTFs (every gate verified individually!), certifies $k^*(1/3) = 0$, exact `Cov(S_macro, x_0) = 0`, exact `w_macro ⊥ ker(Σ)` (`null_dim = 5`), `p_hard(x_0 = 0) = 247/512`, and rounding catastrophe **`247/1024` (down)** / **`425/1024` (up)**!
5. **Check `#5` (Exact Staircase-Sawtooth Slab-Union Unpeelable Barrier):** At `n = 10, s = 15` (`10` parallel staircase gates + `5` micro-gates), certifies $k^*(1/3) = 0$, exact $\mathbb{Q}$-Gaussian-elimination **`rank(Σ) = 15 = s` (`null_dim = 0` — STRICTLY FULL RANK!)**, exact `5`-slab cancellation prob **`131/256` (`51.2%`)**, and rounding catastrophe **`31/128` (down)** / **`69/256` (up)**!
6. **Check `#6` (Exact Adaptive `IP`/`MOD_3_IP` Collapse + Graph-Cut $\mathbb{F}_2$-Rank Spectrum Identity):**
   - At `n = 8` (`N = 16`): certifies fixed `IP_4` satisfies $H_{16} H_{16}^\top = 16 I_{16}$ (rank `16`), adaptive paired split collapses `IP_4` to **EXACT RANK `1`** ($u v^\top$, `0` error on all `256` entries) and `MOD_3_IP` to **EXACT RANK `3`** (`0` error)!
   - At `n = 10` (`N = 32`), explicit $5 \times 5$ cut matrix $B_{AB}$ of exact $\mathbb{F}_2$-rank `4`: verifies exact integer Gram identity $(K K^\top)[x_A, y_A] = 32 \cdot \mathbf{1}[(x_A \oplus y_A)^\top B_{AB} = 0]$ and exact traces $\mathrm{tr}(K K^\top) = 1,024$, $\mathrm{tr}((K K^\top)^2) = 65,536$, certifying `16` nonzero eigenvalues all equal to `64`!
7. **Check `#7` (Exact Exhaustive Global-Min-Cut Expander Wall at `n = 12`):** On an explicit simple 5-regular expander (`30` edges, $\lambda_2 = 2.691$, `60` Layer-1 wires), exhaustively checks **ALL `462` balanced $(6, 6)$ cuts** in pure integer bitmasks: certifies **`global_min_cut_edges = 10`**, **`global_min_gf2_rank = 4`**, **`global_min_rho = 1/3`** (`> 1/4 > 0.1607`) on EVERY single balanced cut!
8. **Check `#8` (Exact Rational Phase Diagram & Hygiene):** Certifies $\frac{1}{3} > \frac{1,000,000}{4,173,281} > \frac{1}{5}$ (`gap > 9/100`), `results.json = 137,040 B = 133.83 KB < 500 KB`, all 4 experiment keys present.

---

## 6. Wave 34B Lean 4 Formalization Blueprint (Zero `sorry`, Pure Algebra)

1. **`RhoFloor/GraphCutBilinearSpectrumFloor.lean` (~220 LOC, Highest ROI):**
   - Define `graphQuadParity (E : Finset (Fin n × Fin n)) (x : Fin n → Bool) : Bool` and `cutBiadj (E) (A : Finset (Fin n)) : Matrix (Fin m) (Fin m) (ZMod 2)`.
   - Prove the **Diagonal-Phase Singular-Value Equivalence** (`graphQuadParity_eq_local_xor_cut`) and the **Exact Integer Gram Identity** (`cutCharMatrix_mul_transpose`: $(K_{A,B} K_{A,B}^\top)_{x, y} = 2^m \cdot \mathbf{1}[(x \oplus y)^\top B_{AB} = 0]$) in 15 lines of `ZMod 2` character orthogonality!
   - Deduce BOTH:
     - **`ip_adaptive_paired_rank_one`:** Across the paired split, `IP_{n/2}` factors as a rank-`1` outer product (and `MOD_3_IP` as rank-`3`), breaking Sketch 40's fixed-split wall;
     - **`graphCut_eckartYoung_rank_ge_two_pow_gf2Rank`:** Via elementary projection onto $\ker(A^\top) \cap \mathrm{im}(K_{A,B})$ (zero spectral theorem needed!), EVERY rank-$R$ approximation $A$ obeys $\frac{1}{2^n}\|M_{A,B} - A\|_F^2 \ge 1 - \frac{R}{2^{r_{\mathbb{F}_2}(A, B)}}$!
     - **`explicit_n12_d5_global_mincut_gf2_ge_four`:** Decide by `native_decide` / `decide` over the `462` balanced cuts of our Check `#7` 30-edge expander that $\forall (A, B),\; r_{\mathbb{F}_2}(A, B) \ge 4$!
2. **`RhoFloor/CorrelatedCancellationThrFenceFloor.lean` (~200 LOC):**
   - Formalize `servedioCriticalIndex` and prove `servedio_tail_decay_le` ($\sigma_k^2 \le (1 - \tau^2)^k \sigma_0^2$ by simple induction).
   - Formalize `threeGateBalMeanCircuit` (`G4`) and `staircaseSlabUnionCircuit` (`G5`) as concrete `Depth2ThrCircuit`s (anchored to `MurogaThrThrFloor.lean`), proving:
     - `threeGate_regular_kStar_zero`, `threeGate_cov_Smacro_x0_eq_zero`, `threeGate_wMacro_perp_kerSigma`, and `threeGate_round_capp_err_ge_quarter`;
     - `staircase_sigma_full_rank` (invertibility of the Brownian-bridge covariance matrix of nested thresholds!) and `staircase_round_capp_err_ge_fifth`!
3. **`RhoFloor/VertexSeparatorTC03CollapseFloor.lean` (~180 LOC):**
   - Formalize **Layer-1 Quantile-Bucket Tuple Histogram** (extending `QuantileBucketDyadicGamma2Floor` to arbitrary-depth top circuits above $s_1$ bottom LTFs, yielding exact tuple-count bound $B^{s_1}$).
   - Formalize **Turán Independent-Set / Balanced Vertex-Separator Collapse**: if $S$ separates $[n] \setminus S = A \sqcup B$ with zero crossing Layer-1 hyperedges, then every restricted Layer-2 gate $v_k|_{x_S}$ is an exact separable LTF in $(x_A, x_B)$, reducing `TC⁰_3|_{x_S}` to `MAJ_{s_2} ∘ SeparableLTF` on $n' = 2|A|$ variables, and prove the exact rational inequality $\frac{1}{3} > \left(\frac{100}{161}\right)^3 > \frac{1}{5}$!
