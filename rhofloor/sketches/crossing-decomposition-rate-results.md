# Wave 39A (Sketch 59) — Verbatim Telemetry, Zero-Gap Proofs, Exact Witnesses, & Lean 4 Audit Log

> **Companion Executive Synthesis:** [`59-crossing-decomposition-rate-floor.md`](59-crossing-decomposition-rate-floor.md)
> **Native Linux 0-`sorry` Lean 4 Module:** [`RhoFloor/CrossingDecompositionRateFloor.lean`](../RhoFloor/CrossingDecompositionRateFloor.lean) (`1,780` lines, `0` errors, `0` warnings, `0` banned tokens, `26 / 26` headline theorems strictly within `[propext, Classical.choice, Quot.sound]`)
> **Reproducible Scripts & Compact Data:** [`colab-crossing-decomposition-rate/run_experiments.py`](colab-crossing-decomposition-rate/run_experiments.py), [`colab-crossing-decomposition-rate/verify_exact_witnesses.py`](colab-crossing-decomposition-rate/verify_exact_witnesses.py), [`colab-crossing-decomposition-rate/results.json`](colab-crossing-decomposition-rate/results.json) (`35,826 B = 34.99 KB < 500 KB`)

---

## 1. Verbatim Pure-Stdlib Zero-Float Exact Verifier Output (`8 / 8 PASS`)

Command: `python3 sketches/colab-crossing-decomposition-rate/verify_exact_witnesses.py`

```text
=== Wave 39A Pure-Stdlib Zero-Float Exact Verifier (8 / 8 Checks) ===
  [1/8] #1 Majorana d=1 Crossing (Z & F_2): PASS (Majorana d=1 exact Z & F_2 crossing verified E=1,4,8,9) (0.451s)
  [2/8] #2 Charged-Fermion Q=0 d=1 & Lucas Mod-2: PASS (Charged-Fermion Q=0 dim==p(h) for h=1..8; exact d=1 crossing & F_2 Lucas drop 16->4, 81->36) (0.275s)
  [3/8] #3 Small-N HWY Width Witnesses: PASS (P_{F_2}(2)=2, P_{F_2}(3)=4, P_{F_2}(4)<=7<8; universal fiber bound verified) (0.000s)
  [4/8] #4 1-Bit (1,1) Nilpotent Classification: PASS (|PGL_2(F_p)| = 6, 24, 120; M^2 == -2M on 100%; nilpotent iff char=2) (0.314s)
  [5/8] #5 Char-3 Octonion N=7 7-Jordan-Block: PASS (R_8^2=8R_8; R_7 mod 3 has rk=8, rk(R^2)=1, 7 Jordan blocks, R^2(R-I)=0, rho < 0.904) (0.016s)
  [6/8] #6 Frobenius Cancellation Energy Floor: PASS (Pure-integer Frobenius cancellation energy floor P^2*M*E_tot^2 >= N^8 verified lam=1..10) (0.000s)
  [7/8] #7 Pure-Integer Rate Chain & Crossovers: PASS (Pure-integer rate chain + exact crossovers lam=23 vs SWAP_Z, lam=50 vs SWAP_F2) (0.172s)
  [8/8] #8 Rational-Locality Window Obstruction: PASS (Order-d window non-emptiness verified; lacunary k^2 gap=56 refutes rational locality) (0.000s)
  [JSON] results.json verified: 35826 bytes (34.99 KB < 500 KB)
ALL 8/8 EXACT ZERO-FLOAT CHECKS PASSED in 1.227s!
```

---

## 2. Verbatim Experiment Telemetry (`run_experiments.py` — `27.20 s`, `34.99 KB`)

### 2.1 Exp 1A — Exact $d = 1$ Majorana Neutral Free-Fermion Crossing Over $\mathbb{Z}$ and $\mathbb{F}_2$

| Doubled Weight $E$ | $N = q_{\mathrm{odd}}(E)$ | Pieces $2E+1$ | Scaling $d$ | Pairing $a_\mu[-E]b_\nu = [\mu=\nu]$ | Super-Comm $Q_s^{\mathrm{col}} = (-1)^E Q_s^{\mathrm{row}}$ | Exact $\sum Q_s = X_N$ | $N^4$ | $\max(r c)_{\mathbb{Q}}$ | $\max(r c)_{\mathbb{F}_2}$ | Frobenius Energy Ratio $E_{\mathrm{Frob}}$ |
|---:|---:|---:|---:|---|---|---|---:|---:|---:|---:|
| `1` | `1` | `3` | **`1`** | `True` | `True` | `True` | `1` | `1` | `1` | `3.0` |
| `4` | `1` | `9` | **`1`** | `True` | `True` | `True` | `1` | `1` | `1` | `10,899.0` |
| `8` | `2` | `17` | **`1`** | `True` | `True` | `True` | `16` | `16` | **`4`** | `9.36 × 10⁸` |
| `9` | `2` | `19` | **`1`** | `True` | `True` | `True` | `16` | `16` | **`9`** | `2.93 × 10¹⁰` |
| `12` | `3` | `25` | **`1`** | `True` | `True` | `True` | `81` | `81` | **`36`** | `5.90 × 10¹⁴` |

### 2.2 Exp 1B — Exact $d = 1$ Charged Free-Fermion ($bc$-System, $Q = 0$, $\dim = p(h)$) Over $\mathbb{Z}$, $\mathbb{F}_2$, $\mathbb{F}_3$

| Weight $h$ | $N = p(h)$ | Pieces $4h+1$ | Our $d$ | Anthropic Boson $d = h!$ | Anthropic Dies Mod 2? | Pairing / Comm / Exact $d=1$ | $N^4$ | $\max(rc)_{\mathbb{Q}}$ | $\max(rc)_{\mathbb{F}_2}$ | $\max(rc)_{\mathbb{F}_3}$ | Zero Pieces Mod 2 |
|---:|---:|---:|---:|---:|---|---|---:|---:|---:|---:|---:|
| `1` | `1` | `5` | **`1`** | `1` | `False` | `True / True / True` | `1` | `1` | `1` | `1` | `2` |
| `2` | `2` | `9` | **`1`** | `2` | **`True`** | `True / True / True` | `16` | `16` | **`4`** ($\rho = 1/2$!) | `8` | `0` |
| `3` | `3` | `13` | **`1`** | `6` | **`True`** | `True / True / True` | `81` | `81` | **`36`** (`-55.6%`) | `56` | `2` (`s = ±5`) |
| `4` | `5` | `17` | **`1`** | `24` | **`True`** | `True / True / True` | `625` | `625` | **`285`** (`-54.4%`) | `380` | `0` |

### 2.3 Exp 2 — Complete 6-Family Finite-$\lambda$ Scorecard ($\lambda = 4 \dots 80$) & Exact Crossovers

| $\lambda$ | `SWAP_Z` $\rho$ | `SWAP_F2` $\rho$ | `ChF_Q0` / Boson $\rho$ (`|I|`, HWY exp) | `Majorana d=1` $\rho$ (`|I|`) | `4-Sp ChF d=1` $\rho$ (`|I|`, HWY exp) |
|---:|---:|---:|---|---|---|
| `4` | `0.7583` | **`0.6904`** | `1.2297` (`33`, `3.127`) | `1.2526` (`57`) | `1.2439` (`13`, `2.795`) |
| `8` | `0.8040` | **`0.7281`** | `1.0010` (`69`, `2.402`) | `1.0479` (`129`) | `1.0122` (`25`, `2.227`) |
| `12` | `0.8250` | **`0.7461`** | `0.9253` (`117`, `2.149`) | `0.9558` (`219`) | `0.8839` (`37`, `1.924`) |
| `16` | `0.8374` | **`0.7569`** | `0.8881` (`177`, `2.019`) | `0.9085` (`331`) | `0.8801` (`57`, `1.895`) |
| `20` | `0.8457` | **`0.7643`** | `0.8583` (`245`, `1.922`) | `0.8754` (`461`) | `0.8516` (`77`, `1.821`) |
| `24` | `0.8517` | **`0.7697`** | `0.8405` (`325`, `1.861`) | `0.8541` (`613`) | `0.8185` (`97`, `1.742`) |
| `30` | `0.8582` | **`0.7756`** | `0.8223` (`465`, `1.797`) | `0.8319` (`879`) | `0.8067` (`137`, `1.705`) |
| `36` | `0.8629` | **`0.7798`** | `0.8072` (`625`, `1.747`) | `0.8159` (`1189`) | `0.7927` (`181`, `1.667`) |
| `44` | `0.8675` | **`0.7840`** | `0.7929` (`873`, `1.700`) | `0.8007` (`1671`) | `0.7878` (`253`, `1.648`) |
| `48` | `0.8692` | `0.7857` | `0.7879` (`1013`, `1.683`) | — | **`0.7793`** (`289`, `1.627`) |
| `60` | `0.8734` | `0.7895` | `0.7754` (`1489`, `1.641`) | — | **`0.7714`** (`421`, **`1.602 < 1.62`**!) |
| `80` | `0.8779` | `0.7937` | `0.7628` (`2481`, **`1.598 < 1.62`**!) | — | **`0.7605`** (`689`, **`1.570 < 1.62`**!) |

Exact integer crossovers certified in Check `#7`:
- `ChF_Q0` overtakes `SWAP_Z`: **$\lambda = 23$**
- `ChF_Q0` overtakes `SWAP_F2`: **$\lambda = 50$**
- `ChF_Q0` HWY width $P_K(N)$ overtakes Hrubeš's $N^{1.62}$: **$\lambda = 69$** (`4-Sp ChF` already `< 1.62` by $\lambda = 60$: `1.6016`!)

### 2.4 Exp 3 — 1-Bit `(1, 1)` Classification, Multi-Bit Single-Step Nilpotent $\mathbb{F}_2$, & Small-$N$ HWY Widths

- **1-Bit `(rk_col(A)=1, rk_row(B)=1)` Classification (`p = 2, 3, 5`):**
  - $\mathbb{F}_2$: $|PGL_2(\mathbb{F}_2)| = 6$ solutions, **`6 / 6` nilpotent** (`(A^{-1} B)^2 = -2(A^{-1} B) = 0`)
  - $\mathbb{F}_3$: $|PGL_2(\mathbb{F}_3)| = 24$ solutions, **`0 / 24` nilpotent** (`(A^{-1} B)^2 = A^{-1} B ≠ 0`)
  - $\mathbb{F}_5$: $|PGL_2(\mathbb{F}_5)| = 120$ solutions, **`0 / 120` nilpotent** (`(A^{-1} B)^2 = 3(A^{-1} B) ≠ 0`)
- **Multi-Bit Single-Step Nilpotent `(I_col + T D_N)^{⊗ t}` Over $\mathbb{F}_2$:**
  - `b = 1 (N = 2)`: `rk_row(D) = 1`, `rk_col(I) = 1`, `width = 2`, **`ρ = 0.811278`**, **`α' = 0.301732`** (`i/t = 0.50`)
  - `b = 2 (N = 4)`: `rk_row(D) = 6`, `rk_col(I) = 1`, **`width = 7 < 8`**, `ρ = 0.883862`, `α' = 0.178107` (`i/t = 0.78`)
  - `b = 3 (N = 8)`: `rk_row(D) = 28`, `rk_col(I) = 1`, `width = 29`, `ρ = 0.916905`, `α' = 0.125156` (`i/t = 0.91`)
  - `b = 4 (N = 16)`: `rk_row(D) = 120`, `rk_col(I) = 1`, `width = 121`, `ρ = 0.936484`, `α' = 0.094673` (`i/t = 0.96`)
  - `b = 5 (N = 32)`: `rk_row(D) = 496`, `rk_col(I) = 1`, `width = 497`, `ρ = 0.949174`, `α' = 0.075255` (`i/t = 0.99`)
  - `b = 6 (N = 64)`: `rk_row(D) = 2016`, `rk_col(I) = 1`, `width = 2017`, `ρ = 0.957744`, `α' = 0.062289` (`i/t = 0.99`)

### 2.5 Exp 4 — Characteristic-3 Restricted Octonion `N = 7` 7-Jordan-Block Collapse & $M$-Species Half-Filling

| Restricted $N$ | Prime $p$ | $\mathbb{Q}$-Spectrum of $R_N$ | $\operatorname{rank}_{\mathbb{F}_p}(R_N)$ | $\operatorname{rank}_{\mathbb{F}_p}(R_N^2)$ | $\operatorname{rank}_{\mathbb{F}_p}(R_N^3)$ | $\lambda=0$ Jordan Blocks $\ge 2$ |
|---:|---:|---|---:|---:|---:|---:|
| `3` | `3` | `{0:5, 2:3, 3:1}` | `4` | `3` | `3` | `1` |
| `5` | `5` | `{0:17, 2:4, 4:3, 5:1}` | `8` | `7` | `7` | `1` |
| `6` | `3` | `{0:28, 4:6, 6:2}` | `8` | `6` | `6` | `2` |
| **`7`** | **`3`** | **`{0:41, 6:7, 7:1}`** | **`8`** | **`1`** | **`1`** | **`7` (`R_7^2(R_7 - I) = 0 mod 3`!)** |
| `7` | `7` | `{0:41, 6:7, 7:1}` | `8` | `7` | `7` | `1` |
| `8` | `3, 5, 7` | `{0:56, 8:8}` | `8` | `8` | `8` | `0` |

- **$N = 7, \mathbb{F}_3$ Exact Jordan Rate:** Block decomposition `34·[1] + 1·[1+T] + 7·J_2` (`34 + 1 + 14 = 49`); exact saddle-point rate **$\rho_{\mathbb{F}_3}(R_7) = 0.903886$** ($\alpha' = 0.145787$, `+25.0%` over $\rho_{\mathbb{Q}}(R_7) = 0.922359, \alpha' = 0.11660$!); exact rational Chernoff upper bound at $u = 5$: base $377^2/125 = 142129/125 < 1138 \implies \rho < 0.90397 < 181/200 = 0.905 < 11/12$!
- **Mirage Catch:** Assuming diagonalizable mod-3 reduction (`c0 = 48, cb = 1`) yielded the false mirage `0.675455`, immediately refuted by our universal width bound $P_{\mathbb{F}_3}(7) \ge 7 \implies \operatorname{rank}_{\mathbb{F}_3}(R_7) \ge 4$ (actual rank is `8` due to the 7 isotropic nilpotent Jordan blocks!).
- **$M$-Species Charged Fermion Half-Filling Saddle-Point ($\alpha = h/M$):** `α = 0.05 → 0.9308`, `0.10 → 0.9121`, `0.20 → 0.8825`, `0.30 → 0.8615`, `0.40 → 0.8497`, **`0.50 → 0.8458`** (strictly worse than fixed-$M$ high-temperature $1/\sqrt{2} = 0.7071$).

### 2.6 Exp 5 & Exp 6 — Frobenius Cancellation Energy (`SWAP_Z`) & Ising $d = 4$ Crossover Scaling

| $\lambda$ | $P$ | $M = \max(rc)$ | $\sum \|A_i\|_F^2$ | $\|X_N\|_F^2$ | Actual $E$ | Lower Bound $E_{\mathrm{lb}} = \frac{N^2}{P\sqrt{M}}$ | Margin $E / E_{\mathrm{lb}}$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| `1` | `2` | `4` | `8` | `4` | `2.00` | `1.0000` | `2.00×` |
| `4` | `5` | `4,489` | `7,264` | `256` | `28.38` | `0.7642` | `37.13×` |
| `8` | `9` | `55,636,681` | `105,334,272` | `65,536` | `1,607.27` | `0.9762` | `1,646.39×` |
| `10` | `11` | `6,711,214,084` | `13,551,235,072` | `1,048,576` | `12,923.46` | `1.1636` | `11,106.37×` |

| Contraction Engine | $\rho$ | $\alpha'$ | Min Depth $\ell$ ($0.85\rho^\ell < 1/4$) | $\log_2 K_\ell$ | Ising $d=4$ Crossover $\log_{10} n_0$ |
|---|---:|---:|---:|---:|---:|
| Hypothetical Floor $\rho = 1/2$ | `0.500000` | `1.00000` | `2` | `186` | `503.92` |
| **`ChF_Q0 (d=1)` / Boson Fock** | **`0.707107`** | **`0.50000`** | **`4`** | **`894`** | **`2,422.09`** |
| `SWAP_F2` Jordan (Wave 38C) | `0.811278` | `0.30173` | `6` | `3,762` | `10,192.27` |
| `SWAP_Z` (`I - 2·singlet`) | `0.896241` | `0.15804` | `12` | `245,646` | `665,521.33` |
| `Octonion_8` (tight) | `0.900613` | `0.15102` | `12` | `245,646` | `665,521.33` |
| Char-3 `Octonion_7` (7-Jordan) | `0.903886` | `0.14579` | `13` | `491,400` | `1,331,335.26` |

---

## 3. Verbatim Native Linux Lean 4 Build, Banned-Token, & `#print axioms` Audit

### 3.1 Build & Banned-Token Audit
Command:
```bash
LEAN_NUM_THREADS=2 taskset -c 0-3 lake build RhoFloor.CrossingDecompositionRateFloor && \
wc -l RhoFloor/CrossingDecompositionRateFloor.lean && \
(grep -nE "\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern)\b" RhoFloor/CrossingDecompositionRateFloor.lean || echo "BANNED_TOKEN_AUDIT: 0 matches!")
```
Verbatim Output:
```text
Build completed successfully (6660 jobs).
1780 RhoFloor/CrossingDecompositionRateFloor.lean
BANNED_TOKEN_AUDIT: 0 matches!
```
*(0 errors, 0 warnings, 0 banned tokens across all 1,780 lines; built natively on Linux `Lean 4.36.0` in `4 s`.)*

### 3.2 Verbatim `#print axioms` Audit Across All 26 Headline Theorems
```text
'RhoFloor.CrossingDecompositionRateFloor.hasFactorRank_identity_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.CrossingDecompositionRateFloor.crossing_hwy_width_lower_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.CrossingDecompositionRateFloor.crossing_decomp_split_to_hwy_width' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.CrossingDecompositionRateFloor.crossing_decomp_rank_product_lower_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.CrossingDecompositionRateFloor.crossing_decomp_rate_floor_half' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.CrossingDecompositionRateFloor.swap_sub_kron_rank_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.CrossingDecompositionRateFloor.crossing_width_exact_N3_gt_3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.CrossingDecompositionRateFloor.perm_trace_sq_le_rank_mul_frob' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.CrossingDecompositionRateFloor.frobInner_crossing_sq_le_row_col' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.CrossingDecompositionRateFloor.crossing_frobenius_cancellation_energy_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.CrossingDecompositionRateFloor.crossing_orthogonal_wall_rho_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.CrossingDecompositionRateFloor.crossing_nonnegative_wall_rho_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.CrossingDecompositionRateFloor.grid_logK_closed_form' depends on axioms: [propext, Quot.sound]
'RhoFloor.CrossingDecompositionRateFloor.grid_recursion_rate_law' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.CrossingDecompositionRateFloor.grid_beating_half_iff_rho_lt_inv_sqrt2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.CrossingDecompositionRateFloor.d_dim_grid_fock_scale_invariance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.CrossingDecompositionRateFloor.finite_mode_locality_impossibility' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.CrossingDecompositionRateFloor.rational_locality_window_nonempty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.CrossingDecompositionRateFloor.rational_locality_mode_density_lower_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.CrossingDecompositionRateFloor.strict_partition_sqrt_entropy_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.CrossingDecompositionRateFloor.free_fermion_unimodular_vandermonde' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.CrossingDecompositionRateFloor.anthropic_boson_vanishes_mod_p' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.CrossingDecompositionRateFloor.swap_1bit_nilpotent_iff_char2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.CrossingDecompositionRateFloor.octonion_N7_char3_chernoff_rate_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.CrossingDecompositionRateFloor.crossing_rate_complete_hierarchy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.CrossingDecompositionRateFloor.wave39a_crossing_decomposition_rate_floor_master' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
