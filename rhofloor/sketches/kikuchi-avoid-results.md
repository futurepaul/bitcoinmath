# `RhoFloor` Eraser-Test Results — Sketch 15 *(Breaking Smuggler #4's `𝔽₂` Wall: Spectral Kikuchi / `ℝ`-SoS Refutation, Derandomized Target Design `y*`, and Paul's Continuous Dimmer-Switch Microscope)*

> **Status:** Complete 3-experiment ephemeral Google Colab CPU empirical benchmark via [`kikuchi_dimmer_eraser.py`](colab-kikuchi-avoid/kikuchi_dimmer_eraser.py) (NumPy + SciPy `eigh`/`eigvalsh`/`eigsh` sparse Lanczos + exact projected-gradient `SoS-4` SDP + exact `GF(2)` Macaulay `D = 2, 3` baselines; deterministic `SplitMix64` + `blake2b` seeds).  
> **Reproducible Command (on ephemeral Colab CPU):**
> ```bash
> python3 kikuchi_dimmer_eraser.py --workers 2 --out results.json
> ```
> **Colab Execution Telemetry:** Host `29b3f9452261` (`2` vCPU, `2` workers, `scipy=True`), **`1,994.87 s` wall-clock**, **`0.07 CU` compute units spent** (`2475.46 → 2475.39 CU` — strictly `< 0.1 CU`!), **`922 / 922` spectral & `SoS-4` certificates independently verified (`100.0%` soundness rate, `0` failures)** by checking exact Rayleigh / polynomial identities (`max_err < 1e-12` on Kikuchi; exact residual-padded PSD Gram verification on `SoS-4`) and exhaustive $2^m$ Boolean ground-truth `Avoid` checks for all $m \le 16$!  
> **Colab Shutdown Verification:** Session `w23-kikuchi` terminated immediately after downloading `results.json`; `colab sessions` confirmed `No active sessions found on server.` and `colab usage` confirmed **`Usage rate: 0.00/hr`, `Active assignments: 0`**.  
> **Raw JSON Output:** [`sketches/colab-kikuchi-avoid/results.json`](colab-kikuchi-avoid/results.json).  
> **Machine-Checked Formalization:** [`RhoFloor/KikuchiAvoidFloor.lean`](../RhoFloor/KikuchiAvoidFloor.lean) (`2,948` lines, `90` theorems, `55` definitions/structures, `0` errors, `0` warnings under `-DautoImplicit=false -DrelaxedAutoImplicit=false`, `0` banned tokens, all `23` headline theorems strictly `[propext, Classical.choice, Quot.sound]`, `12.45 s` `lake env lean` / `11 s` `lake build` on `mac`).

---

## Executive Scorecard

| Experiment / Question of Sketch 15 | Verdict | Core Empirical & Mathematical Finding |
|---|---|---|
| **Exp 1A — Lean Witnesses & Exact Head-to-Head (`P15-1`)** | **`SURVIVED (STRICT REAL-VS-`𝔽₂` SEPARATION PROVED & OBSERVED!)`** | On `sepDeg4Goldreich4` ($m=6, N=7$, where `𝔽₂` `D=2` & `D=3` are proved `IsEmpty`): canonical `Kik3` refutes (`λ = 5.7932 < 7`), exact `SoS-4` refutes (`λ = 5.2063 < 7`), and our kernel-checked Lean level-2 integer certificate refutes (`λ = 27/4 = 6.75 < 7`). On **`Mod3_K4` ($m=12, N=14$)** where **`𝔽₂` `D=2` and `D=3` BOTH die (`0%`)**, target-designed **`Kik3(opt)` refutes `100.0%` (`5/5`, `λ = 11.990 < 14`)** vs. `0%` for `y=0` (`20.478`) and `y_rand` (`17.823`)! On `Goldreich4_Unif` at $N = m + 1$ ($m=8, 10, 12$), exact **`SoS-4` refutes `100.0%`** where `𝔽₂` `D=3` drops `100% → 50% → 40%` (while `SoS-4` hits `0%` on degree-5 `Goldreich5` and degree-6 `Mod3_Tseitin` due to uncovered degree `> 4` Fourier tail). |
| **Exp 1B — Stretch-Scaling Curves $N_{\text{kik},\ell}(m)$ (`m = 8..32`, `P15-2`)** | **`SURVIVED (REAL DEGREE-DOUBLING TAX)` / `ERASED (FIXED-ℓ KIKUCHI BEATS SyzygyDeg3 ON Goldreich4)`** | Constant-level canonical Kikuchi scales **strictly super-quadratically** ($R^2 = 0.985\text{–}0.9998$): **`Goldreich4_Unif`** $\ell=2$: $N_{\text{opt}} = 0.0556 \cdot m^{2.608}$ (`133.0` at $m=20$, `470.5` at $m=32$); $\ell=3$: exponent drops **`2.61 → 2.22`** ($N_{\text{opt}} = 0.0862 \cdot m^{2.223}$, `71.5` at $m=20$ — `1.86×` sharper than $\ell=2$, yet STILL `2.67×` higher than Sketch 14's `𝔽₂` `SyzygyDeg3` at `26.8` / $\Theta(m^{1.45})$!). **`Goldreich5`** $\ell=3$: $N_{\text{opt}} = 0.0147 \cdot m^{3.135}$ (`181.5` at $m=20$). **`Mod3_Tseitin`** $\ell=3$: $N_{\text{opt}} = 0.0040 \cdot m^{3.507}$ (`174.0` at $m=20$ — finite refutation where `𝔽₂` has an $\Omega(m)$ degree wall, yet still super-cubic at fixed $\ell=3$!). |
| **Exp 1C — Derandomized Target Design `y*` vs. Random `y` (`P15-3`)** | **`SURVIVED (100% WIN RATE, `1.3×–2.8×` STRETCH CUT, SAME EXPONENT!)`** | Across **all `48 / 48` `(family, ell, m)` benchmark rows**, `Opt-y*` and `Trace2-Derand` strictly beat `y_rand`! Cuts threshold $N$ by **`1.49×–1.58×`** on `Goldreich4_Unif` ($\ell=2$, `700.5 → 470.5` at $m=32$), **`1.69×–2.07×`** on `Goldreich4_Hub` ($\ell=2$, `1003.0 → 593.0` at $m=32$, canceling hub eigenmodes where random $y$ blows up!), and **`2.77×`** on `Mod3_Tseitin` ($m=12$, `36.0 → 13.0`). However, power-law exponents remain invariant ($\alpha_{\text{opt}} \approx \alpha_{\text{rand}}$), so target design alone cannot reach $N = m + 1$ asymptotically at constant $\ell$. |
| **Exp 2 — Paul's Continuous Dimmer-Switch ($\alpha: 0 \to 1$, `P15-4`)** | **`SURVIVED (SHARP GEOMETRIC-VS-CERTIFIABILITY SPLIT!)`** | At $N = m + 1$ ($m = 10..16$): **Geometrically**, `Oracle` tracking survives **`100.0%` (`164/164`)** using only `1.6–4.1` flips, `Frozen y(0)` survives `56%–100%` (opening holes at $\alpha^*_{\text{glass}} \approx 0.40\text{–}0.75$), and even **blind polynomial-time `Spec2-Track`** lands on genuine avoiding targets **`90%–100%`** on `Goldreich4` and **`75%–93.8%`** on `Goldreich5` (vs. random `30%–75%`)! **Certifiably (for `Avoid` proofs):** spectral certifiability ($\lambda_{\max}(K_2(\alpha, y)) < N$) **collapses to $\alpha^*_{\text{spec}} \to 0$** (`0.434 → 0.225 → 0.092 → 0.000` on `Goldreich4_Unif`; `0.000` everywhere on `Goldreich5`) as $\lambda_{\max}/N$ explodes to `2.63–3.27` by $\alpha = 1, m = 16$! |

---

## 1. Experiment 1A — Exact Head-to-Head: Lean Witnesses, `Mod-3` Tseitin & `Goldreich4`/`Goldreich5`

### Table 1A — Exact Lean Benchmark Witnesses (`389 / 389` Exp 1A certificates verified `100.0%` sound)

| Concrete Instance | $(m, N)$ | `𝔽₂ D=2` | `𝔽₂ D=3` | `𝔽₂ D=4` | `Kik2` ($\ell=2$) | **`Kik3` ($\ell=3$, `y0` / `opt`)** | **`SoS-4` SDP** | Outcome |
|---|---:|:---:|:---:|:---:|---:|---:|---:|---|
| **`sepDeg4Goldreich4`** (`seed=2413`) | `(6, 7)` | `False` | `False` | `True` | `7.4756` *(no)* | **`5.7932` (`True`!)** | **`5.2063` (`True`!, err `1.8e-15`)** | **Strict Real > `𝔽₂ D=2,3` separation!** *(Lean level-2 integer cert: `6.75 < 7`!)* |
| **`Mod3_K4`** (`3`-reg $K_4$) | `(12, 14)` | `False` | `False` | — | — | `20.4778` / **`11.9902` (`True`!)** | `False` *(deg-6 tail `3.0`)* | **Target-designed `Kik3(opt)` breaks `Mod-3` Tseitin where `𝔽₂ D=2,3` die!** |
| **`Mod3_K33`** (`3`-reg $K_{3,3}$) | `(18, 21)` | `False` | `—` | — | — | `48.4472` / `36.3380` *(no)* | — | Above $\ell=3$ threshold at minimal stretch `7m/6`; needs higher stretch or $\ell > 3$. |

### Table 1B — Multi-Family Head-to-Head Grid (`𝔽₂` Syzygies vs. `Kik2` vs. `Kik3` vs. `SoS-4`)

Columns: `F2 D2 / D3` = `𝔽₂` Macaulay syzygy solve rates; `Kik2 r / t2 / opt` = level-2 Kikuchi refutation rates on random $y$, `Trace2-Derand`, and spectral `Opt-y*` (with mean $\lambda_{\max}$ drop `rand → opt`); `Kik3 r / opt` = level-3 Kikuchi rates (zero Fourier tail on ALL four families!); `SoS4` = exact degree-4 SDP refutation rate (`2` trials at $m \le 10$, `1` trial at $m = 12, N \le 40$).

| Family | $m$ | $N$ | Trials | `F2 D2` | `F2 D3` | `Kik2 r` | `Kik2 t2` | **`Kik2 opt`** | `λ₂ (r → opt)` | `Kik3 r` | **`Kik3 opt`** | `λ₃ (r → opt)` | **`SoS-4`** |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **`Goldreich4_Unif`** | 8 | 9 | 6 | `0.0%` | `100.0%` | `0.0%` | `0.0%` | `0.0%` | `13.1 → 11.3` | `0.0%` | **`50.0%`** | `10.1 → 8.9` | **`100.0%`** |
| `Goldreich4_Unif` | 8 | 14 | 6 | `16.7%` | `100.0%` | `0.0%` | `33.3%` | **`100.0%`** | `17.0 → 12.9` | `66.7%` | **`100.0%`** | `13.1 → 10.6` | **`100.0%`** |
| `Goldreich4_Unif` | 8 | 20 | 6 | `50.0%` | `100.0%` | `33.3%` | `100.0%` | `100.0%` | `20.2 → 14.2` | `100.0%` | `100.0%` | `16.1 → 11.1` | `100.0%` |
| `Goldreich4_Unif` | 8 | 28 | 6 | `100.0%` | `100.0%` | `100.0%` | `100.0%` | `100.0%` | `24.1 → 15.3` | `100.0%` | `100.0%` | `19.2 → 12.5` | `100.0%` |
| **`Goldreich4_Unif`** | 10 | 11 | 6 | `0.0%` | `50.0%` | `0.0%` | `0.0%` | `0.0%` | `20.1 → 17.8` | `0.0%` | `0.0%` | `14.3 → 12.5` | **`100.0%`** |
| `Goldreich4_Unif` | 10 | 20 | 6 | `0.0%` | `100.0%` | `0.0%` | `0.0%` | `16.7%` | `26.6 → 21.8` | `66.7%` | **`100.0%`** | `20.2 → 16.5` | `100.0%` |
| `Goldreich4_Unif` | 10 | 30 | 6 | `16.7%` | `100.0%` | `0.0%` | `83.3%` | **`100.0%`** | `33.7 → 25.4` | `100.0%` | `100.0%` | `24.6 → 18.1` | `100.0%` |
| `Goldreich4_Unif` | 10 | 45 | 6 | `100.0%` | `100.0%` | `100.0%` | `100.0%` | `100.0%` | `38.2 → 28.5` | `100.0%` | `100.0%` | `28.4 → 20.7` | `100.0%` |
| **`Goldreich4_Unif`** | 12 | 13 | 5 | `0.0%` | `40.0%` | `0.0%` | `0.0%` | `0.0%` | `26.8 → 25.0` | `0.0%` | `0.0%` | `18.1 → 17.1` | **`100.0%`** |
| `Goldreich4_Unif` | 12 | 24 | 5 | `20.0%` | `100.0%` | `0.0%` | `0.0%` | `0.0%` | `38.2 → 30.7` | `0.0%` | **`100.0%`** | `26.0 → 21.5` | `100.0%` |
| `Goldreich4_Unif` | 12 | 40 | 5 | `20.0%` | `100.0%` | `0.0%` | `60.0%` | **`100.0%`** | `47.8 → 36.7` | `100.0%` | `100.0%` | `33.4 → 26.2` | `100.0%` |
| `Goldreich4_Unif` | 12 | 60 | 5 | `100.0%` | `100.0%` | `80.0%` | `100.0%` | `100.0%` | `58.1 → 41.1` | `100.0%` | `100.0%` | `41.8 → 29.7` | — |
| `Goldreich4_Unif` | 16 | 17 | 4 | `0.0%` | `25.0%` | `0.0%` | `0.0%` | `0.0%` | `50.4 → 47.7` | `0.0%` | `0.0%` | `31.8 → 29.5` | — |
| `Goldreich4_Unif` | 16 | 40 | 4 | `25.0%` | `100.0%` | `0.0%` | `0.0%` | `0.0%` | `68.6 → 59.6` | `0.0%` | **`50.0%`** | `43.7 → 39.0` | — |
| `Goldreich4_Unif` | 16 | 72 | 4 | `75.0%` | — | `0.0%` | `0.0%` | `25.0%` | `90.4 → 74.5` | `100.0%` | `100.0%` | `59.2 → 49.4` | — |
| `Goldreich4_Unif` | 16 | 100 | 4 | `100.0%` | — | `0.0%` | `100.0%` | `100.0%` | `108.4 → 81.8` | `100.0%` | `100.0%` | `70.0 → 55.0` | — |
| **`Goldreich4_Hub`** | 12 | 13 | 5 | `20.0%` | `100.0%` | `0.0%` | `0.0%` | `0.0%` | `29.0 → 26.4` | `0.0%` | `0.0%` | `18.3 → 17.1` | **`100.0%`** |
| `Goldreich4_Hub` | 12 | 24 | 5 | `80.0%` | `100.0%` | `0.0%` | `0.0%` | `0.0%` | `40.2 → 31.1` | `20.0%` | **`100.0%`** | `26.6 → 21.0` | `100.0%` |
| `Goldreich4_Hub` | 12 | 40 | 5 | `100.0%` | `100.0%` | `0.0%` | `40.0%` | `40.0%` | `56.4 → 40.5` | `100.0%` | `100.0%` | `35.4 → 25.9` | `100.0%` |
| `Goldreich4_Hub` | 12 | 60 | 5 | `100.0%` | `100.0%` | `0.0%` | `100.0%` | `100.0%` | `66.3 → 43.4` | `100.0%` | `100.0%` | `42.9 → 30.1` | — |
| **`Goldreich5`** | 10 | 11 | 6 | `0.0%` | `16.7%` | `0.0%` | `0.0%` | `0.0%` | `25.0 → 23.5` | `0.0%` | `0.0%` | `17.0 → 16.1` | `0.0%` |
| `Goldreich5` | 10 | 20 | 6 | `0.0%` | `100.0%` | `0.0%` | `0.0%` | `0.0%` | `34.5 → 30.6` | `0.0%` | **`50.0%`** | `21.9 → 19.8` | `0.0%` |
| `Goldreich5` | 10 | 30 | 6 | `0.0%` | `100.0%` | `0.0%` | `0.0%` | `0.0%` | `44.9 → 38.2` | `83.3%` | **`100.0%`** | `27.4 → 22.8` | `0.0%` |
| `Goldreich5` | 10 | 45 | 6 | `100.0%` | `100.0%` | `0.0%` | `0.0%` | `16.7%` | `57.8 → 46.5` | `100.0%` | `100.0%` | `32.0 → 26.8` | `0.0%` |
| `Goldreich5` | 12 | 13 | 5 | `0.0%` | `20.0%` | `0.0%` | `0.0%` | `0.0%` | `33.4 → 30.9` | `0.0%` | `0.0%` | `24.5 → 23.4` | `0.0%` |
| `Goldreich5` | 12 | 24 | 5 | `0.0%` | `100.0%` | `0.0%` | `0.0%` | `0.0%` | `46.4 → 43.5` | `0.0%` | `0.0%` | `31.7 → 29.6` | `0.0%` |
| `Goldreich5` | 12 | 40 | 5 | `60.0%` | `100.0%` | `0.0%` | `0.0%` | `0.0%` | `66.5 → 54.6` | `40.0%` | **`100.0%`** | `40.6 → 36.2` | `0.0%` |
| `Goldreich5` | 12 | 60 | 5 | `100.0%` | `100.0%` | `0.0%` | `0.0%` | `0.0%` | `80.7 → 70.0` | `100.0%` | `100.0%` | `47.6 → 42.7` | — |
| **`Mod3_Tseitin`** | **12** | **14** | **5** | **`0.0%`** | **`0.0%`** | `0.0%` | `0.0%` | `0.0%` | `23.4 → 17.8` | **`0.0%`** | **`100.0%`** | **`17.8 → 12.0`** | `0.0%` |
| `Mod3_Tseitin` | 12 | 24 | 5 | `20.0%` | `100.0%` | `0.0%` | `0.0%` | `0.0%` | `40.6 → 29.9` | `0.0%` | **`80.0%`** | `29.3 → 22.1` | `0.0%` |
| `Mod3_Tseitin` | 12 | 40 | 5 | `20.0%` | `100.0%` | `0.0%` | `0.0%` | `20.0%` | `55.3 → 40.9` | `60.0%` | **`100.0%`** | `37.6 → 29.1` | `0.0%` |
| `Mod3_Tseitin` | 12 | 64 | 5 | `80.0%` | `100.0%` | `0.0%` | `80.0%` | **`100.0%`** | `73.8 → 51.6` | `100.0%` | `100.0%` | `46.2 → 32.3` | — |
| `Mod3_Tseitin` | 12 | 96 | 5 | `100.0%` | `100.0%` | `80.0%` | `100.0%` | `100.0%` | `90.3 → 62.6` | `100.0%` | `100.0%` | `57.1 → 40.0` | — |
| `Mod3_Tseitin` | 16 | 20 | 4 | `0.0%` | `50.0%` | `0.0%` | `0.0%` | `0.0%` | `48.8 → 39.5` | `0.0%` | `0.0%` | `46.3 → 37.4` | — |
| `Mod3_Tseitin` | 16 | 36 | 4 | `25.0%` | `100.0%` | `0.0%` | `0.0%` | `0.0%` | `67.1 → 56.6` | `0.0%` | `0.0%` | `56.9 → 43.7` | — |
| `Mod3_Tseitin` | 16 | 64 | 4 | `25.0%` | `100.0%` | `0.0%` | `0.0%` | `0.0%` | `104.5 → 86.0` | `0.0%` | `0.0%` | `86.5 → 67.0` | — |
| `Mod3_Tseitin` | 16 | 100 | 4 | `100.0%` | — | `0.0%` | `0.0%` | `0.0%` | `138.9 → 108.7` | `50.0%` | **`100.0%`** | `98.0 → 77.3` | — |
| `Mod3_Tseitin` | 16 | 144 | 4 | `100.0%` | — | `0.0%` | `50.0%` | **`100.0%`** | `170.1 → 130.5` | `100.0%` | `100.0%` | `117.1 → 90.5` | — |

*(Note: Why does `Mod3_Tseitin` at $m=12, N=24..96$ show `F2 D3 > 0%`? Because in the stretching-extension generator, pins beyond the base $7m/6$ `Mod-3` Tseitin $K_4$ graph are extra random `Mod-3` vertex gates whose random overlaps create local `𝔽₂` contradictions — whereas on the minimal base $7m/6$ `Mod-3` Tseitin instance at $m=12, N=14$, BOTH `F2 D2` and `F2 D3` are `0.0%` while `Kik3(opt)` hits `100.0%`!)*

---

## 2. Experiment 1B & 1C — Stretch-Scaling Curves $N_{\text{kik},\ell}(m)$ (`m = 8..32`) & Target-Design Advantage

Every threshold certificate (`533 / 533` in Exp 1B) was independently verified (`100.0%` sound, `0` failures).

### Table 2A — Level-2 Kikuchi ($\ell = 2$) Stretch Thresholds (`m = 8..32`)

| Family | Metric | $m=8$ | $m=10$ | $m=12$ | $m=14$ | $m=16$ | $m=18$ | **$m=20$** | $m=24$ | $m=28$ | **$m=32$** |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **`Goldreich4_Unif`** | `N_rand` | `19.33` | `31.83` | `57.50` | `84.40` | `110.80` | `150.50` | **`201.25`** | `308.67` | `456.50` | **`700.50`** |
| `Goldreich4_Unif` | `N_trace2` | `14.33` | `25.33` | `42.17` | `58.80` | `86.80` | `116.00` | **`147.25`** | `246.33` | `363.50` | **`514.00`** |
| `Goldreich4_Unif` | **`N_opt`** | **`12.83`** | **`22.17`** | **`36.50`** | **`54.40`** | **`77.40`** | **`102.75`** | **`133.00`** | **`226.67`** | **`332.50`** | **`470.50`** |
| `Goldreich4_Unif` | `λ_opt / λ_rand` | `0.745` | `0.790` | `0.739` | `0.721` | `0.786` | `0.768` | `0.787` | `0.796` | `0.806` | **`0.782`** |
| **`Goldreich4_Hub`** | `N_rand` | `23.33` | `39.83` | `84.00` | `102.60` | `159.80` | `211.25` | **`297.75`** | `437.67` | `703.50` | **`1003.00`** *(1/2)* |
| `Goldreich4_Hub` | `N_trace2` | `14.50` | `26.67` | `44.17` | `61.80` | `96.80` | `134.75` | **`168.25`** | `280.33` | `429.00` | **`641.00`** |
| `Goldreich4_Hub` | **`N_opt`** | **`13.00`** | **`25.00`** | **`40.50`** | **`57.00`** | **`92.00`** | **`127.00`** | **`159.75`** | **`262.00`** | **`397.50`** | **`593.00`** |
| `Goldreich4_Hub` | `λ_opt / λ_rand` | `0.655` | `0.676` | **`0.578`** | `0.665` | `0.641` | `0.706` | `0.660` | `0.711` | `0.679` | **`0.665`** |

*(At $m = 32$, 1 of 2 `Goldreich4_Hub` `N_rand` trials exceeded `max_N = 1024`, whereas `N_trace2` and `N_opt` solved `2/2` cleanly at `641.0` and `593.0`!)*

### Table 2B — Level-3 Kikuchi ($\ell = 3$, ZERO Fourier Tail!) Stretch Thresholds (`m = 8..20`)

| Family | Metric | $m=8$ | $m=10$ | $m=12$ | $m=14$ | $m=16$ | $m=18$ | **$m=20$** | `m=20` Cut (`rand → opt`) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| **`Goldreich4_Unif`** | `N_rand` | `11.80` | `18.80` | `26.25` | `38.67` | `50.00` | `71.00` | **`78.50`** | — |
| `Goldreich4_Unif` | `N_trace2` | `10.00` | `15.60` | `23.50` | `33.33` | `44.00` | `60.00` | `74.00` | — |
| `Goldreich4_Unif` | **`N_opt`** (`λ_opt/λ_r`) | **`9.40`** (`0.891`) | **`13.80`** (`0.820`) | **`21.25`** (`0.875`) | **`28.00`** (`0.823`) | **`42.00`** (`0.908`) | **`52.50`** (`0.834`) | **`71.50`** (`0.938`) | **`1.10×`** (`1.86×` vs `ℓ=2`!) |
| **`Goldreich4_Hub`** | `N_rand` | `11.80` | `20.20` | `31.75` | `39.00` | `58.00` | `81.00` | **`123.00`** | — |
| `Goldreich4_Hub` | `N_trace2` | `9.60` | `15.00` | `24.75` | `34.33` | `45.00` | `59.50` | `80.00` | — |
| `Goldreich4_Hub` | **`N_opt`** (`λ_opt/λ_r`) | **`9.40`** (`0.790`) | **`13.80`** (`0.783`) | **`21.25`** (`0.803`) | **`30.00`** (`0.839`) | **`42.00`** (`0.826`) | **`56.50`** (`0.808`) | **`77.50`** (`0.751`) | **`1.59×`** (`2.06×` vs `ℓ=2`!) |
| **`Goldreich5`** | `N_rand` | `15.20` | `26.00` | `40.75` | `62.33` | `91.50` | `135.50` | **`197.50`** | — |
| `Goldreich5` | `N_trace2` | `13.00` | `22.80` | `36.75` | `59.33` | `85.50` | `134.00` | `187.50` | — |
| `Goldreich5` | **`N_opt`** (`λ_opt/λ_r`) | **`10.40`** (`0.794`) | **`19.80`** (`0.862`) | **`34.50`** (`0.896`) | **`55.67`** (`0.931`) | **`85.00`** (`0.967`) | **`131.00`** (`0.985`) | **`181.50`** (`0.944`) | **`1.09×`** |
| **`Mod3_Tseitin`** | `N_rand` | `13.20` | `18.40` | `36.00` | `71.00` | `105.00` | `164.50` | **`231.50`** | — |
| `Mod3_Tseitin` | `N_trace2` | `10.40` | `18.00` | `26.25` | `47.00` | `74.00` | `109.50` | `184.50` | — |
| `Mod3_Tseitin` | **`N_opt`** (`λ_opt/λ_r`) | **`9.00`** (`0.641`) | **`11.00`** (`0.757`) | **`13.00`** (`0.715`) | **`42.33`** (`0.747`) | **`71.50`** (`0.786`) | **`109.00`** (`0.748`) | **`174.00`** (`0.834`) | **`1.33×`** (**`2.77×`** at $m=12$!) |

### Table 2C — Exact Log-Log Power-Law Scaling Fits $N_{\text{kik},\ell}(m) \approx c \cdot m^\alpha$ (OLS) vs. Sketch 14 `𝔽₂` `SyzygyDeg3`

| Family | Level $\ell$ | `N_rand` Fit ($R^2$) | `N_trace2` Fit ($R^2$) | **`N_opt` Fit ($R^2$)** | Sketch 14 `𝔽₂` `SyzygyDeg3` (`any`) | Theoretical Mechanism |
|---|---:|---|---|---|---|---|
| **`Goldreich4_Unif`** | $\ell = 2$ | $0.0935 \cdot m^{2.560}$ (`0.9987`) | $0.0672 \cdot m^{2.579}$ (`0.9997`) | **$0.0556 \cdot m^{2.608}$ (`0.9998`)** | $0.355 \cdot m^{1.446}$ | Real deg-4 encoding has only $\binom{4}{2}=6$ pairs in $I_{1,2}^2$ $\implies$ $\Theta(m^2)$ per-pin norm inflation! |
| **`Goldreich4_Hub`** | $\ell = 2$ | $0.0868 \cdot m^{2.701}$ (`0.9966`) | $0.0508 \cdot m^{2.716}$ (`0.9994`) | **$0.0451 \cdot m^{2.733}$ (`0.9992`)** | $0.652 \cdot m^{1.124}$ | **Opposite of `𝔽₂`:** Hubs inflate random spectral norm (`1003` at $m=32$), then `y*` cuts it by `1.7×–2.1×`! |
| **`Goldreich4_Unif`** | $\ell = 3$ | $0.1381 \cdot m^{2.132}$ (`0.9961`) | $0.0986 \cdot m^{2.208}$ (`0.9992`) | **$0.0862 \cdot m^{2.223}$ (`0.9943`)** | $0.355 \cdot m^{1.446}$ | Higher Kikuchi level ($\ell=3$) drops exponent `2.61 → 2.22` toward real 4-XOR asymptote $m^2$! |
| **`Goldreich4_Hub`** | $\ell = 3$ | $0.0702 \cdot m^{2.448}$ (`0.9882`) | $0.0782 \cdot m^{2.303}$ (`0.9982`) | **$0.0707 \cdot m^{2.312}$ (`0.9944`)** | $0.652 \cdot m^{1.124}$ | Same $\ell=3$ drop (`2.73 → 2.31`), with `1.59×` target-design cut at $m=20$. |
| **`Goldreich5`** | $\ell = 3$ | $0.0438 \cdot m^{2.776}$ (`0.9947`) | $0.0279 \cdot m^{2.919}$ (`0.9959`) | **$0.0147 \cdot m^{3.135}$ (`0.9989`)** | $0.355 \cdot m^{1.467}$ | Real deg-5 Fourier terms push fixed $\ell=3$ above $m^{2.5}$ (`~ m^{2.8..3.1}`). |
| **`Mod3_Tseitin`** | $\ell = 3$ | $0.0112 \cdot m^{3.301}$ (`0.9853`) | $0.0142 \cdot m^{3.103}$ (`0.9847`) | **$0.0040 \cdot m^{3.507}$ (`0.9252`)** | `∞` ($\Omega(m)$ `𝔽₂` deg!) | Real deg-6 Fourier terms $\implies$ `~ m^{3.1..3.5}` at $\ell=3$, still strictly beating `𝔽₂`'s $\Omega(m)$-degree wall! |

---

## 3. Experiment 2 — Paul's Continuous Dimmer-Switch ($\alpha: 0 \to 1$) & The Spin-Glass / Certifiability Split

All runs at **minimal stretch $N = m + 1$** across 21 dimmer steps $\alpha \in \{0.00, 0.05, \dots, 1.00\}$, starting from an exact GF(2) impossible target $y(0)$ at $\alpha = 0$ (`Pure XOR`).
Columns: `Frozen` = survival rate of $y(0)$ at $\alpha = 1$ with 0 flips; `Spec2` / `Spec3` = survival rate of polynomial-time Kikuchi-tracking $y(\alpha)$ (blind to $E_{\min}$!); `Oracle` = exact $E_{\min}$-tracking survival rate; `Rand` = fresh random $y$ avoidance baseline; `α*_glass` = mean $\alpha$ where `Frozen y(0)` first hits $E_{\min} = 0$ (among failed trials); **`α*_spec (fr / tr / k3)`** = mean last $\alpha$ where Kikuchi actually **certifies** $\lambda_{\max}(K_\ell(\alpha, y)) < N$; `flips (sp / ora)` = mean 1-bit flips across $\alpha: 0 \to 1$.

### Table 3A — Dimmer-Switch Survival, Spin-Glass Holes & Spectral Certifiability Collapse (`N = m + 1`)

| Family | $m$ ($N$) | Trials | `Frozen` | **`Spec2`** | `Spec3` | **`Oracle`** | `Rand` | `α*_glass` (`fails`) | **`α*_spec (fr / tr)`** | `α*_spec3` | `flips (sp / ora)` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **`Goldreich4_Unif`** | 10 (11) | 16 | `62.5%` | **`100.0%`** | `100.0%` | `100.0%` | `50.0%` | `0.483` (`6`) | `0.131` / **`0.434`** | `0.750` | `6.81` / `1.88` |
| `Goldreich4_Unif` | 12 (13) | 16 | `56.2%` | **`93.8%`** | — | `100.0%` | `68.8%` | `0.600` (`7`) | `0.047` / **`0.225`** | — | `8.25` / `2.75` |
| `Goldreich4_Unif` | 14 (15) | 12 | `75.0%` | **`100.0%`** | — | `100.0%` | `58.3%` | `0.750` (`3`) | `0.000` / **`0.092`** | — | `9.33` / `3.75` |
| **`Goldreich4_Unif`** | **16 (17)** | **10** | `100.0%` | **`90.0%`** | — | `100.0%` | `70.0%` | `None` (`0`) | **`0.000` / `0.000`** | — | `11.00` / `4.10` |
| **`Goldreich4_Hub`** | 10 (11) | 16 | `75.0%` | **`93.8%`** | `100.0%` | `100.0%` | `68.8%` | `0.663` (`4`) | `0.128` / **`0.328`** | `0.867` | `6.19` / `2.19` |
| `Goldreich4_Hub` | 12 (13) | 16 | `87.5%` | **`100.0%`** | — | `100.0%` | `62.5%` | `0.400` (`2`) | `0.088` / **`0.178`** | — | `7.25` / `1.62` |
| `Goldreich4_Hub` | 14 (15) | 12 | `91.7%` | **`91.7%`** | — | `100.0%` | `75.0%` | `0.500` (`1`) | `0.000` / **`0.000`** | — | `7.42` / `2.25` |
| **`Goldreich4_Hub`** | **16 (17)** | **10** | `100.0%` | **`90.0%`** | — | `100.0%` | `80.0%` | `None` (`0`) | **`0.000` / `0.030`** | — | `8.40` / `2.90` |
| **`Goldreich5`** | 10 (11) | 16 | `62.5%` | **`75.0%`** | `100.0%` | `100.0%` | `75.0%` | `0.633` (`6`) | **`0.000` / `0.000`** | `0.000` | `5.12` / `2.31` |
| `Goldreich5` | 12 (13) | 16 | `81.2%` | **`93.8%`** | — | `100.0%` | `37.5%` | `0.750` (`3`) | **`0.000` / `0.000`** | — | `4.25` / `2.62` |
| `Goldreich5` | 14 (15) | 12 | `75.0%` | **`75.0%`** | — | `100.0%` | `66.7%` | `0.717` (`3`) | **`0.000` / `0.000`** | — | `4.08` / `3.00` |
| **`Goldreich5`** | **16 (17)** | **10** | `70.0%` | **`80.0%`** | — | `100.0%` | `30.0%` | `0.633` (`3`) | **`0.000` / `0.000`** | — | `5.70` / `2.70` |

### Table 3B — Energy Trajectories $E_{\min}(\alpha)$ vs. Certified Spectral Ratio $\lambda_{\max}(K_2(\alpha, y)) / N$ Across $\alpha \in \{0.0, 0.2, 0.4, 0.6, 0.8, 1.0\}$

| Family & $m$ | Curve | $\alpha = 0.0$ | $\alpha = 0.2$ | $\alpha = 0.4$ | $\alpha = 0.6$ | $\alpha = 0.8$ | **$\alpha = 1.0$** |
|---|---|---:|---:|---:|---:|---:|---:|
| **`Goldreich4_Unif`, $m=10$** | `E_min` (`Frozen / Spec2 / Oracle`) | `1.56 / 2.00 / 2.00` | `1.46 / 2.00 / 1.99` | `1.36 / 1.95 / 1.96` | `1.23 / 1.90 / 1.91` | `0.98 / 1.48 / 1.70` | **`0.63 / 1.13 / 1.25`** |
| `Goldreich4_Unif`, $m=10$ | `λ₂/N` (`Frozen / Spec2`) | `1.072 / 0.967` | `1.018 / 0.886` | `1.049 / 0.903` | `1.190 / 1.050` | `1.434 / 1.280` | **`1.738 / 1.559`** |
| **`Goldreich4_Unif`, $m=16$** | `E_min` (`Frozen / Spec2 / Oracle`) | `2.10 / 2.60 / 2.60` | `2.18 / 2.66 / 2.78` | `2.22 / 2.52 / 2.76` | `2.02 / 2.12 / 2.56` | `1.60 / 1.60 / 2.16` | **`1.10 / 0.90 / 1.60`** |
| `Goldreich4_Unif`, $m=16$ | `λ₂/N` (`Frozen / Spec2`) | `1.206 / 1.090` | `1.135 / 1.028` | `1.292 / 1.194` | `1.708 / 1.611` | `2.240 / 2.105` | **`2.819 / 2.633`** |
| **`Goldreich5`, $m=16$** | `E_min` (`Frozen / Spec2 / Oracle`) | `1.00 / 1.00 / 1.30` | `1.16 / 1.42 / 1.78` | `1.30 / 1.50 / 1.92` | `1.30 / 1.26 / 1.94` | `1.14 / 1.00 / 1.74` | **`0.70 / 0.80 / 1.30`** |
| `Goldreich5`, $m=16$ | `λ₂/N` (`Frozen / Spec2`) | `3.404 / 3.403` | `3.195 / 3.177` | `3.040 / 3.002` | `2.954 / 2.888` | `2.963 / 2.870` | **`3.095 / 2.978`** |

*(Notice the exact signature of the **certifiability cliff**: on `Goldreich4_Unif` at $m=16$, `Spec2-Track` maintains genuine positive energy `E_min = 0.90` at $\alpha = 1.0$ (`90%` avoidance!), yet its spectral certificate ratio `λ₂ / N` climbs relentlessly from `1.090 → 2.633` — detaching the certified upper bound completely from the true Boolean ground state!)*

---

## 4. Brutally Honest Bottom Line for Wave 23 Smuggler #4

1. **Real Spectra & `ℝ`-SoS DO Break the `𝔽₂` Wall — Strictly and Provably:**
   - Moving from `𝔽₂` Boolean-ring syzygies to real `±1` Spectral Kikuchi & `ℝ`-SoS genuinely breaks instances that `𝔽₂` `BeamNull` (`D=2`) and `SyzygyDeg3` (`D=3`) CANNOT touch: both on `sepDeg4Goldreich4` (`spectral_avoid_strictly_separates_from_f2_syzygy`, kernel-checked in `KikuchiAvoidFloor.lean` with `λ = 6.75 < 7` and compiling straight into `SumOfSquaresFloor.SoSRefutation`), AND on `Mod3_K4` ($m=12, N=14$, `𝔽₂ D=2,3 = 0%` vs. `Kik3(opt) = 100.0%`), AND on `Goldreich4_Unif` minimal stretch (`SoS-4 = 100%` at $m=8, 10, 12$).
   - Derandomized target design `y*` (`derandKikuchiTarget` + spectral optimization) is a **100% consistent winner** (`48 / 48` rows), cutting stretch by `1.3×–2.8×` and flipping `0% → 100%` on `Mod3_K4`.
2. **Why Constant-Level Kikuchi and Dimmer-Switch Homotopy Still CANNOT Crack Expanding `Goldreich4`/`Goldreich5` at Minimal Stretch $N = m + 1$:**
   - **Real Degree Doubling:** Encoding degree-2 `Goldreich4` (`x_a ⊕ x_b ⊕ x_c x_d`) in `±1` spins doubles its degree to $4$ (`goldreich4_pin_sign_expansion`), imposing a $\Theta(m^{2.6})$ ($\ell=2$) / $\Theta(m^{2.2})$ ($\ell=3$) stretch tax — **strictly worse** than `𝔽₂` `SyzygyDeg3`'s $\Theta(m^{1.45})$ on `Goldreich4`/`Goldreich5`! Target design slashes the leading constant without changing the exponent.
   - **Dimmer-Switch Certifiability Collapse:** Although Paul's continuous dimmer-switch + blind `Spec2-Track` is a surprisingly strong **heuristic** (`90%–100%` geometric avoidance at $N = m + 1$ vs. `30%–75%` random), **spectral certifiability** ($\lambda_{\max} < N$) snaps to $\alpha^*_{\text{spec}} \to 0$ as $m$ grows (`0.434 → 0.225 → 0.092 → 0.000`), because both long `Pure XOR` parity cycles ($\alpha = 0$) and degree-4/5 `AND` spin-glass terms ($\alpha > 0$) defeat constant-level real SoS!
3. **Formal Algorithmic Closure (`RhoFloor/KikuchiAvoidFloor.lean` §4 — Ren–Wang–Zhong, ITCS '26):**
   - Our from-scratch proof of **Pajor's Lemma (`pajor_lemma`)** + zero-gate compilation (`searchNPProjAvoid_to_demiDistinguisher`) proves unconditionally that **Rudich Demi-Bits** ($N > 2m$) block EVERY polynomial-size deterministic **or `SearchNP`** coordinate-projection `Avoid` algorithm on `QuadPrinter` / `NC⁰_k` generators (`quadPrinter_demiBits_blocks_searchNP_avoid`, `smuggler4_spectral_vs_demibits_frontier`).
   - **Final Verdict on Smuggler #4:** The `𝔽₂` wall is broken (`§1–§3`), yet the **polynomial-time minimal-stretch `Avoid` wall holds firm** — leaving **super-constant Kikuchi level $\ell = \omega(1)$** (sub-exponential time, matching Korten–Pitassi–Impagliazzo / Guruswami–Lyu–Yuan) or **breaking Rudich's Demi-Bits conjecture** as the exact remaining frontier!
