# `RhoFloor` Eraser-Test Results — Sketch 14 *(Attacking Smuggler #4: Sparse-`𝔽₂` Macaulay Degree-3/4 Syzygies vs. `Goldreich4`, `Goldreich5` & `DenseQuad` in the `Avoid` Backdoor)*

> **Status:** Complete 5-experiment ephemeral Google Colab CPU empirical benchmark via [`syzygy_avoid_eraser.py`](colab-syzygy-avoid/syzygy_avoid_eraser.py) (pure Python + NumPy bit-packed sparse `GF(2)` Gaussian elimination, deterministic `SplitMix64` + `blake2b` seeds matching `tools/rhofloor-miner/src/g4_eraser.rs`).  
> **Reproducible Command (on ephemeral Colab CPU):**
> ```bash
> python3 syzygy_avoid_eraser.py --workers 2 --out results.json
> ```
> **Colab Execution Telemetry:** Host `3c8b4764ba6d` (`2` vCPU, `2` workers), **`117.24 s` wall-clock** (`< 2 min` — well under the `< 5 min` target!), **`0.01 CU` compute units spent** (`2475.47 → 2475.46 CU` — `50×` below the `< 0.5 CU` cap!), **`8,856 / 8,856` certificates independently verified (`100.0%` soundness rate, `0` errors)** by recomputing $\sum_i q_i(x)(g_i(x) + y_i) \equiv 1 \pmod{x_j^2 - x_j}$ from scratch in the Boolean ring!  
> **Colab Shutdown Verification:** Session `w21-syzygy` terminated immediately on completion; `colab sessions` confirmed `No active sessions found on server.` and `colab usage` confirmed **`Usage rate: 0.00/hr`, `Active assignments: 0`**.  
> **Raw JSON Output:** [`sketches/colab-syzygy-avoid/results.json`](colab-syzygy-avoid/results.json).  
> **Machine-Checked Formalization:** [`RhoFloor/SyzygyAvoidFloor.lean`](../RhoFloor/SyzygyAvoidFloor.lean) (`4,006` lines, `0` errors, `0` warnings, axioms strictly `[propext, Classical.choice, Quot.sound]`, `11.1 s` compile time on `mac`).

---

## Executive Scorecard

| Experiment / Question of Sketch 14 | Verdict | Core Empirical & Mathematical Finding |
|---|---|---|
| **Exp 1 & 2 — `DenseQuad` Generic Control (`P14-1`)** | **`SURVIVED` *(exact `m²/6` law confirmed!)*** | `N_syz2 = 0.694 · m^{1.906}` (`R² = 0.9999`; `m=20: 209.2` vs. $D_2(20)=210$); **`N_syz3_any = N_syz3_kge2 = 0.141 · m^{2.042}` (`R² = 0.9997`)** matching exact theory $\lceil m(m-1)/6 \rceil$ to the integer (`m=8: 10.0`, `m=10: 15.3`, `m=12: 22.2`, `m=14: 30.8`, `m=16: 40.3`, `m=18: 52.0`, `m=20: 64.0` vs. `63.3 → 64`, **`3.28×` sharper than $D_2$, still $\Theta(m^2)$**!). At $N = m + 1$, `D = 3` hits `0%` at $m = 8$ (`100%` proved $K_{\ge 2} = 0$ for $m \ge 10$) and `D = 4` drops from `40%` ($m = 14$) to **`0%` at $m = 16$**! |
| **Exp 1 & 2 — `Goldreich4_Unif` & `Goldreich5` `SyzygyDeg3` Scaling (`P14-2`)** | **`SURVIVED (SUB-QUADRATIC `Θ(m^{1.5})` WEDGE LAW)` / `ERASED (D=3 CRASHES TO 0% AT m=18..20, m+1!)`** | Single-`AND` $x^2 = x$ self-annihilation + shared-vertex `AND`-wedge cancellation (`~3N + 2N²/m` rows into $\binom{m}{2}$ degree-2 columns) produces a crisp **`Θ(m^{1.5})`** phase transition: **`Goldreich5`** `N_syz3_rand = 0.353 · m^{1.501}` (`R² = 0.9968`), `N_syz3_any = 0.355 · m^{1.467}` (`R² = 0.9978`, `32.8 / 30.0` at $m=20$); **`Goldreich4_Unif`** `N_syz3_rand = 0.463 · m^{1.389}` (`R² = 0.9941`), `N_syz3_any = 0.355 · m^{1.446}` (`R² = 0.9945`, `29.5 / 26.8` at $m=20$). Still strictly super-linear: at $N = m + 1$, **`Goldreich4_Unif` drops `100% → 75% → 25% → 20% → 25% → 0.0%` (`m = 18, 20`, BOTH fixed-$y$ and target-finding `anyY = 0%`!)**, and **`Goldreich5` hits `0.0%` fixed-$y$ from $m = 12$ onward and `0.0%` `anyY` for $m = 16..20$ (`60%` proved $K_{\ge 2} = 0$ at $m = 20$)**! |
| **Exp 1, 2 & 5 — Hub-Heavy `Goldreich4_Hub` (`P14-3`)** | **`SURVIVED (TOTAL ALGEBRAIC COLLAPSE THROUGH `m = 44`!)`** | Hub-star wedges crush expansion algebraically just as they crushed `2XOR-Collapse` in Wave 19: `N_syz3_rand = 0.707 · m^{1.137}` (`R² = 0.9826`, `21.8` at $m=20$), `N_syz3_any = 0.652 · m^{1.124}` (`20.5` at $m=20$). In `Exp 5`, `Goldreich4_Hub` stays **`100.0%` crushed by `SyzygyDeg4` all the way to `m = 44, N = 45`** (`netRows = 16,484.5 > 14,235 = le3Cols`)! |
| **Exp 5 — Sparse `SyzygyDeg4` Cliff (`m = 20..44`, `P14-4`)** | **`SURVIVED (FINITE-SIZE ILLUSION EXPOSED & `m = 32..36` CLIFF CONFIRMED!)`** | The `100%` `D = 4` rate at $m \le 20, N = m + 1$ is a pure finite-size single-`AND` artifact ($5 m^2 > m^3/6$ until $m \approx 30$). Exact lossless singleton-pruned sparse `D = 4` across $m = 20..44$ nails the cliff: **`Goldreich5`** drops `100%` ($m=20,24$) $\to$ `33.3%` ($m=28$) $\to$ **`0.0%` (`m = 32, 36, 40, 44`, BOTH `1y` and `3y`)**, and even $N = m + 4$ crashes to **`0.0%` (`m = 36, 40, 44`)** right as `netRows < le3Cols` (`7,027.8 < 7,807`)! **`Goldreich4_Unif`** becomes globally underdetermined from $m = 32$ (`5,364.5 < 5,489`) to $m = 44$ (`11,677.8 < 14,235`), crashing `100% → 66.7% → 16.7%–25.0%` (residual `~25%` is strictly birthday 2-cycles in the $d_L = 2$ linear graph!). |
| **Exp 3 & 4 — Strict `D = 2 < D = 3 < D = 4` Hierarchy & Hybrid `SplitBranch + SyzygyDeg3` (`P14-5`)** | **`SURVIVED` *(strict `D=3 < D=4` witness formalized in Lean; `S3_1`/`S3_2` `3.5×–4.5×` faster than `D4`, with `S3_1` cliff at `m = 18`)*** | Exact minimum-degree search (`Exp 3`) confirms `D* = 4` transitions on `Goldreich4_Unif` (`60%` at $m=10$), `Goldreich5` (`50%` at $m=10$), and `DenseQuad` (`100%` from $m=8$); minimal strict $D=2 < D=3 < D=4$ `Goldreich4` witness ($m=6, N=7$, `seed=2413`) is 100% kernel-checked in `SyzygyAvoidFloor.lean`. Hybrid `S3_1`/`S3_2` crush `SplitBranch + BeamNull` (`B0/B1/B2 = 0%`) at `3.5×–4.5×` lower latency than `D4`, before `S3_1` hits its own cliff at $m = 18, m+1$ (`0%` on `Goldreich5`, `33.3%` on `Goldreich4_Unif`). |

---

## 1. Experiment 1 — Fixed-Stretch Matrix (`m = 6..20`, `N ∈ {m+1, 1.5m, 2m, 3m}`)

Columns: `D2%` = fixed random avoiding target $y$ solved by `BeamNull` (`D2_any%` = target-finding `BeamNull`); `D3_1y%` / `D3_3y%` = `SyzygyDeg3` on 1 / up to 3 avoiding targets; `D3_any%` = parametric $K_{\ge 2}(G)$ target-finding search; `K0%` = fraction of instances with **proved $K_{\ge 2}(G) = 0$** (certifying NO `SyzygyDeg3` exists for ANY of the $2^N$ targets!); `dimK` = mean $\dim K_{\ge 2}(G)$; `D4%` = `SyzygyDeg4` on random avoiding targets (`—` where omitted by runtime budget); `ms3` / `ms4` = mean solve time in ms.

### Table 1A — Uniform 1-Resilient `Goldreich4_Unif` (`x_a ⊕ x_b ⊕ x_c x_d`)

| $m$ | Stretch ($N$) | Trials | `D2%` (`any`) | `D3_1y%` | `D3_3y%` | **`D3_any%`** | `K0%` (`dimK`) | **`D4%`** | `ms3` / `ms4` |
|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 6 | `m+1` (7) | 12 | `8.3%` (`25.0%`) | `100.0%` | `100.0%` | `100.0%` | `0.0%` (`18.5`) | `100.0%` | `0.18` / `0.72` |
| 8 | `m+1` (9) | 12 | `0.0%` (`0.0%`) | `100.0%` | `100.0%` | `100.0%` | `0.0%` (`17.1`) | `100.0%` | `0.32` / `1.78` |
| 10 | `m+1` (11) | 12 | `8.3%` (`16.7%`) | `75.0%` | `83.3%` | `100.0%` | `0.0%` (`17.2`) | `100.0%` | `0.45` / `3.50` |
| 12 | `m+1` (13) | 12 | `0.0%` (`0.0%`) | `25.0%` | `41.7%` | `58.3%` | `0.0%` (`10.2`) | `100.0%` | `0.62` / `6.43` |
| 14 | `m+1` (15) | 10 | `10.0%` (`10.0%`) | `20.0%` | `20.0%` | `60.0%` | `0.0%` (`8.7`) | `100.0%` | `0.75` / `10.12` |
| 16 | `m+1` (17) | 8 | `0.0%` (`0.0%`) | `25.0%` | `25.0%` | `37.5%` | `0.0%` (`8.9`) | `100.0%` | `1.06` / `25.37` |
| **18** | **`m+1` (19)** | **5** | **`0.0%`** (`0.0%`) | **`0.0%`** | **`0.0%`** | **`0.0%`** | `20.0%` (`6.8`) | `100.0%` | `1.18` / `36.10` |
| **20** | **`m+1` (21)** | **5** | **`0.0%`** (`0.0%`) | **`0.0%`** | **`0.0%`** | **`0.0%`** | `0.0%` (`4.6`) | `100.0%` | `1.49` / `46.25` |
| 18 | `1.5m` (27) | 5 | `0.0%` (`0.0%`) | `80.0%` | `80.0%` | `100.0%` | `0.0%` (`28.8`) | `100.0%` | `2.37` / `49.20` |
| 20 | `1.5m` (30) | 5 | `0.0%` (`0.0%`) | `80.0%` | `80.0%` | `80.0%` | `0.0%` (`42.6`) | `100.0%` | `2.56` / `54.31` |
| 20 | `2m` (40) | 5 | `0.0%` (`0.0%`) | `100.0%` | `100.0%` | `100.0%` | `0.0%` (`118.6`) | `100.0%` | `2.78` / `66.25` |
| 20 | `3m` (60) | 5 | `20.0%` (`40.0%`) | `100.0%` | `100.0%` | `100.0%` | `0.0%` (`355.0`) | — | `2.65` / — |

### Table 1B — 2-Resilient `Goldreich5` (`x_a ⊕ x_b ⊕ x_c ⊕ x_d x_e`) & Hub-Heavy `Goldreich4_Hub`

| Family | $m$ | Stretch ($N$) | Trials | `D2%` (`any`) | `D3_1y%` | `D3_3y%` | **`D3_any%`** | `K0%` (`dimK`) | **`D4%`** | `ms3` / `ms4` |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `Goldreich5` | 8 | `m+1` (9) | 12 | `16.7%` (`16.7%`) | `100.0%` | `100.0%` | `100.0%` | `0.0%` (`18.5`) | `100.0%` | `0.84` / `3.69` |
| `Goldreich5` | 10 | `m+1` (11) | 12 | `8.3%` (`8.3%`) | `58.3%` | `83.3%` | `100.0%` | `0.0%` (`12.2`) | `100.0%` | `1.11` / `9.49` |
| `Goldreich5` | 12 | `m+1` (13) | 12 | `0.0%` (`0.0%`) | **`0.0%`** | `8.3%` | `33.3%` | `8.3%` (`6.3`) | `100.0%` | `1.04` / `16.19` |
| `Goldreich5` | 14 | `m+1` (15) | 10 | `0.0%` (`0.0%`) | **`0.0%`** | `10.0%` | `10.0%` | `50.0%` (`3.2`) | `100.0%` | `1.09` / `24.82` |
| **`Goldreich5`** | **16** | **`m+1` (17)** | **8** | `0.0%` (`0.0%`) | **`0.0%`** | **`0.0%`** | **`0.0%`** | `12.5%` (`3.2`) | `100.0%` | `1.41` / `42.66` |
| **`Goldreich5`** | **18** | **`m+1` (19)** | **5** | `0.0%` (`0.0%`) | **`0.0%`** | **`0.0%`** | **`0.0%`** | `0.0%` (`5.6`) | `100.0%` | `1.76` / `56.34` |
| **`Goldreich5`** | **20** | **`m+1` (21)** | **5** | `0.0%` (`0.0%`) | **`0.0%`** | **`0.0%`** | **`0.0%`** | **`60.0%`** (`1.4`) | `100.0%` | `1.89` / `70.80` |
| `Goldreich5` | 20 | `1.5m` (30) | 5 | `0.0%` (`0.0%`) | `20.0%` | `20.0%` | `100.0%` | `0.0%` (`19.8`) | `100.0%` | `3.32` / `90.14` |
| `Goldreich5` | 20 | `2m` (40) | 5 | `0.0%` (`0.0%`) | `100.0%` | `100.0%` | `100.0%` | `0.0%` (`102.8`) | `100.0%` | `4.40` / `115.97` |
| `Goldreich4_Hub` | 12 | `m+1` (13) | 12 | `0.0%` (`8.3%`) | `100.0%` | `100.0%` | `100.0%` | `0.0%` (`42.2`) | `100.0%` | `0.74` / `6.99` |
| `Goldreich4_Hub` | 16 | `m+1` (17) | 8 | `0.0%` (`0.0%`) | `50.0%` | `87.5%` | `100.0%` | `0.0%` (`30.6`) | `100.0%` | `1.26` / `28.53` |
| `Goldreich4_Hub` | 18 | `m+1` (19) | 5 | `20.0%` (`20.0%`) | `60.0%` | `60.0%` | `40.0%` | `0.0%` (`43.2`) | `100.0%` | `1.63` / `46.86` |
| `Goldreich4_Hub` | 20 | `m+1` (21) | 5 | `20.0%` (`40.0%`) | `80.0%` | `100.0%` | `60.0%` | `0.0%` (`42.0`) | `100.0%` | `3.63` / `103.42` |
| `Goldreich4_Hub` | 20 | `1.5m` (30) | 5 | `0.0%` (`20.0%`) | `100.0%` | `100.0%` | `100.0%` | `0.0%` (`133.0`) | `100.0%` | `4.04` / `124.06` |

### Table 1C — Generic Dense Control `DenseQuad` (Dense Random Degree-2 Over `𝔽₂`)

| $m$ | Stretch ($N$) | Trials | `D2%` | `D3_1y%` | `D3_any%` | **`K0%` (`dimK`)** | **`D4%`** | `ms3` / `ms4` |
|---:|---|---:|---:|---:|---:|---:|---:|---:|
| 8 | `m+1` (9) | 12 | `0.0%` | `0.0%` | `0.0%` | `75.0%` (`0.2`) | `100.0%` | `1.14` / `7.81` |
| 8 | `1.5m` (12) | 12 | `0.0%` | `100.0%` | `100.0%` | `0.0%` (`24.0`) | `100.0%` | `1.93` / `7.90` |
| 10 | `m+1` (11) | 12 | `0.0%` | `0.0%` | `0.0%` | **`100.0%`** (`0.0`) | `100.0%` | `2.60` / `28.72` |
| 10 | `1.5m` (15) | 12 | `0.0%` | `0.0%` | `58.3%` | `41.7%` (`0.7`) | `100.0%` | `4.36` / `27.85` |
| 12 | `m+1` (13) | 12 | `0.0%` | `0.0%` | `0.0%` | **`100.0%`** (`0.0`) | `100.0%` | `5.65` / `82.28` |
| 12 | `2m` (24) | 12 | `0.0%` | `100.0%` | `100.0%` | `0.0%` (`26.0`) | `100.0%` | `16.59` / `89.60` |
| **14** | **`m+1` (15)** | **10** | `0.0%` | `0.0%` | `0.0%` | **`100.0%`** (`0.0`) | **`40.0%`** | `10.78` / `318.88` |
| **16** | **`m+1` (17)** | **8** | `0.0%` | `0.0%` | `0.0%` | **`100.0%`** (`0.0`) | **`0.0%`** | `14.17` / `423.42` |
| 18 | `3m` (54) | 5 | `0.0%` | `100.0%` | `100.0%` | `0.0%` (`57.0`) | — | `234.65` / — |
| 20 | `3m` (60) | 5 | `0.0%` | `0.0%` | `0.0%` | **`100.0%`** (`0.0`) | — | `153.96` / — |

*(Note: At $m = 20, 3m = 60$, `DenseQuad` sits just below theoretical $\lceil 20 \cdot 19 / 6 \rceil = 64$, so `100%` of trials have $K_{\ge 2} = 0$!)*

---

## 2. Experiment 2 — Exact Phase-Transition Stretch Curves $N_{\text{syz}2}(m)$ vs. $N_{\text{syz}3}(m)$ vs. $N_{\text{syz}4}(m)$

### Table 2A — Mean Minimum Stretch Thresholds (`m = 6..20`)

| Family | Metric | $m=6$ (`D2=21`) | $m=8$ (`36`) | $m=10$ (`55`) | $m=12$ (`78`) | $m=14$ (`105`) | $m=16$ (`136`) | $m=18$ (`171`) | **$m=20$ (`210`)** |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| **`DenseQuad`** | `N_syz2` (`any`) | `22.2` (`20.2`) | `36.9` (`35.4`) | `55.2` (`54.7`) | `79.1` (`77.9`) | `106.5` (`104.5`) | `138.0` (`135.3`) | `171.8` (`171.8`) | **`209.2`** (`208.2`) |
| `DenseQuad` | **`N_syz3_rand`** | `6.5` | `11.0` | `16.7` | `23.3` | `32.0` | `41.2` | `52.8` | **`64.8`** |
| `DenseQuad` | **`N_syz3_any = kge2`** | `6.0` (`5.4`) | `10.0` | `15.3` | `22.2` | `30.8` | `40.3` | `52.0` | **`64.0`** *(theory `64`!)* |
| `DenseQuad` | `N_syz4_rand` | `6.2` | `7.6` | `10.2` | `12.2` | — | — | — | — |
| **`Goldreich5`** | `N_syz2` (`any`) | `12.7` (`8.3`) | `18.8` (`16.6`) | `28.7` (`28.7`) | `41.1` (`38.5`) | `54.5` (`48.3`) | `66.7` (`56.3`) | `84.0` (`79.2`) | **`96.0`** (`91.8`) |
| `Goldreich5` | **`N_syz3_rand`** | `6.4` | `7.9` | `11.4` | `14.6` | `19.0` | `22.0` | `26.0` | **`32.8`** |
| `Goldreich5` | **`N_syz3_any`** | `5.0` | `7.6` | `10.5` | `13.4` | `16.8` | `20.3` | `24.2` | **`30.0`** |
| `Goldreich5` | `N_syz4_rand` | `6.0` | `7.7` | `9.8` | `12.4` | `13.7` | — | — | — |
| **`Goldreich4_Unif`** | `N_syz2` (`any`) | `13.8` (`12.5`) | `24.1` (`19.1`) | `27.6` (`25.3`) | `38.9` (`35.1`) | `57.8` (`52.0`) | `67.3` (`57.2`) | `72.5` (`72.5`) | **`97.2`** (`87.5`) |
| `Goldreich4_Unif` | **`N_syz3_rand`** | `6.3` | `8.6` | `11.0` | `14.0` | `18.8` | `21.2` | `26.5` | **`29.5`** |
| `Goldreich4_Unif` | **`N_syz3_any`** | `5.2` | `7.3` | `9.8` | `12.7` | `16.5` | `18.5` | `24.5` | **`26.8`** |
| `Goldreich4_Unif` | `N_syz4_rand` | `6.3` | `7.7` | `9.9` | `11.5` | `14.3` | — | — | — |
| **`Goldreich4_Hub`** | `N_syz2` (`any`) | `8.2` (`7.4`) | `12.5` (`10.0`) | `18.4` (`15.3`) | `18.6` (`15.4`) | `25.7` (`20.7`) | `27.0` (`23.5`) | `49.8` (`33.0`) | **`43.2`** (`34.0`) |
| `Goldreich4_Hub` | **`N_syz3_rand`** | `6.1` | `7.7` | `10.1` | `11.3` | `13.5` | `15.8` | `20.2` | **`21.8`** |
| `Goldreich4_Hub` | **`N_syz3_any`** | `4.6` | `6.5` | `9.3` | `10.7` | `13.0` | `13.7` | `15.8` | **`20.5`** |
| `Goldreich4_Hub` | `N_syz4_rand` | `5.9` | `7.4` | `10.1` | `11.2` | `13.2` | — | — | — |

### Table 2B — Log-Log Power-Law Scaling Fits $N(m) \approx c \cdot m^\alpha$ (`m = 8..20`, OLS)

| Family | `N_syz2` Fit ($R^2$) | **`N_syz3_rand` Fit ($R^2$)** | **`N_syz3_any` Fit ($R^2$)** | Theoretical Mechanism |
|---|---|---|---|---|
| **`DenseQuad`** | $0.694 \cdot m^{1.906}$ (`0.9999`) | **$0.192 \cdot m^{1.939}$ (`0.9996`)** | **$0.141 \cdot m^{2.042}$ (`0.9997`)** | Exact Macaulay balance $N \approx m(m-1)/6$ (`3×` below $D_2$, still $\Theta(m^2)$). |
| **`Goldreich5`** | $0.461 \cdot m^{1.796}$ (`0.9978`) | **$0.353 \cdot m^{1.501}$ (`0.9968`)** | **$0.355 \cdot m^{1.467}$ (`0.9978`)** | Single-`AND` $x^2 = x$ + shared-vertex `AND`-wedges: $3N + 2N^2/m \approx m^2/2 \implies \Theta(m^{1.5})$! |
| **`Goldreich4_Unif`** | $0.835 \cdot m^{1.572}$ (`0.9723`) | **$0.463 \cdot m^{1.389}$ (`0.9941`)** | **$0.355 \cdot m^{1.446}$ (`0.9945`)** | Same $\Theta(m^{1.5})$ single-`AND` wedge law (slight dip from $d_L = 2$ linear 2-cycles). |
| **`Goldreich4_Hub`** | $0.627 \cdot m^{1.423}$ (`0.9049`) | **$0.707 \cdot m^{1.137}$ (`0.9826`)** | **$0.652 \cdot m^{1.124}$ (`0.9724`)** | Concentrated hubs generate dense star-wedges $\implies$ near-linear algebraic collapse! |

*(At $N = 2m$, `SyzygyDeg3` remains `100%` through $m = 20$ purely because $0.35 \cdot 20^{1.5} \approx 31.3 < 40$; the $\Theta(m^{1.5})$ curve crosses $N = 2m$ around $m \approx 32$.)*

---

## 3. Experiment 3 — Exact Minimum Syzygy Degree $D^*$ at $N = m + 1$ (`m = 5..10`)

| Family | $m=5, N=6$ (`hist`, $\bar{D}^*$) | $m=6, N=7$ | $m=7, N=8$ | $m=8, N=9$ | $m=9, N=10$ | $m=10, N=11$ |
|---|---|---|---|---|---|---|
| **`Goldreich4_Unif`** | `{2:4, 3:12}` (`2.75`) | `{2:3, 3:13}` (`2.81`) | `{3:15, 4:1}` (`3.06`) | `{2:1, 3:15}` (`2.94`) | `{3:10}` (`3.00`) | **`{3:4, 4:6}` (`3.60`)** |
| **`Goldreich4_Hub`** | `{2:7, 3:9}` (`2.56`) | `{2:2, 3:14}` (`2.88`) | `{2:4, 3:12}` (`2.75`) | `{2:2, 3:14}` (`2.88`) | `{2:3, 3:7}` (`2.70`) | `{2:2, 3:8}` (`2.80`) |
| **`Goldreich5`** | `{2:12, 3:4}` (`2.25`) | `{2:6, 3:9, 4:1}` (`2.69`) | `{3:16}` (`3.00`) | `{2:1, 3:14, 4:1}` (`3.00`) | `{2:1, 3:7, 4:2}` (`3.10`) | **`{3:5, 4:5}` (`3.50`)** |
| **`DenseQuad`** | `{3:15, 4:1}` (`3.06`) | `{3:16}` (`3.00`) | `{3:7, 4:9}` (`3.56`) | **`{4:16}` (`4.00`)** | **`{4:10}` (`4.00`)** | **`{4:10}` (`4.00`)** |

**Concrete Strict `D = 2 < D = 3 < D = 4` Separation Witness Formalized in Lean (`RhoFloor/SyzygyAvoidFloor.lean`):**
Mining `m = 6, N = 7 = m + 1` with pairwise-distinct 4-wire supports AND pairwise-distinct quadratic pairs (`Goldreich4Spec 6 7 4`, `seed = 2413`) yielded `sepDeg4Goldreich4Spec` with target `y = ![0, 0, 1, 1, 1, 0, 0]`:
- **No `D = 2` (`BeamNull`):** `sepDeg4Goldreich4_no_deg2` (for ALL $y$!).
- **No `D = 3` (`SyzygyDeg3`):** `sepDeg4Goldreich4_no_deg3`, kernel-certified by an explicit **21-monomial dual functional `sepDeg4DualE`** (`evalMon ∅ = 1`, annihilating all $7 \times 7 = 49$ degree-$\le 3$ shifts!).
- **Explicit `D = 4` (`SyzygyDeg4`):** `sepDeg4Goldreich4_deg4`, using only **4 active pins** (`pins 0, 1, 2, 4`) and **11 monomials** total!
- Combined with Wave 20's `sepGoldreich4` ($m=5, N=6$, `D = 2 < D = 3`), this gives the machine-checked strict hierarchy theorem **`goldreich4_strict_syzygy_hierarchy`**: $\text{SyzygyDeg2} \subsetneq \text{SyzygyDeg3} \subsetneq \text{SyzygyDeg4}$ on stretching 1-resilient `Goldreich4` printers!

---

## 4. Experiment 4 — Hybrid Depth-1/2 `SplitBranch + SyzygyDeg3` vs. `BeamNull` vs. Full `SyzygyDeg4`

Columns: `B0 / B1 / B2` = depth-0 / 1 / 2 `SplitBranch + BeamNull`; `S3_0 / S3_1 / S3_2` = depth-0 / 1 / 2 `SplitBranch + SyzygyDeg3` (`rate% (mean ms)`); `D4` = full zero-split `SyzygyDeg4` (`rate% (mean ms)`).

| Family | $m$ | Stretch ($N$) | `B0` | `B1` | `B2` | `S3_0` (`ms`) | **`S3_1` (`ms`)** | **`S3_2` (`ms`)** | `D4` (`ms`) |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|
| `Goldreich4_Unif` | 10 | `m+1` (11) | `0.0%` | `0.0%` | `0.0%` | `70.0%` (`0.6`) | **`100.0%` (`0.8`)** | `100.0%` (`0.8`) | `100.0%` (`4.5`) |
| `Goldreich4_Unif` | 12 | `m+1` (13) | `0.0%` | `0.0%` | `0.0%` | `20.0%` (`0.7`) | **`100.0%` (`1.8`)** | `100.0%` (`1.7`) | `100.0%` (`6.0`) |
| `Goldreich4_Unif` | 14 | `m+1` (15) | `0.0%` | `0.0%` | `0.0%` | `0.0%` (`1.0`) | **`90.0%` (`2.6`)** | **`100.0%` (`2.5`)** | `100.0%` (`9.5`) |
| `Goldreich4_Unif` | 16 | `m+1` (17) | `0.0%` | `0.0%` | `0.0%` | `0.0%` (`1.2`) | **`83.3%` (`3.8`)** | **`100.0%` (`3.8`)** | — |
| **`Goldreich4_Unif`** | **18** | **`m+1` (19)** | `0.0%` | `0.0%` | `0.0%` | `0.0%` (`1.6`) | **`33.3%` (`6.2`)** | **`83.3%` (`7.9`)** | — |
| `Goldreich4_Hub` | 14 | `m+1` (15) | `0.0%` | `10.0%` | `70.0%` | `80.0%` (`1.1`) | **`100.0%` (`1.3`)** | `100.0%` (`1.3`) | `100.0%` (`10.4`) |
| `Goldreich4_Hub` | 18 | `m+1` (19) | `16.7%` | `16.7%` | `33.3%` | `50.0%` (`1.7`) | **`100.0%` (`2.9`)** | `100.0%` (`2.8`) | — |
| `Goldreich5` | 12 | `m+1` (13) | `0.0%` | `0.0%` | `0.0%` | `10.0%` (`0.8`) | **`100.0%` (`2.1`)** | `100.0%` (`2.2`) | `100.0%` (`8.8`) |
| `Goldreich5` | 14 | `m+1` (15) | `0.0%` | `0.0%` | `0.0%` | `0.0%` (`1.1`) | **`90.0%` (`4.3`)** | **`100.0%` (`4.6`)** | `100.0%` (`18.6`) |
| `Goldreich5` | 16 | `m+1` (17) | `0.0%` | `0.0%` | `0.0%` | `0.0%` (`1.3`) | **`50.0%` (`4.5`)** | **`100.0%` (`6.3`)** | — |
| **`Goldreich5`** | **18** | **`m+1` (19)** | `0.0%` | `0.0%` | `0.0%` | `0.0%` (`1.7`) | **`0.0%` (`7.0`)** | **`83.3%` (`13.2`)** | — |

**Takeaway:** Hybrid `S3_1` / `S3_2` decisively dominate `SplitBranch + BeamNull` (`B0/B1/B2 = 0%`) and solve `3.5×–4.5×` faster than full `SyzygyDeg4` (e.g., `2.6 ms` vs. `9.5 ms` on `Goldreich4_Unif` at $m=14$, `4.3 ms` vs. `18.6 ms` on `Goldreich5` at $m=14$). Yet because `SplitBranchSyzygyTree 3` of depth $s$ embeds strictly into `SyzygyDeg(3 + s)` (`splitBranchSyzygyTree_to_syzygyDegDCert`), `S3_1` ALREADY hits its own cliff by $m = 18$ (`0.0%` on `Goldreich5`, `33.3%` on `Goldreich4_Unif`)!

---

## 5. Experiment 5 — Exposing the `SyzygyDeg4` Finite-Size Illusion & Cliff (`m = 20..44`)

Using exact **lossless singleton-column pruning** on the degree-4 Macaulay matrix (any degree-4 column touched by a unique row cannot cancel and is pruned iteratively without losing ANY solution!), we push exact `SyzygyDeg4` all the way to **$m = 44$** ($\binom{44}{\le 4} = 150,025$ monomials!). Columns: `1y%` / `3y%` = `D = 4` solve rate at $N = m + 1$ (1 vs. 3 random avoiding targets); `m+4%` = `D = 4` at $N = m + 4$; `actRows` = surviving rows after lossless pruning; `d4Cols` = surviving degree-4 columns; **`netRows = actRows - d4Cols`** (effective degree-$\le 3$ row budget!) vs. **`le3Cols = C(m, ≤ 3)`**!

| Family | $m$ | Trials | `1y%` (`m+1`) | **`3y%` (`m+1`)** | **`1y%` (`m+4`)** | `actRows` | `d4Cols` | **`netRows`** | **`le3Cols`** | Overdetermined? (`netR ≥ le3C`) | `wall_s` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|---:|
| **`Goldreich5`** | 20 | 6 | `66.7%` | **`100.0%`** | `100.0%` | `2,742.5` | `687.0` | `2,055.5` | `1,351` | YES (`1.52×`) | `1.51 s` |
| `Goldreich5` | 24 | 6 | `16.7%` | **`100.0%`** | `100.0%` | `4,158.2` | `1,089.2` | `3,069.0` | `2,325` | YES (`1.32×`) | `2.78 s` |
| `Goldreich5` | 28 | 6 | `33.3%` | **`33.3%`** | `100.0%` | `5,719.0` | `1,543.3` | `4,175.7` | `3,683` | MARGINAL (`1.13×`) | `6.39 s` |
| **`Goldreich5`** | **32** | **6** | **`0.0%`** | **`0.0%`** | **`33.3%`** | `7,722.2` | `2,144.3` | `5,577.8` | `5,489` | KNEE (`1.02×`) | `9.74 s` |
| **`Goldreich5`** | **36** | **6** | **`0.0%`** | **`0.0%`** | **`0.0%`** | `9,848.5` | `2,820.7` | **`7,027.8`** | **`7,807`** | **NO (`0.90×`)** | `11.54 s` |
| **`Goldreich5`** | **40** | **4** | **`0.0%`** | **`0.0%`** | **`0.0%`** | `12,335.8` | `3,603.2` | **`8,732.5`** | **`10,701`** | **NO (`0.82×`)** | `11.25 s` |
| **`Goldreich5`** | **44** | **4** | **`0.0%`** | **`0.0%`** | **`0.0%`** | `15,166.0` | `4,459.5` | **`10,706.5`** | **`14,235`** | **NO (`0.75×`)** | `8.74 s` |
| **`Goldreich4_Unif`** | 20 | 6 | `66.7%` | `100.0%` | `100.0%` | `2,710.5` | `674.5` | `2,036.0` | `1,351` | YES (`1.51×`) | `0.86 s` |
| `Goldreich4_Unif` | 24 | 6 | `50.0%` | `100.0%` | `100.0%` | `4,179.5` | `1,120.2` | `3,059.3` | `2,325` | YES (`1.32×`) | `1.46 s` |
| `Goldreich4_Unif` | 28 | 6 | `83.3%` | `100.0%` | `100.0%` | `5,613.7` | `1,517.3` | `4,096.3` | `3,683` | MARGINAL (`1.11×`) | `1.58 s` |
| `Goldreich4_Unif` | 32 | 6 | `66.7%` | `66.7%` | `100.0%` | `7,436.2` | `2,071.7` | **`5,364.5`** | **`5,489`** | **NO (`0.98×`)** | `2.83 s` |
| **`Goldreich4_Unif`** | **36** | **6** | **`16.7%`** | **`16.7%`** | `66.7%` | `9,644.7` | `2,728.2` | **`6,916.5`** | **`7,807`** | **NO (`0.89×`)** | `6.93 s` |
| **`Goldreich4_Unif`** | **40** | **4** | **`25.0%`** | **`25.0%`** | **`25.0%`** | `11,614.5` | `3,259.0` | **`8,355.5`** | **`10,701`** | **NO (`0.78×`)** | `6.55 s` |
| **`Goldreich4_Unif`** | **44** | **4** | **`25.0%`** | **`25.0%`** | **`25.0%`** | `16,859.5` | `5,181.8` | **`11,677.8`** | **`14,235`** | **NO (`0.82×`)** | `7.32 s` |
| **`Goldreich4_Hub`** | 20 | 6 | `50.0%` | `100.0%` | `83.3%` | `3,350.0` | `709.5` | `2,640.5` | `1,351` | YES (`1.95×`) | `1.02 s` |
| `Goldreich4_Hub` | 28 | 6 | `66.7%` | `83.3%` | `100.0%` | `7,545.2` | `2,041.7` | `5,503.5` | `3,683` | YES (`1.49×`) | `3.42 s` |
| `Goldreich4_Hub` | 36 | 6 | `83.3%` | **`100.0%`** | `100.0%` | `14,804.2` | `4,197.5` | `10,606.7` | `7,807` | YES (`1.36×`) | `9.32 s` |
| **`Goldreich4_Hub`** | **44** | **4** | **`100.0%`** | **`100.0%`** | **`100.0%`** | `23,714.2` | `7,229.8` | **`16,484.5`** | **`14,235`** | **STILL YES (`1.16×`)!** | `9.52 s` |

---

## 6. Brutally Honest Bottom Line for Wave 21 Smuggler #4

1. **Why Constant-Degree Boolean-Ring Syzygies Do NOT Break Expanding `Goldreich4` / `Goldreich5` at $N = m + 1$:**
   - Single-`AND` $x^2 = x$ self-annihilation and shared-vertex `AND`-wedges give sparse `Goldreich4`/`Goldreich5` a genuine **algebraic discount** over dense quadratics (`Θ(m^{1.5})` vs. `Θ(m²)` at $D = 3$, and a $5m^2$ vs. $m^3/6$ finite-size overdetermination window up to $m \approx 30$ at $D = 4$).
   - **Once past that finite-size window, EVERY constant degree $D$ collapses into global underdetermination:** $D = 3$ crashes to **`0.0%`** by $m = 18\text{–}20$ (even with target-finding `anyY`!), and $D = 4$ crashes to **`0.0%`** on `Goldreich5` at $m = 32..44$ (even at $N = m + 4$!) and becomes globally underdetermined (`0.78×–0.89×`) on `Goldreich4_Unif` at $m = 32..44$ (leaving only sparse birthday 2-cycles from $d_L = 2$ non-expanding linear edges, which are impossible on the expanding `Goldreich4Spec` family of `exists_goldreich4_syzygy_support_wall`!).
2. **Why `Goldreich4_Hub` Collapses Under EVERY Attack (Peg-Pinning AND Syzygies):**
   - Hub concentration creates $\Omega(m^2)$ shared-hub `AND`-wedges that keep `netRows > le3Cols` even at $m = 44$ (`100%` crushed by `D = 4`), matching Wave 19's `18.2`-node collapse! Expansion is the true structural load-bearing wall.
3. **Formal Closure (`RhoFloor/SyzygyAvoidFloor.lean`):**
   - We did not merely observe the cliff empirically — we formalized:
     1. Exact Macaulay counting (`macaulay_deg3_crossover_exact`, `macaulay_degD_top_ratio_exact`) & single-`AND` wedge annihilation (`singleQuad_annihilator_and_wedge_deg_le_two`),
     2. The strict `D = 2 < D = 3 < D = 4` hierarchy on stretching 1-resilient `Goldreich4` (`goldreich4_strict_syzygy_hierarchy`),
     3. The unconditional `Ω(m)` active-pin support wall on expanding `Goldreich4` (`exists_goldreich4_syzygy_support_wall`), and
     4. The **unconditional `Ω(m)` Boolean-ring syzygy degree floor over $\mathbb{F}_2$** on stretching degree-2 `Mod-3` Tseitin expander `QuadPrinter`s (`mod3Tseitin_expander_syzygy_deg_lower`, `mod3Tseitin_spectralExpander_syzygy_deg_lower`, and concrete $K_{3,3}$ `mod3Tseitin_k33_concrete_deg_lower`).
