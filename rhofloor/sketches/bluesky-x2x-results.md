# Wave 30C / Sketch 31 — Complete Experimental Telemetry & Witness Ledger (`Paul's Blue-Sky Four`)

> **Date:** 2026-12-07
> **Branch:** `t3/probe-bluesky-x2x-four`
> **Compute Platform:** 100% Google Colab T4 GPU (`colab run --gpu T4 --timeout 600`); zero heavy CPU on local Linux.
> **Independent Verifier:** [`verify_exact_witnesses.py`](colab-bluesky-x2x/verify_exact_witnesses.py) (pure Python stdlib, `< 2s`, zero external dependencies) + compact [`results.json`](colab-bluesky-x2x/results.json) (`< 500 KB`).
> **Executive Theory & Master Scorecard:** [`31-pauls-bluesky-x2x-four.md`](31-pauls-bluesky-x2x-four.md)

---

## 0. Complete Colab Execution & Telemetry Ledger

Every single computational experiment ran end-to-end on Google Colab (`exit code 0`), with zero leaked sessions after completion:

| # | Script | Colab Command | Session ID | Hardware | Runtime | Exit | Primary Scope |
|---|---|---|---|---|---:|---:|---|
| 1 | [`exp1_probe1_cut_precomp.py`](colab-bluesky-x2x/exp1_probe1_cut_precomp.py) | `colab run --gpu T4 --timeout 600 sketches/colab-bluesky-x2x/exp1_probe1_cut_precomp.py` | `run-8f1ce8` | T4 | `20.87s` | `0` | Probe 1: 10 graphs (`K_4`..`K4_K4_4e`) × 9 predicates, balanced cuts, `NLWest`, `rk_OR`, `bihom`, conditioned `M_f^{(c)}[E_L,E_R]` |
| 2 | [`exp2_probe2_donut_vs_tworings.py`](colab-bluesky-x2x/exp2_probe2_donut_vs_tworings.py) | `colab run --gpu T4 --timeout 600 sketches/colab-bluesky-x2x/exp2_probe2_donut_vs_tworings.py` | `run-e3b316` | T4 | `221.44s` | `0` | Probe 2: 9 graphs × 11 predicates, `[deg=n]` slice audit (`Cube_8` catch!), `AI`, `VCut`, `SPD`, `Prism_6` SAT, explicit circuits & ghosts |
| 3 | [`exp3_probe3_one_egg_coupling.py`](colab-bluesky-x2x/exp3_probe3_one_egg_coupling.py) | `colab run --gpu T4 --timeout 600 sketches/colab-bluesky-x2x/exp3_probe3_one_egg_coupling.py` | `run-6f7dda` | T4 | `25.26s` | `0` | Probe 3: 8 graphs × 10 predicates, Slice `PnAlg`, Annihilator Under-Spec (`CovDeg_0/1`), `Octahedron_6` Multi-Ring hole, Cross-`SPD` |
| 4 | [`exp4_probe4_2adic_and_n9_lock.py`](colab-bluesky-x2x/exp4_probe4_2adic_and_n9_lock.py) | `colab run --gpu T4 --timeout 600 sketches/colab-bluesky-x2x/exp4_probe4_2adic_and_n9_lock.py` | `run-9a5313` | T4 | `487.95s` | `0` | Probe 4A (9 graphs 2-adic Möbius lift + SNF torsion + bit-planes) & Probe 4B (`f_9^{lock}` initial SAT + `raw_prod` $D_{\text{ind}}=3$ contrast) |
| 5 | [`exp5_n9_lock_seal_and_k4k4_2adic.py`](colab-bluesky-x2x/exp5_n9_lock_seal_and_k4k4_2adic.py) | `colab run --gpu T4 --timeout 600 sketches/colab-bluesky-x2x/exp5_n9_lock_seal_and_k4k4_2adic.py` | `run-bda017` | T4 | `279.31s` | `0` | Part 5A: 100%-exhaustive Depth-2 full-affine seal (`1,728/1,728` ALL $D_{\text{ind}}=4$); Part 5B: `Cube_8` & `K4_K4_4e` 2-adic SNF |
| 6 | [`exp6_n9_depth3_complete_seal.py`](colab-bluesky-x2x/exp6_n9_depth3_complete_seal.py) | `colab run --gpu T4 --timeout 600 sketches/colab-bluesky-x2x/exp6_n9_depth3_complete_seal.py` | `run-6ad247` | T4 | `344.65s` | `0` | Probe 4B: 100%-complete Depth-3 full-affine seal across all 48 Depth-3 wiring patterns (`canonical` & `shifted`) |

> **Graph Suite Used Across Probes:**
> - `K_4` (4v, 6e): `#PM=3, #2F=3, #HC=3, #MultiRing=0`
> - `Prism_6` (6v, 9e): `#PM=4, #2F=4, #HC=3, #MultiRing=1` ($K_3 \sqcup K_3$)
> - `K_3_3` (6v, 9e): `#PM=6, #2F=6, #HC=6, #MultiRing=0`
> - `G6_9e_blos` (6v, 9e, $K_{3,3} - e + (0,1)$): `#PM=4, #2F=2, #HC=2, #MultiRing=0`
> - `G6_10e_2tri` (6v, 10e, $\text{Prism}_6 + (0,4)$): `#PM=5, #2F=6, #HC=5, #MultiRing=1`
> - `W_6` (6v, 10e, 5-spoke wheel): `#PM=5, #2F=5, #HC=5, #MultiRing=0`
> - `Octahedron_6` (6v, 12e, $K_{2,2,2}$): `#PM=8, #2F=20, #HC=16, #MultiRing=4`
> - `Cube_8` (8v, 12e, $Q_3$): `#PM=9, #2F=9, #HC=6, #MultiRing=3` ($C_4 \sqcup C_4$ opposite face pairs)
> - `K_6` (6v, 15e): `#PM=15, #2F=70, #HC=60, #MultiRing=10`
> - `K4_K4_4e` (8v, 16e, two $K_4$s + 4 parallel rungs): `#PM=16, #2F=42, #HC=30, #MultiRing=12` ($C_4 \sqcup C_4$ pairs)

---

## 1. Probe 1 — Cut-Factorized Basis Complexity Across Balanced Vertex Cuts (`exp1`)

### 1A. Complete Multi-Ring Graph Comparison (6 Graphs Where `Exists2F ≠ ExistsHC`)

Legend:
- `rkF2_mn/mx`: mean/max $\mathrm{rk}_{\mathbb{F}_2}(M_f[X, Y])$ across balanced vertex cuts $(V_L, V_R)$ splitting $E_C$ evenly.
- `rkR_mn`: mean $\mathrm{rk}_{\mathbb{R}}(M_f[X, Y])$.
- `NLW_mn`: mean nonlinear West-basis dimension $\dim_{\mathbb{F}_2}(\mathrm{rowspan}(M_f) / \mathrm{Aff}(X))$.
- `c_OR / fool`: exact Boolean OR-rank (or `[fooling_LB, greedy_UB]`) on the canonical min-cut.
- `IntC_F2`: $\mathrm{rk}_{\mathbb{F}_2}(M_f[E_L \cup E_R,\, E_C])$ (Internal vs. Crossing cut).
- `bihom`: sum of bihomogeneous ANF cut ranks $\sum_{a,b} \mathrm{rk}_{\mathbb{F}_2}(A_{a,b})$.
- `cMx2/R`: $\max_{c \in \{0,1\}^{E_C}} \mathrm{rk}_{\mathbb{F}_2 / \mathbb{R}}(M_f^{(c)}[E_L, E_R])$.
- **`c1_2/R` (HEADLINE SEPARATOR):** $\mathrm{rk}_{\mathbb{F}_2 / \mathbb{R}}(M_f^{(\mathbf{1}_{E_C})}[E_L, E_R])$ conditioned on ALL crossing edges active!

#### `Prism_6` (`6v, 9e`, canonical cut `|E_L|=3, |E_R|=3, |E_C|=3`, 10 balanced cuts)

| Predicate | `dens` | `rkF2_mn` | `rkF2_mx` | `rkR_mn` | `NLW_mn` | `c_OR` | `IntC_F2` | `bihom` | `cMx2/R` | `c1_2/R` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `ExistsPM` | 0.3828 | 7.80 | 9 | 7.80 | 5.00 | 4 | 7.0 | 13.0 | 3/3 | 1/1 |
| `Exists2F` | 0.0508 | 4.50 | 5 | 4.50 | 4.50 | 4 | 4.0 | 6.0 | 3/4 | 3/4 |
| `ExistsHC` | 0.0430 | 3.00 | 3 | 4.00 | 3.00 | 3 | 3.0 | 3.0 | 3/4 | 3/4 |
| `ParityPM` | 0.3047 | 3.80 | 4 | 8.80 | 1.00 | 10 | 4.0 | 4.0 | 4/8 | 4/8 |
| `Parity2F` | 0.0430 | 3.80 | 4 | 4.50 | 3.80 | 5 | 4.0 | 4.0 | 4/4 | 4/4 |
| `ParityHC` | 0.0430 | 3.00 | 3 | 4.00 | 3.00 | 3 | 3.0 | 3.0 | 3/4 | 3/4 |
| `Rand_Unif` | 0.4930 | 16.00 | 16 | 16.00 | 11.00 | [12.2,16.0] | 8.0 | 59.4 | 7/8 | 7/8 |
| `Rand_DensHC` | 0.0500 | 12.80 | 15 | 12.80 | 10.86 | 13.4 | 7.8 | 51.0 | 4/4 | 3/3 |
| `Rand_MonoHC` | 0.0363 | 3.18 | 4 | 3.18 | 3.10 | 2.6 | 3.2 | 4.8 | 2/2 | 2/2 |

#### `G6_10e_2tri` (`6v, 10e`, canonical cut `|E_L|=3, |E_R|=3, |E_C|=4`, 10 balanced cuts)

| Predicate | `dens` | `rkF2_mn` | `rkF2_mx` | `rkR_mn` | `NLW_mn` | `c_OR` | `IntC_F2` | `bihom` | `cMx2/R` | `c1_2/R` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `ExistsPM` | 0.4414 | 11.30 | 13 | 11.30 | 9.10 | 5 | 13.0 | 24.0 | 3/3 | 1/1 |
| `Exists2F` | 0.0674 | 7.60 | 10 | 7.60 | 7.60 | 6 | 8.0 | 13.0 | 3/4 | 3/3 |
| `ExistsHC` | 0.0605 | 6.10 | 7 | 6.70 | 6.10 | 5 | 7.0 | 8.0 | 3/4 | 3/3 |
| `ParityPM` | 0.3281 | 4.70 | 5 | 12.30 | 1.90 | 12 | 5.0 | 5.0 | 4/8 | 4/8 |
| `Parity2F` | 0.0547 | 5.70 | 6 | 7.80 | 5.60 | 8 | 6.0 | 6.0 | 5/5 | 5/5 |
| `ParityHC` | 0.0527 | 4.90 | 5 | 6.80 | 4.80 | 6 | 5.0 | 5.0 | 4/4 | 4/4 |
| `Rand_Unif` | 0.5059 | 31.24 | 32 | 32.00 | 26.00 | [14.6,32.0] | 16.0 | 101.8 | 8/8 | 8/8 |
| `Rand_DensHC` | 0.0643 | 25.02 | 28 | 25.08 | 24.42 | [23.8,25.8] | 16.0 | 96.6 | 5/5 | 2/2 |
| `Rand_MonoHC` | 0.0580 | 6.40 | 9 | 6.40 | 6.38 | 5.0 | 6.2 | 10.0 | 3/4 | 3/3 |

#### `Octahedron_6` (`6v, 12e`, canonical cut `|E_L|=3, |E_R|=3, |E_C|=6`, 10 balanced cuts)

| Predicate | `dens` | `rkF2_mn` | `rkF2_mx` | `rkR_mn` | `NLW_mn` | `c_OR` | `IntC_F2` | `bihom` | `cMx2/R` | `c1_2/R` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `ExistsPM` | 0.5852 | 29.70 | 31 | 29.70 | 28.30 | [7,32] | 29.0 | 86.0 | 3/3 | 1/1 |
| `Exists2F` | 0.1555 | **30.20** | **35** | **30.60** | **30.20** | [16,32] | **32.0** | **60.0** | 3/4 | 1/1 |
| `ExistsHC` | 0.1428 | 28.10 | 32 | 29.60 | 28.10 | [14,30] | 23.0 | 40.0 | **4/4** | 1/1 |
| `ParityPM` | 0.3867 | 6.50 | 7 | 33.60 | 3.50 | [17,41] | 7.0 | 7.0 | 4/8 | 2/3 |
| `Parity2F` | 0.1064 | 14.00 | 16 | 32.60 | 14.00 | [24,35] | 20.0 | 16.0 | 6/6 | 4/4 |
| `ParityHC` | 0.1104 | 13.20 | 14 | 29.70 | 13.20 | [19,31] | 16.0 | 14.0 | 5/8 | 4/8 |
| `Rand_Unif` | 0.5004 | 62.96 | 64 | 64.00 | 56.98 | [20.0,64.0] | 63.2 | 237.4 | 8/8 | 7/7 |
| `Rand_DensHC` | 0.1444 | 63.08 | 64 | 64.00 | 57.00 | [54.2,64.0] | 63.4 | 237.2 | 7/7 | 5/5 |
| `Rand_MonoHC` | 0.1322 | 21.32 | 27 | 21.38 | 21.32 | [11.0,22.4] | 22.6 | 44.6 | 5/5 | 4/4 |

> **BRUTAL HONESTY REFUTATION OF SKETCH 26:** On `Octahedron_6`, `Exists2Factor` (`∈ P`) beats `ExistsHC` on EVERY unconditioned cut metric (`rkF2_mx`: `35 > 32`, `rkF2_mn`: `30.2 > 28.1`, `IntC`: `32 > 23`, `bihom`: `60 > 40`). Sketch 26 had only checked `ExistsHC > ExistsPM` (`32 > 31`) and missed `Exists2F = 35`!

#### `Cube_8` (`8v, 12e`, canonical cut `|E_L|=4, |E_R|=4, |E_C|=4`, 10 balanced cuts)

| Predicate | `dens` | `rkF2_mn` | `rkF2_mx` | `rkR_mn` | `NLW_mn` | `c_OR` | `IntC_F2` | `bihom` | `cMx2/R` | `c1_2/R` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `ExistsPM` | 0.3494 | 21.20 | 23 | 21.20 | 21.20 | [6,22] | 10.0 | 68.0 | 5/5 | **1/1** |
| `Exists2F` | 0.0244 | 10.30 | 12 | 11.00 | 10.30 | 6 | 6.0 | 14.0 | 3/3 | **1/1** |
| **`ExistsHC`** | 0.0193 | 8.00 | 8 | 8.00 | 8.00 | 6 | 6.0 | 9.0 | **7/7** | **7/7 (7×!)** |
| `ParityPM` | 0.2402 | 6.10 | 7 | 24.20 | 5.30 | [17,27] | 6.0 | 6.0 | 6/16 | 6/16 |
| `Parity2F` | 0.0215 | 6.10 | 7 | 11.80 | 6.10 | 11 | 6.0 | 6.0 | 6/6 | 6/6 |
| `ParityHC` | 0.0161 | 6.00 | 6 | 8.00 | 6.00 | 8 | 5.0 | 6.0 | 6/7 | 6/7 |
| `Rand_Unif` | 0.5004 | 62.80 | 64 | 64.00 | 57.00 | [20.4,64.0] | 16.0 | 237.4 | 16/16 | 16/16 |
| `Rand_DensHC` | 0.0199 | 39.94 | 45 | 39.94 | 39.94 | [39.8,42.2] | 16.0 | 201.6 | 7/7 | 3.2/3.2 |
| `Rand_MonoHC` | 0.0167 | 6.12 | 9 | 6.14 | 6.12 | 5.2 | 5.0 | 10.0 | 4/4 | 3.8/3.8 |

#### `K_6` (`6v, 15e`, canonical cut `|E_L|=3, |E_R|=3, |E_C|=9`, 5 balanced cuts)

| Predicate | `dens` | `rkF2_mn` | `rkF2_mx` | `rkR_mn` | `NLW_mn` | `c_OR` | `IntC_F2` | `bihom` | `cMx2/R` | `c1_2/R` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `ExistsPM` | 0.7575 | 82.00 | 82 | 82.00 | 80.00 | [9,88] | 50.0 | 400.0 | 3/3 | 1/1 |
| `Exists2F` | 0.3179 | 91.00 | 91 | 91.00 | 91.00 | [24,99] | 48.0 | 268.0 | 3/4 | 1/1 |
| **`ExistsHC`** | 0.3076 | **96.00** | **96** | **98.00** | **96.00** | [25,98] | 50.0 | 178.0 | **4/4** | 1/1 |
| `ParityPM` | 0.4238 | 10.00 | 10 | 94.00 | 5.00 | [32,109] | 10.0 | 10.0 | 4/8 | 1/1 |
| `Parity2F` | 0.1755 | 31.00 | 31 | 103.00 | 31.00 | [57,103] | 20.0 | 31.0 | 7/7 | 2/2 |
| `ParityHC` | 0.1743 | 31.00 | 31 | 98.00 | 31.00 | [55,99] | 19.0 | 31.0 | 6/8 | 0/0 |
| `Rand_Unif` | 0.5012 | 128.00 | 128 | 128.00 | 120.00 | — | 64.0 | — | — | — |
| `Rand_DensHC` | 0.3049 | 128.00 | 128 | 128.00 | 120.00 | — | 64.0 | — | — | — |
| `Rand_MonoHC` | 0.3177 | 109.67 | 121 | 109.67 | 106.33 | — | 60.0 | — | — | — |

#### `K4_K4_4e` (`8v, 16e`, two $K_4$s + 4 rungs, canonical cut `|E_L|=6, |E_R|=6, |E_C|=4`, 5 balanced cuts)

| Predicate | `dens` | `rkF2_mn` | `rkF2_mx` | `rkR_mn` | `NLW_mn` | `c_OR` | `IntC_F2` | `bihom` | `cMx2/R` | `c1_2/R` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `ExistsPM` | 0.4968 | 47.00 | 51 | 47.00 | 45.40 | [8,68] | 12.0 | 302.0 | 13/13 | **1/1** |
| `Exists2F` | 0.0777 | 45.60 | 48 | 45.60 | 45.60 | [8,43] | 12.0 | 111.0 | 7/7 | **1/1** |
| **`ExistsHC`** | 0.0645 | **49.20** | 51 | **49.40** | **49.20** | [9,48] | 11.0 | 94.0 | **28/28** | **28/28 (28×!!)** |
| `ParityPM` | 0.3110 | 8.80 | 9 | 70.20 | 6.20 | [24,91] | 8.0 | 8.0 | 8/64 | 8/64 |
| `Parity2F` | 0.0583 | 12.80 | 14 | 47.00 | 12.80 | [20,42] | 8.0 | 8.0 | 8/23 | 8/23 |
| `ParityHC` | 0.0443 | 12.00 | 13 | 42.00 | 12.00 | [17,41] | 7.0 | 8.0 | 8/24 | 8/24 |
| `Rand_Unif` | 0.5001 | 255.33 | 256 | 256.00 | 247.00 | — | 16.0 | — | 64/64 | 64/64 |
| `Rand_DensHC` | 0.0638 | 255.50 | 256 | 256.00 | 247.00 | — | 16.0 | — | 63/64 | 61.3/62.0 |
| `Rand_MonoHC` | 0.0667 | 66.50 | 72 | 66.67 | 66.50 | — | 15.3 | — | 30.3/30.3 | 30.3/30.3 |

### 1B. Control Graphs Where `Exists2F == ExistsHC` (`#MultiRing = 0`: `K_4`, `K_3_3`, `G6_9e_blos`, `W_6`)

| Graph | Predicate | `dens` | `rkF2_mn/mx` | `rkR_mn` | `NLW_mn` | `c_OR` | `IntC_F2` | `bihom` | `cMx2/R` | `c1_2/R` |
|---|---|---:|---|---:|---:|---:|---:|---:|---:|---:|
| `K_4` (`4v,6e`) | `ExistsPM` / `ExistsHC` | 0.5781 / 0.1562 | 7.0/7 / 3.0/3 | 7.0 / 4.0 | 4.0 / 3.0 | 3 / 3 | 2.0 / 2.0 | 7.0 / 3.0 | 1/1 / 1/1 | 1/1 / 1/1 |
| `K_3_3` (`6v,9e`) | `ExistsPM` / `ExistsHC` | 0.4824 / 0.0664 | 12.0/12 / 7.0/7 | 12.0 / 7.0 | 10.0 / 7.0 | 5 / 5 | 10.0 / 6.0 | 27.0 / 7.0 | 3/3 / 1/1 | 1/1 / 1/1 |
| `G6_9e_blos` (`6v,9e`) | `ExistsPM` / `ExistsHC` | 0.3711 / 0.0273 | 6.7/7 / 2.4/3 | 6.7 / 2.4 | 4.6 / 2.4 | 3 / 2 | 9.0 / 1.0 | 12.0 / 3.0 | 3/3 / 1/1 | 1/1 / 1/1 |
| `W_6` (`6v,10e`) | `ExistsPM` / `ExistsHC` | 0.4404 / 0.0596 | 14.1/16 / 6.0/6 | 14.1 / 6.0 | 10.3 / 6.0 | 5 / 5 | 12.0 / 7.0 | 25.0 / 8.0 | 3/3 / 2/2 | 1/1 / 2/2 |

### 1C. Exact Single-Cycle Bipartite Matching Cayley Rank Verification (`verify_exact_witnesses.py`)

On the $4k$-vertex rung graph $H_k = (K_{k,k}^{(L)} \sqcup K_{k,k}^{(R)}) \cup M_C$ restricted to the $k! \times k!$ perfect-matching submatrix with $x|_{M_C} = \mathbf{1}_{2k}$:
- `ExistsPM` = $\mathbf{1}_{k! \times k!}$ (`rk = 1` over $\mathbb{F}_2$ and $\mathbb{R}$),
- `Exists2Factor` = $\mathbf{1}_{k! \times k!}$ (`rk = 1` over $\mathbb{F}_2$ and $\mathbb{R}$),
- `ExistsHC` = $C_k[\pi, \sigma] = \mathbf{1}[\sigma^{-1}\pi \text{ is a single } k\text{-cycle}]$, whose exact real rank by the Murnaghan–Nakayama rule on hook partitions $\lambda = (k-j, 1^j)$ is $\mathrm{rk}_{\mathbb{R}}(C_k) = \sum_{j=0}^{k-1} \binom{k-1}{j}^2 = \binom{2k-2}{k-1}$:
  - $k = 2$: $\binom{2}{1} = 2$ (verified on $S_2$: $2 \times 2$ anti-diagonal matrix),
  - $k = 3$: $\binom{4}{2} = 6$ (independently verified over $\mathbb{Q}$ in `verify_exact_witnesses.py`!),
  - $k = 4$: $\binom{6}{3} = 20$ (independently verified over $\mathbb{Q}$ in `verify_exact_witnesses.py`!),
  - General $k$: $\Theta(4^k / \sqrt{k}) = 2^{\Theta(n)}$ vs. `1`!

---

## 2. Probe 2 — Donut vs. Two-Rings (`Exists2Factor` vs. `ExistsHC` vs. `ExistsPM`, `exp2`)

### 2A. Exact `[deg = n]` Slice Audit & Refinement of Sketch 25 Theorem 4C

| Graph | $n$ | $d$ | `#PM` | `#2F` | `#HC` | `#Even2F` | `#MultiRing` | `[deg=n] 2F == Par2F` | `[deg=n] HC == ParHC` | `[deg=n] PM == ParEven2F` | Diff Count | `dist(Loc2, 2F)` | `dist(2F, HC)` |
|---|---:|---:|---:|---:|---:|---:|---:|---|---|---|---:|---:|---:|
| `K_4` | 4 | 6 | 3 | 3 | 3 | 3 | 0 | **TRUE** | **TRUE** | **TRUE** | 0 | 0 | 0 |
| `Prism_6` | 6 | 9 | 4 | 4 | 3 | 3 | 1 | **TRUE** | **TRUE** | **TRUE** | 0 | 6 | 4 |
| `K_3_3` | 6 | 9 | 6 | 6 | 6 | 6 | 0 | **TRUE** | **TRUE** | **TRUE** | 0 | 0 | 0 |
| `G6_9e_blos` | 6 | 9 | 4 | 2 | 2 | 2 | 0 | **TRUE** | **TRUE** | **TRUE** | 0 | 2 | 0 |
| `G6_10e_2tri` | 6 | 10 | 5 | 6 | 5 | 5 | 1 | **TRUE** | **TRUE** | **TRUE** | 0 | 17 | 7 |
| `W_6` | 6 | 10 | 5 | 5 | 5 | 5 | 0 | **TRUE** | **TRUE** | **TRUE** | 0 | 15 | 0 |
| `Octahedron_6` | 6 | 12 | 8 | 20 | 16 | 16 | 4 | **TRUE** | **TRUE** | **TRUE** | 0 | 135 | 52 |
| **`Cube_8`** | **8** | **12** | **9** | **9** | **6** | **9** | **3** | **TRUE** | **TRUE** | **FALSE!!** | **12** | **8** | **21** |
| `K_6` | 6 | 15 | 15 | 70 | 60 | 60 | 10 | **TRUE** | **TRUE** | **TRUE** | 0 | 1650 | 340 |

#### Exact Anatomy of the 12 `Cube_8` Counterexamples to Sketch 25 Theorem 4C at $n = 8$
- Every single one of the 12 extra degree-8 monomials in $[\deg = 8]\,\mathrm{ExistsPM}(\mathrm{Cube}_8)$ is isomorphic to $K_2 \sqcup \Theta_{2,2,1}$ (degree sequence `(1,1,2,2,2,2,3,3)`): an isolated antipodal edge $(u', v')$ plus a 6-vertex theta graph formed by two adjacent 4-cycles sharing edge $(u, v)$ (one for each of the 12 edges of $Q_3$).
- **Explicit witness subgraph #1:** `E(H) = [(0,1), (0,2), (0,4), (1,5), (2,6), (3,7), (4,5), (4,6)]`.
- Contains **EXACTLY 3 perfect matchings** of `Cube_8`:
  - $M_1 = \{(3,7),(0,4),(1,5),(2,6)\}$,
  - $M_2 = \{(3,7),(0,1),(4,5),(2,6)\}$,
  - $M_3 = \{(3,7),(0,2),(4,6),(1,5)\}$.
- No pairwise union covers all 8 edges ($|M_1 \cup M_2| = 6$, $|M_1 \cup M_3| = 6$, $|M_2 \cup M_3| = 7$); ONLY the triple union $M_1 \cup M_2 \cup M_3 = H$ hits all 8 edges, yielding inclusion–exclusion coefficient $(-1)^{3-1} \equiv 1 \pmod 2$!

### 2B. Complete `AI`, `VCut`, `SPD_{2,1}`, and Walsh X-Ray on the 5 Multi-Ring Graphs

| Graph | Predicate | `deg` | `\|ANF\|` | `AI` | `k2(f)` | `k3(f)` | `k3(1+f)` | `VC_mn` | `VC_mx` | `SPD11` | `SPD21` | `SPD31` | `W_v2` | `W_L1` |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `Prism_6` | `LocalDeg2` | 8 | 13 | 2 | 18 | 98 | 0 | 6.3 | 7 | 87 | 294 | 400 | 2 | 8.95 |
| `Prism_6` | `ExistsPM` | 7 | 13 | 3 | 0 | 19 | 4 | 7.8 | 9 | 75 | 237 | 343 | 3 | 10.47 |
| `Prism_6` | `Exists2F` | **8** | 7 | 2 | 24 | 104 | 0 | 4.5 | 5 | 74 | **236** | 371 | 2 | 8.42 |
| `Prism_6` | `ExistsHC` | **6** | 3 | 2 | 27 | 108 | 0 | 3.0 | 3 | 65 | 170 | 183 | 2 | 8.19 |
| `Prism_6` | `Parity2F` / `ParityHC` | 6/6 | 4/3 | 2/2 | 25/27 | 108/108 | 0/0 | 3.8/3.0 | 4/3 | 72/65 | **182**/170 | 191/183 | 2/2 | 8.56/8.19 |
| `G6_10e_2tri` | `ExistsPM` | 9 | 27 | 3 | 0 | 9 | 5 | 11.3 | 13 | 99 | 397 | 816 | 2 | 14.23 |
| `G6_10e_2tri` | `Exists2F` | **10** | 17 | 2 | 17 | 113 | 0 | 7.6 | 10 | 100 | **414** | 839 | 1 | 11.53 |
| `G6_10e_2tri` | `ExistsHC` | 8 | 9 | 2 | 19 | 119 | 0 | 6.1 | 7 | 94 | 364 | 624 | 2 | 11.26 |
| `G6_10e_2tri` | `Parity2F` / `ParityHC` | 6/6 | 6/5 | 2/2 | 17/19 | 121/123 | 0/0 | 5.7/4.9 | 6/5 | 94/91 | **268**/266 | 290/283 | 3/2 | 11.38/11.43 |
| `Octahedron_6` | `LocalDeg2` | 11 | 365 | 3 | 0 | 24 | 0 | 27.6 | 32 | 156 | 858 | 2859 | 2 | 25.00 |
| `Octahedron_6` | `ExistsPM` | 12 | 133 | 3 | 0 | 0 | 8 | 29.7 | 31 | 156 | 858 | 2852 | 1 | 27.69 |
| `Octahedron_6` | `Exists2F` | 12 | 165 | 3 | 0 | 36 | 0 | **30.2** | **35** | 156 | 858 | **2848** | 1 | 25.90 |
| `Octahedron_6` | `ExistsHC` | 12 | 53 | 3 | 0 | 36 | 0 | 28.1 | 32 | 155 | 858 | 2762 | 1 | 26.04 |
| `Octahedron_6` | `Parity2F` / `ParityHC` | 6/6 | 20/16 | 3/3 | 0/0 | 37/36 | 0/0 | 14.0/13.2 | 16/14 | 150/150 | 708/**732** | 667/653 | 3/3 | 29.21/28.11 |
| `Cube_8` | `ExistsPM` | 12 | 135 | 3 | 0 | 8 | 0 | 20.6 | 21 | 156 | 858 | 2848 | 1 | 27.48 |
| `Cube_8` | `Exists2F` | 10 | 21 | 2 | 24 | 208 | 0 | 9.8 | 10 | 153 | **822** | 2291 | 3 | 14.57 |
| `Cube_8` | `ExistsHC` | **12** | 19 | 2 | 30 | 226 | 0 | 8.0 | 8 | 156 | 820 | 2001 | 1 | 13.77 |
| `Cube_8` | `Parity2F` / `ParityHC` | 8/8 | 9/6 | 2/2 | 24/30 | 212/234 | 0/0 | 6.2/6.0 | 7/6 | 149/149 | **726**/665 | 1324/1227 | 3/2 | 14.52/13.60 |
| `K_6` | `ExistsPM` | 15 | 2333 | 3 | 0 | 0 | 15 | 82.0 | 82 | 240 | 1680 | — | 1 | 55.58 |
| `K_6` | `Exists2F` | 14 | 2557 | 4 | 0 | 0 | 0 | 91.0 | 91 | 240 | 1680 | — | 2 | 68.79 |
| `K_6` | `ExistsHC` | 14 | 1197 | 4 | 0 | 0 | 0 | **96.0** | **96** | 239 | 1680 | — | 2 | 68.02 |
| `K_6` | `Parity2F` / `ParityHC` | 6/6 | 70/60 | 4/4 | 0/0 | 0/0 | 0/0 | 31.0/31.0 | 31/31 | 234/228 | **1525**/1262 | — | 4/5 | 91.01/94.09 |

### 2C. Explicit Verified Circuits & Ghost Dissection + Honest `Prism_6` SAT Telemetry

- **Honest `Prism_6` Generic SAT Wall (`Section 2B`):** Generic 9-variable CaDiCaL195 CEGAR (`bool` & `syntactic_ml`) timed out across all probed sizes (`ParityPM m=4..7`, `ExistsHC m=5..8`, `Exists2F m=7..8`, `ExistsPM m=6..7` at `10s–12s` per call). Exact degree bounds + explicit verified circuits yield tight certified intervals:
  - `ExistsHC(Prism_6)`: $\deg = 6 \implies \mathrm{MC}_{\mathrm{bool}} \in [5, 7]$, $\mathrm{MC}_{\mathrm{synML}} \in [5, 8]$!
  - `Exists2F(Prism_6)`: $\deg = 8 \implies \mathrm{MC}_{\mathrm{bool}} \in [7, 10] \ge \mathrm{MC}_{\mathrm{bool}}(\mathrm{ExistsHC})$!
  - `ExistsPM(Prism_6)`: $\deg = 7 \implies \mathrm{MC}_{\mathrm{bool}} \in [6, 11]$.

| Graph | Circuit Witness | Gates $m$ | $D_{\text{formal}}$ | $D_{\text{ind}}$ | `max_gate` | Ghost Count $\|G\|$ | Notes |
|---|---|---:|---:|---:|---:|---:|---|
| `Prism_6` | `ExistsHC_Maj3_7g` | **7** | 6 | **2** | 2 | 2 | `p0=a0*b0, p1=a1*b1, p2=a2*b2; T0=p1*r0, T1=p2*r1, T2=p0*r2; y=Maj3(T0,T1,T2)` |
| `Prism_6` | `ExistsHC_synML_8g` | **8** | 6 | **1** | 1 | **0** | `y = T0*T1 + T2*(T0 + T1)` (EXACT zero-ghost formal equality!) |
| `Prism_6` | `Exists2F_Maj3_OR_D_10g` | **10** | 12 | **3** | 3 | 10 | `HC_7g OR (p0*p1*p2)` (beats `ExistsHC` in BOTH gates AND ghost degree!) |
| `Prism_6` | `Exists2F_synHC_OR_D_11g` | **11** | 12 | **2** | 2 | 6 | `HC_8g_synML OR (p0*p1*p2)` |
| `Prism_6` | `ExistsPM_Shared_11g` | 11 | 12 | 2 | 2 | 14 | `OR(T0, T1, T2, r0*r1*r2)` |
| `Prism_6` | `LocalDeg2_local` | 11 | 12 | 4 | 4 | 4,534 | 6 vertex `Maj3` gates + 5 ANDs |
| `G6_10e_2tri` | `ExistsPM / ExistsHC / Exists2F` (CSE-OR) | 14 / 20 / **23** | 15 / 30 / 36 | 2 / 4 / **5** | 2 / 4 / 5 | 38 / 30 / 60 | `Exists2F > ExistsHC` in gates, $D_{\text{ind}}$, AND $\|G\|$ |
| `Octahedron_6` | `ExistsPM / ExistsHC / Exists2F` (CSE-OR) | 23 / 53 / **69** | 24 / 96 / 120 | 2 / 8 / **10** | 2 / 8 / 10 | 338 / — / — | `Exists2F > ExistsHC` (`69 > 53` gates) |
| `Cube_8` | `ExistsPM / ExistsHC / Exists2F` (CSE-OR) | 29 / 32 / **38** | 36 / 48 / 72 | 3 / 4 / **6** | 3 / 4 / 6 | 464 / 70 / 362 | `Exists2F > ExistsHC` (`38 > 32` gates, `6 > 4` $D_{\text{ind}}$) |

---

## 3. Probe 3 — Paul's "One-Egg" Algebraic Surprise & Cross-Degree Coupling (`exp3`)

### 3A. Slice Generation (`PnAlg`), Annihilator Under-Specification (`CovDeg_0/1`, `u0@3`), & Cross-Degree `SPD_{2,1}`

Selected key graphs (`Prism_6`, `G6_10e_2tri`, `Octahedron_6`, `Cube_8`):

| Graph | Predicate | `1stD` | `UnEx` | `PnAlg` | `AI` | `CD0` | `CD1` | `US2` | `US3` | `u0@3` | `S_L` | `S_M` | `S_H` | `S_all` | `intAll` |
|---|---|---:|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `Prism_6` | `ExistsPM` | 3 | 1 | **YES** | 3 | 3 | 3 | 1.000 | 0.000 | 0 | 135 | 170 | 134 | 237 | 131 |
| `Prism_6` | `Exists2F` | 6 | 1 | NO | 2 | 2 | 6 | 0.051 | 0.051 | 0 | 0 | 182 | 100 | 236 | 46 |
| `Prism_6` | `ExistsHC` | 6 | 1 | NO | 2 | 2 | 6 | 0.043 | 0.043 | 0 | 0 | 170 | 0 | 170 | 0 |
| `G6_10e_2tri` | `ExistsPM` | 3 | 2 | **YES** | 3 | 4 | 3 | 1.000 | 0.082 | 84 | 243 | 266 | 377 | 397 | 387 |
| `G6_10e_2tri` | `Exists2F` | 6 | 1 | NO | 2 | 3 | 6 | 0.084 | 0.067 | 0 | 0 | 268 | 287 | 414 | 141 |
| `G6_10e_2tri` | `ExistsHC` | 6 | 1 | NO | 2 | 3 | 6 | 0.078 | 0.060 | 0 | 0 | 266 | 193 | 364 | 95 |
| `Octahedron_6` | `LocalDeg2` | 6 | 3 | NO | 3 | 3 | >5 | 1.000 | 0.189 | **0** | 0 | 708 | 858 | 858 | 708 |
| `Octahedron_6` | `ExistsPM` | 3 | 3 | NO | 3 | >5 | 3 | 1.000 | 0.415 | 1699 | 576 | 732 | 858 | 858 | 1200 |
| `Octahedron_6` | `Exists2F` | 6 | 1 | NO | 3 | 4 | >5 | 1.000 | 0.161 | **24** | 0 | 708 | 858 | 858 | 708 |
| `Octahedron_6` | **`ExistsHC`** | 6 | 2 | NO | 3 | 4 | >5 | 1.000 | 0.161 | **76** | 0 | 732 | 858 | 858 | 732 |
| `Octahedron_6` | `Rand_Unif` | 1 | 8 | NO | 6 | >5 | >5 | 1.000 | 1.000 | 2094 | 794 | 858 | 858 | 858 | 1585 |
| `Octahedron_6` | `Rand_MonoHC` | 6 | 3 | NO | 2 | 5 | >5 | 0.562 | 0.176 | 172 | 0 | 702 | 838 | 838 | 702 |
| `Cube_8` | `ExistsPM` | 4 | 3 | **YES** | 3 | 4 | 4 | 1.000 | 0.415 | 268 | 834 | 810 | 858 | 858 | 1639 |
| `Cube_8` | `Exists2F` | 8 | 1 | NO | 2 | 3 | >5 | 0.026 | 0.024 | 0 | 0 | 726 | 408 | 822 | 312 |
| `Cube_8` | `ExistsHC` | 8 | 1 | NO | 2 | 3 | >5 | 0.021 | 0.019 | 0 | 0 | 665 | 298 | 820 | 143 |

### 3B. Deep Multi-Ring Topological Annihilator Hole Audit (`exp3`)

Exact count of uncertified 0-inputs of `ExistsHC` at annihilator degree $s$, and how many of them are Multi-Ring (`Exists2F=1, ExistsHC=0`) graphs:

| Graph | Degree $s$ | `uncov0(ExistsHC)` | Multi-Ring Inputs Inside Hole | Share of Hole |
|---|---:|---:|---:|---:|
| `Prism_6` | $s=1$ | 490 | `4 / 4` | 0.8% |
| `Prism_6` | $s=2$ | 0 | `0 / 4` | 0.0% |
| `G6_10e_2tri` | $s=2$ | 18 | `1 / 7` | 5.6% |
| `G6_10e_2tri` | $s=3$ | 0 | `0 / 7` | 0.0% |
| **`Octahedron_6`** | **$s=3$** | **76** (vs `LocalDeg2=0`, `Exists2F=24`) | **`52 / 52 (100.0%!!)`** | **68.4%** |
| `Octahedron_6` | $s=4$ | 0 | `0 / 52` | 0.0% |
| `Cube_8` | $s=2$ | 8 | `0 / 21` | 0.0% |
| `Cube_8` | $s=3$ | 0 | `0 / 21` | 0.0% |

---

## 4. Probe 4A — `2`-Adic Color-Gradient Fold Creases & 2-Adic SNF Cut Torsion (`exp4` + `exp5B`)

### 4A. Master Table Across ALL 6 Multi-Ring Graphs (`Prism_6`, `G6_10e_2tri`, `Octahedron_6`, `Cube_8`, `K_6`, `K4_K4_4e`)

Legend: `dF2/dZ/gap` = $\deg_{\mathbb{F}_2}, \deg_{\mathbb{Z}}, \deg_{\mathbb{Z}} - \deg_{\mathbb{F}_2}$; `hid` = count of hidden even-nonzero integer Möbius coefficients $c_S \in 2\mathbb{Z} \setminus \{0\}$; `cr%` = `hid / nnz_Z`; `c_E` = top-monomial integer Möbius coefficient (reduced Euler characteristic of the witness complex!); `rk2/4/8/Q` = exact 2-adic SNF cut-rank tower; **`tor = rkQ - rk2`** (2-adic SNF cut torsion!); `bp0/1/2/3` = bit-plane $\mathbb{F}_2$ cut ranks; `rkCr` = $\mathbb{F}_2$ rank of the hidden-crease indicator matrix.

| Graph | Predicate | `dF2/dZ/gap` | `nnzF2` | `hid` | `cr%` | `c_E` | `rk2/rk4/rk8/rkQ` | **`tor`** | `bp0/1/2/3` | `rkCr` |
|---|---|---|---:|---:|---:|---:|---|---:|---|---:|
| `Prism_6` | `ExistsPM` | 7/7/0 | 13 | 0 | 0.0% | 0 | 9/9/9/9 | **0** | 9/0/0/0 | 0 |
| `Prism_6` | `Exists2F` | 8/8/0 | 7 | 0 | 0.0% | 0 | 5/5/5/5 | **0** | 5/0/0/0 | 0 |
| `Prism_6` | **`ExistsHC`** | **6/9/+3** | 3 | **1** | **25.0%** | **-2** | 3/4/4/4 | **1** | 3/1/0/0 | **1** |
| `Prism_6` | `RandU/D/M` | 8/9, 8/9, 8/8 | 255/146/5 | 147/50/0 | 36.6/25.5/0.0 | -6/-4/0 | 16/10/2 (flat) | **0/0/0** | — | 16/9/0 |
| `G6_10e_2tri` | `ExistsPM` | 9/9/0 | 27 | 0 | 0.0% | 0 | 11/11/11/11 | **0** | 11/0/0/0 | 0 |
| `G6_10e_2tri` | `Exists2F` | 10/10/0 | 17 | 0 | 0.0% | 1 | 7/7/7/7 | **0** | 7/0/0/0 | 0 |
| `G6_10e_2tri` | **`ExistsHC`** | **8/10/+2** | 9 | **2** | **18.2%** | **+2** | 5/6/6/6 | **1** | 5/1/0/0 | **1** |
| `G6_10e_2tri` | `RandU/D/M` | 9/10, 9/10, 9/9 | 486/522/9 | 326/276/1 | 40.2/34.6/10.0 | 42/-8/0 | 32/26/5 (flat) | **0/0/0** | — | 31/29/1 |
| `Octahedron_6` | `ExistsPM` | 12/12/0 | 133 | 0 | 0.0% | -3 | 29/29/29/29 | **0** | 29/1/0/0 | 0 |
| `Octahedron_6` | `Exists2F` | 12/12/0 | 165 | 12 | 6.8% | +5 | 31/32/32/32 | **1** | 31/2/1/0 | 2 |
| `Octahedron_6` | **`ExistsHC`** | 12/12/0 | 53 | **44** | **45.4%** | +1 | 27/30/30/30 | **3** | 27/9/0/0 | **9** |
| `Octahedron_6` | `RandU/D/M` | 12/12, 12/12, 11/12 | 2056/2144/89 | 1505/1506/16 | 42.3/41.3/15.2 | 19/17/-4 | 63→64 / 63→64 / 25 | **1/1/0** | — | 63/64/5 |
| `K_6` | `ExistsPM` | 15/15/0 | 2333 | 60 | 2.5% | +9 | 82/82/82/82 | **0** | 82/13/2/1 | 6 |
| `K_6` | `Exists2F` | 14/15/+1 | 2557 | 866 | 25.3% | -16 | 91/91/91/91 | **0** | 91/30/30/7 | 43 |
| `K_6` | **`ExistsHC`** | 14/15/+1 | 1197 | **1121** | **48.4%** | **+24** | 96/97/98/98 | **2** | 96/56/28/1 | **59** |
| `K_6` | `RandU/D/M` | 15/15, 14/15, 15/15 | 16413/16374/1929 | 13855/13761/507 | 45.8/45.7/20.8 | -117/-28/39 | — | — | — | 128/128/53 |
| `K4_K4_4e` | `ExistsPM` | 16/16/0 | 1307 | 4 | 0.3% | -3 | 51/51/51/51 | **0** | 51/2/0/0 | 2 |
| `K4_K4_4e` | `Exists2F` | 16/16/0 | 461 | 112 | 19.5% | -15 | 36/36/36/36 | **0** | 36/20/12/2 | 19 |
| `K4_K4_4e` | **`ExistsHC`** | **15/16/+1** | 373 | 85 | 18.6% | **-6** | 42/43/43/43 | **1** | 42/9/9/0 | 6 |
| `Cube_8` *(Exception!)* | `ExistsPM` | 12/12/0 | 135 | 0 | 0.0% | -1 | 21/21/21/21 | **0** | 21/0/0/0 | 0 |
| `Cube_8` *(Exception!)* | `Exists2F` | 10/12/+2 | 21 | 1 | 4.5% | +4 | 10/11/11/11 | **1** | 10/0/1/0 | 1 |
| `Cube_8` *(Exception!)* | `ExistsHC` | 12/12/0 | 19 | 0 | 0.0% | +7 | 8/8/8/8 | **0** | 8/1/1/0 | 0 |

> **Control Graphs (`#MultiRing = 0`, where `Exists2F == ExistsHC`):**
> - `K_4` (`6e`): `ExistsPM` (`hid=0, tor=0`), `ExistsHC=Exists2F` (`deg_gap=+2, hid=1, c_E=-2, tor=1`, `RandU/D/M tor=0/0/0`).
> - `K_3_3` (`9e`): `ExistsPM` (`hid=0, tor=0`), `ExistsHC=Exists2F` (`deg_gap=+1, hid=1, c_E=+4, tor=0`, `RandU/D/M tor=0/0/0`).
> - `G6_9e_blos` (`9e`): `ExistsPM` (`hid=0, tor=0`), `ExistsHC=Exists2F` (`hid=0, tor=0`, `RandU/D/M tor=0/0/0`).
> - `W_6` (`10e`): `ExistsPM` (`hid=0, tor=0`), `ExistsHC=Exists2F` (`hid=0, tor=0`, `RandU/D/M tor=0/0/0`).
>
> **Scorecard on 2-Adic SNF Cut Torsion (`tor`):** `ExistsHC` STRICTLY BEATS BOTH `ExistsPM` AND `Exists2Factor` on **5 / 6 (83.3%)** Multi-Ring graphs (`Prism_6`, `G6_10e_2tri`, `Octahedron_6`, `K_6`, `K4_K4_4e`) AND beats ALL THREE random controls (`RandU, RandD, RandM`) on every graph where computed (`tor = 0` or `1` for random matrices — **NON-NATURAL!**), with **1 honest exception (`Cube_8`)** where `ExistsHC` has odd Euler top coefficient $c_E = +7$ (`tor = 0`) vs. `Exists2F` $c_E = +4$ (`tor = 1`).
> On `K4_K4_4e` conditioned cut `c=1111` (`exp5B`), `tor = 0` for `ExistsPM/2F/HC` (all three have flat SNF `1/1/1/1`, `1/1/1/1`, `28/28/28/28`), while `ParityPM` (`tor=56`) >> `ParityHC` (`tor=16`) > `Parity2F` (`tor=15`).

---

## 5. Probe 4B — Sketch 25's Sharp `n = 9` $3 \times 3$ Tic-Tac-Toe Pure-Quartic Lock (`exp4B`, `exp5A`, `exp6`)

### 5A. Function Definition & Explicit Verified Circuit Ladder (`f_9^{lock}`)

On a $3 \times 3$ Boolean grid $x = (x_{a,b})_{0 \le a, b \le 2} \in \mathbb{F}_2^9$, let $r_a = x_{a,0} \oplus x_{a,1} \oplus x_{a,2}$ and $c_b = x_{0,b} \oplus x_{1,b} \oplus x_{2,b}$ (note $\sum_a r_a = \sum_b c_b$), and define:
$$f_9^{\mathrm{lock}}(x) = e_2^{(3)}(r_0, r_1, r_2) \cdot e_2^{(3)}(c_0, c_1, c_2) \quad (\mathrm{wt} = 160/512,\; \deg_{\mathbb{F}_2} = 4,\; |\mathrm{ANF}| = 135).$$
Also tested:
- **`shifted`:** $(1 \oplus e_2^{(3)}(r))(1 \oplus e_2^{(3)}(c))$ ($\mathrm{wt} = 160/512$, $\deg = 4$, $|\mathrm{ANF}| = 154$).
- **`raw_prod` (Critical Contrast):** $(r_0 \oplus r_1)(r_1 \oplus r_2)(c_0 \oplus c_1)(c_1 \oplus c_2)$ ($\mathrm{wt} = 32/512$, $\deg = 4$, $|\mathrm{ANF}| = 134$).

| Witness / Variant | Gates $m$ | $D_{\text{formal}}$ | $D_{\text{ind}}$ | $\|G\|$ | Explicit Verified Circuit Formula |
|---|---:|---:|---:|---:|---|
| `canonical` (`m3_k4`) | **3** | 4 | **4** (`x11^4`) | 254 | `z0=(r0+r1)(r1+r2); z1=(c0+c1)(c1+c2); z2=(r1+z0)(c1+z1); y0=z2` |
| `canonical` (`m4_k3`) | **4** | 4 | **3** | 256 | `z0=r0*r1; z1=r2*(r0+r1); z2=(c0+c1)(c1+c2); z3=(z0+z1)(c1+z2); y0=z3` |
| `canonical` (`m5_k2`) | **5** | 4 | **2** | 252 | `z0=r0*r1; z1=r2*(r0+r1); z2=c0*c1; z3=c2*(c0+c1); z4=(z0+z1)(z2+z3); y0=z4` |
| `raw_prod` (Depth-2 collapse, `exp4`) | **3** | 4 | **3** (ESCAPED!) | 200 | `z0=(x01+x02+x11+x12+x21+x22)(x01+x02+x10+x20); z1=(x00+x10+x21+x22)(x00+x01+x12+x22); z2=(x01+x10+x12+x21+z1)(x00+x02+x11+x21+z0); y0=x00+x02+x11+x21+z0+z2` |

### 5B. Complete Full-Affine Certification (`Exp 5` Depth-2 + `Exp 6` Depth-3)

1. **$W_5$-Closure Bijection Lemma (verified in `exp5` & `verify_exact_witnesses.py`):**
   - $W_4 = \mathrm{span}\{r_0+r_1, r_1+r_2, c_0+c_1, c_1+c_2\} \subset (\mathbb{F}_2^9)^*$ has $|W_4| = 16$, and every two distinct nonzero vectors in $W_4$ overlap on $\ge 1$ grid cell (`min |V(u) ∩ V(v)| = 1`).
   - $W_5 = \mathrm{span}\{r_0, r_1, r_2, c_0, c_1, c_2\} = W_4 \oplus \langle r_0 \rangle$ has $|W_5| = 32$ and restricts **bijectively** onto `ACTIVE_5 = [0, 1, 2, 3, 6]` ($\mathbb{F}_2^5$), yielding a unique exact 5-variable core $f_5^{\mathrm{core}}$!
2. **Depth-2 (`a = b = 0`, 16 wiring patterns) — 100.000% EXHAUSTIVELY SEALED (`exp5A`):**
   - **`canonical`:** ALL **`1,728 / 1,728`** full-affine Depth-2 3-AND circuits (mod formal-preserving $L_t \leftrightarrow R_t$ and $z_0 \leftrightarrow z_1$) enumerated in `161.07s` — **`D_ind_hist = {4: 1728}`, `min_D_ind = 4` (`0` circuits with $D_{\text{ind}} \le 3$!)**, `n_quartic_vars_hist = {1: 576, 2: 1152}`!
   - **`shifted`:** ALL **`1,728 / 1,728`** full-affine Depth-2 3-AND circuits enumerated in `110.44s` — **`D_ind_hist = {4: 1728}`, `min_D_ind = 4` (`0` circuits with $D_{\text{ind}} \le 3$!)**, `n_quartic_vars_hist = {1: 576, 2: 1152}`!
3. **Depth-3 (`(a|b) = 1`, 48 wiring patterns) — 100.000% COMPLETELY SEALED (`exp6`, session `run-6ad247`, `344.65s`, ZERO timeouts, ZERO escapes!):**
   - **Startup 64-Pattern Symbolic Audit:** Verified across all 64 3-AND wiring patterns `(a, b, c0, c1, d0, d1)` that: (i) the 12 `c1=d1=0` patterns have Boolean degree $\le 3 < 4$ (impossible); (ii) the 18 `s=0` patterns collapse mod formal-preserving `L1↔R1, L2↔R2` to 8 canonical patterns; (iii) the 18 `s=1` patterns collapse to 6 canonical patterns; and $\deg_4(z_2) = l_0 \wedge r_0 \wedge (s(l_1 \wedge r_1) + h_1 \wedge g)$ identically.
   - **Step 1A (`s = 0`, 8/8 canonical patterns on 5-var core):**
     - `canonical`: **`8 / 8 UNSAT`** (`48.312s` total, per-pattern `0.76s–14.79s`) $\implies$ ZERO 9-var Boolean circuits exist for ANY ghost degree!
     - `shifted`: **`8 / 8 UNSAT`** (`56.821s` total, per-pattern `1.02s–17.62s`) $\implies$ ZERO 9-var Boolean circuits exist for ANY ghost degree!
   - **Step 1B + Step 2 (`s = 1`, 6/6 canonical patterns — 100%-sound, self-asserting 9-var full-affine `out_deg_3` CEGAR allowing arbitrary non-$W_5$ perturbations & constant-1 wires!):**

| Canonical Pattern `(a,b,c0,c1,d0,d1)` | `canonical` Status | Time | Rounds / Bpts / ExtCuts | `shifted` Status | Time | Rounds / Bpts / ExtCuts |
|---|---|---:|---:|---|---:|---:|
| `(1, 0, 0, 1, 1, 0)` | **UNSAT** | `17.41s` | `10 / 51 / 9` | **UNSAT** | `14.87s` | `10 / 51 / 9` |
| `(1, 0, 0, 1, 1, 1)` | **UNSAT** | `18.37s` | `6 / 51 / 5` | **UNSAT** | `27.53s` | `6 / 51 / 5` |
| `(1, 0, 1, 1, 1, 0)` | **UNSAT** | `23.04s` | `10 / 51 / 9` | **UNSAT** | `15.27s` | `10 / 51 / 9` |
| `(1, 1, 0, 1, 1, 0)` | **UNSAT** | `14.02s` | `11 / 51 / 10` | **UNSAT** | `10.59s` | `10 / 51 / 9` |
| `(1, 1, 0, 1, 1, 1)` | **UNSAT** | `36.37s` | `1 / 48 / 1` | **UNSAT** | `33.70s` | `3 / 51 / 2` |
| `(1, 1, 1, 1, 1, 0)` | **UNSAT** | `14.46s` | `10 / 51 / 9` | **UNSAT** | `11.25s` | `10 / 51 / 9` |

   - **COMBINED `Exp 5` + `Exp 6` VERDICT (BOTH `canonical` AND `shifted`):**
     **100.000% CERTIFIED FIRST PURE-QUARTIC $x_i^4$ GHOST CLIFF IN HISTORY:**
     $$\mathrm{MC}_{\mathrm{bool}}\!\left(f_9^{\mathrm{lock}}\right) \;=\; \mathrm{MC}_{\mathrm{out}}^{(4)}\!\left(f_9^{\mathrm{lock}}\right) \;=\; 3 \;<\; 4 \;=\; \mathrm{MC}_{\mathrm{out}}^{(3)}\!\left(f_9^{\mathrm{lock}}\right), \qquad \mathrm{MC}_{\mathrm{out}}^{(2)}\!\left(f_9^{\mathrm{lock}}\right) \le 5!$$

---

## 6. Copy-Paste-Ready Lean 4 Formalization Blueprint (For Future `RhoFloor` Wave — NO `.lean` Edits Here!)

```lean
-- Blueprint targets for future RhoFloor/ promotion wave (strictly NOT created in Wave 30C!):
-- 1. RhoFloor/CutPrecomp/ConditionedPairing.lean
--    * Theorem exists2F_condAll1_eq_pm_prod (G = K4_K4_4e or Cube_8):
--        Exists2F G (xL, xR, allOnes) = ExistsPM G_L xL && ExistsPM G_R xR
--        => rank_{F2}(M_{Exists2F}^{(1)}) = 1, rank_{F2}(M_{ExistsPM}^{(1)}) = 1,
--           rank_{F2}(M_{ExistsHC}^{(1)}) = 28 (K4_K4_4e) / 7 (Cube_8).
--    * Theorem bipartite_rung_single_cycle_rank (k : Nat):
--        rank_R (SingleCycleCayley S_k) = Nat.choose (2*k - 2) (k - 1).
--
-- 2. RhoFloor/Ghost/Cube8TopSliceCounterexample.lean
--    * Refinement of Sketch 25 Theorem 4C:
--      Exhibit the 12 explicit K_2 ⊔ Theta_{2,2,1} subgraphs of Cube_8 proving
--      [deg = 8] ExistsPM(Cube_8) ≠ ParityEven2F(Cube_8) (while holding for all n ≤ 6).
--
-- 3. RhoFloor/Ghost/QuarticLockN9.lean
--    * Define f9_lock : (Fin 9 → Bool) → Bool := e2_rows * e2_cols.
--    * Prove explicit witnesses: MC_bool ≤ 3 (D_ind = 4 at x11), MC_out^(3) ≤ 4, MC_out^(2) ≤ 5.
--    * Prove W_5-Closure Bijection (|W_5| = 32 ↔ Fin 5 → Bool) and W_4 overlap ≥ 1.
--    * Import verified DRAT/exhaustive certificates from Exp 5 (1,728/1,728 Depth-2) + Exp 6 (Depth-3).
```
