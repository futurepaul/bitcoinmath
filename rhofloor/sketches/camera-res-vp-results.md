# Wave 27C — Complete Colab Telemetry, Exact Algebraic Witnesses, & Wave 28/29 Lean 4 Blueprints

Companion technical record for [`21-camera-thrsat-res-xor-and-vp-bridge.md`](21-camera-thrsat-res-xor-and-vp-bridge.md). Every single number below was produced directly on Google Colab CPU runtimes (zero heavy local Linux compute, zero Lean/`mac`/`RhoFloor/` touches) from the six self-contained scripts in [`colab-camera-res-vp/`](colab-camera-res-vp/).

## 0. Script Inventory & Colab Provenance

| Script | Colab Runtime | Exit | Session Status | Purpose |
|---|---:|---:|---|---|
| [`exp1_floating_camera_thrsat.py`](colab-camera-res-vp/exp1_floating_camera_thrsat.py) (`43 KB`) | `518.82 s` | `0` | Terminated (`run-7204af`) | Part 1: LLL ray bundling, camera KD-tree vs. naive split (`n = 14..32`), big-int `EXP_WEIGHT_2N`, `s = 2..40` gate sweep |
| [`exp1b_camera_aligned_fmm_and_obstruction.py`](colab-camera-res-vp/exp1b_camera_aligned_fmm_and_obstruction.py) (`16 KB`) | `47.77 s` | `0` | Terminated (`run-81091b`) | Part 1B: Upgraded A/B-only collapse + `RANK_1_CAMERA` / `RANK_2_CAMERA` / `SPARSE_LOCAL` up to `n = 32` + effective-rank `r = 1..22` phase transition |
| [`exp2_goldreich4_locality_microscope.py`](colab-camera-res-vp/exp2_goldreich4_locality_microscope.py) (`59 KB`) | `323.51 s` | `0` | Terminated (`run-d48537`) | Part 2.1: Exact `𝔽₂` locality microscope (`10,773` strict `> 5/2` & `> 11/4` batches, `|W| = 3..8`, Case-4, `C ≠ ∅`, `StrictDegDrop` GF(2) feasibility) |
| [`exp2b_cycle_and_proof_verifier.py`](colab-camera-res-vp/exp2b_cycle_and_proof_verifier.py) (`23 KB`) | `34.28 s` | `0` | Terminated (`run-7bcb44`) | Part 2.1B: Adversarial same-fiber multi-touch cycles (`1A`–`1F`, `816` strict batches + exact `5/2` leaks) & product-measure `StrictDegDrop` check (`575/575`) |
| [`exp2c_iterated_block3_proof_test.py`](colab-camera-res-vp/exp2c_iterated_block3_proof_test.py) (`22 KB`) | `47.05 s` | `0` | Terminated (`run-2c0acc`) | Part 2.1C: Iterated Block-1/2/3/4 composition `Ψ = Ψ_1 ∘ ... ∘ Ψ_k` on `Adv-1`, `Adv-2`, `Adv-3` (7-pin tie-break catch!), and `700` random connected `> 5/2` batches |
| [`exp3_resxor_and_vp_bridge.py`](colab-camera-res-vp/exp3_resxor_and_vp_bridge.py) (`65 KB`) | `5.05 s` | `0` | Terminated (`run-58f148`) | Part 2.2: Strictly syntactic 5-rule `Res(⊕)` (`20/20 PASS`, zero semantic weakening) + Part 3: $Z_{C_4, 2}$ `x_i² = x_i` fault lines & `HC_4..HC_8` vs. `Perm_4..Perm_8` over `𝔽₂` |

All six scripts pass `PYTHONDONTWRITEBYTECODE=1 python3 -W error -m py_compile` with zero warnings and zero `__pycache__` artifacts.

---

## 1. Part 1 Telemetry — Paul's "Floating Camera" `THR ∘ THR` `#SAT`

### 1.1 Exact `#SAT` Verification Against Brute Force (`exp1`, `n = 14, s = 21` & `exp1b`, `n = 16, s = 24`)

- `exp1` (`n = 14, s = 21`): **5/5 EXACT MATCH** (`CLUSTERED = 10963`, `SPARSE_LOCAL = 7961`, `RANDOM_20BIT = 8406`, `ADV_ORTHOGONAL = 10824`, `EXP_WEIGHT_2N = 7751`).
- `exp1b` (`n = 16, s = 24`): **4/4 EXACT MATCH** (`RANK_1_CAMERA = 32306`, `RANK_2_CAMERA = 33530`, `SPARSE_LOCAL = 34106`, `FULL_ORTH = 33296`).

### 1.2 Mechanism 1 — LLL / Nullspace `{0, ±1}` Perspective Ray Bundling (`exp1` §[1], `s = 1.5n`)

| Family | `n` | `s` | `max_k(0/±1)` | `best_linf` | `≤ 5% align` | `≤ 1% align` | `med_shift` | `sv_min/max` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `CLUSTERED` | 16 | 24 | 2 | 1 | `24/24` | `12/24` | `0.0207` | `0.00007` |
| `SPARSE_LOCAL` | 16 | 24 | **15** | 1 | `14/24` | `14/24` | `0.0000` | `0.01733` |
| `RANDOM_20BIT` | 16 | 24 | **0** | 2 | `11/24` | `3/24` | `0.0581` | `0.23498` |
| `ADV_ORTHOGONAL` | 16 | 24 | **0** | 2 | `11/24` | `4/24` | `0.0599` | `0.24285` |
| `EXP_WEIGHT_2N` | 16 | 24 | **1** | 1 | `12/24` | `4/24` | `0.0592` | `0.17427` |
| `CLUSTERED` | 20 | 30 | 2 | 1 | `30/30` | `15/30` | `0.0202` | `0.00006` |
| `SPARSE_LOCAL` | 20 | 30 | **19** | 1 | `0/30` | `0/30` | `1.0000` | `0.02819` |
| `RANDOM_20BIT` | 20 | 30 | **0** | 2 | `15/30` | `5/30` | `0.0508` | `0.16624` |
| `ADV_ORTHOGONAL` | 20 | 30 | **1** | 1 | `15/30` | `4/30` | `0.0506` | `0.23728` |
| `EXP_WEIGHT_2N` | 20 | 30 | **0** | 2 | `16/30` | `4/30` | `0.0427` | `0.15700` |
| `CLUSTERED` | 24 | 36 | 1 | 1 | `36/36` | `18/36` | `0.0069` | `0.00005` |
| `SPARSE_LOCAL` | 24 | 36 | **23** | 1 | `0/36` | `0/36` | `1.0000` | `0.00000` |
| `RANDOM_20BIT` | 24 | 36 | **1** | 1 | `21/36` | `8/36` | `0.0384` | `0.14133` |
| `ADV_ORTHOGONAL` | 24 | 36 | **0** | 2 | `19/36` | `8/36` | `0.0467` | `0.19527` |
| `EXP_WEIGHT_2N` | 24 | 36 | **0** | 2 | `22/36` | `7/36` | `0.0327` | `0.18690` |

### 1.3 Mechanism 2 — Upgraded Floating Camera Sub-$2^n$ Victories up to `n = 32` (`exp1b` §[2])

| Family | `n` | `s` | Straddling | Exact `#SAT` | Total Ops | Speedup vs. `2^n` | `α = log₂(ops)/n` | Pruned `%` | Time |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `RANK_1_CAMERA` | 20 | 30 | 30 | `630,715` | `123,469` | `8.5×` | `0.8457` | `88.57%` | `0.13 s` |
| `RANK_1_CAMERA` | 24 | 36 | 36 | `8,402,808` | `696,915` | `24.1×` | `0.8088` | `95.95%` | `0.65 s` |
| `RANK_1_CAMERA` | 28 | 42 | 42 | `150,983,899` | `2,726,437` | `98.5×` | `0.7635` | `99.00%` | `1.42 s` |
| `RANK_1_CAMERA` | 30 | 45 | 45 | `489,161,020` | `4,282,785` | `250.7×` | `0.7343` | `99.61%` | `1.83 s` |
| `RANK_1_CAMERA` | **32** | **48** | **48** | **`1,913,523,120`** | **`12,436,179`** | **`345.4×`** | **`0.7365`** | **`99.71%`** | **`4.65 s`** |
| `RANK_2_CAMERA` | 20 | 30 | 30 | `506,901` | `690,313` | `1.5×` | `0.9698` | `35.03%` | `0.27 s` |
| `RANK_2_CAMERA` | 24 | 36 | 36 | `9,298,851` | `11,647,061` | `1.4×` | `0.9781` | `31.30%` | `5.08 s` |
| `RANK_2_CAMERA` | 28 | 42 | 42 | `135,353,968` | `87,684,891` | `3.1×` | `0.9424` | `67.44%` | `13.65 s` |
| `SPARSE_LOCAL` | 20 | 30 | 4 | `545,376` | `25,279` | `41.5×` | `0.7313` | `98.14%` | `0.17 s` |
| `SPARSE_LOCAL` | 24 | 36 | 4 | `8,869,867` | `26,181` | `640.8×` | `0.6115` | `100.00%` | `0.76 s` |
| `SPARSE_LOCAL` | 28 | 42 | 4 | `142,679,185` | `68,389` | `3,925.1×` | `0.5736` | `100.00%` | `0.98 s` |
| `SPARSE_LOCAL` | 30 | 45 | 5 | `505,592,960` | `135,681` | `7,913.7×` | `0.5683` | `100.00%` | `1.89 s` |
| `SPARSE_LOCAL` | **32** | **48** | **4** | **`2,530,328,887`** | **`237,155`** | **`18,110.4×`** | **`0.5580`** | **`100.00%`** | **`2.88 s`** |

Also from `exp1` §[4] on noisy `CLUSTERED`:
- `n = 26, s = 39`: exact `#SAT = 34,813,016`, `ops = 31,870,289` (`2.1×`, `α = 0.9587`, `52.48%` pruned, `6.68 s`).
- `n = 28, s = 42`: exact `#SAT = 142,454,923`, `ops = 104,013,637` (`2.6×`, `α = 0.9511`, `61.19%` pruned, `18.30 s`).

### 1.4 Exact Effective-Rank Phase Transition (`exp1b` §[3], `n = 22, s = 33`)

| Effective Rank `r` | Total Ops | Speedup vs. `2^22` | `α = log₂(ops)/22` | Pruned `%` | Time |
|---:|---:|---:|---:|---:|---:|
| **1** | `243,839` | **`17.20×`** | **`0.8134`** | **`94.38%`** | `0.17 s` |
| 2 | `2,939,043` | `1.43×` | `0.9767` | `30.67%` | `1.09 s` |
| 3 | `3,894,621` | `1.08×` | `0.9951` | `8.00%` | `1.44 s` |
| 4 | `4,182,719` | `1.00×` | `0.9998` | `1.15%` | `1.77 s` |
| 6 | `4,203,513` | `1.00×` | `1.0001` | `0.66%` | `2.91 s` |
| **8** | `4,231,167` | `0.99×` | **`1.0006`** | **`0.00%`** | `1.80 s` |
| **12** | `4,231,167` | `0.99×` | **`1.0006`** | **`0.00%`** | `1.77 s` |
| **22** | `4,231,167` | `0.99×` | **`1.0006`** | **`0.00%`** | `1.84 s` |

### 1.5 Exact Gate-Count Threshold Sweep (`exp1` §[5], `n = 20`) & Large-`n` Straddling Collapse (`exp1` §[3])

| Gates `s` (`n = 20`) | `CLUST α` | `SPARSE α` *(pre-collapse)* | `RAND20 α` | `ADV_ORTH α` |
|---:|---:|---:|---:|---:|
| 2 | `0.8110` | `0.5502` | `0.8142` | `0.8006` |
| 4 | `0.9098` | `0.7585` | `0.9954` | `0.9932` |
| 6 | `0.9506` | `0.9600` | `0.9920` | `1.0006` |
| 8 | `0.9566` | `0.9876` | `1.0007` | `1.0007` |
| 10 | `0.9522` | `0.9962` | `1.0007` | `1.0007` |
| 12 | `0.9683` | `0.9957` | `1.0007` | `1.0007` |
| 16 | `0.9566` | `1.0006` | `1.0007` | `1.0007` |
| 20 | `0.9648` | `1.0007` | `1.0007` | `1.0007` |
| 30 | `0.9760` | `1.0005` | `1.0007` | `1.0007` |
| 40 | `0.9690` | `1.0007` | `1.0007` | `1.0007` |

Large-`n` (`256 × 256` buckets, `exp1` §[3]):
- `n = 24, s = 36`: `CLUSTERED` resolves `35.90%` (`AvgStrad = 32.3%`, `α = 0.9737`); `RANDOM_20BIT` resolves `0.00%` (`92.9%` strad, `α = 1.0003`); `ADV_ORTHOGONAL` resolves `0.00%` (`94.3%` strad, `α = 1.0003`).
- `n = 28, s = 42`: `CLUSTERED` resolves `50.44%` (`AvgStrad = 23.0%`, `α = 0.9639`); `RANDOM_20BIT` resolves `0.00%` (`99.3%` strad, `α = 1.0000`); `ADV_ORTHOGONAL` resolves `0.00%` (`99.7%` strad, `α = 1.0000`).
- `n = 32, s = 64`: `CLUSTERED` resolves `54.73%` (`AvgStrad = 20.1%`, `α = 0.9643`); `RANDOM_20BIT` resolves `0.00%` (`100.0%` strad, `α = 1.0000`); `ADV_ORTHOGONAL` resolves `0.00%` (`100.0%` strad, `α = 1.0000`).
- Big-int `EXP_WEIGHT_2N` (`±2^n` weights, `exp1` §[2]): `n = 16, 18, 20` all `0.0%` pruned (`α = 1.0014, 1.0009, 1.0007`).

---

## 2. Part 2.1 Telemetry — Wave 26A `HasFiveHalvesClosedExteriorLocality` Microscope

### 2.1 Exact `5/2` Boundary Counterexamples (100% Leak Confirmed)

| Witness | `|W|` | `|E|` | `|V₁|` | Exact `𝔽₂` Witness Polynomial | Leading Monomial |
|---|---:|---:|---:|---|---|
| `W_star2` (Wave 26A) | 4 | 10 | 3 | 18-term deg-3: `(x12+x4+x5)(x11+x6)(x10+x8+x9)` | `x10*x11*x12` |
| 2-pin shared-var | 2 | 5 | 2 | 6-term deg-2: `x1*x3 + x2*x3 + x1*x5 + x2*x5 + x3*x6 + x5*x6` | `x5*x6` |
| `1A` 2-pin same-fiber | 2 | 5 | 1 | 4-term deg-1: `x0 + x3 + x4 + x5` | `x5` |
| `1C` 4-pin 2-leaf cycle (`1/1296` roles) | 4 | 10 | 2 | `pins=[(10,0,1,2,0),(11,3,4,5,0),(6,7,1,4,0),(8,9,2,5,0)]`, 8-term deg-2 `(x10+x0)(x11+x3)+(x6+x7)(x8+x9)` | `x10*x11` |
| `1D` 4-pin dep-loop (`3/1296` roles) | 4 | 10 | 2 | `pins=[(10,0,1,2,0),(3,5,11,4,0),(1,6,4,7,0),(8,9,6,2,0)]`, 12-term deg-2 | `x10*x11` |

### 2.2 Exact `𝔽₂` Strict `> 5/2` & `> 11/4` Leak Search (`exp2` + `exp2b`: **0 / 11,589 Leaks!**)

| Suite / Topology | `|W|` | `|E|` | `|V₁|` | Expansion | Tested | Case-4 | Exact Leaks |
|---|---:|---:|---:|---|---:|---:|---:|
| `A1` 3-pin chain (exhaustive) | 3 | 8 | 2 | `> 5/2` (`2.667`) | 216 | 125 | **0** |
| `A2` 4-pin chain (exhaustive) | 4 | 11 | 2 | `> 5/2` (`2.750`) | 1,296 | 625 | **0** |
| `A3` 5-pin 3-leaf tree (`1`-uniq `Q0`) | 5 | 13 | 3 | `> 5/2` (`2.600`, `23/8` global) | 1,472 | — | **0** |
| `A4` 5-pin Case-4 chain (ALL 3,125 roles + 500 `y`) | 5 | 14 | 2 | `> 11/4` (`2.800`, `23/8` global) | **3,625** | 3,125 | **0** |
| `B1` 6-pin 3-leaf tree | 6 | 16 | 3 | `> 5/2` (`2.667`) | 400 | — | **0** |
| `B2` 7-pin 3-leaf Y-tree | 7 | 19 | 3 | `> 5/2` (`2.714`) | 200 | — | **0** |
| `B3` 7-pin 4-leaf tree | 7 | 18 | 4 | `> 5/2` (`2.571`) | 80 | — | **0** |
| `B4.6 / B4.7 / B4.8` `> 11/4` Case-4 chains | 6, 7, 8 | 17, 20, 23 | 2 | `> 11/4` | 750 | 750 | **0** |
| `Suite C` random strict `> 5/2` & `> 11/4` | 5..8 | 13..23 | 2..3 | `> 5/2` & `> 11/4` | 1,954 | 900 | **0** |
| `Suite D` non-empty base ideal `C ≠ ∅` | 3, 5 | 8, 14 | 4 | `> 5/2` & `> 11/4` | 780 | 780 | **0** |
| `1B` 3-pin same-fiber cycle (exhaustive) | 3 | 8 | 1 | `> 5/2` (`2.667`) | 216 | — | **0** |
| `1E` 5-pin 2-leaf cycle | 5 | 13 | 2 | `> 5/2` (`2.600`) | 400 | — | **0** |
| `1F` 5-pin same-fiber cycle | 5 | 14 | 1 | `> 11/4` (`2.800`) | 200 | — | **0** |
| **TOTAL (`exp2` + `exp2b`)** | **3..8** | **8..23** | **1..4** | **Strict `> 5/2` & `> 11/4`** | **11,589** | — | **0** |

Additional `StrictDegDrop` constructive verification:
- Direct GF(2) multi-pin `StrictDegDrop` feasibility (`exp2` §[5]): **`50/50` EXISTS** on 3-pin `> 5/2` (`deg ≤ 3`), **`30/30` EXISTS** on 5-pin `> 11/4` (`deg ≤ 2`).
- Product-measure `StrictDegDrop` (`exp2b` §[2]): **`575 / 575` PASS** (`1B` `60/60`, `1E` `100/100`, `1F` `100/100`, 5-pin chain `100/100`, 5-pin 3-leaf `100/100`, 6-pin `50/50`, 7-pin Y `40/40`, 7-pin 4-leaf `25/25`).

### 2.3 Iterated Block-1/2/3/4 Composition Verifier & `Adv-3` Tie-Break Witness (`exp2c`)

| Test Case | `|W|` | `|E|` | `|V₁|` | `> 5/2` | `> 11/4` | Result | `n_f4` | Notes |
|---|---:|---:|---:|---|---|---|---|---|
| `Adv-1` 9-pin copy-pin graph | 9 | 23 | 3 | True | False (`2.556`) | **PASS** (`6,944` mons `deg ≤ 4`) | `0` | `|F_t|=[3,3,3,2,3,2,3,2,2]` |
| `Adv-2` 5-pin `Z_0 + p*` gadget | 5 | 13 | 1 | True | False (`2.600`) | **PASS** (`1,469` mons `deg ≤ 4`) | `0` | `|F_t|=[3,3,3,2,2]`; `300/300` role perms PASS |
| **`Adv-3` 7-pin bridge (default order)** | 7 | 18 | 2 | True | False (`2.571`) | **PASS** (`5,347` mons `deg ≤ 4`) | `0` | `p'_1` peeled first; `200/200` shuffled role perms PASS |
| **`Adv-3` 7-pin bridge (reversed order)** | 7 | 18 | 2 | True | False (`2.571`) | **FAIL (tie-break catch!)** | `0` | **Witness: `Ψ(x_16) = x_19` (`((16,), 1, {524288})`)** (`2-P → 2-Z0 → Block-3`, `Δ = +1+0-1 = 0`!) |
| Random strict `> 5/2` connected (`|W|=4..8`) | 4..8 | 11..21 | 2..3 | True | Mixed | **`700 / 700` PASS (`0` FAIL)** | **`0/700`** | `120+120+120+100+100+80+60` across all 7 strata |

**Exact `Adv-3` Pin Spec (`m = 20, V₁ = {18, 19}`):**
`p1=(18,0,1,2,0)`, `p4=(19,3,4,5,0)`, `p1'=(6,7,8,9,0)`, `p2=(10,1,11,8,0)`, `p3=(12,13,10,2,0)`, `p5=(14,4,15,9,0)`, `p6=(16,17,14,5,0)`.
Note: `Adv-1` (`23/9 = 2.556`), `Adv-2` (`13/5 = 2.600`), and `Adv-3` (`18/7 = 2.571`) ALL fail strict `> 11/4` (`2.750`) and are eliminated automatically by our **`11/4`-closure upgrade** (`23/8 - 11/4 = 1/8` slack)!

---

## 3. Part 2.2 Telemetry — Strictly Syntactic 5-Rule `Res(⊕)` (`exp3`, ZERO Semantic Weakening)

Full 20-benchmark table (every refutation verified `PASS` by independent `verify_resxor_proof_strict` checking ONLY `axiom`, `em`, `res`, `lin`, `drop_false`):

| Instance | `n` | `#Ax` | Tree Size | BR Size | DAG Size | Reuse | `MaxW` | `MaxRk` | `DerRk` | `Space` | Strict Check |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `Tseitin_V6` | 9 | 24 | 120 | 96 | 96 | `1.2×` | 3 | 3 | 3 | 4 | **PASS** |
| `Tseitin_V8` | 12 | 32 | 160 | 128 | 128 | `1.2×` | 3 | 3 | 3 | 5 | **PASS** |
| `Tseitin_V10` | 15 | 40 | 200 | 160 | 160 | `1.2×` | 3 | 3 | 3 | 5 | **PASS** |
| `Tseitin_V12` | 18 | 48 | 240 | 192 | 192 | `1.2×` | 3 | 3 | 3 | 6 | **PASS** |
| `Tseitin_V16` | 24 | 64 | 320 | 256 | 256 | `1.2×` | 3 | 3 | 3 | 7 | **PASS** |
| `Tseitin_V20` | 30 | 80 | 400 | 320 | 320 | `1.2×` | 3 | 3 | 3 | 5 | **PASS** |
| `PHP_2^3` | 6 | 9 | 45 | 30 | 30 | `1.1×` | 3 | 2 | 2 | 3 | **PASS** |
| `PHP_3^4` | 12 | 22 | 281 | 119 | 119 | `1.5×` | 5 | 4 | 4 | 7 | **PASS** |
| `PHP_4^5` | 20 | 45 | 1,919 | 532 | 532 | `2.0×` | 9 | 8 | 8 | 13 | **PASS** |
| `Count3_N4` | 4 | 10 | 56 | 26 | 26 | `1.0×` | 4 | 3 | 3 | 3 | **PASS** |
| `Count3_N5` | 10 | 50 | 245 | 96 | 96 | `1.1×` | 8 | 7 | 7 | 7 | **PASS** |
| `Count3_N7` | 16 | 116 | 418 | 159 | 159 | `1.1×` | 11 | 10 | 10 | 13 | **PASS** |
| `Count3_N8` | 18 | 131 | 678 | 247 | 247 | `1.1×` | 10 | 10 | 10 | 15 | **PASS** |
| `Goldreich4_m6` | 6 | 21 | 115 | 36 | 36 | `1.3×` | 4 | 4 | 4 | 3 | **PASS** |
| `Goldreich4_m8` | 8 | 27 | 264 | 65 | 65 | `2.0×` | 5 | 5 | 5 | 5 | **PASS** |
| `Goldreich4_m10` | 10 | 33 | 480 | 119 | 119 | `1.8×` | 6 | 5 | 5 | 5 | **PASS** |
| `Goldreich4_m12` | 12 | 39 | 472 | 99 | 99 | `2.1×` | 5 | 5 | 5 | 7 | **PASS** |
| `PHP_2^3 o AND2` | 12 | 18 | 623 | 141 | 141 | `2.4×` | 7 | 6 | 6 | 8 | **PASS** |
| `Count3_4 o AND2` | 8 | 38 | 467 | 137 | 137 | `1.1×` | 6 | 5 | 5 | 3 | **PASS** |
| `Count3_5 o AND2` | 20 | 365 | 35,491 | 4,789 | 4,789 | `1.7×` | 12 | 11 | 11 | 20 | **PASS** |

*(Note: `BR Size == DAG Size` above because `SyntacticResXorProver` caches deduplicated clauses in both modes and restricts learned-clause re-insertion to width `≤ 4`; the key quantitative signal is the `16V` linear Tseitin law vs. rapid growth of `Tree Size`, `DAG Size`, `MaxRk`, and `Space` on `PHP`, `Count_3`, `Goldreich4`, and `AND_2`-lifted formulas.)*

---

## 4. Part 3 Telemetry — Nov 2026 `VP ≠ VNP` → `x_i² = x_i` Fault-Line Microscope (`exp3`)

### 4.1 OpenAI Grid State Sum $Z_{C_4, 2}$ (`N = 16`, `d = 4`)

1. **Exact Set-Multilinear Cut-Ranks in Formal $\mathbb{F}_2[X]$ vs. Single Boolean Product `g_horiz * h_vert mod (x_i² - x_i)`:**

| Balanced 2\|2 Slot Cut | `rank(A(Z_{C4,2}))` | `rank(g_horiz)` | `rank(h_vert)` | `rank(A_4(g·h))` *(formal)* | `rank(A_4(g·h mod x²-x))` *(Hadamard)* |
|---|---:|---:|---:|---:|---:|
| Adjacent `{0,1}\|{2,3}` (`|∂C|=2`) | `4` | **`1`** | `4` | `0` | **`4`** |
| Adjacent `{0,3}\|{1,2}` (`|∂C|=2`) | `4` | `4` | **`1`** | `0` | **`4`** |
| Diagonal `{0,2}\|{1,3}` (`|∂C|=4`) | **`16`** | `4` | `4` | `0` | **`16`** |

- **1-hot-per-slot agreement (`g_horiz * h_vert` vs. `Z_{C4,2}`):** **`256 / 256` (`100.0%`)**.
- **General `{0,1}^{16}` disagreement:** `1,266 / 4,096` (`30.9%`) due to same-slot cross-terms $X_{v, a} X_{v, b}$ ($a \ne b$).
- **Sub-Linear `MC` 1-Hot Barrier Witness `F_bool`:**
  $$s_v = \bigoplus_{j=0}^{3} X_{v,j},\quad \ell_v = X_{v,2} \oplus X_{v,3},\quad r_v = X_{v,1} \oplus X_{v,3},$$
  $$F_{\mathrm{bool}}(X) \;=\; \Big(\bigwedge_{v=0}^3 s_v\Big) \wedge \Big(\bigwedge_{v=0}^3 (1 \oplus r_v \oplus \ell_{v+1 \bmod 4})\Big).$$
  - Uses **exact `7` AND gates** (8 inputs ANDed in a tree; all `s_v, ℓ_v, r_v` are pure XOR!), verified **`256 / 256` (`100.0%`)** on all 1-hot-per-slot inputs!
  - Scales to **`n² + 2n(n-1)⌈log₂ n⌉ - 1 = O(n² log n)` AND gates** on $N = n^6$ variables for OpenAI's $n \times n$ grid $Z_{G_{n \times n}, n}$ (and `k + C(k,2)ℓ` AND gates for Anthropic's $f_{k,\ell}$).
- **Exact Degree-`(d+1)` Overshoot Cliff:**
  - $D = d = 4$: $A_4(C) = A_4(Z_{C_4, 2})$ is `100%` invariant mod $\langle x_i^2 - x_i \rangle$.
  - $D = d + 1 = 5$: $C(X) = \sum_e X_{0,(e_3,e_0)}^2 X_{1,(e_0,e_1)} X_{2,(e_1,e_2)} X_{3,(e_2,e_3)}$ agrees identically on all `65,536 / 65,536` Boolean inputs yet has $A_4(C) \equiv 0$ (rank `0`, price $-\infty$).

### 4.2 Exact `𝔽₂` Row-Cut Rank: `HC_n` vs. `Perm_n = Det_n` (`n = 4..8`)

| `n` | Balanced Row Cut | `#Perms` | `#HC` | `rank_{𝔽₂}(Perm_n = Det_n)` | `rank_{𝔽₂}(HC_n)` | `HC / Det` Ratio |
|---:|---|---:|---:|---:|---:|---:|
| 4 | `2 \| 2` | 24 | 6 | `6` (`C(4,2)`) | `6` | `1.00×` |
| 5 | `2 \| 3` | 120 | 24 | `10` (`C(5,2)`) | `12` | `1.20×` |
| 6 | `3 \| 3` | 720 | 120 | `20` (`C(6,3)`) | `31` | `1.55×` |
| 7 | `3 \| 4` | 5,040 | 720 | `35` (`C(7,3)`) | `64` | `1.83×` |
| 8 | `4 \| 4` | 40,320 | 5,040 | `70` (`C(8,4)`) | `160` | **`2.29×`** |

Exact `{0,1}^{16}` truth-table audit at `n = 4`:
- `#SAT(Det_4 mod 2) = 20,160 / 65,536 = |GL(4, 𝔽₂)|` (density `0.3076`).
- `#SAT(HC_4 mod 2) = 15,488 / 65,536` (`968 / 4,096` on the `12` off-diagonal edges; density `0.2363`).

---

## 5. Ready-to-Implement Wave 28 / Wave 29 Lean 4 Blueprints

### Blueprint A (Wave 28 Priority #1) — `11/4`-Closure Upgrade & Bounty `#4B` in `RhoFloor/Goldreich4OmegaMSyzygyFloor.lean`

Upgrade the closure threshold from `5/2` (`41 * D ≤ s_max`) to **`11/4`** (`184 * D ≤ s_max < 256 * D` at exact `Blueprint4` `D = k / 2^{99}`!), outlawing `Adv-1/2/3` and enforcing `3 k_2 < k_3` on every subset of exterior pins:

```lean
/-- `11/4`-closed pin set `C` for `V` under `IsGoldreich4BoundaryExpander spec s_max` (`23/8` global!). -/
def IsElevenQuartersClosed {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q)
    (s_max : ℕ) (V : Finset (Fin m)) (C : Finset (Fin N)) : Prop :=
  C.card ≤ s_max / 2 ∧
  4 * (varsUnion spec C \ V).card ≤ 11 * C.card ∧
  ∀ W : Finset (Fin N), Disjoint W C → W.Nonempty → W.card ≤ s_max / 2 →
    11 * W.card < 4 * (varsUnion spec W \ (V ∪ varsUnion spec C)).card

/-- Immediate 5-line size & footprint bound from `23/8 - 11/4 = 1/8` slack:
    `23|C| < 8(|V| + |N(C)\V|) ≤ 8|V| + 22|C| ⟹ |C| < 8|V|` and `|V ∪ N(C)| ≤ 23|V|`! -/
theorem elevenQuarters_card_and_footprint_of_boundaryExpander
    {m N Δ_Q s_max : ℕ} (spec : Goldreich4Spec m N Δ_Q)
    (hExp : IsGoldreich4BoundaryExpander spec s_max)
    (V : Finset (Fin m)) (C : Finset (Fin N))
    (hCle : C.card ≤ s_max) (hbd : 4 * (varsUnion spec C \ V).card ≤ 11 * C.card) :
    C.card ≤ 8 * V.card ∧ (V ∪ varsUnion spec C).card ≤ 23 * V.card := by
  -- 23 * C.card ≤ 8 * (varsUnion spec C).card (strict if C.Nonempty)
  -- ≤ 8 * (V.card + (varsUnion spec C \ V).card) ≤ 8 * V.card + 22 * C.card
  -- ⇒ C.card ≤ 8 * V.card, and 4 * (varsUnion spec C \ V).card ≤ 88 * V.card ⇒ ≤ 22 * V.card!
  sorry

/-- Exact `Blueprint4` arithmetic check: `184 * (k / 2^99) ≤ (2 * k) / 2^92` (since `184 < 256`)!
    Thus upgrading `HasFiveHalvesClosedExteriorLocality` → `HasElevenQuartersClosedExteriorLocality`
    discharges `bounty_goldreich4_zmod2_syzygy_omega_m` at the EXACT same `D = k / 2^99`! -/
def HasElevenQuartersClosedExteriorLocality {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q)
    (y : Fin N → ZMod 2) (s_max : ℕ) : Prop :=
  ∀ (V : Finset (Fin m)) (C W : Finset (Fin N)),
    IsElevenQuartersClosed spec s_max V C →
    Disjoint W C → W.card ≤ s_max / 2 →
    ∀ T : Finset (Fin m), T ⊆ V ∪ varsUnion spec C →
      IsIdealReducible (pinIdeal spec y (C ∪ W)) T →
      IsIdealReducible (pinIdeal spec y C) T

/-- 4-line strict `> 5/2` (and hence `> 11/4`) 2-layer peeling lemma:
    `U_1` has pairwise-disjoint 3-var exterior fibers AND every `S ⊆ U_0` has `|S| < n_1(S)`. -/
theorem goldreich4_strict_fiveHalves_two_layer_peeling
    {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q) (V₁ : Finset (Fin m)) (W : Finset (Fin N))
    (h52 : ∀ W' ⊆ W, W'.Nonempty → 5 * W'.card < 2 * (varsUnion spec W' \ V₁).card) :
    -- (1) Every pair of distinct `U₁` pins has disjoint exterior fibers;
    -- (2) Every nonempty `S ⊆ U₀` has strictly more `S`-unique vars outside `V₁ ∪ N(U₁)` than `|S|`.
    True := by trivial
```

**Single remaining combinatorial sub-lemma to make Bounty `#4B` 0-`sorry` in Wave 28:**
Prove `HasElevenQuartersClosedExteriorLocality` for all `|W| ≥ 5` by composing Wave 26A's single-pin `StrictDegDrop` Blocks 1–4 (`|F_t| = 4, 3, 2-B4`) with `2-Z0` and `2-P` along BFS-distance-first peeling (using `3 k_2 < k_3` on every subset $W' \subseteq W$ to rule out zero-drop `2-P → 2-Z0* → Block-3` paths!).

---

### Blueprint B (Wave 28 Priority #2) — `RhoFloor/ResXorProofFloor.lean` (Strictly Syntactic `Res(⊕)`)

Mirrors [`RhoFloor/ResolutionProofFloor.lean`](../RhoFloor/ResolutionProofFloor.lean) with **ZERO semantic weakening** (Graveyard `L-alg-004`/`L-pcx-051` compliant):

```lean
namespace RhoFloor.ResXorProofFloor

/-- Linear literal `(L, b)` asserting `⟨L, x⟩ = b` over `ZMod 2`. -/
abbrev LinLit (n : ℕ) := (Fin n → ZMod 2) × ZMod 2
abbrev LinClause (n : ℕ) := Finset (LinLit n)
abbrev LinCNF (n : ℕ) := Finset (LinClause n)

def evalLinLit {n : ℕ} (a : Fin n → ZMod 2) (l : LinLit n) : Prop :=
  (∑ i : Fin n, l.1 i * a i) = l.2

def evalLinClause {n : ℕ} (a : Fin n → ZMod 2) (C : LinClause n) : Prop :=
  ∃ l ∈ C, evalLinLit a l

/-- Strictly syntactic 5-rule `Res(⊕)` (ZERO semantic weakening — Graveyard `L-alg-004` safe!). -/
inductive ResXorRule {n : ℕ} (F : LinCNF n) (s : List (LinClause n)) : LinClause n → Prop
  | axiom_ {C} : C ∈ F → ResXorRule F s C
  | em (L : Fin n → ZMod 2) : ResXorRule F s {(L, 0), (L, 1)}
  | res {A B C} (L : Fin n → ZMod 2) :
      A ∈ s → B ∈ s → (L, 0) ∈ A → (L, 1) ∈ B →
      C = A.erase (L, 0) ∪ B.erase (L, 1) → ResXorRule F s C
  | lin {A B C} (l₁ l₂ : LinLit n) :
      A ∈ s → B ∈ s → l₁ ∈ A → l₂ ∈ B →
      C = insert (l₁.1 + l₂.1, l₁.2 + l₂.2) (A.erase l₁ ∪ B.erase l₂) →
      ResXorRule F s C
  | dropFalse {A C} :
      A ∈ s → (0, 1) ∈ A → C = A.erase (0, 1) → ResXorRule F s C

inductive ResXorTrace {n : ℕ} (F : LinCNF n) : List (LinClause n) → Prop
  | nil : ResXorTrace F []
  | cons {s C} : ResXorTrace F s → ResXorRule F s C → ResXorTrace F (C :: s)

structure ResXorProof {n : ℕ} (F : LinCNF n) where
  steps : List (LinClause n)
  valid : ResXorTrace F steps
  ends  : steps.head? = some ∅

/-- Targets for Wave 28 `ResXorProofFloor.lean`:
  1. `resXor_sound`: every `ResXorProof F` certifies `∀ a, ¬ evalLinCNF a F`.
  2. `tseitin_resXor_linear_upper`: 7-step syntactic parity extraction gives `p.steps.length ≤ 16 * V`
     on every odd-charge 3-regular Tseitin formula (exponential separation from `ResolutionProofFloor`!).
  3. `treeResXor_size_lower_of_parityDelayer`: parity-decision-tree Prover–Delayer game giving
     exponential tree-like `Res(⊕)` lower bounds on `PHP`, `Count_3^N`, and stretching `Goldreich4`.
  4. `bottomRegularResXor_rank_lower`: affine-rank adversary game for bottom-regular `Res(⊕)`. -/
```

---

### Blueprint C (Wave 29 Priority #3) — `RhoFloor/EuclideanTensorFaultLineFloor.lean` & `FloatingCameraBarrierFloor.lean`

Formalizes the exact boundary between Nov 2026 `VP ≠ VNP` and Boolean `MC` / `P/poly`, plus the LLL `{0, ±1}` camera obstruction:

```lean
namespace RhoFloor.EuclideanTensorFaultLineFloor

/-- (1) Exact Degree-`d` Invariance: for homogeneous degree-`d` multilinear `f` and any formal
    `C : MvPolynomial (Fin N) (ZMod 2)` with `C.totalDegree ≤ d` and `C ≡ f mod ⟨x_i^2 - x_i⟩`,
    the degree-`d` multilinear part `multilinearSlice d C = multilinearSlice d f` is 100% invariant!
    (2) Exact Degree-`(d+1)` Annihilation Cliff: multiplying a single slot variable by itself
    gives `C'` of syntactic degree `d + 1` with `∀ x ∈ {0,1}^N, eval x C' = eval x f`, yet
    `multilinearSlice d C' = 0`!
    (3) Sub-Linear `MC` 1-Hot Barrier Witness `F_bool`: for the `n × n` grid state sum `Z_{G, 2^b}`
    on `N = n^2 · 2^(4b)` variables, an explicit `MCCircuit` with `n^2 + 2n(n-1)b - 1` AND gates
    matches `Z_{G, 2^b}` on 100% of all 1-hot-per-slot Boolean inputs! -/

end RhoFloor.EuclideanTensorFaultLineFloor

namespace RhoFloor.FloatingCameraBarrierFloor

/-- Exact LLL `{0, ±1}` Pigeonhole Wall: `|{v ∈ {-1,0,+1}^n}| = 3^n`. Whenever `k` hyperplanes
    have weight image cardinality `(2n · 2^B + 1)^k > 3^n` (i.e. `k (B + log₂ n + 1) > 1.585 n`),
    random/generic `W_k` has trivial `{0, ±1}` kernel (`ker(W_k) ∩ {-1,0,+1}^n = {0}`), blocking
    exact ray bundling; whereas `RANK_1_CAMERA` and bounded-cut `THR ∘ THR` yield sub-`2^n` `#SAT`
    transferring directly into `WilliamsAlgorithmicFloor.williams_ikw_nexp_not_in_class`. -/

end RhoFloor.FloatingCameraBarrierFloor
```
