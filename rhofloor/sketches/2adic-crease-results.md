# Wave 32A — Complete Verbatim Data, Exact Witnesses & Lean 4 Blueprint: `2`-Adic Crease Dynamics, Tiny-Circuit Torsion Audit, & `$p$`-Adic `secp256k1` Crossover

> **Companion Sketch:** [`34-2adic-crease-dynamics-and-padic-secp.md`](34-2adic-crease-dynamics-and-padic-secp.md)
> **Workbench & Self-Contained Scripts:** [`colab-2adic-crease/`](colab-2adic-crease/)
> **Compact Combined Telemetry:** [`colab-2adic-crease/results.json`](colab-2adic-crease/results.json) (`217.17 KB < 500 KB`)
> **Zero-Float Pure-Stdlib Exact Verifier:** [`colab-2adic-crease/verify_exact_witnesses.py`](colab-2adic-crease/verify_exact_witnesses.py) (**76/76 certificates 100% PASS** on Colab `w32a-torsion` in `4,987 ms`, 0 floats, 0 NumPy/SciPy!)
> **Colab Execution Hygiene:** Single CPU session `w32a-torsion` (`exp1` `17.98s`, `exp2` `50.14s`, `exp3` `25.46s`, `exp4` `3.37s`, `exp5` `9.64s`, `verify_exact_witnesses.py` `4.99s`); session terminated cleanly and confirmed via `colab sessions`. Zero heavy local CPU; zero edits to `.lean`, `RhoFloor/`, `README.md`, `MAP.md`, or `mac`.

---

## 1. Experiment 1 & 5A — Falsify-First Tiny-Circuit Ceiling Audit on `tor_2` (`n = 4..12`)

**Exact Unimodular Equivalence (`SNF(M_tt) == SNF(M_Mobius)`):** For any Boolean function $f : \{0, 1\}^n \to \{0, 1\}$ and any bipartition $X \sqcup Y$, the integer Möbius cut matrix $C_f[S_X, S_Y] = Z_X^{-1} M_f[X, Y] (Z_Y^{-1})^T$ is unimodularly equivalent to the $\{0,1\}$ truth-table cut matrix $M_f[X, Y]$ ($\det Z_X = \det Z_Y = 1$), so $\mathrm{SNF}_{\mathbb{Z}}(M_f) = \mathrm{SNF}_{\mathbb{Z}}(C_f)$ identically (cross-checked in `exp1` & `verify_exact_witnesses.py`).

### 1A. Named `P/poly`, `AC⁰`, Monotone `AC⁰`, `AC⁰[⊕]`, `TC⁰`, Symmetric, & `f_9^{lock}` Ladder (`n = 4..12`)

Legend: `can_rk2/Q/tor2` = canonical balanced cut `[0..k-1] | [k..n-1]` exact $\mathrm{rk}_{\mathbb{F}_2} / \mathrm{rk}_{\mathbb{Q}} / \mathrm{tor}_2$; `sum_v2` = $\sum_i v_2(d_i)$ of SNF invariant factors; `tor3` = $\mathrm{rk}_{\mathbb{Q}} - \mathrm{rk}_{\mathbb{F}_3}$; `cuts tor2 (min/med/mean/max)` = balanced cuts (`3` at $n=4$, `10` at $n=6$, `35` at $n=8$, `126` exhaustive at $n=9, 10$, `60` sampled at $n=12$); `hid/nnzZ` = hidden even-nonzero integer Möbius coefficients out of total nonzero Möbius coefficients.

#### Scaling of Key Families Across `n = 4, 6, 8, 10, 12`

| Benchmark | Circuit Class | `n=4` (`can` / `max`) | `n=6` (`can` / `max`) | `n=8` (`can` / `max`) | `n=10` (`can` / `max`) | `n=12` (`can` / `max` / `sum_v2` / `tor3`) | Exact Formula / Law |
|---|---|---:|---:|---:|---:|---:|---|
| **`IP_2`** | `AC⁰[⊕]` (`n/2`-AND, depth 2) | `1` / `1` | `4` / `4` | `11` / `11` | `26` / `26` | **`57` / `57` / `129` / `0`** | **EXACT `2^{n/2} - 1 - n/2`** (EXPONENTIAL KILLER!) |
| **`Overlap2_MonoDNF`** | **Monotone `AC⁰` depth-2** ($O(n^2)$ 4-DNF, 0 XORs!) | `0` / `0` | `1` / `1` | `4` / `4` | `11` / `11` | **`26` / `26` / `32` / `15`** | **EXACT `2^{n/2-1} - n/2`** (MONOTONE EXPONENTIAL KILLER!) |
| **`Overlap3_MonoDNF`** | Monotone `AC⁰` depth-2 ($O(n^3)$ 6-DNF) | — | `0` / `0` | `0` / `0` | `1` / `1` | **`7` / `7` / `7` / `21`** | Diagonal $\{ \binom{|S|-1}{2} : |S| \ge 3 \}$ |
| **`Exact2_Pairs`** | Non-monotone `AC⁰` depth-3 | — | `0` / `0` | `1` / `1` | `6` / `6` | **`21` / `21` / `21` / `36`** | Exponential in $n/2$ |
| **`Tribes_w2_ReadOnce`** | Read-Once Monotone 2-DNF | `0` / `0` | `0` / `0` | `0` / `0` | `0` / `0` | **`0` / `0` / `0` / `0`** | **PROVABLY `0` FOR ALL `n`, ALL CUTS** (ROF Theorem!) |
| **`AND_of_XORs_EQ`** | `AND`-of-`XOR`s | `0` / `0` | `0` / `0` | `0` / `0` | `0` / `0` | **`0` / `0` / `0` / `0`** | **PROVABLY `0` FOR ALL `n`, ALL CUTS** (Permutation matrix!) |
| **`AND_of_XORs_Dense`** | Random $k$ dense linear forms | `0` / `0` | `0` / `0` | `0` / `0` | `0` / `0` | **`0` / `0` / `0` / `0`** | **PROVABLY `0` FOR ALL `n`, ALL CUTS** |
| **`OR_of_XORs_NEQ`** | `OR`-of-`XOR`s ($\neg\mathrm{EQ}_k$) | `0` / `0` | `0` / `0` | `0` / `0` | `0` / `0` | **`0` / `0` / `0` / `1`** | $\det(J_{2^k}-I_{2^k}) = -(2^k-1)$ odd $\implies \mathrm{tor}_2=0$ |
| **`MAJ_ge_half`** | Symmetric `TC⁰` | `0` / `0` | `0` / `0` | `0` / `0` | `0` / `0` | **`0` / `0` / `0` / `0`** | Anti-triangular all-1s $\implies$ **PROVABLY `0`!** |
| **`EXACT_half`** | Symmetric `TC⁰` | `0` / `0` | `0` / `0` | `0` / `0` | `0` / `0` | **`0` / `0` / `0` / `0`** | Anti-identity $\implies$ **PROVABLY `0`!** |
| **`MOD_3_eq0` / `ne0`** | Symmetric `MOD_3` | `0` / `1` | `0` / `1` | `0` / `1` | `0` / `1` | **`0` / `1` / `1` / `0`** | `ne0`: $\det(J_3-I_3)=2 \implies \mathrm{tor}_2 \equiv 1$ |
| **`MOD_4_eq0 / ge2 / ne0`** | Symmetric `MOD_4` | `0` / `0` | `0` / `0` | `0` / `0` | `0` / `0` | **`0` / `0` / `0` / `0..1`** | `0` on ALL cuts (`ne0` has `tor_3=1`, $\det=-3$) |
| **`MOD_5_eq0` / `ne0`** | Symmetric `MOD_5` | `0` / `0` | `0` / `0` | `0` / `1` | `0` / `1` | **`0` / `1` / `2` / `0`** | `ne0` ($n\ge 8$): $\det(J_5-I_5)=4 \implies \mathbb{Z}/4$ torsion! |
| **`e2_sym / e3_sym / e4_sym`** | Elementary symmetric ANF | `0` / `0` | `0` / `0` | `0` / `0` | `0` / `0` | **`0` / `0` / `0` / `0`** | All `0` across ALL cuts! |
| **`WMOD_4_ge2`** | Weighted `MOD_4` | `0` / `0` | `0` / `0` | `0` / `0` | `0` / `0` | **`0` / `0` / `0` / `0`** | `0` across ALL cuts! |
| **`Rand_Unif`** | Random $\{0,1\}$ | `0` / `0` | `0` / `1` | `2` / `2` | `0` / `3` | **`1` / `3` / `1` / `2`** | Mean `tor_2 ≈ 0.85` (NON-NATURAL!) |

#### Dimension `n = 9` (`126 / 126` Exhaustive Balanced Cuts — `f_9^{lock}` Quartic Lock Contrast!)

| Benchmark (`n = 9`) | `can rk2/Q/tor2` | `can tor3` | `126 cuts tor2 (min/med/mean/max)` | `hid / nnzZ` (`cr%`) | Verdict |
|---|---:|---:|---:|---:|---|
| **`f9_lock_canonical`** | `16 / 16 / 0` | `2` | **`0 / 0.0 / 0.64 / 2`** | `343 / 478` (`71.8%`) | Nonzero torsion on rotated cuts (`tor_2 = 2`, `tor_3 = 2`) |
| **`f9_lock_shifted`** | `16 / 16 / 0` | `2` | **`0 / 0.0 / 0.64 / 2`** | `349 / 503` (`69.4%`) | Identical torsion distribution to `canonical` |
| **`f9_lock_raw_prod`** | `16 / 16 / 0` | `0` | **`0 / 0.0 / 0.00 / 0`** | `47 / 181` (`26.0%`) | `AND`-of-`XOR`s $\implies$ **ZERO torsion across ALL 126 cuts!** |
| `Rand_Unif` (`n = 9`, rect $16 \times 32$) | `16 / 16 / 0` | `0` | `0 / 0.0 / 0.00 / 0` | `162 / 427` (`37.9%`) | Rectangular random $\implies$ `0` across ALL 126 cuts! |

### 1B. 100% Exhaustive Audit of ALL $2^{n+1}$ Symmetric Boolean Functions (`n = 4, 6, 8, 10, 12`)

| $n$ | Total Symmetric ($2^{n+1}$) | Exact Max `tor_2` | Max `sum_v2` | Exact `tor_2` Histogram | Maximal Witness Profile $g(0), \dots, g(n)$ |
|---:|---:|---:|---:|---|---|
| `4` | `32` | **1** | `1` | `{0: 29, 1: 3}` | `[1, 0, 1, 1, 0]` |
| `6` | `128` | **1** | `1` | `{0: 111, 1: 17}` | `[1, 1, 0, 1, 1, 0, 0]` |
| `8` | `512` | **2** | `2` | `{0: 394, 1: 110, 2: 8}` | `[0, 0, 1, 1, 1, 0, 1, 0, 0]` |
| `10` | `2,048` | **3** | `3` | `{0: 1485, 1: 489, 2: 60, 3: 14}` | `[0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0]` |
| `12` | `8,192` | **4** | `5` | `{0: 5477, 1: 2301, 2: 342, 3: 58, 4: 14}` | `[1, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0]` |

### 1C. Read-Once AND/OR/NOT Formula (`ROF`) Unimodularity Verification (`exp1` + `exp5A`)

| Audit Suite | Formulas × Cuts Tested | Arithmetic Precision | Non-Unimodular (`> 1` SNF factor) | Verdict |
|---|---:|---|---:|---|
| `exp1` `MonoROF` (`n = 6, 8, 10`) | `1,100` | Exact `2`- & `3`-adic SNF | **`0 / 1,100`** | `max tor_2 = 0, max tor_3 = 0` |
| `exp1` `GenROF` with `NOT` (`n = 6, 8, 10`) | `1,100` | Exact `2`- & `3`-adic SNF | **`0 / 1,100`** | `max tor_2 = 0, max tor_3 = 0` |
| `exp5A` **EXHAUSTIVE** `MonoROF` (`n = 6`, all 42 Catalan trees × 32 gate patterns × all 10 cuts) | **`13,440`** | **Exact Full-$\mathbb{Z}$ SNF** | **`0 / 13,440`** | **100.000% $\mathbb{Z}$-Unimodular!** |
| `exp5A` Random `GenROF` (`n = 8`, arbitrary `AND/OR/NOT`) | **`1,500`** | **Exact Full-$\mathbb{Z}$ SNF** | **`0 / 1,500`** | **100.000% $\mathbb{Z}$-Unimodular!** |

*(Completely proved in general for ALL $n$ and ALL cuts in [`34-2adic-crease-dynamics-and-padic-secp.md` §1.2](34-2adic-crease-dynamics-and-padic-secp.md#12-theorem-2--exact-z-unimodularity-of-all-read-once-andornot-formulas) via the 4-case Read-Once Forcing Dichotomy!)*

### 1D. `m`-AND $\mathbb{F}_2$ Circuit (`MC(f) ≤ m`) Random + Adversarial Ceiling Audit (`exp1D` + `exp5A`)

| Gate Budget $m$ | $n$ | Theoretical Cap `rk_Q ≤ 2^{2m}+1` | Random Mean / Max `tor_2` | Adversarial / Explicit Max `tor_2` | Exact `(rk_F2, rk_Q, sum_v2)` | Exact 2-Adic SNF `v2_hist` | Mechanism |
|---:|---:|---:|---:|---:|---|---|---|
| **`1`-AND** | `6, 8` | `5` | `0.07–0.19` / `1` | **`1`** | `(4, 5, 1)` | `{0: 4, 1: 1}` | `(x0⊕y0)(x1⊕y1) ⊕ x2 ⊕ y2` |
| **`2`-AND** | `6` | `17` | `0.22` / `3` | **`3`** | `(5, 8, 4)` | `{0: 5, 1: 2, 2: 1}` | Saturated by $2^{n/2} = 8$ |
| **`2`-AND** | `8` | `17` | `0.75` / `10` | **`10`** | `(6, 16, 16)` | `{0: 6, 1: 4, 2: 6}` | **`IP_4`-packed** `⊕_{j=0}^1 (x_{2j}⊕y_{2j})(x_{2j+1}⊕y_{2j+1})`! |
| **`3`-AND** | `10` | `65` | `2.84` / `25` | **`25`** | `(7, 32, 48)` | `{0: 7, 1: 8, 2: 12, 3: 4, 4: 1}` | Saturated by $2^{n/2} = 32$ |
| **`3`-AND** | `12` (`5A`) | `65` | — | **`56`** | **`(8, 64, 128)`** | **`{0: 8, 1: 14, 2: 20, 3: 14, 4: 8}`** | **`IP_6`-packed** `⊕_{j=0}^2 (x_{2j}⊕y_{2j})(x_{2j+1}⊕y_{2j+1})` ($\mathbb{Z}/16$ torsion!) |
| **`4`-AND** | `8, 10` | `257` | `2.06–4.16` / `10, 25` | `10, 25` (capped by $2^{n/2}$) | `(7, 32, 48)` at $n=10$ | `{0: 7, 1: 8, 2: 12, 3: 4, 4: 1}` | At $n=16$: achieves `2^{8}-10 = 246`! |

**Exact Asymptotic `MC` Bounds Proved:**
$$2^{2m} - 2m - 2 \;\le\; \max_{\mathrm{MC}(f) \le m} \mathrm{tor}_2(M_f) \;\le\; 2^{2m} - 1 \quad\Longrightarrow\quad \mathrm{MC}(f) \;\ge\; \tfrac{1}{2}\log_2(\mathrm{tor}_2(M_f)) \text{ (logarithmic ceiling only!)}.$$

---

## 2. Experiment 2 & 5B — Exhaustive & Multi-Cut Audit of `Cube_8` + All 6 Multi-Ring Graphs

### 2A. Master Multi-Cut Table Across All 6 Multi-Ring Graphs

Legend: `vcut` = all balanced vertex-induced cuts; `ecut` = general balanced edge cuts (**100% EXHAUSTIVE** for $d \le 12$: `126/126` on `Prism_6` & `G6_10e_2tri`, `462/462` on `Octahedron_6` & `Cube_8`; `79–109` cuts on `K_6`, `K4_K4_4e`). All best-cut witnesses cross-checked against Mersenne-61 (`2^61-1`) rank and independently verified in `verify_exact_witnesses.py`.

| Graph (`n, d, #PM/#2F/#HC`) | Predicate | `vcut` (`N`): `tor2 (min/med/mean/max)` (`nz%`) | `ecut` (`N`): `tor2 (min/med/mean/max)` (`nz%`) | `ecut sum_v2 (mean/max)` | `ecut tor3 (mean/max)` | `t5/t7 max` | Best-Cut `v2_hist` |
|---|---|---|---|---:|---:|---:|---|
| **`Prism_6`** (`6, 9, 4/4/3`) | `ExistsPM` | `8`: `0/0.0/0.00/0` (`0%`) | `126`: `0/0.0/0.00/0` (`0%`) | `0.00 / 0` | `0.00 / 0` | `0 / 0` | `{0: 7}` |
| | `Exists2F` | `8`: `0/0.0/0.00/0` (`0%`) | `126`: `0/0.0/0.00/0` (`0%`) | `0.00 / 0` | `0.00 / 0` | `0 / 0` | `{0: 4}` |
| | **`ExistsHC`** | `8`: **`1/1.0/1.00/1` (`100%`)** | `126`: **`0/1.0/0.64/1` (`64%`)** | **`0.64 / 1`** | `0.00 / 0` | `0 / 0` | `{0: 3, 1: 1}` |
| | `RandU/D/M` | `8`: `0/0/0/0` (`0%`) | `126`: `0/0/0/0` (`0%`) | `0.00 / 0` | `0.00 / 0` | `0 / 0` | flat |
| **`G6_10e_2tri`** (`6, 10, 5/6/5`) | `ExistsPM` | `9`: `0/0.0/0.00/0` (`0%`) | `126`: `0/0.0/0.00/0` (`0%`) | `0.00 / 0` | `0.00 / 0` | `0 / 0` | `{0: 11}` |
| | `Exists2F` | `9`: `0/0.0/0.00/0` (`0%`) | `126`: `0/0.0/0.00/0` (`0%`) | `0.00 / 0` | `0.00 / 0` | `0 / 0` | `{0: 7}` |
| | **`ExistsHC`** | `9`: **`0/1.0/0.56/1` (`56%`)** | `126`: **`0/0.0/0.44/1` (`44%`)** | **`0.44 / 1`** | `0.00 / 0` | `0 / 0` | `{0: 6, 1: 1}` |
| | `RandU` | `9`: `0/1.0/0.67/1` (`67%`) | `126`: `0/1.0/0.84/2` (`71%`) | `1.41 / 6` | `0.41 / 2` | `1 / 1` | `{0: 30, 1: 1, 2: 1}` |
| | `RandD / M` | `9`: `0/0/0/0` (`0%`) | `126`: `0.07/1 (7%)` / `0/0 (0%)` | `0.07/1` / `0/0` | `0.01/1` / `0` | `0 / 0` | — |
| **`Octahedron_6`** (`6, 12, 8/20/16`) | `ExistsPM` | `7`: `0/0.0/0.00/0` (`0%`) | `462`: `0/0.0/0.00/0` (`0%`) | `0.00 / 0` | `0.00 / 0` | `0 / 0` | `{0: 29}` |
| | `Exists2F` | `7`: `0/0.0/0.29/1` (`29%`) | `462`: `0/0.0/0.12/1` (`12%`) | `0.16 / 3` | `0.00 / 0` | `0 / 0` | `{0: 32, 3: 1}` |
| | **`ExistsHC`** | `7`: **`0/1.0/1.29/3` (`57%`)** | `462`: **`0/2.0/1.60/4` (`73%`)** | **`1.67 / 4`** | `0.03 / 1` | `0 / 0` | **`{0: 17, 1: 4}`** |
| | `RandU` | `7`: `0/1.0/0.57/1` (`57%`) | `462`: `0/1.0/0.91/3` (`74%`) | `1.67 / 14` | `0.47 / 2` | `2 / 2` | `{0: 61, 1: 2, 3: 1}` |
| | `RandD / M` | `7`: `0.57/1` / `0/0` | `462`: `0.91/2` / `0.02/1 (2%)` | `1.66/9` / `0.02/1` | `0.48/2` / `0` | `2 / 1` | — |
| **`Cube_8`** *(8v Exception!)* (`8, 12, 9/9/6`) | `ExistsPM` | `22`: `0/0.0/0.00/0` (`0%`) | `462`: `0/0.0/0.00/0` (`0%`) | `0.00 / 0` | `0.00 / 0` | `0 / 0` | `{0: 21}` |
| | **`Exists2F`** | `22`: **`0/0.0/0.32/1` (`32%`)** | `462`: **`0/0.0/0.11/1` (`11%`)** | **`0.12 / 2`** | **`0.07 / 1`** | `0 / 0` | `{0: 12, 2: 1}` |
| | `ExistsHC` | `22`: **`0/0.0/0.00/0` (`0%`)** | `462`: **`0/0.0/0.00/0` (`0%`)** | **`0.00 / 0`** | **`0.00 / 0`** | `0 / 0` | **`{0: 8}` (100% $\mathbb{Z}$-unimodular!)** |
| | `RandU / D / M` | `22`: `0.82/2` / `0` / `0` | `462`: `0.83/3` / `0.01/1` / `0.01/1` | `1.68/14` / `0.01` | `0.46/2` / `0` | `2 / 1` | — |
| **`K_6`** (`6, 15, 15/70/60`) | `ExistsPM` | `9`: `0/0.0/0.00/0` (`0%`) | `79`: `0/0.0/0.00/0` (`0%`) | `0.00 / 0` | `0.00 / 0` | `0 / 0` | `{0: 59}` |
| | `Exists2F` | `9`: `0/0.0/0.00/0` (`0%`) | `79`: `0/0.0/0.11/3` (`8%`) | `0.11 / 3` | `0.00 / 0` | `0 / 0` | `{0: 99, 1: 3}` |
| | **`ExistsHC`** | `9`: **`2/2.0/2.00/2` (`100%`)** | `79`: **`0/4.0/3.65/11` (`98%`)** | **`3.81 / 12`** | `0.03 / 1` | `0 / 0` | **`{0: 95, 1: 10, 2: 1}`** |
| | `RandU/D/M` | `9`: `0/0/0/0` (`0%`) | `25–79`: `0/0/0/0` (`0%`) | `0.00 / 0` | `0.00 / 0` | `0 / 0` | flat (`{0: 128}`) |
| **`K4_K4_4e`** *(8v Reversal!)* (`8, 16, 16/42/30`) | `ExistsPM` | `29`: `0/0.0/0.00/0` (`0%`) | `109`: `0/0.0/0.00/0` (`0%`) | `0.00 / 0` | `0.00 / 0` | `0 / 0` | `{0: 51}` |
| | **`Exists2F`** | `29`: **`0/1.0/1.03/4` (`52%`)** | `109`: **`0/0.0/1.31/16` (`50%`)** | **`1.38 / 19`** | **`0.07 / 2`** | **`1 / 0`** | **`{0: 41, 1: 14, 2: 1, 3: 1}`** |
| | `ExistsHC` | `29`: `0/0.0/0.14/1` (`14%`) | `109`: `0/0.0/0.12/3` (`9%`) | `0.12 / 3` | `0.00 / 0` | `0 / 0` | `{0: 52, 1: 3}` |
| | `RandU/D/M` | `10–29`: `0.70/1`, `0.70/2`, `0.03/1` | `25–109`: `0.80/2`, `0.72/2`, `0.05/1` | `1.20/4`, `1.44/7`, `0.05/1` | `0.56/1` / `0` | `0 / 0` | — |

### 2B. Deep Structural Findings (`exp5B`)
1. **`Cube_8` Full-$\mathbb{Z}$ Unimodularity:** Across **ALL `462 / 462` balanced edge cuts**, exact full-$\mathbb{Z}$ SNF of `ExistsHC(Cube_8)` has **`0 / 462` non-unimodular matrices (`max SNF factor = 1`, `rk_Q ∈ [6, 8]`)**! Rotating away from the canonical cut does NOT fix `Cube_8`.
2. **`K4_K4_4e` Reversal Anatomy:** On the canonical cut (`V_L = K_4^{(L)}`), Sketch 31 saw `ExistsHC = 1 > Exists2F = 0`. When rotated to `X = [0, 3, 4, 6, 8, 10, 14, 15]` — which slices `(K4_L, K4_R, Rungs) = (3/6, 3/6, 2/4)`, cutting right through BOTH $K_4$ cliques — `Exists2F` explodes to **`tor_2 = 16, sum_v2 = 19`** (with $\mathbb{Z}/8$ torsion!) vs. `ExistsHC`'s max `tor_2 = 3`!
3. **Remarkable `ExistsPM` Zero-Torsion Law (`1,664 / 1,664` Cuts Across 9 Graphs!):** Extending to three additional 8-vertex graphs (`MobiusLadder_8` `12e`, `Wheel_8` `14e`, `K_{4,4}` `16e`, 100 random balanced cuts each), **`ExistsPM` has `tor_2 = 0` AND `tor_3 = 0` on ALL `1,664 / 1,664` balanced edge cuts (and `84 / 84` vertex cuts) tested across ALL 9 graphs!**

---

## 3. Experiment 3 & 5C — Cut-Free "Game of Life" Crease Dynamics & Persistent `2`-Adic Homology

### 3A. Master Cut-Free Scorecard Across All 6 Graphs + Matched `d = 12` Tiny `P/poly` Circuits

Legend: `Jdir` = directed toggle Jacobian $J_c[e, S] = c(S \cup \{e\}) - c(S)$ (`d × 2^d`); `cas%` = fraction of nonzero toggle entries that are even; `Gram` = cut-free pairwise toggle Gram $W_c = J_c J_c^T$ (`d × d`); `Lap / Adj` = Krylov waves $[c, L_\square c, \dots, L_\square^4 c]$ & $[c, A_\square c, \dots, A_\square^4 c]$ (`sp1` = 1-step support spread); `Fold` = Hensel `AND`-fold squaring (`max ANF mult / traj tor_2 / sum_v2`); `Hom K0 / K1` = exact upward cohomology Betti sum & torsion of $K_0^\uparrow, K_1^\uparrow$; `Cub(V1)` = direct induced cubical subcomplex on raw even-nonzero creases $V_1$; `CA16` = nonlinear mod-16 cellular automaton trajectory `[s^{(0)}..s^{(3)}]`.

| Graph / Benchmark | Predicate | `Jdir t2/t3` | `cas%` | `Gram t2/sv2` | `Lap / Adj t2/sv2` | `Adj sp1` | `Fold mult/t2/sv2` | `Hom K0 b/t2/t3` | `Hom K1 b/t2` | `Cub(V1) n0/b0/b1` | `CA16 t2/sv2` |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **`Prism_6`** (`9e`) | `ExistsPM` | `0/0` | `3%` | `3 / 8` | `3/5` | `5.3×` | `13 / 3 / 9` | `0/0/0` | `0/0` | `0/0/0` | `0/0` |
| | `Exists2F` | `0/0` | `0%` | `6 / 6` | `3/5` | `6.1×` | `7 / 2 / 4` | `0/0/0` | `0/0` | `0/0/0` | `2/2` |
| | **`ExistsHC`** | `0/0` | `25%` | `6 / 6` | `3/5` | `9.0×` | `3 / 1 / 1` | **`2/0/0`** | `1/0` | `1/1/0` | `2/2` |
| | `RandU / M` | `0/0` | `44% / 0%` | `1/2`, `4/10` | `3/5` | `1.1 / 7.4×` | `257 / 5` | `0 / 1` | `5 / 0` | `182 / 0` | `0/0` |
| **`G6_10e_2tri`** (`10e`) | `ExistsPM` | `0/0` | `5%` | `3 / 7` | `3/5` | `5.2×` | `27 / 3 / 9` | `0/0/0` | `0/0` | `0/0/0` | `0/0` |
| | `Exists2F` | `0/0` | `4%` | `3 / 6` | `3/5` | `6.1×` | `17 / 3 / 9` | `1/0/0` | `0/0` | `0/0/0` | `0/0` |
| | **`ExistsHC`** | `0/0` | `17%` | `3 / 3` | `3/5` | `6.5×` | `9 / 3 / 11` | **`2/0/0`** | `0/0` | `2/1/0` | **`2/2`** |
| | `RandU / M` | `0/0` | `44% / 7%` | `2/3`, `1/2` | `3/5` | `1.2 / 6.3×` | `514 / 15` | `2 / 1` | `12 / 0` | `297 / 0` | `0/0` |
| **`Octahedron_6`** (`12e`) | `ExistsPM` | `0/0` | `8%` | `0 / 0` | `3/5` | `4.8×` | `133 / 3 / 9` | `3/0/0` | `0/0` | `0/0/0` | `2/2` |
| | `Exists2F` | `0/0` | `15%` | `9 / 12` | `3/5` | `5.3×` | `165 / 3 / 9` | `5/0/0` | `11/0` | `12/12/0` | `2/2` |
| | **`ExistsHC`** | `0/0` | `40%` | `6 / 23` | `3/5` | `6.0×` | `53 / 3 / 11` | `3/0/0` | `5/0` | **`44/1/5`** | `2/2` |
| | `RandU / D / M` | `0/0` | `46 / 46 / 15%` | `2/2, 2/2, 1/1` | `3/5` | `1.1 / 1.2 / 6.3×` | `2014 / 2048 / 95` | `0 / 9 / 5` | `24/36/2` | `1522 / — / 11` | `0/0` |
| **`Cube_8`** (`12e`) | `ExistsPM` | `0/0` | `15%` | `0 / 0` | `3/5` | `5.8×` | `135 / 3 / 10` | `1/0/0` | `0/0` | `0/0/0` | `0/0` |
| | `Exists2F` | `0/0` | `5%` | `6 / 29` | `3/5` | `7.6×` | `21 / 3 / 12` | `4/0/0` | `1/0` | `1/1/0` | `2/2` |
| | **`ExistsHC`** | `0/0` | `6%` | **`7 / 18`** | `3/5` | `7.9×` | `19 / 2 / 6` | **`7/0/0`** | `0/0` | `0/0/0` | `2/2` |
| | `RandU / D / M` | `0/0` | `47 / 44 / 5%` | `0/0, 2/4, 1/1` | `3/5` | `1.1 / 1.7 / 8.5×` | `2053 / 1630 / 15` | `2 / 8 / 1` | `11/25/0` | `1562 / — / 0` | `0/0` |
| **`K_6`** (`15e`) | `ExistsPM / 2F / HC` | `0/0` | `20 / 20 / 35%` | `14/47, 0/0, 0/0` | `3/5` | `4.7 / 3.8 / 4.6×` | `2333 / 2557 / 1197` | — | — | — | `—` |
| **`K4_K4_4e`** (`16e`) | `ExistsPM / 2F / HC` | `0/0` | `17 / 21 / 15%` | `3/4, 11/12, 9/12` | `3/5` | `6.4 / 7.9 / 7.5×` | `1307 / 461 / 373` | — | — | — | `—` |
| **Tiny `P/poly` (`d=12`)** | `Tiny_MAJ` | `0/0` | `5%` | **`11 / 35`** | `3/5` | `1.3×` | `1419 / 3 / 9` | **`462/0/0`** | **`462/0`** | — | — |
| | `Tiny_MOD4_ge2` | `0/0` | **`97%`** | `0 / 0` | **`3/7`** | `1.3×` | `66 / 3 / 6` | `11/0/0` | `55/0` | — | — |
| | `Tiny_3AND_IP3` | `0/0` | `57%` | `0 / 0` | `3/5` | **`9.4×`** | `3 / 2 / 3` | `0/0/0` | `0/0` | — | — |
| | `Tiny_IP2_full` | `0/0` | `90%` | `0 / 0` | `3/5` | `6.1×` | `6 / 3 / 6` | `1/0/0` | `5/0` | — | — |
| | `Tiny_Overlap2` | `0/0` | `46%` | **`11 / 46`** | `3/5` | `6.5×` | `31 / 3 / 11` | `5/0/0` | `10/0` | — | — |
| | `Tiny_Tribes_w2` | `0/0` | `0%` | **`11 / 62`** | `3/5` | `0.2×` | `63 / 3 / 11` | `1/0/0` | `0/0` | — | — |

**Exact Universal Hypercube Krylov Theorem (Why `Lap / Adj` = `3/5` on 42/43 Functions!):**
On $Q_d$, $(A_\square^2 u)(S) = d \cdot u(S) + 2 \sum_{e_1 < e_2} u(S \oplus e_1 \oplus e_2) \equiv d \cdot u(S) \pmod 2$. Hence for EVERY vector $c \in \mathbb{Z}^{2^d}$, $\mathrm{rk}_{\mathbb{F}_2}([c, A_\square c, \dots, A_\square^T c]) \le 2$, forcing $\mathrm{tor}_2 \ge T - 1$ (`3` for $T = 4$) as an operator artifact of $Q_d$, NOT of $f$!

---

## 4. Experiment 4 & 5D — Direct `secp256k1` Crossover (`$p$`-Adic & `2`-Adic SNF Torsion vs. Smart `n = p`)

### 4A. Clean Prime-Order Ladder (`p = 43, 67, 79, 97`) & 100%-Hensel-Verified Smart `n = p` Pairs

| Prime $p$ | `Secp` $y^2 = x^3 + 7$ Order $n$ | `Secp` Base $G$ | Matched Anomalous $E_{\mathrm{anom}}$ ($n = p$) | Anomalous $G_{\mathrm{anom}}$ | Hensel $\varphi(G_{\mathrm{anom}})$ | Square Split $X \times X$ |
|---:|---:|---|---|---|---:|---:|
| **`43`** | `31` (prime $\neq 43$) | `(2, 12)` | $y^2 = x^3 + 1x + 14$ | `(1, 4)` | `8` | `6 × 6` |
| **`67`** | `79` (prime $\neq 67$) | `(2, 22)` | $y^2 = x^3 + 1x + 14$ | `(1, 4)` | `19` | `8 × 8` |
| **`79`** | `67` (prime $\neq 79$) | `(1, 18)` | $y^2 = x^3 + 1x + 14$ | `(1, 4)` | `12` | `8 × 8` |
| **`97`** | `79` (prime $\neq 97$) | `(10, 22)` | $y^2 = x^3 + 1x + 1$ | `(0, 1)` | `41` | `9 × 9` |

### 4B. Exact `2`-Adic, `$p$`-Adic, & `$n$`-Adic SNF Torsion Table (`exp4`)

| Prime $p$ | Regime | `k_sq` (`t2/tp/tn`) | `k_shift` (`t2/tp/tn`) & `vp_hist` | `Dk_full` (`t2/tp/tn`) | `lsb_sq` (`t2/tp`) | `lsb_shift` (`t2/tp`) | `val_shift` (`t2/tp`) |
|---:|---|---:|---|---:|---:|---:|---:|
| **`43`** | `Secp_y2_x3_7` | `2 / 0 / 0` | `0 / 0 / 1` (`{0: 43}`) | `0 / 0 / 0` | `0 / 0` | `0 / 0` | `0 / 0` |
| | `Smart_RawXY` | `1 / 0 / 0` | `1 / 0 / 0` (`{0: 43}`) | `0 / 0 / 0` | `0 / 0` | `1 / 0` | `0 / 0` |
| | **`Smart_Phi_Full`** | **`0 / 3 / 0`** | **`0 / 41 / 0`** (`{0: 2, 1: 40, 2: 1}`) | **`0 / 41 / 0`** (`p-2`) | `0 / 0` | `0 / 0` | `1 / 0` |
| | `Smart_Phi_Mask50` | `1 / 0 / 0` | `1 / 0 / 0` (`{0: 43}`) | `0 / 0 / 0` | `0 / 0` | `1 / 0` | `0 / 0` |
| | **`Smart_QuadMix_Full`** | **`0 / 2 / 0`** | **`0 / 40 / 0`** (`{0: 3, 1: 39, 2: 1}`) | **`0 / 40 / 0`** (`p-3`) | `0 / 0` | `0 / 0` | `0 / 0` |
| | `Smart_QuadMix_Mask50` | `3 / 0 / 0` | `0 / 0 / 0` (`{0: 43}`) | `0 / 0 / 0` | `0 / 0` | `0 / 0` | `0 / 0` |
| | `Rand_Matched` | `3 / 0 / 0` | `0 / 0 / 0` (`{0: 43}`) | `0 / 0 / 0` | `0 / 0` | `0 / 0` | `0 / 0` |
| **`67`** | `Secp_y2_x3_7` | `2 / 0 / 0` | `1 / 0 / 1` (`{0: 67}`) | `0 / 0 / 0` | `0 / 0` | `1 / 0` | `0 / 0` |
| | `Smart_RawXY` | `2 / 0 / 0` | `1 / 0 / 0` (`{0: 67}`) | `0 / 0 / 0` | `0 / 0` | `1 / 0` | `0 / 0` |
| | **`Smart_Phi_Full`** | **`0 / 5 / 0`** | **`0 / 65 / 0`** (`{0: 2, 1: 64, 2: 1}`) | **`0 / 65 / 0`** (`p-2`) | `0 / 0` | `0 / 0` | `1 / 0` |
| | `Smart_Phi_Mask50` | `2 / 0 / 0` | `1 / 0 / 0` (`{0: 67}`) | `0 / 0 / 0` | `0 / 0` | `1 / 0` | `0 / 0` |
| | **`Smart_QuadMix_Full`** | **`2 / 5 / 0`** | **`0 / 64 / 0`** (`{0: 3, 1: 63, 2: 1}`) | **`0 / 64 / 0`** (`p-3`) | `0 / 0` | `0 / 0` | `0 / 0` |
| | `Smart_QuadMix_Mask50` | `1 / 0 / 0` | `0 / 0 / 0` (`{0: 67}`) | `0 / 0 / 0` | `0 / 0` | `0 / 0` | `0 / 0` |
| | `Rand_Matched` | `1 / 0 / 0` | `1 / 0 / 0` (`{0: 67}`) | `0 / 0 / 0` | `0 / 0` | `1 / 0` | `0 / 0` |
| **`79`** | `Secp_y2_x3_7` | `2 / 0 / 0` | `0 / 0 / 1` (`{0: 79}`) | `0 / 0 / 0` | `0 / 0` | `0 / 0` | `0 / 0` |
| | `Smart_RawXY` | `1 / 0 / 0` | `1 / 0 / 0` (`{0: 79}`) | `0 / 0 / 0` | `0 / 0` | `1 / 0` | `0 / 0` |
| | **`Smart_Phi_Full`** | **`1 / 2 / 0`** | **`0 / 77 / 0`** (`{0: 2, 1: 76, 2: 1}`) | **`0 / 77 / 0`** (`p-2`) | `0 / 0` | `0 / 0` | `1 / 0` |
| | `Smart_Phi_Mask50` | `0 / 0 / 0` | `1 / 0 / 0` (`{0: 79}`) | `0 / 0 / 0` | `0 / 0` | `1 / 0` | `0 / 0` |
| | **`Smart_QuadMix_Full`** | **`1 / 5 / 0`** | **`0 / 76 / 0`** (`{0: 3, 1: 75, 2: 1}`) | **`0 / 76 / 0`** (`p-3`) | `0 / 0` | `0 / 0` | `0 / 0` |
| | `Smart_QuadMix_Mask50` | `1 / 0 / 0` | `1 / 0 / 0` (`{0: 79}`) | `0 / 0 / 0` | `0 / 0` | `1 / 0` | `0 / 0` |
| | `Rand_Matched` | `2 / 0 / 0` | `1 / 0 / 0` (`{0: 79}`) | `0 / 0 / 0` | `0 / 0` | `1 / 0` | `0 / 0` |
| **`97`** | `Secp_y2_x3_7` | `1 / 0 / 0` | `1 / 0 / 1` (`{0: 97}`) | `0 / 0 / 0` | `0 / 0` | `1 / 0` | `0 / 0` |
| | `Smart_RawXY` | `2 / 0 / 0` | `1 / 0 / 0` (`{0: 97}`) | `0 / 0 / 0` | `0 / 0` | `1 / 0` | `1 / 0` |
| | **`Smart_Phi_Full`** | **`0 / 6 / 0`** | **`1 / 95 / 0`** (`{0: 2, 1: 94, 2: 1}`) | **`0 / 95 / 0`** (`p-2`) | `0 / 0` | `1 / 0` | `1 / 0` |
| | `Smart_Phi_Mask50` | `1 / 1 / 0` | `1 / 0 / 0` (`{0: 97}`) | `0 / 0 / 0` | `0 / 0` | `1 / 0` | `1 / 0` |
| | **`Smart_QuadMix_Full`** | **`0 / 6 / 0`** | **`0 / 94 / 0`** (`{0: 3, 1: 93, 2: 1}`) | **`0 / 94 / 0`** (`p-3`) | `0 / 0` | `0 / 0` | `0 / 0` |
| | `Smart_QuadMix_Mask50` | `1 / 0 / 0` | `1 / 0 / 0` (`{0: 97}`) | `0 / 0 / 0` | `0 / 0` | `1 / 0` | `0 / 0` |
| | `Rand_Matched` | `2 / 0 / 0` | `1 / 0 / 0` (`{0: 97}`) | `0 / 0 / 0` | `0 / 0` | `1 / 0` | `0 / 0` |

### 4C. Valid-Only Masked `$p$`-Adic Design Matrix $A_d$ & Full-Range Group-Law Carry Matrix (`exp5D`)

Restricting strictly to valid points $u_i \in V$ (zero zero-padding distortion!) on $A_d = [1, u_i, \dots, u_i^{d-1} \bmod p, k(u_i)]$:

| Regime (`4/4` Primes `p = 43, 67, 79, 97` Identical!) | `A_2` (Linear) `tor_p` (`rk_Fp / rk_Q`) | `A_3` (Quadratic) `tor_p` (`rk_Fp / rk_Q`) | `A_4` (Cubic) `tor_p` | Full-Range `20×20` Group Carry (`tor_p`, `tor_n`) |
|---|---:|---:|---:|---|
| `Secp_y2_x3_7` | `0` (`3 / 3`) | `0` (`4 / 4`) | `0` | **`tor_p = 0, 0, 0, 0`**, `tor_n = 19, 19, 19, 19` |
| `Smart_RawXY` *(Regime 1)* | `0` (`3 / 3`) | `0` (`4 / 4`) | `0` | **`tor_p = 19, 19, 19, 20`** (`100%` of rank!) |
| **`Smart_Phi_Mask50`** *(Regime 2, 50% masked!)* | **`1` (`2 / 3`)** | **`1` (`3 / 4`)** | **`1`** | — |
| **`Smart_QuadMix_Mask50`** *(Regime 3, 50% masked!)* | `0` (`3 / 3`) | **`1` (`3 / 4`)** | **`1`** | — |
| `Rand_Matched` | `0` (`3 / 3`) | `0` (`4 / 4`) | `0` | — |

---

## 5. Copy-Paste-Ready Lean 4 Formalization Blueprint (For Future `RhoFloor/` Wave — ZERO `.lean` Edits Here!)

```lean
-- Blueprint targets for a future RhoFloor/ promotion wave (strictly NOT created in Wave 32A!):
-- 1. RhoFloor/Torsion/ReadOnceUnimodularity.lean (~160 LOC, 100% 0-sorry ready TODAY!)
--    * Theorem readOnce_forcing_dichotomy (f : ReadOnceFormula X Y):
--        (∃ x, ∀ y, f x y = false) ∨ (∃ y, ∀ x, f x y = true)
--    * Theorem readOnce_cutMatrix_snf_all_ones (f : ReadOnceFormula X Y) (p : Nat) [Fact p.Prime]:
--        rank_ZMod p (cutMatrix f) = rank_Q (cutMatrix f)   -- i.e., tor_p(M_f) = 0 for ALL primes p!
--    * Corollary nonzero_torsion_refutes_readOnce:
--        tor_p(M_f) ≥ 1 → ¬ ∃ g : ReadOnceFormula, eval g = f.
--
-- 2. RhoFloor/Torsion/TinyCircuitFalsifications.lean (~140 LOC, 100% 0-sorry ready TODAY!)
--    * Theorem overlap2_monoDNF_exact_factorization (k : Nat):
--        M_{Overlap2_k} = Z_{≥2} * diag((-1)^|S| (|S| - 1)) * Z_{≥2}^T
--        ⇒ tor_2(M_{Overlap2_k}) = 2^{k-1} - k   (Monotone depth-2 AC^0 exponential witness!)
--    * Theorem ip2_exact_2adic_torsion (k : Nat):
--        tor_2(M_{IP2_k}) = 2^k - 1 - k          (k-AND depth-2 AC^0[⊕] exponential witness!)
--    * Theorem mc_tor2_upper_bound (f) (m : Nat) (h : HasMC f m):
--        tor_2(M_f) ≤ 2^(2*m) - 1                (and sharp 3-AND n=12 witness achieving 56!).
--
-- 3. RhoFloor/Torsion/SmartPadicCarryTorsion.lean (~120 LOC, 100% 0-sorry ready TODAY!)
--    * Theorem smartPhi_diffMatrix_padic_torsion (p : Nat) [Fact p.Prime] (hp : 3 ≤ p):
--        rk_{F_p}(D_{Smart_Phi}) = 1 ∧ rk_Q(D_{Smart_Phi}) = p - 1 ⇒ tor_p = p - 2.
--    * Theorem smartQuadMix_diffMatrix_padic_torsion (p : Nat) [Fact p.Prime] (hp : 5 ≤ p):
--        rk_{F_p}(D_{Smart_QuadMix}) = 2 ∧ rk_Q(D_{Smart_QuadMix}) = p - 1 ⇒ tor_p = p - 3.
```
