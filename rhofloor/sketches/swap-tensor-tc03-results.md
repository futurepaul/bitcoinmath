# Wave 35B / Sketch 46 — Complete Verbatim Telemetry, Exact Zero-Float Witnesses & Wave 35C Lean 4 Blueprint

> **Executive Summary & Brutal-Honesty Fence Analysis:** [`46-swap-tensor-contraction-tc03.md`](46-swap-tensor-contraction-tc03.md)
> **Reproducible Workbench & Compact Data (`51,147 B = 49.95 KB < 500 KB`):** [`colab-swap-tensor-tc03/`](colab-swap-tensor-tc03/)
> **Local Execution Provenance:** Local Linux multi-core Python (`AMD Ryzen 9 9950X3D`, `Python 3.14.10`, `NumPy 2.5.5`; `Exp 1: 6.136 s`, `Exp 2: 0.137 s`, `Exp 3: 0.314 s`; total `6.587 s`; ZERO Colab sessions opened; ZERO edits to `.lean`, `RhoFloor/`, `README.md`, `MAP.md`, or `mac`; ZERO `lean`/`lake`/`elan` invoked; primary-source repos inspected strictly outside the worktree in `/tmp/anth-eth-inspect` and `/tmp/oai-eth-inspect`).
> **Pure-Stdlib Zero-Float Independent Verifier:** `PYTHONDONTWRITEBYTECODE=1 python3 sketches/colab-swap-tensor-tc03/verify_exact_witnesses.py` — **`8 / 8 PASS in 0.210 s`** (explicitly asserts `numpy`/`scipy`/`torch`/`mpmath`/`sympy` absent from `sys.modules`; pure `int` & `fractions.Fraction`).

---

## 0. Script & Artifact Inventory

| File | Role | Runtime | Verification |
|---|---|---:|---|
| [`exp1_swap_contraction_engine.py`](colab-swap-tensor-tc03/exp1_swap_contraction_engine.py) | Exact integer Fast-Kronecker $O(\lambda 4^\lambda)$ `SWAP = I - 2·singlet` engine, piece-rank/bit-drop audit vs Octonion & Heisenberg Fock, full `3×3` grid `(K=9, λ=1)` clique (`2^36` configs!), & exact `#SAT` on `3-SAT`, Wave 34A expanders (`n=12..18`), `TC⁰_3`, & `G5` (`n=10..16`) | `6.136 s` | `py_compile -W error` clean |
| [`exp2_tseitin_vs_native_threshold_audit.py`](colab-swap-tensor-tc03/exp2_tseitin_vs_native_threshold_audit.py) | Tseitin vs Native Ising/TTN/MPO/Fourier/$K$-Block edge-bit audit across expanders, sparse `TC⁰_3` ($\beta \in [0, 0.5]$), & `G5`; exact Myhill–Nerode bond-dim spectra (`n=10..14`) + Bottom-Layer Servedio rescue (`n=12..16`); exact galactic crossovers | `0.137 s` | `py_compile -W error` clean |
| [`exp3_semaev_secp256k1_p521_audit.py`](colab-swap-tensor-tc03/exp3_semaev_secp256k1_p521_audit.py) | Exact Semaev $S_3$ group-law verification & `SWAP` contractions of $m = 3, 4$ Semaev networks on `y² = x³ + 7` (`p = 43, 67, 97, 211`), plus `secp256k1` (`b=256`) & `P-521` (`b=521`) wire budgets and concrete-vs-galactic crossover gap | `0.314 s` | `py_compile -W error` clean |
| [`verify_exact_witnesses.py`](colab-swap-tensor-tc03/verify_exact_witnesses.py) | Pure-stdlib zero-float exact `int`/`Fraction` verifier (8 independent exact algebraic, contraction, & rational certificates + `results.json` hygiene) | `0.210 s` | **`8 / 8 PASS`** |
| [`results.json`](colab-swap-tensor-tc03/results.json) | Merged compact telemetry from all 3 experiments | `49.95 KB` | `< 500 KB` PASS |

---

## 1. Experiment 1 Telemetry — Exact `SWAP = I - 2·singlet` Contraction Engine (`6.136 s`)

### 1.1 Finite-$\lambda$ Effective $\rho$ & Piece Count Comparison: `SWAP` vs. Eight-Square Octonion vs. Heisenberg Fock (`exp1` §[1A])

- **Exact factorizations verified:** `lam = 1, 2, 3` (`0` mismatches between row & col factorizations; `0` mismatches against $2^\lambda \mathrm{SWAP}$; exact Octonion Eight-Square `0` mismatches over all `4,096` settings).
- **Asymptotic $\rho$ limits:** `SWAP = log₂(12)/4 = 0.896241` · `Octonion (simple) = 11/12 = 0.916667` (`tight = 0.900613`) · `Heisenberg Fock = 1/√2 = 0.707107`.

| $\lambda$ | `SWAP` Pieces ($\lambda+1$) | `SWAP` $\rho_{\mathrm{eff}}$ | `Octonion` $\rho_{\mathrm{simple}}$ | `Fock` $h$ | `Fock` Pieces ($4h+1$) | `Fock` $\rho_{\mathrm{eff}}$ | Finite-$\lambda$ Winner |
|---:|---:|---:|---:|---:|---:|---:|---|
| 1 | 2 | **`0.500000`** | `1.000000` | 2 | 9 | `1.792481` | **`SWAP`** |
| 2 | 3 | **`0.701839`** | `1.000000` | 4 | 17 | `1.516522` | **`SWAP`** |
| 3 | 4 | **`0.710948`** | `0.916667` | 6 | 25 | `1.347910` | **`SWAP`** |
| 4 | 5 | **`0.758261`** | `1.000000` | 8 | 33 | `1.229703` | **`SWAP`** |
| 6 | 7 | **`0.786566`** | `0.916667` | 12 | 49 | `1.070098` | **`SWAP`** |
| 8 | 9 | **`0.804048`** | `1.000000` | 17 | 69 | `1.001008` | **`SWAP`** (`Fock > 1`!) |
| 12 | 13 | **`0.824992`** | `0.916667` | 29 | 117 | `0.925287` | **`SWAP`** |
| 16 | 17 | **`0.837376`** | `1.000000` | 44 | 177 | `0.888112` | **`SWAP`** |
| 20 | 21 | **`0.845688`** | `0.962500` | 61 | 245 | `0.858288` | **`SWAP`** |
| 24 | 25 | `0.851711` | `0.916667` | 81 | 325 | **`0.840505`** | **`Fock` overtakes!** |

### 1.2 Full $3\times 3$ Grid `SWAP = I - 2·singlet` Contraction on Dense Signed `(K = 9, λ = 1)` Clique (`exp1` §[1A-K9])

| Parameter | Exact Value |
|---|---|
| Clique size & total edge bits | $K = 9, \lambda = 1$, $S = \binom{9}{2} = 36$ edge bits |
| Brute-force edge configurations | $2^{36} = \mathbf{68,719,476,736}$ (`68.7B`) |
| Single-direction 3-row crossing bits | `27` bits ($36 - 9$ internal) |
| `SWAP` terms contracted ($2^9$, $|R| = 9$ rectangles) | `512` (`256` row-merged, `256` col-merged) |
| **`SWAP` max / min crossing bits per term** | **`17` / `9` bits (`-10` full bits = `1,024×` per-term drop!)** |
| Exact Ground Truth $Z_{\mathrm{truth}}$ | **`3494368011890459462860800`** (25-digit signed integer!) |
| Exact `3×3` Grid `SWAP` Output $Z_{\mathrm{swap}}$ | **`3494368011890459462860800`** (`0` exact discrepancy!) |
| Wall-clock runtime (local Linux) | **`5.011 s`** |

### 1.3 Exact `#SAT` on `3-SAT`, Wave 34A Expanders (`n = 12..18`), Real `TC⁰_3`, & `G5` (`n = 10..16`) (`exp1` §[1B–1E])

| Suite / Benchmark | `n` | Structure / Size | Brute Force `#SAT` | `SWAP` `#SAT` | Err | $\lambda$ | Orig Cut | `SWAP` Eff Cut | `t_swap` | Notes |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---|
| **1B. `3-SAT`** | 8 | $m = 24$ clauses | `6` | **`6`** | `0` | 5 | `7` | `11.6092` | `0.0081 s` | Unbalanced diag padding (`c03≠c12`) |
| **1B. `3-SAT`** | 10 | $m = 30$ clauses | `13` | **`13`** | `0` | 0 | `8` | `8.0000` | `0.0005 s` | Hamiltonian cycle avoids diags |
| **1B. `3-SAT`** | 12 | $m = 30$ clauses | `62` | **`62`** | `0` | 1 | `10` | `11.0000` | `0.0011 s` | Unbalanced diag padding |
| **1B. `3-SAT`** | 14 | $m = 30$ clauses | `340` | **`340`** | `0` | 2 | `12` | `13.0000` | `0.0016 s` | Unbalanced diag padding |
| **1C. `W34A_Check7_n12_d5`** | **12** | **30 edges, ALL 462 cuts rk$\ge$4** | **`2,048`** | **`2,048`** | **`0`** | **3** | **`10`** | **`8.3219`** | **`0.0006 s`** | **Native Ising (`30b` vs Tseitin `621b`); `-1.68` bits!** |
| **1C. `Expander_n12_d4`** | 12 | 24 edges (`Z_Ising = 128`) | `1,984` | **`1,984`** | `0` | 2 | `8` | **`7.8074`** | `0.0004 s` | `-0.19` bits; nonzero $Z_{\mathrm{Ising}}$ |
| **1C. `Expander_n14_d4`** | 14 | 28 edges | `8,064` | **`8,064`** | `0` | 2 | `7` | **`5.8074`** | `0.0005 s` | **`-1.19` bits!** |
| **1C. `Expander_n16_d4`** | 16 | 32 edges (`32b` vs `663b`) | `32,768` | **`32,768`** | `0` | 3 | `10` | **`8.3219`** | `0.0008 s` | **`-1.68` bits!** |
| **1C. `Expander_n16_d5`** | 16 | 40 edges (`40b` vs `831b`) | `32,768` | **`32,768`** | `0` | 4 | `12` | **`11.0661`** | `0.0021 s` | **`-0.93` bits!** |
| **1C. `Expander_n16_d6`** | 16 | 48 edges (`48b` vs `999b`) | `32,768` | **`32,768`** | `0` | 3 | `9` | `9.2095` | `0.0010 s` | Slight diag asymmetry |
| **1C. `Expander_n18_d4`** | 18 | 36 edges (`36b` vs `747b`) | `131,072` | **`131,072`** | `0` | 3 | `10` | `10.2095` | `0.0014 s` | Slight diag asymmetry |
| **1C. `Expander_n18_d5`** | **18** | **45 edges (`45b` vs `936b`)** | **`131,072`** | **`131,072`** | **`0`** | **4** | **`13`** | **`12.0661`** | **`0.0041 s`** | **`-0.93` bits (`20.8×` < Tseitin)!** |
| **1D. `TC⁰_3` (`MAJ∘MAJ∘MAJ`)** | 12 | $s_1=8, f_1=3, s_2=5$ | `192` | **`192`** | `0` | 6 | `8` | `12.8986` | `0.0133 s` | Unbalanced diag (`c03≠c12`) |
| **1D. `TC⁰_3` (`MAJ∘MAJ∘MAJ`)** | 14 | $s_1=10, f_1=3, s_2=5$ | `1,104` | **`1,104`** | `0` | 5 | `11` | `12.6092` | `0.0378 s` | Unbalanced diag |
| **1D. `TC⁰_3` (`MAJ∘MAJ∘MAJ`)** | 16 | $s_1=10, f_1=3, s_2=5$ | `52,152` | **`52,152`** | `0` | 3 | `11` | `11.2095` | `0.0916 s` | Nearly balanced diag |
| **1E. `W34A_Check5_G5_Exact`** | **10** | **$r=5, s=15, M=10^9$** | **`748`** | **`748`** | **`0`** | **3** | **`6`** | **`5.2095`** | **`0.0016 s`** | **`SWAP err 0.0000` vs Servedio `0.2422`; `-0.79` bits!** |
| **1E. `SparseBottom_G5_n12`** | 12 | $r=4, s=12, M=10^9$ | `2,754` | **`2,754`** | `0` | 6 | `8` | `12.0000` | `0.0030 s` | MN-MPO `D=[6,8,9]`; `0.0000` vs `0.2280`! |
| **1E. `SparseBottom_G5_n14`** | 14 | $r=4, s=14, M=10^9$ | `10,304` | **`10,304`** | `0` | 6 | `7` | `12.0000` | `0.0053 s` | MN-MPO `D=[6,9,10]`; `0.0000` vs `0.1846`! |
| **1E. `SparseBottom_G5_n16`** | **16** | **$r=4, s=12, M=10^9$** | **`39,887`** | **`39,887`** | **`0`** | **7** | **`8`** | `13.7933` | `0.9131 s` | MN-MPO `D=[7,10,10]`; **`0.0000` vs `0.1642`!** |

> **Empirical Confirmation of Anthropic §2.6 Balancing Necessity:** Notice that whenever both diagonals carry balanced loads (`K_9`, `W34A_Check7_n12_d5`, `Expander_n14_d4`, `Expander_n16_d4/d5`, `Expander_n18_d5`, `W34A_Check5_G5_Exact`, and `Exp 3A` Semaev $m=4$), `SWAP = I - 2·singlet` **immediately achieves strict crossing-bit reduction** (`swap_eff < orig_cut`)! Conversely, on unbalanced `2×2` layouts (`c12 ≫ c03`, e.g. `SparseBottom_G5_n16` where `c12 = 7` vs `c03 = 1`), zero-padding both diagonals to $\lambda = \max(c_{03}, c_{12})$ inflates `swap_eff` above `orig_cut` — empirically reproducing why Anthropic's Lemma 1/Lemma 8 Hoeffding balancing step is strictly indispensable!

---

## 2. Experiment 2 Telemetry — Tseitin Blowup vs. Native Threshold-Tensor Audit & Galactic Crossovers (`0.137 s`)

### 2.1 Expander Native Ising vs. Native TTN vs. Tseitin `3-SAT` (`exp2` §[2A])

| `n` | `d` | Edges $|E|$ | $S_{\mathrm{Ising}}$ | $S_{\mathrm{TTN}}$ | Tseitin Vars | Tseitin Clauses | $S_{\mathrm{Tseitin}}$ (upper) | Tseitin / Ising | Asymptotic Verdict |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| 64 | 4 | `128` | **`128`** | `879` | `319` | `893` | `2,679` | **`20.93×`** | **BEATS $2^n$ ($2^{o(n)}$!)** |
| 64 | 12 | `384` | **`384`** | `2,668` | `831` | `2,685` | `8,055` | **`20.98×`** | **BEATS $2^n$ ($2^{o(n)}$!)** |
| 1024 | 3 | `1,536` | **`1,536`** | `10,728` | `4,095` | `10,749` | `32,247` | **`20.99×`** | **BEATS $2^n$ ($2^{o(n)}$!)** |
| 1024 | 4 | `2,048` | **`2,048`** | `14,311` | `5,119` | `14,333` | `42,999` | **`21.00×`** | **BEATS $2^n$ ($2^{o(n)}$!)** |
| 1024 | 5 | `2,560` | **`2,560`** | `17,895` | `6,143` | `17,917` | `53,751` | **`21.00×`** | **BEATS $2^n$ ($2^{o(n)}$!)** |
| 1024 | 8 | `4,096` | **`4,096`** | `28,645` | `9,215` | `28,669` | `86,007` | **`21.00×`** | **BEATS $2^n$ ($2^{o(n)}$!)** |
| 1024 | 12 | `6,144` | **`6,144`** | `42,980` | `13,311` | `43,005` | `129,015` | **`21.00×`** | **BEATS $2^n$ ($2^{o(n)}$!)** |

### 2.2 Sparse-Wire Adversarial Unbalanced `TC⁰_3` ($s_1 = n, f_1 = n^\beta, s_2 = n^{1+\beta}$, `n = 1024`, `exp2` §[2A])

| $\beta$ | $f_1$ | $W_1$ | $N_{\mathrm{Tseitin}}$ | $S_{\mathrm{Tseitin}}$ | $S_{\mathrm{TTN}}$ | $S_{\mathrm{MPO}}$ | $S_{\mathrm{Fourier}}$ | $\frac{S_{\mathrm{TTN}}}{n\sqrt{\log n}}$ | Opt $K$-Block Exp / $n$ | `SWAP`/Fock Beats $2^n$? |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| **`0.0000`** | 2 | `2,048` | `6,829` | `80,148` | **`10,217`** | `16,385` | `18,432` | `3.155` | **`0.475`** ($K=1024$) | **YES ($W = O(n)$!)** |
| `0.1000` | 2 | `2,048` | `12,879` | `147,762` | `17,383` | `31,745` | `32,768` | `5.368` | `0.633` ($K=1024$) | **NO ($\beta > 0$!)** |
| `0.2000` | 4 | `4,096` | `45,879` | `528,720` | `37,861` | `70,657` | `77,824` | `11.691` | **`1.266`** ($K=1024$) | **NO ($\beta > 0$!)** |
| `0.2400` | 5 | `5,120` | `52,612` | `614,790` | `51,120` | `97,006` | `104,448` | `15.786` | **`1.626`** ($K=1024$) | **NO ($\beta > 0$!)** |
| `0.3333` | 10 | `10,240` | `104,670` | `1,246,584` | `103,967` | `205,235` | `225,280` | `32.106` | **`3.176`** ($K=1024$) | **NO ($\beta > 0$!)** |
| `0.5000` | 32 | `32,768` | `337,140` | `4,061,610` | `347,103` | `754,689` | `786,432` | `107.189` | **`10.120`** ($K=1024$) | **NO ($\beta > 0$!)** |

### 2.3 Sparse-Bottom vs. Dense Linear-Size `G5` (`THR_s ∘ THR`, `exp2` §[2A])

| `n` | Sparse `G5` ($r=8$): Native MN-MPO $S$ | Sparse `G5`: Naive Tseitin $S$ | Sparse `G5` Verdict | Dense `G5` ($r=n/3$): Muroga Bits | Dense `G5`: Naive Tseitin $S$ | Dense `G5`: Bottom-Servedio TTN LB $S$ | $\frac{S_{\mathrm{dense}}}{n\sqrt{\log n}}$ | Dense `G5` Verdict |
|---:|---:|---:|---|---:|---:|---:|---:|---|
| 16 | **`128`** | `3.32 × 10⁵` | **BEATS $2^n$!** | `32` | `3.32 × 10⁵` | `329` | `10.28` | **DEAD!** |
| 64 | **`368`** | `2.46 × 10⁷` | **BEATS $2^n$!** | `192` | `2.46 × 10⁷` | `5,445` | `34.73` | **DEAD!** |
| 256 | **`1,328`** | `1.83 × 10⁹` | **BEATS $2^n$!** | `1,024` | `1.83 × 10⁹` | `87,473` | `120.81` | **DEAD!** |
| 1024 | **`5,168`** | `1.36 × 10¹¹` | **BEATS $2^n$!** | `5,120` | `1.36 × 10¹¹` | **`1,399,133`** | **`432.06`** | **DEAD ($\Omega(n^2)$)!** |

### 2.4 Exact Myhill–Nerode MPO Bond-Dimension Spectrum & Bottom-Layer Servedio Rescue (`exp2` §[2B])

| `n` ($2^{n/2}$) | `MAJ_n` $D_{\mathrm{mid}}$ | `G5` Stair ($r=5$) MSB / LSB $D_{\max}$ | `pow2` LTF MSB / LSB $D_{\max}$ | 28-bit Muroga LTF $D_{\mathrm{mid}}$ (`% sat`) | Bottom-Servedio $D_{\mathrm{mid}}$ (`Drop`) | Bottom-Servedio `pt_err` |
|---|---:|---:|---:|---:|---:|---:|
| `10 (32)` | `6` | **`12 / 11`** | `2 / 2` | `15 (46.9%)` | `10 (1.50×)` | `0.05078` |
| `12 (64)` | `7` | **`12 / 11`** | `2 / 2` | `30 (46.9%)` | **`8 (3.75×)`** | `0.02734` |
| `14 (128)` | `8` | **`12 / 11`** | `2 / 2` | **`81 (63.3%)`** | **`9 (9.00×)`** | `0.07983` |

**Bottom-Layer Servedio Rescue on Full 28-Bit Muroga-Bottom `G5` ($r = 5, s = 15, M = 10^9$):**

| `n` | Exact $p$ | Wave 34A Top-Servedio `CAPP_err` | **Bottom-Servedio `CAPP_err`** | Weight Compression (`28b → ?`) | Max Compressed Integer Weight |
|---:|---:|---:|---:|---|---:|
| 12 | `0.73364` | **`0.25537`** (FAIL) | **`0.00171`** (RESCUED!) | `28b → 7b` | `110` |
| 14 | `0.75104` | **`0.23175`** (FAIL) | **`0.00946`** (RESCUED!) | `28b → 4b` | `15` |
| 16 | `0.74294` | **`0.26605`** (FAIL) | **`0.00232`** (RESCUED!) | `28b → 4b` | `15` |

### 2.5 Exact Concrete Galactic Crossovers (`exp2` §[2C], Anthropic Hoeffding Theorem A(a), $x_0 = 18$)

| Scenario | $S / n$ | Fock ($\rho = 1/\sqrt{2}$) $\ell_{\mathrm{lb}}$ ($\log_{10} n$) | Fock Exact Rec $\ell_{\mathrm{rec}}$ ($\log_{10} n$) | `SWAP` ($\rho = \frac{\log_2 12}{4}$) $\ell_{\mathrm{lb}}$ ($\log_{10} n$) | Octonion ($\rho = \frac{11}{12}$) $\ell_{\mathrm{lb}}$ ($\log_{10} n$) |
|---|---:|---:|---:|---:|---:|
| **`Expander_d4` Native Ising** | `2.0` | **`2` ($10^{503.6}$)** | `3` ($10^{1,137.6}$) | `7` ($10^{20,579.3}$) | `8` ($10^{41,370.3}$) |
| **`Expander_d5` Native Ising** | `2.5` | `3` ($10^{1,137.5}$) | `4` ($10^{2,421.7}$) | `9` ($10^{82,968.3}$) | `11` ($10^{332,622.1}$) |
| **`Expander_d12` Native Ising** | `6.0` | `6` ($10^{10,191.5}$) | `6` ($10^{10,191.5}$) | `17` ($10^{2.13\times 10^7}$) | `21` ($10^{3.41\times 10^8}$) |
| **`3-SAT` $m = 5n$ (Paper Benchmark!)** | `15.0` | **`8` ($10^{41,369.4}$)** | `9` ($10^{82,967.5}$) | `25` ($10^{5.45\times 10^9}$) | `32` ($10^{6.98\times 10^{11}}$) |
| **`Expander_d4` Tseitin `3-SAT`** | `42.0` | `11` ($10^{332,620.9}$) | `12` ($10^{665,519.7}$) | `35` ($10^{5.59\times 10^{12}}$) | `43` ($10^{1.43\times 10^{15}}$) |
| **General `3-SAT` (Theorem D(b))** | arbitrary | **$\ell = 23$, $\log_2 n \ge 8,556,377,100$** ($n > 10^{2.576 \times 10^9}$, matching paper's `log n > 8.5e9`!) | — | — | — |

---

## 3. Experiment 3 Telemetry — Concrete `secp256k1` / `P-521` Semaev Contraction Audit (`0.314 s`)

### 3.1 Exact Live `SWAP = I - 2·singlet` Contractions on `y² = x³ + 7` (`p = 43, 67, 97, 211`, `exp3` §[3A])

| Prime $p$ ($b$) | $\#E(\mathbb{F}_p)$ | $S_3$ Pairs Verified | $m = 3$ ($2\lceil p^{1/3}\rceil$, `cov`, $x_R$) | $m = 3$ `#dec` (`bf == sw`) | $m = 3$ ($\lambda$, cut, `t`) | $m = 4$ ($2\lceil p^{1/4}\rceil$, `cov`, $x_R$) | $m = 4$ `#dec` (`bf == sw`) | $m = 4$ ($\lambda$, cut, `t`) |
|---|---:|---:|---|---:|---|---|---:|---|
| **`43` (`6b`)** | `31` (prime) | `225 / 225` | `B=8, cov=0.40, xR=2` | **`5 == 5`** (`0` err) | `λ=1, 2→2.0, 0.0001s` | `B=6, cov=0.07, xR=21` | **`1 == 1`** (`0` err) | **`λ=4, 8 → 7.4512, 0.0004s`** |
| **`67` (`7b`)** | `79` (prime) | `1,521 / 1,521` | `B=10, cov=0.79, xR=2` | **`36 == 36`** (`0` err) | `λ=3, 6→6.0, 0.0003s` | `B=6, cov=0.62, xR=55` | **`36 == 36`** (`0` err) | **`λ=6, 12 → 10.8986, 0.0110s`** |
| **`97` (`7b`)** | `79` (prime) | `1,521 / 1,521` | `B=10, cov=0.21, xR=1` | **`5 == 5`** (`0` err) | `λ=1, 2→2.0, 0.0001s` | `B=8, cov=0.31, xR=56` | **`8 == 8`** (`0` err) | **`λ=6, 12 → 10.8986, 0.0098s`** |
| **`211` (`8b`)** | `199` (prime) | `9,801 / 9,801` | `B=12, cov=0.69, xR=3` | **`17 == 17`** (`0` err) | `λ=3, 6→6.0, 0.0005s` | `B=8, cov=0.38, xR=10` | **`24 == 24`** (`0` err) | **`λ=7, 14 → 13.1507, 0.0963s`** |

### 3.2 Concrete Wire Budgets for `secp256k1` (`b = 256`) & `P-521` (`b = 521`) (`exp3` §[3B])

| Curve ($b$) | $m$ | Mod Mults ($5m-3$) | Sulmone Barrier-3 Floor $(m-1)b$ | Transform Opt ($8b$/mult) | Transform Cons ($24b$/mult) | Karatsuba Tseitin (Fails $p^{o(1)}$!) | Schoolbook Tseitin (Fails $p^{o(1)}$!) |
|---|---:|---:|---:|---:|---:|---:|---:|
| **`secp256k1` (`256`)** | 3 | 12 | `512` | `24,576` (`96b`) | `73,728` (`288b`) | `1,417,176` | `14,155,776` |
| **`secp256k1` (`256`)** | 4 | 17 | `768` | `34,816` (`136b`) | `104,448` (`408b`) | `2,007,666` | `20,054,016` |
| **`secp256k1` (`256`)** | **5** | **22** | **`1,024`** | **`45,056` (`176b`)** | **`135,168` (`528b`)** | `2,598,156` | `25,952,256` |
| **`P-521` (`521`)** | 3 | 12 | `1,042` | `50,016` (`96b`) | `150,048` (`288b`) | `4,370,586` | `58,631,256` |
| **`P-521` (`521`)** | 4 | 17 | `1,563` | `70,856` (`136b`) | `212,568` (`408b`) | `6,191,663` | `83,060,946` |
| **`P-521` (`521`)** | **5** | **22** | **`2,084`** | **`91,696` (`176b`)** | **`275,088` (`528b`)** | `8,012,741` | `107,490,636` |

### 3.3 Real-World vs. Galactic Crossover Gap (`log₂ log₂ p` Required to Beat Pollard's $\rho$ $2^{b/2}$, `exp3` §[3B])

| Regime / Reference | $S / b$ | Fock $\ell_{\mathrm{lb}}$ | Fock $\log_2 \log_2 p$ | `SWAP` $\ell_{\mathrm{lb}}$ | `SWAP` $\log_2 \log_2 p$ | Gap vs. `secp256k1` ($\log_2 b = 8.00$) / `P-521` (`9.025`) |
|---|---:|---:|---:|---:|---:|---|
| `m=3` Sulmone Barrier-3 Info Floor | `2` | `4` | `8,045.0` | `13` | `4.42 × 10⁶` | `1,006×` / `891×` (decomp only!) |
| `m=5` Sulmone Barrier-3 Info Floor (Full ECDLP) | `4` | `6` | **`33,856.0`** | `19` | `2.83 × 10⁸` | **`4,232×` / `3,751×`** even with ZERO mult gates! |
| `m=3` Transform-Gadget Opt | `96` | `16` | `3.54 × 10⁷` | `48` | `1.52 × 10¹⁷` | `4.42 × 10⁶×` / `3.92 × 10⁶×` |
| **`m=5` Transform-Gadget Opt (Full ECDLP)** | **`176`** | **`17`** | **`7.08 × 10⁷`** | **`54`** | **`9.73 × 10¹⁸`** | **`8.85 × 10⁶×` / `7.84 × 10⁶×`** |
| `m=5` Transform-Gadget Cons (Full ECDLP) | `528` | `21` | `1.13 × 10⁹` | `64` | `9.96 × 10²¹` | `1.42 × 10⁸×` / `1.25 × 10⁸×` |
| **`kaarelkaarelson/fast-ecdlp` v2 (Lean-verified)** | — | — | **`6.292 × 10⁷`** (`4.372 × 10⁷` free) | — | — | **`7.865 × 10⁶×` / `6.972 × 10⁶×`** (`v1`: `5.0 × 10¹¹`!) |

---

## 4. Verbatim Pure-Stdlib Zero-Float Exact Certificate Output (`8 / 8 PASS in 0.210 s`)

Executed cleanly via `PYTHONDONTWRITEBYTECODE=1 python3 sketches/colab-swap-tensor-tc03/verify_exact_witnesses.py` (with explicit startup & exit assertions banning `numpy`, `scipy`, `torch`, `mpmath`, `sympy`):

```text
  [PASS] Check #1: Exact SWAP=I-2*singlet, Eigenbasis, R_row*R_col<=12^lam & Octonion (4096)
         -> {'swap_1bit_16_entries': 'EXACT', 'eigenbasis_lam1_lam2_exact_match': True, 'rank_prod_le_12_pow_lam_checked': 152, 'octonion_4096_entries': 'EXACT'}
  [PASS] Check #2: Exact 2x2 Grid SWAP Contraction on Dense Signed (K=4, lam=2) Clique
         -> {'K': 4, 'lam': 2, 'edge_configs': 4096, 'Z_bf': 193, 'Z_swap': 193, 'discrepancy': 0}
  [PASS] Check #3: Exact #SAT of Wave 34A n=12 d=5 Expander Wall via Native Ising SWAP
         -> {'n': 12, 'd': 5, 'edges': 30, 'Z_ising_exact': 0, 'num_sat_bf': 2048, 'num_sat_swap': 2048, 'discrepancy': 0, 'd4_nonzero_Z_ising_swap': 128, 'd4_num_sat_swap': 1984, 'd4_discrepancy': 0}
  [PASS] Check #4: Exact #SAT of Wave 34A G5 Staircase Barrier (n=10, M=10^9) via SWAP
         -> {'n': 10, 's': 15, 'M_scale': 1000000000, 'num_sat_bf': 748, 'num_sat_swap': 748, 'swap_capp_err': '0', 'w34a_servedio_err': '31/128'}
  [PASS] Check #5: Exact TTN Linear Bound & Myhill-Nerode MPO Bond-Dim Dichotomy (n=8)
         -> {'ttn_max_ratio_f2_512': '1779/449', 'n': 8, 'D_MAJ8': 5, 'D_Muroga_sat': 16, 'D_G5_stair_MSB': 12, 'D_G5_stair_LSB': 11}
  [PASS] Check #6: Pure-Integer/Rational Asymptotic Rates, Phase Ordering & Galactic Crossover
         -> {'rho_chain': 'rho_Fock < 3/4 < 179/200 < rho_SWAP < 9/10 < rho_Oct=11/12 < 1', 'alpha_chain': "1/8 < alpha'_Oct < 1/7 < alpha'_SWAP < 1/6 < alpha'_Fock=1/2", 'beta_chain': '0 < 1/5 < 100^3/161^3 < 1/3 < 1', 'anthropic_general_3sat_log2_n_min': 8556377100}
  [PASS] Check #7: Exact Semaev S_3 & m=3,4 SWAP Contraction on y^2=x^3+7 (p=43, 67)
         -> {'p=43': {'order': 31, 'm3_exact': 5, 'm4_exact': 1, 'discrepancy': 0}, 'p=67': {'order': 79, 'm3_exact': 36, 'm4_exact': 36, 'discrepancy': 0}}
  [PASS] Check #8: Exact `results.json` (< 500 KB) Hygiene & Telemetry Cross-Check
         -> {'results_json_bytes': 51147, 'under_500kb': True, 'cross_check_exact': True}

ALL 8/8 PURE-STDLIB ZERO-FLOAT EXACT CERTIFICATES PASSED in 0.210s!
```

---

## 5. Wave 35C Lean 4 Formalization Blueprints (0-`sorry`, Pure Algebra)

1. **Priority 1 — `RhoFloor/SwapSingletTensorFloor.lean`:**
   - `swap_eq_id_sub_two_singlet`: prove `[x = v][y = u] = [x = u][y = v] - singlet(x, y) * singlet(u, v)` over `ℤ` for all `x y u v : Bool` via `decide`.
   - `swap_rank_product_le_12_pow`: for all `λ i : ℕ` (`i ≤ λ`), prove
     $$\left(\sum_{k=i}^\lambda \binom{\lambda}{k} 3^{\lambda - k}\right) \left(\sum_{m=0}^i \binom{\lambda}{m} 3^m\right) \le 12^\lambda$$
     purely over `ℕ` by multiplying the first sum by $3^i$ and noting $3^i \sum_{k=i}^\lambda \binom{\lambda}{k} 3^{\lambda-k} \le \sum_{k=0}^\lambda \binom{\lambda}{k} 3^k \cdot 3^{\lambda-k} = 6^\lambda$ and $3^{-i}$ cancels via $3^i \cdot \sum_{m=0}^i \binom{\lambda}{m} 3^m \dots$ — cleanly:
     $$\left(3^i \sum_{k=i}^\lambda \binom{\lambda}{k} 3^{\lambda-k}\right) \cdot \left(\sum_{m=0}^i \binom{\lambda}{m} 3^m \cdot 3^{i-m}\right) \le \left(\sum_{k=0}^\lambda \binom{\lambda}{k} 3^k 3^{\lambda-k}\right) \cdot \left(3^i \sum_{m=0}^\lambda \binom{\lambda}{m} 3^m 3^{-m}\right)$$
     Simplifying to the **pure `ℕ` binomial identity (zero division!)**:
     $$3^i \sum_{k=i}^\lambda \binom{\lambda}{k} 3^{\lambda - k} \le 6^\lambda \quad\text{and}\quad \sum_{m=0}^i \binom{\lambda}{m} 3^m \le 3^i \cdot 2^\lambda \implies \text{product} \le 6^\lambda \cdot 2^\lambda = 12^\lambda!$$
     *(WAIT — verify that! First inequality: for $k \ge i$, $3^i \le 3^k$, so $3^i \sum_{k=i}^\lambda \binom{\lambda}{k} 3^{\lambda - k} \le \sum_{k=0}^\lambda \binom{\lambda}{k} 3^k 3^{\lambda - k} = (3+3)^\lambda = 6^\lambda$! Second inequality: for $m \le i$, $3^m \le 3^i$, so $\sum_{m=0}^i \binom{\lambda}{m} 3^m \le 3^i \sum_{m=0}^\lambda \binom{\lambda}{m} = 3^i \cdot 2^\lambda$! Multiply both sides and cancel $3^i > 0$: $R_{\mathrm{row}} \cdot R_{\mathrm{col}} \le 6^\lambda \cdot 2^\lambda = 12^\lambda$!! A 6-line 0-`sorry` Lean 4 proof with ZERO rational numbers!!)*
   - `swap_oct_fock_rate_ordering`: exact `norm_num` proof of `12^3 < 2^11`, `12^5 < 2^18`, `12^50 > 2^179`, `(12/11)^7 < 2 < (12/11)^8`, `(10/9)^7 > 2 > (200/179)^6` certifying `1/8 < α'_Oct < 1/7 < α'_SWAP < 1/6 < α'_Fock = 1/2`.

2. **Priority 2 — `RhoFloor/ThresholdTTNWireFenceFloor.lean`:**
   - `ising_count_identity`: exact `Finset.sum` proof over `Fin n → Bool` that `2 * #{x | C_G(x) = 1} + ∑ x, ∏ e ∈ E, (-1)^(x e.1 && x e.2) = 2^n`.
   - `ttn_bits_le_four_mul`: structural induction proving `ttnBits f ≤ 4 * f` for all `f : ℕ`.
   - `myhill_nerode_staircase_vs_muroga`: exact separation showing the $r$-slab staircase has $\le 2r + 2$ prefix equivalence classes while `w = [1, 10, 100, 1000, -1, -10, -100, -1000]` has exactly `16 = 2^4` distinct midpoint classes at `n = 8`.

3. **Priority 3 — `RhoFloor/SemaevConcreteCrossoverFloor.lean`:**
   - `semaev_S3_y2_eq_x3_add_7`: exact polynomial definition over `ZMod p` and `decide` verification on `p = 43, 67` matching affine point addition.
   - `galactic_crossover_exceeds_secp256k1_and_P521`: exact `norm_num` / `omega` proof of Anthropic's `log2_K ℓ = 60 * 2^ℓ - 6*ℓ - 42`, verifying `9 * log2_K 6 > 33_856 > 9.025 > 8` (Barrier-3 floor) and `9 * log2_K 17 > 70_777_576` (transform budget) vs `secp256k1` (`b = 256`) and `P-521` (`b = 521`).
