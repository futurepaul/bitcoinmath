# Wave 36B Technical Results — Hybrid FMM + `SWAP` Fusion on `TC⁰_3` ($\beta \ge 1/5$) & `THR_n ∘ 4-bit-THR`, Full Unconditional 0-`sorry` Closure of Dream Paper Bounty `#4B` (Theorem 15), & Native Linux Lean 4 Proofs

- **Branch / Worktree:** `t3/hybrid-swap-fmm-bounty4b` (local 32-core Linux `AMD Ryzen 9 9950X3D`, Btrfs Copy-on-Write `.lake`, `Lean 4.36.0`, `Python 3.14.10`; **zero** Colab sessions opened; **zero** touches to `mac`, `RhoFloor.lean`, `README.md`, `MAP.md`, or any existing `.lean` file).
- **Native Linux 0-`sorry` Lean 4 Module:** [`RhoFloor/HybridSwapFmmAndBounty4BFloor.lean`](../RhoFloor/HybridSwapFmmAndBounty4BFloor.lean) (**0 errors, 0 warnings, 0 `sorry`, 0 `admit`, 0 `axiom`, 0 `native_decide`, 0 `unsafe`/`implemented_by`/`extern`**; every headline theorem verified strictly within `[propext, Classical.choice, Quot.sound]`).
- **Executive Synthesis:** [`48-hybrid-fmm-swap-and-bounty4b-matroid.md`](48-hybrid-fmm-swap-and-bounty4b-matroid.md).
- **Reproducible Artifact Suite:** [`colab-hybrid-fmm-swap-bounty4b/`](colab-hybrid-fmm-swap-bounty4b/) — 6 self-contained experiment scripts (`exp1`, `exp1b`, `exp1c`, `exp1d`, `exp2`, `exp3`), 1 independent pure-stdlib zero-float exact verifier ([`verify_exact_witnesses.py`](colab-hybrid-fmm-swap-bounty4b/verify_exact_witnesses.py), **`7 / 7 PASS`**), and compact consolidated summary [`results.json`](colab-hybrid-fmm-swap-bounty4b/results.json) (`23,234 bytes = 22.7 KB < 500 KB`).

---

## 1. Execution Provenance & Pure-Stdlib Zero-Float Exact Verifier Log

| Run | Script | Environment | Wall Time | Exit | Scope |
|---|---|---|---:|---:|---|
| Exp 1 | [`exp1_bounty4b_polysection_hunt.py`](colab-hybrid-fmm-swap-bounty4b/exp1_bounty4b_polysection_hunt.py) | Local 32-core (`uv run --with scipy --with python-sat`) | `17.431 s` | `0` | 7 handcrafted traps + `HalfButterfly` (`|W|=21,862`) + `1,920` concrete strict `> 11/4` batches (`Tri(1..3)`, `2-Stage`, `3-Stage`, `Hall2→2S`) |
| Exp 1B | [`exp1b_abstract_u3_counterexample_hunt.py`](colab-hybrid-fmm-swap-bounty4b/exp1b_abstract_u3_counterexample_hunt.py) | Local 32-core (`uv run --with scipy --with python-sat`) | `5.128 s` | `0` | 28-core sweep of `11,200` abstract-$(\star)$ (`4|E_3(S)| + 2|R_2(S)| \ge 11|S| + 1`) hypergraphs |
| Exp 1C | [`exp1c_push_to_limit.py`](colab-hybrid-fmm-swap-bounty4b/exp1c_push_to_limit.py) | Local 32-core (`uv run --with scipy --with python-sat`) | `9.405 s` | `0` | Wave 30B/33B killers + 24-core evolutionary attacker (`25,306` valid exact-$(\star)$ mutations) + `> 5/2` sharpness controls (`3-pin` & `7-pin`) |
| Exp 1D | [`exp1d_verify_bounty4b_proof.py`](colab-hybrid-fmm-swap-bounty4b/exp1d_verify_bounty4b_proof.py) | Local 32-core (`uv run --with scipy --with python-sat`) | `3.298 s` | `0` | Constructive exact symbolic `BoolPoly(R_2)` verification of Theorem 15 (Submodular `(4,3,2)`-Demotion) across handcrafted traps, `17pin_Bmaxuc_breaker`, and `500` random adversarial `$(\star)$` graphs (`all_1` & random `y`) |
| Exp 2 | [`exp2_hybrid_fmm_swap_tc03_and_g5.py`](colab-hybrid-fmm-swap-bounty4b/exp2_hybrid_fmm_swap_tc03_and_g5.py) | Local 32-core (`python3` + NumPy) | `0.820 s` | `0` | Arch 1A hybrid wall & hypergraph spectrum + Arch 1B live zero-float NTT Fourier-Decoupled Hybrid `SWAP` (`7 / 7` benchmarks `n=12..18`) + Arch 2 (`THR_s ∘ 4-bit-THR` Fourier/Fejér, $K$-block Fock, and 4-bit `G5` SVD) |
| Exp 3 | [`exp3_affine_subspace_dag_lifting_probe.py`](colab-hybrid-fmm-swap-bounty4b/exp3_affine_subspace_dag_lifting_probe.py) | Local 32-core (`python3`) | `0.001 s` | `0` | Exact `IP_2`, `IP_3` vs. `XOR_2` quadric-fiber audit & high cross-rank ($r_{\mathrm{eq}} = m$) affine min-entropy simulation |
| Verifier | [`verify_exact_witnesses.py`](colab-hybrid-fmm-swap-bounty4b/verify_exact_witnesses.py) | Plain `python3` (**pure stdlib**, ZERO floats/NumPy/SciPy/PySAT) | `1.251 s` | `0` | **`7 / 7 PASS`** (strictly forbids `numpy`/`scipy`/`torch`/`mpmath`/`sympy`/`pysat` in `sys.modules`) |

### Verbatim Output of `PYTHONDONTWRITEBYTECODE=1 python3 sketches/colab-hybrid-fmm-swap-bounty4b/verify_exact_witnesses.py`
```text
=== Wave 36B Pure-Stdlib Zero-Float Exact Independent Verifier ===
[Check 1 PASS] Wave 35B Core: 16/16 SWAP=I-2*singlet, R_row*R_col<=12^lam (lam=1..16), rate powers, ttnBits(f)<=4f (f=1..512).
[Check 2 PASS] Exact Rational Walls: beta_hybrid = 1/5 < 0.2396 < 1/3 and K-block 4-bit-THR ceiling verified.
  [W34A_Check7_n12_d5 + MAJ_12] M=13 P=17551 lam=3 new_edges=0 | AND=1230 XOR=2098 (0 error vs 2^12 BF)
  [W34A_Check7_n12_d5 + 4bitTHR_12] M=44 P=17909 lam=3 new_edges=0 | AND=1147 XOR=2027 (0 error vs 2^12 BF)
[Check 3 PASS] Pure-stdlib zero-float NTT Fourier-Decoupled Hybrid SWAP matches brute force with 0 error.
  [17pin_Bmaxuc_breaker  ] |U3|=17 EXACT BoolPoly(R2) residual=0, max_deg=1 <= 2
  [quad_R2_F4_cascade    ] |U3|= 5 EXACT BoolPoly(R2) residual=0, max_deg=2 <= 2
[Check 4 PASS] Bounty #4B Theorem 15 exact BoolPoly(R2) certificates, WeightedDegMap margin, & Blueprint4 cap verified.
[Check 5 PASS] Sharpness at > 5/2: 3-pin >5/2 breaks Tri(2); 7-pin >5/2 breaks Tri(3)!
[Check 6 PASS] Quadric-fiber audit: IP_2 (|Q1|=6, max_dim=1, >=3 pieces), IP_3 (|Q1|=28, max_dim=2, >=7 pieces) vs XOR_2 (|Q1|=8, max_dim=3, 1 piece).
[Check 7 PASS] results.json (23234 bytes < 500 KB) verified 100% consistent with live exact checks.
=== ALL 7 / 7 EXACT ZERO-FLOAT VERIFICATION CHECKS PASSED (PURE STDLIB ONLY) ===
```

---

## 2. Mission Part 1 — Complete Verbatim Telemetry (`exp2`)

### 2.1 Architecture 1A: Exact Hybrid Exponent Margin & Random Hypergraph Spectrum (`s_1 = n, f_1 = n^\beta, s_2 = n^{1+\beta}`)

| $\beta$ | Pure Vertex-Sep Margin (`1 - 5β`) | Hybrid `SWAP`/Fock + FMM Margin (`1 - 5β`) | Fock Polylog / FMM $\log^2 n$ at $n = 2^{20}$ | Beats $2^n$ Asymptotically? |
|---:|---:|---:|---:|:---:|
| `0.1000` | `+0.500` | `+0.500` | `0.05` | `True` |
| `0.1500` | `+0.250` | `+0.250` | `0.05` | `True` |
| `0.1800` | `+0.100` | `+0.100` | `0.05` | `True` |
| **`0.2000` (`1/5`)** | **`0.000`** | **`0.000`** | **`0.05`** | **`False` (EXACT WALL!)** |
| `0.2396` (Chen–Tell) | `-0.198` | `-0.198` | `0.05` | `False` |
| `0.2500` | `-0.250` | `-0.250` | `0.05` | `False` |
| `0.3333` (`1/3`) | `-0.6665` | `-0.6665` | `0.05` | `False` |

**Random $f_1$-Uniform Hypergraph Incidence Matrix Spectrum (`M ∈ {0, 1}^{n × n}`):**

| $n$ | $\beta$ | $f_1$ | `rk90` | `rk99` | `rk90 / n` | Spectral Flatness | $\sigma_{\min} / \sigma_{\mathrm{med}}$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| `64` | `0.2000` | `2` | `34` | `46` | `0.5312` | `0.6857` | `0.0000` |
| `64` | `0.3333` | `4` | `33` | `49` | `0.5156` | `0.7051` | `0.0000` |
| `128` | `0.2000` | `3` | `64` | `96` | `0.5000` | `0.6912` | `0.0000` |
| `128` | `0.3333` | `5` | `65` | `99` | `0.5078` | `0.7155` | `0.0062` |
| `256` | `0.2000` | `3` | `133` | `198` | `0.5195` | `0.7267` | `0.0000` |

### 2.2 Architecture 1B: Live Zero-Float Modular NTT Fourier-Decoupled Hybrid `SWAP` Prototype (`7 / 7 PASS`, `0` Exact Error!)

| Benchmark (`Expander + Dense Fan-In-n THR`) | $n$ | $|E|$ | $M$ | NTT Prime $P$ | $\lambda$ | New Edges | `#SAT(AND)` (Err) | `#SAT(XOR)` (Err) | Hybrid Time |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `W34A_Check7_n12_d5 + MAJ_12` | `12` | `30` | `13` | `10000121` | `3` | **`0`** | `1,230` (`0`) | `2,098` (`0`) | `0.0162 s` |
| `W34A_Check7_n12_d5 + 4bitTHR_12` | `12` | `30` | `44` | `10000189` | `3` | **`0`** | `1,147` (`0`) | `2,027` (`0`) | `0.0498 s` |
| `Expander_n14_d4 + MAJ_14` | `14` | `28` | `15` | `10000141` | `4` | **`0`** | `4,960` (`0`) | `8,180` (`0`) | `0.0660 s` |
| `Expander_n14_d4 + 4bitTHR_14` | `14` | `28` | `43` | `10000253` | `4` | **`0`** | `4,828` (`0`) | `8,215` (`0`) | `0.1767 s` |
| `Expander_n16_d4 + MAJ_16` | `16` | `32` | `17` | `10000591` | `3` | **`0`** | `19,608` (`0`) | `32,755` (`0`) | `0.0493 s` |
| `Expander_n16_d5 + MAJ_16` | `16` | `40` | `17` | `10000591` | `3` | **`0`** | `19,744` (`0`) | `32,483` (`0`) | `0.0626 s` |
| `Expander_n18_d4 + MAJ_18` | `18` | `36` | `19` | `10000271` | `4` | **`0`** | `77,696` (`0`) | `131,062` (`0`) | `0.1921 s` |

### 2.3 Architecture 2: `THR_s ∘ 4-bit-THR` (`G5` Post-Bottom-Servedio) — Exact Ceiling $s^*(n) = \Theta(n / \log n)$

**(A) Fourier / Fejér Trigonometric Cutoff on 4-Bit `THR` (`n = 14, M = 96`):**

| Cutoff $K$ | Modes $2K+1$ | Dirichlet $L_1$ | Dirichlet $L_2$ | Fejér $L_1$ | $\log_2((2K+1)^n)$ at $s = n$ |
|---:|---:|---:|---:|---:|---:|
| `2` | `5` | `0.18721` | `0.23431` | `0.25035` | `32.51` (`2.32×` over $n=14$!) |
| `4` | `9` | `0.12005` | `0.17086` | `0.17495` | `44.38` |
| `8` | `17` | `0.07251` | `0.12130` | `0.11307` | `57.22` |
| `16` | `33` | `0.04184` | `0.08273` | `0.06864` | `70.62` |
| `32` | `65` | `0.02618` | `0.04681` | `0.03926` | `84.31` |
| `48` | `96` | `0.00000` | `0.00000` | `0.02709` | `92.19` |

**(B) Exact $K$-Block Variable-Partition + Fock Optimization (`K ∈ [2, n]`):**

| $n$ | Regime $s$ | $s$ | Optimal `best_K` | `K`-Block Fock Ratio (`E/n`) | Bucket-Histogram Ratio | Beats $2^n$ (`K`-Block / Bucket-Hist)? |
|---:|---|---:|---:|---:|---:|:---:|
| `256` | `0.25 n/log n` | `8` | **`2`** | `0.8750` | `0.7288` | `True / True` |
| `256` | `0.50 n/log n` | `16` | **`2`** | `1.2500` | `1.0201` | `False / False` |
| `256` | `n` | `256` | **`2`** | `12.5000` | `12.8219` | `False / False` |
| `1024` | `0.25 n/log n` | `25` | **`2`** | `0.8418` | `0.7189` | `True / True` |
| `1024` | `0.50 n/log n` | `51` | **`2`** | `1.1973` | `0.9978` | `False / True` |
| `1024` | `n` | `1024` | **`2`** | `14.5000` | `14.8219` | `False / False` |
| `4096` | `0.25 n/log n` | `85` | **`2`** | `0.8320` | `0.7227` | `True / True` |
| `4096` | `0.50 n/log n` | `170` | **`2`** | `1.1641` | `0.9869` | `False / True` |
| `4096` | `n` | `4096` | **`2`** | `16.5000` | `16.8219` | `False / False` |
| `65536` | `0.25 n/log n` | `1024` | **`2`** | `0.8125` | `0.7238` | `True / True` |
| `65536` | `0.50 n/log n` | `2048` | **`2`** | `1.1250` | `0.9788` | `False / True` |
| `65536` | `1.00 n/log n` | `4096` | **`2`** | `1.7500` | `1.5201` | `False / False` |
| `65536` | `n/4` | `16384` | **`2`** | `5.5000` | `5.0805` | `False / False` |
| `65536` | `n` | `65536` | **`2`** | **`20.5000`** | **`20.8219`** | **`False / False`** |

**(C) Exact SVD of Linear-Size `4-bit-bottom G5` (`n = 12, 14, 16`):**

| $n$ | $r$ | $s$ | Variable Split | $N_{\mathrm{half}}$ | `rk90` | `rk99` | $\log_2(\mathrm{rk90})/n$ | $\log_2(\mathrm{rk99})/n$ | Exceeds ADWXXZ (`0.1607`) & $\alpha = 0.5$ (`0.2500`)? |
|---:|---:|---:|---|---:|---:|---:|---:|---:|:---:|
| `12` | `4` | `12` | `std_split` | `64` | `8` | `25` | `0.2500` | `0.3870` | `True / True` |
| `12` | `4` | `12` | `interleaved` | `64` | `14` | `39` | **`0.3173`** | **`0.4405`** | `True / True` |
| `14` | `4` | `12` | `std_split` | `128` | `8` | `38` | `0.2143` | `0.3749` | `True / True` |
| `14` | `4` | `12` | `interleaved` | `128` | `16` | `57` | **`0.2857`** | **`0.4166`** | `True / True` |
| `16` | `5` | `15` | `std_split` | `256` | `14` | `82` | `0.2380` | `0.3973` | `True / True` |
| `16` | `5` | `15` | `interleaved` | `256` | `26` | `124` | **`0.2938`** | **`0.4346`** | `True / True` |

---

## 3. Mission Part 2 — Complete Verbatim Telemetry (`exp1`, `exp1b`, `exp1c`, `exp1d`, `exp3`)

### 3.1 Multi-Core Counterexample Hunt & Evolutionary Stress-Test (`38,426` Total Strict `> 11/4` / `$(\star)$` Graphs — `0` Fails!)

| Experiment | Total Tested | `Tri(2)` Pass | `Tri(3)` Pass | `2-Stage` / `Hall2→2S` Pass | Notable Highlights |
|---|---:|---:|---:|---:|---|
| `exp1` Handcrafted (`ok114 = True`) | `6` | `6 / 6` | `6 / 6` | `6 / 6` | `s22_plus_s40_cascade` breaks `Tri(1)` (`deg = 2`), passes `Tri(2)`; `HalfButterfly |W|=21,862` passes greedy (`max_deg = 3`) |
| `exp1` Concrete Strict `> 11/4` Sweep | `1,920` | **`1,920 / 1,920`** | **`1,920 / 1,920`** | **`1,920 / 1,920`** | `72` fail `Tri(1)`, **`0`** fail `Tri(2)` or `Tri(3)` (`max_W = 44, max_U3 = 27`) |
| `exp1b` Abstract-$(\star)$ 28-Core Sweep | `11,200` | **`11,200 / 11,200`** | **`11,200 / 11,200`** | — | All 4 greedy strategies $\le 3$ on all `11,200` (`gt2`: `3–8`, `gt3`: `0`) |
| `exp1c` 24-Core Evolutionary Attacker | `25,306` | **`25,306 / 25,306`** | **`25,306 / 25,306`** | — | `0` `Tri(2)` fails, `0` `Tri(3)` fails; sharpness controls at `> 5/2`: `3-pin` breaks `Tri(2)`, `7-pin` breaks `Tri(3)`! |
| `exp1d` Theorem 15 Exact Symbolic `BoolPoly` | `500 + 7` | **`507 / 507`** | **`507 / 507`** | — | **`0`** residual on every pin (`all_1` & random `y`); `94` no-quad-$S_{2,2}$ graphs have **`max_deg = 1`**; `406` quad-$S_{2,2}$ graphs have **`max_deg = 2`**! |

**Exact Theorem 15 Inductive Case Firing Breakdown across `exp1d` (`507` graphs, `4,613` total inductive steps):**
`A_B1_4: 542`, `B_B2_3: 924`, `C_B3_3: 725`, `D_B4_2: 1,312`, `E_2Z0: 813`, `F1_already_E3: 15`, `F2_quad_R2: 937`, `F3_demote_R2: 139`, **`F4_submod: 206`** — EVERY SINGLE ONE of the 9 formal proof branches fired extensively and passed exact symbolic `BoolPoly(R_2)` verification with `0` residual!

### 3.2 Bonus Probe: `Res(⊕)` Affine-Subspace-DAG Lifting on `F ∘ IP_b` vs. `XOR_2` (`exp3`)

| Gadget | $b$ | $2^{2b}$ | $|Q_0|$ | $|Q_1|$ | $Q_0, Q_1$ Affine? | Max Affine Dim in $Q_1$ | Min Affine Pieces for $Q_1$ | Cross-Rank $r_{\mathrm{eq}} = m$ Simulation (`m = 3, 4`) |
|---|---:|---:|---:|---:|:---:|---:|---:|---|
| `IP_2` | `2` | `16` | `10` | `6` | `False, False` | `1` ($b-1$) | **$\ge 3$** ($2^b - 1$) | `m = 4`: GGKS blowup `16×`; single-block bias `{0: 4/16, 1: 0/8, 2: 0/4}`; `1` query, `residual_exact_affine = True` |
| `IP_3` | `3` | `64` | `36` | `28` | `False, False` | `2` ($b-1$) | **$\ge 7$** ($2^b - 1$) | `m = 3, 4`: GGKS blowup `8×, 16×`; bias `{0: 8/64, 1: 0/32, 2: 0/16, 3: 0/8}`; **`0` queries**, `residual_exact_affine = True` |
| `XOR_2` | `2` | `16` | `8` | `8` | `True, True` | `3` ($2b-1$) | **`1`** | Bias saturates `4/4 = 1.0` at codim `2` (Gaussian elimination collapses lifting!) |

---

## 4. Mission Part 3 — Native Linux Lean 4 Build & `#print axioms` Audit Log

- **File:** [`RhoFloor/HybridSwapFmmAndBounty4BFloor.lean`](../RhoFloor/HybridSwapFmmAndBounty4BFloor.lean) (`3,487` lines)
- **Toolchain & Host:** Local Linux `leanprover/lean4:v4.36.0`, Btrfs Copy-on-Write `.lake` clone from `/home/futurepaul/.t3/projects/rhofloor/.lake` (`mac` completely untouched).
- **Build Result:** `lake build RhoFloor.HybridSwapFmmAndBounty4BFloor` → **`Build completed successfully (6576 jobs).`** (exit `0`, **0 errors, 0 warnings**).
- **Forbidden-Token Soundness Audit (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`):** **0 occurrences in code** (all 5 matches are docstring prose only).

### Verbatim `#print axioms` Audit Across All 17 Headline Theorems (`lake env lean --stdin`)
```text
Build completed successfully (6576 jobs).
'RhoFloor.HybridSwapFmmAndBounty4BFloor.swap_eq_id_sub_two_singlet' does not depend on any axioms
'RhoFloor.HybridSwapFmmAndBounty4BFloor.swap_rank_product_le_12_pow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.HybridSwapFmmAndBounty4BFloor.swap_oct_fock_rate_ordering' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.HybridSwapFmmAndBounty4BFloor.ising_expander_count_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.HybridSwapFmmAndBounty4BFloor.ttnBits_le_four_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.HybridSwapFmmAndBounty4BFloor.hybrid_unbalanced_hypergraph_wall_one_fifth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.HybridSwapFmmAndBounty4BFloor.fourier_decoupled_expander_dense_thr_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.HybridSwapFmmAndBounty4BFloor.kblock_4bit_thr_ceiling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.HybridSwapFmmAndBounty4BFloor.goldreich4_u3_hall_two_matching_core_omega' depends on axioms: [propext,
 Quot.sound]
'RhoFloor.HybridSwapFmmAndBounty4BFloor.goldreich4_u3_hall_two_matching' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.HybridSwapFmmAndBounty4BFloor.deg3PolySection_weight_margin_omega' depends on axioms: [propext, Quot.sound]
'RhoFloor.HybridSwapFmmAndBounty4BFloor.exists_u3_deg2_polySection_of_weighted_114' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.HybridSwapFmmAndBounty4BFloor.strictDegDrop_of_elevenQuarters_batch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.HybridSwapFmmAndBounty4BFloor.goldreich4_boundaryExpander_ar_syzygy_deg_lower_unconditional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.HybridSwapFmmAndBounty4BFloor.bounty_goldreich4_dual_pseudoExp_unconditional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.HybridSwapFmmAndBounty4BFloor.bounty_goldreich4_zmod2_syzygy_omega_m_unconditional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.HybridSwapFmmAndBounty4BFloor.wave36b_hybrid_swap_fmm_and_bounty4b_master' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

**Axiom Audit Verdict:** **17 / 17 PASS** — every single headline theorem depends strictly on a subset of `{propext, Classical.choice, Quot.sound}` (**ZERO `sorryAx`, ZERO `Lean.ofReduceBool`, ZERO `Lean.trustCompiler`, ZERO custom axioms**).

