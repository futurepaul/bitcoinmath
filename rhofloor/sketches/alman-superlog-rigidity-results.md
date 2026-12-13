# Wave 37C (Sketch 54) — Full Verbatim Telemetry, Algebraic Proofs, Concrete Certificates, & Lean 4 Audit

**Executive Synthesis:** [54-alman-superlog-rigidity-and-hdx-coboundary.md](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-8a6765fc-a6ab056e9689444f/sketches/54-alman-superlog-rigidity-and-hdx-coboundary.md)  
**Lean 4 Formalization:** [AlmanSuperlogRigidityFloor.lean](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-8a6765fc-a6ab056e9689444f/RhoFloor/AlmanSuperlogRigidityFloor.lean) (`5,638` lines, Lean `v4.36.0`)  
**Experiment Suite & Zero-Float Verifier:**
- [run_experiments.py](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-8a6765fc-a6ab056e9689444f/sketches/colab-alman-superlog-rigidity/run_experiments.py)
- [results.json](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-8a6765fc-a6ab056e9689444f/sketches/colab-alman-superlog-rigidity/results.json) (`28,231 bytes` = `27.57 KB < 500 KB`)
- [verify_exact_witnesses.py](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-8a6765fc-a6ab056e9689444f/sketches/colab-alman-superlog-rigidity/verify_exact_witnesses.py) (`8/8` exact zero-float suites PASS)

---

## 1. Experiment 1 — Exact Verification of Josh Alman (`arXiv:2608.06592v1`) Core on $H_n$ over $\mathbb{F}_3$

Direct numerical & exact rational verification of Eq. (3.5) column expansion, Lemma 4 subspace weight $\le (3/4)^{k-t}$, and Lemma 5 random subspace intersection tail $\Pr[\dim(U \cap V) \ge t] \le 2^{-(n-2k)t}$ over $\mathbb{F}_2^n$ (`k = 2`):

| $n$ | $N = 2^n$ | $k$ | $g = n-2k$ | Max Eq. (3.5) $L^2$ Error | Max Lem 4 Ratio (Weight / Bound) | Lem 4 Holds | $t=0$ Exact (Bound) | $t=1$ Exact (Bound) | $t=2$ Exact (Bound) |
|---|---|---|---|---|---|---|---|---|---|
| 4 | 16 | 2 | 0 | `2.72e-16` | `0.83333333` | `true` | `1` (`≤ 1`) | `19/35 = 0.542857` (`≤ 1`) | `1/35 = 0.028571` (`≤ 1`) |
| 6 | 64 | 2 | 2 | `2.72e-16` | `0.83333333` | `true` | `1` (`≤ 1`) | `13/93 = 0.139785` (`≤ 1/4`) | `1/651 = 0.001536` (`≤ 1/16`) |

**Exact rational constants audited in `verify_exact_witnesses.py` & `AlmanSuperlogRigidityFloor.lean` (zero transcendental `log`):**
- $(20/19)^8 < 2 \iff 20^8 = 25{,}600{,}000{,}000 < 2 \cdot 19^8 = 33{,}967{,}126{,}082$.
- $3^5 = 243 < 2^8 = 256$ ($\log_2 3 < 8/5$).
- $\sum_{\ell=0}^k (27/32)^\ell < \frac{1}{1 - 27/32} = \frac{32}{5} < 8$.
- $197/200 > 19/20$.

---

## 2. Experiment 2 — Universal Odd-Prime Extension ($H_n$ over $\mathbb{F}_p$, $p \ge 3$)

Solving $4 c^* \equiv \frac{p-1}{2} \pmod p$ yields $\theta = \frac{2\pi c^*}{p}$ with $2\theta \equiv \frac{\pi}{2} - \frac{\pi}{2p} \pmod{\pi}$, giving exact Fourier decay base
$$\rho_p = \max(\cos^2 \theta, \sin^2 \theta) = \frac{1 + \sin(\pi / (2p))}{2} \le \frac{3}{4}, \qquad \lim_{p \to \infty} \rho_p = \frac{1}{2}.$$
At $\delta = 1/100$, the asymptotic rank lower bound is $r \ge c_p \log_2^2 N$ with $1/c_p$ tabulated below (`results.json`):

| Prime $p$ | $c^*$ | $4 c^* \bmod p$ | $(p-1)/2$ | Exact $\rho_p$ | Integer $s/g$ | Signal Base ($1\%$) | Net $gk$ Coeff | Asymptotic $r / \log_2^2 N$ | $1 / c_p$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 3 | 1 | 1 | 1 | `0.75000000` | 3 | `0.985` | `0.869174` | `0.068548` | `14.59` |
| 5 | 3 | 2 | 2 | `0.65450850` | 2 | `0.980` | `0.883415` | `0.047558` | `21.03` |
| 7 | 6 | 3 | 3 | `0.61126047` | 2 | `0.980` | `0.883415` | `0.039335` | `25.42` |
| 11 | 4 | 5 | 5 | `0.57115742` | 2 | `0.980` | `0.883415` | `0.031921` | `31.33` |
| 13 | 8 | 6 | 6 | `0.56026834` | 2 | `0.980` | `0.883415` | `0.029842` | `33.51` |
| 17 | 2 | 8 | 8 | `0.54613418` | 2 | `0.980` | `0.883415` | `0.027016` | `37.02` |
| 23 | 20 | 11 | 11 | `0.53412121` | 2 | `0.980` | `0.883415` | `0.024411` | `40.96` |
| 31 | 27 | 15 | 15 | `0.52532458` | 2 | `0.980` | `0.883415` | `0.022290` | `44.86` |
| 61 | 38 | 30 | 30 | `0.51287396` | 2 | `0.980` | `0.883415` | `0.018619` | `53.71` |
| 127 | 111 | 63 | 63 | `0.50618408` | 2 | `0.980` | `0.883415` | `0.015801` | `63.29` |
| 257 | 32 | 128 | 128 | `0.50305600` | 2 | `0.980` | `0.883415` | `0.013794` | `72.50` |

**Uniform Lean 4 Proof (`walsh_hadamard_all_odd_primes_superlog_rigidity`):** For EVERY odd prime $p \ge 3$ and every $n \ge 2000$, whenever $p^r \le 2^{n^2 / 50}$, $R_{H_n}^{\mathbb{F}_p}(r) > N^2 / 100$.  
**Honest Large-Field Collapse (`alman_large_field_rank_collapse`):** Whenever $p \ge 2^n = N$, $p^r \le 2^{n^2 / 50} \implies r \le n / 50 = O(\log_2 N)$.

---

## 3. Experiment 3 — Explicit $\mathbb{F}_2$ Superlogarithmic Rigidity: $L_p$, Circulant $T_p$, `secp256k1`, NIST `P-521`, & Smart $n=p$ Control

### 3.1 Small-Prime Verification of $L_p$ vs. Circulant Binary Poly-Mul $T_p$

| $p$ | $p \bmod 8$ | $\mathrm{rank}_{\mathbb{F}_2}(L_p)$ | $\mathrm{rank}_{\mathbb{F}_2}(T_p)$ | Mode | Pairs Checked | Max $|{\sum}|$ ($k=2$) | Max Overlap | Weil $2k/\sqrt{p}$ | Within Weil |
|---:|---:|---:|---:|---|---:|---:|---:|---:|---|
| 7 | 7 | 4 | 4 | exhaustive | 210 | 7 | `1.000000` | `1.511858` | `true` |
| 11 | 3 | 11 | 11 | exhaustive | 1,485 | 5 | `0.454545` | `1.206045` | `true` |
| 13 | 5 | 12 | 12 | exhaustive | 3,003 | 7 | `0.538462` | `1.109400` | `true` |
| 17 | 1 | 8 | 8 | sampled | 4,963 | 7 | `0.411765` | `0.970143` | `true` |
| 19 | 3 | 19 | 19 | sampled | 4,970 | 13 | `0.684211` | `0.917663` | `true` |
| 23 | 7 | 12 | 12 | sampled | 4,975 | 9 | `0.391304` | `0.834058` | `true` |
| 29 | 5 | 28 | 28 | sampled | 4,989 | 11 | `0.379310` | `0.742781` | `true` |
| 31 | 7 | 16 | 16 | sampled | 4,990 | 9 | `0.290323` | `0.718421` | `true` |
| 47 | 7 | 24 | 24 | sampled | 4,993 | 17 | `0.361702` | `0.583460` | `true` |

### 3.2 Honest Smart Anomalous ($n = p = 1009$) vs. Ordinary Control over $\mathbb{F}_{1009}$

| Curve over $\mathbb{F}_{1009}$ | $\#E(\mathbb{F}_{1009})$ | Anomalous? | $\mathbb{F}_{1009}$-Roots | $\mathrm{rank}_{\mathbb{F}_2}(M_E)$ | Max $k=2$ Sum (2000 pairs) | Max $k=2$ Overlap | Weil Bound |
|---|---:|---|---:|---:|---:|---:|---:|
| Smart: $y^2 = x^3 + x + 79$ | **1009** ($= p$) | **YES** (ECDLP in P) | **0** (irreducible) | **1009** | 121 | `0.119921` | `0.125926` |
| Ordinary: $y^2 = x^3 + 7$ | 1029 | No | **0** (irreducible) | **1009** | 121 | `0.119921` | `0.125926` |

### 3.3 Concrete Zero-Float Exact Integer $\mathbb{F}_2$-Rigidity Certificates (`secp256k1` & NIST `P-521`)

All 12 certificates independently re-verified with **ZERO floats** (`int` and `math.factorial` only) in `verify_exact_witnesses.py`:

| Target Matrix & Error Fraction $\delta$ | $p$ Bits | Deg Factor $D$ | Dyadic $(u, v)$ ($2^v a^u \ge b^u$) | $k$ | $s$ | $\eta$ OK | Tail OK | Strict $\mathbb{F}_2$-Rank LB $r >$ | $r / \log_2 p$ | $r / \log_2^2 p$ |
|---|---:|---:|---|---:|---:|---|---|---:|---:|---:|
| `L_p(secp256k1_p, 1%)` | 256 | 2 | `(34, 1)` | 780 | 1,730 | `true` | `true` | **110,417** | `431.32` | `1.68483` |
| `L_p(secp256k1_p, 10%)` | 256 | 2 | `(59, 19)` | 76 | 162 | `true` | `true` | **10,825** | `42.29` | `0.16518` |
| `L_p(secp256k1_p, 25%)` | 256 | 2 | `(1, 1)` | 24 | 50 | `true` | `true` | **3,560** | `13.91` | `0.05432` |
| `L_p(secp256k1_p, 45%)` | 256 | 2 | `(59, 196)` | 6 | 13 | `true` | `true` | **978** | `3.82` | `0.01492` |
| `M_secp256k1(1%)` | 256 | 6 | `(34, 1)` | 760 | 1,710 | `true` | `true` | **108,459** (Lean: **107,392**) | `423.67` | `1.65495` |
| `M_secp256k1(10%)` | 256 | 6 | `(59, 19)` | 74 | 160 | `true` | `true` | **10,633** | `41.54` | `0.16225` |
| `M_secp256k1(25%)` | 256 | 6 | `(1, 1)` | 22 | 47 | `true` | `true` | **3,396** | `13.27` | `0.05182` |
| `L_p(P521_p, 1%)` | 521 | 2 | `(34, 1)` | 1,620 | 3,440 | `true` | `true` | **494,282** | `948.72` | `1.82096` |
| `M_P521(1%)` | 521 | 6 | `(34, 1)` | 1,600 | 3,420 | `true` | `true` | **490,046** (Lean: **489,521**) | `940.59` | `1.80535` |
| `M_P521(10%)` | 521 | 6 | `(59, 19)` | 156 | 326 | `true` | `true` | **46,940** | `90.10` | `0.17293` |
| `M_P521(25%)` | 521 | 6 | `(1, 1)` | 50 | 104 | `true` | `true` | **15,221** | `29.22` | `0.05607` |
| `M_P521(45%)` | 521 | 6 | `(59, 196)` | 14 | 29 | `true` | `true` | **4,498** | `8.63` | `0.01657` |

*(Note: Lean 4 kernel certificates `secp256k1_weierstrassShiftF2_rigidity_1pct` (`107,392`, parameters `B=255, k=768, m=856, c_k_lo=9, c_k_hi=10, c_dk=13`) and `p521_weierstrassShiftF2_rigidity_1pct` (`489,521`, parameters `B=520, k=1600, m=1690, c_k_lo=10, c_k_hi=11, c_dk=14`) avoid evaluating factorials by using our zero-factorial dyadic bound `k^k ≤ 3^k k!`, matching the tight factorial Python bounds within 1%.)*

---

## 4. Experiment 4 — $\mathbb{F}_2$ Falsification & Graph-Cut Comparison Suite

### 4.1 Boolean Matrix Targets (`n = 4, 5, 6`)

| $n$ | $N = 2^n$ | $\mathrm{rk}_{\mathbb{F}_2}(H_n)$ | $\mathrm{rk}_{\mathbb{F}_2}(\mathrm{IP}_n)$ | $\mathrm{rk}_{\mathbb{F}_2}(\mathrm{DISJ}_n)$ | $\mathrm{nnz}(\mathrm{DISJ}_n) = 3^n$ | $\mathrm{DISJ}_n$ Density | $\mathrm{rk}_{\mathbb{F}_2}(\mathrm{PolyMul}_{\mathrm{mid}})$ | $\mathrm{rk}_{\mathbb{F}_2}(\mathrm{IntMul}_{\mathrm{mid}})$ | $\mathrm{IntMul}$ $k=2$ Max Overlap (vs $1/\sqrt{N}$) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| 4 | 16 | 1 | 4 | 16 | 81 | `0.3164` | 4 | 7 | `1.0000` (vs `0.2500`) |
| 5 | 32 | 1 | 5 | 32 | 243 | `0.2373` | 5 | 11 | `1.0000` (vs `0.1768`) |
| 6 | 64 | 1 | 6 | 64 | 729 | `0.1780` | 6 | 18 | `1.0000` (vs `0.1250`) |

### 4.2 Graph-Union Cut Matrices (`ExistsHC` vs. `Exists2Factor`)

| Vertices $v$ | Edges | Cut Shape | HC Density | 2-Factor Density | $\mathrm{rk}_{\mathbb{F}_2}(\mathrm{HC})$ | $\mathrm{rk}_{\mathbb{F}_2}(\mathrm{2Fac})$ | $k=2$ Max / Avg Overlap |
|---:|---:|---|---:|---:|---:|---:|---|
| 4 | 6 | `8 × 8` | `0.156250` | (= HC) | 3 (F3: 4) | (= HC) | — |
| 5 | 10 | `32 × 32` | `0.212891` | (= HC) | 18 (F3: 18) | (= HC) | — |
| 6 | 15 | `128 × 256` | `0.307556` | `0.317932` | **96** | **91** | HC: `1.0` / `0.2934`; 2Fac: `1.0` / `0.2952` |

Both `ExistsHC` and `Exists2Factor` exhibit high $\mathbb{F}_2$-rank on the $K_6$ cut, yet monotone upward closure causes constant-bias column overlaps ($\approx 0.294$ avg, $1.0$ max), falsifying Alman's small-overlap hypothesis.

---

## 5. Experiment 5 — 3-Way Tensors (`T_mul^(3)`, `T_quad^(3)`, & Slice-Rank-2 Explosion)

### 5.1 $T_{\mathrm{mul}}^{(3)}[x,y,z] = (-1)^{\mathrm{Tr}(xyz)}$ over $\mathbb{F}_{2^n}$ (Exact Slice Orthonormality)
- $n = 3$ ($N = 8$, slice dimension $56$): diagonal norm exact (`true`), `max_offdiag_inner_prod = 0`, coordinatewise multiplicative closure $M_{z_1} \odot M_{z_2} = M_{z_1 \oplus z_2}$ exact (`true`).
- $n = 4$ ($N = 16$, slice dimension $240$): diagonal norm exact (`true`), `max_offdiag_inner_prod = 0`, multiplicative closure exact (`true`).

### 5.2 $T_{\mathrm{quad}}^{(3)}[x,y,z] = \mathbf{1}[\chi_2(x^2 + yx + z) = -1]$ over $\mathbb{F}_2$ on $I_2(\mathbb{F}_p)$

| $p$ | $|I_2| = p(p-1)/2$ | Zero $\mathbb{F}_p$-Roots | Pairs Checked | $k=2$ Max $|\sum|$ | Max Overlap | Weil $(4k-1)/\sqrt{p}$ | Within Weil |
|---:|---:|---|---:|---:|---:|---:|---|
| 7 | 21 | `true` | 2,983 | 7 | `1.0000` | `2.6458` | `true` |
| 11 | 55 | `true` | 2,998 | 11 | `1.0000` | `2.1106` | `true` |
| 13 | 78 | `true` | 2,999 | 13 | `1.0000` | `1.9415` | `true` |
| 17 | 136 | `true` | 2,999 | 17 | `1.0000` | `1.6977` | `true` |
| 53 | 1,378 | `true` | 3,000 | 27 | `0.5094` | `0.9615` | `true` |
| 101 | 5,050 | `true` | 3,000 | 39 | `0.3861` | `0.6965` | `true` |
| 199 | 19,701 | `true` | 3,000 | 61 | `0.3065` | `0.4962` | `true` |

### 5.3 Slice-Rank-2 Output Explosion ($L[x,y,z] = \delta_{x,0}\delta_{y,z} + \delta_{y,0}\delta_{x,z}$)

| $N$ | Probe Weight $k$ | Slice Rank | Alman $2^2$ Cap | Actual Distinct Mode-3 Contractions $= \binom{N}{2}$ | Breaks $M \le 2^r$? |
|---:|---:|---:|---:|---:|---|
| 4 | 2 | 2 | 4 | **6** | `true` |
| 6 | 2 | 2 | 4 | **15** | `true` |
| 8 | 2 | 2 | 4 | **28** | `true` |

---

## 6. Experiment 6 — `openai/math` [177] Bounded-Degree $\mathbb{F}_2$ Coboundary Expander Barrier

| Complex | $d$ | Vertices | Top Faces | Max Top Deg $D$ | Level $i$ | Shape | Exact Row Wt | $\mathrm{nnz} = (i+2)\cdot\text{rows}$ | Min Single-Face Coboundary Wt | $\mathrm{rk}_{\mathbb{F}_2}(\delta_i)$ | Cohomology $\dim H^i$ |
|---|---:|---:|---:|---:|---:|---|---:|---:|---:|---:|---|
| $\Delta^3$ | 3 | 4 | 1 | 1 | 0, 1, 2 | `6×4`, `4×6`, `1×4` | `2, 3, 4` | `12, 12, 4` | `3, 2, 1` | `3, 3, 1` | $H^1=0, H^2=0$ |
| $\Delta^4$ | 4 | 5 | 1 | 1 | 0, 1, 2, 3 | `10×5`, `10×10`, `5×10`, `1×5` | `2, 3, 4, 5` | `20, 30, 20, 5` | `4, 3, 2, 1` | `4, 6, 4, 1` | $H^1=H^2=H^3=0$ |
| $K_{2,2,2,2}$ | 3 | 8 | 16 | 8 | 0, 1, 2 | `24×8`, `32×24`, `16×32` | `2, 3, 4` | `48, 96, 64` | `6, 4, 2` | `7, 17, 15` | $H^1=0, H^2=0$ |
| $\mathrm{Cone}(K_{2,2,2})$ | 3 | 7 | 8 | 8 | 0, 1, 2 | `18×7`, `20×18`, `8×20` | `2, 3, 4` | `36, 60, 32` | `5, 3, 1` | `6, 12, 8` | $H^1=0, H^2=0$ |

---

## 7. Lean 4 Formalization Catalog & Verbatim `#print axioms` Audit

**Module:** [AlmanSuperlogRigidityFloor.lean](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-8a6765fc-a6ab056e9689444f/RhoFloor/AlmanSuperlogRigidityFloor.lean)  
**Toolchain:** Lean `v4.36.0` (built locally via `LEAN_NUM_THREADS=2 taskset -c 0-3 lake build RhoFloor.AlmanSuperlogRigidityFloor`)  
**Build Status:** `Build completed successfully (7102 jobs)` — **`0` errors, `0` warnings, `0` banned code tokens** (`sorry|admit|axiom|native_decide|unsafe|implemented_by|extern`).

### 7.1 Complete Headline Theorem Catalog (48 Audited Theorems Across 6 Sections)

| Section | Theorem Name | Mathematical Statement Summary | Axioms |
|---|---|---|---|
| **Sec 1** | `valiant_rigidity_to_linear_circuit_lb` | Depth-2 linear circuit (`r` middle gates, `s` direct wires) computing `A` satisfies `matrixRigidity A r ≤ s` | `[propext, Classical.choice, Quot.sound]` |
| **Sec 1** | `alman_lemma_few_outputs` | Alman Lemma 2 (`arXiv:2608.06592`): `‖E_α ⟨q_α, p_α⟩‖^(2s) ≤ M · max_γ E_β ‖⟨p_γ, p_β⟩‖^s` via explicit `Fin s → ι` tensor powers | `[propext, Classical.choice, Quot.sound]` |
| **Sec 2** | `alman_lemma_signal` | Alman Lemma 3: `Re(E_α ⟨q_α, p_α⟩) > (1/2)(19/20)^k` for `H_n` over `𝔽₃` at `δ = 1/100` | `[propext, Classical.choice, Quot.sound]` |
| **Sec 2** | `bernoulli_subspace_weight_le` | Alman Lemma 4: Bernoulli `(a, b)` subspace weight `≤ ρ^{k - dim D}` via minimal pivot projection | `[propext, Classical.choice, Quot.sound]` |
| **Sec 2** | `alman_overlap_le_of_inter_dim` | Pairwise probe overlap `‖⟨p_α, p_β⟩‖ ≤ (3/4)^{k - dim(U_α ∩ U_β)}` | `[propext, Classical.choice, Quot.sound]` |
| **Sec 2** | `alman_lemma_intersection_tail_nat` | Alman Lemma 5: pure `ℕ` double-count tail `|inter ≥ t| · 2^{(n-2k)t} ≤ |IndTuple n k|` | `[propext, Classical.choice, Quot.sound]` |
| **Sec 2** | `alman_prop_average_overlap` | Alman Prop 6: `E_β ‖⟨p_α, p_β⟩‖^{3g} < 8 · 2^{-gk}` | `[propext, Classical.choice, Quot.sound]` |
| **Sec 2** | `alman_thm1_walsh_hadamard_f3_rigidity` | **Alman Theorem 1**: `∀ n ≥ 2000`, `((2^n)^2 / 100) < matrixRigidity (walshHadamardF3 n) (n^2 / 80)` | `[propext, Classical.choice, Quot.sound]` |
| **Sec 3** | `exists_tuned_multiplier_odd_prime` | `∀ odd prime p ≥ 3`, `4 c* ≡ (p-1)/2 (mod p)` gives `cos²θ, sin²θ ≤ (1 + sin(π/(2p)))/2 ≤ 3/4` | `[propext, Classical.choice, Quot.sound]` |
| **Sec 3** | `walsh_hadamard_all_odd_primes_superlog_rigidity` | **New Ext #1**: `∀ odd prime p ≥ 3`, `n ≥ 2000`, `p^r ≤ 2^{n²/50} → N²/100 < matrixRigidity (walshHadamardFp p n) r` | `[propext, Classical.choice, Quot.sound]` |
| **Sec 3** | `alman_large_field_rank_collapse` | **Honest Ceiling**: `2^n ≤ p ∧ p^r ≤ 2^{n²/50} → r ≤ n / 50 = O(log₂ N)` | `[propext, Classical.choice, Quot.sound]` |
| **Sec 4** | `f2_weil_overlap_rigidity_master` | General `𝔽₂` matrix small-overlap rigidity engine on `Fin k ↪ κ` probes (`k` even) | `[propext, Classical.choice, Quot.sound]` |
| **Sec 4** | `f2_weil_overlap_rigidity_of_dyadic_cert` | Zero-factorial dyadic certificate wrapper supporting both matrices (`e=1`) and 3-tensors (`e=2`) | `[propext, Classical.choice, Quot.sound]` |
| **Sec 4** | `f2_weil_overlap_superlog_asymptotic` | Closed-form asymptotic `r = Ω(B² u / v) = Ω(log² p / log(1/(1-2δ)))` for ALL `δ ∈ [0, 1/2)` | `[propext, Classical.choice, Quot.sound]` |
| **Sec 4** | `prod_monic_irreducible_not_isSquare` | Nonempty product of distinct monic irreducibles over any field is never a square | `[propext, Classical.choice, Quot.sound]` |
| **Sec 4** | `polyLegendreMatrix_overlap_le_of_no_roots` | Root-free irreducible family Weil overlap `≤ (2 d k) / √p` | `[propext, Classical.choice, Quot.sound]` |
| **Sec 4** | `polyLegendreMatrix_overlap_le` | General irreducible family (allowing roots) Weil overlap `≤ (2 d k) / √p` when `(2dk)² ≤ p` | `[propext, Classical.choice, Quot.sound]` |
| **Sec 4** | `matrixRigidity_submatrix_equiv` | Permutation invariance of `matrixRigidity` under row/column bijections | `[propext, Classical.choice, Quot.sound]` |
| **Sec 4** | `circulantLegendreToeplitzF2_rigidity_eq` | Exact rigidity equality `R_{T_p}^{𝔽₂}(r) = R_{L_p}^{𝔽₂}(r)` | `[propext, Classical.choice, Quot.sound]` |
| **Sec 4** | `legendreHankelF2_superlog_rigidity_any_delta` | **New Breakthrough #2**: explicit `Ω(log² p / log(1/(1-2δ)))` `𝔽₂`-rigidity for `L_p` at EVERY `δ ∈ [0, 1/2)` | `[propext, Classical.choice, Quot.sound]` |
| **Sec 4** | `circulantLegendreToeplitzF2_superlog_rigidity_any_delta` | Explicit `Ω(log² p / log(1/(1-2δ)))` `𝔽₂`-rigidity for circulant binary poly-mul `T_p` at EVERY `δ ∈ [0, 1/2)` | `[propext, Classical.choice, Quot.sound]` |
| **Sec 4** | `irreducible_shortWeierstrass_translates_pairwise_coprime` | For `p ≥ 5` and irreducible `X³ + AX + B`, all `p` translates are root-free, irreducible, and pairwise distinct (`3 y₁ = 3 y₂`) | `[propext, Classical.choice, Quot.sound]` |
| **Sec 4** | `weierstrassShiftF2_superlog_rigidity_of_irreducible` | General `Ω(log² p / log(1/(1-2δ)))` `𝔽₂`-rigidity for ANY irreducible short Weierstrass curve | `[propext, Classical.choice, Quot.sound]` |
| **Sec 4** | `secp256k1_weierstrassShiftF2_rigidity_1pct` | **Concrete Bitcoin `secp256k1` bound**: `p²/100 < matrixRigidity (weierstrassShiftF2 Secp256k1.p 0 7) 107392` (`421.15 log₂ p`) | `[propext, Classical.choice, Quot.sound]` |
| **Sec 4** | `p521_weierstrassShiftF2_rigidity_1pct` | **Concrete NIST `P-521` bound**: `P521.p.Prime → p²/100 < matrixRigidity (weierstrassShiftF2 P521.p (-3) b₅₂₁) 489521` (`941.39 log₂ p`) | `[propext, Classical.choice, Quot.sound]` |
| **Sec 4** | `smart_anomalous_loophole_same_rigidity` | **Honest Smart `n = p` Loophole**: EVERY Smart anomalous curve (`#E(𝔽_p) = p`) inherits the EXACT same `Ω(log² p)` `𝔽₂`-rigidity | `[propext, Classical.choice, Quot.sound]` |
| **Sec 5** | `cpRankLe3_flattening1_rank_le` | `HasCPRankLe3 T r → (flattening1 T).rank ≤ r` | `[propext, Classical.choice, Quot.sound]` |
| **Sec 5** | `matrixRigidity_flattening1_le_cpRigidity` | `matrixRigidity (flattening1 T) r ≤ tensor3CPRigidity T r` | `[propext, Classical.choice, Quot.sound]` |
| **Sec 5** | `matrixRigidity_submatrix_inj_le` | Column-restriction monotonicity `matrixRigidity (A.submatrix id f) r ≤ matrixRigidity A r` | `[propext, Classical.choice, Quot.sound]` |
| **Sec 5** | `card_irredQuad_eq` | Exact count `|I_2(𝔽_p)| = p(p-1)/2` for every odd prime `p ≥ 3` | `[propext, Classical.choice, Quot.sound]` |
| **Sec 5** | `tensor3_quad_f2_cp_superlog_rigidity` | **3-Tensor Breakthrough**: `T_quad^(3)` over `𝔽₂` has CP-rank rigidity `> δ p · p(p-1)/2 = Ω(δ p³)` at CP-rank `Ω(log² p / log(1/(1-2δ)))` | `[propext, Classical.choice, Quot.sound]` |
| **Sec 5** | `tensor3MulSign_coordwise_mul_closure` | Coordinatewise multiplicative closure `M_{z₁} ⊙ M_{z₂} = M_{z₁+z₂}` for `(-1)^{Tr(xyz)}` | `[propext, Classical.choice, Quot.sound]` |
| **Sec 5** | `tensor3MulSign_slices_exact_orthonormal` | 100% exact slice orthonormality of `T_mul^(3)` on `Fˣ × F` over ANY finite field `F` of char 2 | `[propext, Classical.choice, Quot.sound]` |
| **Sec 5** | `sliceRank2_mode3_image_card_ge_choose` | **Slice-Rank-2 Barrier**: slice-rank-2 tensor has `C(N, 2) > 2²` distinct mode-3 contractions (`∀ N ≥ 4`) | `[propext, Classical.choice, Quot.sound]` |
| **Sec 6** | `welch_second_moment_lower_bound` | Unconditional Welch bound `1 / D ≤ E_{α,β} ‖⟨p_α, p_β⟩‖²` | `[propext, Classical.choice, Quot.sound]` |
| **Sec 6** | `welch_even_moment_lower_bound` | Even-moment Welch bound `(1 / D)^t ≤ max_γ E_β ‖⟨p_γ, p_β⟩‖^{2t}` | `[propext, Classical.choice, Quot.sound]` |
| **Sec 6** | `support_collision_lower_bound` | Diagonal collision bound `1 / |Ω| ≤ E_β ‖⟨p_γ, p_β⟩‖^s` | `[propext, Classical.choice, Quot.sound]` |
| **Sec 6** | `alman_lemma2_ksparse_quadratic_ceiling` | **Unconditional Two-Jaw Ceiling**: `k < (log D)/(4γ)` and `log M_cert < (log D · log S)/(4γ)` (`O(log² N / δ)` matrices, `O(m² log² N / δ)` `m`-tensors) | `[propext, Classical.choice, Quot.sound]` |
| **Sec 6** | `walshHadamardF2_rank_le_one` | `H_n mod 2` has `𝔽₂`-rank `≤ 1` | `[propext, Classical.choice, Quot.sound]` |
| **Sec 6** | `innerProductF2_rank_le_n` | `IP_n` has `𝔽₂`-rank `≤ n = log₂ N` | `[propext, Classical.choice, Quot.sound]` |
| **Sec 6** | `disjointnessF2_nnz_eq_three_pow` | `matNnz (disjointnessF2 n) = 3^n` | `[propext, Classical.choice, Quot.sound]` |
| **Sec 6** | `disjointnessF2_rigidity_zero_le` | `matrixRigidity (disjointnessF2 n) 0 ≤ 3^n = o(N²)` | `[propext, Classical.choice, Quot.sound]` |
| **Sec 6** | `SimplicialComplex.coboundaryMatrix_mulVec` | `coboundaryMatrix X i *ᵥ f = X.coboundary i f` (matching `OAI.CoboundaryExpanders` [177] verbatim) | `[propext, Classical.choice, Quot.sound]` |
| **Sec 6** | `SimplicialComplex.coboundaryMatrix_row_nnz_eq` | Every row of `δ_i` has EXACT Hamming weight `i + 2` | `[propext, Classical.choice, Quot.sound]` |
| **Sec 6** | `SimplicialComplex.coboundaryMatrix_nnz_eq` | `matNnz (δ_i) = (i + 2) · |X(i + 1)|` | `[propext, Classical.choice, Quot.sound]` |
| **Sec 6** | `SimplicialComplex.coboundaryMatrix_rigidity_zero_le` | **Manuscript [177] Rigidity Barrier**: `matrixRigidity (δ_i) 0 ≤ (i + 2) · |X(i + 1)| = O_d(N)` | `[propext, Classical.choice, Quot.sound]` |
| **Sec 6** | `SimplicialComplex.coboundary_expander_vanishing_cohomology` | Positive coboundary expansion forces `ker δ_i ⊆ coboundaries i` (`H^i = 0`, sparse kernel!) | `[propext, Classical.choice, Quot.sound]` |
| **Sec 6** | `SimplicialComplex.coboundary_single_face_weight_le` | Single-face coboundary `δ_i(1_σ)` has Hamming weight `≤ D · C(d + 1, i + 2) = O_d(1)` | `[propext, Classical.choice, Quot.sound]` |

### 7.2 Verbatim `#print axioms` Output

```text
'RhoFloor.AlmanSuperlogRigidityFloor.valiant_rigidity_to_linear_circuit_lb' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.AlmanSuperlogRigidityFloor.alman_lemma_few_outputs' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.AlmanSuperlogRigidityFloor.alman_lemma_signal' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.AlmanSuperlogRigidityFloor.bernoulli_subspace_weight_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.AlmanSuperlogRigidityFloor.alman_overlap_le_of_inter_dim' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.AlmanSuperlogRigidityFloor.alman_lemma_intersection_tail_nat' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.AlmanSuperlogRigidityFloor.alman_prop_average_overlap' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.AlmanSuperlogRigidityFloor.alman_thm1_walsh_hadamard_f3_rigidity' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.AlmanSuperlogRigidityFloor.exists_tuned_multiplier_odd_prime' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.AlmanSuperlogRigidityFloor.walsh_hadamard_all_odd_primes_superlog_rigidity' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.AlmanSuperlogRigidityFloor.alman_large_field_rank_collapse' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.AlmanSuperlogRigidityFloor.f2_weil_overlap_rigidity_master' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.AlmanSuperlogRigidityFloor.f2_weil_overlap_rigidity_of_dyadic_cert' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.AlmanSuperlogRigidityFloor.f2_weil_overlap_superlog_asymptotic' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.AlmanSuperlogRigidityFloor.prod_monic_irreducible_not_isSquare' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.AlmanSuperlogRigidityFloor.polyLegendreMatrix_overlap_le_of_no_roots' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.AlmanSuperlogRigidityFloor.polyLegendreMatrix_overlap_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.AlmanSuperlogRigidityFloor.matrixRigidity_submatrix_equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.AlmanSuperlogRigidityFloor.circulantLegendreToeplitzF2_rigidity_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.AlmanSuperlogRigidityFloor.legendreHankelF2_superlog_rigidity_any_delta' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.AlmanSuperlogRigidityFloor.circulantLegendreToeplitzF2_superlog_rigidity_any_delta' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.AlmanSuperlogRigidityFloor.irreducible_shortWeierstrass_translates_pairwise_coprime' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.AlmanSuperlogRigidityFloor.weierstrassShiftF2_superlog_rigidity_of_irreducible' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.AlmanSuperlogRigidityFloor.secp256k1_weierstrassShiftF2_rigidity_1pct' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.AlmanSuperlogRigidityFloor.p521_weierstrassShiftF2_rigidity_1pct' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.AlmanSuperlogRigidityFloor.smart_anomalous_loophole_same_rigidity' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.AlmanSuperlogRigidityFloor.cpRankLe3_flattening1_rank_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.AlmanSuperlogRigidityFloor.matrixRigidity_flattening1_le_cpRigidity' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.AlmanSuperlogRigidityFloor.matrixRigidity_submatrix_inj_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.AlmanSuperlogRigidityFloor.card_irredQuad_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.AlmanSuperlogRigidityFloor.tensor3_quad_f2_cp_superlog_rigidity' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.AlmanSuperlogRigidityFloor.tensor3MulSign_coordwise_mul_closure' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.AlmanSuperlogRigidityFloor.tensor3MulSign_slices_exact_orthonormal' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.AlmanSuperlogRigidityFloor.sliceRank2_mode3_image_card_ge_choose' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.AlmanSuperlogRigidityFloor.welch_second_moment_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.AlmanSuperlogRigidityFloor.welch_even_moment_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.AlmanSuperlogRigidityFloor.support_collision_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.AlmanSuperlogRigidityFloor.alman_lemma2_ksparse_quadratic_ceiling' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.AlmanSuperlogRigidityFloor.walshHadamardF2_rank_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.AlmanSuperlogRigidityFloor.innerProductF2_rank_le_n' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.AlmanSuperlogRigidityFloor.disjointnessF2_nnz_eq_three_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.AlmanSuperlogRigidityFloor.disjointnessF2_rigidity_zero_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.AlmanSuperlogRigidityFloor.SimplicialComplex.coboundaryMatrix_mulVec' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.AlmanSuperlogRigidityFloor.SimplicialComplex.coboundaryMatrix_row_nnz_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.AlmanSuperlogRigidityFloor.SimplicialComplex.coboundaryMatrix_nnz_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.AlmanSuperlogRigidityFloor.SimplicialComplex.coboundaryMatrix_rigidity_zero_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.AlmanSuperlogRigidityFloor.SimplicialComplex.coboundary_expander_vanishing_cohomology' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.AlmanSuperlogRigidityFloor.SimplicialComplex.coboundary_single_face_weight_le' depends on axioms: [propext, Classical.choice, Quot.sound]
```

