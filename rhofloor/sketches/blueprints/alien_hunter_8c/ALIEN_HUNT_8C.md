# Alien Hunter #8C — Executive Debrief: Interactive Proofs, Quantum Non-Locality (`MIP* = RE`), & Stabilizer Magic

- **Agent / Role:** Alien Hunter #8C (Wildcard Outsider Neon Explorer — ZERO Lean quota, pure research + exact Python verification on CPU Core 2)
- **Branch:** `explore/alien-hunter-8c-interactive-proofs-quantum-nonrelativizing` (off `main` `5fa3b18`)
- **Deliverables:** This executive debrief, complete rigorous proofs in [IP_QUANTUM_PROOFS_8C.md](IP_QUANTUM_PROOFS_8C.md), and deterministic verification suite [probe_alien8c.py](probe_alien8c.py) (`taskset -c 2 python3 -W error -B probe_alien8c.py`: exit `0`, zero warnings, `36/36` top-level functions used, `8.62s`).

---

## Executive Summary (The Brutally Honest Bottom Line)

We raided the **two historic non-relativizing / non-algebrizing hammers** of complexity theory — **Interactive Proofs (`IP = PSPACE`, Sum-Check, `GKR`, Santhanam `MA/1`)** and **Quantum Non-Locality / Complexity (`MIP* = RE`, Raz–Tal Forrelation, Quantum Stabilizer Magic `M_2` / Pauli-$L_1$)** — implemented live protocols and exact quantum invariants in Python, and threw every single one straight into our **Rule #0 gauntlet** (`MC4_KILLER_6`, `RAND_6/7`, `GF_INV_6/7`, `CLIQUE3_4V/5V`, `PHP_4_3`, `FORREL_4/6/8`).

### Master Scorecard

| Probe / Engine | Breaks Relativization? | Breaks Algebrization? | Beats Rule #0 (`MC4_KILLER_6`)? | Super-Linear `P/poly` Reach? | Verdict |
| :--- | :---: | :---: | :---: | :---: | :--- |
| **1. `IP = PSPACE` + `GKR` + Santhanam `MA/1`** | **YES** | **NO** (`A = TQBF` kills `NP ⊄ P/poly`) | N/A *(win-win, non-natural!)* | **YES for `MA/1` (`n^k`)**, **NO for `NP`** | **ALGEBRIZATION WALL** *(stops at `MA/1` / uniform `GKR`)* |
| **2. `MIP* = RE` & Pauli Braiding Rigidity** | **YES** | **YES** *(undecidable `RE`!)* | **NO** *(1 crossing bit kills CHSH & MS!)* | **NO for single DAG** *(reduces to cuts or `IP`)* | **NO-SIGNALING CHASM** *(cannot downscale to single DAG)* |
| **3A. Raz–Tal Forrelation & Fourier $L_{1,k}$** | **YES** *(oracle `BQP ⊄ PH`)* | N/A *(oracle separation)* | **NO** (`QUAD_MAX_6` `MC=3` & `MC4_KILLER_7` blow past `GF_INV`!) | **NO** *(for `AC⁰` only; `FORREL ∈ TC⁰`)* | **KILLED ON `MC`/`TC⁰`** *(free `XOR` saturates $L_{1,k}$)* |
| **3B. Quantum Stabilizer Magic (`M_2`, Pauli-$L_1$)** | N/A *(truth-table invariant)* | N/A *(Razborov–Rudich Natural!)* | **NO** (`MC4_KILLER_6` beats `RAND_6` mean; `MC=3` hits `2×CCZ`!) | **NO** *(hard ceiling $M_2 \le n$, $\mathrm{MC} \ge M_2/4+1$)* | **KILLED AS LB / 4 GEMS PROVED** *(exact `MC↔U^3↔Kloosterman` bridge!)* |

**Four Unexpected Cross-Domain Mathematical Gems Discovered & Verified to Machine Precision (`0.00e+00`):**
1. **Exact Quantum Magic = Gowers $U^3$ Identity (Theorem 3.2):** For *every* Boolean function $f : \mathbb{F}_2^n \to \mathbb{F}_2$, the Stabilizer Rényi Entropy is *literally* the Gowers $U^3$ norm, $M_2(|f\rangle) = -8\log_2\|(-1)^f\|_{U^3}$, and the Pauli $L_1$ norm is the mean derivative Walsh $L_1$ norm, $\mathcal{D}(|f\rangle) = \mathbb{E}_a[L_1((-1)^{\Delta_a f})]$ (verified to `0.00e+00`!).
2. **Exact `MC` $\to$ Stabilizer Extent/Fidelity/Magic Ceiling (Theorem 3.3):** Every `MC = s` circuit partitions $\mathbb{F}_2^n$ into $\le 2^{s-1}$ affine fibers on which $\deg(f) \le 2$, proving unconditionally $\chi(|f\rangle) \le 2^{s-1}$, $\xi(|f\rangle) \le 2^{s-1}$, $F_{\mathrm{stab}}(|f\rangle) \ge 2^{-(s-1)}$, and $\mathrm{MC}(f) \ge \frac{1}{4}M_2(|f\rangle) + 1$ (explicit `8`-fiber reconstruction of `|MC4_KILLER_6>` verified to `0.00e+00`!).
3. **Clifford Equivalence Jumps Classical `MC` (`MC = 3` $\leftrightarrow$ $|\mathrm{CCZ}\rangle^{\otimes 2}$, Theorem 3.4):** Just **3 classical `AND` gates**, $f_3(x) = (x_0 x_1 \oplus x_4)(x_2 x_3 \oplus x_5)$, satisfies $\mathrm{CZ}_{4,5}(I^{\otimes 4} \otimes H \otimes H)|f_3\rangle = |\mathrm{CCZ}\rangle^{\otimes 2}$ (error `2.78e-17`!), hitting $M_2 = 2\log_2(32/11) = 3.0811$ bits (the exact magic of classical `MC = 4` double-`CCZ`) — while **4 `AND` gates** (`MC4_KILLER_6`: $M_2 = 3.3188$, sweep max $3.3561$) **exceeds the random 6-bit mean (`3.2321`)** and hits **`97.7%`** of `GF_INV_6` (`3.4339`)!
4. **Exact Kloosterman Splitting of $\mathrm{GF}(2^n)$ Inversion (Theorem 3.6):** For every $a, b \ne 0$ with $\mathrm{Tr}(ab) = 0$ and $c^2 + c = ab$, the derivative Walsh transform splits *identically* into two Kloosterman elliptic curves, $S(a, b) = 2(-1)^{\mathrm{Tr}(a^{-1})} + K(c^2/a) + K((c+1)^2/a)$ (`93/93`, `189/189`, `381/381` exact on $\mathbb{F}_{2^6}, \mathbb{F}_{2^7}, \mathbb{F}_{2^8}$!). Because the Sato–Tate group $\mathrm{SU}(2) \times \mathrm{SU}(2)$ has normalized 4th moment $5/2$ instead of Gaussian $3$, $2^n\|(-1)^{\mathrm{GF\_INV}_n}\|_{U^3}^8 \to \mathbf{6}$ versus $\mathbf{7}$ for random functions — explaining *exactly* why `GF_INV_n` beats random Boolean functions on quantum magic by $+\log_2(7/6) \approx +0.2224$ bits for all $n$!

---

## Probe 1 — `IP = PSPACE`, Live `GKR`, & Santhanam `MA/1 ⊄ SIZE(n^k)`

### 1.1 Live Sum-Check & `GKR` Protocol Verification over $\mathbb{F}_{10007}$

We built full interactive Sum-Check (`#SAT` arithmetization) and full layer-by-layer `GKR` (multilinear extension Sum-Check + degree-$k_{i+1}$ line restriction) over $\mathbb{F}_{10007}$ in [probe_alien8c.py](probe_alien8c.py) (`[PROBE 1A]`–`[PROBE 1B]`).

**Live Sum-Check Results (`[PROBE 1A]`):**

| Instance | $n$ | Exact `#SAT` | $\sum d_i$ | SZ Error $\le \sum d_i / 10007$ | Honest Accept | Random-Forge Reject | Optimal Root-Pack Reject | Msg (field elems) | Verifier Field Ops |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `RAND_3CNF_10` (28 clauses) | 10 | `32` | `84` | `0.00839` | `20/20` (`100%`) | `20/20` (`100%`) | `20/20` (`100%`) | `95` | `544` *(vs $2^{10}=1024$)* |
| `PHP_4_3_CNF` (22 clauses, UNSAT) | 12 | `0` | `48` | `0.00480` | `8/8` (`100%`) | `8/8` (`100%`) | `8/8` (`100%`) | `61` | `333` *(vs $2^{12}=4096$)* |
| `CLIQUE3_5V` (10 triangles) | 10 | `636` | `30` | `0.00300` | `20/20` (`100%`) | `20/20` (`100%`) | `20/20` (`100%`) | `41` | `192` *(vs $2^{10}=1024$)* |
| `MC4_KILLER_6` (MLE) | 6 | `32` | `6` | `0.00060` | `200/200` (`100%`) | `200/200` (`100%`) | `200/200` (`100%`) | `13` | `232` *(+ `0/2000` extra pack)* |

**Live `GKR` Protocol Results on `MC4_KILLER_6` (`[PROBE 1B]`):**
- Compiled the explicit heavy-fan-out 4-`AND` circuit `MC4_KILLER_6` into a pure `{ADD, MUL}` layered arithmetic circuit over $\mathbb{F}_{10007}$ (`Depth D = 41`, `max width = 16`, `591` total gates), matching `MC4_KILLER_6` identically on all **`64/64`** inputs.
- **Honest prover:** `64/64` (`100.0%`) accepted across all $x \in \{0,1\}^6$, message length `1134` field elements, theoretical soundness error $\le \frac{5}{10007}\sum k_{i+1} = 0.07795$.
- **Cheating prover attacks (`100` trials each):** wrong output claim `100/100` rejected, forged layer-2 Sum-Check polynomial `100/100` rejected, forged layer-2 line-restriction polynomial $q(t)$ `100/100` rejected.

### 1.2 The Non-Relativizing Lower-Bound Chain & Exact Algebrization Wall

The complete proofs in [IP_QUANTUM_PROOFS_8C.md](IP_QUANTUM_PROOFS_8C.md) (Theorems 1.3–1.5) establish the exact chain:
1. **Karp–Lipton + `IP = PSPACE`:** $\mathrm{PSPACE} \subseteq \mathrm{P}/\mathrm{poly} \implies \mathrm{PSPACE} = \mathrm{MA}$ (Merlin sends the polynomial-size circuit for Shamir's `PSPACE` prover; Arthur verifies it via Shamir's interactive proof).
2. **Santhanam (STOC 2007):** Using Trevisan–Vadhan's checkable `PSPACE`-complete language $L^*$ and the **unique-decoding binary padding $N = 2^\ell + m$** ($\ell = \lfloor \log_2 N \rfloor$, $m = N - 2^\ell < 2^\ell$, verified numerically in `[PROBE 1C]` for $k = 2, 3, 5$), a win-win case split on $L^* \in \mathrm{P}/\mathrm{poly}$ unconditionally proves **$\mathrm{MA}/1 \not\subseteq \mathrm{SIZE}(n^k)$** and **$\mathrm{PromiseMA} \not\subseteq \mathrm{SIZE}(n^k)$** for every fixed $k \ge 1$ — genuinely **non-relativizing** and **100% non-natural**.
3. **Why It Stops Dead Before `NP ⊄ P/poly` (The Algebrization Autopsy, Theorem 1.5):**
   - **Both `IP = PSPACE` and Santhanam's `MA/1 ⊄ SIZE(n^k)` ALGEBRIZE:** $\mathrm{PSPACE}^A \subseteq \mathrm{IP}^{\widetilde{A}}$ and $\mathrm{MA}^{\widetilde{A}}/1 \not\subseteq \mathrm{SIZE}^A(n^k)$ hold for every oracle $A$ and multilinear extension $\widetilde{A}$.
   - **Yet `NP ⊄ P/poly` DOES NOT ALGEBRIZE:** Take $A = \mathrm{TQBF}$ with its multilinear extension $\widetilde{A}$. Because $\widetilde{A}$ is itself computable in $\mathrm{PSPACE} = \mathrm{P}^A$, we get an immediate 4-line collapse:
     $$\mathrm{P}^A = \mathrm{NP}^A = \mathrm{NP}^{\widetilde{A}} = \mathrm{MA}^{\widetilde{A}} = \mathrm{PSPACE}^{\widetilde{A}} \subseteq \mathrm{P}/\mathrm{poly}^A.$$
   - **Three Concrete Walls Blocking `IP`/`GKR` $\to$ `NP`:**
     1. *`PSPACE = MA` is not a contradiction:* Turning `MA` into `NP` requires derandomizing Arthur's Sum-Check verifier (polynomial identity testing), which by Kabanets–Impagliazzo (2004) already requires super-polynomial circuit lower bounds.
     2. *The `/1` advice bit cannot be dropped* without knowing the unknown circuit-complexity scale $s(m)$ of $L^*$ in polynomial time (or derandomizing `PromiseMA`).
     3. *Chen–Tell (FOCS 2021) `GKR` bootstrapping requires circuit **uniformity**:* `GKR` verifier time is $O(D \log S) + T_{\mathrm{wire}}$. For uniform circuits, $\widetilde{\mathrm{add}}_i, \widetilde{\mathrm{mul}}_i$ evaluate in $\mathrm{polylog}(S)$ time; for **non-uniform `P/poly`**, arbitrary wiring predicates force $T_{\mathrm{wire}} = \Omega(S)$, erasing the doubly-efficient speedup.
   - **What Algebrization-Breaking Ingredient Is Required:** Any proof escaping $A = \mathrm{TQBF}$ must inspect the **white-box gate-by-gate structure** of the circuit (as in Williams's `CAPP` + nondeterministic time hierarchy) rather than treating it as a black-box multilinear oracle.

---

## Probe 2 — `MIP* = RE`, Quantum Rigidity, & The No-Signaling vs. Single-DAG Chasm

### 2.1 Live Non-Local Games & Exact Pauli Braiding Stability (`[PROBE 2A]`–`[PROBE 2C]`)

Why `MIP* = RE` (Ji–Natarajan–Vidick–Wright–Yuen 2020) smashes **both** Relativization and Algebrization: it uses **unbounded entanglement** + **non-commutative Pauli braiding self-testing** + **recursive answer-reduced compression** to decide the undecidable Halting Problem (`RE`), which no classical or commutative algebraic oracle can replicate.

We built and verified all three canonical games and their exact quantitative self-tests in [probe_alien8c.py](probe_alien8c.py):

- **CHSH (`[PROBE 2A]`):** Exhaustive classical max (`16` strategies) = **`0.750000` (`3/4`)** vs. quantum EPR value = **`0.853553` ($\cos^2(\pi/8)$)**. Exact Sum-of-Squares Tsirelson identity $2\sqrt{2}\,I - \beta = \mathrm{SOS}$ verified to residual **`1.78e-15`**. Proved and verified exact anticommutation self-test $\|\{A_0, A_1\}|\psi\rangle\| \le 4(\sqrt{2}+1)\,2^{1/4}\sqrt{\varepsilon} \approx 11.4840\sqrt{\varepsilon}$ across $\theta \in [0, 0.70]$.
- **Mermin–Peres Magic Square & 2-Prover Pauli Braiding Self-Test (`[PROBE 2B]`):** Exhaustive classical max (`4096` deterministic strategies) = **`0.888889` (`8/9`)** vs. exact 2-EPR quantum value = **`1.000000`** using the explicit real-symmetric $4 \times 4$ two-qubit Pauli matrix table. Proved (Theorem 2.2) the exact 9-swap stability bound $\frac{1}{2}\|\{B_{1,0}, B_{0,1}\}\|_F \le 18\sqrt{\varepsilon}$ and verified it across rotated $4 \times 4$ column strategies:

| Rotation $\theta$ | Quantum Win Prob $1 - \varepsilon$ | Failure Gap $\varepsilon$ | Exact $\frac{1}{2}\|\{B_{1,0}, B_{0,1}\}\|_F$ | Analytic Bound $18\sqrt{\varepsilon}$ |
| :---: | :---: | :---: | :---: | :---: |
| `0.000` | `1.000000` | `0.000000` | `0.000000` | `0.000000` |
| `0.005` | `0.999999` | `0.000001` | `0.010000` | `0.021213` |
| `0.020` | `0.999978` | `0.000022` | `0.039997` | `0.084851` |
| `0.080` | `0.999645` | `0.000355` | `0.159829` | `0.339321` |
| `0.250` | `0.996546` | `0.003454` | `0.494808` | `1.057900` |
| `0.600` | `0.980593` | `0.019407` | `1.129285` | `2.507572` |

### 2.2 The Downscaling Verdict: Exact No-Signaling vs. Single-DAG Chasm (`[PROBE 2C]`)

Can quantum self-testing rigidity be turned into a **circuit self-tester** that forces any small classical circuit solving a problem to expose rigid internal wire structure ("turning hard against itself")? **No — because of an exact 1-bit signaling collapse (Theorem 2.3):**
- **CHSH collapses `0.7500 -> 1.000000` (`4/4`)** with a **1-`AND`-gate single DAG** (`MC = 1`: $a = 0, b = x \land y$) or **$c = 1$ crossing bit**.
- **Mermin–Peres Magic Square collapses `0.8889 -> 1.000000` (`9/9`)** with **$c = 1$ single crossing bit** ($m(r) = \mathbf{1}[r = 2]$) and `MC <= 2` — completely erasing the global parity contradiction and forcing zero anticommuting structure!
- **The Exact Fork in the Road:**
  1. **No spatial cut (general `P/poly` DAG):** All wires can talk to each other $\implies$ 2 provers collapse to 1 prover $\implies$ `MIP*` collapses back to `IP = PSPACE` (trapped behind Probe 1's algebrization wall!).
  2. **Impose a fixed spatial cut ($c$ crossing wires):** Restoring no-signaling turns self-testing directly into **bipartition communication complexity / Karchmer–Wigderson games / planar cutwidth** — valid for formulas / `NC¹`, bypassed completely by unrestricted fan-out DAGs (`MC4_KILLER_6`, general `P/poly`).
  3. **Cryptographic no-signaling (KLVY 2023 `QFHE`/`LWE` compiler):** Compiles non-local games to a single prover only by *assuming `LWE` hardness*, which is strictly stronger than $\mathrm{P} \ne \mathrm{NP}$ (circular!).

---

## Probe 3 — Raz–Tal Forrelation (`BQP` vs `PH`) & Quantum Stabilizer Magic vs. Rule #0

### 3.1 Live Raz–Tal Forrelation 2-Query Quantum Separation (`[PROBE 3A]`)

Exact statevector simulation of $U_{\mathrm{Forr}} = H^{\otimes m} U_f H^{\otimes m} U_g H^{\otimes m}$ confirms $\langle 0^m | U_{\mathrm{Forr}} | 0^m \rangle = \Phi(f, g)$ to `< 1e-14`, and `16,000`-trial Monte Carlo sampling of Raz–Tal's truncated-Gaussian distribution $\mathcal{D}_{\mathrm{Forr}}$ vs. uniform $\mathcal{U}$ confirms strong 2-query quantum advantage (`+0.0700` to `+0.1166`) alongside tiny level-2 monomial covariance $\max|\mathbb{E}[f_x g_y]| \approx \varepsilon / \sqrt{M}$:

| $m$ | $N = 2^{m+1}$ | $\varepsilon$ | Quantum Acc $\mathcal{D}_{\mathrm{Forr}}$ | Quantum Acc $\mathcal{U}$ | Advantage | $\mathbb{E}_{\mathcal{D}}[\Phi^2]$ vs $\mathbb{E}_{\mathcal{U}}[\Phi^2]$ | $\max|\mathbb{E}[f_x g_y]|$ vs $\varepsilon/\sqrt{M}$ |
| :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| `1` | `4` | `0.2500` | `0.6166` | `0.5030` | **`+0.1136`** | `0.5000` vs `0.5000` | `0.1742` vs `0.1768` |
| `2` | `8` | `0.2404` | `0.6119` | `0.4954` | **`+0.1166`** | `0.2670` vs `0.2497` | `0.1281` vs `0.1202` |
| `3` | `16` | `0.1803` | `0.5842` | `0.4981` | **`+0.0861`** | `0.1450` vs `0.1234` | `0.0788` vs `0.0638` |
| `4` | `32` | `0.1443` | `0.5711` | `0.5011` | **`+0.0700`** | `0.0797` vs `0.0630` | `0.0592` vs `0.0361` |

### 3.2 Complete Rule #0 Benchmark Audit (`[PROBE 3B]`–`[PROBE 3C]`)

| Function | $n$ | $\deg$ | $p = \mathrm{wt}/2^n$ | $L_1$ | $L_{1,2}$ | $L_{1,3}$ | $M_2(|f\rangle)$ (bits) | $\mathcal{D}(|f\rangle)$ (Pauli-$L_1$) | $\log_2 \mathcal{D}$ |
| :--- | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| **`MC4_KILLER_6`** (`MC <= 4`) | 6 | 5 | `0.5000` | `5.6250` | `1.1250` | `1.6250` | **`3.3188`** | **`4.3281`** | `2.1137` |
| **`MC3_2CCZ_6`** (`MC = 3`, $\cong |\mathrm{CCZ}\rangle^{\otimes 2}$) | 6 | 4 | `0.2500` | `4.5000` | `1.1250` | `1.0000` | **`3.0811`** | `3.5156` | `1.8138` |
| **`QUAD_MAX_6`** (`MC = 3`, Clifford!) | 6 | 2 | `0.4375` | **`8.0000`** | **`1.8750`** | **`2.5000`** | `0.0000` | `1.0000` | `0.0000` |
| `RAND_6` (single / 40-mean) | 6 | 6 | `0.4531` | `6.5000` | `1.5938` | `1.8750` | `3.3257` *(mean `3.2321`)* | `4.6016` *(mean `4.3780`)* | `2.2021` |
| `GF_INV_6` | 6 | 5 | `0.5000` | `6.5000` | `1.2500` | `2.2500` | `3.4339` | `4.3984` | `2.1370` |
| `CLIQUE3_4V` | 6 | 6 | `0.3594` | `6.4375` | `1.5938` | `2.1250` | `3.2534` | `4.5684` | `2.1917` |
| **`MC4_KILLER_7`** (`MC <= 4`) | 7 | 5 | `0.5000` | `6.0000` | **`2.1250`** | `1.2500` | **`3.9299`** | `5.4062` | `2.4346` |
| `RAND_7` (single / 40-mean) | 7 | 6 | `0.5469` | `8.6250` | `1.2188` | `2.0625` | `4.2522` *(mean `4.2151`)* | `6.2373` *(mean `6.3034`)* | `2.6409` |
| `GF_INV_7` | 7 | 6 | `0.5000` | `9.5000` | `1.3125` | `3.0312` | `4.4103` | `6.3662` | `2.6704` |
| **`MC4_KILLER_8`** (`MC = 4` explicit!) | 8 | 4 | `0.2500` | `6.5000` | `1.1250` | `2.0000` | **`4.4301`** | `6.1680` | `2.6248` |
| `FORREL_4` ($m = 1$, `MC = 1`!) | 4 | 2 | `0.5000` | `2.0000` | `2.0000` | `0.0000` | `0.0000` | `1.0000` | `0.0000` |
| `FORREL_6` (6-bit slice of $m = 2$) | 6 | 5 | `0.4062` | `4.7500` | `2.0625` | `0.7500` | `2.7227` | `3.8750` | `1.9542` |
| `FORREL_8` ($m = 2$) | 8 | 6 | `0.4062` | `6.5000` | `3.5000` | `0.0000` | `3.8985` | `5.8652` | `2.5522` |
| `CLIQUE3_5V` | 10 | 9 | `0.6211` | `17.5000` | `1.7578` | `5.3125` | `5.9650` | `15.6317` | `3.9664` |
| `PHP_4_3_CNF` (UNSAT, $p = 0$) | 12 | 0 | `0.0000` | `1.0000` | `0.0000` | `0.0000` | `0.0000` | `1.0000` | `0.0000` |
| `PHP_4_3_MAXSAT` (`60/4096` near-witnesses) | 12 | 10 | `0.0146` | `12.3672` | `0.3867` | `1.1250` | **`0.3431`** *(bnd `0.3432`!)* | `12.2123` | `3.6103` |

### 3.3 Why BOTH Forrelation $L_{1,k}$ AND Quantum Stabilizer Magic Fail Rule #0

1. **Forrelation $L_{1,k}$ Fails Immediately on Free-`XOR` (`MC`) Circuits:**
   - The pure Clifford quadratic `QUAD_MAX_6` (`MC = 3`, zero quantum magic!) hits the Cauchy–Schwarz global maximum $L_1 = 8.000$, plus $L_{1,2} = 1.875$ and $L_{1,3} = 2.500$ — beating `GF_INV_6`, `RAND_6`, and `CLIQUE3_4V` on every Fourier $L_1$ column!
   - `MC4_KILLER_7` (`MC <= 4`) hits $L_{1,2} = 2.1250$, beating `GF_INV_7` (`1.3125`), `RAND_7` (`1.2188`), and `CLIQUE3_5V` (`1.7578`), and `MC <= 4` random DAGs on $n = 6$ reach $L_{1,2} = 2.2500$.
   - Asymptotically, `FORREL` itself is computed by an $O(N \log^2 N)$ classical FWHT circuit (and depth-2 `TC⁰`), proving Tal's $L_{1,k}$ lens is strictly an `AC⁰` (`PH`) barrier.
2. **Quantum Stabilizer Magic ($M_2$ & Pauli-$L_1$) Fails on FOUR Independent Fronts:**
   - **4 Classical `AND` Gates Already Create Near-Maximal Stabilizer Magic:** Across `500` random `MC <= 4` DAGs on $n = 6$, $M_2$ reaches **`3.3561`** (and canonical `MC4_KILLER_6` hits **`3.3188`**), **exceeding the `RAND_6` mean (`3.2321`)** and matching `97.7%` of `GF_INV_6` (`3.4339`) and `99.5%` of `RAND_6` Pauli-$L_1$ (`4.3594` vs `4.3780`)! Even better, explicit `MC4_KILLER_8` (`MC = 4` on $n = 8$) hits $M_2 = \mathbf{4.4301}$, beating `GF_INV_7` (`4.4103`) and `RAND_7` (`4.2151`)!
   - **Hard Linear Ceiling:** $M_2(|f\rangle) \le n$ and $\log_2\mathcal{D}(|f\rangle) \le n/2$ always, so our unconditional bound $\mathrm{MC}(f) \ge \frac{1}{4}M_2(|f\rangle) + 1$ can never cross $n/4 + 1$!
   - **Sparsity Collapse on NP Formulas:** Because $M_2(|f\rangle) \le -8\log_2(1 - 2p) \approx 23.08\,p$ (Theorem 3.5), `PHP_4_3_CNF` drops to `0.0000` and `PHP_4_3_MAXSAT` ($p = 60/4096$) collapses to `0.3431` (matching the bound `0.3432` to 4 decimals!).
   - **100% Razborov–Rudich Natural:** Both $M_2$ and $\mathcal{D}$ are Large ($1 - o(1)$ of random truth tables saturate $n - \log_2 7$) and Constructive ($O(N^2 \log N)$ via FWHT).

---

## Brutally Honest Strategic Verdict for Paul

1. **Interactive Proofs (`IP = PSPACE`, `GKR`, Santhanam `MA/1`)** are the cleanest non-relativizing, non-natural circuit lower-bound engine ever discovered — proving super-linear $\mathrm{MA}/1 \not\subseteq \mathrm{SIZE}(n^k)$ unconditionally — **but they sit strictly behind the Algebrization Wall (`A = TQBF`)** and `GKR` requires circuit uniformity. To push past `MA/1` to `NP` or `P/poly`, `IP`/`GKR` *must* be fused with a white-box, non-algebrizing circuit-analysis engine (like Williams's `CAPP` / `AVOID` / proof-complexity refutations on internal gate ideals), NOT used alone.
2. **`MIP* = RE` & Quantum Self-Testing Rigidity** genuinely shatter *both* Relativization and Algebrization, **but cannot be downscaled to single classical `P/poly` DAGs**: a single wire crossing the cut (`c = 1` bit!) destroys both CHSH and Magic Square rigidity (`0.75 -> 1.00`, `8/9 -> 1.00`). Attempting to force no-signaling inside a circuit simply brings us back to bipartition communication complexity / Karchmer–Wigderson games.
3. **Raz–Tal Forrelation ($L_{1,k}$) & Quantum Magic Monotones ($M_2$, Pauli-$L_1$)** are **dead as general `P/poly` or super-linear `MC` lower-bound engines** (blown up by `QUAD_MAX_6` and `MC4_KILLER_6`, capped at $O(n)$, sparse-blind, and Razborov–Rudich natural). **However**, our raid uncovered **two genuine, permanent theoretical gems** worth keeping in the RhoFloor toolkit:
   - The exact bridge $M_2(|f\rangle) = -8\log_2\|(-1)^f\|_{U^3} \le 4(\mathrm{MC}(f) - 1)$ + exact `MC = 3` $\leftrightarrow$ $|\mathrm{CCZ}\rangle^{\otimes 2}$ Clifford equivalence (showing why **Clifford-invariant** magic monotones strictly underestimate classical `MC`!).
   - The exact **Kloosterman Splitting Theorem** $S(a, b) = 2(-1)^{\mathrm{Tr}(a^{-1})} + K(c^2/a) + K((c+1)^2/a)$ proving why `GF_INV_n` sits at $2^n\|(-1)^f\|_{U^3}^8 \to 6$ (Sato–Tate $\mathrm{SU}(2) \times \mathrm{SU}(2)$) rather than $7$ (Gaussian random).
4. **Bottom Line Direction:** Do **NOT** chase `MIP*` single-DAG downscaling, Forrelation $L_{1,k}$, or truth-table quantum magic monotones for general `P/poly` or `MC > n` lower bounds. Keep our non-natural, non-algebrizing fire aimed at **white-box internal-gate structure**: Williams `CAPP` + `AVOID`, algebraic/syzygy/Koszul/EGOW obstructions on circuit ideals, and proof-complexity lower bounds (`IPS`, `Res(⊕)`).
