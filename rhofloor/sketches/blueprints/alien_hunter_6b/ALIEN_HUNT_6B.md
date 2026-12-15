# Alien Hunter #6B — Williams's Algorithmic Method, White-Box `AVOID`, & Gate-Opening Forcing

> **Mandate:** Raid the **one proven non-natural, non-relativizing, non-algebrizing lower-bound engine** in modern complexity theory (**Ryan Williams's Algorithmic Method**: faster-than-$2^n$ `SAT`/`#SAT`/`CAPP` + Easy-Witness Lemma + `AVOID`), fuse it with our **`MC`-circuit model** (`{XOR, AND, 1}` with free unbounded `XOR`), our kernel-verified **Track 66 `AVOID` machinery**, and Alien Hunter #5A's #2 survivor (**Verifier-Normalized Krajíček Forcing `K(F_t)`**) — and expose BOTH **what genuine unconditional theorems live right now** AND **the exact mathematical walls where Williams meets `3n` and `P vs NP`**!
>
> **Reproducibility:** Every exact `#SAT` count, branching leaf scaling curve, `MQ` exponent, Viola PRG `CAPP` estimate, Track 66 `DenseQuad` polar span, stretch frontier, and gate-opening Student–Teacher round count below is reproduced deterministically with zero external dependencies by [probe_alien6b.py](probe_alien6b.py) pinned to CPU Core 7 (`taskset -c 7 python3 -W error -B probe_alien6b.py`, exit `0`, zero warnings, `0 / 31` unused top-level `def`s). Complete rigorous proofs and barrier autopsies are in [WILLIAMS_PROOFS_6B.md](WILLIAMS_PROOFS_6B.md). Zero `.lean` files were edited.

---

## Executive Debrief for Paul: Three Unconditional Theorems & Four Exact Walls

Fusing Williams's algorithmic method, white-box `AVOID`, and gate-opening forcing onto our `MC`-circuit model yielded **three genuinely unconditional, non-natural, non-relativizing results** (two of which plug straight into `RhoFloor.WilliamsAlgorithmicFloor` and `RhoFloor.Track66`!) — AND nailed down **four razor-sharp walls** explaining to the exact constant why general unbounded-depth `3n` and `NP ⊄ P/poly` still resist:

### 1. WHAT LIVES UNCONDITIONALLY RIGHT NOW (Ready for `bitcoinmath` Formalization!)
1. **Unconditional Non-Natural Williams Lower Bounds for Full-Degree Bounded-Depth `MC` Composites (`Probe 1C`, Theorem 6B-1C):**
   * **Trap avoided:** Pure bounded multiplicative depth $\mathcal{MC}_d(n, \infty)$ has $\deg_{\mathbb{F}_2} \le 2^d$, so $\mathrm{AND}_n \in \mathrm{AC}^0$ trivially separates it by degree alone.
   * **Genuine breakthrough:** Composing **ANY** arbitrary $M$-input top Boolean gate $h : \{0, 1\}^M \to \{0, 1\}$ (including `MAJ_M`, `THR_M`, `SYM_M`, `MOD_3`, or even an uncomputable gate — **full algebraic degree $n$**!) above $\mathcal{MC}_d(n, s)$ STILL admits faster-than-$2^n$ deterministic `#SAT`/`CAPP` because $(-1)^a (-1)^b = (-1)^{a \oplus b}$ preserves $\mathbb{F}_2$-degree $\le 2^d$ across all $2^M$ Walsh characters!
     * **At $d = 1$ (Walsh–Dickson Exact `#SAT`):** Exact `#SAT` for $\mathrm{ANY}_M \circ \mathcal{MC}_1(n, \infty)$ runs in **$2^M \cdot O(n^3)$** deterministic time (verified on degree-8 `MAJ_5 ∘ MC_1`, $n = 10$: exact `510/1024` in just **`17`** Dickson calls vs `1024` brute force!), yielding unconditionally:
       $$\mathbf{E}^{\mathbf{NP}} \not\subset \mathrm{ANY}_{0.32 n} \circ \mathcal{MC}_1(n, \infty) \qquad (\text{unlimited `AND`s + full degree } n\text{!}).$$
     * **At general constant depth $d \ge 1$ (Elementary 4-Line Viola PRG `CAPP`):** Our self-contained 4-line proof $(\nu - \mu)^2 \le \delta^2 + 3\varepsilon_{D-1} \implies \varepsilon_D \le 4\delta^{2^{-(D-1)}}$ (ZERO Gowers norms!) with explicit AGHP powering generators gives polynomial-time deterministic `CAPP` on $\mathcal{MC}_d(n, \mathrm{poly}(n))$ (`|err| = 0.00026` at $d = 2, s = 2n$!) and $2^{(1-\delta)n}$ `CAPP` on $\mathrm{ANY}_{c_d n} \circ \mathcal{MC}_d(n, \mathrm{poly}(n))$, yielding unconditionally:
       $$\mathbf{NEXP} \not\subset \mathrm{ANY}_{c_d n} \circ \mathcal{MC}_d(n, \mathrm{poly}(n)) \qquad \forall d = O(1), \quad c_d = \frac{1}{4 \cdot 2^d \cdot 2^{2^d}}$$
       (and $\mathrm{NQP} \not\subset \mathrm{THR} \circ \mathcal{MC}_{\log_2\log_2 n - \omega(1)}$ via Williams CCC 2018!).
2. **Exact Helper-Bounded `#SAT` Beating $2^n$ at Arbitrary $s = 1.5n, 2n, 3n, \mathrm{poly}(n)$ (`Probe 1A`, Theorem 6B-1A):**
   * Combining incremental $\mathbb{F}_2$-RREF linear-algebraic branching with our **$O(n^3)$ Dickson Terminal Cutoff** solves exact `#SAT` for arbitrary-depth `MC` circuits in **$2^{\min(h, n)} \cdot O(n^3 + s n)$** deterministic time, where $h$ is the number of *helper* (non-terminal) `AND` gates — **completely independent of the number of terminal `AND` gates $t = s - h$**!
   * At $n = 12, s = 36 = 3n, h = 6$: Dickson cutoff uses **`62.3` leaves (`log2/n = 0.4968`)** vs **`3280.0` affine leaves (`0.9733`)** — a **$52.6\times$ speedup**! On chained gates (`s = 1.5n`), cascading $g_{i-1} = 0$ collapses to **`12.2` leaves (`0.3004`)**.
3. **Unconditional Shannon-Optimal $\mathbf{S}_2^{\mathbf{E}}$ `MC` Lower Bound & Exact Track 66 `DenseQuad` Bridge (`Probe 2`, Theorems 6B-2A–2C):**
   * Parameterizing general `MC` truth-table generators $G_{n, s}$ takes exact $m_{\mathrm{gen}}(n, s) = s^2 + (2n + 2)s + n + 1$ bits; feeding $G_{n, s}$ into Zeyong Li (2024) / Chen–Hirahara–Ren (STOC 2024) uniform single-valued $\mathrm{FS}_2^p$ `AVOID` yields unconditionally:
     $$\mathbf{S}_2^{\mathbf{E}} \not\subset \mathrm{i.o.\text{-}}\mathcal{MC}\!\left(n,\; 2^{n/2} - n - 2\right)$$
     — hitting Shannon's exact $2^{n/2}$ multiplicative complexity ceiling to leading constant `1`, formally non-natural via `RangeAvoidanceDeepFloor.singleton_avoid_useful_constructive_not_large`!
   * At depth $d = 1$, $G_{n, s, d=1}$ has exact parameter degree `deg_w = 2` (literally Track 66's `DenseQuad`!), and Track 66's literal `t = 0` polar-quotient avoider avoids it for ALL $n \ge 3$ (exact polar span $\dim S = \binom{n}{2} + n$, $\dim(S+L) = \dim \mathrm{RM}(2, n)$) while Track 66's `Gabidulin` avoids all depth-1 `MC` $< \lfloor n/2 \rfloor$ *inside* $\mathrm{RM}(2, n)$!

### 2. FOUR EXACT MATHEMATICAL WALLS (Brutally Honest Autopsy!)
1. **Wall #1 — The General `MC` Branching & `MQ` Auxiliary-Wire Tax (`Probes 1A–1B`):**
   * Pure factor-branching hits an exact wall at **$h = n$**: generic 2-planes survive codimension $n - 2$ with probability **`3/8 = 0.3750`** each (dropping to `0` only at $k = n - 1$), driving generic $s = 1.5n, 2n, 3n$ circuits straight to $\Omega(2^{n - O(1)})$.
   * Compiling an $s$-`AND` circuit into `MQ` uses $N = n + h = (1 + c_h)n$ variables (zero variables for terminals!). This **Auxiliary-Wire Tax** kills LPTWY (`0.8765 N`) at **$c_h = 0.1409$**, BKW (`0.8040 N`) at **$c_h = 0.2438$**, and Dinur (`0.6943 N`) at **$c_h = 0.4403$** — strictly WORSE than elementary branching ($c_h < 1.0000$)! Even depth-$k$ checkpointing ($D = 2^k$, optimal fan-in-2 trees) fails for ALL $c_h \ge \frac{2^k - 1}{2^{k+1} - 1} < \mathbf{0.5000}$!
   * Meanwhile, proving $\mathrm{E}^{\mathrm{NP}} \not\subset \mathcal{MC}(n, 3n)$ via Williams requires `CAPP`/`SAT` at $(3 \cdot 3 + c_V) n > 10 n$ helpers — a **$> 10\times$ chasm** past $h = n$.
2. **Wall #2 — The Two-Number `Track 66` $\to$ `E ⊄ P/poly` Stretch Cliff (`Probe 2B–2C`):**
   * Avoiding bounded-depth $G_{n, s, d}$ in $\mathbb{F}_2^{2^n}$ is trivialized by $\mathrm{RM}(2^d, n)$. Avoiding depth-2 $G_{n, s, d=2}$ **inside $\mathrm{RM}(4, n)$** ($N_4 = \binom{n}{\le 4}$) reveals a subtle fan-out parameter-degree jump (`deg_w = 4` for formulas vs **`deg_w = 6` = $2^{d+1}-2$** for fan-out circuits!), trapping Kikuchi `NC⁰_k-Avoid` ($N_4 \gg m^{D_w/2}$) at $s = o(n)$ (formulas) or $s = o(n^{1/3})$ (fan-out)!
   * Across ALL of `Track 66`, the exact gap to unconditional $\mathrm{E} \not\subset \mathcal{MC}(n, 2^{n/2} - n - 2)$ is **two numbers**: `NC⁰_3` $\to$ `NC⁰_4` at linear stretch, OR $N = \Theta(m^2)$ $\to$ $N = m^{1+\varepsilon}$ at degree 2 — provably blocked by **demi-bits** (RWZ '26 / LRZ '26), **LWE/WE** (Chen–Li STOC '24), and `AvoidPercolationFloor`'s **$2^{\Omega(m)}$ `Goldreich4Spec` percolation wall**!
3. **Wall #3 — Gate-Opening Forcing `K_open(F_t)` Breaks Relativization, Then Hits $s_F \ge m$ (`Probe 3A`):**
   * Opening the 4 `AND` gates of `MC4_KILLER_6` **shatters** black-box `K(F_t)` on `INV_MC4_6` (`t = 4, k = 1: 35/46 = 0.761`) down to **exact `0 / 46` (`0.000`)** using purely **affine (`t = 0`)** gate-branch Students (`14/16` active tuples, exact min non-adaptive cover **`k* = 11`**, adaptive **`4` wire-bit rounds**, `K_open-CAPP` exact **`16` linear leaves** skipping all 5 equality `AND`s!) — while opaque permutation oracle `OPAQUE_PERM_6` stays at `err = 0.375` (`40/64`)!
   * Yet once $s_F \ge m$, `K_open-CAPP` hits the exact same $2^m$ branching wall (`145.5/256` leaves at $n = 8, s_F = 12$).
4. **Wall #4 — The Double Vise: Extended Frege (`EF`) Unprovability vs. `NEXP`-vs-`NP` Easy-Witness Self-Discounting (`Probe 3B`):**
   * Keeping `K_open(F_t)` **feasible** (`poly` rounds for `NP`) makes it literally **Extended Frege (`EF`) / $\mathrm{PV}_1$ witnessing** (Tseitin extension variables $e_i \leftrightarrow L_i \wedge R_i$), blocked by cryptographic PRGs (Krajíček; Pich–Santhanam 2019/2021).
   * Lifting `K_open` to **Williams `CAPP` + Easy-Witness** escapes `EF` and Natural Proofs, but requires $S_{\mathrm{wit}} = n^c \ll T(n)$ AND $2^{\log T - \delta(\log T)} S_{\mathrm{wit}} < T(n)$ — which **provably breaks down for every polynomial $T(n) = n^k \in \mathrm{NP}$** and triggers ONLY at super-polynomial `NQP` / `NEXP` / `E^{NP}`!

---

## Rule #0 & Williams / `AVOID` / Forcing Master Scorecard

| Probe & Mechanism | Rule #0 (`MC4`/`RAND`) | Non-Natural? | Non-Relat. & Non-Algeb.? | Unconditional Theorem Proved NOW? | Exact Remaining Wall |
| :--- | :---: | :---: | :---: | :--- | :--- |
| **1A. Branching + Dickson `#SAT`** | N/A (algo) | **YES** | **YES** | Exact `#SAT` in $2^{\min(h, n)}\mathrm{poly}(n, s)$ | Generic 2-plane survival `3/8` $\implies h = n$ wall |
| **1B. Tseitin `MQ` (LPTWY/BKW/Dinur)** | N/A (algo) | N/A | **YES** | Auxiliary-Wire Tax: Dinur dies at $c_h = 0.4403$ | $N = (1+c_h)n$ tax; checkpointing $< 0.5$ |
| **1C. Viola PRG + Walsh–Dickson → Williams** | **YES** | **YES** | **YES** | **$\mathrm{E}^{\mathrm{NP}} \not\subset \mathrm{ANY}_{0.32n} \circ \mathcal{MC}_1(n,\infty)$**; **$\mathrm{NEXP} \not\subset \mathrm{ANY}_{c_d n} \circ \mathcal{MC}_d(n,\mathrm{poly})$** | Bounded mult-depth $d$; `3n` needs `CAPP` at $(9+c_V)n$ |
| **2A. Track 66 `DenseQuad` + `Gabidulin`** | **YES** | **YES** | **YES** | $\mathrm{FP}$ `AVOID` on $G_{n, s, d=1}$ & rank-$2\lfloor n/2\rfloor$ in $\mathrm{RM}(2, n)$ | `RM(2^d, n)` degree trap; `RM(4, n)` hits $N = o(m^2)$ |
| **2B. General `MC` `AVOID` (Li '24 / CHR '24)** | **YES** | **YES** | **YES** | **$\mathbf{S}_2^{\mathbf{E}} \not\subset \mathrm{i.o.\text{-}}\mathcal{MC}(n, 2^{n/2} - n - 2)$** | Sub-quad `NC⁰_4-Avoid` blocked by demi-bits / `Goldreich4Spec` |
| **3. Gate-Opening Forcing `K_open(F_t)`** | **YES** (`0/64`, `INF`) | **YES** | **YES** (beats `OPAQUE_PERM_6`) | `INV_MC4_6` collapses `35/46 -> 0/46` (`t=0`, $k^*=11$ / $4$ wire); beats `K(F_t)` on `CLIQUE3_5V`, `PHP_4_3` | Triple vise: $s_F \ge m$, `EF` PRG barrier, `NEXP`-vs-`NP` Easy-Witness |

---

## Probe 1 Report — `MC`-Circuit `#SAT` / `CAPP` & Williams Diagonalization

### 1A–1B. Adaptive Linear-Branching + Dickson Terminal Cutoff Sweep (`n = 12`, $2^{12} = 4{,}096$)

Exact `O(n^3)` Dickson `#SAT` verified `240/240` (`0` errors, $n = 4, 6, 8$); `MC4_KILLER_6` exact `#SAT = 16/64` (`8` Dickson leaves vs `16` affine leaves). Scaling across `6` deterministic trials per regime (`Section 1B` of [probe_alien6b.py](probe_alien6b.py)):

| Circuit Regime ($n = 12$) | $s/n$ | $s$ | $h$ | $t$ | **Leaves (Dickson)** | **$\log_2(\text{Dk})/n$** | Leaves (Affine) | $\log_2(\text{Aff})/n$ |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `Helper-Bounded (h=0.5n)` | `0.50` | 6 | 6 | 0 | `26.7` | `0.3947` | `63.0` | `0.4981` |
| `Helper-Bounded (h=0.5n)` | **`1.50`** | 18 | 6 | 12 | **`62.7`** | **`0.4975`** | `2520.0` | `0.9416` |
| `Helper-Bounded (h=0.5n)` | **`3.00`** | 36 | 6 | 30 | **`62.3`** | **`0.4968`** | `3280.0` | `0.9733` |
| `Helper-Bounded (h=0.75n)` | **`2.00`** | 24 | 9 | 15 | **`449.2`** | **`0.7343`** | `2995.3` | `0.9624` |
| `Helper-Bounded (h=0.75n)` | **`3.00`** | 36 | 9 | 27 | **`422.5`** | **`0.7269`** | `3236.7` | `0.9717` |
| `Chained-Sparse (h=s)` | `1.00` | 12 | 12 | 0 | **`11.3`** | **`0.2919`** | `11.5` | `0.2936` |
| `Chained-Sparse (h=s)` | `1.50` | 18 | 18 | 0 | **`12.2`** | **`0.3004`** | `12.2` | `0.3004` |
| `Generic-FullRank (h=s)` | `0.50` | 6 | 6 | 0 | `25.3` | `0.3886` | `58.0` | `0.4882` |
| `Generic-FullRank (h=s)` | `0.75` | 9 | 9 | 0 | `241.3` | `0.6596` | `434.5` | `0.7303` |
| `Generic-FullRank (h=s)` | `1.00` | 12 | 12 | 0 | `1004.8` | `0.8311` | `1510.8` | `0.8801` |
| `Generic-FullRank (h=s)` | `1.25` | 15 | 15 | 0 | `1970.2` | `0.9120` | `2233.3` | `0.9271` |
| `Generic-FullRank (h=s)` | `1.50` | 18 | 18 | 0 | `2418.8` | `0.9367` | `2573.8` | `0.9441` |
| `Generic-FullRank (h=s)` | `2.00` | 24 | 24 | 0 | `2831.2` | `0.9556` | `2869.8` | `0.9572` |
| `Generic-FullRank (h=s)` | `3.00` | 36 | 36 | 0 | `2961.5` | `0.9610` | `2967.5` | `0.9613` |

* **Asymptotic convergence of `Generic-FullRank` to `1.0000`:** at $s = 1.5n$, $\log_2(\text{leaves})/n$ climbs `0.8901` ($n=8$) $\to$ `0.9201` ($n=10$) $\to$ `0.9367` ($n=12$); at $s = 2.0n$, `0.9180` $\to$ `0.9424` $\to$ `0.9598`! At codim $k = n - 2$ ($n = 10$), generic 2-plane survival is `0.3841` empirical vs `0.3761` exact (asymptotic **`3/8 = 0.3750`**), dropping to `0` only at $k = n - 1$.

### 1C. Tseitin `MQ` Auxiliary-Wire Tax & Checkpointing Table (`Section 1C`)

| `MQ` Solver (on $N = (1 + c_h) n$ vars) | Max $c_h$ beating $2^n$ | $c_h = 0.25$ | $c_h = 0.44$ | $c_h = 0.50$ | $c_h = 1.00$ | $c_h = 1.50$ | $c_h = 2.00$ | $c_h = 3.00$ |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **LPTWY (SODA 2017, $0.8765 N$)** | `0.1409` | `1.096` | `1.262` | `1.315` | `1.753` | `2.191` | `2.629` | `3.506` |
| **BKW (ICALP 2019, $0.8040 N$)** | `0.2438` | `1.005` | `1.158` | `1.206` | `1.608` | `2.010` | `2.412` | `3.216` |
| **Dinur (SODA 2021, $0.6943 N$)** | **`0.4403`** | `0.868` | `1.000` | `1.041` | `1.389` | `1.736` | `2.083` | `2.777` |
| **Hypothetical $0.5000 N$ Solver** | `1.0000` | `0.625` | `0.720` | `0.750` | `1.000` | `1.250` | `1.500` | `2.000` |
| **Depth-$k$ Checkpointing ($k = 1..4$, best tree)** | **`< 0.5000`** | `k=1: 0.333` | `k=2: 0.429` | `k=3: 0.467` | `k=4: 0.484` | — | — | — |

### 1D. Deterministic Viola PRG `CAPP` & Exact Walsh–Dickson `#SAT` (`Section 1D`)

* **Direct-loop Viola cross-check** ($n = 8, D = 2$, AGHP $k = 4$, `65,536` explicit seed pairs): exact `0.53125` vs Viola `0.54688` (`|err| = 0.01562`, `0` discrepancy vs FWHT).
* **Depth-1 `MC`** ($n = 10, s = 15 = 1.5n$, $\deg \le 2$, AGHP $k = 5$): exact `0.46875` vs Viola-`CAPP` `0.47235` (**`|err| = 0.00360`**).
* **Depth-2 `MC`** ($n = 10, s = 20 = 2.0n$, $\deg \le 4$, 4-fold AGHP $k = 5$): exact `0.50391` vs Viola-`CAPP` `0.50416` (**`|err| = 0.00026`**).
* **Exact Walsh–Dickson `MAJ_5 ∘ MC_1`** ($n = 10, M = 5$, **full degree `8`**): exact `#SAT = 510 / 1024` in **`17` Dickson calls** vs `1024` brute force (`0` error!).

---

## Probe 2 Report — White-Box `AVOID` & The Track 66 Bridge

### 2A–2B. Parameter Degrees `deg_w` & Literal Track 66 `DenseQuad` Execution (`Sections 2A–2B`)

* **Exact Möbius-verified generator degrees in description bits $w$:** Depth-1 `MC` $\to$ **`deg_w = 2`** (pure Track 66 `DenseQuad`!); Depth-2 formula $\to$ **`deg_w = 4`** ($2^d$); Depth-2 fan-out circuit (free wire selectors) $\to$ **`deg_w = 6`** ($2^{d+1} - 2$).

| $(n, s)$ | $m = (2s+1)n+1$ | $N = 2^n$ | Generic $\binom{m}{2}+m+1$ | **Exact $\dim(S)$** | **Exact $\dim(S+L)$** | $\deg(y^*)$ | Track 66 `DenseQuad(t=0)` Verification |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| `(4, 1)` | 13 | 16 | 92 | **`10`** | **`11`** (`RM(2,4)`) | `4` | **EXHAUSTIVE `0 / 8192` hits** (`coord 0`) |
| `(5, 1)` | 16 | 32 | 137 | **`15`** | **`16`** (`RM(2,5)`) | `5` | Proved $\deg = 5 > 2$ |
| `(5, 2)` | 26 | 32 | 352 | **`15`** | **`16`** (`RM(2,5)`) | `5` | Proved $\deg = 5 > 2$ |
| `(6, 2)` | 31 | 64 | 497 | **`21`** | **`22`** (`RM(2,6)`) | `6` | Proved $\deg = 6 > 2$ |
| `(6, 3)` | 43 | 64 | 947 | **`21`** | **`22`** (`RM(2,6)`) | `6` | Proved $\deg = 6 > 2$ |

* **Inside $\mathrm{RM}(2, n)$** ($N_2 = \binom{n}{2}$): Track 66 `DenseQuad(t=0)` **fails even at $s = 1$** (`79 > 15` at $n = 6$, `529 > 120` at $n = 16$), while Track 66 **`Gabidulin` / Skew-Rank** hits exact rank $2\lfloor n/2 \rfloor$ (`MC = 3, 4, 5, 8` at $n = 6, 8, 10, 16$), avoiding all $s \le \lfloor n/2 \rfloor - 1$ in $\mathrm{poly}(n)$!

### 2C. Exact Stretch Frontier: General $G_{n, s}$ ($\mathbf{S}_2^{\mathbf{E}}$) vs. `RM(4, n)` Depth-2 Cliff (`Section 2C`)

| $n$ | $N = 2^n$ | **$s_{\max}(\mathbf{S}_2^{\mathbf{E}})$** | Shannon $2^{n/2}$ | $N_4 = \dim \mathrm{RM}(4, n)$ | Depth-2 $s_{\mathrm{count}}$ | Kikuchi $s_{\mathrm{form}}$ ($D_w=4$) | Kikuchi $s_{\mathrm{fan}}$ ($D_w=6$) |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `8` | `256` | **`9`** | `16.0` | `163` | `8` | `0.80` | `0.34` |
| `12` | `4,096` | **`52`** | `64.0` | `794` | `22` | `1.17` | `0.39` |
| `16` | `65,536` | **`239`** | `256.0` | `2,517` | `45` | `1.57` | `0.43` |
| `20` | `1,048,576` | **`1,003`** | `1024.0` | `6,196` | `78` | `1.97` | `0.46` |
| `32` | $2^{32}$ | **`65,503`** | $2^{16}$ | `41,449` | `230` | `3.18` | `0.54` |
| `64` | $2^{64}$ | **`~2^{32.00}`** | $2^{32}$ | `679,121` | `1,044` | `6.44` | `0.69` |

---

## Probe 3 Report — Gate-Opening Krajíček Forcing `K_open(F_t)` & Barrier Audit

### 3A–3B. Black-Box `K(F_t)` vs. Gate-Opening `K_open(F_t)` Head-to-Head (`Sections 3A–3B`)

| Target Relation | Black-Box `K(F_t)` (#5A Baseline) | **Gate-Opening `K_open` Result (`MC = 0` affine!)** | Non-Relat. / Scaling Verdict |
| :--- | :--- | :--- | :--- |
| **`INV_MC4_6`** (`46` images, $s_F=4$, $\mathrm{MC}_V=9$) | `t=0, k=1`: `0.826`; `t=0, k=4`: `0.413`; `t=4, k=1`: **`0.761` (`35/46`)** | **`K_open-branch`**: `14/16` active, `k=1 -> 0.543`, `k=4 -> 0.239`, exact **`0/46 (0.000)` at $k^* = 11$**! **`K_open-wire`**: **`0/46` in `4` rounds**! **`K_open-CAPP`**: exact **`16` linear leaves** (46/46 recovered, 18/18 UNSAT; skips 5 eq `AND`s vs `32–34` full)! | **SHATTERS relativization** vs `OPAQUE_PERM_6` (`40/64`, `err=0.375` for top-16 shifts!); hits $2^m$ wall at $s_F \ge m$ (`94.6/256` at $n=8, s_F=8$; `145.5/256` at $s_F=12$)! |
| **`CLIQUE3_5V`** (`265` graphs, `r1=64`) | `k=2` non-adap: `184/265` (`0.306`); 3-clue BB: `144` const / `198` `MC=0` (`0.253`) | **7-state `K_open-trace`**: **`168` const (`0.366`) / `218` `MC=0` (`0.177`)** | Clean trace advantage; still search-only |
| **`PHP_4_3`** (`81` maps, `r1=27`) | `k=2` non-adap: `59/81` (`0.272`) | **3-XORdiff `K_open-trace`**: **`45` const / `64` `MC=0` (`0.210`)** | Clean trace advantage; `PHP` $\in \mathrm{P}$ |
| **`MC4_FWD_2B`** *(Rule #0 Ctrl #1)* | `t=4, k=1`: **`0/64` (`0.000`)** | **`0/64` (`0.000`)** at $t = \mathrm{MC}_V = 4$ | **PASSES Rule #0!** |
| **`RAND_UNIQ_3B`** *(Rule #0 Ctrl #2)* | Disqualified ($\mathrm{MC}_V = \infty$) | Disqualified ($\mathrm{MC}_V = \infty$) | **PASSES Rule #0!** |

### 3C. Williams Easy-Witness Self-Discounting Audit (Target $\mathrm{SIZE}[n^4]$ at $n = 4096$, $S_{\mathrm{wit}} = 2^{48}$)

| Complexity Class | $T(n)$ at $n = 4096$ | $\ell = \log_2 T$ | Witness Size $S_{\mathrm{wit}}$ | `CAPP` Time ($2^{\ell - \sqrt{\ell}} S_{\mathrm{wit}}$) | Contradicts `NTIME`? |
| :--- | :---: | :---: | :---: | :---: | :--- |
| **`NP` ($n^3$)** | $2^{36}$ | `36` | $2^{48}$ | $2^{78.0}$ | **NO** ($S_{\mathrm{wit}} \ge T(n)$, vacuous!) |
| **`NP` ($n^4$)** | $2^{48}$ | `48` | $2^{48}$ | $2^{89.1}$ | **NO** ($S_{\mathrm{wit}} \ge T(n)$, vacuous!) |
| **`NP` ($n^6$)** | $2^{72}$ | `72` | $2^{48}$ | $2^{111.5}$ | **NO** (`CAPP` $\ge T(n)$, fails!) |
| **`NQP` ($2^{(\log n)^4}$)** | $2^{20736}$ | `20736` | $2^{48}$ | **$2^{20640.0} \ll 2^{20736}$** | **YES — PROVES LOWER BOUND!** |
| **`NEXP` ($2^n$)** | $2^{4096}$ | `4096` | $2^{48}$ | **$2^{4080.0} \ll 2^{4096}$** | **YES — PROVES LOWER BOUND!** |

---

## Brutally Honest Strategic Verdict & `bitcoinmath` Formalization Shortlist

1. **Do NOT waste Lean quota chasing general unbounded-depth `3n` via branching or `MQ`:**
   * Linear-algebraic branching hits an exact $h = n$ wall (`3/8` 2-plane survival), Tseitin `MQ` + Dinur dies even earlier at $c_h = 0.4403$ (checkpointing $< 0.5$), and Williams needs $(9 + c_V) n > 10n$ helpers just to touch `3n`.
   * Similarly, `Track 66` `DenseQuad`/`NC⁰_3-Avoid` sits **two hard numbers** shy of $\mathbf{E} \not\subset \mathrm{P}/\mathrm{poly}$ (`NC⁰_3` $\to$ `NC⁰_4` or $m^2 \to m^{1+\varepsilon}$, blocked by demi-bits), and gate-opening `K_open(F_t)` sits inside the `EF` PRG-unprovability / `NEXP`-vs-`NP` Easy-Witness vise.
2. **THREE HIGH-VALUE, 100% UNCONDITIONAL THEOREMS READY TO FORMALIZE IN `bitcoinmath` RIGHT NOW:**
   * **Target #1 (Cleanest Pure-Algebra Lean Win — ~150 LOC):** **The 4-Line Viola PRG Theorem (`Theorem 6B-1C(1)`) + AGHP Powering Small-Bias Generator $\implies$ Deterministic Polynomial-Time `CAPP` for $\mathcal{MC}_d(n, \mathrm{poly}(n))$ & Unconditional Non-Natural $\mathbf{NEXP} \not\subset \mathrm{ANY}_{c_d n} \circ \mathcal{MC}_d(n, \mathrm{poly}(n))$**, wiring directly into our already-proved `RhoFloor.WilliamsAlgorithmicFloor.williams_algorithmic_lower_bound_transfer` and `williams_singleton_not_natural`!
   * **Target #2 (Fastest Exact-Counting Win — ~200 LOC):** **Exact $O(n^3)$ Dickson Quadratic `#SAT` + Helper-Bounded Branching (`Theorem 6B-1A`) + Exact Walsh–Dickson `#SAT` for $\mathrm{ANY}_M \circ \mathcal{MC}_1(n, \infty)$ (`Theorem 6B-1C(2a)`) $\implies$ Unconditional $\mathbf{E}^{\mathbf{NP}} \not\subset \mathrm{ANY}_{0.32 n} \circ \mathcal{MC}_1(n, \infty)$** (full-degree, unlimited layer-1 `AND`s, zero analytic machinery!).
   * **Target #3 (Exact `MC` Counting Ceiling in `RangeAvoidanceDeepFloor` — ~80 LOC):** **Exact `MC` Universal Truth-Table Generator $G_{n, s}$ ($m_{\mathrm{gen}}(n, s) = s^2 + (2n+2)s + n + 1 < 2^n$)** + exact `deg_w = 2^{d+1} - 2` fan-out degree theorem + direct connection to Track 66 `DenseQuad` ($\dim S = \binom{n}{2} + n$) and Zeyong Li's $\mathbf{S}_2^{\mathbf{E}} \not\subset \mathrm{i.o.\text{-}}\mathcal{MC}(n, 2^{n/2} - n - 2)$!
