# Alien Hunter #9B — All-In on Wall I: Linear Undirected Network Coding & `Linear AFKL` $\implies \Omega(n \log n)$ Linear Circuits

> **Mandate:** Attack **Wall I** at maximum linear-algebraic leverage: restrict the Undirected Network Coding Conjecture (`Li–Li`) from arbitrary nonlinear random variables to **purely linear vector-space network codes** (`Linear Li–Li`), verify exact `Linear AFKL` compilation from **single fixed** linear maps $y = A x$ (Valiant's 50-year $\omega(n)$ challenge!), test **Kötter–Médard / Cauchy–Binet / Cancellation-Walk Reversal** ruthlessly on $2$-way, $k$-way, and cascaded collisions, and audit **Hilbert-space subspace-projection / spectral Laplacian** bounds on expanders.
>
> **Reproducibility:** Every `Linear AFKL` compilation ($\mathbb{F}_3$ $H_8..H_{64}$, $\mathbb{F}_{17}$ $F_8, F_{16}$, pure `XOR`-only $\mathbb{F}_2$ $\mathbb{F}_{2^d}$-DFT with Karatsuba hardwiring at $d = 3, 4, 5$), exact rational flow/cut & integer dual metric certificate ($B_2, C_5, K_{2,3}, K_{3,3}-e, K_{3,3}$, Petersen $3K_2$ / $5$-pair / $30$-non-edges, Heawood, Tutte–Coxeter 8-cage), Kötter–Médard $T = A(I-F)^{-1}B = I_k$ & Schur-complement $\det(M) = 1$, acyclic $K_{2,3}$ DAG separation, $k$-way Symmetric Entry + Exit Cancellation-Walk Reversal on $G_k^{\mathrm{mix}}$, exact cascaded overload $2(1 - (3/4)^L)$ on $G_{\mathrm{casc}, L}$, High-Girth Direct-Sum $L^{(r)}$ verification + `MUX` `0/16` boundary, Frobenius jump $k - 1$ on $B_k$, and $\ell_1$ vs. $\ell_2^2$ effective-resistance scaling on $6$-regular expanders ($n = 64..512$) is reproduced deterministically by [probe_alien9b.py](probe_alien9b.py) pinned to CPU Core 4 (`taskset -c 4 python3 -W error -B probe_alien9b.py`, `0.48s`, exit `0`, zero warnings, `0 / 23` unused top-level `def`s). Complete rigorous proofs are in [LINEAR_CODING_PROOFS_9B.md](LINEAR_CODING_PROOFS_9B.md). Zero `.lean` files were touched.

---

## Executive Debrief for Paul: Five Sharp Findings & One Brand-New Linear Theorem

1. **`Linear AFKL` Is Even Sharper Than Expected — Valiant's 50-Year $\omega(n)$ Challenge Reduces to *ACYCLIC SCALAR* ($R = 1$) `Linear Li–Li` (`Theorem 9B-1A`)!**
   * **Trap Avoided:** A single fixed permutation (fixed shift or matrix transpose) has a **$0$-gate** non-uniform linear circuit! To hit Valiant (1977) for a **SINGLE FIXED** explicit matrix $y = A x$ (zero control inputs!), we glue **two copies** of any circuit $C$ for $A$ via a diagonal middle layer that realizes a transitive shift family on ONE fixed DAG:
     * **Odd Characteristic ($\mathbb{F}_3$-Walsh–Hadamard $H_n$ & $\mathbb{F}_{17}$-DFT $F_n$):** $n^{-1} H_n D_a H_n = P_{\oplus a}$ and $n^{-1} \tilde{F}_n D_k F_n = P_k$ compile directly into a $\Delta \le 4$ DAG of $|E_G| \le 8S + 5n$ unit edges (`0` errors across all $n$ shifts for $H_8..H_{64}$ and $F_8, F_{16}$), giving $S_{\mathrm{lin}} = \Omega\!\left(\frac{n \log n}{\alpha(n)}\right)$!
     * **Strictly Over $\mathbb{F}_2$ (`XOR`-Only Circuits!):** Using the single fixed $N \times N$ binary matrix $M_{\mathrm{DFT}}$ of the $\mathbb{F}_{2^d}$-DFT ($n = 2^d - 1 \equiv 1 \pmod 2 \implies n^{-1} = 1$, $N = n d$), two copies glued via (a) unexpanded degree-$2d$ middle vertices (`0` extra gadget edges!) give $S_{\oplus} = \Omega\!\left(\frac{N \log N}{\alpha(N) \log\log N}\right)$, OR (b) fixed-topology Karatsuba-hardwired `XOR`-only middle gadgets ($O(d^{1.585})$ gates/block, $\Delta \le 4$ everywhere!) give **full $S_{\oplus} = \Omega\!\left(\frac{N \log N}{\alpha(N)}\right)$** (`0` errors verified across all shifts at $d = 3, 4, 5$; $N = 21, 60, 155$ bits)!
   * **Crucial Strategic Corollary:** We do **NOT** need interactive multi-round codes, nonlinear codes, or even vector block length $R > 1$! **Proving `Acyclic Scalar Linear Li–Li` ($R = 1$ on DAGs) up to $o(\log n)$ ALREADY solves Valiant (1977)!**

2. **Exact Graph-Class Thresholds — Hu's $k = 2$ Fails Immediately at $k = 3$ (`3K_2`) on Petersen (`Theorem 9B-1B`)!**
   * `flow = cut` (Shannon proves `Li–Li` with gap $1$) holds for $k \le 2$ (Hu), $1$-face planar graphs (Okamura–Seymour: $C_5, C_6$), and demand graphs $H \subseteq K_4, C_5$, or two stars.
   * **Sharp Thresholds:** $K_{2,3}$ (`flow = 3/4 < 1 = cut`) is ALREADY both **series-parallel** and **planar**; and unit-capacity **Petersen ($10$v, $15$e)** ALREADY breaks `flow = cut` at **$k = 3$ disjoint pairs (`3K_2`)**: `flow = 13/8 < 5/3 = cut` (`gap = 40/39`), and at $5$ pairs: `flow = 11/10 < 6/5 = cut` (`gap = 12/11`), both certified by exact integer dual metrics!
   * On the **$30$-vertex Tutte–Coxeter 8-cage** ($45$ edges, girth $8$, $120$ intra-part distance-$4$ pairs), exact integer Laplacian eigenvalues ($\lambda_2(L_G) = 1$, $\lambda_{\max}(L_H) = 10$, exact $\operatorname{span}(\mathbf{1}_A, \mathbf{1}_B)$-invariance) certify in 3 lines $\lambda_{\mathrm{flow}} = \frac{3}{32} < \frac{1}{10} \le \lambda_{\mathrm{cut}} \le \frac{5}{36}$!

3. **Kötter–Médard Algebra & Cancellation-Walk Reversal: Exact Victory on Isolated $k$-Way Mixers vs. Exact Geometric Overload on Cascades (`Theorems 9B-2A & 9B-2B`)!**
   * **Algebraic Cut Theorem:** Schur complement $\det(M) = \det(T) = 1$ expands on any DAG as a signed sum of **edge-disjoint twisted path tuples** $s_i \leadsto t_{\sigma(i)}$ (`B_2`: `0` identity terms, `3` twisted terms summing to $+1$). Principal minors $\det(T_{J,J}) = 1$ recover the **full undirected cut bound without Shannon entropy**, while the **acyclic $K_{2,3}$ DAG** proves that all $32/32$ directed cuts AND $|\det(T)| = 1$ can hold simultaneously even when $T = I_4$ is algebraically impossible over every field!
   * **Cancellation-Walk Reversal — Where It Wins:** Exit-only reversal fails even on $B_2$ (`load(b, t1) = 3/2 > 1`), **BUT** our **Symmetric Entry + Exit Detour Formula** ($\frac{1}{k}$ direct, $\frac{1}{2k}$ exit detour, $\frac{1}{2k}$ entry detour) proves exact undirected flow $= 1$ on **EVERY isolated $k$-way collision bridge** — including the compressed $(k-1)$-to-$1$ linear mixer family $G_k^{\mathrm{mix}}$ ($k = 2, 3, 4, 8$: bridge $= 1$, mixer $= \frac{k-1}{k} < 1$, bypass $= \frac{1}{k}$)!
   * **Cancellation-Walk Reversal — EXACT Algebraic Obstruction (`G_{casc, L}`):** On our explicit $(L+1)$-commodity cascaded scalar $\mathbb{F}_2$-linear DAG $G_{\mathrm{casc}, L}$ ($T = I_{L+1}$, where Bridge $r$ feeds directly into Bridge $r+1$ and shares cancellation mixer $(c_2, t_2)$), sequential local Entry + Exit reversal (even with full backtrack cancellation!) puts the **exact geometric overload**
     $$\mathrm{load}_{\mathrm{loc}}^{(L)}(c_2, t_2) \;=\; 2\!\left(1 - \left(\frac{3}{4}\right)^L\right) \;=\; \frac{1}{2},\; \frac{7}{8},\; \mathbf{\frac{37}{32} > 1},\; \frac{175}{128},\; \dots \;\longrightarrow\; 2$$
     on $(c_2, t_2)$ for EVERY $L \ge 3$ — even though true global undirected flow $= 1$ (via a non-local zigzag routing putting load `0` on $(c_2, t_2)$!). Worse still, inside `Linear AFKL` ($H_n$), every middle edge carries **all $n$ commodities** (`supp = [1, 2, 4, ..., n]`) with **zero** unmixed cancellation walks: interference cancels globally via $H_n^{-1}$.

4. **BRAND-NEW THEOREM — High-Girth Direct-Sum Linear Coding Theorem (`Theorem 9B-2C`):**
   * On **ANY** bipartite capacitated graph $G = (A \cup B, E, c)$ of **girth $g \ge 2d$** ($d \ge 2$) and ANY $k$ distance-$d$ demands (arbitrary mixed $A$/$B$ orientations, bidirectional edges, ANY field $\mathbb{F}$, ANY block length $R \ge 1$), EVERY **$d$-round linear network code** satisfies
     $$R \;\le\; \frac{\sum_{e \in E} c(e)}{d \cdot k}!!$$
   * **Immediate Breakthrough Corollaries:**
     * **Heawood ($g = 6, d = 3, 28$ dist-$3$ pairs):** Proves exact `Linear Li–Li` **$R \le \frac{1}{4} = \lambda_{\mathrm{flow}} < \frac{1}{3} = \lambda_{\mathrm{cut}}$** at $T = 3$ rounds — strictly beating BOTH sparsest cut (`1/3`) AND #8B's directional Shannon bound (`3/8`)!
     * **Tutte–Coxeter 8-Cage ($g = 8, d = 4, 120$ dist-$4$ pairs):** Proves exact `Linear Li–Li` **$R \le \frac{3}{32} = \lambda_{\mathrm{flow}} < \frac{1}{10} \le \lambda_{\mathrm{cut}}$** at $T = 4$ rounds!
     * **High-Girth Bipartite Ramanujan Expanders ($g = \Omega(\log n)$, $d = \lfloor g/2 \rfloor$):** Beats the sparsest-cut bound by an **$\Omega(\log n)$ factor** at shortest-path latency $T = d$!
   * **Exact Boundaries:** Breaks at $T \ge d + 1$ (girth-$2d$ wraparound destroys $L^{(d+1)}$ disjointness — verified on all four graphs!) AND **fails for nonlinear codes even at $T = 3$** (`MUX(X_a; X_{u_1}, X_{u_2})` admits **`0/16`** $1$-bit independent splits vs. **`8/8`** for linear maps — proving the theorem genuinely exploits linear additive splitting!).

5. **Hilbert-Space Subspace Projections Are Provably $\Theta(\log n)$-Blind on Expanders (`Theorems 9B-3A & 9B-3B`):**
   * On unbounded-degree $B_k$, $\|P_{W_a} - P_{W_b}\|_F^2 = k - 1$ explodes linearly across a single $1$-bit bridge!
   * On bounded-degree $\Delta$ linear codes ($H_8, H_{16}$), $\dim(W_v) \le \Delta + 1$ caps $\|P_{W_u} - P_{W_v}\|_F^2 \le 2(\Delta + 1) = O(1)$ globally (zero $\log n$ Poincaré leverage!).
   * **Fundamental $\ell_2^2$ vs. $\ell_1$ Wall:** On $d$-regular expanders, multicommodity-flow distance ($\ell_1$) grows as $\bar{d} = \Theta(\log n)$, whereas effective resistance ($\ell_2^2$ Hilbert-space Dirichlet energy) converges to the exact tree constant $\frac{2(d-1)}{d(d-2)} = \frac{5}{12} \approx 0.4167$ (`0.3982 → 0.4145` across $n = 64 \to 512$, giving a growing `6.21x → 9.09x` blindness gap!).

---

## Probe 1 Tables — `Linear AFKL` Compilations & Exact Graph-Class Map

### 1A. `Linear AFKL` Verification (`Sections 1A–1B`: Single Fixed Linear Maps $\to$ Acyclic Scalar Linear Codes)

| Fixed Linear Map $y = A x$ | Field & Gate Basis | Glued DAG $\|E_G\|$ ($\Delta \le 4$) | Shifts Verified (`0`-err) | Support Profile $\max_e |\mathrm{supp}|$ | Exact Moore LB on $\|E_G\|$ | Conditional Circuit LB |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| Walsh–Hadamard $H_8$ | $\mathbb{F}_3$ linear | `104` | `8 / 8` ($P_{\oplus a}$) | `[1, 2, 4, 8]` | `10` | $\Omega(n \log n / \alpha)$ |
| Walsh–Hadamard $H_{16}$ | $\mathbb{F}_3$ linear | `272` | `16 / 16` ($P_{\oplus a}$) | `[1, 2, 4, 8, 16]` | `26` | $\Omega(n \log n / \alpha)$ |
| Walsh–Hadamard $H_{32}$ | $\mathbb{F}_3$ linear | `672` | `32 / 32` ($P_{\oplus a}$) | `[1, 2, 4, 8, 16, 32]` | `73` | $\Omega(n \log n / \alpha)$ |
| Walsh–Hadamard $H_{64}$ | $\mathbb{F}_3$ linear | `1,600` | `64 / 64` ($P_{\oplus a}$) | `[1, 2, 4, 8, 16, 32, 64]` | `180` | $\Omega(n \log n / \alpha)$ |
| DFT $F_8, F_{16}$ | $\mathbb{F}_{17}$ linear | $\le 8S + 5n$ | `8/8`, `16/16` ($P_k$) | full (`8`, `16`) | `10`, `26` | $\Omega(n \log n / \alpha)$ |
| **$\mathbb{F}_{2^d}$-DFT ($d=3,4,5$)** | **$\mathbb{F}_2$ `XOR`-only!** | Karat. `28/38/84`/blk | **`7/7, 15/15, 31/31`** | full (`21, 60, 155`) | `24, 96, 350` | **$\Omega(N \log N / \alpha)$** *(d≥500: Karat/Moore<1)* |

### 1B. Exact Linear Coding vs. Flow vs. Cut Across Graph Classes (`Sections 1C & 2C`)

| Graph & Demands | $\|V\|, \|E\|$ | Exact Flow $\lambda_{\mathrm{flow}}$ | Exact Cut $\lambda_{\mathrm{cut}}$ | Flow–Cut Gap | Linear Coding Status (`probe_alien9b.py`) |
| :--- | :---: | :---: | :---: | :---: | :--- |
| Undirected Butterfly $B_2$ ($2$ pairs) | `6, 7` | `1` | `1` | `1` | **PROVED (`= 1`)** — Hu $k = 2$ + Entry+Exit Reversal |
| $C_5$ (`5` outer-face pairs) | `5, 5` | `1/2` | `1/2` | `1` | **PROVED (`= 1/2`)** — Okamura–Seymour $1$-face |
| **$K_{2,3}$ (`4` intra-part, SP & planar)** | `5, 6` | **`3/4`** | **`1`** | **`4/3`** | **PROVED (`= 3/4`)** — Direct-Sum ($d=2$) & Dir-Shannon |
| $K_{3,3} - e$ (`6` intra-part) | `6, 8` | `2/3` | `3/4` | `9/8` | **PROVED (`= 2/3`)** — Direct-Sum ($d=2$) & Dir-Shannon |
| $K_{3,3}$ (`6` intra-part) | `6, 9` | `3/4` | `1` | `4/3` | **PROVED (`= 3/4`)** — Direct-Sum ($d=2$) & Dir-Shannon |
| Petersen (`30` non-edges) | `10, 15` | `1/4` | `1/4` | `1` | **PROVED (`= 1/4`)** — Moore dist-$2$ = $C_5$ cut |
| **Petersen (`3K_2`: `[(2,5),(1,3),(7,8)]`)** | `10, 15` | **`13/8`** | **`5/3`** | **`40/39`** | **OPEN (`flow < cut` at $k = 3$!)** — int dual `13/8` OK |
| **Petersen (`5`-pair)** | `10, 15` | **`11/10`** | **`6/5`** | **`12/11`** | **OPEN** — $0/1$ int dual `11/10` OK |
| **Heawood (`28` dist-$3$ pairs, $g=6$)** | `14, 21` | **`1/4`** | **`1/3`** | **`4/3`** | **PROVED at $T=3$ (`= 1/4 < 1/3`, Thm 9B-2C!); OPEN $T \ge 5$** |
| **Tutte–Coxeter (`120` dist-$4$, $g=8$)** | `30, 45` | **`3/32`** | **`≥ 1/10`** *(≤5/36)* | **`≥ 16/15`** | **PROVED at $T=4$ (`= 3/32 < 1/10`, Thm 9B-2C!); OPEN $T \ge 6$** |

---

## Probe 2 Tables — Cancellation-Walk Reversal, Cascaded Overload, & High-Girth Direct-Sum

### 2A. Isolated $k$-Way Mixers $G_k^{\mathrm{mix}}$ vs. Cascaded $L$-Bridge Family $G_{\mathrm{casc}, L}$ (`Section 2B`)

| Network Family | $k$, $\|E\|$ | $T = I_k$ ($\mathbb{F}_2$) | Directed Flow | Local Entry + Exit Reversal Max Load | Global Undir. Flow | Verdict |
| :--- | :---: | :---: | :---: | :---: | :---: | :--- |
| $B_2$ (exit-only reversal!) | `2, 7` | Yes | `1/2` | **`3/2 = 1.5000` on `(b, t1)`** | `1` | Exit-only FAILS! |
| $G_2^{\mathrm{mix}} / G_3^{\mathrm{mix}} / G_4^{\mathrm{mix}} / G_8^{\mathrm{mix}}$ | `2..8`, `9..81` | Yes | `1/k` | **`1` EXACT** (mixer $= \frac{k-1}{k}$, bypass $= \frac{1}{k}$) | `≥ 1` | **PROVED (`Thm 9B-2B(1)`)** |
| $G_{\mathrm{casc}, 1}$ / $G_{\mathrm{casc}, 2}$ | `2/3`, `8/14` | Yes | `1/2` | `1/2` (`0.500`) / `7/8` (`0.875`) on `(c2, t2)` | `1` (`c2,t2=0`) | Survives $L \le 2$ |
| **$G_{\mathrm{casc}, 3}$** | `4, 20` | Yes | `1/2` | **`37/32 = 1.1562 > 1` on `(c2, t2)`!** | `1` (`c2,t2=0`) | **LOCAL OVERLOAD!** |
| **$G_{\mathrm{casc}, 4} / G_{\mathrm{casc}, 5} / G_{\mathrm{casc}, 6} / G_{\mathrm{casc}, 8}$** | `5..9`, `26..50` | Yes | `1/2` | **`175/128 → 781/512 → 3367/2048 → 58975/32768`** | `1` (`c2,t2=0`) | **EXACT $2(1 - (3/4)^L) \to 2$!** |

---

## Probe 3 Table — Hilbert-Space Subspace Projections & $\ell_2^2$ vs. $\ell_1$ Spectral Blindness (`Section 3`)

| Benchmark Graph / Linear Code | Avg. Shortest Path $\bar{d}$ ($\ell_1$) | Avg. Eff. Resistance $\bar{R}_{\mathrm{eff}}$ ($\ell_2^2$) | Ratio $\bar{d} / \bar{R}_{\mathrm{eff}}$ | Spectral / Projection Diagnosis |
| :--- | :---: | :---: | :---: | :--- |
| Butterfly $B_2 / B_4 / B_8 / B_{16}$ | — | — | — | **Single-edge jump $\|P_{W_a} - P_{W_b}\|_F^2 = k - 1$ (`1, 3, 7, 15`)!** |
| Bounded-deg $H_8 / H_{16}$ ($\Delta \le 4$) | — | — | — | `max_dim = 2`, `max_edge_jump = 2.00`, `avg_pair = 2.82 / 3.24` (**$O(1)$ cap!**) |
| $K_{3,3}$ (`6v`) / Heawood (`14v`) / Tutte–Coxeter (`30v`) | `1.40 / 2.08 / 2.86` | `0.600 / 0.817 / 0.986` | `2.33x / 2.54x / 2.90x` | $\lambda_2(L) = 3.00 / 1.59 / 1.00$ |
| **6-Reg Expander (`n = 64`)** | `2.4717` | `0.3982` | **`6.21x`** | $\bar{R}_{\mathrm{eff}}$ already near $6$-reg tree limit $\frac{5}{12} = 0.4167$! |
| **6-Reg Expander (`n = 128`)** | `2.8975` | `0.4068` | **`7.12x`** | $\lambda_2(L) = 1.7322$ |
| **6-Reg Expander (`n = 256`)** | `3.3294` | `0.4116` | **`8.09x`** | $\lambda_2(L) = 1.6326$ |
| **6-Reg Expander (`n = 512`)** | `3.7680` | `0.4145` | **`9.09x`** | **$\ell_2^2$ converges to `5/12`; $\ell_1 / \ell_2^2 = \Theta(\log n)$ blindness!** |

---

## Brutally Honest Strategic Verdict on Wall I (`Linear Li–Li`)

1. **WHY RESTRICTING TO LINEAR CODES STILL DOES NOT MAKE WALL I EASY — AND EXACTLY WHERE THE REAL WALL NOW SITS:**
   * **Good News:** Linear algebra genuinely unlocks **strictly stronger theorems** than Shannon entropy! Our **High-Girth Direct-Sum Linear Coding Theorem (`Theorem 9B-2C`)** breaks past BOTH sparsest cut AND directional Shannon on **Heawood** (`1/4 < 1/3 < 3/8`), **Tutte–Coxeter** (`3/32 < 1/10`), and **high-girth Ramanujan expanders** ($\Omega(\log n)$ beat over sparsest cut at $T = \lfloor g/2 \rfloor$!) — using linear additive splitting (`8/8`), which provably fails for nonlinear `MUX` codes (`0/16`).
   * **Hard Truth #1 (The Two Obstructions Blocking Valiant 1977):** `Linear AFKL` (`Theorem 9B-1A`) proves that **EVEN SCALAR ($R = 1$) ACYCLIC `Linear Li–Li`** up to $o(\log n)$ solves Valiant's 50-year $\omega(n)$ linear circuit challenge (over both $\mathbb{F}_3$ and `XOR`-only $\mathbb{F}_2$!). Consequently, ALL naive linear-algebraic attacks hit sharp walls:
     1. **Determinant / Cauchy–Binet ($\det(T) = 1$)** only sees the cut condition (`Theorem 9B-2A`: passes on the acyclic $K_{2,3}$ DAG where $T = I_4$ is impossible).
     2. **Local Cancellation-Walk Reversal** works cleanly on arbitrary isolated $k$-way mixers $G_k^{\mathrm{mix}}$, **but** breaks at depth $L = 3$ on cascades ($G_{\mathrm{casc}, L}$ hits exact overload $2(1 - (3/4)^L) \to 2$) and has zero unmixed walks to reverse in global-inversion codes like $H_n$ (`max|supp| = n`).
     3. **Hilbert-Space Projections & Spectral Laplacians** are $\Theta(\log n)$-blind on expanders (`Theorem 9B-3B`: $\ell_2^2$ effective resistance converges to $\frac{5}{12}$ while $\ell_1$ flow distance grows as $\Theta(\log n)$).
     4. **Direct-Sum Frontier Projection (`Theorem 9B-2C`)** breaks the moment latency exceeds half the girth ($T > \lfloor g/2 \rfloor$, verified at $r = d + 1$ on all four graphs!), whereas a circuit DAG $G_C$ has depth $\ge \Omega(\log n)$ and can have girth $4$!
   * **What a Genuine Breakthrough on Wall I MUST Look Like:** It must combine **global non-local linear-rank / Ingleton / matroidal accounting** (handling $T > g/2$ wraparound and global matrix cancellation across $\Omega(\log n)$ cascaded layers) with an **$\ell_1$-type (non-quadratic!) metric/potential** that accumulates $\Omega(1)$ per shell across $\Theta(\log n)$ shells on expanders!

2. **THREE CRISP, UNCONDITIONAL, ZERO-SORRY-READY LEAN 4 FORMALIZATION CANDIDATES FROM #9B:**
   * **Target #1 (~130 LOC — Brand-New Linear Coding Theorem!):** **High-Girth Direct-Sum Linear Coding Theorem (`Theorem 9B-2C`)** over any field $\mathbb{F}$ (`Module.finrank` + coordinate projections $\mathrm{proj}_{L^{(r)}}$!), yielding the first machine-checked proof of exact `Linear Li–Li` on **Heawood** ($R \le 1/4 < 1/3$ at $T = 3$) and **Tutte–Coxeter** ($R \le 3/32 < 1/10$ at $T = 4$)!
   * **Target #2 (~100 LOC — Pure Linear Algebra + Combinatorics!):** **`Linear AFKL` Reduction (`Theorem 9B-1A`)**: exact $H_n D_a H_n = n P_{\oplus a}$ over $\mathbb{F}_3$ (and $F_n^{-1} D_k F_n = P_k$) glued into $\Delta \le 4$ DAGs $\implies$ `Acyclic Scalar Linear Li–Li` up to $o(\log n)$ solves Valiant's 1977 linear circuit challenge!
   * **Target #3 (~110 LOC — Exact Rational Arithmetic!):** **Kötter–Médard Pure Algebraic Cut Theorem (`Theorem 9B-2A`) + $k$-Way Symmetric Entry + Exit Reversal on $G_k^{\mathrm{mix}}$ + Cascaded Overload $2(1 - (3/4)^L)$ on $G_{\mathrm{casc}, L}$ (`Theorem 9B-2B`) + Petersen `3K_2` Exact Dual Certificate (`13/8 < 5/3`) + Tutte–Coxeter 3-Line Spectral Cut (`3/32 < 1/10`)!**
