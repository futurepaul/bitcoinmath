# Wave 32D / Sketch 37 — Complete Verbatim Results, Exact Witnesses & Lean 4 Blueprint

> **Executive Summary & Brutal-Honesty Scorecard:** [`37-eps-homotopy-vp-to-ppoly.md`](37-eps-homotopy-vp-to-ppoly.md)
> **Self-Contained Scripts, Pure-Stdlib Zero-Float Verifier & Data (`93.9 KB`):** [`colab-eps-homotopy/`](colab-eps-homotopy/)
> **Execution Telemetry:** Single dedicated Google Colab T4 session `w32d-spa-homotopy` (`Exp 1: 3.69s`, `Exp 2: 17.82s`, `Exp 3: 7.18s`; total Colab runtime `28.69s`, cleanly terminated and confirmed absent via `colab sessions`; ZERO local heavy CPU; ZERO edits outside Sketch 37 deliverables).
> **Independent Zero-Float Verification:** `python3 sketches/colab-eps-homotopy/verify_exact_witnesses.py` — **`7 / 7` checks PASS in `0.07s`** (`46/46` SAT witnesses + all SNF spectra + all 4 Kodaira–Spencer primes; ZERO floats, ZERO NumPy).

---

## 0. Exact Algebraic Conventions

Let $R_\varepsilon := \mathbb{F}_2[\varepsilon, x_1, \dots, x_n] / \langle x_i^2 - \varepsilon x_i \rangle$ and $R_k := R_\varepsilon / \langle \varepsilon^k \rangle$.
- **Exact Canonical Reduction:** Every monomial $x^\alpha$ with support $S = \operatorname{supp}(\alpha)$ reduces uniquely to
  $$x^\alpha \;=\; \varepsilon^{|\alpha| - |S|} \, x^S \;\in\; R_\varepsilon, \qquad x^S \cdot x^T \;=\; \varepsilon^{|S \cap T|} \, x^{S \cup T}.$$
- **Weight Grading:** Assigning $\operatorname{wt}(x_i) = 1$ and $\operatorname{wt}(\varepsilon) = 1$ makes $\langle x_i^2 - \varepsilon x_i \rangle$ a **homogeneous ideal**, so every circuit of formal degree $D$ has every term $\varepsilon^j x^S$ obeying $j + |S| \le D$ (and $j \ge 1 \implies |S| \ge 1$).
- **Three-Way PID Factorization of $\mathbb{F}_2[\varepsilon]$-SNF Invariant Factors:**
  Since $\mathbb{F}_2[\varepsilon]$ is a PID, any monomial-basis cut matrix $M_C(\varepsilon)$ across $[n] = X \sqcup Y$ has unique monic Smith Normal Form invariant factors $d_1(\varepsilon) \mid d_2(\varepsilon) \mid \cdots \mid d_r(\varepsilon)$, each factoring canonically as:
  $$d_i(\varepsilon) \;=\; \varepsilon^{a_i} \, (1 + \varepsilon)^{b_i} \, u_i(\varepsilon), \qquad u_i(0) = u_i(1) = 1.$$
  - $\operatorname{rk}_{\mathbb{F}_2(\varepsilon)}(M_C) = r$ (generic homotopy rank),
  - $\operatorname{rk}_{\mathbb{F}_2}(M_C(0)) = \#\{a_i = 0\}$, $\mathrm{tor}_\varepsilon = r - \operatorname{rk}(M_C(0)) = \#\{a_i \ge 1\}$,
  - $\operatorname{rk}_{\mathbb{F}_2}(M_C(1)) = \#\{b_i = 0\}$, $\mathrm{tor}_{1+\varepsilon} = r - \operatorname{rk}(M_C(1)) = \#\{b_i \ge 1\}$,
  - Over $R_k = R_\varepsilon / \langle \varepsilon^k \rangle$, the exact non-vanishing SNF rank is $\operatorname{rk}_{R_k}(M_C) = \#\{i : a_i < k\}$, saturating full rank $r$ at exact melt order $k^* = a_{\max} + 1$.
  - $u_i(\varepsilon) \ne 1$ denotes **phantom extension-field torsion** (factors vanishing only over $\mathbb{F}_{2^m}$ for $m \ge 2$, e.g. $1 + \varepsilon + \varepsilon^2$ over $\mathbb{F}_4$).

---

## 1. Experiment 1 — Exact $\varepsilon$-Homotopy Engine (`exp1_eps_homotopy_engine.py`, `3.69s`)

### 1.1 Part 1A — OpenAI's $Z_{C_4, 2}$ (`16` vars, `4` slots of `4`, `d = 4`)

**Verified Closed-Form Entrywise Formulas (`256/256` exact):**
- Sketch 21's 7-AND Boolean circuit $F_{\mathrm{bool}}(X; \varepsilon) = \bigl(\prod_{v=0}^3 S_v\bigr)\bigl(\prod_{(u,v) \in E(C_4)} (1 + r_u + \ell_v)\bigr)$ (`14,720` monomials in $R_\varepsilon$, `8,400` in Boolean ANF):
  $$A_4\bigl(F_{\mathrm{bool}}(X; \varepsilon)\bigr)_{i_0, i_1, i_2, i_3} \;=\; (1 + \varepsilon)^{w(i_0, i_1, i_2, i_3)} \;\in\; \mathbb{F}_2[\varepsilon],$$
  where $w(i_0,i_1,i_2,i_3) \in \{0,1,2,3,4\}$ is the number of violated edges of $C_4$.
- Hadamard circuit $g_{\mathrm{horiz}} \cdot h_{\mathrm{vert}}(X; \varepsilon)$ (`11` ANDs, `2,768` monomials): $A_4(g_{\mathrm{horiz}} \cdot h_{\mathrm{vert}}) = \varepsilon^4 \cdot A(Z_{C_4, 2})$.
- Degree-$5$ overshoot $C_{d+1}(X; \varepsilon) = \sum_e X_{0,i_0}^2 X_{1,i_1} X_{2,i_2} X_{3,i_3}$: $C_{d+1}(X; \varepsilon) = \varepsilon \cdot Z_{C_4, 2}$.

| Circuit (`n_AND`) | $\deg_\varepsilon$ | $\mathrm{wt}_{\max}$ | Total Mons ($R_\varepsilon$ / Bool) | Cut | Slice | `rk0 → rk(ε) → rk1` | $\mathrm{tor}_\varepsilon$ | $\mathrm{tor}_{1+\varepsilon}$ | $a$-Spectrum (`a_hist`) | Melt $k^*$ | Cumulative Layer $\mathbb{F}_2$-Rank (`k=1..5`) |
|---|---:|---:|---|---|---|---:|---:|---:|---|---:|---|
| `Z_C4_formal` (`20`) | 0 | 4 | `16 / 16` | `Adj` | $A_4$ / FULL | `4 → 4 → 4` | 0 | 0 | `{0: 4}` | **1** | `[4]` |
| `Z_C4_formal` (`20`) | 0 | 4 | `16 / 16` | `Diag` | $A_4$ / FULL | `16 → 16 → 16` | 0 | 0 | `{0: 16}` | **1** | `[16]` |
| `Z_C4_deg5_overshoot` (`21`) | 1 | 5 | `16 / 16` | `Adj` | $A_4$ / FULL | `0 → 4 → 4` | 4 | 0 | `{1: 4}` | **2** | `[0, 4]` |
| `Z_C4_deg5_overshoot` (`21`) | 1 | 5 | `16 / 16` | `Diag` | $A_4$ / FULL | `0 → 16 → 16` | 16 | 0 | `{1: 16}` | **2** | `[0, 16]` |
| `Z_C4_Hadamard_gh` (`11`) | 4 | 8 | `2768 / 2768` | `Adj` | $A_4$ | `0 → 4 → 4` | 4 | 0 | `{4: 4}` | **5** | `[0, 0, 0, 0, 4]` |
| `Z_C4_Hadamard_gh` (`11`) | 4 | 8 | `2768 / 2768` | `Adj` | FULL | `2 → 4 → 4` | 2 | 0 | `{0: 2, 1: 2}` | **2** | — |
| `Z_C4_Hadamard_gh` (`11`) | 4 | 8 | `2768 / 2768` | `Diag` | $A_4$ | `0 → 16 → 16` | 16 | 0 | `{4: 16}` | **5** | `[0, 0, 0, 0, 16]` |
| `Z_C4_Hadamard_gh` (`11`) | 4 | 8 | `2768 / 2768` | `Diag` | FULL (`100×100`) | `2 → 16 → 16` | 14 | 0 | `{0: 2, 1: 12, 2: 2}` | **3** | — |
| **`Z_C4_Fbool_7AND` (`7`)** | **4** | **8** | **`14720 / 8400`** | `Adj` | **$A_4$** | **`1 → 4 → 4`** | **3** | **0** | **`{0: 1, 2: 2, 4: 1}`** | **5** | `[1, 2, 5, 8, 4]` |
| **`Z_C4_Fbool_7AND` (`7`)** | **4** | **8** | **`14720 / 8400`** | `Adj` | FULL | `4 → 4 → 4` | 0 | 0 | `{0: 4}` | **1** | — |
| **`Z_C4_Fbool_7AND` (`7`)** | **4** | **8** | **`14720 / 8400`** | `Diag` | **$A_4$** | **`1 → 16 → 16`** | **15** | **0** | **`{0: 1, 2: 4, 4: 6, 6: 4, 8: 1}`** | **9** | `[1, 2, 6, 8, 16]` |
| **`Z_C4_Fbool_7AND` (`7`)** | **4** | **8** | **`14720 / 8400`** | `Diag` | FULL (`196×196`) | **`16 → 16 → 16`** | **0** | **0** | **`{0: 16}`** | **1** | — |

**Order-by-Order $R_k = R_\varepsilon / \langle \varepsilon^k \rangle$ Ring-Module Rank Ladder on $A_4(F_{\mathrm{bool}})$ (`Diag_{0,2}|{1,3}`):**
- `k=1: 1 | k=2: 1 | k=3: 5 | k=4: 5 | k=5: 11 | k=6: 11 | k=7: 15 | k=8: 15 | k=9: 16`.
- **Kronecker Generator Check:** $K(\varepsilon) = \begin{pmatrix} 1 & 1+\varepsilon \\ 1+\varepsilon & 1 \end{pmatrix}$ has exact $\mathrm{SNF}_{\mathbb{F}_2[\varepsilon]}(K) = \operatorname{diag}(1, \varepsilon^2)$, yielding the exact $c \cdot b$-fold Pascal-binomial spectrum $\varepsilon^{2w}$ (mult $\binom{cb}{w}$) on ANY graph state sum $Z_{G, 2^b}$ across a cut of $c$ edges!

---

### 1.2 Part 1B — Wave 30C's $n = 9$ $3 \times 3$ Quartic Lock $f_9^{\mathrm{lock}}$ & `raw_prod`

| Circuit | `m` | $D_{\text{ind}}$ | $\deg_\varepsilon$ | Exact Newton Polygon (`eps^j: (count, {x_deg: cnt})`) | Top $\varepsilon$-Layer Monomials | `RowSplit_4\|5` SNF | `Checker_5\|4` SNF |
|---|---:|---:|---:|---|---|---|---|
| `f9_lock_m3_Dind4` | 3 | 4 | **3** | `0:(127,{2:8,3:38,4:81})`, `1:(51,{1:1,2:8,3:42})`, `2:(10,{2:10})`, **`3:(1,{1:1})`** | **`[x11]`** (`eps^3 * x11`) | `16→16→16` (`1×16`) | `12→12→12` (`1×12`) |
| `f9_lock_m4_Dind3` | 4 | 3 | **2** | `0:(130,{3:49,4:81})`, `1:(49,{2:12,3:37})`, `2:(6,{2:6})` | `x02*x10, x00*x12, x02*x20, x12*x20, x00*x22, x10*x22` | `16→16→16` (`1×16`) | `12→12→12` (`1×12`) |
| `f9_lock_m5_Dind2` | 5 | 2 | **2** | `0:(81,{4:81})`, `1:(36,{3:36})`, `2:(18,{2:18})` *(exact wt-4 homogeneous!)* | 18 degree-2 row×col overlap pairs | `16→16→16` (`1×16`) | **`8→12→12` (`tor_e=4`, `[1×8, e×4]`)** |
| `f9_lock_ANF_0ghost` | — | 1 | **0** | `0:(135,{2:18,3:36,4:81})` | — | `16→16→16` (`1×16`) | `12→12→12` (`1×12`) |
| `raw_prod_m3_Dind3` | 3 | 3 | **2** | `0:(156,{1:4,2:21,3:50,4:81})`, `1:(51,{1:3,2:20,3:28})`, `2:(5,{1:2,2:3})` | `x00, x01, x00*x02, x10*x12, x20*x22` | `16→16→16` (`1×16`) | `8→8→8` (`1×8`) |

- **All `9 / 9` canonical `(r_i, c_j)` 3-AND circuits** for $f_9^{\mathrm{lock}}$ independently verified to have exact $\deg_\varepsilon = 3$ with unique top term $\varepsilon^3 x_{ij}$. Combined with Sketch 31 Theorem 5 (all 1,728 Depth-2 and 48/48 Depth-3 3-AND circuits have $D_{\mathrm{ind}} \ge 4$, and for formal degree 4 the unique monomial of excess 3 on support $\{k\}$ is $x_k^4 = \varepsilon^3 x_k$), this seals exact $\min_{m=3} \deg_\varepsilon(C) = 3 > 2 = \min_{m=4} \deg_\varepsilon(C)$ on Depth-2 circuits!

---

### 1.3 Part 1C — Graph Circuits (`K_4`, `Prism_6`, `Octahedron_6`), `Mul_4` (`9`-AND), `Mul_5` (`13`-AND), & `IntMul_3`

| Benchmark / Circuit | `m` | $\deg_\varepsilon$ | `rk0 → rk(ε) → rk1` | $\mathrm{tor}_\varepsilon$ | $\mathrm{tor}_{1+\varepsilon}$ | $a_{\max}$ | $b_{\max}$ | Notable Non-Unit $\mathbb{F}_2[\varepsilon]$-SNF Factors |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| `K_4 ExistsPM` (sharedOR) | 5 | 0 | `7 → 7 → 7` | 0 | 0 | 0 | 0 | `[]` |
| `K_4 Exists2F / HC` (sharedOR) | 8 | 6 | `3 → 4 → 3` | 1 | 1 | 2 | 4 | `e^2 * (1+e)^4` |
| `Prism_6 ExistsPM` (sharedOR) | 11 | 3 | `8 → 10 → 9` | 2 | 1 | 1 | 1 | `e, e*(1+e)*u` |
| `Prism_6 ExistsHC_Maj3_7AND` | **7** | **3** | **`4 → 4 → 3`** | **0** | **1** | **0** | **1** | **`['(1+e)*(1+e+e^2)']`** (`= 1 + e^3` from `T_0 + T_0^2`!) |
| `Prism_6 ExistsHC_synML_8AND` | **8** | **0** | **`3 → 3 → 3`** | **0** | **0** | **0** | **0** | `[]` |
| `Prism_6 Exists2F_Maj3OR_10AND` | **10** | **5** | **`5 → 6 → 5`** | **1** | **1** | **4** | **1** | **`['e^4*(1+e)*(1+e+e^2)']`** |
| `Prism_6 Exists2F_synMLOR_11AND` | **11** | **4** | **`4 → 5 → 5`** | **1** | **0** | **4** | **0** | **`['e^4']`** |
| `Octahedron_6 ExistsPM` (sharedOR) | 23 | 12 | `27 → 35 → 29` | 8 | 6 | 3 | 3 | — |
| `Octahedron_6 Exists2F` (sharedOR) | 140 | 108 | `16 → 34 → 31` | 18 | 3 | 10 | 2 | — |
| `Octahedron_6 ExistsHC` (sharedOR) | 117 | 84 | `14 → 31 → 27` | 17 | 4 | 10 | 8 | — |
| `Mul_4` (`9`-AND Karatsuba bil / NB `c_3`) | 9 | `0 / 0` | `4 → 4 → 4` | 0 | 0 | 0 | 0 | `[]` *(NB linear ghost `(1+e)v` cancels across Karatsuba!)* |
| `Mul_5` (`13`-AND Montgomery bil / NB `c_4`) | 13 | `0 / 1` | `5 → 5 → 5` | 0 | 0 | 0 | 0 | `[]` *(pure linear `(1+e)v` ghost leaves rank-5 bilinear core untouched!)* |
| `IntMul_3` `bit_0..2` (`15`-AND) | 15 | `0, 0, 0` | `1, 2, 4` | 0 | 0 | 0 | 0 | `[]` |
| `IntMul_3` `bit_3` (`15`-AND) | 15 | 4 | `5 → 5 → 5` | 0 | 0 | 0 | 0 | `[]` |
| `IntMul_3` `bit_4` (`15`-AND) | 15 | **9** | **`3 → 5 → 5`** | **2** | **0** | **1** | **0** | **`['e', 'e*(1+e^4+e^6+e^8+e^10+e^12+e^16)']`** *(deg-16 phantom!)* |
| `IntMul_3` `bit_5` (MSB, `15`-AND) | 15 | **19** | **`1 → 3 → 3`** | **2** | **0** | **1** | **0** | **`['e', 'e']`** |

---

## 2. Experiment 2 — Triple Loophole Test, $\mathrm{SPD}_{k,\ell}(\varepsilon)$, & Circuit Caps (`exp2_f2eps_snf_torsion_and_caps.py`, `17.82s`)

### 2.1 Part 2A — Triple Loophole Test on Canonical Inclusion–Exclusion $F_W^{\mathrm{IE}}(x; \varepsilon) = 1 + \prod_{w \in W}(1 + x^w)$

| Graph | Function | `#W` | `rk0 → rk(ε) → rk1` | $\mathrm{tor}_\varepsilon$ | $\mathrm{tor}_{1+\varepsilon}$ | $a_{\max}$ | $b_{\max}$ | `#phU` | Paul's $\mathrm{tor}_2(\mathbb{Z})$ |
|---|---|---:|---|---:|---:|---:|---:|---:|---:|
| `K_4` | `ExistsPM` | 3 | `7 → 7 → 7` | 0 | 0 | 0 | 0 | 0 | 0 |
| `K_4` | `Exists2F / HC` | 3 | `3 → 4 → 3` | 1 | 1 | 2 | 4 | 0 | 1 |
| `K_4` | `Rand_Mono` (8s) | 3 | — | `0.12` | `0.00` | `0.8` | `0.0` | `0.0` | `0.00` |
| `Prism_6` | `ExistsPM` | 4 | `8 → 10 → 9` | **2** | 1 | 1 | 1 | 1 | 0 |
| `Prism_6` | `Exists2F` | 4 | `4 → 5 → 5` | 1 | 0 | 3 | 0 | 0 | 0 |
| `Prism_6` | `ExistsHC` | 3 | `3 → 4 → 3` | 1 | 1 | 3 | **2** | 1 | **1** |
| `Prism_6` | `Rand_Mono` (8s) | 3 | — | `0.38` | `0.12` | `1.4` | `0.2` | `0.1` | `0.00` |
| `K_{3,3}` | `ExistsPM` | 6 | `10 → 13 → 12` | **3** | 1 | 4 | 2 | 1 | 0 |
| `K_{3,3}` | `Exists2F / HC` | 6 | `5 → 7 → 7` | 2 | 0 | 4 | 0 | 0 | 0 |
| `K_{3,3}` | `Rand_Mono` (8s) | 6 | — | `0.62` | `0.00` | `2.9` | `0.0` | `0.0` | `0.00` |
| `G6_10e_2tri` | `ExistsPM` | 5 | `11 → 12 → 11` | 1 | 1 | 1 | 1 | 1 | 0 |
| `G6_10e_2tri` | `Exists2F` | 6 | `6 → 8 → 7` | 2 | 1 | 3 | 2 | 1 | 0 |
| `G6_10e_2tri` | `ExistsHC` | 5 | `5 → 7 → 5` | 2 | **2** | **4** | 2 | **2** | **1** |
| `G6_10e_2tri` | `Rand_Mono` (8s) | 5 | — | `1.12` | `0.12` | `3.5` | `0.2` | `0.1` | `0.00` |
| `Octahedron_6` | `ExistsPM` | 8 | `27 → 35 → 29` | 8 | **6** | 3 | 3 | **6** | 0 |
| `Octahedron_6` | `Exists2F` | 20 | `16 → 34 → 31` | **18** | 3 | 10 | 2 | 3 | 1 |
| `Octahedron_6` | `ExistsHC` | 16 | `14 → 31 → 27` | 17 | 4 | 10 | **8** | 4 | **3** |
| `Octahedron_6` | `Rand_Mono` (5s) | 16 | — | `10.60` | `0.60` | `6.4` | `0.8` | `0.6` | `0.00` |
| `Cube_8` | `ExistsPM` | 9 | `12 → 27 → 21` | **15** | **6** | **14** | **20** | 0 | 0 |
| `Cube_8` | `Exists2F` | 9 | `6 → 12 → 10` | 6 | 2 | 6 | 8 | 0 | **1** |
| `Cube_8` | `ExistsHC` | 6 | `6 → 8 → 8` | 2 | 0 | 6 | 0 | 0 | 0 |
| `Cube_8` | `Rand_Mono` (8s) | 6 | — | `1.38` | `0.00` | `5.8` | `0.0` | `0.0` | `0.00` |

**`Cube_8` Conditioned Crossing-Cut ($x|_{E_C} = \mathbf{1}_4$) — Exact $(1+\varepsilon)$-Avalanche:**

| Function | `rk0 → rk(ε) → rk1` | $\mathrm{tor}_\varepsilon$ | $\mathrm{tor}_{1+\varepsilon}$ | Non-Unit Invariant Factors |
|---|---:|---:|---:|---|
| `ExistsPM` | **`11 → 16 → 1`** | 5 | **15** | `(1+e)`×6, `(1+e)^2`×4, `e(1+e)^3`, `e(1+e)^3(1+e+e^2)`, `e(1+e)^8(1+e+e^2)`, `e(1+e)^8·u_18`, `e^4(1+e)^20·u_18` |
| `Exists2F` | **`6 → 6 → 1`** | 0 | **5** | `(1+e)^2`×2, `(1+e)^2(1+e^2+e^4)`×2, `(1+e)^4(1+e^8+e^16+e^52+e^64)` |
| **`ExistsHC`** | **`6 → 7 → 7`** | **1** | **0** | **`e^4*(1+e^16+e^32)`** *(ZERO $(1+\varepsilon)$-collapse!)* |

---

### 2.2 Part 2B — Exact $\varepsilon$-Shifted Partial Derivative Matrix $\mathrm{SPD}_{k,\ell}(\varepsilon)$ PID-SNF

| Target (`k, l`) | Shape | `rk0 → rk(ε) → rk1` | $\mathrm{tor}_\varepsilon$ | $\mathrm{tor}_{1+\varepsilon}$ | $a_{\max}$ | $b_{\max}$ | `#phU` | Key Phenomenon |
|---|---|---:|---:|---:|---:|---:|---:|---|
| `HC_4` `(2, 1)` | `468×248` | `248 → 248 → 248` | 0 | 0 | 0 | 0 | 0 | $x_i^2 = 0$ at $\varepsilon=0$ already kills $x_i^2 x_j$ shifts (flat `248 == 248`!) |
| `Det_4_off` `(2, 1)` | `546×254` | `248 → 248 → 248` | 0 | 0 | 0 | 0 | 0 | Flat `248 == 248` for all $\varepsilon$! |
| `Prism6_ParityPM` `(1, 1)` | `90×76` | `73 → 73 → 73` | 0 | 0 | 0 | 0 | 0 | Torsion-free |
| `Prism6_Parity2F` `(2, 1)` | `360×183` | `162 → 182 → 182` | **20** | 0 | 1 | 0 | 0 | `Parity2F` beats `ParityHC` (`182 > 170`, `tor_e`: `20 > 8`) |
| `Prism6_ParityHC` `(2, 1)` | `360×171` | `162 → 170 → 170` | 8 | 0 | 1 | 0 | 0 | Matches `Prism6_HC_8AND` identically (`0`-ghost!) |
| `Prism6_HC_7AND` `(2, 1)` | `360×195` | `183 → 188 → 170` | 5 | **18** | 1 | 1 | **18** | Single `(1+e^3)T_0` clones into **18** phantom `(1+e+e^2)` SPD factors! |
| `f9_lock_ANF` `(2, 1)` | `360×130` | `70 → 70 → 70` | **0** | 0 | 0 | 0 | 0 | All 4 realizations share invariant `rk(e) == rk1 == 70`! |
| `f9_lock_m3` `(2, 1)` | `360×130` | `66 → 70 → 70` | **4** | 0 | 2 | 0 | 0 | Monotone $\mathrm{tor}_\varepsilon$ ladder `0 → 4 → 16 → 30`! |
| `f9_lock_m4` `(2, 1)` | `360×130` | `54 → 70 → 70` | **16** | 0 | 2 | 0 | 0 | Lower-degree terms shift from `f_0` into `eps^1, eps^2`! |
| `f9_lock_m5` `(2, 1)` | `360×130` | `40 → 70 → 70` | **30** | 0 | 2 | 0 | 0 | Pure wt-4 homogeneity leaves `f_0` deg-4 only (`rk0=40`)! |

---

### 2.3 Part 2C & 2D — Random `m`-AND Circuits & Exact Circuit-Size vs. Torsion/Rank Caps

**Depth-1 Universal Torsion Cap Theorem (`170/170` random circuits PASS + 3 exact sharpness witnesses):**
- Across `n ∈ {8, 10}`, `m ∈ {3, 5, 6, 8, 12}` (`170` random depth-1 circuits): `obs_max tor_e = 0`, `obs_max tor_1pe = 0`, `obs_max sum_deg = 0` (universal theoretical caps: $\operatorname{rk}_{\mathbb{F}_2(\varepsilon)} \le 2m + 2$, $\sum_i \deg_\varepsilon(d_i) \le 2$, $\mathrm{tor}_\varepsilon \le 2$, $\mathrm{tor}_{1+\varepsilon} \le 2$).
- **Exact Sharpness Witnesses:**
  - `1-AND`: $(x_0 + y_0)^2 = \varepsilon x_0 + \varepsilon y_0 \implies \mathrm{SNF} = [\varepsilon, \varepsilon]$ ($\mathrm{tor}_\varepsilon = 2$, $\sum \deg = 2$).
  - `3-AND`: $x_0^2 + y_0^2 + x_0 y_0 \implies \mathrm{SNF} = [1, \varepsilon^2]$ ($a_{\max} = 2$, $\sum \deg = 2$).
  - `1-AND`: $(x_0 + y_0)^2 + (x_0 + y_0) = (1+\varepsilon)(x_0 + y_0) \implies \mathrm{SNF} = [1+\varepsilon, 1+\varepsilon]$ ($\mathrm{tor}_{1+\varepsilon} = 2$, $\sum \deg = 2$).

**Random Circuit Sweep `(n, m, max_depth)`:**

| `(n, m, d)` | Trials | `max deg_ε / (2^d-1)` | `rk(ε)` (`mean / max`) | `tor_ε` (`mean / max`) | `tor_{1+ε}` (`mean / max`) | `aMax` | `bMax` | `sDeg` | `phU%` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `(8, 1, 1)` | 60 | `1 / 1` | `3.57 / 4` | `0.00 / 0` | `0.00 / 0` | 0 | 0 | 0 | `0%` |
| `(8, 2, 1)` | 60 | `1 / 1` | `4.07 / 6` | `0.00 / 0` | `0.00 / 0` | 0 | 0 | 0 | `0%` |
| `(8, 2, 2)` | 80 | `3 / 3` | `5.84 / 8` | `0.00 / 0` | `0.01 / 1` | 0 | 1 | 4 | `1%` |
| `(8, 3, 2)` | 80 | `3 / 3` | `6.79 / 16` | `0.00 / 0` | `0.00 / 0` | 0 | 0 | 2 | `1%` |
| `(8, 3, 3)` | 80 | `7 / 7` | `8.50 / 16` | `0.07 / 3` | `0.12 / 2` | 2 | 3 | 14 | `6%` |
| `(8, 4, 3)` | 60 | `7 / 7` | `10.13 / 16` | `0.18 / 4` | `0.15 / 4` | 2 | 3 | 16 | `10%` |
| `(8, 4, 4)` | 40 | `9 / 15` | `12.15 / 16` | `0.45 / 2` | `0.47 / 3` | **12** | **5** | **64** | **`22%`** |
| `(10, 4, 2)` | 40 | `3 / 3` | `8.68 / 16` | `0.00 / 0` | `0.00 / 0` | 0 | 0 | 0 | `0%` |
| `(10, 4, 3)` | 30 | `7 / 7` | `14.23 / 24` | `0.13 / 1` | `0.23 / 2` | 2 | 2 | 9 | `7%` |
| `(9, 7, 3)` | 25 | `7 / 7` | `14.16 / 16` | `0.28 / 3` | `0.28 / 2` | 3 | 4 | 10 | `4%` |
| `(9, 10, 3)` | 20 | `7 / 7` | `14.60 / 16` | `0.00 / 0` | `0.15 / 2` | 0 | 5 | 6 | `5%` |

- Also verified explicitly on `n = 12` (`6|6`): `m = 2, d = 2` `(g1 + L2)(g1 + R2)` and `+ L3` BOTH stay capped at `rk = 8` (because $g_1^2 = \varepsilon^2 g_1$ for every depth-1 product $g_1 = L_1 R_1$!).

---

## 3. Experiment 3 — Coset Minimization, Exact `CaDiCaL195` SAT Homotopy Ladder & `secp256k1` Crossover (`exp3_coset_min_homotopy_and_secp.py`, `7.18s`)

### 3.1 Part 3A — Exact $(1 + \varepsilon)$-Coset Minimization & `F_bool` Per-Layer Ranks

| Target | `deg` | `rk_bool` | $\min_G \operatorname{rk}_{\mathbb{F}_2(\varepsilon)}$ | $\min_{\mathrm{wt}\le d} \operatorname{rk}(M_{f_0})$ | $\min_{\mathrm{wt}\le d+1} \operatorname{rk}(M_{f_0})$ | $\min \max_j \operatorname{rk}(M_{f_j})$ (`k=2,3,4`) |
|---|---:|---:|---:|---:|---:|---|
| `K_4 ExistsPM` | 6 | 7 | **7** | 1 | **0** | `[4, 3, 2]` |
| `K_4 Exists2F / HC` | 4 | 3 | **3** | 3 | **0** | `[2, 1, 1]` |
| `Prism_6 ExistsPM` | 7 | 9 | **9** | 3 | **0** | `[5, 3, 3]` |
| `Prism_6 Exists2F` | 8 | 5 | **5** | 2 | **0** | `[3, 2, 2]` |
| `Prism_6 ExistsHC` | 6 | 3 | **3** | 3 | **0** | `[2, 1, 1]` |
| `Octahedron_6 ExistsPM` | 12 | 29 | **29** | 1 | **0** | `[15, 10, 8]` |
| `Octahedron_6 Exists2F` | 12 | 31 | **31** | 1 | **0** | `[16, 11, 8]` |
| `Octahedron_6 ExistsHC` | 12 | 27 | **27** | 1 | **0** | `[14, 9, 7]` |
| `f9_lock` (`Row4\|5` / `Check5\|4`) | 4 | `16 / 12` | **`16 / 12`** | `16 / 8` | **`0 / 0`** | `[8,6,4] / [6,4,3]` |
| `Z_{C4,2}` (`Diag`) | 4 | 16 | **16** | **16** | **0** | `[8, 6, 4]` |
| `f_{C4} = F_bool(x;1)` (`Diag`) | 8 | 16 | **16** | **16** | **0** | `[8, 6, 4]` |

- **Per-Layer Rank Spectrum of 7-AND `F_bool` (`Diag {0,2}|{1,3}`):**
  - `eps^0`: $A_4$ `256` terms, `rk = 1` | FULL `13,280` terms, **`rk = 16`**
  - `eps^1`: $A_4$ `128` terms, `rk = 2` | FULL `6,016` terms, **`rk = 30`**
  - `eps^2`: $A_4$ `160` terms, `rk = 6` | FULL `1,856` terms, **`rk = 36`**
  - `eps^3`: $A_4$ `64` terms, `rk = 8` | FULL `256` terms, **`rk = 30`**
  - `eps^4`: $A_4$ `16` terms, `rk = 16` | FULL `16` terms, **`rk = 16`** *(exact palindromic `[16, 30, 36, 30, 16]`!)*

---

### 3.2 Part 3B — Exact `CaDiCaL195` SAT Homotopy Ladder & Silent $\varepsilon$-Cancellation Witnesses

| Target | `n` | $\mathrm{MC}_{R_1}$ (`x^2=0`) | $\mathrm{MC}_{R_2}$ | $\mathrm{MC}_{R_3}$ | $\mathrm{MC}_{R_4}$ | $\mathrm{MC}_{\deg_\varepsilon=0}$ | $\mathrm{MC}_{\deg_\varepsilon\le 1}$ | $\mathrm{MC}_{\deg_\varepsilon\le 2}$ | $\mathrm{MC}_{\deg_\varepsilon\le 3}$ | $\mathrm{MC}_{\mathrm{bool}}$ | $\mathrm{MC}_{\mathrm{formal}}$ *(Sk.24/25)* |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `Maj_3` | 3 | **1** | 1 | 1 | 1 | **2** | **1** | 1 | 1 | 1 | 2 |
| `e2_4` | 4 | **2** | 2 | 2 | 2 | **3** | **2** | 2 | 2 | 2 | 3 |
| **`e3_4`** | 4 | **2** | 2 | 2 | 2 | **3** *(Silent!)* | **3** | **2** | 2 | 2 | **4** |
| **`f_chain4`** | 4 | **2** | 2 | 2 | 2 | **3** *(Silent!)* | **2** | 2 | 2 | 2 | **4** |
| **`NPN_0x0776`** | 4 | **2** | 2 | 2 | 2 | **4** (`>3`) | **3** | **2** | 2 | 2 | **4** |
| `secp13_validX` | 4 | **3** | 3 | 3 | 3 | **4** (`>3`) | **3** | 3 | 3 | 3 | **4** |

**Exact Certified Silent $\varepsilon$-Cancellation Witnesses (`C(x; ε) ≡ f(x)` in $R_\varepsilon$, `deg_ε = 0`, YET `m = 3 < 4 = MC_formal`!):**
1. **`f_chain4` (`3` ANDs, $\deg_\varepsilon = 0$):**
   $$z_0 = x_3 \cdot x_3, \qquad z_1 = (1 + x_0 + x_3)(1 + x_2 + x_3), \qquad z_2 = (1 + x_0 + x_1 + x_2 + x_3)(x_0 + x_2 + x_3 + z_0 + z_1),$$
   $$y = 1 + x_0 + x_1 + x_2 + z_0 + z_2.$$
   - In formal $\mathbb{F}_2[x]$: $y_{\text{formal}}(x) = f_{\text{chain4}}(x) + (x_2 x_3^2 + x_2^2 x_3) + (x_0 x_3^2 + x_0^2 x_3) + (x_0 x_2^2 + x_0^2 x_2)$ (**6 nonzero non-multilinear terms!**).
   - In $R_\varepsilon$: each symmetric pair $x_i^2 x_j + x_i x_j^2 = \varepsilon x_i x_j + \varepsilon x_i x_j = \mathbf{0}$ **identically for all $\varepsilon$!**
2. **`e_3^{(4)}` (`3` ANDs, $\deg_\varepsilon = 0$):**
   $$z_0 = (x_1 + x_3) x_0, \qquad z_1 = (1 + x_0 + x_2)(x_3 + z_0), \qquad z_2 = (x_3 + z_1)(1 + x_0 + x_1 + x_2 + x_3), \qquad y = x_3 + z_1 + z_2.$$
   - In formal $\mathbb{F}_2[x]$: `16` terms (`4` multilinear = $e_3^{(4)}$, plus **12 nonzero non-multilinear terms**!).
   - In $R_\varepsilon$: all 12 non-multilinear terms annihilate identically ($\deg_\varepsilon = 0$, $y(x;\varepsilon) \equiv e_3^{(4)}(x)$)!
3. **`NPN_0x0776` 2-Step Staircase Witnesses (`4 → 3 → 2`):**
   - `m = 3, deg_eps = 1`: $z_0 = (x_0+x_1+x_3)(x_0+x_1+x_2+x_3),\; z_1 = (1+x_0+x_1)(x_0+x_3+z_0),\; z_2 = (1+z_0+z_1)(x_2+x_3),\; y = z_0 + z_2$.
   - `m = 2, deg_eps = 2`: $z_0 = (x_0+x_3)(x_0+x_1),\; z_1 = (x_1+z_0)(x_0+x_1+x_2+x_3),\; y = x_2 + x_3 + z_1$.

---

### 3.3 Part 3C — Bonus `secp256k1` Crossover (`p = 13, 19, 31, 43`): Equal-Characteristic $\mathbb{F}_p[\varepsilon]/\langle \varepsilon^2 \rangle$ Kodaira–Spencer Smart Attack vs. $\mathbb{Z}/p^2\mathbb{Z}$

| $p$ | Prime $j=0$ Curve ($n \ne p$) | Anomalous Curve ($n = p$) | $\mathbb{Z}/p^2\mathbb{Z}$ `psi(0,0), (1,0), (0,1)` | $\mathbb{F}_p[\varepsilon]/\langle\varepsilon^2\rangle$ `(1,0), (0,1)` | Tangent Identity Match? | $\mathbb{F}_p[\varepsilon]$ `ca=1,cb=0` Recovery | All $p^2$ `(ca,cb)` Nonzero / Exact `3b·ca - 2a·cb = 0` | Prime Curve Splits ($\mathbb{Z}/p^2$ & $\mathbb{F}_p[\varepsilon]$)? | Boolean Cut $\mathrm{tor}_2$ (`validX` / `dlogLSB`) |
|---:|---|---|---|---|---|---:|---|---|---|
| **13** | $y^2 = x^3 + 7$ ($n=7$) | $y^2 = x^3 + x + 6$ | `0, 7, 5` | **`7, 5`** | **EXACT (`7==7, 5==5`)** | **`12/12` (100%)** | `156/169` / **`169/169`** | **YES / YES** (`0/6`) | `0 / 0` (both) |
| **19** | $y^2 = x^3 + 2$ ($n=13$; $b=7 \Rightarrow 12$) | $y^2 = x^3 + 10$ *(j=0!)* | `0, 18, 0` | **`18, 0`** | **EXACT (`18==18, 0==0`)** | **`18/18` (100%)** | `342/361` / **`361/361`** | **YES / YES** (`0/12`) | `0 / 0` (both) |
| **31** | $y^2 = x^3 + 3$ ($n=43$; $b=7 \Rightarrow 21$) | $y^2 = x^3 + x + 16$ | `0, 14, 2` | **`14, 2`** | **EXACT (`14==14, 2==2`)** | **`30/30` (100%)** | `930/961` / **`961/961`** | **YES / YES** (`0/42`) | `0 / 0` (both) |
| **43** | $y^2 = x^3 + 7$ ($n=31$) | $y^2 = x^3 + x + 14$ | **`35, 3, 14`** | **`11, 22`** | **EXACT (`3-35≡11, 14-35≡22`)** | **`42/42` (100%)** | `1806/1849` / **`1849/1849`** | **YES / YES** (`0/30`) | `0 / 0` (both) |

- **Note on $j = 0$ Deuring Canonical Lift Trap (`p = 19`, $a = 0, b = 10$):** In $\mathbb{F}_{19}[\varepsilon]/\langle \varepsilon^2 \rangle$, the isotrivial kernel $3 b c_a - 2 a c_b = 30 c_a \equiv 0 \pmod{19}$ is literally **$c_a = 0$** (`ca=0, cb=1` gives `t(pG) = [0, 0, 0]`, `splits = True`, `0/18` recovery!), while ANY `ca != 0` (`342/361` pairs!) breaks $j = 0$ and recovers **`18/18` (`100%`)** of discrete logs purely in characteristic 19!
- **Order-$\varepsilon^2$ Bonus Observation (`F_p[eps]/<eps^3>`):** Whenever $t(p\tilde{G})[\varepsilon^2] \ne 0$ (all `(1,0),(0,1),(1,1)` at $p=13,31,43$ and `(1,1)` at $p=19$), `eps2_smart_recovered` ALSO hits **100%** (`12/12`, `18/18`, `30/30`, `42/42`)!

---

## 4. Lean 4 Formalization Blueprint (Zero Edits Made in Wave 32D — Ready for Future Waves!)

1. **`RhoFloor/Homotopy/EpsDeformationRing.lean` (~180 lines):**
   - Define `REps n := (Finset (Fin n)) →₀ Polynomial (ZMod 2)` with multiplication $x^S \cdot x^T = \varepsilon^{|S \cap T|} x^{S \cup T}$, prove associativity/commutativity and the two evaluation ring homs $\mathrm{ev}_0 : R_\varepsilon \to \mathbb{F}_2[x]/\langle x_i^2 \rangle$ and $\mathrm{ev}_1 : R_\varepsilon \to \mathrm{BoolPoly}_n$.
   - Prove **Theorem A (Weight-Grading & Exact $D = d$ Rigidity vs. $D = d+1$ Collapse)** via block lower-triangular rank ordering!
   - Prove **Theorem B (Silent $\varepsilon$-Cancellation Ideal)** $\langle x_i^2 - \varepsilon x_i \rangle \cap \mathbb{F}_2[x] = \langle x_i^2 x_j - x_i x_j^2 \rangle$, plus `decide`/certificate proof of the 3-AND `deg_eps = 0` witnesses for `f_chain4` and `e_3^{(4)}`!
2. **`RhoFloor/Homotopy/GridStateSumPascalSNF.lean` (~150 lines):**
   - Prove the $2 \times 2$ unimodular SNF identity $\begin{pmatrix} 1 & 0 \\ 1+\varepsilon & 1 \end{pmatrix} \begin{pmatrix} 1 & 1+\varepsilon \\ 1+\varepsilon & 1 \end{pmatrix} \begin{pmatrix} 1 & 1+\varepsilon \\ 0 & 1 \end{pmatrix} = \begin{pmatrix} 1 & 0 \\ 0 & \varepsilon^2 \end{pmatrix}$ over `Polynomial (ZMod 2)`, and lift via Kronecker product to the exact $\bigotimes^{cb}\operatorname{diag}(1, \varepsilon^2)$ Pascal-binomial melt theorem for $A_{|V|}(F_{\mathrm{bool}}(X;\varepsilon))$ on $Z_{G, 2^b}$!
3. **`RhoFloor/Homotopy/Depth1TorsionCap.lean` (~120 lines):**
   - Prove that for any depth-1 circuit $C = \sum_{t=1}^m L_t R_t + O$ over $R_\varepsilon$, $M_C(\varepsilon) = M_0 + \varepsilon M_1$ with $M_1$ supported solely in row $\emptyset$ and column $\emptyset$ ($\operatorname{rk} M_1 \le 2$), hence $\sum_i \deg_\varepsilon(d_i) \le 2$ and $\operatorname{rk}_{\mathbb{F}_2(\varepsilon)}(M_C) \le 2m + 2$.
4. **`RhoFloor/Padic/KodairaSpencerEpsSmart.lean` (~200 lines):**
   - Formalize the Renes–Costello–Batina projective addition over `DualNumber (ZMod p)` ($\mathbb{F}_p[\varepsilon]/\langle \varepsilon^2 \rangle$) and prove the exact equal-characteristic $\varepsilon$-Smart attack + Kodaira–Spencer tangent identity vs. `PadicTwoClockFloor.lean`!
