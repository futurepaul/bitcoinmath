# Sketch 34 — Cut-Free "Game of Life" `2`-Adic Crease Dynamics, Falsify-First Tiny-Circuit Torsion Audit, & `$p$`-Adic `secp256k1` vs. Smart `n = p` Crossover

> **Wave:** 32A (Attack #1 — Colab CPU session `w32a-torsion`, cleanly terminated & confirmed via `colab sessions`; zero heavy local CPU; zero edits to `.lean`, `RhoFloor/`, `README.md`, `MAP.md`, or `mac`.)
> **Anchors:** Builds directly on [Sketch 31 (`31-pauls-bluesky-x2x-four.md`)](31-pauls-bluesky-x2x-four.md) (Probe 4A's non-natural `2`-adic SNF cut torsion `5/6` win) and [Sketch 29 (`29-secp256k1-plucker-and-u3-push.md`)](29-secp256k1-plucker-and-u3-push.md) (clean prime-order `secp256k1` ladder & 3-regime Smart `n = p` dichotomy).
> **Complete Verbatim Data, Witnesses & Lean 4 Blueprint:** [`2adic-crease-results.md`](2adic-crease-results.md)
> **Self-Contained Scripts & Pure-Stdlib Zero-Float Verifier:** [`colab-2adic-crease/`](colab-2adic-crease/) (`verify_exact_witnesses.py` — **76/76 exact certificates 100% PASS in `4,987 ms`**, 0 floats, 0 NumPy/SciPy; compact [`results.json`](colab-2adic-crease/results.json) `217.17 KB < 500 KB`).

---

## 0. Executive Verdict & Brutal-Honesty Scorecard

In Wave 30C (Sketch 31), exact `2`-adic Smith Normal Form cut torsion $\mathrm{tor}_2(M_f) = \mathrm{rk}_{\mathbb{Q}}(M_f) - \mathrm{rk}_{\mathbb{F}_2}(M_f)$ stunned us by beating BOTH `P` loopholes (`ExistsPM` & `Exists2Factor`) on **5/6 Multi-Ring graphs** while **evading Razborov–Rudich Natural Proofs** ($\mathrm{tor}_2(\mathrm{Rand}) \in \{0, 1\}$), with one exception (`Cube_8`). Paul then asked whether viewing the integer Möbius crease map $c : 2^{[d]} \to \mathbb{Z}$ as a **cut-free "Game of Life"** across the Boolean hypercube fixes `Cube_8`, and whether `$p$`-adic SNF torsion transfers to `secp256k1` vs. Smart `n = p`.

We put **every claim through a ruthless falsify-first audit** across 5 Colab experiments (`exp1`–`exp5`) and 76 pure-stdlib exact certificates. Here is the unvarnished truth — celebrating genuine theorems while cleanly killing false hopes:

| Attack & Killer Question | Brutally Honest Finding | Genuine New Theorem / Positive Structural Discovery | Verdict |
|---|---|---|---|
| **Exp 1 — Can tiny `P/poly` circuits BREAK `tor_2`?** | **YES — COMPLETELY FALSIFIED FOR `P/poly`, `AC⁰`, `AC⁰[⊕]`, AND EVEN `MC = 3`!**<br>• **`IP_2`** ($n/2$-AND depth-2 `AC⁰[⊕]`): $\mathrm{tor}_2 = \mathbf{2^{n/2} - 1 - n/2}$ (`57` at $n=12$)!<br>• **`Overlap2_MonoDNF`** (**MONOTONE depth-2 `AC⁰`**, $O(n^2)$ 4-DNF, **ZERO XORs, ZERO NOTs!**): $\mathrm{tor}_2 = \mathbf{2^{n/2-1} - n/2}$ (`26` at $n=12$, `tor_3 = 15`)!<br>• **Just `3` AND gates (`MC = 3` at $n = 12$):** `IP_6`-packed $\bigoplus_{j=0}^2 (x_{2j}\oplus y_{2j})(x_{2j+1}\oplus y_{2j+1})$ hits **`tor_2 = 56, sum_v2 = 128`** ($\mathbb{Z}/16$ torsion)! | **Theorem 1 (Sharp Subclass Dichotomy):** `tor_2` CANNOT separate `NP` from `AC⁰` or monotone `P` — **BUT it DOES sharply separate exact restricted classes:**<br>1. **Theorem 2 (ALL Read-Once AND/OR/NOT Formulas):** **100% $\mathbb{Z}$-unimodular ($\mathrm{tor}_p = 0$ for EVERY prime $p$ and EVERY cut!)** — proved in 15 lines via the 4-case Read-Once Forcing Dichotomy & verified on `13,440/13,440` exhaustive $n=6$ + `1,500/1,500` $n=8$ full-$\mathbb{Z}$ SNF matrices!<br>2. **`AND`-of-`XOR`s, `MAJ_n`, `MOD_4`, `e_2, e_3, e_4`, `Tribes_w2`:** `tor_2 = 0` everywhere; ALL $2^{n+1}$ symmetric functions capped at `1, 1, 2, 3, 4` ($n = 4..12$); fixed `MC = m` capped at $2^{2m} - 1$ ($\mathrm{MC} \ge \frac{1}{2}\log_2 \mathrm{tor}_2$). | **KILLED as general `P/poly` / `AC⁰` lower bound; PROMOTED as exact Read-Once & `AND`-of-`XOR`s obstruction!** |
| **Exp 2 — Multi-Cut Audit of `Cube_8` + All 6 Graphs** | **DOUBLE HONEST CATCH ON 8-VERTEX GRAPHS (`0 / 2`):**<br>1. **`Cube_8` DOES NOT DISAPPEAR ON ANY CUT:** Exact full-$\mathbb{Z}$ SNF proves `ExistsHC(Cube_8)` is **100% $\mathbb{Z}$-unimodular (`0 / 462` non-unimodular cuts, `max SNF factor = 1`!)** while `Exists2F` has `tor_2 = 1` (`11%` ecuts, `32%` vcuts) & `tor_3 = 1` (`23%` vcuts)!<br>2. **`K4_K4_4e` REVERSES ON ROTATED CUTS:** Sketch 31's canonical cut had `HC = 1 > 2F = 0`, **but rotating across both $K_4$ cliques (`3/6, 3/6, 2/4`) makes `Exists2F` explode to `tor_2 = 16, sum_v2 = 19` (`50%` of cuts)** vs. `ExistsHC` max `3` (`9%`)! | **1. `4 / 4` Massive Non-Natural Wins on 6-Vertex Graphs:** On `K_6`, `ExistsHC` hits **`tor_2 = 11` (median `4.0`, `98%` of cuts; `100%` of vcuts `= 2`)** vs. `Exists2F` mean `0.11` (`8%`) and **`Rand_Unif = 0.00` (`0%`!)**; on `Octahedron_6` (`462/462` cuts), `ExistsHC` hits `max 4, med 2.0` vs `Exists2F max 1` and `Rand_Unif med 1.0`.<br>**2. Striking `ExistsPM` Zero-Torsion Law:** Across **ALL 9 graphs (`1,664 / 1,664` balanced edge cuts + `84 / 84` vcuts**, incl. `K_6, K4_K4_4e, K_{4,4}, Wheel_8, MobiusLadder_8`), **`ExistsPM` has `tor_2 = 0` AND `tor_3 = 0` on 100.000% of cuts!** | **6v: 4/4 NON-NATURAL WIN; 8v: 0/2 REVERSAL (`Cube_8` unimodular, `K4_K4_4e` `2F=16 > HC=3`). `ExistsPM` 0/1,664 mystery!** |
| **Exp 3 — Cut-Free "Game of Life" Crease Dynamics & Homology** | **ZERO TESTED CUT-FREE METRICS PASS ALL 3 FILTERS SIMULTANEOUSLY!**<br>• `J_dir` toggle Jacobian: `tor_2 = tor_3 = 0` on `43 / 43` functions (unimodular!).<br>• Linear hypercube waves `Lap` / `Adj` (`[c, A c, ..., A^4 c]`): **Theorem 3** proves $A_\square^2 \equiv d I \pmod 2 \implies \mathrm{rk}_{\mathbb{F}_2} \le 2 \implies \mathrm{tor}_2 \equiv 3$ universally (`42 / 43` functions — operator artifact of $Q_d$, NOT of $f$!).<br>• Upward homology `K_0` Betti sum & `Toggle Gram W_c` BOTH beat `ExistsPM` & `Exists2F` on `Cube_8` (`7 > 4 > 1` & `7 > 6 > 0`), **but fail `Octahedron_6` / `K_6` / `K4_K4_4e` AND get crushed by `Tiny_MAJ` (`462`, `11`) & `Tiny_Overlap2` (`11`)!** | **1. Theorem 3 (Universal Hypercube Krylov Torsion Artifact):** $A_\square^2 \equiv d I \pmod 2$ explains *provably* why linear hypercube CA trajectories freeze at `tor_2 = T - 1`.<br>**2. Exact Hensel `AND`-Fold Law:** $\mathrm{Zeta}(c \bmod 2)^2 \equiv f \pmod 4$ identically.<br>**3. `Octahedron_6` Cubical Crease Shell:** The 44 hidden even creases `Cub(V_1)` of `ExistsHC` form **1 single connected 5-loop cubical shell (`b0=1, b1=5`)** vs. `Exists2F`'s 12 isolated vertices (`b0=12, b1=0`) and `ExistsPM = 0`. | **NO universal cut-free Game-of-Life separator found; exact algebraic reasons proved!** |
| **Exp 4 & 5D — `$p$`-Adic & `2`-Adic SNF Torsion on `secp256k1` vs. Smart `n = p`** | **SHARP DICHOTOMY — INVERSE DIRECTION + 3 HONEST BOUNDARIES!**<br>• **`Smart_Phi_Full` (`k_shift` & `Dk_full`):** **`tor_p = p - 2`** (`41, 65, 77, 95` on `p = 43, 67, 79, 97`!) with `vp_hist = {0: 2, 1: p-3, 2: 1}` (**including $\mathbb{Z}/p^2\mathbb{Z}$ torsion!**) vs. **`Secp = 0` & `Rand = 0`**!<br>• **`Smart_QuadMix_Full` (catches quadratic phase too!):** **`tor_p = p - 3`** (`40, 64, 76, 94`) with `vp_hist = {0: 3, 1: p-4, 2: 1}`!<br>• **3 Honest Boundaries:** (1) `lsb(k)` & `isValidSecpX` have **`tor_p = 0` EVERYWHERE** (`28/28`) because mod-2 / Legendre destroys mod-$p$ linearity; (2) Zero-padding 50%-masked `Smart_Phi_Mask50` / `QuadMix_Mask50` kills `k_shift` `tor_p → 0`; (3) **`Smart_RawXY` (Regime 1) stays `tor_p = 0` on ALL raw $x$-only matrices** (separating only on full-curve group-law carry `C_add`, where `tor_p = rk_Q = 19..20` vs `Secp tor_p = 0, tor_n = 19`)! | **Theorem 4 (Exact Smart Carry-Torsion Formula & Valid-Only Repair):**<br>1. On `Smart_Phi_Full` / `QuadMix_Full`, modular reduction `mod p` vanishes in $\mathbb{F}_p$ ($\mathrm{rk}_{\mathbb{F}_p} = 1, 2$ on $D_k$) while integer wraparound carries preserve full $\mathrm{rk}_{\mathbb{Q}} = p - 1$, converting every carry mode into $\mathbb{Z}/p\mathbb{Z}$-torsion (`tor_p = p - 2` / `p - 3`)!<br>2. **Valid-Only Design Matrix $A_d = [1, u_i, \dots, u_i^{d-1} \bmod p, k(u_i)]$ (Exp 5D, ZERO zero-padding!):** Instantly catches BOTH **`Smart_Phi_Mask50`** (`tor_p(A_2) = 1`, `4/4` primes) AND **`Smart_QuadMix_Mask50`** (`tor_p(A_2) = 0, tor_p(A_3) = 1`, `4/4` primes) while `Secp`, `Smart_RawXY`, & `Rand` stay `0`! | **MASSIVE PASS ON REGIMES 2 & 3 (`tor_p = p-2, p-3` + masked `A_d`); HONEST `lsb`/`val`/`RawXY` BOUNDARIES!** |

---

## 1. Experiment 1 & 5A — Why `tor_2` Fails `AC⁰` & Monotone `P`, Yet Proves Exact Read-Once Unimodularity

First, note a clean exact identity (verified across all $n \le 10$ benchmarks): across any bipartition $E = X \sqcup Y$, the integer Möbius cut matrix $C_f = Z_X^{-1} M_f (Z_Y^{-1})^T$ is unimodularly equivalent to the truth-table cut matrix $M_f$ ($\det Z_X = \det Z_Y = 1$), so **$\mathrm{SNF}_{\mathbb{Z}}(M_f) = \mathrm{SNF}_{\mathbb{Z}}(C_f)$ identically**.

### 1.1 Theorem 1 — Three Explicit Exponential / Tiny-Circuit Falsifications of `tor_2`

Before chasing `tor_2` as a general circuit lower bound, we tried our hardest to **break** it with tiny circuits — and succeeded devastatingly in **three** distinct circuit classes:

1. **Tiny Linear-Size `AC⁰[⊕]` (`n/2`-AND, Depth 2) — Inner Product $\mathrm{IP}_2^{(k)}(x, y) = \bigoplus_{i=1}^k x_i y_i$ ($n = 2k$):**
   Over $\mathbb{F}_2$, $M_{\mathrm{IP}_2}[x, y] = \langle x, y \rangle_{\mathbb{F}_2}$ has rank $\mathrm{rk}_{\mathbb{F}_2} = k$. Over $\mathbb{Q}$, $J - 2 M_{\mathrm{IP}_2} = H_{2^k}$ is the invertible Sylvester–Hadamard matrix, giving $\mathrm{rk}_{\mathbb{Q}}(M_{\mathrm{IP}_2}) = 2^k - 1$ (zero row/col at $0$). Hence:
   $$\mathrm{tor}_2\!\left(M_{\mathrm{IP}_2^{(k)}}\right) \;=\; 2^k - 1 - k \;=\; \mathbf{2^{n/2} - 1 - n/2}$$
   (verified `1, 4, 11, 26, 57` for $n = 4, 6, 8, 10, 12$, with `sum_v2 = 129` at $n = 12$, and median `tor_2 = 11.0` even across random balanced cuts!).

2. **Tiny Monotone Depth-2 `AC⁰` ($O(n^2)$ 4-DNF, ZERO XORs, ZERO NOTs!) — $\mathrm{Overlap2}_k(x, y) = \mathbf{1}[|x \cap y| \ge 2] = \bigvee_{1 \le i < j \le k} x_i y_i x_j y_j$ ($n = 2k$):**
   Even **without a single XOR or NOT gate**, inclusion–exclusion yields the exact integer identity for every $x, y \subseteq [k]$:
   $$\mathbf{1}[|x \cap y| \ge 2] \;=\; \sum_{\substack{S \subseteq x \cap y \\ |S| \ge 2}} (-1)^{|S|}(|S| - 1) \;\Longrightarrow\; M_{\mathrm{Overlap2}_k} \;=\; Z_{\ge 2} \cdot \mathrm{diag}\!\bigl((-1)^{|S|}(|S| - 1)\bigr)_{|S| \ge 2} \cdot Z_{\ge 2}^T,$$
   where $Z_{\ge 2}[x, S] = \mathbf{1}[S \subseteq x]$ is lower-triangular with all 1s on the diagonal (**unimodular**, $\det = 1$)! Therefore the exact $p$-adic SNF valuations of $M_{\mathrm{Overlap2}_k}$ are **literally $\{v_p(|S| - 1) : S \subseteq [k],\; |S| \ge 2\}$**, giving:
   $$\mathrm{tor}_2\!\left(M_{\mathrm{Overlap2}_k}\right) \;=\; \#\{S \subseteq [k] : |S| \ge 3 \text{ odd}\} \;=\; \mathbf{2^{k-1} - k} \;=\; \mathbf{2^{n/2 - 1} - n/2}$$
   (verified `0, 1, 4, 11, 26` for $n = 4..12$, plus `sum_v2 = 32` and `tor_3 = 15` at $n = 12$, with arbitrary $\mathbb{Z}/2^r$ and $\mathbb{Z}/p^r$ elementary divisors!).

3. **Just `m` AND Gates (`MC(f) = m` — `IP`-Packing Blowup, `tor_2 = 56` With Only 3 AND Gates!):**
   Because a single AND gate $(x_0 \oplus y_0)(x_1 \oplus y_1) = x_0 x_1 \oplus y_0 y_1 \oplus (x_0 y_1 \oplus x_1 y_0)$ packs **two** cross-cut bilinear pairs, the depth-1 $m$-AND circuit $f_m(x, y) = \bigoplus_{j=0}^{m-1} (x_{2j} \oplus y_{2j})(x_{2j+1} \oplus y_{2j+1})$ on $n = 4m$ variables achieves $\mathrm{rk}_{\mathbb{Q}} = 2^{2m}$ and $\mathrm{rk}_{\mathbb{F}_2} = 2m + 2$, yielding:
   $$\mathbf{2^{2m} - 2m - 2 \;\le\; \max_{\mathrm{MC}(f) \le m} \mathrm{tor}_2(M_f) \;\le\; 2^{2m} - 1}.$$
   - `1`-AND ($n = 6$, shifted): `tor_2 = 1` (`rk_F2 = 4, rk_Q = 5`);
   - `2`-AND ($n = 8$): **`tor_2 = 10`** (`rk_F2 = 6, rk_Q = 16, sum_v2 = 16`);
   - **`3`-AND ($n = 12$):** **`tor_2 = 56, sum_v2 = 128`** (`rk_F2 = 8, rk_Q = 64`, `v2_hist = {0: 8, 1: 14, 2: 20, 3: 14, 4: 8}` — **5× larger than `ExistsHC(K_6)`'s max `11`, using ONLY 3 AND gates!**).
   - Conversely, because each AND gate introduces at most $2$ $X$-linear projections, $\mathrm{rk}_{\mathbb{Q}}(M_f) \le 2^{2\mathrm{MC}(f)} + 1$, so $\mathrm{tor}_2$ gives at most the logarithmic floor $\mathrm{MC}(f) \ge \frac{1}{2}\log_2(\mathrm{tor}_2(M_f))$.

### 1.2 Theorem 2 — Exact $\mathbb{Z}$-Unimodularity of ALL Read-Once AND/OR/NOT Formulas

On the positive side, Experiment 1 & 5A uncovered a **brand-new, 100%-airtight structural theorem** identifying the *exact* circuit subclasses that stay provably torsion-free:

> **Theorem 2 (Exact $\mathbb{Z}$-Unimodularity of Read-Once Formulas — 0-`sorry` Lean-Ready TODAY!):**
> For **every** Read-Once AND/OR/NOT formula $f : \{0, 1\}^n \to \{0, 1\}$ (each variable appears at most once) and **every** bipartition $(X, Y)$, every nonzero Smith Normal Form invariant factor of $M_f[X, Y]$ over $\mathbb{Z}$ equals **$1$** — i.e., **$\mathrm{tor}_p(M_f[X, Y]) = 0$ for EVERY prime $p$ and EVERY cut!**

**Complete 15-Line Proof:**
1. **Read-Once Forcing Dichotomy:** By induction on tree size, for any Read-Once formula $g(X, Y)$, let $A_0$ ($A_1$) denote "$M_g$ has an all-0 (all-1) row" and $B_0$ ($B_1$) denote "$M_g$ has an all-0 (all-1) column." For a literal, $A_0 \land A_1$ or $B_0 \land B_1$ holds. For $g = g_1 \wedge g_2$ on disjoint variable sets, either $X$ can force $g_1 = 0$ or $g_2 = 0$ (giving $A_0$), or else by IH $Y$ can force BOTH $g_1 = 1$ and $g_2 = 1$ simultaneously (giving $B_1$). Negation swaps $0 \leftrightarrow 1$. Hence **$(A_0 \lor B_1) \land (B_0 \lor A_1)$ ALWAYS holds**!
2. **Unimodular Negation Lemma:** Let $\bar{M}_g = J - M_g$ be the matrix of $\neg g$. Check all 4 combinations of $(A_0 \lor B_1) \land (B_0 \lor A_1)$:
   - **$A_0 \land A_1$ (both an all-0 row $z$ and an all-1 row $o$):** Replacing every row $r_i \mapsto r_o - r_i$ ($i \neq z, o$) and swapping $r_z \leftrightarrow r_o$ is unimodular over $\mathbb{Z}$ $\implies \mathrm{SNF}_{\mathbb{Z}}(\bar{M}_g) = \mathrm{SNF}_{\mathbb{Z}}(M_g)$!
   - **$B_0 \land B_1$:** Identical by transpose!
   - **$A_0 \land B_0$:** Then $\bar{M}_g$ has BOTH an all-1 row (say row $0$) and an all-1 column (col $0$). Subtracting row $0$ from every other row (and col $0$ from every other col) is unimodular and transforms $\bar{M}_g \sim_{\mathbb{Z}} (1) \oplus (-M_{g, >0}) \implies \mathrm{SNF}_{\mathbb{Z}}(\bar{M}_g) = (1) \oplus \mathrm{SNF}_{\mathbb{Z}}(M_g)$!
   - **$A_1 \land B_1$:** Symmetrically, subtracting the all-1 row and col of $M_g$ yields $\mathrm{SNF}_{\mathbb{Z}}(M_g) = (1) \oplus \mathrm{SNF}_{\mathbb{Z}}(\bar{M}_g)$!
3. **Tree Induction:** Literals have $\mathrm{SNF}_{\mathbb{Z}} = (1)$. Disjoint conjunction $g \wedge h$ has $M_{g \wedge h} = M_g \otimes M_h$, whose SNF is the Kronecker product of all-1s SNFs (all 1s!). Negation (and hence $\vee$ via De Morgan) preserves the "all SNF factors equal $1$" property by Step 2. $\blacksquare$

**Empirical Verification:** `13,440 / 13,440` exhaustive monotone Read-Once formulas on $n = 6$ (all 42 Catalan trees × 32 gate assignments × all 10 cuts) + `1,500 / 1,500` random general Read-Once AND/OR/NOT formulas on $n = 8$ had **`0` non-unimodular matrices over $\mathbb{Z}$**! Likewise:
- **ALL `AND`-of-`XOR`s** ($L_1 \wedge \cdots \wedge L_k$, including `f_9^{lock}`'s escaping twin `raw_prod` across all 126 cuts!) have $\mathrm{tor}_p = 0$ everywhere (deduplicated cut matrix is a permutation matrix);
- **`MAJ_n`, `EXACT_{n/2}`, `MOD_4`, `e_2, e_3, e_4`, `WMOD_4_ge2`** all have $\mathrm{tor}_2 = 0$ on ALL cuts;
- **100% Exhaustive ALL $2^{n+1}$ Symmetric Functions** obey a tiny linear ceiling (`max tor_2 = 1, 1, 2, 3, 4` for $n = 4, 6, 8, 10, 12$; hard cap $\le n/2 + 1$);
- **`f_9^{lock}`** (`canonical` & `shifted`) has `max tor_2 = 2` (and `tor_3 = 2`), sharply contrasting with `raw_prod = 0` across all 126 cuts!

---

## 2. Experiment 2 & 5B — Multi-Cut Audit: `Cube_8` Unimodularity, `K4_K4_4e` Reversal, & the `ExistsPM` Zero-Torsion Law

Auditing ALL balanced vertex cuts (`vcut`) and general balanced edge cuts (`ecut` — **100% exhaustive** `126/126` on `Prism_6`, `G6_10e_2tri`; `462/462` on `Octahedron_6`, `Cube_8`; `79–109` on `K_6`, `K4_K4_4e`) reveals a sharp split between **6-vertex graphs** and **8-vertex graphs**:

1. **6-Vertex Multi-Ring Graphs (`4 / 4` Clean Non-Natural Wins for `ExistsHC`!):**
   - **`Prism_6`:** `ExistsHC = 1` on `100%` of vertex cuts (`64%` of all 126 edge cuts) vs. `0%` for `ExistsPM`, `Exists2F`, and all 3 random controls!
   - **`G6_10e_2tri`:** `ExistsHC` `56%` vcuts / `44%` ecuts vs. `0%` for `ExistsPM`, `Exists2F`, `Rand_MonoHC`.
   - **`Octahedron_6` (`462/462` cuts):** `ExistsHC` hits **`max tor_2 = 4`, median `2.0`, mean `1.60` (`73%` nonzero)** — beating `ExistsPM = 0`, `Exists2F` (`max 1, mean 0.12`), `Rand_Unif` (`max 3, med 1.0, mean 0.91`), `Rand_DensHC` (`max 2, mean 0.91`), and `Rand_MonoHC` (`max 1, mean 0.01`)!
   - **`K_6` (`d = 15`, rectangular $128 \times 256$ cuts — `Rand` has `0.00` torsion!):** `ExistsHC` explodes to **`max tor_2 = 11`, median `4.0`, mean `3.65` (`98%` of ecuts; `100%` of vcuts `= 2`, `sum_v2 = 3.0`)** vs. `ExistsPM = 0`, `Exists2F` (`mean 0.11, 8%`), and **`Rand_Unif = Rand_DensHC = Rand_MonoHC = 0.00 (0%!)`**!

2. **8-Vertex Multi-Ring Graphs (`0 / 2` — Brutally Honest Multi-Cut Reversal!):**
   - **`Cube_8` DOES NOT DISAPPEAR ON ANY CUT:** Exact full-$\mathbb{Z}$ SNF across **ALL `462 / 462` balanced edge cuts** proves `ExistsHC(Cube_8)` has **`0 / 462` non-unimodular matrices (`max SNF factor = 1` at EVERY prime $p$!)**, even though its top Möbius coefficient is $c_E = +7$. Meanwhile `Exists2F` achieves `tor_2 = 1` (`11%` ecuts, `32%` vcuts) and `tor_3 = 1` (`23%` vcuts)!
   - **`K4_K4_4e` REVERSES WHEN ROTATED:** Sketch 31's single canonical cut (`V_L = K_4^{(L)}`) hid `Exists2F`'s torsion because keeping each $K_4$ intact collapsed `Exists2F` across the 4 rungs! Rotating to `X = [0, 3, 4, 6, 8, 10, 14, 15]` — which slices `(K4_L, K4_R, Rungs) = (3/6, 3/6, 2/4)`, cutting right through **both $K_4$ cliques** — makes **`Exists2F` explode to `tor_2 = 16, sum_v2 = 19` (`50%` of cuts, $\mathbb{Z}/8$ torsion)** vs. `ExistsHC`'s max `tor_2 = 3` (`9%` of cuts)!

3. **Unexpected Positive Structural Mystery — `ExistsPM` Is `100.000%` Torsion-Free (`0 / 1,664` Cuts Across 9 Graphs!):**
   Across ALL 6 Multi-Ring graphs PLUS 3 extra 8-vertex graphs (`MobiusLadder_8`, `Wheel_8`, and `K_{4,4}` with 24 perfect matchings!), **`ExistsPM` had `tor_2 = 0` AND `tor_3 = 0` on `1,664 / 1,664` balanced edge cuts and `84 / 84` vertex cuts (`0.000%` exceptions)!** Whether `ExistsPM` stays torsion-free on larger non-bipartite graphs (e.g., $K_8$) is a clean open question.

---

## 3. Experiment 3 & 5C — Paul's Cut-Free "Game of Life" Crease Dynamics & Persistent Homology

We built **two completely cut-free ($S_d$-invariant) invariant families** directly on $c : 2^{[d]} \to \mathbb{Z}$:
- **(3A) Persistent `2`-Adic Simplicial & Cubical Homology:** Upward relative cohomology $H^*(K_r^\uparrow; \mathbb{Z})$ ($\delta^2 = 0$ verified; $r = 0$ is exact reduced homology $\tilde{H}_*(\Delta_f; \mathbb{Z})$ for monotone $f$), mod-$2^r$ disappearing-ink support filtration $U_r^\uparrow$, and direct induced cubical subcomplexes $\mathrm{Cub}(V_r) \subset Q_d$ (zero closure!).
- **(3B) Game-of-Life Crease Wave Dynamics ($t = 0..4$):** Directed edge-toggle Jacobian $J_c[e, S] = c(S \cup \{e\}) - c(S)$, symmetric gradient $\tilde{J}_c$, pairwise toggle Gram $W_c = J_c J_c^T$, Hypercube Laplacian Krylov $[c, L_\square c, \dots, L_\square^4 c]$, Adjacency Wave $[c, A_\square c, \dots, A_\square^4 c]$, Hensel `AND`-fold squaring $u^{(t+1)} = u^{(t)} \star_\vee u^{(t)}$ starting from $u^{(0)} = c \bmod 2$, and nonlinear mod-16 cellular automaton collisions $s^{(t+1)} = (s + s \cdot A_\square s + A_\square s) \bmod 16$.

### Brutally Honest Verdict & Theorem 3 (Why Linear Hypercube Dynamics Fail)

**NO tested cut-free Game-of-Life or homology metric simultaneously passes all three filters** ((i) beats BOTH `ExistsPM` and `Exists2F` on all 6 graphs including `Cube_8`, (ii) beats tiny `P/poly` circuits, AND (iii) stays low on `Rand`):

1. **Theorem 3 (Universal Hypercube Krylov Torsion Artifact):** On ANY hypercube $Q_d$ and ANY vector $c \in \mathbb{Z}^{2^d}$, every unordered pair $\{e_1, e_2\}$ of distinct coordinates is traversed twice in $A_\square^2$:
   $$(A_\square^2 c)(S) \;=\; d \cdot c(S) + 2 \sum_{e_1 < e_2} c(S \oplus \{e_1, e_2\}) \;\equiv\; d \cdot c(S) \pmod 2.$$
   Therefore $\mathrm{rk}_{\mathbb{F}_2}([c, A_\square c, A_\square^2 c, \dots, A_\square^T c]) \le 2$ **for every Boolean function $f$ on Earth**, forcing `tor_2 = T - 1 = 3` (`sum_v2 = 5`) on `42 / 43` tested functions! Same for $L_\square = d I - A_\square$. Linear hypercube Krylov torsion measures $Q_d$, NOT $f$.
2. **Toggle Jacobian Unimodularity:** `J_dir` ($d \times 2^d$) had `tor_2 = tor_3 = 0` on **`43 / 43`** functions (every coordinate appearing in a minimal witness gives a $\pm 1$ unit pivot).
3. **`Cube_8` Partial Wins Killed by Other Graphs & Tiny Circuits:**
   - **Upward homology `K_0` Betti sum** ($\sum \tilde{\beta}_k(\Delta_f)$) and **Toggle Gram $W_c$ (`tor_2`)** BOTH beat `ExistsPM` & `Exists2F` on `Cube_8` (`7 > 4 > 1` and `7 > 6 > 0`), **but**: `K_0` loses on `Octahedron_6` (`2F = 5 > HC = 3`) and is annihilated by `Tiny_MAJ` (`462` — wedge of $\binom{11}{5}$ spheres!) and `Rand_DensHC` (`8–9`); `Toggle Gram` loses on `Oct_6` (`9 > 6`), `K_6` (`PM = 14 > HC = 0`), `K4_K4_4e` (`11 > 9`), and is beaten by `Tiny_MAJ = Tiny_Overlap2 = Tiny_Tribes = 11`!
   - **All homology complexes at $d \le 12$ are $\mathbb{Z}$-torsion-free (`tor_2 = tor_3 = 0` everywhere).**
   - **Genuine Geometric Highlight (`Octahedron_6`):** In the direct cubical subcomplex `Cub(V_1)` of raw hidden even creases, `ExistsHC`'s 44 hidden creases form **1 single connected 5-loop shell (`b0 = 1, b1 = 5`)** vs. `Exists2F`'s 12 isolated points (`b0 = 12, b1 = 0`) and `ExistsPM`'s empty set — yet on `Cube_8`, `ExistsHC` has `V_1 = ∅` (`0` hidden even creases!).

---

## 4. Experiment 4 & 5D — Direct `secp256k1` Crossover: `$p$`-Adic Carry Torsion vs. Smart `n = p`

Across our clean prime-order ladder **`p ∈ {43, 67, 79, 97}`** ($y^2 = x^3 + 7$ with prime orders `n = 31, 79, 67, 79`, paired with 100%-Hensel-verified Smart `n = p` curves), exact `2`-adic, `$p$`-adic, and `$n$`-adic SNF reveals a **razor-sharp, theorem-grade separation — with the exact inverse polarity of `ExistsHC` and three crisp boundaries**:

### Theorem 4 (Exact Smart Carry-Torsion Explosion — Catches BOTH `Smart_Phi` AND `Smart_Phi_QuadMix`!)

On the $p \times (p - 1)$ difference matrix $D_k[x, c] = k((x+c)\bmod p) - k(x)$ and the $p \times p$ additive shift matrix $M_k^{\text{shift}}[u, v] = k((u+v)\bmod p)$ of the lifted integer scalar $k(u) \in \{0, \dots, n-1\}$:

1. **Smart `n = p` (`Smart_Phi_Full`, Regime 2):** Since $k(u) = (\alpha u) \bmod p = \alpha u - p \cdot q(u)$ ($\alpha = \varphi(G)^{-1} \bmod p$), the mod-$p$ carry quotient $q(u)$ **vanishes identically over $\mathbb{F}_p$**:
   - $D_k[x, c] \equiv \alpha c \pmod p \implies \mathrm{rk}_{\mathbb{F}_p}(D_k) = \mathbf{1}$, while the integer wraparound carries force full rational rank $\mathrm{rk}_{\mathbb{Q}}(D_k) = p - 1 \implies \mathbf{\mathrm{tor}_p(D_k) = p - 2}$ (`41, 65, 77, 95` on `4/4` primes)!
   - $M_k^{\text{shift}}[u, v] \equiv \alpha u + \alpha v \pmod p \implies \mathrm{rk}_{\mathbb{F}_p} = \mathbf{2}$, $\mathrm{rk}_{\mathbb{Q}} = p \implies \mathbf{\mathrm{tor}_p = p - 2}$ with exact `vp_hist = {0: 2, 1: p-3, 2: 1}` (including **exact $\mathbb{Z}/p^2\mathbb{Z}$ torsion** from $\sum u = \frac{p(p-1)}{2} \equiv 0 \pmod p$)!
2. **Quadratic-Phase `Smart_QuadMix_Full` (Regime 3 — which completely fooled `C_2` and `R_FKLMS` in Sketch 29!):** Since $k(u) = \alpha(u^2 + u + 1) \bmod p$, $D_k[x, c] \equiv \alpha(2 c x + c^2 + c) \pmod p$ collapses to $\mathrm{rk}_{\mathbb{F}_p} = \mathbf{2}$ (and $M_k^{\text{shift}}$ to $\mathrm{rk}_{\mathbb{F}_p} = \mathbf{3}$), while integer wraparound carries force full $\mathrm{rk}_{\mathbb{Q}} \implies \mathbf{\mathrm{tor}_p = p - 3}$ (`40, 64, 76, 94` on `4/4` primes, `vp_hist = {0: 3, 1: p-4, 2: 1}`)! Even on the tiny square split `k_sq` ($X \times X$), `tor_p = 2..6` vs. **`Secp = 0`**!
3. **`Secp` (`y^2 = x^3 + 7`, $n \neq p$) & `Rand_Matched`:** **`tor_p = 0`** across **100% (`4/4` primes)** on `k_sq`, `k_shift`, and `Dk_full`! (Here **high `tor_p` = algebraic mod-$p$ polynomial carry structure = EASY**, while **`tor_p = 0` = pseudorandom = HARD**!)
4. **Repairing 50%-Masked Curves (`Smart_Phi_Mask50` & `Smart_QuadMix_Mask50`, Exp 5D):**
   - **Honest Catch:** Zero-padding invalid ($y$-odd) entries to `0` destroys $\mathrm{rk}_{\mathbb{F}_p}(M_k^{\text{shift}})$ and drops `tor_p` from `p - 2` straight to `0`!
   - **Exact Repair:** Forming the valid-only integer design matrix $A_d = [1, u_i, \dots, u_i^{d-1} \bmod p, k(u_i)]_{u_i \in V}$ (ZERO zero-padding!) immediately recovers **`tor_p(A_2) = 1` on `Smart_Phi_Mask50`** (`4/4` primes) and **`tor_p(A_2) = 0, tor_p(A_3) = 1` on `Smart_QuadMix_Mask50`** (`4/4` primes), while `Secp`, `Smart_RawXY`, and `Rand_Matched` stay **`0` on `A_2, A_3, A_4`** (`4/4` primes)!
5. **Two Unavoidable Honest Boundaries:**
   - **`lsb(k)` & `isValidSecpX`:** **`tor_p = 0` across ALL 7 regimes and ALL 4 primes (`28 / 28`)** (and `tor_2 ∈ {0, 1}` is noise). Reducing `k` mod 2 erases mod-$p$ linearity; `isValidSecpX` is a degree-$\frac{3(p-1)}{2}$ Legendre symbol with full $\mathbb{F}_p$-rank.
   - **`Smart_RawXY` (Regime 1):** **`tor_p = 0` on ALL raw $x$-only matrices (`k_sq, k_shift, Dk_full, A_2..A_4`)** — confirming once again that raw affine $x$-coordinates conceal the $\mathbb{Z}/p^2\mathbb{Z}$ Hensel lift (depth $\Omega(\log p)$). Only when given the **group law itself** (full-range $20 \times 20$ carry matrix $C_{\text{add}}[i, j] = k(P_i) + k(P_j) - k(P_i + P_j) \in \{0, n\}$) does `Smart_RawXY` separate cleanly (`tor_p = 19..20`, `100%` of rank) vs. `Secp` (`tor_p = 0, tor_n = 19`)!

---

## 5. Strategic Next Steps & Prioritized Lean 4 Targets (Future Waves)

1. **Promote `RhoFloor/Torsion/ReadOnceUnimodularity.lean` (~160 LOC, 0-`sorry` ready TODAY!):** Formalize Theorem 2 (Read-Once Forcing Dichotomy + Unimodular Negation Lemma $\implies$ every Read-Once AND/OR/NOT formula has $\mathrm{tor}_p = 0$ for all primes $p$ and all cuts) — our cleanest, most surprising positive theorem from Wave 32A!
2. **Promote `RhoFloor/Torsion/TinyCircuitFalsifications.lean` & `SmartPadicCarryTorsion.lean` (~260 LOC, 0-`sorry` ready TODAY!):** Lock in the exact monotone depth-2 `AC⁰` `Overlap2` factorization ($Z_{\ge 2} D Z_{\ge 2}^T \implies \mathrm{tor}_2 = 2^{k-1} - k$), the `IP_2` & `MC` upper/lower bounds, and the Smart `n = p` `$p$`-adic carry-torsion theorems (`p - 2` / `p - 3`) so future waves never re-test dead `tor_2` avenues for `AC⁰` or `P/poly`.
3. **Open Mystery to Watch (NOT overclaimed):** Why is `ExistsPM` `100%` torsion-free (`0 / 1,664` cuts across all 9 graphs including `K_6`, `K4_K4_4e`, and `K_{4,4}`)? Testing whether a bipartite/non-bipartite matching graph at $n = 8, 10$ ever breaks unimodularity (or whether matching cut matrices satisfy a Tutte/Pfaffian SNF rigidity law) is a crisp standalone math problem.
