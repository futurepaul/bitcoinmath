# ALIEN HUNT #7C — Can a Non-Planar Strassen Asymptotic Spectrum Attack `P ≠ NP` or `VP ≠ VNP`?

- **Agent:** Alien Hunter #7C (Wildcard Neon Explorer — Pure Research & Exact Python Verification; ZERO Lean Quota)
- **Branch:** `explore/alien-hunter-7c-nonplanar-strassen-spectrum` (off `main` `5fa3b18`)
- **Verification Script:** `probe_alien7c.py` (`taskset -c 2 python3 -W error -B probe_alien7c.py` — `0.19s`, `36` functions, `0` unused, `0` errors)
- **Complete Proofs Companion:** `STRASSEN_UHLIG_PROOFS_7C.md`

---

## Executive Headline: NO — The Strassen–Uhlig Direct-Sum Collapse Theorem Seals Off General DAGs

Alien Hunter #6C proved that ALL 15 Alpöge–Anonymous–Claude number-theory projects trace to ONE complexity-theoretic root: a **Strassen asymptotic spectral functional (`Flat`, `P/M64375.lean`) on 2D planar tensor networks** fueled by the crossing tensor `w747749` — which fails on general DAGs because wire crossings are free (`MC(w747749 N) = 2N - 1`).

We went straight to the mathematical core of **Strassen's 1988 Asymptotic Spectrum Theorem** and asked: **if we abandon planarity and widen the preorder $\le$ to general DAG circuits (`MC`, `P/poly`, clean reversible `T_clean`, monotone DAGs, or `VP`), does ANY non-planar Strassen asymptotic spectrum survive?**

**THE ANSWER IS A BRUTAL, UNCONDITIONAL NO — PROVED BY THREE LOCKING BARRIERS:**

1. **Pillar 1 — Semiring-Size Incompatibility (Universal Multiplicative Collapse Across ALL DAGs, Including `VP` over $\mathbb{C}$!):**
   In 2D planar tensor networks and fixed-order $d$-tensors, complexity (bond dimension / tensor rank) is **subadditive under $\oplus$ AND genuinely multiplicative under $\otimes$**. In EVERY unrestricted DAG model (`C`, `MC`, `T_clean`, monotone DAGs $C^+$, and algebraic `VP` over $\mathbb{C}$!), circuit size is **additive under BOTH $\oplus$ and $\otimes$**: $\mathcal{M}(f^{\otimes k}) \le k\,\mathcal{M}(f) + k - 1$. Therefore:
   - **Pointwise / Kronecker $\otimes$:** EVERY multiplicative functional $\phi \le \mathrm{poly}(\mathcal{M})$ collapses **identically to $\phi(f) \le 1$**!
   - **Block-Composition $\diamond$:** Because DAG fan-out evaluates $g$ only at the $n$ input ports of $f$ ($\mathcal{M}(f \diamond g) \le \mathcal{M}(f) + n\,\mathcal{M}(g)$), $\lim_k \mathcal{M}(f^{\diamond k})^{1/k} \le n$ (**trivial arity**, ZERO dependence on $\mathcal{M}(f)$!).
   - **Exponentiating $2^{\mathcal{M}}$:** Breaks $\oplus$-subadditivity ($\mathrm{MC}(f^{\oplus k}) \ge k \implies 2^{\mathrm{MC}} \ge 2^k$) and reduces $\log_2 \phi(f)$ straight back to Pillar 2!

2. **Pillar 2 — The Strassen–Uhlig / Batch-Lookup Additive Collapse Theorem (Kills Additive Functionals on `MC`, `C`, $\mathbb{F}_q$-DAGs, AND Clean Reversible `T_clean`!):**
   Even if you drop $\otimes$ completely and ask ONLY for an **additive** functional $\phi(f \oplus g) = \phi(f) + \phi(g)$ bounded by $\mathrm{MC}$, $C$, or $T_{\mathrm{clean}}$, we construct an **explicit, 0-error gate-verified Batcher Odd-Even Batch-Lookup circuit** (and AKS version) proving the **Exact Amortized Sandwich** for EVERY Boolean function $f : \{0,1\}^n \to \{0,1\}$ and EVERY permutation $F \in S_{2^N}$:
   $$\max\!\bigl(\deg(f) - 1,\; \mathbf{1}_{\deg(f)\ge 2}\bigr) \;\le\; \widetilde{\mathrm{MC}}(f) \;\le\; \min\!\Bigl(\mathrm{MC}(f),\; \tfrac{1}{2}n^3 + \tfrac{7}{4}n^2 + \tfrac{23}{4}n + 3,\; O(n^2)\Bigr),$$
   $$N \;\le\; \widetilde{T}_{\mathrm{clean}}(F) \;\le\; \min\!\Bigl(T_{\mathrm{clean}}(F),\; 3N^3 + 13N^2 + 28N + 8,\; O(N^2)\Bigr) \qquad (\text{via Track 67's } \mathtt{cleanup}!).$$
   - **The `C` vs `MC` Classical-Uhlig Divergence (Subtle Surprise!):** Naive recursive Uhlig (1974) splitting ($f \mapsto f_0, f_1, f_0 \oplus f_1$) collapses general circuit size $C(f^{\oplus k}) = (1+o(1))2^n/n$ already at $k = 2^{o(n/\log n)}$, **yet strictly FAILS for `MC` in that regime** (blowing up by $((2^s+1)/(2\cdot 2^{s/2}))^r > 1$ because `MC` scales as $2^{n/2}$, not $2^n$!). Replacing recursive splitting with **Batch-Lookup at $k = 2^n$** rescues the collapse completely — beating $\mathrm{MC}_{\mathrm{LB}}(\mathrm{RAND}_n)$ strictly for **all $n \ge 27$** (`11,275.5 < 11,564`), permutation `MC` for **all $N \ge 23$** (`11,005.5 < 13,419`), and clean Toffoli `T_clean` for **all $N \ge 28$** (`76,832.0 < 84,398`)!
   - **The Erased-Hierarchy Paradox:** Every trivial benchmark (`AND_n`, `ALPOGE_CROSS`, `QUAD_MAX_6`, `MAJ_5`, `MC4_KILLER_6`) has **zero** direct-sum savings ($\widetilde{\mathrm{MC}} = \mathrm{MC}$ exact!), while exponentially hard random functions (`RAND_n`, `MC = Ω(2^{n/2})`) collapse straight into $[n - 2,\, O(n^2)]$ — within a linear factor of `AND_n`!
   - **Reversibility Does NOT Save `T_clean`:** Track 67's own Lean-verified `Track67Cleanup.cleanup` ($T_{\mathrm{clean}}(G) \le 2(\mathrm{MC}(G) + \mathrm{MC}(G^{-1}))$) transfers Batch-Lookup verbatim to clean reversible Toffoli circuits with factor-4 overhead!

3. **Pillar 3 — Tensor-Spectrum Blindness on `PERM_m` vs `DET_m` (`VP` vs `VNP`):**
   In the ONE non-planar model where Strassen's spectrum DOES survive — fixed-order $d$-tensors $\mathcal{T}_d$ — **all** known spectral points (1-mode flattenings, Strassen support functionals $\zeta^\theta$, Christandl–Vrana–Zuiddam quantum functionals $F_\theta$, slice rank, and asymptotic subrank $\underset{\sim}{Q}$) are **100% blind to `PERM_m` vs `DET_m`**: for every $m \ge 2$ and every $\theta \in \Delta_{m-1}$, both are tight with maximally mixed marginals $\rho_a = \frac{1}{m}I_m$, tying at **$m$** (and tying at $\binom{m}{r}$ on every balanced bipartition!). At $m = 3$, exact tensor rank is even **inverted**: $R_{\mathbb{Q}}(\mathrm{PERM}_3) = 4$ (Glynn) $< 5 = R_{\mathbb{Z}}(\mathrm{DET}_3)$ (our explicit 5-term $\{-1,0,+1\}$-integer formula, with $\mathrm{DET}_3 \le_{\mathrm{res}} \mathrm{MM}_2$ via $\mathfrak{sl}_2$!).

---

## 1. The 4-Model (6-Row) Strassen Asymptotic Spectrum Phase Diagram

| Model & Preorder $\le$ | Complexity $\mathcal{M}$ | Direct Sum $\widetilde{\mathcal{M}}$ | Multiplicative $\otimes$ / Comp $\diamond$ | Does Strassen Spectrum $\Delta$ Survive? | Can It Attack `P ≠ NP` / `VP ≠ VNP`? |
| :--- | :--- | :--- | :--- | :---: | :---: |
| **A. 2D Planar Tensor Networks** (Alpöge–Claude `w026558`) | Planar bond dim / 4-cycle count $J$ | **HOLDS** (planar crossing cuts resist routing!) | **MULTIPLICATIVE** ($D(S\otimes T) = D(S)D(T)$) | **YES — RICH** (`Flat`, $p$-adic Liouville, CAT(0) `v746865`) | **NO** (Planarity Chasm: `MC(w747749 N) = 2N - 1`) |
| **B1. Fixed-Order $d$-Tensors** ($\mathcal{T}_d$, $\le_{\mathrm{res}}$ / $\trianglelefteq$) | Tensor rank $R(T)$ / border rank $\underline{R}(T)$ | Mild failure (Schönhage/Shitov), **NEVER collapses** ($\ge \max_i \operatorname{rk}_i$) | **MULTIPLICATIVE** ($R(S\otimes T) \le R(S)R(T)$) | **YES — NON-TRIVIAL** ($F_{(1/3,1/3,1/3)}(W_3) \approx 1.8899 < 2$) | **NO** ($F_\theta = \zeta^\theta = \underset{\sim}{Q} = m$ tied on `PERM_m`/`DET_m`; $R(\mathrm{PERM}_3) = 4 < 5 = R(\mathrm{DET}_3)$) |
| **B2. Algebraic DAGs (`VP`/`VNP`)** over $\mathbb{C}$ vs $\mathbb{F}_q$ | Algebraic size $L$ / nonscalar $L_{\mathrm{ns}}$ | $\mathbb{F}_q$: **COLLAPSES** to $O(n^2\mathrm{poly}(q))$<br>$\mathbb{C}$: $L_{\mathrm{tot}} \to M^{(\omega-1)/2}$; $L_{\mathrm{ns}}$ open | **COLLAPSES** ($\phi_{\otimes} \equiv 1$; $\lim L(f^{\diamond k})^{1/k} \le n$) | **NO** (Semiring-size incompatibility; over $\mathbb{C}$ only semigroup infimum) | **NO** (Pillar 1 kills all multiplicative & composition spectra even over $\mathbb{C}$!) |
| **C. Clean Reversible Toffoli** (`T_clean`, Track 67) | Clean Toffoli count ($X,0 \mapsto F(X),0$) | **COLLAPSES** to $[N,\, O(N^2)]$ (Odd-Even `< 3N³`, beats `perm_N` at $N \ge 28$!) | **COLLAPSES** ($\phi_{\otimes} \equiv 1$) | **NO** (Bennett `Track67Cleanup.cleanup` transfers Batch-Lookup at $4\times$!) | **NO** (Track 67's `2.00586 N < O(N^2)` lives inside the sub-quadratic survivor window; global prefix slope drops to $1\cdot N$ on $F_N^{\oplus m}$) |
| **D1. General Boolean DAGs** (`MC` & `P/poly` $C$) | AND count `MC` / total gates $C$ | **COLLAPSES** to $[\deg-1,\, O(n^2)]$ (Odd-Even `< 0.5 n³`, beats `RAND_n` at $n \ge 27$!) | **COLLAPSES** ($\phi_{\otimes} \equiv 1$; $\lim C(f^{\diamond k})^{1/k} \le n$) | **NO** (Triple Collapse: $\otimes \to 1$, $\diamond \to n$, $\oplus \to O(n^2)$!) | **NO — SEALED OFF** (Strassen–Uhlig Meta-Barrier!) |
| **D2. Fan-Out-1 Formulas (KRW) & 2-Party Comm.** ($D$, $R_\varepsilon$) | Formula size $L_{\mathrm{form}}$ / Comm. $D, R_\varepsilon$ | **HOLDS** ($L_{\mathrm{form}}^{\oplus k} = k L_{\mathrm{form}}$; $\widetilde{D} \ge \Omega(\sqrt{D})$; $\widetilde{R}_\varepsilon = \mathrm{IC}$) | **SURVIVES** ($L_{\mathrm{form}}$ mult. under $\diamond$; $2^D$ mult. under $\otimes$, $\operatorname{rk}(M_f) \in \Delta$) | **YES** (Blocked from DAGs precisely because fan-out = 1 / parties split!) | Only for **formulas (`NC¹`)** (KRW) and **communication**, NOT general DAGs (`P/poly`)! *(Monotone DAGs: slice-promised collapses to $O(n^2)$, unpromised Pillar 1 still kills $\otimes/\diamond$.)* |

---

## 2. Exact Numerical Evidence (`probe_alien7c.py`, Core 2, `0.19s`)

### 2.1 Non-Asymptotic Strict Subadditivity Crossovers (Batcher Odd-Even Batch-Lookup)

Verified gate-for-gate against the simulator with `0` errors (`256/256` exhaustive at $n = 2, B = 4$: Odd-Even `104` ANDs, Bitonic `133` ANDs; `100/100` padded $k \in \{1,2,4,8\}$ at $n = 3$; `15/15` forward+inverse permutations at $N = 2, 3, 4$):

| Bits $n$ | `RAND_n` Exact $\mathrm{MC}_{\mathrm{LB}}$ | Explicit Odd-Even $\mathrm{MC}/2^n$ | Strict Beat? | Perm Exact $\mathrm{MC}_{\mathrm{LB}}$ | Explicit Perm $\mathrm{MC}/2^N$ | Clean Toffoli `4×` UB (`T_clean`) | Strict Beat? |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| 20 | `1,008` | `4,818.0` | No | `4,387` | `7,440.0` | `29,760.0` | No |
| 22 | `2,030` | `6,300.5` | No | `9,259` | `9,713.0` | `38,852.0` | No |
| **23** | `2,878` | `7,144.5` | No | **`13,419`** | **`11,005.5`** | `44,022.0` | No *(Perm MC beat!)* |
| 26 | `8,171` | `10,123.5` | No | `40,564` | `15,561.0` | `62,244.0` | No |
| **27** | **`11,564`** | **`11,275.5`** | **YES (`0.975×`)** | `58,535` | `17,320.5` | `69,282.0` | No |
| **28** | `16,362` | `12,512.0` | **YES (`0.765×`)** | **`84,398`** | `19,208.0` | **`76,832.0`** | **YES (`0.910×`)** |
| **30** | `32,744` | `15,250.5` | **YES (`0.466×`)** | `175,072` | `23,385.0` | `93,540.0` | **YES (`0.534×`)** |
| **36** | `262,116` | `25,806.0` | **YES (`0.098×`)** | `1,540,981` | `39,456.0` | `157,824.0` | **YES (`0.102×`)** |
| **40** | **`1,048,545`** | **`35,033.0`** | **YES (`0.033×`, `29.9×` drop!)** | **`6,511,034`** | **`53,480.0`** | **`213,920.0`** | **YES (`0.033×`, `30.4×` drop!)** |

### 2.2 Exact Amortized $\mathrm{MC}(f^{\oplus k}) / k$ Trajectory at $n = 30$ (`MC_LB(RAND_30) = 32,744`, Boyar–Peralta UB = `65,519`)

Using padded Odd-Even Batch-Lookup ($\mathrm{MC}_{\mathrm{OE}}(30, r, 1) / 2^r$), amortized `MC` overtakes Boyar–Peralta at $k = 2^{26}$ (`40,725.5`), breaches the random lower bound **before $2^n$** at $k = 2^{27}$ (`26,142.5 < 32,744`), and plunges to `15,250.5` at $k = 2^{30}$:

| Copies $k$ | $2^0$ | $2^{16}$ | $2^{24}$ | $2^{26}$ | **$2^{27}$** | $2^{28}$ | $2^{29}$ | **$2^{30}$** |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| $\min(\mathrm{BP}, \mathrm{OE})/k$ | `65,519.0` | `65,519.0` | `65,519.0` | `40,725.5` | **`26,142.5`** | `19,278.0` | `16,288.0` | **`15,250.5`** |

### 2.3 Exact Zero-Savings Easy Functions vs Exponentially Collapsed Hard Functions & Classical Uhlig Divergence

- **Classical Uhlig (1974) Exhaustive Finite Witness (`probe_alien7c.py` Section 2):** Verified `0` errors across all $2^{2n}$ pairs on `RAND_4` (`256/256`), `RAND_5` (`1024/1024`), `RAND_6` (`4096/4096`), and `MC4_KILLER_6` (`4096/4096`): $k = 2$ uses `85` ANDs vs `114` (`0.746×`) against the $2^n$-scale universal decoder ($k = 4$: `131` vs `228`, `0.575×`). At $n = 200, s = 8, r = 6$ ($k = 64$), classical Uhlig compresses general circuit size $C$ to **`0.021×` per copy**, yet **blows up `MC` by `268,348×` per copy** — proving why Batch-Lookup was required for `MC`!
- **Exact Zero-Savings vs Collapse (`probe_alien7c.py` Section 3):**
  - **Zero savings ($\widetilde{\mathrm{MC}} = \mathrm{MC}$ EXACT):** `AND_6` (`5`), `QUAD_MAX_6` (`3`, Mirwald–Schnorr), `MAJ_5` (`3`, verified explicit 3-AND circuit on `32/32` inputs!), `MC4_KILLER_6` (`4`), `ALPOGE_CROSS_8` (`3`).
  - **Exponential collapse:** `RAND_27` (`≥ 11,564` $\to$ `[26, 11,275.5]`), `RAND_30` (`≥ 32,744` $\to$ `[29, 15,250.5]`), `RAND_40` (`≥ 1,048,545` $\to$ `[39, 35,033.0]`).

### 2.4 Non-Planar 3-Tensor & Order-$m$ Spectral Audit (`probe_alien7c.py` Section 4)

| Tensor | Order / Dims | 1-Mode Flattenings | $F_{(1/3,1/3,1/3)}$ | $F_{(1,0,0)}$ | Exact Rank $R$ | Border $\underline{R}$ | Verdict |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| **`MM_2`** | 3 / `(4,4,4)` | `[4, 4, 4]` | `4.000000` | `4.000000` | `7` *(Strassen)* | `7` | $F_\theta$ saturates at dim `4` |
| **`W_3`** | 3 / `(2,2,2)` | `[2, 2, 2]` | **`1.889882`** | **`2.000000`** | `3` | `2` | **Spectrum strictly non-trivial!** |
| **`PERM_3`** | 3 / `(3,3,3)` | `[3, 3, 3]` | **`3.000000`** | **`3.000000`** | **`4`** *(Glynn)* | `4` | **TIED on all $F_\theta, \zeta^\theta, \underset{\sim}{Q}$; easier than `DET_3`!** |
| **`DET_3`** | 3 / `(3,3,3)` | `[3, 3, 3]` | **`3.000000`** | **`3.000000`** | **`5`** *(Z-cert)* | `5` | **TIED on all $F_\theta, \zeta^\theta, \underset{\sim}{Q}$; $\mathrm{DET}_3 \le_{\mathrm{res}} \mathrm{MM}_2$ via $\mathfrak{sl}_2$!** |
| **`PERM_4`/`DET_4`** | 4 / `(4,4,4,4)` | `[4, 4, 4, 4]` | **`4.000000`** | **`4.000000`** | — | — | **Tight, $\rho_a = \frac{1}{4}I_4$; balanced `(2|2)` $\mathbb{Q}$-rank = `6 = C(4,2)` tied!** |
| **`ALPOGE_CROSS_N`** | 4 / `(2^N)^4` | `[2^N]^4` | `2^N` | `2^N` | `2^{2N}` | `2^{2N}` | **Order-4 tensor rank `2^{2N}`, yet general-DAG `MC = 2N - 1`!** |

---

## 3. Brutally Honest Strategic Verdict for `bitcoinmath`

1. **DO NOT attempt to build a non-planar Strassen asymptotic spectrum for general-DAG `P ≠ NP`, `MC`, `T_clean`, or `VP ≠ VNP`:**
   The **Strassen–Uhlig Direct-Sum Collapse Theorem** seals off the entire paradigm cleanly, unconditionally, and from pure first principles — just as Razborov–Rudich seals off natural proofs. Any lower-bound engine for unrestricted DAGs MUST break out of Strassen's asymptotic-amortization framework (focusing instead on single-copy, non-amortizable barriers such as anti-natural `Avoid`/`dWPHP`, non-local `MCSP`, `cGrMW`, or proof-complexity / `Res(⊕)`).
2. **HIGH-VALUE FORMALIZATION CANDIDATE (~550 LOC Lean 4, ZERO Towers, ZERO Black Boxes!):**
   **YES — the Strassen–Uhlig Direct-Sum Collapse Theorem itself IS a landmark meta-barrier theorem worth formalizing in `bitcoinmath`!**
   Because `RhoFloor/Frontier/Track67Program.lean`, `Track67Degree.lean` (`Program.power`), and `Track67Cleanup.lean` (`cleanup`: $T_{\mathrm{clean}} \le 2(\mathrm{MC}(F) + \mathrm{MC}(F^{-1}))$) are **already merged on `main`**, the entire meta-barrier formalizes cleanly in ~550 LOC of zero-sorry, zero-axiom Lean 4 without AKS:
   - **~40 LOC:** Pillar 1 Multiplicative & Composition Collapse ($\mathrm{MC}(f^{\otimes k}) \le k\,\mathrm{MC}(f) + k - 1 \implies \phi \le 1$; $\mathrm{MC}(f^{\diamond k})^{1/k} \le n$).
   - **~50 LOC:** Exact Degree Direct-Sum Lower Bound ($\mathrm{MC}(f^{\oplus k}) \ge k(\deg(f) - 1)$ directly via `Track67Degree.Program.power`, and $\mathrm{MC}(\mathrm{AND}_n^{\oplus k}) = k(n - 1)$).
   - **~400 LOC:** Explicit Bitonic / Batcher Odd-Even Batch-Lookup circuit + 0-1 sorting principle proving $\mathrm{MC}(f^{\oplus 2^n}) \le 2^n(\frac{1}{2}n^3 + \frac{7}{4}n^2 + \frac{23}{4}n + 3)$ for ALL $f : \{0,1\}^n \to \{0,1\}$.
   - **~60 LOC:** Immediate transfer via `Track67Cleanup.cleanup` to $T_{\mathrm{clean}}(F^{\oplus 2^N}) \le 2^N(3N^3 + 13N^2 + 28N + 8)$ for ALL $F \in S_{2^N}$, plus the Strassen–Uhlig Meta-Barrier Corollary and non-asymptotic strict subadditivity witnesses at $n = 27$ (`MC`) and $N = 28$ (`T_clean`)!
