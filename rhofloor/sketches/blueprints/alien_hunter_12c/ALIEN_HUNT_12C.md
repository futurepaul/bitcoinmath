# Alien Hunter #12C — Steal Fire From Catalytic Space & Borrowed-Catalyst Compression

- *Executive Debrief for Paul · Branch `explore/alien-hunter-12c-catalytic-wires-reversible-diagonalization`*
- *Complete proofs & counterexamples:* `CATALYTIC_PROOFS_12C.md` (`Theorems 12C-1A..3C`)
- *Core-2 verified script:* `probe_alien12c.py` (`ALL 5 PROBE SUITES PASSED WITH ZERO ERRORS`, `0 / 29` unused top-level `def`s, run via `taskset -c 2 python3 -W error -B`)

---

## Executive Verdict (Brutally Honest, Zero Hype)

1. **Probe 1 (Borrowed Dirty Catalysts vs. Track 67 `2N` / `3N`) — FOUR CLEAN HITS + TWO HARD CEILINGS:**
   - **Borrowed dirty catalysts NEVER beat clean `0`-ancillas in Toffoli count** (`Theorem 12C-1A(1)`): $T_{\mathrm{clean}}(F) = T_{\mathrm{mixed}}(F) \le T_{\mathrm{dirty}}(F) \le T_0(F)$. Track 67's `borrowed_mixed` specialization ($\tau := 0^b$) ALREADY kills arbitrary borrowed dirty catalysts at the exact same lower bound. OpenAI's `ET24` borrowed-catalyst `Tag(h, h)` gates are *approximate* spectral-gap tensor networks (`ET24` Eq. 8.1), not exact zero-error reversible circuits.
   - **HOWEVER, clean ancillas STRICTLY beat arbitrary dirty catalysts** (`Theorem 12C-1A(2–3)`): our 10-line degree-2 linear-independence proof establishes unconditionally for **arbitrarily many** dirty catalyst wires $b \ge 0$:
     $$T_{\mathrm{clean}}(C^3 X) = 3 \;<\; 4 = T_{\mathrm{dirty}}(C^3 X) \;<\; \infty = T_0(C^3 X)$$
     and even on the **even permutation** $C^3 X^{(2)}$ ($N = 5$), $T_{\mathrm{clean}} = 3 < 4 = T_{\mathrm{dirty}} = T_0$ (borrowing $y_1 \oplus y_2$ as a dirty catalyst).
   - **Instant 5-line `2N - 3` lower bound for ALL $N \ge 3$ (`Theorem 12C-1B`):** $\mathbb{F}_{2^N}$ inversion $\mathrm{Inv}_N(x) = x^{2^N - 2}$ satisfies exact univariate Frobenius Degree–Order Duality $\deg_Y(f) = N - \mathrm{ord}_{\mathbb{F}_{2^N}}(f) \implies \deg_X(f) + \deg_Y(f) \ge N$, yielding $T_{\mathrm{clean}}(\mathrm{Inv}_N) \ge 2N - 3$ for **all** $N \ge 3$ (zero tags, zero codes, extremal for pure degree!).
   - **EXPLICIT `3.00×` Improvement Above `2N` Over Track 67 (`Theorem 12C-1C`):** Replacing Track 67's rate-$1/8$ tag code and power-of-2 field rounding by explicit high-rate RS ($29/50$) + greedy binary GV ($n_{\mathrm{in}} = \lceil 5m/2\rceil$, certified for all $m \ge 1$ by the exact integer inequality $7^{35} < 6^{30} \cdot 2^{21}$) + $u = r + k + 2$ raises Track 67's uniform bound from $2N + 3\lfloor N/512\rfloor - 2$ (`131,454` at $N = 65{,}536$) unconditionally to
     $$T_{\mathrm{clean}}(F_N^{(2)}) \ge 2N + 9\lfloor N/512\rfloor - 2 \qquad (\mathbf{132{,}222}\text{ at } N = 65{,}536\text{; } \forall N \ge 65{,}536)$$
     (and $2N + 8\lfloor N/512\rfloor - 2$ using only Track 67's own `many_rows` inequality!).
   - **WHY `3N - 10` Cannot Be Closed by Degree or Linearized Moore Detectors (`Theorem 12C-1D`):**
     - `Track67Flags.two_end` has a **universal hard ceiling of $3N - 6$** even for Kolmogorov-random permutations (every 2-plane has $\mathrm{MC}_X = N - 3$ and its 4-point image has $\mathrm{MC}_Y \le N - 2$).
     - Linearizing $k$-cheapness into $\Lambda^d(U)$ ($\dim U \le 2k$) has a **hard information-theoretic ceiling of $(1 + \frac{1}{2}\log_2 5) N \approx 2.160964 N$** (and we **falsified** the degree-shrinking conjecture $\dim U_{\mathrm{lead}} \le 2k - d + 2$ via explicit Boolean-idempotence $x_i^2 = x_i$ witnesses at $(4,4) \to 7 > 6$ and $(5,5) \to 8 > 7$!). Reaching $2.5 N$ or $3N - 10$ explicitly requires a non-linearized hitting set against $2^{O(N^2)}$ nonlinear `MC` circuits inside $\mathrm{RM}(N - 4, N)^\perp$.

2. **Probe 2 (Sub-$n^3$ Exact Amortized Boolean & Reversible Batching) — BOMBSHELL `O(n^3) → O(n^2)` COLLAPSE!**
   - **Track 72's $O(n^3)$ universal Strassen–Uhlig ceiling drops by a FULL FACTOR OF $n$ to $O(n^2)$** in **ALL THREE MODELS** (`MC`, `T_clean`, and unrestricted `B_2`!):
     - **Explicit Zero-AKS Algebraic Circuit (`Theorem 12C-2A` — `MC` & `T_clean`):** Viewing ANY $n$-bit function $f$ OR full $n$-bit permutation $F$ as a single degree-$< 2^n$ polynomial $P_F \in \mathbb{F}_{2^{n+1}}[X]$ and evaluating $M = 2^n$ arbitrary inputs via **Subproduct-Tree + Char-2 Frobenius Newton (`A · B^2`, squaring is `0` `AND`s!) + Exact Tellegen-BLS Transpose** uses **EXACTLY $(3n + \frac{5}{2}) 2^n - 8$** variable multiplications in $\mathbb{F}_{2^{n+1}}$ (all `n` output bits of a permutation in ONE pass!).
     - Paired with our **elementary 4-line Kronecker–Winograd multiplier** ($\mu_2(m) \le (2\lceil m/s\rceil - 1)\mu_2(k) = O(m \cdot 4^{\log^* m})$, ZERO AKS and ZERO AG codes!), this yields $\tilde{M}(f), \tilde{T}_{\mathrm{clean}}(F) = O(n^2 \cdot 4^{\log^* n})$ — **ALREADY strictly beating Track 72's concrete `T_clean` ceiling for EVERY $n \ge 29$ (`198,450 < 213,920` at $n = 40$!) and `MC` ceiling for EVERY $n \ge 70$** (`5.4×` smaller for `T_clean` at $n = 255$)! Paired with Chudnovsky–Chudnovsky ($\mu_2(m) = O(m)$), it achieves exact **$\tilde{M}(f), \tilde{T}_{\mathrm{clean}}(F) = O(n^2)$**!
     - **AKS Sorting Network (`Theorem 12C-2B` — `B_2`):** Replacing Batcher sort by AKS drops unrestricted $\tilde{C}_{B_2}(f)$ and $\tilde{C}_{B_2}(F)$ to **$O(n^2)$**, whereas naive 1-bit radix sorting (verified via our conflict-free Two-Butterfly stable partition!) stalls at $\Theta(n^3)$.
   - **Flagship Multi-Output Functions (`Theorems 12C-2C & 12C-2D`):**
     - `CyclicShift_n` is **ALREADY $\Theta(n)$ at $J = 1$** in `MC` and `T_clean`; in `B_2`, bucketing/sorting by the $(\log_2 n)$-bit shift $a^{(j)}$ cannot beat $\Omega(n \log n)$ (adversarial overflow or $\Omega(J n \log J)$ routing), leaving OpenAI's $O_\varepsilon(n (\log n)^{1/2 + \varepsilon})$ undefeated.
     - `Mul_n` satisfies exact $\mathrm{MC}(\mathrm{Mul}_n^{\oplus J}) \ge J(2n - 1)$ in unrestricted semantic `MC` (so **$\tilde{M}(\mathrm{Mul}_2) = 3$ exactly**!), and our **3-line Plotkin Polar-Rank Averaging Theorem** proves $\mathrm{qMC}(\mathbb{F}_{2^k}^{\oplus J}) \ge 2k(1 - 2^{-k}) J$ even for **non-bilinear** quadratic circuits (giving **$\mathrm{qMC}(\mathbb{F}_4^{\oplus J}) = 3 J$ exactly**!).

3. **Probe 3 (Cook–Mertz Catalytic Replay vs. Track 74's Williams Easy-Witness Wall) — SHARP NEGATIVE WALL:**
   - Cook–Mertz's 3-register catalytic `TreeEval` compresses **space** to $O(b + h\log b)$ while **blowing up time** to $\Theta((4(q - 1))^h) \ge (8b)^h$ (`Theorem 12C-3A`, verified `813 = 1 + 28 + 28^2` calls with 100% dirty-register restoration over $\mathbb{F}_8$).
   - By BCKLS's 3-line disjoint-path bound, $\mathrm{CSPACE}(s) \subseteq \mathrm{ZPTIME}(2^{O(s)}) \subseteq \mathrm{SIZE}(2^{O(s)})$ (`CL ⊆ ZPP ⊆ P/poly`), so catalytic compression produces genuine non-relativizing separations against **time** (`DSPACE[s] ⊄ DTIME[o(s^2 / log s)]`, Williams STOC 2025), **NOT** against `NP ⊄ SIZE[n^k]`: direct Cook–Mertz replay makes `CAPP` strictly slower (`+57.69` bits even at depth $\log_2 n$), and Williams STOC 2025 on an Easy Witness yields $\mathrm{NTIME}[n^c] \subseteq \mathrm{NSPACE}[\widetilde{O}(n^{(c+k)/2})]$ whose reverse time simulation $2^{\widetilde{O}(n^{(c+k)/2})} \gg n^c$ fails to close the diagonalization loop (`Theorem 12C-3C`).

---

## Probe 1 Report — Borrowed Catalysts & Track 67 Reversible Toffoli Frontier

### Table 1A: Exact Reversible & Borrowed-Catalyst Toffoli Counts (`probe_alien12c.py` Probe 1A)

| Permutation $F$ | Width $N$ | Parity | $T_{\mathrm{clean}}$ (Clean Ancillas) | $T_{\mathrm{dirty}}$ (Dirty Catalysts Only) | $T_0$ (Ancilla-Free) | Verified States `(x, τ)` |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| **$C^2 X$ (Toffoli)** | 3 | Odd (on 3b) | **1** (`0` anc) | **1** (`0` cat) | **1** | `8 / 8` exact |
| **$C^3 X$ (`Theorem 12C-1A`)** | 4 | **Odd** | **3** (exact, `1` clean) | **4** (exact $\forall b \ge 1$, `1` dirty) | **$\infty$** | `16` clean / `32` dirty |
| **$C^3 X^{(2)}$ (Double-Target)** | 5 | **Even** | **3** (exact, `1` clean) | **4** (exact $\forall b \ge 0$) | **4** (borrows $y_1 \oplus y_2$) | `32 / 32` exact |
| **$C^4 X$** | 5 | **Odd** | **5** (`2` clean) / **6** (`1` clean + borrow $x_0$) | **8** (`2` dirty) / **10** (`1` dirty + borrow $x_0$) | **$\infty$** | `32, 32, 128, 64` exact |
| **Track 67 4-Bit 3-Cycle** | 4 | **Even** | **4** (`1` clean) | **8** (`1` dirty) | $\ge 4$ (even) | `16` clean / `32` dirty |
| **$\mathrm{Inv}_4$ ($\mathbb{F}_{16}$ Inversion)** | 4 | **Odd** ($7$ swaps) | $\ge 5$ (`2N - 3`, `Thm 12C-1B`) | $\ge 5$ (`borrowed_mixed`) | **$\infty$** | All `65,534` $f$ checked |

### Table 1B: Unconditional Clean Toffoli Lower Bounds & Structural Ceilings (`probe_alien12c.py` Probe 1B)

| Construction / Ceiling | Uniform? | Bound on $T_{\mathrm{clean}}(F_N)$ | Value at $N = 65{,}536$ | Excess Over $2N$ | Status / Wall |
| :--- | :---: | :---: | :---: | :---: | :--- |
| **$\mathrm{Inv}_N$ ($\mathbb{F}_{2^N}$ Inv., `Thm 12C-1B`)** | **Poly-time ($\forall N \ge 3$)** | $2N - 3$ | `131,069` | $-3$ | 5-line proof; extremal for pure $\deg_X + \deg_Y$ |
| **Track 67 `uniformPerm` (`BRIEF.md`)** | **Poly-time ($N \ge 65536$)** | $2N + 3\lfloor N/512\rfloor - 2$ | `131,454` | `384` ($1.00\times$) | Rate-$1/8$ tag code + power-of-2 `width(r+k+2)` |
| **Our $F_N^{(1)}$ (`Thm 12C-1C`, `many_rows`)** | **Poly-time ($N \ge 65536$)** | $2N + 8\lfloor N/512\rfloor - 2$ | **`132,094`** | **`1,024` ($2.67\times$)** | Zero Stirling; $8^{88} < 7^{77} \cdot 2^{48}$ (`room ≥ 9379`) |
| **Our $F_N^{(2)}$ (`Thm 12C-1C`, mode bound)** | **Poly-time ($N \ge 65536$)** | **$2N + 9\lfloor N/512\rfloor - 2$** | **`132,222`** | **`1,152` ($3.00\times$)** | Exact $7^{35} < 6^{30} \cdot 2^{21}$ (`room ≥ 780, dist ≥ 570`) |
| **Existential GV Tag Code (1-Sided Moore)** | Non-uniform | $2N + 0.036 N - 2$ | `~133,430` | `~2,360` ($6.1\times$) | Capped by tag ECC rate + column count $\binom{N}{\le k+1}$ |
| **Linearized Subspace / Moore Ceiling (`Thm 12C-1D`)** | Info-theoretic | $\le (1 + \frac{1}{2}\log_2 5) N \approx \mathbf{2.160964 N}$ | — | $\le 0.160964 N$ | Hard wall: $\binom{2k}{k} \le \dim \mathrm{RM}(r, N)$; `2k-d+2` falsified! |
| **Track 67 `two_end` Universal Ceiling (`Thm 12C-1D`)** | Any perm (even random!) | **$\le 3N - 6$** ($\le 3N - 7$ non-APN) | — | $\le N - 6$ | 2-plane $\mathrm{MC}_X = N-3 \implies$ 4-pt image $\mathrm{MC}_Y \le N-2$ |

---

## Probe 2 Report — Sub-$n^3$ Exact Amortized Boolean & Reversible Batching

### Table 2A: Head-to-Head vs. Track 72 — Elementary Tellegen-BLS + Kronecker–Winograd (`probe_alien12c.py` Probe 2A)

Verified exact field-multiplication count $Q(n) = (3n + 2.5) 2^n - 8$ on $n = 2, 3, 4, 5$ (`26, 84, 224, 552` $\mathbb{F}_{2^{n+1}}$-mults) for random permutations and adversarial repeated queries, plus concrete Kronecker–Winograd `Mul_m` circuits ($m = 5, 6, 8, 10, 16$). Elementary crossover vs. Track 72: **`T_clean` beats Track 72 for ALL $n \ge 29$; `MC` beats Track 72 for ALL $n \ge 70$!**

| Width $n$ | $\mu_2^{\mathrm{KW}}(n+1)$ | **Our Elem. $\tilde{M}(f), \tilde{M}(F)$** | Track 72 $\tilde{M}(f)$ | **Our Elem. $\tilde{T}_{\mathrm{clean}}(F)$** | Track 72 $\tilde{T}_{\mathrm{clean}}(F)$ | Ratio (`T72 / Ours`) |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `28` | `228` | `19,722.0` | `12,512.0` | `78,888.0` | `76,832.0` | `0.97×` |
| **`29`** | `234` | `20,943.0` | `13,836.0` | **`83,772.0`** | `84,912.0` | **`1.01×` (`T_clean` wins!)** |
| **`40`** | `405` | `49,612.5` | `35,033.0` | **`198,450.0`** | `213,920.0` | **`1.08×` (beats `BRIEF.md`!)** |
| `64` | `774` | `150,543.0` | `138,611.0` | **`602,172.0`** | `841,472.0` | **`1.40×`** |
| **`70`** | `840` | **`178,500.0`** | `180,480.5` | **`714,000.0`** | `1,094,660.0` | **`1.53×` (BOTH win!)** |
| `128` | `1,560` | **`602,940.0`** | `1,077,987.0` | **`2,411,760.0`** | `6,508,032.0` | **`2.70×` (`MC`: `1.79×`)** |
| `255` | `3,048` | **`2,339,340.0`** | `8,405,950.5` | **`9,357,360.0`** | `50,596,590.0` | **`5.41×` (`MC`: `3.59×`)** |

### Table 2B: Master Amortized Complexity Map Across Models & Flagship Functions (`Theorems 12C-2A..2D`)

| Target Function / Class | Single-Copy (`B_2` / `MC` / `T_clean`) | **Amortized `B_2` ($J \to \infty$)** | **Amortized `MC` ($J \to \infty$)** | **Amortized `T_clean` ($J \to \infty$)** | Exact Mechanism / Wall |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **Arbitrary $n$-bit $f$ or Perm $F$** | $\Theta(2^n/n)$ / $\Theta(2^{n/2})$ / $\Theta(2^n/n)$ | **$O(n^2)$** *(AKS, `Thm 12C-2B`)* | **$O(n^2)$** *(Tellegen-BLS + CC; $O(n^2 4^{\log^* n})$ elem., `Thm 12C-2A`)* | **$O(n^2)$** *(Bennett + Tellegen-BLS; beats T72 $\forall n \ge 29$!)* | Naive 1-bit Two-Butterfly radix stays $\Theta(n^3)$; sub-$n^2$ general lookup open |
| **`CyclicShift_n`** (`(x, a) ↦ shift_a(x)`) | $O_\varepsilon(n(\log n)^{1/2+\varepsilon})$ / $\Theta(n)$ / $\Theta(n)$ | **$O_\varepsilon(n(\log n)^{1/2+\varepsilon})$** *(OpenAI `DFT24`)* | **$\Theta(n)$** *(already at $J=1$ via 1-hot + CC!)* | **$\Theta(n)$** *(already at $J=1$ via Bennett!)* | Bucketing by $a$ fails in `B_2`: $\Omega(n\log J)$ routing or $\Omega(Jn^2)$ bucket overflow |
| **`Mul_n` over $\mathbb{F}_2$** | $O_\varepsilon(n(\log n)^{1/2+\varepsilon})$ / $\Theta(n)$ / — | **$O_\varepsilon(n(\log n)^{1/2+\varepsilon})$** *(bilinear $\Omega(n\sqrt{\log n})$ uniform in $J$!)* | **$2n - 1 \le \tilde{M} \le O(n)$** (`Mul_2`: **exact `3`**!) | N/A (not a bijection) | Degree-2 ANF span gives $\mathrm{MC}(\mathrm{Mul}_n^{\oplus J}) \ge J(2n-1)$ unconditionally! |
| **$\mathbb{F}_{2^k}$ Multiplication (`qMC`)** | `GF(4)=3`, `GF(8)=6`, `GF(16)=9` | — | **$\mathrm{qMC} \ge 2k(1-2^{-k}) J$** (`GF(4)`: **exact `3J`**!) | — | 3-line Plotkin polar-rank averaging kills all non-bilinear `qMC` amortization on $\mathbb{F}_4$! |

---

## Probe 3 Report — Catalytic Replay (`Cook–Mertz`) vs. Track 74's Williams Easy-Witness Wall

Verified on Core 2 (`probe_alien12c.py` Probe 3):
- **3-Register Cook–Mertz `TreeEval` ($\mathbb{F}_8, b = 2$):** `64/64` ($h = 1$, exact `29` calls) and `25/25` ($h = 2$, exact `813 = 1 + 28 + 28^2` calls) dirty states 100% restored identically.
- **BCKLS Disjoint-Path Counting ($K = 4, c = 4$):** all `16` trajectories pairwise disjoint in configuration space, $\mathbb{E}_\tau[T(\tau)] = 4.0 \le K$.

### Table 3C: Catalytic Replay vs. Track 74 Easy-Witness Audit ($n = 4096$, Target $\mathrm{SIZE}[n^4] \implies S_{\mathrm{wit}} = 2^{48}$)

Here `CM-CAPP` adds even a minimal $\mathrm{NC}^1$-depth ($d = \log_2 n = 12$) Cook–Mertz witness-replay blowup $28^{12} = 2^{+57.69}$, and `W25-NSPACE` is the conditional space $\widetilde{O}(S_{\mathrm{wit}} + \sqrt{T(n) \cdot S_{\mathrm{wit}}})$ obtained by applying Williams (STOC 2025) $\mathrm{TIME}[t] \subseteq \mathrm{SPACE}[\sqrt{t\log t}]$ to the easy-witness verifier.

| Complexity Class | $\ell = \log_2 T$ | Direct `CAPP` ($\log_2$ Time) | **Cook–Mertz `CM-CAPP` ($\log_2$ Time)** | **Williams '25 `NSPACE` ($S_{\mathrm{sim}}$)** | Reverse `NTIME` ($2^{S_{\mathrm{sim}}}$) | Contradicts Hierarchy? |
| :--- | :---: | :---: | :---: | :---: | :---: | :--- |
| **`NP` ($n^3$)** | `36.0` | `78.0` | **`135.7`** *(strictly worse!)* | $2^{48.0}$ *(no saving)* | $2^{2^{48}}$ | **NO** (both walls fail) |
| **`NP` ($n^4$)** | `48.0` | `89.1` | **`146.8`** *(strictly worse!)* | $2^{48.0}$ *(no saving)* | $2^{2^{48}}$ | **NO** (both walls fail) |
| **`NP` ($n^6$)** | `72.0` | `111.5` | **`169.2`** *(strictly worse!)* | $2^{60.0}$ *(compresses space!)* | $2^{2^{60}} \gg 2^{72}$ | **NO** (loop stays open!) |
| **`NP` ($n^{12}$)** | `144.0` | `180.0` | **`237.7`** *(strictly worse!)* | $2^{96.0}$ *(compresses space!)* | $2^{2^{96}} \gg 2^{144}$ | **NO** (loop stays open!) |
| **`NQP` ($2^{(\log n)^4}$)** | `20736.0` | **`20640.0`** (`< ell`) | **`20697.7`** (`< ell`) | $2^{10392.0}$ | $2^{2^{10392}}$ | **YES** (direct `CAPP` only!) |
| **`NEXP` ($2^n$)** | `4096.0` | **`4080.0`** (`< ell`) | **`4137.7`** *(breaks at $n=4096$!)* | $2^{2072.0}$ | $2^{2^{2072}}$ | **Direct YES / CM breaks!** |

**Where Catalytic Compression DOES Give Genuine Non-Relativizing Separations:**
- **Time-vs-Space (Williams STOC 2025 via Cook–Mertz):** $\mathrm{DTIME}[t] \subseteq \mathrm{DSPACE}[O(\sqrt{t\log t})] \implies \mathrm{DSPACE}[s] \not\subseteq \mathrm{DTIME}[o(s^2 / \log s)]$.
- **Catalytic Upper Bounds (BCKLS 2014):** $\mathrm{TC}^1 \subseteq \mathrm{CL} \subseteq \mathrm{ZPP} \subseteq \mathrm{P}/\mathrm{poly}$ (cannot separate `CL` from $\mathrm{P}/\mathrm{poly}$).

---

## Shortlist of 3 Unconditional, Zero-Sorry-Ready Lean 4 Formalization Targets

1. **`SubCubicAmortizedBLS.lean` (Highest Impact — Beats Track 72's Headline Theorem by a Full Factor of $n$!):**
   - Formalize the **Tellegen-BLS + Char-2 Frobenius Newton** multipoint evaluation identity (`Theorem 12C-2A`: exact $(3n + \frac{5}{2}) 2^n - 8$ multiplications in $\mathbb{F}_{2^{n+1}}$) + our **4-line Kronecker–Winograd recurrence** $\mu_2(m) \le (2\lceil m/s\rceil - 1)\mu_2(k)$, dropping Track 72's `Track72Collapse` ceiling from $O(n^3)$ to $O(n^2 \cdot 4^{\log^* n})$ (elementary, zero AKS, zero AG codes) and strictly improving Track 72's concrete `T_clean` bound at every $n \ge 29$ (`198,450 < 213,920` at $n = 40$)!
   - Also bundle the **3-line Plotkin Polar-Rank Averaging Theorem** (`Theorem 12C-2D(2)`: $\mathrm{qMC}(\mathbb{F}_{2^k}^{\oplus J}) \ge 2k(1 - 2^{-k}) J$, giving exact $\mathrm{qMC}(\mathbb{F}_4^{\oplus J}) = 3 J$) and the **Degree-2 ANF Direct-Sum Theorem** (`Theorem 12C-2D(1)`: $\mathrm{MC}(\mathrm{Mul}_n^{\oplus J}) \ge J(2n - 1)$, exact $\tilde{M}(\mathrm{Mul}_2) = 3$)!

2. **`Track67TripledAndCatalyticSep.lean` (Cleanest Direct Upgrade to Track 67 — ~200 LOC):**
   - **(a) `3.00×` Track 67 Excess Upgrade (`Theorem 12C-1C`):** Wire our explicit high-rate RS + greedy GV inner code (certified for all $m \ge 1$ by `norm_num` on $7^{35} < 6^{30} \cdot 2^{21}$ and $8^{88} < 7^{77} \cdot 2^{48}$) directly into `Track67Parameters.layout_of_room`, proving $T_{\mathrm{clean}}(F_N^{(2)}) \ge 2N + 9\lfloor N/512\rfloor - 2$ (and zero-Stirling $2N + 8\lfloor N/512\rfloor - 2$) for all $N \ge 65{,}536$!
   - **(b) Exact Clean vs. Dirty Catalytic Separation (`Theorem 12C-1A`):** Formalize the 10-line rank-nullity proof that $T_{\mathrm{clean}}(C^3 X) = 3 < 4 = T_{\mathrm{dirty}}(C^3 X) < \infty = T_0(C^3 X)$ for arbitrarily many dirty wires $b \ge 0$, plus the even permutation $C^3 X^{(2)}$ ($3 < 4 = T_0$), AND the universal `two_end` ceiling `3N - 6` (`Theorem 12C-1D(1)`).

3. **`GF2NInversionDualityAndCookMertz.lean` (Ultra-Clean Pure-Algebra Gem — ~120 LOC):**
   - **(a) 5-Line `2N - 3` Lower Bound (`Theorem 12C-1B`):** Prove univariate Frobenius Degree–Order Duality $\deg_X(f) + \deg_Y(f) \ge N$ for $\mathrm{Inv}_N(x) = x^{2^N - 2}$ over $\mathbb{F}_{2^N}$, immediately instantiating `Track67Flags.two_end` to get $T_{\mathrm{clean}}(\mathrm{Inv}_N) \ge 2N - 3$ for all $N \ge 3$!
   - **(b) Cook–Mertz Finite-Field Catalytic Identity & BCKLS Disjoint-Path Lemma (`Theorems 12C-3A & 12C-3B`):** Prove $\sum_{s \in \mathbb{F}_q^\times} g(s) = g(0)$ for $\deg g < q - 1$ over $\mathbb{F}_{2^k}$, exact 3-register catalytic restoration with call count $\sum_{i=0}^h (4(q-1))^i$, and the 3-line BCKLS average-time bound $\mathbb{E}_\tau[T(\tau)] \le K$!
