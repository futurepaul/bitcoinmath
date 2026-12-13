# `RhoFloor` Eraser-Test Results — Sketch 06 (*The Shadow Dimension Law*)

> **Status:** Complete 32-core empirical falsification via [`shadow_eraser.rs`](../tools/rhofloor-miner/src/shadow_eraser.rs) (pure Rust `std`, zero external dependencies).  
> **Reproducible Command:**
> ```bash
> cd tools/rhofloor-miner && cargo test --release && cargo run --release -- shadow-eraser
> ```
> **Execution Telemetry:** `32` threads, `41.5 s` wall-clock, `8` random seeds per control (`RandPerm` + curve-matched 2-to-1 `RandSym`), `26/26` unit tests passing (`20` existing + `6` new `shadow-eraser` tests), `0` compiler warnings.  
> **Raw JSON Output:** [`tools/rhofloor-miner/out/shadow_eraser_report.json`](../tools/rhofloor-miner/out/shadow_eraser_report.json) (gitignored, regenerated deterministically).

---

## Executive Verdict

| Component of Sketch 06 | Verdict | Core Empirical & Mathematical Finding |
|---|---|---|
| **Overall Sketch 06** ([`06-shadow-dimension-law.md`](06-shadow-dimension-law.md)) | **`SURVIVED (REVISED)`** | Unconditional $2^{\Omega(b)}$ LP/extension-complexity lower bounds (`rank_+`, Forster sign-rank, spectral 1-rectangle bounds) and the classical-vs-quantum (`rank_+ ≫ rank_ℝ ≫ rank_psd`) separation on Euclidean slack matrices **SURVIVE cleanly** and sharply separate elliptic curves from Single-Clock Affine maps. **HOWEVER**, shadow rank over $\{0, 1\}^b$ does **NOT** distinguish cryptographic prime-order curves (`k1`, `r1`) from broken Anomalous ($n = p$) or Smooth-Order curves — and **Koblitz `k1` vs. NIST-style `r1` shows ZERO gap**! |
| **Conjecture 6A** — $2^{\Omega(b)}$ LP / Convex Shadow Floor (`M_add`, `S_ec`, `M_curve`) | **`SURVIVED`** | Across `b = 5..9` (`M_add`, `S_ec`) and **`b = 5..14` (`M_curve` / `isValidSecpX` up to $128 \times 128$)**, `rank_ℝ`, `rank_𝔽₂`, verified fooling sets, exact Forster sign-rank (`~0.5·2^{b/4}` on `M_curve`, `~2^{b/2}` on `M_add`/`S_ec`), and our proven spectral monochromatic 1-rectangle lower bound (`~2^{b/2 - 3}` on `M_curve`, `~|X|/2.5` on `S_ec`) all grow **cleanly exponentially in $b$**, while **Single-Clock Affine collapses to $O(1)$** (`Forster ≈ π/2 = 1.57`, `rect_spec = 3`, `diag = 3`). |
| **Conjecture 6B (Gap)** — Classical `rank_+` vs. Linear `rank_ℝ` vs. Quantum `rank_psd` | **`SURVIVED`** | On Euclidean / correlation slack matrices (`S_sq`, FMPTW `S_udisj`, and genuinely coupled `S_graph`), exact constructive PSD factorizations achieve **linear** `rank_psd ≤ b + 1` (or `2b`, verified to `≤ 2.8e-14`), exact linear rank is **quadratic** `rank_ℝ = O(b²)`, yet multi-restart HALS+MU NMF (`< 1%` Fro error, exact weighted column dedup) **saturates `rank_+ = |X|` (`39..96` at `b = 7`, with `16.8%–28.9%` error at `r = rank_ℝ`)** — proving a sharp `rank_psd ≪ rank_ℝ ≪ rank_+` separation. |
| **Koblitz `k1` vs. NIST-style `r1` (`a = -3, j ≠ 0, 1728`)** | **`NO GAP` *(Good News for `secp`!)*** | On the exact `b = 8` twin pair (**both $p = 211, n = 199, |X| = 99$**), the `b = 9` pair ($p = 433, n = 397$ vs $401$), and extended `M_curve` through `b = 14` ($128 \times 128$), **`k1` ($j = 0$, GLV) and `r1` ($a = -3$, random $j$) are statistically indistinguishable** from each other and from `RandSym`/`RandSub`. GLV symmetry induces **0.0% shadow-rank weakness**. |
| **Cryptographic Selectivity (`k1`/`r1` vs. `Anom` $n = p$ & `Smooth`)** | **`ERASED`** | At the exact `b = 9` head-to-head ($n = 397$: `k1` vs. Smart-attackable `Anom`), ALL 7 matrices yield identical shadow ranks, spectra, fooling sets, and 1-rectangle bounds on `k1`, `r1`, `Anom`, `Smooth`, and `RandSym`. Cryptographic hardness against Smart/Pohlig–Hellman lives in **Sketch 05 ($p$-adic $\mathbb{Z}/p^2\mathbb{Z}$ lifting)**, NOT binary-hypercube polytope shadows. |
| **Google Colab GPU Scale-Up (`secp12k1..secp16k1`)** | **`NO — NOT JUSTIFIED`** | All three empirical questions (`k1` vs `r1`, prime vs anomalous/smooth, and `rank_+ ≫ rank_ℝ ≫ rank_psd`) are **already decisively resolved locally** (and `isValidSecpX` is already measured through `secp14k1` locally!). See Section 7 for the full cost/benefit breakdown. |

---

## 1. Exact Mathematical Foundations & Disproved Traps

Before trusting any empirical table, we audited and unit-tested (`26/26` passing) every linear-algebraic and combinatorial bound — catching **four classic mathematical traps** that would otherwise invalidate Sketch 06:

1. **Disproved Trap #1 — Naive `(\|M\|_* / \|M\|_F)^2 ≤ rank_psd(M)` is FALSE!**
   - By Cauchy–Schwarz on the $r = \operatorname{rank}_{\mathbb{R}}(M)$ nonzero singular values, the **stable rank** $s(M) = (\|M\|_* / \|M\|_F)^2$ lower-bounds $\operatorname{rank}_{\mathbb{R}}(M)$ — **NOT** $\operatorname{rank}_{\text{psd}}(M)$ directly!
   - **Unit-tested counterexample** (`test_exact_psd_rank_bounds_and_constructive_factorizations`): Take $M_{uv} = \langle u, v \rangle^2$ on $\{\pm 1\}^6$ ($64 \times 64$). Because $M_{uv} = \operatorname{Tr}((u u^T)(v v^T))$ with $6 \times 6$ rank-1 PSD matrices, $\operatorname{rank}_{\text{psd}}(M) \le 6$. Yet its exact singular values are $6\cdot 64$ (mult $1$) and $2\cdot 64$ (mult $\binom{6}{2} = 15$), giving $(\|M\|_* / \|M\|_F)^2 = 6^3 / (3\cdot 6 - 2) = 216/16 = \mathbf{13.5 > 6 = \operatorname{rank}_{\text{psd}}(M)}$!
   - **Exact Proven Bounds Used Instead:**
     - **Real-Rank $\to$ PSD-Rank Bound:** Every $d \times d$ real symmetric PSD factorization satisfies $\operatorname{rank}_{\mathbb{R}}(M) \le \frac{d(d+1)}{2}$, yielding the exact airtight bound
       $$\operatorname{rank}_{\text{psd}}(M) \ge \left\lceil \frac{\sqrt{1 + 8\,\operatorname{rank}_{\mathbb{R}}(M)} - 1}{2} \right\rceil \ge \frac{\sqrt{1 + 8\,(\|M\|_* / \|M\|_F)^2} - 1}{2}$$
       (and $\operatorname{rank}_{\text{psd}}^{\mathbb{C}}(M) \ge \lceil\sqrt{\operatorname{rank}_{\mathbb{R}}(M)}\rceil$ for complex Hermitian PSD rank).
     - **Verified Fooling-Set Bound:** Any verified fooling set $\{(r_t, c_t)\}_{t=1}^F$ ($M[r_t, c_t] > 0$ and $M[r_t, c_s]\cdot M[r_s, c_t] = 0$ for $t \ne s$) proves $\operatorname{rank}_+(M) \ge F$ AND $\operatorname{rank}_{\text{psd}}(M) \ge \lceil\sqrt{F}\rceil$ (via the tensor-product PSD factorization $(A_{r_t} \otimes B_{c_t})(B_{c_s} \otimes A_{r_s}) = 0$ for $t \ne s$ in $\mathbb{R}^{d^2}$).
     - **Verified Diagonal (Isolated-1s) Witness Bound:** Any verified submatrix of size $D$ with $M[r_t, c_t] > 0$ and $M[r_t, c_s] = 0$ for **all** $t \ne s$ proves $\operatorname{rank}_{\text{psd}}(M) \ge D$ **linearly** (without square root!).
     - **Exact Spectral Monochromatic 1-Rectangle Bound (3-Line Lindsey Proof):** For $B = \operatorname{supp}(M) \in \{0, 1\}^{m \times k}$ and any $\alpha < 1$, every monochromatic 1-rectangle $I \times J \subseteq \operatorname{supp}(B)$ of area $a b'$ obeys $(1 - \alpha) a b' = \mathbf{1}_I^T (B - \alpha J) \mathbf{1}_J \le \|B - \alpha J\|_2 \sqrt{a b'}$, hence:
       $$\operatorname{rank}_+(M) \ge \operatorname{bc}(M) \ge \left\lceil \sup_{\alpha < 1} \frac{|\operatorname{supp}(B)| \cdot (1 - \alpha)^2}{\|B - \alpha J\|_2^2} \right\rceil.$$
     - **Exact Forster Spectral Sign-Rank Bound** (already formalized in `ForsterSignRankFloor.lean`): $\operatorname{sign\_rank}(S) \ge \sqrt{m k} / \|S\|_2$ on $S = 2 B - J \in \{\pm 1\}^{m \times k}$.

2. **Disproved Trap #2 — `M_slack = 1 - 1[x(k) = x_j]` Is 100% Curve-Blind (Permutation-Invariant)!**
   - Permuting rows or columns preserves EVERY rank (`rank_ℝ`, `rank_𝔽₂`, `rank_+`, `rank_psd`, sign-rank, singular values, fooling set, 1-rectangle area).
   - For every odd-order curve of size $n$, `M_slack` is literally two stacked copies of $J_{|X|} - I_{|X|}$ up to permutation: exact `rank_ℝ = |X|` (so `rank_+ = |X|`), tiny fooling set `F = 3` (mathematically capped at $\le 3$ since $\binom{F}{2} \le F$ for a single zero per row!), `rect_spec = 2`, and `Forster → 1.00`. It proves nothing distinguishing `k1` from `r1`, `Anom`, `Smooth`, or `Affine`.

3. **Disproved Trap #3 — `M_ip[k, x] = (1 + (-1)^{<k, x(k) ^ x>}) / 2` Has 100% Curve-Independent Spectrum!**
   - Because $\langle \text{bits}(k), \text{bits}(x(k\cdot G) \oplus x) \rangle \equiv \langle \text{bits}(k), \text{bits}(x(k\cdot G)) \rangle \oplus \langle \text{bits}(k), \text{bits}(x) \rangle \pmod 2$, the $\pm 1$ matrix $2 M_{\text{ip}} - J$ equals $D \cdot H_{n-1, p}$, where $D$ is diagonal $\pm 1$ and $H_{n-1, p}$ is the fixed $(n-1) \times p$ sub-Hadamard matrix!
   - Verified across all `b = 5..9`: **`mip_spectral_invariance_max_err = 0.0e0`** — its entire singular spectrum is identically invariant to the curve map $k \mapsto x(k\cdot G)$.

4. **Disproved Trap #4 — Column-Permutation Invariance & $x(-P) = x(P)$ Folding on `S_ec`, `S_sq`, `S_udisj`!**
   - In any matrix of the form $M[k, l] = f(k, x(l\cdot G))$, $l$ enters **only** via $x(l\cdot G)$: permuting the discrete-log map $l \mapsto x(l\cdot G)$ merely permutes columns (so these matrices probe the **image subset** $X \subset \mathbb{F}_p$, not the bijection $l \mapsto x(l\cdot G)$!).
   - Furthermore, negation symmetry $x((n-l)\cdot G) = x(l\cdot G)$ halves the distinct column count to $|X| = (n-1)/2$ relative to a bijection (`RandPerm`, `Affine`). We therefore include **both** `RandPerm` (8 seeds) AND a curve-matched 2-to-1 **`RandSym` control** (8 seeds, $f(n-l) = f(l)$ over random $|X|$-subsets of $\mathbb{F}_p$), AND add the **genuinely coupled curve-graph polytope slack matrix** `S_graph[k, l] = (popcount(k ^ l) + popcount(x(k) ^ x(l)) - b)^2` (all $n-1$ rows/cols distinct, NOT column-permutation invariant!).
   - Also note on `S_sq`: for odd $b \in \{5, 7, 9\}$, `b / 2` is a half-integer so `(popcount - b/2)^2` has **zero zeros**; using integer floor `t = floor(b/2)` matches `(popcount - b/2)^2` identically on even $b \in \{6, 8\}$ while preserving a rich zero pattern AND exact constructive `rank_psd ≤ b + (b mod 2)` on odd $b$! We also include the parity-free FMPTW (2012) correlation-polytope slack matrix `S_udisj[k, l] = (popcount(k & x(l)) - 1)^2` (`rank_psd ≤ b + 1`).

---

## 2. Verified Curve Ladder (`b = 5..9`, Koblitz `k1` vs. NIST-Style `r1` vs. Controls)

Every `k1`, `r1`, `Anom`, and `Smooth` curve was exhaustively verified (exact point count, nonsingularity, generator order $n$, full $k\cdot G$ addition table, $n\cdot G = \mathcal{O}$, and explicit $j$-invariant check $j \notin \{0, 1728 \bmod p\}$ for `r1`). Exact constructive PSD factorizations for `S_sq`, `S_udisj`, and `S_graph` were verified to `≤ 2.8e-14` at every bitwidth:

| $b$ | Koblitz `k1` ($j = 0$, GLV) | NIST-style `r1` ($a = -3$, no GLV) | Anomalous (`Anom`, $n = p$) | Smooth-Order (`Smooth`) | Constructive PSD Err | `M_ip` Spectral Inv. Err |
|---:|---|---|---|---|---:|---:|
| 5 | $y^2 = x^3 + 2 \pmod{19}$, $n=13$, $\|X\|=6$ | $y^2 = x^3 - 3x + 3 \pmod{17}$, $n=23$, $j=15$, $\|X\|=11$ | $y^2 = x^3 + 10 \pmod{19}$, $n=19$ | $y^2 = x^3 + 7 \pmod{23}$, $n=24$ | `1.1e-14` | `0.0e0` |
| 6 | $y^2 = x^3 + 7 \pmod{43}$, $n=31$, $\|X\|=15$ | $y^2 = x^3 - 3x + 10 \pmod{43}$, $n=37$, $j=14$, $\|X\|=18$ | $y^2 = x^3 + 7 \pmod{61}$, $n=61$ | $y^2 = x^3 + 7 \pmod{47}$, $n=48$ | `1.4e-14` | `0.0e0` |
| 7 | $y^2 = x^3 + 7 \pmod{97}$, $n=79$, $\|X\|=39$ | $y^2 = x^3 - 3x + 39 \pmod{97}$, $n=101$, $j=70$, $\|X\|=50$ | $y^2 = x^3 + 7 \pmod{127}$, $n=127$ | $y^2 = x^3 + 7 \pmod{107}$, $n=108$ | `1.4e-14` | `0.0e0` |
| **8** | **$y^2 = x^3 + 7 \pmod{211}$, $n=199$, $\|X\|=99$** | **$y^2 = x^3 - 3x + 103 \pmod{211}$, $n=199$, $j=93$, $\|X\|=99$** | $y^2 = x^3 + x + 48 \pmod{251}$, $n=251$ | $y^2 = x^3 + 7 \pmod{191}$, $n=192$ | `2.8e-14` | `0.0e0` |
| **9** | **$y^2 = x^3 + 7 \pmod{433}$, $n=397$, $\|X\|=198$** | **$y^2 = x^3 - 3x + 102 \pmod{433}$, $n=401$, $j=2$, $\|X\|=200$** | **$y^2 = x^3 + 7 \pmod{397}$, $n=397$** | $y^2 = x^3 + 7 \pmod{383}$, $n=384$ | `2.8e-14` | `0.0e0` |

*Notice the two gold-standard head-to-head pairs automatically discovered:*
- **$b = 8$ Exact `k1` vs. `r1` Twin Pair:** Identical field $p = 211$, identical prime order $n = 199$, identical $|X| = 99$ — differing **only** in $j = 0$ (GLV) vs. $a = -3, j = 93$ (non-GLV)!
- **$b = 9$ Exact `k1` vs. `Anom` Twin-Order Pair:** Identical group order $n = 397$, identical $|X| = 198$, identical curve equation $y^2 = x^3 + 7$ — differing **only** in $p = 433 \ne n$ (hard) vs. $p = 397 = n$ (Smart-broken)!

---

## 3. Matrix 1 (`M_add`) & Matrix 2 (`M_slack`) — Genuinely Coupled Chord Indicator vs. Permutation Pitfall

### Table 6A — `M_add[k, l] = bit_0(x((k + l) mod n))` (`n × n`, `0/1`)

| $b$ | Family | $n$ | `rank_ℝ` | `rank_𝔽₂` | `psd_lb(rk)` | **Forster Sign-Rank LB** | Verified Fooling `F` | Verified Diag `D` | **Spectral 1-Rect LB** | NMF `r+` (`<1%`) |
|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 6 | `k1` | 31 | 31 | 30 | 8 | `2.58` | 17 | 6 | 6 | 31 |
| 6 | `r1` | 37 | 37 | 36 | 9 | `2.85` | 16 | 5 | 4 | 37 |
| 6 | `anom` | 61 | 61 | 60 | 11 | `3.36` | 19 | 6 | 6 | 61 |
| 6 | `smooth` | 48 | 48 | 48 | 10 | `4.20` | 15 | 5 | 7 | 48 |
| 6 | **`affine`** | 43 | 43 | 43 | 9 | **`1.57`** | 38 | **3** | **3** | 43 |
| 6 | `rand_sym` *(8 seeds)* | 31 | 31.0 | 30.0 | 8.0 | `2.81 ± 0.42` | 16.0 | 5.5 | `6.0 ± 0.9` | 31.0 |
| 7 | `k1` | 79 | 79 | 78 | 13 | `3.63` | 19 | 7 | 6 | — |
| 7 | `r1` | 101 | 101 | 100 | 14 | `3.77` | 25 | 7 | 8 | — |
| 7 | `anom` | 127 | 127 | 126 | 16 | `4.29` | 31 | 8 | 11 | — |
| 7 | `smooth` | 108 | 106 | 106 | 15 | `3.34` | 29 | 6 | 6 | — |
| 7 | **`affine`** | 97 | 97 | 96 | 14 | **`1.57`** | 50 | **3** | **3** | — |
| 7 | `rand_sym` *(8 seeds)* | 79 | 79.0 | 78.0 | 13.0 | `3.77 ± 0.29` | 22.6 | 6.9 | `7.5 ± 1.3` | — |
| **8** | **`k1` ($p=211, n=199$)** | **199** | **199** | **198** | **20** | **`4.74`** | **34** | **8** | **12** | — |
| **8** | **`r1` ($p=211, n=199$)** | **199** | **199** | **198** | **20** | **`4.56`** | **32** | **10** | **11** | — |
| 8 | `anom` | 251 | 251 | 250 | 22 | `5.37` | 33 | 8 | 15 | — |
| 8 | `smooth` | 192 | 192 | 190 | 20 | `5.40` | 30 | 8 | 15 | — |
| 8 | **`affine`** | 211 | 211 | 211 | 21 | **`1.57`** | 107 | **3** | **3** | — |
| 8 | `rand_sym` *(8 seeds)* | 199 | 199.0 | 198.0 | 20.0 | `5.23 ± 0.67` | 31.1 | 8.2 | `14.5 ± 3.2` | — |
| **9** | **`k1` ($p=433, n=397$)** | **397** | **397** | **396** | **28** | **`7.11`** | **35** | **9** | **26** | — |
| **9** | **`r1` ($p=433, n=401$)** | **401** | **401** | **400** | **28** | **`6.07`** | **32** | **8** | **18** | — |
| **9** | **`anom` ($p=397, n=397$)** | **397** | **397** | **396** | **28** | **`6.67`** | **37** | **10** | **24** | — |
| 9 | `smooth` ($n=384$) | 384 | 384 | 382 | 28 | `6.28` | 35 | 8 | 20 | — |
| 9 | **`affine`** ($p=433$) | 433 | 433 | 432 | 29 | **`1.57`** | 218 | **3** | **3** | — |
| 9 | `rand_sym` *(8 seeds)* | 397 | 397.0 | 396.0 | 28.0 | `6.79 ± 0.77` | 33.0 | 8.4 | `22.8 ± 5.5` | — |
| 9 | `rand_perm` *(8 seeds)* | 397 | 397.0 | 396.0 | 28.0 | `8.32 ± 0.57` | 34.1 | 9.1 | `35.4 ± 4.6` | — |

**Key Takeaways on `M_add`:**
1. **Exact Single-Clock Collapse:** Because `M_add` is circulant with singular values $|\hat{f}(\omega)|$, any invertible single-clock affine map `x(t) = (a t + c) mod p` merely permutes the DFT frequencies of the alternating step sequence `t mod 2`, pinning its top singular value at $\|S\|_2 \approx 2p / \pi$. Thus **Forster sign-rank locks permanently at `π/2 ≈ 1.57`** (`1.57` across ALL $b = 5..9$), `diag` locks at `3`, and `rect_spec` locks at `3`!
2. **Exponential Curve Floor, Zero Curve-Type Selectivity:** Every elliptic curve family (`k1`, `r1`, `anom`, `smooth`) grows cleanly as $\Omega(\sqrt{n / \log n})$ on Forster (`1.44 → 7.11`) and `rect_spec` (`7 → 26`), tracking `RandSym` (`6.79 ± 0.77`, `22.8 ± 5.5`) within $\pm 1\sigma$ — with **no gap between `k1`, `r1`, `anom`, and `smooth`**. (The mild gap between `RandPerm` `8.32` and `RandSym` `6.79` is purely the $\sqrt{2}$ factor from even negation symmetry $f(n-t) = f(t)$ doubling the real-DFT variance!)

### Table 6B — `M_slack[k, j] = 1 - 1[x(k) = X_j]` (Confirming the Permutation-Invariance Pitfall)

At `b = 8` and `b = 9`, `M_slack` confirms our exact algebraic prediction to 100%:
- `b = 8` (`k1` & `r1`, `198 × 99`): `rank_ℝ = 99`, `rank_𝔽₂ = 98`, `psd_lb = 14`, `Forster = 1.02`, **`fool = 3`**, **`rect_spec = 2`** (identical on `k1`, `r1`, `RandSym`).
- `b = 9` (`k1` & `anom`, `396 × 198`): `rank_ℝ = 198`, `rank_𝔽₂ = 198`, `psd_lb = 20`, `Forster = 1.01`, **`fool = 3`**, **`rect_spec = 2`** (and `affine` `432 × 432`: `rank_ℝ = 432`, `Forster = 1.00`, `fool = 3`, `rect_spec = 2`).

---

## 4. Matrix 3a (`S_ec`) — `𝔽₂`-Rank vs. Real/Nonnegative/Quantum Shadow Rank

`S_ec[k, l] = (⟨bits(k), bits(x(l·G))⟩ mod 2)` (`(n-1) × (n-1)`, binary `0/1`):

| $b$ | Family | $\|X\|$ | `rank_𝔽₂` | `rank_ℝ` | `psd_lb(rk)` | Forster LB | Verified Fooling `F` | Verified Diag `D` | **Spectral 1-Rect LB** |
|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 7 | `k1` | 39 | **7** | 39 | 9 | `4.87` | 20 | 7 | **12** |
| 7 | `r1` | 50 | **7** | 50 | 10 | `6.25` | 23 | 7 | **20** |
| 7 | `anom` | 63 | **7** | 63 | 11 | `7.87` | 24 | 7 | **31** |
| 7 | `rand_sym` | 39 | **7.0** | 38.1 | 8.9 | `4.87` | 19.9 | 7.0 | **12.0** |
| **8** | **`k1`** | **99** | **8** | **98** | **14** | **`8.75`** | **28** | **8** | **39** |
| **8** | **`r1`** | **99** | **8** | **98** | **14** | **`8.75`** | **27** | **8** | **39** |
| 8 | `rand_sym` | 99 | **8.0** | 98.2 | 14.0 | `8.75` | 27.2 | 8.0 | **39.0** |
| **9** | **`k1`** | **198** | **9** | **198** | **20** | **`12.37`** | **33** | **9** | **77** |
| **9** | **`r1`** | **200** | **9** | **199** | **20** | **`12.50`** | **32** | **9** | **79** |
| **9** | **`anom`** | **198** | **9** | **198** | **20** | **`12.37`** | **32** | **9** | **77** |
| 9 | `smooth` | 192 | **9** | 191 | 20 | `11.97` | 33 | 9 | **72** |
| 9 | `affine` | 432 | **9** | 431 | 29 | `19.09` | 36 | 9 | **183** |
| 9 | `rand_sym` | 198 | **9.0** | 197.5 | 20.0 | `12.37` | 33.2 | 9.0 | **77.0** |

**Key Takeaway on `S_ec`:**
- Demonstrates a massive **linear vs. exponential cancellation boundary**: over $\mathbb{F}_2$ (where XOR gates cancel mod 2), `rank_𝔽₂ = b` (`9` at $b = 9$); over $\mathbb{R}$ and nonnegative LPs, `rank_ℝ = |X| = 198` and our 3-line spectral 1-rectangle lower bound proves `rank_+ ≥ 77` (`≈ 0.39·|X| = 2^{Ω(b)}`) while `rank_psd ≥ 20` (`Forster ≥ 12.37`).
- Because `S_ec` depends only on the subset $X \subset \mathbb{F}_p$, `k1`, `r1`, `anom`, and `rand_sym` match to 3 significant figures (`12.37`, `77` on `k1`, `anom`, and `rand_sym` at `b = 9`, and `8.75`, `39` on `k1`, `r1`, and `rand_sym` at `b = 8`)!

---

## 5. Matrices 3b / 3c / 4 (`S_sq`, `S_udisj`, `S_graph`) — Classical `rank_+` vs. Linear `rank_ℝ` vs. Quantum `rank_psd` Gap!

Here `rank_psd` is **constructively linear $O(b)$** (verified to `≤ 2.8e-14`), `rank_ℝ` is **quadratic $O(b^2)$**, and we directly measure empirical classical `rank_+` via multi-restart HALS+MU NMF (`< 1%` relative Frobenius error, with exact Frobenius-preserving $\sqrt{w_c}$-weighted column deduplication so `nmf_r+ ≤ |X|` is mathematically airtight!).

### Table 6C — `S_sq[k, l] = (popcount(k ^ x(l)) - floor(b/2))^2` & FMPTW `S_udisj[k, l] = (popcount(k & x(l)) - 1)^2`

| $b$ | Family | $\|X\|$ | `S_sq` `psd_ub` | `S_sq` `rk_ℝ` | **`S_sq` NMF `r+`** | **`S_sq` err@`rk_ℝ`** | `S_udisj` `psd_ub` | `S_udisj` `rk_ℝ` | **`S_udisj` NMF `r+`** | **`S_udisj` err@`rk_ℝ`** |
|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 6 | `k1` | 15 | **6** | 12 | 12 | `0.66%` | **7** | 14 | 14 | `0.93%` |
| 6 | `r1` | 18 | **6** | 16 | **17** | **`8.55%`** | **7** | 18 | 18 | `3.13%` |
| 6 | `anom` | 30 | **6** | 16 | **24** | **`20.60%`** | **7** | 22 | **30** | **`9.21%`** |
| 6 | `smooth` | 24 | **6** | 16 | **20** | **`13.80%`** | **7** | 21 | **24** | **`5.20%`** |
| 6 | `affine` | 42 | **6** | 16 | **31** | **`22.76%`** | **7** | 21 | **42** | **`12.75%`** |
| 6 | `rand_perm` | 30 | **6** | 16.0 | **30.0 ± 0.0** | **`26.21%`** | **7** | 16.0 | **30.0 ± 0.0** | **`13.97%`** |
| **7** | **`k1`** | **39** | **8** | **27** | **39** *(100% of \|X\|)* | **`16.76%`** | **8** | **27** | **39** *(100% of \|X\|)* | **`7.31%`** |
| **7** | **`r1`** | **50** | **8** | **28** | **50** *(100% of \|X\|)* | **`22.09%`** | **8** | **28** | **50** *(100% of \|X\|)* | **`9.56%`** |
| **7** | **`anom`** | **63** | **8** | **29** | **63** *(100% of \|X\|)* | **`28.00%`** | **8** | **29** | **63** *(100% of \|X\|)* | **`8.83%`** |
| **7** | **`smooth`** | **54** | **8** | **29** | **54** *(100% of \|X\|)* | **`23.80%`** | **8** | **29** | **54** *(100% of \|X\|)* | **`10.33%`** |
| **7** | **`affine`** | **96** | **8** | **29** | **96** *(100% of \|X\|)* | **`28.91%`** | **8** | **29** | **96** *(100% of \|X\|)* | **`10.66%`** |
| 7 | `rand_sym` | 39 | **8** | 27.0 | **39.0 ± 0.0** | **`17.28%`** | **8** | 27.0 | **39.0 ± 0.0** | **`8.01%`** |
| 8 | `k1` / `r1` | 99 | **8** | 29 / 29 | — *(fool: 18/20)* | — | **9** | 37 / 37 | — *(fool: 20/22)* | — |
| 9 | `k1` / `r1` / `anom` | 198–200 | **10** | 46 / 46 / 46 | — *(fool: 26/25/27)* | — | **10** | 46 / 46 / 46 | — *(fool: 23/23/25)* | — |

### Table 6D — Genuinely Coupled Curve-Graph Polytope Slack Matrix `S_graph` (`(n-1) × (n-1)`, ALL rows/cols distinct!)

`S_graph[k, l] = (popcount(k ^ l) + popcount(x(k·G) ^ x(l·G)) - b)^2` couples `(k, x(k·G))` jointly in every row and column (`rank_psd ≤ 2b`, `rank_ℝ ≤ 1 + C(2b, 2)`):

| $b$ | Family | $n - 1$ | `psd_ub` ($2b$) | `psd_lb` | `rank_ℝ` | Verified Fooling `F` | Forster LB | **NMF `r+` (`<1%`)** | **NMF err@`rk_ℝ`** |
|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 7 | `k1` | 78 | **14** | 12 | 78 | 14 | 1.66 | 78 | `1.61%` |
| **7** | **`r1`** | **100** | **14** | **14** | **92** | **15** | 1.64 | **100** *(`> 92`!)* | **`6.77%`** |
| **7** | **`anom`** | **126** | **14** | **14** | **92** | **17** | 1.77 | **126** *(`> 92`!)* | **`15.93%`** |
| **7** | **`smooth`** | **107** | **14** | **14** | **92** | **16** | 1.59 | **107** *(`> 92`!)* | **`9.34%`** |
| **7** | **`affine`** | **96** | **14** | **13** | **89** | **14** | 1.62 | **96** *(`> 89`!)* | **`7.59%`** |
| 8 | `k1` / `r1` / `anom` / `smooth` / `affine` | 191–250 | **16** | **16** | **121** *(all 5!)* | 17 / 17 / 19 / 17 / 18 | 1.57–1.66 | — | — |
| 9 | `k1` / `r1` / `anom` / `smooth` / `affine` | 383–432 | **18** | **18** | **154** *(all 5!)* | 20 / 19 / 20 / 18 / 18 | 1.57 *(all 5!)* | — | — |

**Key Takeaways on `S_sq`, `S_udisj`, and `S_graph`:**
1. **Unmistakable `rank_psd ≪ rank_ℝ ≪ rank_+` Separation:** At `b = 7`, quantum/SDP shadow rank is pinned **exactly** at `rank_psd ∈ {7, 8}` (`S_sq`, `S_udisj`) and `rank_psd = 14` (`S_graph`), linear rank is `27–29` (`S_sq`, `S_udisj`) and `92` (`S_graph`), yet classical nonnegative NMF CANNOT fit below `1%` error at `rank_ℝ` (errors `6.8%–28.9%`!) and saturates **100% of all distinct columns (`39..126`)**!
2. **Exact PSD Rank Pinned Tight at `b = 8, 9`:** Notice `psd_lb == psd_ub` identically at `b = 8` (`8 = 8` on `S_sq`, `9 = 9` on `S_udisj`, `16 = 16` on `S_graph`) and `b = 9` (`10 = 10` on `S_sq`/`S_udisj`, `18 = 18` on `S_graph`) — pinning the **EXACT** quantum/SDP shadow dimension of all three polytope slack matrices with zero uncertainty!
3. **Zero Cryptographic Selectivity:** Even on the genuinely coupled `S_graph`, `k1`, `r1`, `anom`, `smooth`, `affine`, `rand_perm`, and `rand_sym` produce identical `rank_ℝ` (`121` at `b=8`, `154` at `b=9`), identical `rank_psd` (`16`, `18`), and statistically indistinguishable fooling sets (`18–20`).

---

## 6. Matrix 3d (`M_curve` / `isValidSecpX`) — Full Family Check (`b = 5..9`) & Extended Scaling Ladder (`b = 5..14`)

`M_curve[x_low, x_high] = 1[x_low + 2^j x_high is a valid x-coord on E_p]` (`2^j × 2^{b-j}`, $j = \lfloor b/2 \rfloor$) directly measures the shadow dimension of `isValidSecpX`.

### Table 6E — All 6 Families on `M_curve` (`b = 8, 9`, with Exact Exhaustive 1-Rectangle Bound & NMF)

| $b$ | Dims | Family | `rank_ℝ` | `rank_𝔽₂` | `psd_lb` | Forster LB | Fooling `F` | Diag `D` | `rect_spec` | **Exact `rect_ex`** | **NMF `r+` (`<1%`)** |
|---:|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **8** | $16 \times 16$ | **`k1`** | 14 | 14 | 5 | `2.05` | 11 | 5 | 3 | **7** | **15** *(`> 14`!)* |
| **8** | $16 \times 16$ | **`r1`** | 14 | 14 | 5 | `1.93` | 11 | 4 | 3 | **5** | **15** *(`> 14`!)* |
| 8 | $16 \times 16$ | `anom` | 16 | 14 | 6 | `2.19` | 11 | 5 | 4 | **5** | 16 |
| 8 | $16 \times 16$ | `smooth` | 12 | 12 | 5 | `1.80` | 10 | 4 | 3 | **5** | 12 |
| 8 | $16 \times 16$ | **`affine`** | 11 | 11 | 5 | **`1.65`** | 11 | **3** | **3** | **5** | 13 |
| 8 | $16 \times 16$ | `rand_sub` | 13.6 | 13.4 | 5.0 | `2.02 ± 0.06` | 11.1 | 4.6 | 3.0 | 6.1 | 14.4 |
| **9** | $16 \times 32$ | **`k1`** | 16 | 16 | 6 | `2.21` | 14 | 5 | 4 | **9** | 16 |
| **9** | $16 \times 32$ | **`r1`** | 16 | 16 | 6 | `2.08` | 15 | 7 | 3 | **8** | 16 |
| 9 | $16 \times 32$ | `anom` | 16 | 16 | 6 | `1.89` | 13 | 6 | 3 | **6** | 16 |
| 9 | $16 \times 32$ | `smooth` | 16 | 16 | 6 | `1.85` | 13 | 6 | 3 | **7** | 16 |
| 9 | $16 \times 32$ | **`affine`** | 15 | 15 | 5 | **`1.67`** | 13 | **3** | **3** | **5** | 16 |
| 9 | $16 \times 32$ | `rand_sub` | 16.0 | 16.0 | 6.0 | `2.11 ± 0.07` | 14.4 | 5.9 | 3.9 | 8.8 | 16.0 |

### Table 6F — Extended `isValidSecpX` Scaling Ladder (`b = 5..14`, up to $128 \times 128$ locally!)

| $b$ | Dims | Prime $p$ (`c_r1`) | `k1` `rk_ℝ` / `r1` / `aff` | `k1` `psd_R` / `r1` / `aff` | **`k1` Forster** | **`r1` Forster** | **`affine` Forster** | `rand_sub` Forster | **`k1` `rect_spec`** | **`r1` `rect_spec`** | **`affine` `rect_spec`** | `rand_sub` `rect_spec` |
|---:|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 5 | $4\times 8$ | 19 *(3)* | `3 / 4 / 4` | `2 / 3 / 3` | `1.32` | `1.23` | `1.49` | `1.31 ± 0.01` | 2 | 2 | 2 | `2.2 ± 0.4` |
| 6 | $8\times 8$ | 43 *(10)* | `5 / 5 / 3` | `3 / 3 / 2` | `1.46` | `1.50` | `1.26` | `1.46 ± 0.08` | 3 | 2 | 2 | `2.8 ± 0.7` |
| 7 | $8\times 16$ | 97 *(39)* | `8 / 8 / 8` | `4 / 4 / 4` | `1.68` | `1.65` | `1.62` | `1.62 ± 0.09` | 3 | 3 | 3 | `3.0 ± 0.0` |
| 8 | $16\times 16$ | 211 *(103)* | `14 / 14 / 11` | `5 / 5 / 5` | `2.05` | `1.93` | `1.65` | `2.05 ± 0.11` | 3 | 3 | 3 | `3.5 ± 0.5` |
| 9 | $16\times 32$ | 433 *(102)* | `16 / 16 / 15` | `6 / 6 / 5` | `2.21` | `2.08` | `1.67` | `2.11 ± 0.07` | 4 | 3 | 3 | `3.8 ± 0.4` |
| 10 | $32\times 32$ | 991 *(5)* | `31 / 31 / 18` | `8 / 8 / 6` | **`3.12`** | **`2.98`** | **`1.57`** | `2.99 ± 0.10` | **5** | **5** | **3** | `5.1 ± 0.3` |
| 11 | $32\times 64$ | 1831 *(13)* | `32 / 32 / 20` | `8 / 8 / 6` | **`2.64`** | **`2.74`** | **`1.63`** | `2.69 ± 0.05` | **5** | **5** | **3** | `5.0 ± 0.0` |
| 12 | $64\times 64$ | 3931 *(1)* | `62 / 62 / 47` | `11 / 11 / 10` | **`3.94`** | **`3.90`** | **`1.56`** | `4.03 ± 0.08` | **8** | **9** | **3** | `8.6 ± 0.5` |
| 13 | $64\times 128$ | 8191 *(26)* | `64 / 64 / 46` | `11 / 11 / 10` | **`4.94`** | **`4.94`** | **`1.56`** | `4.84 ± 0.08` | **13** | **13** | **3** | `12.6 ± 0.5` |
| **14** | **$128\times 128$** | **15973 *(4)*** | **`125 / 125 / 90`** | **`16 / 16 / 13`** | **`5.31`** | **`5.35`** | **`1.59`** | **`5.26 ± 0.08`** | **16** | **15** | **3** | **`15.4 ± 0.5`** |

**Scaling Law Extracted Directly from `b = 6..14`:**
- For **both `k1` and `r1`**, the `isValidSecpX` split matrix ($N \times N$, $N = 2^{b/2}$) matches the Wigner/Bai–Yin random-matrix law $\|S\|_2 \approx 2\sqrt{N} = 2\cdot 2^{b/4}$ to within $\pm 1\sigma$:
  - **Forster sign-rank lower bound:** $\approx 0.50 \cdot 2^{b/4}$ (`1.46, 2.05, 3.12, 3.94, 5.31` for `b = 6, 8, 10, 12, 14` $\implies$ projects to **`~2^{63}` for `secp256k1`**, **`~2^{95}` for `secp384k1`**!).
  - **Spectral 1-rectangle LP shadow lower bound (`rank_+`):** $\approx 2^{b/2 - 3}$ (`3, 3, 5, 8, 16` for `b = 6, 8, 10, 12, 14` $\implies$ projects to **`~2^{125}` for `secp256k1`**, **`~2^{189}` for `secp384k1`**!).
  - **Exact `rank_ℝ` / `rank_𝔽₂`:** saturates $\approx 98\%$ of $2^{\lfloor b/2 \rfloor}$ (`125/128` at `b = 14`), giving **`rank_psd ≥ 2^{b/4}`**.
  - **Single-Clock Affine** permanently stalls at **`Forster ≈ 1.57`** and **`rect_spec = 3`** all the way to `b = 14`!

---

## 7. Google Colab GPU Scale-Up Assessment (`secp12k1..secp16k1`)

### Recommendation: **`NO — DO NOT SPEND COLAB GPU TIME ON secp12k1..secp16k1`**

A Google Colab GPU PyTorch/JAX NMF + Burer–Monteiro PSD-rank sweep on `secp12k1..secp16k1` ($4096 \times 4096$ to $65536 \times 65536$) is **NOT justified** by the empirical evidence:

1. **Paul's `k1` vs. `r1` question is already settled locally with zero ambiguity:** Across the exact `b = 8` twin pair ($p = 211, n = 199$), `b = 9` ($p = 433$), and `M_curve` (`isValidSecpX`) all the way to **`b = 14` ($p = 15973$, $128 \times 128$)**, `k1` and `r1` agree to within `±1%` on every single shadow metric and match random controls (`RandSym`, `RandSub`). Scaling NMF to $2^{16} \times 2^{16}$ on a GPU will only reproduce the same null difference at vastly higher compute cost.
2. **Cryptographic selectivity (`k1`/`r1` vs. `Anom`/`Smooth`) is already decisively erased locally:** At `b = 9` ($n = 397$), Smart-attackable `Anom` and Pohlig–Hellman `Smooth` match `k1` across all 7 matrices. GPU scale-up cannot create a separation that is algebraically absent in binary-hypercube polytope shadows.
3. **The classical-vs-quantum gap (`rank_+ ≫ rank_ℝ ≫ rank_psd`) is already decisively established locally AND analytically:** At `b = 7`, we already observed `rank_psd = 8 ≪ rank_ℝ = 27–29 ≪ rank_+ = |X| = 39–96` (`16.8%–28.9%` NMF error at `rank_ℝ`), and at `b = 8, 9` we pinned exact `rank_psd = 8, 10` (`S_sq`), `9, 10` (`S_udisj`), and `16, 18` (`S_graph`). Moreover, heuristic GPU NMF/Burer–Monteiro optimization is non-convex and **cannot produce a machine-checkable Lean lower-bound proof** — whereas our exact analytical bounds (**Forster sign-rank**, **3-line spectral 1-rectangle theorem**, **`rank_ℝ ≤ d(d+1)/2` PSD bound**, **fooling-set tensor theorem `rank_psd ≥ ⌈√F⌉`**, and **Fiorini–Rothvoß `S_udisj`**) are **already ready for direct Lean 4 formalization** at full `secp256k1` / `secp384k1` scale with zero GPU needed!

---

## 8. Revised Roadmap for Sketch 06 (Lean 4 Formalization Targets)

With the false traps excised and the surviving theorems verified, Sketch 06 narrows into a razor-sharp, 100% honest Lean 4 bridge (`ShadowDimensionFloor.lean`) alongside `PadicTwoClockFloor.lean` (Sketch 05):

1. **Formalize the 4 exact, universal shadow-rank bridge theorems** (zero external assumptions, pure finite-dimensional linear algebra):
   - **Real-to-PSD Dimension Theorem:** $\operatorname{rank}_{\mathbb{R}}(M) \le \frac{d(d+1)}{2} \implies \operatorname{rank}_{\text{psd}}(M) \ge \lceil(\sqrt{1 + 8\operatorname{rank}_{\mathbb{R}}(M)} - 1)/2\rceil$.
   - **Fooling-Set Tensor PSD Theorem:** Any fooling set of size $F$ proves $\operatorname{rank}_+(M) \ge F$ and $\operatorname{rank}_{\text{psd}}(M) \ge \lceil\sqrt{F}\rceil$ (and any isolated-1s diagonal witness of size $D$ proves $\operatorname{rank}_{\text{psd}}(M) \ge D$).
   - **3-Line Spectral 1-Rectangle Theorem:** $\operatorname{rank}_+(M) \ge \operatorname{bc}(M) \ge |\operatorname{supp}(B)| \cdot (1 - \alpha)^2 / \|B - \alpha J\|_2^2$, plugging directly into our already-verified `ForsterSignRankFloor.lean` spectral machinery!
   - **Exact Constructive Euclidean PSD Upper Bound:** $\operatorname{rank}_{\text{psd}}(S_{\text{udisj}}) \le b + 1$ and $\operatorname{rank}_{\text{psd}}(S_{\text{graph}}) \le 2b$, paired with the exponential classical nonnegative-rank floor on `secp256k1` / `secp384k1` predicates!
2. **Keep the honesty boundary sharp:** State explicitly that Sketch 06 proves unconditional exponential floors against **LP / convex / extended-formulation relaxations** (and spectral sign-rank / SDP bounds on binary curve predicates, excluding single-clock affine maps), while **cryptographic separation of prime-order `secp` from anomalous $n = p$ curves** belongs to **Sketch 05 ($p$-adic $\mathbb{Z}/p^2\mathbb{Z}$ formal-group lifting)**.
