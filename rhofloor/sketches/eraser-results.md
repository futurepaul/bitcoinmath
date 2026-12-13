# `RhoFloor` Eraser-Test Results — Empirical Falsification Log (`sketches/01..04`)

> **Status:** Complete 32-core empirical sweep via [`toy_eraser.rs`](../tools/rhofloor-miner/src/toy_eraser.rs) (pure Rust `std`, zero external dependencies).  
> **Reproducible Command:**
> ```bash
> cd tools/rhofloor-miner && cargo test --release && cargo run --release -- toy-eraser
> ```
> **Execution Telemetry:** `32` threads, `230.8 ms` wall-clock, `15/15` unit tests passing, `0` compiler warnings.  
> **Raw JSON Output:** [`tools/rhofloor-miner/out/toy_eraser_report.json`](../tools/rhofloor-miner/out/toy_eraser_report.json) (gitignored, regenerated deterministically).

---

## Executive Verdicts

| Sketch | Candidate Law | Verdict | Core Empirical Finding |
|---|---|---|---|
| **[01](01-two-clock-carry-skew.md)** | **The Two-Clock Law** *(Dual-Modulus Carry Skew)* | **`ERASED`** *(Boolean / WHT / bit-cut form)* | Anomalous curves ($n = p$, Smart-attackable in $O(\log p)$) are **100% indistinguishable** from prime-order curves ($n \ne p$) in $\Delta_{\text{clock}}$, $\mathbb{F}_2$ bit-cut rank, and Myhill–Nerode carry width (including exact head-to-head $n = 397$ at $b = 9$). Moreover, full-bitwidth single-clock affine maps $a k + c \bmod p$ *already* saturate bit-cut rank and carry width $2^j$ (only $a = 1$ shift has $O(1)$ width). Any genuine Two-Clock obstruction lives strictly in the **$p$-adic / formal-group lift**, not Boolean bit cuts. |
| **[02](02-equivariant-cut-law.md)** | **The Equivariant Cut Law** *(Group-Symmetry & GLV Bottleneck)* | **`SURVIVED (REVISED)`** | **Sharp Prime-vs-Smooth separation:** Smooth-order curves admit exact $O(1)$-bit homomorphic cuts ($I = 1.00000\text{ bits}$ for $q = 2$, $1.58496 = \log_2 3\text{ bits}$ for $q = 3$), whereas prime-order curves crush *every* small equivariant observable — even the true $\text{LSB}(D(P))$ collapses to $0.00000\text{ bits}$ at $b = 9$! On GLV triples, $(k, \lambda k, \lambda^2 k)$ has **100% full $\mathbb{F}_2$-rank** $3 b_n$ with vanishing LSB MI ($\le 0.002\text{ bits}$), and even an oracle for $\text{LSB}(D(P))$ gives zero low-degree help for $\text{LSB}(D(\phi(P)))$. **Revision:** Coordinate bits do not expose the smooth subgroup either, and negation symmetry $x(-P) = x(P)$ explains the tiny $O(1/n)$ bump of $x$-bits over unstructured random permutations. Promote as a **Subgroup-Free Approximate-Homomorphism Lemma** + **GLV Multi-Output Self-Reduction**, not an automatic general-circuit bound. |
| **[03](03-curve-tensor-compression.md)** | **The Curve-Tensor Compression Law** | **`SURVIVED (REVISED)`** *(3B `ERASED`, 3A `SURVIVED` → batch pivot)* | **3B (`ERASED`):** Raw $\mathbb{F}_2$ flattening ranks of $T_{\text{chord}}$ ($n - 1$), $T_{\text{add}}$ ($n$), and $T_{\text{xcol}}$ ($|X|$) do **not** exceed single-clock modular addition ($p$ or $p - 1$; $M_3$ is trivially $|G|$ for *every* group), and $M_{\text{smul}}$ has **half rank** $\le (n-1)/2$ from $x(kP) = x((-k)P)$. **3A (`SURVIVED`):** Variable-base $x(k\cdot P)$ achieves **99.5% per-key bit-routing entropy** and **$5\times$ higher per-key min/max uniformity** ($0.446$ at $b = 9$) than single-clock $k\cdot x \bmod p$ ($0.088$) and cyclic shift ($0.000$), with exact $y$-sign invariance ($0.000$ on $x(kP)$, $1.000$ on $y_0(kP)$). Because single-instance $k\cdot P$ has $r = 1$, pivot 3A directly to **batch $m$-point scalar multiplication / Taproot batch verification** in `BitTensorGauge.lean`. |
| **[04B](04-williams-bending-avoidance.md)** | **Algebraic-Skeleton Witness Compression** *(Conjecture 4B)* | **`ERASED`** *(as hitting-set compressor; `SURVIVED (REVISED)` as non-large certification)* | **Major surprise:** Signed doubling+GLV orbits $\{\pm 2^t \lambda^a G\}$ are **$1.6\times$–$2.0\times$ SLOWER** (strictly worse!) than uniformly random subsets at killing affine and degree-$\le 2$ ANFs, matching the exact closed-form anti-compression bound $b^2 + b + 3$ ($59, 75, 93$ at $b = 7, 8, 9$ vs. random $40.9, 46.8, 56.8$) because $f(-P) = 1 \oplus f(P)$ saturates the $(b+1)$-dim $y_0$-subspace and turns every subsequent $-P$ into a 100% redundant constraint! Unsigned orbits $\{2^t \lambda^a G\}$ and arithmetic progressions $\{G, 2G, \dots\}$ match random subsets right at the $\mathbb{F}_2$ dimension floor $D_d + O(1)$ (zero cardinality compression). |

---

## 0. Verified Toy-Curve Ladder (`b = 5..11`) and Controls (`b = 5..10`)

Every curve below was discovered automatically and verified by exact brute-force point counting over $\mathbb{F}_p^2$, full-order cyclic generator enumeration ($n \cdot G = \mathcal{O}$ with $n - 1$ distinct affine points), and exhaustive per-point GLV verification $\lambda \cdot P = (\beta \cdot x(P) \bmod p,\, y(P))$ for all $P \in E_p \setminus \{\mathcal{O}\}$.

### 0A. Prime-Order `secp256k1`-Shaped GLV Ladder (`p ≡ 1 mod 3`, prime `n ≠ p`, verified `(β, λ)`)

| $b$ | Curve Equation | $p$ | $n = |E_p(\mathbb{F}_p)|$ | Generator $G$ | GLV $(\beta, \lambda)$ | Exact $c = 7$? |
|---:|---|---:|---:|---|---|---|
| 5 | $y^2 = x^3 + 2 \pmod{19}$ | 19 | 13 | $(4, 3)$ | $(7, 9)$ | Fallback\* |
| 6 | $y^2 = x^3 + 7 \pmod{43}$ | 43 | 31 | $(2, 12)$ | $(6, 5)$ | Yes |
| 7 | $y^2 = x^3 + 7 \pmod{97}$ | 97 | 79 | $(1, 28)$ | $(35, 55)$ | Yes |
| 8 | $y^2 = x^3 + 7 \pmod{211}$ | 211 | 199 | $(3, 33)$ | $(14, 106)$ | Yes |
| 9 | $y^2 = x^3 + 7 \pmod{433}$ | 433 | 397 | $(1, 21)$ | $(198, 362)$ | Yes |
| 10 | $y^2 = x^3 + 7 \pmod{907}$ | 907 | 967 | $(2, 165)$ | $(384, 824)$ | Yes |
| 11 | $y^2 = x^3 + 7 \pmod{1669}$ | 1669 | 1663 | $(2, 286)$ | $(248, 1344)$ | Yes |

> \* **Number-theoretic note on $b = 5$:** The only 5-bit primes with $p \equiv 1 \pmod 3$ are $p = 19$ and $p = 31$. For $y^2 = x^3 + 7 \pmod p$, their group orders are composite ($|E_{19}| = 12$, $|E_{31}| = 21$), so no 5-bit prime-order $c = 7$ GLV curve exists. At $b = 5$ only, the ladder selects the smallest $j = 0$ GLV curve $y^2 = x^3 + 2 \pmod{19}$ ($n = 13$, verified $\beta = 7, \lambda = 9$). Every rung $b = 6..11$ uses the exact `secp256k1` equation $y^2 = x^3 + 7 \pmod p$.

### 0B. Control A (Anomalous, $n = p$) & Control B (Maximally Smooth Cyclic, $y^2 = x^3 + 7$)

| $b$ | Control A: Anomalous Curve ($n = p$, Smart's Attack) | $n = p$ | Control B: Smooth Cyclic Curve ($y^2 = x^3 + 7$) | $n$ | Prime Factorization of $n$ |
|---:|---|---:|---|---:|---|
| 5 | $y^2 = x^3 + 10 \pmod{19}$ | 19 | $y^2 = x^3 + 7 \pmod{23}$ | 24 | $2^3 \cdot 3$ |
| 6 | $y^2 = x^3 + 7 \pmod{61}$ | 61 | $y^2 = x^3 + 7 \pmod{47}$ | 48 | $2^4 \cdot 3$ |
| 7 | $y^2 = x^3 + 7 \pmod{127}$ | 127 | $y^2 = x^3 + 7 \pmod{107}$ | 108 | $2^2 \cdot 3^3$ |
| 8 | $y^2 = x^3 + x + 48 \pmod{251}$ | 251 | $y^2 = x^3 + 7 \pmod{191}$ | 192 | $2^6 \cdot 3$ |
| 9 | $y^2 = x^3 + 7 \pmod{397}$ | 397 | $y^2 = x^3 + 7 \pmod{383}$ | 384 | $2^7 \cdot 3$ |
| 10 | $y^2 = x^3 + 7 \pmod{547}$ | 547 | $y^2 = x^3 + 7 \pmod{863}$ | 864 | $2^5 \cdot 3^3$ |

Note two extraordinary calibration points built into this ladder:
- At $b = 6, 7, 9, 10$, **Control A uses the literal `secp256k1` equation $y^2 = x^3 + 7 \pmod p$** with exact anomalous order $n = p$ (including the Mersenne prime $p = 127$).
- At **$b = 9$**, the Prime-Order curve ($p = 433, n = 397$) and the Anomalous curve ($p = 397, n = 397$) have the **exact same group order $n = 397$**, enabling a zero-sample-size-confounding head-to-head test of $n \ne p$ vs. $n = p$!

---

## 1. Eraser Test 1 — Sketch 01 (*The Two-Clock Law*)

### Methodology
For each bitwidth $b = 5..10$, we evaluate:
- **Forward map** $F(k) = x(k \cdot G)$ on $k \in \{1, \dots, n-1\}$ for Prime-Order ($n \ne p$), Anomalous ($n = p$), and Smooth-Order curves;
- **Inverse map** $D(\text{comp}(P)) = k$ where $\text{comp}(P) = (x \ll 1) \mid (y \bmod 2)$ is the $(b+1)$-bit compressed point;
- **Control C (`Aff full`):** Single-clock full-bitwidth affine map $k \mapsto (a k + c) \bmod p$ with odd $a \approx 0.618 p$;
- **Control C0 (`Aff a=1`):** Single-clock pure modular shift $k \mapsto (k + c) \bmod p$ (isolates the $O(1)$-carry-chain claim in Sketch 01);
- **Control D (`RandPerm`):** Uniformly random permutation of $\{1, \dots, n-1\}$, averaged over **16 deterministic seeds** (`mean ± std`).

We report both:
1. **Raw Walsh–Hadamard Discrepancy** $\Delta_{\text{clock}}^{\text{raw}} = \max_{\alpha \ne 0, \beta \ne 0} |\mathbb{E}_k[(-1)^{\langle \alpha, k \rangle \oplus \langle \beta, F(k) \rangle}]|$, and
2. **Centered / Debiased Cross-Clock Covariance** $\Delta_{\text{clock}}^{\text{cov}} = \max_{\alpha \ne 0, \beta \ne 0} |\mathbb{E}[(-1)^{\langle \alpha, k \rangle \oplus \langle \beta, F(k) \rangle}] - \mathbb{E}[(-1)^{\langle \alpha, k \rangle}]\mathbb{E}[(-1)^{\langle \beta, F(k) \rangle}]|$, which eliminates MSB-truncation artifacts whenever $p$ or $n$ sits just above $2^{b-1}$ (for example, $p = n = 547$ at $b = 10$, where raw $\Delta_{\text{clock}}^{\text{raw}} = 0.7619$ solely because bit 9 is zero on 93.6% of inputs, while true $\Delta_{\text{clock}}^{\text{cov}} = 0.2454$).

### Table 1A — Exact Debiased Cross-Clock Discrepancy $\Delta_{\text{clock}}^{\text{cov}}$ (and Scale-Normalized $\Delta_{\text{clock}}^{\text{cov}} \sqrt{n-1}$)

| $b$ | Prime $F(k)$ | Anom $F(k)$ ($n=p$) | Prime $D(P)$ | Anom $D(P)$ | Smooth $F(k)$ | Aff(full $a$) | Aff($a=1$) | RandPerm (16 seeds) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 5 | 1.0000 *(3.46)* | 0.9877 *(4.19)* | 1.0000 *(3.46)* | 0.9877 *(4.19)* | 0.7335 *(3.52)* | 0.7901 *(3.35)* | 0.8889 *(3.77)* | 0.8681 ± 0.0853 *(3.01)* |
| 6 | 0.8711 *(4.77)* | 0.6356 *(4.92)* | 0.8711 *(4.77)* | 0.6356 *(4.92)* | 0.5758 *(3.95)* | 0.9977 *(6.47)* | 0.9048 *(5.86)* | 0.6222 ± 0.0449 *(3.41)* |
| 7 | 0.5891 *(5.20)* | 0.4606 *(5.17)* | 0.5891 *(5.20)* | 0.4606 *(5.17)* | 0.4234 *(4.38)* | 0.6250 *(6.12)* | 0.9167 *(8.98)* | 0.4634 ± 0.0419 *(4.09)* |
| 8 | 0.4155 *(5.85)* | 0.3127 *(4.94)* | 0.4949 *(6.96)* | 0.3280 *(5.19)* | 0.3613 *(4.99)* | 0.6093 *(8.83)* | 0.8762 *(12.70)* | 0.3145 ± 0.0164 *(4.43)* |
| **9** | **0.2673 *(5.32)*** | **0.3131 *(6.23)*** | **0.2677 *(5.33)*** | **0.3131 *(6.23)*** | **0.2897 *(5.67)*** | **0.6528 *(13.57)*** | **0.9583 *(19.92)*** | **0.2365 ± 0.0090 *(4.71)*** |
| 10 | 0.1883 *(5.85)* | 0.2454 *(5.73)* | 0.1884 *(5.86)* | 0.2527 *(5.91)* | 0.1819 *(5.34)* | 0.5188 *(15.61)* | 0.8852 *(26.64)* | 0.1598 ± 0.0062 *(4.97)* |

*(Raw $\Delta_{\text{clock}}^{\text{raw}}$ at $b = 7..10$: Prime `0.5897, 0.4141, 0.2677, 0.1884`; Anom `0.4603, 0.3120, 0.3131, 0.7619 [MSB artifact at p=547]`; Smooth `0.4206, 0.3613, 0.2898, 0.1819`; Aff full `0.6250, 0.6095, 0.6528, 0.5188`; RandPerm `0.4631, 0.3144, 0.2364, 0.1598`.)*

### Table 1B — Middle Bit-Boundary Cut Rank ($\text{rank}_{\mathbb{F}_2}$ at $j = \lfloor b/2 \rfloor$) & Myhill–Nerode Carry-Automaton Width

Columns show `rk_LSB / rk_allbits (MN_high)` against maximum row count $2^j$ (`MN_high` counts distinct high-half residual functions $k_{\text{high}} \mapsto F(k_{\text{low}} + 2^j k_{\text{high}}) \gg \lfloor b/2 \rfloor$ across all $2^j$ prefixes $k_{\text{low}}$; `MN_full` equals $2^j$ for every map including $a = 1$ because low input bits pass through to low output bits).

| $b$ | $2^j$ | Prime $F(k)$ | Anom $F(k)$ ($n=p$) | Prime $D(P)$\* | Aff(full $a$) | Aff($a=1$) | RandPerm (16 seeds) |
|---:|---:|---|---|---|---|---|---|
| 5 | 4 | `2 / 4 (hi: 4)` | `3 / 4 (hi: 4)` | `4 / 6 (hi: 7)` | `4 / 4 (hi: 4)` | `3 / 4 (hi: 4)` | `2.8 / 4.0 (hi: 3.9)` |
| 6 | 8 | `4 / 8 (hi: 8)` | `8 / 8 (hi: 8)` | `7 / 8 (hi: 8)` | `4 / 8 (hi: 8)` | `4 / 8 (hi: 4)` | `4.0 / 8.0 (hi: 7.9)` |
| 7 | 8 | `8 / 8 (hi: 8)` | `8 / 8 (hi: 8)` | `13 / 16 (hi: 16)` | `8 / 8 (hi: 8)` | `4 / 7 (hi: 4)` | `7.8 / 8.0 (hi: 8.0)` |
| 8 | 16 | `12 / 16 (hi: 16)` | `15 / 16 (hi: 16)` | `16 / 16 (hi: 16)` | `12 / 16 (hi: 16)` | `5 / 12 (hi: 4)` | `13.0 / 16.0 (hi: 16.0)` |
| **9** | **16** | **`16 / 16 (hi: 16)`** | **`16 / 16 (hi: 16)`** | **`28 / 32 (hi: 32)`** | **`15 / 16 (hi: 16)`** | **`4 / 11 (hi: 4)`** | **`16.0 / 16.0 (hi: 16.0)`** |
| 10 | 32 | `30 / 32 (hi: 32)` | `18 / 32 (hi: 32)`\*\* | `32 / 32 (hi: 32)` | `26 / 32 (hi: 32)` | `4 / 17 (hi: 5)` | `30.4 / 32.0 (hi: 32.0)` |

> \* For $D(P)$, input width is $b + 1$ bits, so $2^{\lfloor (b+1)/2 \rfloor} = 8, 8, 16, 16, 32, 32$ for $b = 5..10$.  
> \*\* At $b = 10$, Anomalous $p = n = 547$ has only $\lceil 547/32 \rceil = 18$ populated columns in the $32 \times 32$ split (`k_high >= 18` is zero-padded), so `18/32` is **100% maximal** for $n = 547$ (and `rk_allbits = 32/32`, `MN_high = 32/32`).

### Crucial Diagnostic & Verdict — Sketch 01: **`ERASED`**
1. **Smart's-Attack Control ($n = p$ vs. $n \ne p$) completely falsifies Boolean Two-Clock separation:**
   At $b = 9$ (exact same group order $n = 397$), Prime-Order ($p = 433, n = 397$) and Anomalous ($p = n = 397$) have **identical** maximal bit-cut ranks (`16/16`), **identical** maximal carry-automaton widths (`hi: 16/16`), and virtually indistinguishable cross-clock WHT discrepancies (`0.2673` vs. `0.3131`). Across $b = 6..10$, both Prime and Anomalous scale strictly as $\Theta(\sqrt{b/n})$ with normalized $\Delta_{\text{clock}}^{\text{cov}}\sqrt{n-1} \approx 5.2\text{–}6.2$, matching `RandPerm` ($\approx 4.1\text{–}5.0$, with the $\sim 1.2\times$ factor explained by $F(k) = F(n-k)$ reducing independent samples by $2\times$).
2. **Conjecture 1A's single-clock carry-width premise is also refuted for full-bitwidth $a$:**
   While pure modular addition $k \mapsto (k + c) \bmod p$ ($a = 1$) indeed has $O(1)$ carry width (`MN_high = 4–5`, `rk_LSB = 4`), **full-bitwidth single-clock multiplication** $k \mapsto (a k + c) \bmod p$ *already* hits maximal `MN_high = 2^j` (`32/32` at $b = 10$) and `rk_allbits = 32/32`, because $\lfloor a k_{\text{low}} / 2^j \rfloor$ takes $2^j$ distinct carry states! (It *does* preserve a large constant WHT peak $\Delta_{\text{clock}}^{\text{cov}} \approx 0.52\text{–}0.65$, separating affine maps from curves, but *not* separating $n = p$ from $n \ne p$ or curves from random permutations.)
3. **Scientific Conclusion:** Sketch 01 triggered its own explicit kill criterion. The real Two-Clock obstruction behind Smart's attack ($n = p$ vs. $n \ne p$) is **strictly $p$-adic / algebraic** (whether the formal-group reduction kernel over $\mathbb{Z}/p^2\mathbb{Z}$ matches the group order $n$), and is **invisible** to Boolean WHT, $\mathbb{F}_2$ bit-cut rank, and carry-automaton width.

---

## 2. Eraser Test 2 — Sketch 02 (*The Equivariant Cut Law*)

### Table 2A — Exact Group-Addition Mutual Information $I(h(P + Q);\, h(P), h(Q))$ [bits] over all $n^2$ pairs

We evaluate all $2b$ single-bit coordinate observables ($\text{bit}_i(x), \text{bit}_i(y)$) and all $\binom{2b}{2}$ two-bit pairs on Prime-Order $E_p$, Smooth-Order $E_p$, unstructured Random Permutations (`RandPerm`, 16 seeds), and **Negation-Symmetric Random Permutations** (`RandSym`, 16 seeds preserving $\{+k, -k\} \leftrightarrow \{(x, y), (x, p - y)\}$ so $x(-P) = x(P)$ even-function symmetry is isolated from elliptic-curve addition!). We compare these directly against the true scalar bit $\text{LSB}(D(P))$ and smooth subgroup quotients $h_{\text{sub}, q}(P) = \mathbf{1}[D(P) \equiv 0 \pmod q]$.

#### 1-Bit Observables (max / mean) vs. True Subgroup Quotients
| $b$ | Prime 1-bit `(max / mean)` | Best bit | Smooth 1-bit `(max / mean)` | `RandPerm` 1-bit max | `RandSym` 1-bit max | Prime $\text{LSB}(D(P))$ | Smooth $h_{\text{sub}, q=2}$ |
|---:|---:|---|---:|---:|---:|---:|---:|
| 5 | `0.19541 / 0.04993` | `x[2]` | `0.02013 / 0.00476` | `0.05072 ± 0.04362` | `0.10569 ± 0.06326` | `0.00430` | **`1.00000`** |
| 6 | `0.04166 / 0.01045` | `x[4]` | `0.00681 / 0.00144` | `0.01333 ± 0.00637` | `0.06453 ± 0.04646` | `0.00075` | **`1.00000`** |
| 7 | `0.00419 / 0.00107` | `x[0]` | `0.00926 / 0.00128` | `0.00275 ± 0.00107` | `0.00642 ± 0.00487` | `0.00012` | **`1.00000`** |
| 8 | `0.00322 / 0.00042` | `x[0]` | `0.00182 / 0.00028` | `0.00045 ± 0.00014` | `0.00138 ± 0.00053` | `0.00002` | **`1.00000`** |
| 9 | `0.00081 / 0.00016` | `x[8]` | `0.00048 / 0.00008` | `0.00007 ± 0.00003` | `0.00032 ± 0.00018` | **`0.00000`** | **`1.00000`** |

#### 2-Bit Observables (max / mean) vs. Smooth $q = 3$ Subgroup Quotients
| $b$ | Prime 2-bit `(max / mean)` | Smooth 2-bit `(max / mean)` | `RandPerm` 2-bit max | `RandSym` 2-bit max | Smooth $h_{\text{sub}, q=3}$ (1b) | Smooth $D(P) \bmod 3$ (2b) |
|---:|---:|---:|---:|---:|---:|---:|
| 5 | `0.70001 / 0.21234` | `0.22689 / 0.08979` | `0.44650 ± 0.16728` | `0.63820 ± 0.12866` | `0.47385` | **`1.58496`** |
| 6 | `0.22404 / 0.07767` | `0.11303 / 0.02489` | `0.08664 ± 0.01435` | `0.20882 ± 0.05593` | `0.47385` | **`1.58496`** |
| 7 | `0.04662 / 0.01344` | `0.02342 / 0.00727` | `0.01335 ± 0.00161` | `0.03620 ± 0.00877` | `0.47385` | **`1.58496`** |
| 8 | `0.00839 / 0.00265` | `0.00875 / 0.00224` | `0.00215 ± 0.00023` | `0.00604 ± 0.00115` | `0.47385` | **`1.58496`** |
| 9 | `0.00301 / 0.00084` | `0.00363 / 0.00061` | `0.00053 ± 0.00007` | `0.00160 ± 0.00024` | `0.47385` | **`1.58496`** |

**Exact Fourier Diagnosis of the `x[i]` vs. `RandPerm` Gap:**
Without the `RandSym` control, Prime `x[8]` (`0.00081` at $b = 9$) would look $11\times$ above `RandPerm` (`0.00007`). In fact, the leading term of $I(h(P+Q); h(P), h(Q))$ is controlled by the additive triple-sum $\sum_{r \ne 0} \hat{g}(r)^3$ where $g = (-1)^h$:
- Because $x(-P) = x(P)$ is **even**, all Fourier coefficients $\hat{g}(r)$ are **purely real**, preventing conjugate cancellation and giving $I \sim O(1/n)$ — reproduced directly by `RandSym` (`0.00032 ± 0.00018`, with Prime only $\sim 2\times$ higher from the extra 3-fold GLV symmetry $y(\lambda P) = y(P)$).
- Conversely, $y_0(P)$ and $\text{LSB}(D(P))$ are **odd** ($h(-P) = 1 - h(P)$), making $\hat{g}(r)$ **purely imaginary** so $\hat{g}(r)^3 + \hat{g}(-r)^3 = 0$ identically and $I \sim O(1/n^2)$ (`0.00000` at $b = 9$).

### Table 2B — GLV Fixed-$y$ Triple Coordination & Low-Degree Elimination Survival

Over all non-identity points $P = (x, y)$ with $x \ne 0$ (partitioning into exact GLV triples $(x, \beta x, \beta^2 x)$ sharing the same $y$), let $B_a = \text{LSB}(D(\phi^a(P)))$ for $a \in \{0, 1, 2\}$.

| $b$ | #Triples | $I(B_0; B_1)$ | $I(B_2; B_0, B_1)$ | $\text{TC}(B_0, B_1, B_2)$ | Parity Bias | $\text{rank}_{\mathbb{F}_2}(3b_n)$ | Indep. Rank | $\deg(f)$ | $\deg(\bigoplus B_a)$ | Best Aff Bias (`f` / 7-par) | Oracle `f(P)→f(φP)` (aff / deg-2?) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| 5 | 4 | 0.08170 | 0.12581 | 0.20752 | 0.00000 | **12 / 12** | 11.19 | 1 | 1 | `1.000 / 1.000` | `1.000` / YES |
| 6 | 10 | 0.02905 | 0.04902 | 0.07807 | 0.00000 | **15 / 15** | 15.00 | 2 | 2 | `0.733 / 0.733` | `0.733` / YES |
| 7 | 26 | 0.00427 | 0.00795 | 0.01223 | 0.00000 | **21 / 21** | 21.00 | 3 | 3 | `0.436 / 0.538` | `0.487` / **NO** |
| 8 | 66 | 0.00007 | 0.00015 | 0.00022 | 0.00000 | **24 / 24** | 24.00 | 4 | 4 | `0.313 / 0.515` | `0.293` / **NO** |
| 9 | 132 | 0.00066 | 0.00137 | 0.00203 | 0.00000 | **27 / 27** | 27.00 | 4 | 4 | `0.253 / 0.273` | `0.232` / **NO** |

#### Depth-2 / Input-Restriction Elimination Survival (`single f` vs. `GLV 3-output F_3`: `any` / `all`)
| $b$ | 1-Var Non-Affine (`single / GLV-any / GLV-all`) | 2-Var Non-Affine (`single / GLV-any / GLV-all`) | 1-Var Non-Deg-2 (`single / GLV-any`) | Best Single $B_2$-Gate Acc (`1-out / 3-out joint`) | GLV $x$-bit Max MI |
|---:|---:|---:|---:|---:|---:|
| 5 | `0.00 / 0.00 / 0.00` | `0.00 / 0.00 / 0.00` | `0.00 / 0.00` | `0.833 / 0.667` | `0.25163` |
| 6 | `0.71 / 0.79 / 0.36` | `0.28 / 0.39 / 0.08` | `0.00 / 0.00` | `0.800 / 0.233` | `0.08497` |
| 7 | `1.00 / 1.00 / 1.00` | `0.86 / 0.95 / 0.68` | `0.56 / 0.62` | `0.590 / 0.179` | `0.03905` |
| 8 | `1.00 / 1.00 / 1.00` | `1.00 / 1.00 / 1.00` | `1.00 / 1.00` | `0.606 / 0.222` | `0.01722` |
| 9 | `1.00 / 1.00 / 1.00` | `1.00 / 1.00 / 1.00` | `1.00 / 1.00` | `0.571 / 0.192` | `0.01140` |

### Verdict — Sketch 02: **`SURVIVED (REVISED)`**
- **What survived strongly:**
  1. **Subgroup-Free Equivariant Cut Separation:** Smooth-order curves exhibit exact $O(1)$-bit equivariant cuts ($1.00000\text{ bits}$ for $q=2$, $1.58496\text{ bits}$ for $q=3$), while prime-order curves kill *every* small equivariant cut — driving even the ground-truth $\text{LSB}(D(P))$ to `0.00000 bits` at $b = 9$.
  2. **GLV 3-Output $\mathbb{F}_2$-Independence & Coupling:** Despite $k + (\lambda k \bmod n) + (\lambda^2 k \bmod n) \in \{n, 2n\}$, the concatenated $3b_n$-bit scalar matrix attains **100% full $\mathbb{F}_2$-rank** at every bitwidth (`12/12` through `27/27`), triple LSB correlation vanishes (`TC = 0.00203` at $b = 9$, exact parity bias `0.00000` by negation symmetry), GLV coupling lifts 2-var restriction survival (`0.86 → 0.95` at $b=7$), and giving $\text{LSB}(D(P))$ for free as an oracle provides **zero** affine or degree-$\le 2$ leverage on $\text{LSB}(D(\phi(P)))$.
- **Required Revision:** Raw coordinate bits on smooth curves *also* have near-zero MI (one must compute an algebraic quotient like Legendre/cofactor multiplication), and general Boolean circuits are not forced to keep intermediate wires equivariant. Therefore, Sketch 02 should be formalized as **(a) a Subgroup-Free Approximate-Homomorphism Obstruction** (Gowers quasirandomness / simplicity on prime $\mathbb{Z}_n$) and **(b) a GLV 3-Output Self-Reduction Amplifier**, not claimed as a standalone general-circuit lower bound.

---

## 3. Eraser Test 3 — Sketch 03 (*The Curve-Tensor Compression Law*)

### Table 3A — Exact $\mathbb{F}_2$-Ranks of Curve Tensor Flattenings vs. Single-Clock Arithmetic

| $b$ | $p$ | $n$ | `EC_lsb` ($n\times n$) | `EC_half` ($n\times n$) | `EC_3D` ($n\times n^2$) | `EC_smul` ($(n-1)^2$) | `EC_xcol` ($|X|\times |X|^2$) | `Add_lsb` ($p\times p$) | `Add_half` ($p\times p$) | `Add_3D` ($p\times p^2$) | `Mul*_lsb` ($(p-1)^2$) | `Mul*_half` ($(p-1)^2$) | `Mul_3D` ($p\times p^2$) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 5 | 19 | 13 | 12 / 13 | 12 / 13 | 13 / 13 | **6 / 12** | 6 / 6 | 19 / 19 | 19 / 19 | 19 / 19 | **10 / 18** | 17 / 18 | 19 / 19 |
| 6 | 43 | 31 | 30 / 31 | 30 / 31 | 31 / 31 | **15 / 30** | 15 / 15 | 43 / 43 | 43 / 43 | 43 / 43 | **22 / 42** | 41 / 42 | 43 / 43 |
| 7 | 97 | 79 | 78 / 79 | 78 / 79 | 79 / 79 | **38 / 78** | 39 / 39 | 96 / 97 | 96 / 97 | 97 / 97 | **49 / 96** | 96 / 96 | 97 / 97 |
| 8 | 211 | 199 | 198 / 199 | 198 / 199 | 199 / 199 | **98 / 198** | 99 / 99 | 211 / 211 | 211 / 211 | 211 / 211 | **106 / 210** | 208 / 210 | 211 / 211 |
| 9 | 433 | 397 | 396 / 397 | 396 / 397 | 397 / 397 | **198 / 396** | 198 / 198 | 432 / 433 | 432 / 433 | 433 / 433 | **217 / 432** | 432 / 432 | 433 / 433 |

**Exact Algebraic Explanation (Why Conjecture 3B is `ERASED`):**
1. For **every** group $G$, the 3D addition flattening $M_3[P, (Q, R)] = \mathbf{1}[P + Q = R]$ has weight-1 columns spanning all standard basis vectors $e_P$, so $\text{rank}_{\mathbb{F}_2}(M_3) = |G|$ identically for $E_p$, $(\mathbb{Z}_p, +)$, and $(\mathbb{Z}_p, \cdot)$.
2. Both `EC_lsb` / `EC_half` ($n - 1$, since $x(kG) = x(-kG)$ forces even row weight so $(X-1) \mid f(X)$) and single-clock `Add_lsb` / `Add_half` ($p$ when $p \equiv 3 \bmod 4$, $p - 1$ when $p \equiv 1 \bmod 4$) hit near-full circulant rank over $\mathbb{F}_2$ — **zero rank gap** between elliptic addition and single-clock modular addition!
3. Worse still for 3B, `EC_smul` ($x(k \cdot P)$) drops to **half rank** $\le (n-1)/2$ because rows $k$ and $n - k$ are identical ($x(kP) = x((-k)P)$), mirroring `Mul*_lsb`'s exact rank $(p - 1)/2 + 1$ (from $\text{bit}_0((-z)\bmod p) = 1 \oplus \text{bit}_0(z)$).

### Table 3B — Variable-Base Bit-Routing Demand Matrix $R_{ij} = \mathbb{E}_k[\text{Inf}_k(i \to j)]$

Comparing **Variable-Base `EC k·P`** ($x$-to-$x$ bits over valid curve pairs $(x, x \oplus 2^i)$), **Single-Clock Modular Multiplication** ($k \cdot x \bmod p$), and **Cyclic Bit-Shift** ($\text{rotl}_b(x, k)$).

| $b$ | `EC k·P`: mean / $H\%$ / min÷max / **per-key $H\%$** / **per-key min÷max** | `ModMul k·x`: mean / $H\%$ / min÷max / **per-key $H\%$** / **per-key min÷max** | `RotL`: mean / $H\%$ / min÷max / **per-key $H\%$** / **per-key min÷max** |
|---:|---|---|---|
| 5\* | `0.320 / 0.880 / 0.000 / 0.632 / 0.000` | `0.446 / 0.994 / 0.473 / 0.862 / 0.000` | `0.200 / 1.000 / 1.000 / 0.500 / 0.000` |
| 6 | `0.469 / 0.993 / 0.400 / 0.851 / 0.000` | `0.482 / 0.999 / 0.680 / 0.929 / 0.090` | `0.167 / 1.000 / 1.000 / 0.500 / 0.000` |
| 7 | `0.479 / 0.999 / 0.675 / 0.964 / 0.079` | `0.488 / 1.000 / 0.832 / 0.942 / 0.081` | `0.143 / 1.000 / 1.000 / 0.500 / 0.000` |
| 8 | `0.491 / 1.000 / 0.896 /` **`0.989 / 0.325`** | `0.493 / 1.000 / 0.938 / 0.961 / 0.097` | `0.125 / 1.000 / 1.000 / 0.500 / 0.000` |
| **9** | **`0.498 / 1.000 / 0.929 / 0.995 / 0.446`** | `0.496 / 1.000 / 0.952 / 0.963 / 0.088` | `0.111 / 1.000 / 1.000 / 0.500 / 0.000` |

> \* At $b = 5$ ($p = 19, n = 13$), only $6$ valid $x$-coordinates exist and bit 4 has `0` valid curve flip pairs (`pair_counts = [1, 1, 1, 1, 0]`). At $b = 6..9$, every bit has valid pairs (at $b = 9$: `[50, 47, 45, 39, 47, 37, 39, 42, 34]`).  
> **Exact $y$-sign bit check (all $b = 5..9$):** Flipping the sign bit of $y(P)$ ($P \mapsto -P$) has influence **`0.000000`** on every bit of $x(k \cdot P)$ (exact negation invariance $x(k(-P)) = x(kP)$) and **`1.000000`** on $y(k \cdot P) \bmod 2$.

Explicit $7 \times 7$ routing matrix $R_{ij}$ at $b = 7$ ($y^2 = x^3 + 7 \pmod{97}$, $n = 79$):
```text
i\j   j=0    j=1    j=2    j=3    j=4    j=5    j=6
 0 | 0.490  0.473  0.484  0.507  0.501  0.513  0.462
 1 | 0.462  0.462  0.474  0.449  0.506  0.487  0.404
 2 | 0.476  0.454  0.476  0.476  0.491  0.498  0.498
 3 | 0.564  0.388  0.476  0.549  0.557  0.418  0.381
 4 | 0.454  0.484  0.520  0.535  0.462  0.498  0.454
 5 | 0.527  0.469  0.498  0.484  0.520  0.505  0.440
 6 | 0.462  0.397  0.462  0.513  0.526  0.449  0.423
```

### Verdict — Sketch 03: **`SURVIVED (REVISED)`**
- **Conjecture 3B (`ERASED`):** Raw $\mathbb{F}_2$ flattening ranks do not separate curve tensors from single-clock modular arithmetic.
- **Conjecture 3A (`SURVIVED`, pivot to batch routing):** Variable-base $x(k \cdot P)$ exhibits genuinely stronger **per-key** bit diffusion than both cyclic shifts (`99.5%` vs. `50.0%` per-key entropy) and modular multiplication (`0.446` vs. `0.088` per-key min/max ratio at $b = 9$ — **$5\times$ higher**, because small keys like $k = 2, 4$ are mere shifts in $k \cdot x \bmod p$ whereas even point doubling $2 \cdot P$ fully avalanches $x(P)$!). However, since single-clock `ModMul` *already* achieves average $H\% = 1.000$ and $\text{mean} = 0.496$ yet has $O(b \log b)$ circuits, and single-point $k \cdot P$ only routes $r = 1$ payload, the actionable Lean path is **batch $m$-point scalar multiplication / Taproot batch verification** $(k, P_1, \dots, P_m) \mapsto (k P_1, \dots, k P_m)$ directly invoking `BitTensorGauge.uniform_demand_edge_lower_bound`.

---

## 4. Eraser Test 4 — Sketch 04B (*Algebraic-Skeleton Witness Compression*)

### Methodology
On prime-order GLV curves $b = 6, 7, 8, 9$, we encode each point $P \in E_p \setminus \{\mathcal{O}\}$ losslessly by its $(b+1)$-bit compressed vector $u(P) = (x_0, \dots, x_{b-1}, y_0)$ and target $f(P) = \text{LSB}(D(P))$. Using exact incremental $\mathbb{F}_2$ Gaussian elimination over the monomial feature space of dimension $D_1 = b + 2$ (affine, $\deg \le 1$) and $D_2 = 1 + (b+1) + \binom{b+1}{2}$ (quadratic ANF, $\deg \le 2$), we measure the exact minimum prefix size $|S|$ required to make $A_S c = f_S$ inconsistent (killing **100%** of all $2^{D_d}$ approximating functions) for:
- **(a) Signed Doubling+GLV Orbit:** $\{\pm 2^t \lambda^a G\}$ (BFS in $t$, interleaving $+P$ and $-P$);
- **(a') Unsigned Doubling+GLV Orbit:** $\{2^t \lambda^a G\}$ (diagnostic isolating $\pm P$ pairing);
- **(b) Arithmetic Progression:** $\{G, 2G, 3G, \dots\}$;
- **(c) Uniformly Random Subsets:** 50 deterministic trials (`mean ± std` and `[min, max]`).

### Table 4 — Exact Minimum Hitting-Set Size $|S|$ to Kill 100% of Affine ($\deg \le 1$) & Quadratic ($\deg \le 2$) ANFs

| $b$ | $n-1$ | $\deg$ | $\dim D_d$ | (a) Signed GLV $\{\pm 2^t \lambda^a G\}$ | (a') Unsigned GLV $\{2^t \lambda^a G\}$ | (b) Arith. Prog. $\{tG\}$ | (c) Random (50 trials, mean ± std) | Random `[min, max]` | Signed-GLV / Random |
|---:|---:|---:|---:|---:|---:|---:|---:|---|---:|
| 6 | 30 | 1 | 8 | **15** | 8 | 9 | `10.76 ± 2.89` | `[5, 19]` | `1.39×` *(slower)* |
| 6 | 30 | 2 | 29 | `FAIL(30)`\* | `FAIL(15)`\* | `FAIL(30)`\* | `FAIL` (0/50)\* | — | — |
| 7 | 78 | 1 | 9 | **13** | 8 | 12 | `10.58 ± 2.48` | `[7, 19]` | `1.23×` *(slower)* |
| 7 | 78 | 2 | 37 | **59** | `FAIL(39)`\*\* | 38 | `40.88 ± 4.37` | `[33, 52]` | **`1.44×` *(+4.1σ slower)*** |
| 8 | 198 | 1 | 10 | **17** | 9 | 9 | `10.86 ± 2.00` | `[6, 15]` | **`1.57×` *(+3.1σ slower)*** |
| 8 | 198 | 2 | 46 | **75** | 47 | 49 | `46.80 ± 2.73` | `[37, 52]` | **`1.60×` *(+10.3σ slower)*** |
| 9 | 396 | 1 | 11 | **21** | 11 | 8 | `12.06 ± 2.73` | `[7, 24]` | **`1.74×` *(+3.3σ slower)*** |
| 9 | 396 | 2 | 56 | **93** | 58 | 56 | `56.80 ± 2.50` | `[50, 62]` | **`1.64×` *(+14.5σ slower)*** |

> \* **At $b = 6$ ($n = 31$, only $|X| = 15$ distinct $x$-values):** the $30 \times 29$ quadratic feature matrix has exact rank $22$ ($15$ from $x$-monomials + $7$ from $y_0$-monomials), so $\text{LSB}(D(P)) = g(x) \oplus y_0$ admits an exact degree-2 ANF interpolation on all 30 points (confirming $\deg(f) = 2$ in Table 2B).  
> \*\* **At $b = 7$ ($n = 79$):** $\langle 2, \lambda \rangle \subset \mathbb{Z}_{79}^*$ is the index-2 quadratic-residue subgroup of size $39$ (missing $-1$); all $39$ points span rank $37$, and the 2 redundant rows happen to have consistent parity, leaving 1 surviving degree-2 polynomial.

### Exact Closed-Form Explanation of Signed-Orbit Anti-Compression (`59, 75, 93`)
Why is the signed orbit $\{\pm 2^t \lambda^a G\}$ dramatically **worse** than random subsets — by up to **$+14.5\sigma$**?!
1. Because $n$ is odd, $D(-P) = n - D(P) \implies f(-P) = 1 \oplus f(P)$, while $u(-P) = u(P) \oplus e_{y_0}$.
2. For **affine** ($\deg \le 1$), the very first pair $\{+G, -G\}$ fixes the coefficient of $y_0$ to $1$; **every subsequent $-P$ is 100% linearly redundant**, wasting half of all points ($15 \approx 2 \cdot 8 - 1$, $17 \approx 2 \cdot 9 - 1$, $21 \approx 2 \cdot 11 - 1$).
3. For **quadratic** ($\deg \le 2$), the difference $\varphi_2(+P) \oplus \varphi_2(-P)$ lives exclusively in the $(b+1)$-dimensional $y_0$-subspace $\{y_0, x_0 y_0, \dots, x_{b-1} y_0\}$. Once $b + 1$ negated points force all $x_i y_0$ terms to $0$ and $y_0$ to $1$, **every remaining $-P$ is 100% redundant**! The $x$-only quadratic subspace has dimension $1 + b + \binom{b}{2}$, requiring $1 + b + \binom{b}{2}$ pairs plus 1 contradiction point:
   $$|S|_{\text{signed}, \deg 2} = 2\left(1 + b + \binom{b}{2}\right) + 1 = b^2 + b + 3.$$
   Checking the formula against exact measurements:
   - $b = 7$: $7^2 + 7 + 3 = \mathbf{59}$ (observed: **`59`**)
   - $b = 8$: $8^2 + 8 + 3 = \mathbf{75}$ (observed: **`75`**)
   - $b = 9$: $9^2 + 9 + 3 = \mathbf{93}$ (observed: **`93`**)
   At $b = 9$, even though $\langle 2, \lambda \rangle$ already contains $-1$ (`signed_orb = unsigned_orb = 132`), simply **not** interleaving $+P$ and $-P$ drops the hitting set from `93` straight down to `58` — matching `ArithP` (`56`) and `Random` (`56.80 ± 2.50`)!

### Verdict — Sketch 04B: **`ERASED`** *(for hitting-set size compression)* / **`SURVIVED (REVISED)`** *(as non-large `Avoid` certification)*
- Algebraic orbits do **not** compress low-degree ANF hitting sets below the $\mathbb{F}_2$ dimension floor $D_d + O(1)$, and **$\pm$-paired orbits are provably anti-compressive by nearly $2\times$** for $\text{LSB}(D(P))$.
- **Practical engineering payoff for `ec-setcover`:** When mining witness pools for $\text{LSB}(D(P))$, **never** pack both $+P$ and $-P$ into the witness set (pick one canonical representative per $\{P, -P\}$ pair to avoid 50% linear redundancy!).
- **Theory payoff for Sketch 04:** Conjecture 4B's value is *not* smaller $|S|$; it is **non-large algebraic certification** of $v_S$ (via curve identities) paired with **Williams's Algorithmic Method / Polynomial-Bending `CAPP` (Conjecture 4A)**, which remains untouched and immune to Natural Proofs.

---

## 5. Concrete Recommendations for Lean-Proving Mode (`RhoFloor/`)

Based on this Eraser-Test sweep, here is the strict promotion / pruning roadmap before spending Lean proving hours on `mac`:

1. **DO NOT formalize** Boolean WHT / bit-cut / carry-automaton Two-Clock separation (**Sketch 01**) or raw $\mathbb{F}_2$ tensor-flattening rank gaps (**Sketch 03B**) or signed-orbit ANF compression (**Sketch 04B**). All three are cleanly falsified at $b = 5..10$.
2. **PROMOTE — Sketch 03A (Batch Variable-Base Routing → `BitTensorGauge.lean`):**
   Formalize the **Batch $m$-Point `secp256k1` Scalar-Multiplication / Taproot Batch-Verification** embedding into `BitTensorGauge.uniform_demand_edge_lower_bound`. Because $(k, (P_1, \dots, P_m)) \mapsto (k P_1, \dots, k P_m)$ uses the transitive, regular action of $\mathbb{Z}_n^*$ on $E_p \setminus \{\mathcal{O}\}$ across $r = m$ payloads (and achieves `99.5%` per-key bit-routing entropy), this yields an **unconditional superlinear trivalent bit-tensor volume lower bound** without touching Razborov–Rudich Natural Proofs.
3. **PROMOTE — Sketch 02 (Subgroup-Free Equivariant Cut Lemma + GLV Self-Reduction):**
   - Formalize the exact **Prime-Order Simplicity / Equivariant-Cut Obstruction**: on any prime-order cyclic group $\mathbb{Z}_n$, every exact (or low-defect approximate) group homomorphism $h : E_p \to \{0,1\}^r$ with $2^r < n$ must be constant, contrasting cleanly with smooth-order curves ($q \mid n$) where $h_{\text{sub}, q}$ achieves exact $I = \log_2 q$ bits.
   - Formalize the **GLV 3-Output Amplification Reduction**: any circuit of size $s$ for $\text{LSB}(D(P))$ yields a circuit of size $\le 3s + O(\text{mul}_\beta)$ for the 3-output fixed-$y$ map $P \mapsto (\text{LSB}(D(P)), \text{LSB}(D(\phi(P))), \text{LSB}(D(\phi^2(P))))$ whose outputs are empirically full-rank and oracle-unpredictable over $\mathbb{F}_2$.
4. **PIVOT — Sketch 01 (True Algebraic Two-Clock Obstruction):**
   If revisiting Sketch 01 in Lean later, formalize **Smart's $p$-adic lift criterion** directly on $E(\mathbb{Z}/p^2\mathbb{Z})$ (where $n = p$ yields an explicit group isomorphism onto $(\mathbb{F}_p, +)$ while $n \ne p$ obstructs it), rather than Boolean bit cuts.
5. **CONTINUE — Sketch 04A (`RangeAvoidanceDeepFloor.lean` & `WilliamsAlgorithmicFloor.lean`):**
   Keep investing Lean effort in Williams's non-natural `#SAT`/`CAPP` → lower-bound engine and Korten's `Avoid` framework; for concrete witness mining (`ec-setcover`), apply the Test 4 finding by deduplicating $\{+P, -P\}$ pairs when targeting $\text{LSB}(D(P))$.
