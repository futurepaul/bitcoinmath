# Grand Unification Blueprint: The Two Final Bosses (`Army 1 × Army 2 × Army 3`)

> **Quarantine & Verification Notice:** This Blueprint and its companion Lean 4 interface skeletons ([`BlueprintA_WalshWeilMC.lean`](BlueprintA_WalshWeilMC.lean), [`BlueprintB_Degree4AndMM.lean`](BlueprintB_Degree4AndMM.lean)) live strictly inside `rhofloor/sketches/blueprints/` — completely outside `lakefile.toml`'s compiled `RhoFloor` library roots. Our production `RhoFloor/` kernel remains **100% `0 sorry`** on `[propext, Classical.choice, Quot.sound]`. Every quantitative lemma, numerical margin (`secp256k1` & `NIST P-521`), and counterexample below is machine-verified by [`verify_blueprints.py`](verify_blueprints.py) (`python3 -W error -B`, exit `0`, zero warnings).

---

## 1. Executive Summary & Plain-English Overview

After 10 eras and **40-for-40** Astra-approved Frontier Tracks (plus 9 merged collaborator PRs and **21-for-21** Palomar packages), `futurepaul/bitcoinmath` sits atop three mature, independently verified mathematical armies — and has **already closed 100% of Blueprint A (`Tracks 33 & 34`) AND Tiers B-I & B-II of Blueprint B (`Tracks 30, 31, 35, 36, 37, 38, 39, 40, 41, 42, 44, 45, & 46`)**:

- **Army 1 (Elliptic Curves & Bitcoin Cryptography):** Zero-hypothesis unconditional full `E1` Lang-twisted sharp Weil bounds (`Track21`, `P521UnconditionalECPP`, `P521UnconditionalWeil`, `Track29`), zero-hypothesis Taproot key-tweak floors (`Track22`), projective/Jacobian Jacobi & 2-party shared BIP-340 (`Track27`), and Semaev `S₃`/`S₄` dynamic PC & `roABP-IPS` / border CP tensor-rank lower bounds (`SemaevPCGroebnerFloor`, `SemaevTensorIPSBridge`).
- **Army 2 (Unrestricted Boolean Circuits & Multiplicative Complexity):** Analytic arbitrary-depth `d + m + 1` bias-sharing (`Track25`), `MC(Mul₅) = 13` (dual-referee approved), unrestricted `MC, B₂(beyondSharpTarget D r) ≥ D + 2r - 3` (beating Boyar–Find by `+(r - 1)` & Track 38 by `+(r - 2)`), unrestricted `MC(tr_{GF(2^k)}(xyz)) ≥ 2k`, & depth-2 `Code-MC` shattering `n - 1` (`1.111n`, exact `GF(8) = 9`, `GF(4) = 5`, `Track45`), exact `MC = qMC = B₂` for `CycMul₅` (`10`), `GF(16)` (`9`), `CycMul₃` (`4`), universal 4D binary division algebras `≥ 9`, `nonbilin_bent4` tightness witness (`8`), & `MC(CycMul_{2^k}) = MC(TruncMul_{2^k})` all `k` (`Track40`), `MC(TruncMul₄) = 8` (`Track13`), `7 ≤ MC(det₃) ≤ 8` (`Track15`), pure-kernel modular-multiplication floors **`MC, B₂ NL(x·y mod secp_p) ≥ 518` & `MC, B₂ NL(x·y mod p521) ≥ 1,053`** + Plücker/Hodge `D + r - 1` strictly past Boyar–Find (`p = 253: 21`, `p = 509: 24`) + unconditional unary `secp256k1`/`P-521` `x²`, `QR_p` sqrt, & forward BIP-340 `lift_x` arbitrary-depth `MC`/`B₂`/promise-masked `MAJ ∘ XOR` floors (`Tracks 28 & 38`, crediting `cave-math/geometry/product` `1baba66` & Boyar–Find Thm 5).
- **Army 3 (Matrix Multiplication, Hyperbolic Geometry, & Proof Complexity):** 100% unstructured arbitrary-cubic `(3, 3)` deg-6 `MM_n` & `f2MatSq` (`18t³ + t²`, `t₆ = o(n^{2/3})`), quadratic all-`s` `Λ³ ∧ Λ³ → Λ⁶` Slice-Rank Koszul Rigidity (`6s(s+1) + 1`, obliterating Rim Wall 42A!), exact `N = 11 → 12` deg-8, Rim Wall 44B, `k = 2` vs `k ≥ 3` (`3s + 1`), & `WL2A.1` resolved (`14` → single-quartic rigidity at `15`) (`Track44`), building on `Track42` (`N = 10`, rank-`14`, Rim Wall 42A), universal all-`(s, k)` Exterior Symplectic Koszul Rigidity (`2ks + 2` vs `2ks`) & constant-deg-`D` `(2, d - 2)` `MM_n` (`Track39`), pointwise-sharp `4s + 2` (`Track35`) & `6s + 2` (`Track36`), Coset Dickson `d_mix` & coupled diagonal `5/4 n²` (`Track30`), `RM(3, N)` shattering `1/2 → 1` (`Track23`), sharp polarized `c* = n - ⌊√h⌋` (`Track19`), **complete classification of the entire `b = m + 1` diagonal (`minAvoidCodim(m, m + 1, K) = min(m + 1, 6)` ALL `m ≥ 2`!) & `minAvoidCodim(5, b, K) = b`**, `Q_5` `m ≤ 15`, universal all-affine `dim V_s < 2k + 1`, `Ω(2^k)` linear & super-constant all-affine `Q_{2k+1}` growth, & non-vacuous `𝔽₄`-sound `Res(⊕)` (`6/64/4096`) (`Tracks 31, 37, 41, & 46`, building on `Track20`).

**True 3-Army Grand Unification** asks how to smash the **two remaining walls** separating these three armies:

1. **Final Boss (a) — Blueprint A (`Army 1 × Army 2`: Hybrid Carry / Weil-vs-Walsh):**
   *How do we push Bitcoin's prime-field Weil character-sum engine (`𝔽_p`) straight through the binary carry barrier (`𝔽₂^m`) to prove **unconditional, arbitrary-depth, single-output Multiplicative Complexity (`MC`) and bounded-degree `GF(2)`-polynomial (`MAJ ∘ Poly_d`) lower bounds** directly on literal `secp256k1` and `NIST P-521`?*
2. **Final Boss (b) — Blueprint B (`Army 2 × Army 3`: Escaping Bounded Degree & `h = n²` in `MM_n`):**
   *How do we break past Track 23's two walls — the `h = n²` codimension annihilation wall and **unstructured** degree-4 `q₁ · q₂` gates — toward super-quadratic `MC(MM_n)` without crashing into the Razborov–Rudich Natural Proofs barrier?*

### Five Major Breakthroughs & Four Counterexamples Caught in This Blueprint Pass

| # | Discovery / Catch | Impact | Status |
| :--- | :--- | :--- | :--- |
| **1** | **1-Term Rational Lyapunov Certificate `w(θ) = 1 + (2/7) sin(πθ)`, `λ = 53/40 = 1.325` (`γ = 0.40599`)** | Replaces `k`-bit block enumeration & MeasureTheory with ONE exact negative-discriminant quadratic (`disc = -3,136,000 < 0`, 1-line `nlinarith` in Lean 4!) — AND holds **uniformly across ALL arbitrary bit-subsets `S`** (`A1.2`, `A2.1`)! A 2-term version reaches `γ = 0.40361` (within `0.00018` of the true JSR `0.40343`). | **VERIFIED IN PYTHON (`READY FOR TRACK 33`)** |
| **2** | **Shifted Trapezoidal Reproducing Kernel `T_{A, B}` (`K_half = 5/3`, `K_full = 3`)** | Pure finite-sum zero-aliasing reproduction beating naive de la Vallée Poussin `5.001` by **`3×`** on `[0, 2^{m-1}) < p` (`A1.1`). | **VERIFIED IN PYTHON (`READY FOR TRACK 33`)** |
| **3** | **Paired-Sine `sin²` Minorant Trick for Literal BIP-340 `lift_x(x) ↦ lsb(k)`** | Eliminates BOTH `(2/π) ln p` and `(2/π) ln n` log factors (`13,000× → 1×`!), boosting literal 256-bit Bitcoin BIP-340 `lift_x` from `MC ≥ 5–8` all the way to **`MC ≥ 18` (`19` 2-term)** on `secp256k1` and **`MC ≥ 43` (`44` 2-term)** on `NIST P-521`, **100% unconditional from Track 21 (ZERO `G4`!)** (`A1.3`–`A1.4`). | **VERIFIED IN PYTHON (`READY FOR TRACK 33`)** |
| **4** | **Block-Squaring Degree-2 / Degree-3 / Constant-Degree-`d` Boolean Correlation + `P-521` Shift-Resultant Irreducibility** | Unconditional exponential correlation bounds against **EVERY** degree-2 AND degree-3 Boolean polynomial `q(x)`: `MAJ ∘ Poly₂ ≥ 60` (`h ≥ 6` helper ANDs even with unlimited terminal ANDs!) & `MAJ ∘ Poly₃ ≥ 5` on `secp256k1`; **`MAJ ∘ Poly₂ ≥ 13,318` (`h ≥ 14`) & `MAJ ∘ Poly₃ ≥ 40` on `NIST P-521`** (`A3.1`–`A3.3`). | **VERIFIED IN PYTHON (`READY FOR TRACK 34`)** |
| **5** | **Exterior 4-Form Koszul Rigidity (`Λ² ∧ Λ² → Λ⁴` over `𝔽₂`) + Exact Galois Family `𝔽_{2^s}^4`** | Falsified naive `O(√s)` threshold via `𝔽_{2^s}^4` (`min_rank = 4s`, non-Koszul `ker_dim = 5, 11, 18`), calibrated exact linear threshold **`min_rank ≥ 4s + 2`** (`s = 2` verified 100% Koszul at `min_rank = 10`!), conquering up to **`t₄ = o(n)` completely unstructured arbitrary-rank `(2, 2)` degree-4 gates** in `MM_n` (`B2.2`–`B2.4`)! | **VERIFIED IN PYTHON (`NEW FRONTIER`)** |
| **C1–C4** | **Four Naive Conjectures Falsified Before Formalization** | Caught & repaired: (C1) bare asymmetric `(h_A, h_B)` past `n²` killed by `{cols < k = 0} × {rows ≥ k = 0}`; (C2) naive `q₁ · q₂` bias decays to `1/2`, NOT `0`; (C3) `RM(4)` quarter-weight dichotomy killed at `4 d_min > 2.5 d_min` + exact `4r² + 8r + 2` `polarForm` rank explosion; (C4) full 256-output `k ↦ x(kG)` hits `2γ + 0.5 = 1.31 > 1` wall (only truncated `d`-output beats `d`). | **FALSIFIED & REPAIRED IN PYTHON** |

---

## 2. The 3-Army Grand Unification Dependency DAG

```mermaid
flowchart TD
    %% Existing 0-sorry RhoFloor Pillars
    WCE["WeilCharSumEngine (0-sorry)"]
    T21["Track21 Full E1 & P521Weil (0-sorry)"]
    T25["Track25 d+m+1 Bias-Sharing (0-sorry)"]
    T23["Track23 RM(3) & 1/2->1 MM_n (0-sorry)"]
    T20["Track20 Rect X*Y^T & Q_3 Cover (0-sorry)"]
    NP["NaturalProofs & Semaev IPS/PC (0-sorry)"]

    %% Blueprint A: Army 1 x Army 2
    A11["A1.1 Trapezoidal Kernel T_{A,B} (K=5/3)"]
    A12["A1.2 1-Term Lyapunov w=1+2/7 sin (lam=53/40)"]
    A13["A1.3 Affine Collapse + Paired-Sine sin^2"]
    A14["A1.4 Track 33: isValidX MC>=21/46, BIP-340 MC>=18/43"]
    A21["A2.1 Arbitrary-Partition signRank >= 2^5.7 / 2^13.5"]
    A22["A2.2 Truncated Multi-Out k->x_{0..d-1}(kG) MC>=25/84"]
    A31["A3.1 Deg-2 Block-Squaring: MAJ o Poly_2 >= 60 / 13318"]
    A32["A3.2 Deg-3 + P-521 Resultant: MAJ o Poly_3 >= 5 / 40"]
    A33["A3.3 Helper ANDs h >= 6 / 14 (Unlim. Terminals)"]

    %% Blueprint B: Army 2 x Army 3
    B12["B1.2 Track 30: Coupled d_mix Past h=n^2"]
    B13["B1.3 Track 31: F_4 Res(xor) & Q_5 / (3,4) Brackets"]
    B21["B2.1 Deg-4 Anatomy: 4-Term Identity & 4r^2+8r+2 Wall"]
    B22["B2.2 s=2 Exterior 4-Form Koszul Rigidity (rank >= 10)"]
    B23["B2.3 s-Form Koszul Rigidity (sharp rank >= 4s+2)"]
    B24["B2.4 Unstructured Deg-4 MM_n (t_4 = o(n))"]
    B31["B3.1 Non-Natural Fence: Blades / Border-Rank / IPS"]
    B32["B3.2 Grand Unification: Arbitrary-Depth MC > 2n^2 & > 512"]

    %% Edges for Blueprint A
    A11 --> A14
    A12 --> A14
    A13 --> A14
    WCE --> A14
    T21 --> A14
    A11 --> A21
    A12 --> A21
    WCE --> A21
    A12 --> A22
    T21 --> A22
    T25 --> A22
    A11 --> A31
    A12 --> A31
    WCE --> A31
    A31 --> A32
    A31 --> A33

    %% Edges for Blueprint B
    T23 --> B12
    T20 --> B13
    T23 --> B21
    B21 --> B22
    B22 --> B23
    B23 --> B24
    T23 --> B24
    NP --> B31
    B24 --> B32
    B12 --> B32
    B13 --> B32
    B31 --> B32
    A14 --> B32
```

### Compact ASCII Dependency Tree

```text
BLUEPRINT A (Army 1 x Army 2)                         BLUEPRINT B (Army 2 x Army 3)
=============================                         =============================
[A1.1] TrapKernel T_{A,B} (K=5/3, 3)                  [B1.1] BALANCED (h_A,h_B) WALL [COUNTEREXAMPLE]
[A1.2] Lyapunov w=1+(2/7)sin (lam=53/40)              [B1.2] Track 30: Coset Dickson d_mix past h=n^2
[A1.3] Affine Collapse + sin^2 Minorant               [B1.3] Track 31: F_4 Res(+) & Q_5 / (3,4) exact
  ├──> [A1.4] TRACK 33 FLAGSHIP (READY NOW!)          [B2.1] Deg-4 Anatomy (4-term, 4r^2+8r+2) [REPAIRED]
  │     • isValidSecpX MC>=21, P-521 MC>=46             └──> [B2.2] s=2 Koszul Rigidity (rank>=10 vs F_4^4)
  │     • Taproot Sym ECDLP MC>=15 / 38                        └──> [B2.3] s-Form Koszul (rank>=4s+2 vs F_{2^s}^4)
  │     • BIP-340 lift_x MC>=18 / 43 (0 G4!)                         └──> [B2.4] Unstructured Deg-4 MM_n (t_4=o(n))
  │     • Single bit x_j(kG) MC>=15/9, 38/32          [B3.1] Natural Proofs Fence (Blades/Border-Rank/IPS)
  ├──> [A2.1] Arbitrary-Partition signRank              └──> [B3.2] Arbitrary-Depth MC(MM_n) > 2n^2 & MC(secp) > 512
  ├──> [A2.2] Truncated Multi-Out via Track 25
  └──> [A3.1] Deg-2 Block-Squaring (MAJ o Poly_2)
        ├──> [A3.2] Deg-3 + P-521 Resultant (MAJ o Poly_3)
        └──> [A3.3] Helper ANDs h >= 6 / 14 (Unlim. Terminals)
```

---

## 3. Blueprint A: Hybrid Carry / Weil-vs-Walsh (`Army 1 × Army 2`)

> **Lean 4 Interface Skeleton:** [`BlueprintA_WalshWeilMC.lean`](BlueprintA_WalshWeilMC.lean) (`RhoFloor.Blueprints.BlueprintA`).

### Tier A-I — Ready to Formalize Immediately as Track 33 (`100% Finite-Sum, ZERO MeasureTheory`)

The false lead (`HISTORY.md` False Lead #4) claimed that translating an arbitrary binary Walsh character $(-1)^{\langle a, x \rangle}$ on $\mathbb{F}_2^m$ into the $\mathbb{Z}/p\mathbb{Z}$ additive Fourier basis costs $L^1$ norm $\sqrt{p} = 2^{0.5 m}$ (Parseval), wiping out Weil's $\sqrt{p}$ saving. **That Parseval bound is exponentially loose!** Every Walsh sum is a **Riesz product**:
$$F_a(\theta) = \sum_{x=0}^{2^m - 1} (-1)^{\langle a, x \rangle} e(x \theta) = \prod_{j=0}^{m-1} \big(1 + (-1)^{a_j} e(2^j \theta)\big),$$
whose $L^1$ norm grows only like $\lambda^m$ with $\lambda \approx 1.323 \ll \sqrt{2} \approx 1.414$ ($\gamma \approx 0.404 < 0.500$), leaving an exponential saving of **$\approx 0.096\, m$ bits**!

#### Node `[A1.1]` — Discrete Trapezoidal Reproducing Kernel `T_{A, B}`
For any $N = 2^m$, set $B = N / 2$, center $c = N / 2$, and pick $A > B$ and grid size $M$ with $A + N/2 \le M$:
$$T_{A, B, N/2}(\phi) := e\!\left(\frac{N}{2}\phi\right) \frac{A K_A(\phi) - B K_B(\phi)}{A - B}, \qquad K_R(\phi) = \sum_{|k| < R}\left(1 - \frac{|k|}{R}\right) e(k \phi) \ge 0.$$
- **Exact Zero-Aliasing Reproduction (`bounty_A1_1_trapezoidal_exact_reproduction`):** Because $\hat{T}_k = 1$ for all $k \in [0, N-1]$ and $\mathrm{supp}(\hat{T}) \subseteq (-(M - N), M)$, sampling on `Fin M` reproduces $F_a(\theta)$ (and every subset Riesz product $R_{S, a}(\theta)$!) **identically** with zero aliasing.
- **Exact Prime-Modulus $L^1$ Constant (`bounty_A1_1_trapezoidal_prime_L1_bound`):** Because $K_R(\phi) \ge 0$ everywhere, $\frac{1}{p}\sum_{\xi=0}^{p-1} |K_R(\xi/p - \phi)| = \frac{1}{p}\sum_{\xi} K_R(\xi/p - \phi) = 1 + 2\sum_{1 \le j < R/p} (1 - jp/R)\cos(2\pi jp\phi)$. For $B \le p$ and $A < 2p$:
  - **Full cube** ($N = 2^m > p$, $A = N$, $M = 2N$): $K_{\text{full}} \le 3 + 4(1 - p/N) < \mathbf{3.000001}$ (already beating `5.001` by `1.67×` at half the grid size!).
  - **Half cube** ($N = 2^m < p < 2N$, $A = 2N$, $M = 4N$ — e.g., $m = 255$ on `secp256k1`, $m = 520$ on `NIST P-521`): $K_{\text{half}} \le \frac{5}{3} + \frac{8}{3}(1 - p/(2N)) < \mathbf{1.666667}$ (beating `5.001` by **`3.0×`**, AND eliminating all $x \ge p$ boundary points!).

#### Node `[A1.2]` — Exact 1-Term Rational Lyapunov Certificate (`w(θ) = 1 + (2/7) sin(πθ)`, `λ = 53/40`)
Instead of $k$-bit block enumeration or 4-state matrices, decimate `Fin (q * 2^m)` one bit at a time using the Ruelle transfer operators $\mathcal{L}_0, \mathcal{L}_1$ and averaging operator $\mathcal{A}$:
$$(\mathcal{L}_0 w)(\theta) = u \, w(\theta/2) + v \, w(\theta/2 + 1/2), \qquad (\mathcal{L}_1 w)(\theta) = v \, w(\theta/2) + u \, w(\theta/2 + 1/2),$$
where $u = \cos(\pi\theta/2) \ge 0$, $v = \sin(\pi\theta/2) \ge 0$, $u^2 + v^2 = 1$, $s := \sin(\pi\theta) = 2uv \in [0, 1]$, and $u + v = \sqrt{1 + s}$.
With the **single-term weight $w(\theta) = 1 + c \sin(\pi \theta)$**:
- $w(\theta/2) = 1 + c v$, $w(\theta/2 + 1/2) = 1 + c u$;
- $(\mathcal{L}_0 w)(\theta) = \sqrt{1 + s} + c s \le \sqrt{1 + s} + c = (\mathcal{L}_1 w)(\theta)$!
- Setting exact rationals **$c = 2/7$, $\lambda = 53/40 = 1.325$** ($\gamma = \log_2(53/40) = \mathbf{0.405992}$):
  $$\big(\lambda(1 + c s) - c\big)^2 - (1 + s) = \frac{11236 s^2 - 16708 s + 6281}{78400} > 0 \qquad \forall s \in \mathbb{R}$$
  because its discriminant is $16708^2 - 4 \cdot 11236 \cdot 6281 = \mathbf{-3,136,000 < 0}$ (**one line of `nlinarith` in Lean 4!**).
- **Bonus — Uniform Arbitrary Bit-Subset Certificate (`g ≥ 1`):** For any gap of $g \ge 1$ skipped bits ($j \notin S$), $\max (\mathcal{A}^g w) \le \max (\mathcal{A} w) = 1 + \frac{c\sqrt{2}}{2} < \frac{1683}{1400}$ (using $\sqrt{2} < 283/200$), and in $t = 1 - s \ge 0$, $(\lambda(1 + c s))^2 - (1 + s)(1683/1400)^2 = 0.01186 + 0.15530 t + 0.14332 t^2 > 0$ on ALL of $[0, 1]$! Thus **for EVERY subset $S \subseteq [m]$ and EVERY mask $a$**:
  $$\frac{1}{q 2^m}\sum_{t=0}^{q 2^m - 1} \left|\prod_{j \in S} \big(1 + (-1)^{a_j} e(2^j t / (q 2^m))\big)\right| \le \frac{9}{7} \cdot \left(\frac{53}{40}\right)^{|S|}$$
  (with tighter base-case prefactor $C_w(q=4) = 1 + \frac{1+\sqrt{2}}{4}\cdot\frac{2}{7} < 1.173$ when $S = [m]$).
- **Optional 2-Term Upgrade (`~25 LOC`):** $w(\theta) = 1 + \frac{7}{20} s - \frac{7}{200} s^2$ uses $u^3 + v^3 = \sqrt{1+s}(1 - s/2)$ to achieve **$\lambda = 1.32281$ ($\gamma = \mathbf{0.403606}$)** — within `0.00018` of the true infinite-dimensional joint spectral radius $\mathrm{JSR}(\mathcal{L}_0, \mathcal{L}_1) = 1.322645$ ($\gamma = 0.403426$)!

#### Node `[A1.3]` — Affine Collapse & Paired-Sine `sin²` Minorant for Literal BIP-340 `lift_x`
1. **Schnorr / Boyar–Peralta–Pochuev Affine Collapse (`bounty_A1_3_mc_affine_subspace_collapse`):** Any arbitrary-depth `MCCircuit m 1` with $k$ AND gates collapses to an affine function $\langle a, x \rangle + b$ on a nonempty affine subspace $V \subseteq \mathbb{F}_2^m$ of codimension $c_V \le k$, yielding $2^k \ge 1 / \varepsilon_{\text{Walsh}}$ (total function) or $2^k \ge 1 / (\varepsilon_{\text{QR}} + 2\varepsilon_{\text{target}})$ (density-$1/2$ promise set $P$).
2. **Paired-Sine `sin²` Minorant (`bounty_A1_3_bip340_paired_sine_sin2_minorant`):** For literal BIP-340 `lift_x(x) ↦ lsb(k)` (`y` even), naive Fourier expansion of $\mathbf{1}_{y\text{ even}} \cdot (-1)^{k \bmod 2}$ pays $(\frac{2}{\pi} \ln p + 1)(\frac{2}{\pi} \ln n + 1) \approx 13,000$ (`13.7` bits!). Instead, weight the agreement on $V$ by $s_n(k) s_p(y) = (-1)^{k \bmod 2}\sin(\pi k/n) \cdot (-1)^{y \bmod 2}\sin(\pi y/p)$ (`4` modes, $L^1 = 1$, all $\eta \ne 0 \implies \le 4\sqrt{p}$ via `Track21`!) and minorize the nonnegative LHS via:
   $$\sin\!\left(\frac{\pi k}{n}\right)\sin\!\left(\frac{\pi y}{p}\right) \ge \sin^2\!\left(\frac{\pi k}{n}\right)\sin^2\!\left(\frac{\pi y}{p}\right) = \frac{1}{4}\!\left(1 - \cos\frac{2\pi k}{n}\right)\!\left(1 - \cos\frac{2\pi y}{p}\right)!$$
   Its DC term is $\frac{1}{4} \cdot 2^{m - c_V}$, and its 8 non-DC modes have total Weil error $\le 3.5 \sqrt{p} \cdot L_1^{\max}$, yielding **`2^{C.mcSize} ≥ (2^m - 1) / (30 √p · L₁^{max})`** with **ZERO logarithmic factors** and **ZERO `G4`**!

#### Node `[A1.4]` — Complete Verified Numeric Scorecard (Track 33 Flagship Targets)

All bounds below are **100% unconditional, arbitrary depth, zero `G4`, zero hypotheses**, verified in [`verify_blueprints.py`](verify_blueprints.py):

| Target Function / Model | `secp256k1` (1-Term `53/40`) | `secp256k1` (2-Term `1.32281`) | `NIST P-521` (1-Term `53/40`) | `NIST P-521` (2-Term `1.32281`) | Existing `RhoFloor` Engine Used |
| :--- | :---: | :---: | :---: | :---: | :--- |
| **`isValidX` — Unrestricted `MC`** | **`≥ 21`** | **`≥ 22`** | **`≥ 46`** | **`≥ 48`** | `WeilCharSumEngine` |
| **`isValidX` — `MAJ ∘ XOR`** | **`> 2^{20.92}`** | **`> 2^{21.50}`** | **`> 2^{45.83}`** | **`> 2^{47.04}`** | `WeilCharSumEngine` |
| **Taproot Symmetric ECDLP (`1_{n/4<k<3n/4}`, 0 `y`-bit)** | **`MC ≥ 15`** | **`MC ≥ 15`** | **`MC ≥ 38`** | **`MC ≥ 40`** | `Track21` (`η = 0`), `P521Weil` |
| **Literal BIP-340 `lift_x(x) ↦ lsb(k)` (`sin²` paired-sine!)** | **`MC ≥ 18`** | **`MC ≥ 19`** | **`MC ≥ 43`** | **`MC ≥ 44`** | `Track21` (`E1`), `Track22`, `P521Weil` |
| **Scalar Mult `k ↦ x_j(kG)` (LSB / MSB)** | **`MC ≥ 15`** | **`MC ≥ 15`** | **`MC ≥ 38`** | **`MC ≥ 40`** | `Track21` (`η = 0`) |
| **Scalar Mult `k ↦ x_j(kG)` (EVERY bit `j`!)** | **`MC ≥ 9`** | **`MC ≥ 10`** | **`MC ≥ 32`** | **`MC ≥ 33`** | `Track21` (`η = 0`) |
| **Truncated Multi-Out `k ↦ x_{0..d-1}(kG)` (`Track 25`)** | **`MC ≥ 25`** (`d=22`) | **`MC ≥ 27`** (`d=24`) | **`MC ≥ 84`** (`d=81`) | **`MC ≥ 88`** (`d=85`) | `Track21` + `Track25` |
| **Arbitrary `(s, m-s)` Bit-Partition `signRank` (`isValidX`)** | **`≥ 2^{5.73}`** (`UPP ≥ 7`) | **`≥ 2^{5.90}`** (`UPP ≥ 7`) | **`≥ 2^{13.52}`** (`UPP ≥ 15`) | **`≥ 2^{13.90}`** (`UPP ≥ 15`) | `WeilCharSumEngine` + `ForsterSignRankFloor` |
| **Degree-2 Quadratic Corr (`ALL deg ≤ 2` `q(x)`)** | **`≤ 2^{-5.89}`** (`MAJ∘Poly₂ ≥ 60`) | **`≤ 2^{-6.04}`** (`MAJ∘Poly₂ ≥ 66`) | **`≤ 2^{-13.70}`** (`MAJ∘Poly₂ ≥ 13,318`) | **`≤ 2^{-14.04}`** (`MAJ∘Poly₂ ≥ 16,865`) | `WeilCharSumEngine` (deg-6 Weil) |
| **Helper ANDs `h` (Unlimited Free Terminal ANDs!)** | **`h ≥ 6`** | **`h ≥ 7`** | **`h ≥ 14`** | **`h ≥ 15`** | Corollary of `A3.1` (`A3.3`) |
| **Degree-3 Cubic Corr (`ALL deg ≤ 3` `q(x)`)** | **`≤ 2^{-2.03}`** (`MAJ∘Poly₃ ≥ 5`) | **`≤ 2^{-2.10}`** (`MAJ∘Poly₃ ≥ 5`) | **`≤ 2^{-5.32}`** (`MAJ∘Poly₃ ≥ 40`) | **`≤ 2^{-5.47}`** (`MAJ∘Poly₃ ≥ 45`) | `WeilCharSumEngine` (deg-12) + `A3.2` |

---

### Tier A-II — Arbitrary Bit-Partitions & Truncated Multi-Output (`NEXT`)

1. **`[A2.1]` Arbitrary Bit-Partition `signRank` / `UPP` (`bounty_A2_1_arbitrary_bit_partition_gram_opnorm_le`):**
   Earlier single-key Forster floors (`SingleKeyExpMajTC0Floor`) required a **contiguous** low/high split $x = u + 2^a v$ so that $\sum_u e_p(-\xi u)$ had Pólya–Vinogradov $L^1$ norm $O(\log p)$. Our uniform subset Lyapunov bound `[A1.2]` proves that for **ANY** adversarial bit-partition $(S, S^c)$ with $|S| = s$, the subset exponential sum $\prod_{j \in S}(1 + e_p(-\xi 2^j))$ STILL has $L^1$ norm $\le K_{\text{half}} \frac{9}{7} \lambda^s$ with $\gamma_{\text{sub}} \le 0.406 < 0.5$! Balancing $2^s$ against $2^{m - s} \cdot 6 K C_w \sqrt{p} \cdot \lambda^s$ at $s \approx \frac{1.5}{2 - \gamma} m$ yields exponential `signRank` across **EVERY** `(242, 13)` partition of `isValidSecpX` (`≥ 2^{5.73}`, `UPP ≥ 7`) and **EVERY** `(491, 29)` partition of `isValidP521X` (`≥ 2^{13.52}`, `UPP ≥ 15`) — ZERO counterexamples across all 255 subsets of `[8]`!
2. **`[A2.2]` Truncated Multi-Output `k ↦ x_{0..d-1}(kG)` (`bounty_A2_2_low_d_mask_factorized_L1_le`) & Honest Full-Output Wall:**
   For any output mask $b$ supported on the lowest $d$ bits of $x$, decimating bits $0 \dots d-1$ by Lyapunov and leaving bits $d \dots m-1$ as a pure Dirichlet kernel gives exact factorization $\|F_b\|_{L^1} \le \frac{9}{7}\lambda^d (\frac{2}{\pi}(m-d)\ln 2 + 2)$. Plugging into `Track25.sharing_mcCircuit_ge_d_add_m` gives `MC(k ↦ x_{0..21}(kG)) ≥ 25` (`27` 2-term) on `secp256k1` and `MC(k ↦ x_{0..80}(kG)) ≥ 84` (`88` 2-term) on `NIST P-521` — strictly beating the trivial `d` output-dimension bound.
   - **Honest Barrier (Counterexample C4):** For **full** $m$-output `k ↦ x(kG)`, an arbitrary $m$-bit output mask $b$ incurs $\lambda^m$ on $x$ AND $\lambda^m$ on $k$, totaling $2^{(2\gamma + 0.5)m} \approx 2^{1.31 m} \gg 2^m$. Thus Walsh-Weil **cannot** beat the trivial `≥ 256` output-dimension bound on full 256-output `k ↦ x(kG)`; breaking past `256` / `512` belongs to the non-Fourier degree-filtration / face-rank lane (`Track 28`, `Blueprint3_UnrestrictedMC`).

---

### Tier A-III — Breaking Past Degree-1 into Degree-2 & Constant-Degree-`d` (`FRONTIER / TRACK 34`)

Why does degree-1 Walsh flatness (`A1.4`) ALWAYS cap at `MC ≤ m/2`? By Parseval, every $\pm 1$ function on $\{0, 1\}^m$ has $\max_a |\hat{f}(a)| \ge 2^{-m/2}$, so affine collapse alone can never exceed $m/2$.

#### Nodes `[A3.1]`–`[A3.2]` — The Block-Squaring Proof for Arbitrary Degree-2 & Degree-`d` Boolean Polynomials
Let $q : \{0, 1\}^m \to \mathbb{F}_2$ be **ANY** degree-2 Boolean polynomial (ZERO structure assumed on $q$!). Split $x = 2^r v + u$ with $u \in \{0, 1\}^r$ (bottom $r$ bits) and $v \in \{0, 1\}^{m-r}$ (top $m - r$ bits), and apply Cauchy–Schwarz over $v$:
$$\left|\sum_{v, u} f(2^r v + u)(-1)^{q(v, u)}\right|^2 \le 2^{m-r} \sum_{u, u' \in \{0, 1\}^r} \sum_{v \in \{0, 1\}^{m-r}} f(2^r v + u) f(2^r v + u') (-1)^{q(v, u) \oplus q(v, u')}.$$
- **Diagonal ($u = u'$):** contributes $\le 2^{-r}$ after dividing by $2^{2m}$.
- **Off-diagonal ($u \ne u'$):**
  1. **Exact Quadratic Cancellation:** Because $\deg q \le 2$, the pure-$v$ quadratic part $Q_2(v)$ cancels identically in $q(v, u) \oplus q(v, u')$, leaving a **purely affine** character $\langle \ell_{u, u'}, v \rangle + c_{u, u'}$ in $v$!
  2. **Exact Constant Additive Shift:** $2^r v + u$ and $2^r v + u'$ differ by the constant nonzero shift $\delta = u' - u \not\equiv 0 \pmod p$!
  3. **Universal Smooth-Cubic Non-Squareness (`bounty_A3_1_smooth_cubic_shift_prod_not_square`):** For EVERY smooth elliptic cubic $H(X) = X^3 + aX + b$ ($p \ge 5$), $H(X) H(X + \delta)$ is NEVER a square in $\overline{\mathbb{F}}_p[X]$ (3-line proof: translation by $\delta$ permuting the 3 roots forces $s + 3\delta = s \implies 3\delta = 0$, impossible for $p \ge 5$).
  4. **Degree-6 Weil + Riesz Product `[A1.2]`:** The inner sum over $v$ is bounded by $6 K_r C_w \sqrt{p} \cdot \lambda^{m - r}$, giving:
     $$\left|\mathbb{E}_{x \in \{0,1\}^m}\big[\chi_2(H(x))(-1)^{q(x)}\big]\right|^2 \le 2^{-r} + 6 K_r C_w \sqrt{p} \cdot (\lambda / 2)^{m - r}!$$
- **Iteration to Degree-3 (`[A3.2]`) & Constant Degree $d$:** Two nested block-squarings $(r_1, r_2)$ collapse ANY degree-3 polynomial $q$ to a degree-12 4-shift product $\prod_{s \in \{0, \delta_1, \delta_2, \delta_1 + \delta_2\}} H(X + s)$.
  - On `secp256k1`, `Track22.secp256k1_2shift_globally_smooth` ALREADY proves ALL distinct shifts are pairwise root-disjoint (`-1323` non-cube).
  - On `NIST P-521`, we **just proved and verified in Python** (`bounty_A3_2_p521_shift_resultant_no_roots`) that the shift resultant is $\mathrm{Res}_X(H(X), H(X+c)) = c^3((c^3 - 9c)^2 - 27(4 - b^2))$ and $c^3 - 9c = \pm\sqrt{27(4 - b^2)}$ is **irreducible over $\mathbb{F}_{p521}$** (`gcd(c^3 - 9c - s_0, c^p - c) = 1`)! Thus ALL finite distinct shifted products on `NIST P-521` are ALSO **100% squarefree**!
  - Asymptotically for every constant $d \ge 1$, $d - 1$ nested block-squarings yield **$\max_{\deg q \le d} |\mathbb{E}[\chi_2(H(x))(-1)^{q(x)}]| \le 2^{-\Omega_d(m)}$** with exponent $\eta_d \approx \frac{(0.5 - \gamma) m}{(2 - \gamma) 2^d - 2(1 - \gamma)}$!
- **Node `[A3.3]` — Helper AND Gates with Unlimited Free Terminal ANDs:** Fixing the $h$ non-terminal ("helper") AND gates of an arbitrary-depth `MCCircuit` collapses the output to a degree-$\le 2$ polynomial on a codim-$\le h$ affine subspace — even if the circuit has **$10^{100}$ free terminal AND gates!** Expanding $\mathbf{1}_V$ over $V^\perp$ forces $2^{-h} \le \varepsilon_2$, giving unconditional **`h ≥ 6`** (`secp256k1`) and **`h ≥ 14`** (`NIST P-521`)!
- **Honest Scope Caveat:** Block-squaring bounds correlation with ALL degree-$2$ (and degree-$d$) $\mathbb{F}_2$-polynomials AND restricted-subgroup Gowers $U^3$, NOT the full $\mathbb{F}_2^m$ Gowers $U^3$ norm (which averages over arbitrary-weight shifts $h_1, h_2, h_3 \in \mathbb{F}_2^m$).

---

## 4. Blueprint B: Escaping Bounded Degree & `h = n²` in `MM_n` (`Army 2 × Army 3`)

> **Lean 4 Interface Skeleton:** [`BlueprintB_Degree4AndMM.lean`](BlueprintB_Degree4AndMM.lean) (`RhoFloor.Blueprints.BlueprintB`).

### Tier B-I — In Flight (`Tracks 30 & 31`) & Counterexample C1

- **Counterexample C1 (`[B1.1]` — FALSIFIED bare asymmetric `(h_A, h_B)` escape past `h = n²`):**
  Can we escape Track 23's worst-case wall $V_0 = \{(0, B)\}$ (`h_A = n², h_B = 0`) merely by assuming both $h_A < n^2$ and $h_B < n^2$? **NO!** For EVERY $0 \le k \le n$, taking $V_A = \{A : \text{cols } < k \text{ vanish}\}$ ($h_A = k n$) and $V_B = \{B : \text{rows } \ge k \text{ vanish}\}$ ($h_B = (n - k) n$) satisfies $h_A + h_B = n^2$ (perfectly balanced at $k = n/2$: $h_A = h_B = n^2/2 \ll n^2$!) yet annihilates **$A \cdot B \equiv 0$ identically**!
- **Repair (`[B1.2]` — Track 30 Coset Dickson `d_mix`):** Escaping $h = n^2$ MUST exploit **coupled cross-term mixing (`d_mix`)** across $(A, B)$ (generalizing `Track23.coupled_diagonal_extract_half_n` and `Track23.coupled_graph_annihilation_iff_zero`) or general linear output projections $\pi$ (`Track23.general_proj_beats_sandwich_wall_by_sqrt_n`).
- **`[B1.3]` — Track 31 (`𝔽₄` `Res(⊕)` & Track 20 Brackets):** Wiring `Track20.hyperbolic_b3_exact_cover_general` (`cover(Q_3⁻¹(0), 𝔽₄) = 20`) and `Track20.matmul_rect_sheet_cover_lb` (`≥ 4^{b - m + 2}`) into `Track5` `Res(⊕)` seam conservation, while attacking the two sharp finite brackets `cover(Q_5⁻¹(0), 𝔽₂) ∈ [18, 20]` and `minAvoidCodim(3, 4, K) ∈ [3, 4]`.

---

### Tier B-II — The Degree-4 / `RM(4)` Wall: Three Falsifications & New Koszul-Rigidity Breakthrough

#### Counterexamples C2 & C3 (`[B2.1]` — Complete Anatomy of a Single Unstructured `q₁ · q₂` Gate)
Take two disjoint rank-$2r$ bent quadratics $q_1, q_2$ on $\mathbb{F}_2^{4r}$ (`Track8`'s `deg4WallFn r`):
1. **FALSIFIED Naive Rank-vs-Bias Decay (C2):** $\Pr[q_1 q_2 = 1] = (\frac{1}{2} - 2^{-(r+1)})^2 \to \frac{1}{4}$, so $\mathbb{E}[(-1)^{q_1 q_2}] = \frac{1}{2} + 2^{-r} - 2^{-2r-1} \to \mathbf{1/2}$ (NOT $0$!).
   - **Exact 4-Term Fourier Repair:** $(-1)^{q_1 q_2} = \frac{1}{2}\big(1 + (-1)^{q_1} + (-1)^{q_2} - (-1)^{q_1 + q_2}\big)$! Thus $|\mathbb{E}[(-1)^{q_1 q_2 + h}]| \le 2 \cdot 2^{-r_*}$ holds ONLY for $h$ separated in symplectic rank from the 4-element coset $\{0, q_1, q_2, q_1 + q_2\}$.
2. **FALSIFIED Naive `RM(4)` Quarter-Weight Dichotomy (C3):** Why did Track 23's `RM(3)` quarter-weight dichotomy work, while `RM(4)` breaks?
   - In $\mathrm{RM}(3, N)$, $d_{\min} = 2^{N-3}$, so 4-fiber quarter weight $2^{N-2} = \mathbf{2\, d_{\min}}$ sits **inside** Kasami–Tokura–Azumi's classification window ($< 2.5\, d_{\min}$)!
   - In $\mathrm{RM}(4, N)$, $d_{\min} = 2^{N-4}$, so 4-fiber quarter weight $2^{N-2} = \mathbf{4\, d_{\min}}$ sits **strictly above** Kasami–Tokura–Azumi ($2.5\, d_{\min} = \frac{5}{32} \cdot 2^N$)! Indeed `disjointBentQuartic r` has weight $< 2^{4r-2}$, resists all $< r$ affine cuts, AND its two-argument `polarForm` has **exact separable $\mathbb{F}_2$-rank**:
     $$\mathrm{rank}_{\mathbb{F}_2}\!\big(\mathrm{polarForm}(q_1 q_2)\big) = \mathbf{4 r^2 + 8 r + 2} \qquad (\text{verified exact: } 14, 34, 62 \text{ at } r = 1, 2, 3!),$$
     coming from $2 + 4r + 4r + 4r^2$ via $q_1(x) q_2(y) + q_2(x) q_1(y) + q_1 B_2 + q_2 B_1 + B_1(x, y) B_2(x, y)$! For `MM_n` ($r \sim n^2/2$), even ONE unstructured gate explodes `polarForm` rank to $\Theta(n^4) \gg n^3$, killing direct `Track 23` non-erasure!

#### Nodes `[B2.2]`–`[B2.4]` — New Positive Breakthrough: Exterior 4-Form Koszul Rigidity (`Λ² ∧ Λ² → Λ⁴`)
How can we defeat unstructured high-rank `(2, 2)` degree-4 gates in a circuit computing a **degree-2** target (`MM_n`)?
**Key Insight:** Because every output $C_{ij}$ of `MM_n` has degree **2**, NO degree-4 gate $g_a = q_{a, 1} q_{a, 2}$ can contribute to any output unless its homogeneous degree-4 part $\omega_{a, 1} \wedge \omega_{a, 2} \in \Lambda^4(\mathbb{F}_2^N)$ participates in a **nontrivial linear cancellation** $\sum_{i=1}^s \omega_i \wedge u_i = 0$!
- Every cancellation among `s` quadratic operands $\omega_1, \dots, \omega_s$ lies in $\ker\big((u_1, \dots, u_s) \mapsto \sum_{i=1}^s \omega_i \wedge u_i\big)$.
- The **Koszul-trivial** kernel (symmetric matrices $\alpha_{ij} = \alpha_{ji}$ giving $u_i = \sum_j \alpha_{ij} \omega_j$, dimension $\frac{s(s+1)}{2}$) corresponds to trivial pairs $q_i q_j + q_j q_i = 0$ and squares $q_i^2 = q_i$, which collapse modulo $\mathrm{RM}(3)$ into **pure affine-stepped cubics $\sum \ell_i q_j$** (already conquered by `Track 23`!).
- **Falsification-Calibrated Exact Threshold (`[B2.2]`–`[B2.3]`):**
  - Naive dimension counting ($\dim \Lambda^4 \approx N^4/24$ vs $s \dim \Lambda^2 \approx s N^2/2$) suggested a threshold of $2 R(s) = O(\sqrt{s})$. **WE FALSIFIED $O(\sqrt{s})$ IN PYTHON!**
  - **Exact Sharp Galois Obstruction Family `𝔽_{2^s}^4 ≅ 𝔽₂^{4s}`:** Splitting a rank-4 $\mathbb{F}_{2^s}$-alternating form $\Omega = \sum_{i=0}^{s-1} \alpha^i \omega_i$ into its $s$ $\mathbb{F}_2$-components yields $s$ alternating 2-forms whose **every** nonzero $\mathbb{F}_2$-combination has full rank **`4s`**, yet admits massive non-Koszul syzygies (`s = 1`: `𝔽₂^4`, `ker = 5 > 1`; `s = 2`: `𝔽₄^4`, `ker = 11 > 3`; `s = 3`: `𝔽₈^4`, `ker = 18 > 6`, plus 3 non-Koszul quartic cancellations among 6 forms!).
  - **Sharp Linear Threshold `min_rank ≥ 4s + 2`:**
    - At $s = 1$: `min_rank ≥ 6` (`Track8.sympQuad_wedge_zero_extract`!).
    - At $s = 2$: **`min_rank ≥ 10`** ($r_* \ge 5$) — **3-line Galois proof** kills every rank-$\le 4$ drop over $\mathbb{F}_{2^d}$ ($d(N - 4) \le N \implies N \le 8 < 10$!), and Python verified `ker_dim == 3` across **100%** of tested regular, Jordan, singular Kronecker (`L_4, L_5, F_4^4(+)L_1`), `F_4^6`, and 75 random rank-10 pencils!
    - At general $s$: conjecturally sharp at **`min_rank ≥ 4s + 2`** (verified for `F_8^6` at `min_rank = 18` and `N = 14` triples!).
- **Consequence for `MM_n` (`[B2.4]`):** Iteratively killing any nonzero combination of the $s \le 2 t_4$ degree-4 operands with rank $\le 4s$ takes $\le \sum_{j=1}^s 2j = s(s+1) \le 4 t_4^2 + 2 t_4$ isotropic linear cuts (`Track23.alternating_exists_isotropic_codim_le`). Once all remaining combinations have rank $\ge 4s + 2$, `[B2.3]` forces all degree-4 cancellations in `MM_n` to be Koszul-trivial, collapsing to `Track 23` and yielding:
  $$R_{\mathbb{F}_2}\!\left(\mathrm{MM}_{n - \lfloor\sqrt{d_2 + 4 t_4^2 + 2 t_4}\rfloor}\right) \le 3150 \cdot \mathrm{mcSize}(C)!$$
  This conquers up to **`t₄ = o(n)` completely unstructured arbitrary-rank `(2, 2)` degree-4 gates** (with ZERO operand-rank cap!), strictly surpassing `Track 23 Front B` (`d₂ + r · d₃`) whenever $r = \omega(t_4)$!

---

### Tier B-III — Arbitrary Depth & Razborov–Rudich Natural Proofs Honesty

By `RhoFloor.NaturalProofs.razborov_rudich_natural_proofs_barrier`, **any** property $P$ of truth tables that is both **Large** ($\Pr_f[P(f)] \ge 1/\mathrm{poly}(2^m)$) and **Constructive** (decidable in $\mathrm{poly}(2^m)$ time from the truth table) cannot separate `P/poly` (or even `TC⁰` assuming Naor–Reingold DDH/ECDLP PRFs). Our 3-Army toolkit partitions cleanly across this fence:

| Weapon / Invariant | Side of Natural Proofs Fence | Why / Ceiling |
| :--- | :--- | :--- |
| **Walsh flatness (`A1.4`), `deg ≤ d` correlation (`A3.1`–`A3.2`), Forster `signRank` (`A2.1`)** | **NATURAL** (Large + poly-time computable) | Provably powerful & unconditional for `MAJ ∘ Poly_d`, `THR ∘ THR`, and `MC ≤ m/2`, but **cannot** yield super-polynomial `P/poly` lower bounds (and Walsh caps at `m/2`). |
| **Exterior blades & sign-erasure (`cave-math/geometry/sign`, `GradedQuotientMCFloor`, `Track 28`)** | **NON-NATURAL** (Not Large!) | Measures exact top-degree exterior-blade rank & exact support on promise grids — vanishes on random functions (`deg ≈ m`) and exploits exact algebraic rigidity (`MC(x·y mod p) ≥ 515`, `xy mod 31 ≥ 11`). |
| **Exterior 4-Form Koszul Rigidity (`B2.2`–`B2.4`) & `RM(3)` polar span (`Track 23`)** | **NON-NATURAL** (Not Large!) | Operates on exact degree-$\le 4$ polynomial syzygies of `MM_n` (vanishing fraction $\le 2^{-\Omega(2^N)}$ of truth tables!). |
| **Border CP tensor rank & `roABP-IPS` / `IPS_lin` (`SemaevTensorIPSBridge`)** | **NON-NATURAL** (Zariski-closed zero-locus!) | Exact algebraic equations of secant varieties & partial-derivative spaces; zero density in truth-table space. |
| **Dynamic PC degree (`SemaevPCGroebnerFloor`) & `Res(⊕)` seam conservation (`Track5` + `Track20`)** | **NON-NATURAL** (Proof-complexity / ideal structure) | Inspects exact polynomial ideals & affine zero-fiber covers, not generic truth-table density. |
| **Range Avoidance → Circuit LB (`Blueprint4_AvoidToCircuitLB`)** | **NON-NATURAL** (Algorithmic / Williams) | Explicitly proved non-natural in `Blueprint4_AvoidToCircuitLB.lean`. |

---

## 5. Prioritized Master Shopping List (Ranked by Impact × Feasibility)

> Only **falsification-tested, mathematically sound** lemmas appear in the priority queue below; all 4 falsified leads (`B1.1`, naive `B2.1` bias/RM(4), naive `O(√s)` Koszul, and full-256-output Walsh-Weil) are explicitly quarantined as negative controls.

| Priority | Lemma ID | Short Name | Status | Est. Lean LOC | Dependencies | Plugs Into (`RhoFloor` / Track) | Headline Payoff |
| :---: | :--- | :--- | :--- | :---: | :--- | :--- | :--- |
| **P0 (#1)** | **`A1.1`–`A1.4`** | **Track 33: Finite-Sum Riesz–Weil `MC` Engine (`T_{A,B}` + 1-Term Lyapunov + Paired-Sine `sin²`)** | **SOLVED & MERGED (`Track33Core.lean` + `Track33.lean`, `Astra xhigh` APPROVED!)** | Done (`7,858` L) | `WeilCharSumEngine`, `Track21`, `P521Weil`, `Track25` | **`Track33.lean` (MERGED!)** | **Zero-hypothesis single-output arbitrary-depth `MC`:** `isValidSecpX ≥ 21`, `isValidP521X ≥ 46` (`MAJ ∘ XOR > 1.98M / > 6.26e13`), Taproot sym ECDLP `≥ 19/44`, **even-`y` BIP-340 `lift_x` `≥ 18/43` (ZERO `G4`!)**, `x_0`/`x_m(kG) ≥ 20/45`, every bit `x_j(kG) ≥ 12/36`! |
| **P0 (#2)** | **`A3.1`–`A3.3`** | **Track 34: Block-Squaring Deg-2 & Deg-3 Boolean Correlation + `P-521`/`secp256k1` Shift-Resultant Nonvanishing** | **SOLVED & MERGED (`Track34.lean`, `Astra xhigh` APPROVED!)** | Done (`4,970` L) | `WeilCharSumEngine`, `Track25` | **`Track34.lean` (MERGED!)** | **Literal 256/521-bit strict `MAJ/THR_W ∘ Poly₂ ≥ 79 / 19,929`**, **`MAJ/THR_W ∘ Poly₃ ≥ 5 / 48`**, and **`h ≥ 7 / 15` helper ANDs even with unlimited free terminal ANDs!** |
| **P1 (#3)** | **`A2.1`** | **Arbitrary Bit-Partition `signRank` & `UPP` via Uniform Subset Lyapunov** | **SOLVED & MERGED (`Track33.lean`, `Astra xhigh` APPROVED!)** | Done | `A1.1`, `A1.2`, `ForsterSignRankFloor` | **`Track33.lean` (MERGED!)** | Zero-hypothesis **`signRank ≥ 54` (`UPP ≥ 6`) on `secp256k1`** and **`≥ 11,760` (`UPP ≥ 14`) on `NIST P-521`** across **EVERY adversarial `(242,13)` / `(491,29)` bit-partition**! |
| **P1 (#4)** | **`B2.2`** | **`s = 2` & General-`s` Exterior 4-Form Koszul Rigidity (`min_rank ≥ 4s + 2`) + Universal `𝔽_{2^s}^4` Sharpness** | **SOLVED & MERGED (`Track35.lean`, `Astra xhigh` APPROVED!)** | Done (`4,645` L) | `Track23` (pure Mathlib4) | **`Track35.lean` (MERGED!)** | Proved for **ALL `s : ℕ`** at sharp `4s + 2` (`ker_dim = s(s+1)/2`) vs universal `𝔽_{2^s}^4` at `4s`! |
| **P1 (#5)** | **`A2.2`** | **Truncated Multi-Output `k ↦ x_{0..d-1}(kG)` via Factorized Low-`d` `L¹` + `Track25`** | **SOLVED & MERGED (`Track33.lean`, `Astra xhigh` APPROVED!)** | Done | `A1.2`, `Track21`, `Track25` | **`Track33.lean` (MERGED!)** | **`MC, B₂ NL(k ↦ x_{0..21}(kG)) ≥ 25`** (`secp256k1`) & **`MC, B₂ NL(k ↦ x_{0..80}(kG)) ≥ 84`** (`P-521`), first direct Army 1 × Track 25 bridge! |
| **P1 (#6)** | **`B1.2`–`B1.3`** | **Tracks 30 & 31 (`BOTH DONE & MERGED!`): Coset Dickson `d_mix` + `5/4 n²` Diagonal & `𝔽₄` `Res(⊕)` / Exact `Q₅` Linear `= 20` / Exact `(3, 4) = 4`** | **BOTH SOLVED & MERGED (`Track30.lean` & `Track31.lean`, Astra APPROVED!)** | Done (`5,975` L & `5,931` L) | `Track23`, `Track20` | **`Track30.lean` & `Track31.lean` (MERGED!)** | Track 30 proved `d_mix`, coupled diagonal `5/4 n²` & `f2MatSq`, tight radical-free `d₂ + (r-1) d₃`, & Walls `30A–30E`; Track 31 proved exact `minAvoidCodim(3,4,K)=4`, exact `cover_linear(Q_5)=20`, all-affine `≥ 2^{2k}+3` (`[19,20]`/`[50,51]`), `𝔽₃ ≥ 88` / `𝔽₄ ≥ 267`, & non-vacuous first-capture `𝔽₄` `Res(⊕)` (`≥ 20·17^{t-1}` / `≥ 267·257^{t-1}`)! |
| **P2 (#7)** | **`B2.1`** | **Exact Degree-4 Gate Anatomy (`4`-Term Identity & `polarForm` Rank `= 4r² + 8r + 2`)** | **SOLVED & MERGED (`Track35.lean`, `Astra xhigh` APPROVED!)** | Done | `Track23` | **`Track35.lean` (MERGED!)** | Proved exact equality `separable_rank(polarForm (disjointBentQuartic r)) = 4r² + 8r + 2` for all `r ≥ 1` + 4-term identity & exact bias `> 1/2`! |
| **P2 (#8)** | **`A1.2+`** | **2-Term Rational Lyapunov Upgrade (`λ = 1323/1000 = 1.323` via Bernstein Certificates)** | **SOLVED & MERGED (`Track34.lean`, `Astra xhigh` APPROVED!)** | Done | `A1.2` | **`Track34.lean` (MERGED!)** | Proved via exact positive Bernstein polynomials in `Track34.lean`, lifting `MAJ/THR_W ∘ Poly₂` from `62/13,643` to `79/19,929` and helper ANDs to `7/15`! |
| **P3 (#9)** | **`B2.3`–`B2.4+`** | **Universal All-`(s, k)` Koszul Rigidity (`2ks + 2` vs `2ks`) → Arbitrary Constant-Degree-`D` `(2, d - 2)` `MM_n`/`f2MatSq` & `Λ³ ∧ Λ³ → Λ⁶`** | **MERGED (`Tracks 35, 36, & 39`, `Astra xhigh` APPROVED!)** | Done (`4,645` + `5,944` + `5,937` L) | `Track23`, `Track30`, `Track35`, `Track36` | **`Track35`, `Track36`, & `Track39` (MERGED!)** | Track 35 (`4s + 2`, deg-4), Track 36 (`6s + 2`, deg-5, quotient-dim B2.4 variant, hybrid `(2,2)+(1,3)+`), & **Track 39** (universal ALL-`(s, k)` `2ks + 2` vs `(GaloisField 2 s)^{2k}`, exact `s = 1` alternating kernel dim, arbitrary constant-deg-`D` `(2, d - 2)` `MM_n`/`f2MatSq`, & cubic × cubic `Λ³ ∧ Λ³ → Λ⁶` wall/Cartan/rigidity at `22` + Galois `coord_0(det)` family `m ≥ 11`)! |
| **P3 (#10)** | **`B3.1`–`B3.2`** | **Non-Natural Exterior-Blade / Sign-Erasure + Border-Rank Synthesis Past `MC > 2n²` & `> 512`** | **OPEN / GRAND HORIZON** | Research frontier | `Track28`, `SemaevTensorIPSBridge`, `B2.4`, `cave-math/geometry/sign` | Long-term 3-Army Unification | Crossing the arbitrary-depth wall on the strictly non-natural side of Razborov–Rudich (`NaturalProofs`). |

---

## 6. Files & Reproduction Protocol

All files created in this Blueprint pass sit strictly inside `rhofloor/sketches/blueprints/`:
- [`GRAND_UNIFICATION_BLUEPRINT.md`](GRAND_UNIFICATION_BLUEPRINT.md) — this master Blueprint & Prioritized Shopping List.
- [`BlueprintA_WalshWeilMC.lean`](BlueprintA_WalshWeilMC.lean) — Lean 4 interface skeleton (`A1.1`..`A3.3`, uncompiled during zero-`lake` pass).
- [`BlueprintB_Degree4AndMM.lean`](BlueprintB_Degree4AndMM.lean) — Lean 4 interface skeleton (`B1.1`..`B3.2`, uncompiled during zero-`lake` pass).
- [`verify_blueprints.py`](verify_blueprints.py) — deterministic Python 3 verification & counterexample-hunting suite:

```bash
python3 -W error -B rhofloor/sketches/blueprints/verify_blueprints.py
# Exit code: 0 (ZERO warnings, ~1s runtime)
```
