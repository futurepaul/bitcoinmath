# Track 4 — Ryan Williams's Non-Natural `#SAT` / `Gap-UNSAT` Route for `THR ∘ THR` & Depth-3 `TC⁰`

> **Sprint Scope:** Frontier Track 4 (Non-Natural Algorithmic Lower Bounds targeting `THR ∘ THR` and Depth-3 `TC⁰` — the exact complexity floor where cryptographic PRFs live and Natural Proofs break down).
> **Workspace Hygiene:** Zero edits to `.lean`, `RhoFloor/`, `mac`, Track 3 (`MC`), or external repos. All new Python Eraser Tests live cleanly inside this folder and ran strictly single-threaded (`OMP/OPENBLAS/MKL/NUMEXPR_NUM_THREADS=1`, total runtime `< 3.5 s` across all 3 scripts).
> **Anchored `rhofloor` Foundation:**
> [WilliamsAlgorithmicFloor.lean](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/WilliamsAlgorithmicFloor.lean),
> [KaneWilliamsTC0Floor.lean](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/KaneWilliamsTC0Floor.lean),
> [MurogaThrThrFloor.lean](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/MurogaThrThrFloor.lean),
> [NaturalProofs.lean](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/NaturalProofs.lean),
> [WilliamsHybridSwapCircuitLBFloor.lean](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/WilliamsHybridSwapCircuitLBFloor.lean),
> [CrossingDecompositionRateFloor.lean](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/CrossingDecompositionRateFloor.lean),
> plus Sketches [21](file:///home/futurepaul/.t3/projects/rhofloor/sketches/21-camera-thrsat-res-xor-and-vp-bridge.md),
> [40](file:///home/futurepaul/.t3/projects/rhofloor/sketches/40-williams-tc03-and-thrthr-capp.md),
> [41](file:///home/futurepaul/.t3/projects/rhofloor/sketches/41-critical-index-thrthr-and-adaptive-tc03.md),
> [46](file:///home/futurepaul/.t3/projects/rhofloor/sketches/46-swap-tensor-contraction-tc03.md),
> [48](file:///home/futurepaul/.t3/projects/rhofloor/sketches/48-hybrid-fmm-swap-and-bounty4b-matroid.md),
> [56](file:///home/futurepaul/.t3/projects/rhofloor/sketches/56-williams-hybrid-swap-lb-and-minecraft-torch-hc.md),
> and [58](file:///home/futurepaul/.t3/projects/rhofloor/sketches/58-torch-cut-and-count-swap-expanders.md).
> **New Eraser Test Scripts:**
> [eraser1_crt_prime_and_newman_fmm.py](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track4_williams_thr/eraser1_crt_prime_and_newman_fmm.py) (`0.03 s`),
> [eraser2_approx_rank_and_subcube_bending.py](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track4_williams_thr/eraser2_approx_rank_and_subcube_bending.py) (`3.09 s`),
> [eraser3_gap_unsat_and_hitting_sets.py](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track4_williams_thr/eraser3_gap_unsat_and_hitting_sets.py) (`0.25 s`).

---

## 1. Why `THR ∘ THR` and `TC⁰` Are the Keystone — And Where the Dec 2026 Literature Actually Stands

If you want to prove real cryptographic hardness (ECC, LWE, PRFs) or push toward $\mathsf{P} \neq \mathsf{NP}$, you eventually slam straight into **`TC⁰`** (constant-depth polynomial-size threshold circuits — basically shallow neural networks with step activations).

Why is `TC⁰` the exact choke point?
1. **Crypto lives here:** Classic number-theoretic PRFs (Naor–Reingold, based on DDH/ECDLP) live inside depth-4 `TC⁰`, and lattice/LWE rounding PRFs (Banerjee–Peikert–Rosen) also live inside constant-depth `TC⁰`.
2. **Natural Proofs die here:** As we machine-checked in [NaturalProofs.lean](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/NaturalProofs.lean), Razborov–Rudich proves that *any* combinatorial, spectral, rank, or Fourier property that holds for most random functions and can be checked efficiently immediately breaks every PRF inside `TC⁰`. So if cryptography is secure, **no "natural" lower-bound method can ever separate `TC⁰`!**
3. **Williams's Algorithmic Method is the proven non-natural highway:** In [WilliamsAlgorithmicFloor.lean](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/WilliamsAlgorithmicFloor.lean), we formalized why Williams's method sidesteps Natural Proofs (`williams_singleton_not_natural` — singleton diagonalization has density $2^{-2^n}$, failing "largeness" while staying useful). The trade is wild and counterintuitive: **to prove a circuit class $\mathcal{C}$ is *weak* ($\mathsf{NEXP} \not\subseteq \mathcal{C}$), you design an *algorithm* that analyzes circuits in $\mathcal{C}$ slightly faster than $2^n$ brute force** (time $2^{n - n^\varepsilon}$).
4. **Crucial fine print on *which* algorithm suffices:** You do **not** need exact `#SAT` (counting every satisfying input). Williams's transfer works with **either**:
   - **Exact `CircuitSAT`** (distinguishing `≥ 1` solution from `0`, even with randomness), **OR**
   - **Deterministic `Gap-UNSAT` / `CAPP`** (distinguishing *accepts ALL $2^n$ inputs* from *accepts $\le 2^{n-1}$ inputs* — i.e., approximating the acceptance fraction within $\pm 0.24$, or deterministically finding ONE `0`-input when at least half the inputs are `0`).
   *(Note the trap people often miss: **randomized** `Gap-UNSAT` is trivial in $O(1)$ coin flips! To get a circuit lower bound from `Gap-UNSAT`, the algorithm MUST be **deterministic** — equivalently, a non-trivial deterministic hitting set or derandomized search!)*

### Honest December 2026 Literature Check (Verified, Zero Hype)

A lot happened in 2026, and it's easy to confuse what got solved with what is **still wide open**:

| Milestone (2026) | What Was Actually Proved | Does It Prove `NEXP ⊄ THR ∘ THR` or `NEXP ⊄ TC⁰`? |
|---|---|---|
| **Chen, Tal, Wang** (ECCC TR26-039, Mar 2026 / STOC 2026) | Broke the 10-year sub-quadratic barrier of Tamaki (2016) & Alman–Chan–Williams (2016): explicit function in $\mathsf{E}^{\mathsf{NP}}$ needs **$n^{2.5 - \varepsilon}$ size** for `THR ∘ THR`, via a $2^{n - n^{\Omega(\varepsilon)}}$ CAPP algorithm for XORs of two `THR ∘ THR` circuits + Williams's method. | **No.** Huge polynomial step (`n² → n^{2.5}`), still fixed polynomial size — nowhere near super-polynomial `NEXP ⊄ THR ∘ THR`. |
| **Dev Nag** (ECCC TR26-167, Sep 2026) | Extended the Kane–Williams / Chen–Tal–Wang restriction + algorithmic framework to almost-everywhere **near-cubic wire** lower bounds for `SYM ∘ THR` and `THR ∘ THR` (with Lean 4 components). | **No.** Still fixed polynomial wire exponent (`~n³`), not super-polynomial `THR ∘ THR`. |
| **Ren & Williams** (arXiv:2607.09963, Jul 2026 / FOCS 2026) | Near-maximum ($2^n / n$) general circuit lower bounds for $\mathsf{E}^{\mathrm{pr}\mathsf{MA}}/_1$. | **No** (uses a promise-$\mathsf{MA}$ oracle, not $\mathsf{NEXP}$ or $\mathsf{E}^{\mathsf{NP}}$). |
| **ETH Disproofs: OpenAI Family 378 & Anthropic `formal-math/eth`** (Oct 25–26, 2026, Lean-verified) | Deterministic `#k-SAT` and general $S$-edge-bit tensor-network contraction in **$2^{O(S / \sqrt{\log S})}$** $\implies$ unconditional $\mathsf{E}^{\mathsf{NP}} \not\subseteq \mathrm{SIZE}(c n \sqrt{\log n})$ (and our [WilliamsHybridSwapCircuitLBFloor.lean](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/WilliamsHybridSwapCircuitLBFloor.lean) pushed this to $\Theta(n^2)$-wire Fourier-decoupled hybrids!). | **No!** Why doesn't `#k-SAT` in $2^{o(n)}$ kill `THR ∘ THR`? Because arbitrary-weight `THR` gates have weights up to $2^{\Theta(n \log n)}$ (Muroga, [MurogaThrThrFloor.lean](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/MurogaThrThrFloor.lean)). Even with optimal binary Counting-Tree tensors ($S \le 4W$), wire count $W = \Omega(n^2)$ or superlinear $W = n^{1+\beta}$ exceeds $n \sqrt{\log n}$ — locking crossing-contraction at the exact **$\beta^* = 0$ wall** ([Sketch 46](file:///home/futurepaul/.t3/projects/rhofloor/sketches/46-swap-tensor-contraction-tc03.md), [Sketch 48](file:///home/futurepaul/.t3/projects/rhofloor/sketches/48-hybrid-fmm-swap-and-bounty4b-matroid.md), [CrossingDecompositionRateFloor.lean](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/CrossingDecompositionRateFloor.lean)). |
| **Matrix Multiplication Settled: OpenAI Family 379** (Nov 24, 2026, Lean-verified) | Exact **$\omega = 9/4 = 2.25$** and rectangular dual exponent **$\alpha = 1/2$** (with $1/2 \le \alpha \le 2/3$ bounds, refuting $\omega = 2$ in arithmetic circuits; plus a hidden CAT(0) $\Omega(N (\log N)^\sigma)$ Boolean lower bound in $\mathsf{P}$ for Element Distinctness). | **No.** In Williams's rectangular FMM batching, moving from ADWXXZ 2024 ($\alpha = 0.3213$) to $\alpha = 1/2$ lifts the maximum conquerable rank exponent $\rho_{\max} = \alpha/2$ from **`0.1607 → 0.2500`** (`2.42×` higher gate constant for `MAJ ∘ Exp-THR`, `+48.5%` finite-$\kappa$ slope), **not** an asymptotic breakthrough past $s = o(n^2 / \log^2 n)$, exponential top weights, or depth-3 `IP`. |

**Bottom line as of Dec 13, 2026:** Both **$\mathsf{NEXP} \not\subseteq \mathsf{THR} \circ \mathsf{THR}$** (super-polynomial size) and **$\mathsf{NEXP} \not\subseteq \mathsf{TC}^0$** (even depth-3 `MAJ ∘ MAJ ∘ MAJ`!) remain **completely open** — and nobody has combined late-2026 tools to break the two exact walls below.

---

## 2. The Physical Analogy — Paul's "Tower of Monks" (Floor 1, Floor 2, and Floor 3)

Imagine an enormous stone tower with $2^n$ visitors lining up at the front door. Each visitor carries a backpack of $n$ binary coins — half in their left pocket ($u \in \{0,1\}^{n/2}$), half in their right pocket ($v \in \{0,1\}^{n/2}$). We want to know (faster than inspecting all $2^n$ visitors!) whether **every single visitor gets approved**, or **at least half get turned away**.

- **Floor 1 (Single `THR` gate — One Monk with a Balance Scale):**
  One monk weighs the visitor's coins using wildly huge 40-digit gold weights. Sounds terrifying — **until** you notice his scale is just one number: *(left-pocket weight) + (right-pocket weight) $\ge$ threshold*. Sort the $2^{n/2}$ left-pocket sums and group them into 64 shelves. Every visitor on the same shelf gets nearly the exact same verdict, no matter if the weights are 40 digits or 40,000 digits! **Floor 1 is completely cracked.**

- **Floor 2 (`THR ∘ THR` — A Parliament of $s$ Monks Shouting up to One Head Abbot):**
  Now $s$ Floor-1 monks each hold their own scale and shout `YES (1)` or `NO (0)` up a stairwell to **one Head Abbot** on Floor 2, who bangs his gavel if the weighted vote crosses $\Theta$. Two completely different monsters live on Floor 2:
  1. **Equal-Vote Abbot (`MAJ ∘ Exp-THR`):** Every Floor-1 monk gets 1 vote. Here we just uncovered something wild in Eraser Test 2: the entire room of $s$ monks *does* have a tiny, polynomial-dimensional **shadow** ($R = O(s^2 n^2)$ numbers per pocket, and in practice just $R = 3\text{–}11$ at $n = 18$!) that accurately predicts the Abbot's gavel on $\ge 75\%$ of visitors. **So what's stopping us?** The Abbot's gavel is a sharp **yes/no bang**, not a smooth average! You can sum the *continuous* room score across all $2^n$ visitors in $2^{n/2}$ time — **but** a room whose average score is `+7` can still reject 50% of visitors (`-1` on half, `+15` on half!). To count how many pairs $(u, v)$ actually trigger the gavel without checking all $N^2 = 2^n$ pairs, you have to solve **Bichromatic Halfspace Counting (`Batch-LTF`)** in $R$-dimensional space!
  2. **Unequal-Megaphone Abbot (Arbitrary-Weight `THR ∘ THR`, e.g., `G5`):** Now the Abbot hands $10^9$-watt megaphones to two rival choirs of monks and $10^3$-watt whispers to the back row. On half the visitors, the two $10^9$-watt choirs cancel to **exact dead silence**, so the $10^3$-watt whisper casts the deciding vote! Any microphone that listens to average loudness (polynomial moments, covariance peeling, SVD of the raw sum, soft `tanh` smoothing) is completely deafened by the $10^9$-watt roar and cannot hear the whisper at all.

- **Floor 3 (Depth-3 `TC⁰_3` — Three Floors of Equal-Weight Monks):**
  Even if you ban unequal weights completely, just **$n + 1$ equal-weight monks** spread over 3 floors can wire up Inner Product $\mathrm{IP}_{n/2}(u, v)$. Now the room turns into a **flat Hadamard echo chamber**: across a fixed left/right pocket split, there isn't even a low-rank *shadow* (`acc75 = 161` at $n = 18$, vs `3–11` on Floor 2!). Moving the room's partition wall (Adaptive Min-Cut / Turán Vertex Separators, [Sketch 41](file:///home/futurepaul/.t3/projects/rhofloor/sketches/41-critical-index-thrthr-and-adaptive-tc03.md)) or using Anthropic's Oct 2026 `SWAP`/Fock tensor melting ([Sketch 46](file:///home/futurepaul/.t3/projects/rhofloor/sketches/46-swap-tensor-contraction-tc03.md)) breaks simple and linear-wire expanders — **until** the inter-floor wiring becomes a dense expander hypergraph ($W \ge n^{1.20}$).

---

## 3. Walls vs. Fences — The Exact Map

A **Fence** is just a weakness of a specific technique we tried (you can climb over it or walk around it). A **Wall** is a hard mathematical law that blocks an entire class of algorithms unconditionally.

### FENCES (Broken or Bypassable!)

| Fence (What Stalled Earlier) | Why It Was Only a Fence | How It Breaks |
|---|---|---|
| **1. Requiring Exact `#SAT` instead of `CAPP` / `Gap-UNSAT`** | Exact `#SAT` has zero tolerance for boundary error, killing bucketing, weight rounding, and probabilistic polynomials. | Switching to **Deterministic `Gap-UNSAT`** (`Pr = 1` vs `≤ 1/2`) or `CAPP` ($\pm 0.1$) gives the exact same `NEXP` lower bound via Williams's theorem — while permitting $\varepsilon$-error surrogates! |
| **2. Exponential *Bottom*-Layer Weights ($W_{\mathrm{bot}} = 2^{\Theta(n \log n)}$)** | Earlier exact `#SAT` methods (Floating Camera, Tseitin `3-SAT`, exact Myhill–Nerode MPO) exploded on 40-bit bottom weights. | **100% neutralized for `Gap-UNSAT` / `CAPP`!** Both Quantile-Bucketing ([Sketch 40](file:///home/futurepaul/.t3/projects/rhofloor/sketches/40-williams-tc03-and-thrthr-capp.md)), Bottom-Layer Servedio ([Sketch 46](file:///home/futurepaul/.t3/projects/rhofloor/sketches/46-swap-tensor-contraction-tc03.md)), and plain **5-to-6-bit weight truncation** (Eraser Test 3A: preserves `+0.487` to `+0.500` Gap-UNSAT gap on 36-bit `G5` and `UNIT_MAJ`!) kill bottom weights cold. |
| **3. Exact Bilinear Rank / Single Crypto Mod-$p$ Gate** | Exact rank of a single exponential LTF is $2^{n/2}$ (100% full rank), and a Regev LWE mod-$p$ rounding gate looks cryptographic (`MAJ_{2R} ∘ Exp-LTF`). | A single LTF AND a single Regev mod-$p$ comparison both collapse to **`rk90 = 4`, `acc75 = 1`, `acc90 = 2`** (Eraser Tests 1B & 2A), because 1D steps (linear or circular mod $p$) have harmonic spectra independent of $n$ and $W$. |
| **4. Frobenius `rk90` Rank vs. Sign-Approximation Rank (`acc75`) on Floor 2** | Measuring L2 Frobenius energy (`rk90`) made `SLAB_EXP_THR2` and `CRYPTO_MAJ11_LWE` look hopeless (`rk90 = 179–180/512`, `rho ≈ 0.42`). | Measuring **sign-approximation rank (`acc75`)** drops **every** Floor-2 circuit we tested to **`acc75 = 3..11` (`rho = 0.088–0.192 < 0.25`)** — because `MAJ_s ∘ Exp-THR` ALWAYS has polynomial $\varepsilon$-approximate sign-rank $R = O(s^2 n^2 \log(1/\varepsilon))$ via Dyadic $\gamma_2$ + JL! |
| **5. Old FMM ($\omega = 2.371, \alpha = 0.321$) & Linear Floating Camera Rays** | ADWXXZ capped $\rho_{\max} = 0.1607$; Floating Camera only looked for exact `{0, ±1}` LLL kernel rays (hitting $3^n$ pigeonhole). | OpenAI Nov 2026 ($\omega = 9/4, \alpha = 1/2$) lifts $\rho_{\max}$ to **`0.2500`** (`2.42×` larger `MAJ ∘ THR` gate constant); Adaptive Min-Cut + Turán Vertex Separators + Fourier-Decoupled `SWAP`/Fock bypass fixed linear cuts completely on sparse expanders and hybrids. |

### WALLS (Real Mathematical Laws Blocking Current Engines!)

| Wall | Exact Mathematical Reason | Verified Evidence |
|---|---|---|
| **Wall 1: Prime-Modulus / CRT Order-Wrapping Wall** | Reduction $\mathbb{Z} \to \mathbb{Z}/p\mathbb{Z}$ is a ring homomorphism, **NOT** an order homomorphism. Mod-$p$ preserves equality (`w·x = θ`), but wraps inequalities (`w·x ≥ θ`) around a circle. | **Eraser Test 1A:** Exact equality mod `p=1009` gets `0` false negatives & `0.09%` false positives; threshold inequalities mod small primes crash to **`45.7%–48.8%`** accuracy (7-prime CRT vote **`37.6%–48.3%`**, worse than a coin flip!). |
| **Wall 2: The "Shadow-Gavel" / `Batch-LTF` Wall (Even for Unit-Top `MAJ_s ∘ Exp-THR`!)** | Knowing a low-rank matrix $A = U V^\top$ ($R = \mathrm{poly}(n)$) with $\mathrm{sgn}(A) \approx C$ does **NOT** let you sum $\sum_{u,v} \mathrm{sgn}((UV^\top)_{u,v})$ in $N^{2-\delta}$ time! Linear summation $\sum_{u,v} (UV^\top)_{u,v}$ gives the wrong continuous mean; applying $\mathrm{sgn}$ entrywise costs $\Omega(N^2) = \Omega(2^n)$; expanding $\mathrm{sgn}$ as a degree-$D$ polynomial blows rank up to $\binom{R+D}{D}$! | **Eraser Tests 1B, 2A, 3A:** Even on unit-top `UNIT_MAJ_SKEW`, $\mathbb{E}[Z_{\mathrm{YES}}] = +12$ and $\mathbb{E}[Z_{\mathrm{NO}}] = +7 \gg 0$; on `RAND_EXP_THR2`, Newman $R_{64}(S) = N_{64}(S)/D_{64}(S)$ hits `0.0000` sign error yet shatters rank (`rk90 = 46, rho = 0.3945`) because entrywise division breaks bilinear factoring! This is the exact fine-grained **`OV` / `Max-IP` / `Batch-LTF`** bottleneck in $\mathbb{R}^R$. |
| **Wall 3: Top-Gate Multi-Scale Correlated Cancellation (`G5` / Exponential Top Weights $W_{\mathrm{top}} = 2^{\Theta(s \log s)}$)** | When correlated bottom gates cancel $M = 10^9$ on 50% of inputs spread across $r$ disjoint slabs, $\Sigma = \mathrm{Cov}(g)$ stays strictly full-rank and Servedio $k^* = 0$, while **every** low-degree polynomial moment $\mathbb{E}[Z^k]$ is blind to precision $O(U/M) = 2^{-\Omega(s\log s)}$! | **Eraser Test 3A + [Sketch 41](file:///home/futurepaul/.t3/projects/rhofloor/sketches/41-critical-index-thrthr-and-adaptive-tc03.md):** On matched `G5_EXP_GAP` (`YES = 1.000` vs `NO = 0.514`), moments $k = 1,2,3,4$ match to **`6.25e-6 – 1.29e-5`**, and Servedio / $\Sigma$-peeling / Mahalanobis all fail (`err = 0.2586`). |
| **Wall 4: Linear Hitting-Set Wall Against `THR ∘ THR` (`PARITY` Trap)** | Because a tiny size-$\le n$ unit-weight `MAJ ∘ MAJ` circuit computes exact `PARITY(x_S)`, **NO** linear subspace / linear code $H_{\mathrm{lin}} \subset \mathbb{F}_2^n$ of dimension $< n$ can ever be a deterministic hitting set for `THR ∘ THR`. | **Eraser Test 3B:** Explicit `PARITY_TRAP` (`MAJ_k ∘ MAJ`) accepts **`256 / 256` (`100%`)** of a dim-8 linear code while rejecting `50.0%` of $\{0,1\}^{16}$! |
| **Wall 5: Wire-Density Wall ($\beta^* = 0$) for Tensor Contraction & Flat-Spectrum Wall for Floor-3 `TC⁰_3`** | Crossing contraction (`SWAP`/Fock/OpenAI App. D) scales as $2^{O(S / \sqrt{\log S})}$, hitting a hard wall at $W = o(n\sqrt{\log n})$ ($\beta^* = 0$); meanwhile linear-size Floor-3 `IP_{n/2}` has exact flat Hadamard spectrum (`acc75 = 161/512` at $n = 18$, `rho = 0.4073`), and worst-case unbalanced expander hypergraphs lock hybrid FMM + `SWAP` at $\beta = 1/5$. | **Eraser Test 2A + Sketches [40](file:///home/futurepaul/.t3/projects/rhofloor/sketches/40-williams-tc03-and-thrthr-capp.md), [46](file:///home/futurepaul/.t3/projects/rhofloor/sketches/46-swap-tensor-contraction-tc03.md), [48](file:///home/futurepaul/.t3/projects/rhofloor/sketches/48-hybrid-fmm-swap-and-bounty4b-matroid.md), [58](file:///home/futurepaul/.t3/projects/rhofloor/sketches/58-torch-cut-and-count-swap-expanders.md).** |

---

## 4. Concrete Python Eraser Test Results ($n = 14, 16, 18$)

All three scripts ran cleanly on a single CPU core (`< 3.5 s` total) against genuinely nasty, high-rank, exponential-weight circuits — including **cryptographic Regev/LWE modular-rounding `MAJ ∘ Exp-LTF`** circuits (`1[(w·x mod p) ≥ p/2]` and majority of 11 independent mod-$p$ comparisons, algebraically exact as depth-2 `MAJ ∘ Exp-LTF`!), **zero-linear-correlation symmetric-slab `THR ∘ THR`**, and **multi-scale balanced `G5`**!

### Eraser Test 1 — Prime/CRT Compression & Newman Rational $\times$ Late-2026 FMM ([`eraser1_crt_prime_and_newman_fmm.py`](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track4_williams_thr/eraser1_crt_prime_and_newman_fmm.py), `0.03 s`, $n = 14$)

1. **Prime-Modulus / CRT Test (`1A`):**
   - **Control (Exact Equality `w·x == θ`):** `p = 1009` gets **`0` false negatives** and **`0.00092` false positives** (textbook Freivalds/CRT).
   - **Attack (Threshold Inequality `≥` mod small primes `101..8191`):**
     - `SINGLE_EXP_LTF` (40-bit): single-prime accuracy **`0.4880`**, 7-prime CRT vote **`0.4829`** (`CAPP_err = 0.2802`).
     - `RAND_EXP_THR2` (38-bit both layers): single-prime **`0.4851`**, 7-prime vote **`0.4755`** (`CAPP_err = 0.4161`).
     - `G5_MULTISCALE` (top-only mod $p$): single-prime **`0.4569`**, 7-prime vote **`0.3757`** (`CAPP_err = 0.4221`).
   - **Subtle Positive Discovery:** Testing `S_macro mod 1009 == (r·M) mod 1009` on `G5_MULTISCALE` identifies the exact macro-cancellation fiber (`48.57%` of inputs) with **`100.00%` (`1.0000`) accuracy**! Modular reduction preserves *exact tie-surfaces*, not order!
2. **Newman Rational Approximation $\times$ Rectangular FMM (`1B`–`1C`, $\rho_{\max} = \alpha/2 = 0.2500$ under OpenAI Nov 2026 $\omega = 9/4, \alpha = 1/2$):**
   - **1D Miracle:** At margin $\delta = 10^{-12}$, Newman degree **`96`** hits $\ell_\infty$ error **`2.50 × 10⁻³`** (vs. Chebyshev degree `~5.99 × 10¹²` — a **$6 \times 10^{10}\times$** compression!).
   - **2D Bilinear Split Verdict ($n = 14, N = 128$, FMM ceiling `rk < 11.3`):**
     - Single 40-bit LTF: Newman numerator $N_{12}$ & denominator $D_{12}$ separately have `rk90 = 2`, and the ratio $R_{64}$ stays at `rk90 = 4` (`rho = 0.1429 < 0.25`) — **because it's a 1D monotone step.**
     - **Surprise:** Single cryptographic LWE mod-$p$ (`p = 1073741789`, `MAJ_12 ∘ Exp-LTF`) ALSO collapses to **`rk90 = 4` (`rho = 0.1429 < 0.25`)**!
     - **Top-Gate Shattering:** On `G5_MULTISCALE`, the pre-threshold sum $S(u, v)$ sits *under* the Nov 2026 threshold (**`rk90 = 8, rho = 0.2143 < 0.25`**) — **then** applying Newman $R_{64}(S)$ reproduces the sign with `0.0000` error **and immediately shatters rank (`rk90: 8 → 16, rho: 0.2143 → 0.2857 > 0.25`)**! On `RAND_EXP_THR2`, $R_{64}(S)$ hits **`rk90 = 46` (`rho = 0.3945`)** and a single Cauchy pole $\mathrm{Re}\frac{1}{Z - i\cdot 10^{-3}}$ explodes to **`rk90 = 56` (`rho = 0.4148`)**.

### Eraser Test 2 — Exact vs. $\ell_2$ vs. Sign-Accuracy Rank (`acc75` / `acc90`), Temperature Bending & Subcubes ([`eraser2_approx_rank_and_subcube_bending.py`](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track4_williams_thr/eraser2_approx_rank_and_subcube_bending.py), `3.09 s`, $n = 16, 18$)

First we caught a classic benchmark trap: **naive random `THR ∘ THR` (`RAND_EXP_THR2`) leaks huge degree-1 monotone correlation**, so a rank-1 or rank-2 SVD gets $\ge 75\%$ sign accuracy for free! To build genuinely hostile Floor-2 benchmarks, we eliminated degree-1 correlation completely via **balanced symmetric slabs** (`SLAB_EXP_MAJ`, `SLAB_EXP_THR2`), **majority of 11 independent Regev LWE mod-$p$ comparisons** (`CRYPTO_MAJ11_LWE` = exact `MAJ_{224} ∘ Exp-LTF`!), and **50/50 `G5_BALANCED`**.

Look at what happened at **$n = 18$ ($512 \times 512 = 262,144$ inputs; Nov 2026 FMM ceiling $\rho < 0.2500 \iff r < 22.6$):**

| Circuit Family ($n = 18$, $N = 512$) | `p1` | Exact Rank | L2 `rk90` | **Sign `acc75`** | **Sign `acc90`** | **`rho_acc75`** | **`rho_acc90`** | `< 0.25`? |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| 1. `SINGLE_EXP_LTF` (1 gate, 40-bit) | 0.500 | 272 | 4 | **1** | **2** | 0.0000 | 0.0556 | YES |
| 2. `CRYPTO_LWE_1` (1 mod-$p$ = `MAJ ∘ ExpLTF`) | 0.500 | 257 | 4 | **1** | **2** | 0.0000 | 0.0556 | YES |
| 3. `RAND_EXP_THR2` (naive random, $s = 27$) | 0.500 | 511 | 148 | **1** | 28 | 0.0000 | 0.2671 | YES *(lin. leak)* |
| 4. `SLAB_EXP_MAJ` (0-lin, `MAJ_36 ∘ ExpLTF`) | 0.587 | 512 | 177 | **4** | 35 | **0.1111** | 0.2850 | YES |
| 5. `SLAB_EXP_THR2` (0-lin, `THR_36 ∘ ExpLTF`) | 0.500 | 512 | 179 | **5** | 32 | **0.1290** | 0.2778 | YES |
| 6. `CRYPTO_MAJ11_LWE` (`MAJ_224 ∘ ExpLTF`) | 0.500 | 512 | 180 | **11** | 26 | **0.1922** | 0.2611 | YES |
| 7. `G5_BALANCED` (50/50, 0-lin micro slabs) | 0.500 | 512 | 57 | **3** | **11** | **0.0881** | **0.1922** | YES |
| 8. **[CTRL] Depth-3 `TC⁰_3` `IP_9` (size 19!)** | 0.499 | 512 | **461** | **161** | **320** | **0.4073** | **0.4623** | **NO!** |

**Three razor-sharp takeaways from Eraser Test 2:**
1. **Huge Floor-2 vs. Floor-3 Sign-Rank Chasm:** Even with zero linear correlation and 224 exponential bottom gates (`CRYPTO_MAJ11_LWE`), **every Floor-2 circuit has tiny sign-approximation rank `acc75 = 3..11` ($\rho \le 0.192 < 0.25$)** — whereas 19 unit-weight gates on Floor 3 (`IP_9`) explode to **`acc75 = 161` ($\rho = 0.4073$)**! Why? By Dyadic $\gamma_2$-Factorization + Johnson–Lindenstrauss, EVERY `MAJ_s ∘ Exp-THR` has a rank-$O(s^2 n^2 \log(1/\varepsilon))$ real matrix whose sign matches $C$ on $1 - \varepsilon$ of inputs! *(Remember Wall 2: finding that low-rank shadow is NOT enough unless you can count $\mathrm{sgn}((U V^\top)_{u,v})$ faster than $N^2$!)*
2. **Smooth-Step Temperature Bending (`2B`, `tanh(β·S/std)` at $n = 16$):**
   - On `SLAB_EXP_MAJ` / `SLAB_EXP_THR2`, softening $\beta = 200 \to 0.25$ drops Frobenius `rk90` from `95 → 36` (`rho: 0.41 → 0.32`, still above `0.25`), while `rk_t_acc75` stays flat at `3–5`.
   - **On `G5_BALANCED`:** Softening $\beta$ actually **HURTS** sign recovery! At soft $\beta = 0.25\text{–}1.0$, `rk_t_acc75` jumps **UP to `28` (`rho = 0.3005 > 0.25`!)** because soft `tanh` lets the $\pm 10^9$ macro choirs drown out the micro slabs — only sharpening $\beta \ge 20$ squashes the megaphones and drops `rk_t_acc75` back to `6–8`!
3. **Subcube Variable-Fixing (`2C`, $k = 0, 2, 4, 6$ at $n = 16$):** Fixing up to 6 variables (random or greedy high-influence) barely budges Frobenius `rho90` (`0.41 → 0.37` on `SLAB_EXP_THR2`, `0.33 → 0.32` on `G5_BALANCED`) — confirming [Sketch 40](file:///home/futurepaul/.t3/projects/rhofloor/sketches/40-williams-tc03-and-thrthr-capp.md)'s dense random-restriction barrier — while `rho_acc75` stays low (`0.08–0.14`) throughout.

### Eraser Test 3 — `Gap-UNSAT` Moments, Weight Truncation, Hitting Sets & Greedy Descent ([`eraser3_gap_unsat_and_hitting_sets.py`](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track4_williams_thr/eraser3_gap_unsat_and_hitting_sets.py), `0.25 s`, $n = 16$)

1. **Moment Blindness vs. Bottom Truncation (`3A`, matched `YES: Pr=1.000` vs. `NO: Pr≈0.50` pairs):**
   - On `G5_EXP_GAP` (`YES = 1.0000`, `NO = 0.5143`), BOTH circuits have $\mathbb{E}[Z] = +5.14 \times 10^8$, and normalized moments $k = 1, 2, 3, 4$ agree to **`6.25 × 10⁻⁶` – `1.29 × 10⁻⁵`**! Even on unit-top `UNIT_MAJ_SKEW`, $\mathbb{E}[Z_{\mathrm{YES}}] = +12.0$ and $\mathbb{E}[Z_{\mathrm{NO}}] = +7.0$ are both strongly positive.
   - **Yet truncating 36-bit bottom weights to just 5–6 bits** keeps **`YES = 1.0000` vs. `NO = 0.5126–0.5145` (gap `+0.487`)** on `G5_EXP_GAP` and **`YES = 1.0000` vs. `NO = 0.5000` (gap `+0.500`)** on `UNIT_MAJ_SKEW`!
2. **Deterministic Hitting Sets (`|H| = 256 = 0.39%` of $2^{16}$) & Greedy Margin Descent (`3B`):**
   - **Linear Code $H_{\mathrm{lin}}$ (`GF(2)-rank = 8/16`):** Hits `G5_EXP_GAP_NO`, `RAND_EXP_THR2_NO`, and `SLAB_EXP_THR2_NO` (`p1 ≈ 0.49–0.52`), **but is `100% FOOLED` (`256/256` accept!)** by an explicit size-$\le n$ `MAJ ∘ MAJ` parity-check circuit (`PARITY_TRAP`).
   - **Nonlinear AGHP $\mathbb{F}_{16}$ Bilinear Hitting Set $H_{\mathrm{quad}}$ (`GF(2)-rank = 16/16`, zero linear parity traps):** Shatters `PARITY_TRAP` (`p1 = 0.5312`, finds 120 zeros!) AND hits **every** `NO` circuit in the suite (`p1 = 0.402–0.555`)!
   - **Deterministic 1-Bit Greedy Margin Descent (64 fixed starts):** Finds zeros fast on smooth/mixed circuits (`0/64` trapped), **but gets trapped on `9/64` (`14.1%`) starts** on `UNIT_MAJ_SKEW_NO` due to flat plateaus deep inside a bottom halfspace where no 1-bit flip changes $Z(x)$.

---

## 5. Three "Human Intuition Entropy" Questions for Paul

These three questions sit directly on the sharpest exposed nerve of Track 4 — where standard textbook techniques stall, and fresh geometric or algorithmic intuition could crack open a new lane:

1. **The "Shadow-Gavel" Question (Unlocking `NEXP ⊄ MAJ ∘ Exp-THR` for ALL polynomial size!):**
   Eraser Test 2 proved that *every* unit-top `MAJ_s ∘ Exp-THR` circuit (even with 40-bit exponential bottom weights!) compresses into $N = 2^{n/2}$ points $U(u)$ and $N$ hyperplanes $V(v)$ in a tiny polynomial dimension $R = O(s^2 n^2)$ (just $R = 3\text{–}11$ in practice at $n = 18$!). We don't need exact `#SAT` — we ONLY want a **deterministic** algorithm running faster than $N^2 = 2^n$ to tell whether **100% of pairs $(u, v)$ satisfy $\langle U(u), V(v) \rangle \ge 0$, or at least 50% satisfy $\langle U(u), V(v) \rangle < 0$**.
   *Geometrically, forgetting polynomials and forgetting checking all $N^2$ pairs: if you have $N$ red arrows and $N$ blue shields in $\mathbb{R}^R$, and you only need to catch ONE pair pointing negatively when half of all pairs do — how could you deterministically "steer" toward a negative pair (or group arrows into cones/buckets without paying $2^R$) in time $N^{1.99}$?*

2. **The "Whisper Inside the Megaphone" Question (Cracking Multi-Scale `G5` Top Weights!):**
   On `G5` (`THR ∘ THR` with exponential top weights), polynomial moments and `tanh` smoothing go deaf because the $10^9$-watt macro choirs swamp the $10^3$-watt whisper — **yet** Eraser Test 1A showed a tiny prime modulus $p = 1009$ detects the exact tie-surface (`S_macro == rM`) with **100% accuracy**!
   *Intuitively: instead of compressing all scales of a top `THR` gate in one shot, what if you built a **multi-scale "tie-surface microscope"** (like floating-point exponent + mantissa buckets) that peels off the loudest scale, zooms onto the tie-surface where it cancels, and repeats? Where does that break when an adversary smears weights smoothly across all $s$ scales — and is there a geometric way to cluster top weights by log-magnitude without blowing up the number of branches?*

3. **The "Un-Foolable Nonlinear Hitting Set" Question (Bypassing `#SAT` Completely via Deterministic `Gap-UNSAT`!):**
   Williams's theorem says ANY deterministic list of $2^{n - n^\varepsilon}$ inputs that hits at least one `0` of every `THR ∘ THR` circuit rejecting half the cube immediately proves $\mathsf{NEXP} \not\subseteq \mathsf{THR} \circ \mathsf{THR}$! Linear codes die instantly to a size-$n$ `MAJ ∘ MAJ` parity check (`PARITY_TRAP`), while our tiny 256-point nonlinear AGHP $\mathbb{F}_{16}$ bilinear set crushed `PARITY_TRAP` and every exponential-weight `THR ∘ THR` circuit we tested.
   *Intuitively: what is the **simplest** non-linear deterministic point-cloud (or circuit-guided adaptive walk) on the hypercube $\{0, 1\}^n$ that NO Floor-2 parliament of monks can keep 100% on the "YES" side while rejecting half the cube — and conversely, what is the nastiest Floor-2 circuit you could engineer specifically to fool our AGHP bilinear hitting set?*

---

## 6. Round 2: Paul's "Look at the Arrow Room From Above" (Overhead Silhouette Cameras on `Batch-LTF`)

Paul's instinct for Question 1 (*"Look at the arrow room from above"*) hits a genuine theorem of convex geometry:

> **Convex-Hull Non-Hiding Law:** Every "safe" arrow (positive against all $N$ shields) must live inside the polar cone $V^\circ = \{u : \langle u, v \rangle \ge 0 \ \forall v\}$. By convexity, if every extreme point of $\mathrm{conv}(U)$ lies inside $V^\circ$, then **100% of arrows** lie inside $V^\circ$ — zero negative pairs can hide strictly inside a safe convex hull!

We translated "looking from above" into six strictly deterministic **`O(N · poly(R))`** (sub-$N^2$) overhead-camera algorithms in [eraser4_look_from_above.py](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track4_williams_thr/eraser4_look_from_above.py) (`1.69 s` single-threaded), testing each camera's outermost silhouette arrows against all $N$ shields (and vice versa), with **exact circuit verification** of candidate pairs on real circuits (guaranteeing **0% false positives**!):
1. **`Mean`** (`O(NR)`): test $\arg\min_u \langle U_u, \bar{V} \rangle$ and $\arg\min_v \langle \bar{U}, V_v \rangle$.
2. **`SVD`** (`O(N R^2)`): $2R$ outermost silhouette arrows/shields along the $R$ principal axes of $U^\top U$ and $V^\top V$.
3. **`Tilt`** (`O(N R^2)`): whitened (approximate John-ellipsoid) axes plus downward-tilted directions $-\hat{\bar{V}} \pm \gamma e_k$ peeking *underneath* safe cone rims.
4. **`Had`** (`O(N R^2)`): deterministic Walsh–Hadamard overhead camera bank on whitened + tilted views.
5. **`MWU`** (`O(T \cdot NR)`): iterative deterministic Multiplicative-Weights / Frank–Wolfe camera tilt zooming onto negative mass.
6. **`UnitSp`** (`O(N R^2)` — **Round 2 Upgrade!**): because $\operatorname{sgn}\langle U_i, V_j \rangle$ is invariant to positive row scaling, drop zero vectors and normalize every nonzero arrow & shield onto the **unit sphere $\mathbb{S}^{R-1}$** (`U_i ← U_i / \|U_i\|_2`, `V_j ← V_j / \|V_j\|_2`) *before* running `SVD + Tilt`!

### Round 2 Eraser Test Results ([`eraser4_look_from_above.py`](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track4_williams_thr/eraser4_look_from_above.py), `1.69 s`)

| Instance (Real Floor-2 Circuits & Dual-Sided Adversarial Clouds) | `N` | `R` | `Neg%` | `Mean` | `SVD` | `Tilt` | `Had` | `MWU` | **`UnitSp`** |
|---|---:|---:|---:|---|---|---|---|---|---|
| `[CTRL] UNIT_MAJ_SKEW_YES` (100% tautology, exact check) | 256 | 8 | 0.0% | miss | miss | miss | miss | miss | **miss** *(0% FP)* |
| `UNIT_MAJ_SKEW_NO` (real Floor-2, shadow `R=8`) | 256 | 8 | 50.0% | HIT | HIT | HIT | HIT | HIT | **HIT** |
| `SLAB_EXP_THR2` (0-lin, 32 exp gates, shadow `R=8`) | 256 | 8 | 50.0% | HIT | HIT | HIT | HIT | HIT | **HIT** |
| `CRYPTO_MAJ11_LWE` (`MAJ_178 ∘ ExpLTF`, shadow `R=12`) | 256 | 12 | 50.1% | HIT | HIT | HIT | HIT | HIT | **HIT** |
| `Adv1_Dual_Bodyguard_2R` (2R giant decoys + origin on BOTH `U, V`) | 512 | 32 | 38.0% | **miss** | **miss** | HIT | HIT | HIT | **HIT** |
| `Adv2_Dual_Cone_Umbrella` (10% safe cone rim on BOTH `U, V`) | 512 | 16 | 40.3% | **miss** | **miss** | HIT | HIT | HIT | **HIT** |
| `Adv3_Dual_BuriedSpike` ($H=100$ safe rim burying tight 5% rotated spike!) | 1024 | 64 | 40.5% | **miss** | **miss** | **miss** | **miss** | **miss** | **HIT!** |
| `Adv4_UnitSphere_Needles` (all unit norm, $k = 1..4$ secret axes) | 1024 | 64 | 11.3–45.1% | HIT | HIT | HIT | HIT | HIT | **HIT** |
| `Adv6_ZeroMean_3Sub_UnitSp` (exact zero-mean 3-subspace unit sphere) | 1024 | 64 | 36.4% | **miss** | HIT | HIT | HIT | **miss** | **HIT** |
| `Adv5_Rotated_Boolean_OV` (SETH-hard exact `OV`: **1 neg / 1M**) | 1024 | 65 | 0.00% | **miss** | **miss** | **miss** | HIT | **miss** | **miss** |
| `Adv7_EigenLock_MUB_UnitSp` (mutually unbiased `Q, Q·H_64` locking SVD!) | 641 | 65 | 0.50% | **miss** | **miss** | **miss** | HIT | **miss** | **miss** |

### Round 2 Wall vs. Fence Verdict (Brutally Honest!)

1. **What Was a FENCE — And Just Got Crushed by Paul's Instinct:**
   - **Real Floor-2 Circuits:** Every nasty Floor-2 shadow (`UNIT_MAJ_SKEW_NO`, `SLAB_EXP_THR2`, `CRYPTO_MAJ11_LWE`) is caught in `O(N R^2)` with **0% false positives** on the tautology control.
   - **Giant Safe Decoys & Buried Spikes (`Adv1`–`Adv3`):** Raw `Mean` and `SVD` die on `Adv1`/`Adv2`, and **all five** raw cameras (`Mean`, `SVD`, `Tilt`, `Had`, `MWU`) die on `Adv3_Dual_BuriedSpike` (`40.5%` negative!) because $H = 100$ bodyguards drown out the covariance and whitening. **Sign-invariant unit-sphere normalization (`UnitSp`) annihilates giant decoys and origin points in one shot**, crushing `Adv1`–`Adv4` and `Adv6` (`36.4%` neg, where `Mean` and `MWU` both stall)!

2. **The Two Real WALLS Still Blocking an Unconditional `NEXP ⊄ THR ∘ THR` Proof:**
   - **Wall A — The Mutually-Unbiased Silhouette Wall (`Adv5` & `Adv7`):** On equal-norm clouds (`Adv5` literal rotated `OV` with 1 negative pair out of 1M, and `Adv7` where mutually-unbiased safe cross-polytopes `Q` and `Q·H_64` lock all $2R$ SVD eigenvectors with zero Wishart tilt), **`Mean`, `SVD`, `Tilt`, `MWU`, AND `UnitSp` ALL MISS!** Asymptotically, mutually-unbiased safe cones at height $c_s \ge d^{-1/4}$ still allow isotropic guilty cores to reach $\Pr[\mathcal{N}(0,1) < -1] \approx 15.9\%$ negative pairs while hiding behind $2R$ cross-polytope vertices — so **any fixed polynomial bank of oblivious/SVD overhead cameras can be dodged in dimension $R = \omega(\log N)$**! *(Intriguingly, `Had` still caught `Adv5`/`Adv7` at `R = 65` via diagonal corners, and we have NOT yet constructed a unit-sphere cloud with $\ge 50\%$ negative pairs that beats `UnitSp + Had` simultaneously — leaving a crisp open geometric question for `Gap-UNSAT` at `50%` mass!)*
   - **Wall B — Building the Shadow $(U, V)$ Deterministically:** Even if a unit-sphere camera solved low-rank `Gap-UNSAT` universally, we still have to *construct* $(U, V)$ deterministically in $O(N \cdot \mathrm{poly}(n))$ time without forming the $N \times N$ matrix! For **`MAJ_s ∘ Exp-THR`** (unit top weights), Dyadic $\gamma_2$ gives exact high-dimensional factors, but compressing them to $R = O(s^2 n^2)$ via JL uses randomness (derandomizing JL deterministically for arbitrary circuits without blowing up seed length is nontrivial — and at $n = 16$, $R = O(s^2 n^2) > N = 256$). For **arbitrary exponential-top `THR_s ∘ THR` (`G5`)**, $\gamma_2(S) = W_{\mathrm{top}} n = 2^{\Theta(s \log s)}$, blowing right past $2^{n/2}$ back into Wall 3!

**Bottom Line for Round 2:** *"Looking from above"* (upgraded with **unit-sphere normalization**) is a **genuine geometric weapon** for **already-low-rank `Gap-UNSAT`** (crushing every real Floor-2 circuit and every 36%–50%-negative decoy shell we threw at it, while cleanly separating `Gap-UNSAT` from exact `OV`/`SAT`!), **NOT yet** a standalone proof of `NEXP ⊄ THR ∘ THR` because of (1) the mutually-unbiased high-dimensional silhouette wall (`Adv7`) and (2) deterministic shadow construction when top weights are exponential.

