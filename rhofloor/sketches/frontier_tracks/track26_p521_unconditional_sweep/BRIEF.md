# Track 26 Brief — 100% Unconditional Literal `NIST P-521` Circuit & Router Sweep (Upgrades A2, B9a, B9b)

**Track:** Track 26 (`track26_p521_unconditional_sweep`)  
**Lean Module:** [`RhoFloor/Frontier/Track26.lean`](../../../RhoFloor/Frontier/Track26.lean)  
**Status Report:** [`RhoFloor/Frontier/TRACK26_LEAN_STATUS.md`](../../../RhoFloor/Frontier/TRACK26_LEAN_STATUS.md)  
**Proof Blueprint:** [`PROOF_DRAFT.md`](PROOF_DRAFT.md)  
**Arithmetic Verifier:** [`verify_track26.py`](verify_track26.py) (`python3 -W error -B`, exit `0`)

---

## 1. Executive Summary

Following the merger of the kernel-verified `NIST P-521` (`secp521r1`, $y^2 = x^3 - 3x + b$ over $\mathbb{F}_{2^{521}-1}$) primality and exact group-order chain — Lucas–Lehmer primality of $p = 2^{521} - 1$ (`BitcoinPQShrincsVsP521Floor.p521_p_prime`, with `P-521` improvements by **Ben Carman** in PR #1), **Ben Carman's** 27-step Goldwasser–Kilian ECPP primality proof of $n$ (`P521UnconditionalECPP.p521_n_prime`, PR #2), and **Ben Carman's** exact base-point order & cofactor-1 proofs (`P521UnconditionalWeil.p521_addOrderOf_G`, `p521_fintype_card_eq_n`, PR #4) — Track 26 executes a retroactive **zero-hypothesis** sweep delivering three high-impact unconditional theorems on **literal `NIST P-521`**:

| Upgrade | Computational Model / Target | Hypotheses | Literal `NIST P-521` Unconditional Lower Bounds |
| :--- | :--- | :--- | :--- |
| **A2** | Generator-averaged `lsb(k)` on valid curve points (two separate `≥ 50%` populations of all `n - 1` generators `G' = α⁻¹ • p521_G`) | **NONE** (discharges `[Fact p.Prime]`, `[Fact n.Prime]`, `addOrderOf G = n` via 0-shard cubic Bézout + Schatten-4 engine wired onto literal `p521_G`) | **Pop. 1 (`≥ 50%`):** **`MAJ_s ∘ RealLTF > 2^{48}`** (`> 2.81 × 10^{14}` voters, ZERO Weil!), **`Depth2ThrCircuit 521 s ≥ 29`** (`TC0Circuit 521 2` size **`≥ 30`**); **Pop. 2 (`≥ 50%`, separate bound):** total-extension **`signRank ≥ 2^{34}`** (`> 1.71 × 10^{10}`) |
| **B9a** | Single-key curve-membership `isValidP521XBool` (`∃ y, y² = x³ - 3x + b mod p`, agreement on `x < p521_p`) | **NONE** (ZERO primality/order/weight hypotheses!) | Strict `< 2^{520} < p` split `(396, 124)`: **`signRank > 2^{61}`** (`> 3.94 × 10^{18}`), **`UPP ≥ 62`**. Full Mersenne split `(396, 125)` (`|V| = 2^{521} - 1 = p`): **`signRank > 2^{62}`** (`> 4.95 × 10^{18}`), **`UPP ≥ 63`**, **`THR_W ∘ RealLTF` & `MAJ_s ∘ RealLTF > 8.66 × 10^{16}`** (**`> 2^{56}`** arbitrary-real-weight neurons!), **`Depth2ThrCircuit 521 s ≥ 33`** (`THR_s ∘ THR`, arbitrary real weights on BOTH layers!), **`TC0Circuit 521 2` size `≥ 34`**! |
| **B9b** | Exact `x`-only routed rational-bank (`6 B D` / `3 B D`) and single-shared-polynomial-wire (`deg A ≥ 1`, ZERO trace-exclusion) algebraic ECDLP solvers (`Track2`) | **NONE** (literal `p521_affCurve`, `p521_G`, `p521_n`) | Universal `p521_n - 1 ≤ 6 B D` / `3 B D` / `2 B deg A`. At **`B = 2^{320}`**: Möbius/rational **`D > 2^{198}`** (`D ≤ 2^{depth} → depth ≥ 199`), affine/polynomial **`D > 2^{199}`** (`D ≤ 2^{depth} → depth ≥ 200`). At **`B = 2^{256}`**: Möbius **`D > 2^{262}`** (`D ≤ 2^{depth} → depth ≥ 263`), affine **`D > 2^{263}`** (`D ≤ 2^{depth} → depth ≥ 264`)! |

---

## 2. Key Technical Advance in Upgrade B9a: Truncated Pólya–Vinogradov + Mersenne Full-Cube Split

A naive instantiation of `SingleKeyExpMajTC0Floor`'s `secp384k1` template on `NIST P-521` using the un-truncated `WeilCharSumEngine` bound `(5 + 6 log p) √p` on the `< 2^{520}` split `(396, 124)` yields only `signRank > 2^{61.59}`, `MAJ ∘ RealLTF > 6.14 × 10^{16} > 2^{55}`, and `Depth2ThrCircuit ≥ 32` (`TC0Circuit ≥ 33`), falling short of `murogaWeightBound 32 = 84,658,413,408,151,360` (`≈ 8.466 × 10^{16}`).

Track 26 introduces two clean, elementary sharpenings that lift the incomplete character-sum, sign-rank, and majority/weight-sum floors by `~1.4×`–`2×` (pushing the unrestricted `THR ∘ THR` gate floor from `32` to `33`, and `TC0Circuit 521 2` from `33` to `34`):

1. **Truncated Pólya–Vinogradov + Stepanov–Weil (`abs_sum_fin_shift_quadraticChar_eval_truncated_le`):**
   In the discrete Fourier inversion of a shifted interval $s_0 + \{0, \dots, H-1\} \subset \mathbb{F}_p$, each nonzero Fourier coefficient satisfies the dual bound
   $$\|\widehat{\mathbf{1}_I}(\xi)\| \le \min\!\left(H,\; \frac{1}{\sin(\pi \xi / p)}\right).$$
   Splitting the half-range $1 \le m \le \lfloor p/2 \rfloor$ at a power-of-two cutoff $K = 2^{123}$ (for $H = 2^{396}$), bounding $m \le K$ by $H$ and $m > K$ by $\frac{p}{\pi m} + \frac{\pi}{7}$ (via $1/\sin x \le 1/x + \frac{2}{7}x$ on $(0, \pi/2]$) and telescoping $\sum_{m=K+1}^{p/2} \frac{1}{m} \le \ln(p/2) - \ln K \le 397 \ln 2$ cuts the Pólya–Vinogradov factor from $\ln p \approx 361.13$ down to **$\le 176.15$** — more than **$2\times$ sharper**, lowering the off-diagonal Gram bound to $\le 1495 \cdot 2^{260}$.

2. **Mersenne Full-Cube Split `(396, 125)` via `partialSignMatrix` + No-2-Torsion (`p521_cubic_ne_zero`):**
   Because $p = 2^{521} - 1$ is a Mersenne prime, the entire $2^{396} \times 2^{125}$ product grid misses **only ONE single corner** $(2^{396}-1, 2^{125}-1)$ where $x = p$, and because $|E(\mathbb{F}_p)| = p_{521,n}$ is odd, $x^3 - 3x + b \ne 0$ for every $x \in \mathbb{F}_p$ (`p521_cubic_ne_zero`), so only that single corner row differs from the Legendre character product (error $\le 2$). Applying our self-contained partial-matrix Forster–Muroga theorem (`partial_thrOfLTF_weightSum_lower_uncond` with `Track22.stairConst_two_pow_sharp`) on $V = \mathrm{boxEraseCorner}\;396\;125$ ($|V| = 2^{521} - 1 = p$) keeps the circuit hypothesis strictly identical to `∀ x < p521_p` while boosting the weight-sum / majority-voter floor to **`> 8.66 × 10^{16} > 2^{56}`**, cleanly beating `murogaWeightBound 32 = 84,658,413,408,151,360` and certifying **`33 ≤ s`** for `Depth2ThrCircuit 521 s` and **`34 ≤ C.size`** for `TC0Circuit 521 2`!

3. **Zero-Heavy-Shard Lean Architecture:**
   `RhoFloor/Frontier/Track26.lean` imports ONLY lightweight modules (`BitcoinPQShrincsVsP521Floor`, `P521UnconditionalECPP`, `P521UnconditionalWeil`, `FixedGenWeilTransferFloor`, `RangeAvoidance`, `Frontier.Track2`, `Frontier.Track22`) — **43 transitive `RhoFloor` modules total and ZERO Era-2 shards** — compiling cleanly with `lake build --wfail` in ~20 seconds under a strict 6 GiB memory cap!

---

## 3. Honest Scope & Model Distinctions

1. **Scaling Regimes for These Fixed `n = 521` Numerical Instances:**
   - **Exponential scaling regime** applies to `signRank` (`> 2^{62}` single-key membership; `≥ 2^{34}` generator-averaged `lsb(k)`), unbounded-weight `THR_W ∘ RealLTF` top-gate $\ell_1$ weight sum (`> 2^{56}` single-key membership), and unbounded-weight `MAJ_s ∘ RealLTF` / `Depth2MajCircuit` / `TH_t^s ∘ RealLTF` neuron counts (`> 2^{56}` single-key membership; `> 2^{48}` generator-averaged `lsb(k)`).
   - **Sublinear scaling regime (`Ω(n / log n)`)** applies to completely unrestricted depth-2 `TC⁰` (`THR_s ∘ THR` with arbitrary unbounded real weights on **BOTH** layers) via Hadamard–Muroga integer-weight rounding: **`33 ≤ s`** Layer-1 gates (`34 ≤ C.size` total gates for `TC0Circuit 521 2`) on single-key `isValidP521X`, and **`29 ≤ s`** (`30 ≤ C.size`) for `≥ 50%` of generators on `lsb(k)`. Because `murogaWeightBound 33 = 416,548,593,784,318,743 ≈ 4.165 × 10^{17} > 8.66 × 10^{16}`, `33 ≤ s` (`34 ≤ TC0Circuit.size`) is the exact sharp limit of the Muroga rounding step on this weight-sum floor.
2. **Three Distinct Computational Problems:**
   - **Upgrade A2** bounds **generator-averaged discrete-log LSB** (`swLsbAtGen`) via two separate `≥ 50%` generator-population bounds (does not establish a common 50% intersection or isolate a single fixed generator such as literal `p521_G` alone).
   - **Upgrade B9a** bounds **single-key valid-`x` curve membership** (`isValidP521XBool`: quadratic residuosity of $x^3 - 3x + b \bmod p$), NOT discrete-log inversion.
   - **Upgrade B9b** bounds **exact `x`-only routed rational-bank / shared-wire Möbius algebraic ECDLP solvers** on literal `p521_G` (requiring either non-`n`-antisymmetry of used branches, or a single shared polynomial wire with nonconstant even part $\deg A \ge 1$ where non-antisymmetry is automatic; depth bounds are proved for every `depth` with `D ≤ 2^{depth}`).
