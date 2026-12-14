# Track 50 (`Moonshot #7A`): Structured `IsRigidityGen` `AVOID`, Explicit `𝔽₂` Matrix Rigidity, Spencer Discrepancy (`PALOMAR-2026-12-12-000035`), & `Blueprint 4` Path A

- **Role & Stage:** Neon Explorer #8 (Stage 1 Conceptual Explorer in `Neon Explorer -> Astra Formalizer -> Astra Referee`)
- **Worktree / Branch:** `track50/neon-rigidity-avoid-discrepancy` (Stage 1 pure math + Python falsification; zero `.lean` edits, zero `lake`/`lean` builds)
- **Deliverables in This Directory:**
  - [`SKETCH.md`](SKETCH.md) — Master truth inventory & exact copy-paste-ready **Stage 2 Astra Formalization Spec**
  - [`WISH_PROOFS.md`](WISH_PROOFS.md) — Full proofs of surviving theorems `T1`–`T6`, counterexample dissections `K1`–`K4`, and tagged dream proofs (`W1`–`W3`)
  - [`probe_track50.py`](probe_track50.py) — Deterministic Core-3 verification & falsification harness (`taskset -c 3 python3 -W error -B probe_track50.py`, exit `0`, `2.94s`, `0` warnings)

---

## 1. Master Truth Inventory (What Survived vs. What Was Falsified)

| ID | Claim / Mechanism | Status | Exact Quantitative & Structural Verdict |
| :--- | :--- | :--- | :--- |
| **K1** | **Naive `Wish Lemma 7A`** (Spencer discrepancy / real spectral flatness $\implies$ superlogarithmic or Valiant `𝔽₂` rigidity) | **`[FALSIFIED — COUNTEREXAMPLE]`** | **Killed analytically & algorithmically at `r = log₂ N`:** (a) Sylvester inner-product matrix $(M_n)_{x,y} = \langle x, y \rangle_{\mathbb{F}_2}$ achieves global minimum $\|H_n\|_{\mathrm{op}} = \sqrt{N}$ and optimal Lindsey rectangle discrepancy $\le \sqrt{N|A||B|}$, yet has $\mathrm{rk}_{\mathbb{F}_2} = \log_2 N$ (`R(log₂ N) = 0`, hitting exact equality in T2a!). (b) Deterministic Spencer hyperbolic-cosine discrepancy builder (`spencer_cosh_sign_matrix`) spontaneously converges to the Walsh–Hadamard character basis for **all** $N \in \{4,6,8,10,12,16,20,24,32\}$, collapsing to exact $\mathrm{rk}_{\mathbb{F}_2} = \lceil \log_2 N \rceil$ (`R(3) = 0` at $N = 6, 8$). (c) Deterministic BSS Sherman–Morrison potential barrier (`PALOMAR-2026-12-12-000035` mechanism!) collapses to `rk = 3, R(3) = 0` at $N = 6, 8$ and at $N = 12$ gives `rk = 6, R(1) = 44, R(2) = 26` — strictly losing to Paley `54, 37`, Cauchy `53, 37`, Circulant Expander `52, 40`, and Random `47, 32`! |
| **K2** | **Direct $\mathbb{F}_3 \to \mathbb{F}_2$ Lifting of Alman (`arXiv:2608.06592`) on $H_n$** | **`[FALSIFIED — COUNTEREXAMPLE]`** | Over $\mathbb{F}_3$, $H_2$ has `R_F3(0..3) = [16, 4, 3, 1]` and $H_3$ has `rk = 8, R_F3(1) = 22` (and Alman proves `R_F3(H_n, ⌊log² N / 80⌋) ≥ 0.01 N²`). Over $\mathbb{F}_2$, BOTH natural lifts collapse: $H_n \bmod 2 = J_N$ has `rk = 1` (`R(1) = 0`), and $(J_N - H_n)/2 = (\langle x, y \rangle_{\mathbb{F}_2})$ has `rk = log₂ N` (`R(log₂ N) = 0`). Structural root cause proved in **T6a–b** (`|𝔽₂ˣ| = 1`). |
| **K3** | **Identity $I_{8k}$ Avoiding `tileRigidQuadPrinter k 8 (2k)` at Linear Rank $r = 2k$** | **`[FALSIFIED — COUNTEREXAMPLE]`** | While $I_{kb}$ DOES resist $r < (b - 1)\sqrt{k}$ against arbitrary tile-rank-1 corruptions (**T5**), it FAILS at linear rank $r = 2k$: the explicit $49$-line $\mathbb{F}_7^2$ affine-plane factorization at $k = 49, b = 8, N = 392$ constructs $U \in \mathbb{F}_2^{392 \times 49}$ (`rk(U Uᵀ) ≤ 49 < 98 = 2k`) such that $I_{392} \oplus U U^T$ has **at most 1 nonzero entry per $8 \times 8$ tile**! At $b = 3, k = \binom{m}{2}$, pair-incidence matches T5 (`r = m`) with **zero slack**. |
| **K4** | **Superset `IsRigidityGen` vs. `ExactRigidityGen` & Single-Codeword $\Omega((N^2/r)\log(N/r))$ Barrier** | **`[FALSIFIED — COUNTEREXAMPLE]`** *(Barrier)* | (a) Arbitrary-superset `IsRigidityGen` (`{L+S} ⊆ Im(G)`) can embed an arbitrary demi-bit / `NC⁰_4` generator on unused seeds, remaining gated by Ren–Wang–Zhong (`arXiv:2511.14061`); **`ExactRigidityGen`** (`Im(G) ⊆ {L+S}`) completely bypasses demi-bits and is already solved at sub-quadratic ($N_{\mathrm{out}} \approx m^{1.25} \ll m^2$) & linear stretch by **T1c** and **T5**! (b) Gilbert–Varshamov subspaces $K_I \le \mathbb{F}_2^m$ of codimension $r$ have min weight $d_K = \Omega(r / \log(m/r))$ (`m = 1024, r = 128 => d_K ≥ 20`), proving no single-codeword weight proof can beat $\Omega((N^2/r)\log(N/r))$. |
| **T1** | **Pure-`Nat` Code-to-Rigidity Master Theorem + Explicit Justesen $\Omega\left(\frac{N^2}{r}\log\frac{N}{r}\right)$ `𝔽₂` Rigidity** | **`[PROVED / VERIFIED IN PYTHON]`** | **Flagship Astra Package A!** Zero-sorting, zero-real-analysis 12-line proof: for any $[n, k, d]_q$ generator matrix $G$, $(k - r) d \le (r + 1) s$ ($\forall r < k$) AND $V_q(m, t) > q^r \implies (k - m + 1) d \le 2 t s$. Vertically stacking $b = 4$ copies of Justesen $G_{\mathrm{Just}}(\ell)$ over `GaloisField 2 ℓ` ($\forall \ell \ge 8$, $N = 2\ell(2^\ell - 1)$, $d_{\min} > N/64$ via `hammingBallVolume_binary_chernoff`!) unconditionally certifies `RangeAvoidanceDeepFloor.IsRigidMatrix N r s` with **$s = \Omega((N^2 / r)\log(N / r))$** (`ℓ = 16, r = √N = 1448 => s ≥ 437M = 208.4× N`) and gives a deterministic $O(N^2 \log N)$ `ExactRigidityGen` `AVOID` solver at stretch $N_{\mathrm{out}} = m^{1.25} \ll m^2$! |
| **T2** | **Pure-`ℤ` Hadamard / Spectral-Flatness `𝔽₂` Rigidity Floor + Deterministic $O(N^4)$ BSS Sherman–Morrison `AVOID`** | **`[PROVED / VERIFIED IN PYTHON]`** | **Astra Package B!** 4-line pure-`ℤ` Cauchy–Schwarz (zero reals!): for any $M \in \mathbb{F}_2^{N \times N}$ with $S_M S_M^T = N I_N$ (e.g. Paley Hadamard $p \equiv 3 \pmod 4$, where $p \equiv 3 \pmod 8$ also avoids rank collapse: `rk = 10` at $N = 12$, `rk = 18` at $N = 20$!), $(N^2 - 2 d_H(M, L))^2 \le 2^r N^3$. Generalized to $S_M S_M^T \preceq \sigma^2 I_N$ and paired with deterministic $O(N^4)$ BSS Sherman–Morrison (`PALOMAR-2026-12-12-000035` update rule, guaranteeing $\|S_{\mathrm{BSS}}\|_{\mathrm{op}} < 2\sqrt{N}$ for **every** $N \ge 1$), certifies $(r, \Omega(N^2))$-rigidity up to $r \le \log_2 N - 3$! |
| **T3** | **Pure-`Nat` Shokrollahi–Spielman–Stemann (1997) Totally-Nonsingular Rigidity Master Theorem** | **`[PROVED / VERIFIED IN PYTHON]`** | **Astra Package B!** Over ANY field $\mathbb{F}$ (e.g. Cauchy matrices over $\mathbb{F}_{2^k}$, $2^k \ge 2N$), if every $(r + 1) \times (r + 1)$ minor of $M$ is nonzero, a 6-line pure-`Nat` greedy deletion induction (zero reals, zero rounding loss!) proves $N (N(N-r) - 2s)^{r+1} \le 2 r (N(N-r))^{r+1}$, immediately implying $s \ge \min(\frac{N(N-r)}{4}, \frac{N(N-r)}{4(r+1)}\ln\frac{N}{2r})$. |
| **T4** | **Exact Field-Extension Rigidity Sandwich ($\Phi_k : \mathbb{F}_{2^k}^{N \times N} \to \mathbb{F}_2^{(kN) \times (kN)}$)** | **`[PROVED / VERIFIED IN PYTHON]`** | **Astra Package C!** Exact two-sided sandwich: $k \cdot \mathcal{R}^{\mathbb{F}_{2^k}}_A(r) \le \mathcal{R}^{\mathbb{F}_2}_{\Phi_k(A)}(r)$ and $\mathcal{R}^{\mathbb{F}_2}_{\Phi_k(A)}(k r) \le k^2 \cdot \mathcal{R}^{\mathbb{F}_{2^k}}_A(r)$. At $k = 2$ ($\mathbb{F}_4 \leftrightarrow \mathbb{F}_2$), bridges Alman's char-2 twin $F^{(3)}_m = \mathrm{DFT}_{\mathbb{F}_3^m} \in \mathbb{F}_4^{3^m \times 3^m}$ (full $\mathbb{F}_2$-rank `6, 18, 54` verified!) straight to $\mathbb{F}_2$ with zero rank loss and only $2\times$ density loss! |
| **T5** | **2nd-Compound-Matrix ($\Lambda^2$) Tiled Rigidity on `Degree2RigidityAvoidFloor.IsTileRankOneRigidMatrix`** | **`[PROVED / VERIFIED IN PYTHON]`** | **Astra Package C!** 5-line Cauchy–Binet $C_2(X Y) = C_2(X) C_2(Y)$ proves that $I_{kb}$ explicitly satisfies `IsTileRankOneRigidMatrix k b r 1` AND avoids `tileRigidQuadPrinter k b r` (at **$4\times$ linear stretch** for $b = 8$, upgrading Wave 25B's non-constructive `∃ y`!) whenever $\binom{r}{2} < k \binom{b - 1}{2}$ ($r < (b - 1)\sqrt{k}$, resisting $k^2 = \Omega(N^2)$ arbitrary tile-rank-1 errors!). |
| **T6** | **Three Sharp Non-Rigidity Walls Over $\mathbb{F}_2$ (Kronecker Collapse + 5-Line Alman–Williams on $\mathrm{DISJ}_n$)** | **`[PROVED / VERIFIED IN PYTHON]`** | **Astra Package C!** (a) Every $A^{\otimes k}$ ($A \in \mathbb{F}_2^{d \times d}$) has $\mathrm{rk} \le 1$ OR sparsity $\le (d^2 - 1)^k = o(N^2)$ (zero constant-fraction rigidity even at $r = 0$!). (b) Every $A^{\oplus k}$ has $\mathrm{rk} \le k \cdot \mathrm{rk}(A) = O_d(\log N)$. (c) Explicit Hamming-shell truncation $K_n = L_t + S_t$ on full-rank $K_n = \mathrm{DISJ}_n$ achieves $\mathrm{rk}(L_t) \le 2\sum_{w \le t}\binom{n}{w} = N^{1 - \Omega(\delta^2)}$ and $\|S_t\|_0 \le N^{1 + H_2(2\delta)}$. |
| **W1** | **Alman (`arXiv:2608.06592`) Coprime-Field Transfer to $\mathbb{F}_4$ ($\mathrm{DFT}_{\mathbb{F}_3^m}$)** | **`[OPEN WISH LEMMA]`** | Combined with proved **T4**, would yield the first explicit $\mathbb{F}_2$ matrix family with $\Omega(\log^2 N)$ constant-fraction rigidity (Razborov's $\mathsf{PH}^{\mathrm{cc}}$ program). |
| **W2** | **Joint-Subspace Sparse-Image Obstruction ($M_I^T(K_I) = S_I^T(K_I)$)** | **`[OPEN WISH LEMMA]`** | Exact gap to break the `K4` single-codeword $\Omega((N^2/r)\log(N/r))$ wall toward Valiant rigidity ($r = \Omega(N), s = N^{1 + \varepsilon}$). |
| **W3** | **Beyond-Spectral Higher-Order Pessimistic Estimator for `ExactRigidityGen` `AVOID`** | **`[OPEN WISH LEMMA]`** | Exact gap to push **T2b** past the `K1` $r = \log_2 N$ spectral ceiling toward `Blueprint 4` Leaf `#4A.1` (still separated from generic superset `IsRigidityGen` by demi-bits per `K4`). |

---

## 2. Exact Finite-Size `𝔽₂` Rigidity Benchmark Summary (`probe_track50.py` §1B–1E)

| Matrix Family | `N = 6`: `rk`, `R(1..4)` | `N = 8`: `rk`, `R(1..3)` | `N = 10`: `rk`, `R(1..2)` | `N = 12`: `rk`, `R(1..2)` |
| :--- | :--- | :--- | :--- | :--- |
| **Sylvester IP `(J - H)/2`** *(Control)* | `3`, `[8, 4, 0, 0]` | `3`, `[21, 12, 0]` | `4`, `[28, 16]` | `4`, `[47, 32]` |
| **Spencer-cosh (`K1`)** | `3`, `[8, 4, 0, 0]` | `3`, `[21, 12, 0]` | `4`, `[29, 19]` | `4`, `[50, 34]` |
| **BSS Barrier (`K1`/`T2b`)** | `3`, `[9, 4, 0, 0]` | `3`, `[21, 12, 0]` | `8`, `[32, 19]` | `6`, `[44, 26]` |
| **Kronecker DISJ `K_3`** *(Control)* | — | `8`, `[17, 12, 8]` | — | — |
| **Paley Hadamard / Conf** | `6`, `[14, 6, 3, 2]` (`p=5`) | `3`, `[21, 12, 0]` (`p=7`) | — | **`10`, `[54, 37]` (`p=11`)** |
| **Cauchy `Φ_k` Lift** | `6`, `[13, 5, 3, 2]` (`F_8`) | `8`, `[24, 12, 8]` (`F_16`) | `10`, `[37, 23]` (`F_32`) | **`12`, `[53, 37]` (`F_16`)** |
| **Gabidulin `Φ_k` Lift** | **`6`, `[10, 7, 4, 2]` (`F_8`)** | `8`, `[14, 11, 9]` (`F_16`) | `10`, `[19, 16]` (`F_32`) | `12`, `[43, 33]` (`F_16`) |
| **Alman `MOD3-F4` `Φ_2`** | `6`, `[13, 7, 3, 2]` (`k=1`) | — | — | — |
| **Circulant Expander** | `6`, `[14, 6, 3, 2]` (`3-reg`) | **`8`, `[21, 17, 12]` (`3-reg`)** | **`10`, `[41, 28]` (`5-reg`)** | **`12`, `[52, 40]` (`5-reg`)** |
| **Random `𝔽₂` (`seed=42`)** | `4`, `[8, 3, 1, 0]` | `7`, `[20, 12, 7]` | `8`, `[30, 20]` | `11`, `[47, 32]` |

---

## 3. Natural Proofs Barrier Check

All surviving theorems (`T1`–`T6`) are **100% non-natural**:
- **T1, T2, T3, T4, T5** construct explicit algebraic / coding / Hadamard / identity witnesses directly satisfying `RangeAvoidanceDeepFloor.IsRigidMatrix` or `Degree2RigidityAvoidFloor.IsTileRankOneRigidMatrix` — zero dense truth-table predicates, zero conflict with Razborov–Rudich (`RangeAvoidanceDeepFloor.singleton_avoid_useful_constructive_not_large` already proves singleton `Avoid` witnesses violate Largeness with density $2^{-2^\ell}$).
- **T6** proves exact algebraic upper-bound walls (non-rigidity decompositions) separating Kronecker-structured traps from rigid code families.

---

## 4. Stage 2 Astra Formalization Spec (Copy-Paste-Ready Pure-Mathlib4 Lean 4 Blueprint)

**Target:** Zero custom axioms (strictly `[propext, Classical.choice, Quot.sound]`), zero `sorry`, directly compatible with `RhoFloor.RangeAvoidanceDeepFloor`, `RhoFloor.MetaComplexityOWFFloor`, `RhoFloor.Degree2RigidityAvoidFloor`, and `Blueprint4_AvoidToCircuitLB.lean`.

Recommended split into **three clean, modular, high-ROI Lean 4 files** (or sections of a single `RhoFloor/ExplicitRigidityFloor.lean` module):

### Package A (Highest Priority — ~420 LOC, ZERO Real Analysis!): Explicit $\Omega\left(\frac{N^2}{r}\log\frac{N}{r}\right)$ `𝔽₂` Matrix Rigidity via Justesen Codes

**Imports:** `RhoFloor.RangeAvoidanceDeepFloor`, `RhoFloor.MetaComplexityOWFFloor`, `Mathlib.FieldTheory.Finite.GaloisField`, `Mathlib.Algebra.Polynomial.Roots`.

**Definitions & Headline Theorem Signatures:**

```lean
namespace RhoFloor.ExplicitRigidityFloor

open RhoFloor.RangeAvoidanceDeepFloor RhoFloor.Compression RhoFloor.MetaComplexityOWFFloor
open scoped BigOperators

/-- Row-wise Hamming weight of a rectangular matrix `A : Matrix (Fin k) (Fin n) F`. -/
def rectSparsity {k n : ℕ} {F : Type*} [DecidableEq F] [Zero F]
    (A : Matrix (Fin k) (Fin n) F) : ℕ :=
  (Finset.univ.filter fun p : Fin k × Fin n => A p.1 p.2 ≠ 0).card

/-- Vector Hamming weight over `F`. -/
def vecWeight {n : ℕ} {F : Type*} [DecidableEq F] [Zero F] (v : Fin n → F) : ℕ :=
  (Finset.univ.filter fun j : Fin n => v j ≠ 0).card

/-- Generator-matrix minimum distance: every nonzero row combination has Hamming weight `≥ d`. -/
def HasRowCodeDist {k n : ℕ} {F : Type*} [Field F] [DecidableEq F]
    (d : ℕ) (G : Matrix (Fin k) (Fin n) F) : Prop :=
  ∀ x : Fin k → F, x ≠ 0 → d ≤ vecWeight (G.vecMul x)

/-- Rectangular outer-product rank `≤ r`. -/
def HasRectRankLe {k n : ℕ} {F : Type*} [Semiring F] (r : ℕ) (L : Matrix (Fin k) (Fin n) F) : Prop :=
  ∃ (U : Matrix (Fin k) (Fin r) F) (V : Matrix (Fin r) (Fin n) F), L = U * V

/-- **T1a (Pure-`Nat` Code-to-Rigidity Master Theorem over `𝔽₂`, Part 1 — Rank-Nullity Floor):** -/
theorem code_rigidity_rankNullity_f2 {k n r s d : ℕ}
    {G L S : Matrix (Fin k) (Fin n) (ZMod 2)}
    (hCode : HasRowCodeDist d G) (hEq : G = L + S)
    (hL : HasRectRankLe r L) (hS : rectSparsity S ≤ s) (hr : r < k) :
    (k - r) * d ≤ (r + 1) * s := by ...

/-- **T1a (Pure-`Nat` Code-to-Rigidity Master Theorem over `𝔽₂`, Part 2 — Hamming-Ball Floor):**
Whenever `hammingBallVolume 2 m t > 2 ^ r` (`m ≤ k, 1 ≤ t`), proves `(k - m + 1) * d ≤ 2 * t * s`. -/
theorem code_rigidity_hammingBall_f2 {k n r s d m t : ℕ}
    {G L S : Matrix (Fin k) (Fin n) (ZMod 2)}
    (hCode : HasRowCodeDist d G) (hEq : G = L + S)
    (hL : HasRectRankLe r L) (hS : rectSparsity S ≤ s)
    (hm : m ≤ k) (ht : 1 ≤ t) (hVol : 2 ^ r < hammingBallVolume 2 m t) :
    (k - m + 1) * d ≤ 2 * t * s := by ...

/-- **T1b (Vertical Block-Stacking Lifting to `RangeAvoidanceDeepFloor.IsRigidMatrix`):**
Stacking `b := N / k` disjoint copies of `G : Matrix (Fin k) (Fin N) (ZMod 2)` (zero-padded)
into `stackedCodeMatrix G : Matrix (Fin N) (Fin N) (ZMod 2)` lifts T1a directly to `IsRigidMatrix`. -/
def stackedCodeMatrix {k N : ℕ} (hk : 0 < k) (G : Matrix (Fin k) (Fin N) (ZMod 2)) :
    Matrix (Fin N) (Fin N) (ZMod 2) :=
  Matrix.of fun i j =>
    if h : i.val < (N / k) * k then G ⟨i.val % k, Nat.mod_lt _ hk⟩ j else 0

theorem stackedCodeMatrix_isRigidMatrix {k N r s d m t : ℕ}
    (hk : 0 < k) {G : Matrix (Fin k) (Fin N) (ZMod 2)}
    (hCode : HasRowCodeDist d G) (hm : m ≤ k) (ht : 1 ≤ t)
    (hVol : 2 ^ r < hammingBallVolume 2 m t)
    (hs : 2 * t * s < (N / k) * ((k - m + 1) * d)) :
    IsRigidMatrix N r s (stackedCodeMatrix hk G) := by ...

/-- **T1c (Explicit Justesen Binary Code & `Ω((N²/r) log(N/r))` Explicit `𝔽₂` Rigidity, ∀ `ℓ ≥ 8`):**
Using `F := GaloisField 2 ℓ` (with `Fintype.card F = 2 ^ ℓ` and `Module.finrank (ZMod 2) F = ℓ`),
define `justesenGenMatrix ℓ : Matrix (Fin (ℓ * ((2 ^ ℓ - 1) / 2))) (Fin (2 * ℓ * (2 ^ ℓ - 1))) (ZMod 2)`
via `f ↦ ((f α_j, α_j * f α_j))_j` in an `𝔽₂`-basis of `F`. -/
theorem justesen_min_dist_ge_div64 (ℓ : ℕ) (hℓ : 8 ≤ ℓ) :
    HasRowCodeDist (2 * ℓ * (2 ^ ℓ - 1) / 64 + 1) (justesenGenMatrix ℓ) := by ...

theorem explicit_justesen_isRigidMatrix (ℓ r s m t : ℕ) (hℓ : 8 ≤ ℓ)
    (hm : m ≤ ℓ * ((2 ^ ℓ - 1) / 2)) (ht : 1 ≤ t)
    (hVol : 2 ^ r < hammingBallVolume 2 m t)
    (hs : 2 * t * s < 4 * ((ℓ * ((2 ^ ℓ - 1) / 2) - m + 1) * (2 * ℓ * (2 ^ ℓ - 1) / 64 + 1))) :
    IsRigidMatrix (2 * ℓ * (2 ^ ℓ - 1)) r s (stackedCodeMatrix (by positivity) (justesenGenMatrix ℓ)) := by ...

/-- **Exact-Rigidity `AVOID` Corollary (Bypasses Demi-Bits!):**
Any generator `G : BoolCircuit m_in (N * N)` whose image is contained in `{L + S : rk(L) ≤ r, |S| ≤ s}`
(`IsExactRigidityGen N r s m_in G`) is explicitly avoided by `packMatrix (stackedCodeMatrix ...)`! -/
def IsExactRigidityGen (N r s m_in : ℕ) (G : BoolCircuit m_in (N * N)) : Prop :=
  ∀ seed : Bits m_in, ∃ (L S : Matrix (Fin N) (Fin N) (ZMod 2)),
    HasRankLe r L ∧ matrixSparsity S ≤ s ∧ unpackMatrix (evalBool G seed) = L + S

theorem isRigidMatrix_avoids_exactRigidityGen {N r s m_in : ℕ}
    {G : BoolCircuit m_in (N * N)} {M : Matrix (Fin N) (Fin N) (ZMod 2)}
    (hExact : IsExactRigidityGen N r s m_in G) (hRig : IsRigidMatrix N r s M) :
    AvoidsRange G (packMatrix M) := by ...
```

**Proof Blueprint Notes for Astra:**
1. `code_rigidity_hammingBall_f2`: Zero sorting needed! Define `W := s / (k - m + 1)`, filter heavy rows `rowWeight > W`, show `heavy.card ≤ k - m` by `Nat.lt_mul_div_succ`, take any `m`-subset `I` of light rows (`Finset.exists_subset_card_eq`), apply `Fintype.exists_ne_map_eq_of_card_lt` to the Hamming ball `B(0, t) ⊆ (I → ZMod 2)` mapping into `Fin r → ZMod 2` via `u ↦ uᵀ U_I` (note: factoring `L = U * V` means `uᵀ U_I = 0 → uᵀ L_I = 0`, so we map directly into `Fin r → ZMod 2` of exact card `2 ^ r`, avoiding `LinearMap.range` finrank boilerplate!).
2. `justesen_min_dist_ge_div64`: Reuse the **exact** 12-line Chernoff proof pattern from `Blueprint4_AvoidToCircuitLB.lean:185–207` (`hammingBallVolume_binary_chernoff (2 * ℓ) (ℓ / 8) 1 16`) to prove `hammingBallVolume 2 (2 * ℓ) (ℓ / 8) < 2 ^ (ℓ - 2)` for all `ℓ ≥ 8`! Then `Polynomial.card_roots_le_degree` gives `≥ 2 ^ (ℓ - 1) + 1` nonzero evaluations, field cancellation gives pairwise distinctness of `(f α_j, α_j * f α_j)`, and subtracting `hammingBallVolume` gives `> 2 ^ (ℓ - 2)` blocks of weight `≥ ℓ / 8 + 1`.

---

### Package B (Fast, High-Elegance — ~220 LOC, ZERO Real Analysis!): Pure-`ℤ` Hadamard Rigidity (`T2a`) & Pure-`Nat` SSS Totally-Nonsingular Rigidity (`T3`)

```lean
/-- Sign lift `𝔽₂ → {+1, -1} ⊂ ℤ`. -/
def f2Sign (x : ZMod 2) : ℤ := if x = 0 then 1 else -1

/-- Sign matrix `S_M ∈ ℤ^{N × N}` of `M ∈ 𝔽₂^{N × N}`. -/
def signMatrix {N : ℕ} (M : Matrix (Fin N) (Fin N) (ZMod 2)) : Matrix (Fin N) (Fin N) ℤ :=
  Matrix.of fun i j => f2Sign (M i j)

/-- **T2a (Pure-`ℤ` Hadamard `𝔽₂` Rigidity Theorem — 4-Line Cauchy–Schwarz, ZERO Reals!):** -/
theorem hadamard_f2_rigidity_sq_le {N r : ℕ}
    {M L : Matrix (Fin N) (Fin N) (ZMod 2)}
    (hHad : signMatrix M * (signMatrix M)ᵀ = (N : ℤ) • (1 : Matrix (Fin N) (Fin N) ℤ))
    (hL : HasRankLe r L) :
    ((N * N : ℤ) - 2 * (matrixHammingDist M L : ℤ)) ^ 2 ≤ (2 : ℤ) ^ r * (N : ℤ) ^ 3 := by ...

/-- **T3 (Pure-`Nat` Shokrollahi–Spielman–Stemann Totally-Nonsingular Theorem over ANY Field):**
If every `(r + 1) × (r + 1)` submatrix of `M` is nonsingular (e.g. Cauchy over `𝔽_q`, `q ≥ 2N`),
then `N * (N * (N - r) - 2 * s) ^ (r + 1) ≤ 2 * r * (N * (N - r)) ^ (r + 1)`. -/
def AllSubmatricesFullRank {N : ℕ} {F : Type*} [Field F] (k : ℕ) (M : Matrix (Fin N) (Fin N) F) : Prop :=
  ∀ (rows cols : Fin k ↪ Fin N), (M.submatrix rows cols).rank = k

theorem sss_totally_nonsingular_rigidity_nat {N r s : ℕ} {F : Type*} [Field F] [DecidableEq F]
    {M L S : Matrix (Fin N) (Fin N) F}
    (hTN : AllSubmatricesFullRank (r + 1) M)
    (hEq : M = L + S) (hL : HasRectRankLe r L) (hS : rectSparsity S ≤ s) :
    N * (N * (N - r) - 2 * s) ^ (r + 1) ≤ 2 * r * (N * (N - r)) ^ (r + 1) := by ...
```

**Proof Blueprint Notes for Astra:**
1. `hadamard_f2_rigidity_sq_le`: Write `L = U * V`, group rows `i : Fin N` by fiber `α := U i : Fin r → ZMod 2`, use `Finset.sum_mul_sq_le_sq_mul_sq` over `j : Fin N` (where `∑ j, (f2Sign _) ^ 2 = N` and expanding `(∑_{i ∈ A_α} S_{ij})²` produces `∑_{i, i' ∈ A_α} (S * Sᵀ)_{i, i'} = N * |A_α|`), then apply `Finset.sum_mul_sq_le_sq_mul_sq` once more over `α : Fin r → ZMod 2` (card `2 ^ r`). Pure `ℤ`!
2. `sss_totally_nonsingular_rigidity_nat`: Set `W := 2 * s / N`, `R₀ := Finset.univ.filter (rowWeight S · ≤ W)` with `N ≤ 2 * R₀.card`. Induct on `t ≤ r + 1` maintaining `R_t ⊆ R₀`, `C_t` of card `N - t`, `S` zero on `R_t × (univ \ C_t)`, and `(N - r - W) ^ t * R₀.card ≤ (N - r) ^ t * R_t.card`. At `t = r + 1`, `R_{r+1}.card ≤ r` because otherwise embedding `Fin (r + 1)` into `R_{r+1}` and `univ \ C_{r+1}` yields an `(r + 1) × (r + 1)` submatrix where `L = M` has rank `r + 1 > r`!

---

### Package C (Clean Algebraic Gems — ~280 LOC, Plugs Straight Into `Degree2RigidityAvoidFloor`!): Field-Extension Sandwich (`T4`), Compound-Matrix Tiled Rigidity (`T5`), & Kronecker Non-Rigidity Walls (`T6`)

```lean
/-- **T4 (Field-Extension Rigidity Sandwich `𝔽_{2^k} → 𝔽₂`):**
For `k ≥ 1`, an `𝔽₂`-basis `β : Basis (Fin k) (ZMod 2) E` of a field extension `E / ZMod 2`,
and blockwise regular representation `regLift β A : Matrix (Fin (k * N)) (Fin (k * N)) (ZMod 2)`: -/
theorem fieldExtension_rigidity_lower {k N r s : ℕ} {E : Type*} [Field E] [DecidableEq E]
    [Algebra (ZMod 2) E] (hk : 1 ≤ k) (β : Module.Basis (Fin k) (ZMod 2) E)
    {A : Matrix (Fin N) (Fin N) E}
    (hRigE : ∀ (L S : Matrix (Fin N) (Fin N) E),
      HasRectRankLe r L → rectSparsity S ≤ s → A ≠ L + S) :
    IsRigidMatrix (k * N) r (k * s + k - 1) (regLift β A) := by ...

/-- **T5 (2nd-Compound-Matrix `Λ²` Tiled Rigidity on `Degree2RigidityAvoidFloor.IsTileRankOneRigidMatrix`):**
Directly certifies explicit `I_{kb}` avoids `tileRigidQuadPrinter k b r` whenever `r.choose 2 < k * (b - 1).choose 2`! -/
def OrderedPair (n : ℕ) := { p : Fin n × Fin n // p.1 < p.2 }

def compound2 {m n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin m) (Fin n) R) :
    Matrix (OrderedPair m) (OrderedPair n) R :=
  Matrix.of fun i j => A i.1.1 j.1.1 * A i.1.2 j.1.2 - A i.1.1 j.1.2 * A i.1.2 j.1.1

theorem compound2_mul {m p n : ℕ} {R : Type*} [CommRing R]
    (X : Matrix (Fin m) (Fin p) R) (Y : Matrix (Fin p) (Fin n) R) :
    compound2 (X * Y) = compound2 X * compound2 Y := by ...

theorem identity_isTileRankOneRigidMatrix (k b r : ℕ) (hb : 2 ≤ b)
    (hr : r.choose 2 < k * (b - 1).choose 2) :
    Degree2RigidityAvoidFloor.IsTileRankOneRigidMatrix k b r (1 : Matrix (Fin (k * b)) (Fin (k * b)) (ZMod 2)) := by ...

theorem identity_avoids_tileRigidQuadPrinter (k b r : ℕ) (hb : 2 ≤ b)
    (hr : r.choose 2 < k * (b - 1).choose 2) :
    (Degree2RigidityAvoidFloor.tileRigidQuadPrinter k b r).Avoids
      (Degree2RigidityAvoidFloor.packF2Matrix (1 : Matrix (Fin (k * b)) (Fin (k * b)) (ZMod 2))) := by ...

/-- **T6a (Zero-Free Kronecker Collapse Over `𝔽₂`):**
Every `k`-th Kronecker power `kroneckerPow A k` of `A : Matrix (Fin d) (Fin d) (ZMod 2)` (`2 ≤ d`)
either has `HasRankLe 1` OR `matrixSparsity ≤ (d * d - 1) ^ k`! -/
theorem kroneckerPow_f2_collapse {d : ℕ} (hd : 2 ≤ d)
    (A : Matrix (Fin d) (Fin d) (ZMod 2)) (k : ℕ) :
    HasRankLe 1 (kroneckerPow A k) ∨ matrixSparsity (kroneckerPow A k) ≤ (d * d - 1) ^ k := by ...

/-- **T6b (Additive Kronecker-Sum Rank Collapse — Sylvester IP `rk ≤ n = log₂ N`):** -/
theorem sylvesterIP_hasRankLe (n : ℕ) :
    HasRankLe n (sylvesterIPMatrix n) := by ...

/-- **T6c (5-Line Alman–Williams Hamming-Shell Non-Rigidity of Full-Rank `K_n = DISJ_n`):** -/
theorem disjMatrix_alman_williams_decomp (n t : ℕ) :
    ∃ (L S : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2)),
      disjMatrix n = L + S ∧
      HasRankLe (2 * hammingBallVolume 2 n t) L ∧
      matrixSparsity S ≤ 2 ^ n * hammingBallVolume 2 n (n - 2 * t) := by ...
```

### Priority Order for Stage 2 Astra
1. **First (Flagship Breakthrough):** **Package A** (`code_rigidity_hammingBall_f2` + `stackedCodeMatrix_isRigidMatrix` + `explicit_justesen_isRigidMatrix` + `isRigidMatrix_avoids_exactRigidityGen`) — delivers the first Lean-verified unconditional explicit $\Omega\left(\frac{N^2}{r}\log\frac{N}{r}\right)$ `𝔽₂` matrix rigidity theorem directly targeting `RangeAvoidanceDeepFloor.IsRigidMatrix`!
2. **Second (Quick High-Impact Wins):** **Package B** (`hadamard_f2_rigidity_sq_le` + `sss_totally_nonsingular_rigidity_nat`) + **Package C** (`identity_isTileRankOneRigidMatrix` / `identity_avoids_tileRigidQuadPrinter` + `fieldExtension_rigidity_lower` + `kroneckerPow_f2_collapse` + `disjMatrix_alman_williams_decomp`) — zero real analysis, ~500 LOC total, seamlessly upgrading `Degree2RigidityAvoidFloor` and certifying the exact char-2 rigidity/non-rigidity landscape!
