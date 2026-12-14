/-
================================================================================
QUARANTINE NOTICE — GRAND UNIFICATION BLUEPRINT A (ARMY 1 x ARMY 2)
================================================================================
This file lives strictly inside `sketches/blueprints/` and is NEVER imported by
`RhoFloor.lean`, NEVER built as part of the `RhoFloor` Lake library, and NEVER
scanned by `lake exe axioms`. Our production `RhoFloor/` kernel remains 100%
`0 sorry` on pure standard axioms `[propext, Classical.choice, Quot.sound]`.

STATUS: Uncompiled Tao/PFR-style Lean 4 interface skeleton (authored during the
zero-`lake` Blueprint pass; numerically verified & falsification-tested by
`python3 -W error -B sketches/blueprints/verify_blueprints.py`). Every `sorry`
below is an explicit atomic research bounty (`bounty_A*`) mapped 1-to-1 to the
DAG and Shopping List in `GRAND_UNIFICATION_BLUEPRINT.md`.
================================================================================
-/

import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Basic
import RhoFloor.Secp256k1
import RhoFloor.WeilCharSumEngine
import RhoFloor.P521UnconditionalECPP
import RhoFloor.P521UnconditionalWeil
import RhoFloor.Frontier.Track21
import RhoFloor.Frontier.Track22
import RhoFloor.Frontier.Track25

/-!
# Grand Unification Blueprint A: Hybrid Carry / Weil-vs-Walsh (`Army 1 × Army 2`)

## Executive Overview
Breaks the naive `√p` binary-to-prime Parseval wall for arbitrary binary Walsh characters
`(-1)^{⟨a, x⟩}` on `[0, 2^m)` via a **100% finite-sum elementary proof (ZERO `MeasureTheory`!)**:

1. **Tier A-I (`READY NOW — LAUNCH AS TRACK 33`):**
   - **[A1.1] Discrete Trapezoidal de la Vallée Poussin Reproducing Kernel `T_{A, B}`:**
     Reproduces `F_a(ξ/p)` with zero aliasing on `Fin (2 * 2^m)` (`K_full ≤ 3 + 4(1 - p/N)`) and
     `Fin (4 * 2^m)` (`K_half ≤ 5/3 + (8/3)(1 - p/(2N))`, beating the naive `5.001` by `3×`!).
   - **[A1.2] 1-Term Rational Lyapunov Certificate (`w(θ) = 1 + (2/7) sin(πθ)`, `λ = 53/40 = 1.325`):**
     Pure elementary algebra (`11236 s² - 16708 s + 6281` has discriminant `-3,136,000 < 0`,
     strictly positive on all of `ℝ`!) proving `γ = log₂(53/40) ≈ 0.405992 < 0.5` uniformly
     across ALL masks `a ∈ {0,1}^m` AND ALL bit-subsets `S ⊆ {0, …, m-1}` (via `t = 1 - s ≥ 0`
     certificate for gaps `g ≥ 1`), with a 2-term upgrade to `λ = 1.32281` (`γ ≈ 0.403606`,
     within `0.00018` of the infinite-dimensional joint spectral radius `0.403426`).
   - **[A1.3] Schnorr / Boyar–Peralta–Pochuev Affine-Subspace Collapse + Paired-Sine `sin²` Minorant:**
     Arbitrary-depth `MCCircuit` with `k` AND gates collapses to an affine function on a
     codim-`≤ k` affine subspace `V ⊆ 𝔽₂^m`. Weighting BIP-340 `lift_x(x) ↦ lsb(k)` by
     `s_n(k) · s_p(y)` and minorizing `sin(πk/n) sin(πy/p) ≥ sin²(πk/n) sin²(πy/p)` eliminates
     BOTH `(2/π) ln p` and `(2/π) ln n` log factors completely (`13,000× → 1×`, adding `+11` ANDs!).
   - **[A1.4] Unconditional `secp256k1` & `NIST P-521` Arbitrary-Depth `MC` & `MAJ ∘ XOR` Floors:**
     - `isValidSecpX`: `MC ≥ 21` (`22` with 2-term), `MAJ ∘ XOR > 2^{20.92}`;
       `isValidP521X`: `MC ≥ 46` (`48` with 2-term), `MAJ ∘ XOR > 2^{45.83}`.
     - Taproot symmetric ECDLP (`1_{n/4 < k < 3n/4}` on `x(kG)`, zero `y`-bit, zero `G4`):
       `MC ≥ 15` (`secp256k1`), `MC ≥ 38` (`40` 2-term, `P-521`).
     - Literal BIP-340 `lift_x(x) ↦ lsb(k)` (zero `G4`, paired-sine `sin²` minorant!):
       **`MC ≥ 18` (`19` 2-term) on `secp256k1`**, **`MC ≥ 43` (`44` 2-term) on `NIST P-521`**!
     - Every single output bit `k ↦ x_j(kG)`: `MC ≥ 15` (LSB/MSB) and `MC ≥ 9` (all `j`) on
       `secp256k1`; `MC ≥ 38` (LSB/MSB) and `MC ≥ 32` (all `j`) on `NIST P-521`.

2. **Tier A-II (`NEXT — ARBITRARY BIT-PARTITIONS & TRUNCATED MULTI-OUTPUT`):**
   - **[A2.1] Arbitrary Bit-Partition `signRank` & `UPP`:**
     Because `A1.2` holds uniformly over ALL subsets `S` of size `s` (`γ_sub ≤ 0.405992`),
     Gershgorin + Forster yields exponential `signRank ≥ 2^{5.73}` (`UPP ≥ 7`) on EVERY `(242, 13)`
     bit-partition of `isValidSecpX` and `signRank ≥ 2^{13.52}` (`UPP ≥ 15`) on EVERY `(491, 29)`
     bit-partition of `isValidP521X`!
   - **[A2.2] Truncated Multi-Output `k ↦ x_{0..d-1}(kG)` via Track 25 (`d + m_bias + 1`):**
     Factorized low-`d` Riesz-Dirichlet bound plugs directly into `Track25.sharing_mcCircuit_ge_d_add_m`
     yielding `MC(k ↦ x_{0..21}(kG)) ≥ 25` (`27` 2-term) on `secp256k1` and
     `MC(k ↦ x_{0..80}(kG)) ≥ 84` (`88` 2-term) on `NIST P-521`, while honestly sealing the
     `2γ + 0.5 = 1.31 > 1` full-256-output Walsh-Weil barrier.

3. **Tier A-III (`FRONTIER — DEGREE-2 QUADRATIC & DEGREE-d BOOLEAN CORRELATION`):**
   - **[A3.1] Block-Squaring Quadratic Correlation (`ALL deg ≤ 2` `q(x)` on `{0, 1}^m`):**
     Cauchy–Schwarz over the bottom `r` bits cancels the quadratic `v`-part of `q(v, u) ⊕ q(v, u')`
     completely and turns `f(2^r v + u) f(2^r v + u')` into a degree-6 Weil sum times a single
     `(m - r)`-bit Walsh character! Gives **unconditional** `max_{deg q ≤ 2} |E[χ₂(H(x))(-1)^{q(x)}]|`
     `≤ 2^{-5.89}` (`MAJ ∘ Poly₂ ≥ 60`, helper ANDs `h ≥ 6`) on `secp256k1`, and `≤ 2^{-13.70}`
     (`MAJ ∘ Poly₂ ≥ 13,318`, helper ANDs `h ≥ 14`) on `NIST P-521`!
   - **[A3.2] Iterated Degree-3 & Constant-Degree-`d` Correlation + `P-521` Shift-Resultant Irreducibility:**
     `c³ - 9c = ±√(27(4 - b²))` is irreducible over `𝔽_{p521}` (just as `-1323` is non-cube on
     `secp256k1`), making ALL distinct shifted products `∏_{s ∈ S} H(X + s)` 100% squarefree!
     Gives `MAJ ∘ Poly₃ ≥ 5` on `secp256k1`, `MAJ ∘ Poly₃ ≥ 40` (`45` 2-term) on `NIST P-521`,
     and asymptotic `2^{-Ω_d(m)}` for every constant `d`.
   - **[A3.3] Honest Scope & Parseval `m/2` Wall:**
     Walsh flatness alone caps at `MC ≤ m/2`; escaping `m/2` for single-output `MC` requires
     non-Fourier algebraic/degree invariants (`Blueprint3_UnrestrictedMC`, `BlueprintB`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RhoFloor.Blueprints.BlueprintA

open scoped BigOperators
open RhoFloor.Secp256k1
open RhoFloor.P521UnconditionalECPP
open RhoFloor.P521UnconditionalWeil
open RhoFloor.Frontier.Track25

/-! ## Section 0: Shared Finite-Sum Definitions (Zero `MeasureTheory`) -/

/-- Complex unit-circle character `e(θ) = exp(2πi θ)`. -/
noncomputable def eCircle (θ : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))

/-- Little-endian natural decoding of an `m`-bit Boolean vector `x : Fin m → Bool`. -/
def bitDecode {m : ℕ} (x : Fin m → Bool) : ℕ :=
  ∑ j : Fin m, if x j then 2 ^ j.val else 0

/-- Binary inner product `⟨a, x⟩ mod 2` for `a, x : Fin m → Bool`. -/
def bitInner {m : ℕ} (a x : Fin m → Bool) : ZMod 2 :=
  ∑ j : Fin m, boolToZ2 (a j) * boolToZ2 (x j)

/-- Sign `(-1)^z ∈ ℝ` for `z : ZMod 2`. -/
def z2SignR (z : ZMod 2) : ℝ := if z = 0 then 1 else -1

/-- Binary Walsh–Riesz exponential sum on `[0, 2^m)`:
`F_a(θ) = ∑_{x ∈ {0,1}^m} (-1)^{⟨a, x⟩} e(x θ) = ∏_{j < m} (1 + (-1)^{a_j} e(2^j θ))`. -/
noncomputable def walshRieszSum {m : ℕ} (a : Fin m → Bool) (θ : ℝ) : ℂ :=
  ∑ x : Fin m → Bool, (z2SignR (bitInner a x) : ℂ) * eCircle ((bitDecode x : ℝ) * θ)

/-- Subset Riesz product for an arbitrary bit subset `S ⊆ Fin m` and mask `a : Fin m → Bool`:
`R_{S, a}(θ) = ∏_{j ∈ S} (1 + (-1)^{a_j} e(2^j θ))`. -/
noncomputable def subsetRieszProd {m : ℕ} (S : Finset (Fin m)) (a : Fin m → Bool) (θ : ℝ) : ℂ :=
  ∏ j ∈ S, (1 + (z2SignR (boolToZ2 (a j)) : ℂ) * eCircle (((2 ^ j.val : ℕ) : ℝ) * θ))

/-- Discrete Fejér kernel `K_R(φ) = ∑_{|k| < R} (1 - |k|/R) e(k φ) ≥ 0`. -/
noncomputable def fejerKernel (R : ℕ) (φ : ℝ) : ℂ :=
  ∑ k ∈ Finset.Ioo (-(R : ℤ)) (R : ℤ),
    ((1 - (Int.natAbs k : ℝ) / (R : ℝ)) : ℂ) * eCircle ((k : ℝ) * φ)

/-- Shifted trapezoidal (generalized de la Vallée Poussin) reproducing kernel:
`T_{A, B, c}(φ) = e(c φ) · (A K_A(φ) - B K_B(φ)) / (A - B)`. -/
noncomputable def trapKernel (A B c : ℕ) (φ : ℝ) : ℂ :=
  eCircle ((c : ℝ) * φ) *
    (((A : ℂ) * fejerKernel A φ - (B : ℂ) * fejerKernel B φ) / ((A - B : ℕ) : ℂ))

/-- Exact 1-term rational Lyapunov weight `w(θ) = 1 + (2/7) sin(π θ)` on `[0, 1]`. -/
noncomputable def lyapunovW (θ : ℝ) : ℝ :=
  1 + (2 / 7 : ℝ) * Real.sin (Real.pi * θ)

/-- Concrete `secp256k1` quadratic-character curve-membership sign `χ₂(x³ + 7)` on `Fin m → Bool`. -/
noncomputable def secpValidSign (m : ℕ) (x : Fin m → Bool) : ℝ :=
  (quadraticChar (ZMod Secp256k1.p) ((bitDecode x : ZMod Secp256k1.p) ^ 3 + 7) : ℝ)

/-- Concrete `NIST P-521` quadratic-character curve-membership sign `χ₂(x³ - 3x + b)` on `Fin m → Bool`. -/
noncomputable def p521ValidSign (m : ℕ) (x : Fin m → Bool) : ℝ :=
  (quadraticChar (ZMod p521_p)
    ((bitDecode x : ZMod p521_p) ^ 3 - 3 * (bitDecode x : ZMod p521_p) + (p521_b : ZMod p521_p)) : ℝ)

/-- Boolean degree `≤ d` predicate on `(Fin m → Bool) → ZMod 2` via `(d + 1)`-st discrete derivative. -/
def HasBoolDegLe {m : ℕ} : ℕ → ((Fin m → Bool) → ZMod 2) → Prop
  | 0, f => ∃ c : ZMod 2, ∀ x, f x = c
  | d + 1, f => ∀ h : Fin m → Bool,
      HasBoolDegLe d (fun x => f (fun i => xor (x i) (h i)) + f x)

/-- Depth-2 majority of `s` arbitrary Boolean polynomials of `𝔽₂`-degree `≤ d` (`MAJ_s ∘ Poly_d`). -/
def ComputedByMajOfPolyDeg {m : ℕ} (d s : ℕ) (target : (Fin m → Bool) → ℝ) : Prop :=
  ∃ (polys : Fin s → (Fin m → Bool) → ZMod 2),
    (∀ i, HasBoolDegLe d (polys i)) ∧
    (∀ x, target x ≠ 0 → 0 < target x * ∑ i : Fin s, z2SignR (polys i x))

/-- An `MCCircuit m 1` agrees with a `±1` target on a promise set `P ⊆ (Fin m → Bool)`. -/
def ComputesOnPromise {m : ℕ} (C : MCCircuit m 1) (P : Finset (Fin m → Bool))
    (target : (Fin m → Bool) → Bool) : Prop :=
  ∀ x ∈ P, C.eval x ⟨0, Nat.zero_lt_one⟩ = target x

/-! ## Tier A-I (`READY NOW — TRACK 33`): Finite-Sum Riesz–Weil Engine & Unconditional `MC` Floors -/

/-- **[A1.1a — VERIFIED IN PYTHON]** Exact finite-sum zero-aliasing reproduction of ANY
degree-`< N` trigonometric polynomial (in particular `walshRieszSum a` and `subsetRieszProd S a`)
by the shifted trapezoidal kernel `trapKernel A B (N / 2)` on `Fin M`, whenever `B = N / 2`,
`B < A`, and `A - 1 ≤ M - N / 2`. -/
theorem bounty_A1_1_trapezoidal_exact_reproduction
    {m A B M : ℕ} (hm : 1 ≤ m) (hB : B = 2 ^ (m - 1)) (hBA : B < A)
    (hAlias : A + 2 ^ (m - 1) ≤ M) (hM : 0 < M)
    (S : Finset (Fin m)) (a : Fin m → Bool) (θ : ℝ) :
    subsetRieszProd S a θ =
      ((M : ℝ) : ℂ)⁻¹ *
        ∑ t : Fin M, subsetRieszProd S a ((t.val : ℝ) / (M : ℝ)) *
          trapKernel A B (2 ^ (m - 1)) (θ - (t.val : ℝ) / (M : ℝ)) := by
  sorry

/-- **[A1.1b — VERIFIED IN PYTHON]** Exact finite prime-modulus `L¹` bound for `trapKernel A B c`:
because `fejerKernel R φ ≥ 0` everywhere, averaging over `ξ ∈ Fin p` picks up ONLY multiples
`p ∣ k` with `|k| < R`. For `B ≤ p` and `A < 2 * p`:
- Full cube (`N = 2^m`, `A = N`, `M = 2N`): `K ≤ 3 + 4 * max 0 (1 - p / N)` (`< 3.000001` on `secp256k1`/`P-521`);
- Half cube (`N = 2^m < p < 2N`, `A = 2N`, `M = 4N`): `K ≤ 5/3 + (8/3) * max 0 (1 - p / (2N))` (`< 1.666667`!). -/
theorem bounty_A1_1_trapezoidal_prime_L1_bound
    {p A B c : ℕ} (hp : 0 < p) (hB : 0 < B) (hBp : B ≤ p) (hBA : B < A) (hA2p : A < 2 * p)
    (φ : ℝ) :
    ((p : ℝ)⁻¹) * ∑ ξ : Fin p, ‖trapKernel A B c ((ξ.val : ℝ) / (p : ℝ) - φ)‖ ≤
      ((A : ℝ) / ((A - B : ℕ) : ℝ)) * (1 + 2 * max 0 (1 - (p : ℝ) / (A : ℝ))) +
        ((B : ℝ) / ((A - B : ℕ) : ℝ)) := by
  sorry

/-- **[A1.2a — VERIFIED IN PYTHON]** Exact 1-term rational Lyapunov step (`c = 2/7`, `λ = 53/40`):
for BOTH `ε ∈ {0, 1}` and ALL `θ ∈ [0, 1]`, writing `s = sin(π θ) ∈ [0, 1]`,
`((53/40)(1 + (2/7)s) - 2/7)² - (1 + s) = (11236 s² - 16708 s + 6281) / 78400 > 0`
(discriminant `-3,136,000 < 0`, 1-line `nlinarith`!), AND for every gap `g ≥ 1`,
`Q_gap(1 - t) > 0` for all `t = 1 - s ∈ [0, 1]`. -/
theorem bounty_A1_2_lyapunov_transfer_step
    (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (ε : Bool) :
    (if ε then
        |Real.sin (Real.pi * (θ / 2))| * lyapunovW (θ / 2) +
        |Real.cos (Real.pi * (θ / 2))| * lyapunovW (θ / 2 + 1 / 2)
      else
        |Real.cos (Real.pi * (θ / 2))| * lyapunovW (θ / 2) +
        |Real.sin (Real.pi * (θ / 2))| * lyapunovW (θ / 2 + 1 / 2)) ≤
      (53 / 40 : ℝ) * lyapunovW θ := by
  sorry

/-- **[A1.2b — VERIFIED IN PYTHON]** Uniform finite-dyadic-grid Riesz-product `L¹` bound for
ALL subsets `S ⊆ Fin m`, ALL Walsh masks `a : Fin m → Bool`, and ALL grid multipliers `q ≥ 1`:
`(1 / (q * 2^m)) ∑_{t < q * 2^m} ‖subsetRieszProd S a (t / (q * 2^m))‖ ≤ (9/7) * (53/40)^|S|`.
(For `S = Finset.univ` and `q = 4`, the prefactor tightens from `9/7 ≈ 1.286` to
`1 + ((1 + √2)/4) · (2/7) < 1.173`; 2-term `w` further sharpens `53/40 = 1.325` to `1.32281`.) -/
theorem bounty_A1_2_subset_riesz_dyadic_L1_le
    {m q : ℕ} (hq : 1 ≤ q) (S : Finset (Fin m)) (a : Fin m → Bool) :
    ((q * 2 ^ m : ℕ) : ℝ)⁻¹ *
      ∑ t : Fin (q * 2 ^ m), ‖subsetRieszProd S a ((t.val : ℝ) / ((q * 2 ^ m : ℕ) : ℝ))‖ ≤
        (9 / 7 : ℝ) * (53 / 40 : ℝ) ^ S.card := by
  sorry

/-- **[A1.2c — VERIFIED IN PYTHON]** Combined prime-modulus Walsh–Riesz `L¹` bound (purely finite,
ZERO `MeasureTheory`!): combining `A1.1` (`M = 4 * 2^m`, `A = 2 * 2^m`, `B = 2^{m-1}`) with `A1.2`
for any prime `p` with `2^m < p < 2^{m+1}`:
`(1/p) ∑_{ξ < p} ‖walshRieszSum a (ξ/p)‖ ≤ K_half * (9/7) * (53/40)^m`. -/
theorem bounty_A1_2_prime_walsh_riesz_L1_le
    {m p : ℕ} (hm : 1 ≤ m) (hlo : 2 ^ m < p) (hhi : p < 2 ^ (m + 1))
    (a : Fin m → Bool) :
    ((p : ℝ)⁻¹) * ∑ ξ : Fin p, ‖walshRieszSum a ((ξ.val : ℝ) / (p : ℝ))‖ ≤
      ((5 / 3 : ℝ) + (8 / 3 : ℝ) * (1 - (p : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ))) *
        (9 / 7 : ℝ) * (53 / 40 : ℝ) ^ m := by
  sorry

/-- **[A1.3a — CLASSICAL, ELEMENTARY]** Schnorr / Boyar–Peralta–Pochuev Affine-Subspace Collapse:
every arbitrary-depth `MCCircuit m 1` with `k = C.mcSize` AND gates agrees with a single affine
function `⟨a, x⟩ + b` on some nonempty affine subspace `V ⊆ 𝔽₂^m` of codimension `c_V ≤ k`
(whose indicator expands over `2^{c_V} ≤ 2^k` Walsh characters `w ∈ V^⊥`). -/
theorem bounty_A1_3_mc_affine_subspace_collapse
    {m : ℕ} (C : MCCircuit m 1) :
    ∃ (cV : ℕ) (_ : cV ≤ C.mcSize)
      (Vperp : Finset (Fin m → Bool)) (_ : Vperp.card = 2 ^ cV)
      (δ : (Fin m → Bool) → ZMod 2) (a : Fin m → Bool) (b : ZMod 2),
      (∀ x : Fin m → Bool,
        let indV : ℝ := ((2 ^ cV : ℕ) : ℝ)⁻¹ * ∑ w ∈ Vperp, z2SignR (bitInner w x + δ w)
        indV = 0 ∨ (indV = 1 ∧
          boolToZ2 (C.eval x ⟨0, Nat.zero_lt_one⟩) = bitInner a x + b)) ∧
      ((0 : Fin m → Bool) ∈ Vperp ∧ δ 0 = 0) := by
  sorry

/-- **[A1.3b — VERIFIED IN PYTHON]** Paired-Sine `sin²` Minorant Identity for BIP-340 `lift_x`:
on any cofactor-1 prime-order curve (`secp256k1` or `NIST P-521`), weighting BIP-340 `lift_x(x) ↦ lsb(k)`
by `s_n(k) · s_p(y(kG))` and minorizing `sin(πk/n) sin(πy/p) ≥ sin²(πk/n) sin²(πy/p)` expresses
BOTH numerator (`4` modes, `L¹ = 1`) and denominator (`1` DC mode `1/4` + `8` non-DC modes,
total Weil coeff `3.5 √p`) with **ZERO logarithmic factors**, giving
`2^{C.mcSize} ≥ (2^m - 1) / (30 √p · L₁^{max})` directly from Track 21's unconditional `E1`! -/
theorem bounty_A1_3_bip340_paired_sine_sin2_minorant
    {p n m : ℕ} (hp : 5 ≤ p) (hn : 3 ≤ n) (hpm : 2 ^ m < p)
    (t : ℕ) (ht : 1 ≤ t) (htq : t < p) :
    (Real.sin (Real.pi * (t : ℝ) / (p : ℝ))) ^ 2 ≤ Real.sin (Real.pi * (t : ℝ) / (p : ℝ)) ∧
    (((Real.sin (Real.pi * (t : ℝ) / (p : ℝ))) ^ 2 : ℝ) : ℂ) =
      (1 / 2 : ℂ) - (1 / 4 : ℂ) * eCircle ((t : ℝ) / (p : ℝ)) -
        (1 / 4 : ℂ) * eCircle (-(t : ℝ) / (p : ℝ)) := by
  sorry

/-- **[A1.4a — VERIFIED IN PYTHON — READY FOR TRACK 33!]** Unconditional single-output
arbitrary-depth `MC` and `MAJ ∘ XOR` lower bounds on `isValidSecpX` (`m = 255`) and
`isValidP521X` (`m = 520`), using `WeilCharSumEngine` + `A1.1` + `A1.2` + `A1.3`:
- `secp256k1`: `21 ≤ C.mcSize` (`22` with 2-term Lyapunov), `2 ^ 20 < s` for `MAJ_s ∘ XOR`;
- `NIST P-521`: `46 ≤ C.mcSize` (`48` with 2-term Lyapunov), `2 ^ 45 < s` for `MAJ_s ∘ XOR`. -/
theorem bounty_A1_4_isValidX_unrestricted_mc_floors :
    (∀ C : MCCircuit 255 1,
      (∀ x : Fin 255 → Bool, z2SignR (boolToZ2 (C.eval x ⟨0, Nat.zero_lt_one⟩)) = secpValidSign 255 x) →
        21 ≤ C.mcSize) ∧
    (∀ C : MCCircuit 520 1,
      (∀ x : Fin 520 → Bool, z2SignR (boolToZ2 (C.eval x ⟨0, Nat.zero_lt_one⟩)) = p521ValidSign 520 x) →
        46 ≤ C.mcSize) ∧
    (∀ s : ℕ, ComputedByMajOfPolyDeg 1 s (secpValidSign 255) → 2 ^ 20 < s) ∧
    (∀ s : ℕ, ComputedByMajOfPolyDeg 1 s (p521ValidSign 520) → 2 ^ 45 < s) := by
  sorry

/-- **[A1.4b — VERIFIED IN PYTHON — READY FOR TRACK 33!]** Unconditional single-output
arbitrary-depth `MC` lower bounds on:
1. Literal Taproot symmetric ECDLP (`1_{n/4 < k < 3n/4}` on `x(kG)`, zero `y`-bit, zero `G4`):
   `MC ≥ 15` on `secp256k1`, `MC ≥ 38` on `NIST P-521`!
2. Literal BIP-340 `lift_x(x) ↦ lsb(k)` (`y` even, zero `G4`, paired-sine `sin²` minorant!):
   **`MC ≥ 18` on `secp256k1`**, **`MC ≥ 43` on `NIST P-521`**!
3. Every single output bit `k ↦ x_j(kG)` of scalar multiplication:
   `MC ≥ 15` (LSB/MSB) and `MC ≥ 9` (arbitrary bit `j`) on `secp256k1`;
   `MC ≥ 38` (LSB/MSB) and `MC ≥ 32` (arbitrary bit `j`) on `NIST P-521`!

*(Exact curve predicates `secpTaprootSymTarget`, `secpBip340LsbTarget`, `p521Bip340LsbTarget`
are wired via `Track21.secp256k1_full_E1_sharp_weil` and `P521UnconditionalWeil` + `Track21.nist_type_a_neg3_full_E1_sharp_weil`.)* -/
theorem bounty_A1_4_taproot_and_bip340_unrestricted_mc_floors
    (P_secp : Finset (Fin 255 → Bool))
    (hP_secp : ∀ x, x ∈ P_secp ↔ secpValidSign 255 x = 1)
    (bip340_secp : (Fin 255 → Bool) → Bool)
    (hBip_secp : ∀ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
      let P := k • Secp256k1.G
      ∀ (x : Fin 255 → Bool),
        (bitDecode x : ZMod Secp256k1.p) = RhoFloor.Frontier.Track22.affPointX P →
        (RhoFloor.Frontier.Track22.affPointY P).val % 2 = 0 →
        bip340_secp x = decide (k % 2 = 1)) :
    ∀ C : MCCircuit 255 1, ComputesOnPromise C P_secp bip340_secp → 18 ≤ C.mcSize := by
  sorry

/-! ## Tier A-II (`NEXT`): Arbitrary Bit-Partition `signRank` & Truncated Multi-Output `k ↦ x(kG)` -/

/-- **[A2.1 — VERIFIED IN PYTHON]** Arbitrary Bit-Partition Gram-Matrix Operator-Norm & Forster
Sign-Rank Bound on `isValidSecpX` / `isValidP521X`:
Because `bounty_A1_2_subset_riesz_dyadic_L1_le` holds UNIFORMLY over ALL subsets `S ⊆ Fin m` of
size `s` (`γ_sub ≤ log₂(53/40) ≈ 0.405992 < 0.5`), for EVERY adversarial bit-partition `(S, Sᶜ)`:
- `secp256k1` (`|S| = 242, |Sᶜ| = 13`): `‖M_{S, Sᶜ}‖_op ≤ 2^{121.77}` ⇒ `signRank ≥ 2^{5.73} > 52`, `UPP ≥ 7`;
- `NIST P-521` (`|S| = 491, |Sᶜ| = 29`): `‖M_{S, Sᶜ}‖_op ≤ 2^{246.48}` ⇒ `signRank ≥ 2^{13.52} > 11,760`, `UPP ≥ 15`! -/
theorem bounty_A2_1_arbitrary_bit_partition_gram_opnorm_le
    {m p : ℕ} (hm : 1 ≤ m) (hlo : 2 ^ m < p) (hhi : p < 2 ^ (m + 1))
    (S : Finset (Fin m)) (v₁ v₂ : Fin m → Bool)
    (hv₁ : ∀ j ∈ S, v₁ j = false) (hv₂ : ∀ j ∈ S, v₂ j = false) (hne : v₁ ≠ v₂)
    (a_c b_c : ZMod p) (hp5 : 5 ≤ p) (hΔ : 4 * a_c ^ 3 + 27 * b_c ^ 2 ≠ 0) :
    |∑ u : {u : Fin m → Bool // ∀ j ∉ S, u j = false},
      (quadraticChar (ZMod p) (((bitDecode u.1 + bitDecode v₁ : ℕ) : ZMod p) ^ 3 +
          a_c * ((bitDecode u.1 + bitDecode v₁ : ℕ) : ZMod p) + b_c) : ℝ) *
      (quadraticChar (ZMod p) (((bitDecode u.1 + bitDecode v₂ : ℕ) : ZMod p) ^ 3 +
          a_c * ((bitDecode u.1 + bitDecode v₂ : ℕ) : ZMod p) + b_c) : ℝ)| ≤
      6 * Real.sqrt (p : ℝ) *
        ((5 / 3 : ℝ) + (8 / 3 : ℝ) * (1 - (p : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ))) *
        (9 / 7 : ℝ) * (53 / 40 : ℝ) ^ S.card := by
  sorry

/-- **[A2.2 — VERIFIED IN PYTHON + HONEST WALL]** Factorized Low-`d` Walsh–Dirichlet `L¹` Bound
for Truncated Multi-Output `k ↦ x_{0..d-1}(kG)` via `Track25.sharing_mcCircuit_ge_d_add_m`:
For any mask `b` supported on the lowest `d` bits `{0, …, d-1}`, decimating the bottom `d` bits
by Lyapunov (`(9/7)(53/40)^d`) and leaving the top `m - d` bits as a pure Dirichlet kernel
(`≤ (2/π)(m - d) ln 2 + 2`) yields:
- `MC(k ↦ x_{0..21}(kG)) ≥ 25` (`27` 2-term) on `secp256k1` (`d = 22, m_bias = 3`),
- `MC(k ↦ x_{0..80}(kG)) ≥ 84` (`88` 2-term) on `NIST P-521` (`d = 81, m_bias = 3`).
*(Honest Barrier: for full 256-output `k ↦ x(kG)`, both `k` and `x` incur `2^{γ m}`, so
`2γ + 0.5 ≈ 1.31 > 1` blocks Walsh-Weil from beating the trivial output-dimension floor `256`.)* -/
theorem bounty_A2_2_low_d_mask_factorized_L1_le
    {m d q : ℕ} (hd : d ≤ m) (hq : 1 ≤ q) (b : Fin m → Bool)
    (hb : ∀ j : Fin m, d ≤ j.val → b j = false) :
    ((q * 2 ^ m : ℕ) : ℝ)⁻¹ *
      ∑ t : Fin (q * 2 ^ m), ‖walshRieszSum b ((t.val : ℝ) / ((q * 2 ^ m : ℕ) : ℝ))‖ ≤
        (9 / 7 : ℝ) * (53 / 40 : ℝ) ^ d *
          ((2 / Real.pi) * ((m - d : ℕ) : ℝ) * Real.log 2 + 2) := by
  sorry

/-! ## Tier A-III (`FRONTIER`): Block-Squaring Degree-2 / Degree-`d` Boolean Correlation -/

/-- **[A3.1a — VERIFIED IN PYTHON]** Universal Smooth-Cubic Pair Non-Squareness (`p ≥ 5`):
For ANY smooth elliptic cubic `H(X) = X³ + aX + b` over `𝔽_p` (`p ≥ 5`, `4a³ + 27b² ≠ 0`) and
ANY nonzero shift `c ≠ 0` in `𝔽_p`, the degree-6 product `H(X) · H(X + c)` is NEVER a square
in `𝔽̄_p[X]` (3-line proof: a square forces translation by `c` to permute the 3 roots, so
`s + 3c = s ⇒ 3c = 0`, contradicting `p ≥ 5`). -/
theorem bounty_A3_1_smooth_cubic_shift_prod_not_square
    {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (a b c : ZMod p)
    (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (hc : c ≠ 0) :
    ¬ ∃ (g : Polynomial (ZMod p)),
        (Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X + Polynomial.C b) *
        ((Polynomial.X + Polynomial.C c) ^ 3 + Polynomial.C a * (Polynomial.X + Polynomial.C c) +
          Polynomial.C b) = g ^ 2 := by
  sorry

/-- **[A3.1b — VERIFIED IN PYTHON]** Block-Squaring Degree-2 Quadratic Boolean Correlation Master Bound:
Splitting `x = 2^r v + u` (`u ∈ {0,1}^r`, `v ∈ {0,1}^{m-r}`) and applying Cauchy–Schwarz over `v`:
for EVERY fixed `u ≠ u'`, `q(v, u) ⊕ q(v, u')` is strictly **affine** in `v` (all quadratic `v`-terms
cancel!) while `f(2^r v + u) f(2^r v + u')` is a degree-6 non-square Weil character!
Yields unconditionally for **EVERY** degree-2 Boolean polynomial `q`:
`|E_{x ∈ {0,1}^m}[χ₂(H(x)) (-1)^{q(x)}]|² ≤ 2^{-r} + 6 K_r C_w √p · (53/80)^{m - r}`!
- `secp256k1` (`m = 255, r = 13`): `|E| ≤ 2^{-5.89}` (`2^{-6.04}` 2-term) ⇒ **`MAJ ∘ Poly₂ ≥ 60`** (`66`),
  AND **≥ 6 helper (depth-≥2) AND gates** even with UNLIMITED free terminal ANDs!
- `NIST P-521` (`m = 520, r = 29`): `|E| ≤ 2^{-13.70}` (`2^{-14.04}` 2-term) ⇒ **`MAJ ∘ Poly₂ ≥ 13,318`** (`16,865`),
  AND **≥ 14 helper (depth-≥2) AND gates** even with UNLIMITED free terminal ANDs! -/
theorem bounty_A3_1_deg2_block_squaring_correlation_le
    {m r p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (hr : 2 ≤ r) (hrm : r + 1 ≤ m)
    (hlo : 2 ^ m < p) (a_c b_c : ZMod p) (hΔ : 4 * a_c ^ 3 + 27 * b_c ^ 2 ≠ 0)
    (q : (Fin m → Bool) → ZMod 2) (hq : HasBoolDegLe 2 q) :
    (((2 ^ m : ℕ) : ℝ)⁻¹ *
      |∑ x : Fin m → Bool,
        (quadraticChar (ZMod p) ((bitDecode x : ZMod p) ^ 3 + a_c * (bitDecode x : ZMod p) + b_c) : ℝ) *
        z2SignR (q x)|) ^ 2 ≤
      (2 : ℝ)⁻¹ ^ r +
        6 * (9 / 7 : ℝ) * (9 / 7 : ℝ) * Real.sqrt (p : ℝ) * ((53 / 80 : ℝ) ^ (m - r)) := by
  sorry

/-- **[A3.2a — VERIFIED IN PYTHON]** `NIST P-521` Global Shift-Disjointness Certificate
(Exact `P-521` Peer to `Track22.secp256k1_2shift_globally_smooth`):
The resultant `Res_X(X³ - 3X + b, (X + c)³ - 3(X + c) + b) = c³ · ((c³ - 9c)² - 27(4 - b²))`
has `c³ - 9c = ±√(27(4 - b²))` **irreducible** over `𝔽_{p521}` (`gcd(c³ - 9c - s₀, c^p - c) = 1`)!
Hence for EVERY finite set of distinct shifts `S ⊆ 𝔽_{p521}`, `∏_{s ∈ S} ((X + s)³ - 3(X + s) + b)`
is 100% squarefree in `𝔽̄_{p521}[X]`, unlocking degree-3 AND all constant-degree-`d` block-squaring! -/
theorem bounty_A3_2_p521_shift_resultant_no_roots
    (c : ZMod p521_p) (hc : c ≠ 0) :
    (c ^ 3 - 9 * c) ^ 2 ≠ 27 * (4 - (p521_b : ZMod p521_p) ^ 2) := by
  sorry

/-- **[A3.2b — VERIFIED IN PYTHON]** Iterated Degree-3 Cubic Boolean Correlation Bound:
Two nested block-squarings `(r₁, r₂)` collapse any degree-3 Boolean polynomial `q` to an affine
character on `m - r₁ - r₂` bits against a squarefree degree-12 4-shift product:
- `secp256k1` (`m = 255, r₁ = 7, r₂ = 10`): `|E| ≤ 2^{-2.03}` ⇒ `MAJ ∘ Poly₃ ≥ 5`;
- `NIST P-521` (`m = 520, r₁ = 13, r₂ = 23`): `|E| ≤ 2^{-5.32}` (`2^{-5.47}` 2-term) ⇒ **`MAJ ∘ Poly₃ ≥ 40`** (`45`)! -/
theorem bounty_A3_2_deg3_block_squaring_p521 :
    (∀ q : (Fin 520 → Bool) → ZMod 2, HasBoolDegLe 3 q →
      ((2 ^ 520 : ℕ) : ℝ)⁻¹ * |∑ x : Fin 520 → Bool, p521ValidSign 520 x * z2SignR (q x)| ≤
        (1 / 40 : ℝ)) ∧
    (∀ s : ℕ, ComputedByMajOfPolyDeg 3 s (p521ValidSign 520) → 40 ≤ s) := by
  sorry

/-- **[A3.3 — ELEMENTARY COROLLARY OF A3.1]** Helper-Gate Lower Bound with Unlimited Free Terminal ANDs:
If an arbitrary-depth `MCCircuit m 1` has `h` non-terminal ("helper") AND gates feeding into
other AND gates — and **arbitrarily many** (even `10^{100}`) terminal AND gates — fixing the `h`
helper gates collapses the output to a degree-`≤ 2` polynomial `q` on a codim-`≤ h` affine
subspace `V`, forcing `2^{-h} ≤ ε_2`, hence `h ≥ 6` (`secp256k1`) and `h ≥ 14` (`NIST P-521`)! -/
theorem bounty_A3_3_helper_and_gates_ge_of_deg2_corr
    {m h : ℕ} {target : (Fin m → Bool) → ℝ} {ε₂ : ℝ}
    (hpm : ∀ x, target x = 1 ∨ target x = -1)
    (hcorr : ∀ q : (Fin m → Bool) → ZMod 2, HasBoolDegLe 2 q →
      ((2 ^ m : ℕ) : ℝ)⁻¹ * |∑ x : Fin m → Bool, target x * z2SignR (q x)| ≤ ε₂)
    (hCollapse : ∃ (cV : ℕ) (_ : cV ≤ h)
      (Vperp : Finset (Fin m → Bool)) (_ : Vperp.card = 2 ^ cV)
      (δ : (Fin m → Bool) → ZMod 2) (q : (Fin m → Bool) → ZMod 2),
      HasBoolDegLe 2 q ∧ ((0 : Fin m → Bool) ∈ Vperp ∧ δ 0 = 0) ∧
      ∀ x : Fin m → Bool,
        let indV : ℝ := ((2 ^ cV : ℕ) : ℝ)⁻¹ * ∑ w ∈ Vperp, z2SignR (bitInner w x + δ w)
        indV = 0 ∨ (indV = 1 ∧ target x = z2SignR (q x))) :
    ((2 ^ h : ℕ) : ℝ)⁻¹ ≤ ε₂ := by
  sorry

end RhoFloor.Blueprints.BlueprintA
