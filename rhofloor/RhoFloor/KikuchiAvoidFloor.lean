module

public import RhoFloor.SyzygyAvoidFloor
public import RhoFloor.SumOfSquaresFloor
public import RhoFloor.RangeAvoidanceDeepFloor
public import RhoFloor.CellProbeHybridFloor

/-!
# Spectral Kikuchi Refutation (`KikuchiAvoidCert`), Trace-Method Derandomization, Strict Real-vs-`𝔽₂` Separation on `Goldreich4`, and the Demi-Bits `Avoid` Barrier

This module formalizes **Wave 23 Lane B** — breaking Smuggler #4's static `𝔽₂` syzygy wall
(`RhoFloor/SyzygyAvoidFloor.lean`) via real spectral Kikuchi matrices and `ℝ`-SoS while proving
the honest cryptographic frontier via Rudich's demi-bits and Pajor's lemma (matching Sketch 15,
`sketches/15-kikuchi-dimmer-avoid.md`, and `sketches/kikuchi-avoid-results.md`):

1. **Section 1 — Real `±1` Sign-Formulation, Spectral Kikuchi Certificates (`SpectralAvoidCert`,
   `KikuchiMatrixCert`, `KikuchiAvoidCert`), `ℝ`-SoS Compilation, and `RangeAvoidanceDeepFloor` /
   `CellProbeHybridFloor` Bridges:**
   * Defines exact `±1` spin characters `f2Sign`, `walshSign`, and exact `QuadPrinter` / `LocalPrinter`
     agreement scores `quadAgreementScore`, `localAgreementScore`, proving `walshSign_mul`
     (`χ_S(x) · χ_T(x) = χ_{S ∆ T}(x)`), the exact single-`AND` `Goldreich4` real Fourier expansion
     `goldreich4_pin_sign_expansion`, and `avoids_of_quadAgreementScore_lt`.
   * Defines `SpectralAvoidCert G y`, `KikuchiMatrixCert G y ℓ`, `PureKikuchiMatrixCert G y ℓ`,
     `KikuchiAvoidCert G y`, and `RealSoSAvoidCert G y d`, with direct Gram (`Bᵀ B`), Gram +
     diagonally-dominant (`Bᵀ B + E`), and operator-norm (`ForsterSignRankFloor.HasOpNormLe`) PSD
     constructors, plus exact compilation into `SumOfSquaresFloor.SoSRefutation` via multilinear
     Walsh orthogonality (`kikuchiMatrixCert_to_realSoS`, `realSoSAvoidCert_to_sosRefutation`).
   * Proves `kikuchiCert_sound` and wires it directly into:
     - `RangeAvoidanceDeepFloor` (`kikuchiCert_truthTableGen_circuit_floor`,
       `kikuchiCert_refutes_dWPHP_and_non_natural`, `kikuchiCert_rigidityGen_yields_rigid_matrix`,
       `kikuchiCert_ramseyGen_yields_ramsey`), and
     - `CellProbeHybridFloor` (`LocalSpectralAvoidCert`, `localSpectralAvoidCert_refutes_cellProbe_table`,
       `kikuchiCert_refutes_cellProbe_table` — the Korten–Pitassi–Impagliazzo `NC⁰ Avoid → Cell-Probe`
       bridge!).

2. **Section 2 — Derandomized Sign-Selection (`Avoid` Target Construction via Expected Schatten-`2p`
   Trace Minimization):**
   * Defines `KikuchiPinFamily G` (`K(G, y) = ∑ i, (-1)^{y_i} • A_i`), Schatten-`2p` trace potential
     `schattenTrace M p := Matrix.trace (M ^ (2 * p))`, and proves `opNorm_lt_of_schattenTrace_lt`
     from Mathlib's real spectral theorem (`Matrix.IsHermitian.spectral_theorem`).
   * Constructs the **deterministic bit-by-bit conditional-expectation algorithm** `derandTarget` /
     `derandKikuchiTarget F p`, proves exact conditional-expectation monotonicity
     `derandTarget_le_exp`, and proves the headline **Conditional-Expectation / Trace-Method
     Derandomization Theorems** `exists_target_spectral_avoid_of_trace_bound` and
     `exists_target_spectral_avoid_of_scaled_trace_bound` (formalizing the exact derandomization
     core of Korten–Pitassi–Impagliazzo FOCS '25 and Guruswami–Lyu–Yuan '25), together with a
     concrete non-vacuous instantiation `derandKikuchiTarget_nonvacuous_example`.

3. **Section 3 — Concrete Strict Separation: Level-2 Spectral / Degree-4 (`d = 2`) `ℝ`-SoS Refutation Strictly Beats
   `𝔽₂` `BeamNull` (`D = 2`) & `SyzygyDeg3` (`D = 3`)!**
   * Exhibits an explicit, 100% kernel-checked level-`2` (`22 × 22`) symmetric integer Kikuchi
     matrix `sepKInt` (entries in `[-10, 10]`) and upper-triangular integer Cholesky factor `sepRInt`
     (entries in `[-33, 59]`) with strictly diagonally dominant integer residual `sepEInt`
     (margin `≥ +20` on every row), certifying `λ_max(K) ≤ 27 / 4 = 6.75 < 7` on the EXACT
     stretching 1-resilient `Goldreich4` instance `SyzygyAvoidFloor.sepDeg4Goldreich4` (`m = 6, N = 7`)
     at `sepDeg4Target` — where `SyzygyAvoidFloor` ALREADY proved BOTH `D = 2` (`BeamNull`) and
     `D = 3` (`SyzygyDeg3`) `𝔽₂` syzygies `IsEmpty`!
   * Proves `spectral_avoid_strictly_separates_from_f2_syzygy`, certifying `KikuchiMatrixCert _ _ 2`,
     `KikuchiAvoidCert`, `RealSoSAvoidCert _ _ 2`, and `SumOfSquaresFloor.SoSRefutation _ 2`.

4. **Section 4 — Ren–Wang–Zhong (ITCS '26) Demi-Bits → `Avoid` Hardness Barrier:**
   * Formalizes Rudich's nondeterministic demi-distinguishers (`NondetAccepts`, `IsDemiDistinguisher`,
     `IsCoNPDemiDistinguisher`, and their exact equivalence) and Demi-Bits Generators
     (`IsDemiBitsGen G S_V w_V εNum εDen`), proving the immediate proof-complexity generator barrier
     `demiBits_blocks_dense_np_avoid_certifier`.
   * Proves **Pajor's Lemma (`pajor_lemma`)** from scratch (`B.card ≤ |{S | Shatters B S}|`) and
     exact half-cube binomial symmetry (`sum_choose_le_two_pow_sub_one`).
   * Formalizes `SearchNPProjAvoidSolver` (and deterministic `DetProjAvoidSolver`) on coordinate
     projections `G|_S` (which preserve `QuadPrinter` degree `≤ 2` and `NC⁰_k` locality `≤ k`
     identically!) and proves **`demiBits_blocks_searchNP_avoid`**,
     `demiBits_blocks_searchNP_avoid_general`, `quadPrinter_demiBits_blocks_searchNP_avoid`, and the
     unified frontier summary `smuggler4_spectral_vs_demibits_frontier`.
-/

@[expose] public section

set_option exponentiation.threshold 512

namespace RhoFloor.KikuchiAvoidFloor

open Cslib.Circuits
open RhoFloor.CircuitDefs
open RhoFloor.RandomSelfRedCircuit
open RhoFloor.NaturalProofs
open RhoFloor.RangeAvoidance
open RhoFloor.RangeAvoidanceDeepFloor
open RhoFloor.BeamAvoidFloor
open RhoFloor.AvoidPercolationFloor
open RhoFloor.SyzygyAvoidFloor
open RhoFloor.SumOfSquaresFloor
open RhoFloor.ForsterSignRankFloor
open RhoFloor.CellProbeHybridFloor
open RhoFloor.ResolutionProofFloor
open scoped BigOperators Matrix symmDiff

private local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ## Section 1 — Real `±1` Sign-Formulation & Spectral Kikuchi Refutation Certificates -/

/-! ### 1A. Real `±1` Characters, Walsh Multiplication `χ_S · χ_T = χ_{S ∆ T}`, & Agreement Score -/

/-- Exact `±1` sign character of `ZMod 2`: `0 ↦ +1`, `1 ↦ -1`. -/
def f2Sign (b : ZMod 2) : ℝ :=
  if b = 0 then 1 else -1

@[simp] theorem f2Sign_zero : f2Sign 0 = 1 := by simp [f2Sign]

@[simp] theorem f2Sign_one : f2Sign 1 = -1 := by
  have h : (1 : ZMod 2) ≠ 0 := by decide
  simp [f2Sign, h]

theorem f2Sign_eq_chargeSign (b : ZMod 2) : f2Sign b = chargeSign b := by
  rcases f2_eq_zero_or_one b with rfl | rfl <;> simp

theorem f2Sign_eq_one_or_neg_one (b : ZMod 2) : f2Sign b = 1 ∨ f2Sign b = -1 := by
  rcases f2_eq_zero_or_one b with rfl | rfl <;> simp

@[simp] theorem f2Sign_sq (b : ZMod 2) : f2Sign b ^ 2 = 1 := by
  rcases f2_eq_zero_or_one b with rfl | rfl <;> norm_num

@[simp] theorem f2Sign_mul_self (b : ZMod 2) : f2Sign b * f2Sign b = 1 := by
  rcases f2_eq_zero_or_one b with rfl | rfl <;> norm_num

theorem f2Sign_add (a b : ZMod 2) : f2Sign (a + b) = f2Sign a * f2Sign b := by
  rcases f2_eq_zero_or_one a with rfl | rfl <;>
    rcases f2_eq_zero_or_one b with rfl | rfl <;>
    simp [show (1 : ZMod 2) + 1 = 0 by decide]

theorem f2Sign_le_one (b : ZMod 2) : f2Sign b ≤ 1 := by
  rcases f2_eq_zero_or_one b with rfl | rfl <;> norm_num

theorem f2Sign_eq_one_iff (b : ZMod 2) : f2Sign b = 1 ↔ b = 0 := by
  rcases f2_eq_zero_or_one b with rfl | rfl <;> norm_num

theorem f2Sign_add_eq_one_iff (a b : ZMod 2) : f2Sign (a + b) = 1 ↔ a = b := by
  rw [f2Sign_eq_one_iff, f2_add_eq_zero_iff]

theorem sum_f2Sign_univ : (∑ b : ZMod 2, f2Sign b) = 0 := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
  norm_num

/-- Exact Fourier identity for a single `AND` gate in `±1` spin coordinates:
`(-1)^{u · v} = (1 + (-1)^u + (-1)^v - (-1)^u (-1)^v) / 2`. -/
theorem f2Sign_and (u v : ZMod 2) :
    f2Sign (u * v) = (1 + f2Sign u + f2Sign v - f2Sign u * f2Sign v) / 2 := by
  rcases f2_eq_zero_or_one u with rfl | rfl <;>
    rcases f2_eq_zero_or_one v with rfl | rfl <;> norm_num

/-- Real Walsh-Fourier character `χ_S(x) = ∏ j ∈ S, (-1)^{x_j} ∈ {-1, +1}`. -/
def walshSign {m : ℕ} (S : Finset (Fin m)) (x : Fin m → ZMod 2) : ℝ :=
  ∏ j ∈ S, f2Sign (x j)

@[simp] theorem walshSign_empty {m : ℕ} (x : Fin m → ZMod 2) : walshSign ∅ x = 1 := by
  simp [walshSign]

@[simp] theorem walshSign_singleton {m : ℕ} (a : Fin m) (x : Fin m → ZMod 2) :
    walshSign {a} x = f2Sign (x a) := by
  simp [walshSign]

theorem walshSign_eq_f2Sign_sum {m : ℕ} (S : Finset (Fin m)) (x : Fin m → ZMod 2) :
    walshSign S x = f2Sign (∑ j ∈ S, x j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [walshSign, Finset.prod_insert ha, Finset.sum_insert ha, f2Sign_add]
      exact congrArg (f2Sign (x a) * ·) ih

@[simp] theorem walshSign_sq {m : ℕ} (S : Finset (Fin m)) (x : Fin m → ZMod 2) :
    walshSign S x ^ 2 = 1 := by
  rw [walshSign_eq_f2Sign_sum, f2Sign_sq]

@[simp] theorem walshSign_mul_self {m : ℕ} (S : Finset (Fin m)) (x : Fin m → ZMod 2) :
    walshSign S x * walshSign S x = 1 := by
  rw [walshSign_eq_f2Sign_sum, f2Sign_mul_self]

/-- **Core Kikuchi Character Identity (`walshSign_mul`):**
`χ_S(x) · χ_T(x) = χ_{S ∆ T}(x)` for all subsets `S, T ⊆ Fin m` and every Boolean input `x`. -/
theorem walshSign_mul {m : ℕ} (S T : Finset (Fin m)) (x : Fin m → ZMod 2) :
    walshSign S x * walshSign T x = walshSign (S ∆ T) x := by
  classical
  rw [walshSign_eq_f2Sign_sum, walshSign_eq_f2Sign_sum, walshSign_eq_f2Sign_sum, ← f2Sign_add]
  congr 1
  have unfold_sum (U : Finset (Fin m)) :
      ∑ j ∈ U, x j = ∑ j : Fin m, if j ∈ U then x j else 0 := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [unfold_sum S, unfold_sum T, unfold_sum (S ∆ T), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hs : j ∈ S <;> by_cases ht : j ∈ T <;>
    simp [Finset.mem_symmDiff, hs, ht, f2_add_self]

/-- **Exact `Goldreich4` Pin Fourier Expansion (`goldreich4_pin_sign_expansion`):**
Every 1-resilient `Goldreich4` gate `c + x_{a₁} + x_{a₂} + x_b x_c` (on 4 distinct wires) expands
into exactly 4 Walsh characters of degrees `2, 3, 3, 4` with coefficients `± 1 / 2`. -/
theorem goldreich4_pin_sign_expansion {m : ℕ} (cBit : ZMod 2) (a₁ a₂ b c : Fin m)
    (h12 : a₁ ≠ a₂) (h1b : a₁ ≠ b) (h1c : a₁ ≠ c) (h2b : a₂ ≠ b) (h2c : a₂ ≠ c) (hbc : b ≠ c)
    (x : Fin m → ZMod 2) :
    f2Sign (cBit + x a₁ + x a₂ + x b * x c) =
      (f2Sign cBit / 2) *
        (walshSign ({a₁, a₂} : Finset (Fin m)) x +
         walshSign ({a₁, a₂, b} : Finset (Fin m)) x +
         walshSign ({a₁, a₂, c} : Finset (Fin m)) x -
         walshSign ({a₁, a₂, b, c} : Finset (Fin m)) x) := by
  have hw2 : walshSign ({a₁, a₂} : Finset (Fin m)) x = f2Sign (x a₁) * f2Sign (x a₂) := by
    simp [walshSign, Finset.prod_pair h12]
  have hw3b : walshSign ({a₁, a₂, b} : Finset (Fin m)) x =
      f2Sign (x a₁) * f2Sign (x a₂) * f2Sign (x b) := by
    unfold walshSign
    rw [Finset.prod_insert (by simp [h12, h1b]), Finset.prod_pair h2b]
    ring
  have hw3c : walshSign ({a₁, a₂, c} : Finset (Fin m)) x =
      f2Sign (x a₁) * f2Sign (x a₂) * f2Sign (x c) := by
    unfold walshSign
    rw [Finset.prod_insert (by simp [h12, h1c]), Finset.prod_pair h2c]
    ring
  have hw4 : walshSign ({a₁, a₂, b, c} : Finset (Fin m)) x =
      f2Sign (x a₁) * f2Sign (x a₂) * f2Sign (x b) * f2Sign (x c) := by
    unfold walshSign
    rw [Finset.prod_insert (by simp [h12, h1b, h1c]),
        Finset.prod_insert (by simp [h2b, h2c]), Finset.prod_pair hbc]
    ring
  rw [hw2, hw3b, hw3c, hw4, f2Sign_add, f2Sign_add, f2Sign_add, f2Sign_and]
  ring

/-- Real `±1` agreement score of `G : QuadPrinter m N` against target `y` at input `x`:
`∑_{i < N} (-1)^{G_i(x) + y_i}`. Equals `N` iff `G(x) = y`, and is `≤ N - 2` whenever `G(x) ≠ y`. -/
def quadAgreementScore {m N : ℕ} (G : QuadPrinter m N) (y : Fin N → ZMod 2)
    (x : Fin m → ZMod 2) : ℝ :=
  ∑ i : Fin N, f2Sign (G.eval x i + y i)

theorem quadAgreementScore_eq_card_of_eval_eq {m N : ℕ} (G : QuadPrinter m N)
    (y : Fin N → ZMod 2) (x : Fin m → ZMod 2) (hx : G.eval x = y) :
    quadAgreementScore G y x = (N : ℝ) := by
  unfold quadAgreementScore
  have h1 : ∀ i : Fin N, f2Sign (G.eval x i + y i) = 1 := fun i => by
    rw [hx, f2_add_self, f2Sign_zero]
  simp [h1]

/-- **Sign-Score Soundness (`avoids_of_quadAgreementScore_lt`):**
If `∑_{i < N} (-1)^{G_i(x) + y_i} < N` for every input `x : Fin m → ZMod 2`, then `G.Avoids y`. -/
theorem avoids_of_quadAgreementScore_lt {m N : ℕ} (G : QuadPrinter m N) (y : Fin N → ZMod 2)
    (hlt : ∀ x : Fin m → ZMod 2, quadAgreementScore G y x < (N : ℝ)) :
    G.Avoids y := by
  intro x hx
  have h1 := quadAgreementScore_eq_card_of_eval_eq G y x hx
  have h2 := hlt x
  linarith

/-- Real `±1` agreement score of a general `NC⁰_k` `LocalPrinter m N k` against `y : Bits N`. -/
def localAgreementScore {m N k : ℕ} (G : LocalPrinter m N k) (y : Bits N) (x : Bits m) : ℝ :=
  ∑ i : Fin N, if G.eval x i = y i then (1 : ℝ) else -1

theorem localAgreementScore_eq_card_of_eval_eq {m N k : ℕ} (G : LocalPrinter m N k)
    (y : Bits N) (x : Bits m) (hx : G.eval x = y) :
    localAgreementScore G y x = (N : ℝ) := by
  unfold localAgreementScore
  simp [hx]

theorem localAvoids_of_agreementScore_lt {m N k : ℕ} (G : LocalPrinter m N k) (y : Bits N)
    (hlt : ∀ x : Bits m, localAgreementScore G y x < (N : ℝ)) :
    G.Avoids y := by
  intro x hx
  have h1 := localAgreementScore_eq_card_of_eval_eq G y x hx
  have h2 := hlt x
  linarith

/-! ### 1B. Spectral Kikuchi & Positive-Definite Refutation Certificates -/

/-- All subsets of `Fin m` of cardinality at most `ℓ` (mixed-parity Kikuchi basis `I_{≤ ℓ}`). -/
def subsetsLe (m ℓ : ℕ) : Finset (Finset (Fin m)) :=
  Finset.univ.filter fun S => S.card ≤ ℓ

/-- All subsets of `Fin m` of exact cardinality `ℓ` (pure level-`ℓ` Kikuchi basis `I_ℓ`). -/
def subsetsEq (m ℓ : ℕ) : Finset (Finset (Fin m)) :=
  Finset.powersetCard ℓ (Finset.univ : Finset (Fin m))

theorem empty_mem_subsetsLe (m ℓ : ℕ) : (∅ : Finset (Fin m)) ∈ subsetsLe m ℓ := by
  simp [subsetsLe]

theorem subsetsLe_nonempty (m ℓ : ℕ) : (subsetsLe m ℓ).Nonempty :=
  ⟨∅, empty_mem_subsetsLe m ℓ⟩

theorem subsetsEq_nonempty {m ℓ : ℕ} (h : ℓ ≤ m) : (subsetsEq m ℓ).Nonempty := by
  have hcard : 0 < (subsetsEq m ℓ).card := by
    rw [subsetsEq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_pos h
  exact Finset.card_pos.mp hcard

/-- Lifted character vector `v(x)_S = χ_S(x) ∈ {-1, +1}` indexed by `S ∈ I`. -/
def liftVec {m : ℕ} (I : Finset (Finset (Fin m))) (x : Fin m → ZMod 2) : I → ℝ :=
  fun S => walshSign S.1 x

theorem sum_sq_liftVec {m : ℕ} (I : Finset (Finset (Fin m))) (x : Fin m → ZMod 2) :
    (∑ S : I, (liftVec I x S) ^ 2) = (I.card : ℝ) := by
  simp [liftVec]

/-- Quadratic form `v^T M v = ∑ a, ∑ b, v a * M a b * v b`. -/
def quadForm {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (v : ι → ℝ) : ℝ :=
  ∑ a : ι, ∑ b : ι, v a * M a b * v b

theorem quadForm_eq_dot_mulVec {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (v : ι → ℝ) :
    quadForm M v = v ⬝ᵥ (M *ᵥ v) := by
  unfold quadForm
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

theorem quadForm_sub {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ) (v : ι → ℝ) :
    quadForm (A - B) v = quadForm A v - quadForm B v := by
  unfold quadForm
  simp only [Matrix.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]

theorem quadForm_add {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ) (v : ι → ℝ) :
    quadForm (A + B) v = quadForm A v + quadForm B v := by
  unfold quadForm
  simp only [Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

theorem quadForm_smul {ι : Type*} [Fintype ι] (c : ℝ) (A : Matrix ι ι ℝ) (v : ι → ℝ) :
    quadForm (c • A) v = c * quadForm A v := by
  unfold quadForm
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

theorem quadForm_one {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℝ) :
    quadForm (1 : Matrix ι ι ℝ) v = ∑ a : ι, v a ^ 2 := by
  unfold quadForm
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a]
  · simp [sq]
  · intro b _ hne
    simp [hne.symm]
  · intro h; exact (h (Finset.mem_univ a)).elim

/-- **PSD from Gram Factorization (`quadForm_transpose_mul_self_nonneg`):**
Every Gram matrix `Bᵀ * B` satisfies `v^T (Bᵀ B) v = ∑ k, (B v)_k^2 ≥ 0`. -/
theorem quadForm_transpose_mul_self_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ]
    (B : Matrix κ ι ℝ) (v : ι → ℝ) :
    0 ≤ quadForm (Bᵀ * B) v := by
  have heq : quadForm (Bᵀ * B) v = ∑ k : κ, (∑ a : ι, B k a * v a) ^ 2 := by
    unfold quadForm
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
    trans (∑ a : ι, ∑ k : κ, ∑ b : ι, v a * (B k a * B k b) * v b)
    · refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
  rw [heq]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- **PSD from Symmetric Diagonal Dominance (`quadForm_nonneg_of_symm_diagDom`):**
Every real symmetric diagonally dominant matrix `E` (`∀ i, ∑ j ≠ i, |E i j| ≤ E i i`) is PSD:
`v^T E v ≥ 0` for all `v : ι → ℝ`. -/
theorem quadForm_nonneg_of_symm_diagDom {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : Matrix ι ι ℝ) (hSymm : E.IsSymm)
    (hDD : ∀ i : ι, (∑ j : ι, if j = i then (0 : ℝ) else |E i j|) ≤ E i i)
    (v : ι → ℝ) :
    0 ≤ quadForm E v := by
  have hsplit : quadForm E v =
      (∑ i : ι, E i i * v i ^ 2) +
      (∑ i : ι, ∑ j : ι, if j = i then (0 : ℝ) else v i * E i j * v j) := by
    unfold quadForm
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hdiag : (∑ j : ι, if j = i then v i * E i j * v j else 0) = E i i * v i ^ 2 := by
      rw [Finset.sum_ite_eq']
      simp [sq]; ring
    rw [← hdiag, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
  have hoff : -(∑ i : ι, (∑ j : ι, if j = i then (0 : ℝ) else |E i j|) * v i ^ 2) ≤
      ∑ i : ι, ∑ j : ι, if j = i then (0 : ℝ) else v i * E i j * v j := by
    have hbound : ∑ i : ι, ∑ j : ι, (if j = i then (0 : ℝ) else |E i j| * ((v i ^ 2 + v j ^ 2) / 2)) =
        ∑ i : ι, (∑ j : ι, if j = i then (0 : ℝ) else |E i j|) * v i ^ 2 := by
      have hsep : ∀ i j : ι,
          (if j = i then (0 : ℝ) else |E i j| * ((v i ^ 2 + v j ^ 2) / 2)) =
          (if j = i then (0 : ℝ) else |E i j| * v i ^ 2 / 2) +
          (if j = i then (0 : ℝ) else |E i j| * v j ^ 2 / 2) := fun i j => by
        split_ifs <;> ring
      simp_rw [hsep, Finset.sum_add_distrib]
      have hsym : (∑ i : ι, ∑ j : ι, if j = i then (0 : ℝ) else |E i j| * v j ^ 2 / 2) =
          ∑ i : ι, ∑ j : ι, if j = i then (0 : ℝ) else |E i j| * v i ^ 2 / 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hEij : E j i = E i j := congrFun (congrFun hSymm i) j
        by_cases hji : i = j
        · subst hji; simp
        · have hij : j ≠ i := Ne.symm hji
          simp [hji, hij, hEij]
      rw [hsym, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    rw [← hbound, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs
    · simp
    · have h2 : 0 ≤ (|v i| - |v j|) ^ 2 := sq_nonneg _
      have hab : |v i| * |v j| ≤ (v i ^ 2 + v j ^ 2) / 2 := by
        have hsqi : |v i| ^ 2 = v i ^ 2 := sq_abs (v i)
        have hsqj : |v j| ^ 2 = v j ^ 2 := sq_abs (v j)
        nlinarith
      have hmul := mul_le_mul_of_nonneg_left hab (abs_nonneg (E i j))
      have hprod : -(v i * E i j * v j) ≤ |E i j| * (|v i| * |v j|) := by
        calc -(v i * E i j * v j)
            ≤ |v i * E i j * v j| := neg_le_abs _
          _ = |E i j| * (|v i| * |v j|) := by
              rw [abs_mul, abs_mul]; ring
      linarith
  have hdiag_le : ∑ i : ι, (∑ j : ι, if j = i then (0 : ℝ) else |E i j|) * v i ^ 2 ≤
      ∑ i : ι, E i i * v i ^ 2 :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hDD i) (sq_nonneg (v i))
  linarith

/-- **PSD from Spectral Operator-Norm Bound (`quadForm_le_of_hasOpNormLe`):**
If `HasOpNormLe K B` (from `ForsterSignRankFloor`), then `v^T K v ≤ B * ‖v‖₂^2`, i.e.,
`0 ≤ quadForm (B • 1 - K) v` for EVERY vector `v`! -/
theorem quadForm_le_of_hasOpNormLe {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℝ) (B : ℝ) (hOp : HasOpNormLe K B) (v : ι → ℝ) :
    0 ≤ quadForm (B • (1 : Matrix ι ι ℝ) - K) v := by
  rw [quadForm_sub, quadForm_smul, quadForm_one, sub_nonneg]
  have hcs : (quadForm K v) ^ 2 ≤ (∑ a : ι, v a ^ 2) * (∑ a : ι, (∑ b : ι, K a b * v b) ^ 2) := by
    have hq : quadForm K v = ∑ a : ι, v a * (∑ b : ι, K a b * v b) := by
      unfold quadForm
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [hq]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v (fun a => ∑ b : ι, K a b * v b)
  have hnorm := hOp.2 v
  have hsq : (quadForm K v) ^ 2 ≤ (B * ∑ a : ι, v a ^ 2) ^ 2 := by
    calc (quadForm K v) ^ 2
        ≤ (∑ a : ι, v a ^ 2) * (∑ a : ι, (∑ b : ι, K a b * v b) ^ 2) := hcs
      _ ≤ (∑ a : ι, v a ^ 2) * (B ^ 2 * ∑ a : ι, v a ^ 2) :=
          mul_le_mul_of_nonneg_left hnorm (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = (B * ∑ a : ι, v a ^ 2) ^ 2 := by ring
  have hBnonneg : 0 ≤ B * ∑ a : ι, v a ^ 2 :=
    mul_nonneg hOp.1 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  nlinarith [sq_abs (quadForm K v), le_abs_self (quadForm K v)]

/-- **Spectral Refutation Certificate (`SpectralAvoidCert G y`):**
A real symmetric matrix `K` indexed by a nonempty character family `I ⊆ 𝒫(Fin m)` lifting
`x ↦ χ_S(x) ∈ {±1}`, representing `v(x)^T K v(x) = |I| · ∑_i (-1)^{G_i(x) + y_i}`, together with
an explicit spectral upper bound `λ < N` witnessed by `v^T (λ I - K) v ≥ 0`. -/
structure SpectralAvoidCert {m N : ℕ} (G : QuadPrinter m N) (y : Fin N → ZMod 2) where
  I : Finset (Finset (Fin m))
  hNonempty : I.Nonempty
  K : Matrix I I ℝ
  hSymm : K.IsSymm
  lam : ℝ
  hRep : ∀ x : Fin m → ZMod 2, quadForm K (liftVec I x) = (I.card : ℝ) * quadAgreementScore G y x
  hPSD : ∀ v : I → ℝ, 0 ≤ quadForm (lam • (1 : Matrix I I ℝ) - K) v
  hBound : lam < (N : ℝ)

/-- Construct a `SpectralAvoidCert` directly from an explicit PSD Gram factorization
`lam • 1 - K = Bᵀ * B`. -/
def SpectralAvoidCert.ofGram {m N r : ℕ} {G : QuadPrinter m N} {y : Fin N → ZMod 2}
    (I : Finset (Finset (Fin m))) (hNonempty : I.Nonempty)
    (K : Matrix I I ℝ) (hSymm : K.IsSymm) (lam : ℝ)
    (hRep : ∀ x : Fin m → ZMod 2, quadForm K (liftVec I x) = (I.card : ℝ) * quadAgreementScore G y x)
    (B : Matrix (Fin r) I ℝ) (hGram : lam • (1 : Matrix I I ℝ) - K = Bᵀ * B)
    (hBound : lam < (N : ℝ)) : SpectralAvoidCert G y where
  I := I
  hNonempty := hNonempty
  K := K
  hSymm := hSymm
  lam := lam
  hRep := hRep
  hPSD := fun v => by rw [hGram]; exact quadForm_transpose_mul_self_nonneg B v
  hBound := hBound

/-- Construct a `SpectralAvoidCert` directly from an explicit Gram + symmetric diagonally-dominant
residual decomposition `c • (lam • 1 - K) = Bᵀ * B + E` (`0 < c`). -/
def SpectralAvoidCert.ofGramPlusDiagDom {m N r : ℕ} {G : QuadPrinter m N} {y : Fin N → ZMod 2}
    (I : Finset (Finset (Fin m))) (hNonempty : I.Nonempty)
    (K : Matrix I I ℝ) (hSymm : K.IsSymm) (lam c : ℝ) (hc : 0 < c)
    (hRep : ∀ x : Fin m → ZMod 2, quadForm K (liftVec I x) = (I.card : ℝ) * quadAgreementScore G y x)
    (B : Matrix (Fin r) I ℝ) (E : Matrix I I ℝ)
    (hESymm : E.IsSymm)
    (hEDD : ∀ i : I, (∑ j : I, if j = i then (0 : ℝ) else |E i j|) ≤ E i i)
    (hDecomp : c • (lam • (1 : Matrix I I ℝ) - K) = Bᵀ * B + E)
    (hBound : lam < (N : ℝ)) : SpectralAvoidCert G y where
  I := I
  hNonempty := hNonempty
  K := K
  hSymm := hSymm
  lam := lam
  hRep := hRep
  hPSD := fun v => by
    have h0 : 0 ≤ c * quadForm (lam • (1 : Matrix I I ℝ) - K) v := by
      rw [← quadForm_smul, hDecomp, quadForm_add]
      exact add_nonneg (quadForm_transpose_mul_self_nonneg B v)
        (quadForm_nonneg_of_symm_diagDom E hESymm hEDD v)
    exact nonneg_of_mul_nonneg_right h0 hc
  hBound := hBound

/-- Construct a `SpectralAvoidCert` directly from `ForsterSignRankFloor.HasOpNormLe K lam`. -/
def SpectralAvoidCert.ofOpNorm {m N : ℕ} {G : QuadPrinter m N} {y : Fin N → ZMod 2}
    (I : Finset (Finset (Fin m))) (hNonempty : I.Nonempty)
    (K : Matrix I I ℝ) (hSymm : K.IsSymm) (lam : ℝ)
    (hRep : ∀ x : Fin m → ZMod 2, quadForm K (liftVec I x) = (I.card : ℝ) * quadAgreementScore G y x)
    (hOp : HasOpNormLe K lam) (hBound : lam < (N : ℝ)) : SpectralAvoidCert G y where
  I := I
  hNonempty := hNonempty
  K := K
  hSymm := hSymm
  lam := lam
  hRep := hRep
  hPSD := quadForm_le_of_hasOpNormLe K lam hOp
  hBound := hBound

/-- **Soundness of `SpectralAvoidCert` (`spectralAvoidCert_sound`):**
Every spectral certificate proves `quadAgreementScore G y x ≤ lam < N` for ALL `2 ^ m` inputs `x`,
and hence unconditionally certifies `G.Avoids y`! -/
theorem spectralAvoidCert_score_le {m N : ℕ} {G : QuadPrinter m N} {y : Fin N → ZMod 2}
    (cert : SpectralAvoidCert G y) (x : Fin m → ZMod 2) :
    quadAgreementScore G y x ≤ cert.lam := by
  have hpsd := cert.hPSD (liftVec cert.I x)
  rw [quadForm_sub, quadForm_smul, quadForm_one, sum_sq_liftVec, cert.hRep x] at hpsd
  have hpos : (0 : ℝ) < (cert.I.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr cert.hNonempty)
  have hmul : (cert.I.card : ℝ) * quadAgreementScore G y x ≤ (cert.I.card : ℝ) * cert.lam := by
    linarith
  exact le_of_mul_le_mul_left hmul hpos

theorem spectralAvoidCert_sound {m N : ℕ} {G : QuadPrinter m N} {y : Fin N → ZMod 2}
    (cert : SpectralAvoidCert G y) : G.Avoids y :=
  avoids_of_quadAgreementScore_lt G y fun x =>
    lt_of_le_of_lt (spectralAvoidCert_score_le cert x) cert.hBound

/-- **Level-`ℓ` Kikuchi Matrix Refutation Certificate (`KikuchiMatrixCert G y ℓ`):**
A `SpectralAvoidCert G y` whose character basis `I` lies strictly inside `subsetsLe m ℓ`
(covering BOTH pure `ℓ`-subsets `subsetsEq m ℓ` and mixed-parity Kikuchi `I_{ℓ-1, ℓ}` / `I_{≤ ℓ}`). -/
structure KikuchiMatrixCert {m N : ℕ} (G : QuadPrinter m N) (y : Fin N → ZMod 2) (ℓ : ℕ)
    extends SpectralAvoidCert G y where
  hLevel : ∀ S ∈ I, S.card ≤ ℓ

/-- Pure level-`ℓ` Kikuchi certificate indexed specifically on `I = subsetsEq m ℓ` (`C(m, ℓ)`). -/
structure PureKikuchiMatrixCert {m N : ℕ} (G : QuadPrinter m N) (y : Fin N → ZMod 2) (ℓ : ℕ)
    extends SpectralAvoidCert G y where
  hPure : I = subsetsEq m ℓ

/-- Embed any pure level-`ℓ` Kikuchi certificate into `KikuchiMatrixCert G y ℓ`. -/
def PureKikuchiMatrixCert.toKikuchiMatrixCert {m N ℓ : ℕ} {G : QuadPrinter m N}
    {y : Fin N → ZMod 2} (cert : PureKikuchiMatrixCert G y ℓ) : KikuchiMatrixCert G y ℓ where
  toSpectralAvoidCert := cert.toSpectralAvoidCert
  hLevel := fun S hS => by
    rw [cert.hPure, subsetsEq, Finset.mem_powersetCard] at hS
    exact le_of_eq hS.2

/-- Monotonicity of `KikuchiMatrixCert` in level `ℓ`. -/
def KikuchiMatrixCert.mono {m N ℓ₁ ℓ₂ : ℕ} {G : QuadPrinter m N} {y : Fin N → ZMod 2}
    (cert : KikuchiMatrixCert G y ℓ₁) (h : ℓ₁ ≤ ℓ₂) : KikuchiMatrixCert G y ℓ₂ where
  toSpectralAvoidCert := cert.toSpectralAvoidCert
  hLevel := fun S hS => le_trans (cert.hLevel S hS) h

/-- **Unified Spectral Kikuchi Avoidance Certificate (`KikuchiAvoidCert G y`):**
Packages a level `ℓ` together with a `KikuchiMatrixCert G y ℓ`. -/
structure KikuchiAvoidCert {m N : ℕ} (G : QuadPrinter m N) (y : Fin N → ZMod 2) where
  level : ℕ
  cert : KikuchiMatrixCert G y level

theorem kikuchiMatrixCert_sound {m N ℓ : ℕ} {G : QuadPrinter m N} {y : Fin N → ZMod 2}
    (cert : KikuchiMatrixCert G y ℓ) : G.Avoids y :=
  spectralAvoidCert_sound cert.toSpectralAvoidCert

/-- **Soundness of `KikuchiAvoidCert` (`kikuchiCert_sound`):**
Every verified spectral Kikuchi certificate certifies `G.Avoids y` across all `2 ^ m` inputs. -/
theorem kikuchiCert_sound {m N : ℕ} {G : QuadPrinter m N} {y : Fin N → ZMod 2}
    (cert : KikuchiAvoidCert G y) : G.Avoids y :=
  kikuchiMatrixCert_sound cert.cert

/-! ### 1C. Degree-`2d` `ℝ`-SoS Certificates & Exact Compilation into `SumOfSquaresFloor.SoSRefutation` -/

/-- Explicit degree-`2d` real Sum-of-Squares certificate refuting `G(x) = y`:
`lam - quadAgreementScore G y x = ∑ k : Fin r, (∑ S ∈ subsetsLe m d, coeff k S * χ_S(x))^2`
with `lam < N`. -/
structure RealSoSAvoidCert {m N : ℕ} (G : QuadPrinter m N) (y : Fin N → ZMod 2) (d : ℕ) where
  rank : ℕ
  coeff : Fin rank → Finset (Fin m) → ℝ
  hDeg : ∀ k S, coeff k S ≠ 0 → S.card ≤ d
  lam : ℝ
  hIdentity : ∀ x : Fin m → ZMod 2,
    lam - quadAgreementScore G y x =
      ∑ k : Fin rank, (∑ S ∈ subsetsLe m d, coeff k S * walshSign S x) ^ 2
  hBound : lam < (N : ℝ)

theorem realSoSAvoidCert_sound {m N d : ℕ} {G : QuadPrinter m N} {y : Fin N → ZMod 2}
    (cert : RealSoSAvoidCert G y d) : G.Avoids y := by
  apply avoids_of_quadAgreementScore_lt
  intro x
  have hsq : 0 ≤ ∑ k : Fin cert.rank, (∑ S ∈ subsetsLe m d, cert.coeff k S * walshSign S x) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith [cert.hIdentity x, cert.hBound]

/-- **Spectral Theorem Compilation (`kikuchiMatrixCert_to_realSoS`):**
Every level-`ℓ` `KikuchiMatrixCert G y ℓ` compiles constructively (via real spectral
diagonalization of `lam • 1 - K`) into a degree-`2ℓ` `RealSoSAvoidCert G y ℓ`! -/
noncomputable def kikuchiMatrixCert_to_realSoS {m N ℓ : ℕ} {G : QuadPrinter m N}
    {y : Fin N → ZMod 2} (cert : KikuchiMatrixCert G y ℓ) : RealSoSAvoidCert G y ℓ := by
  classical
  let M : Matrix cert.I cert.I ℝ := cert.lam • (1 : Matrix cert.I cert.I ℝ) - cert.K
  have hM_symm : M.IsSymm := by
    ext a b
    simp only [M, Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    have hK := congrFun (congrFun cert.hSymm a) b
    simp only [Matrix.transpose_apply] at hK
    rw [hK]
    by_cases hab : a = b
    · subst hab; simp
    · have hba : b ≠ a := Ne.symm hab
      simp [hab, hba]
  have hH : M.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hM_symm
  let U : Matrix cert.I cert.I ℝ := (hH.eigenvectorUnitary : Matrix cert.I cert.I ℝ)
  have hM_eq : M = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using hH.spectral_theorem
  have hU_orth : Uᵀ * U = 1 := by
    have h := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hev_nonneg : ∀ a : cert.I, 0 ≤ hH.eigenvalues a := by
    intro a
    let ea : cert.I → ℝ := fun b => U b a
    have hea : Uᵀ *ᵥ ea = Pi.single a 1 := by
      ext b
      have hba := congrFun (congrFun hU_orth b) a
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, ea]
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Pi.single_apply,
        eq_comm] using hba
    have hq := cert.hPSD ea
    have hquad : quadForm M ea = hH.eigenvalues a := by
      rw [quadForm_eq_dot_mulVec]
      conv_lhs => rw [hM_eq]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hea]
      simp [dotProduct, Matrix.mulVec_diagonal, Pi.single_apply]
    linarith
  let eIdx : Fin cert.I.card ≃ cert.I := cert.I.equivFin.symm
  let scale : ℝ := Real.sqrt (cert.I.card : ℝ)
  have hcard_pos : (0 : ℝ) < (cert.I.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr cert.hNonempty)
  have hscale_sq : scale ^ 2 = (cert.I.card : ℝ) := Real.sq_sqrt (le_of_lt hcard_pos)
  refine
    { rank := cert.I.card
      coeff := fun k S =>
        if hS : S ∈ cert.I then
          (Real.sqrt (hH.eigenvalues (eIdx k)) / scale) * U ⟨S, hS⟩ (eIdx k)
        else 0
      hDeg := fun k S hne => by
        by_cases hS : S ∈ cert.I
        · exact cert.hLevel S hS
        · simp [hS] at hne
      lam := cert.lam
      hIdentity := fun x => ?_
      hBound := cert.hBound }
  have hinner : ∀ k : Fin cert.I.card,
      (∑ S ∈ subsetsLe m ℓ,
        (if hS : S ∈ cert.I then
          (Real.sqrt (hH.eigenvalues (eIdx k)) / scale) * U ⟨S, hS⟩ (eIdx k)
        else 0) * walshSign S x) =
      (Real.sqrt (hH.eigenvalues (eIdx k)) / scale) * ((Uᵀ *ᵥ liftVec cert.I x) (eIdx k)) := by
    intro k
    have hsub : cert.I ⊆ subsetsLe m ℓ := fun S hS => by
      simp [subsetsLe, cert.hLevel S hS]
    rw [← Finset.sum_subset hsub (fun S _ hnot => by simp [hnot])]
    rw [← Finset.sum_attach cert.I]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]
    trans (∑ S : cert.I, (Real.sqrt (hH.eigenvalues (eIdx k)) / scale) *
      (U S (eIdx k) * liftVec cert.I x S))
    · refine Finset.sum_congr rfl fun S _ => ?_
      simp [S.2, liftVec, mul_assoc]
    · simp only [← Finset.mul_sum]
  simp_rw [hinner]
  have hsum_sq :
      (∑ k : Fin cert.I.card,
        ((Real.sqrt (hH.eigenvalues (eIdx k)) / scale) *
          ((Uᵀ *ᵥ liftVec cert.I x) (eIdx k))) ^ 2) =
      (∑ a : cert.I, hH.eigenvalues a * ((Uᵀ *ᵥ liftVec cert.I x) a) ^ 2) / (cert.I.card : ℝ) := by
    rw [Finset.sum_div]
    rw [← Equiv.sum_comp eIdx (fun a : cert.I => hH.eigenvalues a * ((Uᵀ *ᵥ liftVec cert.I x) a) ^ 2 / (cert.I.card : ℝ))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow, div_pow, Real.sq_sqrt (hev_nonneg (eIdx k)), hscale_sq]
    ring
  rw [hsum_sq]
  have hqM : quadForm M (liftVec cert.I x) =
      ∑ a : cert.I, hH.eigenvalues a * ((Uᵀ *ᵥ liftVec cert.I x) a) ^ 2 := by
    rw [quadForm_eq_dot_mulVec]
    conv_lhs => rw [hM_eq]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun a _ => by ring
  rw [← hqM]
  have hqM2 : quadForm M (liftVec cert.I x) =
      (cert.I.card : ℝ) * (cert.lam - quadAgreementScore G y x) := by
    dsimp [M]
    rw [quadForm_sub, quadForm_smul, quadForm_one, sum_sq_liftVec, cert.hRep x]
    ring
  rw [hqM2, mul_div_cancel_left₀ _ (ne_of_gt hcard_pos)]

/-! #### Compilation of `RealSoSAvoidCert` Directly into `SumOfSquaresFloor.SoSRefutation` -/

def spinVec {m : ℕ} (x : Fin m → ZMod 2) : Fin m → ℝ :=
  fun j => f2Sign (x j)

private theorem eval_monomialS_spinVec {m : ℕ} (S : Finset (Fin m)) (x : Fin m → ZMod 2) :
    MvPolynomial.eval (spinVec x) (monomialS S) = walshSign S x := by
  simp [monomialS, walshSign, spinVec]

private theorem sum_walshSign_eq {m : ℕ} (S : Finset (Fin m)) :
    (∑ x : Fin m → ZMod 2, walshSign S x) = if S = ∅ then (2 : ℝ) ^ m else 0 := by
  classical
  by_cases hS : S = ∅
  · subst hS
    simp [Fintype.card_fin, ZMod.card]
  · simp only [hS, ↓reduceIte]
    obtain ⟨j₀, hj₀⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    let flip : (Fin m → ZMod 2) → (Fin m → ZMod 2) := fun x => Function.update x j₀ (x j₀ + 1)
    have hflip_inv : Function.Involutive flip := by
      intro x; funext j
      by_cases hj : j = j₀
      · subst hj; simp [flip, add_assoc, f2_add_self]
      · simp [flip, hj]
    have hflip_neg : ∀ x : Fin m → ZMod 2, walshSign S (flip x) = -walshSign S x := by
      intro x
      rw [walshSign_eq_f2Sign_sum, walshSign_eq_f2Sign_sum]
      have hsum : (∑ j ∈ S, flip x j) = (∑ j ∈ S, x j) + 1 := by
        rw [← Finset.add_sum_erase _ _ hj₀, ← Finset.add_sum_erase _ _ hj₀]
        have hrest : ∑ j ∈ S.erase j₀, flip x j = ∑ j ∈ S.erase j₀, x j :=
          Finset.sum_congr rfl fun j hj => by
            simp [flip, Finset.ne_of_mem_erase hj]
        rw [hrest]
        simp [flip]; ring
      rw [hsum, f2Sign_add, f2Sign_one]; ring
    have hsum_eq : (∑ x : Fin m → ZMod 2, walshSign S x) =
        ∑ x : Fin m → ZMod 2, walshSign S (flip x) :=
      (Equiv.sum_comp hflip_inv.toPerm (fun x => walshSign S x)).symm
    have hneg_eq : (∑ x : Fin m → ZMod 2, walshSign S (flip x)) =
        -(∑ x : Fin m → ZMod 2, walshSign S x) := by
      simp_rw [hflip_neg, Finset.sum_neg_distrib]
    linarith

/-- Exact multilinear Walsh-Fourier uniqueness on `Poly m = MvPolynomial (Fin m) ℝ`:
if a squarefree real polynomial vanishes on all `2 ^ m` points of `{-1, +1}^m`, it is `0`. -/
private theorem multilinear_eq_zero_of_eval_spinVec {m : ℕ} (c : Finset (Fin m) → ℝ)
    (h0 : ∀ x : Fin m → ZMod 2,
      MvPolynomial.eval (spinVec x) (∑ S : Finset (Fin m), MvPolynomial.C (c S) * monomialS S) = 0) :
    (∑ S : Finset (Fin m), MvPolynomial.C (c S) * monomialS S) = 0 := by
  have hc : ∀ T : Finset (Fin m), c T = 0 := by
    intro T
    have hsum0 : (∑ x : Fin m → ZMod 2,
        MvPolynomial.eval (spinVec x) (∑ S : Finset (Fin m), MvPolynomial.C (c S) * monomialS S) *
          walshSign T x) = 0 := by
      refine Finset.sum_eq_zero fun x _ => by rw [h0 x, zero_mul]
    have hcalc : (∑ x : Fin m → ZMod 2,
        MvPolynomial.eval (spinVec x) (∑ S : Finset (Fin m), MvPolynomial.C (c S) * monomialS S) *
          walshSign T x) = c T * (2 : ℝ) ^ m := by
      simp only [map_sum, map_mul, MvPolynomial.eval_C, eval_monomialS_spinVec, Finset.sum_mul]
      rw [Finset.sum_comm]
      have hinner : ∀ S : Finset (Fin m),
          (∑ x : Fin m → ZMod 2, c S * walshSign S x * walshSign T x) =
            if S = T then c T * (2 : ℝ) ^ m else 0 := by
        intro S
        simp_rw [mul_assoc, walshSign_mul, ← Finset.mul_sum, sum_walshSign_eq]
        by_cases hST : S = T
        · subst hST; simp
        · have hne : S ∆ T ≠ ∅ := fun h => hST (symmDiff_eq_bot.mp h)
          simp [hST, hne]
      simp [hinner]
    rw [hcalc] at hsum0
    have hpow : (2 : ℝ) ^ m ≠ 0 := by positivity
    exact (mul_eq_zero.mp hsum0).resolve_right hpow
  refine Finset.sum_eq_zero fun S _ => by simp [hc S]

private theorem poly_totalDegree_C_mul_le {m : ℕ} (c : ℝ) (p : Poly m) :
    (MvPolynomial.C c * p).totalDegree ≤ p.totalDegree := by
  have h := MvPolynomial.totalDegree_mul (MvPolynomial.C c) p
  rw [MvPolynomial.totalDegree_C, zero_add] at h
  exact h

private theorem poly_totalDegree_sum_le {m : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Poly m)
    (D : ℕ) (h : ∀ i ∈ s, (f i).totalDegree ≤ D) :
    (∑ i ∈ s, f i).totalDegree ≤ D := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact le_trans (MvPolynomial.totalDegree_add _ _)
        (max_le (h a (Finset.mem_insert_self a s))
          (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

private theorem oddSupport_add_local {m : ℕ} (a b : Fin m →₀ ℕ) :
    oddSupport (a + b) = oddSupport a ∆ oddSupport b := by
  ext e
  simp only [Finset.mem_symmDiff, oddSupport, Finset.mem_filter, Finset.mem_univ, true_and,
    Finsupp.add_apply]
  rcases Nat.mod_two_eq_zero_or_one (a e) with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one (b e) with h2 | h2 <;>
    simp [Nat.add_mod, h1, h2]

/-- Degree-preserving Boolean reduction: every `p : Poly m` of `totalDegree ≤ D` equals
`multilinReduce p` modulo `∑ e, r e * boolAxiom e` with `(r e * boolAxiom e).totalDegree ≤ D`. -/
private theorem exists_boolMults_sub_multilinReduce_deg {m D : ℕ} (p : Poly m)
    (hp : p.totalDegree ≤ D) :
    ∃ r : Fin m → Poly m,
      (∀ e : Fin m, (r e * boolAxiom e).totalDegree ≤ D) ∧
      p - multilinReduce p = ∑ e : Fin m, r e * boolAxiom e := by
  have hmon : ∀ (a : Fin m →₀ ℕ) (c : ℝ), (a.sum fun _ n => n) ≤ D →
      ∃ r : Fin m → Poly m,
        (∀ e : Fin m, (r e * boolAxiom e).totalDegree ≤ D) ∧
        MvPolynomial.monomial a c - multilinReduce (MvPolynomial.monomial a c) =
          ∑ e : Fin m, r e * boolAxiom e := by
    intro a c haD
    generalize hn : (a.sum fun _ n => n) = n
    induction n using Nat.strong_induction_on generalizing a with
    | ind n ih =>
      by_cases hlarge : ∃ e : Fin m, 2 ≤ a e
      · obtain ⟨e₀, he₀⟩ := hlarge
        let b : Fin m →₀ ℕ := a - Finsupp.single e₀ 2
        have hs : Finsupp.single e₀ 2 ≤ a := fun j => by
          by_cases hj : e₀ = j
          · subst j; simpa using he₀
          · simp [Finsupp.single_eq_of_ne (Ne.symm hj)]
        have hab : b + Finsupp.single e₀ 2 = a := tsub_add_cancel_of_le hs
        have hbn : (b.sum fun _ x => x) + 2 = n := by
          have h := congrArg (fun u : Fin m →₀ ℕ => u.sum fun _ x => x) hab
          change (b + Finsupp.single e₀ 2).sum (fun _ x => x) = _ at h
          rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
            Finsupp.sum_single_index (by rfl), hn] at h
          exact h
        obtain ⟨rb, hrb_deg, hrb_eq⟩ := ih (b.sum fun _ x => x) (by omega) b (by omega) rfl
        have hodd : oddSupport a = oddSupport b := by
          have h := congrArg oddSupport hab
          rw [oddSupport_add_local] at h
          have h2 : oddSupport (Finsupp.single e₀ 2) = ∅ := by
            ext i; by_cases hi : e₀ = i <;> simp [oddSupport, Finsupp.single_apply, hi]
          rw [h2] at h
          change oddSupport b ∆ ⊥ = oddSupport a at h
          rw [symmDiff_bot] at h
          exact h.symm
        have hred_eq : multilinReduce (MvPolynomial.monomial a c) =
            multilinReduce (MvPolynomial.monomial b c) := by
          rw [multilinReduce_monomial, multilinReduce_monomial, hodd]
        have hstep : MvPolynomial.monomial a c - MvPolynomial.monomial b c =
            MvPolynomial.monomial b c * boolAxiom e₀ := by
          rw [boolAxiom, mul_sub, mul_one, MvPolynomial.X_pow_eq_monomial,
            MvPolynomial.monomial_mul_monomial, mul_one, hab]
        have hstep_deg : (MvPolynomial.monomial b c * boolAxiom e₀).totalDegree ≤ D := by
          rw [← hstep]
          refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le ?_ ?_)
          · exact le_trans (MvPolynomial.totalDegree_monomial_le a c) (by
              change (a.sum fun _ x => x) ≤ D; exact haD)
          · exact le_trans (MvPolynomial.totalDegree_monomial_le b c) (by
              change (b.sum fun _ x => x) ≤ D; omega)
        refine ⟨fun e => if e = e₀ then rb e + MvPolynomial.monomial b c else rb e, ?_, ?_⟩
        · intro e
          by_cases he : e = e₀
          · subst he
            simp only [↓reduceIte, add_mul]
            exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le (hrb_deg e) hstep_deg)
          · simp [he, hrb_deg e]
        · have hsum_upd :
              (∑ e : Fin m, (if e = e₀ then rb e + MvPolynomial.monomial b c else rb e) * boolAxiom e) =
              (∑ e : Fin m, rb e * boolAxiom e) + MvPolynomial.monomial b c * boolAxiom e₀ := by
            have hadd : ∀ e : Fin m,
                (if e = e₀ then rb e + MvPolynomial.monomial b c else rb e) * boolAxiom e =
                rb e * boolAxiom e + if e = e₀ then MvPolynomial.monomial b c * boolAxiom e₀ else 0 := by
              intro e; by_cases he : e = e₀ <;> simp [he, add_mul]
            simp_rw [hadd]
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
            simp
          dsimp only
          rw [hsum_upd, ← hrb_eq, ← hstep, hred_eq]
          ring
      · have hexp : Finsupp.indicator (oddSupport a) (fun _ _ => (1 : ℕ)) = a := by
          ext e
          have hlt2 : a e < 2 := Nat.lt_of_not_ge fun h => hlarge ⟨e, h⟩
          have hmem : e ∈ oddSupport a ↔ a e = 1 := by
            simp only [oddSupport, Finset.mem_filter, Finset.mem_univ, true_and]; omega
          by_cases h : e ∈ oddSupport a
          · simp [Finsupp.indicator_apply, h, (hmem.mp h).symm]
          · have hne1 : a e ≠ 1 := fun h1 => h (hmem.mpr h1)
            simp [Finsupp.indicator_apply, h]; omega
        have hred : multilinReduce (MvPolynomial.monomial a c) = MvPolynomial.monomial a c := by
          rw [multilinReduce_monomial]
          have hms : monomialS (oddSupport a) = MvPolynomial.monomial a 1 := by
            rw [monomialS]
            have hpow : (∏ e ∈ oddSupport a, (MvPolynomial.X e : Poly m)) =
                ∏ e ∈ oddSupport a, (MvPolynomial.X e : Poly m) ^ (1 : ℕ) :=
              Finset.prod_congr rfl fun _ _ => (pow_one _).symm
            rw [hpow, MvPolynomial.prod_X_pow (R := ℝ) (fun _ : Fin m => 1) (oddSupport a)]
            exact congrArg (fun d => MvPolynomial.monomial d (1 : ℝ)) hexp
          rw [hms, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
        refine ⟨fun _ => 0, fun e => by simp, ?_⟩
        rw [hred, sub_self]
        simp
  have hchoose : ∀ a ∈ p.support,
      ∃ r : Fin m → Poly m,
        (∀ e : Fin m, (r e * boolAxiom e).totalDegree ≤ D) ∧
        MvPolynomial.monomial a (p.coeff a) - multilinReduce (MvPolynomial.monomial a (p.coeff a)) =
          ∑ e : Fin m, r e * boolAxiom e := by
    intro a ha
    have haD : (a.sum fun _ n => n) ≤ D :=
      le_trans (Finset.le_sup (f := fun s : Fin m →₀ ℕ => s.sum fun _ n => n) ha) hp
    exact hmon a (p.coeff a) haD
  choose r hr using hchoose
  refine ⟨fun e => ∑ a ∈ p.support.attach, r a.1 a.2 e, ?_, ?_⟩
  · intro e
    rw [Finset.sum_mul]
    exact poly_totalDegree_sum_le p.support.attach _ D fun a _ => (hr a.1 a.2).1 e
  · conv_lhs => rw [p.as_sum, map_sum, ← Finset.sum_sub_distrib, ← Finset.sum_attach p.support]
    have hrew : (∑ a ∈ p.support.attach,
        (MvPolynomial.monomial a.1 (p.coeff a.1) -
          multilinReduce (MvPolynomial.monomial a.1 (p.coeff a.1)))) =
        ∑ a ∈ p.support.attach, ∑ e : Fin m, r a.1 a.2 e * boolAxiom e :=
      Finset.sum_congr rfl fun a _ => (hr a.1 a.2).2
    rw [hrew, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => (Finset.sum_mul _ _ _).symm

/-- Exact real multilinear Fourier representation of `(-1)^{G_i(x) + y_i}` in `Poly m`. -/
noncomputable def pinSignPoly {m N : ℕ} (G : QuadPrinter m N) (y : Fin N → ZMod 2)
    (i : Fin N) : Poly m :=
  ∑ S : Finset (Fin m),
    MvPolynomial.C
      (((∑ x : Fin m → ZMod 2, f2Sign (G.eval x i + y i) * walshSign S x) / (2 : ℝ) ^ m)) *
      monomialS S

theorem eval_pinSignPoly {m N : ℕ} (G : QuadPrinter m N) (y : Fin N → ZMod 2)
    (i : Fin N) (x : Fin m → ZMod 2) :
    MvPolynomial.eval (spinVec x) (pinSignPoly G y i) = f2Sign (G.eval x i + y i) := by
  unfold pinSignPoly
  simp only [map_sum, map_mul, MvPolynomial.eval_C, eval_monomialS_spinVec]
  have hcalc :
      (∑ S : Finset (Fin m),
        ((∑ z : Fin m → ZMod 2, f2Sign (G.eval z i + y i) * walshSign S z) / (2 : ℝ) ^ m) *
          walshSign S x) =
      (∑ z : Fin m → ZMod 2, f2Sign (G.eval z i + y i) *
        (∑ S : Finset (Fin m), walshSign S (z + x))) / (2 : ℝ) ^ m := by
    rw [Finset.sum_div]
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
    congr 1
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    have hzx : walshSign S (z + x) = walshSign S z * walshSign S x := by
      simp only [walshSign_eq_f2Sign_sum, Pi.add_apply, Finset.sum_add_distrib, f2Sign_add]
    rw [hzx]; ring
  rw [hcalc]
  have hchar : ∀ z : Fin m → ZMod 2,
      (∑ S : Finset (Fin m), walshSign S (z + x)) = if z = x then (2 : ℝ) ^ m else 0 := by
    intro z
    have hprod : (∑ S : Finset (Fin m), walshSign S (z + x)) =
        ∏ j : Fin m, (f2Sign ((z + x) j) + 1) := by
      rw [Fintype.prod_add]
      refine Finset.sum_congr rfl fun S _ => ?_
      simp [walshSign]
    rw [hprod]
    by_cases hzx : z = x
    · subst hzx
      simp [f2_add_self, Finset.prod_const]
      norm_num
    · simp only [hzx, ↓reduceIte]
      have hex : ∃ j : Fin m, z j ≠ x j := by
        by_contra hall; push Not at hall; exact hzx (funext hall)
      obtain ⟨j, hj⟩ := hex
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      have h1 : (z + x) j = 1 := by
        have hne : (z + x) j ≠ 0 := by
          intro h0; exact hj ((f2_add_eq_zero_iff (z j) (x j)).mp h0)
        exact (f2_ne_zero_iff _).mp hne
      simp [h1]
  simp_rw [hchar]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact mul_div_cancel_right₀ _ (by positivity)

/-- Real polynomial axioms asserting `G(x) = y` on the Boolean cube `{-1, +1}^m`:
`pinSignPoly G y i - 1 = 0` for `i = 0, ..., N - 1`. -/
noncomputable def quadSignAxioms {m N : ℕ} (G : QuadPrinter m N) (y : Fin N → ZMod 2) :
    List (Poly m) :=
  (List.finRange N).map fun i => pinSignPoly G y i - 1

private theorem totalDegree_monomialS_le {m : ℕ} (S : Finset (Fin m)) :
    (monomialS S).totalDegree ≤ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [monomialS]
  | insert a s ha ih =>
      have h : monomialS (insert a s) = MvPolynomial.X a * monomialS s := by
        simp [monomialS, Finset.prod_insert ha]
      rw [h, Finset.card_insert_of_notMem ha]
      have hx : (MvPolynomial.X a : Poly m).totalDegree = 1 := MvPolynomial.totalDegree_X a
      have hmul := MvPolynomial.totalDegree_mul (MvPolynomial.X a : Poly m) (monomialS s)
      omega

/-- **Exact Bridge to `SumOfSquaresFloor.SoSRefutation` (`realSoSAvoidCert_to_sosRefutation`):**
Whenever every pin axiom `pinSignPoly G y i - 1` has degree `≤ 2 * d` (automatic for `Goldreich4`
at `d ≥ 2` and any `k`-local printer at `2 * d ≥ k`!), every `RealSoSAvoidCert G y d` compiles
directly into a genuine `SumOfSquaresFloor.SoSRefutation (quadSignAxioms G y) d`! -/
theorem realSoSAvoidCert_to_sosRefutation {m N d : ℕ} {G : QuadPrinter m N} {y : Fin N → ZMod 2}
    (cert : RealSoSAvoidCert G y d)
    (hAxDeg : ∀ i : Fin N, (pinSignPoly G y i - 1).totalDegree ≤ 2 * d) :
    Nonempty (SoSRefutation (quadSignAxioms G y) d) := by
  have hgap : (0 : ℝ) < (N : ℝ) - cert.lam := by linarith [cert.hBound]
  let c : ℝ := 1 / ((N : ℝ) - cert.lam)
  have hc_pos : 0 < c := one_div_pos.mpr hgap
  let sc : ℝ := Real.sqrt c
  have hsc_sq : sc ^ 2 = c := Real.sq_sqrt (le_of_lt hc_pos)
  let qPoly : Fin cert.rank → Poly m := fun k =>
    MvPolynomial.C sc * ∑ S ∈ subsetsLe m d, MvPolynomial.C (cert.coeff k S) * monomialS S
  have hqDeg : ∀ k : Fin cert.rank, (qPoly k).totalDegree ≤ d := by
    intro k
    refine le_trans (poly_totalDegree_C_mul_le _ _) ?_
    refine poly_totalDegree_sum_le (subsetsLe m d) _ d fun S hS => ?_
    refine le_trans (poly_totalDegree_C_mul_le _ _) ?_
    exact le_trans (totalDegree_monomialS_le S) (Finset.mem_filter.mp hS).2
  let sqList : List (Poly m) := (List.finRange cert.rank).map qPoly
  let sqSum : Poly m := (sqList.map fun q => q ^ 2).sum
  have hsqSum_eq : sqSum = ∑ k : Fin cert.rank, (qPoly k) ^ 2 := by
    simp [sqSum, sqList, List.map_map, Fin.sum_univ_def, Function.comp_def]
  have hsqSum_deg : sqSum.totalDegree ≤ 2 * d := by
    rw [hsqSum_eq]
    refine poly_totalDegree_sum_le Finset.univ _ (2 * d) fun k _ => ?_
    have hpow := MvPolynomial.totalDegree_pow (qPoly k) 2
    have hk := hqDeg k
    omega
  obtain ⟨r, hr_deg, hr_eq⟩ := exists_boolMults_sub_multilinReduce_deg sqSum hsqSum_deg
  let axList : List (Poly m × Poly m) :=
    (List.finRange N).map fun i => (MvPolynomial.C c, pinSignPoly G y i - 1)
  have haxSum_eq : (axList.map fun p => p.1 * p.2).sum =
      ∑ i : Fin N, MvPolynomial.C c * (pinSignPoly G y i - 1) := by
    simp [axList, List.map_map, Fin.sum_univ_def, Function.comp_def]
  -- Show `multilinReduce sqSum + axSum + 1 = 0` by Walsh uniqueness on `{-1, +1}^m`!
  have hred_eval : ∀ (p : Poly m) (x : Fin m → ZMod 2),
      MvPolynomial.eval (spinVec x) (multilinReduce p) = MvPolynomial.eval (spinVec x) p := by
    intro p x
    obtain ⟨rb, _, hrb⟩ := exists_boolMults_sub_multilinReduce_deg (D := p.totalDegree) p (le_refl _)
    have hev := congrArg (MvPolynomial.eval (spinVec x)) hrb
    have hzb : ∀ e : Fin m, MvPolynomial.eval (spinVec x) (boolAxiom e) = 0 := fun e => by
      simp [boolAxiom, spinVec]
    simp only [map_sub, map_sum, map_mul, hzb, mul_zero, Finset.sum_const_zero] at hev
    linarith
  have hdiff_zero : multilinReduce sqSum + (∑ i : Fin N, MvPolynomial.C c * (pinSignPoly G y i - 1)) + 1 = 0 := by
    have hlin_red : ∀ p : Poly m, ∃ coef : Finset (Fin m) → ℝ,
        multilinReduce p = ∑ S : Finset (Fin m), MvPolynomial.C (coef S) * monomialS S := by
      intro p
      refine ⟨fun S => ∑ a ∈ p.support, if oddSupport a = S then p.coeff a else 0, ?_⟩
      conv_lhs => rw [p.as_sum, map_sum]
      simp_rw [multilinReduce_monomial, MvPolynomial.smul_eq_C_mul]
      trans (∑ a ∈ p.support, ∑ S : Finset (Fin m),
        if oddSupport a = S then MvPolynomial.C (p.coeff a) * monomialS S else 0)
      · refine Finset.sum_congr rfl fun a _ => by simp
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
    obtain ⟨c1, hc1⟩ := hlin_red sqSum
    let cAx : Finset (Fin m) → ℝ := fun S =>
      c * (∑ i : Fin N,
        ((∑ x : Fin m → ZMod 2, f2Sign (G.eval x i + y i) * walshSign S x) / (2 : ℝ) ^ m)) -
      (if S = ∅ then c * (N : ℝ) else 0)
    have hAx_lin : (∑ i : Fin N, MvPolynomial.C c * (pinSignPoly G y i - 1)) =
        ∑ S : Finset (Fin m), MvPolynomial.C (cAx S) * monomialS S := by
      have h1 : (∑ i : Fin N, MvPolynomial.C c * (pinSignPoly G y i - 1)) =
          (∑ i : Fin N, MvPolynomial.C c * pinSignPoly G y i) - MvPolynomial.C (c * (N : ℝ)) := by
        simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, map_mul, map_natCast, mul_comm (N : Poly m)]
      rw [h1]
      have h2 : (∑ i : Fin N, MvPolynomial.C c * pinSignPoly G y i) =
          ∑ S : Finset (Fin m),
            MvPolynomial.C (c * ∑ i : Fin N,
              ((∑ x : Fin m → ZMod 2, f2Sign (G.eval x i + y i) * walshSign S x) / (2 : ℝ) ^ m)) *
              monomialS S := by
        unfold pinSignPoly
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by rw [map_mul, mul_assoc]
      have h3 : MvPolynomial.C (c * (N : ℝ)) =
          ∑ S : Finset (Fin m), MvPolynomial.C (if S = ∅ then c * (N : ℝ) else 0) * monomialS S := by
        rw [Finset.sum_eq_single (∅ : Finset (Fin m))]
        · simp [monomialS]
        · intro S _ hne; simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [h2, h3, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun S _ => by
        simp only [cAx, map_sub, sub_mul]
    have hOne_lin : (1 : Poly m) =
        ∑ S : Finset (Fin m), MvPolynomial.C (if S = ∅ then (1 : ℝ) else 0) * monomialS S := by
      rw [Finset.sum_eq_single (∅ : Finset (Fin m))]
      · simp [monomialS]
      · intro S _ hne; simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hComb : multilinReduce sqSum + (∑ i : Fin N, MvPolynomial.C c * (pinSignPoly G y i - 1)) + 1 =
        ∑ S : Finset (Fin m),
          MvPolynomial.C (c1 S + cAx S + if S = ∅ then 1 else 0) * monomialS S := by
      rw [hc1, hAx_lin, hOne_lin, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun S _ => by simp only [map_add, add_mul]
    rw [hComb]
    apply multilinear_eq_zero_of_eval_spinVec
    intro x
    rw [← hComb]
    simp only [map_add, map_one, map_sum, map_mul, map_sub, MvPolynomial.eval_C, hred_eval]
    rw [hsqSum_eq]
    simp only [map_sum, map_pow, qPoly, map_mul, MvPolynomial.eval_C, eval_monomialS_spinVec,
      mul_pow, hsc_sq, ← Finset.mul_sum]
    rw [← cert.hIdentity x]
    have hax_val : (∑ i : Fin N, (MvPolynomial.eval (spinVec x) (pinSignPoly G y i) - 1)) =
        quadAgreementScore G y x - (N : ℝ) := by
      unfold quadAgreementScore
      simp_rw [eval_pinSignPoly]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
    rw [hax_val]
    have hcn : c * (cert.lam - (N : ℝ)) = -1 := by
      dsimp [c]
      have hne : (N : ℝ) - cert.lam ≠ 0 := ne_of_gt hgap
      field_simp [hne]
      ring
    linarith
  refine
    ⟨{ squares := sqList
       squares_degree := fun q hq => by
         rcases List.mem_map.mp hq with ⟨k, _, rfl⟩
         exact hqDeg k
       boolMults := fun e => -r e
       bool_degree := fun e => by
         rw [neg_mul, MvPolynomial.totalDegree_neg]
         exact hr_deg e
       axMults := axList
       ax_degree := fun p hp => by
         rcases List.mem_map.mp hp with ⟨i, hi, rfl⟩
         refine ⟨List.mem_map.mpr ⟨i, hi, rfl⟩, ?_⟩
         exact le_trans (poly_totalDegree_C_mul_le _ _) (hAxDeg i)
       identity := ?_ }⟩
  change sqSum + (∑ e : Fin m, -r e * boolAxiom e) + (axList.map fun p => p.1 * p.2).sum = -1
  rw [haxSum_eq]
  have hneg : (∑ e : Fin m, -r e * boolAxiom e) = -(∑ e : Fin m, r e * boolAxiom e) := by
    simp [neg_mul, Finset.sum_neg_distrib]
  rw [hneg, ← hr_eq]
  have hgoal : sqSum + -(sqSum - multilinReduce sqSum) +
      (∑ i : Fin N, MvPolynomial.C c * (pinSignPoly G y i - 1)) =
      (multilinReduce sqSum + (∑ i : Fin N, MvPolynomial.C c * (pinSignPoly G y i - 1)) + 1) - 1 := by
    ring
  rw [hgoal, hdiff_zero, zero_sub]

/-! ### 1D. Wiring `KikuchiAvoidCert` Directly into `RangeAvoidanceDeepFloor` & `CellProbeHybridFloor` -/

/-- Any `KikuchiAvoidCert G y` certifies `RangeAvoidance.AvoidsRange` on `quadPrinterToBoolCircuit G`. -/
theorem kikuchiCert_avoidsRange {m N : ℕ} {G : QuadPrinter m N} {y : Fin N → ZMod 2}
    (cert : KikuchiAvoidCert G y) :
    AvoidsRange (quadPrinterToBoolCircuit G) (fun i => f2ToBool (y i)) :=
  (quadPrinter_avoids_iff_avoidsRange G y).mp (kikuchiCert_sound cert)

/-- **Spectral Kikuchi `Avoid` → Explicit Circuit Lower Bound (`kikuchiCert_truthTableGen_circuit_floor`):**
Any `KikuchiAvoidCert G y` on a stretching truth-table generator `G : QuadPrinter m (2 ^ ℓ)` yields
an explicit Boolean function requiring strictly more than `s` `Cslib` De Morgan gates! -/
theorem kikuchiCert_truthTableGen_circuit_floor {ℓ s m : ℕ}
    {G : QuadPrinter m (2 ^ ℓ)} {y : Fin (2 ^ ℓ) → ZMod 2}
    (hGen : IsTruthTableGen ℓ s m (quadPrinterToBoolCircuit G))
    (cert : KikuchiAvoidCert G y) :
    ¬ ComputableInSize ℓ s (unpackTruthTable (fun i => f2ToBool (y i))) ∧
      ∀ C : BoolCircuit ℓ 1,
        (∀ x : Fin ℓ → Bool, evalBool C x 0 = unpackTruthTable (fun i => f2ToBool (y i)) x) →
        s < C.size :=
  quadPrinter_avoid_truthTableGen_circuit_floor G y hGen (kikuchiCert_sound cert)

/-- **Full Bridge to `RangeAvoidanceDeepFloor` (`kikuchiCert_refutes_dWPHP_and_non_natural`):**
Composes ANY `KikuchiAvoidCert G y` directly with `dWPHPCNF`, `circuitEvalCNF`,
`resolutionCircuitLBSystem`, and `SingletonAvoidProp` Razborov–Rudich non-naturality! -/
theorem kikuchiCert_refutes_dWPHP_and_non_natural {ℓ s m : ℕ}
    {G : QuadPrinter m (2 ^ ℓ)} {y : Fin (2 ^ ℓ) → ZMod 2}
    (hGen : IsTruthTableGen ℓ s m (quadPrinterToBoolCircuit G))
    (cert : KikuchiAvoidCert G y) :
    let C := quadPrinterToBoolCircuit G
    let yBits : Fin (2 ^ ℓ) → Bool := fun i => f2ToBool (y i)
    (Unsat (preimageCNF C yBits) ∧
      Unsat (dWPHPCNF C) ∧
      (∀ π : ResProof (preimageCNF C yBits), ∃ π' : ResProof (dWPHPCNF C), π'.size = π.size) ∧
      Nonempty (ResProof (dWPHPCNF C))) ∧
    (RazborovPichUnprovabilityFloor.IsHardTruthTable ℓ s yBits ∧
      Unsat (RazborovPichUnprovabilityFloor.circuitEvalCNF ℓ s yBits) ∧
      Nonempty ((RazborovPichUnprovabilityFloor.resolutionCircuitLBSystem ℓ s).Proof yBits)) ∧
    (NaturalProofs.IsUseful (SingletonAvoidProp yBits) s ∧
      NaturalProofs.IsConstructive (SingletonAvoidProp yBits) (2 * 2 ^ ℓ + 1) ∧
      (open Classical in (Finset.univ.filter (SingletonAvoidProp yBits)).card = 1) ∧
      (∀ pNum pDen : ℕ, pDen < pNum * 2 ^ (2 ^ ℓ) →
        ¬ NaturalProofs.IsLarge (SingletonAvoidProp yBits) pNum pDen)) := by
  have hAv := kikuchiCert_avoidsRange cert
  have h1 := avoid_witness_refutes_surjectivity (quadPrinterToBoolCircuit G) (fun i => f2ToBool (y i)) hAv
  have h2 := avoid_truthTableGen_refutes_circuitEvalCNF (quadPrinterToBoolCircuit G) (fun i => f2ToBool (y i)) hGen hAv
  have h3 := singleton_avoid_useful_constructive_not_large (quadPrinterToBoolCircuit G) (fun i => f2ToBool (y i)) hGen hAv
  exact ⟨h1, h2, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.1⟩

/-- **Spectral Kikuchi `Avoid` → Explicit Valiant Rigid Matrix over `𝔽₂`
(`kikuchiCert_rigidityGen_yields_rigid_matrix`):**
Any `KikuchiAvoidCert G y` on a `QuadPrinter` rigidity generator immediately unpacks to an
explicit `(r, s)`-rigid `N × N` matrix over `𝔽₂`! -/
theorem kikuchiCert_rigidityGen_yields_rigid_matrix {N r s m : ℕ}
    {G : QuadPrinter m (N * N)} {y : Fin (N * N) → ZMod 2}
    (hGen : IsRigidityGen N r s m (quadPrinterToBoolCircuit G))
    (cert : KikuchiAvoidCert G y) :
    IsRigidMatrix N r s (unpackMatrix (fun i => f2ToBool (y i))) :=
  avoid_rigidity_gen_yields_rigid_matrix (quadPrinterToBoolCircuit G)
    (fun i => f2ToBool (y i)) hGen (kikuchiCert_avoidsRange cert)

/-- **Spectral Kikuchi `Avoid` → Explicit Bipartite Ramsey Matrix
(`kikuchiCert_ramseyGen_yields_ramsey`):** -/
theorem kikuchiCert_ramseyGen_yields_ramsey {N k m : ℕ}
    {G : QuadPrinter m (N * N)} {y : Fin (N * N) → ZMod 2}
    (hGen : IsRamseyGen N k m (quadPrinterToBoolCircuit G))
    (cert : KikuchiAvoidCert G y) :
    IsBipartiteRamsey N k (unpackBoolMatrix (fun i => f2ToBool (y i))) :=
  avoid_ramsey_gen_yields_ramsey (quadPrinterToBoolCircuit G)
    (fun i => f2ToBool (y i)) hGen (kikuchiCert_avoidsRange cert)

/-- **Spectral Kikuchi Certificate for General `NC⁰_k` `LocalPrinter m N k` (`LocalSpectralAvoidCert`):**
Directly certifies `G.Avoids y` for any `k`-local printer (including `cellProbeAsNC0Printer P`!). -/
structure LocalSpectralAvoidCert {m N k : ℕ} (G : LocalPrinter m N k) (y : Bits N) where
  I : Finset (Finset (Fin m))
  hNonempty : I.Nonempty
  K : Matrix I I ℝ
  hSymm : K.IsSymm
  lam : ℝ
  hRep : ∀ x : Bits m,
    quadForm K (liftVec I (fun j => boolToF2 (x j))) = (I.card : ℝ) * localAgreementScore G y x
  hPSD : ∀ v : I → ℝ, 0 ≤ quadForm (lam • (1 : Matrix I I ℝ) - K) v
  hBound : lam < (N : ℝ)

theorem localSpectralAvoidCert_sound {m N k : ℕ} {G : LocalPrinter m N k} {y : Bits N}
    (cert : LocalSpectralAvoidCert G y) : G.Avoids y := by
  apply localAvoids_of_agreementScore_lt
  intro x
  have hpsd := cert.hPSD (liftVec cert.I (fun j => boolToF2 (x j)))
  rw [quadForm_sub, quadForm_smul, quadForm_one, sum_sq_liftVec, cert.hRep x] at hpsd
  have hpos : (0 : ℝ) < (cert.I.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr cert.hNonempty)
  have hle : localAgreementScore G y x ≤ cert.lam :=
    le_of_mul_le_mul_left (by linarith) hpos
  exact lt_of_le_of_lt hle cert.hBound

/-- **Korten–Pitassi–Impagliazzo (FOCS '25) Spectral `NC⁰ Avoid → Cell-Probe` Transfer
(`localSpectralAvoidCert_refutes_cellProbe_table`):**
ANY `LocalSpectralAvoidCert` on `cellProbeAsNC0Printer P` produces an explicit query-answer
function `y : Bits N` that **NO `S`-cell `w`-bit static table can represent under `P`**! -/
theorem localSpectralAvoidCert_refutes_cellProbe_table {N S w t : ℕ}
    (P : NonAdaptiveCellProbeScheme (Fin N) S w Bool t) (y : Bits N)
    (cert : LocalSpectralAvoidCert (cellProbeAsNC0Printer P) y) :
    (cellProbeAsNC0Printer P).Avoids y ∧
    ¬ ∃ tbl : Fin S → Bits w, P.eval tbl = y := by
  have hAv := localSpectralAvoidCert_sound cert
  exact ⟨hAv, (avoid_witness_refutes_cellProbe_table P).1 y hAv⟩

/-- **Degree-2 `KikuchiAvoidCert → Cell-Probe` Transfer (`kikuchiCert_refutes_cellProbe_table`):**
If a `QuadPrinter (S * w) N` implements `cellProbeAsNC0Printer P`, then any `KikuchiAvoidCert G y`
refutes every static `(S, w)` cell-probe table for `P`. -/
theorem kikuchiCert_refutes_cellProbe_table {N S w t : ℕ}
    (P : NonAdaptiveCellProbeScheme (Fin N) S w Bool t)
    (G : QuadPrinter (S * w) N)
    (hImpl : ∀ x : Bits (S * w),
      evalBool (quadPrinterToBoolCircuit G) x = (cellProbeAsNC0Printer P).eval x)
    (y : Fin N → ZMod 2) (cert : KikuchiAvoidCert G y) :
    ¬ ∃ tbl : Fin S → Bits w, P.eval tbl = fun i => f2ToBool (y i) :=
  (avoid_witness_refutes_cellProbe_table P).2.1 (quadPrinterToBoolCircuit G)
    (fun i => f2ToBool (y i)) hImpl (kikuchiCert_avoidsRange cert)


/-! ## Section 2 — Derandomized Sign-Selection (`Avoid` Target Construction via Expected Schatten-`2p` Trace) -/

/-! ### 2A. Linear-in-Target Kikuchi Matrix Families & Schatten-`2p` Spectral Theorem Bound -/

/-- A linear-in-target Kikuchi matrix family `K(G, y) = ∑_{i < N} (-1)^{y_i} • A_i` for
`G : QuadPrinter m N`, where each pin `i` has a symmetric character-lifted matrix `pinMat i`. -/
structure KikuchiPinFamily {m N : ℕ} (G : QuadPrinter m N) where
  I : Finset (Finset (Fin m))
  hNonempty : I.Nonempty
  pinMat : Fin N → Matrix I I ℝ
  hSymm : ∀ i : Fin N, (pinMat i).IsSymm
  hPinRep : ∀ (i : Fin N) (x : Fin m → ZMod 2),
    quadForm (pinMat i) (liftVec I x) = (I.card : ℝ) * f2Sign (G.eval x i)

/-- The signed Kikuchi matrix `K(G, y) = ∑_{i < N} (-1)^{y_i} • pinMat i` for target `y`. -/
def KikuchiPinFamily.K {m N : ℕ} {G : QuadPrinter m N} (F : KikuchiPinFamily G)
    (y : Fin N → ZMod 2) : Matrix F.I F.I ℝ :=
  ∑ i : Fin N, f2Sign (y i) • F.pinMat i

theorem KikuchiPinFamily.K_isSymm {m N : ℕ} {G : QuadPrinter m N} (F : KikuchiPinFamily G)
    (y : Fin N → ZMod 2) : (F.K y).IsSymm := by
  ext a b
  simp only [KikuchiPinFamily.K, Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := congrFun (congrFun (F.hSymm i) a) b
  simp only [Matrix.transpose_apply] at hi
  rw [hi]

theorem KikuchiPinFamily.K_rep {m N : ℕ} {G : QuadPrinter m N} (F : KikuchiPinFamily G)
    (y : Fin N → ZMod 2) (x : Fin m → ZMod 2) :
    quadForm (F.K y) (liftVec F.I x) = (F.I.card : ℝ) * quadAgreementScore G y x := by
  unfold KikuchiPinFamily.K quadForm quadAgreementScore
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  trans (∑ i : Fin N, f2Sign (y i) * quadForm (F.pinMat i) (liftVec F.I x))
  · rw [Finset.sum_comm]
    trans (∑ a : F.I, ∑ i : Fin N, ∑ b : F.I,
      liftVec F.I x a * (f2Sign (y i) * F.pinMat i a b) * liftVec F.I x b)
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold quadForm
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [F.hPinRep i x, f2Sign_add]
    ring

/-- Schatten-`2p` trace potential `Tr(M^{2p})` of a real square matrix `M`. -/
def schattenTrace {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) (p : ℕ) : ℝ :=
  Matrix.trace (M ^ (2 * p))

/-- Spectral diagonalization of matrix powers: `(U * D * Uᵀ)^k = U * D^k * Uᵀ` for orthogonal `U`. -/
private theorem orthogonal_conj_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U D : Matrix ι ι ℝ) (hU : Uᵀ * U = 1) (k : ℕ) :
    (U * D * Uᵀ) ^ k = U * D ^ k * Uᵀ ∨ k = 0 := by
  cases k with
  | zero => exact Or.inr rfl
  | succ r =>
      left
      induction r with
      | zero => simp
      | succ s ih =>
          rw [pow_succ, ih, pow_succ]
          calc (U * D ^ (s + 1) * Uᵀ) * (U * D * Uᵀ)
              = U * D ^ (s + 1) * (Uᵀ * U) * D * Uᵀ := by simp only [Matrix.mul_assoc]
            _ = U * (D ^ (s + 1) * D) * Uᵀ := by rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- Exact eigenvalue power trace identity for any real symmetric matrix (`1 ≤ k`):
`Tr(M^k) = ∑ a, (hH.eigenvalues a)^k`. -/
theorem symm_trace_pow_eq_sum_eigenvalues_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (hSymm : M.IsSymm) (k : ℕ) (hk : 1 ≤ k) :
    let hH : M.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hSymm
    Matrix.trace (M ^ k) = ∑ a : ι, (hH.eigenvalues a) ^ k := by
  intro hH
  let U : Matrix ι ι ℝ := (hH.eigenvectorUnitary : Matrix ι ι ℝ)
  let D : Matrix ι ι ℝ := Matrix.diagonal hH.eigenvalues
  have hU_orth : Uᵀ * U = 1 := by
    have h := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hM_eq : M = U * D * Uᵀ := by
    simpa [U, D, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using hH.spectral_theorem
  have hpow : M ^ k = U * D ^ k * Uᵀ := by
    conv_lhs => rw [hM_eq]
    rcases orthogonal_conj_pow U D hU_orth k with h | h0
    · exact h
    · omega
  rw [hpow, Matrix.trace_mul_cycle, hU_orth, Matrix.one_mul]
  have hDpow : D ^ k = Matrix.diagonal (fun a => (hH.eigenvalues a) ^ k) := by
    dsimp [D]
    rw [Matrix.diagonal_pow]
    rfl
  rw [hDpow, Matrix.trace_diagonal]

/-- **Schatten-`2p` Trace Bound → Strict Spectral Operator Norm Bound
(`opNorm_lt_of_schattenTrace_lt`):**
If `M : Matrix ι ι ℝ` is symmetric, `1 ≤ p`, `0 ≤ B`, and `Tr(M^{2p}) < B^{2p}`, then there
exists `0 ≤ B' < B` such that `HasOpNormLe M B'` (every eigenvalue satisfies `|λ_a| ≤ B' < B`,
and `0 ≤ quadForm (B' • 1 - M) v` for all `v`)! -/
theorem opNorm_lt_of_schattenTrace_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (hSymm : M.IsSymm) {p : ℕ} (hp : 1 ≤ p) {B : ℝ} (hB : 0 ≤ B)
    (htr : schattenTrace M p < B ^ (2 * p)) :
    ∃ B' : ℝ, 0 ≤ B' ∧ B' < B ∧ HasOpNormLe M B' ∧
      ∀ v : ι → ℝ, 0 ≤ quadForm (B' • (1 : Matrix ι ι ℝ) - M) v := by
  have hH : M.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hSymm
  have htr_ev : schattenTrace M p = ∑ a : ι, (hH.eigenvalues a) ^ (2 * p) :=
    symm_trace_pow_eq_sum_eigenvalues_pow M hSymm (2 * p) (by omega)
  have hterm_nn : ∀ a : ι, 0 ≤ (hH.eigenvalues a) ^ (2 * p) := fun a => by
    rw [pow_mul]; exact pow_nonneg (sq_nonneg _) p
  have htr_nn : 0 ≤ schattenTrace M p := by
    rw [htr_ev]; exact Finset.sum_nonneg fun a _ => hterm_nn a
  have hB_pos : 0 < B := by
    by_contra hle
    have hB0 : B = 0 := le_antisymm (not_lt.mp hle) hB
    rw [hB0, zero_pow (by omega : 2 * p ≠ 0)] at htr
    linarith
  have hev_lt : ∀ a : ι, |hH.eigenvalues a| < B := by
    intro a
    have hle : |hH.eigenvalues a| ^ (2 * p) ≤ schattenTrace M p := by
      have habs : |hH.eigenvalues a| ^ (2 * p) = (hH.eigenvalues a) ^ (2 * p) := by
        rw [pow_mul, pow_mul, sq_abs]
      rw [habs, htr_ev]
      exact Finset.single_le_sum (fun b _ => hterm_nn b) (Finset.mem_univ a)
    have hlt_pow : |hH.eigenvalues a| ^ (2 * p) < B ^ (2 * p) := lt_of_le_of_lt hle htr
    by_contra hge
    have hleB : B ≤ |hH.eigenvalues a| := not_lt.mp hge
    have hpow_ge : B ^ (2 * p) ≤ |hH.eigenvalues a| ^ (2 * p) :=
      pow_le_pow_left₀ hB hleB (2 * p)
    linarith
  let U : Matrix ι ι ℝ := (hH.eigenvectorUnitary : Matrix ι ι ℝ)
  have hU_orth : Uᵀ * U = 1 := by
    have h := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hM_eq : M = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using hH.spectral_theorem
  by_cases hne : (Finset.univ : Finset ι).Nonempty
  · let B' : ℝ := (Finset.univ : Finset ι).sup' hne (fun a => |hH.eigenvalues a|)
    have hB'_nn : 0 ≤ B' := by
      obtain ⟨a₀, ha₀⟩ := hne
      exact le_trans (abs_nonneg _) (Finset.le_sup' (fun a => |hH.eigenvalues a|) ha₀)
    have hB'_lt : B' < B := (Finset.sup'_lt_iff hne).mpr fun a _ => hev_lt a
    have hOp : HasOpNormLe M B' := by
      refine ⟨hB'_nn, fun v => ?_⟩
      let w : ι → ℝ := Uᵀ *ᵥ v
      have hw_norm : (∑ a : ι, w a ^ 2) = ∑ a : ι, v a ^ 2 := by
        have h1 : w ⬝ᵥ w = v ⬝ᵥ v := by
          dsimp [w]
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
            Matrix.mulVec_mulVec]
          have hUU : U * Uᵀ = 1 := by
            have h := Unitary.coe_mul_star_self hH.eigenvectorUnitary
            simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
          rw [hUU, Matrix.one_mulVec]
        simpa [dotProduct, sq] using h1
      have hMv_norm : (∑ a : ι, (∑ b : ι, M a b * v b) ^ 2) =
          ∑ a : ι, (hH.eigenvalues a) ^ 2 * w a ^ 2 := by
        have hMv : M *ᵥ v = U *ᵥ (Matrix.diagonal hH.eigenvalues *ᵥ w) := by
          dsimp [w]
          conv_lhs => rw [hM_eq]
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        have hdot : (M *ᵥ v) ⬝ᵥ (M *ᵥ v) =
            (Matrix.diagonal hH.eigenvalues *ᵥ w) ⬝ᵥ (Matrix.diagonal hH.eigenvalues *ᵥ w) := by
          rw [hMv, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
            hU_orth, Matrix.one_mulVec]
        have hL : (M *ᵥ v) ⬝ᵥ (M *ᵥ v) = ∑ a : ι, (∑ b : ι, M a b * v b) ^ 2 := by
          simp [dotProduct, Matrix.mulVec, sq]
        have hR : (Matrix.diagonal hH.eigenvalues *ᵥ w) ⬝ᵥ (Matrix.diagonal hH.eigenvalues *ᵥ w) =
            ∑ a : ι, (hH.eigenvalues a) ^ 2 * w a ^ 2 := by
          simp only [dotProduct, Matrix.mulVec_diagonal]
          refine Finset.sum_congr rfl fun a _ => by ring
        rw [← hL, hdot, hR]
      rw [hMv_norm, ← hw_norm, Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      have hab : (hH.eigenvalues a) ^ 2 ≤ B' ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (Finset.le_sup' (fun b => |hH.eigenvalues b|) (Finset.mem_univ a)) 2
      exact mul_le_mul_of_nonneg_right hab (sq_nonneg (w a))
    exact ⟨B', hB'_nn, hB'_lt, hOp, quadForm_le_of_hasOpNormLe M B' hOp⟩
  · have hemp : IsEmpty ι := by
      refine ⟨fun a => hne ⟨a, Finset.mem_univ a⟩⟩
    have hOp : HasOpNormLe M 0 := ⟨le_refl 0, fun v => by simp⟩
    exact ⟨0, le_refl 0, hB_pos, hOp, quadForm_le_of_hasOpNormLe M 0 hOp⟩

/-! ### 2B. Deterministic Bit-by-Bit Conditional-Expectation Target Algorithm (`derandKikuchiTarget`) -/

/-- Append one target bit `b : ZMod 2` to a length-`k` prefix. -/
def snocPrefix {k : ℕ} (pref : Fin k → ZMod 2) (b : ZMod 2) : Fin (k + 1) → ZMod 2 :=
  fun i => if hi : i.val < k then pref ⟨i.val, hi⟩ else b

/-- Concatenate a length-`k` prefix and a length-`(N - k)` suffix into a full `N`-bit target. -/
def joinPrefixSuffix {N k : ℕ} (hk : k ≤ N) (pref : Fin k → ZMod 2)
    (suf : Fin (N - k) → ZMod 2) : Fin N → ZMod 2 :=
  fun i => if hi : i.val < k then pref ⟨i.val, hi⟩ else suf ⟨i.val - k, by omega⟩

/-- Exact conditional expectation of `Φ : (Fin N → ZMod 2) → ℝ` given the first `k` target bits
`pref`, averaging uniformly over the remaining `N - k` bits. -/
noncomputable def condExpSuffix {N : ℕ} (Φ : (Fin N → ZMod 2) → ℝ) (k : ℕ) (hk : k ≤ N)
    (pref : Fin k → ZMod 2) : ℝ :=
  (∑ suf : Fin (N - k) → ZMod 2, Φ (joinPrefixSuffix hk pref suf)) / (2 : ℝ) ^ (N - k)

/-- Exact zero-prefix identity: `condExpSuffix Φ 0 _ Fin.elim0 = 𝔼_y [Φ y]`. -/
theorem condExpSuffix_zero {N : ℕ} (Φ : (Fin N → ZMod 2) → ℝ) :
    condExpSuffix Φ 0 (Nat.zero_le N) Fin.elim0 =
      (∑ y : Fin N → ZMod 2, Φ y) / (2 : ℝ) ^ N := by
  unfold condExpSuffix
  simp only [Nat.sub_zero]
  congr 1

/-- Exact full-prefix identity: `condExpSuffix Φ N (le_refl N) y = Φ y`. -/
theorem condExpSuffix_full {N : ℕ} (Φ : (Fin N → ZMod 2) → ℝ) (y : Fin N → ZMod 2) :
    condExpSuffix Φ N (le_refl N) y = Φ y := by
  unfold condExpSuffix
  simp only [Nat.sub_self, pow_zero, div_one]
  let f0 : Fin (N - N) → ZMod 2 := fun i => Fin.elim0 (Fin.cast (Nat.sub_self N) i)
  rw [Finset.sum_eq_single f0]
  · congr 1; funext i; simp [joinPrefixSuffix, i.isLt]
  · intro g _ hne
    exfalso; apply hne; funext i; exact Fin.elim0 (Fin.cast (Nat.sub_self N) i)
  · intro h; exact (h (Finset.mem_univ f0)).elim

/-- **Exact One-Step Tower / Averaging Law (`condExpSuffix_step`):**
Fixing bit `k` to `0` or `1` averages identically to the depth-`k` conditional expectation! -/
theorem condExpSuffix_step {N k : ℕ} (Φ : (Fin N → ZMod 2) → ℝ) (hk : k + 1 ≤ N)
    (pref : Fin k → ZMod 2) :
    condExpSuffix Φ k (Nat.le_of_succ_le hk) pref =
      (condExpSuffix Φ (k + 1) hk (snocPrefix pref 0) +
       condExpSuffix Φ (k + 1) hk (snocPrefix pref 1)) / 2 := by
  unfold condExpSuffix
  let m : ℕ := N - (k + 1)
  have hsub : N - k = m + 1 := by omega
  let eSplit : (ZMod 2 × (Fin m → ZMod 2)) ≃ (Fin (N - k) → ZMod 2) :=
    { toFun := fun ⟨b, t⟩ j => if hj : j.val = 0 then b else t ⟨j.val - 1, by omega⟩
      invFun := fun s => (s ⟨0, by omega⟩, fun j => s ⟨j.val + 1, by omega⟩)
      left_inv := fun ⟨b, t⟩ => by
        ext
        · simp
        · simp
      right_inv := fun s => by
        funext j
        by_cases hj : j.val = 0
        · simp only [hj, ↓reduceDIte]
          congr 1; ext; exact hj.symm
        · simp only [hj, ↓reduceDIte]
          congr 1; ext; dsimp; omega }
  have hjoin : ∀ (b : ZMod 2) (t : Fin m → ZMod 2),
      joinPrefixSuffix (Nat.le_of_succ_le hk) pref (eSplit (b, t)) =
      joinPrefixSuffix hk (snocPrefix pref b) t := by
    intro b t; funext i
    unfold joinPrefixSuffix snocPrefix eSplit
    dsimp only [Equiv.coe_fn_mk]
    by_cases hi1 : i.val < k
    · have hi2 : i.val < k + 1 := by omega
      simp [hi1, hi2]
    · by_cases hi2 : i.val < k + 1
      · have h0 : i.val - k = 0 := by omega
        simp [hi1, hi2, h0]
      · have hne0 : ¬ (i.val - k = 0) := by omega
        simp only [hi1, hi2, hne0, ↓reduceDIte]
        exact congrArg t (Fin.ext (by dsimp; omega))
  have hsum_split :
      (∑ suf : Fin (N - k) → ZMod 2, Φ (joinPrefixSuffix (Nat.le_of_succ_le hk) pref suf)) =
      (∑ t : Fin m → ZMod 2, Φ (joinPrefixSuffix hk (snocPrefix pref 0) t)) +
      (∑ t : Fin m → ZMod 2, Φ (joinPrefixSuffix hk (snocPrefix pref 1) t)) := by
    rw [← Equiv.sum_comp eSplit, Fintype.sum_prod_type]
    have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    rw [huniv, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
    congr 1 <;> refine Finset.sum_congr rfl fun t _ => by rw [hjoin]
  rw [hsum_split, hsub, pow_succ]
  change (∑ t : Fin m → ZMod 2, Φ (joinPrefixSuffix hk (snocPrefix pref 0) t) +
      ∑ t : Fin m → ZMod 2, Φ (joinPrefixSuffix hk (snocPrefix pref 1) t)) / ((2 : ℝ) ^ m * 2) =
    ((∑ t : Fin m → ZMod 2, Φ (joinPrefixSuffix hk (snocPrefix pref 0) t)) / (2 : ℝ) ^ m +
     (∑ t : Fin m → ZMod 2, Φ (joinPrefixSuffix hk (snocPrefix pref 1) t)) / (2 : ℝ) ^ m) / 2
  ring

/-- Deterministic bit-by-bit conditional-expectation prefix constructor: at bit `k`, picks whichever
of `0` or `1` minimizes the conditional expectation of `Φ`. -/
noncomputable def derandTargetPrefix {N : ℕ} (Φ : (Fin N → ZMod 2) → ℝ) :
    ∀ (k : ℕ), k ≤ N → (Fin k → ZMod 2)
  | 0, _ => Fin.elim0
  | k + 1, hk =>
      let prev := derandTargetPrefix Φ k (Nat.le_of_succ_le hk)
      let bit : ZMod 2 :=
        if condExpSuffix Φ (k + 1) hk (snocPrefix prev 0) ≤
           condExpSuffix Φ (k + 1) hk (snocPrefix prev 1)
        then 0 else 1
      snocPrefix prev bit

/-- Deterministic conditional-expectation target `y* ∈ {0, 1}^N` minimizing `Φ`. -/
noncomputable def derandTarget {N : ℕ} (Φ : (Fin N → ZMod 2) → ℝ) : Fin N → ZMod 2 :=
  derandTargetPrefix Φ N (le_refl N)

theorem derandTargetPrefix_le_exp {N : ℕ} (Φ : (Fin N → ZMod 2) → ℝ) :
    ∀ (k : ℕ) (hk : k ≤ N),
      condExpSuffix Φ k hk (derandTargetPrefix Φ k hk) ≤
        (∑ y : Fin N → ZMod 2, Φ y) / (2 : ℝ) ^ N
  | 0, _ => by
      rw [derandTargetPrefix, condExpSuffix_zero]
  | k + 1, hk => by
      have hih := derandTargetPrefix_le_exp Φ k (Nat.le_of_succ_le hk)
      have hstep := condExpSuffix_step Φ hk (derandTargetPrefix Φ k (Nat.le_of_succ_le hk))
      dsimp only [derandTargetPrefix]
      split_ifs with hle
      · linarith
      · linarith

/-- **Exact Conditional-Expectation Monotonicity (`derandTarget_le_exp`):**
The deterministic bit-by-bit target `derandTarget Φ` unconditionally achieves potential
`Φ (derandTarget Φ) ≤ 𝔼_y [Φ y]`. -/
theorem derandTarget_le_exp {N : ℕ} (Φ : (Fin N → ZMod 2) → ℝ) :
    Φ (derandTarget Φ) ≤ (∑ y : Fin N → ZMod 2, Φ y) / (2 : ℝ) ^ N := by
  have h := derandTargetPrefix_le_exp Φ N (le_refl N)
  rwa [condExpSuffix_full] at h

/-- **Deterministic Spectral Kikuchi Target Algorithm (`derandKikuchiTarget`):**
Constructs a specific target `y* : Fin N → ZMod 2` bit-by-bit by minimizing the conditional
expectation of the Schatten-`2p` trace potential `Tr(K(G, y)^{2p})`. -/
noncomputable def derandKikuchiTarget {m N : ℕ} {G : QuadPrinter m N}
    (F : KikuchiPinFamily G) (p : ℕ) : Fin N → ZMod 2 :=
  derandTarget (fun y => schattenTrace (F.K y) p)

/-- **CONDITIONAL-EXPECTATION / TRACE-METHOD DERANDOMIZATION THEOREM
(`exists_target_spectral_avoid_of_trace_bound`):**
Let `F : KikuchiPinFamily G` be ANY symmetric Kikuchi matrix family for `G : QuadPrinter m N`,
and `1 ≤ p`. If the expected Schatten-`2p` trace over random `y ∈ {0, 1}^N` satisfies
`𝔼_y [Tr(K(G, y)^{2p})] < N^{2p}`, then the **deterministic** conditional-expectation algorithm
`y* := derandKikuchiTarget F p` unconditionally satisfies:
1. `∃ B < (N : ℝ), 0 ≤ B ∧ HasOpNormLe (F.K y*) B` (`‖K(G, y*)‖_op < N`),
2. `Nonempty (SpectralAvoidCert G y*)`,
3. `G.Avoids y*`, AND
4. `AvoidsRange (quadPrinterToBoolCircuit G) (fun i => f2ToBool (y* i))`! -/
theorem exists_target_spectral_avoid_of_trace_bound {m N p : ℕ} {G : QuadPrinter m N}
    (F : KikuchiPinFamily G) (hp : 1 ≤ p)
    (hTrace : ((∑ y : Fin N → ZMod 2, schattenTrace (F.K y) p) / (2 : ℝ) ^ N) < (N : ℝ) ^ (2 * p)) :
    let yStar := derandKikuchiTarget F p
    (∃ B : ℝ, 0 ≤ B ∧ B < (N : ℝ) ∧ HasOpNormLe (F.K yStar) B) ∧
    Nonempty (SpectralAvoidCert G yStar) ∧
    G.Avoids yStar ∧
    AvoidsRange (quadPrinterToBoolCircuit G) (fun i => f2ToBool (yStar i)) := by
  intro yStar
  have hle : schattenTrace (F.K yStar) p ≤
      (∑ y : Fin N → ZMod 2, schattenTrace (F.K y) p) / (2 : ℝ) ^ N :=
    derandTarget_le_exp (fun y => schattenTrace (F.K y) p)
  have hlt : schattenTrace (F.K yStar) p < (N : ℝ) ^ (2 * p) := lt_of_le_of_lt hle hTrace
  obtain ⟨B, hB_nn, hB_lt, hOp, _⟩ :=
    opNorm_lt_of_schattenTrace_lt (F.K yStar) (F.K_isSymm yStar) hp (Nat.cast_nonneg N) hlt
  let cert : SpectralAvoidCert G yStar :=
    SpectralAvoidCert.ofOpNorm F.I F.hNonempty (F.K yStar) (F.K_isSymm yStar) B
      (F.K_rep yStar) hOp hB_lt
  have hAv : G.Avoids yStar := spectralAvoidCert_sound cert
  exact ⟨⟨B, hB_nn, hB_lt, hOp⟩, ⟨cert⟩, hAv, (quadPrinter_avoids_iff_avoidsRange G yStar).mp hAv⟩

/-- **Scaled-Kikuchi Trace-Method Derandomization Corollary
(`exists_target_spectral_avoid_of_scaled_trace_bound`):**
Exact equivalent form for the `|I|`-scaled Kikuchi matrix `M(G, y) := |I| • K(G, y)`:
if `𝔼_y [Tr((|I| • K(G, y))^{2p})] < (|I| · N)^{2p}`, then `y* := derandKikuchiTarget F p`
achieves `‖K(G, y*)‖_op < N` and unconditionally proves `G.Avoids y*`! -/
theorem exists_target_spectral_avoid_of_scaled_trace_bound {m N p : ℕ} {G : QuadPrinter m N}
    (F : KikuchiPinFamily G) (hp : 1 ≤ p)
    (hTrace :
      ((∑ y : Fin N → ZMod 2, schattenTrace ((F.I.card : ℝ) • F.K y) p) / (2 : ℝ) ^ N) <
        ((F.I.card : ℝ) * (N : ℝ)) ^ (2 * p)) :
    let yStar := derandKikuchiTarget F p
    (∃ B : ℝ, 0 ≤ B ∧ B < (N : ℝ) ∧ HasOpNormLe (F.K yStar) B) ∧
    Nonempty (SpectralAvoidCert G yStar) ∧
    G.Avoids yStar ∧
    AvoidsRange (quadPrinterToBoolCircuit G) (fun i => f2ToBool (yStar i)) := by
  have hpos : (0 : ℝ) < (F.I.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr F.hNonempty)
  have hpow_pos : (0 : ℝ) < (F.I.card : ℝ) ^ (2 * p) := pow_pos hpos (2 * p)
  have hscale : ∀ y : Fin N → ZMod 2,
      schattenTrace ((F.I.card : ℝ) • F.K y) p =
        (F.I.card : ℝ) ^ (2 * p) * schattenTrace (F.K y) p := by
    intro y
    unfold schattenTrace
    rw [smul_pow, Matrix.trace_smul, smul_eq_mul]
  simp_rw [hscale, ← Finset.mul_sum, mul_div_assoc, mul_pow] at hTrace
  have hTrace' : ((∑ y : Fin N → ZMod 2, schattenTrace (F.K y) p) / (2 : ℝ) ^ N) <
      (N : ℝ) ^ (2 * p) := lt_of_mul_lt_mul_left hTrace (le_of_lt hpow_pos)
  exact exists_target_spectral_avoid_of_trace_bound F hp hTrace'

/-- **Exact Rademacher Cross-Term Cancellation (`rademacher_expected_trace_sq`):**
For ANY `KikuchiPinFamily G`, the expected Schatten-`2` trace `𝔼_y [Tr(K(G, y)^2)]` over uniform
`y ∈ {0, 1}^N` equals the exact sum of individual pin squared Frobenius norms `∑ i, Tr(A_i^2)`. -/
theorem rademacher_expected_trace_sq {m N : ℕ} {G : QuadPrinter m N} (F : KikuchiPinFamily G) :
    ((∑ y : Fin N → ZMod 2, schattenTrace (F.K y) 1) / (2 : ℝ) ^ N) =
      ∑ i : Fin N, Matrix.trace (F.pinMat i * F.pinMat i) := by
  have hexp_prod : ∀ i j : Fin N,
      (∑ y : Fin N → ZMod 2, f2Sign (y i) * f2Sign (y j)) =
        if i = j then (2 : ℝ) ^ N else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp [f2Sign_mul_self, Fintype.card_fin, ZMod.card]
    · simp only [hij, ↓reduceIte]
      let flip : (Fin N → ZMod 2) → (Fin N → ZMod 2) := fun y => Function.update y i (y i + 1)
      have hinv : Function.Involutive flip := by
        intro y; funext k
        by_cases hk : k = i
        · subst hk; simp [flip, add_assoc, f2_add_self]
        · simp [flip, hk]
      have hneg : ∀ y : Fin N → ZMod 2,
          f2Sign (flip y i) * f2Sign (flip y j) = -(f2Sign (y i) * f2Sign (y j)) := by
        intro y
        have hji : j ≠ i := Ne.symm hij
        simp only [flip, Function.update_self, Function.update_of_ne hji, f2Sign_add, f2Sign_one]
        ring
      have h1 : (∑ y : Fin N → ZMod 2, f2Sign (y i) * f2Sign (y j)) =
          ∑ y : Fin N → ZMod 2, f2Sign (flip y i) * f2Sign (flip y j) :=
        (Equiv.sum_comp hinv.toPerm _).symm
      have h2 : (∑ y : Fin N → ZMod 2, f2Sign (flip y i) * f2Sign (flip y j)) =
          -(∑ y : Fin N → ZMod 2, f2Sign (y i) * f2Sign (y j)) := by
        simp_rw [hneg, Finset.sum_neg_distrib]
      linarith
  have htr_y : ∀ y : Fin N → ZMod 2,
      schattenTrace (F.K y) 1 =
        ∑ i : Fin N, ∑ j : Fin N,
          (f2Sign (y i) * f2Sign (y j)) * Matrix.trace (F.pinMat i * F.pinMat j) := by
    intro y
    unfold schattenTrace KikuchiPinFamily.K
    rw [mul_one, sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Matrix.trace_sum, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_smul, smul_eq_mul, mul_assoc]
  simp_rw [htr_y]
  rw [Finset.sum_comm]
  trans ((∑ i : Fin N, ∑ j : Fin N,
      (∑ y : Fin N → ZMod 2, f2Sign (y i) * f2Sign (y j)) *
        Matrix.trace (F.pinMat i * F.pinMat j)) / (2 : ℝ) ^ N)
  · congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
  · simp_rw [hexp_prod, ite_mul, zero_mul]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
    exact mul_div_cancel_left₀ _ (by positivity : (2 : ℝ) ^ N ≠ 0)

/-- **Concrete Non-Vacuous Trace-Method Instantiation (`derandKikuchiTarget_nonvacuous_example`):**
Exhibits an explicit stretching printer `G : QuadPrinter 2 5` and symmetric Kikuchi family `F`
on `I = {∅, {0}, {1}, {0, 1}}` (`|I| = 4`) whose expected Schatten-`2` trace equals
`5 * 4 = 20 < 25 = 5 ^ 2`, firing `exists_target_spectral_avoid_of_trace_bound` non-vacuously! -/
theorem derandKikuchiTarget_nonvacuous_example :
    ∃ (G : QuadPrinter 2 5) (F : KikuchiPinFamily G),
      ((∑ y : Fin 5 → ZMod 2, schattenTrace (F.K y) 1) / (2 : ℝ) ^ 5) < (5 : ℝ) ^ (2 * 1) ∧
      let yStar := derandKikuchiTarget F 1
      (∃ B : ℝ, 0 ≤ B ∧ B < 5 ∧ HasOpNormLe (F.K yStar) B) ∧
      Nonempty (SpectralAvoidCert G yStar) ∧
      G.Avoids yStar := by
  let G : QuadPrinter 2 5 :=
    { constBit := ![0, 0, 0, 0, 0]
      lin := ![ ![1, 0], ![0, 1], ![1, 1], ![1, 0], ![0, 1] ]
      quad := fun _ _ _ => 0 }
  let pinSet : Fin 5 → Finset (Fin 2) := ![ {0}, {1}, {0, 1}, {0}, {1} ]
  let I : Finset (Finset (Fin 2)) := Finset.univ
  have hI_card : I.card = 4 := by decide
  have hI_ne : I.Nonempty := ⟨∅, Finset.mem_univ _⟩
  let A : Fin 5 → Matrix I I ℝ := fun i S T =>
    if S.1 ∆ T.1 = pinSet i then 1 else 0
  have hSymm : ∀ i : Fin 5, (A i).IsSymm := by
    intro i; ext S T
    change (if T.1 ∆ S.1 = pinSet i then (1 : ℝ) else 0) =
      if S.1 ∆ T.1 = pinSet i then 1 else 0
    rw [symmDiff_comm]
  have hGeval : ∀ (i : Fin 5) (x : Fin 2 → ZMod 2),
      f2Sign (G.eval x i) = walshSign (pinSet i) x := by
    intro i x
    have hup : upperPairs 2 = {(0, 1)} := by decide
    fin_cases i <;>
      simp [QuadPrinter.eval, G, pinSet, hup, Fin.sum_univ_two, walshSign, f2Sign_add]
  have hRep : ∀ (i : Fin 5) (x : Fin 2 → ZMod 2),
      quadForm (A i) (liftVec I x) = (I.card : ℝ) * f2Sign (G.eval x i) := by
    intro i x
    rw [hGeval i x]
    unfold quadForm
    have hinner : ∀ S : I,
        (∑ T : I, liftVec I x S * A i S T * liftVec I x T) = walshSign (pinSet i) x := by
      intro S
      let T₀ : I := ⟨S.1 ∆ pinSet i, Finset.mem_univ _⟩
      rw [Finset.sum_eq_single T₀]
      · have hsd : S.1 ∆ T₀.1 = pinSet i := by
          dsimp [T₀]; rw [symmDiff_symmDiff_cancel_left]
        simp only [A, hsd, ↓reduceIte, mul_one, liftVec]
        rw [walshSign_mul, hsd]
      · intro T _ hne
        have hsd : S.1 ∆ T.1 ≠ pinSet i := by
          intro heq
          apply hne
          apply Subtype.ext
          dsimp [T₀]
          rw [← heq, symmDiff_symmDiff_cancel_left]
        simp [A, hsd]
      · intro h; exact (h (Finset.mem_univ T₀)).elim
    simp_rw [hinner]
    simp [Finset.sum_const]
  let F : KikuchiPinFamily G := ⟨I, hI_ne, A, hSymm, hRep⟩
  have hTr_pin : ∀ i : Fin 5, Matrix.trace (F.pinMat i * F.pinMat i) = 4 := by
    intro i
    simp only [Matrix.trace, Matrix.diag_apply]
    have hdiag : ∀ S : I, (F.pinMat i * F.pinMat i) S S = 1 := by
      intro S
      let T₀ : I := ⟨S.1 ∆ pinSet i, Finset.mem_univ _⟩
      rw [Matrix.mul_apply, Finset.sum_eq_single T₀]
      · have hsd : S.1 ∆ T₀.1 = pinSet i := by
          dsimp [T₀]; rw [symmDiff_symmDiff_cancel_left]
        have hsd2 : T₀.1 ∆ S.1 = pinSet i := by rw [symmDiff_comm, hsd]
        simp [F, A, hsd, hsd2]
      · intro T _ hne
        have hsd : S.1 ∆ T.1 ≠ pinSet i := by
          intro heq; apply hne; apply Subtype.ext
          dsimp [T₀]; rw [← heq, symmDiff_symmDiff_cancel_left]
        simp [F, A, hsd]
      · intro h; exact (h (Finset.mem_univ T₀)).elim
    simp_rw [hdiag]
    simp [Finset.sum_const, F, hI_card]
  have hTrace : ((∑ y : Fin 5 → ZMod 2, schattenTrace (F.K y) 1) / (2 : ℝ) ^ 5) <
      (5 : ℝ) ^ (2 * 1) := by
    rw [rademacher_expected_trace_sq F]
    simp_rw [hTr_pin]
    norm_num
  have hres := exists_target_spectral_avoid_of_trace_bound F (le_refl 1) hTrace
  exact ⟨G, F, hTrace, hres.1, hres.2.1, hres.2.2.1⟩


/-! ## Section 3 — Concrete Strict Separation: Spectral / `ℝ`-SoS Refutation Strictly Beats `𝔽₂` `BeamNull` (`D = 2`) & `SyzygyDeg3` (`D = 3`) -/

/-! ### 3A. Exact `Goldreich4Spec` Real Fourier Degree Bound (`≤ 4`) -/

/-- Every `Goldreich4Spec` pin `i` has `pinSignPoly spec.toPrinter y i - 1` of `totalDegree ≤ 4`,
allowing direct compilation of ANY level-`2` `KikuchiMatrixCert` into a degree-`4`
`SumOfSquaresFloor.SoSRefutation`! -/
theorem goldreich4Spec_pinSignPoly_deg_le_four {m N Δ_Q : ℕ}
    (spec : Goldreich4Spec m N Δ_Q) (y : Fin N → ZMod 2) (i : Fin N) :
    (pinSignPoly spec.toPrinter y i - 1).totalDegree ≤ 4 := by
  have hd := spec.hDistinct i
  have h12 : spec.a₁ i ≠ spec.a₂ i := hd.1
  have h1b : spec.a₁ i ≠ spec.b i := hd.2.1
  have h1c : spec.a₁ i ≠ spec.c i := hd.2.2.1
  have h2b : spec.a₂ i ≠ spec.b i := hd.2.2.2.1
  have h2c : spec.a₂ i ≠ spec.c i := hd.2.2.2.2.1
  have hbc : spec.b i ≠ spec.c i := hd.2.2.2.2.2
  let S1 : Finset (Fin m) := {spec.a₁ i, spec.a₂ i}
  let S2 : Finset (Fin m) := {spec.a₁ i, spec.a₂ i, spec.b i}
  let S3 : Finset (Fin m) := {spec.a₁ i, spec.a₂ i, spec.c i}
  let S4 : Finset (Fin m) := {spec.a₁ i, spec.a₂ i, spec.b i, spec.c i}
  let α : ℝ := f2Sign (spec.constBit i + y i) / 2
  let targetPoly : Poly m :=
    MvPolynomial.C α * monomialS S1 + MvPolynomial.C α * monomialS S2 +
    MvPolynomial.C α * monomialS S3 + MvPolynomial.C (-α) * monomialS S4
  have hEq : pinSignPoly spec.toPrinter y i = targetPoly := by
    let cP : Finset (Fin m) → ℝ := fun S =>
      (∑ x : Fin m → ZMod 2, f2Sign (spec.toPrinter.eval x i + y i) * walshSign S x) / (2 : ℝ) ^ m
    let cT : Finset (Fin m) → ℝ := fun S =>
      (if S = S1 then α else 0) + (if S = S2 then α else 0) +
      (if S = S3 then α else 0) + (if S = S4 then -α else 0)
    have hT_eq : targetPoly = ∑ S : Finset (Fin m), MvPolynomial.C (cT S) * monomialS S := by
      have hterm : ∀ (U : Finset (Fin m)) (c : ℝ),
          MvPolynomial.C c * monomialS U =
            ∑ S : Finset (Fin m), MvPolynomial.C (if S = U then c else 0) * monomialS S := by
        intro U c
        rw [Finset.sum_eq_single U]
        · simp
        · intro S _ hne; simp [hne]
        · intro h; exact (h (Finset.mem_univ U)).elim
      dsimp only [targetPoly]
      rw [hterm S1 α, hterm S2 α, hterm S3 α, hterm S4 (-α),
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun S _ => by simp only [cT, map_add, add_mul]
    have hdiff : pinSignPoly spec.toPrinter y i - targetPoly =
        ∑ S : Finset (Fin m), MvPolynomial.C (cP S - cT S) * monomialS S := by
      unfold pinSignPoly
      rw [hT_eq, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun S _ => by simp only [cP, map_sub, sub_mul]
    have h0 : pinSignPoly spec.toPrinter y i - targetPoly = 0 := by
      rw [hdiff]
      apply multilinear_eq_zero_of_eval_spinVec
      intro x
      rw [← hdiff, map_sub, eval_pinSignPoly]
      have hev : spec.toPrinter.eval x i =
          spec.constBit i + x (spec.a₁ i) + x (spec.a₂ i) + x (spec.b i) * x (spec.c i) :=
        spec.eval_eq x i
      rw [hev]
      have hrearr :
          spec.constBit i + x (spec.a₁ i) + x (spec.a₂ i) + x (spec.b i) * x (spec.c i) + y i =
          (spec.constBit i + y i) + x (spec.a₁ i) + x (spec.a₂ i) + x (spec.b i) * x (spec.c i) := by
        ring
      rw [hrearr, goldreich4_pin_sign_expansion (spec.constBit i + y i) _ _ _ _
        h12 h1b h1c h2b h2c hbc x]
      simp only [targetPoly, map_add, map_mul, MvPolynomial.eval_C, eval_monomialS_spinVec,
        α, S1, S2, S3, S4]
      ring
    exact sub_eq_zero.mp h0
  rw [hEq]
  refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le ?_ (by simp))
  have hcard1 : S1.card ≤ 4 := by
    dsimp [S1]; exact le_trans (Finset.card_insert_le _ _) (by simp)
  have hcard2 : S2.card ≤ 4 := by
    dsimp [S2]; exact le_trans (Finset.card_insert_le _ _) (by
      have := Finset.card_insert_le (spec.a₂ i) {spec.b i}; simp at this ⊢; omega)
  have hcard3 : S3.card ≤ 4 := by
    dsimp [S3]; exact le_trans (Finset.card_insert_le _ _) (by
      have := Finset.card_insert_le (spec.a₂ i) {spec.c i}; simp at this ⊢; omega)
  have hcard4 : S4.card ≤ 4 := by
    dsimp [S4]
    have h1 := Finset.card_insert_le (spec.a₁ i) {spec.a₂ i, spec.b i, spec.c i}
    have h2 := Finset.card_insert_le (spec.a₂ i) {spec.b i, spec.c i}
    have h3 := Finset.card_insert_le (spec.b i) {spec.c i}
    simp at h3; omega
  dsimp only [targetPoly]
  refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
  · refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
      · exact le_trans (poly_totalDegree_C_mul_le _ _) (le_trans (totalDegree_monomialS_le S1) hcard1)
      · exact le_trans (poly_totalDegree_C_mul_le _ _) (le_trans (totalDegree_monomialS_le S2) hcard2)
    · exact le_trans (poly_totalDegree_C_mul_le _ _) (le_trans (totalDegree_monomialS_le S3) hcard3)
  · exact le_trans (poly_totalDegree_C_mul_le _ _) (le_trans (totalDegree_monomialS_le S4) hcard4)

/-! ### 3B. Explicit 100% Kernel-Checked Level-2 Spectral Kikuchi Certificate on `sepDeg4Goldreich4` -/

/-- Canonical enumeration of the `22` character subsets `S ∈ subsetsLe 6 2` (`|S| ≤ 2`). -/
def sepBasis (i : Fin 22) : Finset (Fin 6) :=
  match i.val with
  | 0  => ∅
  | 1  => {0}
  | 2  => {1}
  | 3  => {2}
  | 4  => {3}
  | 5  => {4}
  | 6  => {5}
  | 7  => {0, 1}
  | 8  => {0, 2}
  | 9  => {0, 3}
  | 10 => {0, 4}
  | 11 => {0, 5}
  | 12 => {1, 2}
  | 13 => {1, 3}
  | 14 => {1, 4}
  | 15 => {1, 5}
  | 16 => {2, 3}
  | 17 => {2, 4}
  | 18 => {2, 5}
  | 19 => {3, 4}
  | 20 => {3, 5}
  | _  => {4, 5}

/-- 6-bit bitmask of each basis element `sepBasis i` for instant kernel XOR verification. -/
def sepBasisMask (i : Fin 22) : Nat :=
  match i.val with
  | 0  => 0
  | 1  => 1
  | 2  => 2
  | 3  => 4
  | 4  => 8
  | 5  => 16
  | 6  => 32
  | 7  => 3
  | 8  => 5
  | 9  => 9
  | 10 => 17
  | 11 => 33
  | 12 => 6
  | 13 => 10
  | 14 => 18
  | 15 => 34
  | 16 => 12
  | 17 => 20
  | 18 => 36
  | 19 => 24
  | 20 => 40
  | _  => 48

theorem sepBasis_injective : Function.Injective sepBasis := by
  decide

theorem sepBasis_mem_subsetsLe (i : Fin 22) : sepBasis i ∈ subsetsLe 6 2 := by
  revert i; decide

theorem sepBasis_surj_subsetsLe : ∀ S ∈ subsetsLe 6 2, ∃ i : Fin 22, sepBasis i = S := by
  decide

theorem sepBasis_card_subsetsLe : (subsetsLe 6 2).card = 22 := by
  decide

/-- Exact integer symmetric level-2 Kikuchi matrix `K_int = 4 * K` on `sepDeg4Goldreich4`
(`sepDeg4Target = ![0, 0, 1, 1, 1, 0, 0]`), with ALL entries in `[-10, 10]`! -/
def sepKRows : Array (Array ℤ) := #[
  #[ 0, -1,  0, -1,  0,  0, -1,  0,  1,  0,  0,  0,  0, -1, -1, -4, -4,  0,  8,  1,  3, -1],
  #[-1,  0,  0,  1,  0,  0,  1,  0, -2,  1,  1, -2,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0],
  #[ 0,  0,  0,  0, -1, -1, -3,  0,  0,  0,  0,  0, -1,  2,  1, -1,  0,  0,  7, -1,  8,  0],
  #[-1,  1,  0,  0, -3,  1,  7,  0,  0,  0,  0,  0,  0,  0,  0,  8, -1, -2,  1, -7,  7,  7],
  #[ 0,  0, -1, -3,  0,  0,  5,  0,  0,  0,  0,  0,  0,  0,  0,  7,  1, -7,  8,  0,  2, -7],
  #[ 0,  0, -1,  1,  0,  0,  1,  0,  0,  0,  0,  0,  0,  1,  0,  0, -8,  1,  8, -1, -8,  1],
  #[-1,  1, -3,  7,  5,  1,  0,  0,  0,  0,  0,  1,  7,  7,  0,  0,  7,  7,  2, -7, -1,  0],
  #[ 0,  0,  0,  0,  0,  0,  0,  0,  0, -1, -1, -4,  0,  0,  0,  0,  0,  0,  0,  0, -7,  0],
  #[ 1, -2,  0,  0,  0,  0,  0,  0,  0, -4, -1, 10,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0],
  #[ 0,  1,  0,  0,  0,  0,  0, -1, -4,  0,  2,  3,  0,  0,  0, -7, -1,  0,  0,  0, -1,  7],
  #[ 0,  1,  0,  0,  0,  0,  0, -1, -1,  2,  0, -1,  0,  0,  0,  0,  0,  0,  0,  0,  8,  0],
  #[ 0, -2,  0,  0,  0,  0,  1, -4, 10,  3, -1,  0,  0, -8,  0,  0,  0,  0, -1,  7,  0,  0],
  #[ 0,  0, -1,  0,  0,  0,  7,  0,  0,  0,  0,  0,  0, -5, -1,  7,  1,  1, -3,  1, -7, -7],
  #[-1,  0,  2,  0,  0,  1,  7,  0,  0,  0,  0, -8, -5,  0,  1,  2,  0, -1, -8,  0, -4,  0],
  #[-1,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0, -1,  1,  0, -1,  0,  0, -8,  0,  0, -4],
  #[-4,  0, -1,  8,  7,  0,  0,  0,  0, -7,  0,  0,  7,  2, -1,  0, -7, -7,  0,  0,  2,  2],
  #[-4,  0,  0, -1,  1, -8,  7,  0,  0, -1,  0,  0,  1,  0,  0, -7,  0, -2,  5,  1,  6,  7],
  #[ 0,  0,  0, -2, -7,  1,  7,  0,  0,  0,  0,  0,  1, -1,  0, -7, -2,  0,  1, -3,  7,  6],
  #[ 8,  0,  7,  1,  8,  8,  2,  0,  0,  0,  0, -1, -3, -8, -8,  0,  5,  1,  0,  8, -3,  0],
  #[ 1,  0, -1, -7,  0, -1, -7,  0,  0,  0,  0,  7,  1,  0,  0,  0,  1, -3,  8,  0,  1,  4],
  #[ 3,  0,  8,  7,  2, -8, -1, -7,  0, -1,  8,  0, -7, -4,  0,  2,  6,  7, -3,  1,  0, -2],
  #[-1,  0,  0,  7, -7,  1,  0,  0,  0,  7,  0,  0, -7,  0, -4,  2,  7,  6,  0,  4, -2,  0]
]

/-- Exact upper-triangular integer Cholesky factor `sepRInt` (all entries in `[-33, 59]`) such
that `144 * (27 * I - sepKInt) - sepRIntᵀ * sepRInt` is strictly diagonally dominant (margin `≥ 20`),
certifying `λ_max(K) ≤ 27 / 4 = 6.75 < 7`! -/
def sepRRows : Array (Array ℤ) := #[
  #[59,  2,  0,  2,  0,  0,  2,  0, -2,  0,  0,  0,  0,  2,  2, 10, 10,  0,-19, -2, -7,  2],
  #[ 0, 59,  0, -3,  0,  0, -3,  0,  5, -2, -2,  5,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0],
  #[ 0,  0, 59,  0,  2,  2,  7,  0,  0,  0,  0,  0,  2, -5, -2,  2,  0,  0,-17,  2,-19,  0],
  #[ 0,  0,  0, 59,  7, -2,-17,  0,  0,  0,  0,  0,  0,  0,  0,-20,  2,  5, -2, 17,-17,-17],
  #[ 0,  0,  0,  0, 59,  0,-10,  0,  0,  0,  0,  0,  0,  0,  0,-15, -3, 17,-19, -2, -2, 19],
  #[ 0,  0,  0,  0,  0, 59, -3,  0,  0,  0,  0,  0,  0, -2,  0, -1, 20, -2,-19,  3, 20, -3],
  #[ 0,  0,  0,  0,  0,  0, 55,  0,  0,  0,  0, -2,-19,-18,  0,-10,-17,-14, -7, 23,  1, -2],
  #[ 0,  0,  0,  0,  0,  0,  0, 59,  0,  2,  2, 10,  0,  0,  0,  0,  0,  0,  0,  0, 17,  0],
  #[ 0,  0,  0,  0,  0,  0,  0,  0, 59, 10,  3,-25,  0,  0,  0,  1,  1,  0, -1,  0,  0,  0],
  #[ 0,  0,  0,  0,  0,  0,  0,  0,  0, 58, -6, -3,  0,  0,  0, 17,  2,  0,  0,  0,  2,-17],
  #[ 0,  0,  0,  0,  0,  0,  0,  0,  0,  0, 59,  3,  0,  0,  0,  2,  0,  0,  0,  0,-20, -2],
  #[ 0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0, 53, -1, 21,  0,  1,  0, -1,  2,-18, -2, -1],
  #[ 0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0, 56,  7,  3,-21, -8, -7,  6,  5, 19, 17],
  #[ 0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0, 52, -3, -7, -4, -1, 17, 15,  9, -3],
  #[ 0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0, 59,  3,  0,  0, 20,  1, -1,  9],
  #[ 0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0, 44, 12, 24,  0, 17, -1,  5],
  #[ 0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0, 50, -4, -4,  1,-18,-16],
  #[ 0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0, 49,  1,  7,-15,-25],
  #[ 0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0, 37,-33, -1,  1],
  #[ 0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0, 25, -2, -4],
  #[ 0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0, 27,-32],
  #[ 0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0, 14]
]

def sepKInt (i j : Fin 22) : ℤ := (sepKRows.getD i.val #[]).getD j.val 0
def sepRInt (i j : Fin 22) : ℤ := (sepRRows.getD i.val #[]).getD j.val 0

/-- Integer residual matrix `E_int = 144 * (27 * I - sepKInt) - sepRIntᵀ * sepRInt`. -/
def sepEInt (i j : Fin 22) : ℤ :=
  144 * ((if i = j then (27 : ℤ) else 0) - sepKInt i j) -
    ∑ k : Fin 22, sepRInt k i * sepRInt k j

theorem sepKInt_symm : ∀ i j : Fin 22, sepKInt i j = sepKInt j i := by
  decide

theorem sepEInt_symm : ∀ i j : Fin 22, sepEInt i j = sepEInt j i := by
  decide

theorem sepEInt_diagDom :
    ∀ i : Fin 22, (∑ j : Fin 22, if j = i then (0 : ℤ) else |sepEInt i j|) ≤ sepEInt i i := by
  decide

/-- Exact integer Fourier coefficients of `2 * quadAgreementScore sepDeg4Goldreich4 sepDeg4Target`
for each 6-bit subset mask `mask : Nat`. -/
def sepFourier2 (mask : Nat) : ℤ :=
  match mask with
  | 12 => -1
  | 28 => -1
  | 34 => -1
  | 36 => 2
  | 38 => 1
  | 40 => 1
  | 42 => 1
  | 43 => -1
  | 44 => 1
  | 46 => -1
  | 52 => 1
  | 54 => -1
  | 56 => -1
  | 57 => 1
  | 60 => 1
  | _  => 0

/-- Exact algebraic XOR-sum representation identity over `ℤ` (kernel-checked for all `64`
character subsets `C ⊆ Fin 6`, ZERO `2^m` enumeration!):
`∑_{i, j : Fin 22, mask_i ⊕ mask_j = C} sepKInt i j = 44 * sepFourier2 C`. -/
theorem sepKInt_xor_sum :
    ∀ c : Fin 64,
      (∑ i : Fin 22, ∑ j : Fin 22,
        if (sepBasisMask i ^^^ sepBasisMask j) = c.val then sepKInt i j else 0) =
      44 * sepFourier2 c.val := by
  intro c
  fin_cases c <;> decide

def maskToFinset (c : Fin 64) : Finset (Fin 6) :=
  Finset.univ.filter fun j : Fin 6 => ((c.val >>> j.val) &&& 1) = 1

theorem maskToFinset_symmDiff (i j : Fin 22) :
    sepBasis i ∆ sepBasis j =
      maskToFinset ⟨sepBasisMask i ^^^ sepBasisMask j, by revert i j; decide⟩ := by
  revert i j; decide

/-- Exact real Fourier expansion of `quadAgreementScore sepDeg4Goldreich4 sepDeg4Target x`. -/
theorem sepDeg4_agreementScore_eq_fourier (x : Fin 6 → ZMod 2) :
    quadAgreementScore sepDeg4Goldreich4 sepDeg4Target x =
      ∑ c : Fin 64, ((sepFourier2 c.val : ℝ) / 2) * walshSign (maskToFinset c) x := by
  unfold quadAgreementScore
  rw [Fin.sum_univ_seven]
  have hpin : ∀ i : Fin 7,
      f2Sign (sepDeg4Goldreich4.eval x i + sepDeg4Target i) =
      (f2Sign (sepDeg4Target i) / 2) *
        (walshSign ({sepDeg4Goldreich4Spec.a₁ i, sepDeg4Goldreich4Spec.a₂ i} : Finset (Fin 6)) x +
         walshSign ({sepDeg4Goldreich4Spec.a₁ i, sepDeg4Goldreich4Spec.a₂ i, sepDeg4Goldreich4Spec.b i} : Finset (Fin 6)) x +
         walshSign ({sepDeg4Goldreich4Spec.a₁ i, sepDeg4Goldreich4Spec.a₂ i, sepDeg4Goldreich4Spec.c i} : Finset (Fin 6)) x -
         walshSign ({sepDeg4Goldreich4Spec.a₁ i, sepDeg4Goldreich4Spec.a₂ i, sepDeg4Goldreich4Spec.b i, sepDeg4Goldreich4Spec.c i} : Finset (Fin 6)) x) := by
    intro i
    have hd := sepDeg4Goldreich4Spec.hDistinct i
    have hev := sepDeg4Goldreich4Spec.eval_eq x i
    change f2Sign (sepDeg4Goldreich4Spec.toPrinter.eval x i + sepDeg4Target i) = _
    rw [hev]
    have hc0 : sepDeg4Goldreich4Spec.constBit i = 0 := by fin_cases i <;> rfl
    rw [hc0, zero_add]
    have hrearr :
        x (sepDeg4Goldreich4Spec.a₁ i) + x (sepDeg4Goldreich4Spec.a₂ i) +
          x (sepDeg4Goldreich4Spec.b i) * x (sepDeg4Goldreich4Spec.c i) + sepDeg4Target i =
        sepDeg4Target i + x (sepDeg4Goldreich4Spec.a₁ i) + x (sepDeg4Goldreich4Spec.a₂ i) +
          x (sepDeg4Goldreich4Spec.b i) * x (sepDeg4Goldreich4Spec.c i) := by ring
    rw [hrearr]
    exact goldreich4_pin_sign_expansion (sepDeg4Target i) _ _ _ _
      hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2 x
  simp_rw [hpin]
  let nz : Finset (Fin 64) :=
    {(12 : Fin 64), 28, 34, 36, 38, 40, 42, 43, 44, 46, 52, 54, 56, 57, 60}
  have hsupp : ∀ c : Fin 64, sepFourier2 c.val ≠ 0 → c ∈ nz := by
    decide
  have hrhs : (∑ c : Fin 64, ((sepFourier2 c.val : ℝ) / 2) * walshSign (maskToFinset c) x) =
      ∑ c ∈ nz, ((sepFourier2 c.val : ℝ) / 2) * walshSign (maskToFinset c) x := by
    symm
    refine Finset.sum_subset (Finset.subset_univ nz) fun c _ hnot => ?_
    have h0 : sepFourier2 c.val = 0 := by
      by_contra hne; exact hnot (hsupp c hne)
    simp [h0]
  rw [hrhs]
  have hsum_nz :
      (∑ c ∈ nz, ((sepFourier2 c.val : ℝ) / 2) * walshSign (maskToFinset c) x) =
        (-1 / 2) * walshSign (maskToFinset (12 : Fin 64)) x +
        (-1 / 2) * walshSign (maskToFinset (28 : Fin 64)) x +
        (-1 / 2) * walshSign (maskToFinset (34 : Fin 64)) x +
        (2 / 2)  * walshSign (maskToFinset (36 : Fin 64)) x +
        (1 / 2)  * walshSign (maskToFinset (38 : Fin 64)) x +
        (1 / 2)  * walshSign (maskToFinset (40 : Fin 64)) x +
        (1 / 2)  * walshSign (maskToFinset (42 : Fin 64)) x +
        (-1 / 2) * walshSign (maskToFinset (43 : Fin 64)) x +
        (1 / 2)  * walshSign (maskToFinset (44 : Fin 64)) x +
        (-1 / 2) * walshSign (maskToFinset (46 : Fin 64)) x +
        (1 / 2)  * walshSign (maskToFinset (52 : Fin 64)) x +
        (-1 / 2) * walshSign (maskToFinset (54 : Fin 64)) x +
        (-1 / 2) * walshSign (maskToFinset (56 : Fin 64)) x +
        (1 / 2)  * walshSign (maskToFinset (57 : Fin 64)) x +
        (1 / 2)  * walshSign (maskToFinset (60 : Fin 64)) x := by
    simp only [nz]
    norm_num [sepFourier2]
    ring
  rw [hsum_nz]
  have hm12 : maskToFinset (12 : Fin 64) = ({2, 3} : Finset (Fin 6)) := by decide
  have hm28 : maskToFinset (28 : Fin 64) = ({2, 3, 4} : Finset (Fin 6)) := by decide
  have hm34 : maskToFinset (34 : Fin 64) = ({1, 5} : Finset (Fin 6)) := by decide
  have hm36 : maskToFinset (36 : Fin 64) = ({2, 5} : Finset (Fin 6)) := by decide
  have hm38 : maskToFinset (38 : Fin 64) = ({2, 5, 1} : Finset (Fin 6)) := by decide
  have hm40 : maskToFinset (40 : Fin 64) = ({3, 5} : Finset (Fin 6)) := by decide
  have hm42 : maskToFinset (42 : Fin 64) = ({3, 5, 1} : Finset (Fin 6)) := by decide
  have hm43 : maskToFinset (43 : Fin 64) = ({3, 5, 0, 1} : Finset (Fin 6)) := by decide
  have hm44 : maskToFinset (44 : Fin 64) = ({3, 5, 2} : Finset (Fin 6)) := by decide
  have hm46 : maskToFinset (46 : Fin 64) = ({3, 5, 1, 2} : Finset (Fin 6)) := by decide
  have hm52 : maskToFinset (52 : Fin 64) = ({2, 5, 4} : Finset (Fin 6)) := by decide
  have hm54 : maskToFinset (54 : Fin 64) = ({2, 5, 1, 4} : Finset (Fin 6)) := by decide
  have hm56 : maskToFinset (56 : Fin 64) = ({3, 5, 4} : Finset (Fin 6)) := by decide
  have hm57 : maskToFinset (57 : Fin 64) = ({3, 5, 0, 4} : Finset (Fin 6)) := by decide
  have hm60 : maskToFinset (60 : Fin 64) = ({2, 3, 4, 5} : Finset (Fin 6)) := by decide
  have heq_38 : ({1, 5, 2} : Finset (Fin 6)) = {2, 5, 1} := by decide
  have heq_42 : ({1, 5, 3} : Finset (Fin 6)) = {3, 5, 1} := by decide
  have heq_44a : ({2, 3, 5} : Finset (Fin 6)) = {3, 5, 2} := by decide
  have heq_44b : ({2, 5, 3} : Finset (Fin 6)) = {3, 5, 2} := by decide
  have heq_46a : ({1, 5, 2, 3} : Finset (Fin 6)) = {3, 5, 1, 2} := by decide
  have heq_46b : ({2, 5, 1, 3} : Finset (Fin 6)) = {3, 5, 1, 2} := by decide
  rw [hm12, hm28, hm34, hm36, hm38, hm40, hm42, hm43, hm44, hm46, hm52, hm54, hm56, hm57, hm60]
  simp only [sepDeg4Goldreich4Spec, sepDeg4Target, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, f2Sign_zero, f2Sign_one, heq_38, heq_42, heq_44a, heq_44b, heq_46a, heq_46b]
  ring

/-- Canonical bijection `Fin 22 ≃ subsetsLe 6 2` via `sepBasis`. -/
noncomputable def sepBasisEquiv : Fin 22 ≃ (subsetsLe 6 2) :=
  Equiv.ofBijective (fun i => ⟨sepBasis i, sepBasis_mem_subsetsLe i⟩)
    ⟨fun _ _ h => sepBasis_injective (congrArg Subtype.val h),
     fun ⟨S, hS⟩ => by
       obtain ⟨i, hi⟩ := sepBasis_surj_subsetsLe S hS
       exact ⟨i, Subtype.ext hi⟩⟩

/-- **Explicit Kernel-Checked Level-2 Spectral Kikuchi Certificate on `sepDeg4Goldreich4`
(`sepDeg4Goldreich4_kikuchiCert`):**
Certifies `λ_max(K) ≤ 27 / 4 = 6.75 < 7` on the 22-element level-2 basis `subsetsLe 6 2`,
where BOTH `BeamNull` (`D = 2`) and `SyzygyDeg3` (`D = 3`) are proved `IsEmpty`! -/
noncomputable def sepDeg4Goldreich4_kikuchiCert :
    KikuchiMatrixCert sepDeg4Goldreich4 sepDeg4Target 2 := by
  let I := subsetsLe 6 2
  let e : Fin 22 ≃ I := sepBasisEquiv
  let K : Matrix I I ℝ := fun S T => (sepKInt (e.symm S) (e.symm T) : ℝ) / 4
  let B : Matrix (Fin 22) I ℝ := fun k S => (sepRInt k (e.symm S) : ℝ) / 24
  let E : Matrix I I ℝ := fun S T => (sepEInt (e.symm S) (e.symm T) : ℝ) / 576
  have hK_symm : K.IsSymm := by
    ext S T
    change (sepKInt (e.symm T) (e.symm S) : ℝ) / 4 = (sepKInt (e.symm S) (e.symm T) : ℝ) / 4
    rw [sepKInt_symm]
  have hE_symm : E.IsSymm := by
    ext S T
    change (sepEInt (e.symm T) (e.symm S) : ℝ) / 576 = (sepEInt (e.symm S) (e.symm T) : ℝ) / 576
    rw [sepEInt_symm]
  have hE_dd : ∀ S : I, (∑ T : I, if T = S then (0 : ℝ) else |E S T|) ≤ E S S := by
    intro S
    rw [← Equiv.sum_comp e]
    have hrew : (∑ j : Fin 22, if e j = S then (0 : ℝ) else |E S (e j)|) =
        (∑ j : Fin 22, if j = e.symm S then (0 : ℝ) else |(sepEInt (e.symm S) j : ℝ)|) / 576 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hiff : e j = S ↔ j = e.symm S := by
        constructor
        · intro h; rw [← h, Equiv.symm_apply_apply]
        · intro h; rw [h, Equiv.apply_symm_apply]
      by_cases hj : j = e.symm S
      · simp [hj]
      · have hne : e j ≠ S := fun h => hj (hiff.mp h)
        simp only [hne, hj, ↓reduceIte, E, Equiv.symm_apply_apply, abs_div]
        norm_num
    rw [hrew]
    dsimp only [E]
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    have hdd_int := sepEInt_diagDom (e.symm S)
    have hcast : ((∑ j : Fin 22, if j = e.symm S then (0 : ℤ) else |sepEInt (e.symm S) j| : ℤ) : ℝ) ≤
        (sepEInt (e.symm S) (e.symm S) : ℝ) := by exact_mod_cast hdd_int
    push_cast at hcast
    convert hcast using 1
  have hDecomp : (1 : ℝ) • (((27 : ℝ) / 4) • (1 : Matrix I I ℝ) - K) = Bᵀ * B + E := by
    ext S T
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply]
    dsimp only [K, B, E]
    have hEq_iff : (S = T) ↔ (e.symm S = e.symm T) := e.symm.injective.eq_iff.symm
    have hEdef : (sepEInt (e.symm S) (e.symm T) : ℝ) =
        144 * ((if e.symm S = e.symm T then (27 : ℝ) else 0) - (sepKInt (e.symm S) (e.symm T) : ℝ)) -
        ∑ k : Fin 22, (sepRInt k (e.symm S) : ℝ) * (sepRInt k (e.symm T) : ℝ) := by
      unfold sepEInt
      push_cast
      split_ifs <;> ring
    rw [hEdef]
    simp only [hEq_iff]
    have hsum_div :
        (∑ k : Fin 22, ((sepRInt k (e.symm S) : ℝ) / 24) * ((sepRInt k (e.symm T) : ℝ) / 24)) =
        (∑ k : Fin 22, (sepRInt k (e.symm S) : ℝ) * (sepRInt k (e.symm T) : ℝ)) / 576 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsum_div]
    split_ifs <;> ring
  have hRep : ∀ x : Fin 6 → ZMod 2,
      quadForm K (liftVec I x) = (I.card : ℝ) * quadAgreementScore sepDeg4Goldreich4 sepDeg4Target x := by
    intro x
    rw [sepBasis_card_subsetsLe, sepDeg4_agreementScore_eq_fourier x]
    unfold quadForm
    rw [← Equiv.sum_comp e]
    simp_rw [← Equiv.sum_comp e]
    have hterm : ∀ i j : Fin 22,
        liftVec I x (e i) * K (e i) (e j) * liftVec I x (e j) =
        ((sepKInt i j : ℝ) / 4) * walshSign (sepBasis i ∆ sepBasis j) x := by
      intro i j
      simp only [K, liftVec, Equiv.symm_apply_apply]
      have hval_i : (e i).1 = sepBasis i := rfl
      have hval_j : (e j).1 = sepBasis j := rfl
      rw [hval_i, hval_j, ← walshSign_mul]
      ring
    simp_rw [hterm]
    -- Group pairs `(i, j)` by their XOR mask `c : Fin 64`!
    have hgroup :
        (∑ i : Fin 22, ∑ j : Fin 22, ((sepKInt i j : ℝ) / 4) * walshSign (sepBasis i ∆ sepBasis j) x) =
        ∑ c : Fin 64,
          ((∑ i : Fin 22, ∑ j : Fin 22,
            if (sepBasisMask i ^^^ sepBasisMask j) = c.val then (sepKInt i j : ℝ) else 0) / 4) *
            walshSign (maskToFinset c) x := by
      have hpt : ∀ i j : Fin 22,
          ((sepKInt i j : ℝ) / 4) * walshSign (sepBasis i ∆ sepBasis j) x =
          ∑ c : Fin 64,
            if (sepBasisMask i ^^^ sepBasisMask j) = c.val then
              ((sepKInt i j : ℝ) / 4) * walshSign (maskToFinset c) x
            else 0 := by
        intro i j
        let c₀ : Fin 64 := ⟨sepBasisMask i ^^^ sepBasisMask j, by revert i j; decide⟩
        rw [Finset.sum_eq_single c₀]
        · simp [c₀, maskToFinset_symmDiff]
        · intro c _ hne
          have hne' : (sepBasisMask i ^^^ sepBasisMask j) ≠ c.val := fun h =>
            hne (Fin.ext h.symm)
          simp [hne']
        · intro h; exact (h (Finset.mem_univ c₀)).elim
      simp_rw [hpt]
      trans (∑ i : Fin 22, ∑ c : Fin 64, ∑ j : Fin 22,
          if (sepBasisMask i ^^^ sepBasisMask j) = c.val then
            ((sepKInt i j : ℝ) / 4) * walshSign (maskToFinset c) x
          else 0)
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_div, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_div, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    rw [hgroup, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hxor : (∑ i : Fin 22, ∑ j : Fin 22,
        if (sepBasisMask i ^^^ sepBasisMask j) = c.val then (sepKInt i j : ℝ) else 0) =
        44 * (sepFourier2 c.val : ℝ) := by
      have hint := sepKInt_xor_sum c
      have hcast : ((∑ i : Fin 22, ∑ j : Fin 22,
          if (sepBasisMask i ^^^ sepBasisMask j) = c.val then sepKInt i j else 0 : ℤ) : ℝ) =
          ((44 * sepFourier2 c.val : ℤ) : ℝ) := congrArg Int.cast hint
      push_cast at hcast
      convert hcast using 1
    rw [hxor]
    ring
  refine
    { toSpectralAvoidCert :=
        SpectralAvoidCert.ofGramPlusDiagDom I (subsetsLe_nonempty 6 2) K hK_symm ((27 : ℝ) / 4) 1
          (by norm_num) hRep B E hE_symm hE_dd hDecomp (by norm_num)
      hLevel := fun S hS => (Finset.mem_filter.mp hS).2 }

/-- **STRICT REAL-VS-`𝔽₂` SEPARATION THEOREM (`spectral_avoid_strictly_separates_from_f2_syzygy`):**
On the EXACT concrete stretching 1-resilient `Goldreich4` instance
`SyzygyAvoidFloor.sepDeg4Goldreich4 : QuadPrinter 6 7` (`N = m + 1`) and `sepDeg4Target`:
1. **NO `𝔽₂` `BeamNull` (`D = 2`)** exists for ANY of the `2 ^ 7` targets;
2. **NO `𝔽₂` `SyzygyDeg3` (`D = 3`)** exists for `sepDeg4Target` (and every `SplitBranchTree`
   requires depth `≥ 2`);
3. **YET over `ℝ`**, an explicit 100% kernel-checked **level-2 Spectral Kikuchi certificate**
   (`KikuchiMatrixCert _ _ 2`, `λ = 27 / 4 = 6.75 < 7`), **`KikuchiAvoidCert`**, **degree-4
   `RealSoSAvoidCert _ _ 2`**, AND **`SumOfSquaresFloor.SoSRefutation _ 2`** refute it cleanly,
   certifying both `QuadPrinter.Avoids` and `RangeAvoidance.AvoidsRange`! -/
theorem spectral_avoid_strictly_separates_from_f2_syzygy :
    (∀ y : Fin 7 → ZMod 2, IsEmpty (SyzygyDegDCert 2 sepDeg4Goldreich4 y)) ∧
    IsEmpty (SyzygyDegDCert 3 sepDeg4Goldreich4 sepDeg4Target) ∧
    (∀ t : SplitBranchTree sepDeg4Goldreich4 sepDeg4Target, 2 ≤ t.depth) ∧
    Nonempty (KikuchiMatrixCert sepDeg4Goldreich4 sepDeg4Target 2) ∧
    Nonempty (KikuchiAvoidCert sepDeg4Goldreich4 sepDeg4Target) ∧
    Nonempty (SpectralAvoidCert sepDeg4Goldreich4 sepDeg4Target) ∧
    Nonempty (RealSoSAvoidCert sepDeg4Goldreich4 sepDeg4Target 2) ∧
    Nonempty (SoSRefutation (quadSignAxioms sepDeg4Goldreich4 sepDeg4Target) 2) ∧
    sepDeg4Goldreich4.Avoids sepDeg4Target ∧
    AvoidsRange (quadPrinterToBoolCircuit sepDeg4Goldreich4)
      (fun i => f2ToBool (sepDeg4Target i)) := by
  let kc : KikuchiMatrixCert sepDeg4Goldreich4 sepDeg4Target 2 := sepDeg4Goldreich4_kikuchiCert
  let kac : KikuchiAvoidCert sepDeg4Goldreich4 sepDeg4Target := ⟨2, kc⟩
  let rsc : RealSoSAvoidCert sepDeg4Goldreich4 sepDeg4Target 2 := kikuchiMatrixCert_to_realSoS kc
  have hsos : Nonempty (SoSRefutation (quadSignAxioms sepDeg4Goldreich4 sepDeg4Target) 2) :=
    realSoSAvoidCert_to_sosRefutation rsc (fun i =>
      goldreich4Spec_pinSignPoly_deg_le_four sepDeg4Goldreich4Spec sepDeg4Target i)
  exact ⟨sepDeg4Goldreich4_no_deg2, sepDeg4Goldreich4_no_deg3.1, sepDeg4Goldreich4_no_deg3.2,
    ⟨kc⟩, ⟨kac⟩, ⟨kc.toSpectralAvoidCert⟩, ⟨rsc⟩, hsos,
    kikuchiCert_sound kac, kikuchiCert_avoidsRange kac⟩


/-! ## Section 4 — Ren–Wang–Zhong (ITCS '26) Demi-Bits → `Avoid` Hardness Barrier -/

/-! ### 4A. Rudich's Nondeterministic Demi-Distinguishers & Demi-Bits Generators (`IsDemiBitsGen`) -/

/-- Nondeterministic acceptance of `y : Bits N` by a verifier circuit `V : BoolCircuit (N + w) 1`:
there exists a `w`-bit `NP` witness `u : Bits w` such that `V(y, u) = true`. -/
def NondetAccepts {N w : ℕ} (V : BoolCircuit (N + w) 1) (y : Bits N) : Prop :=
  ∃ u : Bits w, evalBool V (Fin.append y u) 0 = true

/-- **Nondeterministic (`NP`) Demi-Distinguisher (`IsDemiDistinguisher`):**
A nondeterministic verifier `V : BoolCircuit (N + w) 1` demi-distinguishes `G : BoolCircuit m N`
with density `≥ εNum / εDen` iff:
1. **Zero false positives on `Im(G)`:** `V` rejects every output `G(x)` for all witnesses `u`
   (equivalently, every string accepted by `V` avoids `G`!), AND
2. **Non-trivial acceptance density:** at least an `εNum / εDen` fraction of `{0, 1}^N` is
   accepted by `V` (in exact integer form `εNum * 2^N ≤ εDen * |{y | NondetAccepts V y}|`). -/
def IsDemiDistinguisher {m N w : ℕ} (G : BoolCircuit m N) (V : BoolCircuit (N + w) 1)
    (εNum εDen : ℕ) : Prop :=
  open Classical in
  (∀ x : Bits m, ¬ NondetAccepts V (evalBool G x)) ∧
  εNum * 2 ^ N ≤ εDen * (Finset.univ.filter fun y : Bits N => NondetAccepts V y).card

/-- Equivalent `coNP` formulation of a demi-distinguisher: accepts every `G(x)` on ALL witnesses `u`
while rejecting at least an `εNum / εDen` fraction of `{0, 1}^N`. -/
def IsCoNPDemiDistinguisher {m N w : ℕ} (G : BoolCircuit m N) (V : BoolCircuit (N + w) 1)
    (εNum εDen : ℕ) : Prop :=
  open Classical in
  (∀ (x : Bits m) (u : Bits w), evalBool V (Fin.append (evalBool G x) u) 0 = true) ∧
  εNum * 2 ^ N ≤
    εDen * (Finset.univ.filter fun y : Bits N => ∃ u : Bits w, evalBool V (Fin.append y u) 0 = false).card

/-- Append a single `NOT` gate to the output of a 1-output `BoolCircuit k 1` (size `V.size + 1`). -/
def notOutputCircuit {k : ℕ} (V : BoolCircuit k 1) : BoolCircuit k 1 :=
  (gateNot (0 : Fin 1)).circuit.comp V

private theorem notOutputCircuit_spec {k : ℕ} (V : BoolCircuit k 1) :
    (notOutputCircuit V).size = V.size + 1 ∧
    ∀ z : Bits k, evalBool (notOutputCircuit V) z 0 = !(evalBool V z 0) := by
  constructor
  · simp [notOutputCircuit, Circuit.size_comp, gateNot, gate]
  · intro z
    rw [notOutputCircuit, evalBool, Circuit.eval_comp]
    exact congrFun ((gateNot (0 : Fin 1)).eval_eq (evalBool V z)) 0

/-- Exact duality between `NP` and `coNP` demi-distinguishers (costing `1` `NOT` gate). -/
theorem isCoNPDemiDistinguisher_to_np {m N w εNum εDen : ℕ} {G : BoolCircuit m N}
    {V : BoolCircuit (N + w) 1} (h : IsCoNPDemiDistinguisher G V εNum εDen) :
    IsDemiDistinguisher G (notOutputCircuit V) εNum εDen ∧
    (notOutputCircuit V).size = V.size + 1 := by
  classical
  have hspec := notOutputCircuit_spec V
  refine ⟨⟨?_, ?_⟩, hspec.1⟩
  · rintro x ⟨u, hu⟩
    rw [hspec.2] at hu
    rw [h.1 x u] at hu
    simp at hu
  · have hfilt :
        (Finset.univ.filter fun y : Bits N => NondetAccepts (notOutputCircuit V) y) =
        (Finset.univ.filter fun y : Bits N => ∃ u : Bits w, evalBool V (Fin.append y u) 0 = false) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, NondetAccepts, hspec.2,
        Bool.not_eq_true']
    rw [hfilt]
    exact h.2

/-- **Rudich's Demi-Bits Generator (`IsDemiBitsGen G S_V w_V εNum εDen`):**
A stretching generator `G : BoolCircuit m N` (`m < N`) such that NO nondeterministic verifier
`V : BoolCircuit (N + w) 1` of size `V.size ≤ S_V` and witness width `w ≤ w_V` demi-distinguishes
`G` with acceptance density `≥ εNum / εDen`. -/
def IsDemiBitsGen {m N : ℕ} (G : BoolCircuit m N) (S_V w_V εNum εDen : ℕ) : Prop :=
  m < N ∧
  ∀ (w : ℕ) (V : BoolCircuit (N + w) 1), w ≤ w_V → V.size ≤ S_V →
    ¬ IsDemiDistinguisher G V εNum εDen

/-- **Immediate Proof-Complexity Generator Barrier (`demiBits_blocks_dense_np_avoid_certifier`):**
If `G` is a demi-bits generator, then NO sound `NP` avoidance certifier `V` (including any
poly-size Kikuchi, `ℝ`-SoS, or `SyzygyDegD` verifier!) of size `≤ S_V` and witness width `≤ w_V`
can certify `AvoidsRange G y` on an `εNum / εDen` fraction of `{0, 1}^N`! -/
theorem demiBits_blocks_dense_np_avoid_certifier {m N S_V w_V εNum εDen w : ℕ}
    {G : BoolCircuit m N} (hDemi : IsDemiBitsGen G S_V w_V εNum εDen)
    (V : BoolCircuit (N + w) 1) (hw : w ≤ w_V) (hsz : V.size ≤ S_V)
    (hSound : ∀ y : Bits N, NondetAccepts V y → AvoidsRange G y) :
    open Classical in
    εDen * (Finset.univ.filter fun y : Bits N => NondetAccepts V y).card < εNum * 2 ^ N := by
  classical
  by_contra hge
  have hle : εNum * 2 ^ N ≤ εDen * (Finset.univ.filter fun y : Bits N => NondetAccepts V y).card :=
    not_lt.mp hge
  have hzero : ∀ x : Bits m, ¬ NondetAccepts V (evalBool G x) := fun x hacc =>
    hSound (evalBool G x) hacc x rfl
  exact hDemi.2 w V hw hsz ⟨hzero, hle⟩

/-! ### 4B. Pajor's Lemma (1985) & Exact Half-Cube Binomial Symmetry (Proved From Scratch!) -/

/-- A family `B : Finset (Bits N)` **shatters** coordinate subset `S : Finset (Fin N)` if the
projections `{z|_S : z ∈ B}` realize ALL `2 ^ |S|` Boolean patterns on `S`. -/
def Shatters {N : ℕ} (B : Finset (Bits N)) (S : Finset (Fin N)) : Prop :=
  ∀ t : S → Bool, ∃ z ∈ B, ∀ i : S, z i.1 = t i

/-- **Pajor's Lemma (`pajor_lemma`):**
For EVERY finite family `B ⊆ {0, 1}^N`, the number of coordinate subsets `S ⊆ Fin N` shattered
by `B` is AT LEAST `B.card`! -/
theorem pajor_lemma : ∀ {N : ℕ} (B : Finset (Bits N)),
    open Classical in
    B.card ≤ (Finset.univ.filter fun S : Finset (Fin N) => Shatters B S).card
  | 0, B => by
      classical
      by_cases hne : B.Nonempty
      · obtain ⟨z₀, hz₀⟩ := hne
        have hB_le : B.card ≤ 1 := by
          calc B.card ≤ Fintype.card (Bits 0) := Finset.card_le_univ B
            _ = 1 := by simp [Bits]
        have hempty : Shatters B (∅ : Finset (Fin 0)) := fun t =>
          ⟨z₀, hz₀, fun i => False.elim (Finset.notMem_empty i.1 i.2)⟩
        have hmem : (∅ : Finset (Fin 0)) ∈ Finset.univ.filter fun S : Finset (Fin 0) => Shatters B S :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hempty⟩
        have h1 : 1 ≤ (Finset.univ.filter fun S : Finset (Fin 0) => Shatters B S).card :=
          Finset.card_pos.mpr ⟨∅, hmem⟩
        omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
        exact Nat.zero_le _
  | n + 1, B => by
      classical
      let initBits : Bits (n + 1) → Bits n := fun z i => z i.castSucc
      let snocBit : Bits n → Bool → Bits (n + 1) := fun w b => Fin.snoc w b
      let B0 : Finset (Bits n) := (B.filter fun z => z (Fin.last n) = false).image initBits
      let B1 : Finset (Bits n) := (B.filter fun z => z (Fin.last n) = true).image initBits
      have hcard_split : B.card = B0.card + B1.card := by
        have hpart : B = (B.filter fun z => z (Fin.last n) = false) ∪
            (B.filter fun z => z (Fin.last n) = true) := by
          ext z; simp only [Finset.mem_union, Finset.mem_filter]
          cases z (Fin.last n) <;> simp
        have hdisj : Disjoint (B.filter fun z => z (Fin.last n) = false)
            (B.filter fun z => z (Fin.last n) = true) := by
          rw [Finset.disjoint_left]
          intro z h1 h2
          have hf := (Finset.mem_filter.mp h1).2
          have ht := (Finset.mem_filter.mp h2).2
          rw [hf] at ht; simp at ht
        have hinj : ∀ b : Bool, Set.InjOn initBits ((B.filter fun z => z (Fin.last n) = b) : Set (Bits (n + 1))) := by
          intro b z₁ hz₁ z₂ hz₂ hEq
          have h1 := (Finset.mem_filter.mp hz₁).2
          have h2 := (Finset.mem_filter.mp hz₂).2
          funext i
          refine Fin.lastCases ?_ (fun j => congrFun hEq j) i
          exact h1.trans h2.symm
        conv_lhs => rw [hpart]
        rw [Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injOn (hinj false), Finset.card_image_of_injOn (hinj true)]
      let Sh0 : Finset (Finset (Fin n)) := Finset.univ.filter fun S => Shatters B0 S
      let Sh1 : Finset (Finset (Fin n)) := Finset.univ.filter fun S => Shatters B1 S
      let ShAll : Finset (Finset (Fin (n + 1))) := Finset.univ.filter fun S => Shatters B S
      let embCast : Fin n ↪ Fin (n + 1) := Fin.castSuccEmb
      let lift0 : Finset (Fin n) → Finset (Fin (n + 1)) := fun S => S.map embCast
      let lift1 : Finset (Fin n) → Finset (Fin (n + 1)) := fun S => insert (Fin.last n) (S.map embCast)
      have hlift0_inj : Function.Injective lift0 := fun S₁ S₂ h => Finset.map_injective embCast h
      have hlift1_inj : Function.Injective lift1 := by
        intro S₁ S₂ h
        have hnot1 : Fin.last n ∉ S₁.map embCast := by simp [embCast, Fin.castSucc_ne_last]
        have hnot2 : Fin.last n ∉ S₂.map embCast := by simp [embCast, Fin.castSucc_ne_last]
        have heq : S₁.map embCast = S₂.map embCast := by
          have := congrArg (fun T => T.erase (Fin.last n)) h
          simpa [lift1, Finset.erase_insert hnot1, Finset.erase_insert hnot2] using this
        exact Finset.map_injective embCast heq
      have hsub_u : (Sh0 ∪ Sh1).image lift0 ⊆ ShAll := by
        intro T hT
        rcases Finset.mem_image.mp hT with ⟨S, hS, rfl⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t => ?_⟩
        let t' : S → Bool := fun j => t ⟨j.1.castSucc, Finset.mem_map.mpr ⟨j.1, j.2, rfl⟩⟩
        have hex : ∃ z ∈ B, ∀ j : S, z j.1.castSucc = t' j := by
          rcases Finset.mem_union.mp hS with h0 | h1
          · obtain ⟨w, hw, hwt⟩ := (Finset.mem_filter.mp h0).2 t'
            rcases Finset.mem_image.mp hw with ⟨z, hz, rfl⟩
            exact ⟨z, (Finset.mem_filter.mp hz).1, hwt⟩
          · obtain ⟨w, hw, hwt⟩ := (Finset.mem_filter.mp h1).2 t'
            rcases Finset.mem_image.mp hw with ⟨z, hz, rfl⟩
            exact ⟨z, (Finset.mem_filter.mp hz).1, hwt⟩
        obtain ⟨z, hzB, hzt⟩ := hex
        refine ⟨z, hzB, fun i => ?_⟩
        rcases Finset.mem_map.mp i.2 with ⟨j, hjS, hji⟩
        have hsub_eq : (⟨j.castSucc, Finset.mem_map.mpr ⟨j, hjS, rfl⟩⟩ : lift0 S) = i :=
          Subtype.ext hji
        have h := hzt ⟨j, hjS⟩
        dsimp only [t'] at h
        rw [hsub_eq] at h
        rw [← hji]
        exact h
      have hsub_i : (Sh0 ∩ Sh1).image lift1 ⊆ ShAll := by
        intro T hT
        rcases Finset.mem_image.mp hT with ⟨S, hS, rfl⟩
        rcases Finset.mem_inter.mp hS with ⟨h0, h1⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t => ?_⟩
        let t' : S → Bool := fun j =>
          t ⟨j.1.castSucc, Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨j.1, j.2, rfl⟩)⟩
        let bLast : Bool := t ⟨Fin.last n, Finset.mem_insert_self _ _⟩
        have hex : ∃ z ∈ B, z (Fin.last n) = bLast ∧ ∀ j : S, z j.1.castSucc = t' j := by
          cases hb : bLast
          · obtain ⟨w, hw, hwt⟩ := (Finset.mem_filter.mp h0).2 t'
            rcases Finset.mem_image.mp hw with ⟨z, hz, rfl⟩
            have hz' := Finset.mem_filter.mp hz
            exact ⟨z, hz'.1, hz'.2, hwt⟩
          · obtain ⟨w, hw, hwt⟩ := (Finset.mem_filter.mp h1).2 t'
            rcases Finset.mem_image.mp hw with ⟨z, hz, rfl⟩
            have hz' := Finset.mem_filter.mp hz
            exact ⟨z, hz'.1, hz'.2, hwt⟩
        obtain ⟨z, hzB, hzLast, hzt⟩ := hex
        refine ⟨z, hzB, fun i => ?_⟩
        rcases Finset.mem_insert.mp i.2 with hlast | hmap
        · have heq : i = ⟨Fin.last n, Finset.mem_insert_self _ _⟩ := Subtype.ext hlast
          rw [heq]; exact hzLast
        · rcases Finset.mem_map.mp hmap with ⟨j, hjS, hji⟩
          have heq : (⟨j.castSucc, Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨j, hjS, rfl⟩)⟩ : lift1 S) = i :=
            Subtype.ext hji
          have h := hzt ⟨j, hjS⟩
          dsimp only [t'] at h
          rw [heq] at h
          rw [← hji]
          exact h
      have hdisj_img : Disjoint ((Sh0 ∪ Sh1).image lift0) ((Sh0 ∩ Sh1).image lift1) := by
        rw [Finset.disjoint_left]
        intro T h1 h2
        rcases Finset.mem_image.mp h1 with ⟨S₁, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨S₂, _, hEq⟩
        have hmem : Fin.last n ∈ lift0 S₁ := by rw [← hEq]; exact Finset.mem_insert_self _ _
        simp [lift0, embCast, Fin.castSucc_ne_last] at hmem
      have hSh_ge : Sh0.card + Sh1.card ≤ ShAll.card := by
        calc Sh0.card + Sh1.card
            = (Sh0 ∪ Sh1).card + (Sh0 ∩ Sh1).card := (Finset.card_union_add_card_inter Sh0 Sh1).symm
          _ = ((Sh0 ∪ Sh1).image lift0).card + ((Sh0 ∩ Sh1).image lift1).card := by
                rw [Finset.card_image_of_injective _ hlift0_inj,
                    Finset.card_image_of_injective _ hlift1_inj]
          _ = (((Sh0 ∪ Sh1).image lift0) ∪ ((Sh0 ∩ Sh1).image lift1)).card :=
                (Finset.card_union_of_disjoint hdisj_img).symm
          _ ≤ ShAll.card := Finset.card_le_card (Finset.union_subset hsub_u hsub_i)
      have ih0 : B0.card ≤ Sh0.card := pajor_lemma B0
      have ih1 : B1.card ≤ Sh1.card := pajor_lemma B1
      change B.card ≤ ShAll.card
      omega

/-- Exact count of subsets of `Fin N` of size `≤ m`: `∑ j ∈ Finset.range (m + 1), N.choose j`. -/
theorem card_subsetsLe_eq_sum_choose (N m : ℕ) :
    (subsetsLe N m).card = ∑ j ∈ Finset.range (m + 1), N.choose j := by
  have heq : subsetsLe N m = (Finset.range (m + 1)).biUnion (fun j => subsetsEq N j) := by
    ext S
    simp only [subsetsLe, subsetsEq, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · intro hle; exact ⟨S.card, by omega, rfl⟩
    · rintro ⟨j, hj, hcard⟩; omega
  rw [heq, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp [subsetsEq, Finset.card_powersetCard]
  · intro a _ b _ hab
    change Disjoint (subsetsEq N a) (subsetsEq N b)
    rw [Finset.disjoint_left]
    intro S hSa hSb
    have ha := (Finset.mem_powersetCard.mp hSa).2
    have hb := (Finset.mem_powersetCard.mp hSb).2
    exact hab (ha.symm.trans hb)

/-- **Exact Half-Cube Binomial Symmetry (`sum_choose_le_two_pow_sub_one`):**
Whenever `2 * m < N`, the number of subsets of `Fin N` of size `≤ m` is at most half of `2 ^ N`:
`2 * (∑ j ∈ Finset.range (m + 1), N.choose j) ≤ 2 ^ N`. -/
theorem sum_choose_le_two_pow_sub_one {N m : ℕ} (h : 2 * m < N) :
    2 * (∑ j ∈ Finset.range (m + 1), N.choose j) ≤ 2 ^ N := by
  have hsum_all : (∑ j ∈ Finset.range (N + 1), N.choose j) = 2 ^ N := Nat.sum_range_choose N
  let lo : Finset ℕ := Finset.range (m + 1)
  let hi : Finset ℕ := lo.image (fun j => N - j)
  have hlo_sub : lo ⊆ Finset.range (N + 1) := fun j hj =>
    Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
  have hhi_sub : hi ⊆ Finset.range (N + 1) := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
    have := Finset.mem_range.mp hj
    exact Finset.mem_range.mpr (by omega)
  have hdisj : Disjoint lo hi := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    rcases Finset.mem_image.mp hk2 with ⟨j, hj, rfl⟩
    have h1 := Finset.mem_range.mp hk1
    have h2 := Finset.mem_range.mp hj
    omega
  have hinj : Set.InjOn (fun j => N - j) (lo : Set ℕ) := by
    intro a ha b hb hEq
    have ha' := Finset.mem_range.mp ha
    have hb' := Finset.mem_range.mp hb
    dsimp only at hEq
    omega
  have hsum_hi : (∑ k ∈ hi, N.choose k) = ∑ j ∈ lo, N.choose j := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    exact Nat.choose_symm (by omega)
  have hle : (∑ j ∈ lo ∪ hi, N.choose j) ≤ ∑ j ∈ Finset.range (N + 1), N.choose j :=
    Finset.sum_le_sum_of_subset (Finset.union_subset hlo_sub hhi_sub)
  rw [Finset.sum_union hdisj, hsum_hi, hsum_all] at hle
  dsimp only [lo] at hle
  omega

/-! ### 4C. Coordinate-Projection `SearchNP` `Avoid` Solvers & the Demi-Bits Barrier -/

/-- Indicator bit-vector of a coordinate subset `S : Finset (Fin N)`. -/
def subsetIndicator {N : ℕ} (S : Finset (Fin N)) : Bits N :=
  fun i => decide (i ∈ S)

/-- Coordinate subset `S` decoded from its indicator bit-vector `mask : Bits N`. -/
def maskToSubset {N : ℕ} (mask : Bits N) : Finset (Fin N) :=
  Finset.univ.filter fun i : Fin N => mask i = true

@[simp] theorem maskToSubset_subsetIndicator {N : ℕ} (S : Finset (Fin N)) :
    maskToSubset (subsetIndicator S) = S := by
  ext i; simp [maskToSubset, subsetIndicator]

/-- Coordinate projection of a `QuadPrinter m N` onto a coordinate subset `S` via `π : Fin k → Fin N`:
preserves degree `≤ 2` (and `NC⁰_4` locality!) identically with zero extra complexity! -/
def projQuadPrinter {m N k : ℕ} (G : QuadPrinter m N) (π : Fin k → Fin N) : QuadPrinter m k where
  constBit j := G.constBit (π j)
  lin j a := G.lin (π j) a
  quad j a b := G.quad (π j) a b

theorem eval_projQuadPrinter {m N k : ℕ} (G : QuadPrinter m N) (π : Fin k → Fin N)
    (x : Fin m → ZMod 2) (j : Fin k) :
    (projQuadPrinter G π).eval x j = G.eval x (π j) := rfl

/-- **Nondeterministic (`SearchNP`) Coordinate-Projection `Avoid` Solver (`SearchNPProjAvoidSolver`):**
A `Cslib` verifier circuit `ver : BoolCircuit ((N + N) + w_A) 1` of size `≤ S_A` taking
`(mask_S, z, u)` (reading `z` ONLY on coordinates `i ∈ maskToSubset mask_S`!) such that:
1. **Totality on stretching projections:** for every coordinate subset `S` with `m < S.card`,
   there exist `y : Bits N` and `u : Bits w_A` accepted by `ver(indicator S, y, u)`, AND
2. **Soundness:** whenever `ver(mask, z, u) = true`, the projected string `z|_S` avoids `G|_S`
   (`∀ x : Bits m, ∃ i ∈ maskToSubset mask, evalBool G x i ≠ z i`). -/
structure SearchNPProjAvoidSolver {m N : ℕ} (G : BoolCircuit m N) (S_A w_A : ℕ) where
  ver : BoolCircuit ((N + N) + w_A) 1
  hSize : ver.size ≤ S_A
  hMaskDep : ∀ (mask z₁ z₂ : Bits N) (u : Bits w_A),
    (∀ i : Fin N, mask i = true → z₁ i = z₂ i) →
    evalBool ver (Fin.append (Fin.append mask z₁) u) 0 =
    evalBool ver (Fin.append (Fin.append mask z₂) u) 0
  hTotal : ∀ S : Finset (Fin N), m < S.card →
    ∃ (y : Bits N) (u : Bits w_A),
      evalBool ver (Fin.append (Fin.append (subsetIndicator S) y) u) 0 = true
  hSound : ∀ (mask z : Bits N) (u : Bits w_A),
    evalBool ver (Fin.append (Fin.append mask z) u) 0 = true →
    ∀ x : Bits m, ∃ i ∈ maskToSubset mask, evalBool G x i ≠ z i

/-- Wire permutation turning `(z, (mask, u)) : Bits (N + (N + w_A))` into
`((mask, z), u) : Bits ((N + N) + w_A)` using ZERO gates (`mapInputs`). -/
private def swapMaskWireMap (N w_A : ℕ) : Fin ((N + N) + w_A) → Fin (N + (N + w_A)) :=
  fun idx =>
    if h1 : idx.val < N then ⟨N + idx.val, by omega⟩
    else if h2 : idx.val < N + N then ⟨idx.val - N, by omega⟩
    else ⟨idx.val, by omega⟩

private theorem eval_swapMaskWireMap {N w_A : ℕ} (z mask : Bits N) (u : Bits w_A) :
    (Fin.append z (Fin.append mask u)) ∘ swapMaskWireMap N w_A =
      Fin.append (Fin.append mask z) u := by
  funext idx
  simp only [Function.comp_apply, swapMaskWireMap]
  by_cases h1 : idx.val < N
  · simp only [h1, ↓reduceDIte]
    have hL : (Fin.append (Fin.append mask z) u) idx = mask ⟨idx.val, h1⟩ := by
      have hlt : idx.val < N + N := by omega
      have hEq1 : idx = Fin.castAdd w_A ⟨idx.val, hlt⟩ := Fin.ext rfl
      have hEq2 : (⟨idx.val, hlt⟩ : Fin (N + N)) = Fin.castAdd N ⟨idx.val, h1⟩ := Fin.ext rfl
      conv_lhs => rw [hEq1, Fin.append_left, hEq2, Fin.append_left]
    have hR : (Fin.append z (Fin.append mask u)) ⟨N + idx.val, by omega⟩ = mask ⟨idx.val, h1⟩ := by
      have hEq1 : (⟨N + idx.val, by omega⟩ : Fin (N + (N + w_A))) =
          Fin.natAdd N ⟨idx.val, by omega⟩ := Fin.ext rfl
      have hEq2 : (⟨idx.val, by omega⟩ : Fin (N + w_A)) = Fin.castAdd w_A ⟨idx.val, h1⟩ := Fin.ext rfl
      conv_lhs => rw [hEq1, Fin.append_right, hEq2, Fin.append_left]
    rw [hL, hR]
  · by_cases h2 : idx.val < N + N
    · simp only [h1, h2, ↓reduceDIte]
      have hL : (Fin.append (Fin.append mask z) u) idx = z ⟨idx.val - N, by omega⟩ := by
        have hEq1 : idx = Fin.castAdd w_A ⟨idx.val, h2⟩ := Fin.ext rfl
        have hEq2 : (⟨idx.val, h2⟩ : Fin (N + N)) = Fin.natAdd N ⟨idx.val - N, by omega⟩ := by
          ext; dsimp; omega
        conv_lhs => rw [hEq1, Fin.append_left, hEq2, Fin.append_right]
      have hR : (Fin.append z (Fin.append mask u)) ⟨idx.val - N, by omega⟩ =
          z ⟨idx.val - N, by omega⟩ := by
        have hEq1 : (⟨idx.val - N, by omega⟩ : Fin (N + (N + w_A))) =
            Fin.castAdd (N + w_A) ⟨idx.val - N, by omega⟩ := Fin.ext rfl
        conv_lhs => rw [hEq1, Fin.append_left]
      rw [hL, hR]
    · simp only [h1, h2, ↓reduceDIte]
      have hL : (Fin.append (Fin.append mask z) u) idx = u ⟨idx.val - (N + N), by omega⟩ := by
        have hEq1 : idx = Fin.natAdd (N + N) ⟨idx.val - (N + N), by omega⟩ := by
          ext; dsimp; omega
        conv_lhs => rw [hEq1, Fin.append_right]
      have hR : (Fin.append z (Fin.append mask u)) ⟨idx.val, by omega⟩ =
          u ⟨idx.val - (N + N), by omega⟩ := by
        have hEq1 : (⟨idx.val, by omega⟩ : Fin (N + (N + w_A))) =
            Fin.natAdd N ⟨idx.val - N, by omega⟩ := by ext; dsimp; omega
        have hEq2 : (⟨idx.val - N, by omega⟩ : Fin (N + w_A)) =
            Fin.natAdd N ⟨idx.val - (N + N), by omega⟩ := by ext; dsimp; omega
        conv_lhs => rw [hEq1, Fin.append_right, hEq2, Fin.append_right]
      rw [hL, hR]

/-- **Constructive Pajor-Lemma Reduction (`searchNPProjAvoid_to_demiDistinguisher`):**
EVERY `SearchNPProjAvoidSolver G S_A w_A` compiles with **ZERO extra gates** into an `NP`
demi-distinguisher `D : BoolCircuit (N + (N + w_A)) 1` of size `≤ S_A` that:
1. Rejects **100%** of `Im(G)` (`∀ x, ¬ NondetAccepts D (evalBool G x)`), AND
2. Accepts at least `2 ^ N - ∑ j ∈ Finset.range (m + 1), N.choose j` strings in `{0, 1}^N`! -/
theorem searchNPProjAvoid_to_demiDistinguisher {m N S_A w_A : ℕ} {G : BoolCircuit m N}
    (A : SearchNPProjAvoidSolver G S_A w_A) :
    ∃ D : BoolCircuit (N + (N + w_A)) 1,
      D.size ≤ S_A ∧
      (∀ x : Bits m, ¬ NondetAccepts D (evalBool G x)) ∧
      (open Classical in
        2 ^ N - (∑ j ∈ Finset.range (m + 1), N.choose j) ≤
          (Finset.univ.filter fun z : Bits N => NondetAccepts D z).card) := by
  classical
  let D : BoolCircuit (N + (N + w_A)) 1 := A.ver.mapInputs (swapMaskWireMap N w_A)
  have hD_eval : ∀ (z mask : Bits N) (u : Bits w_A),
      evalBool D (Fin.append z (Fin.append mask u)) 0 =
        evalBool A.ver (Fin.append (Fin.append mask z) u) 0 := by
    intro z mask u
    simp only [D, evalBool, Circuit.eval_mapInputs]
    rw [eval_swapMaskWireMap]
  have hZero : ∀ x : Bits m, ¬ NondetAccepts D (evalBool G x) := by
    rintro x ⟨w, hw⟩
    let mask : Bits N := fun i => w (Fin.castAdd w_A i)
    let u : Bits w_A := fun j => w (Fin.natAdd N j)
    have hw_split : w = Fin.append mask u := by
      funext idx
      refine Fin.addCases (m := N) (n := w_A) (fun i => by simp [mask]) (fun j => by simp [u]) idx
    rw [hw_split, hD_eval] at hw
    obtain ⟨i, _, hne⟩ := A.hSound mask (evalBool G x) u hw x
    exact hne rfl
  let Bad : Finset (Bits N) := Finset.univ.filter fun z : Bits N => ¬ NondetAccepts D z
  have hNoLargeShatter : ∀ S : Finset (Fin N), Shatters Bad S → S.card ≤ m := by
    intro S hShat
    by_contra hgt
    have hlt : m < S.card := not_le.mp hgt
    obtain ⟨y, u, hyu⟩ := A.hTotal S hlt
    obtain ⟨z, hzBad, hzy⟩ := hShat (fun i : S => y i.1)
    have hagree : ∀ i : Fin N, subsetIndicator S i = true → y i = z i := by
      intro i hi
      have hiS : i ∈ S := by simpa [subsetIndicator] using hi
      exact (hzy ⟨i, hiS⟩).symm
    have hz_acc : evalBool A.ver (Fin.append (Fin.append (subsetIndicator S) z) u) 0 = true := by
      rw [← A.hMaskDep (subsetIndicator S) y z u hagree]
      exact hyu
    have hD_acc : NondetAccepts D z :=
      ⟨Fin.append (subsetIndicator S) u, by rw [hD_eval]; exact hz_acc⟩
    exact (Finset.mem_filter.mp hzBad).2 hD_acc
  have hBad_le : Bad.card ≤ ∑ j ∈ Finset.range (m + 1), N.choose j := by
    calc Bad.card
        ≤ (Finset.univ.filter fun S : Finset (Fin N) => Shatters Bad S).card := pajor_lemma Bad
      _ ≤ (subsetsLe N m).card := by
            refine Finset.card_le_card fun S hS => ?_
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ S, hNoLargeShatter S (Finset.mem_filter.mp hS).2⟩
      _ = ∑ j ∈ Finset.range (m + 1), N.choose j := card_subsetsLe_eq_sum_choose N m
  have hpart : (Finset.univ.filter fun z : Bits N => NondetAccepts D z).card + Bad.card = 2 ^ N := by
    have hunion : (Finset.univ.filter fun z : Bits N => NondetAccepts D z) ∪ Bad = Finset.univ := by
      ext z; simp only [Bad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    have hdisj : Disjoint (Finset.univ.filter fun z : Bits N => NondetAccepts D z) Bad := by
      rw [Finset.disjoint_left]
      intro z h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  refine ⟨D, ?_, hZero, by omega⟩
  simpa [D, Circuit.mapInputs_size] using A.hSize

/-- **REN–WANG–ZHONG (ITCS '26) GENERAL STRETCH DEMI-BITS BARRIER
(`demiBits_blocks_searchNP_avoid_general`):**
Works at **EVERY** stretch `m < N` (including sub-quadratic `N = m^{1 + ε}`!): if `G` is a
demi-bits generator against size `S_V`, witness `w_V`, and density
`(2 ^ N - ∑_{j ≤ m} C(N, j)) / 2 ^ N`, then NO `SearchNPProjAvoidSolver G S_A w_A` exists! -/
theorem demiBits_blocks_searchNP_avoid_general {m N S_V w_V S_A w_A : ℕ}
    {G : BoolCircuit m N}
    (hDemi : IsDemiBitsGen G S_V w_V (2 ^ N - ∑ j ∈ Finset.range (m + 1), N.choose j) (2 ^ N))
    (hS : S_A ≤ S_V) (hW : N + w_A ≤ w_V) :
    IsEmpty (SearchNPProjAvoidSolver G S_A w_A) := by
  classical
  refine ⟨fun A => ?_⟩
  obtain ⟨D, hD_sz, hD_zero, hD_card⟩ := searchNPProjAvoid_to_demiDistinguisher A
  have hdist : IsDemiDistinguisher G D (2 ^ N - ∑ j ∈ Finset.range (m + 1), N.choose j) (2 ^ N) :=
    ⟨hD_zero, Nat.mul_le_mul_right (2 ^ N) hD_card |>.trans_eq (Nat.mul_comm _ _)⟩
  exact hDemi.2 (N + w_A) D hW (le_trans hD_sz hS) hdist

/-- **REN–WANG–ZHONG (ITCS '26) DEMI-BITS → `SearchNP` `Avoid` BARRIER
(`demiBits_blocks_searchNP_avoid`):**
If `G : BoolCircuit m N` (`2 * m < N`, e.g. linear stretch `N = 2m + 1` or sub-quadratic
`N = m^{1 + ε}`) is a Rudich `(S_V, w_V, 1/2)`-demi-bits generator, then **NO** polynomial-time
or even `SearchNP` projection-`Avoid` algorithm (`SearchNPProjAvoidSolver G S_A w_A` with
`S_A ≤ S_V` and `N + w_A ≤ w_V`) can avoid `G`! -/
theorem demiBits_blocks_searchNP_avoid {m N S_V w_V S_A w_A : ℕ}
    {G : BoolCircuit m N}
    (hStretch : 2 * m < N)
    (hDemi : IsDemiBitsGen G S_V w_V 1 2)
    (hS : S_A ≤ S_V) (hW : N + w_A ≤ w_V) :
    IsEmpty (SearchNPProjAvoidSolver G S_A w_A) := by
  classical
  refine ⟨fun A => ?_⟩
  obtain ⟨D, hD_sz, hD_zero, hD_card⟩ := searchNPProjAvoid_to_demiDistinguisher A
  have hbinom := sum_choose_le_two_pow_sub_one hStretch
  have hdens : 1 * 2 ^ N ≤ 2 * (Finset.univ.filter fun z : Bits N => NondetAccepts D z).card := by
    omega
  exact hDemi.2 (N + w_A) D hW (le_trans hD_sz hS) ⟨hD_zero, hdens⟩

/-- **Deterministic Specialization (`DetProjAvoidSolver`):**
A deterministic projection-`Avoid` circuit `solve : BoolCircuit N N` (size `≤ S_A`, mapping each
stretching mask `S` to an avoiding string `y_S`) compiles directly into a `SearchNPProjAvoidSolver`
with `w_A = 0` (using an exact masked equality check `∀ i, mask i → z i = solve(mask) i`!), so
`IsDemiBitsGen` unconditionally blocks deterministic `Avoid` circuits too! -/
structure DetProjAvoidSolver {m N : ℕ} (G : BoolCircuit m N) (S_A : ℕ) where
  ver : BoolCircuit (N + N) 1
  hSize : ver.size ≤ S_A
  hMaskDep : ∀ (mask z₁ z₂ : Bits N),
    (∀ i : Fin N, mask i = true → z₁ i = z₂ i) →
    evalBool ver (Fin.append mask z₁) 0 = evalBool ver (Fin.append mask z₂) 0
  hTotal : ∀ S : Finset (Fin N), m < S.card →
    ∃ y : Bits N, evalBool ver (Fin.append (subsetIndicator S) y) 0 = true
  hSound : ∀ (mask z : Bits N),
    evalBool ver (Fin.append mask z) 0 = true →
    ∀ x : Bits m, ∃ i ∈ maskToSubset mask, evalBool G x i ≠ z i

theorem demiBits_blocks_det_proj_avoid {m N S_V w_V S_A : ℕ}
    {G : BoolCircuit m N}
    (hStretch : 2 * m < N)
    (hDemi : IsDemiBitsGen G S_V w_V 1 2)
    (hS : S_A ≤ S_V) (hW : N ≤ w_V) :
    IsEmpty (DetProjAvoidSolver G S_A) := by
  refine ⟨fun D => ?_⟩
  let A : SearchNPProjAvoidSolver G S_A 0 :=
    { ver := D.ver.mapInputs (fun i => ⟨i.val, by omega⟩)
      hSize := by simpa [Circuit.mapInputs_size] using D.hSize
      hMaskDep := fun mask z₁ z₂ u h => by
        have hcomp : ∀ z : Bits N,
            (Fin.append (Fin.append mask z) u) ∘ (fun i : Fin (N + N) => ⟨i.val, by omega⟩) =
              Fin.append mask z := fun z => by
          funext i
          have hEq : (⟨i.val, by omega⟩ : Fin ((N + N) + 0)) = Fin.castAdd 0 i := Fin.ext rfl
          simp only [Function.comp_apply, hEq, Fin.append_left]
        simp only [evalBool, Circuit.eval_mapInputs, hcomp]
        exact D.hMaskDep mask z₁ z₂ h
      hTotal := fun S hlt => by
        obtain ⟨y, hy⟩ := D.hTotal S hlt
        refine ⟨y, Fin.elim0, ?_⟩
        have hcomp :
            (Fin.append (Fin.append (subsetIndicator S) y) Fin.elim0) ∘
              (fun i : Fin (N + N) => ⟨i.val, by omega⟩) =
            Fin.append (subsetIndicator S) y := by
          funext i
          have hEq : (⟨i.val, by omega⟩ : Fin ((N + N) + 0)) = Fin.castAdd 0 i := Fin.ext rfl
          simp only [Function.comp_apply, hEq, Fin.append_left]
        simp only [evalBool, Circuit.eval_mapInputs, hcomp]
        exact hy
      hSound := fun mask z u h => by
        have hcomp :
            (Fin.append (Fin.append mask z) u) ∘ (fun i : Fin (N + N) => ⟨i.val, by omega⟩) =
            Fin.append mask z := by
          funext i
          have hEq : (⟨i.val, by omega⟩ : Fin ((N + N) + 0)) = Fin.castAdd 0 i := Fin.ext rfl
          simp only [Function.comp_apply, hEq, Fin.append_left]
        simp only [evalBool, Circuit.eval_mapInputs, hcomp] at h
        exact D.hSound mask z h }
  exact (demiBits_blocks_searchNP_avoid hStretch hDemi hS (by simpa using hW)).false A

/-- **Direct `QuadPrinter` / `NC⁰_4` Demi-Bits Barrier (`quadPrinter_demiBits_blocks_searchNP_avoid`):**
Specializes `demiBits_blocks_searchNP_avoid` directly onto any stretching `QuadPrinter m N`
(compiled via `quadPrinterToBoolCircuit G`). -/
theorem quadPrinter_demiBits_blocks_searchNP_avoid {m N S_V w_V S_A w_A : ℕ}
    (G : QuadPrinter m N)
    (hStretch : 2 * m < N)
    (hDemi : IsDemiBitsGen (quadPrinterToBoolCircuit G) S_V w_V 1 2)
    (hS : S_A ≤ S_V) (hW : N + w_A ≤ w_V) :
    IsEmpty (SearchNPProjAvoidSolver (quadPrinterToBoolCircuit G) S_A w_A) ∧
    IsEmpty (DetProjAvoidSolver (quadPrinterToBoolCircuit G) S_A) :=
  ⟨demiBits_blocks_searchNP_avoid hStretch hDemi hS hW,
   demiBits_blocks_det_proj_avoid hStretch hDemi hS (by omega)⟩

/-- **UNIFIED SMUGGLER #4 FRONTIER SUMMARY (`smuggler4_spectral_vs_demibits_frontier`):**
Packages all four pillars of Wave 23 Lane B in one machine-checked theorem:
1. **Strict Real-vs-`𝔽₂` Separation:** Level-2 Spectral Kikuchi / degree-4 `ℝ`-SoS refutes
   stretching 1-resilient `Goldreich4` (`sepDeg4Goldreich4`, `m = 6, N = 7`) where BOTH `BeamNull`
   (`D = 2`) and `SyzygyDeg3` (`D = 3`) are proved `IsEmpty`;
2. **Derandomized Spectral Kikuchi Upper Bound (KPI '25 / GLY '25):** Whenever
   `𝔼_y [Tr(K(G, y)^{2p})] < N^{2p}`, the deterministic bit-by-bit conditional-expectation
   algorithm `derandKikuchiTarget F p` constructs `y*` with `‖K(G, y*)‖_op < N` and `G.Avoids y*`
   (non-vacuously instantiated on `QuadPrinter 2 5`);
3. **Ren–Wang–Zhong (ITCS '26) Cryptographic Demi-Bits Barrier:** If a stretching `QuadPrinter`
   is a `(S_V, w_V, 1/2)`-demi-bits generator (`2 * m < N`), then NO `SearchNP` or deterministic
   projection-`Avoid` solver of size `≤ S_V` can avoid it! -/
theorem smuggler4_spectral_vs_demibits_frontier :
    -- (1) Strict separation over `ℝ` vs `𝔽₂` on concrete stretching `Goldreich4`
    ((∀ y : Fin 7 → ZMod 2, IsEmpty (SyzygyDegDCert 2 sepDeg4Goldreich4 y)) ∧
      IsEmpty (SyzygyDegDCert 3 sepDeg4Goldreich4 sepDeg4Target) ∧
      Nonempty (KikuchiMatrixCert sepDeg4Goldreich4 sepDeg4Target 2) ∧
      Nonempty (SoSRefutation (quadSignAxioms sepDeg4Goldreich4 sepDeg4Target) 2)) ∧
    -- (2) Non-vacuous trace-method derandomization
    (∃ (G : QuadPrinter 2 5) (F : KikuchiPinFamily G),
      ((∑ y : Fin 5 → ZMod 2, schattenTrace (F.K y) 1) / (2 : ℝ) ^ 5) < (5 : ℝ) ^ (2 * 1) ∧
      G.Avoids (derandKikuchiTarget F 1)) ∧
    -- (3) Demi-bits hardness barrier blocking `SearchNP` & deterministic `Avoid` on `QuadPrinter`
    (∀ {m N S_V w_V S_A w_A : ℕ} (G : QuadPrinter m N),
      2 * m < N →
      IsDemiBitsGen (quadPrinterToBoolCircuit G) S_V w_V 1 2 →
      S_A ≤ S_V → N + w_A ≤ w_V →
      IsEmpty (SearchNPProjAvoidSolver (quadPrinterToBoolCircuit G) S_A w_A) ∧
      IsEmpty (DetProjAvoidSolver (quadPrinterToBoolCircuit G) S_A)) := by
  have h1 := spectral_avoid_strictly_separates_from_f2_syzygy
  obtain ⟨G, F, hTr, _, _, hAv⟩ := derandKikuchiTarget_nonvacuous_example
  exact ⟨⟨h1.1, h1.2.1, h1.2.2.2.1, h1.2.2.2.2.2.2.2.1⟩,
    ⟨G, F, hTr, hAv⟩,
    fun G hSt hD hS hW => quadPrinter_demiBits_blocks_searchNP_avoid G hSt hD hS hW⟩

end RhoFloor.KikuchiAvoidFloor

