module

public import RhoFloor.BeamAvoidFloor
public import RhoFloor.RangeAvoidanceDeepFloor
public import RhoFloor.ResolutionProofFloor
public import RhoFloor.ExpanderSpectralFloor

/-!
# Algebraic `r`-Resilience, Boundary-Expansion Percolation Cliffs on `Goldreich4`, and Degree-3 Syzygy Escape

This module provides an unconditional mathematical explanation of the Wave 18–19 empirical
findings (`beam_eraser.rs`, `g4_eraser.rs`) on `Goldreich3` / `Goldreich4` / `Goldreich5`
range avoidance (`Avoid`), proving both the exponential lower bound blocking `SplitBranch` /
`2XOR-Collapse` trees on boundary-expanding `Goldreich4` printers and a strict degree-3
algebraic syzygy escape:

1. **Section 1 — Exact Algebraic `r`-Resilience, Walsh–Fourier Equivalence & Paramagnetic Lock:**
   * Defines `IsResilient r f` (every restriction fixing `≤ r` variables stays `50/50` balanced)
     and proves the exact Fourier characterization `isResilient_iff_walsh_zero`:
     `IsResilient r f ↔ ∀ S, S.card ≤ r → walshCoeff f S = 0`.
   * Proves the exact **Goldreich Resilience Ladder** for `goldreichPred r`
     (`(∑_{i < r+1} x_i) ⊕ x_{r+1} x_{r+2}`): `IsResilient r` AND `¬ IsResilient (r + 1)` with
     exact weight-`(r + 1)` Walsh coefficient `1 / 2` (`goldreichPred_exact_resilience`),
     specializing to `Goldreich3` (`0`-resilient), `Goldreich4` (`1`-resilient), and `Goldreich5`
     (`2`-resilient).
   * Proves both the **BP Paramagnetic Lock Theorem** (`bp_paramagnetic_lock_under_lt_r_clamps`),
     its exact lock-breaking at `r` clamps (`goldreichPred_bp_lock_broken_at_r_clamps`), and the
     **Exact `#SAT` Acyclic Factor-Window Lock** (`acyclic_window_exact_marginal_half`).

2. **Section 2 — Linear-Part Boundary Expansion (`IsBoundaryExpander`), Linear-Cancellation
   Immunity, and Explicit Spectral-Expander Instantiation:**
   * Formalizes `IsBoundaryExpander G s_max c` on the linear-part bipartite graph `L` of a
     `QuadPrinter m N`, proving `uniqueLinNeighbors_subset_linBoundary` and the **Linear-Cancellation
     Immunity Lemmas** (`linear_cancellation_immunity_depth0`,
     `linear_cancellation_immunity_after_zero_fixes`,
     `linear_cancellation_immunity_after_arbitrary_fixes`).
   * Wires `ExpanderSpectralFloor.IsSpectralExpander` and `ExpanderSpectralFloor.paleyGraph`
     directly into `IsBoundaryExpander` (`spectralExpander_to_linBoundaryExpander`,
     `paley_linBoundaryExpander`).

3. **Section 3 — Unconditional `2 ^ Ω(m)` Exponential Lower Bound on `SplitBranchTree` and
   `TwoXorCollapseTree` for Boundary-Expanding `Goldreich4` Printers (Non-Vacuous Existence!):**
   * Extends `BeamAvoidFloor.SplitBranchTree` to `TwoXorCollapseTree` with sound 2-XOR substitution
     `QuadPrinter.substXor` (`eval_substXor`, `twoXorCollapseTree_sound`,
     `splitBranchToTwoXor`).
   * Formalizes `Goldreich4Spec` and 4-variable boundary expansion `IsGoldreich4BoundaryExpander`
     (`|N_S(U)| ≥ (23/8) |U|`, forcing unique-neighbor expansion `|∂₁^S(U)| ≥ (7/4) |U|`),
     2-free local peeling (`goldreich4_satisfiable_of_two_free`), and the maximal closure `C_*(D)`
     trapping all 2-XOR self-annihilations, cross-collisions, and `FactorForce` events.
   * Proves via a Pudlák–Impagliazzo Prover–Delayer adversary game the unconditional exponential
     lower bounds `splitBranchTree_exp_lower` and `twoXorCollapseTree_exp_lower`
     (`2 ^ d_max ≤ tree.leaves ∧ d_max ≤ depth`), and proves **100% non-vacuous existence** of
     stretching `N = m + 1` expanding `Goldreich4` printers (`exists_expanding_goldreich4_spec`,
     `exists_goldreich4_exp_percolation_wall`) via exact permutation counting.

4. **Section 4 — Escaping the Percolation Cliff: Degree-3 Algebraic Syzygy Certifiers
   (`SyzygyDeg3Cert`), Strict Kernel-Checked Separation, and `RangeAvoidanceDeepFloor` Bridge:**
   * Formalizes `SyzygyDeg3Cert G y` (polynomial-size degree-3 Nullstellensatz / Macaulay syzygy
     `∑ (μ_i + ∑_k M_{i,k} x_k)(g_i(x) + y_i) ≡ 1` in `𝔽₂[x]/(x_j² - x_j)`), proving
     `syzygyDeg3Cert_sound`, `beamNullToSyzygyDeg3`, and
     `depth1SplitBranchToSyzygyDeg3`.
   * Constructs an explicit 1-resilient `Goldreich4` printer `sepGoldreich4 : QuadPrinter 5 6`
     (`N = m + 1 = 6`) and target `sepTarget`, proving `∀ y, IsEmpty (BeamNullCert sepGoldreich4 y)`
     AND `∀ tree : SplitBranchTree sepGoldreich4 sepTarget, 2 ≤ tree.depth ∧ 3 ≤ tree.leaves`,
     while certifying `sepGoldreich4_syzygyDeg3 : SyzygyDeg3Cert sepGoldreich4 sepTarget` at depth 0
     (`0` dial splits!).
   * Bridges `SyzygyDeg3Cert` directly to `RangeAvoidance.AvoidsRange`,
     `BeamAvoidFloor.quadPrinter_avoid_truthTableGen_circuit_floor`, and
     `RangeAvoidanceDeepFloor` (`dWPHP`, `circuitEvalCNF`, and non-natural singleton hardness).
-/

@[expose] public section

namespace RhoFloor.AvoidPercolationFloor

open Cslib.Circuits
open RhoFloor.CircuitDefs
open RhoFloor.RangeAvoidance
open RhoFloor.RangeAvoidanceDeepFloor
open RhoFloor.BeamAvoidFloor
open RhoFloor.ResolutionProofFloor
open RhoFloor.ExpanderSpectralFloor
open scoped BigOperators

private local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ## Section 1 — Exact Algebraic `r`-Resilience, Walsh–Fourier Equivalence & Paramagnetic Lock -/

/-- Exact `±1` real sign encoding of a bit in `ZMod 2`: `0 ↦ 1`, `1 ↦ -1`. -/
def f2Sign (z : ZMod 2) : ℝ :=
  if z = 0 then 1 else -1

@[simp] theorem f2Sign_zero : f2Sign 0 = 1 := rfl
@[simp] theorem f2Sign_one : f2Sign 1 = -1 := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  simp [f2Sign, h10]

theorem f2Sign_add (a b : ZMod 2) : f2Sign (a + b) = f2Sign a * f2Sign b := by
  rcases f2_eq_zero_or_one a with rfl | rfl <;>
    rcases f2_eq_zero_or_one b with rfl | rfl <;>
    simp [f2_add_self]

@[simp] theorem f2Sign_mul_self (a : ZMod 2) : f2Sign a * f2Sign a = 1 := by
  rcases f2_eq_zero_or_one a with rfl | rfl <;> simp

theorem f2Sign_sum {ι : Type*} (s : Finset ι) (g : ι → ZMod 2) :
    f2Sign (∑ i ∈ s, g i) = ∏ i ∈ s, f2Sign (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [f2Sign]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, f2Sign_add, ih]

/-- Walsh–Fourier character `χ_S(x) = (-1)^(∑_{i ∈ S} x_i)` over `Fin k → ZMod 2`. -/
def walshCharF2 {k : ℕ} (S : Finset (Fin k)) (x : Fin k → ZMod 2) : ℝ :=
  f2Sign (∑ i ∈ S, x i)

theorem walshCharF2_eq_prod {k : ℕ} (S : Finset (Fin k)) (x : Fin k → ZMod 2) :
    walshCharF2 S x = ∏ i ∈ S, f2Sign (x i) :=
  f2Sign_sum S x

/-- Exact Walsh–Fourier coefficient `f̂(S) = 2⁻ᵏ ∑_x (-1)^(f(x)) χ_S(x)`. -/
noncomputable def walshCoeff {k : ℕ} (f : (Fin k → ZMod 2) → ZMod 2) (S : Finset (Fin k)) : ℝ :=
  (∑ x : Fin k → ZMod 2, f2Sign (f x) * walshCharF2 S x) / (2 ^ k : ℝ)

/-- Restriction fiber: all inputs `x : Fin k → ZMod 2` agreeing with `a` on subset `S`. -/
def restrictionFiber {k : ℕ} (S : Finset (Fin k)) (a : Fin k → ZMod 2) :
    Finset (Fin k → ZMod 2) :=
  Finset.univ.filter fun x => ∀ i ∈ S, x i = a i

@[simp] theorem mem_restrictionFiber {k : ℕ} {S : Finset (Fin k)} {a x : Fin k → ZMod 2} :
    x ∈ restrictionFiber S a ↔ ∀ i ∈ S, x i = a i := by
  simp [restrictionFiber]

/-- Exact cardinality of `restrictionFiber S a`: `2 ^ (k - S.card)`. -/
theorem card_restrictionFiber {k : ℕ} (S : Finset (Fin k)) (a : Fin k → ZMod 2) :
    (restrictionFiber S a).card = 2 ^ (k - S.card) := by
  classical
  have hbij : (restrictionFiber S a).card = Fintype.card ((Sᶜ : Finset (Fin k)) → ZMod 2) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij
      (fun x _ => fun i : (Sᶜ : Finset (Fin k)) => x i.1) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro x₁ hx₁ x₂ hx₂ hEq
      have h1 := mem_restrictionFiber.mp hx₁
      have h2 := mem_restrictionFiber.mp hx₂
      funext i
      by_cases hi : i ∈ S
      · rw [h1 i hi, h2 i hi]
      · exact congrFun hEq ⟨i, Finset.mem_compl.mpr hi⟩
    · intro g _
      refine ⟨fun i => if hi : i ∈ S then a i else g ⟨i, Finset.mem_compl.mpr hi⟩, ?_, ?_⟩
      · rw [mem_restrictionFiber]
        intro i hi
        simp [hi]
      · funext ⟨i, hi⟩
        have hnot : i ∉ S := Finset.mem_compl.mp hi
        simp [hnot]
  rw [hbij, Fintype.card_fun, ZMod.card, Fintype.card_coe, Finset.card_compl, Fintype.card_fin]

/-- Exact balance on a finite domain `A` is equivalent to vanishing of the `±1` sign sum. -/
theorem card_filter_zero_eq_one_iff_sum_f2Sign {α : Type*} (A : Finset α) (f : α → ZMod 2) :
    (A.filter fun x => f x = 0).card = (A.filter fun x => f x = 1).card ↔
      ∑ x ∈ A, f2Sign (f x) = 0 := by
  have hsum : (∑ x ∈ A, f2Sign (f x)) =
      ((A.filter fun x => f x = 0).card : ℝ) - ((A.filter fun x => f x = 1).card : ℝ) := by
    have hsplit := (Finset.sum_filter_add_sum_filter_not A (fun x => f x = 0)
      (fun x => f2Sign (f x))).symm
    have h0 : (∑ x ∈ A.filter (fun x => f x = 0), f2Sign (f x)) =
        ((A.filter fun x => f x = 0).card : ℝ) := by
      have : ∀ x ∈ A.filter (fun x => f x = 0), f2Sign (f x) = 1 := fun x hx => by
        rw [(Finset.mem_filter.mp hx).2]; rfl
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
    have h1set : A.filter (fun x => ¬ f x = 0) = A.filter (fun x => f x = 1) := by
      ext x
      simp only [Finset.mem_filter, f2_ne_zero_iff]
    have h1 : (∑ x ∈ A.filter (fun x => ¬ f x = 0), f2Sign (f x)) =
        -((A.filter fun x => f x = 1).card : ℝ) := by
      rw [h1set]
      have : ∀ x ∈ A.filter (fun x => f x = 1), f2Sign (f x) = -1 := fun x hx => by
        rw [(Finset.mem_filter.mp hx).2]; exact f2Sign_one
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hsplit, h0, h1]
    ring
  rw [hsum, sub_eq_zero]
  exact_mod_cast Iff.rfl

/-- **Exact Algebraic `r`-Resilience (`IsResilient r f`):**
A Boolean function `f : (Fin k → ZMod 2) → ZMod 2` is `r`-resilient if fixing any subset `S`
of at most `r` input variables to any values `a` still yields a perfectly balanced `50/50` output
distribution over the remaining `2 ^ (k - |S|)` assignments. -/
def IsResilient {k : ℕ} (r : ℕ) (f : (Fin k → ZMod 2) → ZMod 2) : Prop :=
  ∀ (S : Finset (Fin k)) (a : Fin k → ZMod 2), S.card ≤ r →
    ((restrictionFiber S a).filter fun x => f x = 0).card =
      ((restrictionFiber S a).filter fun x => f x = 1).card

theorem IsResilient.mono {k r₁ r₂ : ℕ} {f : (Fin k → ZMod 2) → ZMod 2}
    (hr : r₁ ≤ r₂) (hf : IsResilient r₂ f) : IsResilient r₁ f :=
  fun S a hS => hf S a (le_trans hS hr)

theorem isResilient_iff_sum_f2Sign_zero {k r : ℕ} (f : (Fin k → ZMod 2) → ZMod 2) :
    IsResilient r f ↔
      ∀ (S : Finset (Fin k)) (a : Fin k → ZMod 2), S.card ≤ r →
        ∑ x ∈ restrictionFiber S a, f2Sign (f x) = 0 := by
  constructor
  · intro h S a hS
    exact (card_filter_zero_eq_one_iff_sum_f2Sign _ _).mp (h S a hS)
  · intro h S a hS
    exact (card_filter_zero_eq_one_iff_sum_f2Sign _ _).mpr (h S a hS)

/-- **Exact Walsh–Fourier Characterization of `r`-Resilience (`isResilient_iff_walsh_zero`):**
`f` is `r`-resilient if and only if EVERY Walsh–Fourier coefficient of weight `≤ r` vanishes:
`∀ S, S.card ≤ r → walshCoeff f S = 0`. -/
theorem isResilient_iff_walsh_zero {k r : ℕ} (f : (Fin k → ZMod 2) → ZMod 2) :
    IsResilient r f ↔ ∀ S : Finset (Fin k), S.card ≤ r → walshCoeff f S = 0 := by
  rw [isResilient_iff_sum_f2Sign_zero]
  constructor
  · intro hRes S hS
    unfold walshCoeff
    have hzero : (∑ x : Fin k → ZMod 2, f2Sign (f x) * walshCharF2 S x) = 0 := by
      -- Partition `Fin k → ZMod 2` by restriction `x|_S : S → ZMod 2`.
      let restr : (Fin k → ZMod 2) → (S → ZMod 2) := fun x i => x i.1
      rw [← Finset.sum_fiberwise_of_maps_to (g := restr)
        (t := (Finset.univ : Finset (S → ZMod 2))) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_eq_zero fun aS _ => ?_
      let a : Fin k → ZMod 2 := fun i => if hi : i ∈ S then aS ⟨i, hi⟩ else 0
      have hfib : (Finset.univ.filter fun x : Fin k → ZMod 2 => restr x = aS) =
          restrictionFiber S a := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_restrictionFiber, restr, a]
        constructor
        · intro hEq i hi
          simp only [hi, ↓reduceDIte]
          exact congrFun hEq ⟨i, hi⟩
        · intro hall
          funext ⟨i, hi⟩
          simpa [hi] using hall i hi
      rw [hfib]
      have hconst : ∀ x ∈ restrictionFiber S a,
          f2Sign (f x) * walshCharF2 S x = f2Sign (f x) * walshCharF2 S a := by
        intro x hx
        congr 1
        unfold walshCharF2
        congr 1
        exact Finset.sum_congr rfl fun i hi => mem_restrictionFiber.mp hx i hi
      rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul, hRes S a hS, zero_mul]
    rw [hzero, zero_div]
  · intro hWalsh S a hS
    -- Walsh indicator identity: `∏_{i ∈ S} (1 + f2Sign (x i + a i)) = 2^|S| · 1_{x ∈ fiber S a}`.
    have hind : ∀ x : Fin k → ZMod 2,
        (∏ i ∈ S, (1 + f2Sign (x i + a i))) =
          if x ∈ restrictionFiber S a then (2 : ℝ) ^ S.card else 0 := by
      intro x
      by_cases hx : x ∈ restrictionFiber S a
      · simp only [hx, ↓reduceIte]
        have hterm : ∀ i ∈ S, (1 + f2Sign (x i + a i)) = (2 : ℝ) := by
          intro i hi
          rw [mem_restrictionFiber.mp hx i hi, f2_add_self, f2Sign_zero]
          norm_num
        rw [Finset.prod_congr rfl hterm, Finset.prod_const]
      · simp only [hx, ↓reduceIte]
        rw [mem_restrictionFiber] at hx
        push Not at hx
        obtain ⟨i₀, hi₀S, hi₀ne⟩ := hx
        have h1 : x i₀ + a i₀ = 1 := (f2_ne_zero_iff _).mp (fun h0 => hi₀ne ((f2_add_eq_zero_iff _ _).mp h0))
        refine Finset.prod_eq_zero hi₀S ?_
        rw [h1, f2Sign_one]
        norm_num
    have hexpand : ∀ x : Fin k → ZMod 2,
        (∏ i ∈ S, (1 + f2Sign (x i + a i))) =
          ∑ T ∈ S.powerset, walshCharF2 T a * walshCharF2 T x := by
      intro x
      rw [Finset.prod_one_add]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [walshCharF2_eq_prod, walshCharF2_eq_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [f2Sign_add, mul_comm]
    have hmul : (2 : ℝ) ^ S.card * (∑ x ∈ restrictionFiber S a, f2Sign (f x)) = 0 := by
      calc (2 : ℝ) ^ S.card * (∑ x ∈ restrictionFiber S a, f2Sign (f x))
          = ∑ x ∈ restrictionFiber S a, f2Sign (f x) * (2 : ℝ) ^ S.card := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => mul_comm _ _
        _ = ∑ x : Fin k → ZMod 2,
              if x ∈ restrictionFiber S a then f2Sign (f x) * (2 : ℝ) ^ S.card else 0 := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        _ = ∑ x : Fin k → ZMod 2, f2Sign (f x) * (∏ i ∈ S, (1 + f2Sign (x i + a i))) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [hind x]
            split_ifs <;> ring
        _ = ∑ x : Fin k → ZMod 2,
              ∑ T ∈ S.powerset, walshCharF2 T a * (f2Sign (f x) * walshCharF2 T x) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [hexpand x, Finset.mul_sum]
            refine Finset.sum_congr rfl fun T _ => by ring
        _ = ∑ T ∈ S.powerset,
              walshCharF2 T a * (∑ x : Fin k → ZMod 2, f2Sign (f x) * walshCharF2 T x) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun T _ => (Finset.mul_sum _ _ _).symm
        _ = 0 := by
            refine Finset.sum_eq_zero fun T hT => ?_
            have hTcard : T.card ≤ r :=
              le_trans (Finset.card_le_card (Finset.mem_powerset.mp hT)) hS
            have hW := hWalsh T hTcard
            unfold walshCoeff at hW
            have h2pos : (2 ^ k : ℝ) ≠ 0 := by positivity
            have hsum0 : (∑ x : Fin k → ZMod 2, f2Sign (f x) * walshCharF2 T x) = 0 :=
              (div_eq_zero_iff.mp hW).resolve_right h2pos
            rw [hsum0, mul_zero]
    have h2S : (2 : ℝ) ^ S.card ≠ 0 := by positivity
    exact (mul_eq_zero.mp hmul).resolve_left h2S

/-- Fixing one coordinate `j` to `val` drops resilience by at most `1`:
an `(r + 1)`-resilient function on `Fin (k + 1)` restricts to an `r`-resilient function on `Fin k`. -/
theorem isResilient_restrict_one {k r : ℕ} {f : (Fin (k + 1) → ZMod 2) → ZMod 2}
    (hf : IsResilient (r + 1) f) (j : Fin (k + 1)) (val : ZMod 2) :
    IsResilient r (fun x : Fin k → ZMod 2 => f (j.insertNth val x)) := by
  intro S a hS
  let S' : Finset (Fin (k + 1)) := insert j (S.map ⟨j.succAbove, j.succAbove_right_injective⟩)
  let a' : Fin (k + 1) → ZMod 2 := j.insertNth val a
  have hjNot : j ∉ S.map ⟨j.succAbove, j.succAbove_right_injective⟩ := by
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
    intro i _
    exact j.succAbove_ne i
  have hS'card : S'.card ≤ r + 1 := by
    rw [Finset.card_insert_of_notMem hjNot, Finset.card_map]
    omega
  have hres := hf S' a' hS'card
  have hbij : ∀ target : ZMod 2,
      ((restrictionFiber S a).filter fun x => f (j.insertNth val x) = target).card =
      ((restrictionFiber S' a').filter fun y => f y = target).card := by
    intro target
    refine Finset.card_bij (fun x _ => j.insertNth val x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, mem_restrictionFiber] at hx ⊢
      refine ⟨?_, hx.2⟩
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | huMap
      · simp [a']
      · rcases Finset.mem_map.mp huMap with ⟨i, hiS, rfl⟩
        simp only [Function.Embedding.coeFn_mk, a', Fin.insertNth_apply_succAbove]
        exact hx.1 i hiS
    · intro x₁ _ x₂ _ hEq
      funext i
      have h := congrFun hEq (j.succAbove i)
      simpa using h
    · intro y hy
      simp only [Finset.mem_filter, mem_restrictionFiber] at hy
      refine ⟨j.removeNth y, ?_, ?_⟩
      · simp only [Finset.mem_filter, mem_restrictionFiber]
        have hyj : y j = val := by
          have := hy.1 j (Finset.mem_insert_self j _)
          simpa [a'] using this
        have hre : j.insertNth val (j.removeNth y) = y := by
          rw [← hyj, Fin.insertNth_self_removeNth]
        refine ⟨?_, by rw [hre]; exact hy.2⟩
        intro i hiS
        have hmem : j.succAbove i ∈ S' :=
          Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨i, hiS, rfl⟩)
        have hEq := hy.1 (j.succAbove i) hmem
        simpa [a', Fin.removeNth] using hEq
      · have hyj : y j = val := by
          have := hy.1 j (Finset.mem_insert_self j _)
          simpa [a'] using this
        rw [← hyj, Fin.insertNth_self_removeNth]
  rw [hbij 0, hbij 1]
  exact hres

/-! ### Exact Goldreich Resilience Ladder (`Goldreich3`, `Goldreich4`, `Goldreich5`, `GoldreichR r`) -/

/-- General `r`-resilient Goldreich predicate on `r + 3` bits:
`goldreichPred r x = (∑_{i < r + 1} x_i) + x_{r+1} * x_{r+2}`.
* `r = 0`: `Goldreich3` (`x_0 ⊕ x_1 x_2`)
* `r = 1`: `Goldreich4` (`x_0 ⊕ x_1 ⊕ x_2 x_3`)
* `r = 2`: `Goldreich5` (`x_0 ⊕ x_1 ⊕ x_2 ⊕ x_3 x_4`) -/
def goldreichPred (r : ℕ) (x : Fin (r + 3) → ZMod 2) : ZMod 2 :=
  (∑ i : Fin (r + 1), x ⟨i.val, by omega⟩) + x ⟨r + 1, by omega⟩ * x ⟨r + 2, by omega⟩

/-- Concrete `Goldreich3` predicate (`r = 0`). -/
def goldreich3Pred : (Fin 3 → ZMod 2) → ZMod 2 := goldreichPred 0

/-- Concrete `Goldreich4` predicate (`r = 1`). -/
def goldreich4Pred : (Fin 4 → ZMod 2) → ZMod 2 := goldreichPred 1

/-- Concrete `Goldreich5` predicate (`r = 2`). -/
def goldreich5Pred : (Fin 5 → ZMod 2) → ZMod 2 := goldreichPred 2

theorem goldreich3Pred_apply (x : Fin 3 → ZMod 2) :
    goldreich3Pred x = x 0 + x 1 * x 2 := by
  simp [goldreich3Pred, goldreichPred]

theorem goldreich4Pred_apply (x : Fin 4 → ZMod 2) :
    goldreich4Pred x = x 0 + x 1 + x 2 * x 3 := by
  simp [goldreich4Pred, goldreichPred, Fin.sum_univ_two]

theorem goldreich5Pred_apply (x : Fin 5 → ZMod 2) :
    goldreich5Pred x = x 0 + x 1 + x 2 + x 3 * x 4 := by
  simp [goldreich5Pred, goldreichPred, Fin.sum_univ_three]

/-- The set of `r + 1` linear input indices `{0, ..., r}` of `goldreichPred r`. -/
def linIdxSet (r : ℕ) : Finset (Fin (r + 3)) :=
  Finset.univ.filter fun j : Fin (r + 3) => j.val < r + 1

theorem card_linIdxSet (r : ℕ) : (linIdxSet r).card = r + 1 := by
  have hbij : (linIdxSet r).card = (Finset.univ : Finset (Fin (r + 1))).card := by
    refine Finset.card_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro j₁ _ j₂ _ hEq
      exact Fin.ext (congrArg (Fin.val : Fin (r + 1) → ℕ) hEq)
    · intro i _
      exact ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩
  simpa using hbij

/-- **Positive Direction of the Goldreich Resilience Ladder (`goldreichPred_isResilient`):**
For EVERY `r : ℕ`, `goldreichPred r` is `r`-resilient (fixing any `≤ r` variables leaves at least
one free linear XOR variable, whose bit-flip involution pairs `0`-outputs and `1`-outputs 1-to-1). -/
theorem goldreichPred_isResilient (r : ℕ) : IsResilient r (goldreichPred r) := by
  intro S a hS
  have hlt : S.card < (linIdxSet r).card := by rw [card_linIdxSet]; omega
  obtain ⟨j, hjLin, hjNotS⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hjLt : j.val < r + 1 := (Finset.mem_filter.mp hjLin).2
  let flipJ : (Fin (r + 3) → ZMod 2) → (Fin (r + 3) → ZMod 2) :=
    fun x => Function.update x j (x j + 1)
  have hflip_invol : ∀ x, flipJ (flipJ x) = x := by
    intro x
    funext i
    by_cases hi : i = j
    · subst hi; simp [flipJ, add_assoc, f2_add_self]
    · simp [flipJ, hi]
  have hflip_eval : ∀ x, goldreichPred r (flipJ x) = goldreichPred r x + 1 := by
    intro x
    unfold goldreichPred
    have hq1 : flipJ x ⟨r + 1, by omega⟩ = x ⟨r + 1, by omega⟩ := by
      have hne : (⟨r + 1, by omega⟩ : Fin (r + 3)) ≠ j := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      simp [flipJ, hne]
    have hq2 : flipJ x ⟨r + 2, by omega⟩ = x ⟨r + 2, by omega⟩ := by
      have hne : (⟨r + 2, by omega⟩ : Fin (r + 3)) ≠ j := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      simp [flipJ, hne]
    let j0 : Fin (r + 1) := ⟨j.val, hjLt⟩
    have hlin : (∑ i : Fin (r + 1), flipJ x ⟨i.val, by omega⟩) =
        (∑ i : Fin (r + 1), x ⟨i.val, by omega⟩) + 1 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j0),
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j0)]
      have hhead : flipJ x ⟨j0.val, by omega⟩ = x ⟨j0.val, by omega⟩ + 1 := by
        have hEq : (⟨j0.val, by omega⟩ : Fin (r + 3)) = j := Fin.ext rfl
        rw [hEq]
        simp [flipJ]
      have htail :
          (∑ i ∈ Finset.univ.erase j0, flipJ x ⟨i.val, by omega⟩) =
            ∑ i ∈ Finset.univ.erase j0, x ⟨i.val, by omega⟩ := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hne : (⟨i.val, by omega⟩ : Fin (r + 3)) ≠ j := by
          intro h
          apply (Finset.mem_erase.mp hi).1
          exact Fin.ext (congrArg (Fin.val : Fin (r + 3) → ℕ) h)
        simp [flipJ, hne]
      rw [hhead, htail]
      ring
    rw [hq1, hq2, hlin]
    ring
  refine Finset.card_bij (fun x _ => flipJ x) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, mem_restrictionFiber] at hx ⊢
    refine ⟨?_, ?_⟩
    · intro i hiS
      have hne : i ≠ j := fun h => hjNotS (h ▸ hiS)
      simp [flipJ, hne, hx.1 i hiS]
    · rw [hflip_eval x, hx.2, zero_add]
  · intro x₁ _ x₂ _ hEq
    have := congrArg flipJ hEq
    simpa [hflip_invol] using this
  · intro y hy
    simp only [Finset.mem_filter, mem_restrictionFiber] at hy
    refine ⟨flipJ y, ?_, hflip_invol y⟩
    simp only [Finset.mem_filter, mem_restrictionFiber]
    refine ⟨?_, ?_⟩
    · intro i hiS
      have hne : i ≠ j := fun h => hjNotS (h ▸ hiS)
      simp [flipJ, hne, hy.1 i hiS]
    · rw [hflip_eval y, hy.2, f2_add_self]

/-- Fixing all `r + 1` linear variables of `goldreichPred r` to `0` collapses the predicate to the
pure quadratic `AND` `x_{r+1} * x_{r+2}` with exact `3 : 1` output bias (`3` zeros vs. `1` one). -/
theorem goldreichPred_lin_fixed_bias (r : ℕ) :
    ((restrictionFiber (linIdxSet r) (fun _ => 0)).filter fun x => goldreichPred r x = 0).card = 3 ∧
    ((restrictionFiber (linIdxSet r) (fun _ => 0)).filter fun x => goldreichPred r x = 1).card = 1 := by
  let e : (Fin 2 → ZMod 2) → (Fin (r + 3) → ZMod 2) := fun p j =>
    if j.val = r + 1 then p 0 else if j.val = r + 2 then p 1 else 0
  have he_eval : ∀ p : Fin 2 → ZMod 2, goldreichPred r (e p) = p 0 * p 1 := by
    intro p
    unfold goldreichPred
    have hlin : (∑ i : Fin (r + 1), e p ⟨i.val, by omega⟩) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have h1 : i.val ≠ r + 1 := by omega
      have h2 : i.val ≠ r + 2 := by omega
      simp [e, h1, h2]
    have hq1 : e p ⟨r + 1, by omega⟩ = p 0 := by simp [e]
    have hq2 : e p ⟨r + 2, by omega⟩ = p 1 := by
      simp [e]
    rw [hlin, zero_add, hq1, hq2]
  have hcard : ∀ target : ZMod 2,
      ((restrictionFiber (linIdxSet r) (fun _ => 0)).filter fun x => goldreichPred r x = target).card =
      ((Finset.univ : Finset (Fin 2 → ZMod 2)).filter fun p => p 0 * p 1 = target).card := by
    intro target
    symm
    refine Finset.card_bij (fun p _ => e p) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_restrictionFiber] at hp ⊢
      refine ⟨?_, by rw [he_eval p, hp]⟩
      intro j hj
      have hlt : j.val < r + 1 := (Finset.mem_filter.mp hj).2
      have h1 : j.val ≠ r + 1 := by omega
      have h2 : j.val ≠ r + 2 := by omega
      simp [e, h1, h2]
    · intro p₁ _ p₂ _ hEq
      funext idx
      fin_cases idx
      · have h := congrFun hEq ⟨r + 1, by omega⟩
        simpa [e] using h
      · have h := congrFun hEq ⟨r + 2, by omega⟩
        have hne : r + 2 ≠ r + 1 := by omega
        simpa [e, hne] using h
    · intro x hx
      simp only [Finset.mem_filter, mem_restrictionFiber] at hx
      let p : Fin 2 → ZMod 2 := ![x ⟨r + 1, by omega⟩, x ⟨r + 2, by omega⟩]
      have hxe : e p = x := by
        funext j
        by_cases h1 : j.val = r + 1
        · have hj : j = ⟨r + 1, by omega⟩ := Fin.ext h1
          rw [hj]; simp [e, p]
        · by_cases h2 : j.val = r + 2
          · have hj : j = ⟨r + 2, by omega⟩ := Fin.ext h2
            rw [hj]; simp [e, p]
          · have hlt : j.val < r + 1 := by have := j.isLt; omega
            have hmem : j ∈ linIdxSet r := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩
            have hx0 := hx.1 j hmem
            simp [e, h1, h2, hx0]
      refine ⟨p, ?_, hxe⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← he_eval p, hxe, hx.2]
  rw [hcard 0, hcard 1]
  exact ⟨by decide, by decide⟩

/-- Exact weight-`(r + 1)` Walsh–Fourier coefficient of `goldreichPred r` on its linear support:
`walshCoeff (goldreichPred r) (linIdxSet r) = 1 / 2`. -/
theorem goldreichPred_walshCoeff_linIdxSet (r : ℕ) :
    walshCoeff (goldreichPred r) (linIdxSet r) = 1 / 2 := by
  unfold walshCoeff
  have hprod : ∀ x : Fin (r + 3) → ZMod 2,
      f2Sign (goldreichPred r x) * walshCharF2 (linIdxSet r) x =
        f2Sign (x ⟨r + 1, by omega⟩ * x ⟨r + 2, by omega⟩) := by
    intro x
    unfold goldreichPred walshCharF2
    have hsumEq : (∑ j ∈ linIdxSet r, x j) = ∑ i : Fin (r + 1), x ⟨i.val, by omega⟩ := by
      refine Finset.sum_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro j₁ _ j₂ _ hEq; exact Fin.ext (congrArg (Fin.val : Fin (r + 1) → ℕ) hEq)
      · intro i _; exact ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩
      · intro _ _; rfl
    rw [hsumEq, f2Sign_add, mul_comm (f2Sign _) (f2Sign (_ * _)), mul_assoc, f2Sign_mul_self, mul_one]
  simp_rw [hprod]
  -- Group by `(x (r+1), x (r+2))` and sum over the `2^(r+1)` linear assignments.
  let proj : (Fin (r + 3) → ZMod 2) → (Fin 2 → ZMod 2) :=
    fun x => ![x ⟨r + 1, by omega⟩, x ⟨r + 2, by omega⟩]
  rw [← Finset.sum_fiberwise_of_maps_to (g := proj)
    (t := (Finset.univ : Finset (Fin 2 → ZMod 2))) (fun _ _ => Finset.mem_univ _)]
  have hfib_card : ∀ p : Fin 2 → ZMod 2,
      (Finset.univ.filter fun x : Fin (r + 3) → ZMod 2 => proj x = p).card = 2 ^ (r + 1) := by
    intro p
    let Q : Finset (Fin (r + 3)) := {⟨r + 1, by omega⟩, ⟨r + 2, by omega⟩}
    have hne : (⟨r + 1, by omega⟩ : Fin (r + 3)) ≠ ⟨r + 2, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hQcard : Q.card = 2 := Finset.card_pair hne
    let a : Fin (r + 3) → ZMod 2 := fun j =>
      if j.val = r + 1 then p 0 else if j.val = r + 2 then p 1 else 0
    have hset : (Finset.univ.filter fun x : Fin (r + 3) → ZMod 2 => proj x = p) =
        restrictionFiber Q a := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_restrictionFiber, Q,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hEq j hj
        rcases hj with rfl | rfl
        · have h0 := congrFun hEq 0
          simpa [proj, a] using h0
        · have h1 := congrFun hEq 1
          have h21 : r + 2 ≠ r + 1 := by omega
          simpa [proj, a, h21] using h1
      · intro hall
        funext idx
        fin_cases idx
        · have h0 := hall ⟨r + 1, by omega⟩ (Or.inl rfl)
          simpa [proj, a] using h0
        · have h1 := hall ⟨r + 2, by omega⟩ (Or.inr rfl)
          have h21 : r + 2 ≠ r + 1 := by omega
          simpa [proj, a, h21] using h1
    rw [hset, card_restrictionFiber, hQcard]
    rfl
  have hinner : ∀ p : Fin 2 → ZMod 2,
      (∑ x ∈ Finset.univ.filter (fun x : Fin (r + 3) → ZMod 2 => proj x = p),
          f2Sign (x ⟨r + 1, by omega⟩ * x ⟨r + 2, by omega⟩)) =
        (2 ^ (r + 1) : ℝ) * f2Sign (p 0 * p 1) := by
    intro p
    have hconst : ∀ x ∈ Finset.univ.filter (fun x : Fin (r + 3) → ZMod 2 => proj x = p),
        f2Sign (x ⟨r + 1, by omega⟩ * x ⟨r + 2, by omega⟩) = f2Sign (p 0 * p 1) := by
      intro x hx
      have hEq := (Finset.mem_filter.mp hx).2
      have h0 : x ⟨r + 1, by omega⟩ = p 0 := congrFun hEq 0
      have h1 : x ⟨r + 2, by omega⟩ = p 1 := congrFun hEq 1
      rw [h0, h1]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hfib_card p, nsmul_eq_mul]
    push_cast
    rfl
  simp_rw [hinner, ← Finset.mul_sum]
  have hsum2 : (∑ p : Fin 2 → ZMod 2, f2Sign (p 0 * p 1)) = 2 := by
    have hpair := card_filter_zero_eq_one_iff_sum_f2Sign
      (Finset.univ : Finset (Fin 2 → ZMod 2)) (fun p => p 0 * p 1)
    have hc0 : ((Finset.univ : Finset (Fin 2 → ZMod 2)).filter fun p => p 0 * p 1 = 0).card = 3 := by
      decide
    have hc1 : ((Finset.univ : Finset (Fin 2 → ZMod 2)).filter fun p => p 0 * p 1 = 1).card = 1 := by
      decide
    have hsplit := (Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset (Fin 2 → ZMod 2)) (fun p => p 0 * p 1 = 0)
      (fun p => f2Sign (p 0 * p 1))).symm
    have h0 : (∑ p ∈ Finset.univ.filter (fun p : Fin 2 → ZMod 2 => p 0 * p 1 = 0),
        f2Sign (p 0 * p 1)) = 3 := by
      have : ∀ p ∈ Finset.univ.filter (fun p : Fin 2 → ZMod 2 => p 0 * p 1 = 0),
          f2Sign (p 0 * p 1) = 1 := fun p hp => by rw [(Finset.mem_filter.mp hp).2]; rfl
      rw [Finset.sum_congr rfl this, Finset.sum_const, hc0]; norm_num
    have h1set : (Finset.univ.filter fun p : Fin 2 → ZMod 2 => ¬ p 0 * p 1 = 0) =
        Finset.univ.filter fun p : Fin 2 → ZMod 2 => p 0 * p 1 = 1 := by
      ext p; simp [f2_ne_zero_iff]
    have h1 : (∑ p ∈ Finset.univ.filter (fun p : Fin 2 → ZMod 2 => ¬ p 0 * p 1 = 0),
        f2Sign (p 0 * p 1)) = -1 := by
      rw [h1set]
      have : ∀ p ∈ Finset.univ.filter (fun p : Fin 2 → ZMod 2 => p 0 * p 1 = 1),
          f2Sign (p 0 * p 1) = -1 := fun p hp => by rw [(Finset.mem_filter.mp hp).2]; exact f2Sign_one
      rw [Finset.sum_congr rfl this, Finset.sum_const, hc1]; norm_num
    rw [hsplit, h0, h1]
    norm_num
  rw [hsum2]
  have hpow : (2 ^ (r + 3) : ℝ) = (2 ^ (r + 1) : ℝ) * 4 := by
    rw [show r + 3 = (r + 1) + 2 by omega, pow_add]
    norm_num
  rw [hpow]
  have hne : (2 ^ (r + 1) : ℝ) ≠ 0 := by positivity
  field_simp [hne]
  norm_num

/-- **Negative Direction of the Goldreich Resilience Ladder (`goldreichPred_not_isResilient_succ`):**
For EVERY `r : ℕ`, `goldreichPred r` is NOT `(r + 1)`-resilient. -/
theorem goldreichPred_not_isResilient_succ (r : ℕ) : ¬ IsResilient (r + 1) (goldreichPred r) := by
  intro hRes
  have hbal := hRes (linIdxSet r) (fun _ => 0) (by rw [card_linIdxSet])
  have hbias := goldreichPred_lin_fixed_bias r
  omega

/-- **General Goldreich Exact Resilience Theorem (`goldreichPred_exact_resilience`):**
For EVERY `r : ℕ`, `goldreichPred r` is **EXACTLY `r`-resilient**:
1. `IsResilient r (goldreichPred r)` (all Walsh coefficients of weight `≤ r` vanish);
2. `¬ IsResilient (r + 1) (goldreichPred r)`;
3. Exact weight-`(r + 1)` Walsh coefficient `walshCoeff (goldreichPred r) (linIdxSet r) = 1 / 2`. -/
theorem goldreichPred_exact_resilience (r : ℕ) :
    IsResilient r (goldreichPred r) ∧
    ¬ IsResilient (r + 1) (goldreichPred r) ∧
    (∀ S : Finset (Fin (r + 3)), S.card ≤ r → walshCoeff (goldreichPred r) S = 0) ∧
    walshCoeff (goldreichPred r) (linIdxSet r) = 1 / 2 :=
  ⟨goldreichPred_isResilient r,
   goldreichPred_not_isResilient_succ r,
   (isResilient_iff_walsh_zero (goldreichPred r)).mp (goldreichPred_isResilient r),
   goldreichPred_walshCoeff_linIdxSet r⟩

/-- **`Goldreich3` (`x₀ ⊕ x₁ x₂`) is EXACTLY `0`-resilient** (balanced globally, NOT `1`-resilient,
with exact degree-1 Walsh bias `f̂({0}) = 1/2`). -/
theorem goldreich3_exact_resilience :
    IsResilient 0 goldreich3Pred ∧
    ¬ IsResilient 1 goldreich3Pred ∧
    walshCoeff goldreich3Pred {0} = 1 / 2 := by
  have h := goldreichPred_exact_resilience 0
  have hset : linIdxSet 0 = ({0} : Finset (Fin 3)) := by decide
  exact ⟨h.1, h.2.1, hset ▸ h.2.2.2⟩

/-- **`Goldreich4` (`x₀ ⊕ x₁ ⊕ x₂ x₃`) is EXACTLY `1`-resilient** (all weight-`≤ 1` Walsh
coefficients vanish, NOT `2`-resilient, with exact degree-2 Walsh bias `f̂({0, 1}) = 1/2`). -/
theorem goldreich4_exact_resilience :
    IsResilient 1 goldreich4Pred ∧
    ¬ IsResilient 2 goldreich4Pred ∧
    (∀ S : Finset (Fin 4), S.card ≤ 1 → walshCoeff goldreich4Pred S = 0) ∧
    walshCoeff goldreich4Pred {0, 1} = 1 / 2 := by
  have h := goldreichPred_exact_resilience 1
  have hset : linIdxSet 1 = ({0, 1} : Finset (Fin 4)) := by decide
  exact ⟨h.1, h.2.1, h.2.2.1, hset ▸ h.2.2.2⟩

/-- **`Goldreich5` (`x₀ ⊕ x₁ ⊕ x₂ ⊕ x₃ x₄`) is EXACTLY `2`-resilient** (all weight-`≤ 2` Walsh
coefficients vanish, NOT `3`-resilient, with exact degree-3 Walsh bias `f̂({0, 1, 2}) = 1/2`). -/
theorem goldreich5_exact_resilience :
    IsResilient 2 goldreich5Pred ∧
    ¬ IsResilient 3 goldreich5Pred ∧
    (∀ S : Finset (Fin 5), S.card ≤ 2 → walshCoeff goldreich5Pred S = 0) ∧
    walshCoeff goldreich5Pred {0, 1, 2} = 1 / 2 := by
  have h := goldreichPred_exact_resilience 2
  have hset : linIdxSet 2 = ({0, 1, 2} : Finset (Fin 5)) := by decide
  exact ⟨h.1, h.2.1, h.2.2.1, hset ▸ h.2.2.2⟩

/-! ### Paramagnetic Lock Theorem (Sum-Product BP & Exact `#SAT` Acyclic Factor Windows) -/

/-- Exact count of assignments on `restrictionFiber C a` matching `f x = y` AND `x u = b`
(proportional to the Sum-Product BP factor-to-variable message from `f = y` to wire `u` at
uniform `1/2` incoming beliefs under clamp set `C`). -/
def bpMessageCount {k : ℕ} (f : (Fin k → ZMod 2) → ZMod 2) (C : Finset (Fin k))
    (a : Fin k → ZMod 2) (u : Fin k) (y b : ZMod 2) : ℕ :=
  ((restrictionFiber C a).filter fun x => f x = y ∧ x u = b).card

/-- **BP Paramagnetic Lock Theorem (`bp_paramagnetic_lock_under_lt_r_clamps`):**
On ANY `r`-resilient gate `f`, clamping strictly fewer than `r` input wires (`C.card < r`) leaves:
1. Exact `50/50` output marginal on `f` (`|f = 0| = |f = 1| = 2^(k - |C| - 1)`), AND
2. Exact `50/50` Sum-Product BP factor-to-variable message `bpMessageCount ... 0 = bpMessageCount ... 1`
   on EVERY unclamped wire `u ∉ C` for EVERY target output bit `y : ZMod 2`!
In particular:
* `Goldreich4` (`r = 1`): `0` clamps lock BP identically at `1/2` (Wave 18 `100.0%` BP tie lock!);
* `Goldreich5` (`r = 2`): `0` or `1` clamp locks BP identically at `1/2` (Wave 19 `100.0%` 1-clamp lock!). -/
theorem bp_paramagnetic_lock_under_lt_r_clamps {k r : ℕ} {f : (Fin k → ZMod 2) → ZMod 2}
    (hf : IsResilient r f) (C : Finset (Fin k)) (a : Fin k → ZMod 2) (hC : C.card < r) :
    (((restrictionFiber C a).filter fun x => f x = 0).card =
      ((restrictionFiber C a).filter fun x => f x = 1).card) ∧
    (∀ u : Fin k, u ∉ C → ∀ y : ZMod 2,
      bpMessageCount f C a u y 0 = bpMessageCount f C a u y 1) := by
  refine ⟨hf C a (le_of_lt hC), fun u hu y => ?_⟩
  have hCu : (insert u C).card ≤ r := by
    rw [Finset.card_insert_of_notMem hu]
    omega
  have hfib_eq : ∀ b : ZMod 2,
      ((restrictionFiber C a).filter fun x => f x = y ∧ x u = b) =
        (restrictionFiber (insert u C) (Function.update a u b)).filter fun x => f x = y := by
    intro b
    ext x
    simp only [Finset.mem_filter, mem_restrictionFiber, Finset.mem_insert]
    constructor
    · rintro ⟨hxC, hfy, hxu⟩
      refine ⟨?_, hfy⟩
      rintro i (rfl | hiC)
      · simp [hxu]
      · have hne : i ≠ u := fun h => hu (h ▸ hiC)
        simp [hne, hxC i hiC]
    · rintro ⟨hxU, hfy⟩
      refine ⟨?_, hfy, ?_⟩
      · intro i hiC
        have hne : i ≠ u := fun h => hu (h ▸ hiC)
        have h := hxU i (Or.inr hiC)
        simpa [hne] using h
      · have h := hxU u (Or.inl rfl)
        simpa using h
  have hbal : ∀ b : ZMod 2,
      2 * ((restrictionFiber (insert u C) (Function.update a u b)).filter fun x => f x = y).card =
        2 ^ (k - (insert u C).card) := by
    intro b
    have heq := hf (insert u C) (Function.update a u b) hCu
    have hpart :
        ((restrictionFiber (insert u C) (Function.update a u b)).filter fun x => f x = 0).card +
        ((restrictionFiber (insert u C) (Function.update a u b)).filter fun x => f x = 1).card =
        (restrictionFiber (insert u C) (Function.update a u b)).card := by
      have hdisj : Disjoint
          ((restrictionFiber (insert u C) (Function.update a u b)).filter fun x => f x = 0)
          ((restrictionFiber (insert u C) (Function.update a u b)).filter fun x => f x = 1) := by
        rw [Finset.disjoint_left]
        intro x h0 h1
        have hv0 := (Finset.mem_filter.mp h0).2
        have hv1 := (Finset.mem_filter.mp h1).2
        rw [hv0] at hv1
        exact absurd hv1 (by decide)
      have hunion :
          ((restrictionFiber (insert u C) (Function.update a u b)).filter fun x => f x = 0) ∪
          ((restrictionFiber (insert u C) (Function.update a u b)).filter fun x => f x = 1) =
          restrictionFiber (insert u C) (Function.update a u b) := by
        ext x
        simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
        · intro hx
          rcases f2_eq_zero_or_one (f x) with h0 | h1
          · exact Or.inl ⟨hx, h0⟩
          · exact Or.inr ⟨hx, h1⟩
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    rw [card_restrictionFiber] at hpart
    rcases f2_eq_zero_or_one y with rfl | rfl <;> omega
  unfold bpMessageCount
  rw [hfib_eq 0, hfib_eq 1]
  have h0 := hbal 0
  have h1 := hbal 1
  omega

/-- **Sharp Lock-Breaking at Exactly `r` Clamps (`goldreichPred_bp_lock_broken_at_r_clamps`):**
On `goldreichPred r`, clamping the first `r` linear inputs `{0, ..., r - 1}` to `0` breaks the
BP paramagnetic tie on linear wire `r` given output `y = 0` to an exact **`3 : 1`** bias
(`bpMessageCount ... 0 = 3` vs. `bpMessageCount ... 1 = 1`)!
* `r = 0` (`Goldreich3`): `0` clamps already give `3 : 1` bias;
* `r = 1` (`Goldreich4`): `1` clamp breaks the lock to `3 : 1`;
* `r = 2` (`Goldreich5`): `2` clamps break the lock to `3 : 1`. -/
theorem goldreichPred_bp_lock_broken_at_r_clamps (r : ℕ) :
    let C : Finset (Fin (r + 3)) := Finset.univ.filter fun j : Fin (r + 3) => j.val < r
    C.card = r ∧
    (⟨r, by omega⟩ : Fin (r + 3)) ∉ C ∧
    bpMessageCount (goldreichPred r) C (fun _ => 0) ⟨r, by omega⟩ 0 0 = 3 ∧
    bpMessageCount (goldreichPred r) C (fun _ => 0) ⟨r, by omega⟩ 0 1 = 1 := by
  intro C
  have hCcard : C.card = r := by
    have hbij : C.card = (Finset.univ : Finset (Fin r)).card := by
      refine Finset.card_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro j₁ _ j₂ _ hEq; exact Fin.ext (congrArg (Fin.val : Fin r → ℕ) hEq)
      · intro i _; exact ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩
    simpa using hbij
  have hrNot : (⟨r, by omega⟩ : Fin (r + 3)) ∉ C := by simp [C]
  have h0 : bpMessageCount (goldreichPred r) C (fun _ => 0) ⟨r, by omega⟩ 0 0 = 3 := by
    unfold bpMessageCount
    have hset :
        ((restrictionFiber C (fun _ => 0)).filter fun x =>
          goldreichPred r x = 0 ∧ x ⟨r, by omega⟩ = 0) =
        (restrictionFiber (linIdxSet r) (fun _ => 0)).filter fun x => goldreichPred r x = 0 := by
      ext x
      simp only [Finset.mem_filter, mem_restrictionFiber, C, linIdxSet, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hxC, hgx, hxr⟩
        refine ⟨?_, hgx⟩
        intro i hi
        by_cases hir : i.val < r
        · exact hxC i hir
        · have heq : i = ⟨r, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [heq]; exact hxr
      · rintro ⟨hxL, hgx⟩
        refine ⟨fun i hi => hxL i (by omega), hgx, hxL ⟨r, by omega⟩ (by dsimp; omega)⟩
    rw [hset]
    exact (goldreichPred_lin_fixed_bias r).1
  have h1 : bpMessageCount (goldreichPred r) C (fun _ => 0) ⟨r, by omega⟩ 0 1 = 1 := by
    unfold bpMessageCount
    -- Flipping `x_r` from `1` to `0` pairs `(x_r = 1, g = 0)` bijectively with `(x_r = 0, g = 1)`.
    let j : Fin (r + 3) := ⟨r, by omega⟩
    let flipJ : (Fin (r + 3) → ZMod 2) → (Fin (r + 3) → ZMod 2) :=
      fun x => Function.update x j (x j + 1)
    have hflip_invol : ∀ x, flipJ (flipJ x) = x := by
      intro x; funext i
      by_cases hi : i = j
      · subst hi; simp [flipJ, add_assoc, f2_add_self]
      · simp [flipJ, hi]
    have hflip_eval : ∀ x, goldreichPred r (flipJ x) = goldreichPred r x + 1 := by
      intro x
      unfold goldreichPred
      have hq1 : flipJ x ⟨r + 1, by omega⟩ = x ⟨r + 1, by omega⟩ := by
        have hne : (⟨r + 1, by omega⟩ : Fin (r + 3)) ≠ j := by
          intro h; have := congrArg Fin.val h; dsimp [j] at this; omega
        simp [flipJ, hne]
      have hq2 : flipJ x ⟨r + 2, by omega⟩ = x ⟨r + 2, by omega⟩ := by
        have hne : (⟨r + 2, by omega⟩ : Fin (r + 3)) ≠ j := by
          intro h; have := congrArg Fin.val h; dsimp [j] at this; omega
        simp [flipJ, hne]
      let j0 : Fin (r + 1) := ⟨r, by omega⟩
      have hlin : (∑ i : Fin (r + 1), flipJ x ⟨i.val, by omega⟩) =
          (∑ i : Fin (r + 1), x ⟨i.val, by omega⟩) + 1 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j0),
            ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j0)]
        have hhead : flipJ x ⟨j0.val, by omega⟩ = x ⟨j0.val, by omega⟩ + 1 := by
          have hEq : (⟨j0.val, by omega⟩ : Fin (r + 3)) = j := Fin.ext rfl
          rw [hEq]; simp [flipJ]
        have htail :
            (∑ i ∈ Finset.univ.erase j0, flipJ x ⟨i.val, by omega⟩) =
              ∑ i ∈ Finset.univ.erase j0, x ⟨i.val, by omega⟩ := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hne : (⟨i.val, by omega⟩ : Fin (r + 3)) ≠ j := by
            intro h; apply (Finset.mem_erase.mp hi).1; exact Fin.ext (congrArg (Fin.val : Fin (r + 3) → ℕ) h)
          simp [flipJ, hne]
        rw [hhead, htail]; ring
      rw [hq1, hq2, hlin]; ring
    have hbij :
        ((restrictionFiber C (fun _ => 0)).filter fun x =>
          goldreichPred r x = 0 ∧ x j = 1).card =
        ((restrictionFiber (linIdxSet r) (fun _ => 0)).filter fun x =>
          goldreichPred r x = 1).card := by
      refine Finset.card_bij (fun x _ => flipJ x) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, mem_restrictionFiber, C, linIdxSet,
          Finset.mem_univ, true_and] at hx ⊢
        refine ⟨?_, ?_⟩
        · intro i hi
          by_cases hir : i.val < r
          · have hne : i ≠ j := by intro h; have := congrArg Fin.val h; dsimp [j] at this; omega
            simp [flipJ, hne, hx.1 i hir]
          · have heq : i = j := Fin.ext (by dsimp [j]; omega)
            rw [heq]; simp [flipJ, hx.2.2, f2_add_self]
        · rw [hflip_eval x, hx.2.1, zero_add]
      · intro x₁ _ x₂ _ hEq
        have := congrArg flipJ hEq
        simpa [hflip_invol] using this
      · intro y hy
        simp only [Finset.mem_filter, mem_restrictionFiber, linIdxSet,
          Finset.mem_univ, true_and] at hy
        refine ⟨flipJ y, ?_, hflip_invol y⟩
        simp only [Finset.mem_filter, mem_restrictionFiber, C, Finset.mem_univ, true_and]
        refine ⟨?_, ?_, ?_⟩
        · intro i hi
          have hne : i ≠ j := by intro h; have := congrArg Fin.val h; dsimp [j] at this; omega
          simp [flipJ, hne, hy.1 i (by omega)]
        · rw [hflip_eval y, hy.2, f2_add_self]
        · have hyj : y j = 0 := hy.1 j (by dsimp [j]; omega)
          simp [flipJ, hyj]
    rw [hbij]
    exact (goldreichPred_lin_fixed_bias r).2
  exact ⟨hCcard, hrNot, h0, h1⟩

/-- A local `k`-ary Boolean gate on `m` dials with injective input wiring `wires` and predicate `pred`. -/
structure LocalGate (m k : ℕ) where
  wires : Fin k → Fin m
  wires_inj : Function.Injective wires
  pred : (Fin k → ZMod 2) → ZMod 2

/-- The set of input dials read by a `LocalGate`. -/
def LocalGate.wireSet {m k : ℕ} (g : LocalGate m k) : Finset (Fin m) :=
  Finset.univ.image g.wires

/-- Evaluate a `LocalGate` on a global dial vector `x : Fin m → ZMod 2`. -/
def LocalGate.eval {m k : ℕ} (g : LocalGate m k) (x : Fin m → ZMod 2) : ZMod 2 :=
  g.pred (fun i => x (g.wires i))

/-- Exact `#SAT` balance lemma for a single `r`-resilient `LocalGate`: for ANY subset `B ⊆ Fin m`
intersecting `g.wireSet` in at most `r` dials, fixing all dials outside `U := g.wireSet \ B`
arbitrarily leaves EXACTLY `2 ^ (U.card - 1)` extensions to `U` satisfying `g.eval x = target`. -/
theorem localGate_private_extensions {m k r : ℕ} (g : LocalGate m k)
    (hRes : IsResilient r g.pred) (B : Finset (Fin m))
    (hB : (g.wireSet ∩ B).card ≤ r) (x₀ : Fin m → ZMod 2) (target : ZMod 2) :
    let U : Finset (Fin m) := g.wireSet \ B
    0 < U.card ∧
    ((Finset.univ.filter fun x : Fin m → ZMod 2 =>
        (∀ v ∉ U, x v = x₀ v) ∧ g.eval x = target).card) = 2 ^ (U.card - 1) := by
  classical
  intro U
  let S : Finset (Fin k) := Finset.univ.filter fun i : Fin k => g.wires i ∈ B
  have hS_bij : S.card = (g.wireSet ∩ B).card := by
    refine Finset.card_bij (fun i _ => g.wires i) ?_ ?_ ?_
    · intro i hi
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), hi⟩
    · intro i₁ _ i₂ _ hEq; exact g.wires_inj hEq
    · intro v hv
      rcases Finset.mem_inter.mp hv with ⟨himg, hvB⟩
      rcases Finset.mem_image.mp himg with ⟨i, _, rfl⟩
      exact ⟨i, by simp [S, hvB], rfl⟩
  have hS_le : S.card ≤ r := hS_bij.symm ▸ hB
  have hU_card : U.card = k - S.card := by
    have hwg : g.wireSet.card = k := by
      rw [LocalGate.wireSet, Finset.card_image_of_injective _ g.wires_inj, Finset.card_univ,
        Fintype.card_fin]
    have hsub : g.wireSet ∩ B ⊆ g.wireSet := Finset.inter_subset_left
    have hdiff : U = g.wireSet \ (g.wireSet ∩ B) := by
      ext v; simp only [U, Finset.mem_sdiff, Finset.mem_inter]; tauto
    rw [hdiff, Finset.card_sdiff_of_subset hsub, hwg, hS_bij]
  let a : Fin k → ZMod 2 := fun i => x₀ (g.wires i)
  have hbal := hRes S a hS_le
  have hpart :
      ((restrictionFiber S a).filter fun p => g.pred p = 0).card +
      ((restrictionFiber S a).filter fun p => g.pred p = 1).card = 2 ^ (k - S.card) := by
    have hdisj : Disjoint
        ((restrictionFiber S a).filter fun p => g.pred p = 0)
        ((restrictionFiber S a).filter fun p => g.pred p = 1) := by
      rw [Finset.disjoint_left]
      intro p h0 h1
      have hv0 := (Finset.mem_filter.mp h0).2
      have hv1 := (Finset.mem_filter.mp h1).2
      rw [hv0] at hv1
      exact absurd hv1 (by decide)
    have hunion :
        ((restrictionFiber S a).filter fun p => g.pred p = 0) ∪
        ((restrictionFiber S a).filter fun p => g.pred p = 1) = restrictionFiber S a := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
      · intro hp
        rcases f2_eq_zero_or_one (g.pred p) with h0 | h1
        · exact Or.inl ⟨hp, h0⟩
        · exact Or.inr ⟨hp, h1⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion, card_restrictionFiber]
  have hU_pos : 0 < U.card := by
    by_contra h0
    have hkz : k - S.card = 0 := by omega
    rw [hkz] at hpart
    omega
  have hhalf : ((restrictionFiber S a).filter fun p => g.pred p = target).card =
      2 ^ (U.card - 1) := by
    have hpow : 2 ^ (k - S.card) = 2 * 2 ^ (U.card - 1) := by
      have : k - S.card = (U.card - 1) + 1 := by omega
      rw [this, pow_succ']
    rw [hpow] at hpart
    rcases f2_eq_zero_or_one target with rfl | rfl <;> omega
  refine ⟨hU_pos, ?_⟩
  rw [← hhalf]
  refine Finset.card_bij (fun x _ => fun i => x (g.wires i)) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_restrictionFiber] at hx ⊢
    refine ⟨?_, hx.2⟩
    intro i hiS
    have hBmem : g.wires i ∈ B := (Finset.mem_filter.mp hiS).2
    have hnotU : g.wires i ∉ U := fun hu => (Finset.mem_sdiff.mp hu).2 hBmem
    exact hx.1 (g.wires i) hnotU
  · intro x₁ hx₁ x₂ hx₂ hEq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
    funext v
    by_cases hvU : v ∈ U
    · have hvW : v ∈ g.wireSet := (Finset.mem_sdiff.mp hvU).1
      rcases Finset.mem_image.mp hvW with ⟨i, _, rfl⟩
      exact congrFun hEq i
    · rw [hx₁.1 v hvU, hx₂.1 v hvU]
  · intro p hp
    simp only [Finset.mem_filter, mem_restrictionFiber] at hp
    let x : Fin m → ZMod 2 := fun v =>
      if hv : ∃ i : Fin k, g.wires i = v then p (Classical.choose hv) else x₀ v
    have hx_wires : ∀ i : Fin k, x (g.wires i) = p i := by
      intro i
      have hex : ∃ j : Fin k, g.wires j = g.wires i := ⟨i, rfl⟩
      simp only [x, hex, ↓reduceDIte]
      have hEq : Classical.choose hex = i := g.wires_inj (Classical.choose_spec hex)
      rw [hEq]
    refine ⟨x, ?_, funext hx_wires⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · intro v hvNotU
      by_cases hex : ∃ i : Fin k, g.wires i = v
      · obtain ⟨i, rfl⟩ := hex
        have hBmem : g.wires i ∈ B := by
          by_contra hnotB
          exact hvNotU (Finset.mem_sdiff.mpr
            ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), hnotB⟩)
        have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hBmem⟩
        rw [hx_wires i]
        exact hp.1 i hiS
      · simp [x, hex]
    · unfold LocalGate.eval
      simp only [hx_wires]
      exact hp.2

/-- **Acyclic (Leaf-Peelable) Factor Window of `r`-Resilient Gates:**
A list of prefix constraints `(g_0, y_0), ..., (g_{t-1}, y_{t-1})` plus a query gate `q` is
acyclic (peelable) if every prefix gate `g` shares at most `1` wire with the union of all
later prefix gates and the query gate `q` (which holds for every tree/forest factor window of
girth `> 2`, peeled from leaves inward toward `q`). -/
def IsAcyclicFactorWindow {m k : ℕ} (q : LocalGate m k) :
    List (LocalGate m k × ZMod 2) → Prop
  | [] => True
  | (g, _) :: rest =>
      (g.wireSet ∩ (q.wireSet ∪ rest.foldr (fun p acc => p.1.wireSet ∪ acc) ∅)).card ≤ 1 ∧
      IsAcyclicFactorWindow q rest

/-- **Exact `#SAT` Acyclic Factor-Window Paramagnetic Lock (`acyclic_window_exact_marginal_half`):**
On ANY acyclic (girth-`> 2` leaf-peelable) factor window of `r`-resilient gates `(g_0, y_0), ...`
plus query gate `q`, clamping ANY set `C` of `< r` dials (`C.card < r`) leaves the **EXACT `#SAT`
conditional distribution** of `q(x)` **identically `50/50`** (`|{q = 0}| = |{q = 1}|`)!
* For `Goldreich4` (`r = 1`, `C = ∅`): explains Wave 19's exact `#SAT` tie floor `Ttie = 51%–66%`
  before the first factor-graph cycle;
* For `Goldreich5` (`r = 2`, `|C| = 1`): even after clamping `1` dial, exact `#SAT` marginals on
  every acyclic window remain identically `1/2`! -/
theorem acyclic_window_exact_marginal_half {m k r : ℕ}
    (q : LocalGate m k) (hqRes : IsResilient r q.pred)
    (C : Finset (Fin m)) (a : Fin m → ZMod 2) (hC : C.card < r) :
    ∀ (prefixGates : List (LocalGate m k × ZMod 2)),
      (∀ p ∈ prefixGates, IsResilient r p.1.pred) →
      IsAcyclicFactorWindow q prefixGates →
      ((Finset.univ.filter fun x : Fin m → ZMod 2 =>
          (∀ v ∈ C, x v = a v) ∧ (∀ p ∈ prefixGates, p.1.eval x = p.2) ∧ q.eval x = 0).card) =
      ((Finset.univ.filter fun x : Fin m → ZMod 2 =>
          (∀ v ∈ C, x v = a v) ∧ (∀ p ∈ prefixGates, p.1.eval x = p.2) ∧ q.eval x = 1).card) := by
  classical
  intro prefixGates
  induction prefixGates with
  | nil =>
    intro _ _
    have hCB : (q.wireSet ∩ C).card ≤ r :=
      le_trans (Finset.card_le_card Finset.inter_subset_right) (le_of_lt hC)
    let U : Finset (Fin m) := q.wireSet \ C
    let base : Finset (Fin m → ZMod 2) :=
      Finset.univ.filter fun x => ∀ v ∈ C, x v = a v
    -- Partition by values outside `U`!
    let keepOutside : (Fin m → ZMod 2) → (Fin m → ZMod 2) :=
      fun x v => if v ∈ U then 0 else x v
    have hcount : ∀ target : ZMod 2,
        (Finset.univ.filter fun x : Fin m → ZMod 2 =>
          (∀ v ∈ C, x v = a v) ∧
            (∀ p ∈ ([] : List (LocalGate m k × ZMod 2)), p.1.eval x = p.2) ∧ q.eval x = target).card =
        (base.image keepOutside).card * 2 ^ (U.card - 1) := by
      intro target
      have hrew :
          (Finset.univ.filter fun x : Fin m → ZMod 2 =>
            (∀ v ∈ C, x v = a v) ∧
              (∀ p ∈ ([] : List (LocalGate m k × ZMod 2)), p.1.eval x = p.2) ∧ q.eval x = target) =
          base.filter (fun x => q.eval x = target) := by
        ext x; simp [base]
      rw [hrew]
      rw [Finset.card_eq_sum_ones,
          ← Finset.sum_fiberwise_of_maps_to (g := keepOutside) (t := base.image keepOutside)
            (fun x hx => Finset.mem_image_of_mem _ (Finset.mem_filter.mp hx).1)]
      have hfib : ∀ z ∈ base.image keepOutside,
          (∑ _ ∈ (base.filter (fun x => q.eval x = target)).filter (fun x => keepOutside x = z), 1) =
            2 ^ (U.card - 1) := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨x₀, hx₀, rfl⟩
        rw [Finset.sum_const, smul_eq_mul, mul_one]
        have hset :
            (base.filter (fun x => q.eval x = target)).filter (fun x => keepOutside x = keepOutside x₀) =
            Finset.univ.filter (fun x => (∀ v ∉ U, x v = x₀ v) ∧ q.eval x = target) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, base]
          constructor
          · rintro ⟨⟨_, hq⟩, hko⟩
            refine ⟨fun v hv => ?_, hq⟩
            have h := congrFun hko v
            simpa [keepOutside, hv] using h
          · rintro ⟨hmatch, hq⟩
            refine ⟨⟨?_, hq⟩, ?_⟩
            · intro v hvC
              have hnotU : v ∉ U := fun hu => (Finset.mem_sdiff.mp hu).2 hvC
              rw [hmatch v hnotU]
              exact (Finset.mem_filter.mp hx₀).2 v hvC
            · funext v
              by_cases hv : v ∈ U
              · simp [keepOutside, hv]
              · simp [keepOutside, hv, hmatch v hv]
        rw [hset]
        exact (localGate_private_extensions q hqRes C hCB x₀ target).2
      rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
    rw [hcount 0, hcount 1]
  | cons head rest ih =>
    rcases head with ⟨g, y₀⟩
    intro hAllRes hAcyc
    have hgRes : IsResilient r g.pred := hAllRes (g, y₀) (by simp)
    have hRestRes : ∀ p ∈ rest, IsResilient r p.1.pred := fun p hp => hAllRes p (by simp [hp])
    let restVars : Finset (Fin m) := q.wireSet ∪ rest.foldr (fun p acc => p.1.wireSet ∪ acc) ∅
    have hOverlap1 : (g.wireSet ∩ restVars).card ≤ 1 := hAcyc.1
    let B : Finset (Fin m) := C ∪ restVars
    have hB : (g.wireSet ∩ B).card ≤ r := by
      have hsub : g.wireSet ∩ B ⊆ (g.wireSet ∩ C) ∪ (g.wireSet ∩ restVars) := by
        intro v hv
        rcases Finset.mem_inter.mp hv with ⟨hvg, hvB⟩
        rcases Finset.mem_union.mp hvB with hvC | hvR
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvg, hvC⟩)
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hvg, hvR⟩)
      have hle1 : (g.wireSet ∩ C).card ≤ C.card := Finset.card_le_card Finset.inter_subset_right
      calc (g.wireSet ∩ B).card
          ≤ ((g.wireSet ∩ C) ∪ (g.wireSet ∩ restVars)).card := Finset.card_le_card hsub
        _ ≤ (g.wireSet ∩ C).card + (g.wireSet ∩ restVars).card := Finset.card_union_le _ _
        _ ≤ C.card + 1 := by omega
        _ ≤ r := by omega
    let U : Finset (Fin m) := g.wireSet \ B
    have hmem_restVars : ∀ p ∈ rest, ∀ i : Fin k, p.1.wires i ∈ restVars := by
      intro p hp i
      have hfold : ∀ l : List (LocalGate m k × ZMod 2), p ∈ l →
          p.1.wires i ∈ l.foldr (fun r acc => r.1.wireSet ∪ acc) ∅ := by
        intro l hl
        induction l with
        | nil => simp at hl
        | cons hd tl iht =>
          rcases List.mem_cons.mp hl with rfl | htl
          · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
          · exact Finset.mem_union_right _ (iht htl)
      exact Finset.mem_union_right _ (hfold rest hp)
    let keepOutside : (Fin m → ZMod 2) → (Fin m → ZMod 2) :=
      fun x v => if v ∈ U then 0 else x v
    have hfactor : ∀ target : ZMod 2,
        2 * (Finset.univ.filter fun x : Fin m → ZMod 2 =>
            (∀ v ∈ C, x v = a v) ∧ (∀ p ∈ (g, y₀) :: rest, p.1.eval x = p.2) ∧ q.eval x = target).card =
        (Finset.univ.filter fun x : Fin m → ZMod 2 =>
            (∀ v ∈ C, x v = a v) ∧ (∀ p ∈ rest, p.1.eval x = p.2) ∧ q.eval x = target).card := by
      intro target
      let Srest : Finset (Fin m → ZMod 2) :=
        Finset.univ.filter fun x =>
          (∀ v ∈ C, x v = a v) ∧ (∀ p ∈ rest, p.1.eval x = p.2) ∧ q.eval x = target
      let Sfull : Finset (Fin m → ZMod 2) :=
        Finset.univ.filter fun x =>
          (∀ v ∈ C, x v = a v) ∧ (∀ p ∈ (g, y₀) :: rest, p.1.eval x = p.2) ∧ q.eval x = target
      have hfull_eq : Sfull = Srest.filter fun x => g.eval x = y₀ := by
        ext x
        simp only [Sfull, Srest, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons,
          forall_eq_or_imp]
        tauto
      -- Both `Sfull` and `Srest` depend on `U` ONLY through `g`, so partitioning by `keepOutside`
      -- gives exact fiber sizes `2 ^ (U.card - 1)` vs. `2 ^ U.card`!
      have hU_invar : ∀ x₀ x : Fin m → ZMod 2, (∀ v ∉ U, x v = x₀ v) →
          (x ∈ Srest ↔ x₀ ∈ Srest) := by
        intro x₀ x hmatch
        have hEq_on_B : ∀ v ∈ B, x v = x₀ v := fun v hvB =>
          hmatch v (fun hu => (Finset.mem_sdiff.mp hu).2 hvB)
        have hC_iff : (∀ v ∈ C, x v = a v) ↔ (∀ v ∈ C, x₀ v = a v) := by
          constructor <;> intro h v hvC
          · rw [← hEq_on_B v (Finset.mem_union_left _ hvC)]; exact h v hvC
          · rw [hEq_on_B v (Finset.mem_union_left _ hvC)]; exact h v hvC
        have hq_eq : q.eval x = q.eval x₀ := by
          unfold LocalGate.eval
          congr 1; funext i
          exact hEq_on_B (q.wires i) (Finset.mem_union_right _
            (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
        have hrest_eq : ∀ p ∈ rest, p.1.eval x = p.1.eval x₀ := by
          intro p hp
          unfold LocalGate.eval
          congr 1; funext i
          exact hEq_on_B (p.1.wires i) (Finset.mem_union_right _ (hmem_restVars p hp i))
        simp only [Srest, Finset.mem_filter, Finset.mem_univ, true_and, hC_iff, hq_eq]
        constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨h1, fun p hp => ?_, h3⟩
        · rw [← hrest_eq p hp]; exact h2 p hp
        · rw [hrest_eq p hp]; exact h2 p hp
      have hSrest_card : Srest.card = (Srest.image keepOutside).card * 2 ^ U.card := by
        rw [Finset.card_eq_sum_ones,
            ← Finset.sum_fiberwise_of_maps_to (g := keepOutside) (t := Srest.image keepOutside)
              (fun x hx => Finset.mem_image_of_mem _ hx)]
        have hfib : ∀ z ∈ Srest.image keepOutside,
            (∑ _ ∈ Srest.filter (fun x => keepOutside x = z), 1) = 2 ^ U.card := by
          intro z hz
          rcases Finset.mem_image.mp hz with ⟨x₀, hx₀, rfl⟩
          rw [Finset.sum_const, smul_eq_mul, mul_one]
          have hset : Srest.filter (fun x => keepOutside x = keepOutside x₀) =
              restrictionFiber Uᶜ x₀ := by
            ext x
            simp only [Finset.mem_filter, mem_restrictionFiber, Finset.mem_compl]
            constructor
            · rintro ⟨_, hko⟩ v hv
              have h := congrFun hko v
              simpa [keepOutside, hv] using h
            · intro hmatch
              refine ⟨(hU_invar x₀ x hmatch).mpr hx₀, ?_⟩
              funext v
              by_cases hv : v ∈ U
              · simp [keepOutside, hv]
              · simp [keepOutside, hv, hmatch v hv]
          rw [hset, card_restrictionFiber, Finset.card_compl, Fintype.card_fin]
          congr 1
          have hle : U.card ≤ m := by
            calc U.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ U
              _ = m := by simp
          omega
        rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
      have hSfull_card : Sfull.card = (Srest.image keepOutside).card * 2 ^ (U.card - 1) := by
        rw [hfull_eq, Finset.card_eq_sum_ones,
            ← Finset.sum_fiberwise_of_maps_to (g := keepOutside) (t := Srest.image keepOutside)
              (fun x hx => Finset.mem_image_of_mem _ (Finset.mem_filter.mp hx).1)]
        have hfib : ∀ z ∈ Srest.image keepOutside,
            (∑ _ ∈ (Srest.filter (fun x => g.eval x = y₀)).filter (fun x => keepOutside x = z), 1) =
              2 ^ (U.card - 1) := by
          intro z hz
          rcases Finset.mem_image.mp hz with ⟨x₀, hx₀, rfl⟩
          rw [Finset.sum_const, smul_eq_mul, mul_one]
          have hset :
              (Srest.filter (fun x => g.eval x = y₀)).filter (fun x => keepOutside x = keepOutside x₀) =
              Finset.univ.filter (fun x => (∀ v ∉ U, x v = x₀ v) ∧ g.eval x = y₀) := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨⟨_, hg⟩, hko⟩
              refine ⟨fun v hv => ?_, hg⟩
              have h := congrFun hko v
              simpa [keepOutside, hv] using h
            · rintro ⟨hmatch, hg⟩
              refine ⟨⟨(hU_invar x₀ x hmatch).mpr hx₀, hg⟩, ?_⟩
              funext v
              by_cases hv : v ∈ U
              · simp [keepOutside, hv]
              · simp [keepOutside, hv, hmatch v hv]
          rw [hset]
          exact (localGate_private_extensions g hgRes B hB x₀ y₀).2
        rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
      have hU_pos : 0 < U.card := (localGate_private_extensions g hgRes B hB (fun _ => 0) y₀).1
      have hpow : 2 * 2 ^ (U.card - 1) = 2 ^ U.card := by
        have : U.card = (U.card - 1) + 1 := by omega
        conv_rhs => rw [this, pow_succ']
      change 2 * Sfull.card = Srest.card
      rw [hSfull_card, hSrest_card]
      calc 2 * ((Srest.image keepOutside).card * 2 ^ (U.card - 1))
          = (Srest.image keepOutside).card * (2 * 2 ^ (U.card - 1)) := by ring
        _ = (Srest.image keepOutside).card * 2 ^ U.card := by rw [hpow]
    have h0 := hfactor 0
    have h1 := hfactor 1
    have hIH := ih hRestRes hAcyc.2
    omega

/-! ## Section 2 — Linear-Part Boundary Expansion (`IsBoundaryExpander`), Linear-Cancellation Immunity & Spectral-Expander Instantiation -/

/-- Support of a beam weight vector `v : Fin N → ZMod 2`. -/
def beamSupp {N : ℕ} (v : Fin N → ZMod 2) : Finset (Fin N) :=
  Finset.univ.filter fun i => v i ≠ 0

@[simp] theorem mem_beamSupp {N : ℕ} {v : Fin N → ZMod 2} {i : Fin N} :
    i ∈ beamSupp v ↔ v i ≠ 0 := by
  simp [beamSupp]

/-- Exact `𝔽₂` linear boundary `supp(∑_{i ∈ U} L_i)` of a subset of output pins `U ⊆ Fin N`. -/
def linBoundary {m N : ℕ} (G : QuadPrinter m N) (U : Finset (Fin N)) : Finset (Fin m) :=
  Finset.univ.filter fun a => (∑ i ∈ U, G.lin i a) ≠ 0

/-- Unique linear neighbors `∂₁(U)`: dials appearing in `G.lin i` for EXACTLY ONE pin `i ∈ U`. -/
def uniqueLinNeighbors {m N : ℕ} (G : QuadPrinter m N) (U : Finset (Fin N)) : Finset (Fin m) :=
  Finset.univ.filter fun a => (U.filter fun i => G.lin i a ≠ 0).card = 1

/-- Every unique linear neighbor belongs to the `𝔽₂` linear boundary `supp(∑_{i ∈ U} L_i)`. -/
theorem uniqueLinNeighbors_subset_linBoundary {m N : ℕ} (G : QuadPrinter m N)
    (U : Finset (Fin N)) :
    uniqueLinNeighbors G U ⊆ linBoundary G U := by
  intro a ha
  simp only [uniqueLinNeighbors, linBoundary, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp ha
  have hsum : (∑ i ∈ U, G.lin i a) = ∑ i ∈ U.filter (fun i => G.lin i a ≠ 0), G.lin i a := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : G.lin i a = 0 <;> simp [h]
  rw [hsum, hi₀, Finset.sum_singleton]
  have hmem : i₀ ∈ U.filter (fun i => G.lin i a ≠ 0) := by rw [hi₀]; simp
  exact (Finset.mem_filter.mp hmem).2

/-- **Bipartite Linear Boundary Expansion (`IsBoundaryExpander G s_max c`):**
Every nonempty subset `U ⊆ Fin N` of at most `s_max` output pins has `𝔽₂` linear boundary size
`|supp(∑_{i ∈ U} L_i)| ≥ c · |U|`. -/
def IsBoundaryExpander {m N : ℕ} (G : QuadPrinter m N) (s_max : ℕ) (c : ℝ) : Prop :=
  ∀ U : Finset (Fin N), 1 ≤ U.card → U.card ≤ s_max →
    c * (U.card : ℝ) ≤ ((linBoundary G U).card : ℝ)

theorem isBoundaryExpander_of_uniqueLin {m N : ℕ} (G : QuadPrinter m N) (s_max : ℕ) (c : ℝ)
    (hUniq : ∀ U : Finset (Fin N), 1 ≤ U.card → U.card ≤ s_max →
      c * (U.card : ℝ) ≤ ((uniqueLinNeighbors G U).card : ℝ)) :
    IsBoundaryExpander G s_max c := by
  intro U h1 hle
  have hsub := Finset.card_le_card (uniqueLinNeighbors_subset_linBoundary G U)
  exact (hUniq U h1 hle).trans (by exact_mod_cast hsub)

private theorem sum_beamSupp_eq {m N : ℕ} (G : QuadPrinter m N)
    (v : Fin N → ZMod 2) (a : Fin m) :
    (∑ i : Fin N, v i * G.lin i a) = ∑ i ∈ beamSupp v, G.lin i a := by
  rw [beamSupp, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases f2_eq_zero_or_one (v i) with h0 | h1
  · simp [h0]
  · simp [h1]

private theorem beamSupp_nonempty_of_cert {m N : ℕ} {G : QuadPrinter m N} {y : Fin N → ZMod 2}
    (cert : BeamNullCert G y) : (beamSupp cert.v).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hv0 : ∀ i : Fin N, cert.v i = 0 := by
    intro i
    by_contra hne
    have hmem : i ∈ beamSupp cert.v := mem_beamSupp.mpr hne
    rw [hemp] at hmem
    exact Finset.notMem_empty i hmem
  have hm := cert.hMismatch
  simp [hv0] at hm

/-- **Linear-Cancellation Immunity Lemma — Depth 0 (`linear_cancellation_immunity_depth0`):**
If `G` has `(s_max, c)` linear boundary expansion with `c > 0`, then:
1. NO nonzero vector `v` of support `≤ s_max` satisfies `G.linMap v = 0`;
2. NO depth-0 `BeamNullCert G y` can have support size `≤ s_max`! -/
theorem linear_cancellation_immunity_depth0 {m N s_max : ℕ} {c : ℝ}
    (G : QuadPrinter m N) (hExp : IsBoundaryExpander G s_max c) (hc : 0 < c) :
    (∀ v : Fin N → ZMod 2, v ≠ 0 → G.linMap v = 0 → s_max < (beamSupp v).card) ∧
    (∀ (y : Fin N → ZMod 2) (cert : BeamNullCert G y), s_max < (beamSupp cert.v).card) := by
  have hlin : ∀ v : Fin N → ZMod 2, (beamSupp v).Nonempty →
      (∀ a : Fin m, ∑ i : Fin N, v i * G.lin i a = 0) → s_max < (beamSupp v).card := by
    intro v hne hzero
    by_contra hle
    push Not at hle
    have h1 : 1 ≤ (beamSupp v).card := Finset.one_le_card.mpr hne
    have hbd := hExp (beamSupp v) h1 hle
    have hemp : linBoundary G (beamSupp v) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro a ha
      have hne0 : (∑ i ∈ beamSupp v, G.lin i a) ≠ 0 := (Finset.mem_filter.mp ha).2
      rw [← sum_beamSupp_eq G v a] at hne0
      exact hne0 (hzero a)
    rw [hemp, Finset.card_empty, Nat.cast_zero] at hbd
    have hpos : (0 : ℝ) < c * ((beamSupp v).card : ℝ) :=
      mul_pos hc (Nat.cast_pos.mpr (by omega))
    linarith
  refine ⟨fun v hv hker => ?_, fun y cert => ?_⟩
  · have hne : (beamSupp v).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      apply hv; funext i
      by_contra hne
      have hmem : i ∈ beamSupp v := mem_beamSupp.mpr hne
      rw [hemp] at hmem
      exact Finset.notMem_empty i hmem
    exact hlin v hne (fun a => congrFun hker a)
  · exact hlin cert.v (beamSupp_nonempty_of_cert cert) cert.hLin

private theorem substList_lin_of_all_zero {m N : ℕ} (G : QuadPrinter m N)
    (assign : List (Fin m × ZMod 2)) (hZero : ∀ p ∈ assign, p.2 = 0)
    (i : Fin N) (a : Fin m) :
    (G.substList assign).lin i a =
      if a ∈ assign.map Prod.fst then 0 else G.lin i a := by
  induction assign generalizing G with
  | nil => simp [QuadPrinter.substList]
  | cons p rest ih =>
    rcases p with ⟨h, val⟩
    have hv0 : val = 0 := hZero (h, val) (by simp)
    subst hv0
    have hrest : ∀ q ∈ rest, q.2 = 0 := fun q hq => hZero q (by simp [hq])
    rw [QuadPrinter.substList, ih (G.subst h 0) hrest, QuadPrinter.subst]
    dsimp only
    rw [List.map_cons]
    simp only [List.mem_cons, mul_zero, add_zero]
    split_ifs <;> tauto

/-- **Linear-Cancellation Immunity After Fixing `d` Dials to `0`:**
If `G` has `(s_max, c)` boundary expansion, then after fixing `d` dials to `0` (`assign.length = d`),
every `BeamNullCert (G.substList assign) y` with support `U = beamSupp cert.v` MUST satisfy
either `s_max < U.card` OR `c * U.card ≤ d`! -/
theorem linear_cancellation_immunity_after_zero_fixes {m N s_max : ℕ} {c : ℝ}
    (G : QuadPrinter m N) (hExp : IsBoundaryExpander G s_max c)
    (assign : List (Fin m × ZMod 2)) (hZero : ∀ p ∈ assign, p.2 = 0)
    (y : Fin N → ZMod 2) (cert : BeamNullCert (G.substList assign) y) :
    s_max < (beamSupp cert.v).card ∨
      c * ((beamSupp cert.v).card : ℝ) ≤ (assign.length : ℝ) := by
  by_cases hbig : s_max < (beamSupp cert.v).card
  · exact Or.inl hbig
  · right
    push Not at hbig
    have h1 : 1 ≤ (beamSupp cert.v).card := Finset.one_le_card.mpr (beamSupp_nonempty_of_cert cert)
    have hbd := hExp (beamSupp cert.v) h1 hbig
    have hsub : linBoundary G (beamSupp cert.v) ⊆ (assign.map Prod.fst).toFinset := by
      intro a ha
      have hne0 : (∑ i ∈ beamSupp cert.v, G.lin i a) ≠ 0 := (Finset.mem_filter.mp ha).2
      by_contra hnot
      have hnotL : a ∉ assign.map Prod.fst := fun hm => hnot (List.mem_toFinset.mpr hm)
      have hlin := cert.hLin a
      rw [sum_beamSupp_eq] at hlin
      have hEq : (∑ i ∈ beamSupp cert.v, (G.substList assign).lin i a) =
          ∑ i ∈ beamSupp cert.v, G.lin i a := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [substList_lin_of_all_zero G assign hZero i a]
        simp [hnotL]
      rw [hEq] at hlin
      exact hne0 hlin
    have hcard : (linBoundary G (beamSupp cert.v)).card ≤ assign.length := by
      calc (linBoundary G (beamSupp cert.v)).card
          ≤ (assign.map Prod.fst).toFinset.card := Finset.card_le_card hsub
        _ ≤ (assign.map Prod.fst).length := List.toFinset_card_le _
        _ = assign.length := List.length_map _
    exact hbd.trans (by exact_mod_cast hcard)

/-- Quadratic neighbor set of dial `h` in `G`: all dials `a ≠ h` paired with `h` in some `G.quad i`. -/
def quadNeighbors {m N : ℕ} (G : QuadPrinter m N) (h : Fin m) : Finset (Fin m) :=
  Finset.univ.filter fun a =>
    a ≠ h ∧ ∃ i : Fin N, (if h < a then G.quad i h a else G.quad i a h) ≠ 0

private theorem substList_lin_eq_outside {m N : ℕ} (G : QuadPrinter m N)
    (assign : List (Fin m × ZMod 2)) (i : Fin N) (a : Fin m)
    (hNotFixed : a ∉ assign.map Prod.fst)
    (hNotQNeigh : ∀ h ∈ assign.map Prod.fst, a ∉ quadNeighbors G h) :
    (G.substList assign).lin i a = G.lin i a := by
  induction assign generalizing G with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨h, val⟩
    simp only [List.map_cons, List.mem_cons, not_or] at hNotFixed
    have hne : a ≠ h := hNotFixed.1
    have hrestFixed : a ∉ rest.map Prod.fst := hNotFixed.2
    have hnotQ_h : a ∉ quadNeighbors G h := hNotQNeigh h (by simp)
    have hq0 : (if h < a then G.quad i h a else G.quad i a h) = 0 := by
      by_contra hne0
      exact hnotQ_h (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hne, i, hne0⟩)
    have hsub_quad : ∀ h' ∈ rest.map Prod.fst, a ∉ quadNeighbors (G.subst h val) h' := by
      intro h' hh' haQ
      apply hNotQNeigh h' (by simp [hh'])
      simp only [quadNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] at haQ ⊢
      refine ⟨haQ.1, ?_⟩
      rcases haQ.2 with ⟨j, hj⟩
      refine ⟨j, ?_⟩
      unfold QuadPrinter.subst at hj
      dsimp only at hj
      split_ifs at hj with hlt hcond hcond'
      · exact absurd rfl hj
      · simpa [hlt] using hj
      · exact absurd rfl hj
      · simpa [hlt] using hj
    rw [QuadPrinter.substList, ih (G.subst h val) hrestFixed hsub_quad, QuadPrinter.subst]
    dsimp only
    simp [hne, hq0]

/-- **Linear-Cancellation Immunity After Arbitrary `d` Dial Fixes (`val ∈ {0, 1}`):**
If `G` has `(s_max, c)` linear boundary expansion AND every dial has at most `Δ_Q` quadratic
neighbors (`∀ h, (quadNeighbors G h).card ≤ Δ_Q`), then after fixing ANY `d` dials to arbitrary
values `val ∈ {0, 1}`, every `BeamNullCert (G.substList assign) y` with support `U` MUST satisfy
either `s_max < U.card` OR `c * U.card ≤ (1 + Δ_Q) * d`! -/
theorem linear_cancellation_immunity_after_arbitrary_fixes {m N s_max Δ_Q : ℕ} {c : ℝ}
    (G : QuadPrinter m N) (hExp : IsBoundaryExpander G s_max c)
    (hQDeg : ∀ h : Fin m, (quadNeighbors G h).card ≤ Δ_Q)
    (assign : List (Fin m × ZMod 2))
    (y : Fin N → ZMod 2) (cert : BeamNullCert (G.substList assign) y) :
    s_max < (beamSupp cert.v).card ∨
      c * ((beamSupp cert.v).card : ℝ) ≤ ((1 + Δ_Q) * assign.length : ℝ) := by
  by_cases hbig : s_max < (beamSupp cert.v).card
  · exact Or.inl hbig
  · right
    push Not at hbig
    have h1 : 1 ≤ (beamSupp cert.v).card := Finset.one_le_card.mpr (beamSupp_nonempty_of_cert cert)
    have hbd := hExp (beamSupp cert.v) h1 hbig
    let D : Finset (Fin m) := (assign.map Prod.fst).toFinset
    let touched : Finset (Fin m) := D ∪ D.biUnion (quadNeighbors G)
    have hsub : linBoundary G (beamSupp cert.v) ⊆ touched := by
      intro a ha
      have hne0 : (∑ i ∈ beamSupp cert.v, G.lin i a) ≠ 0 := (Finset.mem_filter.mp ha).2
      by_contra hnot
      have hnotD : a ∉ assign.map Prod.fst := fun hm =>
        hnot (Finset.mem_union_left _ (List.mem_toFinset.mpr hm))
      have hnotQ : ∀ h ∈ assign.map Prod.fst, a ∉ quadNeighbors G h := fun h hh haQ =>
        hnot (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨h, List.mem_toFinset.mpr hh, haQ⟩))
      have hlin := cert.hLin a
      rw [sum_beamSupp_eq] at hlin
      have hEq : (∑ i ∈ beamSupp cert.v, (G.substList assign).lin i a) =
          ∑ i ∈ beamSupp cert.v, G.lin i a :=
        Finset.sum_congr rfl fun i _ => substList_lin_eq_outside G assign i a hnotD hnotQ
      rw [hEq] at hlin
      exact hne0 hlin
    have hDcard : D.card ≤ assign.length := by
      calc D.card ≤ (assign.map Prod.fst).length := List.toFinset_card_le _
        _ = assign.length := List.length_map _
    have hcard : (linBoundary G (beamSupp cert.v)).card ≤ (1 + Δ_Q) * assign.length := by
      calc (linBoundary G (beamSupp cert.v)).card
          ≤ touched.card := Finset.card_le_card hsub
        _ ≤ D.card + (D.biUnion (quadNeighbors G)).card := Finset.card_union_le _ _
        _ ≤ D.card + ∑ h ∈ D, (quadNeighbors G h).card :=
            Nat.add_le_add_left Finset.card_biUnion_le _
        _ ≤ D.card + ∑ _ ∈ D, Δ_Q :=
            Nat.add_le_add_left (Finset.sum_le_sum fun h _ => hQDeg h) _
        _ = (1 + Δ_Q) * D.card := by simp [Finset.sum_const, smul_eq_mul]; ring
        _ ≤ (1 + Δ_Q) * assign.length := Nat.mul_le_mul_left _ hDcard
    exact hbd.trans (by exact_mod_cast hcard)

/-! ### Explicit Algebraic Linear Boundary Expanders from `ExpanderSpectralFloor` -/

/-- Lift any `d`-regular graph `H : RegGraph V d` (with arbitrary quadratic layer `quadLayer`)
into a `QuadPrinter (edgeCount H) (Fintype.card V)` whose linear part is the vertex–edge
incidence matrix of `H`. -/
noncomputable def spectralIncidencePrinter {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (H : RegGraph V d) (v₀ : V)
    (constBit : Fin (Fintype.card V) → ZMod 2)
    (quadLayer : Fin (Fintype.card V) → Fin (edgeCount H) → Fin (edgeCount H) → ZMod 2) :
    QuadPrinter (edgeCount H) (Fintype.card V) where
  constBit := constBit
  lin i e := by
    classical
    exact if e ∈ (tseitinExpanderParity H v₀).incident ((Fintype.equivFin V).symm i) then 1 else 0
  quad := quadLayer

/-- **Explicit Spectral-to-Boundary-Expansion Bridge (`spectralExpander_to_linBoundaryExpander`):**
Every `(V, d, λ)`-spectral expander `H` from `ExpanderSpectralFloor` yields a `QuadPrinter`
satisfying `IsBoundaryExpander G (|V| / 2) ((1 - λ) d / 2)` (via discrete Cheeger + exact
`boundary = cutEdges` bijection!). -/
theorem spectralExpander_to_linBoundaryExpander {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (H : RegGraph V d) {lam : ℝ} (hH : IsSpectralExpander H lam) (v₀ : V)
    (constBit : Fin (Fintype.card V) → ZMod 2)
    (quadLayer : Fin (Fintype.card V) → Fin (edgeCount H) → Fin (edgeCount H) → ZMod 2) :
    IsBoundaryExpander (spectralIncidencePrinter H v₀ constBit quadLayer)
      (Fintype.card V / 2) ((1 - lam) * (d : ℝ) / 2) := by
  classical
  have hNpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
  apply isBoundaryExpander_of_uniqueLin
  intro U _ hUle
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let S : Finset V := U.image eV.symm
  have hScard : S.card = U.card := Finset.card_image_of_injective U eV.symm.injective
  have h2S : 2 * S.card ≤ Fintype.card V := by omega
  have hcheeg := cheeger_edge_expansion_lower hH hNpos S h2S
  rw [← expander_boundary_card_eq_cutEdges H v₀ S, hScard] at hcheeg
  have hbdEq : boundary (tseitinExpanderParity H v₀) S =
      uniqueLinNeighbors (spectralIncidencePrinter H v₀ constBit quadLayer) U := by
    ext e
    simp only [boundary, uniqueLinNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
    have hfilt_card :
        (U.filter fun i => (spectralIncidencePrinter H v₀ constBit quadLayer).lin i e ≠ 0).card =
        (S.filter fun v => e ∈ (tseitinExpanderParity H v₀).incident v).card := by
      refine Finset.card_bij (fun i _ => eV.symm i) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter] at hi ⊢
        refine ⟨Finset.mem_image_of_mem _ hi.1, ?_⟩
        unfold spectralIncidencePrinter at hi
        dsimp only at hi
        by_contra hnot
        exact hi.2 (by simp [eV, hnot])
      · intro i₁ _ i₂ _ hEq; exact eV.symm.injective hEq
      · intro v hv
        simp only [Finset.mem_filter, S, Finset.mem_image] at hv
        rcases hv.1 with ⟨i, hiU, rfl⟩
        refine ⟨i, Finset.mem_filter.mpr ⟨hiU, ?_⟩, rfl⟩
        unfold spectralIncidencePrinter
        dsimp only
        have hmem : e ∈ (tseitinExpanderParity H v₀).incident ((Fintype.equivFin V).symm i) := hv.2
        simp [hmem]
    rw [hfilt_card, Finset.card_eq_one]
    constructor
    · rintro ⟨v, hvS, hvInc, huniq⟩
      refine ⟨v, ?_⟩
      ext w
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨hwS, hwInc⟩ => huniq w hwS hwInc, fun hw => hw ▸ ⟨hvS, hvInc⟩⟩
    · rintro ⟨v, hvEq⟩
      have hvMem : v ∈ S.filter (fun w => e ∈ (tseitinExpanderParity H v₀).incident w) := by
        rw [hvEq]; simp
      rcases Finset.mem_filter.mp hvMem with ⟨hvS, hvInc⟩
      refine ⟨v, hvS, hvInc, fun w hwS hwInc => ?_⟩
      have hwMem : w ∈ ({v} : Finset V) := by
        rw [← hvEq]; exact Finset.mem_filter.mpr ⟨hwS, hwInc⟩
      exact Finset.mem_singleton.mp hwMem
  rw [← hbdEq]
  exact hcheeg

/-- **Unconditional Explicit Paley Linear Boundary Expander (`paley_linBoundaryExpander`):**
For EVERY prime `q ≡ 1 (mod 4)`, `ExpanderSpectralFloor.paleyGraph q hq4` produces an explicit
`(q / 2, (1 - paleyLambda q) * ((q - 1) / 2) / 2)` linear boundary expander with strictly positive
expansion constant `0 < c`! -/
theorem paley_linBoundaryExpander (q : ℕ) [hq : Fact q.Prime] (hq4 : q % 4 = 1)
    (constBit : Fin (Fintype.card (ZMod q)) → ZMod 2)
    (quadLayer : Fin (Fintype.card (ZMod q)) →
      Fin (edgeCount (paleyGraph q hq4)) → Fin (edgeCount (paleyGraph q hq4)) → ZMod 2) :
    0 < (1 - paleyLambda q) * (((q - 1) / 2 : ℕ) : ℝ) / 2 ∧
    IsBoundaryExpander (spectralIncidencePrinter (paleyGraph q hq4) (0 : ZMod q) constBit quadLayer)
      (q / 2) ((1 - paleyLambda q) * (((q - 1) / 2 : ℕ) : ℝ) / 2) := by
  have h5 : 5 ≤ q := by
    have h2 : 2 ≤ q := hq.out.two_le
    have hne2 : q ≠ 2 := by omega
    have hne3 : q ≠ 3 := by omega
    have hne4 : q ≠ 4 := by omega
    omega
  have hd : (0 : ℝ) < (((q - 1) / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < (q - 1) / 2 by omega)
  have hlam : paleyLambda q < 1 := paleyLambda_lt_one hq4
  have hpos : 0 < (1 - paleyLambda q) * (((q - 1) / 2 : ℕ) : ℝ) / 2 := by
    have : 0 < 1 - paleyLambda q := sub_pos.mpr hlam
    positivity
  have hexp := spectralExpander_to_linBoundaryExpander (paleyGraph q hq4)
    (paleyGraph_isSpectralExpander q hq4) (0 : ZMod q) constBit quadLayer
  refine ⟨hpos, fun U h1 hle => hexp U h1 ?_⟩
  have hc : Fintype.card (ZMod q) = q := ZMod.card q
  omega

/-! ## Section 3 — Unconditional `2 ^ Ω(m)` Exponential Lower Bounds on `SplitBranchTree` & `TwoXorCollapseTree` for Boundary-Expanding `Goldreich4` Printers -/

/-! ### 3A. Exact 2-XOR Substitution (`QuadPrinter.substXor`) & `TwoXorCollapseTree` -/

/-- Exact 2-XOR equivalence-class substitution `x p := x q + b` (`p ≠ q`) into a `QuadPrinter m N`,
using `x_q² = x_q` in `ZMod 2`:
* `x_p x_q = (x_q + b) x_q = (1 + b) x_q` (self-annihilation when `b = 1`!);
* `x_p x_w = (x_q + b) x_w = x_q x_w + b x_w` for `w ∉ {p, q}` (quadratic contraction!). -/
def substXor {m N : ℕ} (G : QuadPrinter m N) (p q : Fin m) (b : ZMod 2) :
    QuadPrinter m N where
  constBit i := G.constBit i + G.lin i p * b
  lin i a :=
    if a = p then 0
    else if a = q then
      G.lin i q + G.lin i p + (if p < q then G.quad i p q else G.quad i q p) * (1 + b)
    else
      G.lin i a + (if p < a then G.quad i p a else G.quad i a p) * b
  quad i a c :=
    if a = p ∨ c = p then 0
    else if a = q then
      G.quad i q c + (if p < c then G.quad i p c else G.quad i c p)
    else if c = q then
      G.quad i a q + (if p < a then G.quad i p a else G.quad i a p)
    else G.quad i a c

/-- Exact evaluation invariance under `substXor`: whenever `p ≠ q` and `x p = x q + b`,
`(substXor G p q b).eval x = G.eval x`. -/
theorem eval_substXor {m N : ℕ} (G : QuadPrinter m N)
    {p q : Fin m} (hpq : p ≠ q) (b : ZMod 2) (x : Fin m → ZMod 2) (hx : x p = x q + b) :
    (substXor G p q b).eval x = G.eval x := by
  funext i
  unfold QuadPrinter.eval substXor
  dsimp only
  have hxq_sq : x q * x q = x q := by
    rcases f2_eq_zero_or_one (x q) with h | h <;> simp [h]
  -- Split `upperPairs m` into pairs touching `p` and pairs avoiding `p`.
  let Qfree : Finset (Fin m × Fin m) := (upperPairs m).filter fun r => ¬ (r.1 = p ∨ r.2 = p)
  let Qhit : Finset (Fin m × Fin m) := (upperPairs m).filter fun r => r.1 = p ∨ r.2 = p
  have hQ_orig :
      (∑ r ∈ upperPairs m, G.quad i r.1 r.2 * x r.1 * x r.2) =
        (∑ r ∈ Qhit, G.quad i r.1 r.2 * x r.1 * x r.2) +
        (∑ r ∈ Qfree, G.quad i r.1 r.2 * x r.1 * x r.2) :=
    (Finset.sum_filter_add_sum_filter_not (upperPairs m)
      (fun r => r.1 = p ∨ r.2 = p) (fun r => G.quad i r.1 r.2 * x r.1 * x r.2)).symm
  -- Biject `Qhit` with `Finset.univ.erase p`, then peel off `q`.
  have hQhit_eq :
      (∑ r ∈ Qhit, G.quad i r.1 r.2 * x r.1 * x r.2) =
        (if p < q then G.quad i p q else G.quad i q p) * (1 + b) * x q +
        ∑ w ∈ (Finset.univ.erase p).erase q,
          (if p < w then G.quad i p w else G.quad i w p) * (x q + b) * x w := by
    have hbij :
        (∑ r ∈ Qhit, G.quad i r.1 r.2 * x r.1 * x r.2) =
          ∑ w ∈ Finset.univ.erase p,
            (if p < w then G.quad i p w else G.quad i w p) * (x q + b) * x w := by
      refine Finset.sum_nbij' (fun r => if r.1 = p then r.2 else r.1)
        (fun w => if p < w then (p, w) else (w, p)) ?_ ?_ ?_ ?_ ?_
      · intro ⟨u, v⟩ hr
        simp only [Qhit, Finset.mem_filter, mem_upperPairs] at hr
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        split_ifs with hu
        · subst hu; exact ne_of_gt hr.1
        · rcases hr.2 with h1 | rfl
          · exact (hu h1).elim
          · exact ne_of_lt hr.1
      · intro w hw
        have hne : w ≠ p := (Finset.mem_erase.mp hw).1
        simp only [Qhit, Finset.mem_filter, mem_upperPairs]
        by_cases hlt : p < w
        · simp [hlt]
        · have hgt : w < p := lt_of_le_of_ne (not_lt.mp hlt) hne
          simp [hlt, hgt]
      · intro ⟨u, v⟩ hr
        simp only [Qhit, Finset.mem_filter, mem_upperPairs] at hr
        by_cases hu : u = p
        · subst hu; simp [hr.1]
        · rcases hr.2 with h1 | rfl
          · exact (hu h1).elim
          · have hnot : ¬ v < u := not_lt.mpr (le_of_lt hr.1)
            simp [hu, hnot]
      · intro w hw
        have hne : w ≠ p := (Finset.mem_erase.mp hw).1
        by_cases hlt : p < w
        · simp [hlt]
        · simp [hlt, hne]
      · intro ⟨u, v⟩ hr
        simp only [Qhit, Finset.mem_filter, mem_upperPairs] at hr
        by_cases hu : u = p
        · subst hu; simp [hr.1, hx]
        · rcases hr.2 with h1 | rfl
          · exact (hu h1).elim
          · have hnot : ¬ v < u := not_lt.mpr (le_of_lt hr.1)
            simp only [hu, ↓reduceIte, hnot, hx]
            ring
    rw [hbij, ← Finset.add_sum_erase (Finset.univ.erase p) _
      (Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩)]
    congr 1
    calc (if p < q then G.quad i p q else G.quad i q p) * (x q + b) * x q
        = (if p < q then G.quad i p q else G.quad i q p) * (x q * x q + b * x q) := by ring
      _ = (if p < q then G.quad i p q else G.quad i q p) * (x q + b * x q) := by rw [hxq_sq]
      _ = (if p < q then G.quad i p q else G.quad i q p) * (1 + b) * x q := by ring
  -- Expand the substituted quadratic sum on `Qfree` into `G.quad` + extra pairs touching `q`.
  let QfreeHitQ : Finset (Fin m × Fin m) := Qfree.filter fun r => r.1 = q ∨ r.2 = q
  have hQ_sub :
      (∑ r ∈ upperPairs m,
          (if r.1 = p ∨ r.2 = p then (0 : ZMod 2)
           else if r.1 = q then G.quad i q r.2 + (if p < r.2 then G.quad i p r.2 else G.quad i r.2 p)
           else if r.2 = q then G.quad i r.1 q + (if p < r.1 then G.quad i p r.1 else G.quad i r.1 p)
           else G.quad i r.1 r.2) * x r.1 * x r.2) =
        (∑ r ∈ Qfree, G.quad i r.1 r.2 * x r.1 * x r.2) +
        (∑ w ∈ (Finset.univ.erase p).erase q,
          (if p < w then G.quad i p w else G.quad i w p) * x q * x w) := by
    have hstep1 :
        (∑ r ∈ upperPairs m,
            (if r.1 = p ∨ r.2 = p then (0 : ZMod 2)
             else if r.1 = q then G.quad i q r.2 + (if p < r.2 then G.quad i p r.2 else G.quad i r.2 p)
             else if r.2 = q then G.quad i r.1 q + (if p < r.1 then G.quad i p r.1 else G.quad i r.1 p)
             else G.quad i r.1 r.2) * x r.1 * x r.2) =
          ∑ r ∈ Qfree,
            (G.quad i r.1 r.2 * x r.1 * x r.2 +
              (if r.1 = q then (if p < r.2 then G.quad i p r.2 else G.quad i r.2 p) * x q * x r.2
               else if r.2 = q then (if p < r.1 then G.quad i p r.1 else G.quad i r.1 p) * x q * x r.1
               else 0)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun ⟨u, v⟩ huv => ?_
      have hlt : u < v := (mem_upperPairs _).mp huv
      by_cases hp : u = p ∨ v = p
      · simp [hp]
      · simp only [hp, ↓reduceIte, not_false_eq_true]
        by_cases huq : u = q
        · subst huq; simp only [↓reduceIte]; ring
        · by_cases hvq : v = q
          · subst hvq; simp only [huq, ↓reduceIte]; ring
          · simp [huq, hvq]
    rw [hstep1, Finset.sum_add_distrib]
    congr 1
    have hfilt :
        (∑ r ∈ Qfree,
            if r.1 = q then (if p < r.2 then G.quad i p r.2 else G.quad i r.2 p) * x q * x r.2
            else if r.2 = q then (if p < r.1 then G.quad i p r.1 else G.quad i r.1 p) * x q * x r.1
            else 0) =
          ∑ r ∈ QfreeHitQ,
            (if r.1 = q then (if p < r.2 then G.quad i p r.2 else G.quad i r.2 p) * x q * x r.2
             else (if p < r.1 then G.quad i p r.1 else G.quad i r.1 p) * x q * x r.1) := by
      symm
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases h1 : r.1 = q
      · simp [h1]
      · by_cases h2 : r.2 = q
        · simp [h1, h2]
        · simp [h1, h2]
    rw [hfilt]
    refine Finset.sum_nbij' (fun r => if r.1 = q then r.2 else r.1)
      (fun w => if q < w then (q, w) else (w, q)) ?_ ?_ ?_ ?_ ?_
    · intro ⟨u, v⟩ hr
      simp only [QfreeHitQ, Qfree, Finset.mem_filter, mem_upperPairs, not_or] at hr
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      split_ifs with hu
      · subst hu; exact ⟨ne_of_gt hr.1.1, hr.1.2.2⟩
      · rcases hr.2 with h1 | rfl
        · exact (hu h1).elim
        · exact ⟨ne_of_lt hr.1.1, hr.1.2.1⟩
    · intro w hw
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hw
      simp only [QfreeHitQ, Qfree, Finset.mem_filter, mem_upperPairs, not_or]
      by_cases hlt : q < w
      · simp [hlt, hpq.symm, hw.2]
      · have hgt : w < q := lt_of_le_of_ne (not_lt.mp hlt) hw.1
        simp [hlt, hgt, hpq.symm, hw.2]
    · intro ⟨u, v⟩ hr
      simp only [QfreeHitQ, Qfree, Finset.mem_filter, mem_upperPairs, not_or] at hr
      by_cases hu : u = q
      · subst hu; simp [hr.1.1]
      · rcases hr.2 with h1 | rfl
        · exact (hu h1).elim
        · have hnot : ¬ v < u := not_lt.mpr (le_of_lt hr.1.1)
          simp [hu, hnot]
    · intro w hw
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hw
      by_cases hlt : q < w
      · simp [hlt]
      · simp [hlt, hw.1]
    · intro ⟨u, v⟩ hr
      simp only [QfreeHitQ, Qfree, Finset.mem_filter, mem_upperPairs, not_or] at hr
      by_cases hu : u = q
      · subst hu; simp
      · rcases hr.2 with h1 | rfl
        · exact (hu h1).elim
        · simp [hu]
  -- Expand both linear sums by peeling off `p` and `q`.
  have hLin_sub :
      (∑ a : Fin m,
          (if a = p then (0 : ZMod 2)
           else if a = q then G.lin i q + G.lin i p + (if p < q then G.quad i p q else G.quad i q p) * (1 + b)
           else G.lin i a + (if p < a then G.quad i p a else G.quad i a p) * b) * x a) =
        (G.lin i q + G.lin i p + (if p < q then G.quad i p q else G.quad i q p) * (1 + b)) * x q +
        (∑ w ∈ (Finset.univ.erase p).erase q, G.lin i w * x w) +
        (∑ w ∈ (Finset.univ.erase p).erase q,
          (if p < w then G.quad i p w else G.quad i w p) * b * x w) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p)]
    simp only [↓reduceIte, zero_mul, zero_add]
    rw [← Finset.add_sum_erase (Finset.univ.erase p) _
      (Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩)]
    simp only [hpq.symm, ↓reduceIte, add_assoc]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w hw => ?_
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hw
    simp only [hw.2, hw.1, ↓reduceIte, add_mul]
  have hLin_orig :
      (∑ a : Fin m, G.lin i a * x a) =
        G.lin i p * (x q + b) + G.lin i q * x q +
        ∑ w ∈ (Finset.univ.erase p).erase q, G.lin i w * x w := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p), hx]
    rw [← Finset.add_sum_erase (Finset.univ.erase p) _
      (Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩)]
    ring
  have hQ_comb :
      (∑ w ∈ (Finset.univ.erase p).erase q,
          (if p < w then G.quad i p w else G.quad i w p) * (x q + b) * x w) =
        (∑ w ∈ (Finset.univ.erase p).erase q,
          (if p < w then G.quad i p w else G.quad i w p) * x q * x w) +
        (∑ w ∈ (Finset.univ.erase p).erase q,
          (if p < w then G.quad i p w else G.quad i w p) * b * x w) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => by ring
  rw [hQ_sub, hLin_sub, hQ_orig, hQhit_eq, hLin_orig, hQ_comb]
  ring

/-- Single-pin 2-XOR derivation certificate (`Pin2XorCert G y i p q b`): pin `i` has zero
quadratic terms and exact linear support `{p, q}` (`p ≠ q`), unconditionally deriving
`x p = x q + b` whenever `G.eval x = y`. -/
structure Pin2XorCert {m N : ℕ} (G : QuadPrinter m N) (y : Fin N → ZMod 2)
    (i : Fin N) (p q : Fin m) (b : ZMod 2) where
  hpq : p ≠ q
  hQuad : ∀ a c : Fin m, a < c → G.quad i a c = 0
  hLin : ∀ a : Fin m, G.lin i a = (if a = p then 1 else 0) + (if a = q then 1 else 0)
  hConst : G.constBit i + y i = b

theorem pin2XorCert_sound {m N : ℕ} {G : QuadPrinter m N} {y : Fin N → ZMod 2}
    {i : Fin N} {p q : Fin m} {b : ZMod 2} (cert : Pin2XorCert G y i p q b)
    (x : Fin m → ZMod 2) (hx : G.eval x i = y i) :
    x p = x q + b := by
  have hev : G.eval x i = G.constBit i + x p + x q := by
    unfold QuadPrinter.eval
    have hq0 : (∑ r ∈ upperPairs m, G.quad i r.1 r.2 * x r.1 * x r.2) = 0 :=
      Finset.sum_eq_zero fun r hr => by rw [cert.hQuad r.1 r.2 ((mem_upperPairs r).mp hr), zero_mul, zero_mul]
    have hl : (∑ a : Fin m, G.lin i a * x a) = x p + x q := by
      simp [cert.hLin, add_mul, Finset.sum_add_distrib]
    rw [hq0, hl, add_zero]
    ring
  rw [hev] at hx
  have h0 : (G.constBit i + y i) + x p + x q = 0 := by
    calc (G.constBit i + y i) + x p + x q
        = (G.constBit i + x p + x q) + y i := by ring
      _ = y i + y i := by rw [hx]
      _ = 0 := f2_add_self _
  rw [cert.hConst] at h0
  calc x p = x p + (b + x p + x q) := by rw [h0, add_zero]
    _ = (x p + x p) + (x q + b) := by ring
    _ = x q + b := by rw [f2_add_self, zero_add]

/-- **`2XOR-Collapse` Equivalence-Class Contraction Tree (`TwoXorCollapseTree G y`):**
Extends `BeamAvoidFloor.SplitBranchTree` with sound dynamic 2-XOR substitutions `x_p ← x_q + b`
matching Wave 19's `g4-eraser` (`WeightedDsu` contraction + `BeamNull` leaves + binary dial splits). -/
inductive TwoXorCollapseTree {m N : ℕ} : QuadPrinter m N → (Fin N → ZMod 2) → Type where
  | leaf {G : QuadPrinter m N} {y : Fin N → ZMod 2} (cert : BeamNullCert G y) :
      TwoXorCollapseTree G y
  | subst2xor {G : QuadPrinter m N} {y : Fin N → ZMod 2}
      (i : Fin N) (p q : Fin m) (b : ZMod 2) (cert : Pin2XorCert G y i p q b)
      (cont : TwoXorCollapseTree (substXor G p q b) y) :
      TwoXorCollapseTree G y
  | branch {G : QuadPrinter m N} {y : Fin N → ZMod 2} (h : Fin m)
      (left : TwoXorCollapseTree (G.subst h 0) y)
      (right : TwoXorCollapseTree (G.subst h 1) y) :
      TwoXorCollapseTree G y

/-- Total number of certified `BeamNull` leaves in a `TwoXorCollapseTree`. -/
def TwoXorCollapseTree.leaves {m N : ℕ} {G : QuadPrinter m N} {y : Fin N → ZMod 2} :
    TwoXorCollapseTree G y → ℕ
  | .leaf _ => 1
  | .subst2xor _ _ _ _ _ cont => cont.leaves
  | .branch _ l r => l.leaves + r.leaves

/-- Maximum binary dial-split depth of a `TwoXorCollapseTree` (unary 2-XOR contractions cost `0` depth). -/
def TwoXorCollapseTree.splitDepth {m N : ℕ} {G : QuadPrinter m N} {y : Fin N → ZMod 2} :
    TwoXorCollapseTree G y → ℕ
  | .leaf _ => 0
  | .subst2xor _ _ _ _ _ cont => cont.splitDepth
  | .branch _ l r => 1 + max l.splitDepth r.splitDepth

theorem TwoXorCollapseTree.leaves_pos {m N : ℕ} {G : QuadPrinter m N} {y : Fin N → ZMod 2}
    (t : TwoXorCollapseTree G y) : 0 < t.leaves := by
  induction t with
  | leaf _ => exact Nat.one_pos
  | subst2xor _ _ _ _ _ _ ih => exact ih
  | branch _ _ _ ihL _ => simp [TwoXorCollapseTree.leaves]; omega

theorem TwoXorCollapseTree.leaves_le_two_pow_splitDepth {m N : ℕ} {G : QuadPrinter m N}
    {y : Fin N → ZMod 2} (t : TwoXorCollapseTree G y) :
    t.leaves ≤ 2 ^ t.splitDepth := by
  induction t with
  | leaf _ => simp [TwoXorCollapseTree.leaves, TwoXorCollapseTree.splitDepth]
  | subst2xor _ _ _ _ _ _ ih => exact ih
  | branch _ l r ihL ihR =>
    simp only [TwoXorCollapseTree.leaves, TwoXorCollapseTree.splitDepth]
    rw [Nat.add_comm 1, pow_succ']
    have hL : 2 ^ l.splitDepth ≤ 2 ^ max l.splitDepth r.splitDepth :=
      Nat.pow_le_pow_right (by decide) (le_max_left _ _)
    have hR : 2 ^ r.splitDepth ≤ 2 ^ max l.splitDepth r.splitDepth :=
      Nat.pow_le_pow_right (by decide) (le_max_right _ _)
    omega

/-- **Soundness of `TwoXorCollapseTree` (`twoXorCollapseTree_sound`):**
Every `TwoXorCollapseTree G y` proves `G.Avoids y` across all `2 ^ m` dials. -/
theorem twoXorCollapseTree_sound {m N : ℕ} {G : QuadPrinter m N} {y : Fin N → ZMod 2}
    (tree : TwoXorCollapseTree G y) : G.Avoids y := by
  induction tree with
  | leaf cert => exact beamNullCert_sound cert
  | subst2xor i p q b cert _ ih =>
    intro x hx
    have hxp : x p = x q + b := pin2XorCert_sound cert x (congrFun hx i)
    apply ih x
    rw [eval_substXor _ cert.hpq b x hxp]
    exact hx
  | branch h _ _ ihL ihR =>
    intro x hx
    rcases f2_eq_zero_or_one (x h) with h0 | h1
    · apply ihL x; rw [QuadPrinter.eval_subst _ h 0 x h0]; exact hx
    · apply ihR x; rw [QuadPrinter.eval_subst _ h 1 x h1]; exact hx

/-- Canonical leaf- and depth-preserving embedding `SplitBranchTree G y → TwoXorCollapseTree G y`. -/
def splitBranchToTwoXor {m N : ℕ} {G : QuadPrinter m N} {y : Fin N → ZMod 2} :
    SplitBranchTree G y → TwoXorCollapseTree G y
  | .leaf cert => .leaf cert
  | .branch h l r => .branch h (splitBranchToTwoXor l) (splitBranchToTwoXor r)

theorem splitBranchToTwoXor_leaves {m N : ℕ} {G : QuadPrinter m N}
    {y : Fin N → ZMod 2} (t : SplitBranchTree G y) :
    (splitBranchToTwoXor t).leaves = t.leaves := by
  induction t with
  | leaf _ => rfl
  | branch _ _ _ ihL ihR =>
    simp [splitBranchToTwoXor, SplitBranchTree.leaves, TwoXorCollapseTree.leaves, ihL, ihR]

theorem splitBranchToTwoXor_splitDepth {m N : ℕ} {G : QuadPrinter m N}
    {y : Fin N → ZMod 2} (t : SplitBranchTree G y) :
    (splitBranchToTwoXor t).splitDepth = t.depth := by
  induction t with
  | leaf _ => rfl
  | branch _ _ _ ihL ihR =>
    simp [splitBranchToTwoXor, SplitBranchTree.depth, TwoXorCollapseTree.splitDepth, ihL, ihR]

/-! ### 3B. `Goldreich4Spec`, 4-Variable Boundary Expansion, 2-Free Local Peeling & Exact Closure Theory -/

/-- Structured `Goldreich4` printer specification (`g_i(x) = constBit_i + x_{a₁_i} + x_{a₂_i} + x_{b_i} x_{c_i}`)
with `4` distinct wires per pin, pairwise distinct quadratic pairs `{b_i, c_i}`, and max quadratic
dial degree `≤ Δ_Q`. -/
structure Goldreich4Spec (m N Δ_Q : ℕ) where
  constBit : Fin N → ZMod 2
  a₁ : Fin N → Fin m
  a₂ : Fin N → Fin m
  b : Fin N → Fin m
  c : Fin N → Fin m
  hDistinct : ∀ i : Fin N,
    a₁ i ≠ a₂ i ∧ a₁ i ≠ b i ∧ a₁ i ≠ c i ∧ a₂ i ≠ b i ∧ a₂ i ≠ c i ∧ b i ≠ c i
  hQuadDistinct : ∀ i j : Fin N, i ≠ j →
    ({b i, c i} : Finset (Fin m)) ≠ {b j, c j}
  hQuadDeg : ∀ v : Fin m, (Finset.univ.filter fun i : Fin N => b i = v ∨ c i = v).card ≤ Δ_Q

/-- Underlying `QuadPrinter m N` of a `Goldreich4Spec`. -/
def Goldreich4Spec.toPrinter {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q) : QuadPrinter m N :=
  goldreich4Printer spec.constBit spec.a₁ spec.a₂ spec.b spec.c

/-- Exact 4-wire variable set `{a₁ i, a₂ i, b i, c i}` of pin `i`. -/
def Goldreich4Spec.vars {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q) (i : Fin N) : Finset (Fin m) :=
  {spec.a₁ i, spec.a₂ i, spec.b i, spec.c i}

theorem Goldreich4Spec.card_vars {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q) (i : Fin N) :
    (spec.vars i).card = 4 := by
  have hd := spec.hDistinct i
  unfold Goldreich4Spec.vars
  rw [Finset.card_insert_of_notMem (by simp [hd.1, hd.2.1, hd.2.2.1]),
      Finset.card_insert_of_notMem (by simp [hd.2.2.2.1, hd.2.2.2.2.1]),
      Finset.card_pair hd.2.2.2.2.2]

theorem Goldreich4Spec.eval_eq {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q)
    (x : Fin m → ZMod 2) (i : Fin N) :
    spec.toPrinter.eval x i =
      spec.constBit i + x (spec.a₁ i) + x (spec.a₂ i) + x (spec.b i) * x (spec.c i) :=
  eval_goldreich4Printer spec.constBit spec.a₁ spec.a₂ spec.b spec.c
    (fun j => (spec.hDistinct j).2.2.2.2.2) x i

/-- Neighborhood `N_S(U) = ⋃_{i ∈ U} spec.vars i` in the 4-variable constraint graph. -/
def Goldreich4Spec.nbrs {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q) (U : Finset (Fin N)) :
    Finset (Fin m) :=
  U.biUnion spec.vars

/-- Unique-neighbor boundary `∂₁^S(U)` in the 4-variable constraint graph. -/
def Goldreich4Spec.uniqueVars {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q) (U : Finset (Fin N)) :
    Finset (Fin m) :=
  (spec.nbrs U).filter fun v => (U.filter fun i => v ∈ spec.vars i).card = 1

/-- **4-Variable Boundary Expansion (`IsGoldreich4BoundaryExpander spec s_max`):**
Every nonempty pin subset `U` of size `≤ s_max` spans at least `(23/8) |U|` dials (`8 |N_S(U)| ≥ 23 |U|`),
which forces unique-neighbor boundary expansion `|∂₁^S(U)| ≥ (7/4) |U| > |U|`! -/
def IsGoldreich4BoundaryExpander {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q) (s_max : ℕ) : Prop :=
  ∀ U : Finset (Fin N), 1 ≤ U.card → U.card ≤ s_max → 23 * U.card ≤ 8 * (spec.nbrs U).card

/-- Fundamental double-counting inequality on a 4-uniform bipartite graph outside any forbidden set `V`:
`|∂₁^S(U) \ V| + 4 |U| ≥ 2 |N_S(U) \ V|`. -/
theorem uniqueVars_sdiff_lower {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q)
    (U : Finset (Fin N)) (V : Finset (Fin m)) :
    2 * (spec.nbrs U \ V).card ≤ (spec.uniqueVars U \ V).card + 4 * U.card := by
  -- Double-count pairs `(i, v)` with `i ∈ U, v ∈ spec.vars i`.
  have htot : (∑ v ∈ spec.nbrs U \ V, (U.filter fun i => v ∈ spec.vars i).card) ≤ 4 * U.card := by
    calc (∑ v ∈ spec.nbrs U \ V, (U.filter fun i => v ∈ spec.vars i).card)
        ≤ ∑ v ∈ spec.nbrs U, (U.filter fun i => v ∈ spec.vars i).card :=
          Finset.sum_le_sum_of_subset (Finset.sdiff_subset)
      _ = ∑ i ∈ U, (spec.nbrs U |>.filter fun v => v ∈ spec.vars i).card := by
          simp only [Finset.card_filter]
          rw [Finset.sum_comm]
      _ = ∑ i ∈ U, (spec.vars i).card := by
          refine Finset.sum_congr rfl fun i hi => ?_
          congr 1; ext v
          simp only [Finset.mem_filter, Goldreich4Spec.nbrs, Finset.mem_biUnion]
          exact ⟨fun h => h.2, fun hv => ⟨⟨i, hi, hv⟩, hv⟩⟩
      _ = 4 * U.card := by
          simp [Goldreich4Spec.card_vars, Finset.sum_const, smul_eq_mul, mul_comm]
  have hdeg_ge :
      2 * (spec.nbrs U \ V).card ≤
        (spec.uniqueVars U \ V).card +
          ∑ v ∈ spec.nbrs U \ V, (U.filter fun i => v ∈ spec.vars i).card := by
    have hsplit :
        (spec.uniqueVars U \ V).card =
          ∑ v ∈ spec.nbrs U \ V, if (U.filter fun i => v ∈ spec.vars i).card = 1 then 1 else 0 := by
      rw [← Finset.card_filter]
      congr 1; ext v
      simp only [Goldreich4Spec.uniqueVars, Finset.mem_sdiff, Finset.mem_filter]
      tauto
    rw [hsplit, ← Finset.sum_add_distrib]
    have hconst : 2 * (spec.nbrs U \ V).card = ∑ _ ∈ spec.nbrs U \ V, 2 := by
      simp [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hconst]
    refine Finset.sum_le_sum fun v hv => ?_
    have hvN : v ∈ spec.nbrs U := (Finset.mem_sdiff.mp hv).1
    rcases Finset.mem_biUnion.mp hvN with ⟨i₀, hi₀U, hi₀v⟩
    have hpos : 1 ≤ (U.filter fun i => v ∈ spec.vars i).card :=
      Finset.one_le_card.mpr ⟨i₀, Finset.mem_filter.mpr ⟨hi₀U, hi₀v⟩⟩
    split_ifs with h1 <;> omega
  omega

/-- Every `(s_max, 23/8)`-expanding `Goldreich4Spec` has strict unique-neighbor boundary expansion
`|∂₁^S(U)| ≥ (7/4) |U|`. -/
theorem goldreich4_unique_neighbors_ge {m N Δ_Q s_max : ℕ} (spec : Goldreich4Spec m N Δ_Q)
    (hExp : IsGoldreich4BoundaryExpander spec s_max)
    {U : Finset (Fin N)} (h1 : 1 ≤ U.card) (hle : U.card ≤ s_max) :
    7 * U.card ≤ 4 * (spec.uniqueVars U).card := by
  have h23 := hExp U h1 hle
  have hdc := uniqueVars_sdiff_lower spec U ∅
  simp only [Finset.sdiff_empty] at hdc
  omega

/-- **2-Free Local Satisfiability Lemma (`goldreich4_satisfiable_of_two_free`):**
For ANY `Goldreich4` gate `i` and ANY free variable subset `F ⊆ spec.vars i` of cardinality
`2 ≤ F.card`, EVERY assignment `x₀` outside `F` extends (changing ONLY variables inside `F`!)
to satisfy `spec.toPrinter.eval x i = target` for EVERY `target : ZMod 2`! -/
theorem goldreich4_satisfiable_of_two_free {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q)
    (i : Fin N) (F : Finset (Fin m)) (hFsub : F ⊆ spec.vars i) (hF2 : 2 ≤ F.card)
    (x₀ : Fin m → ZMod 2) (target : ZMod 2) :
    ∃ x : Fin m → ZMod 2, (∀ v ∉ F, x v = x₀ v) ∧ spec.toPrinter.eval x i = target := by
  have hd := spec.hDistinct i
  by_cases ha1 : spec.a₁ i ∈ F
  · let need : ZMod 2 := target + spec.constBit i + x₀ (spec.a₂ i) + x₀ (spec.b i) * x₀ (spec.c i)
    refine ⟨Function.update x₀ (spec.a₁ i) need, ?_, ?_⟩
    · intro v hv
      have hne : v ≠ spec.a₁ i := fun h => hv (h ▸ ha1)
      simp [Function.update_of_ne hne]
    · rw [spec.eval_eq]
      simp only [Function.update_self, Function.update_of_ne hd.1.symm,
        Function.update_of_ne hd.2.1.symm, Function.update_of_ne hd.2.2.1.symm, need]
      calc spec.constBit i + (target + spec.constBit i + x₀ (spec.a₂ i) + x₀ (spec.b i) * x₀ (spec.c i))
            + x₀ (spec.a₂ i) + x₀ (spec.b i) * x₀ (spec.c i)
          = target + (spec.constBit i + spec.constBit i) + (x₀ (spec.a₂ i) + x₀ (spec.a₂ i)) +
              (x₀ (spec.b i) * x₀ (spec.c i) + x₀ (spec.b i) * x₀ (spec.c i)) := by ring
        _ = target := by simp [f2_add_self]
  · by_cases ha2 : spec.a₂ i ∈ F
    · let need : ZMod 2 := target + spec.constBit i + x₀ (spec.a₁ i) + x₀ (spec.b i) * x₀ (spec.c i)
      refine ⟨Function.update x₀ (spec.a₂ i) need, ?_, ?_⟩
      · intro v hv
        have hne : v ≠ spec.a₂ i := fun h => hv (h ▸ ha2)
        simp [Function.update_of_ne hne]
      · rw [spec.eval_eq]
        simp only [Function.update_self, Function.update_of_ne hd.1,
          Function.update_of_ne hd.2.2.2.1.symm, Function.update_of_ne hd.2.2.2.2.1.symm, need]
        calc spec.constBit i + x₀ (spec.a₁ i) +
              (target + spec.constBit i + x₀ (spec.a₁ i) + x₀ (spec.b i) * x₀ (spec.c i)) +
              x₀ (spec.b i) * x₀ (spec.c i)
            = target + (spec.constBit i + spec.constBit i) + (x₀ (spec.a₁ i) + x₀ (spec.a₁ i)) +
                (x₀ (spec.b i) * x₀ (spec.c i) + x₀ (spec.b i) * x₀ (spec.c i)) := by ring
          _ = target := by simp [f2_add_self]
    · -- Neither linear wire is in `F`, so `F ⊆ {b i, c i}` with `|F| ≥ 2` forces `b i ∈ F ∧ c i ∈ F`!
      have hFbc : F ⊆ ({spec.b i, spec.c i} : Finset (Fin m)) := by
        intro v hv
        have hmem := hFsub hv
        simp only [Goldreich4Spec.vars, Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
        rcases hmem with rfl | rfl | rfl | rfl
        · exact (ha1 hv).elim
        · exact (ha2 hv).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hFeq : F = {spec.b i, spec.c i} :=
        Finset.eq_of_subset_of_card_le hFbc (by rw [Finset.card_pair hd.2.2.2.2.2]; exact hF2)
      have hbF : spec.b i ∈ F := by rw [hFeq]; simp
      have hcF : spec.c i ∈ F := by rw [hFeq]; simp
      let need : ZMod 2 := target + spec.constBit i + x₀ (spec.a₁ i) + x₀ (spec.a₂ i)
      let x : Fin m → ZMod 2 := Function.update (Function.update x₀ (spec.b i) need) (spec.c i) need
      have hneed_sq : need * need = need := by
        rcases f2_eq_zero_or_one need with h | h <;> simp [h]
      refine ⟨x, ?_, ?_⟩
      · intro v hv
        have hvb : v ≠ spec.b i := fun h => hv (h ▸ hbF)
        have hvc : v ≠ spec.c i := fun h => hv (h ▸ hcF)
        simp [x, Function.update_of_ne hvc, Function.update_of_ne hvb]
      · rw [spec.eval_eq]
        simp only [x, Function.update_self, Function.update_of_ne hd.2.1,
          Function.update_of_ne hd.2.2.1, Function.update_of_ne hd.2.2.2.1,
          Function.update_of_ne hd.2.2.2.2.1, Function.update_of_ne hd.2.2.2.2.2]
        rw [hneed_sq]
        calc spec.constBit i + x₀ (spec.a₁ i) + x₀ (spec.a₂ i) +
              (target + spec.constBit i + x₀ (spec.a₁ i) + x₀ (spec.a₂ i))
            = target + (spec.constBit i + spec.constBit i) + (x₀ (spec.a₁ i) + x₀ (spec.a₁ i)) +
                (x₀ (spec.a₂ i) + x₀ (spec.a₂ i)) := by ring
          _ = target := by simp [f2_add_self]

/-- **Exact Peeling Criterion (`goldreich4_peel_satisfy`):**
If a subset `U ⊆ Fin N` has the property that every nonempty `W ⊆ U` satisfies
`W.card < (spec.uniqueVars W \ V).card`, then EVERY assignment `x₀` on `V` extends
(modifying ONLY variables outside `V`!) to satisfy EVERY pin in `U` against ANY target `y`! -/
theorem goldreich4_peel_satisfy {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q)
    (V : Finset (Fin m)) (y : Fin N → ZMod 2) (x₀ : Fin m → ZMod 2) :
    ∀ U : Finset (Fin N),
      (∀ W : Finset (Fin N), W ⊆ U → 1 ≤ W.card → W.card < (spec.uniqueVars W \ V).card) →
      ∃ x : Fin m → ZMod 2, (∀ v ∈ V, x v = x₀ v) ∧ (∀ i ∈ U, spec.toPrinter.eval x i = y i) := by
  intro U
  induction hsz : U.card using Nat.strong_induction_on generalizing U with
  | ind n ih =>
    intro hUniq
    by_cases hemp : U = ∅
    · subst hemp; exact ⟨x₀, fun _ _ => rfl, fun _ hi => (Finset.notMem_empty _ hi).elim⟩
    · have h1 : 1 ≤ U.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hemp)
      have hgt : U.card < (spec.uniqueVars U \ V).card := hUniq U (Finset.Subset.refl U) h1
      -- Partition `spec.uniqueVars U \ V` by the unique pin `i ∈ U` containing each variable `v`.
      have hsum :
          (spec.uniqueVars U \ V).card =
            ∑ i ∈ U, ((spec.uniqueVars U \ V).filter fun v => v ∈ spec.vars i).card := by
        rw [Finset.card_eq_sum_ones]
        have heach : ∀ v ∈ spec.uniqueVars U \ V,
            (1 : ℕ) = ∑ i ∈ U, if v ∈ spec.vars i then 1 else 0 := by
          intro v hv
          have hvU : v ∈ spec.uniqueVars U := (Finset.mem_sdiff.mp hv).1
          have hc1 : (U.filter fun i => v ∈ spec.vars i).card = 1 := (Finset.mem_filter.mp hvU).2
          rw [← Finset.card_filter, hc1]
        rw [Finset.sum_congr rfl heach, Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => by rw [Finset.card_filter]
      -- By pigeonhole, some `i₀ ∈ U` has at least `2` unique free variables in `spec.uniqueVars U \ V`.
      have hex : ∃ i₀ ∈ U, 2 ≤ ((spec.uniqueVars U \ V).filter fun v => v ∈ spec.vars i₀).card := by
        by_contra hall
        push Not at hall
        have hle : (spec.uniqueVars U \ V).card ≤ U.card := by
          rw [hsum]
          calc (∑ i ∈ U, ((spec.uniqueVars U \ V).filter fun v => v ∈ spec.vars i).card)
              ≤ ∑ _ ∈ U, 1 := Finset.sum_le_sum fun i hi => Nat.le_of_lt_succ (hall i hi)
            _ = U.card := by simp
        omega
      obtain ⟨i₀, hi₀U, hi₀2⟩ := hex
      let U' := U.erase i₀
      have hU'card : U'.card < n := by
        rw [← hsz]
        exact Finset.card_erase_lt_of_mem hi₀U
      obtain ⟨x₁, hx₁V, hx₁U'⟩ := ih U'.card hU'card U' rfl
        (fun W hW hW1 => hUniq W (hW.trans (Finset.erase_subset _ _)) hW1)
      let F : Finset (Fin m) := (spec.uniqueVars U \ V).filter fun v => v ∈ spec.vars i₀
      have hFsub : F ⊆ spec.vars i₀ := fun v hv => (Finset.mem_filter.mp hv).2
      obtain ⟨x, hxOut, hxi₀⟩ := goldreich4_satisfiable_of_two_free spec i₀ F hFsub hi₀2 x₁ (y i₀)
      refine ⟨x, ?_, ?_⟩
      · intro v hvV
        have hvNotF : v ∉ F := fun hvF =>
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp hvF).1).2 hvV
        rw [hxOut v hvNotF, hx₁V v hvV]
      · intro j hjU
        by_cases hji : j = i₀
        · subst hji; exact hxi₀
        · have hjU' : j ∈ U' := Finset.mem_erase.mpr ⟨hji, hjU⟩
          have hEq : spec.toPrinter.eval x j = spec.toPrinter.eval x₁ j := by
            rw [spec.eval_eq, spec.eval_eq]
            have hnotF : ∀ v ∈ spec.vars j, v ∉ F := by
              intro v hvj hvF
              have hvU : v ∈ spec.uniqueVars U := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hvF).1).1
              have hvi₀ : v ∈ spec.vars i₀ := (Finset.mem_filter.mp hvF).2
              have hc1 : (U.filter fun i => v ∈ spec.vars i).card = 1 := (Finset.mem_filter.mp hvU).2
              have hmem1 : j ∈ U.filter fun i => v ∈ spec.vars i := Finset.mem_filter.mpr ⟨hjU, hvj⟩
              have hmem2 : i₀ ∈ U.filter fun i => v ∈ spec.vars i := Finset.mem_filter.mpr ⟨hi₀U, hvi₀⟩
              have heq := Finset.card_le_one.mp (le_of_eq hc1) j hmem1 i₀ hmem2
              exact hji heq
            have ha1 : x (spec.a₁ j) = x₁ (spec.a₁ j) := hxOut _ (hnotF _ (by simp [Goldreich4Spec.vars]))
            have ha2 : x (spec.a₂ j) = x₁ (spec.a₂ j) := hxOut _ (hnotF _ (by simp [Goldreich4Spec.vars]))
            have hb : x (spec.b j) = x₁ (spec.b j) := hxOut _ (hnotF _ (by simp [Goldreich4Spec.vars]))
            have hc : x (spec.c j) = x₁ (spec.c j) := hxOut _ (hnotF _ (by simp [Goldreich4Spec.vars]))
            rw [ha1, ha2, hb, hc]
          rw [hEq]
          exact hx₁U' j hjU'

/-- **Exact One-Variable Deletion Margin (`uniqueVars_sdiff_gt_of_exp`):**
If `4 * |(spec.nbrs W) \ V| > 11 * |W|` for a nonempty pin subset `W`, then EVEN AFTER deleting
one arbitrary additional dial `h`, we STILL have `|W| < |∂₁^S(W) \ (V ∪ {h})|` — for EVERY
positive cardinality `|W| ≥ 1` with zero edge-case failures! -/
theorem uniqueVars_sdiff_insert_gt_of_exp {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q)
    (W : Finset (Fin N)) (V : Finset (Fin m)) (h : Fin m)
    (h1 : 1 ≤ W.card) (hexp : 11 * W.card < 4 * (spec.nbrs W \ V).card) :
    W.card < (spec.uniqueVars W \ insert h V).card := by
  have hdrop : (spec.uniqueVars W \ V).card ≤ (spec.uniqueVars W \ insert h V).card + 1 := by
    have hsub : spec.uniqueVars W \ V ⊆ insert h (spec.uniqueVars W \ insert h V) := by
      intro v hv
      simp only [Finset.mem_sdiff, Finset.mem_insert] at hv ⊢
      by_cases hvh : v = h
      · exact Or.inl hvh
      · exact Or.inr ⟨hv.1, fun hc => by rcases hc with rfl | hV <;> tauto⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  by_cases hW1 : W.card = 1
  · obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.mp hW1
    have huniq_eq : spec.uniqueVars {i₀} = spec.nbrs {i₀} := by
      ext v
      simp only [Goldreich4Spec.uniqueVars, Goldreich4Spec.nbrs, Finset.mem_filter]
      constructor
      · intro h; exact h.1
      · intro hv
        refine ⟨hv, ?_⟩
        have hv' : v ∈ spec.vars i₀ := by simpa using hv
        have hf : ({i₀} : Finset (Fin N)).filter (fun i => v ∈ spec.vars i) = {i₀} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_singleton]; exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hv'⟩⟩
        rw [hf, Finset.card_singleton]
    rw [huniq_eq] at hdrop ⊢
    simp only [Finset.card_singleton] at hexp ⊢
    omega
  · have hdc := uniqueVars_sdiff_lower spec W V
    -- For `|W| = 2`: `|N \ V| ≥ 6 ⇒ |∂₁ \ V| ≥ 4 ≥ 2 + 2`.
    -- For `|W| = 3`: `|N \ V| ≥ 9 ⇒ |∂₁ \ V| ≥ 6 ≥ 3 + 2`.
    -- For `|W| ≥ 4`: `2|N \ V| - 4|W| > (3/2)|W| ≥ |W| + 2`.
    omega

/-- **Maximal Closure Structure (`IsClosedSet spec s_max D C`):**
A pin subset `C` is `D`-closed if `|C| ≤ s_max / 2`, `4 |N_S(C) \ D| ≤ 11 |C|`, and NO nonempty
outside subset `W ⊆ Fin N \ C` of size `≤ s_max / 2` satisfies `4 |N_S(W) \ (D ∪ N_S(C))| ≤ 11 |W|`. -/
def IsClosedSet {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q) (s_max : ℕ)
    (D : Finset (Fin m)) (C : Finset (Fin N)) : Prop :=
  C.card ≤ s_max / 2 ∧
  4 * (spec.nbrs C \ D).card ≤ 11 * C.card ∧
  ∀ W : Finset (Fin N), Disjoint W C → 1 ≤ W.card → W.card ≤ s_max / 2 →
    11 * W.card < 4 * (spec.nbrs W \ (D ∪ spec.nbrs C)).card

/-- Automatic size bound of any closure-eligible set under `(s_max, 23/8)` expansion: `|C| ≤ 8 |D|`. -/
theorem closure_card_le_eight_mul {m N Δ_Q s_max : ℕ} (spec : Goldreich4Spec m N Δ_Q)
    (hExp : IsGoldreich4BoundaryExpander spec s_max)
    (D : Finset (Fin m)) (C : Finset (Fin N))
    (hCle : C.card ≤ s_max) (hBound : 4 * (spec.nbrs C \ D).card ≤ 11 * C.card) :
    C.card ≤ 8 * D.card := by
  by_cases hemp : C.card = 0
  · omega
  · have h23 := hExp C (by omega) hCle
    have hsplit : (spec.nbrs C).card ≤ (spec.nbrs C \ D).card + D.card := by
      have hsub : spec.nbrs C ⊆ (spec.nbrs C \ D) ∪ D := by
        intro v hv
        by_cases hvD : v ∈ D
        · exact Finset.mem_union_right _ hvD
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hv, hvD⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    omega

/-- Automatic variable-footprint bound of a closed set `C`: `|D ∪ N_S(C)| ≤ 23 |D|`. -/
theorem closedSet_footprint_le {m N Δ_Q s_max : ℕ} (spec : Goldreich4Spec m N Δ_Q)
    (hExp : IsGoldreich4BoundaryExpander spec s_max)
    {D : Finset (Fin m)} {C : Finset (Fin N)} (hClosed : IsClosedSet spec s_max D C) :
    C.card ≤ 8 * D.card ∧ (D ∪ spec.nbrs C).card ≤ 23 * D.card := by
  have hC8 : C.card ≤ 8 * D.card :=
    closure_card_le_eight_mul spec hExp D C (by have := hClosed.1; omega) hClosed.2.1
  have hsub : D ∪ spec.nbrs C = D ∪ (spec.nbrs C \ D) := by
    ext v; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
  have hfoot : (D ∪ spec.nbrs C).card ≤ D.card + (spec.nbrs C \ D).card := by
    rw [hsub]; exact Finset.card_union_le _ _
  have hbd := hClosed.2.1
  exact ⟨hC8, by omega⟩

/-- **Existence of Maximal Closure Containing `C₀` (`exists_closedSet_superset`):**
Whenever `16 * D.card ≤ s_max` and `C₀` satisfies `|C₀| ≤ s_max / 2` and `4 |N_S(C₀) \ D| ≤ 11 |C₀|`,
there exists a `D`-closed superset `C ⊇ C₀`. -/
theorem exists_closedSet_superset {m N Δ_Q s_max : ℕ} (spec : Goldreich4Spec m N Δ_Q)
    (hExp : IsGoldreich4BoundaryExpander spec s_max)
    (D : Finset (Fin m)) (hD : 16 * D.card ≤ s_max)
    (C₀ : Finset (Fin N)) (hC₀le : C₀.card ≤ s_max / 2)
    (hC₀bd : 4 * (spec.nbrs C₀ \ D).card ≤ 11 * C₀.card) :
    ∃ C : Finset (Fin N), C₀ ⊆ C ∧ IsClosedSet spec s_max D C := by
  classical
  let elig : Finset (Finset (Fin N)) :=
    Finset.univ.filter fun C => C₀ ⊆ C ∧ C.card ≤ s_max / 2 ∧ 4 * (spec.nbrs C \ D).card ≤ 11 * C.card
  have hne : elig.Nonempty :=
    ⟨C₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.Subset.refl _, hC₀le, hC₀bd⟩⟩
  obtain ⟨C, hCel, hMax⟩ := Finset.exists_max_image elig Finset.card hne
  obtain ⟨_, hSub, hCle, hCbd⟩ := Finset.mem_filter.mp hCel
  refine ⟨C, hSub, hCle, hCbd, ?_⟩
  intro W hDisj hW1 hWle
  by_contra hnot
  push Not at hnot
  let C' := C ∪ W
  have hC'card : C'.card = C.card + W.card := Finset.card_union_of_disjoint hDisj.symm
  have hC'smax : C'.card ≤ s_max := by omega
  have hNbr_eq : spec.nbrs C' \ D = (spec.nbrs C \ D) ∪ (spec.nbrs W \ (D ∪ spec.nbrs C)) := by
    have hbi : spec.nbrs C' = spec.nbrs C ∪ spec.nbrs W := Finset.union_biUnion
    rw [hbi]
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  have hC'bd : 4 * (spec.nbrs C' \ D).card ≤ 11 * C'.card := by
    have hu : (spec.nbrs C' \ D).card ≤
        (spec.nbrs C \ D).card + (spec.nbrs W \ (D ∪ spec.nbrs C)).card := by
      rw [hNbr_eq]; exact Finset.card_union_le _ _
    omega
  have hC'8 : C'.card ≤ 8 * D.card := closure_card_le_eight_mul spec hExp D C' hC'smax hC'bd
  have hC'el : C' ∈ elig :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSub.trans Finset.subset_union_left, by omega, hC'bd⟩
  have hleMax := hMax C' hC'el
  omega

/-- Root closure at `D = ∅`: `C = ∅` is `∅`-closed! -/
theorem empty_isClosedSet {m N Δ_Q s_max : ℕ} (spec : Goldreich4Spec m N Δ_Q)
    (hExp : IsGoldreich4BoundaryExpander spec s_max) :
    IsClosedSet spec s_max ∅ ∅ := by
  refine ⟨Nat.zero_le _, by simp [Goldreich4Spec.nbrs], ?_⟩
  intro W _ hW1 hWle
  have h23 := hExp W hW1 (by omega)
  simp only [Goldreich4Spec.nbrs, Finset.biUnion_empty, Finset.union_empty, Finset.sdiff_empty] at h23 ⊢
  omega

/-! ### 3C. Prover–Delayer Game & Unconditional `2 ^ d_max ≤ tree.leaves` for `TwoXorCollapseTree` and `SplitBranchTree` -/

/-- The 1-hop boundary pin set `E₀(V, C)`: pins outside `C` whose quadratic pair touches `V`. -/
def boundaryPins {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q)
    (V : Finset (Fin m)) (C : Finset (Fin N)) : Finset (Fin N) :=
  Finset.univ.filter fun i => i ∉ C ∧ (spec.b i ∈ V ∨ spec.c i ∈ V)

/-- Every pin `i ∈ E₀` has `|spec.vars i \ V| = 3` (hence `spec.vars i ∩ V` is a singleton
lying in `{b i, c i}`, and both linear wires `a₁ i, a₂ i ∉ V`!). -/
private theorem boundaryPin_vars_outside_card {m N Δ_Q s_max : ℕ} (spec : Goldreich4Spec m N Δ_Q)
    {D : Finset (Fin m)} {C : Finset (Fin N)} (hClosed : IsClosedSet spec s_max D C)
    (hs2 : 2 ≤ s_max) {i : Fin N} (hi : i ∈ boundaryPins spec (D ∪ spec.nbrs C) C) :
    (spec.vars i \ (D ∪ spec.nbrs C)).card = 3 ∧
    spec.a₁ i ∉ (D ∪ spec.nbrs C) ∧
    spec.a₂ i ∉ (D ∪ spec.nbrs C) := by
  set V := D ∪ spec.nbrs C with hVdef
  obtain ⟨_, hiNotC, hbc⟩ := Finset.mem_filter.mp hi
  have hdisj : Disjoint ({i} : Finset (Fin N)) C := Finset.disjoint_singleton_left.mpr hiNotC
  have hexp := hClosed.2.2 {i} hdisj (by simp) (by simp; omega)
  rw [← hVdef] at hexp
  simp only [Goldreich4Spec.nbrs, Finset.singleton_biUnion, Finset.card_singleton] at hexp
  have hge3 : 3 ≤ (spec.vars i \ V).card := by omega
  have hle3 : (spec.vars i \ V).card ≤ 3 := by
    obtain ⟨v₀, hv₀V, hv₀S⟩ : ∃ v₀ ∈ V, v₀ ∈ spec.vars i := by
      rcases hbc with hbV | hcV
      · exact ⟨spec.b i, hbV, by simp [Goldreich4Spec.vars]⟩
      · exact ⟨spec.c i, hcV, by simp [Goldreich4Spec.vars]⟩
    have hsub : spec.vars i \ V ⊆ (spec.vars i).erase v₀ := by
      intro v hv
      rcases Finset.mem_sdiff.mp hv with ⟨hvS, hvNotV⟩
      exact Finset.mem_erase.mpr ⟨fun h => hvNotV (h ▸ hv₀V), hvS⟩
    calc (spec.vars i \ V).card ≤ ((spec.vars i).erase v₀).card := Finset.card_le_card hsub
      _ = (spec.vars i).card - 1 := Finset.card_erase_of_mem hv₀S
      _ = 3 := by rw [spec.card_vars i]
  have hEq3 : (spec.vars i \ V).card = 3 := by omega
  have hNotBoth : ∀ u ∈ spec.vars i, u ≠ spec.b i → u ≠ spec.c i → u ∉ V := by
    intro u huS hub huc huV
    obtain ⟨v₀, hv₀V, hv₀S, hv₀ne⟩ : ∃ v₀ ∈ V, v₀ ∈ spec.vars i ∧ v₀ ≠ u := by
      rcases hbc with hbV | hcV
      · exact ⟨spec.b i, hbV, by simp [Goldreich4Spec.vars], hub.symm⟩
      · exact ⟨spec.c i, hcV, by simp [Goldreich4Spec.vars], huc.symm⟩
    have hsub : spec.vars i \ V ⊆ ((spec.vars i).erase u).erase v₀ := by
      intro v hv
      rcases Finset.mem_sdiff.mp hv with ⟨hvS, hvNotV⟩
      exact Finset.mem_erase.mpr ⟨fun h => hvNotV (h ▸ hv₀V),
        Finset.mem_erase.mpr ⟨fun h => hvNotV (h ▸ huV), hvS⟩⟩
    have hle2 : (spec.vars i \ V).card ≤ 2 := by
      have hv₀in : v₀ ∈ (spec.vars i).erase u := Finset.mem_erase.mpr ⟨hv₀ne, hv₀S⟩
      calc (spec.vars i \ V).card
          ≤ (((spec.vars i).erase u).erase v₀).card := Finset.card_le_card hsub
        _ = ((spec.vars i).erase u).card - 1 := Finset.card_erase_of_mem hv₀in
        _ = (spec.vars i).card - 1 - 1 := by rw [Finset.card_erase_of_mem huS]
        _ = 2 := by rw [spec.card_vars i]
    omega
  have hd := spec.hDistinct i
  exact ⟨hEq3,
    hNotBoth (spec.a₁ i) (by simp [Goldreich4Spec.vars]) hd.2.1 hd.2.2.1,
    hNotBoth (spec.a₂ i) (by simp [Goldreich4Spec.vars]) hd.2.2.2.1 hd.2.2.2.2.1⟩

/-- Upper bound on `|E₀|`: `|boundaryPins spec V C| ≤ Δ_Q * |V|`. -/
private theorem card_boundaryPins_le {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q)
    (V : Finset (Fin m)) (C : Finset (Fin N)) :
    (boundaryPins spec V C).card ≤ Δ_Q * V.card := by
  have hsub : boundaryPins spec V C ⊆
      V.biUnion (fun v => Finset.univ.filter fun i : Fin N => spec.b i = v ∨ spec.c i = v) := by
    intro i hi
    rcases (Finset.mem_filter.mp hi).2.2 with hbV | hcV
    · exact Finset.mem_biUnion.mpr ⟨spec.b i, hbV, by simp⟩
    · exact Finset.mem_biUnion.mpr ⟨spec.c i, hcV, by simp⟩
  calc (boundaryPins spec V C).card
      ≤ (V.biUnion fun v => Finset.univ.filter fun i : Fin N => spec.b i = v ∨ spec.c i = v).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ v ∈ V, (Finset.univ.filter fun i : Fin N => spec.b i = v ∨ spec.c i = v).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ V, Δ_Q := Finset.sum_le_sum fun v _ => spec.hQuadDeg v
    _ = Δ_Q * V.card := by simp [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Single-pin equivalence step on `Vᶜ` induced by `E₀`: two variables outside `V` co-occur in
some boundary pin `i ∈ E₀`. -/
def E0Step {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q)
    (V : Finset (Fin m)) (E0 : Finset (Fin N)) (u v : Fin m) : Prop :=
  ∃ i ∈ E0, u ∈ spec.vars i \ V ∧ v ∈ spec.vars i \ V

/-- Equivalence relation on `Vᶜ` generated by `E₀`-pin co-occurrence. -/
def E0Reach {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q)
    (V : Finset (Fin m)) (E0 : Finset (Fin N)) : Fin m → Fin m → Prop :=
  Relation.ReflTransGen (E0Step spec V E0)

private theorem e0Step_symm {m N Δ_Q : ℕ} {spec : Goldreich4Spec m N Δ_Q}
    {V : Finset (Fin m)} {E0 : Finset (Fin N)} {u v : Fin m}
    (h : E0Step spec V E0 u v) : E0Step spec V E0 v u := by
  rcases h with ⟨i, hi, hu, hv⟩
  exact ⟨i, hi, hv, hu⟩

private theorem e0Reach_symm {m N Δ_Q : ℕ} {spec : Goldreich4Spec m N Δ_Q}
    {V : Finset (Fin m)} {E0 : Finset (Fin N)} {u v : Fin m}
    (h : E0Reach spec V E0 u v) : E0Reach spec V E0 v u := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact Relation.ReflTransGen.trans (.single (e0Step_symm hstep)) ih

/-- **Master `E₀`-Path Witness Lemma (`exists_e0_chain_of_reach`):**
Whenever `E0Reach spec V E0 u v` with `u ≠ v`, there exists a nonempty subset `W ⊆ E₀` containing
both `u` and `v` in `spec.nbrs W \ V` with `|(spec.nbrs W) \ V| ≤ 2 * W.card + 1`! -/
private theorem exists_e0_chain_of_reach {m N Δ_Q s_max : ℕ} (spec : Goldreich4Spec m N Δ_Q)
    {D : Finset (Fin m)} {C : Finset (Fin N)} (hClosed : IsClosedSet spec s_max D C)
    (hs2 : 2 ≤ s_max)
    {u v : Fin m} (hReach : E0Reach spec (D ∪ spec.nbrs C) (boundaryPins spec (D ∪ spec.nbrs C) C) u v)
    (hne : u ≠ v) :
    ∃ W : Finset (Fin N), W ⊆ boundaryPins spec (D ∪ spec.nbrs C) C ∧
      1 ≤ W.card ∧
      u ∈ spec.nbrs W \ (D ∪ spec.nbrs C) ∧
      v ∈ spec.nbrs W \ (D ∪ spec.nbrs C) ∧
      (spec.nbrs W \ (D ∪ spec.nbrs C)).card ≤ 2 * W.card + 1 := by
  set V := D ∪ spec.nbrs C
  set E0 := boundaryPins spec V C
  -- Convert `ReflTransGen` into a list of connecting steps of minimum length (hence no duplicate pins!).
  have hpath : ∃ L : List (Fin N),
      L.Nodup ∧ (∀ i ∈ L, i ∈ E0) ∧ L.length ≥ 1 ∧
      u ∈ spec.nbrs L.toFinset \ V ∧ v ∈ spec.nbrs L.toFinset \ V ∧
      (spec.nbrs L.toFinset \ V).card ≤ 2 * L.length + 1 := by
    -- Build inductively along `hReach`: if `L` connects `u` to `w` and pin `i ∈ E0` connects `w` to `z`,
    -- either `i ∈ L` already (no increase!) or `i ∉ L` (`w` is shared, adding ≤ 2 new variables!).
    induction hReach with
    | refl => exact (hne rfl).elim
    | @tail w z hUW hWZ ih =>
      rcases hWZ with ⟨i, hiE0, hwI, hzI⟩
      have hiCard : (spec.vars i \ V).card = 3 := (boundaryPin_vars_outside_card spec hClosed hs2 hiE0).1
      by_cases huw : u = w
      · subst huw
        refine ⟨[i], by simp, by simp [hiE0], by simp, ?_, ?_, ?_⟩
        · simpa [Goldreich4Spec.nbrs] using hwI
        · simpa [Goldreich4Spec.nbrs] using hzI
        · simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Goldreich4Spec.nbrs,
            Finset.singleton_biUnion, List.length_singleton]
          omega
      · obtain ⟨L, hNodup, hLE0, hLen, huL, hwL, hCard⟩ := ih huw
        by_cases hiL : i ∈ L
        · refine ⟨L, hNodup, hLE0, hLen, huL, ?_, hCard⟩
          rcases Finset.mem_sdiff.mp hzI with ⟨hzS, hzV⟩
          exact Finset.mem_sdiff.mpr
            ⟨Finset.mem_biUnion.mpr ⟨i, List.mem_toFinset.mpr hiL, hzS⟩, hzV⟩
        · refine ⟨i :: L, List.nodup_cons.mpr ⟨hiL, hNodup⟩, ?_, by simp, ?_, ?_, ?_⟩
          · intro j hj
            rcases List.mem_cons.mp hj with rfl | hjL
            · exact hiE0
            · exact hLE0 j hjL
          · rcases Finset.mem_sdiff.mp huL with ⟨huN, huV⟩
            rcases Finset.mem_biUnion.mp huN with ⟨j, hjL, huj⟩
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨j, by simp [hjL], huj⟩, huV⟩
          · rcases Finset.mem_sdiff.mp hzI with ⟨hzS, hzV⟩
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨i, by simp, hzS⟩, hzV⟩
          · have hsub : spec.nbrs (i :: L).toFinset \ V ⊆
                (spec.nbrs L.toFinset \ V) ∪ ((spec.vars i \ V).erase w) := by
              intro x hx
              rcases Finset.mem_sdiff.mp hx with ⟨hxN, hxV⟩
              rcases Finset.mem_biUnion.mp hxN with ⟨j, hj, hxj⟩
              rw [List.toFinset_cons, Finset.mem_insert] at hj
              rcases hj with rfl | hjL
              · by_cases hxw : x = w
                · subst hxw; exact Finset.mem_union_left _ hwL
                · exact Finset.mem_union_right _
                    (Finset.mem_erase.mpr ⟨hxw, Finset.mem_sdiff.mpr ⟨hxj, hxV⟩⟩)
              · exact Finset.mem_union_left _
                  (Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨j, hjL, hxj⟩, hxV⟩)
            have herase : ((spec.vars i \ V).erase w).card = 2 := by
              rw [Finset.card_erase_of_mem hwI, hiCard]
            calc (spec.nbrs (i :: L).toFinset \ V).card
                ≤ ((spec.nbrs L.toFinset \ V) ∪ ((spec.vars i \ V).erase w)).card :=
                  Finset.card_le_card hsub
              _ ≤ (spec.nbrs L.toFinset \ V).card + ((spec.vars i \ V).erase w).card :=
                  Finset.card_union_le _ _
              _ ≤ (2 * L.length + 1) + 2 := by rw [herase]; omega
              _ = 2 * (i :: L).length + 1 := by simp; omega
  obtain ⟨L, hNodup, hLE0, hLen, huL, hvL, hCard⟩ := hpath
  refine ⟨L.toFinset, ?_, ?_, huL, hvL, ?_⟩
  · intro i hi; exact hLE0 i (List.mem_toFinset.mp hi)
  · rw [List.toFinset_card_of_nodup hNodup]; exact hLen
  · rw [List.toFinset_card_of_nodup hNodup]; exact hCard

/-- **Zero Self-Annihilations Outside `C ∪ E₀` (`e0Reach_no_self_annihilate`):**
Whenever `|E₀| + 1 ≤ s_max / 2`, NO pin `j ∉ C ∪ E₀` can have `E0Reach (b j) (c j)`! -/
private theorem e0Reach_no_self_annihilate {m N Δ_Q s_max : ℕ} (spec : Goldreich4Spec m N Δ_Q)
    {D : Finset (Fin m)} {C : Finset (Fin N)} (hClosed : IsClosedSet spec s_max D C)
    (hE0le : (boundaryPins spec (D ∪ spec.nbrs C) C).card + 2 ≤ s_max / 2)
    {j : Fin N} (hjNotC : j ∉ C) (hjNotE0 : j ∉ boundaryPins spec (D ∪ spec.nbrs C) C) :
    ¬ E0Reach spec (D ∪ spec.nbrs C) (boundaryPins spec (D ∪ spec.nbrs C) C) (spec.b j) (spec.c j) := by
  set V := D ∪ spec.nbrs C with hVdef
  set E0 := boundaryPins spec V C with hE0def
  have hs2 : 2 ≤ s_max := by omega
  intro hReach
  have hne : spec.b j ≠ spec.c j := (spec.hDistinct j).2.2.2.2.2
  obtain ⟨W, hWsub, hW1, hbW, hcW, hWcard⟩ := exists_e0_chain_of_reach spec hClosed hs2 hReach hne
  rw [← hVdef] at hbW hcW hWcard
  have hjNotW : j ∉ W := fun h => hjNotE0 (hWsub h)
  let W' := insert j W
  have hW'disj : Disjoint W' C := by
    rw [Finset.disjoint_insert_left]
    refine ⟨hjNotC, Finset.disjoint_left.mpr fun i hiW hiC => (Finset.mem_filter.mp (hWsub hiW)).2.1 hiC⟩
  have hW'card : W'.card = W.card + 1 := Finset.card_insert_of_notMem hjNotW
  have hW'le : W'.card ≤ s_max / 2 := by
    have : W.card ≤ E0.card := Finset.card_le_card hWsub
    omega
  have hexp := hClosed.2.2 W' hW'disj (by omega) hW'le
  rw [← hVdef] at hexp
  have hsub : spec.nbrs W' \ V ⊆ (spec.nbrs W \ V) ∪ {spec.a₁ j, spec.a₂ j} := by
    intro v hv
    rcases Finset.mem_sdiff.mp hv with ⟨hvN, hvV⟩
    rcases Finset.mem_biUnion.mp hvN with ⟨i, hi, hvi⟩
    rcases Finset.mem_insert.mp hi with rfl | hiW
    · simp only [Goldreich4Spec.vars, Finset.mem_insert, Finset.mem_singleton] at hvi
      rcases hvi with rfl | rfl | rfl | rfl
      · exact Finset.mem_union_right _ (by simp)
      · exact Finset.mem_union_right _ (by simp)
      · exact Finset.mem_union_left _ hbW
      · exact Finset.mem_union_left _ hcW
    · exact Finset.mem_union_left _
        (Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨i, hiW, hvi⟩, hvV⟩)
  have hnbr : (spec.nbrs W' \ V).card ≤ (spec.nbrs W \ V).card + 2 := by
    calc (spec.nbrs W' \ V).card
        ≤ ((spec.nbrs W \ V) ∪ {spec.a₁ j, spec.a₂ j}).card := Finset.card_le_card hsub
      _ ≤ (spec.nbrs W \ V).card + ({spec.a₁ j, spec.a₂ j} : Finset (Fin m)).card :=
          Finset.card_union_le _ _
      _ ≤ (spec.nbrs W \ V).card + 2 := Nat.add_le_add_left (Finset.card_le_two) _
  omega

/-- **Zero Cross-Collisions Outside `C ∪ E₀` (`e0Reach_no_cross_collision`):**
Whenever `|E₀| + 2 ≤ s_max / 2`, NO two distinct pins `j ≠ k` outside `C ∪ E₀` can have
`{rep (b j), rep (c j)} = {rep (b k), rep (c k)}` under `E0Reach`! -/
private theorem e0Reach_no_cross_collision_clean {m N Δ_Q s_max : ℕ} (spec : Goldreich4Spec m N Δ_Q)
    {D : Finset (Fin m)} {C : Finset (Fin N)} (hClosed : IsClosedSet spec s_max D C)
    (hE0le : (boundaryPins spec (D ∪ spec.nbrs C) C).card + 2 ≤ s_max / 2)
    {j k : Fin N} (hjk : j ≠ k)
    (hjNotC : j ∉ C) (hjNotE0 : j ∉ boundaryPins spec (D ∪ spec.nbrs C) C)
    (hkNotC : k ∉ C) (hkNotE0 : k ∉ boundaryPins spec (D ∪ spec.nbrs C) C)
    (h1 : E0Reach spec (D ∪ spec.nbrs C) (boundaryPins spec (D ∪ spec.nbrs C) C) (spec.b j) (spec.b k))
    (h2 : E0Reach spec (D ∪ spec.nbrs C) (boundaryPins spec (D ∪ spec.nbrs C) C) (spec.c j) (spec.c k)) :
    False := by
  set V := D ∪ spec.nbrs C with hVdef
  set E0 := boundaryPins spec V C with hE0def
  have hs2 : 2 ≤ s_max := by omega
  have hnotBothEq : ¬ (spec.b j = spec.b k ∧ spec.c j = spec.c k) := by
    rintro ⟨hb, hc⟩
    exact spec.hQuadDistinct j k hjk (by rw [hb, hc])
  by_cases hbeq : spec.b j = spec.b k
  · have hcne : spec.c j ≠ spec.c k := fun hc => hnotBothEq ⟨hbeq, hc⟩
    obtain ⟨W, hWsub, hW1, hcjW, hckW, hWcard⟩ := exists_e0_chain_of_reach spec hClosed hs2 h2 hcne
    rw [← hVdef] at hcjW hckW hWcard
    have hjNotW : j ∉ W := fun h => hjNotE0 (hWsub h)
    have hkNotW : k ∉ W := fun h => hkNotE0 (hWsub h)
    let W' := insert j (insert k W)
    have hW'card : W'.card = W.card + 2 := by
      rw [Finset.card_insert_of_notMem (by simp [hjk, hjNotW]), Finset.card_insert_of_notMem hkNotW]
    have hW'disj : Disjoint W' C := by
      rw [Finset.disjoint_insert_left, Finset.disjoint_insert_left]
      exact ⟨hjNotC, hkNotC, Finset.disjoint_left.mpr fun i hiW hiC => (Finset.mem_filter.mp (hWsub hiW)).2.1 hiC⟩
    have hW'le : W'.card ≤ s_max / 2 := by
      have : W.card ≤ E0.card := Finset.card_le_card hWsub
      omega
    have hexp := hClosed.2.2 W' hW'disj (by omega) hW'le
    rw [← hVdef] at hexp
    let extra : Finset (Fin m) := {spec.b j, spec.a₁ j, spec.a₂ j, spec.a₁ k, spec.a₂ k}
    have hextra_le : extra.card ≤ 5 := by
      have h1 := Finset.card_insert_le (spec.b j) ({spec.a₁ j, spec.a₂ j, spec.a₁ k, spec.a₂ k} : Finset (Fin m))
      have h2 := Finset.card_insert_le (spec.a₁ j) ({spec.a₂ j, spec.a₁ k, spec.a₂ k} : Finset (Fin m))
      have h3 := Finset.card_insert_le (spec.a₂ j) ({spec.a₁ k, spec.a₂ k} : Finset (Fin m))
      have h4 := Finset.card_le_two (a := spec.a₁ k) (b := spec.a₂ k)
      change (insert (spec.b j) ({spec.a₁ j, spec.a₂ j, spec.a₁ k, spec.a₂ k} : Finset (Fin m))).card ≤ 5
      omega
    have hsub : spec.nbrs W' \ V ⊆ (spec.nbrs W \ V) ∪ extra := by
      intro v hv
      rcases Finset.mem_sdiff.mp hv with ⟨hvN, hvV⟩
      rcases Finset.mem_biUnion.mp hvN with ⟨i, hi, hvi⟩
      simp only [W', Finset.mem_insert] at hi
      rcases hi with rfl | rfl | hiW
      · simp only [Goldreich4Spec.vars, Finset.mem_insert, Finset.mem_singleton] at hvi
        rcases hvi with rfl | rfl | rfl | rfl
        · exact Finset.mem_union_right _ (by simp [extra])
        · exact Finset.mem_union_right _ (by simp [extra])
        · exact Finset.mem_union_right _ (by simp [extra])
        · exact Finset.mem_union_left _ hcjW
      · simp only [Goldreich4Spec.vars, Finset.mem_insert, Finset.mem_singleton] at hvi
        rcases hvi with rfl | rfl | rfl | rfl
        · exact Finset.mem_union_right _ (by simp [extra])
        · exact Finset.mem_union_right _ (by simp [extra])
        · rw [← hbeq]; exact Finset.mem_union_right _ (by simp [extra])
        · exact Finset.mem_union_left _ hckW
      · exact Finset.mem_union_left _
          (Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨i, hiW, hvi⟩, hvV⟩)
    have hnbr : (spec.nbrs W' \ V).card ≤ (spec.nbrs W \ V).card + 5 :=
      (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hextra_le _))
    omega
  · by_cases hceq : spec.c j = spec.c k
    · obtain ⟨W, hWsub, hW1, hbjW, hbkW, hWcard⟩ := exists_e0_chain_of_reach spec hClosed hs2 h1 hbeq
      rw [← hVdef] at hbjW hbkW hWcard
      have hjNotW : j ∉ W := fun h => hjNotE0 (hWsub h)
      have hkNotW : k ∉ W := fun h => hkNotE0 (hWsub h)
      let W' := insert j (insert k W)
      have hW'card : W'.card = W.card + 2 := by
        rw [Finset.card_insert_of_notMem (by simp [hjk, hjNotW]), Finset.card_insert_of_notMem hkNotW]
      have hW'disj : Disjoint W' C := by
        rw [Finset.disjoint_insert_left, Finset.disjoint_insert_left]
        exact ⟨hjNotC, hkNotC, Finset.disjoint_left.mpr fun i hiW hiC => (Finset.mem_filter.mp (hWsub hiW)).2.1 hiC⟩
      have hW'le : W'.card ≤ s_max / 2 := by
        have : W.card ≤ E0.card := Finset.card_le_card hWsub
        omega
      have hexp := hClosed.2.2 W' hW'disj (by omega) hW'le
      rw [← hVdef] at hexp
      let extra : Finset (Fin m) := {spec.c j, spec.a₁ j, spec.a₂ j, spec.a₁ k, spec.a₂ k}
      have hextra_le : extra.card ≤ 5 := by
        have h1 := Finset.card_insert_le (spec.c j) ({spec.a₁ j, spec.a₂ j, spec.a₁ k, spec.a₂ k} : Finset (Fin m))
        have h2 := Finset.card_insert_le (spec.a₁ j) ({spec.a₂ j, spec.a₁ k, spec.a₂ k} : Finset (Fin m))
        have h3 := Finset.card_insert_le (spec.a₂ j) ({spec.a₁ k, spec.a₂ k} : Finset (Fin m))
        have h4 := Finset.card_le_two (a := spec.a₁ k) (b := spec.a₂ k)
        change (insert (spec.c j) ({spec.a₁ j, spec.a₂ j, spec.a₁ k, spec.a₂ k} : Finset (Fin m))).card ≤ 5
        omega
      have hsub : spec.nbrs W' \ V ⊆ (spec.nbrs W \ V) ∪ extra := by
        intro v hv
        rcases Finset.mem_sdiff.mp hv with ⟨hvN, hvV⟩
        rcases Finset.mem_biUnion.mp hvN with ⟨i, hi, hvi⟩
        simp only [W', Finset.mem_insert] at hi
        rcases hi with rfl | rfl | hiW
        · simp only [Goldreich4Spec.vars, Finset.mem_insert, Finset.mem_singleton] at hvi
          rcases hvi with rfl | rfl | rfl | rfl
          · exact Finset.mem_union_right _ (by simp [extra])
          · exact Finset.mem_union_right _ (by simp [extra])
          · exact Finset.mem_union_left _ hbjW
          · exact Finset.mem_union_right _ (by simp [extra])
        · simp only [Goldreich4Spec.vars, Finset.mem_insert, Finset.mem_singleton] at hvi
          rcases hvi with rfl | rfl | rfl | rfl
          · exact Finset.mem_union_right _ (by simp [extra])
          · exact Finset.mem_union_right _ (by simp [extra])
          · exact Finset.mem_union_left _ hbkW
          · rw [← hceq]; exact Finset.mem_union_right _ (by simp [extra])
        · exact Finset.mem_union_left _
            (Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨i, hiW, hvi⟩, hvV⟩)
      have hnbr : (spec.nbrs W' \ V).card ≤ (spec.nbrs W \ V).card + 5 :=
        (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hextra_le _))
      omega
    · -- Both `b j ≠ b k` and `c j ≠ c k`: use submodularity of `X ↦ |spec.nbrs X \ V|` on `W₁, W₂`!
      obtain ⟨W₁, hW₁sub, hW₁1, hbjW₁, hbkW₁, hW₁card⟩ := exists_e0_chain_of_reach spec hClosed hs2 h1 hbeq
      obtain ⟨W₂, hW₂sub, hW₂1, hcjW₂, hckW₂, hW₂card⟩ := exists_e0_chain_of_reach spec hClosed hs2 h2 hceq
      rw [← hVdef] at hbjW₁ hbkW₁ hW₁card hcjW₂ hckW₂ hW₂card
      let W := W₁ ∪ W₂
      have hWsub : W ⊆ E0 := Finset.union_subset hW₁sub hW₂sub
      have hjNotW : j ∉ W := fun h => hjNotE0 (hWsub h)
      have hkNotW : k ∉ W := fun h => hkNotE0 (hWsub h)
      let W' := insert j (insert k W)
      have hW'card : W'.card = W.card + 2 := by
        rw [Finset.card_insert_of_notMem (by simp [hjk, hjNotW]), Finset.card_insert_of_notMem hkNotW]
      have hW'disj : Disjoint W' C := by
        rw [Finset.disjoint_insert_left, Finset.disjoint_insert_left]
        exact ⟨hjNotC, hkNotC, Finset.disjoint_left.mpr fun i hiW hiC => (Finset.mem_filter.mp (hWsub hiW)).2.1 hiC⟩
      have hW'le : W'.card ≤ s_max / 2 := by
        have : W.card ≤ E0.card := Finset.card_le_card hWsub
        omega
      have hexp := hClosed.2.2 W' hW'disj (by omega) hW'le
      rw [← hVdef] at hexp
      -- Submodularity: `|N(W₁ ∪ W₂) \ V| + |N(W₁ ∩ W₂) \ V| ≤ |N(W₁) \ V| + |N(W₂) \ V|`.
      have hsubmod :
          (spec.nbrs W \ V).card + (spec.nbrs (W₁ ∩ W₂) \ V).card ≤
            (spec.nbrs W₁ \ V).card + (spec.nbrs W₂ \ V).card := by
        have hunion_eq : spec.nbrs W \ V = (spec.nbrs W₁ \ V) ∪ (spec.nbrs W₂ \ V) := by
          have hbi : spec.nbrs W = spec.nbrs W₁ ∪ spec.nbrs W₂ := Finset.union_biUnion
          rw [hbi]; ext v; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
        have hinter_sub : spec.nbrs (W₁ ∩ W₂) \ V ⊆ (spec.nbrs W₁ \ V) ∩ (spec.nbrs W₂ \ V) := by
          intro v hv
          rcases Finset.mem_sdiff.mp hv with ⟨hvN, hvV⟩
          rcases Finset.mem_biUnion.mp hvN with ⟨i, hi, hvi⟩
          rcases Finset.mem_inter.mp hi with ⟨hi1, hi2⟩
          exact Finset.mem_inter.mpr
            ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨i, hi1, hvi⟩, hvV⟩,
             Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨i, hi2, hvi⟩, hvV⟩⟩
        have hadd := Finset.card_union_add_card_inter (spec.nbrs W₁ \ V) (spec.nbrs W₂ \ V)
        have hle := Finset.card_le_card hinter_sub
        rw [hunion_eq]
        omega
      have hinter_exp : 11 * (W₁ ∩ W₂).card ≤ 4 * (spec.nbrs (W₁ ∩ W₂) \ V).card := by
        by_cases hemp : (W₁ ∩ W₂).card = 0
        · omega
        · have hdisjI : Disjoint (W₁ ∩ W₂) C :=
            Finset.disjoint_left.mpr fun i hi hiC =>
              (Finset.mem_filter.mp (hW₁sub (Finset.mem_inter.mp hi).1)).2.1 hiC
          have hleI : (W₁ ∩ W₂).card ≤ s_max / 2 := by
            have : (W₁ ∩ W₂).card ≤ E0.card :=
              Finset.card_le_card (Finset.inter_subset_left.trans hW₁sub)
            omega
          exact le_of_lt (hClosed.2.2 (W₁ ∩ W₂) hdisjI (by omega) hleI)
      have hcardW : W.card + (W₁ ∩ W₂).card = W₁.card + W₂.card :=
        Finset.card_union_add_card_inter W₁ W₂
      let extra : Finset (Fin m) := {spec.a₁ j, spec.a₂ j, spec.a₁ k, spec.a₂ k}
      have hextra_le : extra.card ≤ 4 := by
        have h1 := Finset.card_insert_le (spec.a₁ j) ({spec.a₂ j, spec.a₁ k, spec.a₂ k} : Finset (Fin m))
        have h2 := Finset.card_insert_le (spec.a₂ j) ({spec.a₁ k, spec.a₂ k} : Finset (Fin m))
        have h3 := Finset.card_le_two (a := spec.a₁ k) (b := spec.a₂ k)
        change (insert (spec.a₁ j) ({spec.a₂ j, spec.a₁ k, spec.a₂ k} : Finset (Fin m))).card ≤ 4
        omega
      have hsub : spec.nbrs W' \ V ⊆ (spec.nbrs W \ V) ∪ extra := by
        intro v hv
        rcases Finset.mem_sdiff.mp hv with ⟨hvN, hvV⟩
        rcases Finset.mem_biUnion.mp hvN with ⟨i, hi, hvi⟩
        simp only [W', Finset.mem_insert] at hi
        rcases hi with rfl | rfl | hiW
        · simp only [Goldreich4Spec.vars, Finset.mem_insert, Finset.mem_singleton] at hvi
          rcases hvi with rfl | rfl | rfl | rfl
          · exact Finset.mem_union_right _ (by simp [extra])
          · exact Finset.mem_union_right _ (by simp [extra])
          · exact Finset.mem_union_left _ (by
              rcases Finset.mem_sdiff.mp hbjW₁ with ⟨hbN, hbV⟩
              rcases Finset.mem_biUnion.mp hbN with ⟨r, hr, hbr⟩
              exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨r, Finset.mem_union_left _ hr, hbr⟩, hbV⟩)
          · exact Finset.mem_union_left _ (by
              rcases Finset.mem_sdiff.mp hcjW₂ with ⟨hcN, hcV⟩
              rcases Finset.mem_biUnion.mp hcN with ⟨r, hr, hcr⟩
              exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨r, Finset.mem_union_right _ hr, hcr⟩, hcV⟩)
        · simp only [Goldreich4Spec.vars, Finset.mem_insert, Finset.mem_singleton] at hvi
          rcases hvi with rfl | rfl | rfl | rfl
          · exact Finset.mem_union_right _ (by simp [extra])
          · exact Finset.mem_union_right _ (by simp [extra])
          · exact Finset.mem_union_left _ (by
              rcases Finset.mem_sdiff.mp hbkW₁ with ⟨hbN, hbV⟩
              rcases Finset.mem_biUnion.mp hbN with ⟨r, hr, hbr⟩
              exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨r, Finset.mem_union_left _ hr, hbr⟩, hbV⟩)
          · exact Finset.mem_union_left _ (by
              rcases Finset.mem_sdiff.mp hckW₂ with ⟨hcN, hcV⟩
              rcases Finset.mem_biUnion.mp hcN with ⟨r, hr, hcr⟩
              exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨r, Finset.mem_union_right _ hr, hcr⟩, hcV⟩)
        · exact Finset.mem_union_left _
            (Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨i, hiW, hvi⟩, hvV⟩)
      have hnbr : (spec.nbrs W' \ V).card ≤ (spec.nbrs W \ V).card + 4 :=
        (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hextra_le _))
      have hWge2 : 1 ≤ W.card := by
        have : W₁.card ≤ W.card := Finset.card_le_card Finset.subset_union_left
        omega
      omega

/-- Swapped-endpoint corollary of `e0Reach_no_cross_collision_clean` (`b j ↔ c k` and `c j ↔ b k`). -/
private theorem e0Reach_no_cross_collision_swap {m N Δ_Q s_max : ℕ} (spec : Goldreich4Spec m N Δ_Q)
    {D : Finset (Fin m)} {C : Finset (Fin N)} (hClosed : IsClosedSet spec s_max D C)
    (hE0le : (boundaryPins spec (D ∪ spec.nbrs C) C).card + 2 ≤ s_max / 2)
    {j k : Fin N} (hjk : j ≠ k)
    (hjNotC : j ∉ C) (hjNotE0 : j ∉ boundaryPins spec (D ∪ spec.nbrs C) C)
    (hkNotC : k ∉ C) (hkNotE0 : k ∉ boundaryPins spec (D ∪ spec.nbrs C) C)
    (h1 : E0Reach spec (D ∪ spec.nbrs C) (boundaryPins spec (D ∪ spec.nbrs C) C) (spec.b j) (spec.c k))
    (h2 : E0Reach spec (D ∪ spec.nbrs C) (boundaryPins spec (D ∪ spec.nbrs C) C) (spec.c j) (spec.b k)) :
    False := by
  -- Swap `b k` and `c k` into a twin `Goldreich4Spec` on which `spec.vars` and `boundaryPins` are identical!
  let spec' : Goldreich4Spec m N Δ_Q :=
    { constBit := spec.constBit
      a₁ := spec.a₁
      a₂ := spec.a₂
      b := fun i => if i = k then spec.c k else spec.b i
      c := fun i => if i = k then spec.b k else spec.c i
      hDistinct := fun i => by
        have hd := spec.hDistinct i
        by_cases hik : i = k
        · subst hik; simp [hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2.symm]
        · simp [hik, hd]
      hQuadDistinct := fun i₁ i₂ hne => by
        have hpair : ∀ i : Fin N,
            ({if i = k then spec.c k else spec.b i, if i = k then spec.b k else spec.c i} : Finset (Fin m)) =
            {spec.b i, spec.c i} := by
          intro i; by_cases hik : i = k
          · subst hik; simp [Finset.pair_comm]
          · simp [hik]
        rw [hpair i₁, hpair i₂]
        exact spec.hQuadDistinct i₁ i₂ hne
      hQuadDeg := fun v => by
        have hEq : (Finset.univ.filter fun i : Fin N =>
            (if i = k then spec.c k else spec.b i) = v ∨ (if i = k then spec.b k else spec.c i) = v) =
            Finset.univ.filter fun i : Fin N => spec.b i = v ∨ spec.c i = v := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hik : i = k
          · subst hik; simp [or_comm]
          · simp [hik]
        rw [hEq]; exact spec.hQuadDeg v }
  have hvars : ∀ i, spec'.vars i = spec.vars i := by
    intro i; unfold Goldreich4Spec.vars; dsimp [spec']
    by_cases hik : i = k
    · subst hik; ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    · simp [hik]
  have hnbrs : ∀ U, spec'.nbrs U = spec.nbrs U := fun U => by
    unfold Goldreich4Spec.nbrs; exact Finset.biUnion_congr rfl fun i _ => hvars i
  have hClosed' : IsClosedSet spec' s_max D C := by
    refine ⟨hClosed.1, ?_, fun W hdisj h1 hle => ?_⟩
    · rw [hnbrs]; exact hClosed.2.1
    · rw [hnbrs, hnbrs]; exact hClosed.2.2 W hdisj h1 hle
  have hbp : boundaryPins spec' (D ∪ spec'.nbrs C) C = boundaryPins spec (D ∪ spec.nbrs C) C := by
    rw [hnbrs]; ext i
    simp only [boundaryPins, Finset.mem_filter, Finset.mem_univ, true_and, spec']
    by_cases hik : i = k
    · subst hik; simp [or_comm]
    · simp [hik]
  have hreach_eq : ∀ u v,
      E0Reach spec (D ∪ spec.nbrs C) (boundaryPins spec (D ∪ spec.nbrs C) C) u v →
      E0Reach spec' (D ∪ spec'.nbrs C) (boundaryPins spec' (D ∪ spec'.nbrs C) C) u v := by
    intro u v hr
    induction hr with
    | refl => exact .refl
    | tail _ hstep ih =>
      rcases hstep with ⟨i, hi, hu, hv⟩
      refine Relation.ReflTransGen.tail ih ⟨i, ?_, ?_, ?_⟩
      · rwa [hbp]
      · rwa [hvars, hnbrs]
      · rwa [hvars, hnbrs]
  have h1' : E0Reach spec' (D ∪ spec'.nbrs C) (boundaryPins spec' (D ∪ spec'.nbrs C) C)
      (spec'.b j) (spec'.b k) := by
    dsimp [spec']; simp only [hjk, ↓reduceIte]; exact hreach_eq _ _ h1
  have h2' : E0Reach spec' (D ∪ spec'.nbrs C) (boundaryPins spec' (D ∪ spec'.nbrs C) C)
      (spec'.c j) (spec'.c k) := by
    dsimp [spec']; simp only [hjk, ↓reduceIte]; exact hreach_eq _ _ h2
  exact e0Reach_no_cross_collision_clean spec' hClosed' (by rw [hbp]; exact hE0le)
    hjk hjNotC (by rw [hbp]; exact hjNotE0) hkNotC (by rw [hbp]; exact hkNotE0) h1' h2'

/-- **Exact Component Stability Under Closure Upgrade (`e0Reach_upgrade`):**
Whenever `C ⊆ C'`, `V ⊆ V'`, and `C'` is `D'`-closed, EVERY `E₀`-connected pair `u, v ∈ Vᶜ`
either moves into `V'` TOGETHER (`u ∈ V' ∧ v ∈ V'`) or stays outside `V'` TOGETHER with
`E0Reach spec V' E0' u v`! -/
private theorem e0Reach_upgrade {m N Δ_Q s_max : ℕ} (spec : Goldreich4Spec m N Δ_Q)
    {D D' : Finset (Fin m)} {C C' : Finset (Fin N)}
    (hClosed' : IsClosedSet spec s_max D' C') (hs2 : 2 ≤ s_max)
    (hDsub : D ⊆ D') (hCsub : C ⊆ C')
    {u v : Fin m}
    (hReach : E0Reach spec (D ∪ spec.nbrs C) (boundaryPins spec (D ∪ spec.nbrs C) C) u v) :
    let V' := D' ∪ spec.nbrs C'
    (u ∈ V' ↔ v ∈ V') ∧
    (u ∉ V' → E0Reach spec V' (boundaryPins spec V' C') u v) := by
  set V := D ∪ spec.nbrs C
  set V' := D' ∪ spec.nbrs C'
  have hVsub : V ⊆ V' :=
    Finset.union_subset_union hDsub (Finset.biUnion_subset_biUnion_of_subset_left _ hCsub)
  have hstep : ∀ a b, E0Step spec V (boundaryPins spec V C) a b →
      (a ∈ V' ↔ b ∈ V') ∧ (a ∉ V' → E0Step spec V' (boundaryPins spec V' C') a b) := by
    intro a b ⟨i, hiE0, haI, hbI⟩
    rcases Finset.mem_sdiff.mp haI with ⟨haS, haV⟩
    rcases Finset.mem_sdiff.mp hbI with ⟨hbS, hbV⟩
    by_cases hiC' : i ∈ C'
    · have haV' : a ∈ V' := Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hiC', haS⟩)
      have hbV' : b ∈ V' := Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hiC', hbS⟩)
      exact ⟨⟨fun _ => hbV', fun _ => haV'⟩, fun h => (h haV').elim⟩
    · have hiE0' : i ∈ boundaryPins spec V' C' := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiC', ?_⟩
        rcases (Finset.mem_filter.mp hiE0).2.2 with hb | hc
        · exact Or.inl (hVsub hb)
        · exact Or.inr (hVsub hc)
      -- Since `|spec.vars i \ V'| = 3` and `spec.vars i \ V' ⊆ spec.vars i \ V` (which has card ≤ 3!),
      -- `spec.vars i \ V' = spec.vars i \ V`!
      have hcard3' : (spec.vars i \ V').card = 3 :=
        (boundaryPin_vars_outside_card spec hClosed' hs2 hiE0').1
      have hsubDiff : spec.vars i \ V' ⊆ spec.vars i \ V :=
        Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hVsub
      have hle3 : (spec.vars i \ V).card ≤ 3 := by
        obtain ⟨v₀, hv₀V, hv₀S⟩ : ∃ v₀ ∈ V, v₀ ∈ spec.vars i := by
          rcases (Finset.mem_filter.mp hiE0).2.2 with hb | hc
          · exact ⟨spec.b i, hb, by simp [Goldreich4Spec.vars]⟩
          · exact ⟨spec.c i, hc, by simp [Goldreich4Spec.vars]⟩
        have hsub : spec.vars i \ V ⊆ (spec.vars i).erase v₀ := fun x hx =>
          Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hx).2 (h ▸ hv₀V),
            (Finset.mem_sdiff.mp hx).1⟩
        calc (spec.vars i \ V).card ≤ ((spec.vars i).erase v₀).card := Finset.card_le_card hsub
          _ = 3 := by rw [Finset.card_erase_of_mem hv₀S, spec.card_vars i]
      have hEqDiff : spec.vars i \ V' = spec.vars i \ V :=
        Finset.eq_of_subset_of_card_le hsubDiff (by omega)
      have haNotV' : a ∉ V' := by
        have : a ∈ spec.vars i \ V' := by rw [hEqDiff]; exact Finset.mem_sdiff.mpr ⟨haS, haV⟩
        exact (Finset.mem_sdiff.mp this).2
      have hbNotV' : b ∉ V' := by
        have : b ∈ spec.vars i \ V' := by rw [hEqDiff]; exact Finset.mem_sdiff.mpr ⟨hbS, hbV⟩
        exact (Finset.mem_sdiff.mp this).2
      exact ⟨⟨fun h => (haNotV' h).elim, fun h => (hbNotV' h).elim⟩,
        fun _ => ⟨i, hiE0', Finset.mem_sdiff.mpr ⟨haS, haNotV'⟩, Finset.mem_sdiff.mpr ⟨hbS, hbNotV'⟩⟩⟩
  induction hReach with
  | refl => exact ⟨Iff.rfl, fun _ => .refl⟩
  | tail _ hst ih =>
    have hs := hstep _ _ hst
    exact ⟨ih.1.trans hs.1, fun hu =>
      Relation.ReflTransGen.tail (ih.2 hu) (hs.2 (fun hw => hu (ih.1.mpr hw)))⟩

/-- **Delayer State Invariant (`DelayerState spec s_max d_max y G_cur D`)** for the
Pudlák–Impagliazzo Prover–Delayer game on `TwoXorCollapseTree` (and `SplitBranchTree`). -/
private structure DelayerState {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q)
    (s_max d_max : ℕ) (y : Fin N → ZMod 2) (G_cur : QuadPrinter m N) (D : Finset (Fin m)) where
  C : Finset (Fin N)
  hClosed : IsClosedSet spec s_max D C
  hDle : D.card ≤ d_max
  rep : Fin m → Fin m
  alive : Fin N → Prop
  holds : (Fin m → ZMod 2) → Prop
  σ : Fin m → ZMod 2
  hRepIn : ∀ u ∈ D ∪ spec.nbrs C, rep u ∈ D ∪ spec.nbrs C
  hRepOut : ∀ u ∉ D ∪ spec.nbrs C,
    rep u ∉ D ∪ spec.nbrs C ∧
    E0Reach spec (D ∪ spec.nbrs C) (boundaryPins spec (D ∪ spec.nbrs C) C) u (rep u)
  hAliveOut : ∀ j : Fin N, j ∉ C → j ∉ boundaryPins spec (D ∪ spec.nbrs C) C → alive j
  hQuadTrack : ∀ j : Fin N,
    (alive j → rep (spec.b j) ≠ rep (spec.c j) ∧
      ∀ a c : Fin m, a < c →
        G_cur.quad j a c =
          if (a = rep (spec.b j) ∧ c = rep (spec.c j)) ∨
             (a = rep (spec.c j) ∧ c = rep (spec.b j)) then 1 else 0) ∧
    (¬ alive j → ∀ a c : Fin m, a < c → G_cur.quad j a c = 0)
  hLinTrack : ∀ (j : Fin N) (a : Fin m), G_cur.lin j a ≠ 0 →
    (a ∈ D ∪ spec.nbrs C ∧
      ((j ∈ C ∨ j ∈ boundaryPins spec (D ∪ spec.nbrs C) C ∨
        spec.a₁ j ∈ D ∪ spec.nbrs C ∨ spec.a₂ j ∈ D ∪ spec.nbrs C) ∧
       (j ∈ boundaryPins spec (D ∪ spec.nbrs C) C →
         alive j ∧ (a = rep (spec.b j) ∨ a = rep (spec.c j))))) ∨
    (a ∉ D ∪ spec.nbrs C ∧
      ∃ u ∈ spec.vars j, u ∉ D ∪ spec.nbrs C ∧
        E0Reach spec (D ∪ spec.nbrs C) (boundaryPins spec (D ∪ spec.nbrs C) C) u a ∧
        (alive j → u = spec.a₁ j ∨ u = spec.a₂ j ∨ a = rep (spec.b j) ∨ a = rep (spec.c j)))
  hEval : ∀ x : Fin m → ZMod 2, holds x → G_cur.eval x = spec.toPrinter.eval x
  hEntails : ∀ x : Fin m → ZMod 2,
    (∀ v ∈ D ∪ spec.nbrs C, x v = σ v) →
    (∀ i ∈ C ∪ boundaryPins spec (D ∪ spec.nbrs C) C, spec.toPrinter.eval x i = y i) →
    holds x
  hSatC : ∀ i ∈ C, spec.toPrinter.eval σ i = y i

/-- Helper: every surviving pin `j ∉ C ∪ E₀` has a UNIQUE surviving quadratic monomial
`{rep (b j), rep (c j)} ⊆ Vᶜ` untouched by every other pin `k ≠ j`! -/
private theorem delayerState_unique_quad_outside {m N Δ_Q s_max d_max : ℕ}
    (spec : Goldreich4Spec m N Δ_Q) (hExp : IsGoldreich4BoundaryExpander spec s_max)
    (_hd : 16 * d_max ≤ s_max) (hdQ : 23 * Δ_Q * d_max + 2 ≤ s_max / 2)
    {y : Fin N → ZMod 2} {G_cur : QuadPrinter m N} {D : Finset (Fin m)}
    (st : DelayerState spec s_max d_max y G_cur D)
    {j : Fin N} (hjC : j ∉ st.C) (hjE0 : j ∉ boundaryPins spec (D ∪ spec.nbrs st.C) st.C) :
    let u := st.rep (spec.b j)
    let w := st.rep (spec.c j)
    u ≠ w ∧
    (∀ k : Fin N, (if u < w then G_cur.quad k u w else G_cur.quad k w u) = if k = j then 1 else 0) := by
  set V := D ∪ spec.nbrs st.C with hVdef
  set E0 := boundaryPins spec V st.C with hE0def
  have hfoot := closedSet_footprint_le spec hExp st.hClosed
  rw [← hVdef] at hfoot
  have hE0le : E0.card + 2 ≤ s_max / 2 := by
    have h1 : E0.card ≤ Δ_Q * V.card := card_boundaryPins_le spec V st.C
    have h2 : D.card ≤ d_max := st.hDle
    have h3 : Δ_Q * V.card ≤ Δ_Q * (23 * d_max) := Nat.mul_le_mul_left Δ_Q (by omega)
    have h4 : Δ_Q * (23 * d_max) = 23 * Δ_Q * d_max := by ring
    omega
  have hjAlive : st.alive j := st.hAliveOut j hjC hjE0
  have hne : st.rep (spec.b j) ≠ st.rep (spec.c j) := ((st.hQuadTrack j).1 hjAlive).1
  refine ⟨hne, fun k => ?_⟩
  have hbjNotV : spec.b j ∉ V := fun hb => hjE0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjC, Or.inl hb⟩)
  have hcjNotV : spec.c j ∉ V := fun hc => hjE0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjC, Or.inr hc⟩)
  have huNotV : st.rep (spec.b j) ∉ V := (st.hRepOut _ hbjNotV).1
  have hwNotV : st.rep (spec.c j) ∉ V := (st.hRepOut _ hcjNotV).1
  have huReach : E0Reach spec V E0 (spec.b j) (st.rep (spec.b j)) := (st.hRepOut _ hbjNotV).2
  have hwReach : E0Reach spec V E0 (spec.c j) (st.rep (spec.c j)) := (st.hRepOut _ hcjNotV).2
  by_cases hkj : k = j
  · subst hkj
    by_cases hlt : st.rep (spec.b k) < st.rep (spec.c k)
    · simp only [hlt, ↓reduceIte, ((st.hQuadTrack k).1 hjAlive).2 _ _ hlt, and_self, true_or]
    · have hgt : st.rep (spec.c k) < st.rep (spec.b k) := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
      simp only [hlt, ↓reduceIte, ((st.hQuadTrack k).1 hjAlive).2 _ _ hgt, and_self, or_true]
  · simp only [hkj, ↓reduceIte]
    by_cases hkAlive : st.alive k
    · -- Show `{rep (b k), rep (c k)} ≠ {rep (b j), rep (c j)}`.
      have hpairNe : ¬ ((st.rep (spec.b j) = st.rep (spec.b k) ∧ st.rep (spec.c j) = st.rep (spec.c k)) ∨
          (st.rep (spec.b j) = st.rep (spec.c k) ∧ st.rep (spec.c j) = st.rep (spec.b k))) := by
        -- First check `k` cannot be in `C` or `E0` (since both `u, w ∉ V` while any `k ∈ C ∪ E0` has a `V`-endpoint!).
        by_cases hkIn : k ∈ st.C ∨ k ∈ E0
        · have hbcV : spec.b k ∈ V ∨ spec.c k ∈ V := by
            rcases hkIn with hkC | hkE0
            · exact Or.inl (Finset.mem_union_right _
                (Finset.mem_biUnion.mpr ⟨k, hkC, by simp [Goldreich4Spec.vars]⟩))
            · exact (Finset.mem_filter.mp hkE0).2.2
          rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · rcases hbcV with hbV | hcV
            · exact huNotV (h1 ▸ st.hRepIn _ hbV)
            · exact hwNotV (h2 ▸ st.hRepIn _ hcV)
          · rcases hbcV with hbV | hcV
            · exact hwNotV (h2 ▸ st.hRepIn _ hbV)
            · exact huNotV (h1 ▸ st.hRepIn _ hcV)
        · push Not at hkIn
          have hbkNotV : spec.b k ∉ V := fun hb => hkIn.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkIn.1, Or.inl hb⟩)
          have hckNotV : spec.c k ∉ V := fun hc => hkIn.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkIn.1, Or.inr hc⟩)
          rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · have hr1 : E0Reach spec V E0 (spec.b j) (spec.b k) :=
              Relation.ReflTransGen.trans huReach (h1 ▸ e0Reach_symm (st.hRepOut _ hbkNotV).2)
            have hr2 : E0Reach spec V E0 (spec.c j) (spec.c k) :=
              Relation.ReflTransGen.trans hwReach (h2 ▸ e0Reach_symm (st.hRepOut _ hckNotV).2)
            exact e0Reach_no_cross_collision_clean spec st.hClosed hE0le (Ne.symm hkj)
              hjC hjE0 hkIn.1 hkIn.2 hr1 hr2
          · have hr1 : E0Reach spec V E0 (spec.b j) (spec.c k) :=
              Relation.ReflTransGen.trans huReach (h1 ▸ e0Reach_symm (st.hRepOut _ hckNotV).2)
            have hr2 : E0Reach spec V E0 (spec.c j) (spec.b k) :=
              Relation.ReflTransGen.trans hwReach (h2 ▸ e0Reach_symm (st.hRepOut _ hbkNotV).2)
            exact e0Reach_no_cross_collision_swap spec st.hClosed hE0le (Ne.symm hkj)
              hjC hjE0 hkIn.1 hkIn.2 hr1 hr2
      by_cases hlt : st.rep (spec.b j) < st.rep (spec.c j)
      · simp only [hlt, ↓reduceIte, ((st.hQuadTrack k).1 hkAlive).2 _ _ hlt]
        simp [hpairNe]
      · have hgt : st.rep (spec.c j) < st.rep (spec.b j) := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
        simp only [hlt, ↓reduceIte, ((st.hQuadTrack k).1 hkAlive).2 _ _ hgt]
        have hpairNe' : ¬ ((st.rep (spec.c j) = st.rep (spec.b k) ∧ st.rep (spec.b j) = st.rep (spec.c k)) ∨
            (st.rep (spec.c j) = st.rep (spec.c k) ∧ st.rep (spec.b j) = st.rep (spec.b k))) := by
          tauto
        simp [hpairNe']
    · by_cases hlt : st.rep (spec.b j) < st.rep (spec.c j)
      · simp only [hlt, ↓reduceIte]
        exact (st.hQuadTrack k).2 hkAlive _ _ hlt
      · have hgt : st.rep (spec.c j) < st.rep (spec.b j) := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
        simp only [hlt, ↓reduceIte]
        exact (st.hQuadTrack k).2 hkAlive _ _ hgt

/-- **Leaf Immunity of `DelayerState`:** NO `BeamNullCert G_cur y` can exist while `DelayerState` holds! -/
private theorem delayerState_no_beamNull {m N Δ_Q s_max d_max : ℕ}
    (spec : Goldreich4Spec m N Δ_Q) (hExp : IsGoldreich4BoundaryExpander spec s_max)
    (hd : 16 * d_max ≤ s_max) (hdQ : 23 * Δ_Q * d_max + 2 ≤ s_max / 2)
    {y : Fin N → ZMod 2} {G_cur : QuadPrinter m N} {D : Finset (Fin m)}
    (st : DelayerState spec s_max d_max y G_cur D)
    (cert : BeamNullCert G_cur y) : False := by
  set V := D ∪ spec.nbrs st.C with hVdef
  set E0 := boundaryPins spec V st.C with hE0def
  have hfoot := closedSet_footprint_le spec hExp st.hClosed
  rw [← hVdef] at hfoot
  have hE0le : E0.card ≤ s_max / 2 := by
    have h1 : E0.card ≤ Δ_Q * V.card := card_boundaryPins_le spec V st.C
    have h2 : D.card ≤ d_max := st.hDle
    have h3 : Δ_Q * V.card ≤ Δ_Q * (23 * d_max) := Nat.mul_le_mul_left Δ_Q (by omega)
    have h4 : Δ_Q * (23 * d_max) = 23 * Δ_Q * d_max := by ring
    omega
  -- 1. Every `j ∉ C ∪ E₀` has `cert.v j = 0` by its unique surviving quadratic pair!
  have hv0 : ∀ j : Fin N, j ∉ st.C → j ∉ E0 → cert.v j = 0 := by
    intro j hjC hjE0
    obtain ⟨hne, hq⟩ := delayerState_unique_quad_outside spec hExp hd hdQ st hjC hjE0
    have hsum0 : ∑ k : Fin N, cert.v k *
        (if st.rep (spec.b j) < st.rep (spec.c j)
         then G_cur.quad k (st.rep (spec.b j)) (st.rep (spec.c j))
         else G_cur.quad k (st.rep (spec.c j)) (st.rep (spec.b j))) = 0 := by
      by_cases hlt : st.rep (spec.b j) < st.rep (spec.c j)
      · simpa [hlt] using cert.hQuad _ _ hlt
      · have hgt : st.rep (spec.c j) < st.rep (spec.b j) := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
        simpa [hlt] using cert.hQuad _ _ hgt
    have hrew : (∑ k : Fin N, cert.v k *
        (if st.rep (spec.b j) < st.rep (spec.c j)
         then G_cur.quad k (st.rep (spec.b j)) (st.rep (spec.c j))
         else G_cur.quad k (st.rep (spec.c j)) (st.rep (spec.b j)))) = cert.v j := by
      simp_rw [hq]
      simp
    rw [hrew] at hsum0
    exact hsum0
  -- 2. Extend `st.σ` outside `V` to satisfy ALL of `E₀` (possible by 2-free peeling!).
  have hpeel : ∀ W : Finset (Fin N), W ⊆ E0 → 1 ≤ W.card → W.card < (spec.uniqueVars W \ V).card := by
    intro W hWsub hW1
    have hWdisj : Disjoint W st.C :=
      Finset.disjoint_left.mpr fun i hiW hiC => (Finset.mem_filter.mp (hWsub hiW)).2.1 hiC
    have hWle : W.card ≤ s_max / 2 := (Finset.card_le_card hWsub).trans hE0le
    have hexp := st.hClosed.2.2 W hWdisj hW1 hWle
    rw [← hVdef] at hexp
    by_cases hW1eq : W.card = 1
    · obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.mp hW1eq
      have huniq : spec.uniqueVars {i₀} = spec.nbrs {i₀} := by
        ext v; simp only [Goldreich4Spec.uniqueVars, Goldreich4Spec.nbrs, Finset.mem_filter]
        refine ⟨fun h => h.1, fun hv => ⟨hv, ?_⟩⟩
        have hv' : v ∈ spec.vars i₀ := by simpa using hv
        have hf : ({i₀} : Finset (Fin N)).filter (fun i => v ∈ spec.vars i) = {i₀} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_singleton]; exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hv'⟩⟩
        rw [hf, Finset.card_singleton]
      rw [huniq]
      simp only [Finset.card_singleton] at hexp ⊢
      omega
    · have hdc := uniqueVars_sdiff_lower spec W V
      omega
  obtain ⟨x, hxV, hxE0⟩ := goldreich4_peel_satisfy spec V y st.σ E0 hpeel
  have hxAll : ∀ i ∈ st.C ∪ E0, spec.toPrinter.eval x i = y i := by
    intro i hi
    rcases Finset.mem_union.mp hi with hiC | hiE0
    · have hEq : spec.toPrinter.eval x i = spec.toPrinter.eval st.σ i := by
        rw [spec.eval_eq, spec.eval_eq]
        have hv : ∀ v ∈ spec.vars i, x v = st.σ v := fun v hv =>
          hxV v (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hiC, hv⟩))
        rw [hv _ (by simp [Goldreich4Spec.vars]), hv _ (by simp [Goldreich4Spec.vars]),
            hv _ (by simp [Goldreich4Spec.vars]), hv _ (by simp [Goldreich4Spec.vars])]
      rw [hEq]
      exact st.hSatC i hiC
    · exact hxE0 i hiE0
  have hholds : st.holds x := st.hEntails x hxV hxAll
  have hevEq : G_cur.eval x = spec.toPrinter.eval x := st.hEval x hholds
  -- 3. Evaluate `cert` at `x`: `0 = 1` contradiction!
  have hL : (∑ i : Fin N, cert.v i * (G_cur.eval x i + y i)) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i ∈ st.C ∪ E0
    · rw [hevEq, hxAll i hi, f2_add_self, mul_zero]
    · simp only [Finset.mem_union, not_or] at hi
      rw [hv0 i hi.1 hi.2, zero_mul]
  have hR : (∑ i : Fin N, cert.v i * (G_cur.eval x i + y i)) = 1 := by
    calc (∑ i : Fin N, cert.v i * (G_cur.eval x i + y i))
        = (∑ i : Fin N, cert.v i * G_cur.eval x i) + (∑ i : Fin N, cert.v i * y i) := by
          simp only [mul_add, Finset.sum_add_distrib]
      _ = (∑ i : Fin N, cert.v i * G_cur.constBit i) +
          (∑ a : Fin m, (∑ i : Fin N, cert.v i * G_cur.lin i a) * x a) +
          (∑ p ∈ upperPairs m, (∑ i : Fin N, cert.v i * G_cur.quad i p.1 p.2) * x p.1 * x p.2) +
          (∑ i : Fin N, cert.v i * y i) := by rw [beam_linear_comb_eval]
      _ = (∑ i : Fin N, cert.v i * G_cur.constBit i) + 0 + 0 + (∑ i : Fin N, cert.v i * y i) := by
          have hl0 : (∑ a : Fin m, (∑ i : Fin N, cert.v i * G_cur.lin i a) * x a) = 0 :=
            Finset.sum_eq_zero fun a _ => by rw [cert.hLin a, zero_mul]
          have hq0 : (∑ p ∈ upperPairs m, (∑ i : Fin N, cert.v i * G_cur.quad i p.1 p.2) * x p.1 * x p.2) = 0 :=
            Finset.sum_eq_zero fun p hp => by rw [cert.hQuad p.1 p.2 ((mem_upperPairs p).mp hp), zero_mul, zero_mul]
          rw [hl0, hq0]
      _ = ∑ i : Fin N, cert.v i * (G_cur.constBit i + y i) := by
          simp only [add_zero, mul_add, Finset.sum_add_distrib]
      _ = 1 := cert.hMismatch
  exact absurd (hL.symm.trans hR) (by decide)

/-- **Step 1 of `DelayerState`: Preserved Under Every `.subst2xor` Contraction (0 Potential Lost)!** -/
private theorem delayerState_step_substXor {m N Δ_Q s_max d_max : ℕ}
    (spec : Goldreich4Spec m N Δ_Q) (hExp : IsGoldreich4BoundaryExpander spec s_max)
    (_hd : 16 * d_max ≤ s_max) (hdQ : 23 * Δ_Q * d_max + 2 ≤ s_max / 2)
    {y : Fin N → ZMod 2} {G_cur : QuadPrinter m N} {D : Finset (Fin m)}
    (st : DelayerState spec s_max d_max y G_cur D)
    {i : Fin N} {p q : Fin m} {b : ZMod 2} (cert : Pin2XorCert G_cur y i p q b) :
    Nonempty (DelayerState spec s_max d_max y (substXor G_cur p q b) D) := by
  classical
  set V := D ∪ spec.nbrs st.C with hVdef
  set E0 := boundaryPins spec V st.C with hE0def
  have hfoot := closedSet_footprint_le spec hExp st.hClosed
  rw [← hVdef] at hfoot
  have hE0le : E0.card + 2 ≤ s_max / 2 := by
    have h1 : E0.card ≤ Δ_Q * V.card := card_boundaryPins_le spec V st.C
    have h2 : D.card ≤ d_max := st.hDle
    have h3 : Δ_Q * V.card ≤ Δ_Q * (23 * d_max) := Nat.mul_le_mul_left Δ_Q (by omega)
    have h4 : Δ_Q * (23 * d_max) = 23 * Δ_Q * d_max := by ring
    omega
  -- First prove `¬ st.alive i` (since `cert.hQuad` makes `G_cur.quad i = 0`), hence `i ∈ C ∪ E₀`!
  have hiNotAlive : ¬ st.alive i := by
    intro hAl
    have hne := ((st.hQuadTrack i).1 hAl).1
    by_cases hlt : st.rep (spec.b i) < st.rep (spec.c i)
    · have h0 := cert.hQuad _ _ hlt
      have h1 := ((st.hQuadTrack i).1 hAl).2 _ _ hlt
      simp only [↓reduceIte, and_self, true_or] at h1
      rw [h1] at h0; exact absurd h0 (by decide)
    · have hgt : st.rep (spec.c i) < st.rep (spec.b i) := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
      have h0 := cert.hQuad _ _ hgt
      have h1 := ((st.hQuadTrack i).1 hAl).2 _ _ hgt
      simp only [↓reduceIte, and_self, or_true] at h1
      rw [h1] at h0; exact absurd h0 (by decide)
  have hiInCE0 : i ∈ st.C ∨ i ∈ E0 := by
    by_contra hnot
    push Not at hnot
    exact hiNotAlive (st.hAliveOut i hnot.1 hnot.2)
  have hlinP : G_cur.lin i p ≠ 0 := by rw [cert.hLin p]; simp [cert.hpq]
  have hlinQ : G_cur.lin i q ≠ 0 := by rw [cert.hLin q]; simp [cert.hpq.symm]
  -- Deduce `(p ∈ V ∧ q ∈ V) ∨ (p ∉ V ∧ q ∉ V ∧ E0Reach spec V E0 p q)`!
  have hpqSplit : (p ∈ V ∧ q ∈ V) ∨ (p ∉ V ∧ q ∉ V ∧ E0Reach spec V E0 p q) := by
    rcases hiInCE0 with hiC | hiE0
    · left
      have hvarsV : ∀ u ∈ spec.vars i, u ∈ V := fun u hu =>
        Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hiC, hu⟩)
      have hV_of_lin : ∀ a, G_cur.lin i a ≠ 0 → a ∈ V := fun a ha => by
        rcases st.hLinTrack i a ha with ⟨haV, _⟩ | ⟨_, u, huS, huNotV, _, _⟩
        · exact haV
        · exact (huNotV (hvarsV u huS)).elim
      exact ⟨hV_of_lin p hlinP, hV_of_lin q hlinQ⟩
    · right
      have hNotV_of_lin : ∀ a, G_cur.lin i a ≠ 0 → a ∉ V := fun a ha haV => by
        rcases st.hLinTrack i a ha with ⟨_, _, hE0al⟩ | ⟨haNotV, _⟩
        · exact hiNotAlive (hE0al hiE0).1
        · exact haNotV haV
      have hpNotV : p ∉ V := hNotV_of_lin p hlinP
      have hqNotV : q ∉ V := hNotV_of_lin q hlinQ
      have hReachFrom : ∀ a, G_cur.lin i a ≠ 0 → a ∉ V →
          ∃ u ∈ spec.vars i \ V, E0Reach spec V E0 u a := fun a ha haNotV => by
        rcases st.hLinTrack i a ha with ⟨haV, _⟩ | ⟨_, u, huS, huNotV, huR, _⟩
        · exact (haNotV haV).elim
        · exact ⟨u, Finset.mem_sdiff.mpr ⟨huS, huNotV⟩, huR⟩
      obtain ⟨up, hup, hRp⟩ := hReachFrom p hlinP hpNotV
      obtain ⟨uq, huq, hRq⟩ := hReachFrom q hlinQ hqNotV
      have hstep : E0Reach spec V E0 up uq := .single ⟨i, hiE0, hup, huq⟩
      exact ⟨hpNotV, hqNotV, Relation.ReflTransGen.trans (e0Reach_symm hRp)
        (Relation.ReflTransGen.trans hstep hRq)⟩
  let rep' : Fin m → Fin m := fun u => if st.rep u = p then q else st.rep u
  let alive' : Fin N → Prop := fun j => st.alive j ∧ rep' (spec.b j) ≠ rep' (spec.c j)
  let holds' : (Fin m → ZMod 2) → Prop := fun x => st.holds x ∧ x p = x q + b
  have hRepIn' : ∀ u ∈ V, rep' u ∈ V := by
    intro u hu
    dsimp [rep']
    split_ifs with hp
    · rcases hpqSplit with ⟨_, hqV⟩ | ⟨hpNotV, _, _⟩
      · exact hqV
      · exact (hpNotV (hp ▸ st.hRepIn u hu)).elim
    · exact st.hRepIn u hu
  have hRepOut' : ∀ u ∉ V, rep' u ∉ V ∧ E0Reach spec V E0 u (rep' u) := by
    intro u hu
    obtain ⟨hNotV, hReach⟩ := st.hRepOut u hu
    dsimp [rep']
    split_ifs with hp
    · rcases hpqSplit with ⟨hpV, _⟩ | ⟨_, hqNotV, hpqR⟩
      · exact (hNotV (hp.symm ▸ hpV)).elim
      · exact ⟨hqNotV, Relation.ReflTransGen.trans hReach (hp.symm ▸ hpqR)⟩
    · exact ⟨hNotV, hReach⟩
  have hAliveOut' : ∀ j : Fin N, j ∉ st.C → j ∉ E0 → alive' j := by
    intro j hjC hjE0
    refine ⟨st.hAliveOut j hjC hjE0, fun hEq => ?_⟩
    have hbjNotV : spec.b j ∉ V := fun hb => hjE0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjC, Or.inl hb⟩)
    have hcjNotV : spec.c j ∉ V := fun hc => hjE0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjC, Or.inr hc⟩)
    have hr := Relation.ReflTransGen.trans (hRepOut' _ hbjNotV).2
      (hEq ▸ e0Reach_symm (hRepOut' _ hcjNotV).2)
    exact e0Reach_no_self_annihilate spec st.hClosed hE0le hjC hjE0 hr
  -- Verify `hQuadTrack` for `substXor G_cur p q b`!
  have hQuadTrack' : ∀ j : Fin N,
      (alive' j → rep' (spec.b j) ≠ rep' (spec.c j) ∧
        ∀ a c : Fin m, a < c →
          (substXor G_cur p q b).quad j a c =
            if (a = rep' (spec.b j) ∧ c = rep' (spec.c j)) ∨
               (a = rep' (spec.c j) ∧ c = rep' (spec.b j)) then 1 else 0) ∧
      (¬ alive' j → ∀ a c : Fin m, a < c → (substXor G_cur p q b).quad j a c = 0) := by
    intro j
    have hqPair : ∀ (x y : Fin m), x ≠ y → (if x < y then G_cur.quad j x y else G_cur.quad j y x) =
        if st.alive j ∧ ((x = st.rep (spec.b j) ∧ y = st.rep (spec.c j)) ∨
          (x = st.rep (spec.c j) ∧ y = st.rep (spec.b j))) then 1 else 0 := by
      intro x y hxy
      by_cases hAl : st.alive j
      · by_cases hlt : x < y
        · simp only [hlt, ↓reduceIte, ((st.hQuadTrack j).1 hAl).2 _ _ hlt, hAl, true_and]
        · have hgt : y < x := lt_of_le_of_ne (not_lt.mp hlt) hxy.symm
          simp only [hlt, ↓reduceIte, ((st.hQuadTrack j).1 hAl).2 _ _ hgt, hAl, true_and]
          by_cases hcond : (x = st.rep (spec.b j) ∧ y = st.rep (spec.c j)) ∨
              (x = st.rep (spec.c j) ∧ y = st.rep (spec.b j))
          · have hcond' : (y = st.rep (spec.b j) ∧ x = st.rep (spec.c j)) ∨
                (y = st.rep (spec.c j) ∧ x = st.rep (spec.b j)) := by tauto
            simp [hcond, hcond']
          · have hcond' : ¬ ((y = st.rep (spec.b j) ∧ x = st.rep (spec.c j)) ∨
                (y = st.rep (spec.c j) ∧ x = st.rep (spec.b j))) := by tauto
            simp [hcond, hcond']
      · by_cases hlt : x < y
        · simp [hlt, (st.hQuadTrack j).2 hAl _ _ hlt, hAl]
        · have hgt : y < x := lt_of_le_of_ne (not_lt.mp hlt) hxy.symm
          simp [hlt, (st.hQuadTrack j).2 hAl _ _ hgt, hAl]
    have hcalc : ∀ a c : Fin m, a < c →
        (substXor G_cur p q b).quad j a c =
          if alive' j ∧ ((a = rep' (spec.b j) ∧ c = rep' (spec.c j)) ∨
            (a = rep' (spec.c j) ∧ c = rep' (spec.b j))) then 1 else 0 := by
      intro a c hac
      have hne_ac : a ≠ c := ne_of_lt hac
      unfold substXor; dsimp only
      by_cases hAl : st.alive j
      · have hne_bc : st.rep (spec.b j) ≠ st.rep (spec.c j) := ((st.hQuadTrack j).1 hAl).1
        set u := st.rep (spec.b j)
        set w := st.rep (spec.c j)
        by_cases hap : a = p ∨ c = p
        · simp only [hap, ↓reduceIte]
          have hnot : ¬ (alive' j ∧ ((a = rep' (spec.b j) ∧ c = rep' (spec.c j)) ∨
              (a = rep' (spec.c j) ∧ c = rep' (spec.b j)))) := by
            have hneqP : ∀ z, rep' z ≠ p := fun z => by
              dsimp [rep']; split_ifs with h
              · exact cert.hpq.symm
              · exact h
            rintro ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> rcases hap with h | h <;> exact hneqP _ h
          simp [hnot]
        · push Not at hap
          simp only [show ¬ (a = p ∨ c = p) by tauto, ↓reduceIte]
          have hpne_c : p ≠ c := hap.2.symm
          have hpne_a : p ≠ a := hap.1.symm
          by_cases haq : a = q
          · subst haq
            rw [((st.hQuadTrack j).1 hAl).2 _ _ hac, hqPair p c hpne_c]
            simp only [hAl, true_and, alive', rep']
            change (if a = u ∧ c = w ∨ a = w ∧ c = u then (1 : ZMod 2) else 0) +
                (if p = u ∧ c = w ∨ p = w ∧ c = u then 1 else 0) =
                if (if u = p then a else u) ≠ (if w = p then a else w) ∧
                  (a = (if u = p then a else u) ∧ c = (if w = p then a else w) ∨
                   a = (if w = p then a else w) ∧ c = (if u = p then a else u)) then 1 else 0
            split_ifs <;> first | rfl | (exfalso; grind)
          · by_cases hcq : c = q
            · subst hcq
              rw [((st.hQuadTrack j).1 hAl).2 _ _ hac, hqPair p a hpne_a]
              simp only [haq, ↓reduceIte, hAl, true_and, alive', rep']
              change (if a = u ∧ c = w ∨ a = w ∧ c = u then (1 : ZMod 2) else 0) +
                  (if p = u ∧ a = w ∨ p = w ∧ a = u then 1 else 0) =
                  if (if u = p then c else u) ≠ (if w = p then c else w) ∧
                    (a = (if u = p then c else u) ∧ c = (if w = p then c else w) ∨
                     a = (if w = p then c else w) ∧ c = (if u = p then c else u)) then 1 else 0
              split_ifs <;> first | rfl | (exfalso; grind)
            · simp only [haq, hcq, ↓reduceIte, ((st.hQuadTrack j).1 hAl).2 _ _ hac, alive', rep', hAl, true_and]
              change (if a = u ∧ c = w ∨ a = w ∧ c = u then (1 : ZMod 2) else 0) =
                if (if u = p then q else u) ≠ (if w = p then q else w) ∧
                  (a = (if u = p then q else u) ∧ c = (if w = p then q else w) ∨
                   a = (if w = p then q else w) ∧ c = (if u = p then q else u)) then 1 else 0
              split_ifs <;> first | rfl | (exfalso; grind)
      · have hnotAl' : ¬ alive' j := fun h => hAl h.1
        simp only [hnotAl', false_and, ↓reduceIte]
        by_cases hap : a = p ∨ c = p
        · simp [hap]
        · push Not at hap
          simp only [show ¬ (a = p ∨ c = p) by tauto, ↓reduceIte]
          by_cases haq : a = q
          · subst haq; simp only [↓reduceIte]; rw [(st.hQuadTrack j).2 hAl _ _ hac, hqPair p c hap.2.symm]; simp [hAl]
          · by_cases hcq : c = q
            · subst hcq; simp only [haq, ↓reduceIte]; rw [(st.hQuadTrack j).2 hAl _ _ hac, hqPair p a hap.1.symm]; simp [hAl]
            · simp only [haq, hcq, ↓reduceIte]; exact (st.hQuadTrack j).2 hAl _ _ hac
    refine ⟨fun hAl' => ⟨hAl'.2, fun a c hac => by simpa [hAl'] using hcalc a c hac⟩,
            fun hNot a c hac => by simpa [hNot] using hcalc a c hac⟩
  -- Verify `hLinTrack` for `substXor G_cur p q b`!
  have hQuadNZ : ∀ (j : Fin N) (u v : Fin m), u ≠ v →
      (if u < v then G_cur.quad j u v else G_cur.quad j v u) ≠ 0 →
      st.alive j ∧
        ((u = st.rep (spec.b j) ∧ v = st.rep (spec.c j)) ∨
         (u = st.rep (spec.c j) ∧ v = st.rep (spec.b j))) := by
    intro j u v huv hnz
    by_cases hAl : st.alive j
    · refine ⟨hAl, ?_⟩
      by_contra hnot
      have h0 : (if u < v then G_cur.quad j u v else G_cur.quad j v u) = 0 := by
        by_cases hlt : u < v
        · simp only [hlt, ↓reduceIte, ((st.hQuadTrack j).1 hAl).2 _ _ hlt, hnot]
        · have hgt : v < u := lt_of_le_of_ne (not_lt.mp hlt) huv.symm
          have hnot' : ¬ ((v = st.rep (spec.b j) ∧ u = st.rep (spec.c j)) ∨
              (v = st.rep (spec.c j) ∧ u = st.rep (spec.b j))) := by tauto
          simp only [hlt, ↓reduceIte, ((st.hQuadTrack j).1 hAl).2 _ _ hgt, hnot']
      exact hnz h0
    · exfalso; apply hnz
      by_cases hlt : u < v
      · simp only [hlt, ↓reduceIte]; exact (st.hQuadTrack j).2 hAl _ _ hlt
      · have hgt : v < u := lt_of_le_of_ne (not_lt.mp hlt) huv.symm
        simp only [hlt, ↓reduceIte]; exact (st.hQuadTrack j).2 hAl _ _ hgt
  have hE0_one_in_V : ∀ j ∈ E0,
      (spec.b j ∈ V ∧ spec.c j ∉ V) ∨ (spec.c j ∈ V ∧ spec.b j ∉ V) := by
    intro j hjE0
    have hbc := (Finset.mem_filter.mp hjE0).2.2
    have hcard3 := (boundaryPin_vars_outside_card spec st.hClosed (by omega) hjE0).1
    rw [← hVdef] at hcard3
    have hnotBoth : ¬ (spec.b j ∈ V ∧ spec.c j ∈ V) := by
      rintro ⟨hbV, hcV⟩
      have hsub : spec.vars j \ V ⊆ {spec.a₁ j, spec.a₂ j} := by
        intro v hv
        rcases Finset.mem_sdiff.mp hv with ⟨hvS, hvNotV⟩
        simp only [Goldreich4Spec.vars, Finset.mem_insert, Finset.mem_singleton] at hvS
        rcases hvS with rfl | rfl | rfl | rfl
        · simp
        · simp
        · exact (hvNotV hbV).elim
        · exact (hvNotV hcV).elim
      have hle2 : (spec.vars j \ V).card ≤ 2 :=
        (Finset.card_le_card hsub).trans Finset.card_le_two
      omega
    rcases hbc with hbV | hcV
    · exact Or.inl ⟨hbV, fun hcV => hnotBoth ⟨hbV, hcV⟩⟩
    · exact Or.inr ⟨hcV, fun hbV => hnotBoth ⟨hbV, hcV⟩⟩
  have hE0_alive_keep : ∀ j ∈ E0, st.alive j → alive' j := by
    intro j hjE0 hAl
    refine ⟨hAl, fun hEq => ?_⟩
    rcases hE0_one_in_V j hjE0 with ⟨hbV, hcNotV⟩ | ⟨hcV, hbNotV⟩
    · exact (hRepOut' _ hcNotV).1 (hEq ▸ hRepIn' _ hbV)
    · exact (hRepOut' _ hbNotV).1 (hEq.symm ▸ hRepIn' _ hcV)
  have hLinTrack' : ∀ (j : Fin N) (a : Fin m), (substXor G_cur p q b).lin j a ≠ 0 →
      (a ∈ V ∧
        ((j ∈ st.C ∨ j ∈ E0 ∨ spec.a₁ j ∈ V ∨ spec.a₂ j ∈ V) ∧
         (j ∈ E0 → alive' j ∧ (a = rep' (spec.b j) ∨ a = rep' (spec.c j))))) ∨
      (a ∉ V ∧
        ∃ u ∈ spec.vars j, u ∉ V ∧ E0Reach spec V E0 u a ∧
          (alive' j → u = spec.a₁ j ∨ u = spec.a₂ j ∨ a = rep' (spec.b j) ∨ a = rep' (spec.c j))) := by
    intro j a hnz
    unfold substXor at hnz; dsimp only at hnz
    by_cases hap : a = p
    · simp [hap] at hnz
    · simp only [hap, ↓reduceIte] at hnz
      by_cases haq : a = q
      · rw [haq] at hnz hap ⊢
        simp only [↓reduceIte] at hnz
        have hdisj : G_cur.lin j q ≠ 0 ∨ G_cur.lin j p ≠ 0 ∨
            (if p < q then G_cur.quad j p q else G_cur.quad j q p) ≠ 0 := by
          by_contra hall; push Not at hall
          rw [hall.1, hall.2.1, hall.2.2] at hnz; simp at hnz
        by_cases hqV : q ∈ V
        · left
          have hpV : p ∈ V := by
            rcases hpqSplit with ⟨hpV, _⟩ | ⟨_, hqNotV, _⟩
            · exact hpV
            · exact (hqNotV hqV).elim
          refine ⟨hqV, ?_, ?_⟩
          · rcases hdisj with hqL | hpL | hpqQ
            · rcases st.hLinTrack j q hqL with ⟨_, h1, _⟩ | ⟨hNotV, _⟩
              · exact h1
              · exact (hNotV hqV).elim
            · rcases st.hLinTrack j p hpL with ⟨_, h1, _⟩ | ⟨hNotV, _⟩
              · exact h1
              · exact (hNotV hpV).elim
            · obtain ⟨_, hmatch⟩ := hQuadNZ j p q cert.hpq hpqQ
              have hbcV : spec.b j ∈ V ∨ spec.c j ∈ V := by
                by_contra hnot; push Not at hnot
                rcases hmatch with ⟨h1, _⟩ | ⟨_, h2⟩
                · exact (st.hRepOut _ hnot.1).1 (h1 ▸ hpV)
                · exact (st.hRepOut _ hnot.1).1 (h2 ▸ hqV)
              by_cases hjC : j ∈ st.C
              · exact Or.inl hjC
              · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjC, hbcV⟩))
          · intro hjE0
            rcases hdisj with hqL | hpL | hpqQ
            · rcases st.hLinTrack j q hqL with ⟨_, _, hE0⟩ | ⟨hNotV, _⟩
              · obtain ⟨hAl, hqbc⟩ := hE0 hjE0
                refine ⟨hE0_alive_keep j hjE0 hAl, ?_⟩
                rcases hqbc with h | h
                · left; simp [rep', ← h, hap]
                · right; simp [rep', ← h, hap]
              · exact (hNotV hqV).elim
            · rcases st.hLinTrack j p hpL with ⟨_, _, hE0⟩ | ⟨hNotV, _⟩
              · obtain ⟨hAl, hpbc⟩ := hE0 hjE0
                refine ⟨hE0_alive_keep j hjE0 hAl, ?_⟩
                rcases hpbc with h | h
                · left; simp [rep', ← h]
                · right; simp [rep', ← h]
              · exact (hNotV hpV).elim
            · exfalso
              obtain ⟨_, hmatch⟩ := hQuadNZ j p q cert.hpq hpqQ
              rcases hE0_one_in_V j hjE0 with ⟨_, hcNotV⟩ | ⟨_, hbNotV⟩
              · rcases hmatch with ⟨_, h2⟩ | ⟨h1, _⟩
                · exact (st.hRepOut _ hcNotV).1 (h2 ▸ hqV)
                · exact (st.hRepOut _ hcNotV).1 (h1 ▸ hpV)
              · rcases hmatch with ⟨h1, _⟩ | ⟨_, h2⟩
                · exact (st.hRepOut _ hbNotV).1 (h1 ▸ hpV)
                · exact (st.hRepOut _ hbNotV).1 (h2 ▸ hqV)
        · right
          have hpInfo : p ∉ V ∧ E0Reach spec V E0 p q := by
            rcases hpqSplit with ⟨_, hqV'⟩ | ⟨hpNotV, _, hpqR⟩
            · exact (hqV hqV').elim
            · exact ⟨hpNotV, hpqR⟩
          refine ⟨hqV, ?_⟩
          rcases hdisj with hqL | hpL | hpqQ
          · rcases st.hLinTrack j q hqL with ⟨hqV', _⟩ | ⟨_, u, huS, huNotV, huR, huAl⟩
            · exact (hqV hqV').elim
            · refine ⟨u, huS, huNotV, huR, fun hAl' => ?_⟩
              rcases huAl hAl'.1 with h | h | h | h
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (Or.inl (by simp [rep', ← h, hap])))
              · exact Or.inr (Or.inr (Or.inr (by simp [rep', ← h, hap])))
          · rcases st.hLinTrack j p hpL with ⟨hpV', _⟩ | ⟨_, u, huS, huNotV, huR, huAl⟩
            · exact (hpInfo.1 hpV').elim
            · refine ⟨u, huS, huNotV, Relation.ReflTransGen.trans huR hpInfo.2, fun hAl' => ?_⟩
              rcases huAl hAl'.1 with h | h | h | h
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (Or.inl (by simp [rep', ← h])))
              · exact Or.inr (Or.inr (Or.inr (by simp [rep', ← h])))
          · obtain ⟨_, hmatch⟩ := hQuadNZ j p q cert.hpq hpqQ
            have hnotAl' : ¬ alive' j := by
              intro hAl'
              apply hAl'.2
              rcases hmatch with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · simp [rep', ← h1, ← h2, hap]
              · simp [rep', ← h1, ← h2, hap]
            rcases hmatch with ⟨_, h2⟩ | ⟨_, h2⟩
            · have hcNotV : spec.c j ∉ V := fun hcV => hqV (h2 ▸ st.hRepIn _ hcV)
              exact ⟨spec.c j, by simp [Goldreich4Spec.vars], hcNotV,
                h2 ▸ (st.hRepOut _ hcNotV).2, fun h => (hnotAl' h).elim⟩
            · have hbNotV : spec.b j ∉ V := fun hbV => hqV (h2 ▸ st.hRepIn _ hbV)
              exact ⟨spec.b j, by simp [Goldreich4Spec.vars], hbNotV,
                h2 ▸ (st.hRepOut _ hbNotV).2, fun h => (hnotAl' h).elim⟩
      · simp only [haq, ↓reduceIte] at hnz
        have hdisj : G_cur.lin j a ≠ 0 ∨
            (if p < a then G_cur.quad j p a else G_cur.quad j a p) ≠ 0 := by
          by_contra hall; push Not at hall
          rw [hall.1, hall.2] at hnz; simp at hnz
        by_cases haV : a ∈ V
        · left
          refine ⟨haV, ?_, ?_⟩
          · rcases hdisj with haL | hpaQ
            · rcases st.hLinTrack j a haL with ⟨_, h1, _⟩ | ⟨hNotV, _⟩
              · exact h1
              · exact (hNotV haV).elim
            · obtain ⟨_, hmatch⟩ := hQuadNZ j p a (Ne.symm hap) hpaQ
              have hbcV : spec.b j ∈ V ∨ spec.c j ∈ V := by
                by_contra hnot; push Not at hnot
                rcases hmatch with ⟨_, h2⟩ | ⟨_, h2⟩
                · exact (st.hRepOut _ hnot.2).1 (h2 ▸ haV)
                · exact (st.hRepOut _ hnot.1).1 (h2 ▸ haV)
              by_cases hjC : j ∈ st.C
              · exact Or.inl hjC
              · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjC, hbcV⟩))
          · intro hjE0
            rcases hdisj with haL | hpaQ
            · rcases st.hLinTrack j a haL with ⟨_, _, hE0⟩ | ⟨hNotV, _⟩
              · obtain ⟨hAl, habc⟩ := hE0 hjE0
                refine ⟨hE0_alive_keep j hjE0 hAl, ?_⟩
                rcases habc with h | h
                · left; simp [rep', ← h, hap]
                · right; simp [rep', ← h, hap]
              · exact (hNotV haV).elim
            · obtain ⟨hAl, hmatch⟩ := hQuadNZ j p a (Ne.symm hap) hpaQ
              refine ⟨hE0_alive_keep j hjE0 hAl, ?_⟩
              rcases hmatch with ⟨_, h2⟩ | ⟨_, h2⟩
              · right; simp [rep', ← h2, hap]
              · left; simp [rep', ← h2, hap]
        · right
          refine ⟨haV, ?_⟩
          rcases hdisj with haL | hpaQ
          · rcases st.hLinTrack j a haL with ⟨haV', _⟩ | ⟨_, u, huS, huNotV, huR, huAl⟩
            · exact (haV haV').elim
            · refine ⟨u, huS, huNotV, huR, fun hAl' => ?_⟩
              rcases huAl hAl'.1 with h | h | h | h
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (Or.inl (by simp [rep', ← h, hap])))
              · exact Or.inr (Or.inr (Or.inr (by simp [rep', ← h, hap])))
          · obtain ⟨_, hmatch⟩ := hQuadNZ j p a (Ne.symm hap) hpaQ
            rcases hmatch with ⟨_, h2⟩ | ⟨_, h2⟩
            · have hcNotV : spec.c j ∉ V := fun hcV => haV (h2 ▸ st.hRepIn _ hcV)
              exact ⟨spec.c j, by simp [Goldreich4Spec.vars], hcNotV,
                h2 ▸ (st.hRepOut _ hcNotV).2,
                fun _ => Or.inr (Or.inr (Or.inr (by simp [rep', ← h2, hap])))⟩
            · have hbNotV : spec.b j ∉ V := fun hbV => haV (h2 ▸ st.hRepIn _ hbV)
              exact ⟨spec.b j, by simp [Goldreich4Spec.vars], hbNotV,
                h2 ▸ (st.hRepOut _ hbNotV).2,
                fun _ => Or.inr (Or.inr (Or.inl (by simp [rep', ← h2, hap])))⟩
  exact ⟨⟨st.C, st.hClosed, st.hDle, rep', alive', holds', st.σ, hRepIn', hRepOut', hAliveOut',
    hQuadTrack', hLinTrack',
    fun x hx => by rw [eval_substXor G_cur cert.hpq b x hx.2, st.hEval x hx.1],
    fun x hxV hxAll => by
      have hh := st.hEntails x hxV hxAll
      refine ⟨hh, pin2XorCert_sound cert x ?_⟩
      rw [st.hEval x hh]
      exact hxAll i (by rcases hiInCE0 with h | h <;> simp [h, E0, V]),
    st.hSatC⟩⟩

/-- **Step 2A of `DelayerState`: Branching on `h ∈ V` (Zero Potential Cost!)**
When the prover branches on a dial `h ∈ D ∪ N_S(C)` already determined by `st.σ`, the delayer
follows the unique consistent child `val = st.σ h` without expanding `D` or `C`! -/
private theorem delayerState_step_subst_in {m N Δ_Q s_max d_max : ℕ}
    (spec : Goldreich4Spec m N Δ_Q) (_hExp : IsGoldreich4BoundaryExpander spec s_max)
    (_hd : 16 * d_max ≤ s_max) (hdQ : 23 * Δ_Q * d_max + 2 ≤ s_max / 2)
    {y : Fin N → ZMod 2} {G_cur : QuadPrinter m N} {D : Finset (Fin m)}
    (st : DelayerState spec s_max d_max y G_cur D)
    {h : Fin m} (hhV : h ∈ D ∪ spec.nbrs st.C) :
    Nonempty (DelayerState spec s_max d_max y (G_cur.subst h (st.σ h)) D) := by
  set V := D ∪ spec.nbrs st.C with hVdef
  set E0 := boundaryPins spec V st.C with hE0def
  let alive' : Fin N → Prop := fun j => st.alive j ∧ st.rep (spec.b j) ≠ h ∧ st.rep (spec.c j) ≠ h
  let holds' : (Fin m → ZMod 2) → Prop := fun x => st.holds x ∧ x h = st.σ h
  have hAliveOut' : ∀ j : Fin N, j ∉ st.C → j ∉ E0 → alive' j := by
    intro j hjC hjE0
    have hbjNotV : spec.b j ∉ V := fun hb => hjE0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjC, Or.inl hb⟩)
    have hcjNotV : spec.c j ∉ V := fun hc => hjE0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjC, Or.inr hc⟩)
    exact ⟨st.hAliveOut j hjC hjE0,
      fun heq => (st.hRepOut _ hbjNotV).1 (heq ▸ hhV),
      fun heq => (st.hRepOut _ hcjNotV).1 (heq ▸ hhV)⟩
  have hQuadTrack' : ∀ j : Fin N,
      (alive' j → st.rep (spec.b j) ≠ st.rep (spec.c j) ∧
        ∀ a c : Fin m, a < c →
          (G_cur.subst h (st.σ h)).quad j a c =
            if (a = st.rep (spec.b j) ∧ c = st.rep (spec.c j)) ∨
               (a = st.rep (spec.c j) ∧ c = st.rep (spec.b j)) then 1 else 0) ∧
      (¬ alive' j → ∀ a c : Fin m, a < c → (G_cur.subst h (st.σ h)).quad j a c = 0) := by
    intro j
    constructor
    · intro hAl'
      refine ⟨((st.hQuadTrack j).1 hAl'.1).1, fun a c hac => ?_⟩
      unfold QuadPrinter.subst; dsimp only
      by_cases hah : a = h ∨ c = h
      · simp only [hah, ↓reduceIte]
        have hnot : ¬ ((a = st.rep (spec.b j) ∧ c = st.rep (spec.c j)) ∨
            (a = st.rep (spec.c j) ∧ c = st.rep (spec.b j))) := by
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rcases hah with heq | heq
          · exact hAl'.2.1 heq
          · exact hAl'.2.2 heq
          · exact hAl'.2.2 heq
          · exact hAl'.2.1 heq
        simp [hnot]
      · simp only [hah, ↓reduceIte]
        exact ((st.hQuadTrack j).1 hAl'.1).2 a c hac
    · intro hNot a c hac
      unfold QuadPrinter.subst; dsimp only
      by_cases hah : a = h ∨ c = h
      · simp [hah]
      · simp only [hah, ↓reduceIte]
        by_cases hAl : st.alive j
        · rw [((st.hQuadTrack j).1 hAl).2 a c hac]
          have hhit : st.rep (spec.b j) = h ∨ st.rep (spec.c j) = h := by
            by_contra hnone; push Not at hnone
            exact hNot ⟨hAl, hnone.1, hnone.2⟩
          have hnot : ¬ ((a = st.rep (spec.b j) ∧ c = st.rep (spec.c j)) ∨
              (a = st.rep (spec.c j) ∧ c = st.rep (spec.b j))) := by
            rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rcases hhit with heq | heq
            · exact hah (Or.inl heq)
            · exact hah (Or.inr heq)
            · exact hah (Or.inr heq)
            · exact hah (Or.inl heq)
          simp [hnot]
        · exact (st.hQuadTrack j).2 hAl a c hac
  have hQuadNZ : ∀ (j : Fin N) (u v : Fin m), u ≠ v →
      (if u < v then G_cur.quad j u v else G_cur.quad j v u) ≠ 0 →
      st.alive j ∧
        ((u = st.rep (spec.b j) ∧ v = st.rep (spec.c j)) ∨
         (u = st.rep (spec.c j) ∧ v = st.rep (spec.b j))) := by
    intro j u v huv hnz
    by_cases hAl : st.alive j
    · refine ⟨hAl, ?_⟩
      by_contra hnot
      have h0 : (if u < v then G_cur.quad j u v else G_cur.quad j v u) = 0 := by
        by_cases hlt : u < v
        · simp only [hlt, ↓reduceIte, ((st.hQuadTrack j).1 hAl).2 _ _ hlt, hnot]
        · have hgt : v < u := lt_of_le_of_ne (not_lt.mp hlt) huv.symm
          have hnot' : ¬ ((v = st.rep (spec.b j) ∧ u = st.rep (spec.c j)) ∨
              (v = st.rep (spec.c j) ∧ u = st.rep (spec.b j))) := by tauto
          simp only [hlt, ↓reduceIte, ((st.hQuadTrack j).1 hAl).2 _ _ hgt, hnot']
      exact hnz h0
    · exfalso; apply hnz
      by_cases hlt : u < v
      · simp only [hlt, ↓reduceIte]; exact (st.hQuadTrack j).2 hAl _ _ hlt
      · have hgt : v < u := lt_of_le_of_ne (not_lt.mp hlt) huv.symm
        simp only [hlt, ↓reduceIte]; exact (st.hQuadTrack j).2 hAl _ _ hgt
  have hE0_one_in_V : ∀ j ∈ E0,
      (spec.b j ∈ V ∧ spec.c j ∉ V) ∨ (spec.c j ∈ V ∧ spec.b j ∉ V) := by
    intro j hjE0
    have hbc := (Finset.mem_filter.mp hjE0).2.2
    have hcard3 := (boundaryPin_vars_outside_card spec st.hClosed (by omega) hjE0).1
    rw [← hVdef] at hcard3
    have hnotBoth : ¬ (spec.b j ∈ V ∧ spec.c j ∈ V) := by
      rintro ⟨hbV, hcV⟩
      have hsub : spec.vars j \ V ⊆ {spec.a₁ j, spec.a₂ j} := by
        intro v hv
        rcases Finset.mem_sdiff.mp hv with ⟨hvS, hvNotV⟩
        simp only [Goldreich4Spec.vars, Finset.mem_insert, Finset.mem_singleton] at hvS
        rcases hvS with rfl | rfl | rfl | rfl
        · simp
        · simp
        · exact (hvNotV hbV).elim
        · exact (hvNotV hcV).elim
      have hle2 : (spec.vars j \ V).card ≤ 2 :=
        (Finset.card_le_card hsub).trans Finset.card_le_two
      omega
    rcases hbc with hbV | hcV
    · exact Or.inl ⟨hbV, fun hcV => hnotBoth ⟨hbV, hcV⟩⟩
    · exact Or.inr ⟨hcV, fun hbV => hnotBoth ⟨hbV, hcV⟩⟩
  have hLinTrack' : ∀ (j : Fin N) (a : Fin m), (G_cur.subst h (st.σ h)).lin j a ≠ 0 →
      (a ∈ V ∧
        ((j ∈ st.C ∨ j ∈ E0 ∨ spec.a₁ j ∈ V ∨ spec.a₂ j ∈ V) ∧
         (j ∈ E0 → alive' j ∧ (a = st.rep (spec.b j) ∨ a = st.rep (spec.c j))))) ∨
      (a ∉ V ∧
        ∃ u ∈ spec.vars j, u ∉ V ∧ E0Reach spec V E0 u a ∧
          (alive' j → u = spec.a₁ j ∨ u = spec.a₂ j ∨ a = st.rep (spec.b j) ∨ a = st.rep (spec.c j))) := by
    intro j a hnz
    unfold QuadPrinter.subst at hnz; dsimp only at hnz
    by_cases hah : a = h
    · simp [hah] at hnz
    · simp only [hah, ↓reduceIte] at hnz
      have hdisj : G_cur.lin j a ≠ 0 ∨
          (if h < a then G_cur.quad j h a else G_cur.quad j a h) ≠ 0 := by
        by_contra hall; push Not at hall
        rw [hall.1, hall.2] at hnz; simp at hnz
      by_cases haV : a ∈ V
      · left
        refine ⟨haV, ?_, ?_⟩
        · rcases hdisj with haL | hhaQ
          · rcases st.hLinTrack j a haL with ⟨_, h1, _⟩ | ⟨hNotV, _⟩
            · exact h1
            · exact (hNotV haV).elim
          · obtain ⟨_, hmatch⟩ := hQuadNZ j h a (Ne.symm hah) hhaQ
            have hbcV : spec.b j ∈ V ∨ spec.c j ∈ V := by
              by_contra hnot; push Not at hnot
              rcases hmatch with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact (st.hRepOut _ hnot.1).1 (h1 ▸ hhV)
              · exact (st.hRepOut _ hnot.1).1 (h2 ▸ haV)
            by_cases hjC : j ∈ st.C
            · exact Or.inl hjC
            · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjC, hbcV⟩))
        · intro hjE0
          rcases hdisj with haL | hhaQ
          · rcases st.hLinTrack j a haL with ⟨_, _, hE0⟩ | ⟨hNotV, _⟩
            · obtain ⟨hAl, habc⟩ := hE0 hjE0
              refine ⟨⟨hAl, ?_, ?_⟩, habc⟩
              · rcases habc with h1 | h1
                · exact h1 ▸ hah
                · rcases hE0_one_in_V j hjE0 with ⟨hbV, hcNotV⟩ | ⟨_, hbNotV⟩
                  · exact ((st.hRepOut _ hcNotV).1 (h1 ▸ haV)).elim
                  · intro heq; exact (st.hRepOut _ hbNotV).1 (heq ▸ hhV)
              · rcases habc with h1 | h1
                · rcases hE0_one_in_V j hjE0 with ⟨_, hcNotV⟩ | ⟨hcV, hbNotV⟩
                  · intro heq; exact (st.hRepOut _ hcNotV).1 (heq ▸ hhV)
                  · exact ((st.hRepOut _ hbNotV).1 (h1 ▸ haV)).elim
                · exact h1 ▸ hah
            · exact (hNotV haV).elim
          · exfalso
            obtain ⟨_, hmatch⟩ := hQuadNZ j h a (Ne.symm hah) hhaQ
            rcases hE0_one_in_V j hjE0 with ⟨_, hcNotV⟩ | ⟨_, hbNotV⟩
            · rcases hmatch with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact (st.hRepOut _ hcNotV).1 (h2 ▸ haV)
              · exact (st.hRepOut _ hcNotV).1 (h1 ▸ hhV)
            · rcases hmatch with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact (st.hRepOut _ hbNotV).1 (h1 ▸ hhV)
              · exact (st.hRepOut _ hbNotV).1 (h2 ▸ haV)
      · right
        refine ⟨haV, ?_⟩
        rcases hdisj with haL | hhaQ
        · rcases st.hLinTrack j a haL with ⟨haV', _⟩ | ⟨_, u, huS, huNotV, huR, huAl⟩
          · exact (haV haV').elim
          · exact ⟨u, huS, huNotV, huR, fun hAl' => huAl hAl'.1⟩
        · obtain ⟨_, hmatch⟩ := hQuadNZ j h a (Ne.symm hah) hhaQ
          have hnotAl' : ¬ alive' j := by
            intro hAl'
            rcases hmatch with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hAl'.2.1 h1.symm
            · exact hAl'.2.2 h1.symm
          rcases hmatch with ⟨_, h2⟩ | ⟨_, h2⟩
          · have hcNotV : spec.c j ∉ V := fun hcV => haV (h2 ▸ st.hRepIn _ hcV)
            exact ⟨spec.c j, by simp [Goldreich4Spec.vars], hcNotV,
              h2 ▸ (st.hRepOut _ hcNotV).2, fun h => (hnotAl' h).elim⟩
          · have hbNotV : spec.b j ∉ V := fun hbV => haV (h2 ▸ st.hRepIn _ hbV)
            exact ⟨spec.b j, by simp [Goldreich4Spec.vars], hbNotV,
              h2 ▸ (st.hRepOut _ hbNotV).2, fun h => (hnotAl' h).elim⟩
  exact ⟨⟨st.C, st.hClosed, st.hDle, st.rep, alive', holds', st.σ, st.hRepIn, st.hRepOut,
    hAliveOut', hQuadTrack', hLinTrack',
    fun x hx => by rw [G_cur.eval_subst h (st.σ h) x hx.2, st.hEval x hx.1],
    fun x hxV hxAll => ⟨st.hEntails x hxV hxAll, hxV h hhV⟩,
    st.hSatC⟩⟩

/-- **Step 2B of `DelayerState`: Branching on `h ∉ V` (BOTH `val = 0` AND `val = 1` Succeed!)**
When the prover branches on a free dial `h ∉ D ∪ N_S(C)` and `D.card < d_max`, the delayer sets
`D' := insert h D`, grows the maximal closure `C' ⊇ C` via `exists_closedSet_superset`, extends
`st.σ` consistently for EITHER `val ∈ {0, 1}` via 2-free peeling `goldreich4_peel_satisfy`, and
upgrades the `E0Reach` invariants via `e0Reach_upgrade`! -/
private theorem delayerState_step_subst_out {m N Δ_Q s_max d_max : ℕ}
    (spec : Goldreich4Spec m N Δ_Q) (hExp : IsGoldreich4BoundaryExpander spec s_max)
    (hd : 16 * d_max ≤ s_max) (_hdQ : 23 * Δ_Q * d_max + 2 ≤ s_max / 2)
    {y : Fin N → ZMod 2} {G_cur : QuadPrinter m N} {D : Finset (Fin m)}
    (st : DelayerState spec s_max d_max y G_cur D)
    {h : Fin m} (hhNotV : h ∉ D ∪ spec.nbrs st.C) (hDlt : D.card < d_max) (val : ZMod 2) :
    Nonempty (DelayerState spec s_max d_max y (G_cur.subst h val) (insert h D)) := by
  set V := D ∪ spec.nbrs st.C
  set E0 := boundaryPins spec V st.C
  let D' : Finset (Fin m) := insert h D
  have hDsub : D ⊆ D' := Finset.subset_insert h D
  have hhNotD : h ∉ D := fun hhD => hhNotV (Finset.mem_union_left _ hhD)
  have hD'card : D'.card = D.card + 1 := Finset.card_insert_of_notMem hhNotD
  have hD'le : D'.card ≤ d_max := by omega
  have hCbd' : 4 * (spec.nbrs st.C \ D').card ≤ 11 * st.C.card := by
    have hsub : spec.nbrs st.C \ D' ⊆ spec.nbrs st.C \ D :=
      Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hDsub
    have := Finset.card_le_card hsub
    have := st.hClosed.2.1
    omega
  obtain ⟨C', hCsub, hClosed'⟩ :=
    exists_closedSet_superset spec hExp D' (by omega) st.C st.hClosed.1 hCbd'
  set V' := D' ∪ spec.nbrs C' with hV'def
  set E0' := boundaryPins spec V' C' with hE0'def
  have hVsub : V ⊆ V' :=
    Finset.union_subset_union hDsub (Finset.biUnion_subset_biUnion_of_subset_left _ hCsub)
  have hhV' : h ∈ V' := Finset.mem_union_left _ (Finset.mem_insert_self h D)
  -- Construct `σ'` fixing `V` to `st.σ`, setting `σ' h = val`, and satisfying every `i ∈ C'`!
  let σ₀ : Fin m → ZMod 2 := Function.update st.σ h val
  have hpeel : ∀ W : Finset (Fin N), W ⊆ C' \ st.C → 1 ≤ W.card →
      W.card < (spec.uniqueVars W \ insert h V).card := by
    intro W hWsub hW1
    have hWdisj : Disjoint W st.C :=
      Finset.disjoint_left.mpr fun i hiW hiC => (Finset.mem_sdiff.mp (hWsub hiW)).2 hiC
    have hWle : W.card ≤ s_max / 2 :=
      (Finset.card_le_card (hWsub.trans Finset.sdiff_subset)).trans hClosed'.1
    have hexp := st.hClosed.2.2 W hWdisj hW1 hWle
    exact uniqueVars_sdiff_insert_gt_of_exp spec W V h hW1 hexp
  obtain ⟨σ', hσ'fixed, hσ'diff⟩ := goldreich4_peel_satisfy spec (insert h V) y σ₀ (C' \ st.C) hpeel
  have hσ'h : σ' h = val := by
    rw [hσ'fixed h (Finset.mem_insert_self h V)]
    simp [σ₀]
  have hσ'V : ∀ v ∈ V, σ' v = st.σ v := by
    intro v hv
    rw [hσ'fixed v (Finset.mem_insert_of_mem hv)]
    have hvh : v ≠ h := fun heq => hhNotV (heq ▸ hv)
    simp [σ₀, hvh]
  have hSatC' : ∀ i ∈ C', spec.toPrinter.eval σ' i = y i := by
    intro i hiC'
    by_cases hiC : i ∈ st.C
    · have hEq : spec.toPrinter.eval σ' i = spec.toPrinter.eval st.σ i := by
        rw [spec.eval_eq, spec.eval_eq]
        have hv : ∀ v ∈ spec.vars i, σ' v = st.σ v := fun v hv =>
          hσ'V v (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hiC, hv⟩))
        rw [hv _ (by simp [Goldreich4Spec.vars]), hv _ (by simp [Goldreich4Spec.vars]),
            hv _ (by simp [Goldreich4Spec.vars]), hv _ (by simp [Goldreich4Spec.vars])]
      rw [hEq]
      exact st.hSatC i hiC
    · exact hσ'diff i (Finset.mem_sdiff.mpr ⟨hiC', hiC⟩)
  -- Upgrade `rep`, `alive`, `holds`!
  let alive' : Fin N → Prop := fun j => st.alive j ∧ st.rep (spec.b j) ≠ h ∧ st.rep (spec.c j) ≠ h
  let holds' : (Fin m → ZMod 2) → Prop := fun x => st.holds x ∧ x h = val
  have hs2 : 2 ≤ s_max := by omega
  have hRepIn' : ∀ u ∈ V', st.rep u ∈ V' := by
    intro u huV'
    by_cases huV : u ∈ V
    · exact hVsub (st.hRepIn u huV)
    · exact (e0Reach_upgrade spec hClosed' hs2 hDsub hCsub (st.hRepOut u huV).2).1.mp huV'
  have hRepOut' : ∀ u ∉ V', st.rep u ∉ V' ∧ E0Reach spec V' E0' u (st.rep u) := by
    intro u huNotV'
    have huNotV : u ∉ V := fun huV => huNotV' (hVsub huV)
    have hup := e0Reach_upgrade spec hClosed' hs2 hDsub hCsub (st.hRepOut u huNotV).2
    exact ⟨fun hrepV' => huNotV' (hup.1.mpr hrepV'), hup.2 huNotV'⟩
  have hAliveOut' : ∀ j : Fin N, j ∉ C' → j ∉ E0' → alive' j := by
    intro j hjC' hjE0'
    have hjC : j ∉ st.C := fun hc => hjC' (hCsub hc)
    have hbjNotV' : spec.b j ∉ V' := fun hb => hjE0' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjC', Or.inl hb⟩)
    have hcjNotV' : spec.c j ∉ V' := fun hc => hjE0' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjC', Or.inr hc⟩)
    have hjE0 : j ∉ E0 := fun hjE0 => by
      rcases (Finset.mem_filter.mp hjE0).2.2 with hb | hc
      · exact hbjNotV' (hVsub hb)
      · exact hcjNotV' (hVsub hc)
    exact ⟨st.hAliveOut j hjC hjE0,
      fun heq => (hRepOut' _ hbjNotV').1 (heq ▸ hhV'),
      fun heq => (hRepOut' _ hcjNotV').1 (heq ▸ hhV')⟩
  have hQuadTrack' : ∀ j : Fin N,
      (alive' j → st.rep (spec.b j) ≠ st.rep (spec.c j) ∧
        ∀ a c : Fin m, a < c →
          (G_cur.subst h val).quad j a c =
            if (a = st.rep (spec.b j) ∧ c = st.rep (spec.c j)) ∨
               (a = st.rep (spec.c j) ∧ c = st.rep (spec.b j)) then 1 else 0) ∧
      (¬ alive' j → ∀ a c : Fin m, a < c → (G_cur.subst h val).quad j a c = 0) := by
    intro j
    constructor
    · intro hAl'
      refine ⟨((st.hQuadTrack j).1 hAl'.1).1, fun a c hac => ?_⟩
      unfold QuadPrinter.subst; dsimp only
      by_cases hah : a = h ∨ c = h
      · simp only [hah, ↓reduceIte]
        have hnot : ¬ ((a = st.rep (spec.b j) ∧ c = st.rep (spec.c j)) ∨
            (a = st.rep (spec.c j) ∧ c = st.rep (spec.b j))) := by
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rcases hah with heq | heq
          · exact hAl'.2.1 heq
          · exact hAl'.2.2 heq
          · exact hAl'.2.2 heq
          · exact hAl'.2.1 heq
        simp [hnot]
      · simp only [hah, ↓reduceIte]
        exact ((st.hQuadTrack j).1 hAl'.1).2 a c hac
    · intro hNot a c hac
      unfold QuadPrinter.subst; dsimp only
      by_cases hah : a = h ∨ c = h
      · simp [hah]
      · simp only [hah, ↓reduceIte]
        by_cases hAl : st.alive j
        · rw [((st.hQuadTrack j).1 hAl).2 a c hac]
          have hhit : st.rep (spec.b j) = h ∨ st.rep (spec.c j) = h := by
            by_contra hnone; push Not at hnone
            exact hNot ⟨hAl, hnone.1, hnone.2⟩
          have hnot : ¬ ((a = st.rep (spec.b j) ∧ c = st.rep (spec.c j)) ∨
              (a = st.rep (spec.c j) ∧ c = st.rep (spec.b j))) := by
            rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rcases hhit with heq | heq
            · exact hah (Or.inl heq)
            · exact hah (Or.inr heq)
            · exact hah (Or.inr heq)
            · exact hah (Or.inl heq)
          simp [hnot]
        · exact (st.hQuadTrack j).2 hAl a c hac
  have hQuadNZ : ∀ (j : Fin N) (u v : Fin m), u ≠ v →
      (if u < v then G_cur.quad j u v else G_cur.quad j v u) ≠ 0 →
      st.alive j ∧
        ((u = st.rep (spec.b j) ∧ v = st.rep (spec.c j)) ∨
         (u = st.rep (spec.c j) ∧ v = st.rep (spec.b j))) := by
    intro j u v huv hnz
    by_cases hAl : st.alive j
    · refine ⟨hAl, ?_⟩
      by_contra hnot
      have h0 : (if u < v then G_cur.quad j u v else G_cur.quad j v u) = 0 := by
        by_cases hlt : u < v
        · simp only [hlt, ↓reduceIte, ((st.hQuadTrack j).1 hAl).2 _ _ hlt, hnot]
        · have hgt : v < u := lt_of_le_of_ne (not_lt.mp hlt) huv.symm
          have hnot' : ¬ ((v = st.rep (spec.b j) ∧ u = st.rep (spec.c j)) ∨
              (v = st.rep (spec.c j) ∧ u = st.rep (spec.b j))) := by tauto
          simp only [hlt, ↓reduceIte, ((st.hQuadTrack j).1 hAl).2 _ _ hgt, hnot']
      exact hnz h0
    · exfalso; apply hnz
      by_cases hlt : u < v
      · simp only [hlt, ↓reduceIte]; exact (st.hQuadTrack j).2 hAl _ _ hlt
      · have hgt : v < u := lt_of_le_of_ne (not_lt.mp hlt) huv.symm
        simp only [hlt, ↓reduceIte]; exact (st.hQuadTrack j).2 hAl _ _ hgt
  have hE0'_unique_in_V' : ∀ j ∈ E0', ∀ u ∈ spec.vars j, ∀ v ∈ spec.vars j,
      u ∈ V' → v ∈ V' → u = v := by
    intro j hjE0' u huS v hvS huV' hvV'
    by_contra huv
    have hcard3 := (boundaryPin_vars_outside_card spec hClosed' hs2 hjE0').1
    rw [← hV'def] at hcard3
    have hsub : spec.vars j \ V' ⊆ ((spec.vars j).erase u).erase v := by
      intro w hw
      rcases Finset.mem_sdiff.mp hw with ⟨hwS, hwNotV'⟩
      refine Finset.mem_erase.mpr ⟨fun h => hwNotV' (h ▸ hvV'),
        Finset.mem_erase.mpr ⟨fun h => hwNotV' (h ▸ huV'), hwS⟩⟩
    have hvEr : v ∈ (spec.vars j).erase u := Finset.mem_erase.mpr ⟨Ne.symm huv, hvS⟩
    have hle2 : (spec.vars j \ V').card ≤ 2 := by
      calc (spec.vars j \ V').card
          ≤ (((spec.vars j).erase u).erase v).card := Finset.card_le_card hsub
        _ = ((spec.vars j).erase u).card - 1 := Finset.card_erase_of_mem hvEr
        _ = (spec.vars j).card - 1 - 1 := by rw [Finset.card_erase_of_mem huS]
        _ = 2 := by rw [spec.card_vars j]
    omega
  have hRepV'_iff : ∀ w, st.rep w ∈ V' ↔ w ∈ V' := fun w => by
    by_cases hwV : w ∈ V
    · exact ⟨fun _ => hVsub hwV, fun _ => hVsub (st.hRepIn w hwV)⟩
    · exact (e0Reach_upgrade spec hClosed' hs2 hDsub hCsub (st.hRepOut w hwV).2).1.symm
  have hLinTrack' : ∀ (j : Fin N) (a : Fin m), (G_cur.subst h val).lin j a ≠ 0 →
      (a ∈ V' ∧
        ((j ∈ C' ∨ j ∈ E0' ∨ spec.a₁ j ∈ V' ∨ spec.a₂ j ∈ V') ∧
         (j ∈ E0' → alive' j ∧ (a = st.rep (spec.b j) ∨ a = st.rep (spec.c j))))) ∨
      (a ∉ V' ∧
        ∃ u ∈ spec.vars j, u ∉ V' ∧ E0Reach spec V' E0' u a ∧
          (alive' j → u = spec.a₁ j ∨ u = spec.a₂ j ∨ a = st.rep (spec.b j) ∨ a = st.rep (spec.c j))) := by
    intro j a hnz
    unfold QuadPrinter.subst at hnz; dsimp only at hnz
    by_cases hah : a = h
    · simp [hah] at hnz
    · simp only [hah, ↓reduceIte] at hnz
      have hdisj : G_cur.lin j a ≠ 0 ∨
          (if h < a then G_cur.quad j h a else G_cur.quad j a h) ≠ 0 := by
        by_contra hall; push Not at hall
        rw [hall.1, hall.2] at hnz; simp at hnz
      by_cases haV' : a ∈ V'
      · left
        refine ⟨haV', ?_, ?_⟩
        · rcases hdisj with haL | hhaQ
          · rcases st.hLinTrack j a haL with ⟨_, h1, _⟩ | ⟨_, u, huS, _, huR, _⟩
            · rcases h1 with hjC | hjE0 | ha1 | ha2
              · exact Or.inl (hCsub hjC)
              · by_cases hjC' : j ∈ C'
                · exact Or.inl hjC'
                · refine Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjC', ?_⟩))
                  rcases (Finset.mem_filter.mp hjE0).2.2 with hb | hc
                  · exact Or.inl (hVsub hb)
                  · exact Or.inr (hVsub hc)
              · exact Or.inr (Or.inr (Or.inl (hVsub ha1)))
              · exact Or.inr (Or.inr (Or.inr (hVsub ha2)))
            · have huV' : u ∈ V' :=
                (e0Reach_upgrade spec hClosed' hs2 hDsub hCsub huR).1.mpr haV'
              simp only [Goldreich4Spec.vars, Finset.mem_insert, Finset.mem_singleton] at huS
              rcases huS with rfl | rfl | rfl | rfl
              · exact Or.inr (Or.inr (Or.inl huV'))
              · exact Or.inr (Or.inr (Or.inr huV'))
              · by_cases hjC' : j ∈ C'
                · exact Or.inl hjC'
                · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjC', Or.inl huV'⟩))
              · by_cases hjC' : j ∈ C'
                · exact Or.inl hjC'
                · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjC', Or.inr huV'⟩))
          · obtain ⟨_, hmatch⟩ := hQuadNZ j h a (Ne.symm hah) hhaQ
            have hbcV' : spec.b j ∈ V' ∨ spec.c j ∈ V' := by
              rcases hmatch with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact Or.inl ((hRepV'_iff _).mp (h1 ▸ hhV'))
              · exact Or.inr ((hRepV'_iff _).mp (h1 ▸ hhV'))
            by_cases hjC' : j ∈ C'
            · exact Or.inl hjC'
            · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjC', hbcV'⟩))
        · intro hjE0'
          rcases hdisj with haL | hhaQ
          · have hnotA12 : spec.a₁ j ∉ V' ∧ spec.a₂ j ∉ V' := by
              have hbc := (Finset.mem_filter.mp hjE0').2.2
              have hdj := spec.hDistinct j
              constructor
              · intro ha1V'
                rcases hbc with hbV' | hcV'
                · exact hdj.2.1 (hE0'_unique_in_V' j hjE0' _ (by simp [Goldreich4Spec.vars])
                    _ (by simp [Goldreich4Spec.vars]) ha1V' hbV')
                · exact hdj.2.2.1 (hE0'_unique_in_V' j hjE0' _ (by simp [Goldreich4Spec.vars])
                    _ (by simp [Goldreich4Spec.vars]) ha1V' hcV')
              · intro ha2V'
                rcases hbc with hbV' | hcV'
                · exact hdj.2.2.2.1 (hE0'_unique_in_V' j hjE0' _ (by simp [Goldreich4Spec.vars])
                    _ (by simp [Goldreich4Spec.vars]) ha2V' hbV')
                · exact hdj.2.2.2.2.1 (hE0'_unique_in_V' j hjE0' _ (by simp [Goldreich4Spec.vars])
                    _ (by simp [Goldreich4Spec.vars]) ha2V' hcV')
            have hjNotC' : j ∉ C' := (Finset.mem_filter.mp hjE0').2.1
            have hjNotC : j ∉ st.C := fun hc => hjNotC' (hCsub hc)
            have hAliveFromPair : st.alive j → (a = st.rep (spec.b j) ∨ a = st.rep (spec.c j)) →
                alive' j := fun hAl habc => by
              refine ⟨hAl, ?_, ?_⟩
              · rcases habc with h1 | h1
                · exact h1 ▸ hah
                · intro hbh
                  have hbV' : spec.b j ∈ V' := (hRepV'_iff _).mp (hbh ▸ hhV')
                  have hcV' : spec.c j ∈ V' := (hRepV'_iff _).mp (h1 ▸ haV')
                  exact (spec.hDistinct j).2.2.2.2.2 (hE0'_unique_in_V' j hjE0' _ (by simp [Goldreich4Spec.vars])
                    _ (by simp [Goldreich4Spec.vars]) hbV' hcV')
              · rcases habc with h1 | h1
                · intro hch
                  have hbV' : spec.b j ∈ V' := (hRepV'_iff _).mp (h1 ▸ haV')
                  have hcV' : spec.c j ∈ V' := (hRepV'_iff _).mp (hch ▸ hhV')
                  exact (spec.hDistinct j).2.2.2.2.2 (hE0'_unique_in_V' j hjE0' _ (by simp [Goldreich4Spec.vars])
                    _ (by simp [Goldreich4Spec.vars]) hbV' hcV')
                · exact h1 ▸ hah
            rcases st.hLinTrack j a haL with ⟨_, h1, hE0⟩ | ⟨_, u, huS, huNotV, huR, huAl⟩
            · have hjE0 : j ∈ E0 := by
                rcases h1 with hc | he0 | ha1 | ha2
                · exact (hjNotC hc).elim
                · exact he0
                · exact (hnotA12.1 (hVsub ha1)).elim
                · exact (hnotA12.2 (hVsub ha2)).elim
              obtain ⟨hAl, habc⟩ := hE0 hjE0
              exact ⟨hAliveFromPair hAl habc, habc⟩
            · have huV' : u ∈ V' :=
                (e0Reach_upgrade spec hClosed' hs2 hDsub hCsub huR).1.mpr haV'
              have hjNotE0 : j ∉ E0 := by
                intro hjE0
                rcases (Finset.mem_filter.mp hjE0).2.2 with hbV | hcV
                · have hEq := hE0'_unique_in_V' j hjE0' u huS (spec.b j) (by simp [Goldreich4Spec.vars])
                    huV' (hVsub hbV)
                  exact huNotV (hEq ▸ hbV)
                · have hEq := hE0'_unique_in_V' j hjE0' u huS (spec.c j) (by simp [Goldreich4Spec.vars])
                    huV' (hVsub hcV)
                  exact huNotV (hEq ▸ hcV)
              have hAl : st.alive j := st.hAliveOut j hjNotC hjNotE0
              have habc : a = st.rep (spec.b j) ∨ a = st.rep (spec.c j) := by
                rcases huAl hAl with h | h | h | h
                · exact (hnotA12.1 (h ▸ huV')).elim
                · exact (hnotA12.2 (h ▸ huV')).elim
                · exact Or.inl h
                · exact Or.inr h
              exact ⟨hAliveFromPair hAl habc, habc⟩
          · exfalso
            obtain ⟨_, hmatch⟩ := hQuadNZ j h a (Ne.symm hah) hhaQ
            have hbV' : spec.b j ∈ V' := by
              rcases hmatch with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact (hRepV'_iff _).mp (h1 ▸ hhV')
              · exact (hRepV'_iff _).mp (h2 ▸ haV')
            have hcV' : spec.c j ∈ V' := by
              rcases hmatch with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact (hRepV'_iff _).mp (h2 ▸ haV')
              · exact (hRepV'_iff _).mp (h1 ▸ hhV')
            exact (spec.hDistinct j).2.2.2.2.2 (hE0'_unique_in_V' j hjE0' _ (by simp [Goldreich4Spec.vars])
              _ (by simp [Goldreich4Spec.vars]) hbV' hcV')
      · right
        have haNotV : a ∉ V := fun haV => haV' (hVsub haV)
        refine ⟨haV', ?_⟩
        rcases hdisj with haL | hhaQ
        · rcases st.hLinTrack j a haL with ⟨haV, _⟩ | ⟨_, u, huS, _, huR, huAl⟩
          · exact (haNotV haV).elim
          · have hup := e0Reach_upgrade spec hClosed' hs2 hDsub hCsub huR
            have huNotV' : u ∉ V' := fun huV' => haV' (hup.1.mp huV')
            exact ⟨u, huS, huNotV', hup.2 huNotV', fun hAl' => huAl hAl'.1⟩
        · obtain ⟨_, hmatch⟩ := hQuadNZ j h a (Ne.symm hah) hhaQ
          have hnotAl' : ¬ alive' j := by
            intro hAl'
            rcases hmatch with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hAl'.2.1 h1.symm
            · exact hAl'.2.2 h1.symm
          rcases hmatch with ⟨_, h2⟩ | ⟨_, h2⟩
          · have hcNotV' : spec.c j ∉ V' := fun hcV' => haV' (h2 ▸ hRepIn' _ hcV')
            exact ⟨spec.c j, by simp [Goldreich4Spec.vars], hcNotV',
              h2 ▸ (hRepOut' _ hcNotV').2, fun h => (hnotAl' h).elim⟩
          · have hbNotV' : spec.b j ∉ V' := fun hbV' => haV' (h2 ▸ hRepIn' _ hbV')
            exact ⟨spec.b j, by simp [Goldreich4Spec.vars], hbNotV',
              h2 ▸ (hRepOut' _ hbNotV').2, fun h => (hnotAl' h).elim⟩
  exact ⟨⟨C', hClosed', hD'le, st.rep, alive', holds', σ', hRepIn', hRepOut',
    hAliveOut', hQuadTrack', hLinTrack',
    fun x hx => by rw [G_cur.eval_subst h val x hx.2, st.hEval x hx.1],
    fun x hxV' hxAll' => by
      have hxV : ∀ v ∈ V, x v = st.σ v := fun v hv => by rw [hxV' v (hVsub hv), hσ'V v hv]
      have hxAll : ∀ i ∈ st.C ∪ E0, spec.toPrinter.eval x i = y i := by
        intro i hi
        rcases Finset.mem_union.mp hi with hiC | hiE0
        · exact hxAll' i (Finset.mem_union_left _ (hCsub hiC))
        · by_cases hiC' : i ∈ C'
          · exact hxAll' i (Finset.mem_union_left _ hiC')
          · refine hxAll' i (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiC', ?_⟩))
            rcases (Finset.mem_filter.mp hiE0).2.2 with hb | hc
            · exact Or.inl (hVsub hb)
            · exact Or.inr (hVsub hc)
      exact ⟨st.hEntails x hxV hxAll, by rw [hxV' h hhV', hσ'h]⟩,
    hSatC'⟩⟩

/-- Root `DelayerState` at `D = ∅`, `C = ∅`, `G_cur = spec.toPrinter`. -/
private theorem delayerState_root {m N Δ_Q s_max d_max : ℕ}
    (spec : Goldreich4Spec m N Δ_Q) (hExp : IsGoldreich4BoundaryExpander spec s_max)
    (y : Fin N → ZMod 2) :
    Nonempty (DelayerState spec s_max d_max y spec.toPrinter ∅) := by
  refine ⟨⟨∅, empty_isClosedSet spec hExp, Nat.zero_le d_max, id, fun _ => True,
    fun _ => True, fun _ => 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro u hu; exact hu
  · intro u hu; exact ⟨hu, .refl⟩
  · intro _ _ _; trivial
  · intro j
    refine ⟨fun _ => ⟨(spec.hDistinct j).2.2.2.2.2, fun a c hac => ?_⟩, fun h => (h trivial).elim⟩
    rfl
  · intro j a hnz
    have hVemp : (∅ : Finset (Fin m)) ∪ spec.nbrs ∅ = ∅ := by simp [Goldreich4Spec.nbrs]
    right
    rw [hVemp]
    refine ⟨Finset.notMem_empty a, a, ?_, Finset.notMem_empty a, .refl, ?_⟩
    · have ha12 : a = spec.a₁ j ∨ a = spec.a₂ j := by
        by_contra hnot; push Not at hnot
        simp [Goldreich4Spec.toPrinter, goldreich4Printer, hnot.1, hnot.2] at hnz
      rcases ha12 with rfl | rfl <;> simp [Goldreich4Spec.vars]
    · intro _
      have ha12 : a = spec.a₁ j ∨ a = spec.a₂ j := by
        by_contra hnot; push Not at hnot
        simp [Goldreich4Spec.toPrinter, goldreich4Printer, hnot.1, hnot.2] at hnz
      rcases ha12 with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  · intro _ _; rfl
  · intro _ _ _; trivial
  · intro _ hi; exact (Finset.notMem_empty _ hi).elim

/-- **Prover–Delayer Inductive Potential Theorem (`delayer_twoXorCollapseTree_leaves`):**
Any `TwoXorCollapseTree G_cur y` starting from a valid `DelayerState` at `D` MUST have at least
`2 ^ (d_max - D.card)` leaves AND split depth at least `d_max - D.card`! -/
private theorem delayer_twoXorCollapseTree_leaves {m N Δ_Q s_max d_max : ℕ}
    (spec : Goldreich4Spec m N Δ_Q) (hExp : IsGoldreich4BoundaryExpander spec s_max)
    (hd : 16 * d_max ≤ s_max) (hdQ : 23 * Δ_Q * d_max + 2 ≤ s_max / 2)
    {y : Fin N → ZMod 2} {G_cur : QuadPrinter m N}
    (tree : TwoXorCollapseTree G_cur y) :
    ∀ {D : Finset (Fin m)}, DelayerState spec s_max d_max y G_cur D →
      2 ^ (d_max - D.card) ≤ tree.leaves ∧ d_max - D.card ≤ tree.splitDepth := by
  induction tree with
  | leaf cert =>
    intro D st
    exact (delayerState_no_beamNull spec hExp hd hdQ st cert).elim
  | subst2xor _ _ _ _ cert _ ih =>
    intro D st
    obtain ⟨st'⟩ := delayerState_step_substXor spec hExp hd hdQ st cert
    simpa [TwoXorCollapseTree.leaves, TwoXorCollapseTree.splitDepth] using ih st'
  | branch h left right ih0 ih1 =>
    intro D st
    by_cases hhV : h ∈ D ∪ spec.nbrs st.C
    · obtain ⟨st'⟩ := delayerState_step_subst_in spec hExp hd hdQ st hhV
      rcases f2_eq_zero_or_one (st.σ h) with h0 | h1
      · rw [h0] at st'
        have hres := ih0 st'
        have hpos := right.leaves_pos
        simp only [TwoXorCollapseTree.leaves, TwoXorCollapseTree.splitDepth]
        exact ⟨by omega, by omega⟩
      · rw [h1] at st'
        have hres := ih1 st'
        have hpos := left.leaves_pos
        simp only [TwoXorCollapseTree.leaves, TwoXorCollapseTree.splitDepth]
        exact ⟨by omega, by omega⟩
    · by_cases hDlt : D.card < d_max
      · obtain ⟨st0⟩ := delayerState_step_subst_out spec hExp hd hdQ st hhV hDlt 0
        obtain ⟨st1⟩ := delayerState_step_subst_out spec hExp hd hdQ st hhV hDlt 1
        have hhNotD : h ∉ D := fun hhD => hhV (Finset.mem_union_left _ hhD)
        have hcard : (insert h D).card = D.card + 1 := Finset.card_insert_of_notMem hhNotD
        have hres0 := ih0 st0
        have hres1 := ih1 st1
        rw [hcard] at hres0 hres1
        have hsub : d_max - D.card = (d_max - (D.card + 1)) + 1 := by omega
        simp only [TwoXorCollapseTree.leaves, TwoXorCollapseTree.splitDepth]
        constructor
        · rw [hsub, pow_succ]
          omega
        · omega
      · have hzero : d_max - D.card = 0 := by omega
        rw [hzero, pow_zero]
        have hpos0 := left.leaves_pos
        have hpos1 := right.leaves_pos
        simp only [TwoXorCollapseTree.leaves, TwoXorCollapseTree.splitDepth]
        exact ⟨by omega, Nat.zero_le _⟩

/-- **UNCONDITIONAL EXPONENTIAL LOWER BOUND FOR `TwoXorCollapseTree` ON EXPANDING `Goldreich4`:**
Every `TwoXorCollapseTree` refuting a `(s_max, 23/8)` boundary-expanding `Goldreich4` printer
with max quadratic degree `Δ_Q` MUST have at least `2 ^ d_max` leaves and split depth at least
`d_max`, for EVERY `d_max` satisfying `16 * d_max ≤ s_max` and `23 * Δ_Q * d_max + 2 ≤ s_max / 2`!
In particular, for constant `Δ_Q` and linear `s_max = Ω(m)`, **BOTH** tree size `2^{Ω(m)}` AND
branching depth `Ω(m)` are UNCONDITIONALLY forced! -/
theorem twoXorCollapseTree_exp_lower {m N Δ_Q s_max d_max : ℕ}
    (spec : Goldreich4Spec m N Δ_Q) (hExp : IsGoldreich4BoundaryExpander spec s_max)
    (hd : 16 * d_max ≤ s_max) (hdQ : 23 * Δ_Q * d_max + 2 ≤ s_max / 2)
    (y : Fin N → ZMod 2) (tree : TwoXorCollapseTree spec.toPrinter y) :
    2 ^ d_max ≤ tree.leaves ∧ d_max ≤ tree.splitDepth := by
  obtain ⟨st0⟩ := delayerState_root (d_max := d_max) spec hExp y
  simpa using delayer_twoXorCollapseTree_leaves spec hExp hd hdQ tree st0

/-- **UNCONDITIONAL EXPONENTIAL LOWER BOUND FOR `BeamAvoidFloor.SplitBranchTree` ON EXPANDING
`Goldreich4`:**
Direct corollary of `twoXorCollapseTree_exp_lower` via `splitBranchToTwoXor`! Every
`BeamAvoidFloor.SplitBranchTree` refuting a boundary-expanding `Goldreich4` printer has
`2 ^ d_max ≤ tree.leaves ∧ d_max ≤ tree.depth` — formally explaining the empirical
`T(m) ≈ 2.0 · 2^{0.0808 m}` percolation cliff and linear `≈ 0.12 m` depth measured on
`Goldreich4_Unif` in Wave 19! -/
theorem splitBranchTree_exp_lower {m N Δ_Q s_max d_max : ℕ}
    (spec : Goldreich4Spec m N Δ_Q) (hExp : IsGoldreich4BoundaryExpander spec s_max)
    (hd : 16 * d_max ≤ s_max) (hdQ : 23 * Δ_Q * d_max + 2 ≤ s_max / 2)
    (y : Fin N → ZMod 2) (tree : SplitBranchTree spec.toPrinter y) :
    2 ^ d_max ≤ tree.leaves ∧ d_max ≤ tree.depth := by
  have h := twoXorCollapseTree_exp_lower spec hExp hd hdQ y (splitBranchToTwoXor tree)
  rwa [splitBranchToTwoXor_leaves, splitBranchToTwoXor_splitDepth] at h

/-! ### 3D. Non-Vacuous Probabilistic Existence of Stretching Boundary-Expanding `Goldreich4` Printers -/

/-- Elementary factorial lower bound: `2 ^ (j - 1) ≤ j!` for all `j ≥ 1`. -/
private theorem two_pow_pred_le_factorial (j : ℕ) (hj : 1 ≤ j) : 2 ^ (j - 1) ≤ j.factorial := by
  induction j with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      have hprev := ih (by omega)
      simp only [Nat.add_sub_cancel] at hprev ⊢
      rw [pow_succ, Nat.factorial_succ]
      have h2 : 2 ≤ m + 1 + 1 := by omega
      calc 2 ^ m * 2 ≤ (m + 1).factorial * 2 := Nat.mul_le_mul_right 2 hprev
        _ = 2 * (m + 1).factorial := mul_comm _ _
        _ ≤ (m + 1 + 1) * (m + 1).factorial := Nat.mul_le_mul_right _ h2

/-- Geometric sum upper bound: `∑ i ∈ range r, (1 / 2 : ℝ) ^ i ≤ 2`. -/
private theorem sum_half_pow_le_two (r : ℕ) :
    ∑ i ∈ Finset.range r, (1 / 2 : ℝ) ^ i ≤ 2 := by
  have hclosed : ∀ n : ℕ, ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i = 2 - 2 * (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [hclosed r]
  have hnonneg : (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ r := by positivity
  linarith

/-- Geometric sum upper bound for quarter powers starting at `2`:
`∑ s ∈ Finset.Icc 2 n, (1 / 4 : ℝ) ^ s ≤ 1 / 12`. -/
private theorem sum_quarter_pow_Icc_le (n : ℕ) :
    ∑ s ∈ Finset.Icc 2 n, (1 / 4 : ℝ) ^ s ≤ 1 / 12 := by
  have hclosed : ∀ k : ℕ,
      ∑ i ∈ Finset.range k, (1 / 4 : ℝ) ^ (i + 2) = (1 / 12 : ℝ) - (1 / 12 : ℝ) * (1 / 4 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => norm_num
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, pow_succ, pow_succ]
      ring
  by_cases hn : n < 2
  · have hemp : Finset.Icc 2 n = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    norm_num
  · have hbij : ∑ s ∈ Finset.Icc 2 n, (1 / 4 : ℝ) ^ s =
        ∑ i ∈ Finset.range (n - 1), (1 / 4 : ℝ) ^ (i + 2) := by
      refine Finset.sum_nbij' (fun s => s - 2) (fun i => i + 2) ?_ ?_ ?_ ?_ ?_
      · intro s hs; simp only [Finset.mem_Icc] at hs; simp only [Finset.mem_range]; omega
      · intro i hi; simp only [Finset.mem_range] at hi; simp only [Finset.mem_Icc]; omega
      · intro s hs; simp only [Finset.mem_Icc] at hs; omega
      · intro i _; omega
      · intro s hs; simp only [Finset.mem_Icc] at hs; congr 1; omega
    rw [hbij, hclosed (n - 1)]
    have hnn : (0 : ℝ) ≤ (1 / 12 : ℝ) * (1 / 4 : ℝ) ^ (n - 1) := by positivity
    linarith

/-- Elementary Stirling-free bound: `r ^ r ≤ 3 ^ r * r!` for every `r : ℕ`. -/
private theorem pow_le_three_pow_mul_factorial (r : ℕ) : r ^ r ≤ 3 ^ r * r.factorial := by
  have hstep : ∀ n : ℕ, 1 ≤ n → ((n + 1 : ℝ) ^ n) ≤ 3 * (n : ℝ) ^ n := by
    intro n hn
    have hbin : ((1 : ℝ) + (n : ℝ)) ^ n =
        ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (n : ℝ) ^ (n - j) := by
      rw [add_pow]
      refine Finset.sum_congr rfl fun j _ => by simp [mul_comm]
    have hsplit : ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (n : ℝ) ^ (n - j) =
        (n : ℝ) ^ n + ∑ j ∈ Finset.Icc 1 n, (n.choose j : ℝ) * (n : ℝ) ^ (n - j) := by
      rw [Finset.sum_range_eq_add_Ico _ (by omega)]
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
      rfl
    have hterm : ∀ j ∈ Finset.Icc 1 n,
        (n.choose j : ℝ) * (n : ℝ) ^ (n - j) ≤ (n : ℝ) ^ n * (1 / 2 : ℝ) ^ (j - 1) := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
      have hnat : n.choose j * 2 ^ (j - 1) ≤ n ^ j := by
        calc n.choose j * 2 ^ (j - 1)
            ≤ n.choose j * j.factorial := Nat.mul_le_mul_left _ (two_pow_pred_le_factorial j hj1)
          _ = j.factorial * n.choose j := mul_comm _ _
          _ = n.descFactorial j := (Nat.descFactorial_eq_factorial_mul_choose n j).symm
          _ ≤ n ^ j := Nat.descFactorial_le_pow n j
      have hreal : (n.choose j : ℝ) * (2 : ℝ) ^ (j - 1) ≤ (n : ℝ) ^ j := by exact_mod_cast hnat
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (j - 1) := by positivity
      have hdiv : (n.choose j : ℝ) ≤ (n : ℝ) ^ j / (2 : ℝ) ^ (j - 1) :=
        (le_div_iff₀ hpos).mpr hreal
      have hpow : (n : ℝ) ^ j * (n : ℝ) ^ (n - j) = (n : ℝ) ^ n := by
        rw [← pow_add, Nat.add_sub_of_le hjn]
      calc (n.choose j : ℝ) * (n : ℝ) ^ (n - j)
          ≤ ((n : ℝ) ^ j / (2 : ℝ) ^ (j - 1)) * (n : ℝ) ^ (n - j) :=
            mul_le_mul_of_nonneg_right hdiv (by positivity)
        _ = ((n : ℝ) ^ j * (n : ℝ) ^ (n - j)) * (1 / (2 : ℝ) ^ (j - 1)) := by ring
        _ = (n : ℝ) ^ n * (1 / 2 : ℝ) ^ (j - 1) := by rw [hpow, one_div_pow]
    have hsum : ∑ j ∈ Finset.Icc 1 n, (n.choose j : ℝ) * (n : ℝ) ^ (n - j) ≤
        2 * (n : ℝ) ^ n := by
      calc ∑ j ∈ Finset.Icc 1 n, (n.choose j : ℝ) * (n : ℝ) ^ (n - j)
          ≤ ∑ j ∈ Finset.Icc 1 n, (n : ℝ) ^ n * (1 / 2 : ℝ) ^ (j - 1) :=
            Finset.sum_le_sum hterm
        _ = (n : ℝ) ^ n * ∑ j ∈ Finset.Icc 1 n, (1 / 2 : ℝ) ^ (j - 1) := by
            rw [← Finset.mul_sum]
        _ = (n : ℝ) ^ n * ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i := by
            congr 1
            refine Finset.sum_nbij' (fun j => j - 1) (fun i => i + 1) ?_ ?_ ?_ ?_ ?_
            · intro j hj; simp only [Finset.mem_Icc] at hj; simp only [Finset.mem_range]; omega
            · intro i hi; simp only [Finset.mem_range] at hi; simp only [Finset.mem_Icc]; omega
            · intro j hj; simp only [Finset.mem_Icc] at hj; omega
            · intro i _; omega
            · intro j _; rfl
        _ ≤ (n : ℝ) ^ n * 2 := mul_le_mul_of_nonneg_left (sum_half_pow_le_two n) (by positivity)
        _ = 2 * (n : ℝ) ^ n := mul_comm _ _
    have hcomm : ((n : ℝ) + 1) ^ n = ((1 : ℝ) + (n : ℝ)) ^ n := by ring
    linarith
  induction r with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => norm_num
    | succ m =>
      have hreal_ih : (((m + 1 : ℕ) : ℝ) ^ (m + 1)) ≤ (3 : ℝ) ^ (m + 1) * ((m + 1).factorial : ℝ) := by
        exact_mod_cast ih
      have hst := hstep (m + 1) (by omega)
      have hreal : (((m + 2 : ℕ) : ℝ) ^ (m + 2)) ≤ (3 : ℝ) ^ (m + 2) * ((m + 2).factorial : ℝ) := by
        have hcast : ((m + 2 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
        have hfac : ((m + 2).factorial : ℝ) = (((m + 1 : ℕ) : ℝ) + 1) * ((m + 1).factorial : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        rw [hcast, pow_succ, hfac, pow_succ]
        have hpos : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) + 1 := by positivity
        calc (((m + 1 : ℕ) : ℝ) + 1) ^ (m + 1) * (((m + 1 : ℕ) : ℝ) + 1)
            ≤ (3 * ((m + 1 : ℕ) : ℝ) ^ (m + 1)) * (((m + 1 : ℕ) : ℝ) + 1) :=
              mul_le_mul_of_nonneg_right hst hpos
          _ ≤ (3 * ((3 : ℝ) ^ (m + 1) * ((m + 1).factorial : ℝ))) * (((m + 1 : ℕ) : ℝ) + 1) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hreal_ih (by norm_num)) hpos
          _ = (3 : ℝ) ^ (m + 1) * 3 * ((((m + 1 : ℕ) : ℝ) + 1) * ((m + 1).factorial : ℝ)) := by ring
      exact_mod_cast hreal

/-- Elementary binomial upper bound: `(n.choose r : ℝ) ≤ (3 * n / r) ^ r` for all `r ≥ 1`. -/
private theorem choose_le_three_pow_div {n r : ℕ} (hr : 1 ≤ r) :
    (n.choose r : ℝ) ≤ (3 * (n : ℝ) / (r : ℝ)) ^ r := by
  have hnat : n.choose r * r ^ r ≤ (3 * n) ^ r := by
    calc n.choose r * r ^ r
        ≤ n.choose r * (3 ^ r * r.factorial) :=
          Nat.mul_le_mul_left _ (pow_le_three_pow_mul_factorial r)
      _ = 3 ^ r * (r.factorial * n.choose r) := by ring
      _ = 3 ^ r * n.descFactorial r := by rw [Nat.descFactorial_eq_factorial_mul_choose]
      _ ≤ 3 ^ r * n ^ r := Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow n r)
      _ = (3 * n) ^ r := by rw [mul_pow]
  have hreal : (n.choose r : ℝ) * (r : ℝ) ^ r ≤ (3 * (n : ℝ)) ^ r := by exact_mod_cast hnat
  have hpos : (0 : ℝ) < (r : ℝ) ^ r := by positivity
  rw [div_pow]
  exact (le_div_iff₀ hpos).mpr hreal

/-- Exact permutation-agreement upper bound (`card_perm_agree_le`):
At most `(M - F.card)!` permutations of `Fin M` agree with `φ` on a subset `F ⊆ Fin M`. -/
private theorem card_perm_agree_le {M : ℕ} (F : Finset (Fin M)) (φ : Fin M → Fin M) :
    ((Finset.univ : Finset (Equiv.Perm (Fin M))).filter fun π => ∀ x ∈ F, π x = φ x).card ≤
      (M - F.card).factorial := by
  classical
  set S := (Finset.univ : Finset (Equiv.Perm (Fin M))).filter fun π => ∀ x ∈ F, π x = φ x
  by_cases hne : S.Nonempty
  · obtain ⟨π₀, hπ₀⟩ := hne
    have hπ₀F : ∀ x ∈ F, π₀ x = φ x := (Finset.mem_filter.mp hπ₀).2
    let f : S → Equiv.Perm {x : Fin M // x ∉ F} := fun ⟨π, hπ⟩ =>
      let σ : Equiv.Perm (Fin M) := π₀⁻¹ * π
      have hfix : ∀ x ∈ F, σ x = x := fun x hx => by
        change π₀.symm (π x) = x
        rw [(Finset.mem_filter.mp hπ).2 x hx, ← hπ₀F x hx, Equiv.symm_apply_apply]
      { toFun := fun ⟨x, hx⟩ => ⟨σ x, fun hmem => hx (by
          have := hfix (σ x) hmem
          have hEq : σ (σ x) = σ x := this
          have hEq2 : σ x = x := σ.injective hEq
          rwa [hEq2] at hmem)⟩
        invFun := fun ⟨x, hx⟩ => ⟨σ⁻¹ x, fun hmem => hx (by
          have hEq : σ (σ.symm x) = σ.symm x := hfix (σ⁻¹ x) hmem
          rw [Equiv.apply_symm_apply] at hEq
          change σ.symm x ∈ F at hmem
          rwa [← hEq] at hmem)⟩
        left_inv := fun ⟨x, _⟩ => Subtype.ext (by simp [σ])
        right_inv := fun ⟨x, _⟩ => Subtype.ext (by simp [σ]) }
    have hf_inj : Function.Injective f := by
      rintro ⟨π₁, hπ₁⟩ ⟨π₂, hπ₂⟩ heq
      apply Subtype.ext
      apply Equiv.ext
      intro x
      by_cases hxF : x ∈ F
      · rw [(Finset.mem_filter.mp hπ₁).2 x hxF, (Finset.mem_filter.mp hπ₂).2 x hxF]
      · have hval := congrArg (fun e => (e ⟨x, hxF⟩).val) heq
        change π₀.symm (π₁ x) = π₀.symm (π₂ x) at hval
        exact π₀.symm.injective hval
    have hcard_le : Fintype.card S ≤ Fintype.card (Equiv.Perm {x : Fin M // x ∉ F}) :=
      Fintype.card_le_of_injective f hf_inj
    have hsub_card : Fintype.card {x : Fin M // x ∉ F} = M - F.card := by
      have h1 : Fintype.card {x : Fin M // x ∉ F} = (Finset.univ.filter fun x : Fin M => x ∉ F).card :=
        Fintype.card_subtype _
      rw [h1]
      have h2 : Finset.univ.filter (fun x : Fin M => x ∉ F) = Finset.univ \ F := by
        ext x; simp
      rw [h2, Finset.card_sdiff_of_subset (Finset.subset_univ F), Finset.card_univ, Fintype.card_fin]
    rw [Fintype.card_coe, Fintype.card_perm, hsub_card] at hcard_le
    exact hcard_le
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

/-- Inductive permutation image-avoidance bound on `F ⊔ U`. -/
private theorem card_perm_maps_into_aux {M : ℕ} (U : Finset (Fin M)) :
    ∀ (F A : Finset (Fin M)) (φ : Fin M → Fin M), Disjoint U F →
      ((Finset.univ : Finset (Equiv.Perm (Fin M))).filter
        fun π => (∀ x ∈ F, π x = φ x) ∧ (∀ u ∈ U, π u ∈ A)).card ≤
        (A \ F.image φ).card.descFactorial U.card * (M - (F.card + U.card)).factorial := by
  classical
  induction U using Finset.induction_on with
  | empty =>
    intro F A φ _
    simp only [Finset.notMem_empty, false_implies, implies_true, and_true, Finset.card_empty,
      Nat.descFactorial_zero, one_mul, add_zero]
    exact card_perm_agree_le F φ
  | @insert u₀ U hu₀U ih =>
    intro F A φ hDisj
    have hu₀NotF : u₀ ∉ F := Finset.disjoint_left.mp hDisj (Finset.mem_insert_self u₀ U)
    have hDisjU : Disjoint U F :=
      Finset.disjoint_left.mpr fun u hu => Finset.disjoint_left.mp hDisj (Finset.mem_insert_of_mem hu)
    set S := (Finset.univ : Finset (Equiv.Perm (Fin M))).filter
      fun π => (∀ x ∈ F, π x = φ x) ∧ (∀ u ∈ insert u₀ U, π u ∈ A)
    set B := A \ F.image φ
    have hmaps : ∀ π ∈ S, π u₀ ∈ B := by
      intro π hπ
      obtain ⟨_, hF, hU⟩ := Finset.mem_filter.mp hπ
      refine Finset.mem_sdiff.mpr ⟨hU u₀ (Finset.mem_insert_self _ _), fun him => ?_⟩
      rcases Finset.mem_image.mp him with ⟨x, hxF, hxEq⟩
      have hEq : π u₀ = π x := by rw [hF x hxF, hxEq]
      exact hu₀NotF (π.injective hEq ▸ hxF)
    have hpart : S.card = ∑ v ∈ B, (S.filter fun π => π u₀ = v).card :=
      Finset.card_eq_sum_card_fiberwise hmaps
    rw [hpart]
    cases hB : B.card with
    | zero =>
      have hBemp : B = ∅ := Finset.card_eq_zero.mp hB
      simp [hBemp]
    | succ k =>
      have hfiber : ∀ v ∈ B, (S.filter fun π => π u₀ = v).card ≤
          k.descFactorial U.card * (M - (F.card + (insert u₀ U).card)).factorial := by
        intro v hvB
        let F' := insert u₀ F
        let φ' := Function.update φ u₀ v
        have hDisj' : Disjoint U F' := by
          rw [Finset.disjoint_insert_right]
          exact ⟨hu₀U, hDisjU⟩
        have hsub : S.filter (fun π => π u₀ = v) ⊆
            (Finset.univ : Finset (Equiv.Perm (Fin M))).filter
              fun π => (∀ x ∈ F', π x = φ' x) ∧ (∀ u ∈ U, π u ∈ A) := by
          intro π hπ
          obtain ⟨hπS, hπu₀⟩ := Finset.mem_filter.mp hπ
          obtain ⟨_, hF, hU⟩ := Finset.mem_filter.mp hπS
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, fun u hu => hU u (Finset.mem_insert_of_mem hu)⟩
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxF
          · simpa [φ'] using hπu₀
          · have hne : x ≠ u₀ := fun h => hu₀NotF (h ▸ hxF)
            simpa [φ', hne] using hF x hxF
        have himEq : F'.image φ' = insert v (F.image φ) := by
          ext y
          simp only [F', Finset.mem_image, Finset.mem_insert]
          constructor
          · rintro ⟨x, rfl | hxF, rfl⟩
            · left; simp [φ']
            · right; refine ⟨x, hxF, ?_⟩
              have hne : x ≠ u₀ := fun h => hu₀NotF (h ▸ hxF)
              simp [φ', hne]
          · rintro (rfl | ⟨x, hxF, rfl⟩)
            · exact ⟨u₀, Or.inl rfl, by simp [φ']⟩
            · have hne : x ≠ u₀ := fun h => hu₀NotF (h ▸ hxF)
              exact ⟨x, Or.inr hxF, by simp [φ', hne]⟩
        have hdiffEq : A \ F'.image φ' = B.erase v := by
          rw [himEq]
          ext y
          simp only [B, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
          tauto
        have hcardB' : (A \ F'.image φ').card = k := by
          rw [hdiffEq, Finset.card_erase_of_mem hvB, hB]; omega
        have hcardF' : F'.card + U.card = F.card + (insert u₀ U).card := by
          rw [Finset.card_insert_of_notMem hu₀NotF, Finset.card_insert_of_notMem hu₀U]
          omega
        calc (S.filter fun π => π u₀ = v).card
            ≤ ((Finset.univ : Finset (Equiv.Perm (Fin M))).filter
                fun π => (∀ x ∈ F', π x = φ' x) ∧ (∀ u ∈ U, π u ∈ A)).card :=
              Finset.card_le_card hsub
          _ ≤ (A \ F'.image φ').card.descFactorial U.card * (M - (F'.card + U.card)).factorial :=
              ih F' A φ' hDisj'
          _ = k.descFactorial U.card * (M - (F.card + (insert u₀ U).card)).factorial := by
              rw [hcardB', hcardF']
      calc ∑ v ∈ B, (S.filter fun π => π u₀ = v).card
          ≤ ∑ _ ∈ B, k.descFactorial U.card * (M - (F.card + (insert u₀ U).card)).factorial :=
            Finset.sum_le_sum hfiber
        _ = (k + 1) * (k.descFactorial U.card * (M - (F.card + (insert u₀ U).card)).factorial) := by
            rw [Finset.sum_const, smul_eq_mul, hB]
        _ = ((k + 1) * k.descFactorial U.card) * (M - (F.card + (insert u₀ U).card)).factorial := by ring
        _ = (k + 1).descFactorial (U.card + 1) * (M - (F.card + (insert u₀ U).card)).factorial := by
            rw [Nat.succ_descFactorial_succ]
        _ = (k + 1).descFactorial (insert u₀ U).card * (M - (F.card + (insert u₀ U).card)).factorial := by
            rw [Finset.card_insert_of_notMem hu₀U]

/-- Master permutation sampling bound (`card_perm_maps_into_le`):
The fraction of permutations `π : Equiv.Perm (Fin M)` mapping `U` into `A` is at most
`(|A| / M) ^ |U|`. -/
private theorem card_perm_maps_into_le {M : ℕ} (U A : Finset (Fin M)) (hM : 1 ≤ M) :
    (((Finset.univ : Finset (Equiv.Perm (Fin M))).filter fun π => ∀ u ∈ U, π u ∈ A).card : ℝ) ≤
      ((A.card : ℝ) / (M : ℝ)) ^ U.card * (M.factorial : ℝ) := by
  have h1 := card_perm_maps_into_aux U ∅ A id (Finset.disjoint_empty_right U)
  simp only [Finset.notMem_empty, false_implies, implies_true, true_and, Finset.image_empty,
    Finset.sdiff_empty, Finset.card_empty, zero_add] at h1
  have hUle : U.card ≤ M := by
    calc U.card ≤ (Finset.univ : Finset (Fin M)).card := Finset.card_le_card (Finset.subset_univ U)
      _ = M := by simp
  have hAle : A.card ≤ M := by
    calc A.card ≤ (Finset.univ : Finset (Fin M)).card := Finset.card_le_card (Finset.subset_univ A)
      _ = M := by simp
  have hdesc_fac : ∀ r : ℕ, r ≤ M → M.descFactorial r * (M - r).factorial = M.factorial := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [Nat.descFactorial_succ]
      have hstep : (M - k) * (M - (k + 1)).factorial = (M - k).factorial := by
        have : M - k = (M - (k + 1)) + 1 := by omega
        rw [this, Nat.factorial_succ]
      calc (M - k) * M.descFactorial k * (M - (k + 1)).factorial
          = M.descFactorial k * ((M - k) * (M - (k + 1)).factorial) := by ring
        _ = M.descFactorial k * (M - k).factorial := by rw [hstep]
        _ = M.factorial := ih (by omega)
  have hdesc_ratio : ∀ r : ℕ, r ≤ M →
      A.card.descFactorial r * M ^ r ≤ A.card ^ r * M.descFactorial r := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
      have hmul : (A.card - k) * M ≤ A.card * (M - k) := by
        by_cases hka : k ≤ A.card
        · have h1 : (A.card - k) * M + k * M = A.card * M := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hka]
          have h2 : A.card * (M - k) + A.card * k = A.card * M := by
            rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
          have h3 : A.card * k ≤ k * M := by
            rw [mul_comm k M]
            exact Nat.mul_le_mul_right k hAle
          omega
        · have h0 : A.card - k = 0 := by omega
          rw [h0, zero_mul]
          exact Nat.zero_le _
      calc (A.card - k) * A.card.descFactorial k * (M ^ k * M)
          = ((A.card - k) * M) * (A.card.descFactorial k * M ^ k) := by ring
        _ ≤ (A.card * (M - k)) * (A.card ^ k * M.descFactorial k) :=
            Nat.mul_le_mul hmul (ih (by omega))
        _ = A.card ^ k * A.card * ((M - k) * M.descFactorial k) := by ring
  have hnat : A.card.descFactorial U.card * (M - U.card).factorial * M ^ U.card ≤
      A.card ^ U.card * M.factorial := by
    calc A.card.descFactorial U.card * (M - U.card).factorial * M ^ U.card
        = (A.card.descFactorial U.card * M ^ U.card) * (M - U.card).factorial := by ring
      _ ≤ (A.card ^ U.card * M.descFactorial U.card) * (M - U.card).factorial :=
          Nat.mul_le_mul_right _ (hdesc_ratio U.card hUle)
      _ = A.card ^ U.card * (M.descFactorial U.card * (M - U.card).factorial) := by ring
      _ = A.card ^ U.card * M.factorial := by rw [hdesc_fac U.card hUle]
  have hreal : (A.card.descFactorial U.card * (M - U.card).factorial : ℝ) * (M : ℝ) ^ U.card ≤
      (A.card : ℝ) ^ U.card * (M.factorial : ℝ) := by exact_mod_cast hnat
  have hpos : (0 : ℝ) < (M : ℝ) ^ U.card := by positivity
  have hdiv : (A.card.descFactorial U.card * (M - U.card).factorial : ℝ) ≤
      ((A.card : ℝ) / (M : ℝ)) ^ U.card * (M.factorial : ℝ) := by
    rw [div_pow, div_mul_eq_mul_div]
    exact (le_div_iff₀ hpos).mpr hreal
  have h1r : (((Finset.univ : Finset (Equiv.Perm (Fin M))).filter fun π => ∀ u ∈ U, π u ∈ A).card : ℝ) ≤
      (A.card.descFactorial U.card * (M - U.card).factorial : ℝ) := by exact_mod_cast h1
  exact h1r.trans hdiv

/-- Product probability space `SampleSpace k` for generating a stretching (`m = 2*k, N = 2*k+1`)
`Goldreich4` specification with deterministic pairwise-distinct 4-tuples and deterministic `Δ_Q = 3`. -/
private abbrev SampleLeft (k : ℕ) :=
  Equiv.Perm (Fin (2 * k + 1)) × (Fin (2 * k + 1) → Fin (k - 1))

private abbrev SampleRight (k : ℕ) :=
  Equiv.Perm (Fin (3 * k)) × (Fin (2 * k + 1) → Fin (k - 1))

private abbrev SampleSpace (k : ℕ) := SampleLeft k × SampleRight k

private def sampleB {k : ℕ} (hk : 2 ≤ k) (g₂ : Equiv.Perm (Fin (2 * k + 1))) (i : Fin (2 * k + 1)) :
    Fin (2 * k) :=
  ⟨(g₂ i).val % k, by have := Nat.mod_lt (g₂ i).val (by omega : 0 < k); omega⟩

private def sampleA₁ {k : ℕ} (hk : 2 ≤ k) (g₂ : Equiv.Perm (Fin (2 * k + 1)))
    (δ : Fin (2 * k + 1) → Fin (k - 1)) (i : Fin (2 * k + 1)) : Fin (2 * k) :=
  ⟨((g₂ i).val % k + 1 + (δ i).val) % k, by
    have := Nat.mod_lt ((g₂ i).val % k + 1 + (δ i).val) (by omega : 0 < k); omega⟩

private def sampleC {k : ℕ} (hk : 2 ≤ k) (g₃ : Equiv.Perm (Fin (3 * k))) (i : Fin (2 * k + 1)) :
    Fin (2 * k) :=
  ⟨k + (g₃ ⟨i.val, by omega⟩).val % k, by
    have := Nat.mod_lt (g₃ ⟨i.val, by omega⟩).val (by omega : 0 < k); omega⟩

private def sampleA₂ {k : ℕ} (hk : 2 ≤ k) (g₃ : Equiv.Perm (Fin (3 * k)))
    (δ : Fin (2 * k + 1) → Fin (k - 1)) (i : Fin (2 * k + 1)) : Fin (2 * k) :=
  ⟨k + ((g₃ ⟨i.val, by omega⟩).val % k + 1 + (δ i).val) % k, by
    have := Nat.mod_lt ((g₃ ⟨i.val, by omega⟩).val % k + 1 + (δ i).val) (by omega : 0 < k); omega⟩

private def sampleVars {k : ℕ} (hk : 2 ≤ k) (ω : SampleSpace k) (i : Fin (2 * k + 1)) :
    Finset (Fin (2 * k)) :=
  {sampleA₁ hk ω.1.1 ω.1.2 i, sampleA₂ hk ω.2.1 ω.2.2 i,
   sampleB hk ω.1.1 i, sampleC hk ω.2.1 i}

private theorem sample_distinct {k : ℕ} (hk : 2 ≤ k) (ω : SampleSpace k) (i : Fin (2 * k + 1)) :
    sampleA₁ hk ω.1.1 ω.1.2 i ≠ sampleA₂ hk ω.2.1 ω.2.2 i ∧
    sampleA₁ hk ω.1.1 ω.1.2 i ≠ sampleB hk ω.1.1 i ∧
    sampleA₁ hk ω.1.1 ω.1.2 i ≠ sampleC hk ω.2.1 i ∧
    sampleA₂ hk ω.2.1 ω.2.2 i ≠ sampleB hk ω.1.1 i ∧
    sampleA₂ hk ω.2.1 ω.2.2 i ≠ sampleC hk ω.2.1 i ∧
    sampleB hk ω.1.1 i ≠ sampleC hk ω.2.1 i := by
  have hmod_ne : ∀ r d : ℕ, r < k → d < k - 1 → (r + 1 + d) % k ≠ r := by
    intro r d hr hd heq
    have hlt : 1 + d < k := by omega
    by_cases hsum : r + 1 + d < k
    · rw [Nat.mod_eq_of_lt hsum] at heq; omega
    · have hlt2 : r + 1 + d - k < k := by omega
      have hmod : (r + 1 + d) % k = r + 1 + d - k := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt2]
      rw [hmod] at heq; omega
  have h1 : (sampleA₁ hk ω.1.1 ω.1.2 i).val < k := Nat.mod_lt _ (by omega)
  have h2 : k ≤ (sampleA₂ hk ω.2.1 ω.2.2 i).val := Nat.le_add_right _ _
  have h3 : (sampleB hk ω.1.1 i).val < k := Nat.mod_lt _ (by omega)
  have h4 : k ≤ (sampleC hk ω.2.1 i).val := Nat.le_add_right _ _
  refine ⟨fun h => by have := congrArg Fin.val h; omega,
          fun h => hmod_ne _ _ (Nat.mod_lt _ (by omega)) (ω.1.2 i).isLt (congrArg Fin.val h),
          fun h => by have := congrArg Fin.val h; omega,
          fun h => by have := congrArg Fin.val h; omega,
          fun h => hmod_ne ((ω.2.1 ⟨i.val, by omega⟩).val % k) (ω.2.2 i).val
            (Nat.mod_lt _ (by omega)) (ω.2.2 i).isLt (by
            have hv := congrArg Fin.val h
            simp only [sampleA₂, sampleC] at hv
            omega),
          fun h => by have := congrArg Fin.val h; omega⟩

private theorem sample_quadDeg_le_three {k : ℕ} (hk : 2 ≤ k) (ω : SampleSpace k) (v : Fin (2 * k)) :
    (Finset.univ.filter fun i : Fin (2 * k + 1) =>
      sampleB hk ω.1.1 i = v ∨ sampleC hk ω.2.1 i = v).card ≤ 3 := by
  by_cases hv : v.val < k
  · have hsub : (Finset.univ.filter fun i : Fin (2 * k + 1) =>
        sampleB hk ω.1.1 i = v ∨ sampleC hk ω.2.1 i = v).image ω.1.1 ⊆
        Finset.univ.filter fun x : Fin (2 * k + 1) => x.val % k = v.val := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      rcases (Finset.mem_filter.mp hi).2 with hb | hc
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Fin.val hb⟩
      · exfalso; have := congrArg Fin.val hc; simp only [sampleC] at this; omega
    have hcard_res : (Finset.univ.filter fun x : Fin (2 * k + 1) => x.val % k = v.val).card ≤ 3 := by
      have hmap : (Finset.univ.filter fun x : Fin (2 * k + 1) => x.val % k = v.val).card ≤
          (Finset.range 3).card := by
        refine Finset.card_le_card_of_injOn (fun x => x.val / k)
          (fun x _ => Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by omega))) ?_
        intro x hx y hy hdiv
        dsimp only at hdiv
        have hmx := (Finset.mem_filter.mp hx).2
        have hmy := (Finset.mem_filter.mp hy).2
        apply Fin.ext
        rw [← Nat.div_add_mod x.val k, ← Nat.div_add_mod y.val k, hdiv, hmx, hmy]
      simpa using hmap
    calc (Finset.univ.filter fun i : Fin (2 * k + 1) =>
            sampleB hk ω.1.1 i = v ∨ sampleC hk ω.2.1 i = v).card
        = ((Finset.univ.filter fun i : Fin (2 * k + 1) =>
            sampleB hk ω.1.1 i = v ∨ sampleC hk ω.2.1 i = v).image ω.1.1).card :=
          (Finset.card_image_of_injective _ ω.1.1.injective).symm
      _ ≤ (Finset.univ.filter fun x : Fin (2 * k + 1) => x.val % k = v.val).card :=
          Finset.card_le_card hsub
      _ ≤ 3 := hcard_res
  · let emb : Fin (2 * k + 1) → Fin (3 * k) := fun i => ω.2.1 ⟨i.val, by omega⟩
    have hemb_inj : Function.Injective emb := by
      intro i j hij
      have hEq : (⟨i.val, by omega⟩ : Fin (3 * k)) = ⟨j.val, by omega⟩ := ω.2.1.injective hij
      exact Fin.ext (congrArg (Fin.val : Fin (3 * k) → ℕ) hEq)
    have hsub : (Finset.univ.filter fun i : Fin (2 * k + 1) =>
        sampleB hk ω.1.1 i = v ∨ sampleC hk ω.2.1 i = v).image emb ⊆
        Finset.univ.filter fun x : Fin (3 * k) => x.val % k = v.val - k := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      rcases (Finset.mem_filter.mp hi).2 with hb | hc
      · exfalso; have := congrArg Fin.val hb; simp only [sampleB] at this
        have := Nat.mod_lt (ω.1.1 i).val (by omega : 0 < k); omega
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hcv := congrArg Fin.val hc
        simp only [emb, sampleC] at hcv ⊢
        omega
    have hcard_res : (Finset.univ.filter fun x : Fin (3 * k) => x.val % k = v.val - k).card ≤ 3 := by
      have hmap : (Finset.univ.filter fun x : Fin (3 * k) => x.val % k = v.val - k).card ≤
          (Finset.range 3).card := by
        refine Finset.card_le_card_of_injOn (fun x => x.val / k)
          (fun x _ => Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by omega))) ?_
        intro x hx y hy hdiv
        dsimp only at hdiv
        have hmx := (Finset.mem_filter.mp hx).2
        have hmy := (Finset.mem_filter.mp hy).2
        apply Fin.ext
        rw [← Nat.div_add_mod x.val k, ← Nat.div_add_mod y.val k, hdiv, hmx, hmy]
      simpa using hmap
    calc (Finset.univ.filter fun i : Fin (2 * k + 1) =>
            sampleB hk ω.1.1 i = v ∨ sampleC hk ω.2.1 i = v).card
        = ((Finset.univ.filter fun i : Fin (2 * k + 1) =>
            sampleB hk ω.1.1 i = v ∨ sampleC hk ω.2.1 i = v).image emb).card :=
          (Finset.card_image_of_injective _ hemb_inj).symm
      _ ≤ (Finset.univ.filter fun x : Fin (3 * k) => x.val % k = v.val - k).card :=
          Finset.card_le_card hsub
      _ ≤ 3 := hcard_res

/-- **Collision Bad-Event Bound (`card_badColl_le`):**
For `k ≥ 20`, at most `(3 / 4)` of `SampleSpace k` has any quadratic pair collision `{b i, c i} = {b j, c j}` (`i ≠ j`). -/
private theorem card_badColl_le {k : ℕ} (hk : 20 ≤ k) :
    let hk2 : 2 ≤ k := by omega
    (((Finset.univ : Finset (SampleSpace k)).filter fun ω =>
      ∃ i j : Fin (2 * k + 1), i ≠ j ∧
        ({sampleB hk2 ω.1.1 i, sampleC hk2 ω.2.1 i} : Finset (Fin (2 * k))) =
          {sampleB hk2 ω.1.1 j, sampleC hk2 ω.2.1 j}).card : ℝ) ≤
      (3 / 4 : ℝ) * (Fintype.card (SampleSpace k) : ℝ) := by
  classical
  have hk2 : 2 ≤ k := by omega
  dsimp only
  -- For any fixed `g₂ : Perm (Fin (2*k+1))`, count unordered pairs `i < j` with `sampleB g₂ i = sampleB g₂ j`: ≤ `k + 2`.
  have hpairsB : ∀ g₂ : Equiv.Perm (Fin (2 * k + 1)),
      ((upperPairs (2 * k + 1)).filter fun p => sampleB hk2 g₂ p.1 = sampleB hk2 g₂ p.2).card ≤ k + 2 := by
    intro g₂
    have hmap : ((upperPairs (2 * k + 1)).filter fun p => sampleB hk2 g₂ p.1 = sampleB hk2 g₂ p.2).card =
        ((Finset.univ : Finset (Fin (2 * k + 1) × Fin (2 * k + 1))).filter
          fun p => p.1 < p.2 ∧ (g₂ p.1).val % k = (g₂ p.2).val % k).card := by
      congr 1; ext p; simp [mem_upperPairs, sampleB, Fin.ext_iff]
    rw [hmap]
    -- Map `(i, j)` to `(min (g₂ i) (g₂ j), max (g₂ i) (g₂ j))` in `Fin (2*k+1) × Fin (2*k+1)`!
    let φ : Fin (2 * k + 1) × Fin (2 * k + 1) → Fin (2 * k + 1) × Fin (2 * k + 1) :=
      fun p => if g₂ p.1 < g₂ p.2 then (g₂ p.1, g₂ p.2) else (g₂ p.2, g₂ p.1)
    have hφ_inj : Set.InjOn φ
        (↑((Finset.univ : Finset (Fin (2 * k + 1) × Fin (2 * k + 1))).filter
          fun p => p.1 < p.2 ∧ (g₂ p.1).val % k = (g₂ p.2).val % k)) := by
      intro p hp q hq heq
      have hplt : p.1 < p.2 := (Finset.mem_filter.mp hp).2.1
      have hqlt : q.1 < q.2 := (Finset.mem_filter.mp hq).2.1
      dsimp only [φ] at heq
      split_ifs at heq with h1 h2
      · have e1 := g₂.injective (congrArg Prod.fst heq)
        have e2 := g₂.injective (congrArg Prod.snd heq)
        exact Prod.ext e1 e2
      · have e1 := g₂.injective (congrArg Prod.fst heq)
        have e2 := g₂.injective (congrArg Prod.snd heq)
        have := e1 ▸ e2 ▸ hplt
        exact (lt_asymm this hqlt).elim
      · have e1 := g₂.injective (congrArg Prod.fst heq)
        have e2 := g₂.injective (congrArg Prod.snd heq)
        have := e1 ▸ e2 ▸ hplt
        exact (lt_asymm this hqlt).elim
      · have e1 := g₂.injective (congrArg Prod.fst heq)
        have e2 := g₂.injective (congrArg Prod.snd heq)
        exact Prod.ext e2 e1
    set T := (Finset.univ : Finset (Fin (2 * k + 1) × Fin (2 * k + 1))).filter
      fun q => q.1 < q.2 ∧ q.1.val % k = q.2.val % k
    have hmaps : ∀ p ∈ ((Finset.univ : Finset (Fin (2 * k + 1) × Fin (2 * k + 1))).filter
        fun p => p.1 < p.2 ∧ (g₂ p.1).val % k = (g₂ p.2).val % k), φ p ∈ T := by
      intro p hp
      obtain ⟨_, hlt, hmod⟩ := Finset.mem_filter.mp hp
      have hne : g₂ p.1 ≠ g₂ p.2 := fun h => ne_of_lt hlt (g₂.injective h)
      dsimp only [φ]
      split_ifs with h1
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, hmod⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne (not_lt.mp h1) hne.symm, hmod.symm⟩
    have hleT : ((Finset.univ : Finset (Fin (2 * k + 1) × Fin (2 * k + 1))).filter
        fun p => p.1 < p.2 ∧ (g₂ p.1).val % k = (g₂ p.2).val % k).card ≤ T.card :=
      Finset.card_le_card_of_injOn φ hmaps hφ_inj
    -- Count `T`: every `(a, b) ∈ T` has either `b = a + k` (at most `k + 1` choices: `a ≤ k`) or `b = a + 2*k` (`a = 0, b = 2*k`, 1 choice)!
    let diagImg : Finset (Fin (2 * k + 1) × Fin (2 * k + 1)) :=
      (Finset.univ : Finset (Fin (k + 1))).image fun a => (⟨a.val, by omega⟩, ⟨a.val + k, by omega⟩)
    have hTsub : T ⊆ diagImg ∪ {(⟨0, by omega⟩, ⟨2 * k, by omega⟩)} := by
      intro ⟨a, b⟩ hab
      obtain ⟨_, hlt, hmod⟩ := Finset.mem_filter.mp hab
      dsimp only at hlt hmod
      have hltv : a.val < b.val := hlt
      set qa := a.val / k
      set qb := b.val / k
      have ha_eq : k * qa + a.val % k = a.val := Nat.div_add_mod a.val k
      have hb_eq : k * qb + b.val % k = b.val := Nat.div_add_mod b.val k
      have hda : qa < 3 := Nat.div_lt_of_lt_mul (by omega)
      have hdb : qb < 3 := Nat.div_lt_of_lt_mul (by omega)
      have hcases : b.val = a.val + k ∨ (a.val = 0 ∧ b.val = 2 * k) := by
        have hq : qa = 0 ∨ qa = 1 ∨ qa = 2 := by
          match qa, hda with
          | 0, _ => exact Or.inl rfl
          | 1, _ => exact Or.inr (Or.inl rfl)
          | 2, _ => exact Or.inr (Or.inr rfl)
        have hqb : qb = 0 ∨ qb = 1 ∨ qb = 2 := by
          match qb, hdb with
          | 0, _ => exact Or.inl rfl
          | 1, _ => exact Or.inr (Or.inl rfl)
          | 2, _ => exact Or.inr (Or.inr rfl)
        rcases hq with h1 | h1 | h1 <;> rcases hqb with h2 | h2 | h2 <;>
          simp only [h1, h2] at ha_eq hb_eq <;> omega
      rcases hcases with hdiff | ⟨ha0, hb2k⟩
      · apply Finset.mem_union_left
        refine Finset.mem_image.mpr ⟨⟨a.val, by omega⟩, Finset.mem_univ _, ?_⟩
        ext <;> simp [hdiff]
      · apply Finset.mem_union_right
        simp only [Finset.mem_singleton]
        ext <;> simp [ha0, hb2k]
    have hTcard : T.card ≤ k + 2 := by
      calc T.card
          ≤ (diagImg ∪ {(⟨0, by omega⟩, ⟨2 * k, by omega⟩)}).card := Finset.card_le_card hTsub
        _ ≤ diagImg.card + 1 := Finset.card_union_le _ _
        _ ≤ (Finset.univ : Finset (Fin (k + 1))).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
        _ = k + 2 := by simp
    exact hleT.trans hTcard
  -- For any fixed distinct `i ≠ j` in `Fin (2*k+1)`, count `g₃ : Perm (Fin (3*k))` with `sampleC g₃ i = sampleC g₃ j`: ≤ `6 * k * (3*k - 2)!`.
  have hcollC : ∀ i j : Fin (2 * k + 1), i ≠ j →
      ((Finset.univ : Finset (Equiv.Perm (Fin (3 * k)))).filter
        fun g₃ => sampleC hk2 g₃ i = sampleC hk2 g₃ j).card ≤ 6 * k * (3 * k - 2).factorial := by
    intro i j hij
    let i' : Fin (3 * k) := ⟨i.val, by omega⟩
    let j' : Fin (3 * k) := ⟨j.val, by omega⟩
    have hij' : i' ≠ j' := fun h => hij (Fin.ext (congrArg (Fin.val : Fin (3 * k) → ℕ) h))
    set G := (Finset.univ : Finset (Equiv.Perm (Fin (3 * k)))).filter
      fun g₃ => sampleC hk2 g₃ i = sampleC hk2 g₃ j
    set P := (Finset.univ : Finset (Fin (3 * k) × Fin (3 * k))).filter
      fun xy => xy.1 ≠ xy.2 ∧ xy.1.val % k = xy.2.val % k
    have hmaps : ∀ g₃ ∈ G, (g₃ i', g₃ j') ∈ P := by
      intro g₃ hg₃
      have heq := congrArg Fin.val (Finset.mem_filter.mp hg₃).2
      simp only [sampleC] at heq
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hij' (g₃.injective h), ?_⟩
      change (g₃ ⟨i.val, by omega⟩).val % k = (g₃ ⟨j.val, by omega⟩).val % k
      omega
    have hpart : G.card = ∑ xy ∈ P, (G.filter fun g₃ => (g₃ i', g₃ j') = xy).card :=
      Finset.card_eq_sum_card_fiberwise hmaps
    have hfib : ∀ xy ∈ P, (G.filter fun g₃ => (g₃ i', g₃ j') = xy).card ≤ (3 * k - 2).factorial := by
      intro xy _
      let F : Finset (Fin (3 * k)) := {i', j'}
      let φ : Fin (3 * k) → Fin (3 * k) := fun u => if u = i' then xy.1 else xy.2
      have hsub : G.filter (fun g₃ => (g₃ i', g₃ j') = xy) ⊆
          (Finset.univ : Finset (Equiv.Perm (Fin (3 * k)))).filter fun g₃ => ∀ u ∈ F, g₃ u = φ u := by
        intro g₃ hg₃
        have hpair := (Finset.mem_filter.mp hg₃).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u hu => ?_⟩
        simp only [F, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · simpa [φ] using congrArg Prod.fst hpair
        · simpa [φ, hij'.symm] using congrArg Prod.snd hpair
      have hcardF : F.card = 2 := Finset.card_pair hij'
      calc (G.filter fun g₃ => (g₃ i', g₃ j') = xy).card
          ≤ ((Finset.univ : Finset (Equiv.Perm (Fin (3 * k)))).filter fun g₃ => ∀ u ∈ F, g₃ u = φ u).card :=
            Finset.card_le_card hsub
        _ ≤ (3 * k - F.card).factorial := card_perm_agree_le F φ
        _ = (3 * k - 2).factorial := by rw [hcardF]
    have hPcard : P.card ≤ 6 * k := by
      have hpartP : P.card = ∑ x : Fin (3 * k), (P.filter fun xy => xy.1 = x).card :=
        Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _
      rw [hpartP]
      have hrow : ∀ x : Fin (3 * k), (P.filter fun xy => xy.1 = x).card ≤ 2 := by
        intro x
        have hsub : (P.filter fun xy => xy.1 = x).image Prod.snd ⊆
            (Finset.univ.filter fun y : Fin (3 * k) => y.val % k = x.val % k).erase x := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨⟨u, v⟩, huv, rfl⟩
          obtain ⟨hP, rfl⟩ := Finset.mem_filter.mp huv
          obtain ⟨_, hne, hmod⟩ := Finset.mem_filter.mp hP
          exact Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmod.symm⟩⟩
        have hres : (Finset.univ.filter fun y : Fin (3 * k) => y.val % k = x.val % k).card ≤ 3 := by
          have hmap : (Finset.univ.filter fun y : Fin (3 * k) => y.val % k = x.val % k).card ≤
              (Finset.range 3).card := by
            refine Finset.card_le_card_of_injOn (fun y => y.val / k)
              (fun y _ => Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by omega))) ?_
            intro a ha b hb hdiv
            dsimp only at hdiv
            have hma := (Finset.mem_filter.mp ha).2
            have hmb := (Finset.mem_filter.mp hb).2
            apply Fin.ext
            rw [← Nat.div_add_mod a.val k, ← Nat.div_add_mod b.val k, hdiv, hma, hmb]
          simpa using hmap
        have hxmem : x ∈ Finset.univ.filter fun y : Fin (3 * k) => y.val % k = x.val % k :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        have himEq : ((P.filter fun xy => xy.1 = x).image Prod.snd).card = (P.filter fun xy => xy.1 = x).card :=
          Finset.card_image_of_injOn fun a ha b hb heq =>
            Prod.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) heq
        calc (P.filter fun xy => xy.1 = x).card
            = ((P.filter fun xy => xy.1 = x).image Prod.snd).card := himEq.symm
          _ ≤ ((Finset.univ.filter fun y : Fin (3 * k) => y.val % k = x.val % k).erase x).card :=
              Finset.card_le_card hsub
          _ = (Finset.univ.filter fun y : Fin (3 * k) => y.val % k = x.val % k).card - 1 :=
              Finset.card_erase_of_mem hxmem
          _ ≤ 2 := by omega
      calc ∑ x : Fin (3 * k), (P.filter fun xy => xy.1 = x).card
          ≤ ∑ _ : Fin (3 * k), 2 := Finset.sum_le_sum fun x _ => hrow x
        _ = 6 * k := by simp; ring
    rw [hpart]
    calc ∑ xy ∈ P, (G.filter fun g₃ => (g₃ i', g₃ j') = xy).card
        ≤ ∑ _ ∈ P, (3 * k - 2).factorial := Finset.sum_le_sum hfib
      _ = P.card * (3 * k - 2).factorial := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 6 * k * (3 * k - 2).factorial := Nat.mul_le_mul_right _ hPcard
  -- Combine over `SampleSpace k = (Perm (2k+1) × δ_a) × (Perm (3k) × δ_b)`!
  set Bad := (Finset.univ : Finset (SampleSpace k)).filter fun ω =>
    ∃ i j : Fin (2 * k + 1), i ≠ j ∧
      ({sampleB hk2 ω.1.1 i, sampleC hk2 ω.2.1 i} : Finset (Fin (2 * k))) =
        {sampleB hk2 ω.1.1 j, sampleC hk2 ω.2.1 j}
  -- Partition `Bad` by `ω.1.1 : Perm (Fin (2*k+1))`!
  have hpartBad : Bad.card = ∑ g₂ : Equiv.Perm (Fin (2 * k + 1)), (Bad.filter fun ω => ω.1.1 = g₂).card :=
    Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _
  have hrowBad : ∀ g₂ : Equiv.Perm (Fin (2 * k + 1)),
      (Bad.filter fun ω => ω.1.1 = g₂).card ≤
        (k + 2) * (6 * k * (3 * k - 2).factorial) * (Fintype.card (Fin (2 * k + 1) → Fin (k - 1))) ^ 2 := by
    intro g₂
    set Bpairs := (upperPairs (2 * k + 1)).filter fun p => sampleB hk2 g₂ p.1 = sampleB hk2 g₂ p.2
    have hsub : Bad.filter (fun ω => ω.1.1 = g₂) ⊆
        Bpairs.biUnion fun p =>
          (Finset.univ : Finset (SampleSpace k)).filter fun ω =>
            ω.1.1 = g₂ ∧ sampleC hk2 ω.2.1 p.1 = sampleC hk2 ω.2.1 p.2 := by
      intro ω hω
      obtain ⟨hBad, hg₂⟩ := Finset.mem_filter.mp hω
      obtain ⟨i, j, hij, hpairEq⟩ := (Finset.mem_filter.mp hBad).2
      have hBCeq : sampleB hk2 ω.1.1 i = sampleB hk2 ω.1.1 j ∧ sampleC hk2 ω.2.1 i = sampleC hk2 ω.2.1 j := by
        have hbi : sampleB hk2 ω.1.1 i ∈ ({sampleB hk2 ω.1.1 j, sampleC hk2 ω.2.1 j} : Finset _) := by
          rw [← hpairEq]; simp
        have hci : sampleC hk2 ω.2.1 i ∈ ({sampleB hk2 ω.1.1 j, sampleC hk2 ω.2.1 j} : Finset _) := by
          rw [← hpairEq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hbi hci
        constructor
        · rcases hbi with h | h
          · exact h
          · exfalso; have hv := congrArg Fin.val h; simp only [sampleB, sampleC] at hv
            have := Nat.mod_lt (ω.1.1 i).val (by omega : 0 < k); omega
        · rcases hci with h | h
          · exfalso; have hv := congrArg Fin.val h; simp only [sampleB, sampleC] at hv
            have := Nat.mod_lt (ω.1.1 j).val (by omega : 0 < k); omega
          · exact h
      rw [hg₂] at hBCeq
      by_cases hlt : i < j
      · exact Finset.mem_biUnion.mpr ⟨(i, j),
          Finset.mem_filter.mpr ⟨(mem_upperPairs _).mpr hlt, hBCeq.1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg₂, hBCeq.2⟩⟩
      · have hgt : j < i := lt_of_le_of_ne (not_lt.mp hlt) hij.symm
        exact Finset.mem_biUnion.mpr ⟨(j, i),
          Finset.mem_filter.mpr ⟨(mem_upperPairs _).mpr hgt, hBCeq.1.symm⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg₂, hBCeq.2.symm⟩⟩
    have heach : ∀ p ∈ Bpairs,
        ((Finset.univ : Finset (SampleSpace k)).filter fun ω =>
          ω.1.1 = g₂ ∧ sampleC hk2 ω.2.1 p.1 = sampleC hk2 ω.2.1 p.2).card ≤
          6 * k * (3 * k - 2).factorial * (Fintype.card (Fin (2 * k + 1) → Fin (k - 1))) ^ 2 := by
      intro p hp
      have hne : p.1 ≠ p.2 := ne_of_lt ((mem_upperPairs p).mp (Finset.mem_filter.mp hp).1)
      have heq_prod : ((Finset.univ : Finset (SampleSpace k)).filter fun ω =>
            ω.1.1 = g₂ ∧ sampleC hk2 ω.2.1 p.1 = sampleC hk2 ω.2.1 p.2) =
          (({g₂} : Finset _) ×ˢ (Finset.univ : Finset (Fin (2 * k + 1) → Fin (k - 1)))) ×ˢ
          (((Finset.univ : Finset (Equiv.Perm (Fin (3 * k)))).filter
            fun g₃ => sampleC hk2 g₃ p.1 = sampleC hk2 g₃ p.2) ×ˢ
            (Finset.univ : Finset (Fin (2 * k + 1) → Fin (k - 1)))) := by
        ext ⟨⟨a, b⟩, ⟨c, d⟩⟩
        simp [eq_comm]
      rw [heq_prod, Finset.card_product, Finset.card_product, Finset.card_product,
        Finset.card_singleton, one_mul, Finset.card_univ]
      have hC := hcollC p.1 p.2 hne
      calc Fintype.card (Fin (2 * k + 1) → Fin (k - 1)) *
            (((Finset.univ : Finset (Equiv.Perm (Fin (3 * k)))).filter
              fun g₃ => sampleC hk2 g₃ p.1 = sampleC hk2 g₃ p.2).card *
              Fintype.card (Fin (2 * k + 1) → Fin (k - 1)))
          = ((Finset.univ : Finset (Equiv.Perm (Fin (3 * k)))).filter
              fun g₃ => sampleC hk2 g₃ p.1 = sampleC hk2 g₃ p.2).card *
              (Fintype.card (Fin (2 * k + 1) → Fin (k - 1))) ^ 2 := by ring
        _ ≤ (6 * k * (3 * k - 2).factorial) * (Fintype.card (Fin (2 * k + 1) → Fin (k - 1))) ^ 2 :=
            Nat.mul_le_mul_right _ hC
    calc (Bad.filter fun ω => ω.1.1 = g₂).card
        ≤ (Bpairs.biUnion fun p =>
            (Finset.univ : Finset (SampleSpace k)).filter fun ω =>
              ω.1.1 = g₂ ∧ sampleC hk2 ω.2.1 p.1 = sampleC hk2 ω.2.1 p.2).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ p ∈ Bpairs, ((Finset.univ : Finset (SampleSpace k)).filter fun ω =>
            ω.1.1 = g₂ ∧ sampleC hk2 ω.2.1 p.1 = sampleC hk2 ω.2.1 p.2).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ Bpairs, 6 * k * (3 * k - 2).factorial *
            (Fintype.card (Fin (2 * k + 1) → Fin (k - 1))) ^ 2 :=
          Finset.sum_le_sum heach
      _ = Bpairs.card * (6 * k * (3 * k - 2).factorial *
            (Fintype.card (Fin (2 * k + 1) → Fin (k - 1))) ^ 2) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (k + 2) * (6 * k * (3 * k - 2).factorial *
            (Fintype.card (Fin (2 * k + 1) → Fin (k - 1))) ^ 2) :=
          Nat.mul_le_mul_right _ (hpairsB g₂)
      _ = (k + 2) * (6 * k * (3 * k - 2).factorial) *
            (Fintype.card (Fin (2 * k + 1) → Fin (k - 1))) ^ 2 := by ring
  have hBadNat : Bad.card ≤ (2 * k + 1).factorial * ((k + 2) * (6 * k * (3 * k - 2).factorial)) *
      (Fintype.card (Fin (2 * k + 1) → Fin (k - 1))) ^ 2 := by
    rw [hpartBad]
    calc ∑ g₂ : Equiv.Perm (Fin (2 * k + 1)), (Bad.filter fun ω => ω.1.1 = g₂).card
        ≤ ∑ _ : Equiv.Perm (Fin (2 * k + 1)),
            (k + 2) * (6 * k * (3 * k - 2).factorial) *
              (Fintype.card (Fin (2 * k + 1) → Fin (k - 1))) ^ 2 :=
          Finset.sum_le_sum fun g₂ _ => hrowBad g₂
      _ = (2 * k + 1).factorial * ((k + 2) * (6 * k * (3 * k - 2).factorial)) *
            (Fintype.card (Fin (2 * k + 1) → Fin (k - 1))) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
            smul_eq_mul]
          ring
  have hTotalCard : Fintype.card (SampleSpace k) =
      (2 * k + 1).factorial * (3 * k).factorial *
        (Fintype.card (Fin (2 * k + 1) → Fin (k - 1))) ^ 2 := by
    simp only [SampleSpace, SampleLeft, SampleRight, Fintype.card_prod, Fintype.card_perm,
      Fintype.card_fin]
    ring
  have hfac3k : (3 * k).factorial = 3 * k * (3 * k - 1) * (3 * k - 2).factorial := by
    have h1 : 3 * k = (3 * k - 1) + 1 := by omega
    have h2 : 3 * k - 1 = (3 * k - 2) + 1 := by omega
    conv_lhs => rw [h1, Nat.factorial_succ, ← h1]
    conv_lhs => rw [h2, Nat.factorial_succ, ← h2]
    ring
  have h4bad : 4 * Bad.card ≤ 3 * Fintype.card (SampleSpace k) := by
    have h34 : 4 * ((k + 2) * (6 * k)) ≤ 3 * (3 * k * (3 * k - 1)) := by
      zify [show 1 ≤ 3 * k by omega]
      nlinarith
    calc 4 * Bad.card
        ≤ 4 * ((2 * k + 1).factorial * ((k + 2) * (6 * k * (3 * k - 2).factorial)) *
            (Fintype.card (Fin (2 * k + 1) → Fin (k - 1))) ^ 2) :=
          Nat.mul_le_mul_left 4 hBadNat
      _ = (4 * ((k + 2) * (6 * k))) *
            ((2 * k + 1).factorial * (3 * k - 2).factorial *
              (Fintype.card (Fin (2 * k + 1) → Fin (k - 1))) ^ 2) := by ring
      _ ≤ (3 * (3 * k * (3 * k - 1))) *
            ((2 * k + 1).factorial * (3 * k - 2).factorial *
              (Fintype.card (Fin (2 * k + 1) → Fin (k - 1))) ^ 2) :=
          Nat.mul_le_mul_right _ h34
      _ = 3 * ((2 * k + 1).factorial * (3 * k * (3 * k - 1) * (3 * k - 2).factorial) *
            (Fintype.card (Fin (2 * k + 1) → Fin (k - 1))) ^ 2) := by ring
      _ = 3 * Fintype.card (SampleSpace k) := by rw [← hfac3k, ← hTotalCard]
  have hreal : (4 : ℝ) * (Bad.card : ℝ) ≤ 3 * (Fintype.card (SampleSpace k) : ℝ) := by
    exact_mod_cast h4bad
  linarith

/-- Injectivity of cyclic shift `d ↦ (r + 1 + d) % k` on `0 ≤ d < k - 1`. -/
private theorem mod_add_one_inj {k r d₁ d₂ : ℕ} (hk : 2 ≤ k) (hr : r < k)
    (hd₁ : d₁ < k - 1) (hd₂ : d₂ < k - 1) (h : (r + 1 + d₁) % k = (r + 1 + d₂) % k) :
    d₁ = d₂ := by
  by_cases hs1 : r + 1 + d₁ < k <;> by_cases hs2 : r + 1 + d₂ < k
  · rw [Nat.mod_eq_of_lt hs1, Nat.mod_eq_of_lt hs2] at h; omega
  · rw [Nat.mod_eq_of_lt hs1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hs2] at h; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega

/-- Left-factor `(g₂, δ_a)` containment bound for `card_sample_contained_le`. -/
private theorem card_sampleLeft_contained_le {k : ℕ} (hk : 20 ≤ k)
    (U : Finset (Fin (2 * k + 1))) (T₀ : Finset (Fin (2 * k)))
    (hT₀lt : ∀ v ∈ T₀, v.val < k) (hT₀ge2 : 2 ≤ T₀.card) :
    let hk2 : 2 ≤ k := by omega
    (((Finset.univ : Finset (SampleLeft k)).filter
      fun l => ∀ i ∈ U, sampleB hk2 l.1 i ∈ T₀ ∧ sampleA₁ hk2 l.1 l.2 i ∈ T₀).card : ℝ) ≤
      ((5 / 4 : ℝ) * (T₀.card : ℝ) / (k : ℝ)) ^ U.card *
      ((6 / 5 : ℝ) * (T₀.card : ℝ) / (k : ℝ)) ^ U.card *
      (((2 * k + 1).factorial : ℝ) * ((k - 1 : ℕ) : ℝ) ^ (2 * k + 1)) := by
  classical
  have hk2 : 2 ≤ k := by omega
  dsimp only
  set LSet := (Finset.univ : Finset (SampleLeft k)).filter
    fun l => ∀ i ∈ U, sampleB hk2 l.1 i ∈ T₀ ∧ sampleA₁ hk2 l.1 l.2 i ∈ T₀
  let proj₂ : Fin (2 * k + 1) → Fin (2 * k) := fun x =>
    ⟨x.val % k, by have := Nat.mod_lt x.val (by omega : 0 < k); omega⟩
  set A₂ : Finset (Fin (2 * k + 1)) := Finset.univ.filter fun x => proj₂ x ∈ T₀
  have hA₂card : A₂.card ≤ 2 * T₀.card + 1 := by
    have hpart : A₂.card = ∑ v ∈ T₀, (A₂.filter fun x => proj₂ x = v).card :=
      Finset.card_eq_sum_card_fiberwise fun x hx => (Finset.mem_filter.mp hx).2
    rw [hpart]
    have hfib : ∀ v ∈ T₀, (A₂.filter fun x => proj₂ x = v).card ≤ if v.val = 0 then 3 else 2 := by
      intro v hv
      have hvlt : v.val < k := hT₀lt v hv
      split_ifs with hv0
      · have hmap : (A₂.filter fun x => proj₂ x = v).card ≤ (Finset.range 3).card := by
          refine Finset.card_le_card_of_injOn (fun x => x.val / k)
            (fun x _ => Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by omega))) ?_
          intro a ha b hb hdiv
          dsimp only at hdiv
          have hma : a.val % k = v.val := congrArg Fin.val (Finset.mem_filter.mp ha).2
          have hmb : b.val % k = v.val := congrArg Fin.val (Finset.mem_filter.mp hb).2
          apply Fin.ext
          rw [← Nat.div_add_mod a.val k, ← Nat.div_add_mod b.val k, hdiv, hma, hmb]
        simpa using hmap
      · have hmap : (A₂.filter fun x => proj₂ x = v).card ≤ (Finset.range 2).card := by
          refine Finset.card_le_card_of_injOn (fun x => x.val / k)
            (fun x hx => Finset.mem_range.mpr (by
              have hm : x.val % k = v.val := congrArg Fin.val (Finset.mem_filter.mp hx).2
              have hxlt : x.val < 2 * k := by
                by_contra hge
                have hxeq : x.val = 2 * k := by omega
                rw [hxeq, Nat.mul_mod_left] at hm
                exact hv0 hm.symm
              exact Nat.div_lt_of_lt_mul (by omega))) ?_
          intro a ha b hb hdiv
          dsimp only at hdiv
          have hma : a.val % k = v.val := congrArg Fin.val (Finset.mem_filter.mp ha).2
          have hmb : b.val % k = v.val := congrArg Fin.val (Finset.mem_filter.mp hb).2
          apply Fin.ext
          rw [← Nat.div_add_mod a.val k, ← Nat.div_add_mod b.val k, hdiv, hma, hmb]
        simpa using hmap
    calc ∑ v ∈ T₀, (A₂.filter fun x => proj₂ x = v).card
        ≤ ∑ v ∈ T₀, (if v.val = 0 then 3 else 2) := Finset.sum_le_sum hfib
      _ = ∑ v ∈ T₀, (2 + if v.val = 0 then 1 else 0) :=
          Finset.sum_congr rfl fun v _ => by split_ifs <;> rfl
      _ = 2 * T₀.card + ∑ v ∈ T₀, (if v.val = 0 then 1 else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ 2 * T₀.card + 1 := by
          have hle1 : (∑ v ∈ T₀, if v.val = 0 then 1 else 0) ≤ 1 := by
            rw [← Finset.card_filter]
            refine Finset.card_le_one.mpr fun a ha b hb => ?_
            exact Fin.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
          omega
  set GoodG₂ := (Finset.univ : Finset (Equiv.Perm (Fin (2 * k + 1)))).filter fun g₂ => ∀ i ∈ U, g₂ i ∈ A₂
  have hLcard_nat : LSet.card ≤ GoodG₂.card * T₀.card ^ U.card * (k - 1) ^ (2 * k + 1 - U.card) := by
    have hpart : LSet.card = ∑ g₂ ∈ GoodG₂, (LSet.filter fun l => l.1 = g₂).card := by
      refine Finset.card_eq_sum_card_fiberwise fun l hl => ?_
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hl).2 i hi).1⟩
    rw [hpart]
    have hfib : ∀ g₂ ∈ GoodG₂,
        (LSet.filter fun l => l.1 = g₂).card ≤ T₀.card ^ U.card * (k - 1) ^ (2 * k + 1 - U.card) := by
      intro g₂ _
      let allowed : Fin (2 * k + 1) → Finset (Fin (k - 1)) := fun i =>
        if i ∈ U then
          Finset.univ.filter fun d =>
            (⟨((g₂ i).val % k + 1 + d.val) % k, by
              have := Nat.mod_lt ((g₂ i).val % k + 1 + d.val) (by omega : 0 < k); omega⟩ : Fin (2 * k)) ∈ T₀
        else Finset.univ
      have hsub : (LSet.filter fun l => l.1 = g₂).image Prod.snd ⊆ Fintype.piFinset allowed := by
        intro δ hδ
        rcases Finset.mem_image.mp hδ with ⟨⟨g, δ'⟩, hmem, rfl⟩
        obtain ⟨hL, rfl⟩ := Finset.mem_filter.mp hmem
        refine Fintype.mem_piFinset.mpr fun i => ?_
        dsimp only [allowed]
        split_ifs with hiU
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hL).2 i hiU).2⟩
        · exact Finset.mem_univ _
      have hallow_card : ∀ i : Fin (2 * k + 1), (allowed i).card ≤ if i ∈ U then T₀.card else k - 1 := by
        intro i
        dsimp only [allowed]
        split_ifs with hiU
        · refine Finset.card_le_card_of_injOn
            (fun d : Fin (k - 1) => (⟨((g₂ i).val % k + 1 + d.val) % k, by
              have := Nat.mod_lt ((g₂ i).val % k + 1 + d.val) (by omega : 0 < k); omega⟩ : Fin (2 * k)))
            (fun d hd => (Finset.mem_filter.mp hd).2) ?_
          intro d₁ _ d₂ _ heq
          exact Fin.ext (mod_add_one_inj hk2 (Nat.mod_lt _ (by omega)) d₁.isLt d₂.isLt
            (congrArg Fin.val heq))
        · simp
      have himEq : ((LSet.filter fun l => l.1 = g₂).image Prod.snd).card = (LSet.filter fun l => l.1 = g₂).card :=
        Finset.card_image_of_injOn fun a ha b hb heq =>
          Prod.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) heq
      calc (LSet.filter fun l => l.1 = g₂).card
          = ((LSet.filter fun l => l.1 = g₂).image Prod.snd).card := himEq.symm
        _ ≤ (Fintype.piFinset allowed).card := Finset.card_le_card hsub
        _ = ∏ i : Fin (2 * k + 1), (allowed i).card := Fintype.card_piFinset allowed
        _ ≤ ∏ i : Fin (2 * k + 1), (if i ∈ U then T₀.card else k - 1) :=
            Finset.prod_le_prod fun i _ => hallow_card i
        _ = (∏ _ ∈ U, T₀.card) * (∏ _ ∈ Finset.univ \ U, (k - 1)) := by
            rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => i ∈ U)]
            congr 1
            · have hf : Finset.univ.filter (fun i : Fin (2 * k + 1) => i ∈ U) = U := by ext i; simp
              rw [hf]; exact Finset.prod_congr rfl fun i hi => by simp [hi]
            · have hf : Finset.univ.filter (fun i : Fin (2 * k + 1) => i ∉ U) = Finset.univ \ U := by ext i; simp
              rw [hf]; exact Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_sdiff.mp hi).2]
        _ = T₀.card ^ U.card * (k - 1) ^ (2 * k + 1 - U.card) := by
            rw [Finset.prod_const, Finset.prod_const,
                Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, Fintype.card_fin]
    calc ∑ g₂ ∈ GoodG₂, (LSet.filter fun l => l.1 = g₂).card
        ≤ ∑ _ ∈ GoodG₂, T₀.card ^ U.card * (k - 1) ^ (2 * k + 1 - U.card) := Finset.sum_le_sum hfib
      _ = GoodG₂.card * T₀.card ^ U.card * (k - 1) ^ (2 * k + 1 - U.card) := by
          rw [Finset.sum_const, smul_eq_mul]; ring
  have hG2 := card_perm_maps_into_le U A₂ (by omega)
  have hA2ratio : (A₂.card : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ≤ (5 / 4 : ℝ) * (T₀.card : ℝ) / (k : ℝ) := by
    have h1 : (A₂.card : ℝ) ≤ (5 / 2 : ℝ) * (T₀.card : ℝ) := by
      have hnat : 2 * A₂.card ≤ 5 * T₀.card := by omega
      have hr : (2 : ℝ) * (A₂.card : ℝ) ≤ 5 * (T₀.card : ℝ) := by exact_mod_cast hnat
      linarith
    have hpos1 : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by positivity
    have hden : (2 : ℝ) * (k : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by push_cast; linarith
    calc (A₂.card : ℝ) / ((2 * k + 1 : ℕ) : ℝ)
        ≤ ((5 / 2 : ℝ) * (T₀.card : ℝ)) / ((2 * k + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right h1 (le_of_lt hpos1)
      _ ≤ ((5 / 2 : ℝ) * (T₀.card : ℝ)) / (2 * (k : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = (5 / 4 : ℝ) * (T₀.card : ℝ) / (k : ℝ) := by ring
  have hkm1 : (1 : ℝ) / ((k - 1 : ℕ) : ℝ) ≤ (6 / 5 : ℝ) / (k : ℝ) := by
    have hpos1 : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
      have : 1 ≤ k - 1 := by omega
      exact_mod_cast this
    have hpos2 : (0 : ℝ) < (k : ℝ) := by positivity
    rw [div_le_div_iff₀ hpos1 hpos2]
    have hnat : 5 * k ≤ 6 * (k - 1) := by omega
    have hr : (5 : ℝ) * (k : ℝ) ≤ 6 * ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hUle : U.card ≤ 2 * k + 1 := by
    calc U.card ≤ (Finset.univ : Finset (Fin (2 * k + 1))).card := Finset.card_le_card (Finset.subset_univ U)
      _ = 2 * k + 1 := by simp
  have hpow_split : ((k - 1 : ℕ) : ℝ) ^ (2 * k + 1) =
      ((k - 1 : ℕ) : ℝ) ^ U.card * ((k - 1 : ℕ) : ℝ) ^ (2 * k + 1 - U.card) := by
    rw [← pow_add, Nat.add_sub_of_le hUle]
  have hbase1 : ((A₂.card : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) ^ U.card ≤
      ((5 / 4 : ℝ) * (T₀.card : ℝ) / (k : ℝ)) ^ U.card :=
    pow_le_pow_left₀ (by positivity) hA2ratio U.card
  have hbase2 : ((T₀.card : ℝ) / ((k - 1 : ℕ) : ℝ)) ^ U.card ≤
      ((6 / 5 : ℝ) * (T₀.card : ℝ) / (k : ℝ)) ^ U.card := by
    refine pow_le_pow_left₀ (by positivity) ?_ U.card
    have hmul := mul_le_mul_of_nonneg_left hkm1 (show (0 : ℝ) ≤ (T₀.card : ℝ) by positivity)
    linarith [show (T₀.card : ℝ) * ((1 : ℝ) / ((k - 1 : ℕ) : ℝ)) = (T₀.card : ℝ) / ((k - 1 : ℕ) : ℝ) by ring,
              show (T₀.card : ℝ) * ((6 / 5 : ℝ) / (k : ℝ)) = (6 / 5 : ℝ) * (T₀.card : ℝ) / (k : ℝ) by ring]
  have hLr : (LSet.card : ℝ) ≤ (GoodG₂.card : ℝ) * (T₀.card : ℝ) ^ U.card *
      ((k - 1 : ℕ) : ℝ) ^ (2 * k + 1 - U.card) := by exact_mod_cast hLcard_nat
  have hposk1 : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
    have : 1 ≤ k - 1 := by omega
    exact_mod_cast this
  have hrew : (T₀.card : ℝ) ^ U.card * ((k - 1 : ℕ) : ℝ) ^ (2 * k + 1 - U.card) =
      ((T₀.card : ℝ) / ((k - 1 : ℕ) : ℝ)) ^ U.card * ((k - 1 : ℕ) : ℝ) ^ (2 * k + 1) := by
    rw [hpow_split, div_pow]
    field_simp
  calc (LSet.card : ℝ)
      ≤ (GoodG₂.card : ℝ) * ((T₀.card : ℝ) ^ U.card * ((k - 1 : ℕ) : ℝ) ^ (2 * k + 1 - U.card)) := by linarith
    _ = (GoodG₂.card : ℝ) * (((T₀.card : ℝ) / ((k - 1 : ℕ) : ℝ)) ^ U.card * ((k - 1 : ℕ) : ℝ) ^ (2 * k + 1)) := by
        rw [hrew]
    _ ≤ (((A₂.card : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) ^ U.card * ((2 * k + 1).factorial : ℝ)) *
        (((T₀.card : ℝ) / ((k - 1 : ℕ) : ℝ)) ^ U.card * ((k - 1 : ℕ) : ℝ) ^ (2 * k + 1)) :=
        mul_le_mul_of_nonneg_right hG2 (by positivity)
    _ ≤ (((5 / 4 : ℝ) * (T₀.card : ℝ) / (k : ℝ)) ^ U.card * ((2 * k + 1).factorial : ℝ)) *
        (((6 / 5 : ℝ) * (T₀.card : ℝ) / (k : ℝ)) ^ U.card * ((k - 1 : ℕ) : ℝ) ^ (2 * k + 1)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hbase1 (by positivity))
          (mul_le_mul_of_nonneg_right hbase2 (by positivity)) (by positivity) (by positivity)
    _ = ((5 / 4 : ℝ) * (T₀.card : ℝ) / (k : ℝ)) ^ U.card *
        ((6 / 5 : ℝ) * (T₀.card : ℝ) / (k : ℝ)) ^ U.card *
        (((2 * k + 1).factorial : ℝ) * ((k - 1 : ℕ) : ℝ) ^ (2 * k + 1)) := by ring

/-- Right-factor `(g₃, δ_b)` containment bound for `card_sample_contained_le`. -/
private theorem card_sampleRight_contained_le {k : ℕ} (hk : 20 ≤ k)
    (U : Finset (Fin (2 * k + 1))) (T₁ : Finset (Fin (2 * k))) :
    let hk2 : 2 ≤ k := by omega
    (((Finset.univ : Finset (SampleRight k)).filter
      fun r => ∀ i ∈ U, sampleC hk2 r.1 i ∈ T₁ ∧ sampleA₂ hk2 r.1 r.2 i ∈ T₁).card : ℝ) ≤
      ((T₁.card : ℝ) / (k : ℝ)) ^ U.card *
      ((6 / 5 : ℝ) * (T₁.card : ℝ) / (k : ℝ)) ^ U.card *
      (((3 * k).factorial : ℝ) * ((k - 1 : ℕ) : ℝ) ^ (2 * k + 1)) := by
  classical
  have hk2 : 2 ≤ k := by omega
  dsimp only
  set RSet := (Finset.univ : Finset (SampleRight k)).filter
    fun r => ∀ i ∈ U, sampleC hk2 r.1 i ∈ T₁ ∧ sampleA₂ hk2 r.1 r.2 i ∈ T₁
  let embU : Fin (2 * k + 1) ↪ Fin (3 * k) :=
    ⟨fun i => ⟨i.val, by omega⟩, fun a b h => Fin.ext (congrArg (Fin.val : Fin (3 * k) → ℕ) h)⟩
  set U3 : Finset (Fin (3 * k)) := U.map embU
  have hU3card : U3.card = U.card := Finset.card_map embU
  let proj₃ : Fin (3 * k) → Fin (2 * k) := fun x =>
    ⟨k + x.val % k, by have := Nat.mod_lt x.val (by omega : 0 < k); omega⟩
  set A₃ : Finset (Fin (3 * k)) := Finset.univ.filter fun x => proj₃ x ∈ T₁
  have hA₃card : A₃.card ≤ 3 * T₁.card := by
    have hpart : A₃.card = ∑ v ∈ T₁, (A₃.filter fun x => proj₃ x = v).card :=
      Finset.card_eq_sum_card_fiberwise fun x hx => (Finset.mem_filter.mp hx).2
    rw [hpart]
    have hfib : ∀ v ∈ T₁, (A₃.filter fun x => proj₃ x = v).card ≤ 3 := by
      intro v _
      have hmap : (A₃.filter fun x => proj₃ x = v).card ≤ (Finset.range 3).card := by
        refine Finset.card_le_card_of_injOn (fun x => x.val / k)
          (fun x _ => Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by omega))) ?_
        intro a ha b hb hdiv
        dsimp only at hdiv
        have hma : k + a.val % k = v.val := congrArg Fin.val (Finset.mem_filter.mp ha).2
        have hmb : k + b.val % k = v.val := congrArg Fin.val (Finset.mem_filter.mp hb).2
        have hmab : a.val % k = b.val % k := by omega
        apply Fin.ext
        rw [← Nat.div_add_mod a.val k, ← Nat.div_add_mod b.val k, hdiv, hmab]
      simpa using hmap
    calc ∑ v ∈ T₁, (A₃.filter fun x => proj₃ x = v).card
        ≤ ∑ _ ∈ T₁, 3 := Finset.sum_le_sum hfib
      _ = 3 * T₁.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  set GoodG₃ := (Finset.univ : Finset (Equiv.Perm (Fin (3 * k)))).filter fun g₃ => ∀ u ∈ U3, g₃ u ∈ A₃
  have hRcard_nat : RSet.card ≤ GoodG₃.card * T₁.card ^ U.card * (k - 1) ^ (2 * k + 1 - U.card) := by
    have hpart : RSet.card = ∑ g₃ ∈ GoodG₃, (RSet.filter fun r => r.1 = g₃).card := by
      refine Finset.card_eq_sum_card_fiberwise fun r hr => ?_
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u hu => ?_⟩
      rcases Finset.mem_map.mp hu with ⟨i, hi, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hr).2 i hi).1⟩
    rw [hpart]
    have hfib : ∀ g₃ ∈ GoodG₃,
        (RSet.filter fun r => r.1 = g₃).card ≤ T₁.card ^ U.card * (k - 1) ^ (2 * k + 1 - U.card) := by
      intro g₃ _
      let allowed : Fin (2 * k + 1) → Finset (Fin (k - 1)) := fun i =>
        if i ∈ U then
          Finset.univ.filter fun d =>
            (⟨k + ((g₃ ⟨i.val, by omega⟩).val % k + 1 + d.val) % k, by
              have := Nat.mod_lt ((g₃ ⟨i.val, by omega⟩).val % k + 1 + d.val) (by omega : 0 < k); omega⟩ : Fin (2 * k)) ∈ T₁
        else Finset.univ
      have hsub : (RSet.filter fun r => r.1 = g₃).image Prod.snd ⊆ Fintype.piFinset allowed := by
        intro δ hδ
        rcases Finset.mem_image.mp hδ with ⟨⟨g, δ'⟩, hmem, rfl⟩
        obtain ⟨hR, rfl⟩ := Finset.mem_filter.mp hmem
        refine Fintype.mem_piFinset.mpr fun i => ?_
        dsimp only [allowed]
        split_ifs with hiU
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hR).2 i hiU).2⟩
        · exact Finset.mem_univ _
      have hallow_card : ∀ i : Fin (2 * k + 1), (allowed i).card ≤ if i ∈ U then T₁.card else k - 1 := by
        intro i
        dsimp only [allowed]
        split_ifs with hiU
        · refine Finset.card_le_card_of_injOn
            (fun d : Fin (k - 1) => (⟨k + ((g₃ ⟨i.val, by omega⟩).val % k + 1 + d.val) % k, by
              have := Nat.mod_lt ((g₃ ⟨i.val, by omega⟩).val % k + 1 + d.val) (by omega : 0 < k); omega⟩ : Fin (2 * k)))
            (fun d hd => (Finset.mem_filter.mp hd).2) ?_
          intro d₁ _ d₂ _ heq
          have hv := congrArg Fin.val heq
          dsimp only at hv
          exact Fin.ext (mod_add_one_inj hk2 (r := (g₃ ⟨i.val, by omega⟩).val % k)
            (Nat.mod_lt _ (by omega)) d₁.isLt d₂.isLt (Nat.add_left_cancel hv))
        · simp
      have himEq : ((RSet.filter fun r => r.1 = g₃).image Prod.snd).card = (RSet.filter fun r => r.1 = g₃).card :=
        Finset.card_image_of_injOn fun a ha b hb heq =>
          Prod.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) heq
      calc (RSet.filter fun r => r.1 = g₃).card
          = ((RSet.filter fun r => r.1 = g₃).image Prod.snd).card := himEq.symm
        _ ≤ (Fintype.piFinset allowed).card := Finset.card_le_card hsub
        _ = ∏ i : Fin (2 * k + 1), (allowed i).card := Fintype.card_piFinset allowed
        _ ≤ ∏ i : Fin (2 * k + 1), (if i ∈ U then T₁.card else k - 1) :=
            Finset.prod_le_prod fun i _ => hallow_card i
        _ = (∏ _ ∈ U, T₁.card) * (∏ _ ∈ Finset.univ \ U, (k - 1)) := by
            rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => i ∈ U)]
            congr 1
            · have hf : Finset.univ.filter (fun i : Fin (2 * k + 1) => i ∈ U) = U := by ext i; simp
              rw [hf]; exact Finset.prod_congr rfl fun i hi => by simp [hi]
            · have hf : Finset.univ.filter (fun i : Fin (2 * k + 1) => i ∉ U) = Finset.univ \ U := by ext i; simp
              rw [hf]; exact Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_sdiff.mp hi).2]
        _ = T₁.card ^ U.card * (k - 1) ^ (2 * k + 1 - U.card) := by
            rw [Finset.prod_const, Finset.prod_const,
                Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, Fintype.card_fin]
    calc ∑ g₃ ∈ GoodG₃, (RSet.filter fun r => r.1 = g₃).card
        ≤ ∑ _ ∈ GoodG₃, T₁.card ^ U.card * (k - 1) ^ (2 * k + 1 - U.card) := Finset.sum_le_sum hfib
      _ = GoodG₃.card * T₁.card ^ U.card * (k - 1) ^ (2 * k + 1 - U.card) := by
          rw [Finset.sum_const, smul_eq_mul]; ring
  have hG3 := card_perm_maps_into_le U3 A₃ (by omega)
  rw [hU3card] at hG3
  have hA3ratio : (A₃.card : ℝ) / ((3 * k : ℕ) : ℝ) ≤ (T₁.card : ℝ) / (k : ℝ) := by
    have h1 : (A₃.card : ℝ) ≤ 3 * (T₁.card : ℝ) := by exact_mod_cast hA₃card
    have hcast : ((3 * k : ℕ) : ℝ) = 3 * (k : ℝ) := by push_cast; ring
    rw [hcast]
    calc (A₃.card : ℝ) / (3 * (k : ℝ))
        ≤ (3 * (T₁.card : ℝ)) / (3 * (k : ℝ)) := div_le_div_of_nonneg_right h1 (by positivity)
      _ = (T₁.card : ℝ) / (k : ℝ) := by field_simp
  have hkm1 : (1 : ℝ) / ((k - 1 : ℕ) : ℝ) ≤ (6 / 5 : ℝ) / (k : ℝ) := by
    have hpos1 : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
      have : 1 ≤ k - 1 := by omega
      exact_mod_cast this
    have hpos2 : (0 : ℝ) < (k : ℝ) := by positivity
    rw [div_le_div_iff₀ hpos1 hpos2]
    have hnat : 5 * k ≤ 6 * (k - 1) := by omega
    have hr : (5 : ℝ) * (k : ℝ) ≤ 6 * ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hUle : U.card ≤ 2 * k + 1 := by
    calc U.card ≤ (Finset.univ : Finset (Fin (2 * k + 1))).card := Finset.card_le_card (Finset.subset_univ U)
      _ = 2 * k + 1 := by simp
  have hpow_split : ((k - 1 : ℕ) : ℝ) ^ (2 * k + 1) =
      ((k - 1 : ℕ) : ℝ) ^ U.card * ((k - 1 : ℕ) : ℝ) ^ (2 * k + 1 - U.card) := by
    rw [← pow_add, Nat.add_sub_of_le hUle]
  have hbase1 : ((A₃.card : ℝ) / ((3 * k : ℕ) : ℝ)) ^ U.card ≤
      ((T₁.card : ℝ) / (k : ℝ)) ^ U.card :=
    pow_le_pow_left₀ (by positivity) hA3ratio U.card
  have hbase2 : ((T₁.card : ℝ) / ((k - 1 : ℕ) : ℝ)) ^ U.card ≤
      ((6 / 5 : ℝ) * (T₁.card : ℝ) / (k : ℝ)) ^ U.card := by
    refine pow_le_pow_left₀ (by positivity) ?_ U.card
    have hmul := mul_le_mul_of_nonneg_left hkm1 (show (0 : ℝ) ≤ (T₁.card : ℝ) by positivity)
    linarith [show (T₁.card : ℝ) * ((1 : ℝ) / ((k - 1 : ℕ) : ℝ)) = (T₁.card : ℝ) / ((k - 1 : ℕ) : ℝ) by ring,
              show (T₁.card : ℝ) * ((6 / 5 : ℝ) / (k : ℝ)) = (6 / 5 : ℝ) * (T₁.card : ℝ) / (k : ℝ) by ring]
  have hRr : (RSet.card : ℝ) ≤ (GoodG₃.card : ℝ) * (T₁.card : ℝ) ^ U.card *
      ((k - 1 : ℕ) : ℝ) ^ (2 * k + 1 - U.card) := by exact_mod_cast hRcard_nat
  have hposk1 : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
    have : 1 ≤ k - 1 := by omega
    exact_mod_cast this
  have hrew : (T₁.card : ℝ) ^ U.card * ((k - 1 : ℕ) : ℝ) ^ (2 * k + 1 - U.card) =
      ((T₁.card : ℝ) / ((k - 1 : ℕ) : ℝ)) ^ U.card * ((k - 1 : ℕ) : ℝ) ^ (2 * k + 1) := by
    rw [hpow_split, div_pow]
    field_simp
  calc (RSet.card : ℝ)
      ≤ (GoodG₃.card : ℝ) * ((T₁.card : ℝ) ^ U.card * ((k - 1 : ℕ) : ℝ) ^ (2 * k + 1 - U.card)) := by linarith
    _ = (GoodG₃.card : ℝ) * (((T₁.card : ℝ) / ((k - 1 : ℕ) : ℝ)) ^ U.card * ((k - 1 : ℕ) : ℝ) ^ (2 * k + 1)) := by
        rw [hrew]
    _ ≤ (((A₃.card : ℝ) / ((3 * k : ℕ) : ℝ)) ^ U.card * ((3 * k).factorial : ℝ)) *
        (((T₁.card : ℝ) / ((k - 1 : ℕ) : ℝ)) ^ U.card * ((k - 1 : ℕ) : ℝ) ^ (2 * k + 1)) :=
        mul_le_mul_of_nonneg_right hG3 (by positivity)
    _ ≤ (((T₁.card : ℝ) / (k : ℝ)) ^ U.card * ((3 * k).factorial : ℝ)) *
        (((6 / 5 : ℝ) * (T₁.card : ℝ) / (k : ℝ)) ^ U.card * ((k - 1 : ℕ) : ℝ) ^ (2 * k + 1)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hbase1 (by positivity))
          (mul_le_mul_of_nonneg_right hbase2 (by positivity)) (by positivity) (by positivity)
    _ = ((T₁.card : ℝ) / (k : ℝ)) ^ U.card *
        ((6 / 5 : ℝ) * (T₁.card : ℝ) / (k : ℝ)) ^ U.card *
        (((3 * k).factorial : ℝ) * ((k - 1 : ℕ) : ℝ) ^ (2 * k + 1)) := by ring

/-- **Per-`(U, T)` Containment Probability Bound (`card_sample_contained_le`):**
For any `U ⊆ Fin (2*k+1)` of size `s ≥ 1` and `T ⊆ Fin (2*k)` of size `t`, the number of
samples `ω : SampleSpace k` with `∀ i ∈ U, sampleVars hk ω i ⊆ T` is at most
`(2 * (t / (2 * k)) ^ 4) ^ s * |SampleSpace k|`. -/
private theorem card_sample_contained_le {k : ℕ} (hk : 20 ≤ k)
    (U : Finset (Fin (2 * k + 1))) (hU1 : 1 ≤ U.card) (T : Finset (Fin (2 * k))) :
    let hk2 : 2 ≤ k := by omega
    (((Finset.univ : Finset (SampleSpace k)).filter
      fun ω => ∀ i ∈ U, sampleVars hk2 ω i ⊆ T).card : ℝ) ≤
      (2 * ((T.card : ℝ) / (2 * (k : ℝ))) ^ 4) ^ U.card * (Fintype.card (SampleSpace k) : ℝ) := by
  classical
  have hk2 : 2 ≤ k := by omega
  dsimp only
  set S := (Finset.univ : Finset (SampleSpace k)).filter fun ω => ∀ i ∈ U, sampleVars hk2 ω i ⊆ T
  set T₀ := T.filter fun v => v.val < k
  set T₁ := T.filter fun v => ¬ v.val < k
  have hTsum : T₀.card + T₁.card = T.card := by
    simpa [T₀, T₁] using Finset.card_filter_add_card_filter_not (s := T) (p := fun v : Fin (2 * k) => v.val < k)
  by_cases hne : S.Nonempty
  · obtain ⟨ω₀, hω₀⟩ := hne
    have hω₀T := (Finset.mem_filter.mp hω₀).2
    obtain ⟨i₀, hi₀U⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
    have hdist₀ := sample_distinct hk2 ω₀ i₀
    have hT₀ge2 : 2 ≤ T₀.card := by
      have hsub : ({sampleA₁ hk2 ω₀.1.1 ω₀.1.2 i₀, sampleB hk2 ω₀.1.1 i₀} : Finset _) ⊆ T₀ := by
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hω₀T i₀ hi₀U (by simp [sampleVars]), Nat.mod_lt _ (by omega)⟩
        · exact Finset.mem_filter.mpr ⟨hω₀T i₀ hi₀U (by simp [sampleVars]), Nat.mod_lt _ (by omega)⟩
      calc 2 = ({sampleA₁ hk2 ω₀.1.1 ω₀.1.2 i₀, sampleB hk2 ω₀.1.1 i₀} : Finset _).card :=
              (Finset.card_pair hdist₀.2.1).symm
        _ ≤ T₀.card := Finset.card_le_card hsub
    set LSet := (Finset.univ : Finset (SampleLeft k)).filter
      fun l => ∀ i ∈ U, sampleB hk2 l.1 i ∈ T₀ ∧ sampleA₁ hk2 l.1 l.2 i ∈ T₀
    set RSet := (Finset.univ : Finset (SampleRight k)).filter
      fun r => ∀ i ∈ U, sampleC hk2 r.1 i ∈ T₁ ∧ sampleA₂ hk2 r.1 r.2 i ∈ T₁
    have hSsub : S ⊆ LSet ×ˢ RSet := by
      intro ω hω
      have hT := (Finset.mem_filter.mp hω).2
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩⟩
      · exact ⟨Finset.mem_filter.mpr ⟨hT i hi (by simp [sampleVars]), Nat.mod_lt _ (by omega)⟩,
               Finset.mem_filter.mpr ⟨hT i hi (by simp [sampleVars]), Nat.mod_lt _ (by omega)⟩⟩
      · exact ⟨Finset.mem_filter.mpr ⟨hT i hi (by simp [sampleVars]), by simp [sampleC]⟩,
               Finset.mem_filter.mpr ⟨hT i hi (by simp [sampleVars]), by simp [sampleA₂]⟩⟩
    have hLreal : (LSet.card : ℝ) ≤
        ((5 / 4 : ℝ) * (T₀.card : ℝ) / (k : ℝ)) ^ U.card *
        ((6 / 5 : ℝ) * (T₀.card : ℝ) / (k : ℝ)) ^ U.card *
        (((2 * k + 1).factorial : ℝ) * ((k - 1 : ℕ) : ℝ) ^ (2 * k + 1)) :=
      card_sampleLeft_contained_le hk U T₀ (fun v hv => (Finset.mem_filter.mp hv).2) hT₀ge2
    have hRreal : (RSet.card : ℝ) ≤
        ((T₁.card : ℝ) / (k : ℝ)) ^ U.card *
        ((6 / 5 : ℝ) * (T₁.card : ℝ) / (k : ℝ)) ^ U.card *
        (((3 * k).factorial : ℝ) * ((k - 1 : ℕ) : ℝ) ^ (2 * k + 1)) :=
      card_sampleRight_contained_le hk U T₁
    have hamgm : ((5 / 4 : ℝ) * (T₀.card : ℝ) / (k : ℝ)) *
        ((6 / 5 : ℝ) * (T₀.card : ℝ) / (k : ℝ)) *
        ((T₁.card : ℝ) / (k : ℝ)) *
        ((6 / 5 : ℝ) * (T₁.card : ℝ) / (k : ℝ)) ≤
        2 * ((T.card : ℝ) / (2 * (k : ℝ))) ^ 4 := by
      have hts : (T₀.card : ℝ) + (T₁.card : ℝ) = (T.card : ℝ) := by exact_mod_cast hTsum
      have hprod4 : 4 * (T₀.card : ℝ) * (T₁.card : ℝ) ≤ (T.card : ℝ) ^ 2 := by
        nlinarith [sq_nonneg ((T₀.card : ℝ) - (T₁.card : ℝ))]
      have hsq : (4 * (T₀.card : ℝ) * (T₁.card : ℝ)) ^ 2 ≤ ((T.card : ℝ) ^ 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hprod4 2
      have hkpos : (0 : ℝ) < (k : ℝ) ^ 4 := by positivity
      have hnum : (9 / 5 : ℝ) * ((T₀.card : ℝ) ^ 2 * (T₁.card : ℝ) ^ 2) ≤ (2 / 16 : ℝ) * (T.card : ℝ) ^ 4 := by
        nlinarith
      have hdiv := div_le_div_of_nonneg_right hnum (le_of_lt hkpos)
      calc ((5 / 4 : ℝ) * (T₀.card : ℝ) / (k : ℝ)) *
            ((6 / 5 : ℝ) * (T₀.card : ℝ) / (k : ℝ)) *
            ((T₁.card : ℝ) / (k : ℝ)) *
            ((6 / 5 : ℝ) * (T₁.card : ℝ) / (k : ℝ))
          = ((9 / 5 : ℝ) * ((T₀.card : ℝ) ^ 2 * (T₁.card : ℝ) ^ 2)) / (k : ℝ) ^ 4 := by ring
        _ ≤ ((2 / 16 : ℝ) * (T.card : ℝ) ^ 4) / (k : ℝ) ^ 4 := hdiv
        _ = 2 * ((T.card : ℝ) / (2 * (k : ℝ))) ^ 4 := by ring
    have hTotal : (Fintype.card (SampleSpace k) : ℝ) =
        (((2 * k + 1).factorial : ℝ) * ((k - 1 : ℕ) : ℝ) ^ (2 * k + 1)) *
        (((3 * k).factorial : ℝ) * ((k - 1 : ℕ) : ℝ) ^ (2 * k + 1)) := by
      have hnat : Fintype.card (SampleSpace k) =
          ((2 * k + 1).factorial * (k - 1) ^ (2 * k + 1)) *
          ((3 * k).factorial * (k - 1) ^ (2 * k + 1)) := by
        simp only [SampleSpace, SampleLeft, SampleRight, Fintype.card_prod, Fintype.card_perm,
          Fintype.card_fun, Fintype.card_fin]
      exact_mod_cast hnat
    have hSle : (S.card : ℝ) ≤ (LSet.card : ℝ) * (RSet.card : ℝ) := by
      have hnat : S.card ≤ LSet.card * RSet.card := by
        calc S.card ≤ (LSet ×ˢ RSet).card := Finset.card_le_card hSsub
          _ = LSet.card * RSet.card := Finset.card_product _ _
      exact_mod_cast hnat
    have hpow4 : ((5 / 4 : ℝ) * (T₀.card : ℝ) / (k : ℝ)) ^ U.card *
        ((6 / 5 : ℝ) * (T₀.card : ℝ) / (k : ℝ)) ^ U.card *
        (((T₁.card : ℝ) / (k : ℝ)) ^ U.card * ((6 / 5 : ℝ) * (T₁.card : ℝ) / (k : ℝ)) ^ U.card) ≤
        (2 * ((T.card : ℝ) / (2 * (k : ℝ))) ^ 4) ^ U.card := by
      rw [← mul_pow, ← mul_pow, ← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ U.card
      linarith [hamgm]
    calc (S.card : ℝ)
        ≤ (LSet.card : ℝ) * (RSet.card : ℝ) := hSle
      _ ≤ (((5 / 4 : ℝ) * (T₀.card : ℝ) / (k : ℝ)) ^ U.card *
            ((6 / 5 : ℝ) * (T₀.card : ℝ) / (k : ℝ)) ^ U.card *
            (((2 * k + 1).factorial : ℝ) * ((k - 1 : ℕ) : ℝ) ^ (2 * k + 1))) *
          (((T₁.card : ℝ) / (k : ℝ)) ^ U.card *
            ((6 / 5 : ℝ) * (T₁.card : ℝ) / (k : ℝ)) ^ U.card *
            (((3 * k).factorial : ℝ) * ((k - 1 : ℕ) : ℝ) ^ (2 * k + 1))) :=
          mul_le_mul hLreal hRreal (by positivity) (by positivity)
      _ = (((5 / 4 : ℝ) * (T₀.card : ℝ) / (k : ℝ)) ^ U.card *
            ((6 / 5 : ℝ) * (T₀.card : ℝ) / (k : ℝ)) ^ U.card *
            (((T₁.card : ℝ) / (k : ℝ)) ^ U.card * ((6 / 5 : ℝ) * (T₁.card : ℝ) / (k : ℝ)) ^ U.card)) *
          (Fintype.card (SampleSpace k) : ℝ) := by rw [hTotal]; ring
      _ ≤ (2 * ((T.card : ℝ) / (2 * (k : ℝ))) ^ 4) ^ U.card * (Fintype.card (SampleSpace k) : ℝ) :=
          mul_le_mul_of_nonneg_right hpow4 (by positivity)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
    positivity

/-- **Expansion Bad-Event Bound (`card_badExp_le`):**
For `k ≥ 20` and `s_max := (2 * k) / 2 ^ 92`, at most `(1 / 12)` of `SampleSpace k` fails
`(s_max, 23 / 8)` 4-variable expansion! -/
private theorem card_badExp_le {k : ℕ} (hk : 20 ≤ k) :
    let hk2 : 2 ≤ k := by omega
    let s_max := (2 * k) / 2 ^ 92
    (((Finset.univ : Finset (SampleSpace k)).filter fun ω =>
      ∃ U : Finset (Fin (2 * k + 1)), 1 ≤ U.card ∧ U.card ≤ s_max ∧
        8 * (U.biUnion (sampleVars hk2 ω)).card < 23 * U.card).card : ℝ) ≤
      (1 / 12 : ℝ) * (Fintype.card (SampleSpace k) : ℝ) := by
  classical
  have hk2 : 2 ≤ k := by omega
  set s_max := (2 * k) / 2 ^ 92
  dsimp only
  set Bad := (Finset.univ : Finset (SampleSpace k)).filter fun ω =>
    ∃ U : Finset (Fin (2 * k + 1)), 1 ≤ U.card ∧ U.card ≤ s_max ∧
      8 * (U.biUnion (sampleVars hk2 ω)).card < 23 * U.card
  -- Notice `U.card = 1` NEVER fails because `|(sampleVars hk2 ω i)| = 4` and `8 * 4 = 32 ≥ 23`!
  have hsub : Bad ⊆ (Finset.Icc 2 s_max).biUnion fun s =>
      ((Finset.univ : Finset (Fin (2 * k + 1))).powersetCard s).biUnion fun U =>
        ((Finset.univ : Finset (Fin (2 * k))).powersetCard ((23 * s - 1) / 8)).biUnion fun T =>
          (Finset.univ : Finset (SampleSpace k)).filter fun ω => ∀ i ∈ U, sampleVars hk2 ω i ⊆ T := by
    intro ω hω
    obtain ⟨U, hU1, hUle, hUbad⟩ := (Finset.mem_filter.mp hω).2
    have hUge2 : 2 ≤ U.card := by
      by_contra hlt
      have hEq1 : U.card = 1 := by omega
      obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.mp hEq1
      have hd := sample_distinct hk2 ω i₀
      have hcard4 : (sampleVars hk2 ω i₀).card = 4 := by
        unfold sampleVars
        rw [Finset.card_insert_of_notMem (by simp [hd.1, hd.2.1, hd.2.2.1]),
            Finset.card_insert_of_notMem (by simp [hd.2.2.2.1, hd.2.2.2.2.1]),
            Finset.card_pair hd.2.2.2.2.2]
      simp only [Finset.singleton_biUnion, Finset.card_singleton, hcard4] at hUbad
      omega
    set s := U.card
    set t := (23 * s - 1) / 8
    have hNle : (U.biUnion (sampleVars hk2 ω)).card ≤ t := by omega
    have htle : t ≤ Fintype.card (Fin (2 * k)) := by
      rw [Fintype.card_fin]
      omega
    obtain ⟨T, hsubT, hTcard⟩ := Finset.exists_superset_card_eq hNle htle
    refine Finset.mem_biUnion.mpr ⟨s, Finset.mem_Icc.mpr ⟨hUge2, hUle⟩,
      Finset.mem_biUnion.mpr ⟨U, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩,
        Finset.mem_biUnion.mpr ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTcard⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩⟩⟩⟩
    exact (Finset.subset_biUnion_of_mem (sampleVars hk2 ω) hi).trans hsubT
  -- Per-size `s ∈ Icc 2 s_max` bound: `B(s) ≤ (1 / 4) ^ s * |SampleSpace k|`!
  have hper_s : ∀ s ∈ Finset.Icc 2 s_max,
      ((((Finset.univ : Finset (Fin (2 * k + 1))).powersetCard s).biUnion fun U =>
        ((Finset.univ : Finset (Fin (2 * k))).powersetCard ((23 * s - 1) / 8)).biUnion fun T =>
          (Finset.univ : Finset (SampleSpace k)).filter fun ω => ∀ i ∈ U, sampleVars hk2 ω i ⊆ T).card : ℝ) ≤
        (1 / 4 : ℝ) ^ s * (Fintype.card (SampleSpace k) : ℝ) := by
    intro s hs
    have hs2 : 2 ≤ s := (Finset.mem_Icc.mp hs).1
    have hsle : s ≤ s_max := (Finset.mem_Icc.mp hs).2
    set t := (23 * s - 1) / 8
    have ht1 : 1 ≤ t := by omega
    have h8t : 8 * t ≤ 23 * s := by omega
    have ht3s : t ≤ 3 * s := by omega
    have htlem : t ≤ 2 * k := by omega
    set m : ℕ := 2 * k
    have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
    have hspos : (0 : ℝ) < (s : ℝ) := by positivity
    have htpos : (0 : ℝ) < (t : ℝ) := by positivity
    have hsm_ratio : (s : ℝ) / (m : ℝ) ≤ 1 / (2 : ℝ) ^ 92 := by
      have hnat : s * 2 ^ 92 ≤ m := by omega
      have hr : (s : ℝ) * (2 : ℝ) ^ 92 ≤ (m : ℝ) := by exact_mod_cast hnat
      rw [div_le_div_iff₀ hmpos (by positivity)]
      linarith
    -- First sum over `(U, T)`:
    have hsumUT :
        ((((Finset.univ : Finset (Fin (2 * k + 1))).powersetCard s).biUnion fun U =>
          ((Finset.univ : Finset (Fin (2 * k))).powersetCard t).biUnion fun T =>
            (Finset.univ : Finset (SampleSpace k)).filter fun ω => ∀ i ∈ U, sampleVars hk2 ω i ⊆ T).card : ℝ) ≤
          ((m + 1).choose s : ℝ) * (m.choose t : ℝ) *
            (2 * ((t : ℝ) / (m : ℝ)) ^ 4) ^ s * (Fintype.card (SampleSpace k) : ℝ) := by
      have h1 : (((Finset.univ : Finset (Fin (2 * k + 1))).powersetCard s).biUnion fun U =>
          ((Finset.univ : Finset (Fin (2 * k))).powersetCard t).biUnion fun T =>
            (Finset.univ : Finset (SampleSpace k)).filter fun ω => ∀ i ∈ U, sampleVars hk2 ω i ⊆ T).card ≤
          ∑ U ∈ (Finset.univ : Finset (Fin (2 * k + 1))).powersetCard s,
            ∑ T ∈ (Finset.univ : Finset (Fin (2 * k))).powersetCard t,
              ((Finset.univ : Finset (SampleSpace k)).filter fun ω => ∀ i ∈ U, sampleVars hk2 ω i ⊆ T).card := by
        calc _ ≤ ∑ U ∈ (Finset.univ : Finset (Fin (2 * k + 1))).powersetCard s,
              (((Finset.univ : Finset (Fin (2 * k))).powersetCard t).biUnion fun T =>
                (Finset.univ : Finset (SampleSpace k)).filter fun ω => ∀ i ∈ U, sampleVars hk2 ω i ⊆ T).card :=
              Finset.card_biUnion_le
          _ ≤ _ := Finset.sum_le_sum fun U _ => Finset.card_biUnion_le
      have h1r : ((((Finset.univ : Finset (Fin (2 * k + 1))).powersetCard s).biUnion fun U =>
          ((Finset.univ : Finset (Fin (2 * k))).powersetCard t).biUnion fun T =>
            (Finset.univ : Finset (SampleSpace k)).filter fun ω => ∀ i ∈ U, sampleVars hk2 ω i ⊆ T).card : ℝ) ≤
          ∑ U ∈ (Finset.univ : Finset (Fin (2 * k + 1))).powersetCard s,
            ∑ T ∈ (Finset.univ : Finset (Fin (2 * k))).powersetCard t,
              (((Finset.univ : Finset (SampleSpace k)).filter fun ω => ∀ i ∈ U, sampleVars hk2 ω i ⊆ T).card : ℝ) := by
        exact_mod_cast h1
      calc _ ≤ ∑ U ∈ (Finset.univ : Finset (Fin (2 * k + 1))).powersetCard s,
              ∑ T ∈ (Finset.univ : Finset (Fin (2 * k))).powersetCard t,
                (2 * ((t : ℝ) / (m : ℝ)) ^ 4) ^ s * (Fintype.card (SampleSpace k) : ℝ) := by
            refine h1r.trans (Finset.sum_le_sum fun U hU => Finset.sum_le_sum fun T hT => ?_)
            have hUc : U.card = s := (Finset.mem_powersetCard.mp hU).2
            have hTc : T.card = t := (Finset.mem_powersetCard.mp hT).2
            have hbound := card_sample_contained_le hk U (by omega) T
            rw [hUc, hTc] at hbound
            simpa [m] using hbound
        _ = ((m + 1).choose s : ℝ) * (m.choose t : ℝ) *
              (2 * ((t : ℝ) / (m : ℝ)) ^ 4) ^ s * (Fintype.card (SampleSpace k) : ℝ) := by
            simp only [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, m]
            ring
    -- Now bound `B := ((m + 1).choose s) * (m.choose t) * (2 * (t / m)^4)^s ≤ (1 / 4)^s` via 8th powers!
    set B : ℝ := ((m + 1).choose s : ℝ) * (m.choose t : ℝ) * (2 * ((t : ℝ) / (m : ℝ)) ^ 4) ^ s
    have hB_le : B ≤ (1 / 4 : ℝ) ^ s := by
      have hBnn : 0 ≤ B := by positivity
      have hch1 : ((m + 1).choose s : ℝ) ≤ (4 * (m : ℝ) / (s : ℝ)) ^ s := by
        have h := choose_le_three_pow_div (n := m + 1) (r := s) (by omega)
        refine h.trans (pow_le_pow_left₀ (by positivity) ?_ s)
        have h34 : 3 * ((m + 1 : ℕ) : ℝ) ≤ 4 * (m : ℝ) := by
          have : 3 * (m + 1) ≤ 4 * m := by omega
          exact_mod_cast this
        exact div_le_div_of_nonneg_right h34 (le_of_lt hspos)
      have hch2 : (m.choose t : ℝ) ≤ (3 * (m : ℝ) / (t : ℝ)) ^ t :=
        choose_le_three_pow_div (n := m) (r := t) ht1
      have hch2_pow8 : (m.choose t : ℝ) ^ 8 ≤ (3 * (m : ℝ) / (t : ℝ)) ^ (23 * s) := by
        have hge1 : (1 : ℝ) ≤ 3 * (m : ℝ) / (t : ℝ) := by
          rw [le_div_iff₀ htpos, one_mul]
          have : t ≤ 3 * m := by omega
          exact_mod_cast this
        calc (m.choose t : ℝ) ^ 8
            ≤ ((3 * (m : ℝ) / (t : ℝ)) ^ t) ^ 8 := pow_le_pow_left₀ (by positivity) hch2 8
          _ = (3 * (m : ℝ) / (t : ℝ)) ^ (8 * t) := by rw [← pow_mul, Nat.mul_comm t 8]
          _ ≤ (3 * (m : ℝ) / (t : ℝ)) ^ (23 * s) := pow_le_pow_right₀ hge1 h8t
      have ht_over_s : (t : ℝ) / (s : ℝ) ≤ 3 := by
        rw [div_le_iff₀ hspos]; exact_mod_cast ht3s
      have ht_over_m : (t : ℝ) / (m : ℝ) ≤ 3 * ((s : ℝ) / (m : ℝ)) := by
        have : (t : ℝ) ≤ 3 * (s : ℝ) := by exact_mod_cast ht3s
        have hdiv := div_le_div_of_nonneg_right this (le_of_lt hmpos)
        linarith [show (3 * (s : ℝ)) / (m : ℝ) = 3 * ((s : ℝ) / (m : ℝ)) by ring]
      have hbase : (4 ^ 8 * 3 ^ 23 * 2 ^ 8 : ℝ) * ((t : ℝ) / (s : ℝ)) ^ 8 * ((t : ℝ) / (m : ℝ)) ≤
          (1 / 4 : ℝ) ^ 8 := by
        have hconst : (4 ^ 8 * 3 ^ 23 * 2 ^ 8 * 3 ^ 8 * 3 : ℝ) ≤ (2 : ℝ) ^ 75 := by norm_num
        calc (4 ^ 8 * 3 ^ 23 * 2 ^ 8 : ℝ) * ((t : ℝ) / (s : ℝ)) ^ 8 * ((t : ℝ) / (m : ℝ))
            ≤ (4 ^ 8 * 3 ^ 23 * 2 ^ 8 : ℝ) * (3 : ℝ) ^ 8 * (3 * ((s : ℝ) / (m : ℝ))) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (by positivity) ht_over_s 8) (by positivity))
                ht_over_m (by positivity) (by positivity)
          _ = (4 ^ 8 * 3 ^ 23 * 2 ^ 8 * 3 ^ 8 * 3 : ℝ) * ((s : ℝ) / (m : ℝ)) := by ring
          _ ≤ (2 : ℝ) ^ 75 * (1 / (2 : ℝ) ^ 92) :=
              mul_le_mul hconst hsm_ratio (by positivity) (by positivity)
          _ ≤ (1 / 4 : ℝ) ^ 8 := by norm_num
      have hB8 : B ^ 8 ≤ ((1 / 4 : ℝ) ^ s) ^ 8 := by
        have hident : ((4 * (m : ℝ) / (s : ℝ)) ^ s) ^ 8 * (3 * (m : ℝ) / (t : ℝ)) ^ (23 * s) *
            ((2 * ((t : ℝ) / (m : ℝ)) ^ 4) ^ s) ^ 8 =
            ((4 ^ 8 * 3 ^ 23 * 2 ^ 8 : ℝ) * ((t : ℝ) / (s : ℝ)) ^ 8 * ((t : ℝ) / (m : ℝ))) ^ s := by
          have h1 : ((4 * (m : ℝ) / (s : ℝ)) ^ s) ^ 8 = ((4 * (m : ℝ) / (s : ℝ)) ^ 8) ^ s := by
            rw [← pow_mul, Nat.mul_comm s 8, pow_mul]
          have h2 : (3 * (m : ℝ) / (t : ℝ)) ^ (23 * s) = ((3 * (m : ℝ) / (t : ℝ)) ^ 23) ^ s := by
            rw [pow_mul]
          have h3 : ((2 * ((t : ℝ) / (m : ℝ)) ^ 4) ^ s) ^ 8 = ((2 * ((t : ℝ) / (m : ℝ)) ^ 4) ^ 8) ^ s := by
            rw [← pow_mul, Nat.mul_comm s 8, pow_mul]
          rw [h1, h2, h3, ← mul_pow, ← mul_pow]
          congr 1
          field_simp
        calc B ^ 8
            = ((m + 1).choose s : ℝ) ^ 8 * (m.choose t : ℝ) ^ 8 * ((2 * ((t : ℝ) / (m : ℝ)) ^ 4) ^ s) ^ 8 := by
              dsimp only [B]; ring
          _ ≤ ((4 * (m : ℝ) / (s : ℝ)) ^ s) ^ 8 * (3 * (m : ℝ) / (t : ℝ)) ^ (23 * s) *
                ((2 * ((t : ℝ) / (m : ℝ)) ^ 4) ^ s) ^ 8 := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul (pow_le_pow_left₀ (by positivity) hch1 8) hch2_pow8 (by positivity) (by positivity))
                (by positivity)
          _ = ((4 ^ 8 * 3 ^ 23 * 2 ^ 8 : ℝ) * ((t : ℝ) / (s : ℝ)) ^ 8 * ((t : ℝ) / (m : ℝ))) ^ s := hident
          _ ≤ ((1 / 4 : ℝ) ^ 8) ^ s := pow_le_pow_left₀ (by positivity) hbase s
          _ = ((1 / 4 : ℝ) ^ s) ^ 8 := by rw [← pow_mul, mul_comm, pow_mul]
      by_contra hgt
      push Not at hgt
      have hstrict : ((1 / 4 : ℝ) ^ s) ^ 8 < B ^ 8 :=
        pow_lt_pow_left₀ hgt (by positivity) (by norm_num)
      linarith
    exact hsumUT.trans (mul_le_mul_of_nonneg_right hB_le (by positivity))
  -- Sum over `s ∈ Finset.Icc 2 s_max`!
  have hBad_nat : Bad.card ≤ ∑ s ∈ Finset.Icc 2 s_max,
      (((Finset.univ : Finset (Fin (2 * k + 1))).powersetCard s).biUnion fun U =>
        ((Finset.univ : Finset (Fin (2 * k))).powersetCard ((23 * s - 1) / 8)).biUnion fun T =>
          (Finset.univ : Finset (SampleSpace k)).filter fun ω => ∀ i ∈ U, sampleVars hk2 ω i ⊆ T).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hBad_real : (Bad.card : ℝ) ≤ ∑ s ∈ Finset.Icc 2 s_max,
      ((((Finset.univ : Finset (Fin (2 * k + 1))).powersetCard s).biUnion fun U =>
        ((Finset.univ : Finset (Fin (2 * k))).powersetCard ((23 * s - 1) / 8)).biUnion fun T =>
          (Finset.univ : Finset (SampleSpace k)).filter fun ω => ∀ i ∈ U, sampleVars hk2 ω i ⊆ T).card : ℝ) := by
    exact_mod_cast hBad_nat
  calc (Bad.card : ℝ)
      ≤ ∑ s ∈ Finset.Icc 2 s_max, ((1 / 4 : ℝ) ^ s * (Fintype.card (SampleSpace k) : ℝ)) :=
        hBad_real.trans (Finset.sum_le_sum hper_s)
    _ = (∑ s ∈ Finset.Icc 2 s_max, (1 / 4 : ℝ) ^ s) * (Fintype.card (SampleSpace k) : ℝ) := by
        rw [← Finset.sum_mul]
    _ ≤ (1 / 12 : ℝ) * (Fintype.card (SampleSpace k) : ℝ) :=
        mul_le_mul_of_nonneg_right (sum_quarter_pow_Icc_le s_max) (by positivity)

/-- **NON-VACUOUS EXISTENCE OF STRETCHING BOUNDARY-EXPANDING `Goldreich4` PRINTERS
(`exists_expanding_goldreich4_spec`):**
For EVERY `k ≥ 20`, there exists a genuine stretching `Goldreich4Spec (2 * k) (2 * k + 1) 3`
(`m = 2 * k` dials, `N = m + 1` pins, max quadratic degree `Δ_Q = 3`, pairwise-distinct 4-wire
supports, pairwise-distinct quadratic pairs) satisfying `(s_max, 23 / 8)` 4-variable boundary
expansion with `s_max = (2 * k) / 2 ^ 92`! -/
theorem exists_expanding_goldreich4_spec (k : ℕ) (hk : 20 ≤ k) :
    ∃ spec : Goldreich4Spec (2 * k) (2 * k + 1) 3,
      IsGoldreich4BoundaryExpander spec ((2 * k) / 2 ^ 92) := by
  classical
  have hk2 : 2 ≤ k := by omega
  set s_max := (2 * k) / 2 ^ 92
  set Bad1 := (Finset.univ : Finset (SampleSpace k)).filter fun ω =>
    ∃ i j : Fin (2 * k + 1), i ≠ j ∧
      ({sampleB hk2 ω.1.1 i, sampleC hk2 ω.2.1 i} : Finset (Fin (2 * k))) =
        {sampleB hk2 ω.1.1 j, sampleC hk2 ω.2.1 j}
  set Bad2 := (Finset.univ : Finset (SampleSpace k)).filter fun ω =>
    ∃ U : Finset (Fin (2 * k + 1)), 1 ≤ U.card ∧ U.card ≤ s_max ∧
      8 * (U.biUnion (sampleVars hk2 ω)).card < 23 * U.card
  have h1 : (Bad1.card : ℝ) ≤ (3 / 4 : ℝ) * (Fintype.card (SampleSpace k) : ℝ) := card_badColl_le hk
  have h2 : (Bad2.card : ℝ) ≤ (1 / 12 : ℝ) * (Fintype.card (SampleSpace k) : ℝ) := card_badExp_le hk
  have hpos : 0 < Fintype.card (SampleSpace k) := by
    have : Nonempty (Fin (k - 1)) := ⟨⟨0, by omega⟩⟩
    exact Fintype.card_pos
  have hposR : (0 : ℝ) < (Fintype.card (SampleSpace k) : ℝ) := by exact_mod_cast hpos
  have hunion : ((Bad1 ∪ Bad2).card : ℝ) < (Fintype.card (SampleSpace k) : ℝ) := by
    have hle : ((Bad1 ∪ Bad2).card : ℝ) ≤ (Bad1.card : ℝ) + (Bad2.card : ℝ) := by
      exact_mod_cast Finset.card_union_le Bad1 Bad2
    linarith
  have hstrict_nat : (Bad1 ∪ Bad2).card < (Finset.univ : Finset (SampleSpace k)).card := by
    rw [Finset.card_univ]
    exact_mod_cast hunion
  obtain ⟨ω, _, hωNot⟩ := Finset.exists_mem_notMem_of_card_lt_card hstrict_nat
  have hω1 : ω ∉ Bad1 := fun h => hωNot (Finset.mem_union_left _ h)
  have hω2 : ω ∉ Bad2 := fun h => hωNot (Finset.mem_union_right _ h)
  let spec : Goldreich4Spec (2 * k) (2 * k + 1) 3 :=
    { constBit := fun _ => 0
      a₁ := sampleA₁ hk2 ω.1.1 ω.1.2
      a₂ := sampleA₂ hk2 ω.2.1 ω.2.2
      b := sampleB hk2 ω.1.1
      c := sampleC hk2 ω.2.1
      hDistinct := sample_distinct hk2 ω
      hQuadDistinct := fun i j hij heq => hω1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, j, hij, heq⟩)
      hQuadDeg := sample_quadDeg_le_three hk2 ω }
  refine ⟨spec, fun U hU1 hUle => ?_⟩
  by_contra hlt
  push Not at hlt
  exact hω2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, U, hU1, hUle, hlt⟩)

/-- **UNCONDITIONAL NON-VACUOUS EXPONENTIAL PERCOLATION WALL ON 1-RESILIENT `Goldreich4`
(`exists_goldreich4_exp_percolation_wall`):**
For EVERY `k ≥ 2 ^ 100` (input length `m = 2 * k`, output length `N = m + 1`), there EXISTS a
genuine stretching `Goldreich4` printer `spec : Goldreich4Spec (2 * k) (2 * k + 1) 3` such that:
1. It is genuinely stretching (`∃ y, spec.toPrinter.Avoids y`);
2. For **EVERY** target `y : Fin (2 * k + 1) → ZMod 2`, EVERY `TwoXorCollapseTree` refuting `y`
   has at least **`2 ^ (k / 2 ^ 99)`** leaves and split depth at least **`k / 2 ^ 99`**; and
3. For **EVERY** target `y`, EVERY `BeamAvoidFloor.SplitBranchTree` refuting `y` has at least
   **`2 ^ (k / 2 ^ 99)`** leaves and depth at least **`k / 2 ^ 99`**! -/
theorem exists_goldreich4_exp_percolation_wall (k : ℕ) (hk : 2 ^ 100 ≤ k) :
    ∃ spec : Goldreich4Spec (2 * k) (2 * k + 1) 3,
      (∃ y : Fin (2 * k + 1) → ZMod 2, spec.toPrinter.Avoids y) ∧
      (∀ y : Fin (2 * k + 1) → ZMod 2,
        (∀ tree : TwoXorCollapseTree spec.toPrinter y,
          2 ^ (k / 2 ^ 99) ≤ tree.leaves ∧ k / 2 ^ 99 ≤ tree.splitDepth) ∧
        (∀ tree : SplitBranchTree spec.toPrinter y,
          2 ^ (k / 2 ^ 99) ≤ tree.leaves ∧ k / 2 ^ 99 ≤ tree.depth)) := by
  obtain ⟨spec, hExp⟩ := exists_expanding_goldreich4_spec k (by omega)
  refine ⟨spec, ?_, fun y => ⟨fun tree => ?_, fun tree => ?_⟩⟩
  · -- Pigeonhole: `2 ^ (2*k) < 2 ^ (2*k + 1)` ⇒ `spec.toPrinter.eval` is not surjective!
    by_contra hno
    push Not at hno
    have hsurj : Function.Surjective spec.toPrinter.eval := fun y => by
      by_contra hnone
      exact hno y (fun x hx => hnone ⟨x, hx⟩)
    have hle : Fintype.card (Fin (2 * k + 1) → ZMod 2) ≤ Fintype.card (Fin (2 * k) → ZMod 2) :=
      Fintype.card_le_of_surjective spec.toPrinter.eval hsurj
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card] at hle
    have hlt : 2 ^ (2 * k) < 2 ^ (2 * k + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  · exact twoXorCollapseTree_exp_lower spec hExp (by omega) (by omega) y tree
  · exact splitBranchTree_exp_lower spec hExp (by omega) (by omega) y tree

/-! ## Section 4 — Degree-3 Algebraic Syzygy Escape (`SyzygyDeg3Cert`), Strict Separation & `RangeAvoidanceDeepFloor` Bridges -/

/-- Ordered strictly increasing triples `(a, b, c)` of `Fin m` (`a < b < c`), indexing the
multilinear degree-3 monomials `x_a x_b x_c` in `𝔽₂[x_0, ..., x_{m-1}] / (x_j² - x_j)`. -/
def upperTriples (m : ℕ) : Finset (Fin m × Fin m × Fin m) :=
  Finset.univ.filter fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2

theorem mem_upperTriples {m : ℕ} (t : Fin m × Fin m × Fin m) :
    t ∈ upperTriples m ↔ t.1 < t.2.1 ∧ t.2.1 < t.2.2 := by
  simp [upperTriples]

/-- Exact single-pin Boolean-ring (`x_j² = x_j`) degree-3 multilinear expansion of
`(μ + ∑ k, M k * x k) * (G.eval x i + y i)` over `ZMod 2`. -/
private theorem syzygyDeg3_pin_eval {m N : ℕ} (G : QuadPrinter m N) (y : Fin N → ZMod 2)
    (i : Fin N) (μ : ZMod 2) (M : Fin m → ZMod 2) (x : Fin m → ZMod 2) :
    (μ + ∑ k : Fin m, M k * x k) * (G.eval x i + y i) =
      μ * (G.constBit i + y i) +
      (∑ a : Fin m, (μ * G.lin i a + M a * (G.constBit i + y i + G.lin i a)) * x a) +
      (∑ p ∈ upperPairs m,
        ((μ + M p.1 + M p.2) * G.quad i p.1 p.2 + M p.1 * G.lin i p.2 + M p.2 * G.lin i p.1) *
          x p.1 * x p.2) +
      (∑ t ∈ upperTriples m,
        (M t.1 * G.quad i t.2.1 t.2.2 + M t.2.1 * G.quad i t.1 t.2.2 +
          M t.2.2 * G.quad i t.1 t.2.1) * x t.1 * x t.2.1 * x t.2.2) := by
  have hsq : ∀ a : Fin m, x a * x a = x a := fun a => by
    rcases f2_eq_zero_or_one (x a) with h | h <;> simp [h]
  -- 1. Expand `(∑ k, M k * x k) * (∑ a, G.lin i a * x a)` into diagonal (`k = a`) + `upperPairs m`!
  have hML : (∑ k : Fin m, M k * x k) * (∑ a : Fin m, G.lin i a * x a) =
      (∑ a : Fin m, (M a * G.lin i a) * x a) +
      (∑ p ∈ upperPairs m, (M p.1 * G.lin i p.2 + M p.2 * G.lin i p.1) * x p.1 * x p.2) := by
    rw [Finset.sum_mul]
    have hsplit : ∀ k : Fin m,
        (M k * x k) * (∑ a : Fin m, G.lin i a * x a) =
          (M k * G.lin i k) * x k +
          (∑ a ∈ Finset.univ.filter (k < ·), (M k * G.lin i a) * x k * x a) +
          (∑ a ∈ Finset.univ.filter (· < k), (M k * G.lin i a) * x a * x k) := by
      intro k
      rw [Finset.mul_sum]
      have h1 := (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin m)))
        (p := fun a => a = k) (f := fun a => M k * x k * (G.lin i a * x a))).symm
      have hdiag : (∑ a ∈ Finset.univ.filter (· = k), M k * x k * (G.lin i a * x a)) =
          (M k * G.lin i k) * x k := by
        have hf : Finset.univ.filter (fun a : Fin m => a = k) = {k} := by ext a; simp
        rw [hf, Finset.sum_singleton]
        calc M k * x k * (G.lin i k * x k) = M k * G.lin i k * (x k * x k) := by ring
          _ = M k * G.lin i k * x k := by rw [hsq k]
      have h2 := (Finset.sum_filter_add_sum_filter_not
        (s := Finset.univ.filter fun a : Fin m => a ≠ k)
        (p := fun a => k < a) (f := fun a => M k * x k * (G.lin i a * x a))).symm
      have hf_gt : (Finset.univ.filter fun a : Fin m => a ≠ k).filter (k < ·) =
          Finset.univ.filter (k < ·) := by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨ne_of_gt h, h⟩⟩
      have hf_lt : (Finset.univ.filter fun a : Fin m => a ≠ k).filter (fun a => ¬ k < a) =
          Finset.univ.filter (· < k) := by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => lt_of_le_of_ne (not_lt.mp h.2) h.1, fun h => ⟨ne_of_lt h, not_lt.mpr (le_of_lt h)⟩⟩
      rw [h1, hdiag, h2, hf_gt, hf_lt]
      have hgt_eq : (∑ a ∈ Finset.univ.filter (k < ·), M k * x k * (G.lin i a * x a)) =
          ∑ a ∈ Finset.univ.filter (k < ·), (M k * G.lin i a) * x k * x a :=
        Finset.sum_congr rfl fun a _ => by ring
      have hlt_eq : (∑ a ∈ Finset.univ.filter (· < k), M k * x k * (G.lin i a * x a)) =
          ∑ a ∈ Finset.univ.filter (· < k), (M k * G.lin i a) * x a * x k :=
        Finset.sum_congr rfl fun a _ => by ring
      rw [hgt_eq, hlt_eq, add_assoc]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hsum_gt : (∑ k : Fin m, ∑ a ∈ Finset.univ.filter (k < ·), (M k * G.lin i a) * x k * x a) =
        ∑ p ∈ upperPairs m, (M p.1 * G.lin i p.2) * x p.1 * x p.2 := by
      have hsig : (∑ k : Fin m, ∑ a ∈ Finset.univ.filter (k < ·), (M k * G.lin i a) * x k * x a) =
          ∑ s ∈ (Finset.univ : Finset (Fin m)).sigma (fun k => Finset.univ.filter (k < ·)),
            (M s.1 * G.lin i s.2) * x s.1 * x s.2 :=
        (Finset.sum_sigma (Finset.univ : Finset (Fin m)) (fun k => Finset.univ.filter (k < ·))
          (fun s => (M s.1 * G.lin i s.2) * x s.1 * x s.2)).symm
      rw [hsig]
      refine Finset.sum_nbij' (fun s => (s.1, s.2)) (fun p => ⟨p.1, p.2⟩) ?_ ?_ ?_ ?_ ?_
      · intro s hs
        rw [Finset.mem_sigma] at hs
        exact (mem_upperPairs _).mpr (Finset.mem_filter.mp hs.2).2
      · intro p hp
        rw [Finset.mem_sigma]
        exact ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_upperPairs p).mp hp⟩⟩
      · intro ⟨_, _⟩ _; rfl
      · intro ⟨_, _⟩ _; rfl
      · intro _ _; rfl
    have hsum_lt : (∑ k : Fin m, ∑ a ∈ Finset.univ.filter (· < k), (M k * G.lin i a) * x a * x k) =
        ∑ p ∈ upperPairs m, (M p.2 * G.lin i p.1) * x p.1 * x p.2 := by
      have hsig : (∑ k : Fin m, ∑ a ∈ Finset.univ.filter (· < k), (M k * G.lin i a) * x a * x k) =
          ∑ s ∈ (Finset.univ : Finset (Fin m)).sigma (fun k => Finset.univ.filter (· < k)),
            (M s.1 * G.lin i s.2) * x s.2 * x s.1 :=
        (Finset.sum_sigma (Finset.univ : Finset (Fin m)) (fun k => Finset.univ.filter (· < k))
          (fun s => (M s.1 * G.lin i s.2) * x s.2 * x s.1)).symm
      rw [hsig]
      refine Finset.sum_nbij' (fun s => (s.2, s.1)) (fun p => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
      · intro s hs
        rw [Finset.mem_sigma] at hs
        exact (mem_upperPairs _).mpr (Finset.mem_filter.mp hs.2).2
      · intro p hp
        rw [Finset.mem_sigma]
        exact ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_upperPairs p).mp hp⟩⟩
      · intro ⟨_, _⟩ _; rfl
      · intro ⟨_, _⟩ _; rfl
      · intro _ _; rfl
    rw [hsum_gt, hsum_lt, add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun p _ => by ring
  -- 2. Expand `(∑ k, M k * x k) * (∑ p ∈ upperPairs m, G.quad i p.1 p.2 * x p.1 * x p.2)`!
  have hMQ : (∑ k : Fin m, M k * x k) * (∑ p ∈ upperPairs m, G.quad i p.1 p.2 * x p.1 * x p.2) =
      (∑ p ∈ upperPairs m, ((M p.1 + M p.2) * G.quad i p.1 p.2) * x p.1 * x p.2) +
      (∑ t ∈ upperTriples m,
        (M t.1 * G.quad i t.2.1 t.2.2 + M t.2.1 * G.quad i t.1 t.2.2 +
          M t.2.2 * G.quad i t.1 t.2.1) * x t.1 * x t.2.1 * x t.2.2) := by
    rw [Finset.mul_sum]
    have hperP : ∀ p ∈ upperPairs m,
        (∑ k : Fin m, M k * x k) * (G.quad i p.1 p.2 * x p.1 * x p.2) =
          ((M p.1 + M p.2) * G.quad i p.1 p.2) * x p.1 * x p.2 +
          (∑ k ∈ Finset.univ.filter (· < p.1), (M k * G.quad i p.1 p.2) * x k * x p.1 * x p.2) +
          (∑ k ∈ Finset.univ.filter (fun k => p.1 < k ∧ k < p.2),
            (M k * G.quad i p.1 p.2) * x p.1 * x k * x p.2) +
          (∑ k ∈ Finset.univ.filter (p.2 < ·), (M k * G.quad i p.1 p.2) * x p.1 * x p.2 * x k) := by
      intro p hp
      have hp_lt : p.1 < p.2 := (mem_upperPairs p).mp hp
      have hp_ne : p.1 ≠ p.2 := ne_of_lt hp_lt
      rw [Finset.sum_mul]
      let f : Fin m → ZMod 2 := fun k => M k * x k * (G.quad i p.1 p.2 * x p.1 * x p.2)
      -- Partition `Finset.univ` into `{p.1, p.2}` and the 3 open intervals `< p.1`, `(p.1, p.2)`, `> p.2`.
      have hpart1 := (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin m)))
        (p := fun k => k = p.1 ∨ k = p.2) (f := f)).symm
      have hpair : (∑ k ∈ Finset.univ.filter (fun k => k = p.1 ∨ k = p.2), f k) =
          ((M p.1 + M p.2) * G.quad i p.1 p.2) * x p.1 * x p.2 := by
        have hf : Finset.univ.filter (fun k : Fin m => k = p.1 ∨ k = p.2) = {p.1, p.2} := by
          ext k; simp
        rw [hf, Finset.sum_pair hp_ne]
        have hf1 : f p.1 = M p.1 * G.quad i p.1 p.2 * x p.1 * x p.2 := by
          calc f p.1 = M p.1 * G.quad i p.1 p.2 * (x p.1 * x p.1) * x p.2 := by dsimp [f]; ring
            _ = M p.1 * G.quad i p.1 p.2 * x p.1 * x p.2 := by rw [hsq p.1]
        have hf2 : f p.2 = M p.2 * G.quad i p.1 p.2 * x p.1 * x p.2 := by
          calc f p.2 = M p.2 * G.quad i p.1 p.2 * x p.1 * (x p.2 * x p.2) := by dsimp [f]; ring
            _ = M p.2 * G.quad i p.1 p.2 * x p.1 * x p.2 := by rw [hsq p.2]
        rw [hf1, hf2]; ring
      have hrest : (∑ k ∈ Finset.univ.filter (fun k => ¬ (k = p.1 ∨ k = p.2)), f k) =
          (∑ k ∈ Finset.univ.filter (· < p.1), f k) +
          (∑ k ∈ Finset.univ.filter (fun k => p.1 < k ∧ k < p.2), f k) +
          (∑ k ∈ Finset.univ.filter (p.2 < ·), f k) := by
        have hpart2 := (Finset.sum_filter_add_sum_filter_not
          (s := Finset.univ.filter fun k : Fin m => ¬ (k = p.1 ∨ k = p.2))
          (p := fun k => k < p.1) (f := f)).symm
        have hpart3 := (Finset.sum_filter_add_sum_filter_not
          (s := (Finset.univ.filter fun k : Fin m => ¬ (k = p.1 ∨ k = p.2)).filter fun k => ¬ k < p.1)
          (p := fun k => k < p.2) (f := f)).symm
        have hf1 : (Finset.univ.filter fun k : Fin m => ¬ (k = p.1 ∨ k = p.2)).filter (· < p.1) =
            Finset.univ.filter (· < p.1) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or]
          exact ⟨fun h => h.2, fun h => ⟨⟨ne_of_lt h, ne_of_lt (h.trans hp_lt)⟩, h⟩⟩
        have hf2 : ((Finset.univ.filter fun k : Fin m => ¬ (k = p.1 ∨ k = p.2)).filter fun k => ¬ k < p.1).filter (· < p.2) =
            Finset.univ.filter (fun k => p.1 < k ∧ k < p.2) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or]
          exact ⟨fun h => ⟨lt_of_le_of_ne (not_lt.mp h.1.2) (Ne.symm h.1.1.1), h.2⟩,
                 fun h => ⟨⟨⟨ne_of_gt h.1, ne_of_lt h.2⟩, not_lt.mpr (le_of_lt h.1)⟩, h.2⟩⟩
        have hf3 : ((Finset.univ.filter fun k : Fin m => ¬ (k = p.1 ∨ k = p.2)).filter fun k => ¬ k < p.1).filter (fun k => ¬ k < p.2) =
            Finset.univ.filter (p.2 < ·) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or]
          exact ⟨fun h => lt_of_le_of_ne (not_lt.mp h.2) (Ne.symm h.1.1.2),
                 fun h => ⟨⟨⟨ne_of_gt (hp_lt.trans h), ne_of_gt h⟩, not_lt.mpr (le_of_lt (hp_lt.trans h))⟩,
                           not_lt.mpr (le_of_lt h)⟩⟩
        rw [hpart2, hpart3, hf1, hf2, hf3, add_assoc]
      change (∑ k : Fin m, f k) = _
      rw [hpart1, hpair, hrest]
      have h1 : (∑ k ∈ Finset.univ.filter (· < p.1), f k) =
          ∑ k ∈ Finset.univ.filter (· < p.1), (M k * G.quad i p.1 p.2) * x k * x p.1 * x p.2 :=
        Finset.sum_congr rfl fun k _ => by dsimp [f]; ring
      have h2 : (∑ k ∈ Finset.univ.filter (fun k => p.1 < k ∧ k < p.2), f k) =
          ∑ k ∈ Finset.univ.filter (fun k => p.1 < k ∧ k < p.2),
            (M k * G.quad i p.1 p.2) * x p.1 * x k * x p.2 :=
        Finset.sum_congr rfl fun k _ => by dsimp [f]; ring
      have h3 : (∑ k ∈ Finset.univ.filter (p.2 < ·), f k) =
          ∑ k ∈ Finset.univ.filter (p.2 < ·), (M k * G.quad i p.1 p.2) * x p.1 * x p.2 * x k :=
        Finset.sum_congr rfl fun k _ => by dsimp [f]; ring
      rw [h1, h2, h3]
      ring
    rw [Finset.sum_congr rfl hperP]
    simp only [Finset.sum_add_distrib]
    have hT1 : (∑ p ∈ upperPairs m, ∑ k ∈ Finset.univ.filter (· < p.1),
          (M k * G.quad i p.1 p.2) * x k * x p.1 * x p.2) =
        ∑ t ∈ upperTriples m, (M t.1 * G.quad i t.2.1 t.2.2) * x t.1 * x t.2.1 * x t.2.2 := by
      have hsig : (∑ p ∈ upperPairs m, ∑ k ∈ Finset.univ.filter (· < p.1),
            (M k * G.quad i p.1 p.2) * x k * x p.1 * x p.2) =
          ∑ s ∈ (upperPairs m).sigma (fun p => Finset.univ.filter (· < p.1)),
            (M s.2 * G.quad i s.1.1 s.1.2) * x s.2 * x s.1.1 * x s.1.2 :=
        (Finset.sum_sigma (upperPairs m) (fun p => Finset.univ.filter (· < p.1))
          (fun s => (M s.2 * G.quad i s.1.1 s.1.2) * x s.2 * x s.1.1 * x s.1.2)).symm
      rw [hsig]
      refine Finset.sum_nbij' (fun s => (s.2, s.1.1, s.1.2)) (fun t => ⟨(t.2.1, t.2.2), t.1⟩) ?_ ?_ ?_ ?_ ?_
      · intro s hs
        rw [Finset.mem_sigma] at hs
        exact (mem_upperTriples _).mpr ⟨(Finset.mem_filter.mp hs.2).2, (mem_upperPairs _).mp hs.1⟩
      · intro t ht
        rw [Finset.mem_sigma]
        have hlt := (mem_upperTriples t).mp ht
        exact ⟨(mem_upperPairs _).mpr hlt.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt.1⟩⟩
      · intro ⟨⟨_, _⟩, _⟩ _; rfl
      · intro ⟨_, _, _⟩ _; rfl
      · intro _ _; rfl
    have hT2 : (∑ p ∈ upperPairs m, ∑ k ∈ Finset.univ.filter (fun k => p.1 < k ∧ k < p.2),
          (M k * G.quad i p.1 p.2) * x p.1 * x k * x p.2) =
        ∑ t ∈ upperTriples m, (M t.2.1 * G.quad i t.1 t.2.2) * x t.1 * x t.2.1 * x t.2.2 := by
      have hsig : (∑ p ∈ upperPairs m, ∑ k ∈ Finset.univ.filter (fun k => p.1 < k ∧ k < p.2),
            (M k * G.quad i p.1 p.2) * x p.1 * x k * x p.2) =
          ∑ s ∈ (upperPairs m).sigma (fun p => Finset.univ.filter (fun k => p.1 < k ∧ k < p.2)),
            (M s.2 * G.quad i s.1.1 s.1.2) * x s.1.1 * x s.2 * x s.1.2 :=
        (Finset.sum_sigma (upperPairs m) (fun p => Finset.univ.filter (fun k => p.1 < k ∧ k < p.2))
          (fun s => (M s.2 * G.quad i s.1.1 s.1.2) * x s.1.1 * x s.2 * x s.1.2)).symm
      rw [hsig]
      refine Finset.sum_nbij' (fun s => (s.1.1, s.2, s.1.2)) (fun t => ⟨(t.1, t.2.2), t.2.1⟩) ?_ ?_ ?_ ?_ ?_
      · intro s hs
        rw [Finset.mem_sigma] at hs
        exact (mem_upperTriples _).mpr (Finset.mem_filter.mp hs.2).2
      · intro t ht
        rw [Finset.mem_sigma]
        have hlt := (mem_upperTriples t).mp ht
        exact ⟨(mem_upperPairs _).mpr (hlt.1.trans hlt.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩
      · intro ⟨⟨_, _⟩, _⟩ _; rfl
      · intro ⟨_, _, _⟩ _; rfl
      · intro _ _; rfl
    have hT3 : (∑ p ∈ upperPairs m, ∑ k ∈ Finset.univ.filter (p.2 < ·),
          (M k * G.quad i p.1 p.2) * x p.1 * x p.2 * x k) =
        ∑ t ∈ upperTriples m, (M t.2.2 * G.quad i t.1 t.2.1) * x t.1 * x t.2.1 * x t.2.2 := by
      have hsig : (∑ p ∈ upperPairs m, ∑ k ∈ Finset.univ.filter (p.2 < ·),
            (M k * G.quad i p.1 p.2) * x p.1 * x p.2 * x k) =
          ∑ s ∈ (upperPairs m).sigma (fun p => Finset.univ.filter (p.2 < ·)),
            (M s.2 * G.quad i s.1.1 s.1.2) * x s.1.1 * x s.1.2 * x s.2 :=
        (Finset.sum_sigma (upperPairs m) (fun p => Finset.univ.filter (p.2 < ·))
          (fun s => (M s.2 * G.quad i s.1.1 s.1.2) * x s.1.1 * x s.1.2 * x s.2)).symm
      rw [hsig]
      refine Finset.sum_nbij' (fun s => (s.1.1, s.1.2, s.2)) (fun t => ⟨(t.1, t.2.1), t.2.2⟩) ?_ ?_ ?_ ?_ ?_
      · intro s hs
        rw [Finset.mem_sigma] at hs
        exact (mem_upperTriples _).mpr ⟨(mem_upperPairs _).mp hs.1, (Finset.mem_filter.mp hs.2).2⟩
      · intro t ht
        rw [Finset.mem_sigma]
        have hlt := (mem_upperTriples t).mp ht
        exact ⟨(mem_upperPairs _).mpr hlt.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt.2⟩⟩
      · intro ⟨⟨_, _⟩, _⟩ _; rfl
      · intro ⟨_, _, _⟩ _; rfl
      · intro _ _; rfl
    rw [hT1, hT2, hT3]
    have hTcomb :
        (∑ t ∈ upperTriples m, (M t.1 * G.quad i t.2.1 t.2.2) * x t.1 * x t.2.1 * x t.2.2) +
        (∑ t ∈ upperTriples m, (M t.2.1 * G.quad i t.1 t.2.2) * x t.1 * x t.2.1 * x t.2.2) +
        (∑ t ∈ upperTriples m, (M t.2.2 * G.quad i t.1 t.2.1) * x t.1 * x t.2.1 * x t.2.2) =
        ∑ t ∈ upperTriples m,
          (M t.1 * G.quad i t.2.1 t.2.2 + M t.2.1 * G.quad i t.1 t.2.2 +
            M t.2.2 * G.quad i t.1 t.2.1) * x t.1 * x t.2.1 * x t.2.2 := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => by ring
    rw [add_assoc, add_assoc, ← add_assoc (∑ t ∈ upperTriples m, _), hTcomb]
  -- 3. Assemble `(μ + ∑ M_k x_k) * ((constBit_i + y_i) + ∑ L_{i,a} x_a + ∑ Q_{i,p} x_{p.1} x_{p.2})`!
  have hev : G.eval x i + y i =
      (G.constBit i + y i) + (∑ a : Fin m, G.lin i a * x a) +
      (∑ p ∈ upperPairs m, G.quad i p.1 p.2 * x p.1 * x p.2) := by
    unfold QuadPrinter.eval; ring
  have hMconst : (∑ k : Fin m, M k * x k) * (G.constBit i + y i) =
      ∑ a : Fin m, (M a * (G.constBit i + y i)) * x a := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => by ring
  have hμL : μ * (∑ a : Fin m, G.lin i a * x a) = ∑ a : Fin m, (μ * G.lin i a) * x a := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
  have hμQ : μ * (∑ p ∈ upperPairs m, G.quad i p.1 p.2 * x p.1 * x p.2) =
      ∑ p ∈ upperPairs m, (μ * G.quad i p.1 p.2) * x p.1 * x p.2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
  have hLinComb :
      (∑ a : Fin m, (μ * G.lin i a) * x a) +
      (∑ a : Fin m, (M a * (G.constBit i + y i)) * x a) +
      (∑ a : Fin m, (M a * G.lin i a) * x a) =
      ∑ a : Fin m, (μ * G.lin i a + M a * (G.constBit i + y i + G.lin i a)) * x a := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => by ring
  have hQuadComb :
      (∑ p ∈ upperPairs m, (μ * G.quad i p.1 p.2) * x p.1 * x p.2) +
      (∑ p ∈ upperPairs m, (M p.1 * G.lin i p.2 + M p.2 * G.lin i p.1) * x p.1 * x p.2) +
      (∑ p ∈ upperPairs m, ((M p.1 + M p.2) * G.quad i p.1 p.2) * x p.1 * x p.2) =
      ∑ p ∈ upperPairs m,
        ((μ + M p.1 + M p.2) * G.quad i p.1 p.2 + M p.1 * G.lin i p.2 + M p.2 * G.lin i p.1) *
          x p.1 * x p.2 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => by ring
  rw [hev]
  calc (μ + ∑ k : Fin m, M k * x k) *
        ((G.constBit i + y i) + (∑ a : Fin m, G.lin i a * x a) +
          (∑ p ∈ upperPairs m, G.quad i p.1 p.2 * x p.1 * x p.2))
      = μ * (G.constBit i + y i) + μ * (∑ a : Fin m, G.lin i a * x a) +
        μ * (∑ p ∈ upperPairs m, G.quad i p.1 p.2 * x p.1 * x p.2) +
        (∑ k : Fin m, M k * x k) * (G.constBit i + y i) +
        (∑ k : Fin m, M k * x k) * (∑ a : Fin m, G.lin i a * x a) +
        (∑ k : Fin m, M k * x k) * (∑ p ∈ upperPairs m, G.quad i p.1 p.2 * x p.1 * x p.2) := by ring
    _ = μ * (G.constBit i + y i) +
        ((∑ a : Fin m, (μ * G.lin i a) * x a) +
         (∑ a : Fin m, (M a * (G.constBit i + y i)) * x a) +
         (∑ a : Fin m, (M a * G.lin i a) * x a)) +
        ((∑ p ∈ upperPairs m, (μ * G.quad i p.1 p.2) * x p.1 * x p.2) +
         (∑ p ∈ upperPairs m, (M p.1 * G.lin i p.2 + M p.2 * G.lin i p.1) * x p.1 * x p.2) +
         (∑ p ∈ upperPairs m, ((M p.1 + M p.2) * G.quad i p.1 p.2) * x p.1 * x p.2)) +
        (∑ t ∈ upperTriples m,
          (M t.1 * G.quad i t.2.1 t.2.2 + M t.2.1 * G.quad i t.1 t.2.2 +
            M t.2.2 * G.quad i t.1 t.2.1) * x t.1 * x t.2.1 * x t.2.2) := by
        rw [hμL, hμQ, hMconst, hML, hMQ]; ring
    _ = _ := by rw [hLinComb, hQuadComb]

/-- **Polynomial-Size Degree-3 Nullstellensatz / Macaulay Syzygy Certificate (`SyzygyDeg3Cert G y`):**
Exhibits linear-multiplier polynomials `q_i(x) = mu_i + ∑_k linMul_{i,k} x_k` over `𝔽₂` whose
Boolean-ring (`x_j² = x_j`) ideal combination satisfies
`∑_i q_i(x) (g_i(x) + y_i) ≡ 1 (mod x_j² - x_j)`.
Checkable in polynomial time `O(N · m³)` by verifying all degree-3, degree-2, degree-1, and
constant monomial coefficients. -/
structure SyzygyDeg3Cert {m N : ℕ} (G : QuadPrinter m N) (y : Fin N → ZMod 2) where
  mu : Fin N → ZMod 2
  linMul : Fin N → Fin m → ZMod 2
  hDeg3 : ∀ a b c : Fin m, a < b → b < c →
    ∑ i : Fin N,
      (linMul i a * G.quad i b c + linMul i b * G.quad i a c + linMul i c * G.quad i a b) = 0
  hDeg2 : ∀ a b : Fin m, a < b →
    ∑ i : Fin N,
      ((mu i + linMul i a + linMul i b) * G.quad i a b +
        linMul i a * G.lin i b + linMul i b * G.lin i a) = 0
  hDeg1 : ∀ a : Fin m,
    ∑ i : Fin N,
      (mu i * G.lin i a + linMul i a * (G.constBit i + y i + G.lin i a)) = 0
  hConst : ∑ i : Fin N, mu i * (G.constBit i + y i) = 1

/-- **Soundness of Degree-3 Syzygy Certificates (`syzygyDeg3Cert_sound`):**
Every `SyzygyDeg3Cert G y` unconditionally proves `G.Avoids y` across all `2 ^ m` dials. -/
theorem syzygyDeg3Cert_sound {m N : ℕ} {G : QuadPrinter m N} {y : Fin N → ZMod 2}
    (cert : SyzygyDeg3Cert G y) : G.Avoids y := by
  intro x hx
  have hL : (∑ i : Fin N, (cert.mu i + ∑ k : Fin m, cert.linMul i k * x k) * (G.eval x i + y i)) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [congrFun hx i, f2_add_self, mul_zero]
  have hR : (∑ i : Fin N, (cert.mu i + ∑ k : Fin m, cert.linMul i k * x k) * (G.eval x i + y i)) = 1 := by
    simp_rw [syzygyDeg3_pin_eval G y _ (cert.mu _) (cert.linMul _) x, Finset.sum_add_distrib]
    have h1 : (∑ i : Fin N, ∑ a : Fin m,
        (cert.mu i * G.lin i a + cert.linMul i a * (G.constBit i + y i + G.lin i a)) * x a) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [← Finset.sum_mul, cert.hDeg1 a, zero_mul]
    have h2 : (∑ i : Fin N, ∑ p ∈ upperPairs m,
        ((cert.mu i + cert.linMul i p.1 + cert.linMul i p.2) * G.quad i p.1 p.2 +
          cert.linMul i p.1 * G.lin i p.2 + cert.linMul i p.2 * G.lin i p.1) * x p.1 * x p.2) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hmul : (∑ i : Fin N,
          ((cert.mu i + cert.linMul i p.1 + cert.linMul i p.2) * G.quad i p.1 p.2 +
            cert.linMul i p.1 * G.lin i p.2 + cert.linMul i p.2 * G.lin i p.1) * x p.1 * x p.2) =
          (∑ i : Fin N,
            ((cert.mu i + cert.linMul i p.1 + cert.linMul i p.2) * G.quad i p.1 p.2 +
              cert.linMul i p.1 * G.lin i p.2 + cert.linMul i p.2 * G.lin i p.1)) * (x p.1 * x p.2) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hmul, cert.hDeg2 p.1 p.2 ((mem_upperPairs p).mp hp), zero_mul]
    have h3 : (∑ i : Fin N, ∑ t ∈ upperTriples m,
        (cert.linMul i t.1 * G.quad i t.2.1 t.2.2 + cert.linMul i t.2.1 * G.quad i t.1 t.2.2 +
          cert.linMul i t.2.2 * G.quad i t.1 t.2.1) * x t.1 * x t.2.1 * x t.2.2) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun t ht => ?_
      have hmul : (∑ i : Fin N,
          (cert.linMul i t.1 * G.quad i t.2.1 t.2.2 + cert.linMul i t.2.1 * G.quad i t.1 t.2.2 +
            cert.linMul i t.2.2 * G.quad i t.1 t.2.1) * x t.1 * x t.2.1 * x t.2.2) =
          (∑ i : Fin N,
            (cert.linMul i t.1 * G.quad i t.2.1 t.2.2 + cert.linMul i t.2.1 * G.quad i t.1 t.2.2 +
              cert.linMul i t.2.2 * G.quad i t.1 t.2.1)) * (x t.1 * x t.2.1 * x t.2.2) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring
      have hlt := (mem_upperTriples t).mp ht
      rw [hmul, cert.hDeg3 t.1 t.2.1 t.2.2 hlt.1 hlt.2, zero_mul]
    rw [cert.hConst, h1, h2, h3, add_zero, add_zero, add_zero]
  exact absurd (hL.symm.trans hR) (by decide)

/-- **Exact Embedding of Depth-0 `BeamNullCert` into `SyzygyDeg3Cert`:**
Setting `linMul := 0` embeds every `BeamNullCert G y` directly into `SyzygyDeg3Cert G y`. -/
def beamNullToSyzygyDeg3 {m N : ℕ} {G : QuadPrinter m N} {y : Fin N → ZMod 2}
    (cert : BeamNullCert G y) : SyzygyDeg3Cert G y where
  mu := cert.v
  linMul := fun _ _ => 0
  hDeg3 _ _ _ _ _ := by simp
  hDeg2 a b hab := by simpa using cert.hQuad a b hab
  hDeg1 a := by simpa using cert.hLin a
  hConst := cert.hMismatch

/-- **Exact Embedding of Depth-1 `SplitBranchTree` into `SyzygyDeg3Cert`:**
ANY depth-1 `SplitBranchTree` (splitting on a dial `h` with `BeamNullCert` leaves `cert0` on
`x_h = 0` and `cert1` on `x_h = 1`) collapses into a single **depth-0** `SyzygyDeg3Cert G y`
with multipliers `q_i(x) = v0_i + (v0_i + v1_i) x_h`! -/
def depth1SplitBranchToSyzygyDeg3 {m N : ℕ} {G : QuadPrinter m N} {y : Fin N → ZMod 2}
    (h : Fin m)
    (cert0 : BeamNullCert (G.subst h 0) y)
    (cert1 : BeamNullCert (G.subst h 1) y) :
    SyzygyDeg3Cert G y where
  mu := cert0.v
  linMul i k := if k = h then cert0.v i + cert1.v i else 0
  hDeg3 a b c hab hbc := by
    have hq0 := cert0.hQuad
    have hq1 := cert1.hQuad
    by_cases ha : a = h
    · subst ha
      have hne_b : b ≠ a := ne_of_gt hab
      have hne_c : c ≠ a := ne_of_gt (hab.trans hbc)
      simp only [↓reduceIte, hne_b, hne_c, zero_mul, add_zero, add_mul, Finset.sum_add_distrib]
      have h0 : ∑ i : Fin N, cert0.v i * G.quad i b c = 0 := by
        simpa [QuadPrinter.subst, hne_b, hne_c] using hq0 b c hbc
      have h1 : ∑ i : Fin N, cert1.v i * G.quad i b c = 0 := by
        simpa [QuadPrinter.subst, hne_b, hne_c] using hq1 b c hbc
      rw [h0, h1, add_zero]
    · by_cases hb : b = h
      · subst hb
        have hne_c : c ≠ b := ne_of_gt hbc
        simp only [ha, ↓reduceIte, hne_c, zero_mul, zero_add, add_zero, add_mul, Finset.sum_add_distrib]
        have h0 : ∑ i : Fin N, cert0.v i * G.quad i a c = 0 := by
          simpa [QuadPrinter.subst, ha, hne_c] using hq0 a c (hab.trans hbc)
        have h1 : ∑ i : Fin N, cert1.v i * G.quad i a c = 0 := by
          simpa [QuadPrinter.subst, ha, hne_c] using hq1 a c (hab.trans hbc)
        rw [h0, h1, add_zero]
      · by_cases hc : c = h
        · subst hc
          simp only [ha, hb, ↓reduceIte, zero_mul, zero_add, add_mul, Finset.sum_add_distrib]
          have h0 : ∑ i : Fin N, cert0.v i * G.quad i a b = 0 := by
            simpa [QuadPrinter.subst, ha, hb] using hq0 a b hab
          have h1 : ∑ i : Fin N, cert1.v i * G.quad i a b = 0 := by
            simpa [QuadPrinter.subst, ha, hb] using hq1 a b hab
          rw [h0, h1, add_zero]
        · simp [ha, hb, hc]
  hDeg2 a b hab := by
    by_cases ha : a = h
    · subst ha
      have hne_b : b ≠ a := ne_of_gt hab
      have h0 : ∑ i : Fin N, cert0.v i * G.lin i b = 0 := by
        simpa [QuadPrinter.subst, hne_b] using cert0.hLin b
      have h1 : ∑ i : Fin N, cert1.v i * (G.lin i b + G.quad i a b) = 0 := by
        simpa [QuadPrinter.subst, hne_b, hab] using cert1.hLin b
      have hrew : (∑ i : Fin N,
          ((cert0.v i + (if a = a then cert0.v i + cert1.v i else 0) +
            (if b = a then cert0.v i + cert1.v i else 0)) * G.quad i a b +
           (if a = a then cert0.v i + cert1.v i else 0) * G.lin i b +
           (if b = a then cert0.v i + cert1.v i else 0) * G.lin i a)) =
          (∑ i : Fin N, cert0.v i * G.lin i b) +
          (∑ i : Fin N, cert1.v i * (G.lin i b + G.quad i a b)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [↓reduceIte, hne_b, add_zero, zero_mul]
        have hvv : cert0.v i + cert0.v i = 0 := f2_add_self _
        calc (cert0.v i + (cert0.v i + cert1.v i)) * G.quad i a b + (cert0.v i + cert1.v i) * G.lin i b
            = ((cert0.v i + cert0.v i) + cert1.v i) * G.quad i a b + (cert0.v i + cert1.v i) * G.lin i b := by ring
          _ = cert0.v i * G.lin i b + cert1.v i * (G.lin i b + G.quad i a b) := by rw [hvv]; ring
      rw [hrew, h0, h1, add_zero]
    · by_cases hb : b = h
      · subst hb
        have hnot : ¬ b < a := not_lt.mpr (le_of_lt hab)
        have h0 : ∑ i : Fin N, cert0.v i * G.lin i a = 0 := by
          simpa [QuadPrinter.subst, ha] using cert0.hLin a
        have h1 : ∑ i : Fin N, cert1.v i * (G.lin i a + G.quad i a b) = 0 := by
          simpa [QuadPrinter.subst, ha, hnot] using cert1.hLin a
        have hrew : (∑ i : Fin N,
            ((cert0.v i + (if a = b then cert0.v i + cert1.v i else 0) +
              (if b = b then cert0.v i + cert1.v i else 0)) * G.quad i a b +
             (if a = b then cert0.v i + cert1.v i else 0) * G.lin i b +
             (if b = b then cert0.v i + cert1.v i else 0) * G.lin i a)) =
            (∑ i : Fin N, cert0.v i * G.lin i a) +
            (∑ i : Fin N, cert1.v i * (G.lin i a + G.quad i a b)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [ha, ↓reduceIte, add_zero, zero_mul]
          have hvv : cert0.v i + cert0.v i = 0 := f2_add_self _
          calc (cert0.v i + (cert0.v i + cert1.v i)) * G.quad i a b + (cert0.v i + cert1.v i) * G.lin i a
              = ((cert0.v i + cert0.v i) + cert1.v i) * G.quad i a b + (cert0.v i + cert1.v i) * G.lin i a := by ring
            _ = cert0.v i * G.lin i a + cert1.v i * (G.lin i a + G.quad i a b) := by rw [hvv]; ring
        rw [hrew, h0, h1, add_zero]
      · simp only [ha, hb, ↓reduceIte, add_zero, zero_mul]
        simpa [QuadPrinter.subst, ha, hb] using cert0.hQuad a b hab
  hDeg1 a := by
    by_cases ha : a = h
    · subst ha
      have h0 : ∑ i : Fin N, cert0.v i * (G.constBit i + y i) = 1 := by
        simpa [QuadPrinter.subst] using cert0.hMismatch
      have h1 : ∑ i : Fin N, cert1.v i * (G.constBit i + G.lin i a + y i) = 1 := by
        simpa [QuadPrinter.subst] using cert1.hMismatch
      have hrew : (∑ i : Fin N,
          (cert0.v i * G.lin i a + (if a = a then cert0.v i + cert1.v i else 0) * (G.constBit i + y i + G.lin i a))) =
          (∑ i : Fin N, cert0.v i * (G.constBit i + y i)) +
          (∑ i : Fin N, cert1.v i * (G.constBit i + G.lin i a + y i)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [↓reduceIte]
        have hvv : cert0.v i * G.lin i a + cert0.v i * G.lin i a = 0 := f2_add_self _
        calc cert0.v i * G.lin i a + (cert0.v i + cert1.v i) * (G.constBit i + y i + G.lin i a)
            = (cert0.v i * G.lin i a + cert0.v i * G.lin i a) +
              cert0.v i * (G.constBit i + y i) + cert1.v i * (G.constBit i + G.lin i a + y i) := by ring
          _ = cert0.v i * (G.constBit i + y i) + cert1.v i * (G.constBit i + G.lin i a + y i) := by
              rw [hvv, zero_add]
      rw [hrew, h0, h1]
      exact f2_add_self 1
    · simp only [ha, ↓reduceIte, zero_mul, add_zero]
      simpa [QuadPrinter.subst, ha] using cert0.hLin a
  hConst := by
    simpa [QuadPrinter.subst] using cert0.hMismatch

/-! ### 4A. Concrete Kernel-Checked Strict Separation on Genuine 1-Resilient `Goldreich4` (`m = 5, N = 6`) -/

/-- Explicit stretching (`m = 5, N = 6 = m + 1`) 1-resilient `Goldreich4` specification with
pairwise-distinct 4-wire supports and pairwise-distinct quadratic pairs:
- Pin 0: `x₁ + x₄ + x₀ x₂` (`y₀ = 0`)
- Pin 1: `x₁ + x₄ + x₀ x₃` (`y₁ = 1`)
- Pin 2: `x₀ + x₄ + x₁ x₂` (`y₂ = 0`)
- Pin 3: `x₀ + x₄ + x₁ x₃` (`y₃ = 1`)
- Pin 4: `x₂ + x₃ + x₀ x₄` (`y₄ = 0`)
- Pin 5: `x₂ + x₃ + x₁ x₄` (`y₅ = 1`). -/
def sepGoldreich4Spec : Goldreich4Spec 5 6 3 where
  constBit := ![0, 0, 0, 0, 0, 0]
  a₁ := ![1, 1, 0, 0, 2, 2]
  a₂ := ![4, 4, 4, 4, 3, 3]
  b := ![0, 0, 1, 1, 0, 1]
  c := ![2, 3, 2, 3, 4, 4]
  hDistinct := by decide
  hQuadDistinct := by decide
  hQuadDeg := by decide

/-- Underlying `QuadPrinter 5 6` of the concrete 1-resilient `Goldreich4` separation instance. -/
def sepGoldreich4 : QuadPrinter 5 6 := sepGoldreich4Spec.toPrinter

/-- Target bitstring `y = (0, 1, 0, 1, 0, 1)` avoided by `sepGoldreich4`. -/
def sepTarget : Fin 6 → ZMod 2 := ![0, 1, 0, 1, 0, 1]

/-- **Depth-0 `BeamNull` Impossibility on `sepGoldreich4` (`sepGoldreich4_no_beamNull`):**
NO `BeamNullCert sepGoldreich4 y` exists for ANY target `y : Fin 6 → ZMod 2` (all 6 quadratic
pairs are pairwise distinct!). -/
theorem sepGoldreich4_no_beamNull (y : Fin 6 → ZMod 2) :
    IsEmpty (BeamNullCert sepGoldreich4 y) := by
  refine ⟨fun cert => ?_⟩
  have hv : ∀ i : Fin 6, cert.v i = 0 := by
    intro i
    have hpair : ∀ k : Fin 6, sepGoldreich4.quad k (sepGoldreich4Spec.b i) (sepGoldreich4Spec.c i) =
        if k = i then 1 else 0 := by
      intro k
      revert i k; decide
    have hlt : sepGoldreich4Spec.b i < sepGoldreich4Spec.c i := by
      revert i; decide
    have hsum0 := cert.hQuad (sepGoldreich4Spec.b i) (sepGoldreich4Spec.c i) hlt
    simp_rw [hpair] at hsum0
    simpa using hsum0
  have h0 : ∑ i : Fin 6, cert.v i * (sepGoldreich4.constBit i + y i) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [hv i, zero_mul]
  exact absurd (h0.symm.trans cert.hMismatch) (by decide)

/-- Helper: if a branch `sepGoldreich4.subst h val` has a witness `x` with `x h = val` satisfying
every pin whose quadratic pair touches `h`, then NO `BeamNullCert (sepGoldreich4.subst h val) sepTarget`
can exist! -/
private theorem sepGoldreich4_branch_no_beamNull (h : Fin 5) (val : ZMod 2)
    (x : Fin 5 → ZMod 2) (hxh : x h = val)
    (hHit : ∀ i : Fin 6, (sepGoldreich4Spec.b i = h ∨ sepGoldreich4Spec.c i = h) →
      sepGoldreich4.eval x i = sepTarget i) :
    IsEmpty (BeamNullCert (sepGoldreich4.subst h val) sepTarget) := by
  have hlt_all : ∀ i : Fin 6, sepGoldreich4Spec.b i < sepGoldreich4Spec.c i := by decide
  have huniq_all : ∀ i k : Fin 6,
      sepGoldreich4.quad k (sepGoldreich4Spec.b i) (sepGoldreich4Spec.c i) =
        if k = i then 1 else 0 := by decide
  refine ⟨fun cert => ?_⟩
  -- Every pin `i` whose quadratic pair avoids `h` STILL has a unique surviving quadratic pair!
  have hv0 : ∀ i : Fin 6, ¬ (sepGoldreich4Spec.b i = h ∨ sepGoldreich4Spec.c i = h) →
      cert.v i = 0 := by
    intro i hnot
    have hlt : sepGoldreich4Spec.b i < sepGoldreich4Spec.c i := hlt_all i
    have hpair : ∀ k : Fin 6,
        (sepGoldreich4.subst h val).quad k (sepGoldreich4Spec.b i) (sepGoldreich4Spec.c i) =
          if k = i then 1 else 0 := by
      intro k
      have huniq := huniq_all i k
      simp [QuadPrinter.subst, hnot, huniq]
    have hsum0 := cert.hQuad (sepGoldreich4Spec.b i) (sepGoldreich4Spec.c i) hlt
    simp_rw [hpair] at hsum0
    simpa using hsum0
  have hL : (∑ i : Fin 6, cert.v i * ((sepGoldreich4.subst h val).eval x i + sepTarget i)) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hhit : sepGoldreich4Spec.b i = h ∨ sepGoldreich4Spec.c i = h
    · rw [QuadPrinter.eval_subst _ h val x hxh, hHit i hhit, f2_add_self, mul_zero]
    · rw [hv0 i hhit, zero_mul]
  have hR : (∑ i : Fin 6, cert.v i * ((sepGoldreich4.subst h val).eval x i + sepTarget i)) = 1 := by
    calc (∑ i : Fin 6, cert.v i * ((sepGoldreich4.subst h val).eval x i + sepTarget i))
        = (∑ i : Fin 6, cert.v i * (sepGoldreich4.subst h val).eval x i) +
          (∑ i : Fin 6, cert.v i * sepTarget i) := by simp only [mul_add, Finset.sum_add_distrib]
      _ = (∑ i : Fin 6, cert.v i * (sepGoldreich4.subst h val).constBit i) +
          (∑ a : Fin 5, (∑ i : Fin 6, cert.v i * (sepGoldreich4.subst h val).lin i a) * x a) +
          (∑ p ∈ upperPairs 5, (∑ i : Fin 6, cert.v i * (sepGoldreich4.subst h val).quad i p.1 p.2) * x p.1 * x p.2) +
          (∑ i : Fin 6, cert.v i * sepTarget i) := by rw [beam_linear_comb_eval]
      _ = (∑ i : Fin 6, cert.v i * (sepGoldreich4.subst h val).constBit i) + 0 + 0 +
          (∑ i : Fin 6, cert.v i * sepTarget i) := by
          have hl0 : (∑ a : Fin 5, (∑ i : Fin 6, cert.v i * (sepGoldreich4.subst h val).lin i a) * x a) = 0 :=
            Finset.sum_eq_zero fun a _ => by rw [cert.hLin a, zero_mul]
          have hq0 : (∑ p ∈ upperPairs 5,
              (∑ i : Fin 6, cert.v i * (sepGoldreich4.subst h val).quad i p.1 p.2) * x p.1 * x p.2) = 0 :=
            Finset.sum_eq_zero fun p hp => by
              rw [cert.hQuad p.1 p.2 ((mem_upperPairs p).mp hp), zero_mul, zero_mul]
          rw [hl0, hq0]
      _ = ∑ i : Fin 6, cert.v i * ((sepGoldreich4.subst h val).constBit i + sepTarget i) := by
          simp only [add_zero, mul_add, Finset.sum_add_distrib]
      _ = 1 := cert.hMismatch
  exact absurd (hL.symm.trans hR) (by decide)

/-- **Depth-1 `SplitBranchTree` Impossibility on `sepGoldreich4` (`sepGoldreich4_no_depth1_splitBranch`):**
EVERY `SplitBranchTree sepGoldreich4 sepTarget` MUST have depth `≥ 2` and at least `3` leaves! -/
theorem sepGoldreich4_no_depth1_splitBranch
    (tree : SplitBranchTree sepGoldreich4 sepTarget) :
    2 ≤ tree.depth ∧ 3 ≤ tree.leaves := by
  have hleaves_pos : ∀ {G : QuadPrinter 5 6} {y : Fin 6 → ZMod 2} (t : SplitBranchTree G y), 1 ≤ t.leaves := by
    intro G y t
    induction t with
    | leaf _ => exact le_rfl
    | branch _ _ _ ihL ihR => simp [SplitBranchTree.leaves]; omega
  cases tree with
  | leaf cert => exact ((sepGoldreich4_no_beamNull sepTarget).false cert).elim
  | branch h left right =>
    -- Show one of `left` (`x_h = 0`) or `right` (`x_h = 1`) cannot be a `.leaf`!
    have hbad : IsEmpty (BeamNullCert (sepGoldreich4.subst h 0) sepTarget) ∨
        IsEmpty (BeamNullCert (sepGoldreich4.subst h 1) sepTarget) := by
      fin_cases h
      · right; exact sepGoldreich4_branch_no_beamNull 0 1 ![1, 1, 0, 1, 1] (by decide) (by decide)
      · right; exact sepGoldreich4_branch_no_beamNull 1 1 ![0, 1, 0, 1, 0] (by decide) (by decide)
      · left;  exact sepGoldreich4_branch_no_beamNull 2 0 ![0, 0, 0, 0, 0] (by decide) (by decide)
      · left;  exact sepGoldreich4_branch_no_beamNull 3 0 ![1, 1, 0, 0, 0] (by decide) (by decide)
      · right; exact sepGoldreich4_branch_no_beamNull 4 1 ![0, 1, 0, 0, 1] (by decide) (by decide)
    rcases hbad with h0 | h1
    · cases left with
      | leaf c => exact (h0.false c).elim
      | branch _ l0 l1 =>
        have hL0 := hleaves_pos l0
        have hL1 := hleaves_pos l1
        have hR := hleaves_pos right
        simp only [SplitBranchTree.depth, SplitBranchTree.leaves]
        omega
    · cases right with
      | leaf c => exact (h1.false c).elim
      | branch _ r0 r1 =>
        have hL := hleaves_pos left
        have hR0 := hleaves_pos r0
        have hR1 := hleaves_pos r1
        simp only [SplitBranchTree.depth, SplitBranchTree.leaves]
        omega

/-- **Explicit Kernel-Checked Depth-0 `SyzygyDeg3Cert` on `sepGoldreich4` (`sepGoldreich4_syzygyDeg3`):**
Encodes the exact Boolean-ring degree-3 syzygy identity
`(1 + x₀)(f₀ + f₁) + (1 + x₁)(f₂ + f₃) + (1 + x₀ + x₁)(f₄ + f₅) ≡ 1 (mod x_j² - x_j)`
using `0` dial splits! -/
def sepGoldreich4_syzygyDeg3 : SyzygyDeg3Cert sepGoldreich4 sepTarget where
  mu := ![1, 1, 1, 1, 1, 1]
  linMul i k :=
    match i.val with
    | 0 => if k = 0 then 1 else 0
    | 1 => if k = 0 then 1 else 0
    | 2 => if k = 1 then 1 else 0
    | 3 => if k = 1 then 1 else 0
    | _ => if k = 0 ∨ k = 1 then 1 else 0
  hDeg3 := by decide
  hDeg2 := by decide
  hDeg1 := by decide
  hConst := by decide

/-- **STRICT SEPARATION THEOREM (`sepGoldreich4_strict_separation`):**
On the explicit stretching (`m = 5, N = 6 = m + 1`) 1-resilient `Goldreich4` printer
`sepGoldreich4` with target `sepTarget = (0, 1, 0, 1, 0, 1)`:
1. Every `BeamNullCert` is impossible (for EVERY target `y`);
2. Every `SplitBranchTree` requires depth `≥ 2` and `≥ 3` leaves (depth-1 is impossible);
3. Yet a **depth-0** `SyzygyDeg3Cert` (`sepGoldreich4_syzygyDeg3`) refutes it with `0` splits;
4. Yielding both `sepGoldreich4.Avoids sepTarget` and `RangeAvoidance.AvoidsRange`. -/
theorem sepGoldreich4_strict_separation :
    (∀ y : Fin 6 → ZMod 2, IsEmpty (BeamNullCert sepGoldreich4 y)) ∧
    (∀ tree : SplitBranchTree sepGoldreich4 sepTarget, 2 ≤ tree.depth ∧ 3 ≤ tree.leaves) ∧
    Nonempty (SyzygyDeg3Cert sepGoldreich4 sepTarget) ∧
    sepGoldreich4.Avoids sepTarget ∧
    AvoidsRange (quadPrinterToBoolCircuit sepGoldreich4) (fun i => f2ToBool (sepTarget i)) := by
  have hAvoid : sepGoldreich4.Avoids sepTarget := syzygyDeg3Cert_sound sepGoldreich4_syzygyDeg3
  exact ⟨sepGoldreich4_no_beamNull,
    sepGoldreich4_no_depth1_splitBranch,
    ⟨sepGoldreich4_syzygyDeg3⟩,
    hAvoid,
    (quadPrinter_avoids_iff_avoidsRange sepGoldreich4 sepTarget).mp hAvoid⟩

/-! ### 4B. Direct Bridges to `RangeAvoidance`, `BeamAvoidFloor`, and `RangeAvoidanceDeepFloor` -/

/-- Any `SyzygyDeg3Cert G y` certifies `RangeAvoidance.AvoidsRange` on the compiled `Cslib`
circuit `quadPrinterToBoolCircuit G`. -/
theorem syzygyDeg3Cert_avoidsRange {m N : ℕ} {G : QuadPrinter m N} {y : Fin N → ZMod 2}
    (cert : SyzygyDeg3Cert G y) :
    AvoidsRange (quadPrinterToBoolCircuit G) (fun i => f2ToBool (y i)) :=
  (quadPrinter_avoids_iff_avoidsRange G y).mp (syzygyDeg3Cert_sound cert)

/-- Any `SyzygyDeg3Cert G y` for a truth-table generator `G : QuadPrinter m (2 ^ ℓ)` immediately
produces an explicit non-natural circuit lower bound (`> s`) via
`BeamAvoidFloor.quadPrinter_avoid_truthTableGen_circuit_floor`. -/
theorem syzygyDeg3Cert_truthTableGen_circuit_floor {ℓ s m : ℕ}
    {G : QuadPrinter m (2 ^ ℓ)} {y : Fin (2 ^ ℓ) → ZMod 2}
    (hGen : IsTruthTableGen ℓ s m (quadPrinterToBoolCircuit G))
    (cert : SyzygyDeg3Cert G y) :
    ¬ ComputableInSize ℓ s (unpackTruthTable (fun i => f2ToBool (y i))) ∧
      ∀ C : BoolCircuit ℓ 1,
        (∀ x : Fin ℓ → Bool, evalBool C x 0 = unpackTruthTable (fun i => f2ToBool (y i)) x) →
        s < C.size :=
  quadPrinter_avoid_truthTableGen_circuit_floor G y hGen (syzygyDeg3Cert_sound cert)

/-- **Full Bridge to `RangeAvoidanceDeepFloor` (`syzygyDeg3Cert_refutes_dWPHP_and_non_natural`):**
Composes a `SyzygyDeg3Cert G y` directly with:
1. `RangeAvoidanceDeepFloor.avoid_witness_refutes_surjectivity` (`preimageCNF`, `dWPHPCNF`,
   Resolution refutation lift & existence);
2. `RangeAvoidanceDeepFloor.avoid_truthTableGen_refutes_circuitEvalCNF` (`IsHardTruthTable`,
   `Unsat (circuitEvalCNF ℓ s _)`, `resolutionCircuitLBSystem` proof); and
3. `RangeAvoidanceDeepFloor.singleton_avoid_useful_constructive_not_large` (useful + constructive +
   support cardinality `1` ⇒ evades Razborov–Rudich largeness and PRF distinguisher barriers). -/
theorem syzygyDeg3Cert_refutes_dWPHP_and_non_natural {ℓ s m : ℕ}
    {G : QuadPrinter m (2 ^ ℓ)} {y : Fin (2 ^ ℓ) → ZMod 2}
    (hGen : IsTruthTableGen ℓ s m (quadPrinterToBoolCircuit G))
    (cert : SyzygyDeg3Cert G y) :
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
  have hAv := syzygyDeg3Cert_avoidsRange cert
  have h1 := avoid_witness_refutes_surjectivity (quadPrinterToBoolCircuit G) (fun i => f2ToBool (y i)) hAv
  have h2 := avoid_truthTableGen_refutes_circuitEvalCNF (quadPrinterToBoolCircuit G) (fun i => f2ToBool (y i)) hGen hAv
  have h3 := singleton_avoid_useful_constructive_not_large (quadPrinterToBoolCircuit G) (fun i => f2ToBool (y i)) hGen hAv
  exact ⟨h1, h2, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.1⟩

end RhoFloor.AvoidPercolationFloor


