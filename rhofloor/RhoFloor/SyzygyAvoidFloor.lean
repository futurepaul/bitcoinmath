module

public import RhoFloor.AvoidPercolationFloor
public import RhoFloor.ProofComplexityFloor

/-!
# Degree-`D` Boolean-Ring Macaulay Syzygies (`SyzygyDegDCert`), Exact Dimension Crossovers, Strict `D = 2 < D = 3 < D = 4` Hierarchy on `Goldreich4`, and Unconditional `Ω(m)` Degree Floors

This module formalizes the exact theory backing Wave 21 Sketch 14 (`syzygy_avoid_eraser.py`,
`sketches/14-syzygy-goldreich4-avoid.md`, `sketches/syzygy-avoid-results.md`) on attacking
degree-2 `QuadPrinter` range avoidance (`Avoid`) via higher-degree Boolean-ring Macaulay syzygies
in `B_m = 𝔽₂[x_0, ..., x_{m-1}] / (x_j² - x_j)`:

1. **Section 1 — Canonical Boolean Ring `BoolPoly m`, General `SyzygyDegDCert D G y`, Tree-to-Syzygy
   Collapse, `NSProof` Compilation, and `RangeAvoidanceDeepFloor` Bridges:**
   * Formalizes `BoolPoly m` (canonical multilinear polynomials over `ZMod 2` with `supp : Finset (Finset (Fin m))`),
     proving `CommRing (BoolPoly m)`, `Module (ZMod 2) (BoolPoly m)`, Boolean-ring idempotence
     `BoolPoly.mul_self : p * p = p`, and exact evaluation homomorphism `BoolPoly.eval`.
   * Formalizes `SyzygyDegDCert D G y` (`∀ i, (q i).deg + 2 ≤ D` and `∑ i, q i * pinPoly G y i = 1`),
     proving `syzygyDegDCert_sound`, monotonicity `SyzygyDegDCert.mono`, exact equivalences with
     `BeamNullCert` (`D = 2`) and `AvoidPercolationFloor.SyzygyDeg3Cert` (`D = 3`), and exact
     compilation of `BeamAvoidFloor.SplitBranchTree` (depth `d ↦ D = d + 2`) and hybrid
     `SplitBranchSyzygyTree D₀` (depth `d ↦ D = D₀ + d`) into zero-split `SyzygyDegDCert`.
   * Compiles `SyzygyDegDCert D G y` directly into `ProofComplexityFloor.NSProof (ZMod 2) m` over
     the Boolean-cube ideal `{g_i + y_i} ∪ {X_j² - X_j}` and wires it directly into
     `RangeAvoidance.AvoidsRange`, `BeamAvoidFloor.quadPrinter_avoid_truthTableGen_circuit_floor`,
     and `RangeAvoidanceDeepFloor` (`dWPHPCNF`, `circuitEvalCNF`, and non-natural singleton hardness).

2. **Section 2 — Exact Macaulay Dimension Counting, Boolean-Ring Completeness, Target-Independent
   `K_{≥ 2}(G)` Obstruction, and Single-`AND` Wedge Annihilation:**
   * Proves `card_monomialsLe : (monomialsLe m D).card = ∑ k ∈ Finset.range (D + 1), m.choose k`,
     exact degree-3 crossover `6 * (m.choose 3 + m.choose 2) = (m + 1) * m * (m - 1)` (`N ≈ m² / 6`,
     `3×` sharper than `D₂(m) ≈ m² / 2`), and general top-degree ratio
     `D * (D - 1) * m.choose D = m * (m - 1) * (m - 2).choose (D - 2)` (`N ≈ m² / (D(D-1))`).
   * Proves `exists_syzygyDegD_iff_one_mem_macaulaySpan`, full degree-`(m + 2)` completeness
     `avoids_iff_exists_syzygyDeg_full`, universal existence above `D₂(m)`, exact target-independent
     `K_{≥ 2}(G)` impossibility (`deg3_impossible_all_targets_of_ker_eq_bot`), and the exact
     single-`AND` `x² = x` annihilation + shared-vertex wedge cancellation theorems explaining Sketch 14's
     `Θ(m^{1.5})` scaling on sparse `Goldreich4`/`Goldreich5` vs. `Θ(m²)` on `DenseQuad`.

3. **Section 3 — Dual Pseudo-Expectation Soundness, Strict `D = 2 < D = 3 < D = 4` Hierarchy on
   Stretching `Goldreich4`, Expanding `Goldreich4` Support Wall, and Unconditional `Ω(m)` Degree
   Lower Bounds on Stretching `Mod-3` Tseitin Expander `QuadPrinter`s over `ZMod 2`:**
   * Proves `syzygyDegD_impossible_of_pseudoExp` (Farkas/pseudo-expectation duality blocking BOTH
     `SyzygyDegDCert D`, `SplitBranchTree` of depth `< D - 1`, and hybrid `SplitBranchSyzygyTree`).
   * Exhibits a concrete stretching 1-resilient `Goldreich4` printer `sepDeg4Goldreich4Spec`
     (`m = 6, N = 7 = m + 1`, pairwise-distinct 4-wire supports & quadratic pairs) proving
     **`goldreich4_strict_syzygy_hierarchy`**: `SyzygyDeg2 ⊂neq SyzygyDeg3 ⊂neq SyzygyDeg4`
     (100% kernel-checked via explicit 21-monomial dual functional `sepDeg4DualE` and 11-monomial
     degree-4 certificate!).
   * Proves `goldreich4_expander_syzygy_support_lower` and `exists_goldreich4_syzygy_support_wall`:
     every `SyzygyDegDCert` (of ANY degree `D`) on `AvoidPercolationFloor.exists_expanding_goldreich4_spec`
     must activate strictly more than `m / 2 ^ 92` pins.
   * Proves **unconditional `Ω(m)` `ZMod 2` degree lower bounds** (`mod3Tseitin_expander_syzygy_deg_lower`,
     `mod3Tseitin_spectralExpander_syzygy_deg_lower` wired directly to `ExpanderSpectralFloor.IsSpectralExpander`,
     and the concrete non-vacuous `K_{3,3}` instantiation `mod3Tseitin_k33_concrete_deg_lower` with
     `m = 18, N = 21`) on stretching degree-2 `Mod-3` Tseitin `QuadPrinter`s (`N = (7/6) m > m`) via
     the exact `3 ^ k ≡ 1 (mod 2)` Grigoriev–Schoenebeck pseudo-expectation over `ZMod 2`!
-/

@[expose] public section

namespace RhoFloor.SyzygyAvoidFloor

open Cslib.Circuits
open RhoFloor.CircuitDefs
open RhoFloor.RangeAvoidance
open RhoFloor.RangeAvoidanceDeepFloor
open RhoFloor.BeamAvoidFloor
open RhoFloor.AvoidPercolationFloor
open RhoFloor.ProofComplexityFloor
open RhoFloor.ResolutionProofFloor
open RhoFloor.ExpanderSpectralFloor
open scoped BigOperators

private local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
private local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-! ## Section 1 — Canonical Boolean Ring `BoolPoly m` & General `SyzygyDegDCert D G y` -/

/-- Canonical multilinear polynomial in the Boolean ring
`B_m = 𝔽₂[x_0, ..., x_{m-1}] / (x_j² - x_j)`, stored canonically as its support `Finset` of
monomials `S : Finset (Fin m)` representing `∏ j ∈ S, x_j`. -/
@[ext]
structure BoolPoly (m : ℕ) where
  supp : Finset (Finset (Fin m))
  deriving DecidableEq

namespace BoolPoly

/-- Coefficient of monomial `S` in `p : BoolPoly m` (`1` iff `S ∈ p.supp`, else `0`). -/
def coeff {m : ℕ} (p : BoolPoly m) (S : Finset (Fin m)) : ZMod 2 :=
  if S ∈ p.supp then 1 else 0

theorem coeff_eq_one_iff {m : ℕ} (p : BoolPoly m) (S : Finset (Fin m)) :
    p.coeff S = 1 ↔ S ∈ p.supp := by
  unfold coeff
  by_cases h : S ∈ p.supp
  · simp [h]
  · simp [h]

theorem coeff_eq_zero_iff {m : ℕ} (p : BoolPoly m) (S : Finset (Fin m)) :
    p.coeff S = 0 ↔ S ∉ p.supp := by
  unfold coeff
  by_cases h : S ∈ p.supp
  · simp [h]
  · simp [h]

theorem ext_coeff {m : ℕ} {p q : BoolPoly m} (h : ∀ S, p.coeff S = q.coeff S) : p = q := by
  ext S
  rw [← coeff_eq_one_iff, ← coeff_eq_one_iff, h S]

/-- Zero polynomial `0 ∈ B_m`. -/
def zero (m : ℕ) : BoolPoly m := ⟨∅⟩

/-- Constant polynomial `1 ∈ B_m`. -/
def one (m : ℕ) : BoolPoly m := ⟨{∅}⟩

/-- Single monomial `x_S = ∏ j ∈ S, x_j ∈ B_m`. -/
def monomial {m : ℕ} (S : Finset (Fin m)) : BoolPoly m := ⟨{S}⟩

/-- Single variable `x_a ∈ B_m`. -/
def var {m : ℕ} (a : Fin m) : BoolPoly m := monomial {a}

/-- Constant polynomial `c ∈ ZMod 2` embedded in `B_m`. -/
def const {m : ℕ} (c : ZMod 2) : BoolPoly m :=
  if c = 0 then zero m else one m

/-- Addition in `B_m`: symmetric difference of supports (pointwise XOR over `ZMod 2`). -/
def add {m : ℕ} (p q : BoolPoly m) : BoolPoly m :=
  ⟨symmDiff p.supp q.supp⟩

/-- Sparse coefficient of `S` in the Boolean-ring product `p * q` (summing only over supports for
fast kernel evaluation). -/
def mulCoeff {m : ℕ} (p q : BoolPoly m) (S : Finset (Fin m)) : ZMod 2 :=
  ∑ A ∈ p.supp, ∑ B ∈ q.supp, if A ∪ B = S then (1 : ZMod 2) else 0

/-- Multiplication in `B_m`: `x_A * x_B = x_{A ∪ B}` mod `2`, computed sparsely over supports. -/
def mul {m : ℕ} (p q : BoolPoly m) : BoolPoly m :=
  ⟨(p.supp.biUnion fun A => q.supp.image fun B => A ∪ B).filter fun S => mulCoeff p q S = 1⟩

instance {m : ℕ} : Zero (BoolPoly m) := ⟨zero m⟩
instance {m : ℕ} : One (BoolPoly m) := ⟨one m⟩
instance {m : ℕ} : Add (BoolPoly m) := ⟨add⟩
instance {m : ℕ} : Neg (BoolPoly m) := ⟨id⟩
instance {m : ℕ} : Sub (BoolPoly m) := ⟨add⟩
instance {m : ℕ} : Mul (BoolPoly m) := ⟨mul⟩

@[simp] theorem coeff_zero {m : ℕ} (S : Finset (Fin m)) : (0 : BoolPoly m).coeff S = 0 := by
  change (zero m).coeff S = 0
  simp [zero, coeff]

@[simp] theorem coeff_one {m : ℕ} (S : Finset (Fin m)) :
    (1 : BoolPoly m).coeff S = if S = ∅ then 1 else 0 := by
  change (one m).coeff S = _
  simp [one, coeff]

@[simp] theorem coeff_monomial {m : ℕ} (T S : Finset (Fin m)) :
    (monomial T).coeff S = if S = T then 1 else 0 := by
  simp [monomial, coeff]

@[simp] theorem coeff_const {m : ℕ} (c : ZMod 2) (S : Finset (Fin m)) :
    (const c).coeff S = if S = ∅ then c else 0 := by
  unfold const
  rcases f2_eq_zero_or_one c with rfl | rfl
  · simp [zero, coeff]
  · have h10 : (1 : ZMod 2) ≠ 0 := by decide
    simp [h10, one, coeff]

@[simp] theorem coeff_add {m : ℕ} (p q : BoolPoly m) (S : Finset (Fin m)) :
    (p + q).coeff S = p.coeff S + q.coeff S := by
  change (add p q).coeff S = _
  unfold add coeff
  by_cases hp : S ∈ p.supp <;> by_cases hq : S ∈ q.supp <;>
    simp [Finset.mem_symmDiff, hp, hq, f2_add_self]

theorem mulCoeff_eq_univ_sum {m : ℕ} (p q : BoolPoly m) (S : Finset (Fin m)) :
    mulCoeff p q S =
      ∑ A : Finset (Fin m), ∑ B : Finset (Fin m),
        if A ∪ B = S then p.coeff A * q.coeff B else 0 := by
  unfold mulCoeff
  have hinner : ∀ A ∈ p.supp,
      (∑ B ∈ q.supp, if A ∪ B = S then (1 : ZMod 2) else 0) =
      ∑ B : Finset (Fin m), if A ∪ B = S then p.coeff A * q.coeff B else 0 := by
    intro A hA
    rw [← Finset.sum_subset (Finset.subset_univ q.supp)]
    · refine Finset.sum_congr rfl fun B hB => ?_
      simp [coeff, hA, hB]
    · intro B _ hB
      simp [coeff, hB]
  rw [Finset.sum_congr rfl hinner]
  rw [← Finset.sum_subset (Finset.subset_univ p.supp)]
  intro A _ hA
  refine Finset.sum_eq_zero fun B _ => ?_
  simp [coeff, hA]

@[simp] theorem coeff_mul {m : ℕ} (p q : BoolPoly m) (S : Finset (Fin m)) :
    (p * q).coeff S =
      ∑ A : Finset (Fin m), ∑ B : Finset (Fin m),
        if A ∪ B = S then p.coeff A * q.coeff B else 0 := by
  change (mul p q).coeff S = _
  rw [← mulCoeff_eq_univ_sum]
  unfold mul coeff
  by_cases h1 : mulCoeff p q S = 1
  · have hmem : S ∈ p.supp.biUnion fun A => q.supp.image fun B => A ∪ B := by
      by_contra hnot
      have h0 : mulCoeff p q S = 0 := by
        unfold mulCoeff
        refine Finset.sum_eq_zero fun A hA => Finset.sum_eq_zero fun B hB => ?_
        have hne : A ∪ B ≠ S := fun heq => hnot (Finset.mem_biUnion.mpr ⟨A, hA, Finset.mem_image.mpr ⟨B, hB, heq⟩⟩)
        simp [hne]
      rw [h0] at h1
      exact absurd h1 (by decide)
    simp [hmem, h1]
  · have h0 : mulCoeff p q S = 0 := by
      rcases f2_eq_zero_or_one (mulCoeff p q S) with h | h
      · exact h
      · exact (h1 h).elim
    simp [h0]

/-- Scalar multiplication by `ZMod 2` on `BoolPoly m`. -/
def smulF2 {m : ℕ} (c : ZMod 2) (p : BoolPoly m) : BoolPoly m :=
  if c = 0 then 0 else p

instance {m : ℕ} : SMul (ZMod 2) (BoolPoly m) := ⟨smulF2⟩

@[simp] theorem coeff_smul {m : ℕ} (c : ZMod 2) (p : BoolPoly m) (S : Finset (Fin m)) :
    (c • p).coeff S = c * p.coeff S := by
  change (smulF2 c p).coeff S = c * p.coeff S
  unfold smulF2
  rcases f2_eq_zero_or_one c with rfl | rfl
  · simp
  · have h10 : (1 : ZMod 2) ≠ 0 := by decide
    simp [h10]

@[simp] theorem supp_zero {m : ℕ} : (0 : BoolPoly m).supp = ∅ := rfl
@[simp] theorem supp_one {m : ℕ} : (1 : BoolPoly m).supp = {∅} := rfl

instance {m : ℕ} : CommRing (BoolPoly m) where
  add := (· + ·)
  add_assoc a b c := ext_coeff fun S => by simp [add_assoc]
  zero := 0
  zero_add a := ext_coeff fun S => by simp
  add_zero a := ext_coeff fun S => by simp
  nsmul := nsmulRec
  add_comm a b := ext_coeff fun S => by simp [add_comm]
  neg := id
  zsmul := zsmulRec
  neg_add_cancel a := ext_coeff fun S => by
    change (a + a).coeff S = 0
    simp [f2_add_self]
  sub := (· + ·)
  sub_eq_add_neg _ _ := rfl
  mul := (· * ·)
  one := 1
  one_mul a := ext_coeff fun S => by
    simp only [coeff_mul, coeff_one]
    have h1 : ∀ A : Finset (Fin m),
        (∑ B : Finset (Fin m), if A ∪ B = S then (if A = ∅ then (1 : ZMod 2) else 0) * a.coeff B else 0) =
        if A = ∅ then a.coeff S else 0 := by
      intro A
      by_cases hA : A = ∅
      · subst hA
        simp only [Finset.empty_union, ↓reduceIte, one_mul]
        rw [Finset.sum_eq_single S]
        · simp
        · intro B _ hBS; simp [hBS]
        · intro h; exact (h (Finset.mem_univ S)).elim
      · simp [hA]
    simp_rw [h1]
    simp
  mul_one a := ext_coeff fun S => by
    simp only [coeff_mul, coeff_one]
    have h1 : ∀ A : Finset (Fin m),
        (∑ B : Finset (Fin m), if A ∪ B = S then a.coeff A * (if B = ∅ then (1 : ZMod 2) else 0) else 0) =
        if A = S then a.coeff S else 0 := by
      intro A
      rw [Finset.sum_eq_single (∅ : Finset (Fin m))]
      · by_cases hAS : A = S
        · subst hAS; simp
        · simp [hAS]
      · intro B _ hB; simp [hB]
      · intro h; exact (h (Finset.mem_univ ∅)).elim
    simp_rw [h1]
    simp
  mul_comm a b := ext_coeff fun S => by
    simp only [coeff_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.union_comm, mul_comm]
  left_distrib a b c := ext_coeff fun S => by
    simp only [coeff_mul, coeff_add, mul_add]
    simp_rw [ite_zero_add_ite_zero, Finset.sum_add_distrib]
  right_distrib a b c := ext_coeff fun S => by
    simp only [coeff_mul, coeff_add, add_mul]
    simp_rw [ite_zero_add_ite_zero, Finset.sum_add_distrib]
  zero_mul a := ext_coeff fun S => by simp
  mul_zero a := ext_coeff fun S => by simp
  mul_assoc a b c := ext_coeff fun S => by
    simp only [coeff_mul]
    have hL :
        (∑ A : Finset (Fin m), ∑ C : Finset (Fin m),
          if A ∪ C = S then
            (∑ X : Finset (Fin m), ∑ Y : Finset (Fin m),
              if X ∪ Y = A then a.coeff X * b.coeff Y else 0) * c.coeff C
          else 0) =
        ∑ X : Finset (Fin m), ∑ Y : Finset (Fin m), ∑ C : Finset (Fin m),
          if (X ∪ Y) ∪ C = S then a.coeff X * b.coeff Y * c.coeff C else 0 := by
      trans (∑ A : Finset (Fin m), ∑ C : Finset (Fin m), ∑ X : Finset (Fin m), ∑ Y : Finset (Fin m),
        if A ∪ C = S ∧ X ∪ Y = A then a.coeff X * b.coeff Y * c.coeff C else 0)
      · refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun C _ => ?_
        by_cases hAC : A ∪ C = S
        · simp only [hAC, ↓reduceIte, true_and, Finset.sum_mul]
          refine Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun Y _ => ?_
          split_ifs <;> simp
        · simp [hAC]
      · rw [Finset.sum_comm]
        trans (∑ C : Finset (Fin m), ∑ X : Finset (Fin m), ∑ Y : Finset (Fin m), ∑ A : Finset (Fin m),
          if A ∪ C = S ∧ X ∪ Y = A then a.coeff X * b.coeff Y * c.coeff C else 0)
        · refine Finset.sum_congr rfl fun C _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun X _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun X _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun Y _ => Finset.sum_congr rfl fun C _ => ?_
          rw [Finset.sum_eq_single (X ∪ Y)]
          · simp
          · intro A _ hne
            have hnot : ¬ (A ∪ C = S ∧ X ∪ Y = A) := fun h => hne h.2.symm
            simp [hnot]
          · intro h; exact (h (Finset.mem_univ _)).elim
    have hR :
        (∑ X : Finset (Fin m), ∑ B : Finset (Fin m),
          if X ∪ B = S then
            a.coeff X * (∑ Y : Finset (Fin m), ∑ C : Finset (Fin m),
              if Y ∪ C = B then b.coeff Y * c.coeff C else 0)
          else 0) =
        ∑ X : Finset (Fin m), ∑ Y : Finset (Fin m), ∑ C : Finset (Fin m),
          if X ∪ (Y ∪ C) = S then a.coeff X * (b.coeff Y * c.coeff C) else 0 := by
      refine Finset.sum_congr rfl fun X _ => ?_
      trans (∑ B : Finset (Fin m), ∑ Y : Finset (Fin m), ∑ C : Finset (Fin m),
        if X ∪ B = S ∧ Y ∪ C = B then a.coeff X * (b.coeff Y * c.coeff C) else 0)
      · refine Finset.sum_congr rfl fun B _ => ?_
        by_cases hXB : X ∪ B = S
        · simp only [hXB, ↓reduceIte, true_and, Finset.mul_sum]
          refine Finset.sum_congr rfl fun Y _ => Finset.sum_congr rfl fun C _ => ?_
          split_ifs <;> simp
        · simp [hXB]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun Y _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun C _ => ?_
        rw [Finset.sum_eq_single (Y ∪ C)]
        · simp
        · intro B _ hne
          have hnot : ¬ (X ∪ B = S ∧ Y ∪ C = B) := fun h => hne h.2.symm
          simp [hnot]
        · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hL, hR]
    refine Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun Y _ =>
      Finset.sum_congr rfl fun C _ => ?_
    rw [Finset.union_assoc, mul_assoc]
where
  ite_zero_add_ite_zero {P : Prop} [Decidable P] (u v : ZMod 2) :
      (if P then u + v else 0) = (if P then u else 0) + (if P then v else 0) := by
    split_ifs <;> simp

@[simp] theorem add_self {m : ℕ} (p : BoolPoly m) : p + p = 0 :=
  ext_coeff fun S => by simp [f2_add_self]

@[simp] theorem sub_eq_add {m : ℕ} (p q : BoolPoly m) : p - q = p + q := rfl

@[simp] theorem coeff_sum {m : ℕ} {ι : Type*} (s : Finset ι) (f : ι → BoolPoly m)
    (S : Finset (Fin m)) :
    (∑ i ∈ s, f i).coeff S = ∑ i ∈ s, (f i).coeff S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, coeff_add, ih]

@[simp] theorem monomial_empty {m : ℕ} : (monomial (∅ : Finset (Fin m))) = 1 := rfl

@[simp] theorem monomial_mul_monomial {m : ℕ} (A B : Finset (Fin m)) :
    monomial A * monomial B = monomial (A ∪ B) := by
  apply ext_coeff
  intro S
  simp only [coeff_mul, coeff_monomial]
  rw [Finset.sum_eq_single A]
  · rw [Finset.sum_eq_single B]
    · simp [eq_comm]
    · intro B' _ hne; simp [hne]
    · intro h; exact (h (Finset.mem_univ B)).elim
  · intro A' _ hne
    refine Finset.sum_eq_zero fun B' _ => ?_
    simp [hne]
  · intro h; exact (h (Finset.mem_univ A)).elim

/-- Every `BoolPoly m` equals the sum of its support monomials. -/
theorem eq_sum_monomial {m : ℕ} (p : BoolPoly m) :
    p = ∑ S ∈ p.supp, monomial S := by
  apply ext_coeff
  intro T
  rw [coeff_sum]
  simp only [coeff_monomial]
  by_cases hT : T ∈ p.supp
  · rw [Finset.sum_eq_single T]
    · simp [coeff, hT]
    · intro S _ hne; simp [Ne.symm hne]
    · intro h; exact (h hT).elim
  · rw [Finset.sum_eq_zero]
    · simp [coeff, hT]
    · intro S hS
      have hne : T ≠ S := fun h => hT (h ▸ hS)
      simp [hne]

/-- **Boolean-Ring Idempotence (`BoolPoly.mul_self`):**
Every polynomial `p ∈ B_m = 𝔽₂[x]/(x_j² - x_j)` satisfies `p * p = p`! -/
theorem mul_self {m : ℕ} (p : BoolPoly m) : p * p = p := by
  rw [eq_sum_monomial p]
  induction p.supp using Finset.induction_on with
  | empty => simp
  | insert A s hA ih =>
    rw [Finset.sum_insert hA]
    calc (monomial A + ∑ S ∈ s, monomial S) * (monomial A + ∑ S ∈ s, monomial S)
        = monomial A * monomial A +
          (monomial A * ∑ S ∈ s, monomial S + monomial A * ∑ S ∈ s, monomial S) +
          (∑ S ∈ s, monomial S) * (∑ S ∈ s, monomial S) := by ring
      _ = monomial (A ∪ A) + 0 + ∑ S ∈ s, monomial S := by
          rw [monomial_mul_monomial, add_self, ih]
      _ = monomial A + ∑ S ∈ s, monomial S := by simp

@[simp] theorem var_mul_self {m : ℕ} (a : Fin m) : var a * var a = var a :=
  mul_self (var a)

instance {m : ℕ} : Module (ZMod 2) (BoolPoly m) where
  one_smul p := ext_coeff fun S => by simp
  mul_smul a b p := ext_coeff fun S => by simp [mul_assoc]
  smul_zero a := ext_coeff fun S => by simp
  smul_add a p q := ext_coeff fun S => by simp [mul_add]
  add_smul a b p := ext_coeff fun S => by simp [add_mul]
  zero_smul p := ext_coeff fun S => by simp

theorem smul_eq_const_mul {m : ℕ} (c : ZMod 2) (p : BoolPoly m) :
    c • p = const c * p := by
  apply ext_coeff
  intro S
  rcases f2_eq_zero_or_one c with rfl | rfl
  · simp [const, show zero m = 0 from rfl]
  · have h10 : (1 : ZMod 2) ≠ 0 := by decide
    simp [const, h10, show one m = 1 from rfl]

/-- Evaluation of `p : BoolPoly m` at a Boolean point `x : Fin m → ZMod 2`. -/
def eval {m : ℕ} (x : Fin m → ZMod 2) (p : BoolPoly m) : ZMod 2 :=
  ∑ S ∈ p.supp, ∏ j ∈ S, x j

theorem eval_eq_univ_sum {m : ℕ} (x : Fin m → ZMod 2) (p : BoolPoly m) :
    p.eval x = ∑ S : Finset (Fin m), p.coeff S * ∏ j ∈ S, x j := by
  unfold eval
  rw [← Finset.sum_subset (Finset.subset_univ p.supp)]
  · refine Finset.sum_congr rfl fun S hS => by simp [coeff, hS]
  · intro S _ hS; simp [coeff, hS]

@[simp] theorem eval_zero {m : ℕ} (x : Fin m → ZMod 2) : (0 : BoolPoly m).eval x = 0 := by
  change (zero m).eval x = 0; simp [zero, eval]

@[simp] theorem eval_one {m : ℕ} (x : Fin m → ZMod 2) : (1 : BoolPoly m).eval x = 1 := by
  change (one m).eval x = 1; simp [one, eval]

@[simp] theorem eval_monomial {m : ℕ} (x : Fin m → ZMod 2) (S : Finset (Fin m)) :
    (monomial S).eval x = ∏ j ∈ S, x j := by
  simp [monomial, eval]

@[simp] theorem eval_var {m : ℕ} (x : Fin m → ZMod 2) (a : Fin m) :
    (var a).eval x = x a := by
  simp [var]

@[simp] theorem eval_const {m : ℕ} (x : Fin m → ZMod 2) (c : ZMod 2) :
    (const c).eval x = c := by
  rcases f2_eq_zero_or_one c with rfl | rfl
  · simp [const, zero, eval]
  · have h10 : (1 : ZMod 2) ≠ 0 := by decide
    simp [const, h10, one, eval]

@[simp] theorem eval_add {m : ℕ} (x : Fin m → ZMod 2) (p q : BoolPoly m) :
    (p + q).eval x = p.eval x + q.eval x := by
  rw [eval_eq_univ_sum, eval_eq_univ_sum, eval_eq_univ_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => by rw [coeff_add, add_mul]

private theorem prod_union_f2 {m : ℕ} (x : Fin m → ZMod 2) (A B : Finset (Fin m)) :
    (∏ j ∈ A, x j) * (∏ j ∈ B, x j) = ∏ j ∈ A ∪ B, x j := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, mul_assoc, ih, Finset.insert_union]
    by_cases hmem : a ∈ s ∪ B
    · rw [Finset.insert_eq_of_mem hmem, ← Finset.mul_prod_erase (s ∪ B) _ hmem, ← mul_assoc]
      have hsq : x a * x a = x a := by rcases f2_eq_zero_or_one (x a) with h | h <;> simp [h]
      rw [hsq]
    · rw [Finset.prod_insert hmem]

@[simp] theorem eval_mul {m : ℕ} (x : Fin m → ZMod 2) (p q : BoolPoly m) :
    (p * q).eval x = p.eval x * q.eval x := by
  rw [eval_eq_univ_sum, eval_eq_univ_sum, eval_eq_univ_sum]
  simp_rw [coeff_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  trans (∑ A : Finset (Fin m), ∑ B : Finset (Fin m),
    p.coeff A * q.coeff B * (∏ j ∈ A ∪ B, x j))
  · refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [Finset.sum_eq_single (A ∪ B)]
    · simp
    · intro S _ hne; simp [Ne.symm hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [← prod_union_f2]
    ring

@[simp] theorem eval_sum {m : ℕ} {ι : Type*} (x : Fin m → ZMod 2) (s : Finset ι)
    (f : ι → BoolPoly m) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, eval_add, ih]

/-- Multilinear degree of `p : BoolPoly m`: `max_{S ∈ p.supp} |S|` (`0` for `0` and `1`). -/
def deg {m : ℕ} (p : BoolPoly m) : ℕ :=
  p.supp.sup Finset.card

@[simp] theorem deg_zero {m : ℕ} : (0 : BoolPoly m).deg = 0 := rfl

@[simp] theorem deg_one {m : ℕ} : (1 : BoolPoly m).deg = 0 := by
  change (one m).deg = 0; simp [one, deg]

@[simp] theorem deg_monomial {m : ℕ} (S : Finset (Fin m)) : (monomial S).deg = S.card := by
  simp [monomial, deg]

@[simp] theorem deg_var {m : ℕ} (a : Fin m) : (var a).deg = 1 := by
  simp [var]

@[simp] theorem deg_const {m : ℕ} (c : ZMod 2) : (const c : BoolPoly m).deg = 0 := by
  unfold const; split_ifs <;> simp [zero, one, deg]

theorem card_le_deg {m : ℕ} {p : BoolPoly m} {S : Finset (Fin m)} (hS : S ∈ p.supp) :
    S.card ≤ p.deg :=
  Finset.le_sup (f := Finset.card) hS

theorem deg_le_iff {m : ℕ} {p : BoolPoly m} {d : ℕ} :
    p.deg ≤ d ↔ ∀ S ∈ p.supp, S.card ≤ d :=
  Finset.sup_le_iff

theorem deg_add_le {m : ℕ} (p q : BoolPoly m) : (p + q).deg ≤ max p.deg q.deg := by
  rw [deg_le_iff]
  intro S hS
  have hmem : S ∈ symmDiff p.supp q.supp := hS
  rw [Finset.mem_symmDiff] at hmem
  rcases hmem with ⟨hp, _⟩ | ⟨hq, _⟩
  · exact le_trans (card_le_deg hp) (le_max_left _ _)
  · exact le_trans (card_le_deg hq) (le_max_right _ _)

theorem deg_mul_le {m : ℕ} (p q : BoolPoly m) : (p * q).deg ≤ p.deg + q.deg := by
  rw [deg_le_iff]
  intro S hS
  have hmem := (Finset.mem_filter.mp hS).1
  rcases Finset.mem_biUnion.mp hmem with ⟨A, hA, hImg⟩
  rcases Finset.mem_image.mp hImg with ⟨B, hB, rfl⟩
  exact le_trans (Finset.card_union_le A B) (Nat.add_le_add (card_le_deg hA) (card_le_deg hB))

theorem deg_sum_le {m : ℕ} {ι : Type*} (s : Finset ι) (f : ι → BoolPoly m) (d : ℕ)
    (h : ∀ i ∈ s, (f i).deg ≤ d) : (∑ i ∈ s, f i).deg ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (deg_add_le _ _)
      (max_le (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem deg_le_m {m : ℕ} (p : BoolPoly m) : p.deg ≤ m := by
  rw [deg_le_iff]
  intro S _
  calc S.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ S
    _ = m := by simp

/-- Restriction `x_h := val` directly on `BoolPoly m`: replaces every occurrence of `h` in any
monomial by `val ∈ ZMod 2`. -/
def subst {m : ℕ} (h : Fin m) (val : ZMod 2) (p : BoolPoly m) : BoolPoly m :=
  ∑ S ∈ p.supp,
    if h ∈ S then
      if val = 0 then 0 else monomial (S.erase h)
    else monomial S

theorem eval_subst {m : ℕ} (h : Fin m) (val : ZMod 2) (p : BoolPoly m)
    (x : Fin m → ZMod 2) (hx : x h = val) :
    (p.subst h val).eval x = p.eval x := by
  unfold subst
  rw [eval_sum]
  conv_rhs => unfold eval
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hh : h ∈ S
  · simp only [hh, ↓reduceIte]
    rw [← Finset.mul_prod_erase S x hh, hx]
    rcases f2_eq_zero_or_one val with rfl | rfl
    · simp
    · have h10 : (1 : ZMod 2) ≠ 0 := by decide
      simp [h10]
  · simp [hh]

theorem deg_subst_le {m : ℕ} (h : Fin m) (val : ZMod 2) (p : BoolPoly m) :
    (p.subst h val).deg ≤ p.deg := by
  apply deg_sum_le
  intro S hS
  split_ifs with hh hv
  · simp
  · rw [deg_monomial]
    exact le_trans (Finset.card_erase_le) (card_le_deg hS)
  · rw [deg_monomial]
    exact card_le_deg hS

/-- Exact Boolean-ring lifting identity for branching on dial `h`:
`(1 + x_h) * p + (1 + x_h) * p|_{x_h = 0} = 0` and `x_h * p = x_h * p|_{x_h = 1}`! -/
theorem one_add_var_mul_subst_zero {m : ℕ} (h : Fin m) (p : BoolPoly m) :
    (1 + var h) * p.subst h 0 = (1 + var h) * p := by
  unfold subst
  rw [Finset.mul_sum]
  conv_rhs => rw [eq_sum_monomial p, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hh : h ∈ S
  · simp only [hh, ↓reduceIte, mul_zero]
    rw [add_mul, one_mul]
    have hvar : var h * monomial S = monomial S := by
      unfold var
      rw [monomial_mul_monomial, Finset.singleton_union, Finset.insert_eq_of_mem hh]
    rw [hvar, add_self]
  · simp [hh]

theorem var_mul_subst_one {m : ℕ} (h : Fin m) (p : BoolPoly m) :
    var h * p.subst h 1 = var h * p := by
  unfold subst
  rw [Finset.mul_sum]
  conv_rhs => rw [eq_sum_monomial p, Finset.mul_sum]
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hh : h ∈ S
  · simp only [hh, h10, ↓reduceIte]
    unfold var
    rw [monomial_mul_monomial, monomial_mul_monomial,
      Finset.singleton_union, Finset.singleton_union,
      Finset.insert_erase hh, Finset.insert_eq_of_mem hh]
  · simp [hh]

/-- Pointwise evaluation uniqueness over `𝔽₂`: two `BoolPoly m` with identical truth tables on
`Fin m → ZMod 2` are EQUAL in `BoolPoly m`! -/
theorem ext_eval {m : ℕ} {p q : BoolPoly m}
    (h : ∀ x : Fin m → ZMod 2, p.eval x = q.eval x) : p = q := by
  -- Prove by Möbius inversion / strong induction on `|S|` that `(p + q).coeff S = 0` for all `S`.
  suffices hzero : ∀ k : ℕ, ∀ S : Finset (Fin m), S.card = k → (p + q).coeff S = 0 by
    apply ext_coeff
    intro S
    have h0 := hzero S.card S rfl
    rw [coeff_add] at h0
    exact (f2_add_eq_zero_iff _ _).mp h0
  intro k
  induction k using Nat.strong_induction_on with
  | ind n ih =>
    intro S hScard
    let xS : Fin m → ZMod 2 := fun j => if j ∈ S then 1 else 0
    have hev0 : (p + q).eval xS = 0 := by
      rw [eval_add, h xS, f2_add_self]
    rw [eval_eq_univ_sum] at hev0
    have hprod : ∀ T : Finset (Fin m), (∏ j ∈ T, xS j) = if T ⊆ S then 1 else 0 := by
      intro T
      by_cases hTS : T ⊆ S
      · simp only [hTS, ↓reduceIte]
        exact Finset.prod_eq_one fun j hj => by simp [xS, hTS hj]
      · simp only [hTS, ↓reduceIte]
        rw [Finset.not_subset] at hTS
        obtain ⟨j₀, hj₀T, hj₀NotS⟩ := hTS
        exact Finset.prod_eq_zero hj₀T (by simp [xS, hj₀NotS])
    simp_rw [hprod] at hev0
    have hsingle : (∑ T : Finset (Fin m), (p + q).coeff T * (if T ⊆ S then 1 else 0)) =
        (p + q).coeff S := by
      rw [Finset.sum_eq_single S]
      · simp
      · intro T _ hne
        by_cases hTS : T ⊆ S
        · have hlt : T.card < n := by
            rw [← hScard]
            exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hTS, hne⟩)
          rw [ih T.card hlt T rfl, zero_mul]
        · simp [hTS]
      · intro hnot; exact (hnot (Finset.mem_univ S)).elim
    rw [hsingle] at hev0
    exact hev0

/-- Canonical lift of `p : BoolPoly m` into `MvPolynomial (Fin m) (ZMod 2)` (same support,
square-free exponents `0/1`). -/
noncomputable def toMvPoly {m : ℕ} (p : BoolPoly m) : MvPolynomial (Fin m) (ZMod 2) :=
  ∑ S ∈ p.supp, ∏ j ∈ S, MvPolynomial.X j

theorem toMvPoly_eval {m : ℕ} (p : BoolPoly m) (x : Fin m → ZMod 2) :
    MvPolynomial.eval x p.toMvPoly = p.eval x := by
  unfold toMvPoly eval
  simp only [map_sum, map_prod, MvPolynomial.eval_X]

theorem toMvPoly_totalDegree_le {m : ℕ} (p : BoolPoly m) :
    p.toMvPoly.totalDegree ≤ p.deg := by
  unfold toMvPoly
  have hsum : ∀ (s : Finset (Finset (Fin m))),
      (∀ S ∈ s, S.card ≤ p.deg) →
      (∑ S ∈ s, ∏ j ∈ S, (MvPolynomial.X j : MvPolynomial (Fin m) (ZMod 2))).totalDegree ≤ p.deg := by
    intro s hs
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert A s hA ih =>
      rw [Finset.sum_insert hA]
      refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ (ih fun S hS => hs S (Finset.mem_insert_of_mem hS)))
      have hprod : ∀ T : Finset (Fin m),
          (∏ j ∈ T, (MvPolynomial.X j : MvPolynomial (Fin m) (ZMod 2))).totalDegree ≤ T.card := by
        intro T
        induction T using Finset.induction_on with
        | empty => simp
        | insert a t ha iht =>
          rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
          calc (MvPolynomial.X a * ∏ j ∈ t, (MvPolynomial.X j : MvPolynomial (Fin m) (ZMod 2))).totalDegree
              ≤ (MvPolynomial.X a : MvPolynomial (Fin m) (ZMod 2)).totalDegree +
                  (∏ j ∈ t, (MvPolynomial.X j : MvPolynomial (Fin m) (ZMod 2))).totalDegree :=
                MvPolynomial.totalDegree_mul _ _
            _ ≤ 1 + t.card := by
                have hX : (MvPolynomial.X a : MvPolynomial (Fin m) (ZMod 2)).totalDegree ≤ 1 := by
                  rw [MvPolynomial.totalDegree_X]
                omega
            _ = t.card + 1 := Nat.add_comm _ _
      exact le_trans (hprod A) (hs A (Finset.mem_insert_self A s))
  exact hsum p.supp fun S hS => card_le_deg hS

end BoolPoly

/-! ### 1A. Embedding `QuadPrinter m N` into `BoolPoly m` and General `SyzygyDegDCert D G y` -/

/-- Convert pin `i` of `G : QuadPrinter m N` into its exact canonical `BoolPoly m` representation. -/
def quadToBoolPoly {m N : ℕ} (G : QuadPrinter m N) (i : Fin N) : BoolPoly m :=
  BoolPoly.const (G.constBit i) +
    (∑ a : Fin m, G.lin i a • BoolPoly.var a) +
    (∑ p ∈ upperPairs m, G.quad i p.1 p.2 • BoolPoly.monomial {p.1, p.2})

/-- Shifted pin polynomial `g_i(x) + y_i ∈ BoolPoly m` for `(G, y)`. -/
def pinPoly {m N : ℕ} (G : QuadPrinter m N) (y : Fin N → ZMod 2) (i : Fin N) : BoolPoly m :=
  quadToBoolPoly G i + BoolPoly.const (y i)

theorem eval_quadToBoolPoly {m N : ℕ} (G : QuadPrinter m N) (i : Fin N) (x : Fin m → ZMod 2) :
    (quadToBoolPoly G i).eval x = G.eval x i := by
  unfold quadToBoolPoly QuadPrinter.eval
  simp only [BoolPoly.eval_add, BoolPoly.eval_const, BoolPoly.eval_sum, BoolPoly.smul_eq_const_mul,
    BoolPoly.eval_mul, BoolPoly.eval_var, BoolPoly.eval_monomial]
  congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  have hne : p.1 ≠ p.2 := ne_of_lt ((mem_upperPairs p).mp hp)
  rw [Finset.prod_pair hne, mul_assoc]

theorem eval_pinPoly {m N : ℕ} (G : QuadPrinter m N) (y : Fin N → ZMod 2) (i : Fin N)
    (x : Fin m → ZMod 2) :
    (pinPoly G y i).eval x = G.eval x i + y i := by
  rw [pinPoly, BoolPoly.eval_add, eval_quadToBoolPoly, BoolPoly.eval_const]

theorem deg_quadToBoolPoly_le_two {m N : ℕ} (G : QuadPrinter m N) (i : Fin N) :
    (quadToBoolPoly G i).deg ≤ 2 := by
  unfold quadToBoolPoly
  refine le_trans (BoolPoly.deg_add_le _ _) (max_le ?_ ?_)
  · refine le_trans (BoolPoly.deg_add_le _ _) (max_le (by simp) ?_)
    refine BoolPoly.deg_sum_le _ _ 2 fun a _ => ?_
    rw [BoolPoly.smul_eq_const_mul]
    exact le_trans (BoolPoly.deg_mul_le _ _) (by simp)
  · refine BoolPoly.deg_sum_le _ _ 2 fun p _ => ?_
    rw [BoolPoly.smul_eq_const_mul]
    refine le_trans (BoolPoly.deg_mul_le _ _) ?_
    simp only [BoolPoly.deg_const, zero_add, BoolPoly.deg_monomial]
    exact Finset.card_le_two

theorem deg_pinPoly_le_two {m N : ℕ} (G : QuadPrinter m N) (y : Fin N → ZMod 2) (i : Fin N) :
    (pinPoly G y i).deg ≤ 2 := by
  unfold pinPoly
  exact le_trans (BoolPoly.deg_add_le _ _) (max_le (deg_quadToBoolPoly_le_two G i) (by simp))

theorem pinPoly_subst {m N : ℕ} (G : QuadPrinter m N) (y : Fin N → ZMod 2)
    (h : Fin m) (val : ZMod 2) (i : Fin N) :
    (pinPoly G y i).subst h val = pinPoly (G.subst h val) y i := by
  apply BoolPoly.ext_eval
  intro x
  let x' : Fin m → ZMod 2 := Function.update x h val
  have hxh : x' h = val := by simp [x']
  have h1 : ((pinPoly G y i).subst h val).eval x = ((pinPoly G y i).subst h val).eval x' := by
    unfold BoolPoly.subst
    rw [BoolPoly.eval_sum, BoolPoly.eval_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    split_ifs with hh hv
    · rfl
    · rw [BoolPoly.eval_monomial, BoolPoly.eval_monomial]
      refine Finset.prod_congr rfl fun j hj => ?_
      have hne : j ≠ h := (Finset.mem_erase.mp hj).1
      simp [x', Function.update_of_ne hne]
    · rw [BoolPoly.eval_monomial, BoolPoly.eval_monomial]
      refine Finset.prod_congr rfl fun j hj => ?_
      have hne : j ≠ h := fun heq => hh (heq ▸ hj)
      simp [x', Function.update_of_ne hne]
  have h2 : (pinPoly (G.subst h val) y i).eval x = (pinPoly (G.subst h val) y i).eval x' := by
    rw [eval_pinPoly, eval_pinPoly]
    have hElim := G.subst_eliminates_var h val
    congr 1
    unfold QuadPrinter.eval
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases hah : a = h
      · subst hah; simp [hElim.1 i]
      · simp [x', Function.update_of_ne hah]
    · refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : p.1 = h ∨ p.2 = h
      · simp [hElim.2 i p.1 p.2 hp]
      · push Not at hp
        simp [x', Function.update_of_ne hp.1, Function.update_of_ne hp.2]
  rw [h1, h2, BoolPoly.eval_subst h val (pinPoly G y i) x' hxh, eval_pinPoly, eval_pinPoly,
    QuadPrinter.eval_subst G h val x' hxh]

/-- **General Degree-`D` Boolean-Ring Macaulay Syzygy Certificate (`SyzygyDegDCert D G y`):**
Exhibits canonical Boolean-ring multipliers `q : Fin N → BoolPoly m` with `∀ i, (q i).deg + 2 ≤ D`
certifying the exact ideal refutation `∑ i, q i * (g_i + y_i) = 1` in `𝔽₂[x]/(x_j² - x_j)`. -/
structure SyzygyDegDCert (D : ℕ) {m N : ℕ} (G : QuadPrinter m N) (y : Fin N → ZMod 2) where
  q : Fin N → BoolPoly m
  hDeg : ∀ i : Fin N, (q i).deg + 2 ≤ D
  hSum : ∑ i : Fin N, q i * pinPoly G y i = 1

/-- Active pin support `{i : Fin N | q i ≠ 0}` of a `SyzygyDegDCert`. -/
def SyzygyDegDCert.activePins {D m N : ℕ} {G : QuadPrinter m N} {y : Fin N → ZMod 2}
    (cert : SyzygyDegDCert D G y) : Finset (Fin N) :=
  Finset.univ.filter fun i => cert.q i ≠ 0

/-- **Soundness of Degree-`D` Syzygy Certificates (`syzygyDegDCert_sound`):**
Every `SyzygyDegDCert D G y` unconditionally certifies `G.Avoids y` across all `2 ^ m` dials. -/
theorem syzygyDegDCert_sound {D m N : ℕ} {G : QuadPrinter m N} {y : Fin N → ZMod 2}
    (cert : SyzygyDegDCert D G y) : G.Avoids y := by
  intro x hx
  have h1 := congrArg (BoolPoly.eval x) cert.hSum
  rw [BoolPoly.eval_sum, BoolPoly.eval_one] at h1
  have h0 : (∑ i : Fin N, (cert.q i * pinPoly G y i).eval x) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [BoolPoly.eval_mul, eval_pinPoly, congrFun hx i, f2_add_self, mul_zero]
  rw [h0] at h1
  exact absurd h1 (by decide)

/-- Monotonicity in degree: `D₁ ≤ D₂` lifts any `SyzygyDegDCert D₁` to `SyzygyDegDCert D₂`. -/
def SyzygyDegDCert.mono {D₁ D₂ m N : ℕ} {G : QuadPrinter m N} {y : Fin N → ZMod 2}
    (hD : D₁ ≤ D₂) (cert : SyzygyDegDCert D₁ G y) : SyzygyDegDCert D₂ G y where
  q := cert.q
  hDeg i := le_trans (cert.hDeg i) hD
  hSum := cert.hSum

/-! ### 1B. Exact Equivalences with `BeamNullCert` (`D = 2`) and `SyzygyDeg3Cert` (`D = 3`) -/

/-- Exact embedding `BeamNullCert G y → SyzygyDegDCert 2 G y`. -/
def beamNullToSyzygyDeg2 {m N : ℕ} {G : QuadPrinter m N} {y : Fin N → ZMod 2}
    (cert : BeamNullCert G y) : SyzygyDegDCert 2 G y where
  q i := BoolPoly.const (cert.v i)
  hDeg i := by simp
  hSum := by
    apply BoolPoly.ext_eval
    intro x
    rw [BoolPoly.eval_sum, BoolPoly.eval_one]
    have hL : (∑ i : Fin N, (BoolPoly.const (cert.v i) * pinPoly G y i).eval x) =
        ∑ i : Fin N, cert.v i * (G.eval x i + y i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [BoolPoly.eval_mul, BoolPoly.eval_const, eval_pinPoly]
    rw [hL]
    calc (∑ i : Fin N, cert.v i * (G.eval x i + y i))
        = (∑ i : Fin N, cert.v i * G.eval x i) + (∑ i : Fin N, cert.v i * y i) := by
          simp only [mul_add, Finset.sum_add_distrib]
      _ = (∑ i : Fin N, cert.v i * G.constBit i) +
          (∑ a : Fin m, (∑ i : Fin N, cert.v i * G.lin i a) * x a) +
          (∑ p ∈ upperPairs m, (∑ i : Fin N, cert.v i * G.quad i p.1 p.2) * x p.1 * x p.2) +
          (∑ i : Fin N, cert.v i * y i) := by rw [beam_linear_comb_eval]
      _ = (∑ i : Fin N, cert.v i * G.constBit i) + 0 + 0 + (∑ i : Fin N, cert.v i * y i) := by
          have hl : (∑ a : Fin m, (∑ i : Fin N, cert.v i * G.lin i a) * x a) = 0 :=
            Finset.sum_eq_zero fun a _ => by rw [cert.hLin a, zero_mul]
          have hq : (∑ p ∈ upperPairs m, (∑ i : Fin N, cert.v i * G.quad i p.1 p.2) * x p.1 * x p.2) = 0 :=
            Finset.sum_eq_zero fun p hp => by rw [cert.hQuad p.1 p.2 ((mem_upperPairs p).mp hp), zero_mul, zero_mul]
          rw [hl, hq]
      _ = ∑ i : Fin N, cert.v i * (G.constBit i + y i) := by
          simp only [add_zero, mul_add, Finset.sum_add_distrib]
      _ = 1 := cert.hMismatch

private theorem boolPoly_eq_const_of_deg_zero {m : ℕ} (p : BoolPoly m) (hd : p.deg = 0) :
    p = BoolPoly.const (p.coeff ∅) := by
  apply BoolPoly.ext_coeff
  intro S
  rw [BoolPoly.coeff_const]
  by_cases hS : S = ∅
  · simp [hS]
  · simp only [hS, ↓reduceIte]
    rw [BoolPoly.coeff_eq_zero_iff]
    intro hmem
    have hcard : S.card ≤ 0 := hd ▸ BoolPoly.card_le_deg hmem
    exact hS (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard))

theorem coeff_pinPoly_empty {m N : ℕ} (G : QuadPrinter m N) (y : Fin N → ZMod 2) (i : Fin N) :
    (pinPoly G y i).coeff ∅ = G.constBit i + y i := by
  unfold pinPoly quadToBoolPoly
  simp only [BoolPoly.coeff_add, BoolPoly.coeff_const, ↓reduceIte, BoolPoly.coeff_sum, BoolPoly.coeff_smul]
  have h1 : (∑ a : Fin m, G.lin i a * (BoolPoly.var a).coeff ∅) = 0 :=
    Finset.sum_eq_zero fun a _ => by simp [BoolPoly.var]
  have h2 : (∑ p ∈ upperPairs m, G.quad i p.1 p.2 * (BoolPoly.monomial {p.1, p.2}).coeff ∅) = 0 :=
    Finset.sum_eq_zero fun p _ => by
      have hne : (∅ : Finset (Fin m)) ≠ {p.1, p.2} := (Finset.insert_ne_empty p.1 {p.2}).symm
      simp [hne]
  rw [h1, h2]; ring

theorem coeff_pinPoly_singleton {m N : ℕ} (G : QuadPrinter m N) (y : Fin N → ZMod 2)
    (i : Fin N) (a : Fin m) :
    (pinPoly G y i).coeff {a} = G.lin i a := by
  unfold pinPoly quadToBoolPoly
  have hne : ({a} : Finset (Fin m)) ≠ ∅ := by simp
  simp only [BoolPoly.coeff_add, BoolPoly.coeff_const, hne, ↓reduceIte, add_zero, zero_add,
    BoolPoly.coeff_sum, BoolPoly.coeff_smul]
  have hq : (∑ p ∈ upperPairs m, G.quad i p.1 p.2 * (BoolPoly.monomial {p.1, p.2}).coeff {a}) = 0 := by
    refine Finset.sum_eq_zero fun p hp => ?_
    have hne_p : p.1 ≠ p.2 := ne_of_lt ((mem_upperPairs p).mp hp)
    have hne_set : ({a} : Finset (Fin m)) ≠ {p.1, p.2} := by
      intro hEq; have hc := congrArg Finset.card hEq
      rw [Finset.card_singleton, Finset.card_pair hne_p] at hc; omega
    simp [hne_set]
  rw [hq, add_zero, Finset.sum_eq_single a]
  · simp [BoolPoly.var]
  · intro u _ hne_u
    have hne_set : ({a} : Finset (Fin m)) ≠ {u} := fun h => hne_u (Finset.singleton_injective h).symm
    simp [BoolPoly.var, hne_set]
  · intro hnot; exact (hnot (Finset.mem_univ a)).elim

theorem coeff_pinPoly_pair {m N : ℕ} (G : QuadPrinter m N) (y : Fin N → ZMod 2)
    (i : Fin N) {a b : Fin m} (hab : a < b) :
    (pinPoly G y i).coeff {a, b} = G.quad i a b := by
  unfold pinPoly quadToBoolPoly
  have hne : a ≠ b := ne_of_lt hab
  have hne_emp : ({a, b} : Finset (Fin m)) ≠ ∅ := by simp
  simp only [BoolPoly.coeff_add, BoolPoly.coeff_const, hne_emp, ↓reduceIte, add_zero, zero_add,
    BoolPoly.coeff_sum, BoolPoly.coeff_smul]
  have hl : (∑ u : Fin m, G.lin i u * (BoolPoly.var u).coeff {a, b}) = 0 := by
    refine Finset.sum_eq_zero fun u _ => ?_
    have hne_set : ({a, b} : Finset (Fin m)) ≠ {u} := by
      intro hEq; have hc := congrArg Finset.card hEq
      rw [Finset.card_pair hne, Finset.card_singleton] at hc; omega
    simp [BoolPoly.var, hne_set]
  rw [hl, zero_add, Finset.sum_eq_single (a, b)]
  · simp
  · intro p hp hne_p
    have hlt := (mem_upperPairs p).mp hp
    have hne_set : ({a, b} : Finset (Fin m)) ≠ {p.1, p.2} := by
      intro hEq
      have h1 : a ∈ ({p.1, p.2} : Finset (Fin m)) := hEq ▸ (by simp)
      have h2 : b ∈ ({p.1, p.2} : Finset (Fin m)) := hEq ▸ (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact hne rfl
      · exact hne_p rfl
      · exact lt_asymm hab hlt
      · exact hne rfl
    simp [hne_set]
  · intro hnot; exact (hnot ((mem_upperPairs _).mpr hab)).elim

theorem coeff_pinPoly_of_card_gt_two {m N : ℕ} (G : QuadPrinter m N) (y : Fin N → ZMod 2)
    (i : Fin N) {S : Finset (Fin m)} (hS : 2 < S.card) :
    (pinPoly G y i).coeff S = 0 := by
  rw [BoolPoly.coeff_eq_zero_iff]
  intro hmem
  have hle := le_trans (BoolPoly.card_le_deg hmem) (deg_pinPoly_le_two G y i)
  omega

/-- Exact converse `SyzygyDegDCert 2 G y → BeamNullCert G y`: `SyzygyDegDCert 2` and `BeamNullCert`
are 100% equivalent! -/
def syzygyDeg2ToBeamNull {m N : ℕ} {G : QuadPrinter m N} {y : Fin N → ZMod 2}
    (cert : SyzygyDegDCert 2 G y) : BeamNullCert G y where
  v i := (cert.q i).coeff ∅
  hQuad a b hab := by
    have hq_const : ∀ i : Fin N, cert.q i = BoolPoly.const ((cert.q i).coeff ∅) := fun i =>
      boolPoly_eq_const_of_deg_zero (cert.q i) (by have := cert.hDeg i; omega)
    have hpoly : (∑ i : Fin N, BoolPoly.const ((cert.q i).coeff ∅) * pinPoly G y i) = 1 := by
      simpa [← hq_const] using cert.hSum
    have hcoeff := congrArg (fun p : BoolPoly m => p.coeff {a, b}) hpoly
    have hne_emp : ({a, b} : Finset (Fin m)) ≠ ∅ := by simp
    rw [BoolPoly.coeff_one, BoolPoly.coeff_sum] at hcoeff
    simp only [hne_emp, ↓reduceIte] at hcoeff
    have hterm : ∀ i : Fin N,
        (BoolPoly.const ((cert.q i).coeff ∅) * pinPoly G y i).coeff {a, b} =
          (cert.q i).coeff ∅ * G.quad i a b := fun i => by
      rw [← BoolPoly.smul_eq_const_mul, BoolPoly.coeff_smul, coeff_pinPoly_pair G y i hab]
    simp_rw [hterm] at hcoeff
    exact hcoeff
  hLin a := by
    have hq_const : ∀ i : Fin N, cert.q i = BoolPoly.const ((cert.q i).coeff ∅) := fun i =>
      boolPoly_eq_const_of_deg_zero (cert.q i) (by have := cert.hDeg i; omega)
    have hpoly : (∑ i : Fin N, BoolPoly.const ((cert.q i).coeff ∅) * pinPoly G y i) = 1 := by
      simpa [← hq_const] using cert.hSum
    have hcoeff := congrArg (fun p : BoolPoly m => p.coeff {a}) hpoly
    have hne_emp : ({a} : Finset (Fin m)) ≠ ∅ := by simp
    rw [BoolPoly.coeff_one, BoolPoly.coeff_sum] at hcoeff
    simp only [hne_emp, ↓reduceIte] at hcoeff
    have hterm : ∀ i : Fin N,
        (BoolPoly.const ((cert.q i).coeff ∅) * pinPoly G y i).coeff {a} =
          (cert.q i).coeff ∅ * G.lin i a := fun i => by
      rw [← BoolPoly.smul_eq_const_mul, BoolPoly.coeff_smul, coeff_pinPoly_singleton G y i a]
    simp_rw [hterm] at hcoeff
    exact hcoeff
  hMismatch := by
    have hq_const : ∀ i : Fin N, cert.q i = BoolPoly.const ((cert.q i).coeff ∅) := fun i =>
      boolPoly_eq_const_of_deg_zero (cert.q i) (by have := cert.hDeg i; omega)
    have hpoly : (∑ i : Fin N, BoolPoly.const ((cert.q i).coeff ∅) * pinPoly G y i) = 1 := by
      simpa [← hq_const] using cert.hSum
    have hcoeff := congrArg (fun p : BoolPoly m => p.coeff ∅) hpoly
    rw [BoolPoly.coeff_one, BoolPoly.coeff_sum] at hcoeff
    simp only [↓reduceIte] at hcoeff
    have hterm : ∀ i : Fin N,
        (BoolPoly.const ((cert.q i).coeff ∅) * pinPoly G y i).coeff ∅ =
          (cert.q i).coeff ∅ * (G.constBit i + y i) := fun i => by
      rw [← BoolPoly.smul_eq_const_mul, BoolPoly.coeff_smul, coeff_pinPoly_empty G y i]
    simp_rw [hterm] at hcoeff
    exact hcoeff

private theorem boolPoly_eq_deg1 {m : ℕ} (p : BoolPoly m) (hd : p.deg ≤ 1) :
    p = BoolPoly.const (p.coeff ∅) + ∑ k : Fin m, p.coeff {k} • BoolPoly.var k := by
  apply BoolPoly.ext_coeff
  intro S
  rw [BoolPoly.coeff_add, BoolPoly.coeff_const, BoolPoly.coeff_sum]
  by_cases h0 : S = ∅
  · subst h0
    simp [BoolPoly.var]
  · simp only [h0, ↓reduceIte, zero_add]
    by_cases h1 : S.card = 1
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
      rw [Finset.sum_eq_single a]
      · simp [BoolPoly.var]
      · intro k _ hne
        have hns : ({a} : Finset (Fin m)) ≠ {k} := fun h => hne (Finset.singleton_injective h).symm
        simp [BoolPoly.var, hns]
      · intro h; exact (h (Finset.mem_univ a)).elim
    · have hgt : 1 < S.card := by
        have hpos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
        omega
      have hp0 : p.coeff S = 0 := by
        rw [BoolPoly.coeff_eq_zero_iff]
        intro hmem
        have := le_trans (BoolPoly.card_le_deg hmem) hd
        omega
      rw [hp0]
      symm
      refine Finset.sum_eq_zero fun k _ => ?_
      have hns : S ≠ {k} := fun h => by subst h; simp at hgt
      simp [BoolPoly.var, hns]

/-- Exact single-pin coefficient identities for `(const μ + ∑ k, M k • var k) * pinPoly G y i`. -/
private theorem coeff_linMul_pinPoly {m N : ℕ} (G : QuadPrinter m N) (y : Fin N → ZMod 2)
    (i : Fin N) (μ : ZMod 2) (M : Fin m → ZMod 2) :
    let q : BoolPoly m := BoolPoly.const μ + ∑ k : Fin m, M k • BoolPoly.var k
    ((q * pinPoly G y i).coeff ∅ = μ * (G.constBit i + y i)) ∧
    (∀ a : Fin m, (q * pinPoly G y i).coeff {a} =
      μ * G.lin i a + M a * (G.constBit i + y i + G.lin i a)) ∧
    (∀ a b : Fin m, a < b → (q * pinPoly G y i).coeff {a, b} =
      (μ + M a + M b) * G.quad i a b + M a * G.lin i b + M b * G.lin i a) ∧
    (∀ a b c : Fin m, a < b → b < c → (q * pinPoly G y i).coeff {a, b, c} =
      M a * G.quad i b c + M b * G.quad i a c + M c * G.quad i a b) := by
  intro q
  have hq0 : q.coeff ∅ = μ := by
    dsimp [q]
    rw [BoolPoly.coeff_add, BoolPoly.coeff_const, BoolPoly.coeff_sum]
    simp [BoolPoly.var]
  have hq1 : ∀ k : Fin m, q.coeff {k} = M k := by
    intro k
    dsimp [q]
    rw [BoolPoly.coeff_add, BoolPoly.coeff_const, BoolPoly.coeff_sum]
    have hne : ({k} : Finset (Fin m)) ≠ ∅ := by simp
    simp only [hne, ↓reduceIte, zero_add]
    rw [Finset.sum_eq_single k]
    · simp [BoolPoly.var]
    · intro j _ hne_j
      have hns : ({k} : Finset (Fin m)) ≠ {j} := fun h => hne_j (Finset.singleton_injective h).symm
      simp [BoolPoly.var, hns]
    · intro h; exact (h (Finset.mem_univ k)).elim
  have hq_hi : ∀ A : Finset (Fin m), A ≠ ∅ → (∀ k : Fin m, A ≠ {k}) → q.coeff A = 0 := by
    intro A hA0 hA1
    dsimp [q]
    rw [BoolPoly.coeff_add, BoolPoly.coeff_const, BoolPoly.coeff_sum]
    simp only [hA0, ↓reduceIte, zero_add]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp [BoolPoly.var, hA1 k]
  have hmul_expand : ∀ S : Finset (Fin m),
      (q * pinPoly G y i).coeff S =
        μ * (pinPoly G y i).coeff S +
        ∑ k : Fin m, M k * (∑ B : Finset (Fin m), if insert k B = S then (pinPoly G y i).coeff B else 0) := by
    intro S
    rw [BoolPoly.coeff_mul]
    have hsplit : (∑ A : Finset (Fin m), ∑ B : Finset (Fin m),
        if A ∪ B = S then q.coeff A * (pinPoly G y i).coeff B else 0) =
        (∑ B : Finset (Fin m), if (∅ : Finset (Fin m)) ∪ B = S then q.coeff ∅ * (pinPoly G y i).coeff B else 0) +
        (∑ k : Fin m, ∑ B : Finset (Fin m), if insert k B = S then q.coeff {k} * (pinPoly G y i).coeff B else 0) := by
      let T : Finset (Finset (Fin m)) := insert ∅ (Finset.univ.image fun k : Fin m => ({k} : Finset (Fin m)))
      rw [← Finset.sum_subset (Finset.subset_univ T)]
      · have hnot : (∅ : Finset (Fin m)) ∉ Finset.univ.image fun k : Fin m => ({k} : Finset (Fin m)) := by
          simp
        rw [Finset.sum_insert hnot]
        congr 1
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun B _ => ?_
          rw [Finset.singleton_union]
        · intro k₁ _ k₂ _ hEq; exact Finset.singleton_injective hEq
      · intro A _ hA
        have hA0 : A ≠ ∅ := fun h => hA (by simp [T, h])
        have hA1 : ∀ k : Fin m, A ≠ {k} := fun k hk => hA (by simp [T, hk])
        have hz : q.coeff A = 0 := hq_hi A hA0 hA1
        refine Finset.sum_eq_zero fun B _ => by simp [hz]
    rw [hsplit, hq0]
    congr 1
    · simp only [Finset.empty_union]
      rw [Finset.sum_eq_single S]
      · simp
      · intro B _ hne; simp [hne]
      · intro h; exact (h (Finset.mem_univ S)).elim
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [hq1 k, Finset.mul_sum]
      refine Finset.sum_congr rfl fun B _ => by split_ifs <;> simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hmul_expand, coeff_pinPoly_empty]
    simp
  · intro a
    rw [hmul_expand, coeff_pinPoly_singleton]
    have hsum : (∑ k : Fin m, M k * (∑ B : Finset (Fin m), if insert k B = {a} then (pinPoly G y i).coeff B else 0)) =
        M a * (G.constBit i + y i + G.lin i a) := by
      rw [Finset.sum_eq_single a]
      · congr 1
        let T : Finset (Finset (Fin m)) := {∅, {a}}
        rw [← Finset.sum_subset (Finset.subset_univ T)]
        · have hne : (∅ : Finset (Fin m)) ≠ {a} := by simp
          rw [Finset.sum_pair hne]
          simp [coeff_pinPoly_empty, coeff_pinPoly_singleton]
        · intro B _ hB
          have hne : insert a B ≠ {a} := by
            intro hEq
            have hsub : B ⊆ {a} := fun x hx => hEq ▸ Finset.mem_insert_of_mem hx
            rcases Finset.subset_singleton_iff.mp hsub with rfl | rfl
            · exact hB (by simp [T])
            · exact hB (by simp [T])
          simp [hne]
      · intro k _ hka
        have hzero : (∑ B : Finset (Fin m), if insert k B = {a} then (pinPoly G y i).coeff B else 0) = 0 := by
          refine Finset.sum_eq_zero fun B _ => ?_
          have hne : insert k B ≠ {a} := fun hEq =>
            hka (Finset.mem_singleton.mp (hEq ▸ Finset.mem_insert_self k B))
          simp [hne]
        rw [hzero, mul_zero]
      · intro h; exact (h (Finset.mem_univ a)).elim
    rw [hsum]
  · intro a b hab
    have hne : a ≠ b := ne_of_lt hab
    rw [hmul_expand, coeff_pinPoly_pair G y i hab]
    have hsum : (∑ k : Fin m, M k * (∑ B : Finset (Fin m), if insert k B = {a, b} then (pinPoly G y i).coeff B else 0)) =
        M a * (G.lin i b + G.quad i a b) + M b * (G.lin i a + G.quad i a b) := by
      let K : Finset (Fin m) := {a, b}
      rw [← Finset.sum_subset (Finset.subset_univ K)]
      · rw [Finset.sum_pair hne]
        have hA : (∑ B : Finset (Fin m), if insert a B = {a, b} then (pinPoly G y i).coeff B else 0) =
            G.lin i b + G.quad i a b := by
          let T : Finset (Finset (Fin m)) := {{b}, {a, b}}
          rw [← Finset.sum_subset (Finset.subset_univ T)]
          · have hneT : ({b} : Finset (Fin m)) ≠ {a, b} := by
              intro hEq; have hc := congrArg Finset.card hEq
              rw [Finset.card_singleton, Finset.card_pair hne] at hc; omega
            rw [Finset.sum_pair hneT]
            simp [coeff_pinPoly_singleton, coeff_pinPoly_pair G y i hab]
          · intro B _ hB
            have hneB : insert a B ≠ {a, b} := by
              intro hEq
              have hb : b ∈ B := by
                have hmem : b ∈ insert a B := hEq.symm ▸ (by simp)
                simp [hne.symm] at hmem; exact hmem
              have hsub : B ⊆ {a, b} := fun x hx => hEq ▸ Finset.mem_insert_of_mem hx
              by_cases ha : a ∈ B
              · have hEqB : B = {a, b} := by
                  ext x; constructor
                  · exact fun hx => hsub hx
                  · intro hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                    rcases hx with rfl | rfl <;> assumption
                exact hB (by simp [T, hEqB])
              · have hEqB : B = {b} := by
                  ext x; constructor
                  · intro hx
                    have hxm := hsub hx
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hxm ⊢
                    rcases hxm with rfl | rfl
                    · exact (ha hx).elim
                    · rfl
                  · intro hx; rw [Finset.mem_singleton.mp hx]; exact hb
                exact hB (by simp [T, hEqB])
            simp [hneB]
        have hB : (∑ B : Finset (Fin m), if insert b B = {a, b} then (pinPoly G y i).coeff B else 0) =
            G.lin i a + G.quad i a b := by
          let T : Finset (Finset (Fin m)) := {{a}, {a, b}}
          rw [← Finset.sum_subset (Finset.subset_univ T)]
          · have hneT : ({a} : Finset (Fin m)) ≠ {a, b} := by
              intro hEq; have hc := congrArg Finset.card hEq
              rw [Finset.card_singleton, Finset.card_pair hne] at hc; omega
            rw [Finset.sum_pair hneT]
            have h1 : insert b ({a} : Finset (Fin m)) = {a, b} := by ext x; simp [or_comm]
            have h2 : insert b ({a, b} : Finset (Fin m)) = {a, b} := by ext x; simp
            simp [h1, h2, coeff_pinPoly_singleton, coeff_pinPoly_pair G y i hab]
          · intro B _ hB
            have hneB : insert b B ≠ {a, b} := by
              intro hEq
              have ha : a ∈ B := by
                have hmem : a ∈ insert b B := hEq.symm ▸ (by simp)
                simp [hne] at hmem; exact hmem
              have hsub : B ⊆ {a, b} := fun x hx => hEq ▸ Finset.mem_insert_of_mem hx
              by_cases hb : b ∈ B
              · have hEqB : B = {a, b} := by
                  ext x; constructor
                  · exact fun hx => hsub hx
                  · intro hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                    rcases hx with rfl | rfl <;> assumption
                exact hB (by simp [T, hEqB])
              · have hEqB : B = {a} := by
                  ext x; constructor
                  · intro hx
                    have hxm := hsub hx
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hxm ⊢
                    rcases hxm with rfl | rfl
                    · rfl
                    · exact (hb hx).elim
                  · intro hx; rw [Finset.mem_singleton.mp hx]; exact ha
                exact hB (by simp [T, hEqB])
            simp [hneB]
        rw [hA, hB]
      · intro k _ hk
        have hzero : (∑ B : Finset (Fin m), if insert k B = {a, b} then (pinPoly G y i).coeff B else 0) = 0 := by
          refine Finset.sum_eq_zero fun B _ => ?_
          have hneB : insert k B ≠ {a, b} := fun hEq =>
            hk (show k ∈ ({a, b} : Finset (Fin m)) from hEq ▸ Finset.mem_insert_self k B)
          simp [hneB]
        rw [hzero, mul_zero]
    rw [hsum]; ring
  · intro a b c hab hbc
    have hac : a < c := hab.trans hbc
    have hab_ne : a ≠ b := ne_of_lt hab
    have hac_ne : a ≠ c := ne_of_lt hac
    have hbc_ne : b ≠ c := ne_of_lt hbc
    have hcard3 : ({a, b, c} : Finset (Fin m)).card = 3 := by
      have ha_not : a ∉ ({b, c} : Finset (Fin m)) := by simp [hab_ne, hac_ne]
      rw [Finset.card_insert_of_notMem ha_not, Finset.card_pair hbc_ne]
    rw [hmul_expand, coeff_pinPoly_of_card_gt_two G y i (by omega), mul_zero, zero_add]
    have hpairSum : ∀ (u v w : Fin m), u ≠ v → u ≠ w → v < w →
        (∑ B : Finset (Fin m), if insert u B = {u, v, w} then (pinPoly G y i).coeff B else 0) =
          G.quad i v w := by
      intro u v w huv huw hvw
      have hcard_uvw : ({u, v, w} : Finset (Fin m)).card = 3 := by
        have hnot : u ∉ ({v, w} : Finset (Fin m)) := by simp [huv, huw]
        rw [Finset.card_insert_of_notMem hnot, Finset.card_pair (ne_of_lt hvw)]
      rw [Finset.sum_eq_single ({v, w} : Finset (Fin m))]
      · simp [coeff_pinPoly_pair G y i hvw]
      · intro B _ hneB
        by_cases hEq : insert u B = {u, v, w}
        · have hvB : v ∈ B := by
            have hm : v ∈ insert u B := hEq.symm ▸ (by simp)
            simp [huv.symm] at hm; exact hm
          have hwB : w ∈ B := by
            have hm : w ∈ insert u B := hEq.symm ▸ (by simp)
            simp [huw.symm] at hm; exact hm
          have hsub : B ⊆ {u, v, w} := fun x hx => hEq ▸ Finset.mem_insert_of_mem hx
          have huB : u ∈ B := by
            by_contra hnotu
            apply hneB
            ext x; constructor
            · intro hx
              have hm := hsub hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
              rcases hm with rfl | rfl | rfl
              · exact (hnotu hx).elim
              · exact Or.inl rfl
              · exact Or.inr rfl
            · intro hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption
          have hBeq : B = {u, v, w} := by
            ext x; constructor
            · exact fun hx => hsub hx
            · intro hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl <;> assumption
          simp only [hEq, ↓reduceIte]
          rw [hBeq]
          exact coeff_pinPoly_of_card_gt_two G y i (by rw [hcard_uvw]; decide)
        · simp [hEq]
      · intro h; exact (h (Finset.mem_univ _)).elim
    let K : Finset (Fin m) := {a, b, c}
    rw [← Finset.sum_subset (Finset.subset_univ K)]
    · have ha_not : a ∉ ({b, c} : Finset (Fin m)) := by simp [hab_ne, hac_ne]
      rw [Finset.sum_insert ha_not, Finset.sum_pair hbc_ne]
      have h1 := hpairSum a b c hab_ne hac_ne hbc
      have h2_set : ({b, a, c} : Finset (Fin m)) = {a, b, c} := by ext x; simp; tauto
      have h2 := h2_set ▸ hpairSum b a c hab_ne.symm hbc_ne hac
      have h3_set : ({c, a, b} : Finset (Fin m)) = {a, b, c} := by ext x; simp; tauto
      have h3 := h3_set ▸ hpairSum c a b hac_ne.symm hbc_ne.symm hab
      rw [h1, h2, h3, add_assoc]
    · intro k _ hk
      have hzero : (∑ B : Finset (Fin m), if insert k B = {a, b, c} then (pinPoly G y i).coeff B else 0) = 0 := by
        refine Finset.sum_eq_zero fun B _ => ?_
        have hneB : insert k B ≠ {a, b, c} := fun hEq =>
          hk (show k ∈ ({a, b, c} : Finset (Fin m)) from hEq ▸ Finset.mem_insert_self k B)
        simp [hneB]
      rw [hzero, mul_zero]

/-- Exact embedding of Wave 20's `AvoidPercolationFloor.SyzygyDeg3Cert` into `SyzygyDegDCert 3`. -/
def syzygyDeg3ToSyzygyDegD {m N : ℕ} {G : QuadPrinter m N} {y : Fin N → ZMod 2}
    (cert : SyzygyDeg3Cert G y) : SyzygyDegDCert 3 G y where
  q i := BoolPoly.const (cert.mu i) + ∑ k : Fin m, cert.linMul i k • BoolPoly.var k
  hDeg i := by
    have h1 : (BoolPoly.const (cert.mu i) + ∑ k : Fin m, cert.linMul i k • BoolPoly.var k).deg ≤ 1 := by
      refine le_trans (BoolPoly.deg_add_le _ _) (max_le (by simp) ?_)
      refine BoolPoly.deg_sum_le _ _ 1 fun k _ => ?_
      rw [BoolPoly.smul_eq_const_mul]
      exact le_trans (BoolPoly.deg_mul_le _ _) (by simp)
    omega
  hSum := by
    apply BoolPoly.ext_coeff
    intro S
    rw [BoolPoly.coeff_sum, BoolPoly.coeff_one]
    match hcard : S.card with
    | 0 =>
      have hS : S = ∅ := Finset.card_eq_zero.mp hcard
      subst hS
      simp only [↓reduceIte]
      have hterm : ∀ i : Fin N,
          ((BoolPoly.const (cert.mu i) + ∑ k : Fin m, cert.linMul i k • BoolPoly.var k) *
            pinPoly G y i).coeff ∅ = cert.mu i * (G.constBit i + y i) :=
        fun i => (coeff_linMul_pinPoly G y i (cert.mu i) (cert.linMul i)).1
      simp_rw [hterm]
      exact cert.hConst
    | 1 =>
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard
      have hne : ({a} : Finset (Fin m)) ≠ ∅ := by simp
      simp only [hne, ↓reduceIte]
      have hterm : ∀ i : Fin N,
          ((BoolPoly.const (cert.mu i) + ∑ k : Fin m, cert.linMul i k • BoolPoly.var k) *
            pinPoly G y i).coeff {a} =
          cert.mu i * G.lin i a + cert.linMul i a * (G.constBit i + y i + G.lin i a) :=
        fun i => (coeff_linMul_pinPoly G y i (cert.mu i) (cert.linMul i)).2.1 a
      simp_rw [hterm]
      exact cert.hDeg1 a
    | 2 =>
      obtain ⟨x, y', hxy, rfl⟩ := Finset.card_eq_two.mp hcard
      have hne : ({x, y'} : Finset (Fin m)) ≠ ∅ := by simp
      simp only [hne, ↓reduceIte]
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · have hterm : ∀ i : Fin N,
            ((BoolPoly.const (cert.mu i) + ∑ k : Fin m, cert.linMul i k • BoolPoly.var k) *
              pinPoly G y i).coeff {x, y'} =
            (cert.mu i + cert.linMul i x + cert.linMul i y') * G.quad i x y' +
              cert.linMul i x * G.lin i y' + cert.linMul i y' * G.lin i x :=
          fun i => (coeff_linMul_pinPoly G y i (cert.mu i) (cert.linMul i)).2.2.1 x y' hlt
        simp_rw [hterm]
        exact cert.hDeg2 x y' hlt
      · have hcomm : ({x, y'} : Finset (Fin m)) = {y', x} := Finset.pair_comm x y'
        rw [hcomm]
        have hterm : ∀ i : Fin N,
            ((BoolPoly.const (cert.mu i) + ∑ k : Fin m, cert.linMul i k • BoolPoly.var k) *
              pinPoly G y i).coeff {y', x} =
            (cert.mu i + cert.linMul i y' + cert.linMul i x) * G.quad i y' x +
              cert.linMul i y' * G.lin i x + cert.linMul i x * G.lin i y' :=
          fun i => (coeff_linMul_pinPoly G y i (cert.mu i) (cert.linMul i)).2.2.1 y' x hgt
        simp_rw [hterm]
        exact cert.hDeg2 y' x hgt
    | 3 =>
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hcard
      have hne : ({a, b, c} : Finset (Fin m)) ≠ ∅ := by simp
      simp only [hne, ↓reduceIte]
      -- Sort `{a, b, c}` into strictly increasing order `u < v < w`.
      have hsort : ∃ u v w : Fin m, u < v ∧ v < w ∧ ({a, b, c} : Finset (Fin m)) = {u, v, w} := by
        rcases lt_or_gt_of_ne hab with h1 | h1 <;>
        rcases lt_or_gt_of_ne hac with h2 | h2 <;>
        rcases lt_or_gt_of_ne hbc with h3 | h3
        · exact ⟨a, b, c, h1, h3, rfl⟩
        · exact ⟨a, c, b, h2, h3, by ext z; simp; tauto⟩
        · exact (lt_asymm (h1.trans h3) h2).elim
        · exact ⟨c, a, b, h2, h1, by ext z; simp; tauto⟩
        · exact ⟨b, a, c, h1, h2, by ext z; simp; tauto⟩
        · exact (lt_asymm (h3.trans h1) h2).elim
        · exact ⟨b, c, a, h3, h2, by ext z; simp; tauto⟩
        · exact ⟨c, b, a, h3, h1, by ext z; simp; tauto⟩
      obtain ⟨u, v, w, huv, hvw, hEq⟩ := hsort
      rw [hEq]
      have hterm : ∀ i : Fin N,
          ((BoolPoly.const (cert.mu i) + ∑ k : Fin m, cert.linMul i k • BoolPoly.var k) *
            pinPoly G y i).coeff {u, v, w} =
          cert.linMul i u * G.quad i v w + cert.linMul i v * G.quad i u w +
            cert.linMul i w * G.quad i u v :=
        fun i => (coeff_linMul_pinPoly G y i (cert.mu i) (cert.linMul i)).2.2.2 u v w huv hvw
      simp_rw [hterm]
      exact cert.hDeg3 u v w huv hvw
    | k + 4 =>
      have hne : S ≠ ∅ := fun h => by subst h; simp at hcard
      simp only [hne, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [BoolPoly.coeff_eq_zero_iff]
      intro hmem
      have hq1 : (BoolPoly.const (cert.mu i) + ∑ j : Fin m, cert.linMul i j • BoolPoly.var j).deg ≤ 1 := by
        refine le_trans (BoolPoly.deg_add_le _ _) (max_le (by simp) ?_)
        refine BoolPoly.deg_sum_le _ _ 1 fun j _ => ?_
        rw [BoolPoly.smul_eq_const_mul]
        exact le_trans (BoolPoly.deg_mul_le _ _) (by simp)
      have hdeg := le_trans (BoolPoly.card_le_deg hmem)
        (le_trans (BoolPoly.deg_mul_le _ _) (Nat.add_le_add hq1 (deg_pinPoly_le_two G y i)))
      omega

/-- Exact converse `SyzygyDegDCert 3 G y → AvoidPercolationFloor.SyzygyDeg3Cert G y`:
`SyzygyDegDCert 3` and `SyzygyDeg3Cert` are 100% equivalent! -/
def syzygyDegD3ToSyzygyDeg3 {m N : ℕ} {G : QuadPrinter m N} {y : Fin N → ZMod 2}
    (cert : SyzygyDegDCert 3 G y) : SyzygyDeg3Cert G y where
  mu i := (cert.q i).coeff ∅
  linMul i k := (cert.q i).coeff {k}
  hDeg3 a b c hab hbc := by
    have hq : ∀ i : Fin N, cert.q i =
        BoolPoly.const ((cert.q i).coeff ∅) + ∑ k : Fin m, (cert.q i).coeff {k} • BoolPoly.var k :=
      fun i => boolPoly_eq_deg1 (cert.q i) (by have := cert.hDeg i; omega)
    have hcoeff := congrArg (fun p : BoolPoly m => p.coeff {a, b, c}) cert.hSum
    have hne : ({a, b, c} : Finset (Fin m)) ≠ ∅ := by simp
    rw [BoolPoly.coeff_sum, BoolPoly.coeff_one] at hcoeff
    simp only [hne, ↓reduceIte] at hcoeff
    have hterm : ∀ i : Fin N, (cert.q i * pinPoly G y i).coeff {a, b, c} =
        (cert.q i).coeff {a} * G.quad i b c + (cert.q i).coeff {b} * G.quad i a c +
          (cert.q i).coeff {c} * G.quad i a b := fun i => by
      conv_lhs => rw [hq i]
      exact (coeff_linMul_pinPoly G y i ((cert.q i).coeff ∅) (fun k => (cert.q i).coeff {k})).2.2.2 a b c hab hbc
    simp_rw [hterm] at hcoeff
    exact hcoeff
  hDeg2 a b hab := by
    have hq : ∀ i : Fin N, cert.q i =
        BoolPoly.const ((cert.q i).coeff ∅) + ∑ k : Fin m, (cert.q i).coeff {k} • BoolPoly.var k :=
      fun i => boolPoly_eq_deg1 (cert.q i) (by have := cert.hDeg i; omega)
    have hcoeff := congrArg (fun p : BoolPoly m => p.coeff {a, b}) cert.hSum
    have hne : ({a, b} : Finset (Fin m)) ≠ ∅ := by simp
    rw [BoolPoly.coeff_sum, BoolPoly.coeff_one] at hcoeff
    simp only [hne, ↓reduceIte] at hcoeff
    have hterm : ∀ i : Fin N, (cert.q i * pinPoly G y i).coeff {a, b} =
        ((cert.q i).coeff ∅ + (cert.q i).coeff {a} + (cert.q i).coeff {b}) * G.quad i a b +
          (cert.q i).coeff {a} * G.lin i b + (cert.q i).coeff {b} * G.lin i a := fun i => by
      conv_lhs => rw [hq i]
      exact (coeff_linMul_pinPoly G y i ((cert.q i).coeff ∅) (fun k => (cert.q i).coeff {k})).2.2.1 a b hab
    simp_rw [hterm] at hcoeff
    exact hcoeff
  hDeg1 a := by
    have hq : ∀ i : Fin N, cert.q i =
        BoolPoly.const ((cert.q i).coeff ∅) + ∑ k : Fin m, (cert.q i).coeff {k} • BoolPoly.var k :=
      fun i => boolPoly_eq_deg1 (cert.q i) (by have := cert.hDeg i; omega)
    have hcoeff := congrArg (fun p : BoolPoly m => p.coeff {a}) cert.hSum
    have hne : ({a} : Finset (Fin m)) ≠ ∅ := by simp
    rw [BoolPoly.coeff_sum, BoolPoly.coeff_one] at hcoeff
    simp only [hne, ↓reduceIte] at hcoeff
    have hterm : ∀ i : Fin N, (cert.q i * pinPoly G y i).coeff {a} =
        (cert.q i).coeff ∅ * G.lin i a + (cert.q i).coeff {a} * (G.constBit i + y i + G.lin i a) := fun i => by
      conv_lhs => rw [hq i]
      exact (coeff_linMul_pinPoly G y i ((cert.q i).coeff ∅) (fun k => (cert.q i).coeff {k})).2.1 a
    simp_rw [hterm] at hcoeff
    exact hcoeff
  hConst := by
    have hq : ∀ i : Fin N, cert.q i =
        BoolPoly.const ((cert.q i).coeff ∅) + ∑ k : Fin m, (cert.q i).coeff {k} • BoolPoly.var k :=
      fun i => boolPoly_eq_deg1 (cert.q i) (by have := cert.hDeg i; omega)
    have hcoeff := congrArg (fun p : BoolPoly m => p.coeff ∅) cert.hSum
    rw [BoolPoly.coeff_sum, BoolPoly.coeff_one] at hcoeff
    simp only [↓reduceIte] at hcoeff
    have hterm : ∀ i : Fin N, (cert.q i * pinPoly G y i).coeff ∅ =
        (cert.q i).coeff ∅ * (G.constBit i + y i) := fun i => by
      conv_lhs => rw [hq i]
      exact (coeff_linMul_pinPoly G y i ((cert.q i).coeff ∅) (fun k => (cert.q i).coeff {k})).1
    simp_rw [hterm] at hcoeff
    exact hcoeff

/-! ### 1C. Hybrid `SplitBranchSyzygyTree` & Depth-`d` Tree-to-Syzygy Collapse -/

/-- **Hybrid Split-Branch + Degree-`D` Syzygy Refutation Tree (`SplitBranchSyzygyTree D G y`):**
Formalizes Sketch 14 Exp 4's hybrid solver (`SplitBranch` with `SyzygyDegDCert D` leaves). -/
inductive SplitBranchSyzygyTree (D : ℕ) {m N : ℕ} :
    QuadPrinter m N → (Fin N → ZMod 2) → Type where
  | leaf {G : QuadPrinter m N} {y : Fin N → ZMod 2} (cert : SyzygyDegDCert D G y) :
      SplitBranchSyzygyTree D G y
  | branch {G : QuadPrinter m N} {y : Fin N → ZMod 2} (h : Fin m)
      (left : SplitBranchSyzygyTree D (G.subst h 0) y)
      (right : SplitBranchSyzygyTree D (G.subst h 1) y) :
      SplitBranchSyzygyTree D G y

def SplitBranchSyzygyTree.depth {D m N : ℕ} {G : QuadPrinter m N} {y : Fin N → ZMod 2} :
    SplitBranchSyzygyTree D G y → ℕ
  | .leaf _ => 0
  | .branch _ l r => 1 + max l.depth r.depth

def SplitBranchSyzygyTree.leaves {D m N : ℕ} {G : QuadPrinter m N} {y : Fin N → ZMod 2} :
    SplitBranchSyzygyTree D G y → ℕ
  | .leaf _ => 1
  | .branch _ l r => l.leaves + r.leaves

/-- Single-step dial-gluing combinator: gluing a `SyzygyDegDCert D` on `G.subst h 0` and a
`SyzygyDegDCert D` on `G.subst h 1` produces a single **zero-split** `SyzygyDegDCert (D + 1) G y`
with multipliers `(1 + x_h) q₀ + x_h q₁`! -/
def glueSyzygyBranch {D m N : ℕ} {G : QuadPrinter m N} {y : Fin N → ZMod 2}
    (h : Fin m)
    (c0 : SyzygyDegDCert D (G.subst h 0) y)
    (c1 : SyzygyDegDCert D (G.subst h 1) y) :
    SyzygyDegDCert (D + 1) G y where
  q i := (1 + BoolPoly.var h) * c0.q i + BoolPoly.var h * c1.q i
  hDeg i := by
    have h1v : (1 + BoolPoly.var h : BoolPoly m).deg ≤ 1 :=
      le_trans (BoolPoly.deg_add_le _ _) (by simp)
    have hL : ((1 + BoolPoly.var h) * c0.q i).deg ≤ 1 + (c0.q i).deg :=
      le_trans (BoolPoly.deg_mul_le _ _) (Nat.add_le_add_right h1v _)
    have hR : (BoolPoly.var h * c1.q i).deg ≤ 1 + (c1.q i).deg := by
      simpa using BoolPoly.deg_mul_le (BoolPoly.var h) (c1.q i)
    have hD0 := c0.hDeg i
    have hD1 := c1.hDeg i
    have htot := BoolPoly.deg_add_le ((1 + BoolPoly.var h) * c0.q i) (BoolPoly.var h * c1.q i)
    omega
  hSum := by
    apply BoolPoly.ext_eval
    intro x
    rw [BoolPoly.eval_sum, BoolPoly.eval_one]
    have hterm : ∀ i : Fin N,
        (((1 + BoolPoly.var h) * c0.q i + BoolPoly.var h * c1.q i) * pinPoly G y i).eval x =
          (1 + x h) * (c0.q i * pinPoly G y i).eval x +
          x h * (c1.q i * pinPoly G y i).eval x := by
      intro i
      simp only [BoolPoly.eval_mul, BoolPoly.eval_add, BoolPoly.eval_one, BoolPoly.eval_var]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    rcases f2_eq_zero_or_one (x h) with h0 | h1
    · have h0_eq : (∑ i : Fin N, (c0.q i * pinPoly G y i).eval x) = 1 := by
        have hc := congrArg (BoolPoly.eval x) c0.hSum
        rw [BoolPoly.eval_sum, BoolPoly.eval_one] at hc
        rw [← hc]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [BoolPoly.eval_mul, BoolPoly.eval_mul, eval_pinPoly, eval_pinPoly,
          QuadPrinter.eval_subst G h 0 x h0]
      rw [h0, h0_eq]
      simp
    · have h1_eq : (∑ i : Fin N, (c1.q i * pinPoly G y i).eval x) = 1 := by
        have hc := congrArg (BoolPoly.eval x) c1.hSum
        rw [BoolPoly.eval_sum, BoolPoly.eval_one] at hc
        refine (Finset.sum_congr rfl fun i _ => ?_).trans hc
        rw [BoolPoly.eval_mul, BoolPoly.eval_mul, eval_pinPoly, eval_pinPoly,
          QuadPrinter.eval_subst G h 1 x h1]
      rw [h1, h1_eq, f2_add_self]
      simp

/-- **General Tree-to-Syzygy Collapse (`splitBranchSyzygyTree_to_syzygyDegDCert`):**
Every depth-`d` hybrid `SplitBranchSyzygyTree D G y` collapses into a single **zero-split**
`SyzygyDegDCert (D + d) G y`! (In particular, Sketch 14 Exp 4's depth-1 `SplitBranch + SyzygyDeg3`
lies inside `SyzygyDeg4`, and depth-2 lies inside `SyzygyDeg5`.) -/
def splitBranchSyzygyTree_to_syzygyDegDCert {D m N : ℕ} {G : QuadPrinter m N} {y : Fin N → ZMod 2} :
    (t : SplitBranchSyzygyTree D G y) → SyzygyDegDCert (D + t.depth) G y
  | .leaf cert => cert
  | .branch h l r =>
    let dMax := D + max l.depth r.depth
    let cl : SyzygyDegDCert dMax (G.subst h 0) y :=
      (splitBranchSyzygyTree_to_syzygyDegDCert l).mono (by
        have := le_max_left l.depth r.depth; dsimp [dMax]; omega)
    let cr : SyzygyDegDCert dMax (G.subst h 1) y :=
      (splitBranchSyzygyTree_to_syzygyDegDCert r).mono (by
        have := le_max_right l.depth r.depth; dsimp [dMax]; omega)
    (glueSyzygyBranch h cl cr).mono (by simp [dMax, SplitBranchSyzygyTree.depth])

theorem splitBranchSyzygyTree_sound {D m N : ℕ} {G : QuadPrinter m N} {y : Fin N → ZMod 2}
    (t : SplitBranchSyzygyTree D G y) : G.Avoids y :=
  syzygyDegDCert_sound (splitBranchSyzygyTree_to_syzygyDegDCert t)

/-- Embed any `BeamAvoidFloor.SplitBranchTree G y` into `SplitBranchSyzygyTree 2 G y` with
identical depth and leaves. -/
def splitBranchToSyzygyTree {m N : ℕ} {G : QuadPrinter m N} {y : Fin N → ZMod 2} :
    SplitBranchTree G y → SplitBranchSyzygyTree 2 G y
  | .leaf cert => .leaf (beamNullToSyzygyDeg2 cert)
  | .branch h l r => .branch h (splitBranchToSyzygyTree l) (splitBranchToSyzygyTree r)

theorem splitBranchToSyzygyTree_depth {m N : ℕ} {G : QuadPrinter m N} {y : Fin N → ZMod 2} :
    ∀ t : SplitBranchTree G y, (splitBranchToSyzygyTree t).depth = t.depth
  | .leaf _ => rfl
  | .branch _ l r => by
    simp [splitBranchToSyzygyTree, SplitBranchSyzygyTree.depth, SplitBranchTree.depth,
      splitBranchToSyzygyTree_depth l, splitBranchToSyzygyTree_depth r]

/-- **Every depth-`d` `BeamAvoidFloor.SplitBranchTree G y` compiles directly into a single
zero-split `SyzygyDegDCert (d + 2) G y`!** -/
def splitBranchTree_to_syzygyDegDCert {m N : ℕ} {G : QuadPrinter m N} {y : Fin N → ZMod 2}
    (t : SplitBranchTree G y) : SyzygyDegDCert (t.depth + 2) G y :=
  (splitBranchSyzygyTree_to_syzygyDegDCert (splitBranchToSyzygyTree t)).mono
    (by rw [splitBranchToSyzygyTree_depth t]; omega)

/-! ### 1D. Compilation into `ProofComplexityFloor.NSProof (ZMod 2) m` & `RangeAvoidanceDeepFloor` Bridges -/

/-- The Boolean-cube Nullstellensatz axiom system in `MvPolynomial (Fin m) (ZMod 2)` for `(G, y)`:
pins `0 .. N - 1` encode `pinPoly G y i`, and indices `N .. N + m - 1` encode the Boolean-cube
equations `X_j² - X_j = X_j * X_j + X_j`. -/
noncomputable def quadPrinterNSAxioms {m N : ℕ} (G : QuadPrinter m N) (y : Fin N → ZMod 2) :
    Fin (N + m) → MvPolynomial (Fin m) (ZMod 2) := fun idx =>
  if h : idx.val < N then
    (pinPoly G y ⟨idx.val, h⟩).toMvPoly
  else
    let j : Fin m := ⟨idx.val - N, by omega⟩
    MvPolynomial.X j * MvPolynomial.X j + MvPolynomial.X j

/-- Boolean-cube reduction in `MvPolynomial (Fin m) (ZMod 2)`: for any two monomials `A, B`,
`(∏_{j ∈ A} X_j) * (∏_{j ∈ B} X_j) - (∏_{j ∈ A ∪ B} X_j)` lies in the ideal generated by
`{X_j² + X_j}`! -/
private theorem mvPoly_prod_mul_sub_union {m : ℕ} (A B : Finset (Fin m)) :
    ∃ r : Fin m → MvPolynomial (Fin m) (ZMod 2),
      (∏ j ∈ A, (MvPolynomial.X j : MvPolynomial (Fin m) (ZMod 2))) *
        (∏ j ∈ B, MvPolynomial.X j) +
      (∏ j ∈ A ∪ B, MvPolynomial.X j) =
      ∑ j : Fin m, r j * (MvPolynomial.X j * MvPolynomial.X j + MvPolynomial.X j) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0, ?_⟩
    simp [show ∀ p : MvPolynomial (Fin m) (ZMod 2), p + p = 0 from fun p => by
      ext d; simp [f2_add_self]]
  | insert a s ha ih =>
    obtain ⟨r, hr⟩ := ih
    by_cases hmem : a ∈ s ∪ B
    · have hX : (∏ j ∈ s ∪ B, (MvPolynomial.X j : MvPolynomial (Fin m) (ZMod 2))) =
          MvPolynomial.X a * ∏ j ∈ (s ∪ B).erase a, MvPolynomial.X j :=
        (Finset.mul_prod_erase (s ∪ B) _ hmem).symm
      let P : MvPolynomial (Fin m) (ZMod 2) := ∏ j ∈ (s ∪ B).erase a, MvPolynomial.X j
      refine ⟨fun j => MvPolynomial.X a * r j + if j = a then P else 0, ?_⟩
      have h2 : ∀ p : MvPolynomial (Fin m) (ZMod 2), p + p = 0 := fun p => by
        ext d; simp [f2_add_self]
      rw [Finset.prod_insert ha, Finset.insert_union, Finset.insert_eq_of_mem hmem]
      have hLHS :
          (MvPolynomial.X a * ∏ j ∈ s, MvPolynomial.X j) * (∏ j ∈ B, MvPolynomial.X j) +
            ∏ j ∈ s ∪ B, MvPolynomial.X j =
          MvPolynomial.X a * ((∏ j ∈ s, MvPolynomial.X j) * (∏ j ∈ B, MvPolynomial.X j) +
            ∏ j ∈ s ∪ B, MvPolynomial.X j) +
          (MvPolynomial.X a * MvPolynomial.X a + MvPolynomial.X a) * P := by
        rw [hX]
        have hzero : MvPolynomial.X a * (MvPolynomial.X a * P) + MvPolynomial.X a * (MvPolynomial.X a * P) = 0 :=
          h2 _
        calc (MvPolynomial.X a * ∏ j ∈ s, MvPolynomial.X j) * (∏ j ∈ B, MvPolynomial.X j) +
              MvPolynomial.X a * P
            = (MvPolynomial.X a * ∏ j ∈ s, MvPolynomial.X j) * (∏ j ∈ B, MvPolynomial.X j) +
              MvPolynomial.X a * P +
              (MvPolynomial.X a * (MvPolynomial.X a * P) + MvPolynomial.X a * (MvPolynomial.X a * P)) := by
                rw [hzero, add_zero]
          _ = MvPolynomial.X a * ((∏ j ∈ s, MvPolynomial.X j) * (∏ j ∈ B, MvPolynomial.X j) +
                MvPolynomial.X a * P) +
              (MvPolynomial.X a * MvPolynomial.X a + MvPolynomial.X a) * P := by ring
      rw [hLHS, hr]
      simp_rw [add_mul, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      · rw [Finset.sum_eq_single a]
        · simp only [↓reduceIte]; ring
        · intro j _ hne; simp [hne]
        · intro h; exact (h (Finset.mem_univ a)).elim
    · refine ⟨fun j => MvPolynomial.X a * r j, ?_⟩
      rw [Finset.prod_insert ha, Finset.insert_union, Finset.prod_insert hmem]
      calc (MvPolynomial.X a * ∏ j ∈ s, MvPolynomial.X j) * (∏ j ∈ B, MvPolynomial.X j) +
            MvPolynomial.X a * ∏ j ∈ s ∪ B, MvPolynomial.X j
          = MvPolynomial.X a * ((∏ j ∈ s, MvPolynomial.X j) * (∏ j ∈ B, MvPolynomial.X j) +
              ∏ j ∈ s ∪ B, MvPolynomial.X j) := by ring
        _ = MvPolynomial.X a * ∑ j : Fin m, r j * (MvPolynomial.X j * MvPolynomial.X j + MvPolynomial.X j) := by
            rw [hr]
        _ = ∑ j : Fin m, MvPolynomial.X a * r j * (MvPolynomial.X j * MvPolynomial.X j + MvPolynomial.X j) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring

private theorem toMvPoly_add {m : ℕ} (p q : BoolPoly m) :
    (p + q).toMvPoly = p.toMvPoly + q.toMvPoly := by
  ext d
  unfold BoolPoly.toMvPoly
  have hchar : ∀ S : Finset (Fin m),
      (∏ j ∈ S, (MvPolynomial.X j : MvPolynomial (Fin m) (ZMod 2))).coeff d =
        if d = Finsupp.indicator S (fun _ _ => 1) then 1 else 0 := by
    intro S
    have hmon : (∏ j ∈ S, (MvPolynomial.X j : MvPolynomial (Fin m) (ZMod 2))) =
        MvPolynomial.monomial (Finsupp.indicator S (fun _ _ => 1)) 1 := by
      classical
      induction S using Finset.induction_on with
      | empty =>
        rw [Finset.prod_empty]
        have hemp : Finsupp.indicator (∅ : Finset (Fin m)) (fun _ _ => (1 : ℕ)) = 0 := by
          ext j; simp [Finsupp.indicator_apply]
        rw [hemp]
        simp [MvPolynomial.monomial_zero']
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, ih, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
        refine congrArg (fun e => MvPolynomial.monomial e (1 : ZMod 2)) ?_
        ext j
        by_cases hj : j = a
        · subst hj
          simp [Finsupp.indicator_apply, ha]
        · by_cases hjs : j ∈ s
          · simp [Finsupp.indicator_apply, hj, hjs]
          · simp [Finsupp.indicator_apply, hj, hjs]
    rw [hmon, MvPolynomial.coeff_monomial]
    by_cases hEq : d = Finsupp.indicator S (fun _ _ => 1)
    · simp [hEq]
    · simp [hEq, Ne.symm hEq]
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_sum]
  simp_rw [hchar]
  have hind_inj : Function.Injective (fun S : Finset (Fin m) => Finsupp.indicator S (fun _ _ => (1 : ℕ))) := by
    intro S₁ S₂ hEq
    ext j
    have hj := congrFun (congrArg DFunLike.coe hEq) j
    by_cases h1 : j ∈ S₁ <;> by_cases h2 : j ∈ S₂ <;> simp [Finsupp.indicator_apply, h1, h2] at hj ⊢
  by_cases hex : ∃ S : Finset (Fin m), d = Finsupp.indicator S (fun _ _ => 1)
  · obtain ⟨S, rfl⟩ := hex
    have hsum_supp : ∀ r : BoolPoly m,
        (∑ T ∈ r.supp, if Finsupp.indicator S (fun _ _ => 1) = Finsupp.indicator T (fun _ _ => 1) then (1 : ZMod 2) else 0) =
          r.coeff S := by
      intro r
      by_cases hS : S ∈ r.supp
      · rw [Finset.sum_eq_single S]
        · simp [BoolPoly.coeff, hS]
        · intro T _ hne
          have hne' : Finsupp.indicator S (fun _ _ => (1 : ℕ)) ≠ Finsupp.indicator T (fun _ _ => 1) :=
            fun h => hne (hind_inj h).symm
          simp [hne']
        · intro h; exact (h hS).elim
      · rw [Finset.sum_eq_zero]
        · simp [BoolPoly.coeff, hS]
        · intro T hT
          have hne : Finsupp.indicator S (fun _ _ => (1 : ℕ)) ≠ Finsupp.indicator T (fun _ _ => 1) :=
            fun h => hS ((hind_inj h) ▸ hT)
          simp [hne]
    rw [hsum_supp (p + q), hsum_supp p, hsum_supp q, BoolPoly.coeff_add]
  · have h0 : ∀ r : BoolPoly m,
        (∑ T ∈ r.supp, if d = Finsupp.indicator T (fun _ _ => 1) then (1 : ZMod 2) else 0) = 0 := by
      intro r
      refine Finset.sum_eq_zero fun T _ => ?_
      have hne : d ≠ Finsupp.indicator T (fun _ _ => 1) := fun h => hex ⟨T, h⟩
      simp [hne]
    rw [h0 (p + q), h0 p, h0 q, add_zero]

private theorem toMvPoly_sum {m : ℕ} {ι : Type*} (s : Finset ι) (f : ι → BoolPoly m) :
    (∑ i ∈ s, f i).toMvPoly = ∑ i ∈ s, (f i).toMvPoly := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [BoolPoly.toMvPoly]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, toMvPoly_add, ih]

private theorem toMvPoly_mul_mod_cube {m : ℕ} (p q : BoolPoly m) :
    ∃ r : Fin m → MvPolynomial (Fin m) (ZMod 2),
      p.toMvPoly * q.toMvPoly + (p * q).toMvPoly =
        ∑ j : Fin m, r j * (MvPolynomial.X j * MvPolynomial.X j + MvPolynomial.X j) := by
  have hpq : p * q = ∑ A ∈ p.supp, ∑ B ∈ q.supp, BoolPoly.monomial (A ∪ B) := by
    conv_lhs => rw [BoolPoly.eq_sum_monomial p, BoolPoly.eq_sum_monomial q]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun B _ => BoolPoly.monomial_mul_monomial A B
  rw [hpq, toMvPoly_sum]
  simp_rw [toMvPoly_sum]
  have hmon : ∀ S : Finset (Fin m),
      (BoolPoly.monomial S).toMvPoly = ∏ j ∈ S, (MvPolynomial.X j : MvPolynomial (Fin m) (ZMod 2)) := fun S => by
    simp [BoolPoly.monomial, BoolPoly.toMvPoly]
  simp_rw [hmon]
  unfold BoolPoly.toMvPoly
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hchoose : ∀ A ∈ p.supp, ∀ B ∈ q.supp,
      ∃ r : Fin m → MvPolynomial (Fin m) (ZMod 2),
        (∏ j ∈ A, (MvPolynomial.X j : MvPolynomial (Fin m) (ZMod 2))) *
          (∏ j ∈ B, MvPolynomial.X j) + ∏ j ∈ A ∪ B, MvPolynomial.X j =
          ∑ j : Fin m, r j * (MvPolynomial.X j * MvPolynomial.X j + MvPolynomial.X j) :=
    fun A _ B _ => mvPoly_prod_mul_sub_union A B
  choose r hr using hchoose
  refine ⟨fun j => ∑ A ∈ p.supp.attach, ∑ B ∈ q.supp.attach, r A.1 A.2 B.1 B.2 j, ?_⟩
  have hsum :
      (∑ A ∈ p.supp, ∑ B ∈ q.supp,
        (∏ j ∈ A, (MvPolynomial.X j : MvPolynomial (Fin m) (ZMod 2))) * (∏ j ∈ B, MvPolynomial.X j)) +
      (∑ A ∈ p.supp, ∑ B ∈ q.supp, ∏ j ∈ A ∪ B, (MvPolynomial.X j : MvPolynomial (Fin m) (ZMod 2))) =
      ∑ A ∈ p.supp.attach, ∑ B ∈ q.supp.attach,
        ((∏ j ∈ A.1, (MvPolynomial.X j : MvPolynomial (Fin m) (ZMod 2))) * (∏ j ∈ B.1, MvPolynomial.X j) +
          ∏ j ∈ A.1 ∪ B.1, MvPolynomial.X j) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_attach p.supp]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_attach q.supp]
  rw [hsum]
  have hr' : (∑ A ∈ p.supp.attach, ∑ B ∈ q.supp.attach,
      ((∏ j ∈ A.1, (MvPolynomial.X j : MvPolynomial (Fin m) (ZMod 2))) * (∏ j ∈ B.1, MvPolynomial.X j) +
        ∏ j ∈ A.1 ∪ B.1, MvPolynomial.X j)) =
      ∑ A ∈ p.supp.attach, ∑ B ∈ q.supp.attach,
        ∑ j : Fin m, r A.1 A.2 B.1 B.2 j * (MvPolynomial.X j * MvPolynomial.X j + MvPolynomial.X j) :=
    Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => hr A.1 A.2 B.1 B.2
  rw [hr']
  have hswap1 :
      (∑ A ∈ p.supp.attach, ∑ B ∈ q.supp.attach,
        ∑ j : Fin m, r A.1 A.2 B.1 B.2 j * (MvPolynomial.X j * MvPolynomial.X j + MvPolynomial.X j)) =
      ∑ A ∈ p.supp.attach, ∑ j : Fin m, ∑ B ∈ q.supp.attach,
        r A.1 A.2 B.1 B.2 j * (MvPolynomial.X j * MvPolynomial.X j + MvPolynomial.X j) :=
    Finset.sum_congr rfl fun A _ => Finset.sum_comm
  rw [hswap1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  symm
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun A _ => Finset.sum_mul _ _ _

/-- **Exact Bridge to `ProofComplexityFloor.NSProof (ZMod 2) m` (`syzygyDegDCert_to_nsProof`):**
Every `SyzygyDegDCert D G y` compiles directly into a genuine `ProofComplexityFloor.NSProof`
over `ZMod 2` refuting `quadPrinterNSAxioms G y` (`{g_i + y_i} ∪ {X_j² - X_j}`). -/
theorem syzygyDegDCert_to_nsProof {D m N : ℕ} {G : QuadPrinter m N} {y : Fin N → ZMod 2}
    (cert : SyzygyDegDCert D G y) :
    Nonempty (NSProof (ZMod 2) m (quadPrinterNSAxioms G y)) := by
  have hmod : ∀ i : Fin N, ∃ r : Fin m → MvPolynomial (Fin m) (ZMod 2),
      (cert.q i).toMvPoly * (pinPoly G y i).toMvPoly + (cert.q i * pinPoly G y i).toMvPoly =
        ∑ j : Fin m, r j * (MvPolynomial.X j * MvPolynomial.X j + MvPolynomial.X j) :=
    fun i => toMvPoly_mul_mod_cube (cert.q i) (pinPoly G y i)
  choose r hr using hmod
  let cof : Fin (N + m) → MvPolynomial (Fin m) (ZMod 2) := fun idx =>
    if h : idx.val < N then (cert.q ⟨idx.val, h⟩).toMvPoly
    else ∑ i : Fin N, r i ⟨idx.val - N, by omega⟩
  refine ⟨⟨cof, ?_⟩⟩
  have hsplit : (∑ idx : Fin (N + m), cof idx * quadPrinterNSAxioms G y idx) =
      (∑ i : Fin N, (cert.q i).toMvPoly * (pinPoly G y i).toMvPoly) +
      (∑ j : Fin m, (∑ i : Fin N, r i j) * (MvPolynomial.X j * MvPolynomial.X j + MvPolynomial.X j)) := by
    rw [Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp [cof, quadPrinterNSAxioms, i.isLt]
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hnot : ¬ (N + j.val < N) := by omega
      simp [cof, quadPrinterNSAxioms, hnot]
  rw [hsplit]
  have h2 : ∀ u : MvPolynomial (Fin m) (ZMod 2), u + u = 0 := fun u => by
    ext d; simp [f2_add_self]
  have h1 : (1 : BoolPoly m).toMvPoly = 1 := by
    change (BoolPoly.one m).toMvPoly = 1
    simp [BoolPoly.one, BoolPoly.toMvPoly]
  have hsum_eq : (∑ i : Fin N, (cert.q i * pinPoly G y i).toMvPoly) = 1 := by
    rw [← toMvPoly_sum, cert.hSum, h1]
  have hr_sum :
      (∑ j : Fin m, (∑ i : Fin N, r i j) * (MvPolynomial.X j * MvPolynomial.X j + MvPolynomial.X j)) =
      (∑ i : Fin N, (cert.q i).toMvPoly * (pinPoly G y i).toMvPoly) +
      (∑ i : Fin N, (cert.q i * pinPoly G y i).toMvPoly) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [← hr, Finset.sum_add_distrib]
  rw [hr_sum, ← add_assoc, h2, zero_add, hsum_eq]

/-- Any `SyzygyDegDCert D G y` certifies `RangeAvoidance.AvoidsRange` on `quadPrinterToBoolCircuit G`. -/
theorem syzygyDegDCert_avoidsRange {D m N : ℕ} {G : QuadPrinter m N} {y : Fin N → ZMod 2}
    (cert : SyzygyDegDCert D G y) :
    AvoidsRange (quadPrinterToBoolCircuit G) (fun i => f2ToBool (y i)) :=
  (quadPrinter_avoids_iff_avoidsRange G y).mp (syzygyDegDCert_sound cert)

/-- Any `SyzygyDegDCert D G y` for a truth-table generator `G : QuadPrinter m (2 ^ ℓ)` immediately
yields an explicit circuit lower bound (`> s`) via `BeamAvoidFloor`. -/
theorem syzygyDegDCert_truthTableGen_circuit_floor {D ℓ s m : ℕ}
    {G : QuadPrinter m (2 ^ ℓ)} {y : Fin (2 ^ ℓ) → ZMod 2}
    (hGen : IsTruthTableGen ℓ s m (quadPrinterToBoolCircuit G))
    (cert : SyzygyDegDCert D G y) :
    ¬ ComputableInSize ℓ s (unpackTruthTable (fun i => f2ToBool (y i))) ∧
      ∀ C : BoolCircuit ℓ 1,
        (∀ x : Fin ℓ → Bool, evalBool C x 0 = unpackTruthTable (fun i => f2ToBool (y i)) x) →
        s < C.size :=
  quadPrinter_avoid_truthTableGen_circuit_floor G y hGen (syzygyDegDCert_sound cert)

/-- **Full Bridge to `RangeAvoidanceDeepFloor` (`syzygyDegDCert_refutes_dWPHP_and_non_natural`):**
Composes ANY `SyzygyDegDCert D G y` directly with `dWPHPCNF`, `circuitEvalCNF`,
`resolutionCircuitLBSystem`, and `SingletonAvoidProp` non-naturality! -/
theorem syzygyDegDCert_refutes_dWPHP_and_non_natural {D ℓ s m : ℕ}
    {G : QuadPrinter m (2 ^ ℓ)} {y : Fin (2 ^ ℓ) → ZMod 2}
    (hGen : IsTruthTableGen ℓ s m (quadPrinterToBoolCircuit G))
    (cert : SyzygyDegDCert D G y) :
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
  have hAv := syzygyDegDCert_avoidsRange cert
  have h1 := avoid_witness_refutes_surjectivity (quadPrinterToBoolCircuit G) (fun i => f2ToBool (y i)) hAv
  have h2 := avoid_truthTableGen_refutes_circuitEvalCNF (quadPrinterToBoolCircuit G) (fun i => f2ToBool (y i)) hGen hAv
  have h3 := singleton_avoid_useful_constructive_not_large (quadPrinterToBoolCircuit G) (fun i => f2ToBool (y i)) hGen hAv
  exact ⟨h1, h2, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.1⟩

/-! ## Section 2 — Exact Macaulay Dimension Counting, Completeness, Target-Independent `K_{≥ 2}(G)` Obstruction & Single-`AND` Wedge Annihilation -/

/-- All Boolean-ring monomials on `Fin m` of degree `≤ D`. -/
def monomialsLe (m D : ℕ) : Finset (Finset (Fin m)) :=
  Finset.univ.filter fun S : Finset (Fin m) => S.card ≤ D

@[simp] theorem mem_monomialsLe {m D : ℕ} (S : Finset (Fin m)) :
    S ∈ monomialsLe m D ↔ S.card ≤ D := by
  simp [monomialsLe]

/-- **Exact Boolean-Ring Monomial Count (`card_monomialsLe`):**
The number of multilinear monomials of degree `≤ D` in `𝔽₂[x_0, ..., x_{m-1}]/(x_j² - x_j)` is
EXACTLY `∑_{k = 0}^{D} C(m, k)`. -/
theorem card_monomialsLe (m D : ℕ) :
    (monomialsLe m D).card = ∑ k ∈ Finset.range (D + 1), m.choose k := by
  have hunion : monomialsLe m D =
      (Finset.range (D + 1)).biUnion fun k => (Finset.univ : Finset (Fin m)).powersetCard k := by
    ext S
    simp only [mem_monomialsLe, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
      Finset.subset_univ, true_and]
    constructor
    · intro hle; exact ⟨S.card, Nat.lt_succ_of_le hle, rfl⟩
    · rintro ⟨k, hk, hEq⟩; omega
  have hdisj : Set.PairwiseDisjoint (Finset.range (D + 1) : Set ℕ)
      (fun k => (Finset.univ : Finset (Fin m)).powersetCard k) := by
    intro k₁ _ k₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro S h1 h2
    have c1 := (Finset.mem_powersetCard.mp h1).2
    have c2 := (Finset.mem_powersetCard.mp h2).2
    exact hne (c1.symm.trans c2)
  rw [hunion, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Exact Macaulay column counts at `D = 2`, `D = 3`, and `D = 4`. -/
theorem card_monomialsLe_two (m : ℕ) :
    (monomialsLe m 2).card = 1 + m + m.choose 2 := by
  rw [card_monomialsLe, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp [Nat.choose_one_right]

theorem card_monomialsLe_three (m : ℕ) :
    (monomialsLe m 3).card = 1 + m + m.choose 2 + m.choose 3 := by
  rw [card_monomialsLe, Finset.sum_range_succ, ← card_monomialsLe, card_monomialsLe_two]

theorem card_monomialsLe_four (m : ℕ) :
    (monomialsLe m 4).card = 1 + m + m.choose 2 + m.choose 3 + m.choose 4 := by
  rw [card_monomialsLe, Finset.sum_range_succ, ← card_monomialsLe, card_monomialsLe_three]

/-- Exact number of rows `R_D(m, N) = N * |monomialsLe m (D - 2)|` in the degree-`D` Macaulay
matrix `M_D(G, y)`. -/
def macaulayRowCount (m N D : ℕ) : ℕ :=
  N * (monomialsLe m (D - 2)).card

theorem macaulayRowCount_deg2 (m N : ℕ) : macaulayRowCount m N 2 = N := by
  unfold macaulayRowCount
  rw [card_monomialsLe]
  simp

theorem macaulayRowCount_deg3 (m N : ℕ) : macaulayRowCount m N 3 = N * (m + 1) := by
  unfold macaulayRowCount
  rw [card_monomialsLe, Finset.sum_range_succ, Finset.sum_range_one]
  simp [Nat.choose_one_right, add_comm]

theorem macaulayRowCount_deg4 (m N : ℕ) :
    macaulayRowCount m N 4 = N * (1 + m + m.choose 2) := by
  unfold macaulayRowCount
  exact congrArg (N * ·) (card_monomialsLe_two m)

/-- **Exact Degree-3 Macaulay Crossover Identity (`macaulay_deg3_crossover_exact`):**
The target-independent degree-`{2, 3}` column count `C(m, 3) + C(m, 2) = C(m + 1, 3)` satisfies
`6 * (C(m, 3) + C(m, 2)) = (m + 1) * m * (m - 1)` — so the degree-3 Macaulay row/column crossover
`N * (m + 1) > C(m, 3) + C(m, 2)` is EXACTLY **`6 * N > m * (m - 1)`** (`N ≈ m² / 6`, exactly
`3×` sharper than `BeamNull`'s `D₂(m) ≈ m² / 2`, yet still quadratic `Θ(m²)` on generic dense
printers, matching Sketch 14's `DenseQuad` law `N_syz3_any(20) = 64.0`!). -/
theorem macaulay_deg3_crossover_exact (m : ℕ) :
    m.choose 3 + m.choose 2 = (m + 1).choose 3 ∧
    6 * (m.choose 3 + m.choose 2) = (m + 1) * (m * (m - 1)) := by
  have h1 : m.choose 3 + m.choose 2 = (m + 1).choose 3 := by
    rw [Nat.choose_succ_succ, add_comm]
  refine ⟨h1, ?_⟩
  rw [h1]
  have hfact := Nat.choose_mul_factorial_mul_factorial (n := m + 1) (k := 3)
  by_cases hm : 2 ≤ m
  · have h3 : 3 ≤ m + 1 := by omega
    have hmul := hfact h3
    have h3f : Nat.factorial 3 = 6 := by decide
    have hdesc : Nat.factorial (m + 1) = (m + 1) * m * (m - 1) * Nat.factorial (m + 1 - 3) := by
      have hsub1 : m + 1 - 3 + 1 = m - 1 := by omega
      have hsub2 : m - 1 + 1 = m := by omega
      calc Nat.factorial (m + 1)
          = (m + 1) * Nat.factorial m := Nat.factorial_succ m
        _ = (m + 1) * (m * Nat.factorial (m - 1)) := by
            conv_lhs => rw [show m = (m - 1) + 1 by omega, Nat.factorial_succ]
            rw [show m - 1 + 1 = m by omega]
        _ = (m + 1) * (m * ((m - 1) * Nat.factorial (m + 1 - 3))) := by
            conv_lhs => rw [show m - 1 = (m + 1 - 3) + 1 by omega, Nat.factorial_succ]
            rw [hsub1]
        _ = (m + 1) * m * (m - 1) * Nat.factorial (m + 1 - 3) := by ring
    rw [h3f, hdesc] at hmul
    have hpos : 0 < Nat.factorial (m + 1 - 3) := Nat.factorial_pos _
    have hcancel : (m + 1).choose 3 * 6 = (m + 1) * m * (m - 1) :=
      Nat.eq_of_mul_eq_mul_right hpos hmul
    linarith
  · interval_cases m <;> decide

/-- **Exact Degree-`D` Top-Degree Macaulay Ratio (`macaulay_degD_top_ratio_exact`):**
For every `2 ≤ D ≤ m`, `D * (D - 1) * C(m, D) = m * (m - 1) * C(m - 2, D - 2)` — proving that
generic constant-degree Macaulay elimination crosses over at `N ≈ m² / (D * (D - 1))` (still
quadratic `Ω(m²)` in `m` for every fixed constant `D`!). -/
theorem macaulay_degD_top_ratio_exact (m D : ℕ) (hD : 2 ≤ D) (hDm : D ≤ m) :
    D * (D - 1) * m.choose D = m * (m - 1) * (m - 2).choose (D - 2) := by
  have h1 : m.choose D * D = m * (m - 1).choose (D - 1) := by
    have := Nat.add_one_mul_choose_eq (m - 1) (D - 1)
    have hm1 : m - 1 + 1 = m := by omega
    have hD1 : D - 1 + 1 = D := by omega
    rw [hm1, hD1] at this
    linarith
  have h2 : (m - 1).choose (D - 1) * (D - 1) = (m - 1) * (m - 2).choose (D - 2) := by
    have := Nat.add_one_mul_choose_eq (m - 2) (D - 2)
    have hm2 : m - 2 + 1 = m - 1 := by omega
    have hD2 : D - 2 + 1 = D - 1 := by omega
    rw [hm2, hD2] at this
    linarith
  calc D * (D - 1) * m.choose D
      = (m.choose D * D) * (D - 1) := by ring
    _ = (m * (m - 1).choose (D - 1)) * (D - 1) := by rw [h1]
    _ = m * ((m - 1).choose (D - 1) * (D - 1)) := by ring
    _ = m * ((m - 1) * (m - 2).choose (D - 2)) := by rw [h2]
    _ = m * (m - 1) * (m - 2).choose (D - 2) := by ring

/-! ### 2A. Exact Submodule Characterization & Full Degree-`(m + 2)` Boolean-Ring Completeness -/

/-- The `ZMod 2`-submodule of `BoolPoly m` spanned by all degree-`≤ D` Macaulay shifts
`{x_S * (g_i + y_i) : S.card + 2 ≤ D, i : Fin N}`. -/
def macaulaySubspace (D : ℕ) {m N : ℕ} (G : QuadPrinter m N) (y : Fin N → ZMod 2) :
    Submodule (ZMod 2) (BoolPoly m) :=
  Submodule.span (ZMod 2)
    { p : BoolPoly m | ∃ (i : Fin N) (S : Finset (Fin m)),
        S.card + 2 ≤ D ∧ p = BoolPoly.monomial S * pinPoly G y i }

/-- **Exact Linear-Algebraic Characterization (`exists_syzygyDegD_iff_one_mem_macaulaySpan`):**
A `SyzygyDegDCert D G y` exists IF AND ONLY IF `(1 : BoolPoly m) ∈ macaulaySubspace D G y`. -/
theorem exists_syzygyDegD_iff_one_mem_macaulaySpan {D m N : ℕ} (G : QuadPrinter m N)
    (y : Fin N → ZMod 2) :
    Nonempty (SyzygyDegDCert D G y) ↔ (1 : BoolPoly m) ∈ macaulaySubspace D G y := by
  constructor
  · rintro ⟨cert⟩
    rw [← cert.hSum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [BoolPoly.eq_sum_monomial (cert.q i), Finset.sum_mul]
    refine Submodule.sum_mem _ fun S hS => ?_
    refine Submodule.subset_span ?_
    exact ⟨i, S, le_trans (Nat.add_le_add_right (BoolPoly.card_le_deg hS) 2) (cert.hDeg i), rfl⟩
  · intro h1
    -- Express `1` as a finite linear combination of generators `monomial S * pinPoly G y i`.
    rw [macaulaySubspace, Submodule.mem_span_set] at h1
    obtain ⟨c, hsupp, hsum⟩ := h1
    by_cases hN0 : N = 0
    · exfalso
      subst hN0
      have hemp : c.support = ∅ := by
        ext p
        simp only [Finset.notMem_empty, iff_false]
        intro hp
        obtain ⟨i, _, _, _⟩ := hsupp hp
        exact Fin.elim0 i
      have h0 : (1 : BoolPoly m) = 0 := by
        rw [← hsum, Finsupp.sum, hemp, Finset.sum_empty]
      have hc := congrArg (fun p : BoolPoly m => p.coeff ∅) h0
      simp at hc
    · by_cases hD2 : 2 ≤ D
      · have hpick : ∀ p ∈ c.support, ∃ (i : Fin N) (S : Finset (Fin m)),
            S.card + 2 ≤ D ∧ p = BoolPoly.monomial S * pinPoly G y i := fun p hp => hsupp hp
        classical
        let i0 : Fin N := ⟨0, Nat.pos_of_ne_zero hN0⟩
        let pinOf : BoolPoly m → Fin N := fun p =>
          if hp : p ∈ c.support then (hpick p hp).choose else i0
        let monOf : BoolPoly m → Finset (Fin m) := fun p =>
          if hp : p ∈ c.support then (hpick p hp).choose_spec.choose else ∅
        have hspec : ∀ p (hp : p ∈ c.support),
            (monOf p).card + 2 ≤ D ∧ p = BoolPoly.monomial (monOf p) * pinPoly G y (pinOf p) := by
          intro p hp
          simp only [pinOf, monOf, hp, ↓reduceDIte]
          exact (hpick p hp).choose_spec.choose_spec
        let q : Fin N → BoolPoly m := fun i =>
          ∑ p ∈ c.support.filter (fun p => pinOf p = i), c p • BoolPoly.monomial (monOf p)
        refine ⟨⟨q, ?_, ?_⟩⟩
        · intro i
          have hqdeg : (q i).deg ≤ D - 2 := by
            refine BoolPoly.deg_sum_le _ _ (D - 2) fun p hp => ?_
            have hp_supp : p ∈ c.support := (Finset.mem_filter.mp hp).1
            have hle := (hspec p hp_supp).1
            rw [BoolPoly.smul_eq_const_mul]
            refine le_trans (BoolPoly.deg_mul_le _ _) ?_
            simp only [BoolPoly.deg_const, zero_add, BoolPoly.deg_monomial]
            omega
          omega
        · have hqsum : (∑ i : Fin N, q i * pinPoly G y i) = ∑ p ∈ c.support, c p • p := by
            calc (∑ i : Fin N, q i * pinPoly G y i)
                = ∑ i : Fin N, ∑ p ∈ c.support.filter (fun p => pinOf p = i),
                    (c p • BoolPoly.monomial (monOf p)) * pinPoly G y i := by
                  refine Finset.sum_congr rfl fun i _ => Finset.sum_mul _ _ _
              _ = ∑ i : Fin N, ∑ p ∈ c.support.filter (fun p => pinOf p = i), c p • p := by
                  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p hp => ?_
                  have hp_supp : p ∈ c.support := (Finset.mem_filter.mp hp).1
                  have hpi : pinOf p = i := (Finset.mem_filter.mp hp).2
                  rw [BoolPoly.smul_eq_const_mul, BoolPoly.smul_eq_const_mul, mul_assoc,
                    ← hpi, ← (hspec p hp_supp).2]
              _ = ∑ p ∈ c.support, c p • p :=
                  Finset.sum_fiberwise_of_maps_to (g := pinOf) (fun _ _ => Finset.mem_univ _) _
          rw [hqsum]
          simpa [Finsupp.sum] using hsum
      · exfalso
        have hemp : c.support = ∅ := by
          ext p
          simp only [Finset.notMem_empty, iff_false]
          intro hp
          obtain ⟨_, _, hle, _⟩ := hsupp hp
          omega
        have h0 : (1 : BoolPoly m) = 0 := by
          rw [← hsum, Finsupp.sum, hemp, Finset.sum_empty]
        have hc := congrArg (fun p : BoolPoly m => p.coeff ∅) h0
        simp at hc

/-- Exact Lagrange indicator polynomial `∏_{j : Fin m} (x_j + a_j + 1)` on `Fin m → ZMod 2`. -/
def lagrangeInd {m : ℕ} (a : Fin m → ZMod 2) : BoolPoly m :=
  ∏ j : Fin m, (BoolPoly.var j + BoolPoly.const (a j + 1))

theorem eval_lagrangeInd {m : ℕ} (a x : Fin m → ZMod 2) :
    (lagrangeInd a).eval x = if x = a then 1 else 0 := by
  unfold lagrangeInd
  have hev : ∀ (s : Finset (Fin m)),
      (∏ j ∈ s, (BoolPoly.var j + BoolPoly.const (a j + 1))).eval x =
        ∏ j ∈ s, (x j + a j + 1) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.prod_insert hj, Finset.prod_insert hj, BoolPoly.eval_mul, ih,
        BoolPoly.eval_add, BoolPoly.eval_var, BoolPoly.eval_const, add_assoc]
  rw [hev]
  by_cases hEq : x = a
  · subst hEq
    simp only [↓reduceIte]
    refine Finset.prod_eq_one fun j _ => ?_
    rw [f2_add_self, zero_add]
  · simp only [hEq, ↓reduceIte]
    have hex : ∃ j : Fin m, x j ≠ a j := by
      by_contra hall; push Not at hall; exact hEq (funext hall)
    obtain ⟨j₀, hj₀⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
    have h1 : x j₀ + a j₀ = 1 := (f2_ne_zero_iff _).mp (fun h0 => hj₀ ((f2_add_eq_zero_iff _ _).mp h0))
    rw [h1, f2_add_self]

theorem sum_lagrangeInd {m : ℕ} :
    (∑ a : Fin m → ZMod 2, lagrangeInd a) = 1 := by
  apply BoolPoly.ext_eval
  intro x
  rw [BoolPoly.eval_sum, BoolPoly.eval_one]
  simp_rw [eval_lagrangeInd]
  rw [Finset.sum_eq_single x]
  · simp
  · intro a _ hne; simp [Ne.symm hne]
  · intro h; exact (h (Finset.mem_univ x)).elim

/-- **Boolean-Ring Nullstellensatz Completeness (`avoids_iff_exists_syzygyDeg_full`):**
For EVERY `G : QuadPrinter m N` and EVERY target `y : Fin N → ZMod 2`, `G.Avoids y` holds
IF AND ONLY IF a degree-`(m + 2)` Boolean-ring syzygy certificate `SyzygyDegDCert (m + 2) G y` exists! -/
theorem avoids_iff_exists_syzygyDeg_full {m N : ℕ} (G : QuadPrinter m N) (y : Fin N → ZMod 2) :
    G.Avoids y ↔ Nonempty (SyzygyDegDCert (m + 2) G y) := by
  constructor
  · intro hAvoid
    have hmiss : ∀ a : Fin m → ZMod 2, ∃ i : Fin N, G.eval a i + y i = 1 := by
      intro a
      have hne : G.eval a ≠ y := hAvoid a
      have hex : ∃ i : Fin N, G.eval a i ≠ y i := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      obtain ⟨i, hi⟩ := hex
      exact ⟨i, (f2_ne_zero_iff _).mp (fun h0 => hi ((f2_add_eq_zero_iff _ _).mp h0))⟩
    classical
    choose pick hpick using hmiss
    let q : Fin N → BoolPoly m := fun i =>
      ∑ a ∈ Finset.univ.filter (fun a : Fin m → ZMod 2 => pick a = i), lagrangeInd a
    refine ⟨⟨q, fun i => by have := BoolPoly.deg_le_m (q i); omega, ?_⟩⟩
    have hmul : ∀ a : Fin m → ZMod 2, lagrangeInd a * pinPoly G y (pick a) = lagrangeInd a := by
      intro a
      apply BoolPoly.ext_eval
      intro x
      rw [BoolPoly.eval_mul, eval_lagrangeInd, eval_pinPoly]
      by_cases hEq : x = a
      · subst hEq; simp [hpick x]
      · simp [hEq]
    calc (∑ i : Fin N, q i * pinPoly G y i)
        = ∑ i : Fin N, ∑ a ∈ Finset.univ.filter (fun a : Fin m → ZMod 2 => pick a = i),
            lagrangeInd a * pinPoly G y i := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_mul _ _ _
      _ = ∑ i : Fin N, ∑ a ∈ Finset.univ.filter (fun a : Fin m → ZMod 2 => pick a = i),
            lagrangeInd a := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a ha => ?_
          rw [← (Finset.mem_filter.mp ha).2, hmul a]
      _ = ∑ a : Fin m → ZMod 2, lagrangeInd a :=
          Finset.sum_fiberwise_of_maps_to (g := pick) (fun _ _ => Finset.mem_univ _) _
      _ = 1 := sum_lagrangeInd
  · rintro ⟨cert⟩
    exact syzygyDegDCert_sound cert

/-- **Universal Degree-`D` Existence Above `D₂(m)` (`quadPrinter_syzygyDegD_always_avoids_above_D2`):**
For EVERY `QuadPrinter m N` with `D2 m < N` and EVERY `D ≥ 2`, there exists an explicit avoiding
output `y` certified by `SyzygyDegDCert D G y`. -/
theorem quadPrinter_syzygyDegD_always_avoids_above_D2 {D m N : ℕ} (hD : 2 ≤ D)
    (G : QuadPrinter m N) (hN : D2 m < N) :
    ∃ y : Fin N → ZMod 2, Nonempty (SyzygyDegDCert D G y) ∧ G.Avoids y := by
  obtain ⟨y, ⟨c2⟩, hAv⟩ := quadPrinter_beamNull_always_avoids G hN
  exact ⟨y, ⟨(beamNullToSyzygyDeg2 c2).mono hD⟩, hAv⟩

/-! ### 2B. Target-Independent `K_{≥ 2}(G)` Obstruction for `SyzygyDeg3` & Single-`AND` Wedge Annihilation -/

/-- The target-independent degree-`{2, 3}` Macaulay linear map for `SyzygyDeg3` (`K_{≥ 2}(G)` in
Sketch 14): maps multiplier tuples `(μ, λ) : (Fin N → ZMod 2) × (Fin N → Fin m → ZMod 2)` to
their degree-2 (`upperPairs m`) and degree-3 (`upperTriples m`) coefficient blocks — 100%
INDEPENDENT of the target `y`! -/
def deg3HighMap {m N : ℕ} (G : QuadPrinter m N) :
    ((Fin N → ZMod 2) × (Fin N → Fin m → ZMod 2)) →ₗ[ZMod 2]
      ((upperPairs m → ZMod 2) × (upperTriples m → ZMod 2)) where
  toFun v :=
    (fun p => ∑ i : Fin N,
        ((v.1 i + v.2 i p.1.1 + v.2 i p.1.2) * G.quad i p.1.1 p.1.2 +
          v.2 i p.1.1 * G.lin i p.1.2 + v.2 i p.1.2 * G.lin i p.1.1),
     fun t => ∑ i : Fin N,
        (v.2 i t.1.1 * G.quad i t.1.2.1 t.1.2.2 +
          v.2 i t.1.2.1 * G.quad i t.1.1 t.1.2.2 +
          v.2 i t.1.2.2 * G.quad i t.1.1 t.1.2.1))
  map_add' u v := by
    ext p
    · dsimp; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
    · dsimp; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
  map_smul' c v := by
    ext p
    · dsimp; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    · dsimp; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring

/-- **Universal All-`2^N`-Targets `SyzygyDeg3` Impossibility (`deg3_impossible_all_targets_of_ker_eq_bot`):**
Whenever `LinearMap.ker (deg3HighMap G) = ⊥` (trivial `K_{≥ 2}(G)` nullspace, as Sketch 14 finds on
100% of `DenseQuad` instances at `m ≥ 10, N ≤ 2m`!), **ZERO** of the `2^N` targets `y` admit a
`SyzygyDegDCert 3 G y`! -/
theorem deg3_impossible_all_targets_of_ker_eq_bot {m N : ℕ} (G : QuadPrinter m N)
    (hker : LinearMap.ker (deg3HighMap G) = ⊥) :
    ∀ y : Fin N → ZMod 2, IsEmpty (SyzygyDegDCert 3 G y) := by
  intro y
  refine ⟨fun cert => ?_⟩
  let c3 : SyzygyDeg3Cert G y := syzygyDegD3ToSyzygyDeg3 cert
  have hmem : (c3.mu, c3.linMul) ∈ LinearMap.ker (deg3HighMap G) := by
    rw [LinearMap.mem_ker]
    ext p
    · exact c3.hDeg2 p.1.1 p.1.2 ((mem_upperPairs p.1).mp p.2)
    · have hlt := (mem_upperTriples p.1).mp p.2
      exact c3.hDeg3 p.1.1 p.1.2.1 p.1.2.2 hlt.1 hlt.2
  rw [hker, Submodule.mem_bot] at hmem
  have hmu0 : c3.mu = 0 := congrArg Prod.fst hmem
  have hc0 : ∑ i : Fin N, c3.mu i * (G.constBit i + y i) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [hmu0]; simp
  exact absurd (hc0.symm.trans c3.hConst) (by decide)

/-- **Guaranteed Non-Trivial `K_{≥ 2}(G)` Above `m * (m - 1) / 6` (`deg3HighMap_ker_ne_bot_of_gt`):**
Whenever `m * (m - 1) < 6 * N` (equivalently `C(m, 3) + C(m, 2) < N * (m + 1)`), `deg3HighMap G`
MUST have a nonzero kernel vector (`K_{≥ 2}(G) ≠ ⊥`)! -/
theorem deg3HighMap_ker_ne_bot_of_gt {m N : ℕ} (G : QuadPrinter m N)
    (hN : m.choose 2 + m.choose 3 < N * (m + 1)) :
    LinearMap.ker (deg3HighMap G) ≠ ⊥ := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (deg3HighMap G)
  have hdom : Module.finrank (ZMod 2) ((Fin N → ZMod 2) × (Fin N → Fin m → ZMod 2)) =
      N * (m + 1) := by
    rw [Module.finrank_prod]
    have h1 : Module.finrank (ZMod 2) (Fin N → ZMod 2) = N := by simp
    have h2 : Module.finrank (ZMod 2) (Fin N → Fin m → ZMod 2) = N * m := by
      rw [Module.finrank_pi_fintype]
      simp
    rw [h1, h2]
    ring
  have hcod_triples : (upperTriples m).card = m.choose 3 := by
    have hbij : (upperTriples m).card = ((Finset.univ : Finset (Fin m)).powersetCard 3).card := by
      refine Finset.card_bij (fun t _ => ({t.1, t.2.1, t.2.2} : Finset (Fin m))) ?_ ?_ ?_
      · intro t ht
        have hlt := (mem_upperTriples t).mp ht
        rw [Finset.mem_powersetCard]
        refine ⟨Finset.subset_univ _, ?_⟩
        have hnot : t.1 ∉ ({t.2.1, t.2.2} : Finset (Fin m)) := by
          simp [ne_of_lt hlt.1, ne_of_lt (hlt.1.trans hlt.2)]
        rw [Finset.card_insert_of_notMem hnot, Finset.card_pair (ne_of_lt hlt.2)]
      · intro t₁ ht₁ t₂ ht₂ hEq
        have h1 := (mem_upperTriples t₁).mp ht₁
        have h2 := (mem_upperTriples t₂).mp ht₂
        have hmin : t₁.1 = t₂.1 := by
          have hm1 : t₁.1 ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Finset (Fin m)) := hEq ▸ (by simp)
          have hm2 : t₂.1 ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Finset (Fin m)) := hEq.symm ▸ (by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
          have hle1 : t₂.1 ≤ t₁.1 := by
            rcases hm1 with h | h | h
            · rw [h]
            · rw [h]; exact le_of_lt h2.1
            · rw [h]; exact le_of_lt (h2.1.trans h2.2)
          have hle2 : t₁.1 ≤ t₂.1 := by
            rcases hm2 with h | h | h
            · rw [h]
            · rw [h]; exact le_of_lt h1.1
            · rw [h]; exact le_of_lt (h1.1.trans h1.2)
          exact le_antisymm hle2 hle1
        have hmax : t₁.2.2 = t₂.2.2 := by
          have hm1 : t₁.2.2 ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Finset (Fin m)) := hEq ▸ (by simp)
          have hm2 : t₂.2.2 ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Finset (Fin m)) := hEq.symm ▸ (by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
          have hle1 : t₁.2.2 ≤ t₂.2.2 := by
            rcases hm1 with h | h | h
            · rw [h]; exact le_of_lt (h2.1.trans h2.2)
            · rw [h]; exact le_of_lt h2.2
            · rw [h]
          have hle2 : t₂.2.2 ≤ t₁.2.2 := by
            rcases hm2 with h | h | h
            · rw [h]; exact le_of_lt (h1.1.trans h1.2)
            · rw [h]; exact le_of_lt h1.2
            · rw [h]
          exact le_antisymm hle1 hle2
        have hmid : t₁.2.1 = t₂.2.1 := by
          have hm1 : t₁.2.1 ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Finset (Fin m)) := hEq ▸ (by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm1
          rcases hm1 with heq | heq | heq
          · rw [← hmin] at heq; exact absurd heq (ne_of_gt h1.1)
          · exact heq
          · rw [← hmax] at heq; exact absurd heq (ne_of_lt h1.2)
        exact Prod.ext hmin (Prod.ext hmid hmax)
      · intro S hS
        obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp (Finset.mem_powersetCard.mp hS).2
        have hsort : ∃ u v w : Fin m, u < v ∧ v < w ∧ ({u, v, w} : Finset (Fin m)) = {a, b, c} := by
          rcases lt_or_gt_of_ne hab with h1 | h1 <;>
          rcases lt_or_gt_of_ne hac with h2 | h2 <;>
          rcases lt_or_gt_of_ne hbc with h3 | h3
          · exact ⟨a, b, c, h1, h3, rfl⟩
          · exact ⟨a, c, b, h2, h3, by ext z; simp; tauto⟩
          · exact (lt_asymm (h1.trans h3) h2).elim
          · exact ⟨c, a, b, h2, h1, by ext z; simp; tauto⟩
          · exact ⟨b, a, c, h1, h2, by ext z; simp; tauto⟩
          · exact (lt_asymm (h3.trans h1) h2).elim
          · exact ⟨b, c, a, h3, h2, by ext z; simp; tauto⟩
          · exact ⟨c, b, a, h3, h1, by ext z; simp; tauto⟩
        obtain ⟨u, v, w, huv, hvw, hEq⟩ := hsort
        exact ⟨(u, v, w), (mem_upperTriples _).mpr ⟨huv, hvw⟩, hEq⟩
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hrange : Module.finrank (ZMod 2) (LinearMap.range (deg3HighMap G)) ≤
      m.choose 2 + m.choose 3 := by
    calc Module.finrank (ZMod 2) (LinearMap.range (deg3HighMap G))
        ≤ Module.finrank (ZMod 2) ((upperPairs m → ZMod 2) × (upperTriples m → ZMod 2)) :=
          Submodule.finrank_le _
      _ = Fintype.card (upperPairs m) + Fintype.card (upperTriples m) := by
          rw [Module.finrank_prod]; simp
      _ = m.choose 2 + m.choose 3 := by
          rw [Fintype.card_coe, Fintype.card_coe, card_upperPairs, hcod_triples]
  intro hbot
  rw [hdom, hbot, finrank_bot, add_zero] at hrn
  omega

/-- **Single-`AND` `x² = x` Degree-Annihilation & Shared-Vertex Wedge Cancellation Theorem
(`singleQuad_annihilator_and_wedge_deg_le_two`):**
Explains Sketch 14's sub-quadratic `Θ(m^{1.5})` phase transition on sparse `Goldreich4`/`Goldreich5`
vs. `Θ(m²)` on `DenseQuad` (and why `D = 4` holds through `m ≈ 28` before crashing at `m = 36`!):
1. On ANY single-`AND` gate `g = L(x) + x_c x_d` (`deg L ≤ 1`), multiplying by `x_c` OR `x_d`
   keeps degree **`≤ 2`** (zero degree-3 leakage!), and `(1 + x_c) * g = (1 + x_c) * L` kills the
   quadratic `AND` term completely;
2. For ANY pair of single-`AND` gates `g₁ = L₁ + x_u x_v` and `g₂ = L₂ + x_u x_w` sharing a
   vertex `u` (an `AND`-wedge!), the degree-3 combination **`x_w * g₁ + x_v * g₂`** cancels the
   degree-3 monomial `x_u x_v x_w` identically and drops straight into **degree `≤ 2`**! -/
theorem singleQuad_annihilator_and_wedge_deg_le_two {m : ℕ}
    (L₁ L₂ : BoolPoly m) (hL₁ : L₁.deg ≤ 1) (hL₂ : L₂.deg ≤ 1)
    (u v w : Fin m) :
    let g₁ : BoolPoly m := L₁ + BoolPoly.var u * BoolPoly.var v
    let g₂ : BoolPoly m := L₂ + BoolPoly.var u * BoolPoly.var w
    (BoolPoly.var u * g₁).deg ≤ 2 ∧
    (BoolPoly.var v * g₁).deg ≤ 2 ∧
    (1 + BoolPoly.var u) * g₁ = (1 + BoolPoly.var u) * L₁ ∧
    (BoolPoly.var w * g₁ + BoolPoly.var v * g₂).deg ≤ 2 := by
  intro g₁ g₂
  have h1 : BoolPoly.var u * g₁ = BoolPoly.var u * L₁ + BoolPoly.var u * BoolPoly.var v := by
    dsimp [g₁]
    calc BoolPoly.var u * (L₁ + BoolPoly.var u * BoolPoly.var v)
        = BoolPoly.var u * L₁ + (BoolPoly.var u * BoolPoly.var u) * BoolPoly.var v := by ring
      _ = BoolPoly.var u * L₁ + BoolPoly.var u * BoolPoly.var v := by rw [BoolPoly.var_mul_self]
  have h2 : BoolPoly.var v * g₁ = BoolPoly.var v * L₁ + BoolPoly.var u * BoolPoly.var v := by
    dsimp [g₁]
    calc BoolPoly.var v * (L₁ + BoolPoly.var u * BoolPoly.var v)
        = BoolPoly.var v * L₁ + BoolPoly.var u * (BoolPoly.var v * BoolPoly.var v) := by ring
      _ = BoolPoly.var v * L₁ + BoolPoly.var u * BoolPoly.var v := by rw [BoolPoly.var_mul_self]
  have h3 : (1 + BoolPoly.var u) * g₁ = (1 + BoolPoly.var u) * L₁ := by
    dsimp [g₁]
    have hkill : (1 + BoolPoly.var u) * (BoolPoly.var u * BoolPoly.var v) = 0 := by
      calc (1 + BoolPoly.var u) * (BoolPoly.var u * BoolPoly.var v)
          = (BoolPoly.var u + BoolPoly.var u * BoolPoly.var u) * BoolPoly.var v := by ring
        _ = (BoolPoly.var u + BoolPoly.var u) * BoolPoly.var v := by rw [BoolPoly.var_mul_self]
        _ = 0 := by rw [BoolPoly.add_self, zero_mul]
    rw [mul_add, hkill, add_zero]
  have h4 : BoolPoly.var w * g₁ + BoolPoly.var v * g₂ =
      BoolPoly.var w * L₁ + BoolPoly.var v * L₂ := by
    dsimp [g₁, g₂]
    calc BoolPoly.var w * (L₁ + BoolPoly.var u * BoolPoly.var v) +
          BoolPoly.var v * (L₂ + BoolPoly.var u * BoolPoly.var w)
        = BoolPoly.var w * L₁ + BoolPoly.var v * L₂ +
          (BoolPoly.var u * BoolPoly.var v * BoolPoly.var w +
            BoolPoly.var u * BoolPoly.var v * BoolPoly.var w) := by ring
      _ = BoolPoly.var w * L₁ + BoolPoly.var v * L₂ := by rw [BoolPoly.add_self, add_zero]
  have hdeg_vl : ∀ (a : Fin m) (L : BoolPoly m), L.deg ≤ 1 → (BoolPoly.var a * L).deg ≤ 2 := by
    intro a L hL
    have := BoolPoly.deg_mul_le (BoolPoly.var a) L
    simp only [BoolPoly.deg_var] at this
    omega
  have hdeg_vv : ∀ (a b : Fin m), (BoolPoly.var a * BoolPoly.var b).deg ≤ 2 := by
    intro a b
    have := BoolPoly.deg_mul_le (BoolPoly.var a) (BoolPoly.var b)
    simp only [BoolPoly.deg_var] at this
    omega
  refine ⟨?_, ?_, h3, ?_⟩
  · rw [h1]; exact le_trans (BoolPoly.deg_add_le _ _) (max_le (hdeg_vl u L₁ hL₁) (hdeg_vv u v))
  · rw [h2]; exact le_trans (BoolPoly.deg_add_le _ _) (max_le (hdeg_vl v L₁ hL₁) (hdeg_vv u v))
  · rw [h4]; exact le_trans (BoolPoly.deg_add_le _ _) (max_le (hdeg_vl w L₁ hL₁) (hdeg_vl v L₂ hL₂))

/-! ## Section 3 — Dual Pseudo-Expectation Soundness, Strict `D = 2 < D = 3 < D = 4` Hierarchy & Unconditional `Ω(m)` Lower Bounds -/

/-! ### 3A. Universal Dual Pseudo-Expectation (`DualLinear` & `syzygyDegD_impossible_of_pseudoExp`) -/

/-- A `ZMod 2`-linear functional on `BoolPoly m` specified directly by its values on Boolean-ring
monomials `S : Finset (Fin m)`. -/
structure DualLinear (m : ℕ) where
  evalMon : Finset (Fin m) → ZMod 2

/-- Evaluate a `DualLinear m` functional on any `p : BoolPoly m` by summing over `p.supp`. -/
def DualLinear.eval {m : ℕ} (E : DualLinear m) (p : BoolPoly m) : ZMod 2 :=
  ∑ S ∈ p.supp, E.evalMon S

theorem DualLinear.eval_eq_univ_sum {m : ℕ} (E : DualLinear m) (p : BoolPoly m) :
    E.eval p = ∑ S : Finset (Fin m), p.coeff S * E.evalMon S := by
  unfold DualLinear.eval
  rw [← Finset.sum_subset (Finset.subset_univ p.supp)]
  · refine Finset.sum_congr rfl fun S hS => by simp [BoolPoly.coeff, hS]
  · intro S _ hS; simp [BoolPoly.coeff, hS]

@[simp] theorem DualLinear.eval_zero {m : ℕ} (E : DualLinear m) : E.eval 0 = 0 := by
  simp [DualLinear.eval]

@[simp] theorem DualLinear.eval_one {m : ℕ} (E : DualLinear m) : E.eval 1 = E.evalMon ∅ := by
  simp [DualLinear.eval]

@[simp] theorem DualLinear.eval_monomial {m : ℕ} (E : DualLinear m) (S : Finset (Fin m)) :
    E.eval (BoolPoly.monomial S) = E.evalMon S := by
  simp [DualLinear.eval, BoolPoly.monomial]

@[simp] theorem DualLinear.eval_add {m : ℕ} (E : DualLinear m) (p q : BoolPoly m) :
    E.eval (p + q) = E.eval p + E.eval q := by
  rw [eval_eq_univ_sum, eval_eq_univ_sum, eval_eq_univ_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => by rw [BoolPoly.coeff_add, add_mul]

@[simp] theorem DualLinear.eval_sum {m : ℕ} {ι : Type*} (E : DualLinear m) (s : Finset ι)
    (f : ι → BoolPoly m) :
    E.eval (∑ i ∈ s, f i) = ∑ i ∈ s, E.eval (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, eval_add, ih]

/-- **Universal Dual Pseudo-Expectation Obstruction (`syzygyDegD_impossible_of_pseudoExp`):**
If there exists a `ZMod 2`-linear functional `E : DualLinear m` satisfying `E.evalMon ∅ = 1` and
annihilating EVERY Macaulay shift `monomial S * pinPoly G y i` with `S.card + 2 ≤ D`, then:
1. `IsEmpty (SyzygyDegDCert D G y)` (NO degree-`D` Boolean-ring syzygy exists!);
2. Every `BeamAvoidFloor.SplitBranchTree G y` requires depth `D < t.depth + 2` (i.e. `D - 1 ≤ depth`);
3. Every hybrid `SplitBranchSyzygyTree D₀ G y` requires `D < D₀ + t.depth`! -/
theorem syzygyDegD_impossible_of_pseudoExp {D m N : ℕ} {G : QuadPrinter m N} {y : Fin N → ZMod 2}
    (E : DualLinear m)
    (hOne : E.evalMon ∅ = 1)
    (hAnn : ∀ (i : Fin N) (S : Finset (Fin m)), S.card + 2 ≤ D →
      E.eval (BoolPoly.monomial S * pinPoly G y i) = 0) :
    IsEmpty (SyzygyDegDCert D G y) ∧
    (∀ t : SplitBranchTree G y, D < t.depth + 2) ∧
    (∀ (D₀ : ℕ) (t : SplitBranchSyzygyTree D₀ G y), D < D₀ + t.depth) := by
  have hEmpty : IsEmpty (SyzygyDegDCert D G y) := by
    refine ⟨fun cert => ?_⟩
    have hE1 : E.eval (∑ i : Fin N, cert.q i * pinPoly G y i) = 1 := by
      rw [cert.hSum, DualLinear.eval_one, hOne]
    have hE0 : E.eval (∑ i : Fin N, cert.q i * pinPoly G y i) = 0 := by
      rw [DualLinear.eval_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [BoolPoly.eq_sum_monomial (cert.q i), Finset.sum_mul, DualLinear.eval_sum]
      refine Finset.sum_eq_zero fun S hS => ?_
      exact hAnn i S (le_trans (Nat.add_le_add_right (BoolPoly.card_le_deg hS) 2) (cert.hDeg i))
    exact absurd (hE0.symm.trans hE1) (by decide)
  refine ⟨hEmpty, ?_, ?_⟩
  · intro t
    by_contra hle
    have hD : t.depth + 2 ≤ D := by omega
    exact hEmpty.false ((splitBranchTree_to_syzygyDegDCert t).mono hD)
  · intro D₀ t
    by_contra hle
    have hD : D₀ + t.depth ≤ D := by omega
    exact hEmpty.false ((splitBranchSyzygyTree_to_syzygyDegDCert t).mono hD)

/-! ### 3B. Strict Kernel-Checked Hierarchy `D = 2 < D = 3 < D = 4` on Stretching 1-Resilient `Goldreich4` -/

/-- Explicit stretching (`m = 6, N = 7 = m + 1`) 1-resilient `Goldreich4` specification discovered
in Sketch 14 (`seed = 2413`) with pairwise-distinct 4-wire supports and pairwise-distinct quadratic
pairs:
- Pin 0: `x₃ + x₅ + x₁ x₂` (`y₀ = 0`)
- Pin 1: `x₂ + x₅ + x₁ x₄` (`y₁ = 0`)
- Pin 2: `x₃ + x₅ + x₀ x₄` (`y₂ = 1`)
- Pin 3: `x₂ + x₃ + x₄ x₅` (`y₃ = 1`)
- Pin 4: `x₁ + x₅ + x₂ x₃` (`y₄ = 1`)
- Pin 5: `x₂ + x₅ + x₁ x₃` (`y₅ = 0`)
- Pin 6: `x₃ + x₅ + x₀ x₁` (`y₆ = 0`). -/
def sepDeg4Goldreich4Spec : Goldreich4Spec 6 7 4 where
  constBit := ![0, 0, 0, 0, 0, 0, 0]
  a₁ := ![3, 2, 3, 2, 1, 2, 3]
  a₂ := ![5, 5, 5, 3, 5, 5, 5]
  b := ![1, 1, 0, 4, 2, 1, 0]
  c := ![2, 4, 4, 5, 3, 3, 1]
  hDistinct := by decide
  hQuadDistinct := by decide
  hQuadDeg := by decide

/-- Underlying `QuadPrinter 6 7` of the concrete `D = 3 < D = 4` `Goldreich4` separation instance. -/
def sepDeg4Goldreich4 : QuadPrinter 6 7 := sepDeg4Goldreich4Spec.toPrinter

/-- Target bitstring `y = (0, 0, 1, 1, 1, 0, 0)` avoided by `sepDeg4Goldreich4`. -/
def sepDeg4Target : Fin 7 → ZMod 2 := ![0, 0, 1, 1, 1, 0, 0]

/-- **Zero `SyzygyDegDCert 2` (`BeamNull`) on `sepDeg4Goldreich4` for ALL `2^7` targets:**
All 7 quadratic pairs are pairwise distinct! -/
theorem sepDeg4Goldreich4_no_deg2 (y : Fin 7 → ZMod 2) :
    IsEmpty (SyzygyDegDCert 2 sepDeg4Goldreich4 y) := by
  refine ⟨fun cert => ?_⟩
  let bcert : BeamNullCert sepDeg4Goldreich4 y := syzygyDeg2ToBeamNull cert
  have hv : ∀ i : Fin 7, bcert.v i = 0 := by
    intro i
    have hpair : ∀ k : Fin 7,
        sepDeg4Goldreich4.quad k (sepDeg4Goldreich4Spec.b i) (sepDeg4Goldreich4Spec.c i) =
          if k = i then 1 else 0 := by
      intro k; revert i k; decide
    have hlt : sepDeg4Goldreich4Spec.b i < sepDeg4Goldreich4Spec.c i := by
      revert i; decide
    have hsum0 := bcert.hQuad (sepDeg4Goldreich4Spec.b i) (sepDeg4Goldreich4Spec.c i) hlt
    simp_rw [hpair] at hsum0
    simpa using hsum0
  have h0 : ∑ i : Fin 7, bcert.v i * (sepDeg4Goldreich4.constBit i + y i) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [hv i, zero_mul]
  exact absurd (h0.symm.trans bcert.hMismatch) (by decide)

/-- Explicit 21-monomial dual pseudo-expectation `sepDeg4DualE : DualLinear 6` certifying
`IsEmpty (SyzygyDegDCert 3 sepDeg4Goldreich4 sepDeg4Target)` in milliseconds via `decide`! -/
def sepDeg4DualSupp : Finset (Finset (Fin 6)) :=
  { ∅, {0}, {1}, {5},
    {0, 1}, {0, 3}, {1, 2}, {1, 3}, {1, 4}, {2, 3}, {3, 4}, {4, 5},
    {0, 1, 2}, {0, 1, 5}, {0, 2, 4}, {1, 2, 5}, {1, 3, 4}, {1, 3, 5},
    {1, 4, 5}, {2, 4, 5}, {3, 4, 5} }

def sepDeg4DualE : DualLinear 6 where
  evalMon S := if S ∈ sepDeg4DualSupp then 1 else 0

/-- **Degree-3 Syzygy Impossibility on `sepDeg4Goldreich4` (`sepDeg4Goldreich4_no_deg3`):**
NO `SyzygyDegDCert 3 sepDeg4Goldreich4 sepDeg4Target` (hence NO `SyzygyDeg3Cert` AND NO depth-`≤ 1`
`SplitBranchTree`) exists! Kernel-checked via `sepDeg4DualE`! -/
theorem sepDeg4Goldreich4_no_deg3 :
    IsEmpty (SyzygyDegDCert 3 sepDeg4Goldreich4 sepDeg4Target) ∧
    (∀ t : SplitBranchTree sepDeg4Goldreich4 sepDeg4Target, 2 ≤ t.depth) := by
  have hOne : sepDeg4DualE.evalMon ∅ = 1 := by decide
  have hAnn : ∀ (i : Fin 7) (S : Finset (Fin 6)), S.card + 2 ≤ 3 →
      sepDeg4DualE.eval (BoolPoly.monomial S * pinPoly sepDeg4Goldreich4 sepDeg4Target i) = 0 := by
    decide
  have h := syzygyDegD_impossible_of_pseudoExp sepDeg4DualE hOne hAnn
  exact ⟨h.1, fun t => by have := h.2.1 t; omega⟩

/-- **Explicit 4-Pin, 11-Monomial Kernel-Checked `SyzygyDegDCert 4` on `sepDeg4Goldreich4`:**
- `q₀ = x₁ + x₂ + x₁ x₄`
- `q₁ = x₂ + x₃ + x₅ + x₀ x₄`
- `q₂ = x₁ + x₂ + x₅`
- `q₄ = 1`
- `q₃ = q₅ = q₆ = 0`. -/
def sepDeg4Goldreich4_deg4 : SyzygyDegDCert 4 sepDeg4Goldreich4 sepDeg4Target where
  q i :=
    match i.val with
    | 0 => ⟨{{1}, {2}, {1, 4}}⟩
    | 1 => ⟨{{2}, {3}, {5}, {0, 4}}⟩
    | 2 => ⟨{{1}, {2}, {5}}⟩
    | 4 => 1
    | _ => 0
  hDeg := by decide
  hSum := by decide

/-- **STRICT `D = 2 < D = 3 < D = 4` HIERARCHY ON STRETCHING 1-RESILIENT `Goldreich4` PRINTERS
(`goldreich4_strict_syzygy_hierarchy`):**
1. **`D = 2 ⊂neq D = 3`** on `sepGoldreich4 : QuadPrinter 5 6` (`N = m + 1`):
   `∀ y, IsEmpty (SyzygyDegDCert 2 sepGoldreich4 y)` yet `Nonempty (SyzygyDegDCert 3 sepGoldreich4 sepTarget)`;
2. **`D = 3 ⊂neq D = 4`** on `sepDeg4Goldreich4 : QuadPrinter 6 7` (`N = m + 1`):
   `∀ y, IsEmpty (SyzygyDegDCert 2 sepDeg4Goldreich4 y)` AND
   `IsEmpty (SyzygyDegDCert 3 sepDeg4Goldreich4 sepDeg4Target)` yet
   `Nonempty (SyzygyDegDCert 4 sepDeg4Goldreich4 sepDeg4Target)`, certifying both `Avoids` and
   `RangeAvoidance.AvoidsRange`! -/
theorem goldreich4_strict_syzygy_hierarchy :
    ((∀ y : Fin 6 → ZMod 2, IsEmpty (SyzygyDegDCert 2 sepGoldreich4 y)) ∧
      Nonempty (SyzygyDegDCert 3 sepGoldreich4 sepTarget)) ∧
    ((∀ y : Fin 7 → ZMod 2, IsEmpty (SyzygyDegDCert 2 sepDeg4Goldreich4 y)) ∧
      IsEmpty (SyzygyDegDCert 3 sepDeg4Goldreich4 sepDeg4Target) ∧
      Nonempty (SyzygyDegDCert 4 sepDeg4Goldreich4 sepDeg4Target) ∧
      sepDeg4Goldreich4.Avoids sepDeg4Target ∧
      AvoidsRange (quadPrinterToBoolCircuit sepDeg4Goldreich4)
        (fun i => f2ToBool (sepDeg4Target i))) := by
  have h2_sep : ∀ y : Fin 6 → ZMod 2, IsEmpty (SyzygyDegDCert 2 sepGoldreich4 y) := fun y =>
    ⟨fun c => (sepGoldreich4_no_beamNull y).false (syzygyDeg2ToBeamNull c)⟩
  have hAv4 : sepDeg4Goldreich4.Avoids sepDeg4Target := syzygyDegDCert_sound sepDeg4Goldreich4_deg4
  exact ⟨⟨h2_sep, ⟨syzygyDeg3ToSyzygyDegD sepGoldreich4_syzygyDeg3⟩⟩,
    ⟨sepDeg4Goldreich4_no_deg2, sepDeg4Goldreich4_no_deg3.1, ⟨sepDeg4Goldreich4_deg4⟩,
     hAv4, (quadPrinter_avoids_iff_avoidsRange sepDeg4Goldreich4 sepDeg4Target).mp hAv4⟩⟩

/-! ### 3C. Unconditional `Ω(m)` Active-Pin Support Lower Bound on Expanding `Goldreich4` -/

/-- Any subset `U` of at most `s_max` pins in a `(s_max, 23/8)` boundary-expanding `Goldreich4`
printer is 100% locally satisfiable against EVERY target `y`! -/
theorem goldreich4_small_subset_satisfiable {m N Δ_Q s_max : ℕ}
    (spec : Goldreich4Spec m N Δ_Q) (hExp : IsGoldreich4BoundaryExpander spec s_max)
    (y : Fin N → ZMod 2) (U : Finset (Fin N)) (hU : U.card ≤ s_max) :
    ∃ x : Fin m → ZMod 2, ∀ i ∈ U, spec.toPrinter.eval x i = y i := by
  have hUniq : ∀ W : Finset (Fin N), W ⊆ U → 1 ≤ W.card →
      W.card < (spec.uniqueVars W \ (∅ : Finset (Fin m))).card := by
    intro W hWU hW1
    have hWle : W.card ≤ s_max := le_trans (Finset.card_le_card hWU) hU
    have hexp := hExp W hW1 hWle
    have hdc := uniqueVars_sdiff_lower spec W ∅
    simp only [Finset.sdiff_empty] at hdc ⊢
    omega
  obtain ⟨x, _, hsat⟩ := goldreich4_peel_satisfy spec ∅ y (fun _ => 0) U hUniq
  exact ⟨x, hsat⟩

/-- **Unconditional `Ω(m)` Active-Pin Support Floor on Expanding `Goldreich4`
(`goldreich4_expander_syzygy_support_lower`):**
On ANY `(s_max, 23/8)` boundary-expanding `Goldreich4` printer, EVERY `SyzygyDegDCert D` (of ANY
degree `D`!) refuting ANY target `y` MUST activate strictly more than `s_max` output pins! -/
theorem goldreich4_expander_syzygy_support_lower {D m N Δ_Q s_max : ℕ}
    (spec : Goldreich4Spec m N Δ_Q) (hExp : IsGoldreich4BoundaryExpander spec s_max)
    (y : Fin N → ZMod 2) (cert : SyzygyDegDCert D spec.toPrinter y) :
    s_max < cert.activePins.card := by
  by_contra hle
  push Not at hle
  obtain ⟨x, hsat⟩ := goldreich4_small_subset_satisfiable spec hExp y cert.activePins hle
  have h1 := congrArg (BoolPoly.eval x) cert.hSum
  rw [BoolPoly.eval_sum, BoolPoly.eval_one] at h1
  have h0 : (∑ i : Fin N, (cert.q i * pinPoly spec.toPrinter y i).eval x) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hact : i ∈ cert.activePins
    · rw [BoolPoly.eval_mul, eval_pinPoly, hsat i hact, f2_add_self, mul_zero]
    · have hq0 : cert.q i = 0 := by
        simp only [SyzygyDegDCert.activePins, Finset.mem_filter, Finset.mem_univ, true_and,
          not_not] at hact
        exact hact
      rw [hq0, zero_mul, BoolPoly.eval_zero]
  rw [h0] at h1
  exact absurd h1 (by decide)

/-- **Non-Vacuous Existence of the `Ω(m)` Active-Pin Syzygy Support Wall on `Goldreich4`
(`exists_goldreich4_syzygy_support_wall`):**
For EVERY `k ≥ 20` (`m = 2 * k, N = m + 1`), there EXISTS a genuine stretching 1-resilient
`Goldreich4` printer where EVERY `SyzygyDegDCert D` (of ANY degree `D`!) for EVERY target `y`
activates strictly more than `(2 * k) / 2 ^ 92` pins! -/
theorem exists_goldreich4_syzygy_support_wall (k : ℕ) (hk : 20 ≤ k) :
    ∃ spec : Goldreich4Spec (2 * k) (2 * k + 1) 3,
      (∃ y : Fin (2 * k + 1) → ZMod 2, spec.toPrinter.Avoids y) ∧
      ∀ (D : ℕ) (y : Fin (2 * k + 1) → ZMod 2) (cert : SyzygyDegDCert D spec.toPrinter y),
        (2 * k) / 2 ^ 92 < cert.activePins.card := by
  obtain ⟨spec, hExp⟩ := exists_expanding_goldreich4_spec k hk
  refine ⟨spec, ?_, fun D y cert => goldreich4_expander_syzygy_support_lower spec hExp y cert⟩
  by_contra hno
  push Not at hno
  have hsurj : Function.Surjective spec.toPrinter.eval := fun y => by
    by_contra hnone; exact hno y (fun x hx => hnone ⟨x, hx⟩)
  have hle : Fintype.card (Fin (2 * k + 1) → ZMod 2) ≤ Fintype.card (Fin (2 * k) → ZMod 2) :=
    Fintype.card_le_of_surjective spec.toPrinter.eval hsurj
  simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card] at hle
  have hlt : 2 ^ (2 * k) < 2 ^ (2 * k + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
  omega

/-! ### 3D. Unconditional `Ω(m)` Degree Lower Bound Over `ZMod 2` on Stretching `Mod-3` Tseitin Expander `QuadPrinter`s -/

/-- Build a `QuadPrinter m N` directly from any tuple of degree-`≤ 2` `BoolPoly m` polynomials! -/
def quadPrinterOfBoolPolys {m N : ℕ} (ps : Fin N → BoolPoly m) : QuadPrinter m N where
  constBit i := (ps i).coeff ∅
  lin i a := (ps i).coeff {a}
  quad i a b := if a < b then (ps i).coeff {a, b} else 0

theorem pinPoly_quadPrinterOfBoolPolys {m N : ℕ} (ps : Fin N → BoolPoly m)
    (hdeg : ∀ i : Fin N, (ps i).deg ≤ 2) (i : Fin N) :
    pinPoly (quadPrinterOfBoolPolys ps) (fun _ => 0) i = ps i := by
  apply BoolPoly.ext_coeff
  intro S
  match hcard : S.card with
  | 0 =>
    have hS : S = ∅ := Finset.card_eq_zero.mp hcard
    subst hS
    rw [coeff_pinPoly_empty]
    simp [quadPrinterOfBoolPolys]
  | 1 =>
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard
    rw [coeff_pinPoly_singleton]
    rfl
  | 2 =>
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · rw [coeff_pinPoly_pair _ _ i hlt]
      simp [quadPrinterOfBoolPolys, hlt]
    · rw [Finset.pair_comm, coeff_pinPoly_pair _ _ i hgt]
      simp [quadPrinterOfBoolPolys, hgt]
  | k + 3 =>
    have hgt : 2 < S.card := by omega
    rw [coeff_pinPoly_of_card_gt_two _ _ i hgt]
    symm
    rw [BoolPoly.coeff_eq_zero_iff]
    intro hmem
    have hle := le_trans (BoolPoly.card_le_deg hmem) (hdeg i)
    omega

theorem eval_quadPrinterOfBoolPolys {m N : ℕ} (ps : Fin N → BoolPoly m)
    (hdeg : ∀ i : Fin N, (ps i).deg ≤ 2) (x : Fin m → ZMod 2) (i : Fin N) :
    (quadPrinterOfBoolPolys ps).eval x i = (ps i).eval x := by
  have h := eval_pinPoly (quadPrinterOfBoolPolys ps) (fun _ => 0) i x
  rw [pinPoly_quadPrinterOfBoolPolys ps hdeg i, add_zero] at h
  exact h.symm

/-- Oriented 3-regular graph on `n` vertices and `E` edges (allowing multigraphs; every
`ExpanderSpectralFloor.RegGraph (Fin n) 3` embeds directly via `reg3GraphOfRegGraph`). -/
structure Reg3Graph (n E : ℕ) where
  src : Fin E → Fin n
  dst : Fin E → Fin n
  hNe : ∀ e : Fin E, src e ≠ dst e
  inc : Fin n → Fin 3 → Fin E
  hIncInj : ∀ w : Fin n, Function.Injective (inc w)
  hIncIff : ∀ (w : Fin n) (e : Fin E), (∃ t : Fin 3, inc w t = e) ↔ (src e = w ∨ dst e = w)

namespace Reg3Graph

/-- Oriented incidence sign `+1` at `src e`, `-1` at `dst e`, and `0` elsewhere in `ZMod 3`. -/
def edgeSign {n E : ℕ} (H : Reg3Graph n E) (w : Fin n) (e : Fin E) : ZMod 3 :=
  (if H.src e = w then 1 else 0) - (if H.dst e = w then 1 else 0)

/-- Local `Mod 3` divergence at vertex `w` of an edge assignment `z : Fin E → ZMod 3`. -/
def vertexSum {n E : ℕ} (H : Reg3Graph n E) (z : Fin E → ZMod 3) (w : Fin n) : ZMod 3 :=
  ∑ t : Fin 3, H.edgeSign w (H.inc w t) * z (H.inc w t)

theorem vertexSum_eq_univ {n E : ℕ} (H : Reg3Graph n E) (z : Fin E → ZMod 3) (w : Fin n) :
    H.vertexSum z w = ∑ e : Fin E, H.edgeSign w e * z e := by
  unfold vertexSum
  let S : Finset (Fin E) := Finset.univ.image (H.inc w)
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · rw [Finset.sum_image (fun t₁ _ t₂ _ h => H.hIncInj w h)]
  · intro e _ he
    have hnot : ¬ (H.src e = w ∨ H.dst e = w) := by
      rw [← H.hIncIff w e]
      rintro ⟨t, rfl⟩
      exact he (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩)
    push Not at hnot
    simp [edgeSign, hnot.1, hnot.2]

/-- Global `Mod 3` flux conservation: summing `H.vertexSum z w` over all vertices cancels every
edge `+z_e - z_e = 0` identically! -/
theorem sum_vertexSum_eq_zero {n E : ℕ} (H : Reg3Graph n E) (z : Fin E → ZMod 3) :
    ∑ w : Fin n, H.vertexSum z w = 0 := by
  simp_rw [vertexSum_eq_univ]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun e _ => ?_
  simp only [edgeSign, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sub_self]

/-- Edge boundary `cutEdges H U`: all edges having exactly one endpoint in `U`. -/
def cutEdges {n E : ℕ} (H : Reg3Graph n E) (U : Finset (Fin n)) : Finset (Fin E) :=
  Finset.univ.filter fun e => (H.src e ∈ U ∧ H.dst e ∉ U) ∨ (H.src e ∉ U ∧ H.dst e ∈ U)

/-- Cheeger edge expansion on `H`: every cut `1 ≤ |U| ≤ n / 2` has `c_num * |U| ≤ c_den * |cutEdges H U|`. -/
def IsEdgeExpander {n E : ℕ} (H : Reg3Graph n E) (c_num c_den : ℕ) : Prop :=
  0 < c_num ∧ 0 < c_den ∧
  ∀ U : Finset (Fin n), 1 ≤ U.card → U.card ≤ n / 2 →
    c_num * U.card ≤ c_den * (H.cutEdges U).card

/-- Reachability in the edge-deleted graph `H \ S`. -/
inductive ReachAvoid {n E : ℕ} (H : Reg3Graph n E) (S : Finset (Fin E)) : Fin n → Fin n → Prop where
  | refl (w : Fin n) : ReachAvoid H S w w
  | step {w₁ w₂ w₃ : Fin n} (e : Fin E) (he : e ∉ S)
      (hend : (H.src e = w₁ ∧ H.dst e = w₂) ∨ (H.src e = w₂ ∧ H.dst e = w₁))
      (hrest : ReachAvoid H S w₂ w₃) : ReachAvoid H S w₁ w₃

theorem ReachAvoid.trans {n E : ℕ} {H : Reg3Graph n E} {S : Finset (Fin E)}
    {a b c : Fin n} (h₁ : ReachAvoid H S a b) (h₂ : ReachAvoid H S b c) :
    ReachAvoid H S a c := by
  induction h₁ with
  | refl _ => exact h₂
  | step e he hend _ ih => exact .step e he hend (ih h₂)

theorem ReachAvoid.symm {n E : ℕ} {H : Reg3Graph n E} {S : Finset (Fin E)}
    {a b : Fin n} (h : ReachAvoid H S a b) : ReachAvoid H S b a := by
  induction h with
  | refl w => exact .refl w
  | step e he hend _ ih =>
    have hend' : (H.src e = _ ∧ H.dst e = _) ∨ (H.src e = _ ∧ H.dst e = _) := hend.symm
    exact ih.trans (.step e he hend' (.refl _))

theorem ReachAvoid.mono_sdiff {n E : ℕ} {H : Reg3Graph n E} {S₁ S₂ : Finset (Fin E)}
    (hsub : S₁ ⊆ S₂) {a b : Fin n} (h : ReachAvoid H S₂ a b) : ReachAvoid H S₁ a b := by
  induction h with
  | refl w => exact .refl w
  | step e he hend _ ih => exact .step e (fun h1 => he (hsub h1)) hend ih

/-- Connected component of `v` in `H \ S`. -/
noncomputable def comp {n E : ℕ} (H : Reg3Graph n E) (S : Finset (Fin E)) (v : Fin n) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun w => ReachAvoid H S v w

theorem mem_comp {n E : ℕ} (H : Reg3Graph n E) (S : Finset (Fin E)) (v w : Fin n) :
    w ∈ H.comp S v ↔ ReachAvoid H S v w := by
  classical
  simp [comp]

theorem self_mem_comp {n E : ℕ} (H : Reg3Graph n E) (S : Finset (Fin E)) (v : Fin n) :
    v ∈ H.comp S v :=
  (mem_comp H S v v).mpr (.refl v)

theorem comp_eq_of_mem {n E : ℕ} (H : Reg3Graph n E) (S : Finset (Fin E)) {v w : Fin n}
    (h : w ∈ H.comp S v) : H.comp S w = H.comp S v := by
  have hr : ReachAvoid H S v w := (mem_comp H S v w).mp h
  ext u
  rw [mem_comp, mem_comp]
  exact ⟨fun hu => hr.trans hu, fun hu => hr.symm.trans hu⟩

theorem comp_subset_of_subset {n E : ℕ} (H : Reg3Graph n E) {S₁ S₂ : Finset (Fin E)}
    (hsub : S₁ ⊆ S₂) (v : Fin n) : H.comp S₂ v ⊆ H.comp S₁ v := fun w hw =>
  (mem_comp H S₁ v w).mpr (ReachAvoid.mono_sdiff hsub ((mem_comp H S₂ v w).mp hw))

theorem cutEdges_subset_of_closed {n E : ℕ} (H : Reg3Graph n E) (S : Finset (Fin E))
    (U : Finset (Fin n)) (hclosed : ∀ u ∈ U, ∀ w : Fin n, ReachAvoid H S u w → w ∈ U) :
    H.cutEdges U ⊆ S := by
  intro e he
  by_contra hnot
  have hcut := (Finset.mem_filter.mp he).2
  rcases hcut with ⟨hs, hd⟩ | ⟨hs, hd⟩
  · exact hd (hclosed (H.src e) hs (H.dst e) (.step e hnot (Or.inl ⟨rfl, rfl⟩) (.refl _)))
  · exact hs (hclosed (H.dst e) hd (H.src e) (.step e hnot (Or.inr ⟨rfl, rfl⟩) (.refl _)))

/-- **Giant-Component Uniqueness:** Any two vertices with `H \ S`-components of size `> n / 2`
are mutually reachable in `H \ S`! -/
theorem giant_comp_reach {n E : ℕ} (H : Reg3Graph n E) (S : Finset (Fin E)) {v₁ v₂ : Fin n}
    (h₁ : n / 2 < (H.comp S v₁).card) (h₂ : n / 2 < (H.comp S v₂).card) :
    ReachAvoid H S v₁ v₂ := by
  by_contra hnot
  have hdisj : Disjoint (H.comp S v₁) (H.comp S v₂) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    exact hnot (((mem_comp H S v₁ w).mp hw1).trans ((mem_comp H S v₂ w).mp hw2).symm)
  have hunion : (H.comp S v₁ ∪ H.comp S v₂).card ≤ n := by
    calc (H.comp S v₁ ∪ H.comp S v₂).card
        ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
      _ = n := by simp
  rw [Finset.card_union_of_disjoint hdisj] at hunion
  omega

/-- **Cheeger Giant-Component Existence (`exists_giant_comp_of_edgeExpansion`):**
In ANY `(c_num, c_den)` edge-expander on `n ≥ 2` vertices, deleting ANY edge set `S` with
`3 * c_den * |S| < c_num * n` leaves a giant connected component of cardinality `> n / 2`! -/
theorem exists_giant_comp_of_edgeExpansion {n E c_num c_den : ℕ}
    (H : Reg3Graph n E) (hn : 2 ≤ n) (hExp : H.IsEdgeExpander c_num c_den)
    (S : Finset (Fin E)) (hS : 3 * c_den * S.card < c_num * n) :
    ∃ v : Fin n, n / 2 < (H.comp S v).card := by
  by_contra hno
  push Not at hno
  -- Every component has size `≤ n / 2`.
  have hcut_fail : ∀ U : Finset (Fin n),
      (∀ u ∈ U, ∀ w, ReachAvoid H S u w → w ∈ U) →
      1 ≤ U.card → U.card ≤ n / 2 → n ≤ 3 * U.card → False := by
    intro U hcl h1 hle h3
    have hsub : H.cutEdges U ⊆ S := H.cutEdges_subset_of_closed S U hcl
    have hcard : (H.cutEdges U).card ≤ S.card := Finset.card_le_card hsub
    have hex := hExp.2.2 U h1 hle
    have hmul : 3 * c_num * U.card ≤ 3 * c_den * S.card := by nlinarith
    have hmul2 : c_num * n ≤ 3 * c_num * U.card := by nlinarith
    omega
  -- Case 1: some component `C` has `n ≤ 3 * |C|` (and `|C| ≤ n / 2`).
  by_cases hbig : ∃ v : Fin n, n ≤ 3 * (H.comp S v).card
  · obtain ⟨v, hv⟩ := hbig
    refine hcut_fail (H.comp S v) ?_ ?_ (hno v) hv
    · intro u hu w hr
      exact (mem_comp H S v w).mpr (((mem_comp H S v u).mp hu).trans hr)
    · exact Finset.card_pos.mpr ⟨v, H.self_mem_comp S v⟩
  · -- Case 2: EVERY component has `3 * |C| < n`. Greedily union components until `n ≤ 3 * |U|`.
    push Not at hbig
    -- Induct on `|Finset.univ \ U|` to find a closed `U` with `n ≤ 3 * |U|` and `3 * |U| < 2 * n`.
    have hgrow : ∀ k : ℕ, ∀ U : Finset (Fin n),
        (∀ u ∈ U, ∀ w, ReachAvoid H S u w → w ∈ U) →
        3 * U.card < n → (Finset.univ \ U).card = k →
        ∃ W : Finset (Fin n),
          (∀ u ∈ W, ∀ w, ReachAvoid H S u w → w ∈ W) ∧ n ≤ 3 * W.card ∧ 3 * W.card < 2 * n := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro U hcl hU hk
        have hne : (Finset.univ \ U).Nonempty := by
          rw [← Finset.card_pos]
          have hUc : U.card < n := by omega
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
          omega
        obtain ⟨v, hv⟩ := hne
        have hvNot : v ∉ U := (Finset.mem_sdiff.mp hv).2
        have hdisj : Disjoint U (H.comp S v) := by
          rw [Finset.disjoint_left]
          intro w hwU hwC
          exact hvNot (hcl w hwU v ((mem_comp H S v w).mp hwC).symm)
        let U' := U ∪ H.comp S v
        have hcl' : ∀ u ∈ U', ∀ w, ReachAvoid H S u w → w ∈ U' := by
          intro u hu w hr
          rcases Finset.mem_union.mp hu with huU | huC
          · exact Finset.mem_union_left _ (hcl u huU w hr)
          · exact Finset.mem_union_right _ ((mem_comp H S v w).mpr (((mem_comp H S v u).mp huC).trans hr))
        have hcard' : U'.card = U.card + (H.comp S v).card := Finset.card_union_of_disjoint hdisj
        by_cases hreach : n ≤ 3 * U'.card
        · refine ⟨U', hcl', hreach, ?_⟩
          have hv3 := hbig v
          omega
        · push Not at hreach
          have hlt : (Finset.univ \ U').card < k := by
            rw [← hk]
            refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
            · intro x hx
              simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hx ⊢
              exact fun h => hx (Finset.mem_union_left _ h)
            · intro hEq
              have hvIn : v ∈ Finset.univ \ U := hv
              rw [← hEq] at hvIn
              exact (Finset.mem_sdiff.mp hvIn).2 (Finset.mem_union_right _ (H.self_mem_comp S v))
          exact ih _ hlt U' hcl' hreach rfl
    obtain ⟨W, hWcl, hWlo, hWhi⟩ := hgrow n ∅ (fun _ h => (Finset.notMem_empty _ h).elim) (by simp; omega)
      (by simp)
    by_cases hWle : W.card ≤ n / 2
    · exact hcut_fail W hWcl (by omega) hWle hWlo
    · -- Take the complement `Wᶜ = Finset.univ \ W`, which is also closed with `n ≤ 3 * |Wᶜ|` and `|Wᶜ| ≤ n / 2`!
      let Wc := Finset.univ \ W
      have hWc_cl : ∀ u ∈ Wc, ∀ w, ReachAvoid H S u w → w ∈ Wc := by
        intro u hu w hr
        simp only [Wc, Finset.mem_sdiff, Finset.mem_univ, true_and] at hu ⊢
        intro hwW
        exact hu (hWcl w hwW u hr.symm)
      have hWc_card : Wc.card = n - W.card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      exact hcut_fail Wc hWc_cl (by omega) (by omega) (by omega)

/-- Connectedness corollary: every edge-expander is connected (`ReachAvoid H ∅`). -/
theorem connected_of_edgeExpansion {n E c_num c_den : ℕ}
    (H : Reg3Graph n E) (hExp : H.IsEdgeExpander c_num c_den) :
    ∀ u v : Fin n, ReachAvoid H ∅ u v := by
  intro u v
  by_contra hnot
  let C := H.comp ∅ u
  have hCcl : ∀ a ∈ C, ∀ b, ReachAvoid H ∅ a b → b ∈ C := fun a ha b hr =>
    (mem_comp H ∅ u b).mpr (((mem_comp H ∅ u a).mp ha).trans hr)
  have hC1 : 1 ≤ C.card := Finset.card_pos.mpr ⟨u, H.self_mem_comp ∅ u⟩
  have hCn : C.card < n := by
    have hvNot : v ∉ C := fun hv => hnot ((mem_comp H ∅ u v).mp hv)
    have hss : C ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr (fun h => hvNot (h ▸ Finset.mem_univ v))
    simpa using Finset.card_lt_card hss
  by_cases hCle : C.card ≤ n / 2
  · have hsub : H.cutEdges C ⊆ ∅ := H.cutEdges_subset_of_closed ∅ C hCcl
    have h0 : (H.cutEdges C).card = 0 := Finset.card_eq_zero.mpr (Finset.subset_empty.mp hsub)
    have hex := hExp.2.2 C hC1 hCle
    have hcpos := hExp.1
    rw [h0, mul_zero] at hex
    nlinarith
  · let Cc := Finset.univ \ C
    have hCc_cl : ∀ a ∈ Cc, ∀ b, ReachAvoid H ∅ a b → b ∈ Cc := by
      intro a ha b hr
      simp only [Cc, Finset.mem_sdiff, Finset.mem_univ, true_and] at ha ⊢
      exact fun hb => ha (hCcl b hb a hr.symm)
    have hCc_card : Cc.card = n - C.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have hCc1 : 1 ≤ Cc.card := by omega
    have hsub : H.cutEdges Cc ⊆ ∅ := H.cutEdges_subset_of_closed ∅ Cc hCc_cl
    have h0 : (H.cutEdges Cc).card = 0 := Finset.card_eq_zero.mpr (Finset.subset_empty.mp hsub)
    have hex := hExp.2.2 Cc hCc1 (by omega)
    have hcpos := hExp.1
    rw [h0, mul_zero] at hex
    nlinarith

/-- Path-shift construction: any walk `ReachAvoid H S v₀ v₁` yields a `ZMod 3` edge flow `Δ`
supported ONLY outside `S` moving flux `δ` from `v₀` to `v₁` (leaving all other vertices unchanged)! -/
theorem exists_walk_shift {n E : ℕ} (H : Reg3Graph n E) (S : Finset (Fin E))
    {v₀ v₁ : Fin n} (hr : ReachAvoid H S v₀ v₁) (δ : ZMod 3) :
    ∃ Δ : Fin E → ZMod 3,
      (∀ e ∈ S, Δ e = 0) ∧
      (∀ w : Fin n, H.vertexSum Δ w = (if w = v₀ then δ else 0) - (if w = v₁ then δ else 0)) := by
  induction hr with
  | refl w =>
    refine ⟨fun _ => 0, fun _ _ => rfl, fun u => ?_⟩
    simp [vertexSum]
  | @step w₁ w₂ w₃ e he hend _ ih =>
    obtain ⟨Δ', hS', hsum'⟩ := ih
    -- Single-edge flow along `e` moving `+δ` at `w₁` and `-δ` at `w₂`.
    let sgn : ZMod 3 := if H.src e = w₁ then δ else -δ
    let stepFlow : Fin E → ZMod 3 := fun e' => if e' = e then sgn else 0
    have hstep_sum : ∀ w : Fin n,
        H.vertexSum stepFlow w = (if w = w₁ then δ else 0) - (if w = w₂ then δ else 0) := by
      intro w
      rw [vertexSum_eq_univ]
      rw [Finset.sum_eq_single e]
      · simp only [stepFlow, ↓reduceIte, edgeSign, sgn]
        rcases hend with ⟨hs, hd⟩ | ⟨hs, hd⟩
        · have hne : w₁ ≠ w₂ := hs ▸ hd ▸ H.hNe e
          simp only [hs, hd, ↓reduceIte]
          by_cases h1 : w = w₁
          · subst h1; simp [hne, hne.symm]
          · by_cases h2 : w = w₂
            · subst h2; simp [hne, hne.symm]
            · simp [Ne.symm h1, Ne.symm h2, h1, h2]
        · have hne : w₂ ≠ w₁ := hs ▸ hd ▸ H.hNe e
          simp only [hs, hd, hne, ↓reduceIte]
          by_cases h1 : w = w₁
          · subst h1; simp [hne, hne.symm]
          · by_cases h2 : w = w₂
            · subst h2; simp [hne, hne.symm]
            · simp [Ne.symm h1, Ne.symm h2, h1, h2]
      · intro e' _ hne; simp [stepFlow, hne]
      · intro h; exact (h (Finset.mem_univ e)).elim
    refine ⟨fun e' => stepFlow e' + Δ' e', ?_, ?_⟩
    · intro e' he'
      have hne : e' ≠ e := fun h => he (h ▸ he')
      simp [stepFlow, hne, hS' e' he']
    · intro w
      have hlin : H.vertexSum (fun e' => stepFlow e' + Δ' e') w =
          H.vertexSum stepFlow w + H.vertexSum Δ' w := by
        unfold vertexSum
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ => mul_add _ _ _
      rw [hlin, hstep_sum w, hsum' w]
      ring

/-- Exact `ZMod 3` local solution set with defect absorbed at `v₀`:
`solSet H r v₀ = {z : Fin E → ZMod 3 | ∀ w ≠ v₀, H.vertexSum z w = r w}`. -/
def solSet {n E : ℕ} (H : Reg3Graph n E) (r : Fin n → ZMod 3) (v₀ : Fin n) :
    Finset (Fin E → ZMod 3) :=
  Finset.univ.filter fun z => ∀ w : Fin n, w ≠ v₀ → H.vertexSum z w = r w

@[simp] theorem mem_solSet {n E : ℕ} (H : Reg3Graph n E) (r : Fin n → ZMod 3) (v₀ : Fin n)
    (z : Fin E → ZMod 3) :
    z ∈ H.solSet r v₀ ↔ ∀ w : Fin n, w ≠ v₀ → H.vertexSum z w = r w := by
  simp [solSet]

/-- At the defect vertex `v₀`, every `z ∈ H.solSet r v₀` has exact flux `r v₀ - ∑ w, r w`. -/
theorem solSet_defect_val {n E : ℕ} (H : Reg3Graph n E) (r : Fin n → ZMod 3) (v₀ : Fin n)
    {z : Fin E → ZMod 3} (hz : z ∈ H.solSet r v₀) :
    H.vertexSum z v₀ = r v₀ - ∑ w : Fin n, r w := by
  have h0 := H.sum_vertexSum_eq_zero z
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v₀)] at h0
  have hrest : (∑ w ∈ Finset.univ.erase v₀, H.vertexSum z w) =
      ∑ w ∈ Finset.univ.erase v₀, r w :=
    Finset.sum_congr rfl fun w hw => (mem_solSet H r v₀ z).mp hz w (Finset.mem_erase.mp hw).1
  rw [hrest] at h0
  have hrsum : (∑ w : Fin n, r w) = r v₀ + ∑ w ∈ Finset.univ.erase v₀, r w :=
    (Finset.add_sum_erase Finset.univ r (Finset.mem_univ v₀)).symm
  rw [hrsum]
  linear_combination h0

/-- On any connected `Reg3Graph`, `H.solSet r v₀` is nonempty (route every vertex's charge to `v₀`). -/
theorem solSet_nonempty {n E : ℕ} (H : Reg3Graph n E) (r : Fin n → ZMod 3) (v₀ : Fin n)
    (hconn : ∀ w : Fin n, ReachAvoid H ∅ w v₀) :
    (H.solSet r v₀).Nonempty := by
  have hex : ∀ w : Fin n, ∃ Δ : Fin E → ZMod 3,
      ∀ u : Fin n, H.vertexSum Δ u = (if u = w then r w else 0) - (if u = v₀ then r w else 0) := by
    intro w
    obtain ⟨Δ, _, hsum⟩ := H.exists_walk_shift ∅ (hconn w) (r w)
    exact ⟨Δ, hsum⟩
  choose Δ hΔ using hex
  refine ⟨fun e => ∑ w : Fin n, Δ w e, ?_⟩
  rw [mem_solSet]
  intro u hu
  have hlin : H.vertexSum (fun e => ∑ w : Fin n, Δ w e) u = ∑ w : Fin n, H.vertexSum (Δ w) u := by
    unfold vertexSum
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  rw [hlin]
  simp_rw [hΔ]
  simp only [hu, ↓reduceIte, sub_zero]
  rw [Finset.sum_eq_single u]
  · simp
  · intro w _ hne; simp [Ne.symm hne]
  · intro h; exact (h (Finset.mem_univ u)).elim

/-- **`3 ^ k ≡ 1 (mod 2)` Odd-Cardinality Lemma (`card_solSet_mod_two`):**
Because `solSet H r v₀` is a nonempty affine subspace of `Fin E → ZMod 3`, its cardinality is
an exact power of `3`, hence `((H.solSet r v₀).card : ZMod 2) = 1`! -/
theorem card_solSet_mod_two {n E : ℕ} (H : Reg3Graph n E) (r : Fin n → ZMod 3) (v₀ : Fin n)
    (hconn : ∀ w : Fin n, ReachAvoid H ∅ w v₀) :
    ((H.solSet r v₀).card : ZMod 2) = 1 := by
  classical
  obtain ⟨z₀, hz₀⟩ := H.solSet_nonempty r v₀ hconn
  let L : (Fin E → ZMod 3) →ₗ[ZMod 3] ({w : Fin n // w ≠ v₀} → ZMod 3) :=
    { toFun := fun z w => H.vertexSum z w.1
      map_add' := fun z₁ z₂ => funext fun w => by
        unfold vertexSum; dsimp; rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun t _ => mul_add _ _ _
      map_smul' := fun c z => funext fun w => by
        unfold vertexSum; dsimp; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => by ring }
  have hbij : (H.solSet r v₀).card = Fintype.card (LinearMap.ker L) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun z hz => ⟨z - z₀, ?_⟩) ?_ ?_ ?_
    · rw [LinearMap.mem_ker]
      funext w
      dsimp [L]
      have hsub : H.vertexSum (z - z₀) w.1 = H.vertexSum z w.1 - H.vertexSum z₀ w.1 := by
        unfold vertexSum; rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun t _ => mul_sub _ _ _
      rw [hsub, (mem_solSet H r v₀ z).mp hz w.1 w.2, (mem_solSet H r v₀ z₀).mp hz₀ w.1 w.2, sub_self]
    · intro _ _; exact Finset.mem_univ _
    · intro z₁ _ z₂ _ hEq
      have hsub : z₁ - z₀ = z₂ - z₀ := congrArg Subtype.val hEq
      exact sub_left_inj.mp hsub
    · intro ⟨d, hd⟩ _
      refine ⟨d + z₀, ?_, ?_⟩
      · rw [mem_solSet]
        intro w hw
        have hadd : H.vertexSum (d + z₀) w = H.vertexSum d w + H.vertexSum z₀ w := by
          unfold vertexSum; rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun t _ => mul_add _ _ _
        have hd0 : H.vertexSum d w = 0 := congrFun (LinearMap.mem_ker.mp hd) ⟨w, hw⟩
        rw [hadd, hd0, zero_add, (mem_solSet H r v₀ z₀).mp hz₀ w hw]
      · ext e; simp
  rw [hbij]
  have hpow : Fintype.card (LinearMap.ker L) = 3 ^ Module.finrank (ZMod 3) (LinearMap.ker L) := by
    have hc := Module.card_eq_pow_finrank (K := ZMod 3) (V := LinearMap.ker L)
    simpa [Nat.card_eq_fintype_card, ZMod.card] using hc
  rw [hpow, Nat.cast_pow]
  have h3 : ((3 : ℕ) : ZMod 2) = 1 := by decide
  rw [h3, one_pow]

/-- **Walk-Shift Invariance (`sum_solSet_eq_of_reachAvoid`):**
If `v₀` and `v₁` lie in the SAME connected component of `H \ S`, then shifting along a walk from
`v₀` to `v₁` disjoint from `S` bijects `solSet H r v₀ ↔ solSet H r v₁` without changing `z e` on
ANY `e ∈ S` — so ANY `ZMod 2` sum of a function depending only on `S` is 100% INVARIANT! -/
theorem sum_solSet_eq_of_reachAvoid {n E : ℕ} (H : Reg3Graph n E) (r : Fin n → ZMod 3)
    (S : Finset (Fin E)) {v₀ v₁ : Fin n} (hr : ReachAvoid H S v₀ v₁)
    (F : (Fin E → ZMod 3) → ZMod 2)
    (hdep : ∀ z₁ z₂ : Fin E → ZMod 3, (∀ e ∈ S, z₁ e = z₂ e) → F z₁ = F z₂) :
    ∑ z ∈ H.solSet r v₀, F z = ∑ z ∈ H.solSet r v₁, F z := by
  by_cases hEq : v₀ = v₁
  · subst hEq; rfl
  · obtain ⟨Δ, hS, hsum⟩ := H.exists_walk_shift S hr (∑ w : Fin n, r w)
    refine Finset.sum_nbij' (fun z => z + Δ) (fun z => z - Δ) ?_ ?_ ?_ ?_ ?_
    · intro z hz
      rw [mem_solSet]
      intro w hw
      have hlin : H.vertexSum (z + Δ) w = H.vertexSum z w + H.vertexSum Δ w := by
        unfold vertexSum; rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun t _ => mul_add _ _ _
      rw [hlin, hsum w]
      by_cases hw0 : w = v₀
      · subst hw0
        rw [H.solSet_defect_val r w hz]
        simp [hw]
      · rw [(mem_solSet H r v₀ z).mp hz w hw0]
        simp [hw0, hw]
    · intro z hz
      rw [mem_solSet]
      intro w hw
      have hlin : H.vertexSum (z - Δ) w = H.vertexSum z w - H.vertexSum Δ w := by
        unfold vertexSum; rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun t _ => mul_sub _ _ _
      rw [hlin, hsum w]
      by_cases hw1 : w = v₁
      · subst hw1
        rw [H.solSet_defect_val r w hz]
        simp [hw]
      · rw [(mem_solSet H r v₁ z).mp hz w hw1]
        simp [hw, hw1]
    · intro z _; ext e; simp
    · intro z _; ext e; simp
    · intro z _
      refine hdep z (z + Δ) fun e he => ?_
      simp [hS e he]

end Reg3Graph

/-! #### Exact Degree-2 `Mod-3` Tseitin `QuadPrinter` Construction -/

/-- Even variable index `a_e = 2 * e` encoding `[z_e = 1]`. -/
def mod3AIdx {E : ℕ} (e : Fin E) : Fin (2 * E) := ⟨2 * e.val, by omega⟩

/-- Odd variable index `b_e = 2 * e + 1` encoding `[z_e = 2]`. -/
def mod3BIdx {E : ℕ} (e : Fin E) : Fin (2 * E) := ⟨2 * e.val + 1, by omega⟩

/-- Edge index `j / 2` hosting Boolean variable `j : Fin (2 * E)`. -/
def mod3EdgeOf {E : ℕ} (j : Fin (2 * E)) : Fin E := ⟨j.val / 2, by omega⟩

/-- Encode `z : Fin E → ZMod 3` into `2 * E` Boolean bits `(a_e, b_e)`. -/
def mod3EncodeBits {E : ℕ} (z : Fin E → ZMod 3) : Fin (2 * E) → ZMod 2 := fun j =>
  if j.val % 2 = 0 then
    if z (mod3EdgeOf j) = 1 then 1 else 0
  else
    if z (mod3EdgeOf j) = 2 then 1 else 0

theorem mod3EncodeBits_aIdx {E : ℕ} (z : Fin E → ZMod 3) (e : Fin E) :
    mod3EncodeBits z (mod3AIdx e) = if z e = 1 then 1 else 0 := by
  have heq : mod3EdgeOf (mod3AIdx e) = e := by ext; simp [mod3EdgeOf, mod3AIdx]
  unfold mod3EncodeBits
  rw [heq]
  simp [mod3AIdx]

theorem mod3EncodeBits_bIdx {E : ℕ} (z : Fin E → ZMod 3) (e : Fin E) :
    mod3EncodeBits z (mod3BIdx e) = if z e = 2 then 1 else 0 := by
  have heq : mod3EdgeOf (mod3BIdx e) = e := by ext; simp [mod3EdgeOf, mod3BIdx]; omega
  unfold mod3EncodeBits
  rw [heq]
  simp [mod3BIdx]

/-- Decode valid Boolean bits `x : Fin (2 * E) → ZMod 2` back into `ZMod 3`. -/
def mod3Decode {E : ℕ} (x : Fin (2 * E) → ZMod 2) (e : Fin E) : ZMod 3 :=
  if x (mod3AIdx e) = 1 then 1 else if x (mod3BIdx e) = 1 then 2 else 0

theorem mod3EncodeBits_decode {E : ℕ} (x : Fin (2 * E) → ZMod 2)
    (hval : ∀ e : Fin E, x (mod3AIdx e) * x (mod3BIdx e) = 0) :
    mod3EncodeBits (mod3Decode x) = x := by
  funext j
  let e : Fin E := mod3EdgeOf j
  have hv := hval e
  rcases f2_eq_zero_or_one (x (mod3AIdx e)) with ha | ha <;>
    rcases f2_eq_zero_or_one (x (mod3BIdx e)) with hb | hb
  · have hdec : mod3Decode x e = 0 := by simp [mod3Decode, ha, hb]
    by_cases hev : j.val % 2 = 0
    · have hj : j = mod3AIdx e := by ext; simp [mod3AIdx, e, mod3EdgeOf]; omega
      rw [hj, mod3EncodeBits_aIdx, hdec, ha]; decide
    · have hj : j = mod3BIdx e := by ext; simp [mod3BIdx, e, mod3EdgeOf]; omega
      rw [hj, mod3EncodeBits_bIdx, hdec, hb]; decide
  · have hdec : mod3Decode x e = 2 := by simp [mod3Decode, ha, hb]
    by_cases hev : j.val % 2 = 0
    · have hj : j = mod3AIdx e := by ext; simp [mod3AIdx, e, mod3EdgeOf]; omega
      rw [hj, mod3EncodeBits_aIdx, hdec, ha]; decide
    · have hj : j = mod3BIdx e := by ext; simp [mod3BIdx, e, mod3EdgeOf]; omega
      rw [hj, mod3EncodeBits_bIdx, hdec, hb]; decide
  · have hdec : mod3Decode x e = 1 := by simp [mod3Decode, ha]
    by_cases hev : j.val % 2 = 0
    · have hj : j = mod3AIdx e := by ext; simp [mod3AIdx, e, mod3EdgeOf]; omega
      rw [hj, mod3EncodeBits_aIdx, hdec, ha]; decide
    · have hj : j = mod3BIdx e := by ext; simp [mod3BIdx, e, mod3EdgeOf]; omega
      rw [hj, mod3EncodeBits_bIdx, hdec, hb]; decide
  · rw [ha, hb] at hv
    exact absurd hv (by decide)

/-- Affine linear target `r - z₂` encoded in `(a₂, b₂)` for `r ∈ ZMod 3`. -/
def mod3TargetA {m : ℕ} (rv : ZMod 3) (a b : BoolPoly m) : BoolPoly m :=
  if rv = 0 then b else if rv = 1 then 1 + a + b else a

def mod3TargetB {m : ℕ} (rv : ZMod 3) (a b : BoolPoly m) : BoolPoly m :=
  if rv = 0 then a else if rv = 1 then b else 1 + a + b

/-- Exact degree-2 `BoolPoly` encoding of `z₀ + z₁ + z₂ ≡ rv (mod 3)` (first output bit). -/
def mod3GateA {m : ℕ} (a₀ b₀ a₁ b₁ a₂ b₂ : BoolPoly m) (rv : ZMod 3) : BoolPoly m :=
  a₀ + a₁ + a₀ * b₁ + b₀ * a₁ + b₀ * b₁ + mod3TargetA rv a₂ b₂

/-- Exact degree-2 `BoolPoly` encoding of `z₀ + z₁ + z₂ ≡ rv (mod 3)` (second output bit). -/
def mod3GateB {m : ℕ} (a₀ b₀ a₁ b₁ a₂ b₂ : BoolPoly m) (rv : ZMod 3) : BoolPoly m :=
  b₀ + b₁ + a₀ * b₁ + b₀ * a₁ + a₀ * a₁ + mod3TargetB rv a₂ b₂

private theorem zmod3_cases (z : ZMod 3) : z = 0 ∨ z = 1 ∨ z = 2 := by
  match z with
  | ⟨0, _⟩ => left; rfl
  | ⟨1, _⟩ => right; left; rfl
  | ⟨2, _⟩ => right; right; rfl

/-- 100% kernel-checked 81-case equivalence: `mod3GateA = 0 ∧ mod3GateB = 0 ↔ z₀ + z₁ + z₂ = rv`! -/
private theorem mod3Gates_eval_zero_iff (z₀ z₁ z₂ rv : ZMod 3) :
    let bitA : ZMod 3 → ZMod 2 := fun z => if z = 1 then 1 else 0
    let bitB : ZMod 3 → ZMod 2 := fun z => if z = 2 then 1 else 0
    let tA : ZMod 2 := if rv = 0 then bitB z₂ else if rv = 1 then 1 + bitA z₂ + bitB z₂ else bitA z₂
    let tB : ZMod 2 := if rv = 0 then bitA z₂ else if rv = 1 then bitB z₂ else 1 + bitA z₂ + bitB z₂
    ((bitA z₀ + bitA z₁ + bitA z₀ * bitB z₁ + bitB z₀ * bitA z₁ + bitB z₀ * bitB z₁ + tA = 0) ∧
     (bitB z₀ + bitB z₁ + bitA z₀ * bitB z₁ + bitB z₀ * bitA z₁ + bitA z₀ * bitA z₁ + tB = 0)) ↔
    z₀ + z₁ + z₂ = rv := by
  dsimp only
  rcases zmod3_cases z₀ with rfl | rfl | rfl <;>
    rcases zmod3_cases z₁ with rfl | rfl | rfl <;>
    rcases zmod3_cases z₂ with rfl | rfl | rfl <;>
    rcases zmod3_cases rv with rfl | rfl | rfl <;>
    decide

/-- Oriented variable polynomials `(a, b)` for edge `e` at vertex `w` (`+z_e` at `src`, `-z_e` at `dst`). -/
def orientedVarA {n E : ℕ} (H : Reg3Graph n E) (w : Fin n) (e : Fin E) : BoolPoly (2 * E) :=
  if H.src e = w then BoolPoly.var (mod3AIdx e) else BoolPoly.var (mod3BIdx e)

def orientedVarB {n E : ℕ} (H : Reg3Graph n E) (w : Fin n) (e : Fin E) : BoolPoly (2 * E) :=
  if H.src e = w then BoolPoly.var (mod3BIdx e) else BoolPoly.var (mod3AIdx e)

theorem eval_orientedVar {n E : ℕ} (H : Reg3Graph n E) (w : Fin n) (t : Fin 3)
    (z : Fin E → ZMod 3) :
    let e := H.inc w t
    let sz : ZMod 3 := H.edgeSign w e * z e
    (orientedVarA H w e).eval (mod3EncodeBits z) = (if sz = 1 then 1 else 0) ∧
    (orientedVarB H w e).eval (mod3EncodeBits z) = (if sz = 2 then 1 else 0) := by
  intro e sz
  have hmem : H.src e = w ∨ H.dst e = w := (H.hIncIff w e).mp ⟨t, rfl⟩
  unfold orientedVarA orientedVarB
  by_cases hs : H.src e = w
  · have hd : H.dst e ≠ w := fun h => H.hNe e (hs.trans h.symm)
    have hsz : sz = z e := by simp [sz, Reg3Graph.edgeSign, hs, hd]
    simp [hs, hsz, mod3EncodeBits_aIdx, mod3EncodeBits_bIdx]
  · have hd : H.dst e = w := hmem.resolve_left hs
    have hsz : sz = -z e := by simp [sz, Reg3Graph.edgeSign, hs, hd]
    simp only [hs, ↓reduceIte, BoolPoly.eval_var, mod3EncodeBits_aIdx, mod3EncodeBits_bIdx, hsz]
    have hneg : ∀ u : ZMod 3,
        ((if u = 2 then (1 : ZMod 2) else 0) = if -u = 1 then 1 else 0) ∧
        ((if u = 1 then (1 : ZMod 2) else 0) = if -u = 2 then 1 else 0) := by
      intro u; fin_cases u <;> decide
    exact hneg (z e)

/-- The `E + 2 * n` degree-2 Boolean-ring polynomials defining the stretching `Mod-3` Tseitin
system on `H : Reg3Graph n E` with vertex charges `r : Fin n → ZMod 3`:
* Pins `0 .. E - 1`: validity `a_e * b_e = 0`;
* Pins `E + 2 * w`, `E + 2 * w + 1`: `mod3GateA` and `mod3GateB` at vertex `w`. -/
def mod3TseitinPolys {n E : ℕ} (H : Reg3Graph n E) (r : Fin n → ZMod 3) :
    Fin (E + 2 * n) → BoolPoly (2 * E) := fun idx =>
  if hE : idx.val < E then
    let e : Fin E := ⟨idx.val, hE⟩
    BoolPoly.var (mod3AIdx e) * BoolPoly.var (mod3BIdx e)
  else
    let k := idx.val - E
    let w : Fin n := ⟨k / 2, by omega⟩
    let e0 := H.inc w 0
    let e1 := H.inc w 1
    let e2 := H.inc w 2
    if k % 2 = 0 then
      mod3GateA (orientedVarA H w e0) (orientedVarB H w e0)
        (orientedVarA H w e1) (orientedVarB H w e1)
        (orientedVarA H w e2) (orientedVarB H w e2) (r w)
    else
      mod3GateB (orientedVarA H w e0) (orientedVarB H w e0)
        (orientedVarA H w e1) (orientedVarB H w e1)
        (orientedVarA H w e2) (orientedVarB H w e2) (r w)

/-- Every polynomial in `mod3TseitinPolys H r` has degree `≤ 2`. -/
theorem deg_mod3TseitinPolys_le_two {n E : ℕ} (H : Reg3Graph n E) (r : Fin n → ZMod 3)
    (idx : Fin (E + 2 * n)) :
    (mod3TseitinPolys H r idx).deg ≤ 2 := by
  have hvar : ∀ (w : Fin n) (e : Fin E),
      (orientedVarA H w e).deg ≤ 1 ∧ (orientedVarB H w e).deg ≤ 1 := fun w e => by
    unfold orientedVarA orientedVarB; split_ifs <;> simp
  have hle2 : ∀ {p : BoolPoly (2 * E)}, p.deg ≤ 1 → p.deg ≤ 2 := fun h => le_trans h (by decide)
  have hmul : ∀ {p q : BoolPoly (2 * E)}, p.deg ≤ 1 → q.deg ≤ 1 → (p * q).deg ≤ 2 := fun hp hq =>
    le_trans (BoolPoly.deg_mul_le _ _) (by omega)
  have hadd : ∀ {p q : BoolPoly (2 * E)}, p.deg ≤ 2 → q.deg ≤ 2 → (p + q).deg ≤ 2 := fun hp hq =>
    le_trans (BoolPoly.deg_add_le _ _) (max_le hp hq)
  have htA : ∀ (rv : ZMod 3) (a b : BoolPoly (2 * E)), a.deg ≤ 1 → b.deg ≤ 1 →
      (mod3TargetA rv a b).deg ≤ 2 := fun rv a b ha hb => by
    unfold mod3TargetA
    split_ifs
    · exact hle2 hb
    · exact hadd (hadd (by simp) (hle2 ha)) (hle2 hb)
    · exact hle2 ha
  have htB : ∀ (rv : ZMod 3) (a b : BoolPoly (2 * E)), a.deg ≤ 1 → b.deg ≤ 1 →
      (mod3TargetB rv a b).deg ≤ 2 := fun rv a b ha hb => by
    unfold mod3TargetB
    split_ifs
    · exact hle2 ha
    · exact hle2 hb
    · exact hadd (hadd (by simp) (hle2 ha)) (hle2 hb)
  unfold mod3TseitinPolys
  split_ifs with hE
  · exact hmul (by simp) (by simp)
  · dsimp only
    split_ifs
    · unfold mod3GateA
      have h0 := hvar ⟨(idx.val - E) / 2, by omega⟩ (H.inc ⟨(idx.val - E) / 2, by omega⟩ 0)
      have h1 := hvar ⟨(idx.val - E) / 2, by omega⟩ (H.inc ⟨(idx.val - E) / 2, by omega⟩ 1)
      have h2 := hvar ⟨(idx.val - E) / 2, by omega⟩ (H.inc ⟨(idx.val - E) / 2, by omega⟩ 2)
      exact hadd (hadd (hadd (hadd (hadd (hle2 h0.1) (hle2 h1.1)) (hmul h0.1 h1.2))
        (hmul h0.2 h1.1)) (hmul h0.2 h1.2)) (htA _ _ _ h2.1 h2.2)
    · unfold mod3GateB
      have h0 := hvar ⟨(idx.val - E) / 2, by omega⟩ (H.inc ⟨(idx.val - E) / 2, by omega⟩ 0)
      have h1 := hvar ⟨(idx.val - E) / 2, by omega⟩ (H.inc ⟨(idx.val - E) / 2, by omega⟩ 1)
      have h2 := hvar ⟨(idx.val - E) / 2, by omega⟩ (H.inc ⟨(idx.val - E) / 2, by omega⟩ 2)
      exact hadd (hadd (hadd (hadd (hadd (hle2 h0.2) (hle2 h1.2)) (hmul h0.1 h1.2))
        (hmul h0.2 h1.1)) (hmul h0.1 h1.1)) (htB _ _ _ h2.1 h2.2)

/-- The stretching degree-2 `QuadPrinter (2 * E) (E + 2 * n)` encoding `Mod-3` Tseitin on `H`. -/
def mod3TseitinPrinter {n E : ℕ} (H : Reg3Graph n E) (r : Fin n → ZMod 3) :
    QuadPrinter (2 * E) (E + 2 * n) :=
  quadPrinterOfBoolPolys (mod3TseitinPolys H r)

/-- Exact zero-evaluation characterization of `mod3TseitinPolys` on encoded `ZMod 3` flows. -/
theorem eval_mod3TseitinPolys_encode_zero {n E : ℕ} (H : Reg3Graph n E) (r : Fin n → ZMod 3)
    (z : Fin E → ZMod 3) (idx : Fin (E + 2 * n)) :
    (idx.val < E → (mod3TseitinPolys H r idx).eval (mod3EncodeBits z) = 0) ∧
    (∀ hge : ¬ idx.val < E,
      H.vertexSum z ⟨(idx.val - E) / 2, by omega⟩ = r ⟨(idx.val - E) / 2, by omega⟩ →
      (mod3TseitinPolys H r idx).eval (mod3EncodeBits z) = 0) := by
  constructor
  · intro hE
    unfold mod3TseitinPolys
    simp only [hE, ↓reduceDIte, BoolPoly.eval_mul, BoolPoly.eval_var,
      mod3EncodeBits_aIdx, mod3EncodeBits_bIdx]
    generalize z ⟨idx.val, hE⟩ = u
    fin_cases u <;> decide
  · intro hge hsat
    let w : Fin n := ⟨(idx.val - E) / 2, by omega⟩
    have h0 := eval_orientedVar H w 0 z
    have h1 := eval_orientedVar H w 1 z
    have h2 := eval_orientedVar H w 2 z
    have hsum3 : H.edgeSign w (H.inc w 0) * z (H.inc w 0) +
        H.edgeSign w (H.inc w 1) * z (H.inc w 1) +
        H.edgeSign w (H.inc w 2) * z (H.inc w 2) = r w := by
      simpa [Reg3Graph.vertexSum, Fin.sum_univ_three] using hsat
    have hiff := (mod3Gates_eval_zero_iff
      (H.edgeSign w (H.inc w 0) * z (H.inc w 0))
      (H.edgeSign w (H.inc w 1) * z (H.inc w 1))
      (H.edgeSign w (H.inc w 2) * z (H.inc w 2)) (r w)).mpr hsum3
    unfold mod3TseitinPolys
    simp only [hge, ↓reduceDIte]
    by_cases hpar : (idx.val - E) % 2 = 0
    · simp only [hpar, ↓reduceIte, mod3GateA, BoolPoly.eval_add, BoolPoly.eval_mul]
      have htA : (mod3TargetA (r w) (orientedVarA H w (H.inc w 2)) (orientedVarB H w (H.inc w 2))).eval
          (mod3EncodeBits z) =
          if r w = 0 then (if H.edgeSign w (H.inc w 2) * z (H.inc w 2) = 2 then 1 else 0)
          else if r w = 1 then
            1 + (if H.edgeSign w (H.inc w 2) * z (H.inc w 2) = 1 then 1 else 0) +
              (if H.edgeSign w (H.inc w 2) * z (H.inc w 2) = 2 then 1 else 0)
          else (if H.edgeSign w (H.inc w 2) * z (H.inc w 2) = 1 then 1 else 0) := by
        by_cases hr0 : r w = 0
        · simp [mod3TargetA, hr0, h2.2]
        · by_cases hr1 : r w = 1
          · simp [mod3TargetA, hr1, h2.1, h2.2]
          · simp [mod3TargetA, hr0, hr1, h2.1]
      rw [h0.1, h0.2, h1.1, h1.2, htA]
      exact hiff.1
    · simp only [hpar, ↓reduceIte, mod3GateB, BoolPoly.eval_add, BoolPoly.eval_mul]
      have htB : (mod3TargetB (r w) (orientedVarA H w (H.inc w 2)) (orientedVarB H w (H.inc w 2))).eval
          (mod3EncodeBits z) =
          if r w = 0 then (if H.edgeSign w (H.inc w 2) * z (H.inc w 2) = 1 then 1 else 0)
          else if r w = 1 then (if H.edgeSign w (H.inc w 2) * z (H.inc w 2) = 2 then 1 else 0)
          else 1 + (if H.edgeSign w (H.inc w 2) * z (H.inc w 2) = 1 then 1 else 0) +
            (if H.edgeSign w (H.inc w 2) * z (H.inc w 2) = 2 then 1 else 0) := by
        by_cases hr0 : r w = 0
        · simp [mod3TargetB, hr0, h2.1]
        · by_cases hr1 : r w = 1
          · simp [mod3TargetB, hr1, h2.2]
          · simp [mod3TargetB, hr0, hr1, h2.1, h2.2]
      rw [h0.1, h0.2, h1.1, h1.2, htB]
      exact hiff.2

/-- **Unconditional Avoidance of `y = 0` (`mod3Tseitin_avoids_zero`):**
Whenever `∑ w, r w ≠ 0` in `ZMod 3`, `mod3TseitinPrinter H r` unconditionally avoids `y = 0`! -/
theorem mod3Tseitin_avoids_zero {n E : ℕ} (H : Reg3Graph n E) (r : Fin n → ZMod 3)
    (hunbal : ∑ w : Fin n, r w ≠ 0) :
    (mod3TseitinPrinter H r).Avoids (fun _ => 0) := by
  intro x hx
  have hval : ∀ e : Fin E, x (mod3AIdx e) * x (mod3BIdx e) = 0 := by
    intro e
    have hi := congrFun hx ⟨e.val, by omega⟩
    rw [mod3TseitinPrinter, eval_quadPrinterOfBoolPolys _ (deg_mod3TseitinPolys_le_two H r)] at hi
    simpa [mod3TseitinPolys, e.isLt] using hi
  let z : Fin E → ZMod 3 := mod3Decode x
  have hx_eq : mod3EncodeBits z = x := mod3EncodeBits_decode x hval
  have hsat : ∀ w : Fin n, H.vertexSum z w = r w := by
    intro w
    have hiA := congrFun hx ⟨E + 2 * w.val, by omega⟩
    have hiB := congrFun hx ⟨E + 2 * w.val + 1, by omega⟩
    rw [mod3TseitinPrinter, eval_quadPrinterOfBoolPolys _ (deg_mod3TseitinPolys_le_two H r), ← hx_eq] at hiA hiB
    have hnotA : ¬ (E + 2 * w.val < E) := by omega
    have hnotB : ¬ (E + 2 * w.val + 1 < E) := by omega
    have hdivA : (E + 2 * w.val - E) / 2 = w.val := by omega
    have hdivB : (E + 2 * w.val + 1 - E) / 2 = w.val := by omega
    have hmodA : (E + 2 * w.val - E) % 2 = 0 := by omega
    have hmodB : (E + 2 * w.val + 1 - E) % 2 ≠ 0 := by omega
    have hwA : (⟨(E + 2 * w.val - E) / 2, by omega⟩ : Fin n) = w := Fin.ext hdivA
    have hwB : (⟨(E + 2 * w.val + 1 - E) / 2, by omega⟩ : Fin n) = w := Fin.ext hdivB
    have h0 := eval_orientedVar H w 0 z
    have h1 := eval_orientedVar H w 1 z
    have h2 := eval_orientedVar H w 2 z
    unfold mod3TseitinPolys at hiA hiB
    simp only [hnotA, hnotB, ↓reduceDIte, hmodA, hmodB, ↓reduceIte, hwA, hwB,
      mod3GateA, mod3GateB, BoolPoly.eval_add, BoolPoly.eval_mul] at hiA hiB
    have htA : (mod3TargetA (r w) (orientedVarA H w (H.inc w 2)) (orientedVarB H w (H.inc w 2))).eval
        (mod3EncodeBits z) =
        if r w = 0 then (if H.edgeSign w (H.inc w 2) * z (H.inc w 2) = 2 then 1 else 0)
        else if r w = 1 then
          1 + (if H.edgeSign w (H.inc w 2) * z (H.inc w 2) = 1 then 1 else 0) +
            (if H.edgeSign w (H.inc w 2) * z (H.inc w 2) = 2 then 1 else 0)
        else (if H.edgeSign w (H.inc w 2) * z (H.inc w 2) = 1 then 1 else 0) := by
      by_cases hr0 : r w = 0
      · simp [mod3TargetA, hr0, h2.2]
      · by_cases hr1 : r w = 1
        · simp [mod3TargetA, hr1, h2.1, h2.2]
        · simp [mod3TargetA, hr0, hr1, h2.1]
    have htB : (mod3TargetB (r w) (orientedVarA H w (H.inc w 2)) (orientedVarB H w (H.inc w 2))).eval
        (mod3EncodeBits z) =
        if r w = 0 then (if H.edgeSign w (H.inc w 2) * z (H.inc w 2) = 1 then 1 else 0)
        else if r w = 1 then (if H.edgeSign w (H.inc w 2) * z (H.inc w 2) = 2 then 1 else 0)
        else 1 + (if H.edgeSign w (H.inc w 2) * z (H.inc w 2) = 1 then 1 else 0) +
          (if H.edgeSign w (H.inc w 2) * z (H.inc w 2) = 2 then 1 else 0) := by
      by_cases hr0 : r w = 0
      · simp [mod3TargetB, hr0, h2.1]
      · by_cases hr1 : r w = 1
        · simp [mod3TargetB, hr1, h2.2]
        · simp [mod3TargetB, hr0, hr1, h2.1, h2.2]
    rw [h0.1, h0.2, h1.1, h1.2, htA] at hiA
    rw [h0.1, h0.2, h1.1, h1.2, htB] at hiB
    have hsum3 := (mod3Gates_eval_zero_iff
      (H.edgeSign w (H.inc w 0) * z (H.inc w 0))
      (H.edgeSign w (H.inc w 1) * z (H.inc w 1))
      (H.edgeSign w (H.inc w 2) * z (H.inc w 2)) (r w)).mp ⟨hiA, hiB⟩
    simpa [Reg3Graph.vertexSum, Fin.sum_univ_three] using hsum3
  have h0 : ∑ w : Fin n, r w = 0 := by
    rw [← Finset.sum_congr rfl fun w _ => hsat w]
    exact H.sum_vertexSum_eq_zero z
  exact hunbal h0

/-- Edge support of a Boolean-ring monomial `M : Finset (Fin (2 * E))`. -/
def monEdgeSupp {E : ℕ} (M : Finset (Fin (2 * E))) : Finset (Fin E) :=
  M.image mod3EdgeOf

theorem card_monEdgeSupp_le {E : ℕ} (M : Finset (Fin (2 * E))) :
    (monEdgeSupp M).card ≤ M.card :=
  Finset.card_image_le

/-- **UNCONDITIONAL `Ω(m)` DEGREE LOWER BOUND OVER `ZMod 2` ON STRETCHING `Mod-3` TSEITIN
EXPANDER `QuadPrinter`s (`mod3Tseitin_expander_syzygy_deg_lower`):**
For EVERY `(c_num, c_den)` edge-expanding 3-regular graph `H : Reg3Graph n E` (`n ≥ 2`), EVERY
unbalanced charge `∑ w, r w ≠ 0 (mod 3)`, and EVERY degree `D` satisfying
**`3 * c_den * (D + 1) < c_num * n`** (i.e. `D = Ω(n) = Ω(m)` with `m = 2 * E = 3 * n`,
`N = E + 2 * n = (7 / 6) * m > m`!):
1. `(mod3TseitinPrinter H r).Avoids 0`;
2. **`IsEmpty (SyzygyDegDCert D (mod3TseitinPrinter H r) 0)`** (NO degree-`D` `𝔽₂` syzygy!);
3. **`∀ t : SplitBranchTree (mod3TseitinPrinter H r) 0, D < t.depth + 2`**;
4. **`∀ D₀ t, D < D₀ + t.depth`** for every hybrid `SplitBranchSyzygyTree D₀`! -/
theorem mod3Tseitin_expander_syzygy_deg_lower {n E c_num c_den D : ℕ}
    (H : Reg3Graph n E) (hn : 2 ≤ n) (hExp : H.IsEdgeExpander c_num c_den)
    (r : Fin n → ZMod 3) (hunbal : ∑ w : Fin n, r w ≠ 0)
    (hD : 3 * c_den * (D + 1) < c_num * n) :
    (mod3TseitinPrinter H r).Avoids (fun _ => 0) ∧
    IsEmpty (SyzygyDegDCert D (mod3TseitinPrinter H r) (fun _ => 0)) ∧
    (∀ t : SplitBranchTree (mod3TseitinPrinter H r) (fun _ => 0), D < t.depth + 2) ∧
    (∀ (D₀ : ℕ) (t : SplitBranchSyzygyTree D₀ (mod3TseitinPrinter H r) (fun _ => 0)),
      D < D₀ + t.depth) := by
  classical
  have hconn : ∀ u v : Fin n, H.ReachAvoid ∅ u v := H.connected_of_edgeExpansion hExp
  -- Define the exact `ZMod 2` Grigoriev–Schoenebeck pseudo-expectation `E_mod3`!
  let evalAt : Fin n → Finset (Fin (2 * E)) → ZMod 2 := fun v₀ M =>
    ∑ z ∈ H.solSet r v₀, ∏ j ∈ M, mod3EncodeBits z j
  let E_mod3 : DualLinear (2 * E) :=
    { evalMon := fun M =>
        if hex : ∃ v₀ : Fin n, n / 2 < (H.comp (monEdgeSupp M) v₀).card then
          evalAt hex.choose M
        else 0 }
  -- Key evaluation lemma: for ANY `S ⊇ monEdgeSupp M` and ANY `v₀` with `n / 2 < |comp S v₀|`,
  -- `E_mod3.evalMon M = evalAt v₀ M`!
  have hE_eq : ∀ (M : Finset (Fin (2 * E))) (S : Finset (Fin E)) (v₀ : Fin n),
      monEdgeSupp M ⊆ S → n / 2 < (H.comp S v₀).card →
      E_mod3.evalMon M = evalAt v₀ M := by
    intro M S v₀ hsub hv₀
    have hv₀_M : n / 2 < (H.comp (monEdgeSupp M) v₀).card :=
      lt_of_lt_of_le hv₀ (Finset.card_le_card (H.comp_subset_of_subset hsub v₀))
    have hex : ∃ v : Fin n, n / 2 < (H.comp (monEdgeSupp M) v).card := ⟨v₀, hv₀_M⟩
    dsimp only [E_mod3]
    simp only [hex, ↓reduceDIte]
    have hreach : H.ReachAvoid (monEdgeSupp M) hex.choose v₀ :=
      H.giant_comp_reach (monEdgeSupp M) hex.choose_spec hv₀_M
    refine H.sum_solSet_eq_of_reachAvoid r (monEdgeSupp M) hreach
      (fun z => ∏ j ∈ M, mod3EncodeBits z j) fun z₁ z₂ hagree => ?_
    refine Finset.prod_congr rfl fun j hj => ?_
    have he : mod3EdgeOf j ∈ monEdgeSupp M := Finset.mem_image.mpr ⟨j, hj, rfl⟩
    unfold mod3EncodeBits
    rw [hagree (mod3EdgeOf j) he]
  -- 1. `E_mod3.evalMon ∅ = 1` (since `|solSet| = 3^k ≡ 1 mod 2`!).
  have hOne : E_mod3.evalMon ∅ = 1 := by
    have hS0 : 3 * c_den * (∅ : Finset (Fin E)).card < c_num * n := by
      rw [Finset.card_empty, mul_zero]
      exact Nat.mul_pos hExp.1 (by omega)
    obtain ⟨v₀, hv₀⟩ := H.exists_giant_comp_of_edgeExpansion hn hExp ∅ hS0
    have heq := hE_eq ∅ ∅ v₀ (by simp [monEdgeSupp]) hv₀
    rw [heq]
    simp only [evalAt, Finset.prod_empty, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact H.card_solSet_mod_two r v₀ (fun w => hconn w v₀)
  -- 2. Annihilation of every shift `monomial M * pinPoly (mod3TseitinPrinter H r) 0 idx` (`|M| + 2 ≤ D`)!
  have hAnn : ∀ (idx : Fin (E + 2 * n)) (M : Finset (Fin (2 * E))), M.card + 2 ≤ D →
      E_mod3.eval (BoolPoly.monomial M * pinPoly (mod3TseitinPrinter H r) (fun _ => 0) idx) = 0 := by
    intro idx M hM
    rw [mod3TseitinPrinter, pinPoly_quadPrinterOfBoolPolys _ (deg_mod3TseitinPolys_le_two H r) idx]
    let p : BoolPoly (2 * E) := BoolPoly.monomial M * mod3TseitinPolys H r idx
    -- Helper: edge support of every monomial in `mod3TseitinPolys H r idx`.
    by_cases hE : idx.val < E
    · -- Validity pin `e = ⟨idx.val, hE⟩`: `S = monEdgeSupp M ∪ {e}` has `|S| ≤ D - 1 < D + 1`.
      let e : Fin E := ⟨idx.val, hE⟩
      let S : Finset (Fin E) := insert e (monEdgeSupp M)
      have hScard : S.card ≤ D + 1 := by
        have h1 : S.card ≤ (monEdgeSupp M).card + 1 := Finset.card_insert_le e (monEdgeSupp M)
        have h2 := card_monEdgeSupp_le M
        omega
      have hSlt : 3 * c_den * S.card < c_num * n := by nlinarith
      obtain ⟨v₀, hv₀⟩ := H.exists_giant_comp_of_edgeExpansion hn hExp S hSlt
      have hsupp_sub : ∀ T ∈ p.supp, monEdgeSupp T ⊆ S := by
        intro T hT
        have hmem := (Finset.mem_filter.mp hT).1
        rcases Finset.mem_biUnion.mp hmem with ⟨A, hA, hImg⟩
        rcases Finset.mem_image.mp hImg with ⟨B, hB, rfl⟩
        have hAM : A = M := Finset.mem_singleton.mp hA
        subst hAM
        intro e' he'
        rcases Finset.mem_image.mp he' with ⟨j, hj, rfl⟩
        rcases Finset.mem_union.mp hj with hjM | hjB
        · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, hjM, rfl⟩)
        · -- `B` is in `(var (aIdx e) * var (bIdx e)).supp`, so `mod3EdgeOf j = e`!
          have hBsub : B ⊆ {mod3AIdx e, mod3BIdx e} := by
            have hpin : mod3TseitinPolys H r idx =
                BoolPoly.monomial {mod3AIdx e, mod3BIdx e} := by
              unfold mod3TseitinPolys
              simp only [hE, ↓reduceDIte, BoolPoly.var, BoolPoly.monomial_mul_monomial]
              rfl
            rw [hpin] at hB
            have hBeq : B = {mod3AIdx e, mod3BIdx e} := Finset.mem_singleton.mp hB
            rw [hBeq]
          have hj2 := hBsub hjB
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj2
          rcases hj2 with rfl | rfl
          · have : mod3EdgeOf (mod3AIdx e) = e := by ext; simp [mod3EdgeOf, mod3AIdx]
            rw [this]; exact Finset.mem_insert_self e _
          · have : mod3EdgeOf (mod3BIdx e) = e := by ext; simp [mod3EdgeOf, mod3BIdx]; omega
            rw [this]; exact Finset.mem_insert_self e _
      change E_mod3.eval p = 0
      unfold DualLinear.eval
      have hrew : (∑ T ∈ p.supp, E_mod3.evalMon T) = ∑ T ∈ p.supp, evalAt v₀ T :=
        Finset.sum_congr rfl fun T hT => hE_eq T S v₀ (hsupp_sub T hT) hv₀
      rw [hrew]
      dsimp only [evalAt]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun z _ => ?_
      change p.eval (mod3EncodeBits z) = 0
      dsimp [p]
      rw [BoolPoly.eval_mul, (eval_mod3TseitinPolys_encode_zero H r z idx).1 hE, mul_zero]
    · -- Vertex pin at `w = ⟨(idx.val - E) / 2, _⟩`: `S = monEdgeSupp M ∪ {inc w 0, inc w 1, inc w 2}`!
      let w : Fin n := ⟨(idx.val - E) / 2, by omega⟩
      let S : Finset (Fin E) := monEdgeSupp M ∪ {H.inc w 0, H.inc w 1, H.inc w 2}
      have hScard : S.card ≤ D + 1 := by
        have h1 : S.card ≤ (monEdgeSupp M).card + ({H.inc w 0, H.inc w 1, H.inc w 2} : Finset (Fin E)).card :=
          Finset.card_union_le (monEdgeSupp M) {H.inc w 0, H.inc w 1, H.inc w 2}
        have h2 := card_monEdgeSupp_le M
        have h3 : ({H.inc w 0, H.inc w 1, H.inc w 2} : Finset (Fin E)).card ≤ 3 := by
          exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ Finset.card_le_two)
        omega
      have hSlt : 3 * c_den * S.card < c_num * n := by nlinarith
      obtain ⟨v₀, hv₀⟩ := H.exists_giant_comp_of_edgeExpansion hn hExp S hSlt
      -- Crucially, `v₀ ≠ w` because ALL 3 edges incident to `w` are in `S`, isolating `w`!
      have hw_ne : w ≠ v₀ := by
        intro hEq
        subst hEq
        have hcomp_w : H.comp S w ⊆ {w} := by
          intro u hu
          have hr := (H.mem_comp S w u).mp hu
          cases hr with
          | refl _ => exact Finset.mem_singleton_self w
          | step e he hend _ =>
            have hinc : H.src e = w ∨ H.dst e = w := by
              rcases hend with ⟨hs, _⟩ | ⟨_, hd⟩
              · exact Or.inl hs
              · exact Or.inr hd
            obtain ⟨t, rfl⟩ := (H.hIncIff w e).mpr hinc
            exfalso
            apply he
            fin_cases t <;> simp [S]
        have hle1 : (H.comp S w).card ≤ 1 := le_trans (Finset.card_le_card hcomp_w) (by simp)
        omega
      -- Every monomial `B` in `mod3TseitinPolys H r idx` only uses edges in `{inc w 0, inc w 1, inc w 2}`!
      have hpoly_edges : ∀ (q : BoolPoly (2 * E)),
          (∀ B ∈ q.supp, ∀ j ∈ B, mod3EdgeOf j ∈ ({H.inc w 0, H.inc w 1, H.inc w 2} : Finset (Fin E))) →
          ∀ T ∈ (BoolPoly.monomial M * q).supp, monEdgeSupp T ⊆ S := by
        intro q hq T hT
        have hmem := (Finset.mem_filter.mp hT).1
        rcases Finset.mem_biUnion.mp hmem with ⟨A, hA, hImg⟩
        rcases Finset.mem_image.mp hImg with ⟨B, hB, rfl⟩
        have hAM : A = M := Finset.mem_singleton.mp hA
        subst hAM
        intro e' he'
        rcases Finset.mem_image.mp he' with ⟨j, hj, rfl⟩
        rcases Finset.mem_union.mp hj with hjM | hjB
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, hjM, rfl⟩)
        · exact Finset.mem_union_right _ (hq B hB j hjB)
      have hcl_add : ∀ q₁ q₂ : BoolPoly (2 * E),
          (∀ B ∈ q₁.supp, ∀ j ∈ B, mod3EdgeOf j ∈ ({H.inc w 0, H.inc w 1, H.inc w 2} : Finset (Fin E))) →
          (∀ B ∈ q₂.supp, ∀ j ∈ B, mod3EdgeOf j ∈ ({H.inc w 0, H.inc w 1, H.inc w 2} : Finset (Fin E))) →
          ∀ B ∈ (q₁ + q₂).supp, ∀ j ∈ B, mod3EdgeOf j ∈ ({H.inc w 0, H.inc w 1, H.inc w 2} : Finset (Fin E)) := by
        intro q₁ q₂ h1 h2 B hB j hj
        have hm : B ∈ symmDiff q₁.supp q₂.supp := hB
        rw [Finset.mem_symmDiff] at hm
        rcases hm with ⟨hm1, _⟩ | ⟨hm2, _⟩
        · exact h1 B hm1 j hj
        · exact h2 B hm2 j hj
      have hcl_mul : ∀ q₁ q₂ : BoolPoly (2 * E),
          (∀ B ∈ q₁.supp, ∀ j ∈ B, mod3EdgeOf j ∈ ({H.inc w 0, H.inc w 1, H.inc w 2} : Finset (Fin E))) →
          (∀ B ∈ q₂.supp, ∀ j ∈ B, mod3EdgeOf j ∈ ({H.inc w 0, H.inc w 1, H.inc w 2} : Finset (Fin E))) →
          ∀ B ∈ (q₁ * q₂).supp, ∀ j ∈ B, mod3EdgeOf j ∈ ({H.inc w 0, H.inc w 1, H.inc w 2} : Finset (Fin E)) := by
        intro q₁ q₂ h1 h2 B hB j hj
        have hm := (Finset.mem_filter.mp hB).1
        rcases Finset.mem_biUnion.mp hm with ⟨A, hA, hImg⟩
        rcases Finset.mem_image.mp hImg with ⟨C, hC, rfl⟩
        rcases Finset.mem_union.mp hj with hjA | hjC
        · exact h1 A hA j hjA
        · exact h2 C hC j hjC
      have hcl_one : ∀ B ∈ (1 : BoolPoly (2 * E)).supp,
          ∀ j ∈ B, mod3EdgeOf j ∈ ({H.inc w 0, H.inc w 1, H.inc w 2} : Finset (Fin E)) := by
        intro B hB j hj
        have hBe : B = ∅ := Finset.mem_singleton.mp hB
        subst hBe; exact (Finset.notMem_empty j hj).elim
      have hcl_var : ∀ t : Fin 3,
          (∀ B ∈ (orientedVarA H w (H.inc w t)).supp,
            ∀ j ∈ B, mod3EdgeOf j ∈ ({H.inc w 0, H.inc w 1, H.inc w 2} : Finset (Fin E))) ∧
          (∀ B ∈ (orientedVarB H w (H.inc w t)).supp,
            ∀ j ∈ B, mod3EdgeOf j ∈ ({H.inc w 0, H.inc w 1, H.inc w 2} : Finset (Fin E))) := by
        intro t
        have hmem_t : H.inc w t ∈ ({H.inc w 0, H.inc w 1, H.inc w 2} : Finset (Fin E)) := by
          fin_cases t <;> simp
        have hA_ok : mod3EdgeOf (mod3AIdx (H.inc w t)) = H.inc w t := by ext; simp [mod3EdgeOf, mod3AIdx]
        have hB_ok : mod3EdgeOf (mod3BIdx (H.inc w t)) = H.inc w t := by ext; simp [mod3EdgeOf, mod3BIdx]; omega
        constructor
        · intro B hB j hj
          unfold orientedVarA at hB
          split_ifs at hB
          · have hBe : B = {mod3AIdx (H.inc w t)} := Finset.mem_singleton.mp hB
            subst hBe; rw [Finset.mem_singleton.mp hj, hA_ok]; exact hmem_t
          · have hBe : B = {mod3BIdx (H.inc w t)} := Finset.mem_singleton.mp hB
            subst hBe; rw [Finset.mem_singleton.mp hj, hB_ok]; exact hmem_t
        · intro B hB j hj
          unfold orientedVarB at hB
          split_ifs at hB
          · have hBe : B = {mod3BIdx (H.inc w t)} := Finset.mem_singleton.mp hB
            subst hBe; rw [Finset.mem_singleton.mp hj, hB_ok]; exact hmem_t
          · have hBe : B = {mod3AIdx (H.inc w t)} := Finset.mem_singleton.mp hB
            subst hBe; rw [Finset.mem_singleton.mp hj, hA_ok]; exact hmem_t
      have hidx_ok : ∀ B ∈ (mod3TseitinPolys H r idx).supp,
          ∀ j ∈ B, mod3EdgeOf j ∈ ({H.inc w 0, H.inc w 1, H.inc w 2} : Finset (Fin E)) := by
        unfold mod3TseitinPolys
        simp only [hE, ↓reduceDIte]
        have h0 := hcl_var 0
        have h1 := hcl_var 1
        have h2 := hcl_var 2
        split_ifs
        · unfold mod3GateA mod3TargetA
          split_ifs
          · exact hcl_add _ _ (hcl_add _ _ (hcl_add _ _ (hcl_add _ _ (hcl_add _ _ h0.1 h1.1)
              (hcl_mul _ _ h0.1 h1.2)) (hcl_mul _ _ h0.2 h1.1)) (hcl_mul _ _ h0.2 h1.2)) h2.2
          · exact hcl_add _ _ (hcl_add _ _ (hcl_add _ _ (hcl_add _ _ (hcl_add _ _ h0.1 h1.1)
              (hcl_mul _ _ h0.1 h1.2)) (hcl_mul _ _ h0.2 h1.1)) (hcl_mul _ _ h0.2 h1.2))
              (hcl_add _ _ (hcl_add _ _ hcl_one h2.1) h2.2)
          · exact hcl_add _ _ (hcl_add _ _ (hcl_add _ _ (hcl_add _ _ (hcl_add _ _ h0.1 h1.1)
              (hcl_mul _ _ h0.1 h1.2)) (hcl_mul _ _ h0.2 h1.1)) (hcl_mul _ _ h0.2 h1.2)) h2.1
        · unfold mod3GateB mod3TargetB
          split_ifs
          · exact hcl_add _ _ (hcl_add _ _ (hcl_add _ _ (hcl_add _ _ (hcl_add _ _ h0.2 h1.2)
              (hcl_mul _ _ h0.1 h1.2)) (hcl_mul _ _ h0.2 h1.1)) (hcl_mul _ _ h0.1 h1.1)) h2.1
          · exact hcl_add _ _ (hcl_add _ _ (hcl_add _ _ (hcl_add _ _ (hcl_add _ _ h0.2 h1.2)
              (hcl_mul _ _ h0.1 h1.2)) (hcl_mul _ _ h0.2 h1.1)) (hcl_mul _ _ h0.1 h1.1)) h2.2
          · exact hcl_add _ _ (hcl_add _ _ (hcl_add _ _ (hcl_add _ _ (hcl_add _ _ h0.2 h1.2)
              (hcl_mul _ _ h0.1 h1.2)) (hcl_mul _ _ h0.2 h1.1)) (hcl_mul _ _ h0.1 h1.1))
              (hcl_add _ _ (hcl_add _ _ hcl_one h2.1) h2.2)
      change E_mod3.eval p = 0
      unfold DualLinear.eval
      have hrew : (∑ T ∈ p.supp, E_mod3.evalMon T) = ∑ T ∈ p.supp, evalAt v₀ T :=
        Finset.sum_congr rfl fun T hT => hE_eq T S v₀ (hpoly_edges _ hidx_ok T hT) hv₀
      rw [hrew]
      dsimp only [evalAt]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun z hz => ?_
      change p.eval (mod3EncodeBits z) = 0
      dsimp [p]
      rw [BoolPoly.eval_mul]
      have hsat_w : H.vertexSum z w = r w := (H.mem_solSet r v₀ z).mp hz w hw_ne
      rw [(eval_mod3TseitinPolys_encode_zero H r z idx).2 hE hsat_w, mul_zero]
  have hobs := syzygyDegD_impossible_of_pseudoExp E_mod3 hOne hAnn
  exact ⟨mod3Tseitin_avoids_zero H r hunbal, hobs.1, hobs.2.1, hobs.2.2⟩

/-- **Concrete Non-Vacuous Stretching `Mod-3` Tseitin Expander (`K_{3,3}`: `n = 6, E = 9, m = 18, N = 21`):**
Verifies non-vacuity of `mod3Tseitin_expander_syzygy_deg_lower` on an explicit 3-regular expander
(`K_{3,3}`, `18` input bits → `21` degree-2 output pins, edge expansion `c_num = 1, c_den = 1`
giving `3 * 1 * (1 + 1) = 6`, and `K_{3,3}` has exact expansion `5 / 3` (`3 * 3 * (2 + 1) = 27 < 5 * 6 = 30`)
ruling out `SyzygyDegDCert 2` (`BeamNull`) unconditionally!). -/
def k33Reg3Graph : Reg3Graph 6 9 where
  src := ![0, 0, 0, 1, 1, 1, 2, 2, 2]
  dst := ![3, 4, 5, 3, 4, 5, 3, 4, 5]
  hNe := by decide
  inc := ![
    ![0, 1, 2],
    ![3, 4, 5],
    ![6, 7, 8],
    ![0, 3, 6],
    ![1, 4, 7],
    ![2, 5, 8]
  ]
  hIncInj := by decide
  hIncIff := by decide

theorem k33Reg3Graph_isEdgeExpander : k33Reg3Graph.IsEdgeExpander 5 3 := by
  refine ⟨by decide, by decide, ?_⟩
  decide

theorem mod3Tseitin_k33_concrete_deg_lower :
    let r : Fin 6 → ZMod 3 := ![1, 0, 0, 0, 0, 0]
    (mod3TseitinPrinter k33Reg3Graph r).Avoids (fun _ => 0) ∧
    IsEmpty (SyzygyDegDCert 2 (mod3TseitinPrinter k33Reg3Graph r) (fun _ => 0)) ∧
    (∀ t : SplitBranchTree (mod3TseitinPrinter k33Reg3Graph r) (fun _ => 0), 1 ≤ t.depth) := by
  have h := mod3Tseitin_expander_syzygy_deg_lower k33Reg3Graph (by decide)
    k33Reg3Graph_isEdgeExpander ![1, 0, 0, 0, 0, 0] (by decide) (D := 2) (by decide)
  exact ⟨h.1, h.2.1, fun t => by have := h.2.2.1 t; omega⟩

/-- **Direct Wiring of `ExpanderSpectralFloor.IsSpectralExpander` into `mod3Tseitin_expander_syzygy_deg_lower`:**
Any `3`-regular spectral expander `G : RegGraph (Fin n) 3` (`IsSpectralExpander G lam` with `lam < 1`,
`2 ≤ n`, and rational/integer gap `c_num / c_den ≤ (1 - lam) * 3 / 2`) compiles into a stretching
`Mod-3` Tseitin `QuadPrinter (2 * edgeCount G) (edgeCount G + 2 * n)` (`m = 3 * n`, `N = (7/2) * n`)
requiring **linear `Ω((1 - lam) * m)` Boolean-ring syzygy degree over `ZMod 2`**! -/
theorem mod3Tseitin_spectralExpander_syzygy_deg_lower {n : ℕ} (hn : 2 ≤ n)
    (G : RegGraph (Fin n) 3) {lam : ℝ} (hSpec : IsSpectralExpander G lam)
    {c_num c_den D : ℕ} (hcnum : 0 < c_num) (hcden : 0 < c_den)
    (hgap : (c_num : ℝ) / (c_den : ℝ) ≤ (1 - lam) * (3 : ℝ) / 2)
    (r : Fin n → ZMod 3) (hunbal : ∑ w : Fin n, r w ≠ 0)
    (hD : 3 * c_den * (D + 1) < c_num * n) :
    ∃ (H : Reg3Graph n (edgeCount G)),
      (mod3TseitinPrinter H r).Avoids (fun _ => 0) ∧
      IsEmpty (SyzygyDegDCert D (mod3TseitinPrinter H r) (fun _ => 0)) ∧
      (∀ t : SplitBranchTree (mod3TseitinPrinter H r) (fun _ => 0), D < t.depth + 2) := by
  classical
  -- Construct `H : Reg3Graph n (edgeCount G)` from ordered edge pairs `(u, v)` (`u < v ∧ G.adj u v`)!
  let ordEdges : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p => p.1 < p.2 ∧ G.adj p.1 p.2
  have hord_card : ordEdges.card = edgeCount G := by
    unfold edgeCount
    refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
    · intro p hp
      rw [mem_edgeFinset_mk]
      exact (Finset.mem_filter.mp hp).2.2
    · intro p₁ hp₁ p₂ hp₂ hEq
      have h1 := (Finset.mem_filter.mp hp₁).2.1
      have h2 := (Finset.mem_filter.mp hp₂).2.1
      rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Prod.ext ha hb
      · rw [ha, hb] at h1; exact (lt_asymm h1 h2).elim
    · intro e he
      induction e using Sym2.ind with
      | _ u v =>
        have hadj : G.adj u v := (mem_edgeFinset_mk G u v).mp he
        have hne : u ≠ v := G.ne_of_adj hadj
        rcases lt_or_gt_of_ne hne with huv | hvu
        · exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, hadj⟩, rfl⟩
        · exact ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvu, G.symm hadj⟩, Sym2.eq_swap⟩
  let eEquiv : Fin (edgeCount G) ≃ ordEdges := (Fintype.equivFinOfCardEq (by simp [hord_card])).symm
  have hmem_edge : ∀ e : Fin (edgeCount G),
      (eEquiv e).1.1 < (eEquiv e).1.2 ∧ G.adj (eEquiv e).1.1 (eEquiv e).1.2 := fun e =>
    (Finset.mem_filter.mp (eEquiv e).2).2
  have hinc_card : ∀ w : Fin n,
      (Finset.univ.filter fun e : Fin (edgeCount G) =>
        (eEquiv e).1.1 = w ∨ (eEquiv e).1.2 = w).card = 3 := by
    intro w
    have hbij : (Finset.univ.filter fun e : Fin (edgeCount G) =>
        (eEquiv e).1.1 = w ∨ (eEquiv e).1.2 = w).card = (G.neighborFinset w).card := by
      refine Finset.card_bij
        (fun e _ => if (eEquiv e).1.1 = w then (eEquiv e).1.2 else (eEquiv e).1.1) ?_ ?_ ?_
      · intro e he
        have hdisj := (Finset.mem_filter.mp he).2
        have hadj := (hmem_edge e).2
        rw [G.mem_neighborFinset]
        by_cases hs : (eEquiv e).1.1 = w
        · simp only [hs, ↓reduceIte]; exact hs ▸ hadj
        · simp only [hs, ↓reduceIte]
          have hd : (eEquiv e).1.2 = w := hdisj.resolve_left hs
          exact (G.adj_comm _ _).mp (hd ▸ hadj)
      · intro e₁ he₁ e₂ he₂ hEq
        have hd1 := (Finset.mem_filter.mp he₁).2
        have hd2 := (Finset.mem_filter.mp he₂).2
        have hl1 := (hmem_edge e₁).1
        have hl2 := (hmem_edge e₂).1
        apply eEquiv.injective
        apply Subtype.ext
        by_cases h1 : (eEquiv e₁).1.1 = w <;> by_cases h2 : (eEquiv e₂).1.1 = w
        · simp only [h1, h2, ↓reduceIte] at hEq
          exact Prod.ext (h1.trans h2.symm) hEq
        · simp only [h1, h2, ↓reduceIte] at hEq
          have h2' : (eEquiv e₂).1.2 = w := hd2.resolve_left h2
          rw [h1] at hl1; rw [h2', ← hEq] at hl2
          exact (lt_asymm hl1 hl2).elim
        · simp only [h1, h2, ↓reduceIte] at hEq
          have h1' : (eEquiv e₁).1.2 = w := hd1.resolve_left h1
          rw [h2] at hl2; rw [h1', hEq] at hl1
          exact (lt_asymm hl1 hl2).elim
        · simp only [h1, h2, ↓reduceIte] at hEq
          have h1' : (eEquiv e₁).1.2 = w := hd1.resolve_left h1
          have h2' : (eEquiv e₂).1.2 = w := hd2.resolve_left h2
          exact Prod.ext hEq (h1'.trans h2'.symm)
      · intro u hu
        have hadj : G.adj w u := (G.mem_neighborFinset).mp hu
        have hne : w ≠ u := G.ne_of_adj hadj
        rcases lt_or_gt_of_ne hne with hwu | huw
        · have hmem : (w, u) ∈ ordEdges := by simp [ordEdges, hwu, hadj]
          let e := eEquiv.symm ⟨(w, u), hmem⟩
          have heq : (eEquiv e).1 = (w, u) := congrArg Subtype.val (eEquiv.apply_symm_apply _)
          refine ⟨e, ?_, ?_⟩
          · simp [heq]
          · simp [heq]
        · have hmem : (u, w) ∈ ordEdges := by
            simp [ordEdges, huw, (G.adj_comm _ _).mp hadj]
          let e := eEquiv.symm ⟨(u, w), hmem⟩
          have heq : (eEquiv e).1 = (u, w) := congrArg Subtype.val (eEquiv.apply_symm_apply _)
          refine ⟨e, ?_, ?_⟩
          · simp [heq]
          · simp [heq, ne_of_lt huw]
    rw [hbij, G.card_neighborFinset]
  let incEquiv : ∀ w : Fin n, Fin 3 ≃
      (Finset.univ.filter fun e : Fin (edgeCount G) => (eEquiv e).1.1 = w ∨ (eEquiv e).1.2 = w) :=
    fun w => (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hinc_card w)).symm
  let H : Reg3Graph n (edgeCount G) :=
    { src := fun e => (eEquiv e).1.1
      dst := fun e => (eEquiv e).1.2
      hNe := fun e => ne_of_lt (hmem_edge e).1
      inc := fun w t => (incEquiv w t).1
      hIncInj := fun w t₁ t₂ hEq => (incEquiv w).injective (Subtype.ext hEq)
      hIncIff := fun w e => by
        constructor
        · rintro ⟨t, rfl⟩
          exact (Finset.mem_filter.mp (incEquiv w t).2).2
        · intro hmem
          let x : {e : Fin (edgeCount G) // e ∈ Finset.univ.filter fun e : Fin (edgeCount G) =>
              (eEquiv e).1.1 = w ∨ (eEquiv e).1.2 = w} := ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, hmem⟩⟩
          exact ⟨(incEquiv w).symm x, congrArg Subtype.val ((incEquiv w).apply_symm_apply x)⟩ }
  -- Connect `H.cutEdges U` cardinality directly to `ExpanderSpectralFloor.cutEdges G U Uᶜ`!
  have hcut_eq : ∀ U : Finset (Fin n), (H.cutEdges U).card = ExpanderSpectralFloor.cutEdges G U Uᶜ := by
    intro U
    unfold ExpanderSpectralFloor.cutEdges
    have hbij : (H.cutEdges U).card =
        ((U ×ˢ Uᶜ).filter fun p => G.adj p.1 p.2).card := by
      refine Finset.card_bij
        (fun e _ => if H.src e ∈ U then (H.src e, H.dst e) else (H.dst e, H.src e)) ?_ ?_ ?_
      · intro e he
        have hcut := (Finset.mem_filter.mp he).2
        have hadj : G.adj (H.src e) (H.dst e) := (hmem_edge e).2
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl]
        rcases hcut with ⟨hs, hd⟩ | ⟨hs, hd⟩
        · simp [hs, hd, hadj]
        · simp [hs, hd, (G.adj_comm _ _).mp hadj]
      · intro e₁ he₁ e₂ he₂ hEq
        have hl1 := (hmem_edge e₁).1
        have hl2 := (hmem_edge e₂).1
        apply eEquiv.injective; apply Subtype.ext
        by_cases h1 : H.src e₁ ∈ U <;> by_cases h2 : H.src e₂ ∈ U
        · simp only [h1, h2, ↓reduceIte, Prod.mk.injEq] at hEq
          exact Prod.ext hEq.1 hEq.2
        · simp only [h1, h2, ↓reduceIte, Prod.mk.injEq] at hEq
          change (eEquiv e₁).1.1 = (eEquiv e₂).1.2 ∧ (eEquiv e₁).1.2 = (eEquiv e₂).1.1 at hEq
          rw [hEq.1, hEq.2] at hl1; exact (lt_asymm hl1 hl2).elim
        · simp only [h1, h2, ↓reduceIte, Prod.mk.injEq] at hEq
          change (eEquiv e₁).1.2 = (eEquiv e₂).1.1 ∧ (eEquiv e₁).1.1 = (eEquiv e₂).1.2 at hEq
          rw [← hEq.1, ← hEq.2] at hl2; exact (lt_asymm hl1 hl2).elim
        · simp only [h1, h2, ↓reduceIte, Prod.mk.injEq] at hEq
          exact Prod.ext hEq.2 hEq.1
      · intro ⟨u, v⟩ hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at hp
        rcases hp with ⟨⟨huU, hvNotU⟩, hadj⟩
        have hne : u ≠ v := G.ne_of_adj hadj
        rcases lt_or_gt_of_ne hne with huv | hvu
        · have hmem : (u, v) ∈ ordEdges := by simp [ordEdges, huv, hadj]
          let e := eEquiv.symm ⟨(u, v), hmem⟩
          have heq : (eEquiv e).1 = (u, v) := congrArg Subtype.val (eEquiv.apply_symm_apply _)
          refine ⟨e, ?_, ?_⟩
          · simp [Reg3Graph.cutEdges, H, heq, huU, hvNotU]
          · simp [H, heq, huU]
        · have hmem : (v, u) ∈ ordEdges := by simp [ordEdges, hvu, (G.adj_comm _ _).mp hadj]
          let e := eEquiv.symm ⟨(v, u), hmem⟩
          have heq : (eEquiv e).1 = (v, u) := congrArg Subtype.val (eEquiv.apply_symm_apply _)
          refine ⟨e, ?_, ?_⟩
          · simp [Reg3Graph.cutEdges, H, heq, huU, hvNotU]
          · simp [H, heq, hvNotU]
    rw [hbij]
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.card_filter]
    congr 1
    ext v
    simp [G.mem_neighborFinset, and_comm]
  have hEdgeExp : H.IsEdgeExpander c_num c_den := by
    refine ⟨hcnum, hcden, fun U hU1 hUle => ?_⟩
    have hch := cheeger_edge_expansion_lower hSpec (by simp; omega) U (by
      have : 2 * U.card ≤ Fintype.card (Fin n) := by simp; omega
      exact this)
    rw [← hcut_eq U] at hch
    have hcd_pos : (0 : ℝ) < (c_den : ℝ) := by exact_mod_cast hcden
    have hU_nonneg : (0 : ℝ) ≤ (U.card : ℝ) := by positivity
    have hreal : (c_num : ℝ) * (U.card : ℝ) ≤ (c_den : ℝ) * ((H.cutEdges U).card : ℝ) := by
      have h1 : ((c_num : ℝ) / (c_den : ℝ)) * (U.card : ℝ) ≤
          ((1 - lam) * (3 : ℝ) / 2) * (U.card : ℝ) :=
        mul_le_mul_of_nonneg_right hgap hU_nonneg
      have h2 : ((c_num : ℝ) / (c_den : ℝ)) * (U.card : ℝ) ≤ ((H.cutEdges U).card : ℝ) := by
        linarith
      have h3 := mul_le_mul_of_nonneg_left h2 (le_of_lt hcd_pos)
      have hcancel : (c_den : ℝ) * ((c_num : ℝ) / (c_den : ℝ) * (U.card : ℝ)) =
          (c_num : ℝ) * (U.card : ℝ) := by field_simp [ne_of_gt hcd_pos]
      linarith
    exact_mod_cast hreal
  have hres := mod3Tseitin_expander_syzygy_deg_lower H hn hEdgeExp r hunbal hD
  exact ⟨H, hres.1, hres.2.1, hres.2.2.1⟩

end RhoFloor.SyzygyAvoidFloor
