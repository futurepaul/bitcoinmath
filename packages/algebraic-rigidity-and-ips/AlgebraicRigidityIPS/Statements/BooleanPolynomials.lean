module

public import AlgebraicRigidityIPS.Statements.Expansion
public import AlgebraicRigidityIPS.Statements.LocalMaps
public import AlgebraicRigidityIPS.Statements.PolynomialCalculus

@[expose] public section

namespace AlgebraicRigidityIPS.BooleanPolynomials

open AlgebraicRigidityIPS.LocalMaps

open AlgebraicRigidityIPS.Expansion

open AlgebraicRigidityIPS.PolynomialCalculus

open scoped BigOperators

private local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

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

instance {m : ℕ} : Module (ZMod 2) (BoolPoly m) where
  one_smul p := ext_coeff fun S => by simp
  mul_smul a b p := ext_coeff fun S => by simp [mul_assoc]
  smul_zero a := ext_coeff fun S => by simp
  smul_add a p q := ext_coeff fun S => by simp [mul_add]
  add_smul a b p := ext_coeff fun S => by simp [add_mul]
  zero_smul p := ext_coeff fun S => by simp

/-- Multilinear degree of `p : BoolPoly m`: `max_{S ∈ p.supp} |S|` (`0` for `0` and `1`). -/
def deg {m : ℕ} (p : BoolPoly m) : ℕ :=
  p.supp.sup Finset.card

end BoolPoly

/-- Convert pin `i` of `G : QuadPrinter m N` into its exact canonical `BoolPoly m` representation. -/
def quadToBoolPoly {m N : ℕ} (G : QuadPrinter m N) (i : Fin N) : BoolPoly m :=
  BoolPoly.const (G.constBit i) +
    (∑ a : Fin m, G.lin i a • BoolPoly.var a) +
    (∑ p ∈ upperPairs m, G.quad i p.1 p.2 • BoolPoly.monomial {p.1, p.2})

/-- Shifted pin polynomial `g_i(x) + y_i ∈ BoolPoly m` for `(G, y)`. -/
def pinPoly {m N : ℕ} (G : QuadPrinter m N) (y : Fin N → ZMod 2) (i : Fin N) : BoolPoly m :=
  quadToBoolPoly G i + BoolPoly.const (y i)

/-- **General Degree-`D` Boolean-Ring Macaulay Syzygy Certificate (`SyzygyDegDCert D G y`):**
Exhibits canonical Boolean-ring multipliers `q : Fin N → BoolPoly m` with `∀ i, (q i).deg + 2 ≤ D`
certifying the exact ideal refutation `∑ i, q i * (g_i + y_i) = 1` in `𝔽₂[x]/(x_j² - x_j)`. -/
structure SyzygyDegDCert (D : ℕ) {m N : ℕ} (G : QuadPrinter m N) (y : Fin N → ZMod 2) where
  q : Fin N → BoolPoly m
  hDeg : ∀ i : Fin N, (q i).deg + 2 ≤ D
  hSum : ∑ i : Fin N, q i * pinPoly G y i = 1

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

/-- A `ZMod 2`-linear functional on `BoolPoly m` specified directly by its values on Boolean-ring
monomials `S : Finset (Fin m)`. -/
structure DualLinear (m : ℕ) where
  evalMon : Finset (Fin m) → ZMod 2

/-- Evaluate a `DualLinear m` functional on any `p : BoolPoly m` by summing over `p.supp`. -/
def DualLinear.eval {m : ℕ} (E : DualLinear m) (p : BoolPoly m) : ZMod 2 :=
  ∑ S ∈ p.supp, E.evalMon S

namespace Reg3Graph

end Reg3Graph

end AlgebraicRigidityIPS.BooleanPolynomials
