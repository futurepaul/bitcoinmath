module

public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
public import Mathlib.Tactic.Ring

/-! Indicator interpolation includes the empty variety and works in every characteristic. -/

@[expose] public section
noncomputable section
namespace RhoFloor.Track80.Boolean
open MvPolynomial

variable (k : Type*) [Field k] {n : ℕ} (V : Set (Fin n → Bool))

def value (a : Fin n → Bool) (i : Fin n) : k := if a i then 1 else 0
def restrict : MvPolynomial (Fin n) k →ₐ[k] (V → k) :=
  AlgHom.pi fun a => aeval (value k a.val)

def indicator (a : Fin n → Bool) : MvPolynomial (Fin n) k :=
  ∏ i, if a i then X i else 1-X i

theorem indicator_eval (a b : Fin n → Bool) :
    aeval (value k b) (indicator k a) = if a = b then 1 else 0 := by
  rw [indicator,map_prod]
  split
  · next h =>
      subst b
      exact Finset.prod_eq_one fun i _ => by cases h : a i <;> simp [value,h]
  · next h =>
      obtain ⟨i,hi⟩ := Function.ne_iff.mp h
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      cases ha : a i <;> cases hb : b i <;> simp_all [value]

theorem onto : Function.Surjective (restrict k V) := by
  classical
  intro g
  let _ : Fintype V := Fintype.ofFinite _
  refine ⟨∑ a : V, C (g a) * indicator k a.val,?_⟩
  ext b
  change aeval (value k b.val) _ = g b
  simp only [map_sum,map_mul,indicator_eval,Subtype.val_inj]
  simp

def booleanIdeal (n : ℕ) : Ideal (MvPolynomial (Fin n) k) :=
  Ideal.span (Set.range fun i => X i ^ 2 - X i)

def vanishing : Ideal (MvPolynomial (Fin n) k) := RingHom.ker (restrict k V)

theorem boolean_le : booleanIdeal k n ≤ vanishing k V := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  apply RingHom.mem_ker.mpr
  ext a
  change aeval (value k a.val) _ = 0
  cases h : a.val i <;> simp [value,h]

abbrev CoordinateRing := MvPolynomial (Fin n) k ⧸ (booleanIdeal k n ⊔ vanishing k V)

def split : CoordinateRing k V ≃ₐ[k] (V → k) := by
  unfold CoordinateRing
  rw [sup_eq_right.mpr (boolean_le k V)]
  exact Ideal.quotientKerAlgEquivOfSurjective (onto k V)

theorem etale_collapse :
    Nonempty (CoordinateRing k V ≃ₐ[k] (V → k)) ∧ IsSemisimpleRing (CoordinateRing k V) := by
  classical
  let _ : Fintype V := Fintype.ofFinite _
  exact ⟨⟨split k V⟩,(split k V).symm.toRingEquiv.isSemisimpleRing⟩

/-- Every Koszul generator at a point has zero differential on its field factor. -/
theorem point_differential (a : V) (i : Fin n) :
    restrict k V (X i - C (value k a.val i)) a = 0 := by
  change aeval (value k a.val) _ = 0
  simp

/-- In a zero-differential algebra a defined triple contains zero. -/
theorem zero_triple {R : Type*} [Ring R] (a b c : R) (hab : a*b = 0) (hbc : b*c = 0) :
    ∃ u v : R, (0 : R → R) u = a*b ∧ (0 : R → R) v = b*c ∧ u*c+a*v = 0 :=
  ⟨0,0,hab.symm,hbc.symm,by simp⟩

end RhoFloor.Track80.Boolean
