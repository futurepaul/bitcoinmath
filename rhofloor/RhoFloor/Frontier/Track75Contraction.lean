import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Ring

/-! Degree-20 signed contractions and their exact coloring expansion. -/
noncomputable section
namespace RhoFloor.Track75.Hyper
open Equiv Finset Matrix

abbrev V := Fin 4
abbrev E := Fin 5 × V
abbrev Blocks := Perm E
abbrev Lab := Fin 5 → Perm V
abbrev Index := V × V × V
abbrev Tensor (R : Type) := Index → R
abbrev Family (S R : Type) := S → V → R

structure Graph where
  a : Blocks
  b : Blocks
  c : Blocks

def label (B : Blocks) (p : Lab) (e : E) := p (B.symm e).1 (B.symm e).2

def parity (p : Lab) : ℤ := ∏ i, (Perm.sign (p i) : ℤ)

variable {R S : Type} [CommRing R]

def monomial (H : Graph) (T : Tensor R) (p q r : Lab) :=
  (parity p : R) * parity q * parity r *
    ∏ e, T (label H.a p e,label H.b q e,label H.c r e)

def contract (H : Graph) (T : Tensor R) :=
  ∑ p : Lab, ∑ q : Lab, ∑ r : Lab, monomial H T p q r

def polynomial (H : Graph) : MvPolynomial Index ℤ := contract H MvPolynomial.X

theorem degree_twenty (H : Graph) : (polynomial H).IsHomogeneous 20 := by
  unfold polynomial contract
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun p _ =>
    MvPolynomial.IsHomogeneous.sum _ _ _ fun q _ =>
    MvPolynomial.IsHomogeneous.sum _ _ _ fun r _ => ?_
  let f (e : E) := (MvPolynomial.X (label H.a p e,label H.b q e,label H.c r e) :
    MvPolynomial Index ℤ)
  have h := MvPolynomial.IsHomogeneous.prod univ f (fun _ => 1)
    (fun _ _ => MvPolynomial.isHomogeneous_X ℤ _)
  have h' : (∏ e, f e).IsHomogeneous 20 := by simpa [E,V] using h
  simpa [monomial,f] using h'.C_mul (parity p * parity q * parity r)

theorem eval_polynomial (H : Graph) (T : Tensor R) :
    MvPolynomial.eval₂ (Int.castRingHom R) T (polynomial H) = contract H T := by
  change MvPolynomial.eval₂Hom (Int.castRingHom R) T _ = _
  simp only [polynomial,contract,monomial,map_sum,map_mul,map_intCast,map_prod]
  simp

def blockMatrix (B : Blocks) (U : Family S R) (c : E → S) (i : Fin 5) :
    Matrix V V R := Matrix.of fun j l => U (c (B (i,l))) j

def brackets (B : Blocks) (U : Family S R) (c : E → S) :=
  ∏ i, (blockMatrix B U c i).det

def signed (B : Blocks) (U : Family S R) (c : E → S) (p : Lab) :=
  (parity p : R) * ∏ e, U (c e) (label B p e)

theorem brackets_expansion (B : Blocks) (U : Family S R) (c : E → S) :
    brackets B U c = ∑ p : Lab, signed B U c p := by
  unfold brackets
  simp_rw [Matrix.det_apply']
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [prod_mul_distrib]
  unfold signed parity
  rw [Int.cast_prod, ← Equiv.prod_comp B (fun e => U (c e) (label B p e)), Fintype.prod_prod_type]
  simp [blockMatrix,label]

variable [Fintype S]

def assemble (U W Z : Family S R) : Tensor R :=
  fun x => ∑ i, U i x.1 * W i x.2.1 * Z i x.2.2

private theorem mono_expand (H : Graph) (U W Z : Family S R) (p q r : Lab) :
    monomial H (assemble U W Z) p q r =
    ∑ c : E → S, signed H.a U c p * signed H.b W c q * signed H.c Z c r := by
  unfold monomial assemble
  rw [Fintype.prod_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [signed, Finset.prod_mul_distrib]
  ring

theorem coloring (H : Graph) (U W Z : Family S R) :
    contract H (assemble U W Z) =
      ∑ c : E → S, brackets H.a U c * brackets H.b W c * brackets H.c Z c := by
  unfold contract
  simp_rw [mono_expand,brackets_expansion,Finset.sum_mul_sum]
  simp_rw [show ∀ p q, (∑ r, ∑ c : E → S,
      signed H.a U c p * signed H.b W c q * signed H.c Z c r) =
    ∑ c : E → S, ∑ r, signed H.a U c p * signed H.b W c q * signed H.c Z c r
    from fun _ _ => Finset.sum_comm]
  simp_rw [show ∀ p, (∑ q, ∑ c : E → S, ∑ r,
      signed H.a U c p * signed H.b W c q * signed H.c Z c r) =
    ∑ c : E → S, ∑ q, ∑ r, signed H.a U c p * signed H.b W c q * signed H.c Z c r
    from fun _ => Finset.sum_comm]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm

end RhoFloor.Track75.Hyper
