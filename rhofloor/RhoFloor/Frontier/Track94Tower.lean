module

public import RhoFloor.Frontier.Track67Tower
public import Mathlib.FieldTheory.Finite.Trace

@[expose] public section
noncomputable section
namespace RhoFloor.Track94
open Track67 Finset
open scoped Classical

open Polynomial

variable {K : Type} [Field K] [CharP K 2]

theorem tower_irreducible [Finite K] [Algebra B K] (a : K) (trace : Algebra.trace B K a = 1) :
    Irreducible (X^2+X+C a) := by
  have deg : (X^2+X+C a).natDegree = 2 := by
    rw [natDegree_add_C,natDegree_add_eq_left_of_natDegree_lt (by simp),natDegree_X_pow]
  apply irreducible_of_degree_le_three_of_not_isRoot (by rw [deg]; decide)
  intro x hx
  have eq : x^2+x = a := CharTwo.add_eq_zero.mp (by simpa [IsRoot] using hx)
  have sq := Algebra.trace_eq_of_algEquiv (FiniteField.frobeniusAlgEquivOfAlgebraic B K) x
  rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic,show Fintype.card B = 2 from ZMod.card _] at sq
  rw [← eq,map_add,sq,twice] at trace
  exact zero_ne_one trace

theorem relative_seed (a : K) :
    let f := X^2+X+C a
    Algebra.trace K (AdjoinRoot f) (a • AdjoinRoot.root f) = a := by
  intro f
  have monic : f.Monic := by
    unfold f
    rw [add_assoc]
    exact monic_X_pow_add (by simp)
  have deg : f.natDegree = 2 := by
    unfold f
    rw [natDegree_add_C,natDegree_add_eq_left_of_natDegree_lt (by simp),natDegree_X_pow]
  let : Nontrivial (AdjoinRoot f) := AdjoinRoot.nontrivial f (by
    rw [degree_eq_natDegree monic.ne_zero,deg]; simp)
  have t := (AdjoinRoot.powerBasis monic.ne_zero).trace_gen_eq_nextCoeff_minpoly
  rw [AdjoinRoot.minpoly_powerBasis_gen_of_monic monic,AdjoinRoot.powerBasis_gen,
    nextCoeff_of_natDegree_pos (by omega),deg] at t
  have co : f.coeff (2-1) = 1 := by simp [f,coeff_X_pow]
  rw [map_smul,t,co,show (-1:K) = 1 from neg_eq_iff_add_eq_zero.mpr (CharTwo.add_self_eq_zero _)]
  simp

theorem tower_width (l : ℕ) :
    ∃ a : GaloisField 2 (2^l), (∀ x, x^2+x ≠ a) ∧
      Nonempty (GaloisField 2 (2^l) ≃ₗ[B] Cube (2^l)) :=
  ⟨(tower l).seed,(tower l).missing,⟨(tower l).bits⟩⟩

section
variable {R : Type} [CommSemiring R]

def combine (p q : R × R) := (p.1*q.1,p.2+p.1*q.2)

theorem combine_assoc (p q r : R × R) :
    combine (combine p q) r = combine p (combine q r) := by
  simp [combine,mul_add,add_assoc,mul_assoc]

theorem power_and_sum (z : R) (m n : ℕ) :
    combine (z^m,∑ i ∈ range m, z^i) (z^n,∑ i ∈ range n, z^i) =
    (z^(m+n),∑ i ∈ range (m+n), z^i) := by
  simp [combine,sum_range_add,pow_add,mul_sum]

end

end RhoFloor.Track94
