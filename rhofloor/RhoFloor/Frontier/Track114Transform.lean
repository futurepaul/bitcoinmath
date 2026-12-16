module
public import RhoFloor.Frontier.Track114Return

@[expose] public section
namespace RhoFloor.Track114
open Finset Module Track105
open scoped Classical
noncomputable section

/-- Normalized inverse tables with denominators cleared. -/
theorem binary_inverse : ∀ l c : Bit,
    (∑ t : Bit × Bit, binaryWeight t.2 t.1 * signBit (t.1*l+t.2*c)) =
      2*binaryWeight l c := by
  unfold binaryWeight signBit Bit
  decide +kernel

theorem unary_inverse : ∀ l : Bit,
    (∑ t : Bit, unaryWeight 3 t * signBit (t*l)) = 2*unaryWeight 2 l := by
  unfold unaryWeight signBit Bit
  decide +kernel

variable {X : Type} [Fintype X] {p q : ℕ}

theorem second_pass (L C : X → Cube p) (U : X → Cube q) (phase : X → ℤ) :
    2^(p+q)*(∑ x, phase x * (∏ i, binaryWeight (L x i) (C x i)) *
      ∏ j, unaryWeight 2 (U x j)) =
    ∑ t : Fin p → Bit × Bit, ∑ v : Cube q,
      (∏ i, binaryWeight (t i).2 (t i).1) * (∏ j, unaryWeight 3 (v j)) *
      ∑ x, phase x * signBit ((∑ i, ((t i).1*L x i+(t i).2*C x i)) + ∑ j, v j*U x j) := by
  simp_rw [mul_sum]
  conv_rhs =>
    enter [2,t]
    rw [sum_comm]
  rw [sum_comm (s := (univ : Finset (Fin p → Bit × Bit)))]
  apply sum_congr rfl
  intro x _
  let b := fun (i : Fin p) (t : Bit × Bit) =>
    binaryWeight t.2 t.1 * signBit (t.1*L x i+t.2*C x i)
  let w := fun (i : Fin q) (v : Bit) => unaryWeight 3 v * signBit (v*U x i)
  calc
    _ = phase x * (∏ i, ∑ t, b i t) * ∏ j, ∑ v, w j v := by
      simp only [b,w,binary_inverse,unary_inverse,prod_mul_distrib,prod_const,card_univ,
        Fintype.card_fin,pow_add]
      ring
    _ = _ := by
      rw [Fintype.prod_sum b,mul_sum,sum_mul,Fintype.prod_sum w]
      apply sum_congr rfl
      intro t _
      rw [mul_sum]
      apply sum_congr rfl
      intro v _
      rw [sign_sum]
      simp only [b,w,prod_mul_distrib,phase_product]
      ring

theorem cyclic_example :
    #{p : Bit × Bit | p.1 = p.2*p.2 ∧ p.2 = p.1*p.2} = 2 := by
  unfold Bit; decide +kernel

theorem translated_example :
    (∑ p : Bit × Bit, signBit (p.1*p.2 + (p.1+1)*p.2)) = 0 ∧
    (∑ p : Bit × Bit, signBit (p.1*p.2)) = 2 := by
  unfold signBit Bit; decide +kernel

end
end RhoFloor.Track114
