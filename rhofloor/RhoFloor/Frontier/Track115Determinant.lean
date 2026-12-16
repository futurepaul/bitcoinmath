module
public import RhoFloor.Frontier.Track115Sampling

@[expose] public section
namespace RhoFloor.Track115
open Finset Module Track105 Track114
open scoped Classical
noncomputable section

variable {k b : ℕ}

def full (h : Fin k → Cube k) : Bit := if LinearIndependent Bit h then 1 else 0

def probability (k : ℕ) : ℝ :=
  ((∏ i : Fin k, (2^k-2^i.val : ℕ)):ℝ) / ((2:ℝ)^k)^k

theorem determinant_mean (k : ℕ) :
    (∑ h : Fin k → Cube k, (signBit (full h):ℝ)) =
      Fintype.card (Fin k → Cube k) * (1-2*probability k) := by
  have count : #{h : Fin k → Cube k | LinearIndependent Bit h} =
      ∏ i : Fin k, (2^k-2^i.val : ℕ) := by
    rw [← determinant_count,Nat.card_eq_fintype_card,Fintype.card_subtype]
  have e (h : Fin k → Cube k) : (signBit (full h):ℝ) =
      1-(if LinearIndependent Bit h then 2 else 0) := by
    by_cases a : LinearIndependent Bit h <;> norm_num [full,a,signBit]
  simp_rw [e]
  rw [sum_sub_distrib,← sum_filter,sum_const,sum_const,count,card_univ]
  simp only [nsmul_eq_mul,show Fintype.card (Fin k → Cube k) = (2^k)^k by simp [Cube,Bit,ZMod.card],
    Nat.cast_pow,Nat.cast_ofNat,Nat.cast_prod,probability]
  field_simp

theorem product_probability (k : ℕ) :
    probability k = ∏ i : Fin k, (1-(2:ℝ)^i.val/2^k) := by
  unfold probability
  rw [show ((2:ℝ)^k)^k = ∏ _ : Fin k, (2:ℝ)^k by simp,← prod_div_distrib]
  apply prod_congr rfl
  intro i _
  rw [Nat.cast_sub (Nat.pow_le_pow_right (by decide) i.isLt.le)]
  push_cast
  rw [sub_div,div_self (by positivity)]

variable {V : Type} [AddCommGroup V] [Module Bit V]

def blockSum (blocks : Fin b → V →ₗ[Bit] Cube k) (x : V) := ∑ j, monomial (blocks j x)

theorem top_difference (blocks : Fin b → V →ₗ[Bit] Cube k) (h : Fin k → V) (x : V) :
    cubeSum (blockSum blocks) h x = ∑ j, full (fun i => blocks j (h i)) := by
  unfold cubeSum blockSum
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  have e := determinant_test (Fintype.linearCombination Bit (fun i => blocks j (h i))) (blocks j x)
  simpa only [full,linearIndependent_iff_injective_fintypeLinearCombination,
    Fintype.linearCombination_apply,map_add,map_sum,map_smul] using e

/-- The equivalence groups the independent directions by block and keeps
all remaining randomness. The linear balancing bit is absorbed in q. -/
theorem sampling_obstruction [Fintype V] {K : Type} [Fintype K]
    (blocks : Fin b → V →ₗ[Bit] Cube k)
    (e : (Fin k → V) ≃ (Fin b → Fin k → Cube k) × K)
    (grouped : ∀ h j i, (e h).1 j i = blocks j (h i))
    (q : V → Bit) (d : ℕ) (deg : Degree d q) (lt : d < k) :
    signMean (blockSum blocks+q) ^ (2^k) ≤ (1-2*probability k)^b := by
  apply (lower_degree _ _ deg lt).trans
  have eq (h : Fin k → V) : signMean (cubeSum (blockSum blocks) h) =
      ∏ j, (signBit (full ((e h).1 j)):ℝ) := by
    have r (j) : (e h).1 j = fun i => blocks j (h i) := funext (grouped h j)
    simp only [signMean,avg,top_difference,phase_product,sum_const,nsmul_eq_mul,card_univ,
      Int.cast_prod,r]
    field_simp
  simp_rw [eq]
  unfold avg
  rw [independent_moment b e (fun z => (signBit (full z):ℝ)) _ (determinant_mean k)]
  exact le_of_eq (by field_simp)

theorem density_difference (p q : Bit) :
    (1+signBit p)*signBit q-signBit q = signBit (p+q) := by
  rw [sign_sum]
  ring

end
end RhoFloor.Track115
