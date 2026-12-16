module

public import RhoFloor.Frontier.Track99Periods
public import RhoFloor.Frontier.Track99Growth
public import RhoFloor.Frontier.Track99Fourier

@[expose] public section
open Finset Module
namespace RhoFloor.Track99

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

/-- Leading coefficient functionals on the selector restriction. Apply
the highest surviving functional to any proposed nontrivial dependence. -/
theorem pivot_rank {I : Type} [Fintype I] [FiniteDimensional (ZMod 2) V]
    (row : I → V) (coeff : I → Dual (ZMod 2) V) (level : I → ℕ)
    (leading : ∀ i, coeff i (row i) = 1)
    (echelon : ∀ i j, i ≠ j → level j ≤ level i → coeff i (row j) = 0) :
    Fintype.card I ≤ finrank (ZMod 2) V := by
  classical
  suffices LinearIndependent (ZMod 2) row from this.fintype_card_le_finrank
  rw [Fintype.linearIndependent_iff]
  intro g zero i
  by_contra ne
  let S := univ.filter (fun j => g j ≠ 0)
  obtain ⟨a,ha,top⟩ := exists_max_image S level ⟨i,mem_filter.mpr ⟨mem_univ _,ne⟩⟩
  have eq := congrArg (coeff a) zero
  rw [map_sum,map_zero,sum_eq_single_of_mem a (mem_univ a)] at eq
  · rw [map_smul,leading,smul_eq_mul,mul_one] at eq
    exact (mem_filter.mp ha).2 eq
  intro j hj h
  by_cases z : g j = 0
  · simp [z]
  rw [map_smul,echelon a j (Ne.symm h) (top j (mem_filter.mpr ⟨hj,z⟩)),smul_zero]

/-- The ambient space R consists of restrictions to the nonzero locus of
the chosen selector. The functional of each union reads its coefficient
after extension by zero and multiplication by that selector. -/
theorem restricted_products {R : Submodule (ZMod 2) V} [FiniteDimensional (ZMod 2) V]
    (P U : Finset (Finset ℕ)) (Q : Finset ℕ → Finset (Finset ℕ))
    (J k : ℕ) (first : k ≤ P.card) (second : ∀ p ∈ P, k ≤ (Q p).card)
    (hits : ∀ p ∈ P, ∀ q ∈ Q p, Disjoint p q ∧ p ∪ q ∈ U)
    (degree : ∀ u ∈ U, u.card = 4*J)
    (row : U → R) (coeff : U → Dual (ZMod 2) R) (level : U → ℕ)
    (leading : ∀ i, coeff i (row i) = 1)
    (echelon : ∀ i j, i ≠ j → level j ≤ level i → coeff i (row j) = 0) :
    k^2 ≤ 2^(4*J) * finrank (ZMod 2) R := by
  apply selector_span P U Q J k _ first second hits degree
  simpa using pivot_rank row coeff level leading echelon

theorem polar_square [Fintype V] (Q c : V → ZMod 2)
    (B : V →ₗ[ZMod 2] Dual (ZMod 2) V)
    (polar : ∀ d x, Q (d+x) + Q x = B d x + c d) :
    (∑ x, phase (Q x))^2 ≤ (Fintype.card V : ℤ) * Nat.card (LinearMap.ker B) := by
  classical
  have pair (x : V) :
      ∑ y, phase (Q y) * phase (Q x) = ∑ d, phase (Q (d+x)) * phase (Q x) :=
    (Fintype.sum_equiv (Equiv.addRight x) _ _ (fun _ => rfl)).symm
  rw [sq, mul_sum]
  simp_rw [sum_mul,pair]
  rw [sum_comm]
  have bound : (∑ d, ∑ x, phase (Q (d+x)) * phase (Q x)) ≤
      ∑ d, if B d = 0 then (Fintype.card V : ℤ) else 0 := by
    apply sum_le_sum
    intro d _
    simp_rw [← phase_add,polar,phase_add]
    rw [← sum_mul, linear_character]
    split_ifs
    · have le : phase (c d) ≤ 1 := by unfold phase; split <;> norm_num
      simpa using mul_le_mul_of_nonneg_left le (Int.natCast_nonneg (Fintype.card V))
    · simp
  apply bound.trans
  rw [← sum_filter,sum_const,nsmul_eq_mul,← Fintype.card_subtype,Nat.card_eq_fintype_card,
    mul_comm]
  exact le_rfl

theorem match_expansion [Fintype V] [Fintype (Dual (ZMod 2) V)] [DecidableEq V]
    {X : Type} [Fintype X] (Q predictor : X → V) :
    (∑ φ : Dual (ZMod 2) V, ∑ x, phase (φ (Q x)) * phase (φ (predictor x))) =
      (#{x | Q x = predictor x} : ℤ) * Fintype.card (Dual (ZMod 2) V) := by
  rw [sum_comm]
  simp_rw [fourier_indicator]
  rw [card_filter,Nat.cast_sum,sum_mul]
  apply sum_congr rfl
  intro x _
  by_cases h : Q x = predictor x <;> simp [h]

theorem block_rank {E : Type} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) V] [FiniteDimensional (ZMod 2) E]
    (A : V →ₗ[ZMod 2] V) (B : E →ₗ[ZMod 2] E) :
    finrank (ZMod 2) (A.prodMap B).range =
    finrank (ZMod 2) A.range + finrank (ZMod 2) B.range := by
  rw [LinearMap.range_prodMap, (Submodule.prodEquiv A.range B.range).finrank_eq,finrank_prod]

theorem rank_examples :
    (∀ x d : ZMod 2, (d+x)*(d+x) + x*x = (0:ZMod 2) + d) ∧
    (∀ i : Fin 1, (LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2) 1 = 1 ∧
      ∀ j : Fin 1, i ≠ j → (0:ZMod 2) = 0) := by
  exact ⟨by decide,fun _ => ⟨rfl,fun _ _ => rfl⟩⟩

end RhoFloor.Track99
