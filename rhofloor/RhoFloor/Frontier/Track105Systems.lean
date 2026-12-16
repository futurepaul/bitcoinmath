module
public import RhoFloor.Frontier.Track105Degree
public import Mathlib.Algebra.Order.BigOperators.Expect
-- Zero-test construction adapted from Track 102.
@[expose] public section
noncomputable section
namespace RhoFloor.Track105
open Finset Module
open scoped BigOperators Classical

variable {I J V : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  [AddCommGroup V] [Module Bit V] [Fintype V]

theorem tensor_mean {A R : Type} [Fintype A] [Field R] [CharZero R] (m : ℕ)
    (g : Fin m → A → R) :
    (∑ z : Fin m → A, ∏ i, g i (z i)) / (Fintype.card (Fin m → A):R) =
      ∏ i, ((∑ x, g i x)/(Fintype.card A:R)) := by
  rw [← Fintype.prod_sum g,prod_div_distrib]
  simp

theorem fair_masks [Fintype (Dual Bit V)] (v : V) (hv : v ≠ 0) (j : ℕ) :
    (𝔼 a : Fin j → Dual Bit V, ∏ i, if a i v = 0 then (1:ℝ) else 0) = (1/2:ℝ)^j := by
  let A := LinearMap.applyₗ (R := Bit) (M₂ := Bit) v
  obtain ⟨L,h⟩ := Module.Projective.exists_dual_eq_one Bit hv
  have ne : A ≠ 0 := by
    intro z
    have e : A L = 1 := h
    simp [z] at e
  have zero : ∑ a : Dual Bit V, (signBit (a v):ℝ) = 0 := by
    have z := orthogonal A
    rw [ite_eq_right ne] at z
    change ∑ a : Dual Bit V, (signBit (A a):ℝ) = 0
    rw [← Int.cast_sum,z,Int.cast_zero]
  have half : (∑ a : Dual Bit V, if a v = 0 then (1:ℝ) else 0) / Fintype.card (Dual Bit V) = 1/2 := by
    have eq (a : Dual Bit V) : (if a v = 0 then (1:ℝ) else 0) = (1+(signBit (a v):ℝ))/2 := by
      unfold signBit
      split <;> norm_num
    simp_rw [eq]
    rw [← sum_div,sum_add_distrib,zero,sum_const,card_univ,nsmul_eq_mul,
      div_eq_iff (by positivity)]
    ring
  rw [Fintype.expect_eq_sum_div_card,tensor_mean j (fun _ (a : Dual Bit V) =>
    if a v = 0 then (1:ℝ) else 0)]
  simp only [half,prod_const,card_univ,Fintype.card_fin]

omit [Module Bit V] [Fintype V] in
theorem zero_test_degree {E : Type} [AddCommGroup E] [Module Bit E] (Q : V → E)
    (j d : ℕ) (small : ∀ a : Dual Bit E, Degree d (fun x => a (Q x))) (a : Fin j → Dual Bit E) :
    Degree (j*d) (fun x => ∏ i, (1+a i (Q x))) := by
  simpa using system_degree univ d (fun i x => 1+a i (Q x))
    (fun i _ => degree_sum _ _ _ (degree_const _ _) (small (a i)))

omit [Nonempty I] in
theorem xor_union (S j : ℕ) (p : I → Fin S → Bit) (b : Fin S → Bit)
    (err : ∀ s, (𝔼 i, if p i s = b s then (0:ℝ) else 1) ≤ (1/2:ℝ)^j) :
    (𝔼 i, if ∑ s, p i s = ∑ s, b s then (0:ℝ) else 1) ≤ S*(1/2:ℝ)^j := by
  calc
    _ ≤ 𝔼 i, ∑ s, if p i s = b s then (0:ℝ) else 1 := by
      apply expect_le_expect
      intro i _
      split_ifs with h
      · apply sum_nonneg; intros; split <;> norm_num
      obtain ⟨s,hs⟩ := Function.ne_iff.mp (show p i ≠ b from fun e => h (by rw [e]))
      exact le_trans (by simp [hs]) (single_le_sum
        (f := fun s => if p i s = b s then (0:ℝ) else 1) (by intros; split <;> norm_num) (mem_univ s))
    _ ≤ _ := by
      rw [expect_sum_comm]
      simpa [nsmul_eq_mul] using sum_le_card_nsmul univ _ _ (fun s _ => err s)

end RhoFloor.Track105
