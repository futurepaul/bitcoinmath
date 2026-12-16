module
public import RhoFloor.Frontier.Track102Walsh
public import RhoFloor.Frontier.Track102Contract

@[expose] public section
noncomputable section
namespace RhoFloor.Track102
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

omit [Nonempty I] in
theorem convex_error (w a b : I → ℝ) (total : ∑ i, w i = 1) (pos : ∀ i, 0 ≤ w i)
    (ε : ℝ) (good : ∀ i, |a i - b i| ≤ ε) :
    |(∑ i, w i * a i) - ∑ i, w i * b i| ≤ ε := by
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ i, w i * ε := sum_le_sum fun i _ => by
      rw [← mul_sub,abs_mul,abs_of_nonneg (pos i)]
      exact mul_le_mul_of_nonneg_left (good i) (pos i)
    _ = ε := by rw [← sum_mul,total,one_mul]

theorem averaged_error (a b : I → ℝ) (ε : ℝ) (good : ∀ i, |a i-b i| ≤ ε) :
    |(𝔼 i, a i) - 𝔼 i, b i| ≤ ε := by
  rw [← expect_sub_distrib]
  exact (abs_expect_le ..).trans (expect_le univ_nonempty (fun i _ => good i))

omit [Module Bit V] in
theorem pointwise_lifting (X : I → V) (f : V → Bit) (p : J → V → Bit)
    (ε ξ : ℝ) (D : ℕ) (degree : ∀ j, Degree D (p j))
    (close : ∀ x, (𝔼 j, if p j x = f x then (0:ℝ) else 1) ≤ ξ)
    (prg : ∀ q : V → Bit, Degree D q → |(𝔼 i, bitVal (q (X i))) - 𝔼 x, bitVal (q x)| ≤ ε) :
    |(𝔼 i, bitVal (f (X i))) - 𝔼 x, bitVal (f x)| ≤ ε+2*ξ := by
  have one (x : V) : |(𝔼 j, bitVal (p j x))-bitVal (f x)| ≤ ξ := by
    have h : (𝔼 j : J, bitVal (f x)) = bitVal (f x) := Fintype.expect_const _
    rw [← h,← expect_sub_distrib]
    apply (abs_expect_le ..).trans
    apply le_trans _ (close x)
    apply expect_le_expect
    intro j _
    by_cases ne : p j x = f x
    · simp [ne]
    rw [ite_eq_right ne]
    unfold bitVal
    split_ifs <;> norm_num
  have a := averaged_error _ _ ξ (fun i => one (X i))
  have b := averaged_error _ _ ξ one
  have c := averaged_error _ _ ε (fun j => prg _ (degree j))
  rw [expect_comm,abs_le] at a b
  rw [abs_le] at c ⊢
  constructor <;> linarith

theorem fair_masks [Fintype (Dual Bit V)] (v : V) (hv : v ≠ 0) (j : ℕ) :
    (𝔼 a : Fin j → Dual Bit V, ∏ i, if a i v = 0 then (1:ℝ) else 0) = (1/2:ℝ)^j := by
  let A := LinearMap.applyₗ (R := Bit) (M₂ := Bit) v
  obtain ⟨L,h⟩ := Module.Projective.exists_dual_eq_one Bit hv
  have ne : A ≠ 0 := by
    intro z
    have e : A L = 1 := h
    simp [z] at e
  have zero : ∑ a : Dual Bit V, χ (a v) = 0 := by
    have z := linear_character A
    rw [ite_eq_right ne] at z
    change ∑ a : Dual Bit V, (phase (A a):ℝ) = 0
    rw [← Int.cast_sum,z,Int.cast_zero]
  have half : (∑ a : Dual Bit V, if a v = 0 then (1:ℝ) else 0) / Fintype.card (Dual Bit V) = 1/2 := by
    have eq (a : Dual Bit V) : (if a v = 0 then (1:ℝ) else 0) = (1+χ (a v))/2 := by
      unfold χ phase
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

theorem slice_cost (N h overhead per : ℕ) (work : per ≤ 2^overhead) :
    2^(N-h)*per ≤ 2^(N-h+overhead) := by rw [pow_add]; gcongr

omit [Module Bit V] in
/-- Theorem 4.3 of arXiv:2609.28839 enters via the fooling and seed bounds. -/
theorem quasipoly_transfer (X : I → V) (f : V → Bit) (D L a : ℕ) (ε : ℝ)
    (prg : ∀ g : V → Bit, Degree D g → |(𝔼 i, bitVal (g (X i))) - 𝔼 x, bitVal (g x)| ≤ ε)
    (seed : Fintype.card I ≤ 2^(L^a)) (degree : Degree D f) (cost : ℕ) (eval : cost ≤ 2^(L^a)) :
    |(𝔼 i, χ (f (X i))) - 𝔼 x, χ (f x)| ≤ 2*ε ∧ Fintype.card I*cost ≤ 2^(2*L^a) := by
  have eq (b : Bit) : χ b = 1-2*bitVal b := by unfold χ phase bitVal; split <;> norm_num
  constructor
  · simp only [eq,expect_sub_distrib,Fintype.expect_const,← mul_expect]
    have h := abs_le.mp (prg _ degree)
    rw [abs_le]
    constructor <;> linarith
  rw [two_mul,pow_add]
  exact Nat.mul_le_mul seed eval

end RhoFloor.Track102
