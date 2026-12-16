module
public import RhoFloor.Frontier.Track102Sampling

@[expose] public section
noncomputable section
namespace RhoFloor.Track102
open Finset Real
open scoped BigOperators Classical

variable {A B I : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
  [Fintype I] [Nonempty I]

def bucket (H : A → B) (b : B) : ℝ := 𝔼 x, if H x = b then (1:ℝ) else 0

def distance (H : A → B) := (∑ b, |bucket H b - 1 / Fintype.card B|) / 2

theorem bucket_energy (H : A → B) :
    ∑ b, (bucket H b - 1/Fintype.card B)^2 =
      (𝔼 x, 𝔼 y, if H x = H y then (1:ℝ) else 0) - 1/Fintype.card B := by
  have total : ∑ b, bucket H b = 1 := by simp [bucket,← expect_sum_comm]
  have sqs : ∑ b, bucket H b ^ 2 =
      𝔼 x, 𝔼 y, if H x = H y then (1:ℝ) else 0 := by
    simp only [sq,bucket,expect_mul_expect,← expect_sum_comm]
    apply expect_congr rfl
    intro x _
    apply expect_congr rfl
    intro y _
    simp [eq_comm]
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,sqs,← sum_mul,← mul_sum,total,
    sum_const,card_univ,nsmul_eq_mul]
  field_simp
  ring

theorem hash_l2 (H : I → A → B)
    (pair : ∀ x y, x ≠ y → (𝔼 i, if H i x = H i y then (1:ℝ) else 0) ≤ 1/Fintype.card B) :
    (𝔼 i, ∑ b, (bucket (H i) b - 1/Fintype.card B)^2) ≤ (1:ℝ)/Fintype.card A := by
  simp only [bucket_energy,expect_sub_distrib,Fintype.expect_const]
  rw [sub_le_iff_le_add,expect_comm]
  apply expect_le univ_nonempty
  intro x _
  rw [expect_comm]
  calc
    _ ≤ 𝔼 y, ((if x=y then (1:ℝ) else 0) + 1/Fintype.card B) := by
      apply expect_le_expect
      intro y _
      by_cases e : x = y
      · subst y; simp
      simpa [e] using pair x y e
    _ = _ := by rw [expect_add_distrib,Fintype.expect_const,Fintype.expect_eq_sum_div_card]; simp

theorem hash_tv (H : I → A → B)
    (pair : ∀ x y, x ≠ y → (𝔼 i, if H i x = H i y then (1:ℝ) else 0) ≤ 1/Fintype.card B) :
    (𝔼 i, distance (H i)) ≤ Real.sqrt (Fintype.card B / (Fintype.card A:ℝ))/2 := by
  let h := fun i b => |bucket (H i) b - 1/Fintype.card B|
  have j := expect_mul_sq_le_sq_mul_sq univ (fun i => ∑ b, h i b) (fun _ => (1:ℝ))
  simp only [mul_one,one_pow,Fintype.expect_const] at j
  have c (i : I) : (∑ b, h i b)^2 ≤ (Fintype.card B : ℝ) *
      ∑ b, (bucket (H i) b - 1/Fintype.card B)^2 := by
    simpa [h,nsmul_eq_mul] using sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) (h i)
  have e := j.trans (expect_le_expect (fun i _ => c i))
  rw [← mul_expect] at e
  have l := e.trans (mul_le_mul_of_nonneg_left (hash_l2 H pair) (by positivity))
  rw [← mul_div_assoc,mul_one] at l
  unfold distance
  simp only [div_eq_mul_inv,← expect_mul]
  exact mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le (by simpa [h,div_eq_mul_inv] using l))
    (by positivity)

theorem aik_parameters (m : ℕ) (four : 4 ∣ m) (live : 0 < m) :
    m/2 + 8*m = 17*m/2 ∧ m + 31*m/4 = 35*m/4 ∧
    (7*m:ℝ)/(17*m/2) = 14/17 ∧ 35*m/4 - 17*m/2 = m/4 := by
  refine ⟨by omega,by omega,?_,by omega⟩
  field_simp
  ring

theorem typical_entropy (m w : ℕ) (live : 0 < m) (typical : 128*w ≤ m) :
    2^(79*m) < (255^(m-w))^10 := by
  have base : (2:ℕ)^10112 < 255^1270 := by decide +kernel
  apply lt_of_pow_lt_pow_left₀ 128 (by positivity)
  rw [← pow_mul,← pow_mul,← pow_mul,show 79*m*128 = 10112*m by ring,pow_mul]
  apply lt_of_lt_of_le (Nat.pow_lt_pow_left base (by omega))
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem noise_tail (f : A → ℝ) (binary : ∀ a, f a = 0 ∨ f a = 1)
    (rate : (𝔼 a, f a) = 1/256) (m : ℕ) :
    (𝔼 z : Fin m → A, if (m:ℝ)/128 < ∑ i, f (z i) then (1:ℝ) else 0) ≤
      2*exp (-(m:ℝ)*(1/256)^2/2) := by
  have range1 (x y : A) : |f x-f y| ≤ 1 := by
    rcases binary x with h|h <;> rcases binary y with g|g <;> rw [h,g] <;> norm_num
  apply le_trans _ (hoeffding m f range1 _ (by norm_num : (0:ℝ) ≤ 1/256))
  apply expect_le_expect
  intro z _
  unfold miss
  split_ifs with h j <;> norm_num
  simp only [sampleGap,rate,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at j
  linarith [le_abs_self ((∑ i, f (z i)) - (m:ℝ)*(1/256))]

theorem aik_distance (H : I → A → B) (m : ℕ)
    (large : (2:ℝ)^((79/10:ℝ)*m) ≤ Fintype.card A)
    (width : (Fintype.card B:ℝ) = 2^((31/4:ℝ)*m))
    (pair : ∀ x y, x ≠ y → (𝔼 i, if H i x = H i y then (1:ℝ) else 0) ≤ 1/Fintype.card B) :
    (𝔼 i, distance (H i)) ≤ (1/2:ℝ)*2^(((31/4:ℝ)-79/10)*m/2) := by
  apply (hash_tv H pair).trans
  rw [width,one_div,inv_mul_eq_div]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [Real.sqrt_eq_rpow]
  conv_rhs => rw [sub_mul,div_eq_mul_one_div,Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
    Real.rpow_sub (by norm_num : (0:ℝ) < 2)]
  exact Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left (by positivity) (by positivity) large)
    (by norm_num)

theorem fix_matrix (loss : I → A → ℝ) (bad : A → Prop) (δ tail : ℝ)
    (nonneg : 0 ≤ δ) (typical : ∀ a, ¬bad a → (𝔼 i, loss i a) ≤ δ)
    (rare : (𝔼 a, if bad a then (1:ℝ) else 0) ≤ tail)
    (bounded : ∀ i a, loss i a ≤ 1) :
    ∃ i, (𝔼 a, loss i a) ≤ δ + tail := by
  suffices (𝔼 i, 𝔼 a, loss i a) ≤ δ+tail by
    obtain ⟨i,_,hi⟩ := exists_le_of_expect_le univ_nonempty this
    exact ⟨i,hi⟩
  rw [expect_comm]
  apply le_trans _ (add_le_add le_rfl rare)
  rw [← Fintype.expect_const (ι := A) δ,← expect_add_distrib]
  apply expect_le_expect
  intro a _
  split
  · exact (expect_le univ_nonempty (fun i _ => bounded i a)).trans (by linarith)
  next h => simpa using typical a h

end RhoFloor.Track102
