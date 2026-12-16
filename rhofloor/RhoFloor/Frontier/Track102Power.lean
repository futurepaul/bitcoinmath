module
public import RhoFloor.Frontier.Track102Xor
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section
namespace RhoFloor.Track102
open Finset Module Polynomial Filter Asymptotics
open scoped BigOperators Classical

variable {K : Type} [Field K] [Algebra Bit K] [Fintype K]

theorem power_bias (n ℓ : ℕ) (card : Fintype.card K = 2^ℓ) (L : Dual Bit K) (live : L ≠ 0) :
    Bias (fun z : K × K => fun i : Fin n => L (z.2*z.1^i.val)) ((n:ℝ)/2^ℓ) := by
  intro a ne
  let S := univ.filter (fun i : Fin n => a (Pi.single i 1) ≠ 0)
  have expand (y : Cube n) : a y = ∑ i ∈ S, y i := by
    conv_lhs => rw [← Finset.univ_sum_single y,map_sum]
    unfold S
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    have h : Pi.single i (y i) = y i • (Pi.single i 1 : Cube n) := by
      ext j
      by_cases e : j = i <;> simp [e]
    rw [h,map_smul,smul_eq_mul]
    exact (by decide : ∀ b c : Bit, b*c = if c ≠ 0 then b else 0) _ _
  let p := ∑ i ∈ S, (X : K[X])^i.val
  have nonzero : p ≠ 0 := by
    obtain ⟨i,hi⟩ : S.Nonempty := by
      by_contra! z
      exact ne (LinearMap.ext (fun y => by simp [expand,z]))
    have one : p.coeff i.val = 1 := by
      unfold p
      rw [Polynomial.finsetSum_coeff,sum_eq_single_of_mem i hi,coeff_X_pow,ite_eq_left rfl]
      intro j _ hj
      rw [coeff_X_pow,ite_eq_right (fun h => hj (Fin.ext h.symm))]
    intro e
    simp [e] at one
  have degree : p.natDegree ≤ n :=
    natDegree_sum_le_of_forall_le _ _ (fun i _ => by rw [natDegree_X_pow]; exact i.isLt.le)
  have roots : #{x | p.eval x = 0} ≤ n := by
    apply le_trans _ degree
    apply card_le_degree_of_subset_roots
    intro x hx
    exact (mem_roots nonzero).mpr (mem_filter.mp hx).2
  have avg (x : K) :
      (𝔼 b : K, χ (a (fun i => L (b*x^i.val)))) = if p.eval x = 0 then 1 else 0 := by
    have eq (b : K) : a (fun i => L (b*x^i.val)) = L (b*p.eval x) := by
      rw [expand]
      simp [p,eval_finsetSum,mul_sum,map_sum]
    simp only [eq]
    split_ifs with hx
    · simp [hx,χ,phase]
    have zero : (𝔼 b : K, χ (L b)) = 0 := by
      have h := linear_character L
      rw [ite_eq_right live] at h
      rw [Fintype.expect_eq_sum_div_card]
      simp [χ,← Int.cast_sum,h]
    exact (Fintype.expect_equiv (Equiv.mulRight₀ _ hx) _ (fun b => χ (L b))
      (fun _ => rfl)).trans zero
  rw [← univ_product_univ,expect_product]
  simp only [avg]
  simp only [Fintype.expect_eq_sum_div_card,sum_boole,card, Nat.cast_pow,Nat.cast_ofNat]
  rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (by positivity))]
  exact div_le_div_of_nonneg_right (by exact_mod_cast roots) (by positivity)

theorem xor_error (n d ℓ : ℕ)
    [Fintype (Dual Bit (Cube n))] (card : Fintype.card K = 2^ℓ)
    (L : Dual Bit K) (live : L ≠ 0) (τ : ℝ) (lo : 0 ≤ τ) (hi : τ ≤ 4)
    (bits : (n:ℝ)/2^ℓ ≤ (τ/4)^(2^d : ℕ)) :
    Fools (fun z : Fin (d+1) → K × K => ∑ j, (fun i : Fin n => L ((z j).2*(z j).1^i.val))) (d+1) τ := by
  have h := xor_recursion (fun z : K × K => fun i : Fin n => L (z.2*z.1^i.val))
    d (τ/4) (by positivity) (by linarith) (fun a ha => (power_bias n ℓ card L live a ha).trans bits)
  rwa [show 4*(τ/4) = τ by ring] at h

/-- In particular D ≤ 0.08 log₂ n gives 2^D ≤ n^0.08. The same
estimate holds for each fixed leading coefficient strictly below one. -/
theorem subexponential (a C : ℝ) (ha : a < 1) :
    (fun n : ℝ => C * ((Real.log n)^2 * n^a)) =o[atTop] (fun n => n) := by
  have h := (isLittleO_log_rpow_rpow_atTop 2 (sub_pos.mpr ha)).mul_isBigO
    (isBigO_refl (fun n : ℝ => n^a) atTop)
  apply IsLittleO.const_mul_left
  apply h.congr'
  · filter_upwards with n
    norm_num
  filter_upwards [eventually_gt_atTop (0:ℝ)] with n hn
  rw [← Real.rpow_add hn,sub_add_cancel,Real.rpow_one]

end RhoFloor.Track102
