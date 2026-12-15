module

public import RhoFloor.Frontier.Track94Entropy

@[expose] public section
noncomputable section
namespace RhoFloor.Track94
open Track67 Finset
open scoped Classical

open Real
variable {n r k : ℕ}

theorem interpolation_ceiling (room : r ≤ n) :
    (1/2:ℝ)^r * (∑ i ∈ range (r+1), (n.choose i : ℝ)) ≤ (3/2:ℝ)^n := by
  rw [show (3/2:ℝ) = 1/2+1 by norm_num,add_pow,mul_sum]
  simp only [one_pow,mul_one]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ room))
    (fun i _ _ => by positivity))
  apply sum_le_sum
  intro i hi
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num)
    (Nat.le_of_lt_succ (mem_range.mp hi))) (by positivity)

theorem log_ceiling (room : r ≤ n)
    (volume : (2:ℝ)^(k+1) ≤ ∑ i ∈ range (r+1), (n.choose i : ℝ)) :
    (2*n+k-r-2:ℝ) ≤ (2+log (3/2)/log 2)*n-3 ∧
    2+log (3/2)/log 2 < 2.584962501 := by
  have v := (mul_le_mul_of_nonneg_left volume (show 0 ≤ (1/2:ℝ)^r by positivity)).trans
    (interpolation_ceiling room)
  have t := Real.log_le_log (by positivity) v
  rw [Real.log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow,one_div,log_inv,
    Nat.cast_add,Nat.cast_one] at t
  have pos := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have h := checked_log (3/2) 0 10 0.40546510810 0.40546510812
    (by unfold checkLog; decide +kernel)
  norm_num at h
  constructor
  · apply le_of_mul_le_mul_right _ pos
    field_simp
    linarith
  rw [← lt_sub_iff_add_lt',div_lt_iff₀ pos]
  linarith [log_two_bounds]

theorem fixed_grading {p r : ℝ} (hp : 0 < p) (_hr : 0 ≤ r) (cap : p+r ≤ 1)
    (count : r < p/2 → p*log 2 ≤ splitEntropy p r 0) :
    p/2 ≤ r ∧ 2+p-r ≤ 7/3 := by
  suffices p/2 ≤ r from ⟨this,by linarith⟩
  by_contra! h
  have ne : r/p ≠ 2⁻¹ := ne_of_lt ((div_lt_iff₀ hp).mpr (by linarith))
  have t := count h
  simp [splitEntropy] at t
  exact (not_le.mpr (mul_lt_mul_of_pos_left (binEntropy_lt_log_two.mpr ne) hp)) t

/-- Uniform o(N) losses in the two projected volume bounds and the order count. -/
theorem prefix_tradeoff {p r a : ℝ}
    (capture : ∀ ε : ℝ, 0 < ε → ∃ u v w : ℝ, p*log 2 ≤ u+v+w ∧
      u ≤ (1-p)*binEntropy (a/(1-p))+ε ∧ v ≤ p*binEntropy ((r-a)/p)+ε ∧ w ≤ ε) :
    p*log 2 ≤ splitEntropy p r a := by
  unfold splitEntropy
  by_contra! h
  obtain ⟨u,v,w,hu,hv,hc,hw⟩ := capture _ (div_pos (sub_pos.mpr h) (by norm_num : (0:ℝ) < 4))
  linarith

theorem kernel_count {u h D t : ℕ} (hu : u ≤ h) (hd : h ≤ D)
    (count : t*2^(u*(u-1)) ≤ 2^(u*h)) :
    t * 2^(u*(u-1)) ≤ 2^(D*u) ∧ t ≤ 2^(u*(h-u)+u) := by
  constructor
  · exact count.trans (Nat.pow_le_pow_right (by decide) (by nlinarith))
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2^(u*(u-1)))
  rw [← pow_add]
  apply count.trans
  apply Nat.pow_le_pow_right (by decide)
  cases u with
  | zero => simp
  | succ u =>
    have eq := Nat.sub_add_cancel hu
    simp only [Nat.add_sub_cancel]
    nlinarith [congrArg (fun z => (u+1)*z) eq]

/-- A fixed collection of potential words, indexed by possible prefix sets.
The bad events include generator failure and the small projection ranks. -/
theorem flat_union {Ω I K W : Type} [Fintype Ω] [Fintype I] [Fintype K]
    (deficient : Finset Ω) (rankLoss : I → K → Finset Ω)
    (words : I → Finset W) (member : W → Finset Ω) {a b c : ℕ}
    (kernel : ∀ i j, (rankLoss i j).card ≤ a)
    (size : ∀ i, (words i).card ≤ b)
    (point : ∀ i x, x ∈ words i → (member x).card ≤ c)
    (slack : deficient.card + Fintype.card I * (Fintype.card K * a + b*c) < Fintype.card Ω) :
    ∃ z ∉ deficient, ∀ i, (∀ j, z ∉ rankLoss i j) ∧ (∀ x ∈ words i, z ∉ member x) := by
  let bad (i : I) := univ.biUnion (rankLoss i) ∪ (words i).biUnion member
  have hi (i : I) : (bad i).card ≤ Fintype.card K*a+b*c := by
    apply (card_union_le ..).trans
    apply Nat.add_le_add
    · apply card_biUnion_le.trans
      simpa using sum_le_card_nsmul univ (fun j => (rankLoss i j).card) a (fun j _ => kernel i j)
    exact card_biUnion_le.trans ((sum_le_card_nsmul (words i) (fun x => (member x).card) c (point i)).trans
      (Nat.mul_le_mul_right _ (size i)))
  have tot : (deficient ∪ univ.biUnion bad).card < (univ : Finset Ω).card := by
    rw [card_univ]
    apply lt_of_le_of_lt _ slack
    apply (card_union_le ..).trans
    exact Nat.add_le_add_left (card_biUnion_le.trans (by
      simpa using sum_le_card_nsmul univ (fun i => (bad i).card) _ (fun i _ => hi i))) _
  obtain ⟨z,_,hz⟩ := exists_mem_notMem_of_card_lt_card tot
  simp [bad] at hz
  exact ⟨z,hz⟩

end RhoFloor.Track94
