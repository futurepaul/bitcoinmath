module
public import RhoFloor.Frontier.Track111Menus

@[expose] public section
noncomputable section
namespace RhoFloor.Track111
open Finset Real Filter

theorem log_block (x : ℕ) (h : 1 < x) : 2^(Nat.clog 2 x) ≤ 2*x := by
  have a := Nat.pow_pred_clog_lt_self 2 h
  have b := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show Nat.clog 2 x ≤ (Nat.clog 2 x).pred+1 by rw [Nat.pred_eq_sub_one]; omega)
  rw [pow_succ] at b
  omega

theorem block_work {N n k r D : ℕ} {C : ℝ} (lo : n ≤ r) (hi : (r:ℝ) ≤ C*n)
    (count : N ≤ 2*2^(r-n+1)) (size : 2^k ≤ 2*D*n) :
    (↑(N/2^(n-k) : ℕ):ℝ) ≤ 8*(D:ℝ)*n*(2:ℝ)^((C-2)*n) := by
  have b : N / 2^(n-k) * 2^(n+n) ≤ 8*D*n*2^r := by
    calc
      _ ≤ N / 2^(n-k) * 2^(n-k+k+n) := by gcongr; omega
      _ = (N / 2^(n-k)*2^(n-k))*2^k*2^n := by rw [pow_add,pow_add]; ring
      _ ≤ (2*2^(r-n+1))*(2*D*n)*2^n := by
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul ((Nat.div_mul_le_self _ _).trans count) size)
      _ = 8*D*n*2^r := by
        rw [pow_succ,← Nat.sub_add_cancel lo]
        rw [Nat.add_sub_cancel,pow_add]
        ring
  have e : (↑(N/2^(n-k) : ℕ):ℝ) * (2:ℝ)^(n+n) ≤ 8*(D:ℝ)*n*(2:ℝ)^r := by exact_mod_cast b
  rw [sub_mul, Real.rpow_sub (by norm_num), ← mul_div_assoc,le_div_iff₀ (by positivity),
    two_mul,← Nat.cast_add,Real.rpow_natCast]
  apply e.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hi

theorem literal_failure {C c : ℝ} (hc : 0 < c) (low : 1 ≤ C) (sub : C < 2+c)
    (D : ℕ) (big : C+3 < D) (K : ℝ) (pos : 0 < K) (d : ℕ)
    (r N : ℕ → ℕ) (price : ∀ n, n ≤ r n ∧ (r n:ℝ) ≤ C*n)
    (prefixes : ∀ n, N n ≤ 2*2^(r n-n+1)) :
    ∀ᶠ n in atTop, let k := Nat.clog 2 (D*n)
      k ≤ n ∧
      K*(n:ℝ)^d*(1+↑(N n/2^(n-k) : ℕ)) ≤ (2:ℝ)^(c*n) ∧
      ∀ candidate : Fin (N n) → Fin (2^(n-k)) → Fin (2^k) → Bool,
        ∃ out, ∀ i, out ≠ candidate i := by
  have dp : (0:ℝ) < D := by linarith
  have d0 : 0 < D := by exact_mod_cast dp
  filter_upwards [eventually_gt_atTop 1,poly_absorb (D:ℝ) dp 1 zero_lt_one,
    prefix_clock hc sub (8*D*K) (by positivity) (d+1)] with n hn len clock
  let k := Nat.clog 2 (D*n)
  have more : 1 < D*n := by nlinarith
  have cost := block_work (price n).1 (price n).2 (prefixes n)
    (k := k) (D := D) (by rw [mul_assoc]; exact log_block _ more)
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn.le
  have full : r n-n+3 < 2^k := by
    have a : (r n:ℝ)+3 < (D:ℝ)*n := by nlinarith [(price n).2]
    have b : r n + 3 < D*n := by exact_mod_cast a
    exact (show r n-n+3 < D*n by omega).trans_le (Nat.le_pow_clog (by decide) _)
  refine ⟨?_,?_,fun candidate => literal_diagonal (by positivity) candidate
    (prefix_menu (prefixes n) full)⟩
  · simp only [pow_one,one_mul,Real.rpow_natCast] at len
    exact Nat.clog_le_of_le_pow (by exact_mod_cast len)
  have w : 1 ≤ 8*(D:ℝ)*n := by
    have : (1:ℝ) ≤ D := by exact_mod_cast d0
    nlinarith
  apply le_trans _ clock
  calc
    _ ≤ K*(n:ℝ)^d*(8*D*n*(1+2^((C-2)*n))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [mul_add,mul_one]
      exact add_le_add w cost
    _ = _ := by rw [pow_succ]; ring

/-- Cheap occurrences on the least frequent k sources. -/
theorem least_sources {I : Type} [Fintype I] [DecidableEq I] (occ : I → ℕ)
    (k C : ℕ) (size : k ≤ Fintype.card I) (budget : ∑ i, occ i ≤ C*Fintype.card I) :
    ∃ S : Finset I, S.card = k ∧ ∑ i ∈ S, occ i ≤ C*k := by
  let low := univ.filter fun i => occ i ≤ C
  by_cases h : k ≤ low.card
  · obtain ⟨S,sub,e⟩ := exists_subset_card_eq h
    refine ⟨S,e,?_⟩
    have a := sum_le_sum (s := S) fun i hi => (mem_filter.mp (sub hi)).2
    simpa [e,mul_comm] using a
  have e : Fintype.card I-k ≤ (univ \ low).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ]
    omega
  obtain ⟨T,sub,eq⟩ := exists_subset_card_eq e
  have large : ∀ i ∈ T, C ≤ occ i := by
    intro i hi
    by_contra! bad
    exact (mem_sdiff.mp (sub hi)).2 (mem_filter.mpr ⟨mem_univ _,bad.le⟩)
  have a := sum_le_sum large
  rw [sum_const,smul_eq_mul,eq,mul_comm,Nat.mul_sub] at a
  have b := (sum_sdiff (f := occ) (subset_univ T)).trans_le budget
  refine ⟨univ \ T,?_,by omega⟩
  rw [card_sdiff_of_subset (subset_univ _),card_univ,eq]
  omega

end RhoFloor.Track111
