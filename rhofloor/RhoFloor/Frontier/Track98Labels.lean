module

public import RhoFloor.Frontier.Track98Leaves

@[expose] public section
noncomputable section
namespace RhoFloor.Track98
open Track67 Finset Module Submodule
open scoped Classical

theorem label_slack :
    (63+(0.04:ℚ)*1024)*2/1024 = 0.203046875 ∧ (0.203046875:ℚ) < 0.21 ∧
    (0.039:ℚ)*(2+31) = 1.287 ∧ (1.03:ℚ) < 1.287 ∧ 64*1024 = 65536 := by norm_num

theorem block_count {m : ℕ} (d : Fin m → ℚ) (p : ℚ) (hp : 0 < p) (upper : ∀ i, d i ≤ p)
    (total : (63 + 0.04*m)*p < ∑ i, d i) :
    64 ≤ (univ.filter fun i => 0.04*p ≤ d i).card := by
  let S := univ.filter fun i => 0.04*p ≤ d i
  have h (i : Fin m) : d i ≤ 0.04*p + if i ∈ S then p else 0 := by
    by_cases e : i ∈ S
    · rw [ite_eq_left e]; linarith [upper i]
    rw [ite_eq_right e,add_zero]
    exact le_of_not_ge fun he => e (mem_filter.mpr ⟨mem_univ _,he⟩)
  have t := sum_le_sum (s := univ) (fun i _ => h i)
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,card_univ,Fintype.card_fin,
    filter_mem_eq_inter,univ_inter] at t
  simp only [nsmul_eq_mul] at t
  change 64 ≤ S.card
  by_contra! bad
  have r : (S.card:ℚ) ≤ 63 := by exact_mod_cast (show S.card ≤ 63 by omega)
  nlinarith

abbrev Slots (D : ℕ → ℕ) (S : Finset ℕ) := Σ i : S, Fin (D i)

def weight {D : ℕ → ℕ} {S : Finset ℕ} (z : Slots D S) : ℚ := 1 / (D z.1 : ℚ)

theorem slot_mass {S : Finset ℕ} {D : ℕ → ℕ} (pos : ∀ i ∈ S, 0 < D i) :
    ∑ z : Slots D S, weight z = (S.card : ℚ) := by
  rw [Fintype.sum_sigma]
  have one (i : S) : ∑ j : Fin (D i), weight (D := D) (S := S) ⟨i,j⟩ = 1 := by
    have t : (D i : ℚ) ≠ 0 := by exact_mod_cast (pos _ i.property).ne'
    simp [weight,t]
  simp_rw [one]
  simp

theorem isolation {I J : Finset ℕ} {D : ℕ → ℕ}
    (size : I.card = J.card) (p : ∀ i ∈ I, 0 < D i) (q : ∀ j ∈ J, 0 < D j)
    (dec : ∀ i ∈ I, ∀ j ∈ J, i < j → D j < D i)
    (pay : Slots D I ↪ Slots D J) (tri : ∀ z, z.1.val ≤ (pay z).1.val) : J = I := by
  have strict (z : Slots D I) (h : z.1.val < (pay z).1.val) : weight z < weight (pay z) := by
    apply one_div_lt_one_div_of_lt
    · exact_mod_cast q _ (pay z).1.property
    exact_mod_cast dec _ z.1.property _ (pay z).1.property h
  have le (z : Slots D I) : weight z ≤ weight (pay z) := by
    rcases (tri z).eq_or_lt with h|h
    · simp only [weight,h,le_refl]
    exact (strict z h).le
  have mass : ∑ z : Slots D I, weight (pay z) ≤ ∑ z : Slots D I, weight z := by
    rw [slot_mass p,size,← slot_mass q,← sum_image (g := pay) pay.injective.injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun z _ _ => by unfold weight; positivity)
  symm
  refine eq_of_subset_of_card_le (fun i hi => ?_) size.ge
  let z : Slots D I := ⟨⟨i,hi⟩,⟨0,p i hi⟩⟩
  rcases (tri z).eq_or_lt with e|e
  · change i = _ at e
    exact e.symm ▸ (pay z).1.property
  exact (mass.not_gt (sum_lt_sum (fun u _ => le u) ⟨z,mem_univ _,strict z e⟩)).elim

variable {K : Type} [Field K] [CharP K 2] [Algebra B K] {d : ℕ}

def mooreRows (v : Fin d → K) : Matrix (Fin d) (Fin d) K :=
  Matrix.of fun i j => v i ^ (2^j.val)

theorem moore_test (v : Fin d → K) :
    (mooreRows v).det ≠ 0 ↔ LinearIndependent B v := by
  rw [← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,← Matrix.linearIndependent_row_iff_isUnit]
  refine ⟨fun strong => ?_,fun binary => moore_square v binary⟩
  have h : LinearIndependent B (mooreRows v).row := strong.restrict_scalars (by
    simpa [Algebra.smul_def] using (algebraMap B K).injective)
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  apply Fintype.linearIndependent_iff.mp h
  ext j
  have e := congrArg (fun x : K => x^(2^j.val)) hc
  simp only [sum_pow_char_pow 2 j.val,zero_pow (by positivity : (2:ℕ)^j.val ≠ 0)] at e
  rw [Finset.sum_apply,Pi.zero_apply]
  refine Eq.trans (sum_congr rfl ?_) e
  intro i _
  rcases bit (c i) with r|r <;> simp [r,mooreRows,Matrix.row]

theorem moore_kernel (v : Fin d → K) (hv : LinearIndependent B v) (x : K) :
    (mooreRows (Fin.cons x v)).det = 0 ↔ x ∈ span B (Set.range v) := by
  rw [← not_iff_not,← Ne.eq_def,moore_test,linearIndependent_finCons]
  simp [hv]

/-- Finite character inversion with the affine offset already included in each error. -/
theorem balanced {q : ℕ} (hq : 0 < q) (bias : Fin q → ℚ) (δ p : ℚ)
    (bound : ∀ i, |bias i| ≤ δ) (inversion : (q:ℚ)*p = 1 + ∑ i, bias i) :
    |p-1/q| ≤ δ := by
  have e := (Finset.abs_sum_le_sum_abs bias univ).trans
    (sum_le_sum (s := univ) (fun i _ => bound i))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at e
  have h : 0 < (q : ℚ) := by exact_mod_cast hq
  apply le_of_mul_le_mul_left _ h
  rw [← abs_of_pos h,← abs_mul,abs_of_pos h,mul_sub,mul_one_div,div_self h.ne',inversion]
  simpa using e

end RhoFloor.Track98
