module

public import RhoFloor.Frontier.Track78Zeta

/-! Inclusion-exclusion on prime ideals gives the Euler product directly.
We first sum over all integral ideals, with weight zero at the zero ideal. -/
@[expose] public section
noncomputable section
namespace RhoFloor.Frontier.Track78

open NumberField Ideal Filter Complex
open scoped Topology Classical

abbrev IntIdeal (D : ℕ) := Ideal (𝓞 (K D))
abbrev Pr (D : ℕ) := {I : IntIdeal D // Prime I}

variable {D : ℕ} {s : ℂ}

def wt (s : ℂ) (I : IntIdeal D) : ℂ := LSeries.term 1 s (absNorm I)

theorem wt_sum (D : ℕ) (hs : 1 < s.re) :
    HasSum (wt s : IntIdeal D → ℂ) (dedekindZeta (K D) s) := by
  have hl : LSeriesSummable (fun n ↦ (coeffs D n : ℂ)) s :=
    LSeriesSummable_of_sum_norm_bigO_and_nonneg (coeffs_bigO D) (fun _ ↦ Nat.cast_nonneg _)
      zero_le_one hs
  let normI : IntIdeal D → ℕ := absNorm
  let S (n : ℕ) := normI ⁻¹' {n}
  have fiber (n : ℕ) (I : S n) : wt s I.val = LSeries.term 1 s n := by
    unfold wt
    rw [show absNorm I.val = n from I.property]
  have ht : Summable (wt s : IntIdeal D → ℂ) := by
    apply Summable.of_norm
    rw [summable_partition (s := S) (fun _ ↦ norm_nonneg _)
      (fun i ↦ ⟨normI i, rfl, fun j hj ↦ (show normI i = j from hj).symm⟩)]
    constructor
    · intro n
      have : Finite (S n) := (Ring.HasFiniteQuotients.finite_absNorm_eq n).to_subtype
      exact .of_finite
    · apply hl.norm.congr
      intro n
      simp only [fiber, tsum_const, nsmul_eq_mul]
      by_cases hn : n = 0
      · simp [LSeries.term_def, hn]
      · simp only [LSeries.term_of_ne_zero hn, Pi.one_apply, coeffs, norm_div, norm_one,
          norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _)]
        change (Nat.card (S n) : ℝ) / ‖(n : ℂ) ^ s‖ = _
        ring
  have eq : dedekindZeta (K D) s = ∑' I : IntIdeal D, wt s I := by
    rw [zeta_series, LSeries, ← (ht.hasSum.tsum_fiberwise normI).tsum_eq]
    apply tsum_congr
    intro n
    change LSeries.term (fun n ↦ (coeffs D n : ℂ)) s n = ∑' I : S n, wt s I.val
    simp only [fiber, tsum_const, nsmul_eq_mul]
    by_cases hn : n = 0
    · simp [LSeries.term_def, hn]
    · simp only [LSeries.term_of_ne_zero hn, Pi.one_apply, coeffs, ofReal_natCast,
        div_eq_mul_inv, one_mul]
      rfl
  rw [eq]
  exact ht.hasSum

theorem wt_eq (I : IntIdeal D) (hi : I ≠ 0) :
    wt s I = (absNorm I : ℂ)^(-s) := by
  rw [wt, LSeries.term_of_ne_zero (absNorm_ne_zero_iff_mem_nonZeroDivisors.mpr
    (mem_nonZeroDivisors_iff_ne_zero.mpr hi)), Pi.one_apply, one_div, cpow_neg]

theorem wt_mul (P : Pr D) (I : IntIdeal D) : wt s (P.val*I) = wt s P.val * wt s I := by
  by_cases h : I = 0
  · simp [h, wt]
  rw [wt_eq _ (mul_ne_zero P.property.ne_zero h), wt_eq _ P.property.ne_zero,
    wt_eq _ h, map_mul, Nat.cast_mul]
  simpa using Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg (α := ℝ) (absNorm P.val))
    (Nat.cast_nonneg (absNorm I)) (-s)

def sift (s : ℂ) (S : Finset (Pr D)) (I : IntIdeal D) : ℂ :=
  if ∀ P ∈ S, ¬ P.val ∣ I then wt s I else 0

theorem sift_le (S : Finset (Pr D)) (I : IntIdeal D) : ‖sift s S I‖ ≤ ‖wt s I‖ := by
  unfold sift; split <;> simp

private theorem sieve_step (hs : 1 < s.re) (S : Finset (Pr D)) (P : Pr D) (hp : P ∉ S) :
    ∑' I, sift s (insert P S) I = (1 - wt s P.val) * ∑' I, sift s S I := by
  let g := fun I ↦ sift s S I - sift s (insert P S) I
  have hs' (T : Finset (Pr D)) : Summable (sift s T) :=
    (wt_sum D hs).summable.norm.of_norm_bounded (sift_le T)
  have hi : Function.Injective (fun I ↦ P.val * I) := fun _ _ e ↦ mul_left_cancel₀ P.property.ne_zero e
  have hr : Function.support g ⊆ Set.range (fun I ↦ P.val * I) := by
    intro I h
    by_contra hn
    have hnd : ¬ P.val ∣ I := fun ⟨a,ha⟩ ↦ hn ⟨a,ha.symm⟩
    exact h (by simp [g, sift, hnd])
  have hg (I : IntIdeal D) : g (P.val * I) = wt s P.val * sift s S I := by
    have ha : (∀ Q ∈ S, ¬ Q.val ∣ P.val*I) ↔ (∀ Q ∈ S, ¬ Q.val ∣ I) := by
      constructor
      · exact fun h Q hQ hI ↦ h Q hQ (dvd_mul_of_dvd_right hI _)
      · intro h Q hQ hd
        rcases Q.property.dvd_or_dvd hd with hq | hq
        · have : Q = P := Subtype.ext (associated_iff_eq.mp
            ((Q.property.dvd_prime_iff_associated P.property).mp hq))
          exact hp (this ▸ hQ)
        · exact h Q hQ hq
    have hz : ¬ ∀ Q ∈ insert P S, ¬ Q.val ∣ P.val * I :=
      fun h ↦ h P (Finset.mem_insert_self ..) (dvd_mul_right _ _)
    simp only [g, sift, ha, wt_mul, hz, ↓reduceIte, sub_zero, mul_ite, mul_zero]
  have he := hi.tsum_eq hr
  simp_rw [hg, tsum_mul_left] at he
  unfold g at he
  rw [(hs' S).tsum_sub (hs' _)] at he
  linear_combination he

theorem euler_limit (D : ℕ) (hs : 1 < s.re) :
    Tendsto (fun S : Finset (Pr D) ↦ (∏ P ∈ S, (1 - wt s P.val)) * dedekindZeta (K D) s)
      atTop (𝓝 1) := by
  have he (S : Finset (Pr D)) :
      (∏ P ∈ S, (1 - wt s P.val)) * dedekindZeta (K D) s = ∑' I, sift s S I := by
    induction S using Finset.induction_on with
    | empty => simpa [sift] using (wt_sum D hs).tsum_eq.symm
    | @insert p S hp ih => rw [Finset.prod_insert hp, mul_assoc, ih, sieve_step hs S p hp]
  simp_rw [he]
  let g : IntIdeal D → ℂ := fun I ↦ if I = 1 then 1 else 0
  have hg : ∑' I, g I = 1 := by simp [g]
  rw [← hg]
  refine tendsto_tsum_of_dominated_convergence (wt_sum D hs).summable.norm ?_
    (Eventually.of_forall fun S I ↦ sift_le S I)
  intro I
  apply tendsto_const_nhds.congr'
  by_cases h1 : I = 1
  · have hn (P : Pr D) : ¬ P.val ∣ 1 := fun h ↦ P.property.not_isUnit (isUnit_of_dvd_one h)
    filter_upwards with S
    have he : ∀ P ∈ S, ¬ P.val ∣ 1 := fun P _ ↦ hn P
    subst I
    unfold sift
    rw [ite_eq_left he]
    simp [wt, g]
  by_cases h0 : I = 0
  · filter_upwards with S
    simp [h0, g, sift, wt]
  obtain ⟨p,hp,hpi⟩ := WfDvdMonoid.exists_irreducible_factor
    (show ¬IsUnit I from fun h ↦ h1 ((Ideal.isUnit_iff.mp h).trans Ideal.one_eq_top.symm)) h0
  let P : Pr D := ⟨p, irreducible_iff_prime.mp hp⟩
  filter_upwards [eventually_ge_atTop ({P} : Finset (Pr D))] with S hS
  have ha : ¬ ∀ Q ∈ S, ¬ Q.val ∣ I := fun h ↦ h P (Finset.singleton_subset_iff.mp hS) hpi
  simp only [g, h1, sift, ha, ↓reduceIte]

end RhoFloor.Frontier.Track78
