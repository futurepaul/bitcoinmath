module
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section
noncomputable section
namespace RhoFloor.Track103
open Finset Real Filter Topology

def Expands {V : Type} [Fintype V] [DecidableEq V] (σ : Fin 16 → Equiv.Perm V) : Prop :=
  ∀ s : Finset V, 2*s.card ≤ Fintype.card V →
    (s.card : ℝ) ≤ ∑ i, ∑ v, if v ∈ s ∧ σ i v ∉ s then (1:ℝ) else 0

theorem coarea {V : Type} [Fintype V] [DecidableEq V]
    {σ : Fin 16 → Equiv.Perm V} (expand : Expands σ)
    (s : Finset V) (small : 2*s.card ≤ Fintype.card V)
    (g : V → ℝ) (pos : ∀ v, 0 ≤ g v) (support : ∀ v, v ∉ s → g v = 0) :
    ∑ v, g v ≤ ∑ i, ∑ v, max (g v - g (σ i v)) 0 := by
  induction s using Finset.strongInductionOn generalizing g with
  | _ s ih =>
    obtain empty|ne := s.eq_empty_or_nonempty
    · simp [show ∀ v, g v = 0 from fun v => support v (by simp [empty])]
    obtain ⟨u,hu,lo⟩ := exists_min_image s g ne
    let h v := g v - if v ∈ s then g u else 0
    have nn (v) : 0 ≤ h v := by
      unfold h
      split
      · exact sub_nonneg.mpr (lo _ ‹_›)
      simpa using pos v
    have supp (v) (e : v ∉ s.erase u) : h v = 0 := by
      by_cases a : v = u
      · simp [a,h,hu]
      have b : v ∉ s := fun m => e (mem_erase.mpr ⟨a,m⟩)
      simp [h,b,support v b]
    have sub := erase_ssubset hu
    have recStep := ih _ sub (by have := card_lt_card sub; omega) h nn supp
    have cut := mul_le_mul_of_nonneg_left (expand s small) (pos u)
    have lhs : ∑ v, g v = ∑ v, h v + g u * s.card := by
      simp [h,sum_sub_distrib,mul_comm]
    have edge (x y : V) : max (g x - g y) 0 = max (h x - h y) 0 +
        g u * (if x ∈ s ∧ y ∉ s then 1 else 0) := by
      have := pos u
      by_cases a : x ∈ s <;> by_cases b : y ∈ s
      · simp [h,a,b]
      · have := lo x a
        simp [h,a,b,support y b,max_eq_left (pos x),max_eq_left (sub_nonneg.mpr this)]
      · have := lo y b
        simp [h,a,b,support x a,max_eq_right (neg_nonpos.mpr (pos y)),
          this]
      · simp [h,a,b]
    rw [lhs]
    simpa only [edge,sum_add_distrib,mul_sum] using add_le_add recStep cut

-- A tangent inequality absorbs one thirty-second of the source value
-- per permutation. It works at p = 1 as well.
theorem scalar_energy {x y p : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 1 ≤ p) :
    max (x^p-y^p) 0 ≤ x^p/32 + (32*p)^p * |x-y|^p := by
  have pp : 0 < p := by linarith
  apply max_le _ (by positivity)
  rw [← Real.mul_rpow (by positivity) (abs_nonneg _)]
  by_cases large : x ≤ 32*p*|x-y|
  · exact (sub_le_self _ (rpow_nonneg hy p)).trans
      ((rpow_le_rpow hx large pp.le).trans (le_add_of_nonneg_left (by positivity)))
  have xp : 0 < x := lt_of_le_of_lt (by positivity) (lt_of_not_ge large)
  have t := one_add_mul_self_le_rpow_one_add
    (show -1 ≤ y/x-1 by linarith [div_nonneg hy hx]) hp
  rw [add_sub_cancel,div_rpow hy hx,le_div_iff₀ (by positivity)] at t
  have r : -1/32 ≤ p*(y/x-1) := by
    have u := mul_le_mul_of_nonneg_left (le_abs_self (x-y)) pp.le
    field_simp
    nlinarith
  have a := mul_le_mul_of_nonneg_right r (rpow_nonneg hx p)
  linarith [show 0 ≤ (32*p*|x-y|)^p by positivity]

theorem all_p_tail {V : Type} [Fintype V] [DecidableEq V]
    {σ : Fin 16 → Equiv.Perm V} (expand : Expands σ) (s : Finset V)
    (small : 2*s.card ≤ Fintype.card V) (g : V → ℝ) (pos : ∀ v, 0 ≤ g v)
    (support : ∀ v, v ∉ s → g v = 0) (p : ℝ) (hp : 1 ≤ p) :
    ∑ v, (g v)^p ≤ 2*(32*p)^p * ∑ i, ∑ v, |g v - g (σ i v)|^p := by
  have pp : 0 < p := by linarith
  have a := coarea expand s small (fun v => g v^p) (fun v => rpow_nonneg (pos v) p)
    (fun v h => by simp [support v h,zero_rpow pp.ne'])
  have b := a.trans (sum_le_sum fun i _ => sum_le_sum fun v _ =>
    scalar_energy (pos v) (pos (σ i v)) hp)
  simp only [sum_add_distrib,div_eq_mul_inv,← sum_mul,← mul_sum,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at b
  linarith only [b]

theorem median_estimate {V : Type} [Fintype V] [DecidableEq V]
    (a : V → ℝ) (ha : ∀ v, 0 ≤ a v) (b : ℝ)
    (median : Fintype.card V ≤ 2 * #{v | b ≤ a v}) :
    Fintype.card V * b ≤ 2 * ∑ v, a v := by
  by_cases h : b ≤ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) h).trans
      (mul_nonneg (by norm_num) (sum_nonneg fun i _ => ha i))
  have e : (Fintype.card V : ℝ) ≤ 2*(#{v | b ≤ a v}:ℝ) := by exact_mod_cast median
  have t := sum_le_sum (s := univ.filter fun v => b ≤ a v) fun v hv => (mem_filter.mp hv).2
  have u := t.trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => ha i))
  rw [sum_const,nsmul_eq_mul] at u
  linarith [mul_le_mul_of_nonneg_right e (le_of_not_ge h)]

theorem upper_moment {V : Type} [Fintype V] [DecidableEq V]
    {σ : Fin 16 → Equiv.Perm V} (expand : Expands σ)
    (a : V → ℝ) (d : V → V → ℝ) (b : ℝ) (hb : 0 ≤ b)
    (small : 2*#{v | b < a v} ≤ Fintype.card V)
    (metric : ∀ v w, |a v - a w| ≤ d v w) (via : ∀ v w, d v w ≤ a v + a w)
    (p : ℝ) (hp : 1 ≤ p) :
    ∑ v, ∑ w, d v w ^ p ≤ (Fintype.card V : ℝ)^2 * (4*b)^p +
      4*Fintype.card V * 4^p * (32*p)^p * ∑ i, ∑ v, d v (σ i v)^p := by
  let g := fun v => max (a v-b) 0
  have pg (v) : 0 ≤ g v := le_max_right _ _
  have diff (v w) : |g v - g w| ≤ d v w := by
    apply le_trans _ (metric v w)
    unfold g
    rw [abs_le]
    constructor <;> grind
  have t := all_p_tail expand _ small g pg (fun v h => by
    simp at h; exact max_eq_right (sub_nonpos.mpr h)) p hp
  have pp : 0 < p := by linarith
  have z := t.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum fun i _ => sum_le_sum fun v _ =>
      rpow_le_rpow (abs_nonneg _) (diff v (σ i v)) pp.le) (by positivity))
  have pair (v w) : d v w ^ p ≤ (4*b)^p + 4^p * g v^p + 4^p * g w^p := by
    have u := via v w
    have e : d v w ≤ 4 * max b (max (g v) (g w)) := by unfold g; grind
    have dn := (abs_nonneg _).trans (metric v w)
    have pv := pg v
    have pw := pg w
    have m := rpow_le_rpow dn e pp.le
    apply m.trans
    rw [mul_rpow (by norm_num : (0:ℝ) ≤ 4) hb]
    cases max_choice b (max (g v) (g w)) with
    | inl h => rw [h,mul_rpow (by norm_num : (0:ℝ) ≤ 4) hb]; linarith [show 0 ≤ (4:ℝ)^p*g v^p by positivity,show 0 ≤ (4:ℝ)^p*g w^p by positivity]
    | inr h =>
      rw [h]
      rcases max_choice (g v) (g w) with r|r
      · rw [r,mul_rpow (by norm_num : (0:ℝ) ≤ 4) pv]
        linarith [show 0 ≤ (4:ℝ)^p*b^p by positivity,show 0 ≤ (4:ℝ)^p*g w^p by positivity]
      · rw [r,mul_rpow (by norm_num : (0:ℝ) ≤ 4) pw]
        linarith [show 0 ≤ (4:ℝ)^p*b^p by positivity,show 0 ≤ (4:ℝ)^p*g v^p by positivity]
  apply (sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => pair i j).trans
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left z
    (show 0 ≤ (Fintype.card V : ℝ) * 4^p by positivity)]

end RhoFloor.Track103
