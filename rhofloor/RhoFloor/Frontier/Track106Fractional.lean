module
public import RhoFloor.Frontier.Track106Dual

@[expose] public section
noncomputable section
namespace RhoFloor.Track106
open Finset Real

open Track103
open scoped Classical
variable {D V : Type} [Fintype D] [Fintype V] [DecidableEq V] {σ : D → Equiv.Perm V}
    {M : ℕ} {b : ℝ}

-- Sum the induced-forest bound over levels, by peeling the least remaining level.
theorem weighted_forest (thin : Thin σ M) (s : Finset V) (cap : s.card ≤ M)
    (g : V → ℝ) (nn : ∀ v, 0 ≤ g v) (supp : ∀ v, v ∉ s → g v = 0) :
    (∑ i, ∑ v, min (g v) (g (σ i v))) ≤ ∑ v, g v := by
  induction s using Finset.strongInductionOn generalizing g with
  | _ s ih =>
    obtain empty|ne := s.eq_empty_or_nonempty
    · simp [show ∀ v, g v = 0 from fun v => supp v (by simp [empty])]
    obtain ⟨u,hu,lo⟩ := exists_min_image s g ne
    let h := fun v => g v - if v ∈ s then g u else 0
    have pos (v) : 0 ≤ h v := by
      unfold h; split
      · exact sub_nonneg.mpr (lo _ ‹_›)
      simpa using nn v
    have hs (v) (a : v ∉ s.erase u) : h v = 0 := by
      by_cases e : v = u
      · simp [e,h,hu]
      have c : v ∉ s := fun m => a (mem_erase.mpr ⟨e,m⟩)
      simp [h,c,supp v c]
    have prev := ih _ (erase_ssubset hu) (le_trans (card_le_card (erase_subset _ _)) cap) h pos hs
    have edge (v w : V) : min (g v) (g w) = min (h v) (h w) +
        g u * (if v ∈ s then if w ∈ s then 1 else 0 else 0) := by
      have a := nn v
      have c := nn w
      have hv := pos v
      have hw := pos w
      unfold h at *
      split_ifs <;> grind
    have old : ∑ v, g v = (∑ v, h v) + g u * s.card := by
      simp [h,sum_sub_distrib,mul_comm]
    have bill := mul_le_mul_of_nonneg_left (forest_count thin s cap) (nn u)
    rw [old]
    simp_rw [edge,sum_add_distrib,← mul_sum]
    have e : univ.filter (fun v : V => v ∈ s) = s := by ext; simp
    simp_rw [← sum_filter (p := fun v => v ∈ s),e]
    exact add_le_add prev bill

-- A coarser constant than the integral inequality suffices for the same power.
def gapPrice (b : ℝ) :=
  (1-(1/2:ℝ)^b⁻¹) * (1-((1/2:ℝ)^b⁻¹)^(b-1))

theorem gap_positive (hb : 1 < b) : 0 < gapPrice b := by
  have r := rpow_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (by positivity : 0 < b⁻¹)
  exact mul_pos (sub_pos.mpr r) (sub_pos.mpr (rpow_lt_one (by positivity) r (by linarith)))

theorem gap_charge (hb : 1 < b) {x y : ℝ} (hy : 0 ≤ y) (h : y ≤ x) :
    gapPrice b * (x^b-2*y^b) ≤ (x-y)*(x^(b-1)-y^(b-1)) := by
  have hx := hy.trans h
  have b0 : 0 < b := by linarith
  have b1 := sub_pos.mpr hb
  let z := (1/2:ℝ)^b⁻¹
  have hz : 0 ≤ z := by unfold z; positivity
  by_cases near : z*x ≤ y
  · have e := rpow_le_rpow (mul_nonneg hz hx) near b0.le
    rw [Real.mul_rpow hz hx,show z^b = 1/2 from rpow_inv_rpow (by norm_num) b0.ne'] at e
    exact (mul_nonpos_of_nonneg_of_nonpos (gap_positive hb).le (by linarith)).trans
      (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (rpow_le_rpow hy h b1.le)))
  have far := le_of_not_ge near
  have a := rpow_le_rpow hy far b1.le
  rw [Real.mul_rpow hz hx] at a
  have u := mul_le_mul (sub_le_sub_left far x) (sub_le_sub_left a (x^(b-1)))
    (sub_nonneg.mpr (rpow_le_rpow (mul_nonneg hz hx) (show z*x ≤ x by
      exact mul_le_of_le_one_left hx (rpow_le_one (by norm_num) (by norm_num) (by positivity))) b1.le
      |>.trans' (Real.mul_rpow hz hx).symm.le)) (sub_nonneg.mpr h)
  have e : x^b = x*x^(b-1) := by
    exact (by simpa using rpow_add' hx (show 1+(b-1) ≠ 0 by linarith))
  apply (mul_le_mul_of_nonneg_left (show x^b-2*y^b ≤ x^b by
    exact sub_le_self _ (by positivity)) (gap_positive hb).le).trans
  rw [e]
  exact le_trans (le_of_eq (by unfold gapPrice; unfold z; ring)) u

theorem clipped_edge (hb : 1 < b) (x y t : ℝ) :
    let u := max (x-t) 0
    let v := max (y-t) 0
    gapPrice b * (u^b+v^b-3*min (u^b) (v^b)) ≤ (x-y)*(u^(b-1)-v^(b-1)) := by
  intro u v
  have hu : 0 ≤ u := le_max_right _ _
  have hv : 0 ≤ v := le_max_right _ _
  rcases le_total x y with h|h
  · have a : u ≤ v := max_le_max (by linarith) le_rfl
    rw [min_eq_left (rpow_le_rpow hu a (by linarith)),show u^b+v^b-3*u^b = v^b-2*u^b by ring,
      ← neg_sub y x,← neg_sub (v^(b-1)) (u^(b-1)),neg_mul_neg]
    exact (gap_charge hb hu a).trans (mul_le_mul_of_nonneg_right
      (by unfold u v; grind) (sub_nonneg.mpr (rpow_le_rpow hu a (by linarith))))
  have a : v ≤ u := max_le_max (by linarith) le_rfl
  rw [min_eq_right (rpow_le_rpow hv a (by linarith)),show u^b+v^b-3*v^b = u^b-2*v^b by ring]
  exact (gap_charge hb hv a).trans (mul_le_mul_of_nonneg_right
    (by unfold u v; grind) (sub_nonneg.mpr (rpow_le_rpow hv a (by linarith))))

theorem fractional_column (thin : Thin σ M) (hb : 1 < b) (A : V → ℝ) (t : ℝ)
    (size : #{v | t < A v} ≤ M) :
    let u := fun v => max (A v-t) 0
    gapPrice b * ((2*Fintype.card D-3:ℝ)*∑ v, u v^b) ≤
      ∑ i, ∑ v, (A v-A (σ i v))*(u v^(b-1)-u (σ i v)^(b-1)) := by
  intro u
  have g := weighted_forest thin _ size (fun v => u v^b)
    (fun v => rpow_nonneg (le_max_right _ _) _) (by
      intro v h
      have h' : A v ≤ t := le_of_not_gt (fun e => h (mem_filter.mpr ⟨mem_univ _,e⟩))
      simp [u,max_eq_right (sub_nonpos.mpr h'),zero_rpow (by linarith : b ≠ 0)])
  apply le_trans _ (sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun v _ =>
    clipped_edge hb (A v) (A (σ i v)) t)
  have perm (i) : ∑ v, u (σ i v)^b = ∑ v, u v^b := Equiv.sum_comp (σ i) (fun v => u v^b)
  change _ ≤ ∑ i, ∑ v, gapPrice b*(u v^b+u (σ i v)^b-3*min (u v^b) (u (σ i v)^b))
  simp_rw [← mul_sum,sum_sub_distrib,sum_add_distrib,perm,sum_const,card_univ,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ (gap_positive hb).le
  simp_rw [← mul_sum]
  linarith

omit [DecidableEq V] in
theorem column_norm (u : V → ℝ) (h : ∀ v, 0 ≤ u v) {a : ℝ} (dual : HolderConjugate b a)
    (supp : #{v | u v ≠ 0} ≤ M) :
    ∑ v, u v ≤ (∑ v, u v^b)^b⁻¹ * (M:ℝ)^a⁻¹ := by
  have f := inner_le_Lp_mul_Lq_of_nonneg (univ.filter fun v => u v ≠ 0) dual
    (fun v _ => h v) (fun _ _ => zero_le_one)
  have eq : (∑ v ∈ univ.filter (fun v => u v ≠ 0), u v) = ∑ v, u v := by
    rw [sum_filter]; exact sum_congr rfl fun i _ => by split <;> grind
  simp only [mul_one,one_rpow,sum_const,nsmul_eq_mul,one_div,eq] at f
  apply f.trans
  exact mul_le_mul (rpow_le_rpow (sum_nonneg fun i _ => rpow_nonneg (h i) _)
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => rpow_nonneg (h i) _))
    dual.inv_nonneg) (rpow_le_rpow (by positivity) (by exact_mod_cast supp) dual.symm.inv_nonneg)
    (by positivity) (rpow_nonneg (sum_nonneg fun i _ => rpow_nonneg (h i) _) _)

-- s records the endpoint test after averaging the normalized column pairings.
theorem fractional_power {E : Type} [Fintype E] [Nonempty E] (s : E → ℝ)
    {a r θ c η : ℝ} (hr : 1 ≤ r) (ha : 0 < a) (hc : 0 ≤ c*η) (nn : ∀ i, 0 ≤ s i)
    (aggregate : (Fintype.card E:ℝ)*(c*η) ≤ (M:ℝ)^a⁻¹ * ∑ i, s i)
    (back : ∑ i, s i^r ≤ Fintype.card E * θ) :
    (c*η)^r ≤ θ * (M:ℝ)^(r/a) := by
  have _ := ha
  rw [mul_sum] at aggregate
  refine power_obstruction _ hr (fun i => mul_nonneg (by positivity) (nn i)) hc aggregate ?_
  simp_rw [Real.mul_rpow (by positivity : 0 ≤ (M:ℝ)^a⁻¹) (nn _),
    ← mul_sum,← rpow_mul (Nat.cast_nonneg M),show a⁻¹*r = r/a by ring]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right back (by positivity)

end RhoFloor.Track106
