module

public import RhoFloor.Frontier.Track78Field

/-! Counting lattice points by dilation. For k = 1 mod m, multiplication by m
permutes the residues modulo k. This provides k² small representatives in any
ideal containing m, independently of its chosen basis. -/
@[expose] public section
noncomputable section
namespace RhoFloor.Frontier.Track78
open QuadraticAlgebra Filter
open scoped Topology

variable {D m k : ℕ}

abbrev Digit (k : ℕ) := Fin k × Fin k

def digit (u : Digit k) : Order D := ⟨u.1.val, u.2.val⟩

def dilate (m : ℕ) (p : Order D × Digit k) : Order D :=
  (k : Order D) * p.1 + (m : Order D) * digit p.2

private theorem coord_unique (t : ℕ) (hk : k = m*t+1) (i j : Fin k) (x y : ℤ)
    (he : k*x + m*i.val = k*y + m*j.val) : i = j := by
  have h : (k : ℤ) ∣ (i.val : ℤ) - j.val := by
    refine ⟨i.val - (j.val : ℤ) - t*(y-x), ?_⟩
    have hk' : (k : ℤ) = (m : ℤ)*t+1 := by exact_mod_cast hk
    linear_combination -(t : ℤ) * he - (i.val - (j.val : ℤ)) * hk'
  have hz := Int.eq_zero_of_abs_lt_dvd h (by rw [abs_lt]; omega)
  exact Fin.ext (by omega)

theorem dilate_injective (t : ℕ) (hk : k = m*t+1) :
    Function.Injective (dilate (D := D) (k := k) m) := by
  rintro ⟨x,u⟩ ⟨y,v⟩ he
  have hu : u = v := by
    have hr := congrArg QuadraticAlgebra.re he
    have hi := congrArg QuadraticAlgebra.im he
    simp [dilate, digit] at hr hi
    exact Prod.ext (coord_unique t hk _ _ x.re y.re hr) (coord_unique t hk _ _ x.im y.im hi)
  subst v
  have hk0 : k ≠ 0 := by omega
  congr 1
  ext
  · have hr := congrArg QuadraticAlgebra.re he
    simp [dilate, digit, hk0] at hr
    exact hr
  · have hi := congrArg QuadraticAlgebra.im he
    simp [dilate, digit, hk0] at hi
    exact hi

private theorem coord_exists (t : ℕ) (hk : k = m*t+1) (x : ℤ) :
    ∃ y : ℤ, ∃ i : Fin k, x = k*y + m*i.val := by
  have hk0 : 0 < (k : ℤ) := by omega
  let z := -(t : ℤ)*x
  have hl := Int.emod_lt_of_pos z hk0
  have hn := Int.emod_nonneg z hk0.ne'
  refine ⟨x + m*(z/k), ⟨(z%k).toNat, by omega⟩, ?_⟩
  simp only [Int.toNat_of_nonneg hn]
  have hk' : (k : ℤ) = (m : ℤ)*t+1 := by exact_mod_cast hk
  have hz : z % k + k*(z/k) = -(t : ℤ)*x := Int.emod_add_mul_ediv z k
  linear_combination -(m : ℤ)*hz - x*hk'

theorem dilate_surjective (t : ℕ) (hk : k = m*t+1) (x : Order D) :
    ∃ p : Order D × Digit k, dilate m p = x := by
  obtain ⟨a,i,ha⟩ := coord_exists t hk x.re
  obtain ⟨b,j,hb⟩ := coord_exists t hk x.im
  refine ⟨(⟨a,b⟩,i,j), ?_⟩
  ext <;> simp [dilate, digit, ha, hb]

variable (J : Ideal (Order D)) (f : Order D →+* ℂ)

theorem dilate_mem (t : ℕ) (hk : k = m*t+1) (hm : (m : Order D) ∈ J)
    (x : Order D) (u : Digit k) : dilate m (x,u) ∈ J ↔ x ∈ J := by
  have hu : (m : Order D) * digit u ∈ J := J.mul_mem_right _ hm
  change (k : Order D) * x + (m : Order D) * digit u ∈ J ↔ _
  rw [J.add_mem_iff_left hu]
  refine ⟨fun he ↦ ?_, fun hx ↦ J.mul_mem_left _ hx⟩
  have hh := J.sub_mem he (J.mul_mem_right ((t : Order D)*x) hm)
  rw [hk, Nat.cast_add, Nat.cast_mul, Nat.cast_one, add_mul, one_mul,
    mul_assoc, add_sub_cancel_left] at hh
  exact hh

theorem digit_le (u : Digit k) : ‖f (digit u)‖ ≤ (k : ℝ) * (1 + ‖f ω‖) := by
  have eq : (digit u : Order D) = (u.1.val : Order D) + (u.2.val : Order D) * ω := by
    ext <;> simp [digit]
  rw [eq, map_add, map_mul, map_natCast, map_natCast]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_natCast, Complex.norm_natCast, mul_add, mul_one]
  gcongr
  · exact u.1.isLt.le
  · exact u.2.isLt.le

def points (r : ℝ) : Set (Order D) := {x | x ∈ J ∧ ‖f x‖ ≤ r}

theorem dilate_bound {r R : ℝ} (t : ℕ) (hk : k = m*t+1) (hm : (m : Order D) ∈ J)
    (hR : m * (1 + ‖f ω‖) ≤ R) (x : Order D) (u : Digit k) :
    (x ∈ points J f r → dilate m (x,u) ∈ points J f (k * (r+R))) ∧
    (dilate m (x,u) ∈ points J f (k * r) → x ∈ points J f (r+R)) := by
  have ha : ‖f ((m : Order D) * digit u)‖ ≤ k * R := by
    rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
    calc
      _ ≤ (m : ℝ) * (k * (1 + ‖f ω‖)) := by gcongr; exact digit_le f u
      _ = (k : ℝ) * (m * (1 + ‖f ω‖)) := by ring
      _ ≤ _ := by gcongr
  have hb : ‖f ((k : Order D)*x)‖ = k * ‖f x‖ := by
    rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
  constructor
  · rintro ⟨hx,hl⟩
    refine ⟨(dilate_mem J t hk hm x u).mpr hx, ?_⟩
    rw [dilate, map_add, mul_add]
    exact (norm_add_le _ _).trans (add_le_add (hb.trans_le (by gcongr)) ha)
  · rintro ⟨hx,hl⟩
    refine ⟨(dilate_mem J t hk hm x u).mp hx, ?_⟩
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < k by exact_mod_cast (show 0 < k by omega))
    rw [← hb, mul_add]
    have eq : f ((k : Order D) * x) = f (dilate m (x,u)) - f ((m : Order D) * digit u) := by
      simp [dilate]
    rw [eq]
    exact (norm_sub_le _ _).trans (add_le_add hl ha)

private theorem digit_card (k : ℕ) : Nat.card (Digit k) = k^2 := by
  simp [Digit, sq]

private theorem dilate_upper {r R : ℝ} (t : ℕ) (hk : k = m*t+1) (hm : (m : Order D) ∈ J)
    (hR : m * (1 + ‖f ω‖) ≤ R) (hf : Finite (points J f (k * (r+R)))) :
    Nat.card (points J f r) * k^2 ≤ Nat.card (points J f (k * (r+R))) := by
  rw [← digit_card, ← Nat.card_prod]
  let g : points J f r × Digit k → points J f (k * (r+R)) :=
    fun p ↦ ⟨dilate m (p.1.val,p.2), (dilate_bound J f t hk hm hR _ _).1 p.1.property⟩
  apply Nat.card_le_card_of_injective g
  intro a b he
  have h : (a.1.val,a.2) = (b.1.val,b.2) := dilate_injective t hk (congrArg Subtype.val he)
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Prod.mk.inj h).2

private theorem dilate_lower {r R : ℝ} (t : ℕ) (hk : k = m*t+1) (hm : (m : Order D) ∈ J)
    (hR : m * (1 + ‖f ω‖) ≤ R) (hf : Finite (points J f (r+R))) :
    Nat.card (points J f (k*r)) ≤ Nat.card (points J f (r+R)) * k^2 := by
  rw [← digit_card, ← Nat.card_prod]
  choose p hp using dilate_surjective (D := D) t hk
  let g : points J f (k*r) → points J f (r+R) × Digit k := fun x ↦
    (⟨(p x.val).1, (dilate_bound J f (r := r) t hk hm hR _ (p x.val).2).2
      (by simpa only [Prod.mk.eta, hp] using
        (show dilate m (p x.val) ∈ points J f (k*r) by rw [hp]; exact x.property))⟩,
      (p x.val).2)
  apply Nat.card_le_card_of_injective g
  intro a b he
  have eq : p a.val = p b.val := Prod.ext (congrArg (fun y ↦ y.1.val) he) (congrArg (fun y : points J f (r+R) × Digit k ↦ y.2) he)
  exact Subtype.ext ((hp _).symm.trans ((congrArg (dilate m) eq).trans (hp _)))

def density (c : ℝ) : Prop :=
  Tendsto (fun r : ℝ ↦ (Nat.card (points J f r) : ℝ) / r^2) atTop (𝓝 c)

theorem finite_points {c : ℝ} (hc : 0 < c) (ht : density J f c) (r : ℝ) :
    Finite (points J f r) := by
  obtain ⟨s,hs,he⟩ := ((eventually_ge_atTop r).and
    (ht.eventually (lt_mem_nhds hc))).exists
  have hn : Nat.card (points J f s) ≠ 0 := by
    intro h
    change 0 < (Nat.card (points J f s) : ℝ) / s^2 at he
    simp [h] at he
  have := Nat.finite_of_card_ne_zero hn
  exact Finite.of_injective (Set.inclusion (show points J f r ⊆ points J f s from
    fun _ h ↦ ⟨h.1,h.2.trans hs⟩)) (Set.inclusion_injective _)

private theorem density_scale {c : ℝ} (ht : density J f c) (hm : 0 < m) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun t : ℕ ↦ (Nat.card (points J f (((m*t+1 : ℕ) : ℝ)*r)) : ℝ) /
      ((m*t+1 : ℕ) : ℝ)^2) atTop (𝓝 (c*r^2)) := by
  have h : Tendsto (fun t : ℕ ↦ ((m*t+1 : ℕ) : ℝ)) atTop atTop := by
    apply tendsto_natCast_atTop_atTop.comp
    exact tendsto_atTop_mono (fun t ↦ by
      change t ≤ m*t+1
      exact (Nat.le_mul_of_pos_left t hm).trans (Nat.le_succ _)) tendsto_id
  refine ((ht.comp (h.atTop_mul_const hr)).mul_const (r^2)).congr' ?_
  filter_upwards with t
  simp only [Function.comp_apply, mul_pow]
  field_simp

theorem points_sandwich {c r R : ℝ} (hc : 0 < c) (ht : density J f c)
    (hm0 : 0 < m) (hm : (m : Order D) ∈ J) (hR : m * (1 + ‖f ω‖) ≤ R)
    (hr : 0 < r) :
    (Nat.card (points J f r) : ℝ) ≤ c*(r+R)^2 ∧
    c*r^2 ≤ (Nat.card (points J f (r+R)) : ℝ) := by
  have hR0 : 0 ≤ R := le_trans (by positivity) hR
  constructor
  · apply ge_of_tendsto' (density_scale J f ht hm0 (add_pos_of_pos_of_nonneg hr hR0))
    intro t
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast dilate_upper J f t rfl hm hR (finite_points J f hc ht _)
  · apply le_of_tendsto' (density_scale J f ht hm0 hr)
    intro t
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast dilate_lower J f t rfl hm hR (finite_points J f hc ht _)

end RhoFloor.Frontier.Track78
