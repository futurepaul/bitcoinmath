module

public import RhoFloor.Frontier.Track96Local

@[expose] public section
namespace RhoFloor.Track96

open Finset
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] [AddCommGroup I] {k : ℕ}
variable {L : I → Fin k → Bit} {a b c : Pin I}

def fourier (u v w : Wire I) (x y z t : ℝ) :=
  1+x*mean u+y*mean v+z*mean w+x*y*pair u v+x*z*pair u w+y*z*pair v w+x*y*z*t

private theorem pos_sign {x y : ℝ} (hx : x^2 = 1) (hy : y^2 = 1) : 0 ≤ 1+x*y := by
  linarith only [hx,hy,sq_nonneg (x+y)]

omit [AddCommGroup I] in
theorem old_law (u v w : Wire I) (x y z : ℝ) (hx : x^2 = 1) (hy : y^2 = 1)
    (hz : z^2 = 1) : 0 ≤ fourier u v w x y z (base u v w) := by
  have eq : fourier u v w x y z (base u v w) =
      avg (fun t => (1+x*spin u t)*(1+y*spin v t)*(1+z*spin w t)) := by
    unfold fourier mean pair base avg
    conv_lhs => rw [← total_mass (I := I)]
    simp only [mul_sum,← sum_add_distrib]
    exact sum_congr rfl (fun _ _ => by ring)
  rw [eq]
  exact sum_nonneg fun t _ => mul_nonneg (density_pos t).le (mul_nonneg
    (mul_nonneg (pos_sign hx (spin_sq _ _)) (pos_sign hy (spin_sq _ _))) (pos_sign hz (spin_sq _ _)))

omit [AddCommGroup I] in
private theorem source_law (p : Pin I) (w : Wire I) (s z : ℝ) (hs : s^2 = 1)
    (hz : z^2 = 1) : 0 ≤ 1+z*mean w + s*z*pair (.inr p) w := by
  have eq : 1+z*mean w+s*mean (.inr p)+s*z*pair (.inr p) w =
      avg (fun t => (1+s*spin (.inr p) t)*(1+z*spin w t)) := by
    unfold mean pair avg
    conv_lhs => rw [← total_mass (I := I)]
    simp only [mul_sum,← sum_add_distrib]
    exact sum_congr rfl (fun _ _ => by ring)
  rw [pin_fair,mul_zero,add_zero] at eq
  rw [eq]
  exact sum_nonneg fun t _ => mul_nonneg (density_pos t).le
    (mul_nonneg (pos_sign hs (spin_sq _ _)) (pos_sign hz (spin_sq _ _)))

omit [AddCommGroup I] in
private theorem coeff (p q : Pin I) (h : p ≠ q) :
    |pair (.inr p) (.inr q)| =
    (if p.1 = q.1 then (1:ℝ)/2 else 0)+(if p.2 = q.2 then (1:ℝ)/3 else 0) := by
  split <;> rename_i hl <;> split <;> rename_i hr
  · exact (h (Prod.ext hl hr)).elim
  · rw [shared_left p q hl hr]; norm_num
  · rw [shared_right p q hr hl]; norm_num
  rw [disjoint_pair p (.inr q) (show Apart p q from ⟨hl,hr⟩)]
  simp

omit [Fintype I] [AddCommGroup I] in
private theorem capacity (i j l m : I) (h : i ≠ j) (k : j ≠ l) (r : l ≠ i)
    (v : ℝ) (hv : 0 ≤ v) :
    (if i = m then v else 0)+(if j = m then v else 0)+(if l = m then v else 0) ≤ v := by
  split_ifs <;> grind

theorem matching_capacity (h : Line L a b c) (p : Pin I) :
    |pair (.inr a) (.inr p)|+|pair (.inr b) (.inr p)|+|pair (.inr c) (.inr p)| ≤ 1 := by
  obtain ⟨e,f,u,v,w,_⟩ := h
  by_cases he : shift a = shift p
  · rw [within_matching he,within_matching (e.symm.trans he),within_matching (f.symm.trans (e.symm.trans he))]
    have h₁ : a ≠ b := fun z => u.1 (congrArg Prod.fst z)
    have h₂ : b ≠ c := fun z => v.1 (congrArg Prod.fst z)
    have h₃ : c ≠ a := fun z => w.1 (congrArg Prod.fst z)
    split_ifs <;> norm_num <;> grind
  rw [coeff a p (fun h => he (by rw [h])),coeff b p (fun h => he (by rw [e,h])),
    coeff c p (fun h => he (by rw [e,f,h]))]
  linarith only [capacity _ _ _ p.1 u.1 v.1 w.1 (1/2) (by norm_num),
    capacity _ _ _ p.2 u.2 v.2 w.2 (1/3) (by norm_num)]

private theorem signed_le (x : ℝ) {s : ℝ} (hs : s^2 = 1) : -|x| ≤ s*x := by
  rcases sq_eq_one_iff.mp hs with rfl|rfl
  · simpa using neg_abs_le x
  simpa using le_abs_self x

private theorem ordered_law (inj : Function.Injective L) (τ : Signs I)
    (signs : ∀ s, τ s ^ 2 = 1) {u v w : Wire I} {x y z : ℝ}
    (hx : x^2 = 1) (hy : y^2 = 1) (hz : z^2 = 1)
    (hr : Request L τ u v w (moment L τ u v w)) :
    0 ≤ fourier u v w x y z (moment L τ u v w) := by
  obtain ⟨a,b,c,rfl,rfl,g,eq⟩ := hr
  by_cases ha : onGate a w
  · rw [(symmetric_moment inj τ _ _ _).2,(symmetric_moment inj τ (.inr b) (.inr a) w).1,
      product_multiple L τ a (.inr a) w (.inr b) rfl ha]
    have h := old_law (.inr a) (.inr b) w x y z hx hy hz
    rwa [show base (.inr a) w (.inr b) = base (.inr a) (.inr b) w by
      unfold base; congr 1; funext t; ring]
  by_cases hb : onGate b w
  · rw [(symmetric_moment inj τ _ _ _).1,product_multiple L τ b (.inr b) w (.inr a) rfl hb]
    rw [show base (.inr b) w (.inr a) = base (.inr a) (.inr b) w by
      unfold base; congr 1; funext t; ring]
    exact old_law _ _ _ _ _ _ hx hy hz
  unfold fourier
  rw [eq,pin_fair,pin_fair,disjoint_pair a (.inr b) g.2.2.1]
  rcases w with i|p
  · rw [disjoint_pair a (.inl i) ha,disjoint_pair b (.inl i) hb]
    have hm := source_law c (.inl i) (x*y*τ {a,b,c}) z (by rw [mul_pow,mul_pow,hx,hy,signs]; norm_num) hz
    linarith only [hm]
  rw [pin_fair]
  have h₁ := signed_le (pair (.inr a) (.inr p)) (s := x*z) (by rw [mul_pow,hx,hz,mul_one])
  have h₂ := signed_le (pair (.inr b) (.inr p)) (s := y*z) (by rw [mul_pow,hy,hz,mul_one])
  have h₃ := signed_le (pair (.inr c) (.inr p)) (s := x*y*z*τ {a,b,c})
    (by simp only [mul_pow,hx,hy,hz,signs,mul_one])
  linarith only [h₁,h₂,h₃,matching_capacity g p]

theorem triple_law (inj : Function.Injective L) (τ : Signs I)
    (signs : ∀ s, τ s ^ 2 = 1) (u v w : Wire I) (x y z : ℝ)
    (hx : x^2 = 1) (hy : y^2 = 1) (hz : z^2 = 1) :
    0 ≤ fourier u v w x y z (moment L τ u v w)/8 := by
  apply div_nonneg _ (by norm_num)
  have cyc (i j l : Wire I) (a b c t : ℝ) :
      fourier i j l a b c t = fourier j l i b c a t := by
    unfold fourier
    rw [pair_flip i j,pair_flip i l]; ring
  rcases moment_spec L τ u v w with (h|h|h)|h
  · exact ordered_law inj τ signs hx hy hz h
  · rw [cyc,(symmetric_moment inj τ u v w).1]
    rw [(symmetric_moment inj τ u v w).1] at h
    exact ordered_law inj τ signs hy hz hx h
  · rw [cyc,cyc v,(symmetric_moment inj τ u v w).1,(symmetric_moment inj τ v w u).1]
    rw [(symmetric_moment inj τ u v w).1,(symmetric_moment inj τ v w u).1] at h
    exact ordered_law inj τ signs hz hx hy h
  rw [h.1]
  exact old_law _ _ _ _ _ _ hx hy hz
