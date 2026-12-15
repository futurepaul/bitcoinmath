module

public import RhoFloor.Frontier.Track83Avoid

@[expose] public section
namespace RhoFloor.Track83
open Track73 Finset Matrix
open scoped Matrix
noncomputable section

def loss (a T u y : ℚ) := envelope a T u (y/(1-y))

private theorem strict_line {x y z b u t : ℚ} (hb : 0 < b)
    (h : x < y) (k : y < z) (l : z < 1) :
    (z-x)*((u+y/(1-y))*b-t) <
      (z-y)*((u+x/(1-x))*b-t) + (y-x)*((u+z/(1-z))*b-t) := by
  have hx : 0 < 1-x := by linarith
  have hy : 0 < 1-y := by linarith
  have hz : 0 < 1-z := by linarith
  field_simp
  linarith only [mul_pos hb (mul_pos (sub_pos.mpr h) (mul_pos (sub_pos.mpr k)
    (sub_pos.mpr (h.trans k))))]

theorem strict_loss {x y z a : ℚ} (T u : ℚ) (ha : 0 < a)
    (h : x < y) (k : y < z) (l : z < 1) :
    (z-x)*loss a T u y < (z-y)*loss a T u x + (y-x)*loss a T u z := by
  have step (t : ℚ) (ht : t = 1 ∨ t = T) :
      (z-x)*((u+y/(1-y))*shell a t-t) <
        (z-y)*loss a T u x + (y-x)*loss a T u z := by
    have le (w : ℚ) : (u+w/(1-w))*shell a t-t ≤ loss a T u w := by
      rcases ht with rfl|rfl
      · exact le_max_left ..
      exact le_max_right ..
    exact (strict_line (by unfold shell; positivity) h k l).trans_le
      (add_le_add (mul_le_mul_of_nonneg_left (le x) (sub_nonneg.mpr k.le))
        (mul_le_mul_of_nonneg_left (le z) (sub_nonneg.mpr h.le)))
  unfold loss envelope
  rcases le_total ((u+y/(1-y))*shell a 1-1) ((u+y/(1-y))*shell a T-T) with e|e
  · rw [max_eq_right e]; exact step T (.inr rfl)
  rw [max_eq_left e]; exact step 1 (.inl rfl)

/-- The elementary Karamata transfer. Swap first when the second bin is fuller. -/
theorem karamata {x y X Y a : ℚ} (T u : ℚ) (ha : 0 < a)
    (h : x < X) (k : 0 < y) (hx : 0 ≤ x) (hy : y ≤ Y) (hc : Y ≤ X) (hl : X < 1) :
    let r := min X (x+y)
    0 ≤ x+y-r ∧ x+y-r ≤ Y ∧ r ≤ X ∧ (r = X ∨ x+y-r = 0) ∧
    loss a T u x + loss a T u y ≤ loss a T u r + loss a T u (x+y-r) := by
  intro r
  have h₁ : r ≤ X := min_le_left ..
  have h₂ : r ≤ x+y := min_le_right ..
  have h₃ : x < r := lt_min h (by linarith)
  have h₄ : y ≤ r := le_min (hy.trans hc) (by linarith)
  refine ⟨by linarith,by linarith,h₁,?_,?_⟩
  · unfold r; rcases le_total X (x+y) with e|e
    · exact .inl (min_eq_left e)
    rw [min_eq_right e]; right; ring
  rcases h₄.eq_or_lt with e|e
  · rw [← e,add_sub_cancel_right,add_comm]
  apply le_of_mul_le_mul_left _ (show 0 < r-(x+y-r) by linarith)
  linarith only [strict_loss (x := x+y-r) T u ha (by linarith) h₃ (h₁.trans_lt hl),
    strict_loss (x := x+y-r) T u ha (by linarith) e (h₁.trans_lt hl)]

/-- Linear dual of filling a capped bin. A convex loss lies below the chord
from the empty to the full bin, including a fractionally filled final bin. -/
theorem bin_chord {a T u c h b w : ℚ} (ha : 0 < a) (hc : 0 ≤ c)
    (hh : c ≤ h) (hz : envelope a T u 0 ≤ b)
    (he : envelope a T u h ≤ b+w*(h/(1+h))) :
    envelope a T u c ≤ b+w*(c/(1+c)) := by
  have e (t : ℚ) (ht : 0 ≤ t) : loss a T u (t/(1+t)) = envelope a T u t := by
    have hp : 0 < 1+t := by positivity
    have hx : 1-t/(1+t) = 1/(1+t) := by field_simp; ring
    rw [loss,hx]; congr 1; field_simp
  rcases hc.eq_or_lt with rfl|hp
  · simpa using hz
  rcases hh.eq_or_lt with rfl|hlt
  · exact he
  let y := c/(1+c)
  let z := h/(1+h)
  have hh' : 0 < h := hp.trans hlt
  have hy : 0 < y := by unfold y; positivity
  have hl : y < z := by unfold y z; field_simp; linarith
  have hu : z < 1 := by unfold z; field_simp; linarith
  have hs := strict_loss T u ha hy hl hu
  rw [show loss a T u 0 = envelope a T u 0 by simp [loss],e c hc,e h hh'.le] at hs
  apply le_of_mul_le_mul_left _ (hy.trans hl)
  change _ ≤ b+w*z at he
  change _ ≤ z*(b+w*y)
  linarith only [hs,mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr hl.le),
    mul_le_mul_of_nonneg_left he hy.le]

def rate (l : ℚ) := (1+2*l+2*l^2)/(1+l)

theorem price_bin {a T u b p l h q : ℚ} (ha : 0 < a) (hp : 0 ≤ p)
    (hl : 0 ≤ l) (hq : l ≤ q) (hh : tilt q ≤ h)
    (hz : envelope a T u 0 ≤ b)
    (he : envelope a T u h ≤ b+p*rate l*(h/(1+h))) :
    envelope a T u (tilt q) ≤ b + p*q := by
  have hn := hl.trans hq
  have ht := (tilt_identity hn).1
  refine (bin_chord ha ht hh hz he).trans ?_
  rw [mul_assoc]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ hp
  rw [show tilt q/(1+tilt q) = q*(1+q)/(1+2*q+2*q^2) by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    unfold tilt; field_simp; ring,rate]
  field_simp
  linarith only [mul_nonneg (mul_nonneg hn (sub_nonneg.mpr hq))
    (show 0 ≤ 1+2*q+2*l+2*q*l by positivity)]

theorem tilt_mono {x y : ℚ} (hx : 0 ≤ x) (h : x ≤ y) : tilt x ≤ tilt y := by
  have hy := hx.trans h
  unfold tilt
  field_simp
  nlinarith only [h,pow_le_pow_left₀ hx h 2]

/-- For every point of the cell, the discrete right endpoint gives a
stronger leverage cap. No divisibility of the dimension by a grid size. -/
theorem continuous_domination {q P x u : ℚ} {n d : ℕ} (hd : 0 < d)
    (hq : 0 ≤ q) (hp : (n+1:ℚ)*q ≤ P) (hu : P ≤ (d:ℚ)/u)
    (hl : (n:ℚ)/d < x) (hr : x ≤ (n+1:ℚ)/d) :
    0 < x ∧ x*q ≤ 1/u := by
  have hd' : 0 < (d:ℚ) := by positivity
  refine ⟨lt_of_le_of_lt (by positivity) hl,?_⟩
  apply (mul_le_mul_of_nonneg_right hr hq).trans
  rw [div_mul_eq_mul_div,div_le_iff₀ hd',one_div,inv_mul_eq_div]
  exact hp.trans hu
