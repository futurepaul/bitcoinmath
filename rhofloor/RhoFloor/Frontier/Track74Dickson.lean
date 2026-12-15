module

public import RhoFloor.Frontier.Track74Affine

@[expose] public section

noncomputable section
namespace RhoFloor.Track74
open Finset

variable {n : ℕ} {V : Finset (Cube n)} {q : Cube n → F} {u v : Cube n}

structure Pivot (V : Finset (Cube n)) (q : Cube n → F) (u v : Cube n) : Prop where
  left : Stable V u
  right : Stable V v
  cross : ∀ x, diff (diff q u) v x = 1

def residual (V : Finset (Cube n)) (q : Cube n → F) (u v : Cube n) :=
  cut (cut V (diff q u) 0) (diff q v) 0

theorem Pivot.reverse (h : Pivot V q u v) (x) : diff (diff q v) u x = 1 := by
  rw [← h.cross x]
  simp only [diff, add_right_comm x u v]
  exact add_add_add_comm _ _ _ _

theorem Pivot.stable (h : Pivot V q u v) : Stable (cut V (diff q u) 0) u := by
  intro x hx
  obtain ⟨hx, he⟩ := (mem_cut ..).mp hx
  exact (mem_cut ..).mpr ⟨h.left x hx, by rw [diff, undo, add_comm]; exact he⟩

theorem Pivot.size (h : Pivot V q u v) :
    V.card = 4 * (residual V q u v).card := by
  rw [half_card h.right h.cross, half_card h.stable h.reverse]
  unfold residual; omega

theorem flip_sign {a b : F} (h : a+b = 1) : sign a = -sign b := by
  rw [show a = 1+b by rw [← h, cancel], sign_add, sign_one, neg_one_mul]

theorem Pivot.reduce (h : Pivot V q u v) :
    bias V q = 2 * bias (residual V q u v) q := by
  unfold bias residual
  rw [sum_split h.right h.cross, sum_split h.stable h.reverse, mul_sum]
  refine sum_congr rfl fun x hx => ?_
  simp only [mem_cut] at hx
  have he : q (x+u) = q x := by
    exact add_right_cancel (hx.1.2.trans (twice (q x)).symm)
  have hf : q (x+v) = q x := by
    exact add_right_cancel (hx.2.trans (twice (q x)).symm)
  have hg := h.reverse x
  rw [diff, hx.2, add_zero] at hg
  rw [flip_sign hg, he, hf]
  ring

theorem balanced (hs : Stable V u) (h : ∀ x ∈ V, diff q u x = 1) : bias V q = 0 := by
  have e : (∑ x ∈ V, sign (q x)) = ∑ x ∈ V, -sign (q x) := by
    refine sum_bij' (fun x _ => x+u) (fun x _ => x+u) hs hs (fun _ _ => undo ..)
      (fun _ _ => undo ..) ?_
    intro x hx
    rw [flip_sign (h x hx), neg_neg]
  rw [sum_neg_distrib] at e
  unfold bias; linarith

/-- A trace of hyperbolic pair eliminations. Each pair contributes the term a*b
on the four translates of its residual slice. The final slice is affine. -/
inductive Normal (q : Cube n → F) : Finset (Cube n) → ℕ → ℝ → Prop
  | stop {V : Finset (Cube n)} {b : F} (h : ∀ x ∈ V, q x = b) : Normal q V 0 (sign b)
  | flip {V : Finset (Cube n)} {u : Cube n} (hs : Stable V u)
      (h : ∀ x ∈ V, diff q u x = 1) (endSlice : ¬ ∃ a b, Pivot V q a b) : Normal q V 0 0
  | pair {V : Finset (Cube n)} {u v : Cube n} {m : ℕ} {c : ℝ}
      (p : Pivot V q u v) (next : Normal q (residual V q u v) m c) :
      Normal q V (m+1) c

theorem normal_exists {V : Finset (Cube n)} (hV : Flat V) (hq : Deg 2 q) :
    ∃ m c, Normal q V m c := by
  by_cases h : ∃ u v, Pivot V q u v
  · obtain ⟨u,v,p⟩ := h
    by_cases h0 : V.card = 0
    · rw [card_eq_zero.mp h0]
      exact ⟨0, sign 0, .stop (by simp)⟩
    have hlt : (residual V q u v).card < V.card := by have := p.size; omega
    obtain ⟨m,c,hs⟩ := normal_exists (V := residual V q u v) ((hV.cut (hq u) 0).cut (hq v) 0) hq
    exact ⟨_, _, .pair p hs⟩
  by_cases hc : ∃ b, ∀ x ∈ V, q x = b
  · obtain ⟨b,hb⟩ := hc
    exact ⟨_, _, .stop hb⟩
  push Not at hc
  obtain ⟨x,hx,_⟩ := hc 0
  obtain ⟨y,hy,hyx⟩ := hc (q x)
  have hs := hV.direction hx hy
  refine ⟨_, _, .flip hs ?_ h⟩
  intro z hz
  have he : diff q (x+y) z = diff q (x+y) x := by
    by_contra hn
    exact h ⟨_, _, hs, hV.direction hz hx, toggle_of_ne (hq _) hn⟩
  rw [he, diff, add_comm x (x+y), add_comm x y, undo]
  exact (show ∀ a b : F, a ≠ b → a+b = 1 by decide) _ _ hyx
termination_by V.card

theorem Normal.formula {m : ℕ} {c : ℝ} (h : Normal q V m c) :
    (c = 0 ∨ c = 1 ∨ c = -1) ∧ 4^m ∣ V.card ∧ bias V q * 2^m = V.card * c := by
  induction h with
  | @stop V b h =>
    have e : bias V q = V.card * sign b := by
      unfold bias
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun x hx => congrArg sign (h x hx)
    rcases bit b with rfl|rfl <;> simp [e]
  | flip hs h _ => simp [balanced hs h]
  | @pair V u v m c p _ ih =>
    refine ⟨ih.1, ?_, ?_⟩
    · rw [pow_succ', p.size]
      exact Nat.mul_dvd_mul_left _ ih.2.1
    · rw [p.reduce, p.size, Nat.cast_mul, pow_succ]
      push_cast
      rw [mul_assoc (4 : ℝ), ← ih.2.2]
      ring

/-- The division-free form works even on a singleton or an empty slice. -/
theorem dickson (hV : Flat V) (hq : Deg 2 q) :
    ∃ m c, Normal q V m c ∧ (c = 0 ∨ c = 1 ∨ c = -1) ∧ 4^m ∣ V.card ∧
      (sat V q : ℝ) = (V.card - V.card * c / 2^m) / 2 := by
  obtain ⟨m,c,h⟩ := normal_exists hV hq
  obtain ⟨hc,hd,he⟩ := h.formula
  exact ⟨m,c,h,hc,hd, by rw [exact_sat, ← he, mul_div_cancel_right₀ _ (by positivity)]⟩

end RhoFloor.Track74
