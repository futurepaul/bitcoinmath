module

public import RhoFloor.Frontier.Track79Magic

@[expose] public section
namespace RhoFloor.Track79
noncomputable section
open Track58 Track70 Finset

variable {V : Type} [AddCommGroup V] [Module Bit V] [Fintype V]

/-- Ternary closure describes affine flats over the binary field, allowing empty cells. -/
def Flat (S : Finset V) := ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x + (y+z) ∈ S

def fraction (S : Finset V) : ℚ := S.card / Fintype.card V

open Classical in
def cut (S : Finset V) (h : BoolFn V) (x : V) := if x ∈ S then phase (h x) else 0

omit [Fintype V] in
theorem Flat.shift {S : Finset V} (hs : Flat S) {y z : V} (hy : y ∈ S) (hz : z ∈ S) (x : V) :
    x + (y+z) ∈ S ↔ x ∈ S :=
  ⟨fun h => by simpa only [cancel₂] using hs _ h y hy z hz,fun h => hs _ h y hy z hz⟩

theorem flat_walsh {S : Finset V} (hs : Flat S) {h : BoolFn V} (hh : h ∈ RM V 1)
    (b : D V) :
    walsh (cut S h) b = 0 ∨ walsh (cut S h) b ^ 2 = fraction S ^ 2 := by
  classical
  let g (x : V) := cut S h x * phase (b x)
  change avg g = 0 ∨ avg g ^ 2 = _
  by_cases h0 : avg g = 0
  · exact Or.inl h0
  right
  have hn : S.Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty] at he
    simp [g,cut,he,avg_const] at h0
  obtain ⟨z,hz⟩ := hn
  have he (y : V) (hy : y ∈ S) : g y = g z := by
    let t := y+z
    let k := phase (slope h hh t) * phase (b t)
    have hg (x : V) : g (x+t) = g x * k := by
      simp only [g,k,cut,show x+t ∈ S ↔ x ∈ S from hs.shift hy hz x,slope_step hh x t,
        map_add,phase_add]
      split <;> ring
    have hk : k = 1 := by
      apply mul_left_cancel₀ h0
      rw [← avg_mul,← show (fun x => g (x+t)) = fun x => g x*k from funext hg,shift_mean,mul_one]
    simpa only [t,← add_assoc,swap₂,hk,mul_one] using hg z
  have ha : avg g = fraction S * g z := by
    have h' : g = fun y => if y ∈ S then g z else 0 := by
      funext y
      split
      · exact he y ‹_›
      · simp [g,cut,‹y ∉ S›]
    conv_lhs => rw [h']
    simp [avg,fraction]; ring
  rw [ha,mul_pow,show g z ^ 2 = 1 by simp [g,cut,hz,mul_pow],mul_one]

private theorem tangent (δ w x : ℚ) (hw : w = 0 ∨ w ^ 2 = δ ^ 2) :
    4 * δ^2 * (w*x) - 3 * δ^2 * w^2 ≤ x^4 := by
  rcases hw with rfl|hw
  · simp; positivity
  rw [← hw]
  nlinarith only [mul_nonneg (sq_nonneg (x-w)) (add_nonneg (sq_nonneg (x+w))
    (mul_nonneg (by norm_num : (0:ℚ) ≤ 2) (sq_nonneg w)))]

omit [AddCommGroup V] [Module Bit V] in
theorem cut_avg (S : Finset V) (h : BoolFn V) :
    avg (fun x => cut S h x ^ 2) = fraction S := by
  classical
  simp [cut,ite_pow,avg,fraction]

theorem flat_row {S : Finset V} (hs : Flat S) {h : BoolFn V} (hh : h ∈ RM V 1)
    {g : BoolFn V} (hg : ∀ x ∈ S, g x = h x) :
    fraction S ^ 3 ≤ ∑ b, walsh (fun x => phase (g x)) b ^ 4 := by
  classical
  have he : (∑ b, walsh (cut S h) b * walsh (fun x => phase (g x)) b) = fraction S := by
    have hm (b : D V) : walsh (cut S h) b * walsh (fun x => phase (g x)) b =
        avg (fun x => walsh (cut S h) b * phase (b x) * phase (g x)) := by
      unfold walsh
      rw [← mean_left]
      exact congrArg avg (funext fun x => by ring)
    simp only [hm,← mean_sum,← sum_mul,fourier_inv]
    rw [← cut_avg S h]
    apply congrArg avg
    funext x
    by_cases hx : x ∈ S <;> simp [cut,hx,hg,sq]
  have ht := sum_le_sum (s := univ) fun b _ =>
    tangent (fraction S) _ (walsh (fun x => phase (g x)) b) (flat_walsh hs hh b)
  rw [sum_sub_distrib,← mul_sum,← mul_sum,he,parseval,cut_avg] at ht
  linarith

theorem flat_magic {S : Finset V} (hs : Flat S) {q f : BoolFn V} (hq : q ∈ RM V 2)
    (hf : ∀ x ∈ S, f x = q x) : fraction S ^ 4 ≤ fourth f := by
  classical
  by_cases hn : S.Nonempty
  · obtain ⟨z,hz⟩ := hn
    let R (a : V) := ∑ b, Xi f (a,b)^4
    have he (y : V) : (if y ∈ S then fraction S ^ 3 else 0) ≤ R (y+z) := by
      unfold R
      split
      · rename_i hy
        simp only [xi_walsh]
        apply flat_row hs (rm_succ.mp hq (y+z))
        intro x hx
        rw [diff_val,diff_val,hf x hx,hf _ (hs x hx y hy z hz)]
      · positivity
    have h := avg_mono he
    rw [shift_mean] at h
    refine le_trans (le_of_eq ?_) h
    simp [avg,fraction]; ring
  · rw [not_nonempty_iff_eq_empty] at hn
    simpa [fraction,hn] using fourth_nonneg f

end
end RhoFloor.Track79
