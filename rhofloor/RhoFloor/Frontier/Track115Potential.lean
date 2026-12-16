module
public import RhoFloor.Frontier.Track115Powers

@[expose] public section
namespace RhoFloor.Track115
open Finset Module Track105 Track114
open scoped Classical
noncomputable section

def jointBill (m f b : ℝ) := (1-gain)*m+checks*f-discount*b

def best (s : ℝ) (f u b : ℕ) :=
  (2:ℝ)^min (high s f u) (u+jointBill (s-u) f b)

/-- Counts only guaranteed zero rows. Both known and rank-one active steps
can spend less. The first success never incurs a second fresh test. -/
def total (bill : ℕ → ℕ → ℕ → ℝ) : HistoryTree → ℕ → ℕ → ℕ → ℝ
  | .leaf, f, u, b => bill f u b
  | .idle x, f, u, b => total bill x f (u+1) b
  | .known x, f, u, b => total bill x f u b
  | .one x y, f, u, b => total bill x (f+1) u b + total bill y (f+1) (u+1) b
  | .two x y z, f, u, b => total bill x (f+1) u b + total bill y (f+2) u (b+1) +
      total bill z (f+2) (u+1) b

theorem mass (tree : HistoryTree) (f u b : ℕ) :
    total (fun i _ _ => (1/2)^i) tree f u b = (1/2)^f := by
  induction tree generalizing f u b <;> simp_all [total,pow_succ] <;> ring

theorem known_discount (s f u b actual : ℝ) (h : b ≤ actual) (hs : u+actual ≤ s)
    (hf : 0 ≤ f) (hu : 0 ≤ u) (hb : 0 ≤ b) (dim : f+u ≤ s) :
    jointBill (s-u) f actual ≤ jointBill (s-u) f b ∧
    0 ≤ high s f u ∧ 0 ≤ u+jointBill (s-u) f actual := by
  unfold jointBill discount gain checks high delta
  exact ⟨by linarith,by linarith,by linarith⟩

theorem interpolate_leaf (s : ℝ) (f u b : ℕ) :
    best s f u b ≤ (2:ℝ)^(rate*s)*(beta/2)^f*idle^u*late^b := by
  let x := high s f u
  let y := (u:ℝ)+jointBill (s-u) f b
  refine le_trans (b := (2:ℝ)^((1-mix)*x+mix*y)) ?_ ?_
  · apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    change min x y ≤ _
    unfold mix
    linarith [min_le_left x y,min_le_right x y]
  rw [show beta/2 = (2:ℝ)^((1+checks)*mix-1) by
    rw [Real.rpow_sub (by norm_num),Real.rpow_one]; rfl]
  unfold idle late
  simp only [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  apply le_of_eq
  congr 1
  unfold x y high jointBill rate
  ring

theorem history_bound (s : ℝ) (tree : HistoryTree) (f u b : ℕ) :
    total (best s) tree f u b ≤ (2:ℝ)^(rate*s)*(beta/2)^f*idle^u*late^b := by
  have bp : 0 < beta := by unfold beta; positivity
  have zp : 0 < idle := by unfold idle; positivity
  have tp : 0 < late := by unfold late; positivity
  have p : 0 ≤ (2:ℝ)^(rate*s)*(beta/2)^f*idle^u*late^b := by positivity
  induction tree generalizing f u b with
  | leaf => exact interpolate_leaf _ _ _ _
  | known _ ih => exact ih _ _ _ p
  | idle _ ih =>
    apply (ih f (u+1) b (by positivity)).trans
    rw [pow_succ]
    convert mul_le_of_le_one_right p (show idle ≤ 1 by linarith [idle_bound]) using 1
    ring
  | one _ _ ix iy =>
    apply (add_le_add (ix (f+1) u b (by positivity)) (iy (f+1) (u+1) b (by positivity))).trans
    simp only [pow_succ]
    convert mul_le_of_le_one_right p
      (show beta*(1+idle)/2 ≤ 1 by linarith [multiplier.1]) using 1
    ring
  | two _ _ _ ix iy iz =>
    apply (add_le_add (add_le_add (ix (f+1) u b (by positivity))
      (iy (f+2) u (b+1) (by positivity))) (iz (f+2) (u+1) b (by positivity))).trans
    simp only [pow_succ]
    convert mul_le_of_le_one_right p
      (show beta/2+beta^2*(late+idle)/4 ≤ 1 by linarith [multiplier.2.1]) using 1
    ring

theorem translated_clock (s : ℕ) (tree : HistoryTree) :
    total (best s) tree 0 0 0 ≤ (2:ℝ)^(19993991891/20000000000*(s:ℝ)) := by
  simpa only [pow_zero,mul_one,exact_rate.1] using history_bound s tree 0 0 0

theorem empty_clock : total (best 0) .leaf 0 0 0 = 1 := by
  simp [best,total,high,jointBill]

def outcome (x y : Bit) : ℕ × ℕ × ℕ :=
  if x = 1 then (1,0,0) else if y = 1 then (2,0,1) else (2,1,0)

theorem second_success :
    #{p : Bit × Bit | outcome p.1 p.2 = (1,0,0)} = 2 ∧
    #{p : Bit × Bit | outcome p.1 p.2 = (2,0,1)} = 1 ∧
    #{p : Bit × Bit | outcome p.1 p.2 = (2,1,0)} = 1 := by
  unfold Bit
  decide +kernel

end
end RhoFloor.Track115
