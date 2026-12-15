module

public import RhoFloor.Frontier.Track83Karamata

@[expose] public section
namespace RhoFloor.Track83
noncomputable section

def frontFill : List ℚ → ℚ → List ℚ
  | [], _ => []
  | X :: Xs, b => min X b :: frontFill Xs (b - min X b)

variable {a T u X x : ℚ} {caps xs : List ℚ}

private theorem left_nonneg (h : List.Forall₂ (fun y Y => 0 ≤ y ∧ y ≤ Y) xs caps) :
    0 ≤ xs.sum := by
  induction h with
  | nil => exact le_rfl
  | cons hy _ ih => rw [List.sum_cons]; exact add_nonneg hy.1 ih

private theorem pull_head (ha : 0 < a) (T u : ℚ)
    (hl : X < 1) (hx : 0 ≤ x) (hX : x ≤ X)
    (hc : ∀ Y ∈ caps, Y ≤ X)
    (h : List.Forall₂ (fun y Y => 0 ≤ y ∧ y ≤ Y) xs caps) :
    let r := min X (x+xs.sum)
    ∃ ys, List.Forall₂ (fun y Y => 0 ≤ y ∧ y ≤ Y) ys caps ∧
      ys.sum = x + xs.sum - r ∧
      loss a T u x + (xs.map (loss a T u)).sum ≤ loss a T u r + (ys.map (loss a T u)).sum := by
  induction h generalizing x with
  | nil => exact ⟨[],.nil,by simp [min_eq_right hX],by simp [min_eq_right hX]⟩
  | @cons y Y ys Ys hy ht ih =>
    have hY := hc Y (by simp)
    have hn := hy.1
    let w := min X (x+y)
    let z := x+y-w
    have step : 0 ≤ z ∧ z ≤ Y ∧ loss a T u x + loss a T u y ≤ loss a T u w + loss a T u z := by
      rcases hX.eq_or_lt with e|e
      · have hw : w = x := min_eq_left (by linarith : X ≤ x+y) |>.trans e.symm
        simpa only [z,hw,add_sub_cancel_left,le_refl,and_true] using hy
      rcases hn.eq_or_lt with k|k
      · subst y; simp [w,z,min_eq_right hX,hy.2]
      have q := karamata T u ha e k hx hy.2 hY hl
      exact ⟨q.1,q.2.1,q.2.2.2.2⟩
    have hw : 0 ≤ w := le_min (hx.trans hX) (add_nonneg hx hn)
    obtain ⟨vs,hv,he,hf⟩ := ih hw (min_le_left ..) (fun Z hz => hc Z (by simp [hz]))
    have hp : 0 ≤ ys.sum := left_nonneg ht
    have hw' : min X (x+(y::ys).sum) = min X (w+ys.sum) := by
      rw [List.sum_cons,← add_assoc]
      unfold w
      rcases le_total X (x+y) with e|e
      · rw [min_eq_left e,min_eq_left (by linarith : X ≤ x+y+ys.sum),
          min_eq_left (by linarith : X ≤ X+ys.sum)]
      rw [min_eq_right e]
    refine ⟨z::vs,.cons ⟨step.1,step.2.1⟩ hv,?_,?_⟩
    · rw [hw',List.sum_cons,List.sum_cons,he]; unfold z; ring
    rw [hw',List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    linarith only [step.2.2,hf]

/-- For any finite decreasing list of caps, concentrate a feasible allocation
from the front using precisely its original budget. -/
theorem finite_karamata (ha : 0 < a) (T u : ℚ)
    (hd : caps.Pairwise (· ≥ ·)) (hl : ∀ X ∈ caps, X < 1)
    (h : List.Forall₂ (fun y Y => 0 ≤ y ∧ y ≤ Y) xs caps) :
    (xs.map (loss a T u)).sum ≤ ((frontFill caps xs.sum).map (loss a T u)).sum := by
  induction caps generalizing xs with
  | nil => cases h; exact le_rfl
  | cons X caps ih =>
    cases h with
    | @cons x _ xs _ hx hs =>
      obtain ⟨h₁,h₂⟩ := List.pairwise_cons.mp hd
      obtain ⟨ys,hy,he,hf⟩ := pull_head ha T u (hl X (by simp)) hx.1 hx.2 h₁ hs
      have hb := ih h₂ (fun Y hY => hl Y (by simp [hY])) hy
      rw [he] at hb
      simp only [List.map_cons,List.sum_cons,frontFill]
      exact hf.trans (add_le_add le_rfl hb)
