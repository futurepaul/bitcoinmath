module

public import RhoFloor.Frontier.Track88Degree

@[expose] public section
noncomputable section
namespace RhoFloor.Track88
open RhoFloor.Track74 Finset

open scoped BigOperators

def val (a : F) : ℝ := if a = 0 then 0 else 1

def penalty (u v w z : F) :=
  val u*val v - 2*val u*val z - 2*val v*val z + 3*val z + val z*val w

def linearCost (a b c d e f g h : ℝ) := (-a-b+3*c+d-e+2*f+2*g-h)/2

theorem dominance (u v w z : F) : val (u*v*w) ≤ penalty u v w z ∧
    penalty u v w (u*v) = val (u*v*w) ∧
    penalty u v w z = linearCost (val u) (val v) (val z) (val w)
      (val (u+v)) (val (u+z)) (val (v+z)) (val (z+w)) := by
  rcases bit u with rfl|rfl <;> rcases bit v with rfl|rfl <;>
    rcases bit w with rfl|rfl <;> rcases bit z with rfl|rfl <;>
    simp only [twice] <;> norm_num [penalty,val,linearCost]

theorem perturbation {a b c d e f g h A B C D E F' G H η : ℝ}
    (ha : |A-a| ≤ η) (hb : |B-b| ≤ η) (hc : |C-c| ≤ η) (hd : |D-d| ≤ η)
    (he : |E-e| ≤ η) (hf : |F'-f| ≤ η) (hg : |G-g| ≤ η) (hh : |H-h| ≤ η) :
    |linearCost A B C D E F' G H - linearCost a b c d e f g h| ≤ 6*η := by
  unfold linearCost
  simp only [abs_le] at *
  constructor <;> linarith

variable {R : Type} [Fintype R]

theorem penalty_mean (u v w z : R → F) :
    (𝔼 r, penalty (u r) (v r) (w r) (z r)) =
    linearCost (𝔼 r, val (u r)) (𝔼 r, val (v r)) (𝔼 r, val (z r)) (𝔼 r, val (w r))
      (𝔼 r, val (u r+v r)) (𝔼 r, val (u r+z r)) (𝔼 r, val (v r+z r)) (𝔼 r, val (z r+w r)) := by
  simp_rw [fun r => (dominance (u r) (v r) (w r) (z r)).2.2]
  simp [linearCost,div_eq_mul_inv,← expect_mul,expect_add_distrib,expect_sub_distrib,← mul_expect]

variable {L : ℕ}

def total (u v w z : Fin L → R → F) :=
  ∑ j, 𝔼 r, penalty (u j r) (v j r) (w j r) (z j r)

theorem perfect (u v w : Fin L → R → F) (h : ∀ j r, u j r * v j r * w j r = 0) :
    total u v w (fun j r => u j r*v j r) = 0 := by
  unfold total
  simp_rw [fun j r => (dominance (u j r) (v j r) (w j r) 0).2.1,h]
  simp [val]

theorem sound (u v w z : Fin L → R → F) (reject : R → F)
    (hr : ∀ r, reject r = 1 → ∃ j, u j r * v j r * w j r = 1)
    (gap : 1/2 ≤ 𝔼 r, val (reject r)) : 1/2 ≤ total u v w z := by
  unfold total
  rw [← expect_sum_comm]
  refine gap.trans (expect_le_expect fun r _ => ?_)
  have hn (j) : 0 ≤ penalty (u j r) (v j r) (w j r) (z j r) :=
    le_trans (by unfold val; split <;> norm_num) (dominance ..).1
  rcases bit (reject r) with e|e
  · rw [e]; exact sum_nonneg fun j _ => hn j
  obtain ⟨j,hj⟩ := hr r e
  rw [e,← hj]
  exact (dominance ..).1.trans (single_le_sum (fun i _ => hn i) (mem_univ j))

theorem summed_error (a b : Fin L → ℝ) {η : ℝ} (h : ∀ i, |a i-b i| ≤ 6*η) :
    |∑ i, a i - ∑ i, b i| ≤ 6*L*η := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  simpa [mul_comm,mul_assoc,mul_left_comm] using sum_le_sum (s := univ) (fun i _ => h i)

theorem threshold (hL : 0 < L) {c r : ℝ} (h : |r-c| ≤ 6*L*(1/(48*L))) :
    |r-c| ≤ 1/8 ∧ (c = 0 → r < 1/4) ∧ (1/2 ≤ c → ¬r < 1/4) := by
  rw [show (6:ℝ)*L*(1/(48*L)) = 1/8 by field_simp; ring] at h
  exact ⟨h,fun e => by linarith [(abs_le.mp h).2],fun e => by linarith [(abs_le.mp h).1]⟩

theorem unary_impossible {Z : Type} (a b c : F → ℝ) (d : Z → ℝ) :
    ¬ ∀ u v w, IsLeast (Set.range fun z => a u + b v + c w + d z) (val (u*v*w)) := by
  intro h
  obtain ⟨z,hz⟩ := (h 0 0 1).1
  have lower (i : Z) : d z ≤ d i := by linarith [(h 0 0 1).2 ⟨i,rfl⟩]
  have e (u v : F) : a u + b v + c 1 + d z = val (u*v*1) := by
    obtain ⟨y,hy⟩ := (h u v 1).1
    exact le_antisymm (by linarith [lower y]) ((h u v 1).2 ⟨z,rfl⟩)
  have h0 := e 0 0
  have h1 := e 1 0
  have h2 := e 0 1
  have h3 := e 1 1
  simp [val] at h0 h1 h2 h3
  linarith

end RhoFloor.Track88
