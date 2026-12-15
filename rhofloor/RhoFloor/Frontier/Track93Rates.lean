module

public import RhoFloor.Frontier.Track93Entropy
public import RhoFloor.Frontier.Track93Rows

@[expose] public section
noncomputable section
namespace RhoFloor.Track93
open Track67 Finset Submodule

def Margins (p τ s b γ a ρ c multiplier v : ℝ) : Prop :=
  p < τ ∧ τ < entropy s ∧ τ < s+(1-2*s)*entropy b ∧
  s+(1-2*s)*entropy v < γ ∧ τ+(1-τ)/1000 < 1-c*γ ∧
  s+2*(1-2*s)*b*(1-b) < s+2*(1-2*s)*b*(1-b)*multiplier ∧
  s+2*(1-2*s)*b*(1-b)*multiplier < a ∧ a < ρ ∧ ρ < 1-p

theorem baseline_margins :
    Margins (602/1000) (60201/100000) (1469/10000) (1643/10000) (793/1000)
      (34085/100000) (3409/10000) (1/2) (100000/99999) (2*(1643/10000)) := by
  unfold Margins
  rw [show 2*((1643:ℝ)/10000) = 1643/5000 by norm_num]
  refine ⟨by norm_num,?_,?_,?_,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · linarith only [entropy1469]
  · linarith only [entropy1643]
  · linarith only [entropy3286]

theorem retained_margins :
    Margins (6332/10000) (6332003/10000000) (159537/1000000) (187219/1000000)
      (634/1000) (366769/1000000) (36677/100000) (576/1000) (1000000/999999)
      (187219/1000000) := by
  unfold Margins
  refine ⟨by norm_num,?_,?_,?_,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · linarith only [entropy159537]
  · linarith only [entropy187219]
  · linarith only [entropy187219]

theorem baseline_floor (n : ℕ) :
    (22611:ℚ)/10000*n-3 ≤ ((2*n+602*n/1000-3409*n/10000-2:ℕ):ℚ) := by
  have e : 22611*n ≤ 10000*(2*n+602*n/1000-3409*n/10000-2)+30000 := by omega
  have h : (22611:ℚ)*n ≤ 10000*((2*n+602*n/1000-3409*n/10000-2:ℕ):ℚ)+30000 :=
    by exact_mod_cast e
  linarith

theorem retained_floor (n : ℕ) :
    (226643:ℚ)/100000*n-3 ≤ ((2*n+6332*n/10000-36677*n/100000-2:ℕ):ℚ) := by
  have e : 226643*n ≤ 100000*(2*n+6332*n/10000-36677*n/100000-2)+300000 := by omega
  have h : (226643:ℚ)*n ≤ 100000*((2*n+6332*n/10000-36677*n/100000-2:ℕ):ℚ)+300000 :=
    by exact_mod_cast e
  linarith

end RhoFloor.Track93
