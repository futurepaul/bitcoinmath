module

public import RhoFloor.Frontier.Track71TFNP
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

namespace RhoFloor.Track71
open Finset

def signBit (b : Bool) : ℚ := if b then -1 else 1

/-- The multilinear basis in graded lexicographic order. -/
def features (x : Bits) : Fin 11 → ℚ :=
  let z := fun i => signBit (x i)
  ![1,z 0,z 1,z 2,z 3,z 0*z 1,z 0*z 2,z 0*z 3,z 1*z 2,z 1*z 3,z 2*z 3]

abbrev Quadratic := Fin 11 → ℚ

def quadEval (w : Quadratic) (x : Bits) := ∑ j, w j * features x j

def mu_1ee1 (x : Bits) : ℚ := if x 0 = x 1 then 1/8 else 0
def mu_1be4 (x : Bits) : ℚ := if x 1 ^^ x 2 then 1/8 else 0

def Dual (f : Bits → Bool) (μ : Bits → ℚ) :=
  (∀ x, 0 ≤ μ x) ∧ (∑ x, μ x) = 1 ∧
  ∀ j, ∑ x, μ x * signBit (f x) * features x j = 0

set_option maxHeartbeats 3000000 in
theorem dual_1ee1 : Dual pred_1ee1 mu_1ee1 := by
  unfold Dual
  decide +kernel

set_option maxHeartbeats 3000000 in
theorem dual_1be4 : Dual pred_1be4 mu_1be4 := by
  unfold Dual
  decide +kernel

variable {f : Bits → Bool} {μ : Bits → ℚ}

theorem farkas_orthogonal (h : Dual f μ) (w : Quadratic) :
    ∑ x, μ x * signBit (f x) * quadEval w x = 0 := by
  simp only [quadEval,mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun j _ => ?_
  simp_rw [mul_left_comm (μ _ * _) (w j),← mul_sum,h.2.2,mul_zero]

theorem orthogonal_1ee1 (w : Quadratic) :
    ∑ x, mu_1ee1 x * signBit (pred_1ee1 x) * quadEval w x = 0 :=
  farkas_orthogonal dual_1ee1 w

theorem orthogonal_1be4 (w : Quadratic) :
    ∑ x, mu_1be4 x * signBit (pred_1be4 x) * quadEval w x = 0 :=
  farkas_orthogonal dual_1be4 w

def Deg2SignRep (g : Bits → Bool) :=
  ∃ w : Quadratic, ∀ x, 0 < signBit (g x) * quadEval w x

theorem dual_excludes (h : Dual f μ) : ¬ Deg2SignRep f := by
  rintro ⟨w,hw⟩
  have pos : 0 < ∑ x, μ x := by rw [h.2.1]; exact zero_lt_one
  have ex : ∃ x ∈ univ, 0 < μ x := by
    by_contra! hn
    exact pos.not_ge (sum_nonpos hn)
  obtain ⟨x,hx,hμ⟩ := ex
  have ho := farkas_orthogonal h w
  simp_rw [mul_assoc] at ho
  exact (sum_pos' (fun a _ => mul_nonneg (h.1 a) (hw a).le)
    ⟨x,hx,mul_pos hμ (hw x)⟩).ne' ho

theorem no_deg2_sign_rep_1ee1 : ¬ Deg2SignRep pred_1ee1 := dual_excludes dual_1ee1
theorem no_deg2_sign_rep_1be4 : ¬ Deg2SignRep pred_1be4 := dual_excludes dual_1be4

def weights_6aaa : Quadratic := ![0,2,0,0,0,1,1,1,0,0,0]
def weights_0359 : Quadratic := ![3/2,-1/2,-1/2,-1,-1,-1,1,-1/2,-1/2,1,1/2]

def PTFCertificate (g : Bits → Bool) (w : Quadratic) (L : ℚ) :=
  (∑ j, |w j|) = L ∧ ∀ x, 1 ≤ signBit (g x) * quadEval w x

theorem ptf_6aaa : PTFCertificate pred_6aaa weights_6aaa 5 := by
  unfold PTFCertificate
  decide +kernel

theorem ptf_0359 : PTFCertificate pred_0359 weights_0359 9 := by
  unfold PTFCertificate
  decide +kernel

theorem ptf_sign {w : Quadratic} {L : ℚ} (h : PTFCertificate f w L) : Deg2SignRep f :=
  ⟨w,fun x => zero_lt_one.trans_le (h.2 x)⟩

end RhoFloor.Track71
