module
public import RhoFloor.Frontier.Track114

@[expose] public section
namespace RhoFloor.Track115
open Finset Module Track105 Track114
open scoped Classical
noncomputable section

variable {U : Type} [AddCommGroup U] [Module Bit U] [Fintype U] [Fintype (Dual Bit U)]

theorem bent_slice (a : Dual Bit U) (b : U) :
    (∑ x : U, ∑ y : Dual Bit U, signBit (y x+a x+y b)) =
      signBit (a b) * Fintype.card (Dual Bit U) := by
  have eq (x : U) (y : Dual Bit U) :
      signBit (y x+a x+y b) = signBit (a x)*(signBit (y x)*signBit (y b)) := by
    rw [add_comm (y x),add_assoc,sign_sum,sign_sum]
  simp_rw [eq,← mul_sum,fourier_indicator]
  simp [mul_ite]

theorem hidden_slice (a b : U) (c t : Bit) :
    (∑ w : Dual Bit U, ∑ x : Bit, signBit (w a+w b+c*x+t*x)) =
      if a = b ∧ c = t then (2:ℤ)*Fintype.card (Dual Bit U) else 0 := by
  have ht : ∀ c t : Bit, (∑ x : Bit, signBit (c*x+t*x)) = if c = t then 2 else 0 := by
    unfold Bit
    decide +kernel
  simp_rw [add_assoc (_+_) (c*_) (t*_),sign_sum (_+_),← mul_sum,ht]
  rw [← sum_mul]
  simp_rw [sign_sum]
  rw [fourier_indicator]
  split_ifs <;> first | tauto | ring

theorem toggle_influence : ∀ x t c : Bit, (x+c*t)+(x+c*(t+1)) = c := by
  unfold Bit
  decide

variable {Q S : Type}

def transcript (init : S) (ask : S → Q) (next : S → ℚ → S) (answer : Q → ℚ) : ℕ → S
  | 0 => init
  | i+1 =>
    let old := transcript init ask next answer i
    next old (answer (ask old))

theorem oracle_adversary (h n : ℕ) (init : S) (ask : S → Q) (next : S → ℚ → S)
    (label : Q → Cube h) (answer : Cube h → Bool → Q → ℚ)
    (hidden : ∀ a c q, label q ≠ a → answer a c q = 0)
    (report : S → ℚ) (short : n < 2^h) :
    ∃ a, 1/2 ≤ |report (transcript init ask next (answer a false) n)| ∨
      1/2 ≤ |report (transcript init ask next (answer a true) n)-1| := by
  let zero := transcript init ask next (fun _ => 0)
  let seen := (range n).image (fun i => label (ask (zero i)))
  have small : seen.card < (univ : Finset (Cube h)).card := by
    apply card_image_le.trans_lt
    simpa [Cube,Bit,ZMod.card] using short
  obtain ⟨a,_,ha⟩ := exists_mem_notMem_of_card_lt_card small
  have same (c : Bool) (i) (hi : i ≤ n) : transcript init ask next (answer a c) i = zero i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have ne : label (ask (zero i)) ≠ a := fun e => ha (mem_image.mpr ⟨i,mem_range.mpr hi,e⟩)
      rw [transcript,ih (by omega),hidden _ _ _ ne]
      rfl
  refine ⟨a,?_⟩
  rw [same _ _ le_rfl,same _ _ le_rfl]
  by_cases t : report (zero n) < 1/2
  · right
    linarith [neg_le_abs (report (zero n)-1)]
  left
  exact (le_of_not_gt t).trans (le_abs_self _)

theorem truncation (k b : ℕ) (cap : k ≤ 2^(2*b)) :
    |1-(k:ℝ)*(1/(2:ℝ)^b)^2| = 1-(k:ℝ)/2^(2*b) := by
  rw [one_div,inv_pow,← pow_mul,Nat.mul_comm b,← div_eq_mul_inv,abs_of_nonneg]
  exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by exact_mod_cast cap))

end
end RhoFloor.Track115
