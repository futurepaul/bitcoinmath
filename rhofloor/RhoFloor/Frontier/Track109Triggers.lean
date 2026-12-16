module
public import RhoFloor.Frontier.Track109Moments
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
noncomputable section
namespace RhoFloor.Track109

open Finset Filter Topology
open scoped Classical

-- Harris induction, with a product source presented as a binary tree.
def average (p : ℝ) (f : List Bool → ℝ) (n : ℕ) :=
  Nat.rec (motive := fun _ => (List Bool → ℝ) → ℝ) (fun g => g [])
    (fun _ r g => (1-p)*r (fun x => g (false::x)) + p*r (fun x => g (true::x))) n f

theorem average_step (p : ℝ) (f : List Bool → ℝ) (n : ℕ) :
    average p f (n+1) = (1-p)*average p (fun xs => f (false::xs)) n +
      p*average p (fun xs => f (true::xs)) n := rfl

def increasing (f : List Bool → ℝ) :=
  ∀ xs ys, List.Forall₂ (· ≤ ·) xs ys → f xs ≤ f ys

private theorem avg_le {p : ℝ} (a : 0 ≤ p) (b : p ≤ 1) (n : ℕ)
    (f g : List Bool → ℝ) (e : ∀ x, f x ≤ g x) : average p f n ≤ average p g n := by
  induction n generalizing f g with
  | zero => exact e []
  | succ n ih =>
    rw [average_step,average_step]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih _ _ fun xs => e _) (sub_nonneg.mpr b))
      (mul_le_mul_of_nonneg_left (ih _ _ fun xs => e _) a)

theorem harris {p : ℝ} (a : 0 ≤ p) (b : p ≤ 1) (n : ℕ)
    (f g : List Bool → ℝ) (hf : increasing f) (hg : increasing g) :
    average p f n * average p g n ≤ average p (fun x => f x * g x) n := by
  induction n generalizing f g with
  | zero => exact le_rfl
  | succ n ih =>
    let cut := fun (u : List Bool → ℝ) (i : Bool) xs => u (i::xs)
    have inc (u) (hu : increasing u) (i) : increasing (cut u i) :=
      fun _ _ h => hu _ _ (.cons le_rfl h)
    have mono (u) (hu : increasing u) :
        0 ≤ average p (cut u true) n - average p (cut u false) n := by
      apply sub_nonneg.mpr
      apply avg_le a b
      intro xs
      apply hu _ _ (.cons (by decide) _)
      induction xs with
      | nil => exact .nil
      | cons _ _ r => exact .cons le_rfl r
    have z := mul_nonneg (mul_nonneg a (sub_nonneg.mpr b))
      (mul_nonneg (mono f hf) (mono g hg))
    have t := mul_le_mul_of_nonneg_left
      (ih _ _ (inc f hf true) (inc g hg true)) a
    have l := mul_le_mul_of_nonneg_left
      (ih _ _ (inc f hf false) (inc g hg false)) (sub_nonneg.mpr b)
    unfold cut at z t l
    rw [average_step,average_step,average_step]
    linarith

-- Expose one negative coordinate after fixing a transcript's positive cells.
-- Earlier triggers can appear, but cannot disappear when this bit is raised.
theorem first_trigger_cell {I : Type} [Fintype I] (q : I → ℝ) (pos : ∀ x, 0 ≤ q x)
    (prior : I → Bool → Prop) (up : ∀ x, prior x false → prior x true)
    {p : ℝ} (hp : 0 ≤ p) (cap : p ≤ 1) :
    let s := fun x i => if prior x i then (0:ℝ) else 1
    (∑ x, q x * (p*s x true)) ≤ p * ∑ x, q x * ((1-p)*s x false + p*s x true) := by
  intro s
  rw [mul_sum]
  apply sum_le_sum
  intro x _
  rw [mul_left_comm p]
  apply mul_le_mul_of_nonneg_left _ (pos x)
  have m : s x true ≤ s x false := by
    unfold s
    split_ifs <;> norm_num
    exact absurd (up x (by assumption)) (by assumption)
  exact mul_le_mul_of_nonneg_left (by nlinarith) hp

theorem negative_union {I : Type} (Q : Finset I) {p sel : ℝ} (loss : I → ℝ)
    (cell : ∀ i ∈ Q, loss i ≤ p*sel) (hs : 0 ≤ sel) (hp : 0 ≤ p)
    (s : ℕ) (size : #Q ≤ s) : ∑ i ∈ Q, loss i ≤ s*p*sel := by
  apply (sum_le_sum cell).trans
  rw [sum_const,nsmul_eq_mul,mul_assoc]
  gcongr

theorem deletion_coupling {miss ε δ D s : ℝ}
    (fromS : miss ≤ 2*ε + 1/(δ^2*D) + 2*s*δ)
    (thin : 1/(δ^2*D)+2*s*δ ≤ ε) : miss ≤ 3*ε := by linarith

theorem coupling_little_o (s d c ε : ℕ → ℝ)
    (del : Tendsto (fun n => s n * d n / ε n) atTop (𝓝 0))
    (cheb : Tendsto (fun n => c n / ε n) atTop (𝓝 0)) :
    Tendsto (fun n => (c n+2*s n*d n)/ε n) atTop (𝓝 0) := by
  simpa only [add_div,mul_assoc,mul_div_assoc,mul_zero,add_zero] using cheb.add (del.const_mul 2)

theorem group_removal (miss : ℕ → ℝ) {ε : ℝ} (start : miss 0 ≤ 3*ε)
    (step : ∀ j, miss (j+1)/4 ≤ miss j) (b : ℕ) : miss b ≤ 3*ε*4^b := by
  induction b with
  | zero => simpa
  | succ b ih => rw [pow_succ]; linarith [step b]

theorem group_survival (hit : ℕ → ℝ) (start : hit 0 = 1)
    (step : ∀ j, hit j/2 ≤ hit (j+1)) (b : ℕ) : (1/2:ℝ)^(b+1) ≤ hit (b+1) := by
  suffices ∀ j, (1/2:ℝ)^j ≤ hit j from this _
  intro j
  induction j with
  | zero => simp [start]
  | succ j ih => rw [pow_succ]; linarith [step j]

theorem vanishing_groups :
    Tendsto (fun j : ℕ => 3*((1/2:ℝ)^(12*j))*4^(3*j)) atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)^12*4^3)
    (by norm_num)
  simpa only [pow_mul,mul_pow,← mul_assoc,mul_zero] using h.const_mul 3

theorem matching_order (n b : ℕ) (budget : b = n/100) (nlarge : 200 ≤ n)
    (ε p D M s δ failure : ℝ) (hit : ℕ → ℝ)
    (start : hit 0 = 1) (corr : ∀ j, hit j/2 ≤ hit (j+1))
    (survive : hit (b+1) - 1/(δ^2*D) - (b+1)*(s*p+s*D/(M-D)) ≤ 2*failure)
    (slack : 1/(δ^2*D) + (b+1)*(s*p+s*D/(M-D)) + 2*ε < (1/2:ℝ)^(b+1)) :
    ε < failure ∧ n ≤ 200*b := by
  exact ⟨by linarith [group_survival hit start corr b],by omega⟩

theorem scaled_witness (j : ℕ) (hj : 0 < j) :
    let ε := (1/2:ℝ)^(12*j)
    let b := 3*j
    b = (300*j)/100 ∧ 3*ε*4^b < 1/2 ∧ 4*ε < (1/2:ℝ)^(b+1) := by
  intro ε b
  refine ⟨by unfold b; omega,?_,?_⟩
  · unfold ε b
    rw [pow_mul,pow_mul,mul_assoc,← mul_pow]
    have := pow_le_pow_of_le_one (by norm_num : 0 ≤ (1/2:ℝ)^12*4^3) (by norm_num)
      (show 1 ≤ j by omega)
    linarith
  · unfold ε b
    rw [show 12*j = 9*j+3*j by omega,pow_add,pow_succ,← mul_assoc,mul_comm _ (1/2:ℝ)]
    have := pow_le_pow_of_le_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num) (show 9 ≤ 9*j by omega)
    exact mul_lt_mul_of_pos_right (by linarith) (by positivity)

end RhoFloor.Track109
