import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

/-! Functional powering, its explicit gate count, and the single-entry ABP. -/
namespace RhoFloor.Track75

/-- The low bits are consumed successively. Each step squares once and optionally multiplies. -/
def bitsAfterHead (n : ℕ) : List Bool :=
  if h : 2 ≤ n then decide (n % 2 = 1) :: bitsAfterHead (n/2) else []
termination_by n
decreasing_by omega

def mulCount : List Bool → ℕ
  | [] => 0
  | b :: l => mulCount l + if b then 2 else 1

def powerChain {R : Type} [Monoid R] (x : R) : List Bool → R
  | [] => x
  | b :: l =>
    let t := powerChain x l
    if b then t*t*x else t*t

theorem binary_power {R : Type} [Monoid R] (x : R) (n : ℕ) (hn : 0 < n) :
    powerChain x (bitsAfterHead n) = x^n ∧ mulCount (bitsAfterHead n) ≤ 2*n.log2 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [bitsAfterHead]
    split
    · rename_i h
      obtain ⟨a,b⟩ := ih (n/2) (by omega) (by omega)
      rw [Nat.log2_eq_log_two] at b
      rw [Nat.log2_eq_log_two, Nat.log_of_one_lt_of_le (by decide) h, mulCount, powerChain,a]
      constructor
      · simp only [decide_eq_true_eq]
        split
        · rw [← pow_add, ← pow_succ]
          congr 1
          omega
        · rw [← pow_add]
          congr 1
          omega
      · split <;> omega
    · have : n = 1 := by omega
      simp [this, powerChain,mulCount]

theorem chain_10007 : mulCount (bitsAfterHead 10006) = 19 ∧ 2 * Nat.log2 10006 = 26 := by
  decide +kernel

theorem fermat_ips {p : ℕ} [hp : Fact p.Prime] {X : Type}
    (f : X → ZMod p) (hf : ∀ x, f x ≠ 0) :
    powerChain (0 : ZMod p) (bitsAfterHead (p-1)) = 0 ∧
    (∀ x, powerChain (f x) (bitsAfterHead (p-1)) = 1) ∧
    mulCount (bitsAfterHead (p-1)) ≤ 2 * Nat.log2 (p-1) := by
  have pos : 0 < p-1 := Nat.sub_pos_of_lt hp.out.one_lt
  obtain ⟨h,c⟩ := binary_power (0 : ZMod p) _ pos
  exact ⟨h.trans (zero_pow pos.ne'), fun x =>
    (binary_power (f x) _ pos).1.trans (ZMod.pow_card_sub_one_eq_one (hf x)),c⟩

/-- The single nonconstant layer has width one and depends only on y. -/
theorem width_one {K : Type} [Field K] (x : K) (n : ℕ) (hn : 0 < n) :
    (Matrix.of (fun _ _ : Unit => x^n)) () () = powerChain x (bitsAfterHead n) :=
  (binary_power x _ hn).1.symm

end RhoFloor.Track75
