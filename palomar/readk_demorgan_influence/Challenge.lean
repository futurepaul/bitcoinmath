import Mathlib

/-! Total influence of binary De Morgan formulas under arbitrary product laws.
Size counts literal occurrences, including repetitions. -/
set_option autoImplicit false
noncomputable section

namespace ReadKDeMorganInfluence

inductive DeMorganFormula (n : ℕ) where
  | lit (i : Fin n) (pos : Bool)
  | and (l r : DeMorganFormula n)
  | or (l r : DeMorganFormula n)

variable {n : ℕ}

namespace DeMorganFormula

def size : DeMorganFormula n → ℕ
  | lit _ _ => 1
  | and l r | or l r => l.size + r.size

def varOcc (i : Fin n) : DeMorganFormula n → ℕ
  | lit j _ => if i = j then 1 else 0
  | and l r | or l r => l.varOcc i + r.varOcc i

def readCount (f : DeMorganFormula n) : ℕ :=
  Finset.univ.sup fun i => f.varOcc i

def eval : DeMorganFormula n → (Fin n → Bool) → Bool
  | lit i pos, x => if pos then x i else !(x i)
  | and l r, x => l.eval x && r.eval x
  | or l r, x => l.eval x || r.eval x

end DeMorganFormula

def prodWeight (p : Fin n → ℝ) (x : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, if x i then p i else 1 - p i

def totalInfluence (p : Fin n → ℝ) (f : DeMorganFormula n) : ℝ :=
  ∑ i : Fin n, p i * (1 - p i) * ∑ x : Fin n → Bool,
    if f.eval (Function.update x i false) ≠ f.eval (Function.update x i true)
    then prodWeight p x else 0

def phi : ℝ := (1 + Real.sqrt 5) / 2

def betaStar : ℝ := 1 - Real.logb 2 phi

theorem read_k_totalInfluence_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ (k n : ℕ) (f : DeMorganFormula n) (p : Fin n → ℝ),
      1 ≤ k → (∀ i, 0 ≤ p i ∧ p i ≤ 1) → f.readCount ≤ k →
      totalInfluence p f ≤ C ^ k *
        (((∑ i ∈ Finset.range k, (Nat.ceil (Real.logb (3 / 2 : ℝ)
          (f.size : ℝ))).choose i : ℕ) : ℝ) ^ (1 - betaStar)) *
        ((f.size : ℝ) ^ betaStar) := by
  sorry

theorem valiant_read_one_exact_lower :
    ∀ t : ℕ, ∃ (n : ℕ) (f : DeMorganFormula n) (p : Fin n → ℝ),
      (∀ i, 0 ≤ p i ∧ p i ≤ 1) ∧ f.readCount ≤ 1 ∧ f.size = 4 ^ t ∧
      totalInfluence p f = (1 / phi) * (1 - 1 / phi) * ((f.size : ℝ) ^ betaStar) := by
  sorry

theorem valiant_read_two_exact_lower :
    ∀ t : ℕ, ∃ (n : ℕ) (f : DeMorganFormula n) (p : Fin n → ℝ),
      (∀ i, 0 ≤ p i ∧ p i ≤ 1) ∧ f.readCount = 2 ∧ f.size = 4 * 4 ^ t ∧
      totalInfluence p f = 2 * (1 / phi) * (1 - 1 / phi) *
        (((f.size : ℝ) / 4) ^ betaStar) := by
  sorry

theorem sublogarithmic_read_asymptotic :
    ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∃ S0 : ℕ,
      ∀ (k n : ℕ) (f : DeMorganFormula n) (p : Fin n → ℝ),
      1 ≤ k → S0 ≤ f.size → (k : ℝ) ≤ c * Real.logb 2 (f.size : ℝ) →
      (∀ i, 0 ≤ p i ∧ p i ≤ 1) → f.readCount ≤ k →
      totalInfluence p f ≤ (f.size : ℝ) ^ (betaStar + ε) := by
  sorry

end ReadKDeMorganInfluence
