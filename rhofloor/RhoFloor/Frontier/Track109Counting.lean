module
public import RhoFloor.Frontier.Track109Precision
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section
noncomputable section
namespace RhoFloor.Track109

open Finset fwdDiff

theorem choose_gap (g : ℕ → ℤ) (b c : ℕ) (h : c ≤ b) :
    g c = ∑ j ∈ range (b+1), (c.choose j : ℤ) *
      ∑ i ∈ range (j+1), (-1:ℤ)^(j-i)*j.choose i*g i := by
  have u := shift_eq_sum_fwdDiff_iter 1 g c 0
  simp only [fwdDiff_iter_eq_sum_shift,zero_add,smul_eq_mul,mul_one,nsmul_eq_mul] at u
  apply u.trans
  exact sum_subset (range_mono (Nat.succ_le_succ h)) (fun j _ hj => by
    rw [Nat.choose_eq_zero_of_lt (show c < j by simp at hj; omega)]
    simp)

theorem gap_bits (g : ℕ → ℤ) (bounded : ∀ i, |g i| ≤ 1) (j : ℕ) :
    |∑ i ∈ range (j+1), (-1:ℤ)^(j-i)*j.choose i*g i| ≤ 2^j := by
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ i ∈ range (j+1), (j.choose i : ℤ) := by
      apply sum_le_sum
      intro i _
      simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,Int.abs_natCast]
      exact mul_le_of_le_one_right (by positivity) (bounded i)
    _ = _ := by exact_mod_cast Nat.sum_range_choose j

def census (query : ℕ → Bool) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 fun j r => if query (j+1) then j+1 else r

private theorem census_step (q : ℕ → Bool) (j : ℕ) :
    census q (j+1) = if q (j+1) then j+1 else census q j := rfl

theorem smart_promise (query : ℕ → Bool) (c b : ℕ) (le : c ≤ b)
    (smart : ∀ j, c.choose j ≤ 1 → (query j = true ↔ c.choose j = 1)) :
    census query b = c := by
  induction b with
  | zero => simp [census,show c = 0 by omega]
  | succ b ih =>
    rw [census_step]
    rcases le.eq_or_lt with e|e
    · subst c
      rw [ite_eq_left ((smart _ (Nat.choose_self _).le).mpr (Nat.choose_self _))]
    · have z := Nat.choose_eq_zero_of_lt e
      rw [ite_eq_right (fun h => by have := (smart _ (by omega : c.choose (b+1) ≤ 1)).mp h; omega)]
      exact ih (by omega)

theorem few_to_gap (c b : ℕ) (h : c ≤ b) (g : ℕ → Bool) :
    ∃ a : ℕ → ℤ, (∀ j, |a j| ≤ 2^j) ∧
      ((g c).toNat : ℤ) = ∑ j ∈ range (b+1), (c.choose j : ℤ) * a j := by
  let f := fun i => ((g i).toNat : ℤ)
  exact ⟨_,gap_bits f (by intro i; unfold f; cases g i <;> decide),choose_gap f b c h⟩

theorem rational_row (D c : ℕ) (pos : 0 < D) (promise : c = 0 ∨ c = D) :
    (c:ℚ)/D = if c = 0 then 0 else 1 := by
  rcases promise with rfl|rfl
  · simp
  simp [pos.ne']

theorem high_bits {I : Type} (s : Finset I) (c : I → ℕ) {m D : ℕ} (pd : 0 < D)
    (size : #s ≤ 2^m)
    (per : ∀ i ∈ s, D ≤ c i ∧ 2^(m+1)*(c i-D) ≤ D) :
    (∑ i ∈ s, c i)/D = #s ∧ ((∑ i ∈ s, c i) = 0 ↔ s = ∅) := by
  have lo := sum_le_sum (s := s) (fun i hi => (per i hi).1)
  have hi := sum_le_sum (s := s) (fun i hi => (per i hi).2)
  rw [sum_const,smul_eq_mul] at lo
  rw [← mul_sum,Finset.sum_tsub_distrib s (fun i hi => (per i hi).1),
    sum_const,smul_eq_mul,pow_succ] at hi
  have a := hi.trans (Nat.mul_le_mul_right D size)
  have u : 2 * ((∑ i ∈ s, c i)-#s*D) ≤ D := by
    rw [mul_assoc] at a
    exact Nat.le_of_mul_le_mul_left a (by positivity)
  constructor
  · apply Nat.div_eq_of_lt_le
    · exact lo
    rw [add_mul,one_mul]
    omega
  constructor
  · intro z
    rw [z] at lo
    exact card_eq_zero.mp ((Nat.mul_eq_zero.mp (Nat.eq_zero_of_le_zero lo)).resolve_right pd.ne')
  rintro rfl
  simp

theorem lift_accuracy {η y : ℝ} (e : 0 ≤ η) (small : η ≤ 1/4) (near : |y-1| ≤ η) :
    1 ≤ (1+2*η)*y ∧ (1+2*η)*y ≤ 1+8*η := by
  obtain ⟨u,v⟩ := abs_le.mp near
  constructor <;> nlinarith

theorem hashing_window {ξ a p u est prev : ℝ} (hξ : 0 < ξ) (cap : ξ ≤ 1/4)
    (ha : a = ξ/16) (hu : 0 ≤ u)
    (sandwich : u-u^2/2 ≤ p ∧ p ≤ u ∧ u ≤ p*(1+u))
    (trial : |est-p| ≤ a*ξ/16) (level : est ≤ a)
    (before : a < prev) (prior : prev ≤ 2*u+a*ξ/16) :
    a/4 ≤ u ∧ u ≤ 2*a ∧ |est-u| ≤ ξ*u := by
  obtain ⟨l,r,m⟩ := sandwich
  obtain ⟨i,j⟩ := abs_le.mp trial
  have s : p ≤ 3*a/2 := by nlinarith
  have up : u ≤ 2*a := by nlinarith
  have lo : a/4 ≤ u := by nlinarith
  refine ⟨lo,up,abs_le.mpr ⟨?_,?_⟩⟩ <;> nlinarith

theorem isolation_sampler {a p ξ : ℝ} (hξ : 0 < ξ) (cap : ξ ≤ 1/4) (ha : a = ξ/16)
    (hit : a/4*(1-2*a) ≤ p) :
    0 < p ∧ 2*a/(1-2*a) + ξ/2 < ξ := by
  constructor
  · nlinarith
  rw [← lt_sub_iff_add_lt,div_lt_iff₀ (by linarith)]
  nlinarith

end RhoFloor.Track109
