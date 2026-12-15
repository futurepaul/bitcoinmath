module

public import RhoFloor.Frontier.Track82Five
public import RhoFloor.Frontier.Track82Kronecker

@[expose] public section
noncomputable section
namespace RhoFloor.Track82
open Track67 Finset Module Submodule

open Track72
variable {n : ℕ}

theorem raw_six : Raw 6 18 := karatsuba raw_three raw_three (by decide) (by decide) le_rfl
theorem raw_seven : Raw 7 24 := karatsuba raw_three raw_four (by decide) (by decide) (by decide)

theorem raw_thirty : Raw 30 234 := by
  have h8 : Raw 8 27 := karatsuba raw_four raw_four (by decide) (by decide) le_rfl
  have h15 : Raw 15 78 := karatsuba raw_seven h8 (by decide) (by decide) (by decide)
  exact karatsuba h15 h15 (by decide) (by decide) le_rfl

theorem raw_dyadic (j : ℕ) : Raw (2^j) (3^j) := by
  induction j with
  | zero => exact raw_one
  | succ j ih =>
    rw [pow_succ,pow_succ,mul_two,show 3^j*3 = 3^j+3^j+3^j by omega]
    exact karatsuba ih ih (by positivity) (by positivity) le_rfl

theorem raw_range (hn : 1 ≤ n) (hu : n ≤ 256) : ∃ c ≤ 12*n+12, Raw n c := by
  refine ⟨_,?_,(kw_raw (s := 4) (r := blocks n 4) (k := 7) (by decide) (Nat.succ_pos _)
    (by decide) (by unfold blocks; omega) (raw_to_multiplier raw_seven (by decide))).narrow
    (blocks_spec hn (by decide)).1⟩
  unfold blocks; omega

theorem raw_tail (hn : 75 ≤ n) : ∃ c, Raw n c ∧ 6*c ≤ (n-1)^2 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hu : n ≤ 256
    · obtain ⟨c,hc,h⟩ := raw_range (by omega : 1 ≤ n) hu
      refine ⟨_,h,?_⟩
      have h1 : n-1+1 = n := by omega
      have h2 : 74 ≤ n-1 := by omega
      nlinarith
    let d := (n+1)/2
    have hd : 75 ≤ d ∧ d < n ∧ n ≤ d+d ∧ 2*(d-1) ≤ n-1 := by unfold d; omega
    obtain ⟨c,h,hc⟩ := ih d hd.2.1 hd.1
    refine ⟨_,(karatsuba h h (by omega) (by omega) le_rfl).narrow hd.2.2.1,?_⟩
    nlinarith [Nat.pow_le_pow_left hd.2.2.2 2]

theorem tail_bound (hn : 74 ≤ n) : 6*mu (n+1) ≤ n^2 := by
  obtain ⟨c,h,hc⟩ := raw_tail (show 75 ≤ n+1 by omega)
  exact (Nat.mul_le_mul_left 6 (raw_bound (by omega) h)).trans hc

def debit (n : ℕ) := (12*n+10)*mu (n+1)

theorem beats_mc (hn : 70 ≤ n) : debit n < cubic4 n := by
  unfold debit cubic4
  by_cases hu : n < 74
  · have h := kronecker_winograd (n := n+1) (s := 3) (k := 6)
      (by omega) (by decide) (by decide) (by unfold blocks; omega)
    have e := h.trans (Nat.mul_le_mul_left _ (raw_bound (by decide) raw_six))
    apply lt_of_le_of_lt (Nat.mul_le_mul_left _ e)
    interval_cases n <;> decide
  have := Nat.mul_le_mul_left (12*n+10) (tail_bound (by omega : 74 ≤ n))
  nlinarith

theorem beats_clean (hn : 29 ≤ n) : debit n < reversible n := by
  by_cases hu : 70 ≤ n
  · apply (beats_mc hu).trans
    unfold cubic4 reversible
    nlinarith
  unfold debit reversible
  by_cases h : n ≤ 31
  · by_cases h' : n = 29
    · subst n; exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (raw_bound (by decide) raw_thirty))
        (by decide)
    apply lt_of_le_of_lt (Nat.mul_le_mul_left _
      (raw_bound (n := n+1) (by omega) ((raw_dyadic 5).narrow (by omega))))
    interval_cases n <;> first | decide | omega
  by_cases hh : n ≤ 47
  · have e := kronecker_winograd (n := n+1) (s := 3) (k := 5)
      (by omega) (by decide) (by decide) (by unfold blocks; omega)
    apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (e.trans
      (Nat.mul_le_mul_left _ (raw_bound (by decide) raw_five))))
    unfold blocks
    have hl : 32 ≤ n := by omega
    interval_cases n <;> decide
  obtain ⟨c,hc,r⟩ := raw_range (show 1 ≤ n+1 by omega) (by omega)
  apply lt_of_le_of_lt (Nat.mul_le_mul_left _ ((raw_bound (by omega) r).trans hc))
  have hl : 48 ≤ n := by omega
  nlinarith [Nat.mul_le_mul_right (n*n) hl]

theorem at_forty : debit 40 ≤ 198450 ∧ 198450 < reversible 40 := by
  have h := kronecker_winograd (n := 41) (s := 3) (k := 5)
    (by decide) (by decide) (by decide) (by decide)
  refine ⟨(Nat.mul_le_mul_left _ (h.trans
    (Nat.mul_le_mul_left _ (raw_bound (by decide) raw_five)))).trans (by decide),by decide⟩

theorem at_255 : 5407 * debit 255 < 1000*reversible 255 := by
  have h := kronecker_winograd (n := 256) (s := 4) (k := 7)
    (by decide) (by decide) (by decide) (by decide)
  exact lt_of_le_of_lt (Nat.mul_le_mul_left 5407 (Nat.mul_le_mul_left (12*255+10)
    (h.trans (Nat.mul_le_mul_left _ (raw_bound (by decide) raw_seven))))) (by decide)

end RhoFloor.Track82
