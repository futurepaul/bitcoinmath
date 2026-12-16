module

public import RhoFloor.Frontier.Track95Cover
public import RhoFloor.Frontier.Track95Exponents

@[expose] public section
noncomputable section
namespace RhoFloor.Track95
open RhoFloor.Track74 RhoFloor.Track88
open Finset hiding val
open scoped BigOperators

variable {n t : ℕ}

def potential (E : Fin t → Finset (Fin n)) (p : Fin n → ℝ) :=
  (∑ i, (1-p i)) + ∑ j, ∏ i ∈ E j, p i

theorem potential_start (E : Fin t → Finset (Fin n)) (p : ℝ) (w : ∀ j, (E j).card = 3) :
    potential E (fun _ => p) = (1-p)*n+t*p^3 := by
  simp [potential,w,mul_comm]; ring

theorem condition_step (E : Fin t → Finset (Fin n)) (p : Fin n → ℝ)
    (i : Fin n) (hl : 0 ≤ p i) (hu : p i ≤ 1) :
    min (potential E (Function.update p i 0)) (potential E (Function.update p i 1))
      ≤ potential E p := by
  let f := fun z => potential E (Function.update p i z)
  have e : (1-p i)*f 0+p i*f 1 = potential E p := by
    simp only [f,potential,mul_add,mul_sum]
    rw [add_add_add_comm,← sum_add_distrib,← sum_add_distrib]
    congr 1
    · apply sum_congr rfl
      intro j _
      by_cases h : j = i <;> simp [h]; ring
    apply sum_congr rfl
    intro j _
    have eq (s : Finset (Fin n)) (h : i ∉ s) (x : ℝ) :
        ∏ k ∈ s, Function.update p i x k = ∏ k ∈ s, p k :=
      prod_congr rfl fun k hk => Function.update_of_ne (by rintro rfl; contradiction) _ _
    by_cases h : i ∈ E j
    · rw [← mul_prod_erase _ _ h,← mul_prod_erase _ (Function.update p i 1) h,
        ← mul_prod_erase _ p h,eq _ (notMem_erase _ _),eq _ (notMem_erase _ _)]
      simp
    rw [eq _ h,eq _ h]; ring
  rw [← e]
  let m := min (f 0) (f 1)
  calc
    m = (1-p i)*m+p i*m := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (min_le_left ..) (by linarith))
      (mul_le_mul_of_nonneg_left (min_le_right ..) hl)

theorem rank_cap (n R k : ℕ) :
    let w := Nat.clog 2 n
    let q := Nat.clog 2 (2*R+2)
    let b := k/(64*q)
    q*w*Nat.clog 2 w ≤ k →
      w*Nat.clog 2 w / 64 ≤ b ∧
      (masks (2*R) (2*b+2)).card ≤ 2^(k/32+2*q) := by
  intro w q b h
  have pos : 0 < q := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by simp; omega)
  have hq : 2*R+1 ≤ 2^q := le_trans (by omega : 2*R+1 ≤ 2*R+2)
    (Nat.le_pow_clog (by decide) _)
  refine ⟨(Nat.le_div_iff_mul_le (by positivity : 0 < 64*q)).mpr ?_,
    (unequal_bound _ _ _ hq).1⟩
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right q (Nat.div_mul_le_self _ _)).trans (by
    rw [mul_comm _ q,← mul_assoc]; exact h)

end RhoFloor.Track95
