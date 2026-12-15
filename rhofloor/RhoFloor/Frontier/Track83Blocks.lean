module

public import RhoFloor.Frontier.Track83Karamata

@[expose] public section
namespace RhoFloor.Track83
open Track73 Finset Matrix
open scoped Matrix
noncomputable section

variable {s r C : ℕ} {p u b₀ b₁ b₂ : ℚ} {F : ℚ → ℚ}

theorem single_block (hu : 0 < u) (hp : 0 ≤ p)
    (h : ∀ q, 0 ≤ q → F (tilt q) ≤ b₀+p*q)
    (hcost : (C:ℚ)*b₀+p/u < 0) : Plan true C u p F := by
  refine ⟨hu,fun d hd => ⟨fun n => (n:ℚ)*b₀,⟨hp,by simp,?_⟩,?_⟩⟩
  · intro n q hq _
    simp only [payment,ite_true,Nat.cast_add,Nat.cast_one]
    linarith only [h q hq]
  push_cast
  simp only [div_eq_mul_inv] at hcost ⊢
  linarith only [mul_neg_of_pos_of_neg (show 0 < (d:ℚ) by positivity) hcost]

private theorem point_cap {d n : ℕ} {q : ℚ} (hd : 0 < d) (hq : 0 ≤ q)
    (hc : (n+1:ℚ)*q ≤ d/u) (hn : s*d ≤ n) : (s:ℚ)*q ≤ 1/u := by
  have h₁ : (s:ℚ) ≤ (n:ℚ)/d := (le_div_iff₀ (by positivity : 0 < (d:ℚ))).mpr
    (by exact_mod_cast hn)
  have h₂ : (n:ℚ)/d < ((n:ℚ)+1)/d := by gcongr; linarith
  exact (mul_le_mul_of_nonneg_right (h₁.trans h₂.le) hq).trans
    (continuous_domination hd hq hc le_rfl h₂ le_rfl).2

theorem three_blocks (hs : s ≤ r) (hr : r ≤ C) (hu : 0 < u) (hp : 0 ≤ p)
    (h₀ : ∀ q, 0 ≤ q → F (tilt q) ≤ b₀+p*q)
    (h₁ : ∀ q, 0 ≤ q → (s:ℚ)*q ≤ 1/u → F (tilt q) ≤ b₁+p*q)
    (h₂ : ∀ q, 0 ≤ q → (r:ℚ)*q ≤ 1/u → F (tilt q) ≤ b₂+p*q)
    (hcost : (s:ℚ)*b₀ + ((r:ℚ)-s)*b₁ + ((C:ℚ)-r)*b₂ + p/u < 0) :
    Plan true C u p F := by
  refine ⟨hu,fun d hd => ?_⟩
  let g (n : ℕ) := (n:ℚ)*b₂ + (min n (r*d):ℕ)*(b₁-b₂) + (min n (s*d):ℕ)*(b₀-b₁)
  have hsr := Nat.mul_le_mul_right d hs
  have hrc := Nat.mul_le_mul_right d hr
  refine ⟨g,⟨hp,by unfold g; rw [min_eq_left (Nat.zero_le _),min_eq_left (Nat.zero_le _)]; simp,?_⟩,?_⟩
  · intro n q hq hh
    have hn := hh rfl
    simp only [payment,ite_true,g]
    by_cases h : n < s*d
    · rw [min_eq_left (show n ≤ r*d by omega),min_eq_left h.le,
        min_eq_left (show n+1 ≤ r*d by omega),min_eq_left h]
      push_cast
      linarith only [h₀ q hq]
    by_cases k : n < r*d
    · rw [min_eq_left k.le,min_eq_right (le_of_not_gt h),min_eq_left k,
        min_eq_right (show s*d ≤ n+1 by omega),Nat.cast_add,Nat.cast_one]
      linarith only [h₁ q hq (point_cap hd hq hn (by omega))]
    rw [min_eq_right (le_of_not_gt k),min_eq_right (le_of_not_gt h),
      min_eq_right (show r*d ≤ n+1 by omega),min_eq_right (show s*d ≤ n+1 by omega),
      Nat.cast_add,Nat.cast_one]
    linarith only [h₂ q hq (point_cap hd hq hn (by omega))]
  unfold g
  rw [min_eq_right hrc,min_eq_right (hsr.trans hrc)]
  push_cast
  simp only [div_eq_mul_inv] at hcost ⊢
  linarith only [mul_neg_of_pos_of_neg (show 0 < (d:ℚ) by positivity) hcost]
