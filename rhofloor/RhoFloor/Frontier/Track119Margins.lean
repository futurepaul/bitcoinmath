module
public import RhoFloor.Frontier.Track115

@[expose] public section
namespace RhoFloor.Track119
open Finset Module Track105 Track114 Track115
open scoped Classical
noncomputable section

def table (M a b d : ℕ) :=
  ∃ n₀₀ n₀₁ n₁₀ n₁₁ : ℕ, M = n₀₀+n₀₁+n₁₀+n₁₁ ∧
    a = n₁₀+n₁₁ ∧ b = n₀₁+n₁₁ ∧ d = n₀₁+n₁₀

theorem sharp_interval (M a b d : ℕ) :
    table M a b d ↔ a ≤ b+d ∧ b ≤ a+d ∧ d ≤ min (a+b) (2*M-a-b) ∧
      a+b ≤ 2*M ∧ d%2 = (a+b)%2 := by
  constructor
  · rintro ⟨p,q,r,s,h,i,j,k⟩
    omega
  rintro ⟨h,i,j,k,t⟩
  exact ⟨(2*M-a-b-d)/2,(b+d-a)/2,(a+d-b)/2,(a+b-d)/2,by omega,by omega,by omega,by omega⟩

def lo (a b : ℕ) := max (a-b) (b-a)
def hi (M a b : ℕ) := min (a+b) (2*M-a-b)
def radius (M a b : ℕ) := min (min a (M-a)) (min b (M-b))

theorem endpoints (M a b : ℕ) (ha : a ≤ M) (hb : b ≤ M) :
    table M a b (lo a b) ∧ table M a b (hi M a b) ∧
    hi M a b = lo a b+2*radius M a b ∧
    2*radius M a b + max |(M:ℤ)-2*(a:ℤ)| |(M:ℤ)-2*(b:ℤ)| = (M:ℤ) := by
  simp only [sharp_interval,hi,lo,radius,abs_eq_max_neg]
  omega

theorem phase_counts : ∀ x y h k : Bit,
    mismatch x y = mismatch (x+h) (y+k+(h+k)) ∧
    2*mismatch x y = 1-signBit (x+y) := by
  unfold Bit mismatch signBit
  decide +kernel

theorem probability_units {I : Type} [Fintype I] (M a b d : I → ℕ)
    (h : ∀ i, table (M i) (a i) (b i) (d i)) (total : ℚ) (pos : 0 < total) :
    |(∑ i, (d i:ℚ))/total -
      (∑ i, ((lo (a i) (b i):ℚ)+radius (M i) (a i) (b i)))/total| ≤
        (∑ i, (radius (M i) (a i) (b i):ℚ))/total := by
  rw [← sub_div,abs_div,abs_of_pos pos,← sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ pos.le
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro i _
  have u := (sharp_interval ..).mp (h i)
  have hd : lo (a i) (b i) ≤ d i := by unfold lo; omega
  have hu : d i ≤ lo (a i) (b i)+2*radius (M i) (a i) (b i) := by
    unfold lo radius
    omega
  rw [abs_le]
  have l : (lo (a i) (b i):ℚ) ≤ d i := by exact_mod_cast hd
  have r : (d i:ℚ) ≤ lo (a i) (b i)+2*(radius (M i) (a i) (b i):ℚ) := by exact_mod_cast hu
  constructor <;> linarith

theorem switched : radius 2 0 1+radius 2 1 0 = 0 ∧
    lo 0 1+lo 1 0 = 2 ∧ table 2 0 1 1 ∧ table 2 1 0 1 := by
  norm_num [sharp_interval,lo,radius]

theorem stream_cost (s k d : ℝ) (pos : 0 < s) (hk : k ≤ s/10) (hd : d ≤ s/25) :
    23210/28371*(s+k)+2*d < 0.981*s := by linarith

theorem same_magnitude {X I : Type} [Fintype X] (Q H : X → Bit) (U : X → I)
    (τ : I → Bit) (c : Bit) (i : I) :
    |∑ x, if U x = i then signBit (Q x+c+(H x+τ (U x))) else 0| =
    |∑ x, if U x = i then signBit (Q x+H x) else 0| := by
  have eq : (∑ x, if U x = i then signBit (Q x+c+(H x+τ (U x))) else 0) =
      (∑ x, if U x = i then signBit (Q x+H x) else 0)*signBit (c+τ i) := by
    rw [sum_mul]
    apply sum_congr rfl
    intro x _
    split
    · rename_i e
      rw [e,← sign_sum]
      congr 1
      ring
    simp
  rw [eq,abs_mul,show |signBit (c+τ i)| = 1 by unfold signBit; split <;> norm_num,mul_one]

theorem radius_floor {I : Type} [Fintype I] (M a b : I → ℝ) (ρ : ℝ)
    (p : ∑ i, |a i| ≤ ρ) (q : ∑ i, |b i| ≤ ρ) (mass : ∑ i, M i = 1) :
    let r := (∑ i, (M i-max |a i| |b i|))/2
    (1-2*ρ)/2 ≤ r ∧ ((∀ i, |a i| = |b i|) → (1-ρ)/2 ≤ r) := by
  dsimp only
  rw [sum_sub_distrib,mass]
  have e := sum_le_sum (s := univ) (fun i _ =>
    show max |a i| |b i| ≤ |a i|+|b i| from max_le (le_add_of_nonneg_right (abs_nonneg _))
      (le_add_of_nonneg_left (abs_nonneg _)))
  rw [sum_add_distrib] at e
  refine ⟨by linarith,fun h => ?_⟩
  simp only [h,max_self]
  linarith

end
end RhoFloor.Track119
