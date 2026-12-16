module
public import RhoFloor.Frontier.Track114

@[expose] public section
namespace RhoFloor.Track115
open Finset Module Track105 Track114
open scoped Classical
noncomputable section

def missed (n₀ n₁ : ℕ) (p : Bool) := if p then n₀ else n₁

def vote (n₀ n₁ : ℕ) : Bool := decide (n₀ < n₁)

theorem majority_optimal {I : Type} [Fintype I] (a b : I → ℕ) (p : I → Bool) :
    (∑ i, missed (a i) (b i) (vote (a i) (b i))) = ∑ i, min (a i) (b i) ∧
    (∑ i, min (a i) (b i)) ≤ ∑ i, missed (a i) (b i) (p i) := by
  constructor
  · apply sum_congr rfl
    intro i _
    simp [missed,vote]
    split <;> omega
  apply sum_le_sum
  intro i _
  unfold missed
  split <;> omega

def mismatch (a b : Bit) : ℤ := if a = b then 0 else 1

theorem unequal_images {I : Type} [Fintype I] (f g p q : I → Bit) :
    |(∑ x, mismatch (f x) (g x)) - ∑ x, mismatch (p x) (q x)| ≤
      (∑ x, mismatch (f x) (p x)) + ∑ x, mismatch (g x) (q x) := by
  rw [← sum_sub_distrib,← sum_add_distrib]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)
  have h : ∀ a b c d : Bit, |mismatch a b - mismatch c d| ≤ mismatch a c + mismatch b d := by
    unfold Bit mismatch
    decide +kernel
  exact fun x _ => h ..

theorem uniform_translate {I : Type} [Fintype I] (f p : I → Bit) (e : I ≃ I) :
    |(∑ x, mismatch (f x) (f (e x))) - ∑ x, mismatch (p x) (p (e x))| ≤
      2*∑ x, mismatch (f x) (p x) := by
  apply (unequal_images f (f ∘ e) p (p ∘ e)).trans
  simpa [Function.comp_def,two_mul] using
    add_le_add_right (Equiv.sum_comp e (fun x => mismatch (f x) (p x))).le
      (∑ x, mismatch (f x) (p x))

theorem toggle_tight :
    (∑ x : Bit, mismatch x (x+1)) = 2 ∧
    2*(∑ x : Bit, mismatch x 0) = 2 ∧ mismatch 0 0 = 0 := by
  unfold mismatch Bit
  decide +kernel

theorem inverse_bins {X G : Type} [Fintype X] [AddCommGroup G] [Module Bit G]
    [Fintype G] [Fintype (Dual Bit G)] (u : X → G) (w : X → ℤ) (y : G) :
    (∑ h : Dual Bit G, (∑ x, w x * signBit (h (u x))) * signBit (h y)) =
      (∑ x, if u x = y then w x else 0) * (Fintype.card (Dual Bit G) : ℤ) := by
  simp_rw [sum_mul]
  rw [sum_comm]
  simp_rw [mul_assoc,← mul_sum,fourier_indicator]
  apply sum_congr rfl
  intro x _
  split <;> simp

def rareProgram (x : Cube 3) (y : Cube 89) := x 0*x 1*x 2+∏ i, y i

theorem rare_label (x : Cube 3) (y : Cube 89) :
    rareProgram x y ≠ x 0*x 1*x 2 ↔ y = 1 := by
  unfold rareProgram
  rw [ne_eq,add_eq_left]
  constructor
  · intro h
    funext i
    by_contra ne
    exact h (prod_eq_zero (mem_univ i)
      ((show ∀ b : Bit, b ≠ 1 → b = 0 by unfold Bit; decide) _ ne))
  intro h
  simp [h]

theorem rare_certificate (x : Cube 3) :
    let n := #{y : Cube 89 | rareProgram x y ≠ x 0*x 1*x 2}
    n = 1 ∧ 2*n < Fintype.card (Cube 89) ∧
    (n:ℚ)/Fintype.card (Cube 89) = 1/2^89 ∧
    (3-1)+(89-1) = (90:ℕ) ∧
    max (23210*90/28371+3*3:ℚ) (2*23210*0/28371+4*3) < 92/100*90 := by
  simp only [rare_label,filter_eq',mem_univ,ite_true,card_singleton]
  norm_num [Cube,Bit,ZMod.card]

theorem two_clocks (s k d : ℝ) (hs : 0 < s) (hk : k ≤ 2*s/5) :
    (d ≤ s/10 → max (23210*s/28371+d) (2*23210*k/28371+2*d) < 92/100*s) ∧
    (d ≤ s/30 → max (23210*s/28371+3*d) (2*23210*k/28371+4*d) < 92/100*s) := by
  constructor <;> intro h <;> rw [max_lt_iff] <;> constructor <;> linarith

abbrev Four := Bit × Bit × Bit × Bit

def phase (x : Four) : Bit := x.2.2.1+x.1*x.2.1

def density (x : Four) : ℤ := 1+signBit (phase x)

/-- The fourth bit is the designated toggle. Density is relative to uniform. -/
theorem minimal_sampler :
    (∑ x : Four, density x) = 16 ∧
    (∑ x : Four, |density x-1|) = 16 ∧
    (∑ x : Four, (density x-1)*signBit (phase x)) = 16 ∧
    (∑ x : Four, mismatch (x.2.2.2*phase x) ((x.2.2.2+1)*phase x)) = 8 ∧
    (∑ x : Four, density x*mismatch (x.2.2.2*phase x) ((x.2.2.2+1)*phase x)) = 0 := by
  unfold Four Bit
  decide +kernel

theorem sign_gap_tv :
    (∑ x : Four, |density x-1| : ℤ)/(2*16:ℚ) = 1/2 ∧
    (∑ x : Four, (density x-1)*signBit (phase x) : ℤ)/(16:ℚ) = 1 := by
  rw [minimal_sampler.2.1,minimal_sampler.2.2.1]
  norm_num

end
end RhoFloor.Track115
