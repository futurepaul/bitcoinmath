module

public import RhoFloor.Frontier.Track94Fourier

@[expose] public section
noncomputable section
namespace RhoFloor.Track94
open Track67 Finset
open scoped Classical

open Polynomial

def selectedParity (m : ℕ) (s : Finset ℕ) (last : Bool) (b : ℕ → B) :=
  (∑ i ∈ s, b i) + (if last then (∑ i ∈ range (m-1), b i) else 0)

theorem eliminate_last (m : ℕ) (s : Finset ℕ) (last : Bool)
    (valid : s ⊆ range (m-1)) (nonempty : last = false → s.Nonempty)
    (proper : last = true → s ≠ range (m-1)) :
    ∃ t : Finset ℕ, t.Nonempty ∧ t ⊆ range (m-1) ∧
      ∀ b, selectedParity m s last b = ∑ i ∈ t, b i := by
  cases last with
  | false => exact ⟨s,nonempty rfl,valid,fun b => by simp [selectedParity]⟩
  | true =>
    obtain ⟨i,hi,ns⟩ := not_subset.mp (show ¬range (m-1) ⊆ s from fun h => proper rfl (Subset.antisymm valid h))
    refine ⟨range (m-1) \ s,⟨i,mem_sdiff.mpr ⟨hi,ns⟩⟩,sdiff_subset,fun b => ?_⟩
    simp only [selectedParity,ite_true]
    rw [← sum_sdiff valid,add_left_comm,twice,add_zero]

theorem all_proper_masks {K : Type} [Field K] [Fintype K] [Algebra B K]
    (lin : K →ₗ[B] B) (onto : ∃ x, lin x = 1) (m : ℕ) (s : Finset ℕ) (last : Bool)
    (valid : s ⊆ range (m-1)) (nonempty : last = false → s.Nonempty)
    (proper : last = true → s ≠ range (m-1)) :
    |(∑ z : K, ∑ v : K, paritySign (selectedParity m s last (fun i => lin (v*z^i)))) /
      ((Fintype.card K:ℚ)^2)| ≤ ((m-2:ℕ):ℚ)/Fintype.card K := by
  obtain ⟨t,ht,sub,eq⟩ := eliminate_last m s last valid nonempty proper
  have width (i) (hi : i ∈ t) : i ≤ m-2 := by have := mem_range.mp (sub hi); omega
  have h := orientation_bias lin onto t ht width
  simpa only [eq,eval_finsetSum,eval_pow,eval_X,mul_sum,map_sum] using h

theorem crossing_forces (u v c t : B) (cross : u ≠ v) (readout : u+t*(u+v) = c) :
    t = c+u := by
  revert u v c t
  decide

theorem prescriptions {I Ω : Type} [Fintype I] [Fintype Ω]
    (p : Ω → ℚ) (nn : ∀ x, 0 ≤ p x) (norm : ∑ x, p x = 1)
    (b : Ω → Word I) (desired : Word I) {δ : ℚ} (pos : 0 ≤ δ)
    (bias : ∀ a : Word I, a ≠ 0 →
      |∑ x, p x * paritySign (∑ i, a i * b x i)| ≤ δ) :
    chance p (fun x => b x = desired) ≤ 1/2^(Fintype.card I) + δ := by
  let test (x : Ω) (a : Word I) := ∑ i, a i * (b x i+desired i)
  have card : (Fintype.card (Word I):ℚ) = 2^Fintype.card I := by
    simp [Word,B,ZMod.card]
  rw [← card]
  apply fourier_average p nn norm test _ _ _ pos
  · intro a ha
    apply (le_abs_self _).trans
    have sign : |paritySign (∑ i, a i * desired i)| = 1 := by
      unfold paritySign
      split <;> norm_num
    simp only [test,mul_add,sum_add_distrib,parity_add,← mul_assoc,← sum_mul,abs_mul,sign,mul_one]
    exact bias a ha
  · intro x a c
    simp [test,add_mul,sum_add_distrib]
  intro x hx a
  simp [test,hx]

end RhoFloor.Track94
