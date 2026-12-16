module

public import RhoFloor.Frontier.Track99Potential

@[expose] public section
open Finset Module
namespace RhoFloor.Track99

variable {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H]

/-- For one (z,d) choose coordinates along d and z. The free parts of
the two rows lie in H = d-perp. The free part of the column is unused. -/
def updateRow (p : Bool × Bool × Bool × H × H × H) : H :=
  if p.1 then (if p.2.1 then p.2.2.2.2.1 else 0) + (if p.2.2.1 then p.2.2.2.1 else 0)
  else 0

omit [DecidableEq H] in
private theorem uniform_shift (a : H) (f : H → ℝ) :
    ∑ x, f (a+x) = ∑ x, f x :=
  Fintype.sum_equiv (Equiv.addLeft a) _ _ (fun _ => rfl)

omit [DecidableEq H] in
theorem polar_mixture (a : H) (f : H → ℝ) :
    (∑ p : Bool × Bool × Bool × H × H × H, f (a + updateRow p)) =
    (Fintype.card (Bool × Bool × Bool × H × H × H) : ℝ) *
      (5/8 * f a + 3/8 * ((∑ x, f x) / Fintype.card H)) := by
  have swap (x : H) : (∑ y, f (a + (y+x))) = ∑ y, f y := by
    simp_rw [add_comm _ x, ← add_assoc]
    exact uniform_shift _ _
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,updateRow,Bool.false_eq_true,ite_true,ite_false,
    add_zero,zero_add]
  simp only [sum_const,card_univ,nsmul_eq_mul,← mul_sum,swap,uniform_shift]
  simp only [Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
  have h : (Fintype.card H : ℝ) ≠ 0 := by positivity
  field_simp
  ring

variable {I A : Type} [Fintype I] [Fintype A] [Nonempty A]

noncomputable def nullPairs (state : I → H) : ℝ :=
  ∑ i, if state i = 0 then 1 else 0

omit [Nonempty A] in
/-- Each pair may use a different coordinate bijection on the very same
action set. No independence across pairs is necessary. -/
theorem mixture_sum (chart : I → A ≃ (Bool × Bool × Bool × H × H × H)) (state : I → H) :
    (∑ a, nullPairs (fun i => state i + updateRow (chart i a))) =
      Fintype.card A * (5/8 * nullPairs state + 3/8 * (Fintype.card I / (Fintype.card H : ℝ))) := by
  let f := fun x : H => if x = 0 then (1:ℝ) else 0
  have pair (i : I) : (∑ a, f (state i + updateRow (chart i a))) =
      Fintype.card A * (5/8 * f (state i) + 3/8 * (1 / Fintype.card H)) := by
    rw [Fintype.card_congr (chart i)]
    exact (Fintype.sum_equiv (chart i) _ (fun p => f (state i + updateRow p))
      (fun _ => rfl)).trans (by simpa [f] using polar_mixture (state i) f)
  change (∑ a : A, ∑ i, f (state i + updateRow (chart i a))) = _
  rw [sum_comm]
  simp_rw [pair]
  rw [← mul_sum,sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul]
  change _ = _ * (5/8 * (∑ i, f (state i)) + _)
  ring

theorem deterministic_bank (m s : ℕ) (bill : 3*m ≤ 2*s)
    (chart : I → A ≃ (Bool × Bool × Bool × H × H × H))
    (space : 2 * Fintype.card H = 2^m)
    (pairs : (Fintype.card I : ℝ) = ((2:ℝ)^m-1)^2) :
    ∃ moves : List A, moves.length = s ∧
      nullPairs (moves.foldl (fun state a i => state i + updateRow (chart i a))
        (fun _ => 0)) < 3 * (2:ℝ)^m := by
  let B := (Fintype.card I : ℝ) / Fintype.card H
  obtain ⟨moves,len,h⟩ := greedy_trajectory (fun state a i => state i + updateRow (chart i a))
    nullPairs B (mixture_sum chart) s (fun _ => 0)
  have init : nullPairs (fun _ : I => (0 : H)) = ((2:ℝ)^m-1)^2 := by
    simpa [nullPairs] using pairs
  have e : B = ((2:ℝ)^m-1)^2 * (2/2^m) := by
    have d : 2 * (Fintype.card H : ℝ) = 2^m := by exact_mod_cast space
    unfold B
    rw [← pairs,← d]
    field_simp
  rw [e,init] at h
  exact ⟨moves,len,lt_of_le_of_lt h (small_potential m s bill)⟩

theorem bank_example :
    ∃ moves : List (Bool × Bool × Bool × ZMod 2 × ZMod 2 × ZMod 2),
      moves.length = 3 ∧ nullPairs (moves.foldl (fun state a (i : Fin 9) =>
        state i + updateRow a) (fun _ => (0 : ZMod 2))) < 3*(2:ℝ)^2 := by
  exact deterministic_bank (H := ZMod 2) (I := Fin 9) 2 3 (by decide)
    (fun _ => Equiv.refl _) (by norm_num [ZMod.card]) (by norm_num)

end RhoFloor.Track99
