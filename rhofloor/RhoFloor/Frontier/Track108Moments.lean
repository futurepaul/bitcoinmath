module
public import RhoFloor.Frontier.Track108Mass

@[expose] public section
namespace RhoFloor.Track108
open Finset Module Track105
open scoped Classical
noncomputable section

/-- The coordinate bijection includes all unused bits. The estimate is under
uniform strings before imposing validity. -/
theorem independent_moment {X Y K : Type} [Fintype X] [Fintype Y] [Fintype K]
    [Nonempty Y] (g : ℕ) (e : X ≃ (Fin g → Y) × K) (w : Y → ℝ) (q : ℝ)
    (one : ∑ y, w y = Fintype.card Y*q) :
    (∑ x, ∏ i, w ((e x).1 i)) = Fintype.card X*q^g := by
  rw [Fintype.card_congr e,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
  have eq := Equiv.sum_comp e (fun p => ∏ i, w (p.1 i))
  rw [eq,Fintype.sum_prod_type]
  simp only [sum_const,card_univ,nsmul_eq_mul,← mul_sum]
  rw [← Fintype.prod_sum (fun (_ : Fin g) y => w y)]
  simp only [one,prod_const,card_univ,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow,mul_pow]
  ring

theorem pair_law :
    #{x : Bit × Bit | x = (0,0)}*4 = Fintype.card (Bit × Bit) ∧
    (∑ x : Bit × Bit, if x = (0,0) then (1:ℝ)/2 else 1) =
      Fintype.card (Bit × Bit)*((7:ℝ)/8) ∧
    (∑ x : Bit, if x = 0 then (1:ℝ)/2 else 1) = Fintype.card Bit*((3:ℝ)/4) := by
  rw [Fintype.sum_prod_type,sum_bits,sum_bits,sum_bits,sum_bits]
  norm_num [Bit,ZMod.card]
  decide +kernel

theorem negative_moment {X Y K : Type} [Fintype X] [Fintype Y] [Fintype K]
    [Nonempty Y] (D : Finset X) (g : ℕ) (e : X ≃ (Fin g → Y) × K)
    (flag : Y → Prop) (u : X → ℕ) (q : ℝ)
    (one : (∑ y, if flag y then (1:ℝ)/2 else 1) = Fintype.card Y*q)
    (selected : ∀ x ∈ D, #{i | flag ((e x).1 i)} ≤ u x) :
    (∑ x ∈ D, (2:ℝ)^(-(u x:ℝ))) ≤ Fintype.card X*q^g := by
  rw [← independent_moment g e _ q one]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ D) ?_)
  · apply sum_le_sum
    intro x hx
    rw [← prod_filter (fun i => flag ((e x).1 i)) (fun _ => (1:ℝ)/2),prod_const,
      Real.rpow_neg (by norm_num),Real.rpow_natCast,one_div,inv_pow]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (selected x hx))
  intros
  apply prod_nonneg
  intros
  split <;> norm_num

theorem moment_powers : 2^3*7^16 < (8:ℕ)^16 ∧ 2*3^4 < (4:ℕ)^4 := by decide +kernel

theorem rate_78 : (7:ℝ)/8 ≤ (2:ℝ)^(-(3:ℝ)/16) := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 16 ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num),show -(3:ℝ)/16*(↑(16:ℕ)) = -3 by norm_num,
    Real.rpow_neg (by norm_num)]
  norm_num

theorem rate_34 : (3:ℝ)/4 ≤ (2:ℝ)^(-(1:ℝ)/4) := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 4 ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num),show -(1:ℝ)/4*(↑(4:ℕ)) = -1 by norm_num,
    Real.rpow_neg (by norm_num)]
  norm_num

theorem holder_saving {X : Type} (D : Finset X) (u : X → ℝ) (s loss : ℝ)
    (mass : ∑ d ∈ D, (2:ℝ)^u d ≤ 2^s)
    (moment : ∑ d ∈ D, (2:ℝ)^(-u d) ≤ 2^(s-loss)) :
    ∑ d ∈ D, (2:ℝ)^(23*u d/24) ≤ 2^(s-loss/48) := by
  apply (holder_cost D u s mass).trans
  refine le_trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) moment (by norm_num : (0:ℝ) ≤ 1/48)) (by positivity)) ?_
  rw [← Real.rpow_mul (by norm_num),← Real.rpow_mul (by norm_num),
    ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  apply le_of_eq
  congr 1
  ring

theorem prefix_saving {X : Type} (D : Finset X) (u : X → ℝ) (s : ℝ)
    (mass : ∑ d ∈ D, (2:ℝ)^u d ≤ 2^s)
    (moment : ∑ d ∈ D, (2:ℝ)^(-u d) ≤ 2^(s-s/8192)) :
    (D.card : ℝ) ≤ 2^(s-s/16384) := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp
  refine ((prefix_cauchy D u).trans (mul_le_mul mass moment (by positivity) (by positivity))).trans ?_
  rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2),sq,← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  apply le_of_eq
  congr 1
  ring

theorem class_mixture {B : Type} (high : Finset B) (weight charge : B → ℝ) (q : ℝ)
    (nonneg : 0 ≤ q) (mass : ∑ b ∈ high, weight b ≤ 1)
    (each : ∀ b ∈ high, charge b ≤ weight b*q) :
    ∑ b ∈ high, charge b ≤ q := by
  apply (sum_le_sum each).trans
  rw [← sum_mul]
  exact mul_le_of_le_one_left nonneg mass

theorem prefix_charge {P D : Type} [Fintype P] [Fintype D] {B W : Type}
    (extend : P → D) (cls : D → B) (pre : D → W) (keys : P → B × W)
    (unique : Function.Injective keys) (ok : ∀ p, (cls (extend p),pre (extend p)) = keys p) :
    Fintype.card P ≤ Fintype.card D := by
  apply Fintype.card_le_of_injective extend
  intro p q h
  apply unique
  rw [← ok p,← ok q,h]

end
end RhoFloor.Track108
