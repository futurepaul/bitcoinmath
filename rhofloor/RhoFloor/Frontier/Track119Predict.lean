module
public import RhoFloor.Frontier.Track115

@[expose] public section
namespace RhoFloor.Track119
open Finset Module Track105 Track114 Track115
open scoped Classical
noncomputable section

variable {G : Type} [AddCommGroup G] [Module Bit G] [Fintype G] [Fintype (Dual Bit G)]

theorem bent (a : G) (c : Dual Bit G) :
    (∑ u : G, ∑ v : Dual Bit G, signBit (v u+v a+c u)) =
      Fintype.card (Dual Bit G)*signBit (c a) := by
  simp_rw [sign_sum,← sum_mul,fourier_indicator]
  simp

theorem pullback_energy {X : Type} [Fintype X] (u : X → G) (w : X → ℤ) :
    (∑ h : Dual Bit G, (∑ x, w x*signBit (h (u x)))^2) =
    Fintype.card (Dual Bit G)*∑ i, (∑ x, if u x = i then w x else 0)^2 := by
  let z (i : G) := ∑ x, if u x = i then w x else 0
  let s (h : Dual Bit G) := ∑ x, w x*signBit (h (u x))
  have e (h : Dual Bit G) : s h = ∑ i, z i*signBit (h i) := by
    unfold z
    simp_rw [sum_mul]
    rw [sum_comm]
    simp [s]
  calc
    _ = ∑ h, s h*(∑ i, z i*signBit (h i)) := sum_congr rfl fun h _ =>
      (sq (s h)).trans (congrArg (s h * ·) (e h))
    _ = ∑ i, z i*(∑ h : Dual Bit G, s h*signBit (h i)) := by
      simp_rw [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun h _ => by ring
    _ = _ := by
      unfold s
      simp_rw [inverse_bins,mul_sum]
      exact sum_congr rfl fun i _ => by unfold z; ring

theorem arbitrary_decoder {X : Type} [Fintype X] (u : X → G) (w : X → ℤ)
    (P : G → Bit) (bound : ℤ)
    (budget : ∀ h : Dual Bit G, |∑ x, w x*signBit (h (u x))| ≤ bound) :
    (∑ x, w x*signBit (P (u x)))^2 ≤ (Fintype.card G:ℤ)*bound^2 := by
  let z (i : G) := ∑ x, if u x = i then w x else 0
  have energy : ∑ i, z i^2 ≤ bound^2 := by
    apply le_of_mul_le_mul_left _ (show (0:ℤ) < Fintype.card (Dual Bit G) by positivity)
    unfold z
    rw [← pullback_energy]
    have h := sum_le_sum (s := univ) (fun i _ =>
      pow_le_pow_left₀ (abs_nonneg _) (budget i) 2)
    simpa [sq_abs] using h
  have eq : (∑ x, w x*signBit (P (u x))) = ∑ i, z i*signBit (P i) := by
    unfold z
    simp_rw [sum_mul]
    rw [sum_comm]
    simp
  rw [eq]
  have h := sum_mul_sq_le_sq_mul_sq univ z (fun i => signBit (P i))
  have s : ∀ b, signBit b^2 = 1 := by unfold signBit Bit; decide
  simp only [s,sum_const,card_univ,nsmul_eq_mul,mul_one] at h
  exact h.trans (by rw [mul_comm]; gcongr)

/-- The invariant is a bound on all affine twists of the unnormalized sum.
A single cut maintains it on either branch. -/
theorem affine_cut {X : Type} [Fintype X] (w : X → ℤ) (f : X → Bit) (c : Bit)
    (B : ℤ) (plain : |∑ x, w x| ≤ B) (twist : |∑ x, w x*signBit (f x)| ≤ B) :
    |∑ x, if f x = c then w x else 0| ≤ B := by
  have e : 2*(∑ x, if f x = c then w x else 0) =
      (∑ x, w x) + (∑ x, w x*signBit (f x))*signBit c := by
    rw [mul_sum,sum_mul,← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    have id : ∀ a b : Bit, 2*(if a = b then (1:ℤ) else 0) = 1+signBit a*signBit b := by
      unfold Bit signBit
      decide
    have h := congrArg (w x * ·) (id (f x) c)
    split_ifs at h ⊢ <;> linarith
  have p := abs_add_le (∑ x, w x) ((∑ x, w x*signBit (f x))*signBit c)
  rw [← e,abs_mul,abs_mul,show |signBit c| = 1 by unfold signBit; split <;> norm_num,
    mul_one,abs_of_pos (by decide : (0:ℤ) < 2)] at p
  linarith

theorem nonlinear_obstruction {X : Type} [Fintype X] (k b d : ℕ)
    (u : X → G) (w : X → ℤ) (P : G → Bit)
    (width : Fintype.card G = 2^d)
    (flat : Dual Bit G → Fin (2^k) → ℤ)
    (split : ∀ h, ∑ x, w x*signBit (h (u x)) = ∑ i, flat h i)
    (bentBound : ∀ h i, |flat h i| ≤ 2^b) :
    (∑ x, w x*signBit (P (u x)))^2 ≤ (2:ℤ)^d*(2^k*2^b)^2 := by
  rw [show (2:ℤ)^d = Fintype.card G by simp [width]]
  apply arbitrary_decoder
  intro h
  rw [split]
  apply (abs_sum_le_sum_abs ..).trans
  simpa using sum_le_sum (s := univ) (fun i _ => bentBound h i)

theorem normalized_square (b k d : ℕ) (c : ℝ)
    (mass : c^2 ≤ 2^d*(2^k*2^b)^2) :
    |c/2^(2*b)| ≤ (2:ℝ)^((k:ℝ)+d/2-b) := by
  apply (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) (by decide : 2 ≠ 0)).mp
  rw [sq_abs,div_pow,← Real.rpow_mul_natCast (by norm_num),Nat.cast_ofNat,
    show ((k:ℝ)+d/2-b)*2 = d+k*2-b*2 by ring,Real.rpow_sub (by norm_num),
    Real.rpow_add (by norm_num),Real.rpow_natCast,← Nat.cast_ofNat (R := ℝ) (n := 2),
    Real.rpow_mul_natCast (n := 2) (by norm_num),Real.rpow_natCast,
    Real.rpow_mul_natCast (n := 2) (by norm_num),Real.rpow_natCast,Nat.cast_ofNat]
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_comm 2 b,pow_mul]
  apply (mul_le_mul_of_nonneg_right mass (by positivity)).trans
  exact le_of_eq (by ring)

end
end RhoFloor.Track119
