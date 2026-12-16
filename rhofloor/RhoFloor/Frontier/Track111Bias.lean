module
public import RhoFloor.Frontier.Track111History
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section
noncomputable section
namespace RhoFloor.Track111
open Finset Real Filter

open Polynomial

def seedBit {F : Type} [Field F] (dot : F → F → Bit) (a b : F) (i : ℕ) :=
  dot a (b^i)

theorem mask_evaluation {F : Type} [Field F] (dot : F → F → Bit)
    (linear : ∀ a, ∃ l : F →+ Bit, dot a = l) (a b : F) (mask : Finset ℕ) :
    (∑ i ∈ mask, seedBit dot a b i) = dot a (eval b (∑ i ∈ mask, X^i)) := by
  obtain ⟨l,h⟩ := linear a
  simp [seedBit,h,eval_finsetSum,map_sum]

theorem cancel_sign {F : Type} [Field F] [Fintype F] (sign : F → ℤ)
    (z : F) (flip : ∀ a, sign (a+z) = -sign a) : ∑ a, sign a = 0 := by
  have e := Equiv.sum_comp (Equiv.addRight z) sign
  simp only [Equiv.coe_addRight,flip,sum_neg_distrib] at e
  omega

theorem seed_bias {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (p : F[X]) (ne : p ≠ 0) {D : ℕ} (short : p.natDegree < D)
    (sign : F → F → ℤ) (zero : ∀ a, sign a 0 = 1)
    (nondegenerate : ∀ x, x ≠ 0 → ∃ z, ∀ a, sign (a+z) x = -sign a x) :
    |∑ b, ∑ a, sign a (p.eval b)| ≤ (D:ℤ)*Fintype.card F := by
  have e (b : F) : (∑ a, sign a (p.eval b)) =
      if b ∈ p.roots.toFinset then (Fintype.card F : ℤ) else 0 := by
    simp only [Multiset.mem_toFinset,mem_roots ne, IsRoot.def]
    split
    · rename_i h
      simp [h,zero]
    rename_i h
    obtain ⟨z,hz⟩ := nondegenerate _ h
    exact cancel_sign (fun a => sign a (p.eval b)) z hz
  simp_rw [e]
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,abs_of_nonneg (by positivity)]
  have hc := p.roots.toFinset_card_le.trans (p.card_roots'.trans short.le)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

theorem bias_scale (D q : ℕ) :
    D * 2^(2*q) < 2^(2*q + Nat.clog 2 (D+1)) := by
  rw [pow_add,mul_comm]
  exact Nat.mul_lt_mul_of_pos_left (Nat.le_pow_clog (by decide) _) (by positivity)

theorem atom_from_parities {q : ℕ} {p : ℝ} (parity : Finset (Fin q) → ℝ)
    (expand : (2:ℝ)^q*p = ∑ i, parity i)
    (empty : parity ∅ = 1) (bias : ∀ i, i ≠ ∅ → |parity i| ≤ 1/2^(2*q)) :
    p ≤ 1/2^q + 1/2^(2*q) := by
  have h := sum_le_sum (s := univ) fun i _ =>
    show parity i ≤ (if i = ∅ then 1 else 0) + 1/2^(2*q) by
      by_cases e : i = ∅
      · simp [e,empty]
      simpa [e] using (le_abs_self _).trans (bias i e)
  rw [← expand,sum_add_distrib,sum_const,card_univ,Fintype.card_finset,
    Fintype.card_fin,nsmul_eq_mul] at h
  simp only [sum_ite_eq', mem_univ, ite_true,Nat.cast_pow,Nat.cast_ofNat] at h
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^q)
  rw [mul_add,mul_one_div_cancel (by positivity)]
  exact h

theorem bias_union (H T W q loss : ℕ)
    (room : H*T*2^(2*W+3) ≤ 2^loss) :
    (H:ℝ)*T*2^(2*W)/2^loss * (1+1/2^q) < 1 := by
  have a : (H:ℝ)*T*2^(2*W+3) ≤ 2^loss := by exact_mod_cast room
  rw [pow_add] at a
  have small : (H:ℝ)*T*2^(2*W)/2^loss ≤ 1/8 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have b : (1:ℝ)/2^q ≤ 1 := by
    rw [div_le_iff₀ (by positivity),one_mul]
    exact one_le_pow₀ (by norm_num)
  exact (mul_le_mul small (show 1+(1:ℝ)/2^q ≤ 2 by linarith) (by positivity)
    (by norm_num)).trans_lt (by norm_num)

end RhoFloor.Track111
