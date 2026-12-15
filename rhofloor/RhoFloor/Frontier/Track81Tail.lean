module

public import RhoFloor.Frontier.Track81Dual
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

@[expose] public section
namespace RhoFloor.Track81
open Track73 Track73.Atlas
noncomputable section

open Finset
variable {J A X : Type}

private theorem product_am (S : Finset J) (f : J → ℚ) (hf : ∀ i ∈ S, 0 ≤ f i)
    (hs : ∑ i ∈ S, f i ≤ (S.card : ℚ)) : ∏ i ∈ S, f i ≤ 1 := by
  classical
  induction S using Finset.strongInductionOn generalizing f with
  | _ S ih =>
    by_cases hu : ∀ i ∈ S, f i ≤ 1
    · exact prod_le_one₀ hf hu
    push Not at hu
    obtain ⟨i,hi,hi'⟩ := hu
    have hl : ∃ j ∈ S, f j < 1 := by
      by_contra! hn
      have h := sum_lt_sum hn ⟨i,hi,hi'⟩
      rw [sum_const,nsmul_eq_mul,mul_one] at h
      exact not_lt.mpr hs h
    obtain ⟨j,hj,hj'⟩ := hl
    have hn : j ≠ i := by rintro rfl; linarith
    have hmem : j ∈ S.erase i := mem_erase.mpr ⟨hn,hj⟩
    let g := Function.update f j (f i + f j - 1)
    have e : g j = f i + f j - 1 := Function.update_self ..
    have hg (k) (hk : k ∈ S.erase i) : 0 ≤ g k := by
      by_cases h : k = j
      · subst k; rw [e]; linarith only [hi',hf j hj]
      rw [show g k = f k from Function.update_of_ne h ..]
      exact hf k (mem_erase.mp hk).2
    have hsum : ∑ k ∈ S.erase i, g k ≤ ((S.erase i).card : ℚ) := by
      rw [← add_sum_erase _ _ hmem,e]
      rw [← add_sum_erase _ _ hi,← add_sum_erase _ _ hmem] at hs
      have hcard := card_erase_add_one hi
      have eq : (S.card:ℚ) = (S.erase i).card + (1:ℚ) := by exact_mod_cast hcard.symm
      have he : ∑ k ∈ (S.erase i).erase j, g k = ∑ k ∈ (S.erase i).erase j, f k :=
        sum_congr rfl fun _ h => Function.update_of_ne (mem_erase.mp h).1 ..
      rw [he]; linarith only [hs,eq]
    apply le_trans _ (ih _ (erase_ssubset hi) g hg hsum)
    rw [← mul_prod_erase _ _ hi,← mul_prod_erase _ f hmem,← mul_prod_erase _ g hmem,e,← mul_assoc]
    have he : ∏ k ∈ (S.erase i).erase j, g k = ∏ k ∈ (S.erase i).erase j, f k :=
      prod_congr rfl fun _ h => Function.update_of_ne (mem_erase.mp h).1 ..
    rw [he]
    apply mul_le_mul_of_nonneg_right _ (prod_nonneg (fun k h => hf k
      (mem_erase.mp (mem_erase.mp h).2).2))
    linarith only [mul_nonneg (sub_nonneg.mpr hi'.le) (sub_nonneg.mpr hj'.le)]

variable [Fintype J]

private theorem factor_bound (u z : ℚ) (hu : 0 < u) (hu' : u ≤ 1/4) (hz : |z| ≤ 2) :
    0 < 1+u*z ∧ (1+u^2)/(1+u*z) ≤ 1+10*u^2-u*z := by
  have hv : 1/2 ≤ 1+u*z := by
    linarith only [hu',mul_le_mul_of_nonneg_left (abs_le.mp hz).1 hu.le]
  have hp : 0 < 1+u*z := by linarith
  refine ⟨hp,(div_le_iff₀ hp).mpr ?_⟩
  have hh := pow_le_pow_left₀ (abs_nonneg _) hz 2
  rw [sq_abs] at hh
  linarith only [mul_le_mul_of_nonneg_left hv (sq_nonneg u),
    mul_le_mul_of_nonneg_left hh (sq_nonneg u)]

theorem product_tail (u : ℚ) (hu : 0 < u) (hu' : u ≤ 1/4)
    (z : J → ℚ) (hz : ∀ i, |z i| ≤ 2)
    (h : 10*u*Fintype.card J ≤ ∑ j, z j) :
    (1+u^2)^Fintype.card J ≤ ∏ j, (1+u*z j) := by
  have hp (i) := factor_bound u (z i) hu hu' (hz i)
  have hs : ∑ j, (1+u^2)/(1+u*z j) ≤ ((univ : Finset J).card:ℚ) := by
    apply (sum_le_sum (s := univ) (fun i _ => (hp i).2)).trans
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,← Finset.mul_sum]
    linarith only [mul_le_mul_of_nonneg_left h hu.le]
  have ht := product_am _ _ (fun j _ => div_nonneg (by positivity) (hp j).1.le) hs
  rw [prod_div_distrib,prod_const,card_univ,div_le_one (prod_pos (fun i _ => (hp i).1))] at ht
  exact ht

variable [DecidableEq J] [Fintype A] [Fintype X]

/-- A union bound over |X| tests for independent uniform draws. -/
theorem simultaneous_tail (bad : (J → A) → Prop) [DecidablePred bad] (Z : X → J → A → ℚ)
    (u : ℚ) (hu : 0 < u) (hu' : u ≤ 1/4) (hb : ∀ x j a, |Z x j a| ≤ 2)
    (hz : ∀ x j, ∑ a, Z x j a ≤ 0)
    (fail : ∀ s, bad s → ∃ x, 10*u*Fintype.card J ≤ ∑ j, Z x j (s j)) :
    ((univ.filter bad).card : ℚ) * (1+u^2)^Fintype.card J ≤
      Fintype.card X * (Fintype.card A : ℚ)^Fintype.card J := by
  let W x j a := 1 + u*Z x j a
  have hp (x j a) : 0 ≤ W x j a := (factor_bound u _ hu hu' (hb x j a)).1.le
  have hv (x j) : ∑ a, W x j a ≤ (Fintype.card A : ℚ) := by
    unfold W; rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,← Finset.mul_sum]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hu.le (hz x j))
  let F (s : J → A) x := ∏ j, W x j (s j)
  have hn (s : J → A) x : 0 ≤ F s x := prod_nonneg fun _ _ => hp ..
  rw [← nsmul_eq_mul,← sum_const]
  calc
    _ ≤ ∑ s ∈ univ.filter bad, ∑ x, F s x := by
      apply sum_le_sum
      intro s hs
      obtain ⟨x,hx⟩ := fail _ (mem_filter.mp hs).2
      exact (product_tail u hu hu' _ (fun j => hb x j (s j)) hx).trans
        (single_le_sum (f := F s) (fun _ _ => hn ..) (mem_univ x))
    _ ≤ ∑ s, ∑ x, F s x := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun s _ _ => sum_nonneg fun x _ => hn s x)
    _ ≤ _ := by
      rw [sum_comm,← nsmul_eq_mul,← card_univ,← sum_const]
      apply sum_le_sum
      intro x _
      unfold F
      rw [← Fintype.prod_sum (W x)]
      exact (prod_le_prod₀ (fun i _ => sum_nonneg (fun j _ => hp x i j)) (fun i _ => hv x i)).trans_eq
        (by rw [prod_const,card_univ])
