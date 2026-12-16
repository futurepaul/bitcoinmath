module

public import RhoFloor.Frontier.Track99Periods
public import RhoFloor.Frontier.Track99Pinning
public import RhoFloor.Frontier.Track99Fourier

@[expose] public section
open Finset Module
namespace RhoFloor.Track99

variable {M V E : Type} [AddCommGroup M] [Module (ZMod 2) M] [Fintype M]
  [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
  [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]

/-- Distinct light masks cannot collide in a W-coset if all nonzero
directions of W are heavy. Count by translating the light masks by W. -/
theorem light_masks (B : M →ₗ[ZMod 2] (V →ₗ[ZMod 2] E))
    (W : Submodule (ZMod 2) M) (t : ℕ)
    (heavy : ∀ d ∈ W, d ≠ 0 → 2*t ≤ finrank (ZMod 2) (B d).range) :
    #{x | finrank (ZMod 2) (B x).range < t} * 2^finrank (ZMod 2) W ≤ Fintype.card M := by
  classical
  let light := univ.filter (fun x => finrank (ZMod 2) (B x).range < t)
  have inj : Function.Injective (fun p : light × W => (p.1.val + p.2.val : M)) := by
    rintro ⟨⟨x,hx⟩,⟨u,hu⟩⟩ ⟨⟨y,hy⟩,⟨v,hv⟩⟩ eq
    change x+u = y+v at eq
    have same : x - y ∈ W := by
      have e : x-y = v-u := by rw [sub_eq_sub_iff_add_eq_add,add_comm v y]; exact eq
      rw [e]
      exact W.sub_mem hv hu
    have e := low_rank_coset t B W heavy x y same (mem_filter.mp hx).2 (mem_filter.mp hy).2
    subst y
    obtain rfl := add_left_cancel eq
    rfl
  have le := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_prod,Fintype.card_coe,Module.card_eq_pow_finrank (K := ZMod 2) (V := W),
    ZMod.card] at le
  exact le

theorem triple_collision (B : M →ₗ[ZMod 2] (V →ₗ[ZMod 2] E))
    (W : Submodule (ZMod 2) M) (t : ℕ) (dim : t+1 ≤ finrank (ZMod 2) W)
    (bias : 2/(2:ℝ)^t <
      (∑ x, 1 / (2:ℝ)^finrank (ZMod 2) (B x).range) / Fintype.card M) :
    ∃ d ∈ W, d ≠ 0 ∧ finrank (ZMod 2) (B d).range < 2*t := by
  classical
  by_contra! heavy
  have small := light_masks B W t heavy
  let low := univ.filter (fun x => finrank (ZMod 2) (B x).range < t)
  have le : low.card * 2^t ≤ Fintype.card M :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega :
      t ≤ finrank (ZMod 2) W))).trans small
  have f := fourier_split low (fun x => 1 / (2:ℝ)^finrank (ZMod 2) (B x).range)
    _ (1/2^t) (1/2^t) le_rfl
    (by intro; exact div_le_self (by norm_num) (one_le_pow₀ (by norm_num)))
    (by
      intro x hx
      simp only [low,mem_filter,mem_univ,true_and,not_lt] at hx
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hx))
    (by positivity) (by
      rw [div_mul_eq_mul_div, one_mul,le_div_iff₀ (by positivity)]
      exact_mod_cast le)
  rw [← add_div,one_add_one_eq_two] at f
  exact bias.not_ge f

omit [Fintype M] [Module (ZMod 2) M] [AddCommGroup M] in
/-- A Fourier exception requires a nonzero witness from a short list.
There is no charge for the size of the dual after normalization. -/
theorem triple_union {I : Type} [DecidableEq I] [Fintype I] [Nonempty I]
    [DecidableEq M] (low : M → Finset I) (W : Finset M) (a : I → ℝ)
    (h t s d : ℕ) (p : ℝ) (inversion : p ≤ (∑ i, a i) / Fintype.card I)
    (unit : ∀ i, a i ≤ 1) (size : W.card ≤ 2^(t+1))
    (collision : ∀ i, (2 / 2^t)^s < a i → ∃ L ∈ W, i ∈ low L)
    (small : ∀ L ∈ W, ((low L).card : ℝ)*2^d ≤ 2^(2*h*(2*t)) * Fintype.card I) :
    p ≤ 2^(t+1+2*h*(2*t)) / 2^d + (2 / 2^t)^s := by
  apply triple_readout h t s d (W.biUnion low) a p inversion unit
  · intro i hi
    exact le_of_not_gt (fun gt => hi (mem_biUnion.mpr (collision i gt)))
  have count : ((W.biUnion low).card : ℝ) ≤ ∑ L ∈ W, ((low L).card : ℝ) := by
    exact_mod_cast (card_biUnion_le : (W.biUnion low).card ≤ ∑ L ∈ W, (low L).card)
  apply (mul_le_mul_of_nonneg_right count (by positivity : (0:ℝ) ≤ 2^d)).trans
  rw [sum_mul]
  have le := sum_le_card_nsmul _ _ _ small
  rw [nsmul_eq_mul,← mul_assoc] at le
  apply le.trans
  have c : (W.card : ℝ) ≤ 2^(t+1) := by exact_mod_cast size
  gcongr

theorem rank_collision_example :
    let B := (0 : (Fin 3 → ZMod 2) →ₗ[ZMod 2] (ZMod 2 →ₗ[ZMod 2] ZMod 2))
    ∃ d ∈ (⊤ : Submodule (ZMod 2) (Fin 3 → ZMod 2)), d ≠ 0 ∧
      finrank (ZMod 2) (B d).range < 2*2 := by
  intro B
  apply triple_collision B ⊤ 2 (by simp)
  have rank : ∀ x, finrank (ZMod 2) (B x).range = 0 := by
    intro x
    apply Submodule.finrank_eq_zero.mpr
    exact LinearMap.range_eq_bot.mpr rfl
  simp only [rank]
  norm_num [ZMod.card]

end RhoFloor.Track99
