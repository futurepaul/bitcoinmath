module
public import RhoFloor.Frontier.Track105Dual
-- Finite Fourier and readout lemmas adapted from Tracks 99 and 102.
@[expose] public section
open Finset Module
namespace RhoFloor.Track105
variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
theorem bilinear_bias (B : V →ₗ[ZMod 2] Dual (ZMod 2) V) :
    (∑ v, ∑ w, signBit (B v w)) * (2:ℤ)^finrank (ZMod 2) B.range =
      (Fintype.card V : ℤ)^2 := by
  classical
  simp_rw [orthogonal]
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← Fintype.card_subtype]
  have count : Fintype.card V = Fintype.card (LinearMap.ker B) * 2^finrank (ZMod 2) B.range := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := V),
      Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker B), ZMod.card,
      ← pow_add, add_comm, B.finrank_range_add_finrank_ker]
  have e : (Fintype.card V : ℤ) =
      Fintype.card {x // B x = 0} * (2:ℤ)^finrank (ZMod 2) B.range := by
    change _ = (Fintype.card (LinearMap.ker B) : ℤ) * _
    exact_mod_cast count
  rw [sq, mul_right_comm, ← e]

open scoped Classical in
/-- Indicator inversion in a normalization with no extra table length factor. -/
theorem fourier_indicator [Fintype (Dual (ZMod 2) V)] (x y : V) :
    (∑ φ : Dual (ZMod 2) V, signBit (φ x) * signBit (φ y)) =
      if x = y then (Fintype.card (Dual (ZMod 2) V) : ℤ) else 0 := by
  by_cases h : x = y
  · subst y
    have sq : ∀ a : ZMod 2, signBit a * signBit a = 1 := by unfold signBit; decide
    simp [sq]
  have ne : x+y ≠ 0 := by
    intro v
    have yy : y+y = 0 := by
      simpa [add_smul] using congrArg (fun c : ZMod 2 => c • y)
        (show (1 : ZMod 2)+1 = 0 by decide)
    exact h (add_right_cancel (v.trans yy.symm))
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one (ZMod 2) ne
  let L : Dual (ZMod 2) (Dual (ZMod 2) V) := LinearMap.applyₗ (R := ZMod 2) (x+y)
  have hl : L ≠ 0 := by
    intro zero
    have e : L φ = 1 := hφ
    simp [zero] at e
  simp_rw [← sign_sum, ← map_add]
  rw [ite_eq_right h]
  change (∑ φ, signBit (L φ)) = 0
  simpa [hl] using orthogonal L

/-- Counting all factorizations, with repetitions allowed. -/
theorem low_rank_count {M : Type} [DecidableEq M] (h t : ℕ) (low : Finset M)
    (factor : (Fin h → Fin t → ZMod 2) × (Fin t → Fin h → ZMod 2) → M)
    (covers : ∀ m ∈ low, ∃ pair, factor pair = m) :
    low.card ≤ 2^(2*h*t) := by
  have le : low ⊆ univ.image factor := fun m hm => by simpa using covers m hm
  apply (card_le_card le).trans
  apply card_image_le.trans
  simp [ZMod.card, ← pow_mul, ← pow_add, show t*h+h*t = 2*h*t by ring]

/-- Normalized inversion split into exceptional characters and a uniform tail. -/
theorem fourier_split {I : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    (low : Finset I) (a : I → ℝ) (p q e : ℝ)
    (inversion : p ≤ (∑ i, a i) / Fintype.card I)
    (unit : ∀ i, a i ≤ 1) (tail : ∀ i ∉ low, a i ≤ q) (nonneg : 0 ≤ q)
    (small : (low.card : ℝ) ≤ e * Fintype.card I) : p ≤ e + q := by
  apply inversion.trans
  apply (div_le_iff₀ (by positivity : (0:ℝ) < Fintype.card I)).mpr
  have le : (∑ i, a i) ≤ ∑ i, (q + if i ∈ low then 1 else 0) := by
    apply sum_le_sum
    intro i _
    split_ifs with h
    · linarith [unit i]
    · simpa using tail i h
  rw [sum_add_distrib, sum_const, sum_boole, card_univ, nsmul_eq_mul,
    show univ.filter (· ∈ low) = low by ext; simp] at le
  linarith

theorem product_readout {I : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    (h t s d : ℕ) (low : Finset I) (a : I → ℝ) (p : ℝ)
    (inversion : p ≤ (∑ i, a i) / Fintype.card I)
    (unit : ∀ i, a i ≤ 1) (tail : ∀ i ∉ low, a i ≤ 1 / 2^(t*s))
    (fibers : (low.card : ℝ) * 2^d ≤ 2^(2*h*t) * Fintype.card I) :
    p ≤ 2^(2*h*t) / 2^d + 1 / 2^(t*s) := by
  refine fourier_split low a p _ _ inversion unit tail (by positivity) ?_
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ (by positivity)).mpr fibers

theorem triple_readout {I : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    (h t s d : ℕ) (low : Finset I) (a : I → ℝ) (p : ℝ)
    (inversion : p ≤ (∑ i, a i) / Fintype.card I)
    (unit : ∀ i, a i ≤ 1) (tail : ∀ i ∉ low, a i ≤ (2 / 2^t)^s)
    (fibers : (low.card : ℝ) * 2^d ≤ 2^(t+1) * 2^(2*h*(2*t)) * Fintype.card I) :
    p ≤ 2^(t+1+2*h*(2*t)) / 2^d + (2 / 2^t)^s := by
  refine fourier_split low a p _ _ inversion unit tail (by positivity) ?_
  rw [div_mul_eq_mul_div, pow_add _ (t+1)]
  apply (le_div_iff₀ (by positivity)).mpr
  exact fibers

theorem endpoint_selector :
    ∀ x y : ZMod 2, x + y ≠ 0 → x * (1+y) = 1 ∨ y * (1+x) = 1 := by decide

end RhoFloor.Track105
