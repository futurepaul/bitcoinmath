module

-- Adapted from Track 99, with the finite estimates used in Seam 20A.

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

@[expose] public section
open Finset Module
namespace RhoFloor.Track102

def phase (x : ZMod 2) : ℤ := if x = 0 then 1 else -1

theorem phase_add : ∀ x y : ZMod 2, phase (x+y) = phase x * phase y := by
  unfold phase
  decide

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]

open scoped Classical in
theorem linear_character (L : Dual (ZMod 2) V) :
    ∑ v, phase (L v) = if L = 0 then (Fintype.card V : ℤ) else 0 := by
  split_ifs with h
  · simp [h, phase]
  obtain ⟨a,ha⟩ : ∃ a, L a ≠ 0 := by
    by_contra! e
    exact h (LinearMap.ext e)
  have e := Fintype.sum_equiv (Equiv.addRight a)
    (fun v => -phase (L v)) (fun v => phase (L v))
    (by intro v; simp [map_add, phase_add, show phase (L a) = -1 by simp [phase,ha]])
  rw [sum_neg_distrib] at e
  omega

theorem bilinear_bias (B : V →ₗ[ZMod 2] Dual (ZMod 2) V) :
    (∑ v, ∑ w, phase (B v w)) * (2:ℤ)^finrank (ZMod 2) B.range =
      (Fintype.card V : ℤ)^2 := by
  classical
  simp_rw [linear_character]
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
    (∑ φ : Dual (ZMod 2) V, phase (φ x) * phase (φ y)) =
      if x = y then (Fintype.card (Dual (ZMod 2) V) : ℤ) else 0 := by
  by_cases h : x = y
  · subst y
    have sq : ∀ a : ZMod 2, phase a * phase a = 1 := by unfold phase; decide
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
  simp_rw [← phase_add, ← map_add]
  rw [ite_eq_right h]
  change (∑ φ, phase (L φ)) = 0
  simpa [hl] using linear_character L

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

/-- Uniform sampling over a finite pool of gate descriptions. The first two
failure sets cover the seed and growth stages. Each flat can have its own
catalogue of all forbidden tables. No independence between stages is used. -/
theorem all_flats {C A T : Type} [DecidableEq C] [DecidableEq T]
    (pool seed grow : Finset C) (flats : Finset A) (targets : A → Finset T)
    (cost : C → ℕ) (output : C → A → T) (degree : T → ℕ)
    (n J L m : ℕ) (ε : ℝ) (bill : ∀ c ∈ pool, (cost c : ℝ) ≤ (1+ε)*n)
    (complete : ∀ a ∈ flats, ∀ c ∈ pool, degree (output c a) ≤ 2*J → output c a ∈ targets a)
    (size : ∀ a ∈ flats, (targets a).card ≤ L)
    (point : ∀ a ∈ flats, ∀ y ∈ targets a,
      ((pool \ (seed ∪ grow)).filter (fun c => output c a = y)).card ≤ m)
    (slack : seed.card + grow.card + flats.card * (L*m) < pool.card) :
    ∃ c ∈ pool, (cost c : ℝ) ≤ (1+ε)*n ∧ ∀ a ∈ flats, 2*J < degree (output c a) := by
  let bad := fun a y => (pool \ (seed ∪ grow)).filter (fun c => output c a = y)
  let misses := flats.biUnion (fun a => (targets a).biUnion (bad a))
  have small : misses.card ≤ flats.card * (L*m) := by
    apply card_biUnion_le_card_mul
    intro a ha
    exact (card_biUnion_le_card_mul _ (bad a) m (point a ha)).trans
      (Nat.mul_le_mul_right m (size a ha))
  have b := (card_union_le (seed ∪ grow) misses).trans
    (Nat.add_le_add (card_union_le seed grow) small)
  obtain ⟨c,hc,ok⟩ := exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt b slack)
  refine ⟨c,hc,bill c hc,fun a ha => ?_⟩
  by_contra! low
  apply ok
  have outside : c ∉ seed ∪ grow := fun h => ok (mem_union_left _ h)
  exact mem_union_right _ (mem_biUnion.mpr ⟨a,ha,mem_biUnion.mpr
    ⟨_,complete a ha c hc low,mem_filter.mpr ⟨mem_sdiff.mpr ⟨hc,outside⟩,rfl⟩⟩⟩)

theorem fourier_example :
    (1:ℝ)/16 ≤ 2^(2*2*1) / 2^8 + 1 / 2^(1*4) ∧
    (1:ℝ)/16 ≤ 2^(1+1+2*2*(2*1)) / 2^16 + (2 / 2^1)^4 ∧
    (∃ c ∈ ({2,3} : Finset ℕ), (c : ℝ) ≤ (1+1/3)*3 ∧
      ∀ a ∈ ({0,1} : Finset ℕ), 2*1 < c+a) := by
  refine ⟨by norm_num, by norm_num, 3, by simp, by norm_num, ?_⟩
  intro a _
  omega

end RhoFloor.Track102
