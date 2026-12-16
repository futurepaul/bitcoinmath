module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

@[expose] public section
open Finset Module
namespace RhoFloor.Track99

/-- Active operand changes impose exactly one equation on two fresh bits. -/
theorem active_pattern :
    ∀ u v q : ZMod 2, u ≠ 0 ∨ v ≠ 0 →
      (univ.filter (fun p : ZMod 2 × ZMod 2 =>
        (p.1+u)*(p.2+v) + p.1*p.2 = q)).card = 2 := by decide

theorem check_bias :
    ∀ u v : ZMod 2, |∑ a : ZMod 2, ∑ b : ZMod 2,
      (if a*b+u*a+v*b = 0 then (1:ℤ) else -1)| = 2 := by decide

theorem check_product {I : Type} (s : Finset I) (b : I → ℝ)
    (twists : ∀ i ∈ s, |b i| ≤ 1/2) :
    |∏ i ∈ s, b i| ≤ 1/2^s.card := by
  rw [Finset.abs_prod]
  have h := Finset.prod_le_prod₀ (fun i _ => abs_nonneg (b i)) twists
  simpa [div_pow] using h

/-- The process is allowed to depend on the entire earlier prefix.
Inactive trials require only monotonicity of cylinder mass. -/
theorem prefix_bound (p : ℕ → ℝ) (active : ℕ → ℕ) (n : ℕ)
    (initial : p 0 ≤ 1) (zero : active 0 = 0)
    (step : ∀ i < n, (active (i+1) = active i ∧ p (i+1) ≤ p i) ∨
      (active (i+1) = active i + 1 ∧ 2*p (i+1) ≤ p i)) :
    p n ≤ 1/2^(active n) := by
  induction n with
  | zero => simpa [zero]
  | succ n ih =>
    have h := ih (fun i hi => step i (by omega))
    rcases step n (by omega) with ⟨e,s⟩ | ⟨e,s⟩
    · rw [e]; exact s.trans h
    · rw [e,pow_succ,← div_div]; linarith

/-- Bin the k-draw experiment by its next draw. The first contribution
is supported on the previous span. The second uses a fresh uniform image. -/
theorem late_moment (k : ℕ) (θn an : ℕ) (mass dependent fresh : ℕ → ℝ)
    (start : mass 0 ≤ 1)
    (split : ∀ i < k, mass (i+1) ≤ dependent i + fresh i)
    (span : ∀ i < k, dependent i ≤ mass i * (2^k/2^θn))
    (ball : ∀ i < k, fresh i ≤ mass i * (1/2^an)) :
    mass k ≤ ((2:ℝ)^k/2^θn + 1/2^an)^k := by
  let q := (2:ℝ)^k/2^θn + 1/2^an
  have aux : ∀ j ≤ k, mass j ≤ q^j := by
    intro j
    induction j with
    | zero => simpa
    | succ i ih =>
      intro hi
      have h := ih (by omega)
      rw [pow_succ]
      have le : mass i * q ≤ q^i * q := mul_le_mul_of_nonneg_right h (by unfold q; positivity)
      apply le_trans _ le
      unfold q
      rw [mul_add]
      exact (split i hi).trans (add_le_add (span i hi) (ball i hi))
  exact aux k le_rfl

/-- Union over sparse tails for a fixed prefix. The choice function can
see x. No independence between it and the anchor is required. -/
theorem adaptive_completion {X T : Type} [DecidableEq X] [Fintype X]
    (tails : Finset T) (events : T → Finset X) (chooseTail : X → T)
    (eligible : ∀ x, chooseTail x ∈ tails) (m : ℕ)
    (small : ∀ t ∈ tails, (events t).card ≤ m) :
    #{x | x ∈ events (chooseTail x)} ≤ tails.card * m := by
  apply le_trans _ (card_biUnion_le_card_mul tails events m small)
  apply card_le_card
  exact fun x hx => mem_biUnion.mpr ⟨_,eligible x,(mem_filter.mp hx).2⟩

/-- Undifferenced horizontal columns, with one common output row space. -/
theorem horizontal_stack {X Y : Type} [DecidableEq X] [Fintype X] [AddCommMonoid Y] [DecidableEq Y]
    (l r : ℕ) (B : X → Fin l → (Fin r → ZMod 2) → Y)
    (m : ℕ) (fair : ∀ z : Fin l → Fin r → ZMod 2, z ≠ 0 →
      #{x | (∑ i, B x i (z i)) = 0} ≤ m) :
    ∃ bad : Finset X, bad.card ≤ 2^(l*r)*m ∧
      ∀ x ∉ bad, ∀ z : Fin l → Fin r → ZMod 2, (∑ i, B x i (z i)) = 0 → z = 0 := by
  classical
  let relations := (univ : Finset (Fin l → Fin r → ZMod 2)).erase 0
  let fail := fun z : Fin l → Fin r → ZMod 2 => univ.filter (fun x => (∑ i, B x i (z i)) = 0)
  have bound : relations.card ≤ 2^(l*r) := by
    apply (card_le_card (erase_subset _ _)).trans
    simp [ZMod.card,← pow_mul,mul_comm]
  refine ⟨relations.biUnion fail, ?_, ?_⟩
  · apply le_trans _ (Nat.mul_le_mul_right m bound)
    exact card_biUnion_le_card_mul _ _ _ (fun z hz => fair z (mem_erase.mp hz).1)
  intro x hx z h
  by_contra ne
  exact hx (mem_biUnion.mpr ⟨z,mem_erase.mpr ⟨ne,mem_univ _⟩,mem_filter.mpr ⟨mem_univ _,h⟩⟩)

/-- Conditioning on both differences loses at most Tr early dimensions.
The selector costs D₀r more. The target subspace has at most 2^Tr entries. -/
theorem exposure_bound (budget Tr D₀ r available surviving current : ℕ)
    (cost : budget ≤ available + Tr) (avoid : available ≤ surviving + D₀*r)
    (stop : current ≤ Tr) :
    (2:ℝ)^current / 2^surviving ≤ 2^(2*Tr+D₀*r) / 2^budget := by
  rw [div_le_div_iff₀ (by positivity) (by positivity),← pow_add,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- Union over possible sets of failures, without conditioning on future activations. -/
theorem exposure_subsets (n hits rank : ℕ) (bad : Finset (Finset (Fin n)))
    (p : Finset (Fin n) → ℝ) (q : ℝ) (lo : 0 ≤ q) (hi : q ≤ 1)
    (need : ∀ s ∈ bad, hits ≤ s.card + rank)
    (conditional : ∀ s ∈ bad, p s ≤ q^s.card) :
    ∑ s ∈ bad, p s ≤ 2^n * q^(hits-rank) := by
  have c : bad.card ≤ 2^n := by
    have le : bad ⊆ (univ : Finset (Fin n)).powerset :=
      fun _ _ => mem_powerset.mpr (subset_univ _)
    simpa using card_le_card le
  have e := sum_le_card_nsmul bad p (q^(hits-rank)) (fun s hs =>
    (conditional s hs).trans (pow_le_pow_of_le_one lo hi (Nat.sub_le_iff_le_add.mpr (need s hs))))
  rw [nsmul_eq_mul] at e
  apply e.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast c

theorem history_examples :
    (∀ i < 3, 2 * ((1/2:ℝ)^(i+1)) ≤ (1/2:ℝ)^i) ∧
    (∀ i < 2, ((1/2:ℝ)^(i+1)) ≤ (1/2:ℝ)^i*(2^2/2^4) + (1/2:ℝ)^i*(1/2^2)) ∧
    (2:ℝ)^2 / 2^12 ≤ 2^(2*2+1*2) / 2^16 ∧
    (∀ x : Fin 2, (fun y => y) x ∈ (univ : Finset (Fin 2))) := by
  refine ⟨?_,?_,by norm_num,fun _ => mem_univ _⟩
  all_goals intro i _; rw [pow_succ]; exact le_of_eq (by ring)

end RhoFloor.Track99
