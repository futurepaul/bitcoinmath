module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Sym.Card
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Tactic.NormNum.Prime
public import AlgebraicRigidityIPS.Statements.LocalMaps

@[expose] public section

namespace AlgebraicRigidityIPS.LocalMaps

open scoped BigOperators

private local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem f2_add_eq_zero_iff (a b : ZMod 2) : a + b = 0 ↔ a = b := by
  rcases f2_eq_zero_or_one a with rfl | rfl <;>
    rcases f2_eq_zero_or_one b with rfl | rfl <;> decide

@[simp] theorem mem_upperPairs {m : ℕ} (p : Fin m × Fin m) :
    p ∈ upperPairs m ↔ p.1 < p.2 := by
  simp [upperPairs]

/-- **Exact Evaluation Under Pin-Fixing (`QuadPrinter.eval_subst`):**
For every dial vector `x` with `x h = val`, `(G.subst h val).eval x = G.eval x`. -/
theorem QuadPrinter.eval_subst {m N : ℕ} (G : QuadPrinter m N)
    (h : Fin m) (val : ZMod 2) (x : Fin m → ZMod 2) (hx : x h = val) :
    (G.subst h val).eval x = G.eval x := by
  funext i
  unfold QuadPrinter.eval QuadPrinter.subst
  dsimp only
  -- Split the quadratic sum of `G` into pairs touching `h` and pairs disjoint from `h`.
  let Qfree : Finset (Fin m × Fin m) := (upperPairs m).filter fun p => ¬ (p.1 = h ∨ p.2 = h)
  let Qhit : Finset (Fin m × Fin m) := (upperPairs m).filter fun p => p.1 = h ∨ p.2 = h
  have hQ_sub :
      (∑ p ∈ upperPairs m, (if p.1 = h ∨ p.2 = h then (0 : ZMod 2) else G.quad i p.1 p.2) *
          x p.1 * x p.2) =
        ∑ p ∈ Qfree, G.quad i p.1 p.2 * x p.1 * x p.2 := by
    calc (∑ p ∈ upperPairs m, (if p.1 = h ∨ p.2 = h then (0 : ZMod 2) else G.quad i p.1 p.2) *
            x p.1 * x p.2)
        = ∑ p ∈ upperPairs m,
            if ¬ (p.1 = h ∨ p.2 = h) then G.quad i p.1 p.2 * x p.1 * x p.2 else 0 := by
          refine Finset.sum_congr rfl fun p _ => ?_
          split_ifs <;> simp
      _ = ∑ p ∈ Qfree, G.quad i p.1 p.2 * x p.1 * x p.2 := by
          rw [Finset.sum_filter]
  have hQ_split :
      (∑ p ∈ upperPairs m, G.quad i p.1 p.2 * x p.1 * x p.2) =
        (∑ p ∈ Qhit, G.quad i p.1 p.2 * x p.1 * x p.2) +
        (∑ p ∈ Qfree, G.quad i p.1 p.2 * x p.1 * x p.2) := by
    exact (Finset.sum_filter_add_sum_filter_not (upperPairs m)
      (fun p => p.1 = h ∨ p.2 = h) (fun p => G.quad i p.1 p.2 * x p.1 * x p.2)).symm
  -- Biject `Qhit` with `Finset.univ.erase h` via `a ↦ if h < a then (h, a) else (a, h)`.
  have hQhit_eq :
      (∑ p ∈ Qhit, G.quad i p.1 p.2 * x p.1 * x p.2) =
        ∑ a ∈ Finset.univ.erase h,
          (if h < a then G.quad i h a else G.quad i a h) * val * x a := by
    refine Finset.sum_nbij' (fun p => if p.1 = h then p.2 else p.1)
      (fun a => if h < a then (h, a) else (a, h)) ?_ ?_ ?_ ?_ ?_
    · intro ⟨u, v⟩ hp
      simp only [Qhit, Finset.mem_filter, mem_upperPairs] at hp
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      split_ifs with hu
      · subst hu; exact ne_of_gt hp.1
      · rcases hp.2 with h1 | rfl
        · exact (hu h1).elim
        · exact ne_of_lt hp.1
    · intro a ha
      have hne : a ≠ h := (Finset.mem_erase.mp ha).1
      simp only [Qhit, Finset.mem_filter, mem_upperPairs]
      by_cases hlt : h < a
      · simp [hlt]
      · have hgt : a < h := lt_of_le_of_ne (not_lt.mp hlt) hne
        simp [hlt, hgt]
    · intro ⟨u, v⟩ hp
      simp only [Qhit, Finset.mem_filter, mem_upperPairs] at hp
      by_cases hu : u = h
      · subst hu
        simp [hp.1]
      · rcases hp.2 with h1 | rfl
        · exact (hu h1).elim
        · have hnot : ¬ v < u := not_lt.mpr (le_of_lt hp.1)
          simp [hu, hnot]
    · intro a ha
      have hne : a ≠ h := (Finset.mem_erase.mp ha).1
      by_cases hlt : h < a
      · simp [hlt]
      · simp [hlt, hne]
    · intro ⟨u, v⟩ hp
      simp only [Qhit, Finset.mem_filter, mem_upperPairs] at hp
      by_cases hu : u = h
      · subst hu
        simp [hp.1, hx]
      · rcases hp.2 with h1 | rfl
        · exact (hu h1).elim
        · have hnot : ¬ v < u := not_lt.mpr (le_of_lt hp.1)
          simp only [hu, ↓reduceIte, hnot, hx]
          ring
  -- Expand the substituted linear sum over `Finset.univ.erase h`.
  have hLin_sub :
      (∑ a : Fin m, (if a = h then (0 : ZMod 2)
          else G.lin i a + (if h < a then G.quad i h a else G.quad i a h) * val) * x a) =
        (∑ a ∈ Finset.univ.erase h, G.lin i a * x a) +
        (∑ a ∈ Finset.univ.erase h,
          (if h < a then G.quad i h a else G.quad i a h) * val * x a) := by
    rw [← Finset.sum_add_distrib]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ h)]
    simp only [↓reduceIte, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hne : a ≠ h := (Finset.mem_erase.mp ha).1
    simp only [hne, ↓reduceIte, add_mul]
  have hLin_orig :
      (∑ a : Fin m, G.lin i a * x a) =
        G.lin i h * val + ∑ a ∈ Finset.univ.erase h, G.lin i a * x a := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ h), hx]
  rw [hQ_sub, hLin_sub, hQ_split, hQhit_eq, hLin_orig]
  ring

/-- Goldreich `NC⁰_3` printer embedded into `QuadPrinter m N` (evaluating to
`c_i + x_{a_i} + x_{b_i} * x_{c_i}` whenever `b i ≠ c i`). -/
def goldreich3Printer {m N : ℕ} (constBit : Fin N → ZMod 2)
    (a b c : Fin N → Fin m) : QuadPrinter m N where
  constBit := constBit
  lin i u := if u = a i then 1 else 0
  quad i u v := if (u = b i ∧ v = c i) ∨ (u = c i ∧ v = b i) then 1 else 0

/-- Exact evaluation formula for `goldreich3Printer` whenever `b i ≠ c i`. -/
theorem eval_goldreich3Printer {m N : ℕ} (constBit : Fin N → ZMod 2)
    (a b c : Fin N → Fin m) (hne : ∀ i : Fin N, b i ≠ c i)
    (x : Fin m → ZMod 2) (i : Fin N) :
    (goldreich3Printer constBit a b c).eval x i = constBit i + x (a i) + x (b i) * x (c i) := by
  unfold QuadPrinter.eval goldreich3Printer
  dsimp only
  have hlin : (∑ u : Fin m, (if u = a i then (1 : ZMod 2) else 0) * x u) = x (a i) := by
    simp
  have hquad :
      (∑ p ∈ upperPairs m,
          (if (p.1 = b i ∧ p.2 = c i) ∨ (p.1 = c i ∧ p.2 = b i) then (1 : ZMod 2) else 0) *
            x p.1 * x p.2) = x (b i) * x (c i) := by
    by_cases hbc : b i < c i
    · have hmem : (b i, c i) ∈ upperPairs m := (mem_upperPairs _).mpr hbc
      rw [← Finset.add_sum_erase _ _ hmem]
      have hzero :
          (∑ p ∈ (upperPairs m).erase (b i, c i),
            (if (p.1 = b i ∧ p.2 = c i) ∨ (p.1 = c i ∧ p.2 = b i) then (1 : ZMod 2) else 0) *
              x p.1 * x p.2) = 0 := by
        refine Finset.sum_eq_zero fun p hp => ?_
        have hne' : p ≠ (b i, c i) := (Finset.mem_erase.mp hp).1
        have hlt : p.1 < p.2 := (mem_upperPairs p).mp (Finset.mem_of_mem_erase hp)
        have hcond : ¬ ((p.1 = b i ∧ p.2 = c i) ∨ (p.1 = c i ∧ p.2 = b i)) := by
          rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact hne' (Prod.ext h1 h2)
          · rw [h1, h2] at hlt
            exact lt_asymm hbc hlt
        simp [hcond]
      rw [hzero, add_zero]
      simp
    · have hcb : c i < b i := lt_of_le_of_ne (not_lt.mp hbc) (hne i).symm
      have hmem : (c i, b i) ∈ upperPairs m := (mem_upperPairs _).mpr hcb
      rw [← Finset.add_sum_erase _ _ hmem]
      have hzero :
          (∑ p ∈ (upperPairs m).erase (c i, b i),
            (if (p.1 = b i ∧ p.2 = c i) ∨ (p.1 = c i ∧ p.2 = b i) then (1 : ZMod 2) else 0) *
              x p.1 * x p.2) = 0 := by
        refine Finset.sum_eq_zero fun p hp => ?_
        have hne' : p ≠ (c i, b i) := (Finset.mem_erase.mp hp).1
        have hlt : p.1 < p.2 := (mem_upperPairs p).mp (Finset.mem_of_mem_erase hp)
        have hcond : ¬ ((p.1 = b i ∧ p.2 = c i) ∨ (p.1 = c i ∧ p.2 = b i)) := by
          rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · rw [h1, h2] at hlt
            exact lt_asymm hcb hlt
          · exact hne' (Prod.ext h1 h2)
        simp [hcond]
      rw [hzero, add_zero]
      simp [mul_comm]
  rw [hlin, hquad]

/-- Exact evaluation formula for `goldreich4Printer` whenever `b i ≠ c i`. -/
theorem eval_goldreich4Printer {m N : ℕ} (constBit : Fin N → ZMod 2)
    (a₁ a₂ b c : Fin N → Fin m) (hne : ∀ i : Fin N, b i ≠ c i)
    (x : Fin m → ZMod 2) (i : Fin N) :
    (goldreich4Printer constBit a₁ a₂ b c).eval x i =
      constBit i + x (a₁ i) + x (a₂ i) + x (b i) * x (c i) := by
  have hlin :
      (∑ u : Fin m, ((if u = a₁ i then (1 : ZMod 2) else 0) +
          (if u = a₂ i then (1 : ZMod 2) else 0)) * x u) = x (a₁ i) + x (a₂ i) := by
    simp [add_mul, Finset.sum_add_distrib]
  have h3 := eval_goldreich3Printer constBit a₁ b c hne x i
  unfold QuadPrinter.eval goldreich3Printer at h3
  dsimp only at h3
  have hlin3 : (∑ u : Fin m, (if u = a₁ i then (1 : ZMod 2) else 0) * x u) = x (a₁ i) := by
    simp
  rw [hlin3] at h3
  have hquad :
      (∑ p ∈ upperPairs m,
          (if (p.1 = b i ∧ p.2 = c i) ∨ (p.1 = c i ∧ p.2 = b i) then (1 : ZMod 2) else 0) *
            x p.1 * x p.2) = x (b i) * x (c i) := by
    have hsub : constBit i + x (a₁ i) +
        (∑ p ∈ upperPairs m,
          (if (p.1 = b i ∧ p.2 = c i) ∨ (p.1 = c i ∧ p.2 = b i) then (1 : ZMod 2) else 0) *
            x p.1 * x p.2) = constBit i + x (a₁ i) + x (b i) * x (c i) := h3
    exact add_left_cancel hsub
  unfold QuadPrinter.eval goldreich4Printer
  dsimp only
  rw [hlin, hquad]
  ring

/-- Exact linear-combination expansion of `∑ i, v i * G.eval x i` into constant, linear, and
quadratic beam sums. -/
theorem beam_linear_comb_eval {m N : ℕ} (G : QuadPrinter m N)
    (v : Fin N → ZMod 2) (x : Fin m → ZMod 2) :
    (∑ i : Fin N, v i * G.eval x i) =
      (∑ i : Fin N, v i * G.constBit i) +
      (∑ a : Fin m, (∑ i : Fin N, v i * G.lin i a) * x a) +
      (∑ p ∈ upperPairs m, (∑ i : Fin N, v i * G.quad i p.1 p.2) * x p.1 * x p.2) := by
  unfold QuadPrinter.eval
  simp only [mul_add, Finset.sum_add_distrib]
  congr 1
  · congr 1
    calc (∑ i : Fin N, v i * ∑ a : Fin m, G.lin i a * x a)
        = ∑ i : Fin N, ∑ a : Fin m, v i * (G.lin i a * x a) := by
          refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      _ = ∑ a : Fin m, ∑ i : Fin N, (v i * G.lin i a) * x a := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ a : Fin m, (∑ i : Fin N, v i * G.lin i a) * x a := by
          refine Finset.sum_congr rfl fun a _ => (Finset.sum_mul _ _ _).symm
  · calc (∑ i : Fin N, v i * ∑ p ∈ upperPairs m, G.quad i p.1 p.2 * x p.1 * x p.2)
        = ∑ i : Fin N, ∑ p ∈ upperPairs m, v i * (G.quad i p.1 p.2 * x p.1 * x p.2) := by
          refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      _ = ∑ p ∈ upperPairs m, ∑ i : Fin N, (v i * G.quad i p.1 p.2) * (x p.1 * x p.2) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ p ∈ upperPairs m, (∑ i : Fin N, v i * G.quad i p.1 p.2) * x p.1 * x p.2 := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [← Finset.sum_mul, mul_assoc]

end AlgebraicRigidityIPS.LocalMaps
