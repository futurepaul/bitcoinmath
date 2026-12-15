module

public import RhoFloor.Frontier.Track76Finite
public import RhoFloor.Frontier.Track76Gluing
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
namespace RhoFloor.Track76.Rates
open Finset Fintype

/-- Flow conservation tested against vertex potentials, independently
for each commodity. Each edge has unit capacity shared across directions. -/
structure Flow {V E I : Type} [Fintype E] [Fintype I] (G : Ports V I E) (R : ℚ) where
  f : E → I → ℚ
  b : E → I → ℚ
  pos : ∀ e i, 0 ≤ f e i ∧ 0 ≤ b e i
  cap : ∀ e, ∑ i, (f e i + b e i) ≤ 1
  balance : ∀ i (p : V → ℚ), R * (p (G.t i) - p (G.s i)) =
    ∑ e, (f e i - b e i) * (p (G.r e) - p (G.l e))

theorem metric_bound {V E I : Type} [Fintype E] [Fintype I] {G : Ports V I E} {R : ℚ}
    (C : Flow G R) (w : E → ℚ) (p : I → V → ℚ) (hw : ∀ e, 0 ≤ w e)
    (lip : ∀ e i, |p i (G.r e) - p i (G.l e)| ≤ w e) :
    R * ∑ i, (p i (G.t i) - p i (G.s i)) ≤ ∑ e, w e := by
  rw [mul_sum]
  simp_rw [C.balance]
  rw [sum_comm]
  apply sum_le_sum
  intro e _
  calc
    _ ≤ ∑ i, (C.f e i + C.b e i) * w e := by
      apply sum_le_sum
      intro i _
      obtain ⟨hl,hr⟩ := abs_le.mp (lip e i)
      obtain ⟨hf,hb⟩ := C.pos e i
      linarith [mul_le_mul_of_nonneg_left hr hf,mul_le_mul_of_nonneg_left hl hb]
    _ ≤ w e := by
      rw [← sum_mul]
      exact mul_le_of_le_one_left (hw e) (C.cap e)

def ports (E D : List Arc) : Ports ℕ (Fin D.length) (Fin E.length) :=
  ⟨fun i => D[i.val].1,fun i => D[i.val].2,fun e => E[e.val].1,fun e => E[e.val].2⟩

def price (e : Fin Finite.pet.length) : ℚ :=
  ([1,1,2,1,0,1,1,1,1,1,1,1,0,0,1] : List ℚ)[e.val]!

def petPot (i : Fin Finite.three.length) (v : ℕ) : ℚ :=
  (([[2,1,0,1,2,3,1,1,2,2],[1,0,1,2,1,2,0,2,1,1],[1,2,1,2,1,2,2,0,3,1]] :
    List (List ℚ))[i.val]!)[v]!

def petersen := ports Finite.pet Finite.three

theorem petersen_upper {R : ℚ} (C : Flow petersen R) : R ≤ 13/8 := by
  have h := metric_bound C price petPot (by decide +kernel) (by decide +kernel)
  have h1 : (∑ i, (petPot i (petersen.t i) - petPot i (petersen.s i))) = 8 := by decide +kernel
  have h2 : ∑ e, price e = 13 := by decide +kernel
  rw [h1,h2] at h
  linarith

variable {V I E F : Type} [Field F] [Fintype E] [Fintype I] {G : Ports V I E}
  {A : V → Type} [∀ v, AddCommGroup (A v)] [∀ v, Module F (A v)]

theorem nd_rates (C : G.LinearND A F)
    (side : V → Bool) (supply : ∀ e, side (G.l e) ≠ side (G.r e))
    (intra : ∀ i, side (G.s i) = side (G.t i)) (sep : ∀ i, G.s i ≠ G.t i)
    (B M : ℕ) :
    (card I = 4*B → card E = 6*M → 4*B ≤ 3*M) ∧
    (card I = 6*B → card E = 8*M → 3*B ≤ 2*M) ∧
    (card I = 6*B → card E = 9*M → 4*B ≤ 3*M) := by
  have := C.intra_part side supply intra sep
  exact ⟨by omega,by omega,by omega⟩

end RhoFloor.Track76.Rates
