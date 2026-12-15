module

public import RhoFloor.Frontier.Track88Penalty
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section
noncomputable section
namespace RhoFloor.Track88
open RhoFloor.Track74 Finset

open Filter
open scoped BigOperators

theorem copy_budget (s N : ℕ) :
    (s+s,(s-1)+(s-1)) = (2*s,2*(s-1)) ∧
    (s+s+s+2,s+s+s+1) = (3*s+2,3*s+1) ∧
    (s = 3*N → 2*s = 6*N ∧ 3*s+2 = 9*N+2) := by
  simp only [Prod.mk.injEq]
  omega

theorem copy_rate (c : ℝ) (N : ℕ) :
    2*⌊c*N⌋₊ ≤ ⌊2*c*N⌋₊ ∧ 3*⌊c*N⌋₊+2 ≤ ⌊3*c*N⌋₊+2 := by
  have e (k : ℕ) : k*⌊c*N⌋₊ ≤ ⌊k*c*N⌋₊ := by
    by_cases h : 0 ≤ c*N
    · apply Nat.le_floor
      push_cast
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (Nat.floor_le h) (by positivity)
    rw [Nat.floor_eq_zero.mpr (by linarith : c*N < 1),mul_zero]
    exact Nat.zero_le _
  constructor
  · simpa using e 2
  · exact Nat.add_le_add_right (by simpa using e 3) _

theorem joint_cut {V A B : Type} [AddCommGroup V] [Module F V] [AddCommGroup A] [Module F A]
    [AddCommGroup B] [Module F B] [FiniteDimensional F A] [FiniteDimensional F B]
    (a : V →ₗ[F] A) (b : V →ₗ[F] B) :
    (a.prod b).ker = a.ker ⊓ b.ker ∧
    Module.finrank F (a.prod b).range ≤ Module.finrank F a.range + Module.finrank F b.range := by
  refine ⟨LinearMap.ker_prod ..,?_⟩
  have sub : (a.prod b).range ≤ a.range.prod b.range := by
    rintro _ ⟨x,rfl⟩
    exact ⟨⟨x,rfl⟩,⟨x,rfl⟩⟩
  exact (Submodule.finrank_mono sub).trans_eq (by rw [(a.range.prodEquiv b.range).finrank_eq,Module.finrank_prod])

theorem simulation {P R : Type} [Fintype R] {L : ℕ} (hL : 0 < L) (yes : Prop)
    (u v w z : P → Fin L → R → F)
    (complete : yes → ∃ p, (∀ j r, u p j r * v p j r * w p j r = 0) ∧
      z p = fun j r => u p j r * v p j r)
    (reject : P → R → F)
    (localGap : ∀ p r, reject p r = 1 → ∃ j, u p j r * v p j r * w p j r = 1)
    (no : ¬yes → ∀ p, 1/2 ≤ 𝔼 r, val (reject p r))
    (estimate : P → Fin L → ℝ)
    (accuracy : ∀ p j, |estimate p j -
      𝔼 r, penalty (u p j r) (v p j r) (w p j r) (z p j r)| ≤ 6*(1/(48*L))) :
    yes ↔ ∃ p, ∑ j, estimate p j < 1/4 := by
  have gap (p) := threshold hL (summed_error (estimate p)
    (fun j => 𝔼 r, penalty (u p j r) (v p j r) (w p j r) (z p j r)) (accuracy p))
  constructor
  · intro hy
    obtain ⟨p,hp,hz⟩ := complete hy
    refine ⟨p,(gap p).2.1 ?_⟩
    rw [hz]
    exact perfect _ _ _ hp
  · rintro ⟨p,hp⟩
    by_contra hn
    exact (gap p).2.2 (sound _ _ _ _ _ (localGap p) (no hn p)) hp

/-- The machine realization, including finite exceptions, is a separate input. -/
theorem williams_transfer (H : ℕ → Prop) (Fast : (ℕ → Prop) → Prop) (hierarchy : ¬Fast H)
    (N L : ℕ → ℕ) (Guess : ℕ → Type) (W : (n : ℕ) → Cube n → F)
    (eligible described : ((n : ℕ) → Cube n → F) → Prop) (canonical : eligible W)
    (u v w z : (m : ℕ) → Guess m → Fin (L m) → Cube (N m) → F)
    (reject : (m : ℕ) → Guess m → Cube (N m) → F)
    (pcp : ∀ᶠ m in atTop, 0 < L m ∧
      (∀ p r, reject m p r = 1 → ∃ j, u m p j r * v m p j r * w m p j r = 1) ∧
      (¬H m → ∀ p, 1/2 ≤ 𝔼 r, val (reject m p r)))
    (tags : described W → ∀ᶠ m in atTop, H m → ∃ p,
      (∀ j r, u m p j r * v m p j r * w m p j r = 0) ∧
      z m p = fun j r => u m p j r * v m p j r)
    (estimate : (m : ℕ) → Guess m → Fin (L m) → ℝ)
    (solver : ∀ᶠ m in atTop, ∀ p j, |estimate m p j -
      𝔼 r, penalty (u m p j r) (v m p j r) (w m p j r) (z m p j r)| ≤ 6*(1/(48*L m)))
    (bill : ℕ → ℕ) (clock : ∀ᶠ m in atTop, bill m ≤ 2^(m-Nat.clog 2 m))
    (compile : ∀ A : ℕ → Prop, (∀ᶠ m in atTop, bill m ≤ 2^(m-Nat.clog 2 m)) →
      (∀ᶠ m in atTop, A m ↔ ∃ p, ∑ j, estimate m p j < 1/4) → Fast A) :
    ¬ ∀ f, eligible f → described f := by
  intro h
  apply hierarchy (compile H clock _)
  filter_upwards [pcp,tags (h W canonical),solver] with m hm hc hs
  exact simulation hm.1 _ _ _ _ _ hc _ hm.2.1 hm.2.2 _ hs

end RhoFloor.Track88
