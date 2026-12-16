module
public import RhoFloor.Frontier.Track106Split

@[expose] public section
noncomputable section
namespace RhoFloor.Track106
open Finset Real

open Track105 Filter
variable {I J : Type} [Fintype I]

theorem independent_input (v : I → J → Bit) (x : I → Bit) (a : J → Bit) (b : Bit) :
    (∑ i : Option I, (i.elim b x) • (i.elim a v)) =
      b • a + ∑ i, x i • v i := by rw [Fintype.sum_option]; rfl

-- This same update inserts a dependent input or folds a discarded basis coordinate.
theorem dependent_update (v : I → J → Bit) (x c : I → Bit) (b : Bit) :
    (∑ i, x i • v i) + b • (∑ i, c i • v i) = ∑ i, (x i+b*c i) • v i := by
  rw [Finset.smul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by rw [add_smul,mul_smul]

theorem emit_row (v : I → Option J → Bit) (x : I → Bit) :
    let y := ∑ i, x i • v i
    y none = ∑ i, x i*v i none ∧
      (fun j => y (some j)) = ∑ i, x i • (fun j => v i (some j)) := by
  dsimp only
  constructor
  · simp
  funext j
  simp

-- The kernel of deleting one output injects into a single bit.
omit [Fintype I] in
theorem delete_row (A : (I → Bit) →ₗ[Bit] (Option J → Bit)) (inj : Function.Injective A)
    (B : (I → Bit) →ₗ[Bit] (J → Bit)) (drop : ∀ x j, B x j = A x (some j)) :
    Module.finrank Bit (LinearMap.ker B) ≤ 1 := by
  let e : LinearMap.ker B →ₗ[Bit] Bit :=
    (LinearMap.proj none).comp (A.comp (LinearMap.ker B).subtype)
  have h : Function.Injective e := by
    intro x y eq
    apply Subtype.ext
    apply inj
    funext j
    cases j with
    | none => exact eq
    | some j =>
      rw [← drop,← drop,LinearMap.mem_ker.mp x.property,LinearMap.mem_ker.mp y.property]
  simpa using LinearMap.finrank_le_finrank_of_injective h

theorem stream_cost (events d : ℕ) (rank work : ℕ → ℕ)
    (width : ∀ i < events, rank i ≤ d)
    (update : ∀ i < events, work i ≤ 3*rank i + 3) :
    ∑ i ∈ range events, work i ≤ 3*events*(d+1) := by
  apply (sum_le_sum (s := range events) (g := fun _ => 3*d+3) fun i h =>
    (update i (mem_range.mp h)).trans (by have := width i (mem_range.mp h); omega)).trans
  simp only [sum_const,card_range,smul_eq_mul]
  exact le_of_eq (by ring)

theorem common_window {A : ℕ → Type} (window : ℕ → ℕ)
    (score : (n : ℕ) → A n → ℕ → ℝ) (J f : ℕ → ℝ)
    (upper : ∀ n a, ∃ t ∈ Icc 1 (window n), score n a t ≤ J n)
    (attain : ∀ n, ∃ a, ∀ t ∈ Icc 1 (window n), J n ≤ score n a t) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, J n < ε*f n) ↔
      ¬∃ ε : ℝ, 0 < ε ∧ ∃ᶠ n in atTop, ∃ a, ∀ t ∈ Icc 1 (window n), ε*f n ≤ score n a t := by
  constructor
  · rintro h ⟨ε,p,e⟩
    obtain ⟨n,⟨a,ha⟩,hn⟩ := (e.and_eventually (h ε p)).exists
    obtain ⟨t,ht,x⟩ := upper n a
    exact (not_le_of_gt hn) ((ha t ht).trans x)
  intro h ε p
  by_contra bad
  refine h ⟨ε,p,?_⟩
  have freq : ∃ᶠ n in atTop, ¬J n < ε*f n := by
    intro h
    exact bad (h.mono fun _ hn => not_not.mp hn)
  exact freq.mono fun n hn => by
    obtain ⟨a,h'⟩ := attain n
    exact ⟨a,fun t ht => (le_of_not_gt hn).trans (h' t ht)⟩

end RhoFloor.Track106
