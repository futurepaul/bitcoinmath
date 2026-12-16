module
public import RhoFloor.Frontier.Track114Base

@[expose] public section
namespace RhoFloor.Track114
open Finset Module Track105
open scoped Classical
noncomputable section

theorem delta_gate : ∀ A B α β : Bit,
    A*B+(A+α)*(B+β) = β*A+α*B+α*β := by unfold Bit; decide

theorem active_pin : ∀ A B α β z d : Bit, (α,β) ≠ (0,0) →
    (z = A*B ∧ z+d = (A+α)*(B+β) ↔
      d = β*A+α*B+α*β ∧ z = d*(if α = 1 then A else B)) := by
  unfold Bit
  decide +kernel

theorem inactive_pin : ∀ A B z d : Bit, (z = A*B ∧ z+d = A*B ↔ z = A*B ∧ d = 0) := by
  unfold Bit; decide

/-- A consistent evaluation after substitution is forced to be the true trace.
The encoding may mix both sides, and may depend on a whole class of rows. -/
theorem checked_trace {s : ℕ} {G : Type} (gate : Fin s → Cube s → Bit)
    (tri : ∀ i z w, (∀ j < i, z j = w j) → gate i z = gate i w)
    (read : Cube s → G) (run : G → Cube s)
    (back : ∀ b, read (run b) = b → ∀ i, run b i = gate i (run b))
    (forth : ∀ z, (∀ i, z i = gate i z) → run (read z) = z) :
    ∃! b, read (run b) = b := by
  obtain ⟨z,hz,uniq⟩ := trace_unique gate tri
  refine ⟨read z,congrArg read (forth z hz),fun b hb => ?_⟩
  exact hb.symm.trans (congrArg read (uniq _ (back b hb)))

theorem guessed_characters {G : Type} [AddCommGroup G] [Module Bit G] [Fintype G]
    [Fintype (Dual Bit G)] (check : G → G) (cost : G → ℤ)
    (b : G) (unique : ∀ g, check g = g ↔ g = b) :
    (∑ g, ∑ φ : Dual Bit G, cost g * (signBit (φ (check g))*signBit (φ g))) =
      cost b * Fintype.card (Dual Bit G) := by
  simp_rw [← mul_sum,fourier_indicator,unique]
  simp [mul_ite]

theorem shear : ∀ A B α β : Bit, A*B = (A+B+1)*B ∧ A*B = B*A ∧
    ((α,β) = (0,0) ↔ (α+β,β) = (0,0)) ∧ ((α,β) = (0,0) ↔ (β,α) = (0,0)) := by
  unfold Bit; decide

theorem orient_raw : ∀ α β : Bit, α = 1 ∨ (α = 0 ∧ (β = 1 ∨ β = 0)) := by
  unfold Bit; decide

end
end RhoFloor.Track114
