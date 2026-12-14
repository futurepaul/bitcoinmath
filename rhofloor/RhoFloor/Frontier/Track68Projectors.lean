module

public import RhoFloor.Frontier.Track68Fourier

/-! Explicit orthogonal idempotents in the split cyclic group algebra. -/
@[expose] public section
noncomputable section
namespace RhoFloor.Track68

variable {m n : ℕ} [NeZero m] (ρ : Action (Cyc m) n)
  {E : Type} [Field E] (φ : Bit →+* E) (χ : AddChar (ZMod m) E)

def projectChar (a : ZMod m) (u : Input n → E) (x : Input n) :=
  ∑ g, χ (a*g) * u (turn ρ g x)

theorem eigencolumn (a h : ZMod m) (u : Input n → E) (x : Input n) :
    projectChar ρ χ a u (turn ρ h x) = χ (a*(-h)) * projectChar ρ χ a u x := by
  unfold projectChar
  rw [Finset.mul_sum]
  apply Fintype.sum_equiv (Equiv.addRight h)
  intro g
  change χ (a*g) * u (turn ρ g (turn ρ h x)) =
    χ (a*(-h)) * (χ (a*(g+h)) * u (turn ρ (g+h) x))
  rw [← turn_add, ← mul_assoc, ← AddChar.map_add_eq_mul, show a*(-h)+a*(g+h) = a*g by ring]

include φ in
theorem projectors (hm : Odd m) (hc : χ.IsPrimitive) (a b : ZMod m) (u : Input n → E) :
    projectChar ρ χ a (projectChar ρ χ b u) =
      if a = b then projectChar ρ χ b u else 0 := by
  have hn : (m : E) = 1 := by simpa using congrArg φ (odd_cast hm)
  funext x
  rw [projectChar]
  simp_rw [eigencolumn, ← mul_assoc, ← AddChar.map_add_eq_mul,
    show ∀ h : ZMod m, a*h + b*(-h) = h*(a-b) by intro; ring]
  rw [← Finset.sum_mul, AddChar.sum_mulShift _ hc]
  by_cases h : a = b <;> simp [h,sub_eq_zero,ZMod.card,hn]

theorem projected_stack (P : Kernel n) (a : ZMod m) (j : Col n) :
    (block ρ φ χ P a).col j = projectChar ρ χ a (φ ∘ (stack P).col j) := rfl

theorem coupled_attained (hm : Odd m) {f : Input n → Bit} (hf : Preserves ρ f) :
    ∃ P ∈ MKW f, Invariant ρ P ∧ peak ρ φ χ P = coupled ρ φ χ f := by
  obtain ⟨P,hp,hi⟩ := odd_fixed ρ (by simpa [Cyc, ZMod.card]) hf
  exact Nat.sInf_mem (s := {r | ∃ Q ∈ MKW f, Invariant ρ Q ∧ peak ρ φ χ Q = r})
    ⟨_,P,hp,hi,rfl⟩

end RhoFloor.Track68
