module
public import RhoFloor.Frontier.Track108Base

@[expose] public section
namespace RhoFloor.Track108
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

/-- y is the fresh right input. Taking its difference kills all earlier wires.
Taking the x difference next forces the coefficient of the first copy. -/
theorem fresh_span {X : Type} (g h : X → Bit) (vary : ∃ u v, g u+h u ≠ g v+h v) :
    ¬ ∃ (old : X → Bit) (a b c : Bit), ∀ u x y,
      (h u+x)*y = old u+a*x+b*y+c*((g u+x)*y) := by
  rintro ⟨old,a,b,c,e⟩
  have fixed : ∀ u, g u+h u = b := by
    intro u
    have cell : ∀ A B C D E F : Bit,
        B*0 = C+D*0+E*0+F*(A*0) →
        B*1 = C+D*0+E*1+F*(A*1) →
        (B+1)*0 = C+D*1+E*0+F*((A+1)*0) →
        (B+1)*1 = C+D*1+E*1+F*((A+1)*1) → A+B = E := by unfold Bit; decide +kernel
    exact cell (g u) (h u) (old u) a b c (by simpa using e u 0 0)
      (by simpa using e u 0 1) (e u 1 0) (e u 1 1)
  obtain ⟨u,v,hv⟩ := vary
  exact hv ((fixed u).trans (fixed v).symm)

def greedyTrace (u t v : Bit) (x y : ℕ → Bit) : ℕ → Bit :=
  Nat.rec (motive := fun _ => Bit) ((u+t)*v) (fun i prev => (prev+x i)*y i)

theorem greedy_next (u t v : Bit) (x y : ℕ → Bit) (i : ℕ) :
    greedyTrace u t v x y (i+1) = (greedyTrace u t v x y i+x i)*y i := rfl

theorem greedy_obstruction (i : ℕ) (u : Bit) (x : ℕ → Bit) :
    let G := fun v => greedyTrace u 0 v x (fun _ => 1) i
    let H := fun v => greedyTrace u 1 v x (fun _ => 1) i
    (∀ v, G v + H v = v) ∧
    (¬ ∃ (old : Bit → Bit) (a b c : Bit), ∀ v X Y,
      (H v+X)*Y = old v+a*X+b*Y+c*((G v+X)*Y)) ∧
    1+2*i = 2*(i+1)-1 := by
  intro G H
  have e : ∀ v, G v + H v = v := by
    unfold G H
    induction i with
    | zero => intro v; simpa [greedyTrace] using delta_gate u v 1 0
    | succ i ih =>
      intro v
      simp only [greedy_next,mul_one,add_add_add_comm _ (x i),bit_cancel,add_zero]
      exact ih v
  exact ⟨e,fresh_span G H ⟨0,1,by rw [e,e]; exact zero_ne_one⟩,by omega⟩

theorem low_suffix (s r : ℕ) (low : 5*r ≤ s) :
    40*(s-7*s/8 + 4*r) ≤ 37*s + 40 := by omega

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
end RhoFloor.Track108
