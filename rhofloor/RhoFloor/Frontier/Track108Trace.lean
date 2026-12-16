module
public import RhoFloor.Frontier.Track108Pair

@[expose] public section
namespace RhoFloor.Track108
open Finset Module Track105
open scoped Classical
noncomputable section

variable {s : ℕ}

def triangular (g : Fin s → Cube s → Bit) :=
  ∀ i z w, (∀ j < i, z j = w j) → g i z = g i w

/-- The affine restrictions in an active cell and the surviving cyclic
product in an inactive cell. -/
def cell (A B α β z d : Bit) : Prop :=
  if (α,β) = (0,0) then z = A*B ∧ d = 0
  else d = β*A+α*B+α*β ∧ z = d*(if α = 1 then A else B)

theorem cell_exact : ∀ A B α β z d : Bit,
    cell A B α β z d ↔ z = A*B ∧ z+d = (A+α)*(B+β) := by
  intro A B α β z d
  unfold cell
  split
  · rename_i h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    simpa using (inactive_pin A B z d).symm
  exact (active_pin A B α β z d ‹_›).symm

/-- Pointwise identity before summing the raw input. Different final
readouts are allowed. Coordinates z,d need no independent second trace. -/
theorem pair_sum (A B : Fin s → Cube s → Bit) (α β : Fin s → Cube s → Bit)
    (g h : Fin s → Cube s → Bit) (tg : triangular g) (th : triangular h)
    (left : ∀ i z, g i z = A i z * B i z)
    (right : ∀ i z d, h i (z+d) = (A i z+α i d)*(B i z+β i d))
    (F : Cube s → Cube s → ℤ) :
    ∃ u v : Cube s, (∀ i, u i = g i u) ∧ (∀ i, v i = h i v) ∧
      (∑ d, ∑ z, if ∀ i, cell (A i z) (B i z) (α i d) (β i d) (z i) (d i)
        then F z (z+d) else 0) = F u v := by
  obtain ⟨u,hu,uq⟩ := trace_unique g tg
  obtain ⟨v,hv,vq⟩ := trace_unique h th
  refine ⟨u,v,hu,hv,?_⟩
  have eq (z d : Cube s) :
      (∀ i, cell (A i z) (B i z) (α i d) (β i d) (z i) (d i)) ↔ z = u ∧ d = v-u := by
    simp only [cell_exact,← left,← right,forall_and]
    constructor
    · rintro ⟨a,b⟩
      have l := uq z a
      have r := vq (z+d) b
      exact ⟨l,by rw [← l,← r]; abel⟩
    rintro ⟨rfl,rfl⟩
    refine ⟨hu,?_⟩
    change ∀ i, (z+(v-z)) i = h i (z+(v-z))
    rw [add_sub_cancel]
    exact hv
  rw [sum_comm]
  simp_rw [eq,ite_and]
  simp [add_sub_cancel]

/-- Solve every substituted program and derive completeness and uniqueness
of the surviving guess from agreement on the original wires. -/
theorem triangular_substitution {G : Type} (read : Cube s → G)
    (gate : Fin s → Cube s → Bit) (sub : G → Fin s → Cube s → Bit)
    (tri : triangular gate) (order : ∀ g, triangular (sub g))
    (agree : ∀ i z, sub (read z) i z = gate i z) :
    ∃ run : G → Cube s, (∀ g i, run g i = sub g i (run g)) ∧
      (∃! g, read (run g) = g) ∧
      ∀ g, read (run g) = g → ∀ i, run g i = gate i (run g) := by
  have unique (g : G) := trace_unique (sub g) (order g)
  choose run hr using fun g => (unique g).exists
  have back (g : G) (matchGuess : read (run g) = g) (i : Fin s) :
      run g i = gate i (run g) := by rw [← agree,matchGuess,← hr]
  refine ⟨run,hr,checked_trace gate tri read run back ?_,back⟩
  intro z hz
  apply (unique (read z)).unique (hr _)
  intro i
  rw [agree]
  exact hz i

theorem one_raw_form : ∀ A B α β u v : Bit, (α = 0 → u = 0 ∧ v = 0) →
    (α = 1 ∧ (A+α)*(B+β+v) = (A+1)*(B+β+v)) ∨
    (α = 0 ∧ β = 1 ∧ A*(B+u) = B*A ∧ (A+α)*(B+β+v) = (B+1)*A) ∨
    (α = 0 ∧ β = 0 ∧ A*(B+u) = A*B ∧ (A+α)*(B+β+v) = A*B) := by
  unfold Bit
  decide +kernel

end
end RhoFloor.Track108
