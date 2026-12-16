module
public import RhoFloor.Frontier.Track110Cyclic

@[expose] public section
namespace RhoFloor.Track110
open Finset Module Track105
open scoped Classical
noncomputable section

def scanTest (α t p A l : Bit) : Prop :=
  if α = 1 then if t = 1 then p = A+l else p = l else p = t*A

def propagate (α t p A l : Bit) : Bit :=
  if α = 1 then if t = 1 then p*l else p*(A+1) else 0

theorem three_rows : ∀ α t p A l : Bit,
    (scanTest α t p A l ↔ p = t*A+α*l) ∧
    (scanTest α t p A l → propagate α t p A l = if α = 0 then 0 else l*(A+α)) ∧
    (t = 0 → (t*A+α*l = 0 ↔ α = 0 ∨ l = 0)) := by
  unfold scanTest propagate Bit
  decide +kernel

theorem reverse_step : ∀ α β t p A B l u v : Bit,
    (α = 0 → β = 0 ∧ u = 0 ∧ v = 0) → scanTest α t p A l →
    let q := propagate α t p A l
    (t+l)*(A*(B+u)) + l*((A+α)*(B+β+v)) =
      p*B+β*q+(p+q)*u+q*v := by
  unfold scanTest propagate Bit
  decide +kernel

variable {m : ℕ}

def dot (x y : Cube m) := ∑ i, x i*y i

def pushRow (E : Fin m → Cube m) (p : Cube m) : Cube m := fun j => ∑ i, E i j*p i

theorem transpose_scan (E : Fin m → Cube m) (x p : Cube m) :
    dot (pushRow E p) x = ∑ i, p i*dot (E i) x := by
  simp only [dot,pushRow,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro _ _
  apply sum_congr rfl
  intros
  ring

theorem reverse_phase (E : Fin m → Cube m) (c₀ c₁ z₀ z₁ p v t l B β : Cube m)
    (ht : t = c₀+c₁+pushRow E p) (hl : l = c₁+pushRow E v)
    (step : ∀ i, (t i+l i)*z₀ i+l i*z₁ i =
      p i*B i+β i*v i+(p i+v i)*dot (E i) z₀+v i*dot (E i) z₁) :
    dot c₀ z₀ + dot c₁ z₁ = ∑ i, (p i*B i+β i*v i) := by
  have h := sum_congr (s₁ := univ) rfl (fun i _ => step i)
  have cancel : ∀ a b c d e f g : Bit,
      a+b+c+(b+d)+(e+f) = g+(c+d)+f → a+e = g := by unfold Bit; decide +kernel
  apply cancel _ (dot c₁ z₀) (dot (pushRow E p) z₀) (dot (pushRow E v) z₀) _ (dot (pushRow E v) z₁)
  simp only [ht,hl,Pi.add_apply,add_mul,sum_add_distrib,← transpose_scan] at h
  rw [sum_add_distrib]
  exact h


end
end RhoFloor.Track110
