module
public import RhoFloor.Frontier.Track114

@[expose] public section
namespace RhoFloor.Track115
open Finset Module Track105 Track114
open scoped Classical
noncomputable section

variable {m : ℕ}

def sendP (A α : Cube m) (x : Fin m → Bit × Bit) : Cube m :=
  fun i => (x i).1*A i+α i*(x i).2

def sendV (A α : Cube m) (x : Fin m → Bit × Bit) : Cube m :=
  fun i => (x i).2*(A i+α i)

def joint (E : Fin m → Cube m) (c d A α : Cube m) (x : Fin m → Bit × Bit) :=
  ∀ i, x i = ((c+d+pushRow E (sendP A α x)) i,(d+pushRow E (sendV A α x)) i)

theorem reverse_unique (E : Fin m → Cube m) (c d A α : Cube m)
    (tri : ∀ j i, j ≤ i → E j i = 0) : ∃! x, joint E c d A α x := by
  unfold joint
  apply reverse_solution
  intro i x y same
  apply Prod.ext <;> simp only [Pi.add_apply,pushRow,sendP,sendV] <;> congr 1 <;>
    apply sum_congr rfl <;> intro j _ <;> rcases le_or_gt j i with le|lt
  all_goals first | simp [tri j i le] | rw [same j lt]

theorem live_only (E : Fin m → Cube m) (u v : Cube m)
    (liveRows : ∀ i, E i ≠ 0 → u i = v i) : pushRow E u = pushRow E v := by
  funext j
  apply sum_congr rfl
  intro i _
  by_cases h : E i = 0
  · simp [h]
  rw [liveRows _ h]

theorem projected_unique (E : Fin m → Cube m) (c d A α : Cube m)
    (tri : ∀ j i, j ≤ i → E j i = 0) :
    ∃! g : Cube m × ({i // E i ≠ 0} → Bit),
      ∃ x, joint E c d A α x ∧ g = (fun i => (x i).1,fun i => (x i.val).2) := by
  obtain ⟨x,p,e⟩ := reverse_unique E c d A α tri
  refine ⟨_,⟨x,p,rfl⟩,?_⟩
  rintro _ ⟨y,q,rfl⟩
  rw [e y q]

theorem omitted_recovery (E : Fin m → Cube m) (c d A α : Cube m)
    (x y : Fin m → Bit × Bit) (liveRows : ∀ i, E i ≠ 0 → x i = y i)
    (t : ∀ i, (x i).1 = (c+d+pushRow E (sendP A α y)) i)
    (l : ∀ i, (x i).2 = (d+pushRow E (sendV A α y)) i) : joint E c d A α x := by
  have a := live_only E (sendP A α x) (sendP A α y)
    (fun i h => by simp only [sendP,liveRows i h])
  have b := live_only E (sendV A α x) (sendV A α y)
    (fun i h => by simp only [sendV,liveRows i h])
  intro i
  rw [a,b]
  exact Prod.ext (t i) (l i)

theorem row_identity : ∀ t l A B α β u v : Bit,
    let p := t*A+α*l
    let q := l*(A+α)
    ((t+l)*(A*(B+u))+l*((A+α)*(B+β+v)) = p*B+β*q+(p+q)*u+q*v) ∧
    (α = 1 → q = p*(A+1)) := by
  intro t l A B α β u v
  dsimp
  constructor
  · linear_combination (bit_cancel (l*A*B)) - (bit_cancel (α*l*u))
  intro h
  subst α
  clear B β u v
  revert t l A
  unfold Bit
  decide +kernel

theorem mask_phase (E : Fin m → Cube m) (c d A B α β u v : Cube m)
    (x : Fin m → Bit × Bit) (hx : joint E c d A α x)
    (left : ∀ i, u i = A i*(B i+dot (E i) u))
    (right : ∀ i, v i = (A i+α i)*(B i+β i+dot (E i) v)) :
    dot c u+dot d v = ∑ i, (sendP A α x i*B i+β i*sendV A α x i) := by
  apply reverse_phase E c d u v _ _ (fun i => (x i).1) (fun i => (x i).2)
  · exact funext fun i => congrArg Prod.fst (hx i)
  · exact funext fun i => congrArg Prod.snd (hx i)
  intro i
  rw [left,right]
  exact (row_identity ..).1

theorem insert_tests {G : Type} [AddCommGroup G] [Module Bit G]
    [Fintype G] [Fintype (Dual Bit G)] (r y s w : G) (c : ℤ) :
    (∑ a : Dual Bit G, ∑ h : Dual Bit G, c*(signBit (a r)*signBit (a y))*
      (signBit (h s)*signBit (h w))) =
      if r = y ∧ s = w then c*(Fintype.card (Dual Bit G):ℤ)^2 else 0 := by
  simp_rw [← mul_sum,fourier_indicator]
  rw [← sum_mul,← mul_sum,fourier_indicator]
  split_ifs <;> first | tauto | ring

end
end RhoFloor.Track115
