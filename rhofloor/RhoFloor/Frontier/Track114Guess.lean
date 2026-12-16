module
public import RhoFloor.Frontier.Track114Scan

@[expose] public section
namespace RhoFloor.Track114
open Finset Module Track105
open scoped Classical
noncomputable section

variable {s : ℕ}

def coefficients (E : Fin s → Cube s) (c A l : Cube s) :=
  c + pushRow E (fun i => l i * A i)

theorem unique_coefficients (E : Fin s → Cube s) (c d A α : Cube s)
    (tri : ∀ j i, j ≤ i → E j i = 0) :
    ∃! x : Fin s → Bit × Bit, ∀ i, x i =
      (coefficients E c A (fun j => (x j).1) i,
       coefficients E d (A+α) (fun j => (x j).2) i) := by
  apply reverse_solution
  intro i x y same
  apply Prod.ext <;> simp only [coefficients,Pi.add_apply,pushRow] <;> congr 1 <;>
    apply sum_congr rfl <;> intro j _ <;> rcases le_or_gt j i with le|lt
  all_goals first | simp [tri j i le] | rw [same j lt]

theorem affine_tests (E : Fin s → Cube s) (c l x y z : Cube s) :
    coefficients E c (x+y+z) l =
      coefficients E c x l + coefficients E c y l + coefficients E c z l := by
  funext i
  simp only [coefficients,Pi.add_apply,pushRow,mul_add,sum_add_distrib]
  rw [add_add_add_comm (c i) _ (c i),bit_cancel,zero_add]
  abel

theorem guess_phase (E : Fin s → Cube s) (c A B l z : Cube s)
    (run : ∀ i, z i = A i*(B i + dot (E i) z)) (pass : l = coefficients E c A l) :
    dot c z = ∑ i, l i * A i * B i := by
  let u : Cube s := fun i => l i*A i
  have hk : dot l z = dot c z + dot (pushRow E u) z := by
    conv_lhs => rw [pass]
    simp only [coefficients,dot,Pi.add_apply,add_mul,sum_add_distrib,u]
  have h : dot l z = (∑ i, l i*A i*B i) + dot (pushRow E u) z := by
    rw [transpose_scan,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [run i]
    unfold u
    ring
  exact add_right_cancel (hk.symm.trans h)

theorem guess_count (E : Cube s →ₗ[Bit] Cube s) [Fintype E.range] :
    Fintype.card (E.range × E.range) = 2^(2*finrank Bit E.range) := by
  rw [Fintype.card_prod,Module.card_eq_pow_finrank (K := Bit) (V := E.range),
    two_mul,pow_add]
  simp [Bit,ZMod.card]

def passes (E : Fin s → Cube s) (c d α p A : Cube s) : Prop :=
  ∃ v : Cube s, ∀ i,
    let t := (c+d+pushRow E p) i
    let l := (d+pushRow E v) i
    scanTest (α i) t (p i) (A i) l ∧ v i = propagate (α i) t (p i) (A i) l

theorem skip_free (E : Fin s → Cube s) (c d α p A A' : Cube s)
    (pass : passes E c d α p A)
    (change : ∀ i, A' i = A i ∨ ((c+d+pushRow E p) i = 0 ∧ p i = 0)) :
    passes E c d α p A' := by
  obtain ⟨v,h⟩ := pass
  refine ⟨v,fun i => ?_⟩
  have h' := h i
  rcases change i with eq|⟨eq,hp⟩
  · rw [eq]; exact h'
  simpa [eq,hp,scanTest,propagate] using h'

theorem formal_fiber (E : Fin s → Cube s) (c d α p A : Cube s)
    (pass : passes E c d α p A) (f : ℕ)
    (size : #{x | passes E c d α p x} = 2^f) :
    #{i | (c+d+pushRow E p) i = 0 ∧ p i = 0} ≤ f := by
  let S := univ.filter fun i => (c+d+pushRow E p) i = 0 ∧ p i = 0
  let T := univ.filter fun x => passes E c d α p x
  let extend : (S → Bit) → T := fun y => ⟨fun i => if hi : i ∈ S then y ⟨i,hi⟩ else A i,
    mem_filter.mpr ⟨mem_univ _,skip_free E c d α p A _ pass (fun i => by
      by_cases h : i ∈ S
      · exact Or.inr (mem_filter.mp h).2
      exact Or.inl (dite_eq_right h))⟩⟩
  have inj : Function.Injective extend := by
    intro y z eq
    funext i
    simpa [extend,i.property] using congrArg (fun u : T => u.val i.val) eq
  have h := Fintype.card_le_of_injective extend inj
  simp only [Fintype.card_fun,Fintype.card_coe,show Fintype.card Bit = 2 by simp [Bit,ZMod.card],
    show T.card = 2^f from size] at h
  exact (pow_le_pow_iff_right₀ (by decide : (1:ℕ) < 2)).mp h

theorem skip_example :
    let E : Fin 1 → Cube 1 := 0
    ∀ A : Cube 1, passes E 0 0 0 0 A := by
  intro E A
  exact ⟨0,by simp [scanTest,propagate,E,pushRow]⟩

end
end RhoFloor.Track114
