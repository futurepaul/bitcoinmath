module
public import RhoFloor.Frontier.Track108Reverse

@[expose] public section
namespace RhoFloor.Track108
open Finset Module Track105
open scoped Classical
noncomputable section

variable {m : ℕ}

theorem reverse_solution (step : Fin m → (Fin m → Bit × Bit) → Bit × Bit)
    (later : ∀ i x y, (∀ j, i < j → x j = y j) → step i x = step i y) :
    ∃! x : Fin m → Bit × Bit, ∀ i, x i = step i x := by
  let wf : WellFounded (fun i j : Fin m => j < i) := wellFounded_gt
  let F := fun (i : Fin m) (f : (j : Fin m) → i < j → Bit × Bit) =>
    step i fun j => if h : i < j then f j h else (0,0)
  let x := wf.fix (C := fun _ => Bit × Bit) F
  have e (i : Fin m) : x i = step i x := by
    unfold x
    rw [WellFounded.fix_eq wf F i]
    apply later
    intro j hj
    simp [hj]
  refine ⟨x,e,?_⟩
  intro y hy
  funext i
  induction i using WellFoundedGT.induction with
  | ind i ih => exact (hy i).trans ((later i y x ih).trans (e i).symm)

def reverseRule (E : Fin m → Cube m) (c₀ c₁ A α : Cube m)
    (i : Fin m) (x : Fin m → Bit × Bit) : Bit × Bit :=
  let t := c₀ i + c₁ i + pushRow E (fun j => (x j).1) i
  let l := c₁ i + pushRow E (fun j => (x j).2) i
  let p := t*A i+α i*l
  (p,propagate (α i) t p (A i) l)

theorem reverse_masks (E : Fin m → Cube m) (c₀ c₁ A α : Cube m)
    (tri : ∀ j i, j ≤ i → E j i = 0) :
    ∃! x : Fin m → Bit × Bit, ∀ i,
      let t := c₀ i+c₁ i+pushRow E (fun j => (x j).1) i
      let l := c₁ i+pushRow E (fun j => (x j).2) i
      scanTest (α i) t (x i).1 (A i) l ∧ (x i).2 = propagate (α i) t (x i).1 (A i) l := by
  have dep : ∀ i x y, (∀ j, i < j → x j = y j) →
      reverseRule E c₀ c₁ A α i x = reverseRule E c₀ c₁ A α i y := by
    intro i x y h
    have same (f : Bit × Bit → Bit) :
        pushRow E (fun j => f (x j)) i = pushRow E (fun j => f (y j)) i := by
      apply sum_congr rfl
      intro j _
      rcases le_or_gt j i with le|gt
      · rw [tri j i le,zero_mul,zero_mul]
      simp only [h j gt]
    unfold reverseRule
    rw [same Prod.fst,same Prod.snd]
  convert reverse_solution _ dep using 1
  ext x
  apply forall_congr'
  intro i
  simp only [reverseRule,Prod.ext_iff,(three_rows _ _ _ _ _).1]
  exact and_congr_right fun e => by rw [e]

end
end RhoFloor.Track108
