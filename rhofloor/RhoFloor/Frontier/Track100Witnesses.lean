module

public import RhoFloor.Frontier.Track100Avoid
public import RhoFloor.Frontier.Track100Transfer
public import RhoFloor.Frontier.Track100Gram
public import RhoFloor.Frontier.Track100Frontier
public import RhoFloor.Frontier.Track100Decoder
public import Mathlib.Tactic

@[expose] public section
noncomputable section
open Module RhoFloor.Track67 Submodule
namespace RhoFloor.Track100

open Finset

theorem avoid_example :
    let E := fun (key : Bool) (row : Fin 2 → Fin 4) => if key then distinctTable 1 row else false
    let V := fun key : Bool => if key then (32 : ℝ) else 4
    let S := fun key : Bool => if key then (28 : ℝ) else 0
    (∀ key, E key = distinctTable 1 → (width 1 : ℝ)*8 ≤ V key) ∧
    (∀ key, V key ≤ 1*(S key+4)) ∧ E true = distinctTable 1 ∧
    S false < 4*8/(8*1) ∧ ∃ row, E false row ≠ distinctTable 1 row := by
  intro E V S
  have hit : distinctTable 1 (Fin.castLE (by decide : 2 ≤ 4)) = true :=
    decide_eq_true (Fin.castLE_injective _)
  have ne : E false ≠ distinctTable 1 := fun h => Bool.false_ne_true
    ((congrFun h _).trans hit)
  refine ⟨?_,?_,rfl,by norm_num [S],_,Bool.false_ne_true ∘ (·.trans hit)⟩
  · intro key; cases key
    · exact fun h => (ne h).elim
    simp [V,width]
    norm_num
  intro key; cases key <;> norm_num [S,V]

theorem cut_instance :
    let src : Fin 1 → Bool → Fin 2 ⊕ Fin 1 := fun (_ : Fin 1) (b : Bool) => Sum.inl (if b then (1 : Fin 2) else 0)
    (∀ i a j, src i a = Sum.inr j → j < i) ∧
    (∑ _i : Fin (2+1), (1:ℕ)) = 2*1+1 ∧
    (∃ G : SimpleGraph (Fin 4), ∃ _ : DecidableRel G.Adj, 2*G.edgeFinset.card ≤ (3+1)*2*(2-1)) := by
  exact ⟨by simp,by simp,⊥,inferInstance,by decide⟩

theorem decoder_instance :
    ∃ family : Bool → Equiv.Perm (Cube 4),
      (∀ y, ¬(y = true ∧ detectsPair (family y) 1 3) → ∃ _x : Unit, false = y) ∧
      (∀ _x : Unit, false ≠ true) ∧ 1+2*4-1-3 ≤ Tclean (family true) := by
  obtain ⟨P,sep,lb⟩ := transfer_example
  exact ⟨fun _ => P,by simp [sep],by simp,lb⟩

theorem short_cost_instance :
    let A := 6597076058115
    let N := 1048576
    let fee := 200*cutoff A N
    preliminary 48+1 ≤ A ∧ 4 ≤ N ∧ N^2 ≤ A ∧ preliminary 48*(preliminary 48+1) ≤ A ∧
    3*N*49 ≤ 4*N*49 ∧ fee+cutoff A N ≤ A ∧ 4*A ≤ 5*A ∧ 7*A ≤ 8*A ∧ N*49 ≤ A ∧
    N*49 ≤ min (preliminary 48*(N/2)-3*N*49)
      (min (cutoff A N*(N/2)-fee) (8*A-4*A)) := by decide

theorem light_instance :
    let tail := Real.exp (-(16*1^2)/8)
    let light := 2*tail
    (0:ℝ) < tail ∧ light/2 ≤ tail ∧ tail ≤ tail + 2*(light/4) ∧
      (1+2*2/4)*tail ≤ Real.exp (-1) := by
  intro tail light
  have p : 0 < tail := Real.exp_pos _
  refine ⟨p,by unfold light; linarith,by unfold light; linarith,?_⟩
  exact stretched_tail 1 16 1 _ (by norm_num) (by linarith [Real.add_one_le_exp 1])

theorem noncube_example :
    ∃ X : GaloisField 2 2, ∀ x : GaloisField 2 2, x^3 ≠ X := by
  classical
  let L := GaloisField 2 2
  let _ : Fintype L := Fintype.ofFinite _
  have size : Fintype.card L = 4 := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card _ _ (by decide)]
    decide
  have sub : ({0,1} : Finset L).card < (univ : Finset L).card := by simp [size]
  obtain ⟨X,_,fresh⟩ := exists_mem_notMem_of_card_lt_card sub
  refine ⟨X,fun x eq => fresh ?_⟩
  rw [← eq]
  by_cases h : x = 0
  · simp [h]
  have e := FiniteField.pow_card_sub_one_eq_one x h
  rw [size] at e
  rw [show x^3 = 1 from e]
  simp

end RhoFloor.Track100
