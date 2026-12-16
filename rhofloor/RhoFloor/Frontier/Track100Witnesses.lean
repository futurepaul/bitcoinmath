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

/-- Check the first sixteen bits separately. At weight at most six, six
positive checks force every other bit to vanish. -/
theorem light_instance :
    let checks := fun i : Fin 16 => ({i.castLE (Nat.le_add_right 16 8)} : Finset (Fin 24))
    let light := ((univ : Finset (Fin 16)).powersetCard 6).card
    let total := Fintype.card (Fin 24 → Bool)
    let tail := Real.exp (-(16*(1/2)^2)/8)
    (∀ i, (checks i).Nonempty) ∧ Pairwise (fun i j => Disjoint (checks i) (checks j)) ∧
    light = 8008 ∧ 1 ≤ light ∧ total = 16777216 ∧
    (light:ℝ)/2^20 ≤ tail ∧
    tail + 2*((light:ℝ)/total) ≤ (1+2*2^20/(total:ℝ))*tail ∧
    (1+2*2^20/(total:ℝ))*tail ≤ Real.exp (-(1/4)) := by
  intro checks light total tail
  have count : light = 8008 := by
    simp only [light,card_powersetCard,card_univ,Fintype.card_fin]
    decide
  have size : total = 16777216 := by norm_num [total,Fintype.card_fun]
  have small : (light:ℝ)/2^20 ≤ tail := by
    rw [count]
    unfold tail
    exact le_trans (by norm_num) (Real.add_one_le_exp _)
  refine ⟨by simp [checks],?_,count,by rw [count]; decide,size,small,?_,?_⟩
  · intro i j ne
    simpa [checks] using ne
  · exact (light_union 16 (1/2) (2^20) 2 total tail light _ (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [size]) le_rfl small le_rfl).1
  · apply stretched_tail (1/4) 16 (1/2) _ (by norm_num)
    exact le_trans (by norm_num [size]) (Real.add_one_le_exp _)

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
