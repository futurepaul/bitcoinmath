module

public import RhoFloor.Frontier.Track88Degree
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section
noncomputable section
namespace RhoFloor.Track88
open RhoFloor.Track74 Finset

open Module Submodule
variable {n d : ℕ}

def weight (x : Cube n) := (univ.filter fun i => x i ≠ 0).card

def low (n d : ℕ) : Submodule F (Cube n → F) where
  carrier := {f | Deg d f}
  zero_mem' := Deg.const 0 _
  add_mem' := fun {_ _} a b => Deg.add a b
  smul_mem' := by
    intro c f h
    rcases bit c with rfl|rfl
    · rw [zero_smul]; exact Deg.const 0 _
    · rw [one_smul]; exact h

def maj (x : Cube n) : F := if 2*weight x < n then 0 else 1

theorem ball_injective {f : Cube n → F} (h : Deg d f)
    (hz : ∀ x, weight x ≤ d → f x = 0) : f = 0 := by
  have h0 : f 0 = 0 := hz _ (by simp [weight])
  induction d generalizing f with
  | zero => exact funext fun x => (h x 0).trans h0
  | succ d ih =>
    have he (i : Fin n) (b : F) : diff f (Pi.single i b) = 0 := by
      have hs (x : Cube n) : weight (x+Pi.single i b) ≤ weight x+1 := by
        refine (card_le_card ?_).trans (card_insert_le i (univ.filter fun j => x j ≠ 0))
        intro j hj
        by_cases hj' : j = i
        · simp [hj']
        · exact mem_insert_of_mem (by simpa [Pi.single_eq_of_ne hj'] using hj)
      have e (x : Cube n) (hx : weight x ≤ d) : diff f (Pi.single i b) x = 0 := by
        rw [diff,hz _ ((hs x).trans (by omega)),hz x (by omega),zero_add]
      apply ih (h _) e
      exact e _ (by simp [weight])
    funext x
    have e (s : Finset (Fin n)) : f (∑ i ∈ s, Pi.single i (x i)) = 0 := by
      induction s using Finset.induction_on with
      | empty => simpa
      | @insert i s hi hs =>
        have k := congrFun (he i (x i)) (∑ j ∈ s, Pi.single j (x j))
        rw [sum_insert hi,add_comm]
        simpa [diff,hs] using k
    simpa [univ_sum_single] using e univ

def timesTable (V : Submodule F (Cube n → F)) (f : Cube n → F) :=
  (LinearMap.mulLeft F f).domRestrict V

def augmented (V : Submodule F (Cube n → F)) (f : Cube n → F) :=
  V ⊔ LinearMap.range (timesTable V f)

theorem majority_rank (hd : 2*d < n) :
    finrank F (augmented (low n d) maj) = 2*finrank F (low n d) := by
  have hin : Function.Injective (timesTable (low n d) maj) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    have he := ball_injective (Deg.shift (show Deg d (v : Cube n → F) from v.property) 1)
    have eq : (fun x => v.val (x+1)) = 0 := by
      apply he
      intro x hx
      have h : weight x + weight (x+1) = n := by
        have e : (univ.filter fun i => (x+1) i ≠ 0) = univ.filter fun i => ¬x i ≠ 0 := by
          ext i
          rcases bit (x i) with b|b <;> simp [b]
        unfold weight
        rw [e,card_filter_add_card_filter_not,card_univ,Fintype.card_fin]
      have e : maj (x+1) = 1 := ite_eq_right (by omega)
      have k : maj (x+1)*v.val (x+1) = 0 := congrFun hv (x+1)
      simpa [e] using k
    apply Subtype.ext
    funext x
    have a : x-1+1 = x := sub_add_cancel ..
    simpa [a] using congrFun eq (x-1)
  have hdis : Disjoint (low n d) (LinearMap.range (timesTable (low n d) maj)) := by
    rw [Submodule.disjoint_def]
    rintro f hf ⟨v,rfl⟩
    refine ball_injective (d := d) hf fun x hx => ?_
    change maj x * v.val x = 0
    rw [maj,ite_eq_left (by omega),zero_mul]
  have e := finrank_sup_add_finrank_inf_eq (low n d) (LinearMap.range (timesTable (low n d) maj))
  rw [hdis.eq_bot,finrank_bot,add_zero,LinearMap.finrank_range_of_inj hin,← two_mul] at e
  exact e

theorem rank_density (hd : 2*d < n) :
    let V := low n d
    let good := fun f => 3*finrank F V ≤ 2*finrank F (augmented V f)
    Fintype.card (Cube n → F) ≤ 2*(univ.filter good).card := by
  intro V good
  have pair (f : Cube n → F) : good f ∨ good (f+maj) := by
    let A := augmented V f
    let B := augmented V (f+maj)
    have hi : V ≤ A ⊓ B := le_inf le_sup_left le_sup_left
    have hs : augmented V maj ≤ A ⊔ B := by
      refine sup_le (le_trans le_sup_left le_sup_left) ?_
      rintro _ ⟨v,rfl⟩
      refine mem_sup.mpr ⟨timesTable V f v,Submodule.mem_sup_right (show timesTable V f v ∈
        LinearMap.range (timesTable V f) from ⟨v,rfl⟩),timesTable V (f+maj) v,
        Submodule.mem_sup_right (show timesTable V (f+maj) v ∈ LinearMap.range (timesTable V (f+maj))
          from ⟨v,rfl⟩),?_⟩
      funext x
      change f x * v.val x + (f x + maj x)*v.val x = maj x * v.val x
      rw [add_mul,← add_assoc,twice,zero_add]
    have k := finrank_mono hs
    rw [show finrank F (augmented V maj) = _ from majority_rank hd] at k
    change 3*finrank F V ≤ 2*finrank F A ∨ 3*finrank F V ≤ 2*finrank F B
    have e := finrank_sup_add_finrank_inf_eq A B
    have l := finrank_mono hi
    change 2*finrank F V ≤ _ at k
    omega
  let g := fun f => if good f then (1:ℕ) else 0
  have h := sum_le_sum (s := univ) fun f _ => show 1 ≤ g f + g (f+maj) by
    rcases pair f with h|h <;> simp [g,h]
  have eq : ∑ f, g (f+maj) = ∑ f, g f := Equiv.sum_comp (Equiv.addRight maj) g
  rw [sum_add_distrib,eq] at h
  simpa [g,two_mul] using h

end RhoFloor.Track88
