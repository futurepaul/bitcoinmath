module
public import RhoFloor.Frontier.Track107Boundaries

@[expose] public section
noncomputable section
namespace RhoFloor.Track107
open Finset Module Track104
open scoped Classical

variable {X K : Type}

def edgeXor (h : X → Bool → K) (z : Bool × K → Bit) (i : X) :=
  z (false,h i false) + z (true,h i true)

def forest (h : X → Bool → K) (E : Finset X) :=
  ∀ S ⊆ E, S.Nonempty → ∃ i ∈ S, ∃ b, ∀ j ∈ S, j ≠ i → h j b ≠ h i b

theorem forest_onto (h : X → Bool → K) (E : Finset X) (free : forest h E)
    (target : X → Bit) : ∃ z, ∀ i ∈ E, edgeXor h z i = target i := by
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    by_cases empty : E = ∅
    · exact ⟨0,by simp [empty]⟩
    obtain ⟨i,hi,b,leaf⟩ := free E Subset.rfl (nonempty_iff_ne_empty.mpr empty)
    obtain ⟨z,hz⟩ := ih (E.erase i) (erase_ssubset hi)
      (fun S sub => free S (sub.trans (erase_subset ..)))
    let adjust := target i - z (!b,h i (!b))
    refine ⟨Function.update z (b,h i b) adjust,fun j hj => ?_⟩
    by_cases eq : j = i
    · subst j; cases b <;> simp [edgeXor,adjust]
    have h₁ := leaf j hj eq
    have h₂ := hz j (mem_erase.mpr ⟨eq,hj⟩)
    cases b <;> simpa [edgeXor,h₁] using h₂

theorem forest_flat [Fintype K] (h : X → Bool → K) (E : Finset X)
    (free : forest h E) (y : X → Bit) :
    2^#E * #{z | edgeXor h z = y} ≤ Fintype.card (Bool × K → Bit) := by
  let read (z : Bool × K → Bit) (i : ↥E) := edgeXor h z i
  have onto : Function.Surjective read := by
    intro a
    obtain ⟨z,hz⟩ := forest_onto h E free (fun i => if hi : i ∈ E then a ⟨i,hi⟩ else 0)
    exact ⟨z,funext fun i => (hz i i.property).trans (by simp [i.property])⟩
  have m := uniform_fiber read (by
    intro a b; funext i; simp [read,edgeXor]; abel) onto (fun i => y i)
  rw [Fintype.card_fun,Fintype.card_coe,show Fintype.card Bit = 2 by simp [Bit]] at m
  apply le_trans _ m.le
  apply Nat.mul_le_mul_left _ (card_le_card _)
  intro z hz
  simp only [mem_filter,mem_univ,true_and] at *
  exact funext fun i => congrFun hz i

def packing (cycles : Finset (Finset X)) (P : Finset (Finset X)) :=
  P ⊆ cycles ∧ (P : Set (Finset X)).PairwiseDisjoint id

theorem delete_cycles (h : X → Bool → K) (E : Finset X) (l : ℕ)
    (cycles : Finset (Finset X))
    (short : ∀ C ∈ cycles, C.Nonempty ∧ #C < l)
    (extract : ∀ S ⊆ E, ¬forest h S → ∃ C ∈ cycles, C ⊆ S)
    (few : ∀ P, packing cycles P → #P < l) :
    ∃ S ⊆ E, forest h S ∧ #E-l^2 ≤ #S := by
  let family := cycles.powerset.filter (packing cycles)
  have e : ∅ ∈ family := by simp [family,packing]
  obtain ⟨P,hP,maximal⟩ := exists_max_image family card ⟨_,e⟩
  obtain ⟨sub,dis⟩ := (mem_filter.mp hP).2
  let cut := P.biUnion id
  have bound : #cut ≤ l^2 := by
    apply card_biUnion_le.trans
    apply (sum_le_card_nsmul P _ l (fun i hi => (short i (sub hi)).2.le)).trans
    rw [smul_eq_mul,sq]
    exact Nat.mul_le_mul_right _ (few P ⟨sub,dis⟩).le
  refine ⟨E \ cut,sdiff_subset,?_,by have : #E ≤ #(E \ cut) + #cut := card_le_card_sdiff_add_card; omega⟩
  by_contra no
  obtain ⟨C,hC,hsub⟩ := extract _ sdiff_subset no
  have apart (D) (hD : D ∈ P) : Disjoint C D := by
    apply disjoint_left.mpr
    intro x hx hd
    exact (mem_sdiff.mp (hsub hx)).2 (mem_biUnion.mpr ⟨D,hD,hd⟩)
  by_cases hc : C ∈ P
  · have empty : C = ∅ := disjoint_self.mp (apart C hc)
    exact (short C hC).1.ne_empty empty
  have sub' := insert_subset hC sub
  have inc : insert C P ∈ family := by
    refine mem_filter.mpr ⟨mem_powerset.mpr sub',sub',?_⟩
    intro a ha b hb ne
    rcases mem_insert.mp ha with h1|h2 <;> rcases mem_insert.mp hb with h3|h4
    · exact (ne (h1.trans h3.symm)).elim
    · rw [h1]; exact apart _ h4
    · rw [h3]; exact (apart _ h2).symm
    exact dis h2 h4 ne
  have := maximal _ inc
  rw [card_insert_of_notMem hc] at this
  omega

theorem xor_example :
    let h (i : Fin 3) (b : Bool) : Fin 2 :=
      if b then (if i = 0 then 0 else 1) else (if i = 2 then 1 else 0)
    ∀ y : Fin 3 → Bit, ∃ z, edgeXor h z = y := by
  intro h y
  refine ⟨fun p => if p.1 then (if p.2 = 0 then y 0 else y 1) else
    (if p.2 = 0 then 0 else y 2-y 1),?_⟩
  funext i
  fin_cases i <;> simp [edgeXor,h]

end RhoFloor.Track107
