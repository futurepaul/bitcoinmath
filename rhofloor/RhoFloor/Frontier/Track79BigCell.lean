module

public import RhoFloor.Frontier.Track79Lower

@[expose] public section
namespace RhoFloor.Track79
noncomputable section
open Track58 Track70 Finset

namespace Grass
open Function Compile
variable {J : Type} [LinearOrder J] [Fintype J] {k : ℕ}

def freeSlots (s : Edge J k) := s.valᶜ ×ˢ (univ : Finset (Fin k))
def readSlot (s : Edge J k) (q : J × Fin k) (p : Form J k) :=
  entry p (update (enumeration s) q.2 q.1)

/-- The pivot and its adjacent minors, all set to one, isolate exactly one point. -/
theorem big_cell (s : Edge J k) :
    ∑ p ∈ points J k, p s * ∏ q ∈ freeSlots s, readSlot s q p = 1 := by
  rw [pivot_sum s (fun p => ∏ q ∈ freeSlots s, readSlot s q p)]
  let B : Frame J k := fun j => if j ∈ s.val then standard (enumeration s) j else 1
  have hb : select B (enumeration s) = 1 := by
    rw [← standard_id (enumeration s).injective]
    ext i j
    simp [select,B]
  rw [sum_eq_single_of_mem B (mem_filter.mpr ⟨mem_univ _,hb⟩)]
  · apply prod_eq_one
    intro q hq
    have hn := mem_compl.mp (mem_product.mp hq).1
    rw [readSlot,recover hb]
    simp [B,hn]
  intro A ha hne
  have he := (mem_filter.mp ha).2
  by_contra h
  apply hne
  funext v i
  by_cases hv : v ∈ s.val
  · obtain ⟨j,rfl⟩ := (show v ∈ Set.range (enumeration s) by rw [enum_range]; exact hv)
    exact congrArg (fun C => C j i) (he.trans hb.symm)
  · have h1 : readSlot s (v,i) (plucker A) ≠ 0 :=
      fun hz => h (prod_eq_zero (by simp [freeSlots,hv] : (v,i) ∈ freeSlots s) hz)
    rw [readSlot,recover he] at h1
    simpa [B,hv] using (bit_cases (A v i)).resolve_left h1

theorem grassmannian_lower (hn : k ≤ Fintype.card J) :
    (Fintype.card J).choose k - ((Fintype.card J-k)*k+1) ≤ anfDegree (points J k) := by
  obtain ⟨b,_,hb⟩ := exists_subset_card_eq (s := (univ : Finset J)) (n := k) (by simpa using hn)
  let s : Edge J k := ⟨b,hb⟩
  let L := (freeSlots s).toList.map (readSlot s)
  by_contra! h
  have hl : L.length + [s].length < Fintype.card (Edge J k) - anfDegree (points J k) := by
    simp only [L,List.length_map,length_toList,freeSlots,card_product,card_compl,
      card_univ,s.property,Fintype.card_fin,List.length_singleton,Edge,Fintype.card_finset_len]
    omega
  have hz := vanish_affine (anf_vanish (S := points J k)) L (by
    intro f hf
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hf
    unfold readSlot entry
    split <;> intro y x <;> simp [cube]) [s] hl
  apply one_ne_zero (α := Bit)
  rw [← big_cell s]
  simpa [L,mprod,Function.comp_def,mul_comm] using hz

theorem gr3_lower (hn : 4 ≤ Fintype.card J) {s : ℕ}
    (h : Budget s (lamp (Cone (J := J) (k := 3)))) :
    (Fintype.card J).choose 3 - ((Fintype.card J-3)*3+2) ≤ s := by
  have he : anfDegree (points J 3) ≤ s+1 := degree_budget (I := Edge J 3) (P := Cone) h
  have hl := grassmannian_lower (J := J) (k := 3) (by omega)
  omega

end Grass

end
end RhoFloor.Track79
