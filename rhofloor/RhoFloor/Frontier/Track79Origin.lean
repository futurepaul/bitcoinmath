module

public import RhoFloor.Frontier.Track79Parity

@[expose] public section
namespace RhoFloor.Track79
noncomputable section
open Track58 Track70 Finset

namespace Grass
open Matrix Function
variable {J : Type} [LinearOrder J] {k : ℕ}

def Clear (S : Finset J) (p : Form J k) := ∀ v ∈ S, ∀ t : Edge J k, v ∈ t.val → p t = 0

theorem clear_chart {s : Edge J k} {A : Frame J k} (ha : select A (enumeration s) = 1)
    (S : Finset J) : Clear S (plucker A) ↔ ∀ v ∈ S, A v = 0 := by
  constructor
  · intro h v hv
    funext i
    rw [← recover ha,entry]
    split
    next ht => exact h v hv _ (mem_image.mpr ⟨i,mem_univ _,update_self _ _ _⟩)
    · rfl
  · intro h v hv t ht
    obtain ⟨i,rfl⟩ := (show v ∈ Set.range (enumeration t) by rw [enum_range]; exact ht)
    exact det_eq_zero_of_row_eq_zero i (fun j => congrFun (h _ hv) j)

theorem shear_star (A : Frame J k) {v j : J} (hne : j ≠ v) (t : Edge J k) (ht : v ∈ t.val)
    (x : Word (Fin k)) :
    plucker (update A j (x + A v)) t = plucker (update A j x) t := by
  by_cases hj : j ∈ t.val
  · rw [linear_entry A j t hj]
    obtain ⟨a,rfl⟩ := (show j ∈ Set.range (enumeration t) by rw [enum_range]; exact hj)
    obtain ⟨b,rfl⟩ := (show v ∈ Set.range (enumeration t) by rw [enum_range]; exact ht)
    have hab : a ≠ b := fun e => hne (congrArg _ e)
    rw [show plucker (update A (enumeration t a) (A (enumeration t b))) t = 0 by
      rw [plucker,inside]
      exact det_updateRow_eq_zero (Ne.symm hab),add_zero]
  · simp only [plucker,select_update hj]

variable [Fintype J]

open Classical in
def clearBit (S : Finset J) (p : Form J k) : Bit := if Clear S p then 1 else 0

theorem star_count (B : Edge J k) (S : Finset J) (hS : ∀ i ∈ S, i ∉ B.val)
    (v : J) (hv : v ∉ B.val) (H : Finset (Edge J k)) (hh : ∀ t ∈ H, v ∈ t.val) :
    (∑ p ∈ points J k, clearBit S p * ∏ t ∈ H, (1+p t)) =
      ∑ p ∈ points J k, clearBit S p := by
  classical
  induction H using Finset.induction_on with
  | empty => simp
  | @insert s H hs ih =>
    have hv' := hh s (mem_insert_self _ _)
    have h' (t) (ht : t ∈ H) := hh t (mem_insert_of_mem ht)
    obtain ⟨j,hj,hjs⟩ := not_subset.mp (show ¬B.val ⊆ s.val from fun h =>
      hv (by rw [eq_of_subset_of_card_le h (by rw [s.property,B.property])]; exact hv'))
    have hjv : j ≠ v := fun h => hv (h ▸ hj)
    let F (p : Form J k) := clearBit S p * ∏ t ∈ H, (1+p t)
    have eq : ∑ p ∈ points J k, p s * F p = 0 := by
      apply row_cancel s j hjs
      intro A ha
      obtain ⟨i,hi⟩ := (show v ∈ Set.range (enumeration s) by rw [enum_range]; exact hv')
      have he : A v i = 1 := by
        rw [← hi]; simpa [select,Matrix.one_apply] using congrArg (fun M => M i i) ha
      refine ⟨A v,fun h => one_ne_zero (he.symm.trans (congrFun h i)),fun x => ?_⟩
      unfold F
      congr 1
      · simp only [clearBit,clear_chart ((select_update hjs _).trans ha)]
        have hn (u) (hu : u ∈ S) : u ≠ j := fun e => hS u hu (e.symm ▸ hj)
        congr 1
        apply propext
        constructor <;> intro h u hu <;> simpa [hn u hu] using h u hu
      · apply prod_congr rfl
        intro t ht
        rw [shear_star _ hjv t (h' _ ht)]
    have he (p : Form J k) : clearBit S p * ∏ t ∈ insert s H, (1+p t) = F p + p s * F p := by
      rw [prod_insert hs]; unfold F; ring
    simp only [he,sum_add_distrib,eq,add_zero]
    exact ih h'

theorem origin_parity (hk : 0 < k) (hn : k ≤ Fintype.card J) :
    ∑ _p ∈ points J k, (1:Bit) = 0 := by
  classical
  obtain ⟨b,_,hb⟩ := exists_subset_card_eq (s := (univ : Finset J)) (n := k) (by simpa using hn)
  let B : Edge J k := ⟨b,hb⟩
  have aux (S : Finset J) (hS : ∀ i ∈ S, i ∉ B.val) :
      ∑ p ∈ points J k, clearBit S p = ∑ _p ∈ points J k, (1:Bit) := by
    induction S using Finset.induction_on with
    | empty => simp [clearBit,Clear]
    | @insert v S _ ih =>
      let H := univ.filter fun t : Edge J k => v ∈ t.val
      have hs (i) (hi : i ∈ S) := hS i (mem_insert_of_mem hi)
      rw [← ih hs,← star_count B S hs v (hS v (mem_insert_self _ _)) H
        (fun _ h => (mem_filter.mp h).2)]
      apply sum_congr rfl
      intro p _
      by_cases h : ∀ t : Edge J k, v ∈ t.val → p t = 0
      · have h1 : ∏ t ∈ H, (1+p t) = 1 := prod_eq_one fun t ht => by
          rw [h t (mem_filter.mp ht).2,add_zero]
        have ee : Clear (insert v S) p ↔ Clear S p := by
          unfold Clear
          rw [forall_mem_insert,and_iff_right h]
        simp only [clearBit,h1,mul_one,ee]
      · push Not at h
        obtain ⟨t,ht,hp⟩ := h
        have h1 : ∏ t ∈ H, (1+p t) = 0 := prod_eq_zero (mem_filter.mpr ⟨mem_univ _,ht⟩)
          (by rw [(bit_cases _).resolve_left hp,twice])
        have h2 : ¬ Clear (insert v S) p := fun h => hp (h v (mem_insert_self _ _) t ht)
        simp [clearBit,h1,h2]
  rw [← aux (univ \ B.val) (fun _ h => (mem_sdiff.mp h).2)]
  have he (p : Form J k) : Clear (univ \ B.val) p ↔ p = 0 ∨ p = unitBit B := by
    constructor
    · intro h
      have hz (t : Edge J k) (hne : t ≠ B) : p t = 0 := by
        obtain ⟨v,hv,hb'⟩ := not_subset.mp (show ¬t.val ⊆ B.val from fun h' =>
          hne (Subtype.ext (eq_of_subset_of_card_le h' (by rw [t.property,B.property]))))
        exact h v (mem_sdiff.mpr ⟨mem_univ _,hb'⟩) t hv
      rcases bit_cases (p B) with h'|h'
      · left; funext t; by_cases ht : t = B <;> simp [ht,h',hz]
      · right; funext t; by_cases ht : t = B <;> simp [unitBit,ht,h',hz]
    · rintro (rfl|rfl) v hv t ht
      · rfl
      · exact Pi.single_eq_of_ne (show t ≠ B from fun e => (mem_sdiff.mp hv).2 (e ▸ ht)) _
  have hf : (points J k).filter (Clear (univ \ B.val)) = {0,unitBit B} := by
    ext p
    rw [mem_filter,he,mem_insert,mem_singleton,and_iff_right_iff_imp]
    rintro (rfl|rfl)
    · exact (mem_points _).mpr (origin hk)
    · exact (mem_points _).mpr ⟨_,basis_form B⟩
  have hz : (0 : Form J k) ≠ unitBit B := fun h => by simpa [unitBit] using congrFun h B
  unfold clearBit
  rw [← sum_filter,hf,sum_insert (by simpa using hz),sum_singleton,twice]

end Grass

end
end RhoFloor.Track79
