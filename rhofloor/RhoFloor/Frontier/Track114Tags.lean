module
public import RhoFloor.Frontier.Track114Base

@[expose] public section
namespace RhoFloor.Track114
open Finset Module Track105
open scoped Classical
noncomputable section

def tagWidth (s : ℕ) := 3+Nat.log 2 (4*s+10)

theorem tag_room (s : ℕ) : 2*(tagWidth s+2+3*s) < 2^tagWidth s := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (4*s+10)
  have le := Nat.log_le_self 2 (4*s+10)
  unfold tagWidth
  rw [pow_add]
  rw [pow_succ] at h
  omega

variable {V : Type} [AddCommGroup V] [Module Bit V] [Fintype V]

theorem fresh_plane [DecidableEq V] (D : Finset V) (zero : 0 ∈ D) (room : 2*D.card < Fintype.card V) :
    ∃ u v : V, u ∉ D ∧ v ∉ D ∧ u+v ∉ D ∧ ({u,v,u+v} : Finset V).card = 3 := by
  obtain ⟨u,_,hu⟩ := exists_mem_notMem_of_card_lt_card
    (show D.card < (univ : Finset V).card by rw [card_univ]; omega)
  let S := D.image fun x => x-u
  have le : (D ∪ S).card < (univ : Finset V).card := by
    rw [card_univ]
    have h : S.card ≤ D.card := card_image_le
    have := card_union_le D S
    omega
  obtain ⟨v,_,hv⟩ := exists_mem_notMem_of_card_lt_card le
  have nv : v ∉ D := fun h => hv (mem_union_left _ h)
  have nuv : u+v ∉ D := fun h => hv (mem_union_right _ (mem_image.mpr ⟨_,h,by simp⟩))
  have ne : u ≠ v := by
    rintro rfl
    apply nuv
    rwa [← one_smul Bit u,← add_smul,bit_cancel,zero_smul]
  have uz : u ≠ 0 := fun h => hu (h.symm ▸ zero)
  have vz : v ≠ 0 := fun h => nv (h.symm ▸ zero)
  exact ⟨u,v,hu,nv,nuv,by simp [ne,uz,vz]⟩

theorem separated_tags (s : ℕ) (D : Finset (Cube (tagWidth s))) (zero : 0 ∈ D)
    (start : D.card ≤ tagWidth s+2) :
    ∃ L : List (Finset (Cube (tagWidth s))), L.length = s ∧ L.Pairwise Disjoint ∧
      (∀ p ∈ L, Disjoint D p ∧ p.card = 3 ∧ ∃ u v, p = {u,v,u+v}) ∧
      ∃ w, w ∉ D ∧ ∀ p ∈ L, w ∉ p := by
  suffices ∀ n : ℕ, ∀ A : Finset (Cube (tagWidth s)), 0 ∈ A →
      A.card+3*n ≤ tagWidth s+2+3*s →
      ∃ L : List (Finset (Cube (tagWidth s))), L.length = n ∧ L.Pairwise Disjoint ∧
        (∀ p ∈ L, Disjoint A p ∧ p.card = 3 ∧ ∃ u v, p = {u,v,u+v}) ∧
        ∃ w, w ∉ A ∧ ∀ p ∈ L, w ∉ p from this s D zero (by omega)
  intro n
  induction n with
  | zero =>
    intro A _ bound
    obtain ⟨w,_,h⟩ := exists_mem_notMem_of_card_lt_card
      (show A.card < (univ : Finset (Cube (tagWidth s))).card by
        simp only [Cube,Bit,card_univ,Fintype.card_fun,Fintype.card_fin,ZMod.card]
        have := tag_room s; omega)
    exact ⟨[],rfl,by simp,by simp,w,h,by simp⟩
  | succ n ih =>
    intro A a bound
    obtain ⟨u,v,h,k,r,c⟩ := fresh_plane A a (by
      simp only [Cube,Bit,Fintype.card_fun,Fintype.card_fin,ZMod.card]
      have := tag_room s; omega)
    let p : Finset (Cube (tagWidth s)) := {u,v,u+v}
    have dis : Disjoint A p := by simp [p,h,k,r]
    have sz : p.card = 3 := c
    obtain ⟨L,e,b,t,w,hw,y⟩ := ih (A ∪ p) (mem_union_left _ a)
      (by rw [card_union_of_disjoint dis,sz]; omega)
    rw [mem_union,not_or] at hw
    refine ⟨p::L,by simp [e],List.pairwise_cons.mpr ⟨?_,b⟩,?_,w,hw.1,?_⟩
    · exact fun q hq => (t q hq).1.mono_left subset_union_right
    · intro q hq
      rcases List.mem_cons.mp hq with rfl|hq
      · exact ⟨dis,sz,u,v,rfl⟩
      exact ⟨(t q hq).1.mono_left subset_union_left,(t q hq).2⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl|hq
    · exact hw.2
    exact y q hq

theorem guard_count {X Y : Type} [Fintype X] [Fintype Y] [Zero Y]
    (F : X → Bit) (G : X → Y → Bit) (T : X → X)
    (zero : ∀ x, G x 0 = F x) (off : ∀ x y, y ≠ 0 → G x y = 0) :
    #{p : X × Y | G p.1 p.2 ≠ G (T p.1) p.2} = #{x | F x ≠ F (T x)} := by
  symm
  apply card_bij (fun x _ => (x,0))
  · simp [zero]
  · simp
  rintro ⟨x,y⟩ h
  by_cases e : y = 0
  · subst y
    exact ⟨x,by simpa [zero] using h,rfl⟩
  simp [off _ _ e] at h

end
end RhoFloor.Track114
