module

public import RhoFloor.Frontier.Track67Wiring

/-!
# Register synthesis and one-Toffoli changes of affine span

Paper proofs from cave-math/geometry/reverse/ (commit 00150da).
-/

@[expose] public section
noncomputable section
namespace RhoFloor.Track67
open Finset Module Submodule

open Function
variable {I X : Type} [Fintype X] [Nonempty X] {R S T : Space X}
    {a b c : Word X} {t u : ℕ}

theorem realize (s : Finset I) (ho : 1 ≤ R) (hd : dim R ≤ s.card+1) :
    ∃ x : Reg I X, bank x s = R := by
  classical
  suffices ∀ z : Finset I, ∃ x : Reg I X, bank x z ≤ R ∧
      (bank x z = R ∨ dim (bank x z) = z.card+1) by
    obtain ⟨x,hx,he⟩ := this s
    exact ⟨x,he.elim id (fun h => eq_of_le_of_finrank_le hx (hd.trans h.ge))⟩
  intro z
  induction z using Finset.induction_on with
  | empty =>
    have he : bank (0 : Reg I X) ∅ = 1 :=
      le_antisymm (bank_le le_rfl (by simp)) (bank_one ..)
    exact ⟨0,he.le.trans ho,Or.inr (by rw [he,dim_one,card_empty])⟩
  | @insert i z hi ih =>
    obtain ⟨x,hx,he⟩ := ih
    have hs (f : Word X) : bank (update x i f) (insert i z) = plus (bank x z) f := by
      rw [updated_bank _ (mem_insert_self ..),erase_insert hi]
    by_cases eq : bank x z = R
    · refine ⟨update x i 0,?_,Or.inl ?_⟩ <;> rw [hs,eq] <;> simp [plus]
    obtain ⟨f,hf,hn⟩ := IsConcreteLE.exists_of_lt (lt_of_le_of_ne hx eq)
    exact ⟨update x i f,(hs f).le.trans (plus_le hx hf),Or.inr (by
      rw [hs,dim_new hn,he.resolve_left eq,card_insert_of_notMem hi])⟩

omit [Fintype X] [Nonempty X] in
theorem plus_absorb (ha : a ∈ R) : plus R a = R := le_antisymm (plus_le le_rfl ha) le_sup_left

omit [Fintype X] [Nonempty X] in
theorem plus_shift (hc : c ∈ R) (a : Word X) : plus R (a+c) = plus R a := by
  apply le_antisymm (plus_le le_sup_left (add_mem (new_mem R a) (mem_sup_left hc)))
    (plus_le le_sup_left _)
  have he : a+c+c ∈ plus R (a+c) := add_mem (new_mem _ _) (mem_sup_left hc)
  simpa [add_assoc] using he

omit [Fintype X] [Nonempty X] in
theorem prod_independent (ho : 1 ≤ R) (ha : a ∈ R) (hb : b ∈ R) (hn : a*b ∉ R) :
    a ∉ (1 : Space X) ∧ b ∉ plus 1 a := by
  constructor
  · intro h; apply hn
    rcases const_cases h with rfl|rfl <;> simp [hb]
  · intro h; apply hn
    rcases cases_plus h with h|⟨y,hy,rfl⟩
    · rcases const_cases h with rfl|rfl <;> simp [ha]
    rcases const_cases hy with rfl|rfl
    · simpa using ha
    · rw [mul_add,mul_one,idem,double]; exact ho (zero_mem _)

def Move (I : Type) (S T : Space X) (t : ℕ) : Prop :=
  ∀ x y : Reg I X, aff x = S → aff y = T → Reach x y t

omit [Fintype X] [Nonempty X] in
theorem Move.rev (h : Move I S T t) : Move I T S t :=
  fun x y hx hy => (h y x hy hx).rev

variable [Fintype I]

theorem encode_space (ho : 1 ≤ R) (hd : dim R ≤ Fintype.card I+1) :
    ∃ x : Reg I X, aff x = R := by
  obtain ⟨x,hx⟩ := realize (univ : Finset I) ho (by simpa using hd)
  exact ⟨x,(bank_univ x).symm.trans hx⟩

theorem Move.seq (h : Move I S R t) (g : Move I R T u)
    (ho : 1 ≤ R) (hd : dim R ≤ Fintype.card I+1) : Move I S T (t+u) := by
  obtain ⟨w,hw⟩ := encode_space ho hd
  exact fun x y hx hy => (h x w hx hw).seq (g w y hw hy)

omit [Nonempty X] in
theorem Move.same (he : S = T) (t : ℕ) : Move I S T t := by
  classical
  exact fun _ _ hx hy => (rewire (hx.trans (he.trans hy.symm))).mono (Nat.zero_le _)

omit [Fintype X] [Nonempty X] [Fintype I] in
theorem Move.mono (h : Move I S T t) (ht : t ≤ u) : Move I S T u :=
  fun _ _ hx hy => (h _ _ hx hy).mono ht

omit [Fintype I] in
/-- Reserve two control positions inside the nontarget register. -/
theorem controls (s : Finset I) (ho : 1 ≤ R) (hd : dim R ≤ s.card+1)
    (ha : a ∈ R) (hb : b ∈ R) (hn : a*b ∉ R) :
    ∃ (x : Reg I X) (i j : I), i ∈ s ∧ j ∈ s ∧ i ≠ j ∧ x i = a ∧ x j = b ∧ bank x s = R := by
  classical
  obtain ⟨x,hx⟩ := realize s ho hd
  obtain ⟨h₁,h₂⟩ := prod_independent ho ha hb hn
  have he : bank x ∅ ≤ 1 := bank_le le_rfl (by simp)
  obtain ⟨i,hi,_,hp⟩ := pivot (s := s) (f := a) (x := x) (by rw [hx]; exact ha)
    (fun h => h₁ (he h))
  let y := update x i a
  have hy : bank y s = R := (replace hi hp).2.trans hx
  have hya : y i = a := update_self ..
  have ht : bank y {i} ≤ plus 1 a := by
    apply bank_le le_sup_left
    intro j hj
    rw [mem_singleton.mp hj,hya]; exact new_mem _ _
  obtain ⟨j,hj,hji,hq⟩ := pivot (s := s) (f := b) (x := y) (by rw [hy]; exact hb)
    (fun h => h₂ (ht h))
  have hij : i ≠ j := fun he => hji (mem_singleton.mpr he.symm)
  exact ⟨update y j b,i,j,hi,hj,hij,(update_of_ne hij _ _).trans hya,update_self ..,
    (replace hj hq).2.trans hy⟩

theorem simulate_product (ho : 1 ≤ R) (ha : a ∈ R) (hb : b ∈ R)
    (h₁ : dim (plus R c) ≤ Fintype.card I+1)
    (h₂ : dim (plus R (c+a*b)) ≤ Fintype.card I+1) :
    Move I (plus R c) (plus R (c+a*b)) 1 := by
  classical
  by_cases h : a*b ∈ R
  · exact Move.same (plus_shift h _).symm _
  have hd : dim R ≤ Fintype.card I := by
    by_cases hc : c ∈ R
    · have hn : c+a*b ∉ R := by
        intro hz; apply h
        simpa [← add_assoc] using add_mem hc hz
      rw [dim_new hn] at h₂
      omega
    rw [dim_new hc] at h₁
    omega
  have hp : 1 ≤ dim R := dim_one.symm.le.trans (finrank_mono ho)
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  let s := univ.erase i
  obtain ⟨x,j,l,hj,hl,hjl,he,hf,hx⟩ := controls s ho
    (by rw [show s = _ from rfl,card_erase_of_mem (mem_univ i),card_univ]; omega) ha hb h
  let z := update x i c
  have hj' := (mem_erase.mp hj).1
  have hl' := (mem_erase.mp hl).1
  have hz : aff z = plus R c := by
    rw [← bank_univ]; exact (updated_bank x (mem_univ i) c).trans (by rw [← hx])
  have hg := toggle (x := z) (.ccx j l hj' hl' hjl)
  have hout : aff (update z i (z i + z j * z l)) = plus R (c+a*b) := by
    rw [← bank_univ]
    simp only [z,update_self,update_of_ne hj',update_of_ne hl',he,hf,update_idem]
    rw [updated_bank _ (mem_univ i),← hx]
  intro u v hu hv
  exact (rewire (hu.trans hz.symm)).freeThen (hg.thenFree (rewire (hout.trans hv.symm)))

theorem simulate_gate {J : Type} [Fintype J] [DecidableEq J] {x y : Reg J X} {i : J}
    (g : Gate x i c t) (h : ∀ j, j ≠ i → y j = x j) (he : y i = x i+c)
    (hx : dim (aff x) ≤ Fintype.card I+1) (hy : dim (aff y) ≤ Fintype.card I+1) :
    Move I (aff x) (aff y) t := by
  let R := bank x (univ.erase i)
  have hr : 1 ≤ R := bank_one ..
  have mem (j) (hj : j ≠ i) : x j ∈ R := bank_mem x (mem_erase.mpr ⟨hj,mem_univ _⟩)
  have ex : aff x = plus R (x i) := (bank_univ x).symm.trans (bank_erase _ (mem_univ i))
  have ey : aff y = plus R (x i+c) := by
    rw [← bank_univ,bank_erase _ (mem_univ i),he,bank_agree (x := y) (y := x)
      (s := univ.erase i) (fun j hj => h _ (mem_erase.mp hj).1)]
  rw [ex] at hx ⊢
  rw [ey] at hy ⊢
  cases g with
  | neg => exact Move.same (plus_shift (one_le.mp hr) _).symm _
  | cx j hj => exact Move.same (plus_shift (mem j hj) _).symm _
  | ccx j l hj hl _ => exact simulate_product hr (mem j hj) (mem l hl) hx hy

end RhoFloor.Track67
