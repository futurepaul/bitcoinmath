module

public import RhoFloor.Frontier.Track93Calibration

@[expose] public section
noncomputable section
namespace RhoFloor.Track93
open Track67 Finset Submodule

variable {n : ℕ}

theorem affine_add {a : Word (Cube n)} (ha : a ∈ Masks n) (x y : Cube n) :
    a (x+y) = a x + a y + a 0 := by
  have p : a ∈ Poly n 1 := by simpa [Poly] using ha
  refine degree_induction (C := fun f => f (x+y) = f x + f y + f 0) p (by simp) ?_ ?_
  · intro f g e h
    simp only [Pi.add_apply,e,h]
    ac_rfl
  intro s hs
  rcases Nat.eq_or_lt_of_le hs with h|h
  · obtain ⟨i,rfl⟩ := card_eq_one.mp h
    simp [coords]
  rw [card_eq_zero.mp (by omega : s.card = 0)]
  simp

theorem short_zero {l : ℕ} (hl : l ≤ 3) (v : Fin 8 → Cube l) :
    ∃ T : Finset (Fin 8), 0 ∉ T ∧ (T.card = 2 ∨ T.card = 3) ∧ ∑ i ∈ T, v i = 0 := by
  let A := (univ : Finset (Fin 8)).erase 0
  have mem (i) : i ∈ A ↔ i ≠ 0 := by simp [A]
  have size : A.card = 7 := by simp [A]
  by_cases inj : Set.InjOn v ↑A
  swap
  · unfold Set.InjOn at inj
    push Not at inj
    obtain ⟨i,hi,j,hj,e,ne⟩ := inj
    refine ⟨{i,j},by simp [Ne.symm ((mem i).mp hi),Ne.symm ((mem j).mp hj)],
      Or.inl (by simp [ne]),by rw [sum_pair ne,e,double]⟩
  obtain ⟨i,hi,vi⟩ : ∃ i ∈ A, v i ≠ 0 := by
    by_contra! h
    have eq := inj (show (1:Fin 8) ∈ A by decide) (show (2:Fin 8) ∈ A by decide)
      ((h 1 (by decide)).trans (h 2 (by decide)).symm)
    contradiction
  let R := A.erase i
  let T := R.image v
  let U := T.image (fun w => v i + w)
  have st : T.card = 6 := by
    rw [show T = R.image v from rfl,card_image_iff.mpr (inj.mono (erase_subset _ _))]
    simp [card_erase_of_mem hi,size]
  have su : U.card = 6 := (card_image_of_injective _ (add_right_injective (v i))).trans st
  have bound := card_le_univ (T ∪ U)
  rw [Fintype.card_fun,Fintype.card_fin,ZMod.card] at bound
  have lt := Nat.pow_le_pow_right (by decide : 0 < 2) hl
  have both := card_inter_add_card_union T U
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (T ∩ U).card by omega)
  obtain ⟨ht,hu⟩ := mem_inter.mp hw
  obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
  obtain ⟨z,hz,e⟩ := mem_image.mp hu
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
  obtain ⟨ji,ja⟩ := mem_erase.mp hj
  obtain ⟨ki,ka⟩ := mem_erase.mp hk
  have jk : j ≠ k := by
    rintro rfl; exact vi (add_right_cancel (e.trans (zero_add _).symm))
  refine ⟨{i,j,k},by simp [Ne.symm ((mem _).mp hi),Ne.symm ((mem _).mp ja),Ne.symm ((mem _).mp ka)],
    Or.inr (by simp [ji.symm,ki.symm,jk]),?_⟩
  rw [sum_insert (by simp [ji.symm,ki.symm]),sum_pair jk,← e,add_assoc (v i) (v k),double,add_zero,double]

theorem word_insert {i : Fin n} {T : Finset (Fin n)} (hi : i ∉ T) :
    word (insert i T) = word {i} + word T := by
  ext j
  by_cases h : j = i <;> simp [word,h,hi]

theorem linear_part {a : Word (Cube n)} (ha : a ∈ Masks n) (T : Finset (Fin n)) :
    ∑ i ∈ T, (a (word {i}) + a 0) = a (word T) + a 0 := by
  induction T using Finset.induction_on with
  | empty => simp [show word (∅ : Finset (Fin n)) = 0 by ext; simp [word]]
  | @insert i T hi ih =>
    rw [sum_insert hi,ih,word_insert hi,affine_add ha,add_add_add_comm,twice,add_zero,
      add_assoc _ (a 0),twice,add_zero]

theorem flat_pair_or_triple {h : Word (Cube 8)} (hc : Cheap (Masks 8) 2 h) (w : Cube 8) :
    ∃ T : Finset (Fin 8), 0 ∉ T ∧ (T.card = 2 ∨ T.card = 3) ∧ h (w + word T) = h w := by
  obtain ⟨U,⟨A,len,affine,mem⟩,eq⟩ := cheap_flat hc w
  let v (i : Fin 8) : Cube A.length := fun j => A.get j (word {i}) + A.get j 0
  obtain ⟨T,ht,st,zero⟩ := short_zero len v
  refine ⟨T,ht,st,eq _ ((mem _).mpr ?_)⟩
  intro a ha
  obtain ⟨j,rfl⟩ := List.get_of_mem ha
  have e := congrFun zero j
  simp only [Finset.sum_apply,v,Pi.zero_apply,linear_part (affine _ ha)] at e
  rw [affine_add (affine _ ha),add_assoc,e,add_zero]

end RhoFloor.Track93
