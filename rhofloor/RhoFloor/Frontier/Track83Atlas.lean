module

public import RhoFloor.Frontier.Track83Families

@[expose] public section
namespace RhoFloor.Track83
open Track73 Finset Matrix
open scoped Matrix
noncomputable section

open Track73.Atlas
variable {ι J : Type}

theorem masks (x : Four) :
    table 0x03fc x = (x 3 ^^ true ^^ ((!x 1) && (!x 2))) ∧
    table 0x01fe x = (x 3 ^^ true ^^ ((!x 0) && (!x 1) && (!x 2))) ∧
    table 0x3cc3 x = (x 1 ^^ x 2 ^^ x 3 ^^ true) ∧
    table 0x6996 x = (x 0 ^^ x 1 ^^ x 2 ^^ x 3) := by
  revert x; decide +kernel

theorem atlas_three {f : Four → Bool} (hf : NPN (table 0x03fc) f) (w : Fin 4 → ι) :
    ShapeAt 3 (fun x => f (x ∘ w)) := by
  obtain ⟨p,z,b,h⟩ := hf
  refine ⟨w (p 3),z 3 ^^ true ^^ b,[(w (p 1),!z 1),(w (p 2),!z 2)],rfl,fun x => ?_⟩
  dsimp only
  rw [h,(masks _).1]
  simp [rewire,Bool.xor_left_comm,Bool.xor_comm]

theorem atlas_four {f : Four → Bool} (hf : NPN (table 0x01fe) f) (w : Fin 4 → ι) :
    ShapeAt 4 (fun x => f (x ∘ w)) := by
  obtain ⟨p,z,b,h⟩ := hf
  refine ⟨w (p 3),z 3 ^^ true ^^ b,[(w (p 0),!z 0),(w (p 1),!z 1),(w (p 2),!z 2)],
    rfl,fun x => ?_⟩
  dsimp only
  rw [h,(masks _).2.1]
  simp [rewire,Bool.xor_left_comm,Bool.xor_comm,Bool.and_assoc]

theorem atlas_union [Fintype ι] [Fintype J] (f : J → Four → Bool) (w : J → Fin 4 → ι)
    (h : ∀ j, UAC (f j) ∨ NPN (table 0x03fc) (f j) ∨ NPN (table 0x01fe) (f j))
    (hn : 17*Fintype.card ι+16 ≤ Fintype.card J) :
    Avoid (fun (x : Cube ι) j => f j (x ∘ w j)) := by
  apply mixed17 _ _ hn
  intro j
  rcases h j with e|e|e
  · exact .inl (pull_flat _ e)
  · exact .inr (.inl (atlas_three e _))
  exact .inr (.inr (atlas_four e _))

theorem parity_uac : UAC (table 0x3cc3) ∧ UAC (table 0x6996) := by
  have h (i : ℕ) (hi : i < block11.length) : block11[i] ∈ rows :=
    List.mem_flatten.mpr ⟨block11,by simp only [List.mem_cons]; tauto,
      List.getElem_mem hi⟩
  exact ⟨cut_sound _ (h 0 (by decide)) (by decide +kernel),
    cut_sound _ (h 1 (by decide)) (by decide +kernel)⟩

theorem atlas_masks [Fintype ι] [Fintype J] (f : J → Four → Bool) (w : J → Fin 4 → ι)
    (h : ∀ i, ∃ t ∈ [0x03fc,0x01fe,0x3cc3,0x6996], NPN (table t) (f i))
    (hn : 17*Fintype.card ι+16 ≤ Fintype.card J) :
    Avoid (fun (x : Cube ι) j => f j (x ∘ w j)) := by
  apply atlas_union _ _ _ hn
  intro i
  obtain ⟨t,ht,he⟩ := h i
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact .inr (.inl he)
  · exact .inr (.inr he)
  · exact .inl (npn_uac he parity_uac.1)
  exact .inl (npn_uac he parity_uac.2)
