module
public import RhoFloor.Frontier.Track92Characteristic

@[expose] public section
noncomputable section
namespace RhoFloor.Track92
open Module LinearMap Submodule
variable {K : Type} [Field K] {B M : ℕ}

theorem word_price (f : Word K B →ₗ[K] Row K M) : finrank K f.range ≤ B := by
  simpa only [Word,finrank_pi,Fintype.card_fin] using f.finrank_range_le

def ordinary (K : Type) [Field K] (size : B ≤ M) : BoardCode K B M where
  U := (ax K B + bx K B).range
  V := (ax K B + cx K B).range
  W := (bx K B + cx K B).range
  S := (ax K B + bx K B + cx K B).range
  gateway := size
  sizeU := (word_price _).trans size
  sizeV := (word_price _).trans size
  sizeW := (word_price _).trans size
  sizeS := (word_price _).trans size
  parentU := range_add_le _ _
  parentV := range_add_le _ _
  getA := by
    rintro _ ⟨x,rfl⟩
    exact mem_sup.mpr ⟨_,⟨x,rfl⟩,_,⟨-x,rfl⟩,by simp; abel⟩
  getB := by
    rintro _ ⟨x,rfl⟩
    exact mem_sup.mpr ⟨_,⟨x,rfl⟩,_,⟨-x,rfl⟩,by simp; abel⟩
  getC := by
    rintro _ ⟨x,rfl⟩
    exact mem_sup.mpr ⟨_,⟨x,rfl⟩,_,⟨-x,rfl⟩,by simp; abel⟩

def binaryF (size : B ≤ M) : Fano (ZMod 2) B M where
  toBoardCode := ordinary _ size
  parentW := by
    rintro _ ⟨x,rfl⟩
    refine mem_sup.mpr ⟨_,⟨x,rfl⟩,_,⟨x,rfl⟩,?_⟩
    have e : ax (ZMod 2) B x + ax (ZMod 2) B x = 0 := by
      ext <;> simp [CharTwo.add_self_eq_zero]
    simp only [LinearMap.add_apply]
    rw [add_add_add_comm,e,zero_add]
  sideW := by
    rintro _ ⟨x,rfl⟩
    exact mem_sup.mpr ⟨_,⟨x,rfl⟩,_,⟨-x,rfl⟩,by simp⟩
  sideU := by
    rintro _ ⟨x,rfl⟩
    exact mem_sup.mpr ⟨_,⟨x,rfl⟩,_,⟨-x,rfl⟩,by simp⟩
  sideV := by
    rintro _ ⟨x,rfl⟩
    exact mem_sup.mpr ⟨_,⟨x,rfl⟩,_,⟨-x,rfl⟩,by simp⟩

def ternaryN (size : B ≤ M) : NonFano (ZMod 3) B M where
  toBoardCode := ordinary _ size
  parentW := range_add_le _ _
  triple := by
    let r := ordinary (ZMod 3) size
    let T := r.U ⊔ r.V ⊔ r.W
    have ha (x : Word (ZMod 3) B) : ax (ZMod 3) B x ∈ T := by
      have u : ax (ZMod 3) B x + bx (ZMod 3) B x ∈ T :=
        mem_sup_left (mem_sup_left ⟨x,rfl⟩)
      have v : ax (ZMod 3) B x + cx (ZMod 3) B x ∈ T :=
        mem_sup_left (mem_sup_right ⟨x,rfl⟩)
      have w : bx (ZMod 3) B x + cx (ZMod 3) B x ∈ T := mem_sup_right ⟨x,rfl⟩
      have t := T.sub_mem (T.add_mem u v) w
      rw [add_add_add_comm,add_sub_cancel_right,← two_smul (ZMod 3)] at t
      have := T.smul_mem (2 : ZMod 3) t
      rwa [smul_smul,show (2 : ZMod 3)*2 = 1 by decide,one_smul] at this
    apply eq_top_iff.mpr
    rw [← (axes (ZMod 3) B).2.2.2.2]
    refine sup_le (sup_le ?_ ?_) ?_
    · rintro _ ⟨x,rfl⟩; exact ha x
    · rintro _ ⟨x,rfl⟩
      have u : ax (ZMod 3) B x + bx (ZMod 3) B x ∈ T :=
        mem_sup_left (mem_sup_left ⟨x,rfl⟩)
      exact (show bx (ZMod 3) B x ∈ T by simpa using T.sub_mem u (ha x))
    rintro _ ⟨x,rfl⟩
    have v : ax (ZMod 3) B x + cx (ZMod 3) B x ∈ T :=
      mem_sup_left (mem_sup_right ⟨x,rfl⟩)
    exact (show cx (ZMod 3) B x ∈ T by simpa using T.sub_mem v (ha x))

end RhoFloor.Track92
