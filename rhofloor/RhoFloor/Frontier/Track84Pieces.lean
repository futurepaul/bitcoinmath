module

public import Mathlib.Combinatorics.Pigeonhole
public import RhoFloor.Frontier.Track84Core

@[expose] public section
noncomputable section
namespace RhoFloor.Track84
open RhoFloor.Track67 Finset Module Submodule

open RhoFloor.Track80
variable {n m k s : ℕ} {U W Y D P : Bank n} {F : Cube n → Cube m}

open RhoFloor.Track80.Strata

theorem affine_three {f : Signal n} (h : f ∈ A n) (x y z : Cube n) :
    f (x+y+z) = f x + f y + f z := by
  obtain ⟨L,c,hc⟩ := affine_parts h
  rw [hc,hc,hc,hc,map_add,map_add,add_add_add_comm (L x),twice,add_zero,add_assoc (L x+L y)]

theorem pieces (h : Computes F s) :
    ∃ (I : Type) (_ : Fintype I) (C : I → Set (Cube n)), Fintype.card I = 2^s ∧
    (∀ x, ∃! i, x ∈ C i) ∧
    ∀ i, ∀ x ∈ C i, ∀ y ∈ C i, ∀ z ∈ C i,
      x+y+z ∈ C i ∧ F (x+y+z) = F x + F y + F z := by
  obtain ⟨P,p,hf⟩ := h
  obtain ⟨V,⟨I,fin,D,C,hi,hc,hd,hC,_⟩,hp⟩ := affine_cover p
  refine ⟨I,fin,fun i => {x | holds (D i) x},hi,hc.1,?_⟩
  intro i x hx y hy z hz
  have he : holds (D i) (x+y+z) := by
    intro f h
    rw [affine_three (hC f (hd _ h)),hx _ h,hy _ h,hz _ h,twice,zero_add]
  refine ⟨he,?_⟩
  ext j
  obtain ⟨a,ha,ea⟩ := representative hc (hp (hf (aff_mem _ j)))
  change coords F j (x+y+z) = coords F j x + coords F j y + coords F j z
  rw [ea _ _ he,ea _ _ hx,ea _ _ hy,ea _ _ hz,affine_three (ha _)]

def FlatOn (S : Submodule B (Cube m)) (y : Cube m) (f : Signal m) :=
  ∀ u ∈ S, ∀ v ∈ S, f (y+u+v) = f (y+u) + f (y+v) + f y

private theorem big_fiber {I : Type} [Fintype I] [DecidableEq I] (g : Cube m → I) :
    ∃ i, 0 < (univ.filter (fun x => g x = i)).card ∧
      2^m ≤ Fintype.card I * (univ.filter (fun x => g x = i)).card := by
  have hi := Fintype.card_pos_iff.mpr (show Nonempty I from ⟨g 0⟩)
  have h : Fintype.card I * ((2^m-1)/Fintype.card I) < Fintype.card (Cube m) := by
    rw [cube_card]
    exact (Nat.mul_div_le _ _).trans_lt (Nat.sub_lt (by positivity) (by decide))
  obtain ⟨i,he⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card g h
  refine ⟨i,lt_of_le_of_lt (Nat.zero_le _) he,?_⟩
  have := (Nat.div_lt_iff_lt_mul hi).mp he
  rw [Nat.mul_comm]; omega

theorem large_piece (h : Computes F s) (hs : Function.Surjective F) :
    ∃ (S : Submodule B (Cube m)) (y : Cube m), m ≤ s + finrank B S ∧
      ∀ f : Signal m, f ∘ F ∈ A n → FlatOn S y f := by
  classical
  obtain ⟨I,fin,C,hi,hc,he⟩ := pieces h
  choose g hg using fun y => (hc (Function.surjInv hs y)).exists
  obtain ⟨i,hp,hd⟩ := big_fiber g
  obtain ⟨y,hy⟩ := card_pos.mp hp
  let x := Function.surjInv hs y
  have hx : x ∈ C i := (mem_filter.mp hy).2 ▸ hg y
  have hxy : F x = y := Function.surjInv_eq hs y
  let S : Submodule B (Cube m) :=
    { carrier := {u | ∃ z ∈ C i, F z = y + u}
      zero_mem' := ⟨x,hx,by rw [add_zero,hxy]⟩
      add_mem' := by
        rintro u v ⟨a,ha,ea⟩ ⟨b,hb,eb⟩
        obtain ⟨hc',e⟩ := he i x hx a ha b hb
        exact ⟨_,hc',by rw [e,hxy,ea,eb,← add_assoc y y,double,zero_add,add_left_comm]⟩
      smul_mem' := by
        intro c u hu
        rcases bit c with rfl|rfl
        · rw [zero_smul]; exact ⟨x,hx,by rw [add_zero,hxy]⟩
        rwa [one_smul] }
  refine ⟨S,y,?_,?_⟩
  · let L := univ.filter (fun z => g z = i)
    have hm (z : L) : y + z.val ∈ S := by
      refine ⟨_,show Function.surjInv hs z.val ∈ C i from (mem_filter.mp z.property).2 ▸ hg z.val,?_⟩
      rw [Function.surjInv_eq hs,← add_assoc,double,zero_add]
    have hu := Fintype.card_le_of_injective (fun z : L => (⟨_,hm z⟩ : S))
      (fun _ _ h => Subtype.ext (add_left_cancel (congrArg Subtype.val h)))
    rw [Fintype.card_coe,Module.card_eq_pow_finrank (K := B),show Fintype.card B = 2 from ZMod.card _] at hu
    rw [hi] at hd
    apply (Nat.pow_le_pow_iff_right (show 1 < 2 by decide)).mp
    rw [pow_add]; exact hd.trans (Nat.mul_le_mul_left _ hu)
  rintro f hf u ⟨a,ha,ea⟩ v ⟨b,hb,eb⟩
  have e := (he i a ha b hb x hx).2
  rw [ea,eb,hxy,add_assoc (y+u),add_right_comm y v,double,zero_add] at e
  rw [← e,← ea,← eb,← hxy]
  exact affine_three hf _ _ _

end RhoFloor.Track84
