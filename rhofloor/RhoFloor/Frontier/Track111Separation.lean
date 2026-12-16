module
public import RhoFloor.Frontier.Track111Witnesses

@[expose] public section
noncomputable section
namespace RhoFloor.Track111
open Finset Real Filter

/-- Inputs to an old-class recognizer are actual words. The path and
splice obligations are required only on accepted words. The conclusion
is a function in the larger class with no old representation. -/
theorem affine_separation {E I X L : Type} [Fintype E] [Fintype I] [DecidableEq I]
    [Fintype X] [Nonempty X] [DecidableEq X] [DecidableEq L]
    (C D : Set X) (emptyLibrary : C ⊆ D) (V : Finset X) (live : V.Nonempty)
    (feature : ∀ x ∈ V, x ∈ D)
    (labels : E → Finset L) (read : E → X → L) (len : E → ℕ)
    (route : X → I → E) (lang : X → Finset X) {M H W bits : ℕ}
    (width : Fintype.card E ≤ H * Fintype.card I * 2^(2*W))
    (sizes : ∀ x, ∑ i, len (route x i) = M)
    (hit : ∀ x ∈ C, ∀ i, read (route x i) x ∈ labels (route x i))
    (splice : ∀ x ∈ C, ∀ z : (i : I) → ↥(labels (route x i)),
      ∃ y ∈ lang x, ∀ i, read (route x i) y = (z i).val)
    (paths : ∀ x ∈ C, (lang x).card ≤ 2^bits)
    (flat : ∀ e, (V.filter fun x => read e x ∈ labels e).card * 2^len e =
      (labels e).card * V.card)
    (gap : (H * Fintype.card I * 2^(2*W)) ^ Fintype.card I < 2^(M-bits)) :
    C ⊂ D ∧ ∃ x ∈ V, x ∉ C := by
  have short : bits ≤ M := by
    by_contra! bad
    rw [Nat.sub_eq_zero_of_le bad.le,pow_zero] at gap
    obtain ⟨x,_⟩ := live
    by_cases h : Fintype.card I = 0
    · simp [h] at gap
    let _ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero h)
    have p : 0 < Fintype.card E := Fintype.card_pos_iff.mpr ⟨route x (Classical.arbitrary I)⟩
    exact (not_lt.mpr (Nat.one_le_pow _ _ (p.trans_le width))) gap
  have escape : ∃ x ∈ V, x ∉ C := by
    by_contra! all
    apply (not_le.mpr gap)
    apply adaptive_bound labels read len V route lang width sizes
      (fun x hx => hit x (all _ hx)) (fun x hx => splice x (all _ hx)) _ flat live
    intro x hx
    apply (Nat.mul_le_mul_right _ (paths x (all _ hx))).trans
    rw [← pow_add,Nat.add_sub_of_le short]
  obtain ⟨x,hx,miss⟩ := escape
  exact ⟨⟨emptyLibrary,fun h => miss (h (feature _ hx))⟩,x,hx,miss⟩

theorem width_one_separation (ι : Fin 512 → Block14 →ₗ[Bit] Space23)
    (inj : ∀ b, Function.Injective (ι b)) (a : Fin 512 → Space23)
    (cross : Fin 512 → Finset ℕ) (narrow : ∀ i, (cross i).card ≤ 1)
    (out l r : ℕ) (left : out ≠ l) (right : out ≠ r)
    (output : ∀ i, i.val < 511 → out ∈ cross i)
    (S T : Finset (Fin 512))
    (ls : ∀ i ∈ S, ∀ j ∈ S, i < j → l ∈ cross i)
    (rs : ∀ i ∈ T, ∀ j ∈ T, i < j → r ∈ cross i)
    (block : ∀ b ∉ S ∪ T, ∃ (pins : Block14 →ₗ[Bit] Bit × Bit)
      (gate : Bit × Bit → Bit), ∀ x, quadratic (a b + ι b x) = gate (pins x)) : False :=
  old_width_one ι inj a S T (parent_once _ _ _ left cross narrow output ls)
    (parent_once _ _ _ right cross narrow output rs) block

def lowFeature (x : Space23) := ∑ i : Fin 11 with i.val < 7, x.1.1 i*x.1.2 i
def highFeature (x : Space23) := ∑ i : Fin 11 with ¬ i.val < 7, x.1.1 i*x.1.2 i

/-- Private low products and one private selector per block.
The high value chooses which truth function to use on the final gate. -/
theorem indexed_quadratic (select : Space23 → Fin 512) (Y : Fin 512 → Bit)
    (high : ∀ x, highFeature x = Y (select x)) :
    (∀ x, quadratic x =
      ∑ i : Fin 512, if i = select x then lowFeature x + Y i else 0) ∧
    (∀ x, quadratic x = 1*lowFeature x + highFeature x*1) ∧
    512*(7+6+8+1)+511 < 81920 := by
  refine ⟨fun x => ?_,fun x => ?_,by decide⟩
  · simp only [sum_ite_eq',mem_univ,ite_true,← high]
    exact quadratic_split x
  rw [one_mul,mul_one]
  exact quadratic_split x

abbrev HighAddress := (Fin 4 → Bit) × (Fin 4 → Bit) × Bit

def highBits (x : Space23) : HighAddress :=
  (fun i => x.1.1 ⟨7+i.val,by omega⟩,fun i => x.1.2 ⟨7+i.val,by omega⟩,x.2)

theorem finite_features :
    ∃ (encode : HighAddress ≃ Fin 512) (Y : Fin 512 → Bit),
      ∀ x, highFeature x = Y (encode (highBits x)) := by
  classical
  have same (x y : Space23) (e : highBits x = highBits y) : highFeature x = highFeature y := by
    apply sum_congr rfl
    intro i hi
    have p := (mem_filter.mp hi).2
    let j : Fin 4 := ⟨i.val-7,by omega⟩
    have a : (⟨7+j.val,by omega⟩ : Fin 11) = i := Fin.ext (by dsimp [j]; omega)
    have b := congrArg (fun z : HighAddress => z.1 j * z.2.1 j) e
    simp only [highBits,a] at b
    exact b
  let enc := Fintype.equivFinOfCardEq (show Fintype.card HighAddress = 512 by
    simp [HighAddress,Bit,ZMod.card])
  let Y := fun i => if h : ∃ x, enc (highBits x) = i then highFeature h.choose else 0
  refine ⟨enc,Y,fun x => ?_⟩
  have e : ∃ y, enc (highBits y) = enc (highBits x) := ⟨x,rfl⟩
  unfold Y
  rw [dite_eq_left e]
  exact same _ _ (enc.injective e.choose_spec.symm)

end RhoFloor.Track111
