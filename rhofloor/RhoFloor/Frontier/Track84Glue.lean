module

public import RhoFloor.Frontier.Track84Support

@[expose] public section
noncomputable section
namespace RhoFloor.Track84
open RhoFloor.Track67 Finset Module Submodule

open RhoFloor.Track80
variable {n m k s : ℕ} {U W Y D P : Bank n} {F : Cube n → Cube m}

theorem flat_same (hw : W ≤ flat U 1) {x y : Cube n} (h : Same U x y) :
    Same W x y := by
  intro q hq
  obtain ⟨p,hp,he⟩ := hw hq x
  exact (he x (fun _ _ => rfl)).trans ((same_one x y p hp).trans (he y h).symm)

theorem observable_bound (hs : Function.Surjective F) (hu : 1 ≤ U)
    (hw : W ≤ flat U 1) (hd : Disjoint 1 D) (hy : D ≤ aff (coords F) ⊓ W) :
    dim D + 1 ≤ dim U := by
  obtain ⟨E,_,_,he,he'⟩ := relative_complement 1 U
  rw [sup_eq_right.mpr hu] at he
  rw [inf_eq_left.mpr hu,dim_one] at he'
  let g := Function.surjInv (full_code hs hd (hy.trans inf_le_left))
  have hg : Function.RightInverse g (encode D) := Function.surjInv_eq _
  have hi : Function.Injective (encode E ∘ g) := by
    intro x y h
    have hU : Same U (g x) (g y) := by
      rw [he]
      intro f hf
      obtain ⟨p,hp,q,hq,rfl⟩ := mem_sup.mp hf
      rw [Pi.add_apply,Pi.add_apply,same_one _ (g y) _ hp,encode_same h _ hq]
    have e : encode D (g x) = encode D (g y) :=
      funext fun i => flat_same hw hU _ (hy ((finBasis B D i).property)).2
    rw [hg _,hg _] at e
    exact e
  have hh := Fintype.card_le_of_injective _ hi
  rw [cube_card,cube_card,Nat.pow_le_pow_iff_right (by decide)] at hh
  omega

theorem stitch (hu : U ≤ A n) (huw : U ≤ W) (hw : W ≤ flat U 1)
    (hf : aff (coords F) ≤ A n ⊔ W) (hd : D ≤ W) (he : aff (coords F) ⊔ W = aff (coords F) ⊔ D)
    (R : Signal n →ₗ[B] ↥(aff (coords F)) × D)
    (hr : ∀ y : ↥(aff (coords F)), ∀ d : D, R (y.val+d.val) = (y,d))
    {x z : Cube n} (hx : Same (aff (coords F) ⊓ W) x z) :
    F (fun i => (R (X i)).1.val x + (R (X i)).2.val z) = F x := by
  let Y := aff (coords F)
  let φ : Signal n →ₗ[B] B := (LinearMap.proj x).comp
    (Y.subtype.comp ((LinearMap.fst B _ _).comp R)) +
    (LinearMap.proj z).comp (D.subtype.comp ((LinearMap.snd B _ _).comp R))
  have hh (p : Y) (q : D) : φ (p.val+q.val) = p.val x + q.val z := by simp [φ,hr]
  have hY (p : Signal n) (hp : p ∈ Y) : φ p = p x := by simpa using hh ⟨p,hp⟩ 0
  have hW (p : Signal n) (hp : p ∈ W) : φ p = p z := by
    obtain ⟨a,ha,b,hb,eq⟩ := mem_sup.mp (he.le (mem_sup_right hp))
    have h' : a ∈ W := by
      have h := add_mem (show a+b ∈ W from eq.symm ▸ hp) (hd hb)
      simpa [add_assoc] using h
    rw [← eq,hh ⟨a,ha⟩ ⟨b,hb⟩]
    exact congrArg (· + b z) (hx a ⟨ha,h'⟩)
  let u : Cube n := fun i => φ (X i)
  have hu' : Same U u z := fun p hp =>
    (evaluate_aff φ (hY 1 (one_le.mp (aff_one _))) (hu hp)).trans (hW _ (huw hp))
  have ev (a : Signal n) (ha : a ∈ A n) : a u = φ a :=
    evaluate_aff φ (hY 1 (one_le.mp (aff_one _))) ha
  funext i
  change coords F i u = coords F i x
  rw [← hY _ (aff_mem _ _)]
  obtain ⟨a,ha,b,hb,eq⟩ := mem_sup.mp (hf (aff_mem _ i))
  rw [← eq,Pi.add_apply,map_add,ev a ha,hW _ hb,flat_same hw hu' b hb]

theorem lift_aff {p : Signal n} (h : p ∈ aff (coords F)) :
    ∃ a ∈ A m, a ∘ F = p := by
  rw [show aff (coords F) = (A m).map (LinearMap.funLeft B B F) from (subst_aff X F).symm] at h
  exact h

theorem lift_code {p : Signal n} (h : p ∈ D) :
    ∃ a ∈ lin (X (n := dim D)), a ∘ encode D = p := by
  have e : (lin (X (n := dim D))).map (LinearMap.funLeft B B (encode D)) = D := by
    rw [lin,map_span,← Set.range_comp]
    exact basisRows_lin D
  rw [← e] at h
  exact h

def Factor (G : Cube m → Cube n) (j k : ℕ) :=
  ∃ (L : Cube m → Cube n) (T : Cube m → Cube j) (H : Cube j → Cube k) (R : Cube k → Cube n),
    aff (coords L) ≤ A m ∧ aff (coords T) ≤ A m ∧ lin (coords R) ≤ lin X ∧
    ∀ y, G y = L y + R (H (T y))

theorem glue_core (hu : U ≤ A n) (huw : U ≤ W) (hw : W ≤ flat U 1)
    (hf : aff (coords F) ≤ A n ⊔ W) (hd : D ≤ W) (he : aff (coords F) ⊔ W = aff (coords F) ⊔ D)
    (hd' : Disjoint (aff (coords F)) D)
    {E : Bank n} (hz : 1 ⊔ E = aff (coords F) ⊓ W) :
    ∃ G, SectionOf F G ∧ Factor G (dim E) (dim D) := by
  obtain ⟨R,hr⟩ := retract_sum hd'
  choose l hl el using (fun i => lift_aff (R (X i)).1.property)
  choose r hR er using (fun i => lift_code (R (X i)).2.property)
  have he' : E ≤ aff (coords F) ⊓ W := le_trans le_sup_right hz.le
  choose t ht et using (fun i => lift_aff (F := F) (he' (show basisRows E i ∈ E from
    (finBasis B E i).property)).1)
  let T (y : Cube m) : Cube (dim E) := fun i => t i y
  let H := encode D ∘ Function.invFun (encode E)
  let G (y : Cube m) : Cube n := fun i => l i y + r i (H (T y))
  refine ⟨G,?_,(fun y i => l i y),T,H,(fun x i => r i x),aff_le unitA hl,aff_le unitA ht,
    span_le.mpr ?_,fun _ => rfl⟩
  · intro x
    have e : T (F x) = encode E x := funext fun i => congrFun (et i) x
    let z := Function.invFun (encode E) (T (F x))
    have ez : encode E z = encode E x := by
      unfold z; rw [e]; exact Function.invFun_eq ⟨x,rfl⟩
    have hx : Same (aff (coords F) ⊓ W) x z := by
      rw [← hz]
      intro p hp
      obtain ⟨a,ha,b,hb,rfl⟩ := mem_sup.mp hp
      rw [Pi.add_apply,Pi.add_apply,same_one _ z _ ha,encode_same ez.symm _ hb]
    have eg : G (F x) = (fun i => (R (X i)).1.val x + (R (X i)).2.val z) :=
      funext fun i => congrArg₂ (· + ·) (congrFun (el i) x) (congrFun (er i) z)
    rw [eg]
    exact stitch hu huw hw hf hd he R hr hx
  rintro _ ⟨i,rfl⟩
  exact hR i

end RhoFloor.Track84
