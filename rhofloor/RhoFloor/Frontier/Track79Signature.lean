module

public import RhoFloor.Frontier.Track79Cycle

@[expose] public section
namespace RhoFloor.Track79
noncomputable section
open Track58 Track70 Finset

namespace Grass
open Matrix Function
variable {J : Type} [LinearOrder J] {k : ℕ}

abbrev Low (J : Type) := Edge J 2 ⊕ Option J
abbrev Table (J : Type) := BoolFn (Word J)
def quadratic (f : Table J) (s : Edge J 2) :=
  polar f (unitBit (enumeration s 0)) (unitBit (enumeration s 1))
def affineData (f : Table J) : Option J → Bit := fun i => f (i.elim 0 unitBit)
def signature : Table J →ₗ[Bit] Word (Low J) where
  toFun f := Sum.elim (quadratic f) (affineData f)
  map_add' f g := by
    funext j; cases j <;> simp [quadratic,polar,affineData]; ac_rfl
  map_smul' c f := by rcases bit_cases c with rfl|rfl <;> simp; funext i; cases i <;>
                       simp [quadratic,polar,affineData]

def columns (c : J → Color) : Frame J 2 := fun i => ![(c i).1,(c i).2]

theorem pair_minor (c : J → Color) (s : Edge J 2) :
    plucker (columns c) s = det2 (c (enumeration s 0)) (c (enumeration s 1)) := by
  rw [plucker,det_fin_two,bit_sub]
  change _ + (c _).2*(c _).1 = _
  rfl

theorem signature_cone {f : Table J} (h : Budget 1 f) : Cone (quadratic f) := by
  obtain ⟨c,hc⟩ := extract_colors h
  exact ⟨columns c,funext fun s => (pair_minor c s).trans (hc _ _).symm⟩

theorem polar_entry (f : Table J) (i j : J) :
    edge i j (quadratic f) = polar f (unitBit i) (unitBit j) := by
  unfold edge entry
  split
  next h =>
    let s := edgeOf ![i,j] h
    have hm (a : Fin 2) : enumeration s a = i ∨ enumeration s a = j := by
      obtain ⟨b,_,hb⟩ := mem_image.mp (enum_mem s a)
      fin_cases b <;> simp_all only [Fin.zero_eta,Fin.mk_one,Matrix.cons_val_zero,Matrix.cons_val_one]
      all_goals tauto
    have hn := (enumeration s).injective.ne (by decide : (0:Fin 2) ≠ 1)
    change polar f (unitBit (enumeration s 0)) (unitBit (enumeration s 1)) = _
    rcases hm 0 with h0|h0 <;> rcases hm 1 with h1|h1 <;> rw [h0,h1] at hn ⊢
    · contradiction
    · unfold polar; rw [add_comm (unitBit j)]; ac_rfl
    · contradiction
  next h =>
    have e : i = j := by
      by_contra he; apply h
      intro a b; fin_cases a <;> fin_cases b <;> simp [he,Ne.symm he]
    subst j
    rw [polar,ZModModule.add_self,cancel₂,twice]

variable [Fintype J]

theorem affine_zero {f : Table J} (hf : f ∈ RM (Word J) 1) (h0 : f 0 = 0)
    (h1 : ∀ i, f (unitBit i) = 0) : f = 0 := by
  funext x
  have hp : ∑ i, x i • unitBit i = x := by funext j; simp [unitBit,Pi.single_apply]
  have ht := slope_step hf 0 x
  conv_rhs at ht => rhs; rw [← hp,map_sum]
  simpa [Track70.slope,h0,h1] using ht

theorem signature_inj {f : Table J} (hf : f ∈ RM (Word J) 2) (hz : signature f = 0) :
    f = 0 := by
  have h0 : f 0 = 0 := congrFun hz (.inr none)
  have h1 (i) : f (unitBit i) = 0 := congrFun hz (.inr (some i))
  have hq : quadratic f = 0 := funext fun s => congrFun hz (.inl s)
  have he (i j : J) : f (unitBit i + unitBit j) = 0 := by
    have h := polar_entry f i j
    simp [hq,edge,entry,polar,h0,h1] at h
    exact h.symm
  have hi (i) : diff (unitBit i) f = 0 := by
    apply affine_zero (rm_succ.mp hf _) (by simp [h1,h0])
    intro j; simp [he,h1]
  have hd (x : Word J) : diff x f + (fun _ => f x) = 0 := by
    refine affine_zero (add_mem (rm_succ.mp hf _) (by intro y t; simp [cube]))
      (by simp [h0]) ?_
    intro i
    have hx : f (x+unitBit i) = f x := sub_eq_zero.mp (congrFun (hi i) x)
    simp [h1,add_comm (unitBit i),hx]
  apply affine_zero _ h0 h1
  rw [rm_succ]
  intro x y z
  have e := eq_neg_of_add_eq_zero_left (hd x)
  rw [e]; rfl

def lowMap : RM (Word J) 2 →ₗ[Bit] Word (Low J) :=
  signature.comp (RM (Word J) 2).subtype

theorem lifting (p : Form J 2) (hp : Cone p) (a : Option J → Bit) :
    ∃ f : Table J, Budget 1 f ∧ signature f = Sum.elim p a := by
  obtain ⟨A,rfl⟩ := hp
  let c : J → Color := fun i => (A i 0,A i 1)
  have hc : columns c = A := by funext i j; fin_cases j <;> rfl
  let g : Table J := dot (fun i => a (some i) + a none) + fun _ => a none
  have hg : g ∈ RM (Word J) 1 := add_mem (dot_affine _) (by intro y x; simp [cube])
  refine ⟨realize c + g,?_,?_⟩
  · obtain ⟨u,v,e,hu,hv,he,h⟩ := (one_iff _).mp (realize_budget c)
    exact (one_iff _).mpr ⟨u,v,e+g,hu,hv,add_mem he hg,by rw [h,add_assoc]⟩
  · funext j
    cases j with
    | inl s =>
      have hz (x y : Word J) : polar g x y = 0 := by
        rw [polar,affine_step hg]; abel_nf; simp [two_smul]
      rw [map_add,Pi.add_apply]
      change polar (realize c) _ _ + polar g _ _ = plucker A s
      rw [hz,add_zero,polar,realize_pair,realize_unit,realize_unit,realize_zero,← pair_minor,hc]
      simp
    | inr t =>
      change (realize c + g) (t.elim 0 unitBit) = a t
      cases t with
      | none => simp [g,dot]
      | some i => simp [g,cancel₂]

theorem low_bijective : Bijective (lowMap (J := J)) := by
  constructor
  · apply LinearMap.ker_eq_bot.mp
    rw [eq_bot_iff]
    exact fun f h => show f = 0 from Subtype.ext (signature_inj f.property h)
  · apply LinearMap.range_eq_top.mp
    rw [eq_top_iff]
    intro x _
    have hx : ∑ i, x i • unitBit i = x := by funext j; simp [unitBit,Pi.single_apply]
    rw [← hx]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    have hp : Cone (fun s => unitBit i (.inl s)) := by
      cases i with
      | inl t =>
        convert (show Cone (unitBit t) from ⟨_,basis_form _⟩) using 1
        funext s; simp [unitBit,Pi.single_apply]
      | inr t =>
        simp only [unitBit,Pi.single_apply,reduceCtorEq,↓reduceIte]
        exact origin (by decide)
    obtain ⟨f,hf,he⟩ := lifting _ hp (fun j => unitBit i (.inr j))
    exact ⟨⟨f,((one_iff _).mp hf).low⟩,he.trans (by funext i; cases i <;> rfl)⟩

def interpolate : Word (Low J) →ₗ[Bit] Table J :=
  (RM (Word J) 2).subtype.comp (LinearEquiv.ofBijective _ low_bijective).symm.toLinearMap

theorem interpolate_right (w : Word (Low J)) : signature (interpolate w) = w :=
  (LinearEquiv.ofBijective _ low_bijective).apply_symm_apply w

theorem interpolate_left {f : Table J} (hf : f ∈ RM (Word J) 2) :
    interpolate (signature f) = f :=
  congrArg Subtype.val ((LinearEquiv.ofBijective _ low_bijective).symm_apply_apply ⟨f,hf⟩)

theorem membership (f : Table J) :
    Budget 1 f ↔ Cone (quadratic f) ∧ interpolate (signature f) = f := by
  refine ⟨fun h => ⟨signature_cone h,interpolate_left ((one_iff _).mp h).low⟩,?_⟩
  rintro ⟨hc,he⟩
  obtain ⟨g,hg,h⟩ := lifting _ hc (affineData f)
  change signature g = signature f at h
  rwa [← he,← h,interpolate_left ((one_iff _).mp hg).low]

end Grass

end
end RhoFloor.Track79
