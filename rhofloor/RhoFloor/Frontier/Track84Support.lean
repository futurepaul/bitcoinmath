module

public import RhoFloor.Frontier.Track84Garbage
public import RhoFloor.Frontier.Track80Strata

@[expose] public section
noncomputable section
namespace RhoFloor.Track84
open RhoFloor.Track67 Finset Module Submodule

open RhoFloor.Track80
variable {n m k s : ℕ} {U W Y D P : Bank n} {F : Cube n → Cube m}

/-- Both operands of every gate are observed in U plus earlier gates.
W contains those observations and all gate results. -/
theorem operand_space (h : Program (A n) s P) :
    ∃ U W : Bank n, 1 ≤ U ∧ U ≤ A n ∧ U ≤ W ∧ W ≤ P ∧
      W ≤ flat U 1 ∧ P ≤ A n ⊔ W ∧ dim U ≤ 2*s+1 ∧ dim W ≤ 3*s+1 := by
  induction h with
  | start =>
    exact ⟨1,1,le_rfl,unitA,le_rfl,unitA,global_flat,le_sup_left,dim_one.le,dim_one.le⟩
  | @gate j P a b p ha hb ih =>
    obtain ⟨U,W,ho,hu,huw,hw,hf,hp,du,dw⟩ := ih
    obtain ⟨l,hl,r,hr,rfl⟩ := mem_sup.mp (hp ha)
    obtain ⟨q,hq,t,ht,rfl⟩ := mem_sup.mp (hp hb)
    let V := plus (plus U l) q
    let T := plus (plus W l) q
    have huv : U ≤ V := le_trans le_sup_left le_sup_left
    have hv : V ≤ A n := plus_le (plus_le hu hl) hq
    have hvt : V ≤ T := sup_le_sup_right (sup_le_sup_right huw _) _
    have hwt : W ≤ T := le_trans le_sup_left le_sup_left
    have htp : T ≤ P := plus_le (plus_le hw (p.le hl)) (p.le hq)
    have htf : T ≤ flat V 1 := plus_le (plus_le (hf.trans (refine_flat huv))
      (frozen (mem_sup_left (new_mem _ _)))) (frozen (new_mem _ _))
    refine ⟨V,plus T ((l+r)*(q+t)),ho.trans huv,hv,hvt.trans le_sup_left,
      sup_le_sup_right htp _,plus_le htf (flat_scale (htf (add_mem (mem_sup_left (new_mem _ _)) (hwt hr))) ?_),?_,?_,?_⟩
    · exact htf (add_mem (new_mem _ _) (hwt ht))
    · rw [plus,plus,← sup_assoc]
      exact sup_le_sup_right (hp.trans (sup_le_sup_left hwt _)) _
    · exact (dim_plus ..).trans (Nat.add_le_add_right (dim_plus ..) _ |>.trans (by omega))
    · have h1 := dim_plus W l
      have h2 : dim T ≤ dim (plus W l)+1 := dim_plus ..
      exact (dim_plus ..).trans (by omega)

theorem relative_complement (Y W : Bank n) :
    ∃ D ≤ W, Disjoint Y D ∧ Y ⊔ W = Y ⊔ D ∧ dim D + dim (Y ⊓ W) = dim W := by
  obtain ⟨L,hL⟩ := (Y.comap W.subtype).exists_isCompl
  let D := L.map W.subtype
  have hD : D ≤ W := map_subtype_le ..
  have hd : Disjoint Y D := by
    rw [Submodule.disjoint_def]
    rintro f hf ⟨u,hu,rfl⟩
    have e : u = 0 := Submodule.disjoint_def.mp hL.disjoint u hf hu
    rw [e,map_zero]
  have he := congrArg (Submodule.map W.subtype) hL.sup_eq_top
  rw [Submodule.map_sup,map_comap_eq,range_subtype,map_subtype_top] at he
  have h : Y ⊔ W = Y ⊔ D :=
    le_antisymm (sup_le le_sup_left (he.ge.trans (sup_le_sup_right inf_le_right _)))
      (sup_le_sup_left hD _)
  refine ⟨D,hD,hd,h,?_⟩
  have e := finrank_sup_add_finrank_inf_eq Y W
  have f := finrank_sup_add_finrank_inf_eq Y D
  rw [hd.eq_bot,finrank_bot] at f
  rw [h] at e
  unfold dim
  omega

theorem retract_sum (hd : Disjoint Y D) :
    ∃ R : Signal n →ₗ[B] Y × D, ∀ y : Y, ∀ d : D, R (y.val + d.val) = (y,d) := by
  have h : Disjoint Y.subtype.range D.subtype.range := by rwa [range_subtype,range_subtype]
  obtain ⟨R,hR⟩ := LinearMap.exists_leftInverse_of_injective (Y.subtype.coprod D.subtype)
    (by rw [LinearMap.ker_coprod_of_disjoint_range _ _ h,ker_subtype,ker_subtype,prod_bot])
  exact ⟨R,fun y d => DFunLike.congr_fun hR (y,d)⟩

theorem evaluate_aff (φ : Signal n →ₗ[B] B) (hφ : φ 1 = 1) {a : Signal n} (ha : a ∈ A n) :
    a (fun i => φ (X i)) = φ a := by
  obtain ⟨p,hp,q,hq,rfl⟩ := mem_sup.mp ha
  rw [Pi.add_apply,map_add]
  congr 1
  · rcases const_cases hp with rfl|rfl
    · rw [map_zero]; rfl
    exact hφ.symm
  clear ha
  unfold lin at hq
  induction hq using Submodule.span_induction with
  | mem _ h => obtain ⟨i,rfl⟩ := h; rfl
  | zero => rw [map_zero]; rfl
  | add a b _ _ ha hb => rw [map_add,Pi.add_apply,ha,hb]
  | smul c a _ ha => rw [map_smul,Pi.smul_apply,ha]

def encode (D : Bank n) (x : Cube n) : Cube (dim D) := fun i => basisRows D i x

theorem encode_same {x y : Cube n} (e : encode D x = encode D y) : Same D x y := by
  intro f hf
  rw [← basisRows_lin D,lin] at hf
  induction hf using Submodule.span_induction with
  | mem _ h => obtain ⟨i,rfl⟩ := h; exact congrFun e i
  | zero => rfl
  | add a b _ _ ha hb => rw [Pi.add_apply,Pi.add_apply,ha,hb]
  | smul c a _ ha => rw [Pi.smul_apply,Pi.smul_apply,ha]

theorem full_code (hs : Function.Surjective F) (hd : Disjoint 1 D)
    (hy : D ≤ aff (coords F)) : Function.Surjective (encode D) := by
  intro v
  obtain ⟨R,hR⟩ := retract_sum hd
  let L := (finBasis B D).constr B v
  let φ : Signal n →ₗ[B] B := (LinearMap.proj (0 : Cube n)).comp
    ((1 : Bank n).subtype.comp ((LinearMap.fst B _ _).comp R)) +
    L.comp ((LinearMap.snd B _ _).comp R)
  have hh (u : (1 : Bank n)) (d : D) : φ (u.val+d.val) = u.val 0 + L d := by
    simp [φ,hR]
  have ho : φ 1 = 1 := by
    simpa using hh ⟨1,one_le.mp le_rfl⟩ 0
  let ψ := φ.comp (Pull F)
  obtain ⟨x,hx⟩ := hs (fun i => ψ (X i))
  refine ⟨x,?_⟩
  ext i
  have hm := hy (show basisRows D i ∈ D from ((finBasis B D) i).property)
  have he : aff (coords F) = (A m).map (LinearMap.funLeft B B F) := (subst_aff X F).symm
  rw [he] at hm
  obtain ⟨a,ha,ea⟩ := hm
  change a ∘ F = basisRows D i at ea
  change basisRows D i x = v i
  rw [← ea,Function.comp_apply,hx,evaluate_aff ψ ho ha]
  change φ (a ∘ F) = _
  rw [ea]
  simpa [L,basisRows] using hh 0 (finBasis B D i)

end RhoFloor.Track84
