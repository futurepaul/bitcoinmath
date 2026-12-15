module
public import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RhoFloor.Track92
open LinearMap Module Submodule

abbrev Word (K : Type) (B : ℕ) := Fin B → K
abbrev Row (K : Type) (B : ℕ) := Word K B × Word K B × Word K B
abbrev Space (K : Type) [Field K] (B : ℕ) := Submodule K (Row K B)

variable {K : Type} [Field K] {B M : ℕ}

def ax (K : Type) [Field K] (B : ℕ) : Word K B →ₗ[K] Row K B :=
  LinearMap.inl _ _ _
def bx (K : Type) [Field K] (B : ℕ) : Word K B →ₗ[K] Row K B :=
  (LinearMap.inr _ _ _).comp (LinearMap.inl _ _ _)
def cx (K : Type) [Field K] (B : ℕ) : Word K B →ₗ[K] Row K B :=
  (LinearMap.inr _ _ _).comp (LinearMap.inr _ _ _)

abbrev A (K : Type) [Field K] (B : ℕ) := (ax K B).range
abbrev B₀ (K : Type) [Field K] (B : ℕ) := (bx K B).range
abbrev C (K : Type) [Field K] (B : ℕ) := (cx K B).range

theorem axes (K : Type) [Field K] (B : ℕ) :
    finrank K (A K B) = B ∧ finrank K (B₀ K B) = B ∧ finrank K (C K B) = B ∧
    finrank K (Row K B) = 3*B ∧ A K B ⊔ B₀ K B ⊔ C K B = ⊤ := by
  have a : Function.Injective (ax K B) := fun _ _ h => congrArg Prod.fst h
  have b : Function.Injective (bx K B) := fun _ _ h => congrArg (fun x => x.2.1) h
  have c : Function.Injective (cx K B) := fun _ _ h => congrArg (fun x => x.2.2) h
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [finrank_range_of_inj a,finrank_pi,Fintype.card_fin]
  · rw [finrank_range_of_inj b,finrank_pi,Fintype.card_fin]
  · rw [finrank_range_of_inj c,finrank_pi,Fintype.card_fin]
  · simp [Row,Word,finrank_prod]; omega
  refine eq_top_iff.mpr ?_
  rintro ⟨x,y,z⟩ _
  exact mem_sup.mpr ⟨(x,y,0),mem_sup.mpr ⟨(x,0,0),⟨x,rfl⟩,(0,y,0),⟨y,rfl⟩,
    by simp⟩,(0,0,z),⟨z,rfl⟩,by simp⟩

structure BoardCode (K : Type) [Field K] (B M : ℕ) where
  U : Space K B
  V : Space K B
  W : Space K B
  S : Space K B
  gateway : B ≤ M
  sizeU : finrank K U ≤ M
  sizeV : finrank K V ≤ M
  sizeW : finrank K W ≤ M
  sizeS : finrank K S ≤ M
  parentU : U ≤ A K B ⊔ B₀ K B
  parentV : V ≤ A K B ⊔ C K B
  getA : A K B ≤ S ⊔ W
  getB : B₀ K B ≤ S ⊔ V
  getC : C K B ≤ S ⊔ U

structure Fano (K : Type) [Field K] (B M : ℕ) extends BoardCode K B M where
  parentW : W ≤ U ⊔ V
  sideW : B₀ K B ≤ W ⊔ C K B
  sideU : B₀ K B ≤ U ⊔ A K B
  sideV : C K B ≤ V ⊔ A K B

structure NonFano (K : Type) [Field K] (B M : ℕ) extends BoardCode K B M where
  parentW : W ≤ B₀ K B ⊔ C K B
  triple : U ⊔ V ⊔ W = ⊤

theorem omit_c {x : Row K B} (hx : x ∈ A K B ⊔ B₀ K B) : x.2.2 = 0 := by
  obtain ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,rfl⟩ := mem_sup.mp hx
  exact add_zero _

theorem omit_b {x : Row K B} (hx : x ∈ A K B ⊔ C K B) : x.2.1 = 0 := by
  obtain ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,rfl⟩ := mem_sup.mp hx
  exact add_zero _

theorem omit_a {x : Row K B} (hx : x ∈ B₀ K B ⊔ C K B) : x.1 = 0 := by
  obtain ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,rfl⟩ := mem_sup.mp hx
  exact add_zero _

theorem decode_dimension {X : Type} [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    {D S P : Submodule K X} (get : D ≤ S ⊔ P) (sep : Disjoint D P) :
    finrank K D ≤ finrank K ↥(S ⊓ (D ⊔ P)) := by
  have x := S.finrank_sup_add_finrank_inf_eq (D ⊔ P)
  have y := D.finrank_sup_add_finrank_inf_eq P
  rw [sep.eq_bot,finrank_bot] at y
  have e : S ⊔ (D ⊔ P) = S ⊔ P :=
    le_antisymm (sup_le le_sup_left (sup_le get le_sup_right))
      (sup_le_sup_left le_sup_right _)
  rw [e] at x
  have := S.finrank_sup_add_finrank_inf_eq P
  omega

def middle (r : BoardCode K B M) :=
  (r.S ⊓ (B₀ K B ⊔ r.V)) ⊓ (r.S ⊓ (C K B ⊔ r.U))

theorem middle_size (r : BoardCode K B M) :
    2*B ≤ finrank K (middle r) + finrank K r.S := by
  have b : Disjoint (B₀ K B) r.V := disjoint_def.mpr (by
    rintro _ ⟨x,rfl⟩ hx
    have h : x = 0 := omit_b (r.parentV hx)
    rw [h,map_zero])
  have c : Disjoint (C K B) r.U := disjoint_def.mpr (by
    rintro _ ⟨x,rfl⟩ hx
    have h : x = 0 := omit_c (r.parentU hx)
    rw [h,map_zero])
  have t := decode_dimension r.getB b
  have u := decode_dimension r.getC c
  have v := (r.S ⊓ (B₀ K B ⊔ r.V)).finrank_sup_add_finrank_inf_eq (r.S ⊓ (C K B ⊔ r.U))
  have w := finrank_mono (show r.S ⊓ (B₀ K B ⊔ r.V) ⊔ r.S ⊓ (C K B ⊔ r.U) ≤ r.S from
    sup_le inf_le_left inf_le_left)
  obtain ⟨_,hb,hc,_⟩ := axes K B
  unfold middle
  omega

theorem restrictions (r : BoardCode K B M) (x : Row K B) (hx : x ∈ middle r) :
    (x.1,x.2.1,0) ∈ r.U ∧ (x.1,0,x.2.2) ∈ r.V := by
  constructor
  · obtain ⟨_,⟨a,rfl⟩,⟨u,v,w⟩,hy,rfl⟩ := mem_sup.mp hx.2.2
    have hw : w = 0 := omit_c (r.parentU hy)
    subst w
    simpa [cx] using hy
  obtain ⟨_,⟨a,rfl⟩,⟨u,v,w⟩,hy,rfl⟩ := mem_sup.mp hx.1.2
  have hv : v = 0 := omit_b (r.parentV hy)
  subst v
  simpa [bx] using hy

end RhoFloor.Track92
