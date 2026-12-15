module
public import RhoFloor.Frontier.Track92Binary

@[expose] public section
noncomputable section
namespace RhoFloor.Track92
open Module Submodule

abbrev Port := Fin 7
abbrev Joint := Bool × Port
abbrev Profile (ι : Type) := Finset ι → ℝ

def ranks {ι K X : Type} [Field K] [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    (U : ι → Submodule K X) : Profile ι := fun s => finrank K ↥(s.sup U)

def Polymatroid {ι : Type} [DecidableEq ι] (h : Profile ι) : Prop :=
  h ∅ = 0 ∧ (∀ a b, a ⊆ b → h a ≤ h b) ∧
    ∀ a b, h (a ∪ b) + h (a ∩ b) ≤ h a + h b

theorem rank_poly {ι K X : Type} [DecidableEq ι] [Field K] [AddCommGroup X] [Module K X]
    [FiniteDimensional K X] (U : ι → Submodule K X) : Polymatroid (ranks U) := by
  refine ⟨by simp [ranks],fun a b hab => ?_,fun a b => ?_⟩
  · unfold ranks; exact_mod_cast finrank_mono (Finset.sup_mono (f := U) hab)
  have sub : (a ∩ b).sup U ≤ a.sup U ⊓ b.sup U :=
    le_inf (Finset.sup_mono Finset.inter_subset_left) (Finset.sup_mono Finset.inter_subset_right)
  unfold ranks
  rw [Finset.sup_union]
  norm_cast
  have := finrank_mono sub
  have := (a.sup U).finrank_sup_add_finrank_inf_eq (b.sup U)
  omega

/-- The seven positions are a,b,c,U,V,W,S. Splitter outputs copy the same positions. -/
def columns {K : Type} [Field K] (r : BoardCode K 1 1) : Port → Space K 1 :=
  ![A K 1,B₀ K 1,C K 1,r.U,r.V,r.W,r.S]

def extendByLoops {K : Type} [Field K] (r : BoardCode K 1 1) (b : Bool) (j : Joint) :=
  if j.1 = b then columns r j.2 else ⊥

def fScalar := binaryF (le_refl 1)
def nScalar := ternaryN (le_refl 1)
def scalar : Profile Joint :=
  ranks (extendByLoops fScalar.toBoardCode false) + ranks (extendByLoops nScalar.toBoardCode true)

def side (h : Profile Joint) (b : Bool) : Profile Port :=
  fun s => h (s.image (Prod.mk b))

def dep (h : Profile Port) (s : Finset Port) (d : Port) := h (insert d s) = h s

def CommonFD (h : Profile Port) : Prop :=
  dep h {0,1} 3 ∧ dep h {0,2} 4 ∧ dep h {0,1,2} 6 ∧
  dep h {6,5} 0 ∧ dep h {6,4} 1 ∧ dep h {6,3} 2

def FanoFD (h : Profile Port) : Prop :=
  dep h {3,4} 5 ∧ dep h {5,2} 1 ∧ dep h {3,0} 1 ∧ dep h {4,0} 2

def NonFanoFD (h : Profile Port) : Prop :=
  dep h {1,2} 5 ∧ dep h {3,4,5} 0 ∧ dep h {3,4,5} 1 ∧ dep h {3,4,5} 2

def sources (b : Bool) := ({0,1,2} : Finset Port).image (Prod.mk b)

def RateOne (h : Profile Joint) : Prop :=
  Polymatroid h ∧ (∀ j, h {j} ≤ 1) ∧ h (sources false ∪ sources true) = 6 ∧
  (∀ b, CommonFD (side h b)) ∧ FanoFD (side h false) ∧ NonFanoFD (side h true)

theorem scalar_poly : Polymatroid scalar := by
  obtain ⟨z,m,s⟩ := rank_poly (extendByLoops fScalar.toBoardCode false)
  obtain ⟨u,n,t⟩ := rank_poly (extendByLoops nScalar.toBoardCode true)
  refine ⟨by simp [scalar,z,u],fun a b h => add_le_add (m _ _ h) (n _ _ h),fun a b => ?_⟩
  simp only [scalar,Pi.add_apply]
  linarith only [s a b,t a b]

private def dimSpace {K : Type} [Field K] (p : Space K 1) : ℝ := finrank K p

private theorem at_side {K : Type} [Field K] (r : BoardCode K 1 1) (b c : Bool) (s : Finset Port) :
    ranks (extendByLoops r b) (s.image (Prod.mk c)) = if c = b then ranks (columns r) s else 0 := by
  change dimSpace ((s.image (Prod.mk c)).sup (extendByLoops r b)) = _
  rw [Finset.sup_image]
  by_cases h : c = b
  · simp [Function.comp_def,extendByLoops,h]; rfl
  have eq : extendByLoops r b ∘ Prod.mk c = (fun _ : Port => ⊥) := by
    funext i; exact ite_eq_right h
  rw [eq,Finset.sup_bot,ite_eq_right h]; simp [dimSpace]

theorem scalar_sides : side scalar false = ranks (columns fScalar.toBoardCode) ∧
    side scalar true = ranks (columns nScalar.toBoardCode) := by
  constructor <;> funext s <;> simp [side,scalar,at_side]

private theorem fd_rank {K : Type} [Field K] {r : BoardCode K 1 1} {s : Finset Port} {i : Port}
    (h : columns r i ≤ s.sup (columns r)) : dep (ranks (columns r)) s i := by
  unfold dep ranks
  rw [Finset.sup_insert,sup_eq_right.mpr h]

private theorem common_columns {K : Type} [Field K] (r : BoardCode K 1 1) :
    CommonFD (ranks (columns r)) := by
  refine ⟨fd_rank ?_,fd_rank ?_,fd_rank ?_,fd_rank ?_,fd_rank ?_,fd_rank ?_⟩ <;>
    simp only [Finset.sup_insert,Finset.sup_singleton]
  · exact r.parentU
  · exact r.parentV
  · rw [← sup_assoc]
    change r.S ≤ A K 1 ⊔ B₀ K 1 ⊔ C K 1
    rw [(axes K 1).2.2.2.2]; exact le_top
  · exact r.getA
  · exact r.getB
  exact r.getC

private theorem f_columns {K : Type} [Field K] (r : Fano K 1 1) :
    FanoFD (ranks (columns r.toBoardCode)) := by
  refine ⟨fd_rank ?_,fd_rank ?_,fd_rank ?_,fd_rank ?_⟩ <;>
    simp only [Finset.sup_insert,Finset.sup_singleton]
  · exact r.parentW
  · exact r.sideW
  · exact r.sideU
  exact r.sideV

private theorem n_columns {K : Type} [Field K] (r : NonFano K 1 1) :
    NonFanoFD (ranks (columns r.toBoardCode)) := by
  have eq : ({3,4,5} : Finset Port).sup (columns r.toBoardCode) = ⊤ := by
    rw [Finset.sup_insert,Finset.sup_insert,Finset.sup_singleton,← sup_assoc]
    exact r.triple
  refine ⟨fd_rank ?_,fd_rank ?_,fd_rank ?_,fd_rank ?_⟩
  · rw [Finset.sup_insert,Finset.sup_singleton]; exact r.parentW
  all_goals rw [eq]; exact le_top

private theorem unit_price {K : Type} [Field K] (r : BoardCode K 1 1) (i : Port) :
    ranks (columns r) {i} ≤ 1 := by
  unfold ranks
  rw [Finset.sup_singleton]
  norm_cast
  obtain ⟨ha,hb,hc,_⟩ := axes K 1
  fin_cases i
  · exact ha.le
  · exact hb.le
  · exact hc.le
  · exact r.sizeU
  · exact r.sizeV
  · exact r.sizeW
  exact r.sizeS

private theorem unit_joint {K : Type} [Field K] (r : BoardCode K 1 1) (b : Bool) :
    ranks (extendByLoops r b) (sources false ∪ sources true) = 3 := by
  have full : ({0,1,2} : Finset Port).sup (columns r) = ⊤ := by
    rw [Finset.sup_insert,Finset.sup_insert,Finset.sup_singleton,← sup_assoc]
    exact (axes K 1).2.2.2.2
  change dimSpace ((sources false ∪ sources true).sup (extendByLoops r b)) = _
  unfold sources
  rw [Finset.sup_union,Finset.sup_image,Finset.sup_image]
  cases b <;> simp [Function.comp_def,extendByLoops,full,Finset.sup_bot] <;>
    simp [dimSpace,(axes K 1).2.2.2.1]

theorem scalar_network : RateOne scalar := by
  obtain ⟨f,n⟩ := scalar_sides
  refine ⟨scalar_poly,?_,?_,?_,by rw [f]; exact f_columns _,by rw [n]; exact n_columns _⟩
  · rintro ⟨b,i⟩
    change scalar {(b,i)} ≤ 1
    have e : scalar {(b,i)} = side scalar b {i} := by simp [side]
    rw [e]; cases b
    · rw [f]; exact unit_price _ _
    rw [n]; exact unit_price _ _
  · rw [scalar,Pi.add_apply,unit_joint,unit_joint]
    norm_num
  intro b; cases b
  · rw [f]; exact common_columns _
  rw [n]; exact common_columns _

def Universal (φ : Profile Joint →ₗ[ℝ] ℝ) : Prop :=
  ∀ (K X : Type) [Field K] [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    (u : Joint → Submodule K X), 0 ≤ φ (ranks u)

theorem universal_rows (φ : Profile Joint →ₗ[ℝ] ℝ) (ok : Universal φ) : 0 ≤ φ scalar := by
  unfold scalar
  rw [map_add]
  exact add_nonneg (ok _ _ _) (ok _ _ _)

theorem scalar_separation : (∃ h, RateOne h ∧ ∀ φ, Universal φ → 0 ≤ φ h) ∧
    ¬ attainable 1 := by
  refine ⟨⟨scalar,scalar_network,universal_rows⟩,fun bad => ?_⟩
  have e : (1 : ℝ) ≤ 5/6 := vector_capacity.2 bad
  norm_num at e

end RhoFloor.Track92
