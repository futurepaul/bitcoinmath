import RhoFloor.Frontier.Track75Pencils
import Mathlib.Data.ZMod.Basic

/-! Coordinate matrix pencils, including a small-field obstruction. -/
noncomputable section
namespace RhoFloor.Track75
open Module LinearMap
abbrev Tensor3 (m : ℕ) (K : Type) := Fin m × Fin m × Fin m → K
variable {K I J : Type} {m s : ℕ}

def pure3 [Mul K] (u v w : Fin m → K) : Tensor3 m K :=
  fun p => u p.1 * v p.2.1 * w p.2.2

variable [Field K]

theorem pure_span (T : Tensor3 m K) : T ∈ Submodule.span K
    (Set.range fun p : (Fin m → K) × (Fin m → K) × (Fin m → K) => pure3 p.1 p.2.1 p.2.2) := by
  rw [← (Pi.basisFun K _).sum_repr T]
  refine Submodule.sum_mem _ fun ⟨i,j,k⟩ _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  refine ⟨(Pi.single i 1,Pi.single j 1,Pi.single k 1),?_⟩
  funext ⟨a,b,c⟩
  simp [pure3,Pi.basisFun_apply,Pi.single_apply,ite_and]
  split_ifs <;> simp_all

def triLift {W : Type} [AddCommGroup W] [Module K W] (L : Tensor3 m K →ₗ[K] W) :
    Tri K (Fin m → K) W where
  toFun u := LinearMap.mk₂ K (fun v w => L (pure3 u v w))
    (by intros; rw [← map_add]; congr 1; ext; simp [pure3,mul_add,add_mul])
    (by intros; rw [← map_smul]; congr 1; ext; simp [pure3]; ring)
    (by intros; rw [← map_add]; congr 1; ext; simp [pure3,mul_add])
    (by intros; rw [← map_smul]; congr 1; ext; simp [pure3]; ring)
  map_add' := by
    intros
    apply LinearMap.ext
    intro v
    apply LinearMap.ext
    intro w
    simp only [LinearMap.add_apply, mk₂_apply, ← map_add]
    congr 1
    ext
    simp [pure3,add_mul]
  map_smul' := by
    intros
    apply LinearMap.ext
    intro v
    apply LinearMap.ext
    intro w
    simp only [RingHom.id_apply, LinearMap.smul_apply, mk₂_apply, ← map_smul]
    congr 1
    ext
    simp [pure3,mul_assoc,mul_left_comm]

variable [Fintype I] [Fintype J]

theorem tensor_egow_size (size : ArcSize K s) (L : Tensor3 m K →ₗ[K] Matrix I J K)
    (hs : ∀ u v w, (L (pure3 u v w)).rank ≤ s) (T : Tensor3 m K) :
    (L T).rank ≤ (6*m - 4) * s := by
  let f := (Matrix.mulVecBilin K K).comp L
  have h := Submodule.mem_map_of_mem (f := f) (pure_span T)
  rw [Submodule.map_span, ← Set.range_comp] at h
  have e := segre_bound (triLift f) size hs h
  rw [finrank_pi,Fintype.card_fin] at e
  exact e

theorem tensor_egow [Infinite K] (L : Tensor3 m K →ₗ[K] Matrix I J K)
    (hs : ∀ u v w, (L (pure3 u v w)).rank ≤ s) (T : Tensor3 m K) :
    (L T).rank ≤ (6*m - 4) * s :=
  tensor_egow_size (infinite_size s) L hs T

def symCube (m : ℕ) (K : Type) [Field K] : Submodule K (Tensor3 m K) :=
  Submodule.span K (Set.range fun u => pure3 u u u)

theorem symmetric_egow_size (size : ArcSize K s) (L : Tensor3 m K →ₗ[K] Matrix I J K)
    (hs : ∀ u, (L (pure3 u u u)).rank ≤ s) {T : Tensor3 m K} (hT : T ∈ symCube m K) :
    (L T).rank ≤ 2*m*s := by
  let f := (Matrix.mulVecBilin K K).comp L
  have h := Submodule.mem_map_of_mem (f := f) hT
  rw [symCube, Submodule.map_span, ← Set.range_comp] at h
  have e := veronese_bound (triLift f) size hs h
  rw [finrank_pi,Fintype.card_fin] at e
  exact e

theorem symmetric_egow [Infinite K] (L : Tensor3 m K →ₗ[K] Matrix I J K)
    (hs : ∀ u, (L (pure3 u u u)).rank ≤ s) {T : Tensor3 m K} (hT : T ∈ symCube m K) :
    (L T).rank ≤ 2*m*s :=
  symmetric_egow_size (infinite_size s) L hs hT

def cubePoint (u : Fin m → K) : symCube m K :=
  ⟨pure3 u u u, Submodule.subset_span ⟨u,rfl⟩⟩

theorem intrinsic_egow (size : ArcSize K s) (L : symCube m K →ₗ[K] Matrix I J K)
    (hs : ∀ u, (L (cubePoint u)).rank ≤ s) (T : symCube m K) :
    (L T).rank ≤ 2*m*s := by
  obtain ⟨g,hg⟩ := L.exists_extend
  rw [← hg] at hs ⊢
  exact symmetric_egow_size size g hs T.property

/-- Binary ordinary cubic coordinates in the order x³, x²y, xy², y³. -/
def binaryCube (u v : ZMod 2) : Fin 4 → ZMod 2 := ![u^3,3*u^2*v,3*u*v^2,v^3]

def binaryPencil : (Fin 4 → ZMod 2) →ₗ[ZMod 2] Matrix Unit Unit (ZMod 2) :=
  { toFun := fun x => (x 1 - x 2) • 1
    map_add' := by intros; simp [add_sub_add_comm, add_smul]
    map_smul' := by intros; simp [mul_sub,smul_smul] }

theorem binary_counterexample :
    (∀ u v, (binaryPencil (binaryCube u v)).rank ≤ 0) ∧
    (binaryPencil ![0,1,0,0]).rank > 2*2*0 := by
  have h : ∀ u v, binaryCube u v 1 - binaryCube u v 2 = 0 := by decide
  constructor
  · intro u v
    change ((binaryCube u v 1 - binaryCube u v 2) • (1 : Matrix Unit Unit (ZMod 2))).rank ≤ 0
    simp [h]
  · change ((1 - 0 : ZMod 2) • (1 : Matrix Unit Unit (ZMod 2))).rank > _
    simp

end RhoFloor.Track75
