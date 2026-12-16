module

public import RhoFloor.Frontier.Track96Packing
public import RhoFloor.Frontier.Track96Tree

@[expose] public section
namespace RhoFloor.Track96

open Finset Module Submodule
noncomputable section
variable {n d a r : ℕ}

/-- Pivot coordinates after eliminating earlier pivots. -/
def checks (H : Row a →ₗ[Bit] Row r) : (Row a × Row r) →ₗ[Bit] Row r :=
  LinearMap.snd _ _ _ - H.comp (LinearMap.fst _ _ _)

theorem rank_checks (H : Row a →ₗ[Bit] Row r) :
    finrank Bit (LinearMap.range (checks H)) = r ∧ finrank Bit (LinearMap.ker (checks H)) = a := by
  have surj : Function.Surjective (checks H) := fun y => ⟨(0,y),by simp [checks]⟩
  have he : finrank Bit (LinearMap.range (checks H)) = r := by
    rw [LinearMap.range_eq_top.mpr surj]
    simp [Row]
  have hk := (checks H).finrank_range_add_finrank_ker
  rw [he,finrank_prod] at hk
  simp only [Row,finrank_pi,Fintype.card_fin] at hk
  refine ⟨he,?_⟩
  rw [add_comm] at hk
  exact Nat.add_right_cancel hk

theorem elimination (n d B h C T : ℕ) (ht : n^2 ≤ T)
    (H : Row (2*n*d+B+h+T) →ₗ[Bit] Row (T-n^2+C)) :
    let P := 2*T-n^2
    let m := 2*n*d+B+h+C+P
    finrank Bit (LinearMap.range (checks H)) = T-n^2+C ∧
    finrank Bit (LinearMap.ker (checks H)) = 2*n*d+B+h+T ∧
    m = (2*n*d+B+h+T)+(T-n^2+C) ∧ m + n^2 = (T+n^2)+(T-n^2+C)+2*n*d+B+h := by
  obtain ⟨ha,hb⟩ := rank_checks H
  exact ⟨ha,hb,by omega,by omega⟩

theorem effective_count {I : Type} [DecidableEq I] (units pads extra : Finset I)
    (dis : Disjoint units pads) (hj : Disjoint (units ∪ pads) extra)
    (n d B h P Z : ℕ) (hu : units.card = 2*n*d+B+h) (hp : pads.card = P) (hz : extra.card = Z) :
    (units ∪ pads ∪ extra).card = 2*n*d+B+h+P+Z := by
  rw [card_union_of_disjoint hj,card_union_of_disjoint dis,hu,hp,hz]

theorem finite_counts :
    let n : ℕ := 4096
    let d : ℕ := 1024
    let T := d*n^2-n*d*(d-1)/2
    let P := 2*T-n^2
    let C := n*64*63
    let base := 2*n*d+2*(n*64)
    base+C+P = 30077616128 ∧ T+n^2 = 15051259904 ∧ T-n^2+C = 15034220544 ∧
    base+T = 15043395584 ∧ base+P+n*63 = 30061359104 := by decide

def productRows (A : Fin n → Row r) (B : Fin r → Row n) : Square n :=
  fun i => ∑ j, A i j • B j

theorem product_rank (y : Square n) :
    finrank Bit (span Bit (Set.range y)) ≤ d ↔
    ∃ k ≤ d, ∃ (A : Fin n → Row k) (B : Fin k → Row n), productRows A B = y := by
  classical
  constructor
  · intro h
    let S := span Bit (Set.range y)
    let b := finBasis Bit S
    let z := fun i => (⟨y i,subset_span (Set.mem_range_self i)⟩ : S)
    refine ⟨_,h,fun i j => b.repr (z i) j,fun j => b j,?_⟩
    funext i
    have he := congrArg S.subtype (b.sum_repr (z i))
    rw [map_sum] at he
    simp only [map_smul] at he
    exact he
  rintro ⟨k,hk,A,B,rfl⟩
  have le : span Bit (Set.range (productRows A B)) ≤ span Bit (Set.range B) := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact sum_mem (fun j _ => Submodule.smul_mem _ _ (subset_span (Set.mem_range_self j)))
  apply (finrank_mono le).trans
  apply (finrank_span_le_card (R := Bit) (Set.range B)).trans
  simp only [Set.toFinset_range]
  exact card_image_le.trans (by simpa)

/-- At fixed interpolation residual, projection commutes with the independent
choice of active blocks. The clean component has arbitrary row rank at most d. -/
theorem quotient_image {J : Type} (H : Row a →ₗ[Bit] Square n) (δ : Square n)
    (P : J → Square n →ₗ[Bit] Square n) (y : Square n) :
    (∃ k ≤ d, ∃ (A : Fin n → Row k) (B : Fin k → Row n) (j : J) (x : Row a),
      y = productRows A B + P j (δ+H x)) ↔
    ∃ z, finrank Bit (span Bit (Set.range z)) ≤ d ∧
      ∃ j w, w ∈ LinearMap.range ((P j).comp H) ∧ y = z+(P j δ+w) := by
  constructor
  · rintro ⟨k,hk,A,B,j,x,rfl⟩
    exact ⟨_,(product_rank _).mpr ⟨k,hk,A,B,rfl⟩,j,_,⟨x,rfl⟩,by simp⟩
  rintro ⟨z,hz,j,_,⟨x,rfl⟩,rfl⟩
  obtain ⟨k,hk,A,B,rfl⟩ := (product_rank z).mp hz
  exact ⟨k,hk,A,B,j,x,by simp⟩
