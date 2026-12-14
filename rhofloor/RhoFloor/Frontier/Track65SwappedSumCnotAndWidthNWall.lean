module
public import RhoFloor.Frontier.Track65Circulant
public import RhoFloor.Frontier.Track65Composite

@[expose] public section
namespace RhoFloor.Track65
open Finset Matrix
noncomputable section

abbrev Walk (B : ℕ) := Σ i : Bin B, Vertex i × Shift i × Shift i × Shift i

variable {B : ℕ}
def route (hb : 128 ≤ B) (p : Walk B) : Fin (2^B) × Fin (2^B) × Fin (2^B) × Fin (2^B) :=
  let y := rotate p.1 p.2.2.1 p.2.1
  let z := (rotate p.1 p.2.2.2.1).symm y
  (bottom hb p.1 p.2.1, top hb p.1 y, bottom hb p.1 z, top hb p.1 (rotate p.1 p.2.2.2.2 z))

def survivors (B m : ℕ) := (univ : Finset (Walk B)).filter (fun p => 5+p.1.val < m)
variable (hb : 128 ≤ B)

lemma route_inj : Function.Injective (route hb) := by
  rintro ⟨i,x,a,b,c⟩ ⟨j,y,d,e,f⟩ h
  simp only [route,Prod.mk.injEq] at h
  obtain ⟨h1,h2,h3,h4⟩ := h
  obtain rfl := bottom_bin hb h1
  obtain rfl := bottom_inj hb i h1
  obtain rfl := rotate_inj i x (top_inj hb i h2)
  obtain rfl := back_inj i (rotate i a x) (bottom_inj hb i h3)
  obtain rfl := rotate_inj i _ (top_inj hb i h4)
  rfl

def ThreeSteps {n : ℕ} (S T U : Sweep n) (q : Fin n × Fin n × Fin n × Fin n) : Prop :=
  (q.1,q.2.1) ∈ S.edges ∧ (q.2.1,q.2.2.1) ∈ T.edges ∧ (q.2.2.1,q.2.2.2) ∈ U.edges

lemma route_edges (p : Walk B) :
    ThreeSteps (lowerSweep hb) (lowerSweep hb).reverse (lowerSweep hb) (route hb p) := by
  obtain ⟨i,x,a,b,c⟩ := p
  let y := rotate i a x
  let z := (rotate i b).symm y
  refine ⟨mem_image.mpr ⟨⟨i,x,a⟩,mem_univ _,rfl⟩,mem_image.mpr
    ⟨_,mem_image.mpr ⟨⟨i,z,b⟩,mem_univ _,rfl⟩,?_⟩,mem_image.mpr ⟨⟨i,z,c⟩,mem_univ _,rfl⟩⟩
  simp [wirePair,route,z,y]

lemma survivor_count (m : ℕ) : ((survivors B m).image (route hb)).card = paths B m := by
  rw [card_image_of_injective _ (route_inj hb)]
  unfold survivors paths blocks Walk
  rw [card_filter, sum_filter]
  rw [Fintype.sum_sigma]
  rw [← Fin.sum_univ_eq_sum_range (fun i => if 5+i < m then block B i * degree i ^ 3 else 0)]
  apply sum_congr rfl
  intro i _
  change (∑ _ : Vertex i × Shift i × Shift i × Shift i, if 5+i.val < m then 1 else 0) =
    if 5+i.val < m then block B i * degree i ^ 3 else 0
  by_cases h : 5+i.val < m
  · simp [h,Vertex,Shift,pow_succ,mul_assoc]
  · simp [h]

theorem widthN_unitTriangular_wall (hb : 128 ≤ B) :
    let L := lowerSweep hb
    let U := L.reverse
    2 * width B ≤ 2^B ∧ L.edges.card + U.edges.card + L.edges.card ≤ 132 * 2^B ∧
    (∀ i, degree i ≤ block B i) ∧
    L.matrix.IsLowerTriangular ∧ U.matrix.IsUpperTriangular ∧
    (∀ i, L.matrix i i = 1 ∧ U.matrix i i = 1) ∧
    (L.matrix * U.matrix * L.matrix).det = 1 ∧
    ∀ j k : ℕ, let m := min j k
      ((survivors B m).image (route hb)).card = paths B m ∧
      (∀ q ∈ (survivors B m).image (route hb), ThreeSteps L U L q) ∧
      CutWall B (deleted B m) (slack B m) := by
  dsimp only
  obtain ⟨hw,hg⟩ := block_budget hb
  refine ⟨hw,?_,capacity B,lower_unit hb,?_,fun i => ⟨Sweep.diag _ i,Sweep.diag _ i⟩,?_,
    fun j k => ⟨survivor_count hb _,?_,widthN_allCuts hb j k⟩⟩
  · rw [Sweep.rev_card,edge_count]; omega
  · rw [Sweep.transpose]
    exact fun _ _ h => lower_unit hb h
  · rw [Sweep.transpose,det_mul,det_mul,det_transpose,lower_det,one_mul,one_mul]
  · intro q h
    obtain ⟨p,_,rfl⟩ := mem_image.mp h
    exact route_edges hb p

end
end RhoFloor.Track65
