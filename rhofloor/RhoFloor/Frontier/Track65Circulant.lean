module
public import RhoFloor.Frontier.Track65Sweeps
public import RhoFloor.Frontier.Track65WidthCuts

@[expose] public section
namespace RhoFloor.Track65
open Finset Matrix
noncomputable section

abbrev Bin (B : ℕ) := Fin (lastBlock B+1)
abbrev Vertex {B : ℕ} (i : Bin B) := Fin (block B i)
abbrev Shift {B : ℕ} (i : Bin B) := Fin (degree i)
abbrev Index (B : ℕ) := Σ i : Bin B, Vertex i × Shift i

variable {B : ℕ}
def offset (B i : ℕ) := 2 * ∑ j ∈ range i, block B j

lemma offset_step {i j : ℕ} (h : i < j) :
    offset B i + 2*block B i ≤ offset B j := by
  unfold offset
  rw [← mul_add,← sum_range_succ]
  exact Nat.mul_le_mul_left _ (sum_le_sum_of_subset (range_mono h))

variable (hb : 128 ≤ B)

def top (hb : 128 ≤ B) (i : Bin B) (x : Vertex i) : Fin (2^B) :=
  ⟨offset B i+x.val, by
    have := (offset_step (B := B) i.isLt).trans (block_budget hb).1
    have := x.isLt
    omega⟩

def bottom (hb : 128 ≤ B) (i : Bin B) (x : Vertex i) : Fin (2^B) :=
  ⟨offset B i+block B i+x.val, by
    have := (offset_step (B := B) i.isLt).trans (block_budget hb).1
    have := x.isLt
    omega⟩

lemma separated (i j : Bin B) (x : Vertex i) (y : Vertex j) :
    bottom hb i x ≠ top hb j y := by
  intro h
  have e := congrArg Fin.val h
  simp only [bottom,top] at e
  have := x.isLt
  have := y.isLt
  rcases lt_trichotomy i.val j.val with hl|hl|hl
  · have := offset_step (B := B) hl; omega
  · obtain rfl := Fin.ext hl; omega
  · have := offset_step (B := B) hl; omega

lemma bottom_bin {i j : Bin B} {x : Vertex i} {y : Vertex j}
    (h : bottom hb i x = bottom hb j y) : i = j := by
  have e := congrArg Fin.val h
  simp only [bottom] at e
  have := x.isLt
  have := y.isLt
  rcases lt_trichotomy i.val j.val with hl|hl|hl
  · have := offset_step (B := B) hl; omega
  · exact Fin.ext hl
  · have := offset_step (B := B) hl; omega

lemma top_inj (i : Bin B) : Function.Injective (top hb i) :=
  fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
lemma bottom_inj (i : Bin B) : Function.Injective (bottom hb i) :=
  fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

def rotate (i : Bin B) (d : Shift i) : Equiv.Perm (Vertex i) :=
  Equiv.addRight (d.castLE (capacity B i))

lemma rotate_inj (i : Bin B) (x : Vertex i) :
    Function.Injective (fun d => rotate i d x) :=
  fun _ _ h => Fin.castLE_injective (capacity B i) (add_left_cancel h)

lemma back_inj (i : Bin B) (x : Vertex i) :
    Function.Injective (fun d => (rotate i d).symm x) := by
  intro d e h
  apply rotate_inj i ((rotate i e).symm x)
  change rotate i d _ = rotate i e _
  change (rotate i d).symm x = (rotate i e).symm x at h
  rw [← h,Equiv.apply_symm_apply,h,Equiv.apply_symm_apply]

def wirePair (hb : 128 ≤ B) (p : Index B) : Fin (2^B) × Fin (2^B) :=
  (bottom hb p.1 p.2.1,top hb p.1 (rotate p.1 p.2.2 p.2.1))

lemma simple_edges : Function.Injective (wirePair hb) := by
  rintro ⟨i,x,d⟩ ⟨j,y,e⟩ h
  have h1 : bottom hb i x = bottom hb j y := congrArg Prod.fst h
  obtain rfl := bottom_bin hb h1
  obtain rfl := bottom_inj hb i h1
  obtain rfl := rotate_inj i x (show rotate i d x = rotate i e x from
    top_inj hb i (congrArg Prod.snd h))
  rfl

def lowerSweep (hb : 128 ≤ B) : Sweep (2^B) where
  edges := univ.image (wirePair hb)
  fresh := by
    intro e he f hf
    obtain ⟨p,_,rfl⟩ := mem_image.mp he
    obtain ⟨q,_,rfl⟩ := mem_image.mp hf
    exact separated hb _ _ _ _

lemma edge_count : (lowerSweep hb).edges.card = gates B := by
  change #(univ.image (wirePair hb)) = _
  rw [card_image_of_injective _ (simple_edges hb),card_univ]
  simp only [Index,Fintype.card_sigma,Fintype.card_prod,Vertex,Shift,Fintype.card_fin]
  exact Fin.sum_univ_eq_sum_range (fun i => block B i * degree i) _

lemma lower_unit : (lowerSweep hb).matrix.IsLowerTriangular := by
  intro i j hij
  change i < j at hij
  have he : (i,j) ∉ (lowerSweep hb).edges := by
    intro h
    obtain ⟨⟨a,x,d⟩,_,hw⟩ := mem_image.mp h
    have e : bottom hb a x < top hb a (rotate a d x) := by
      change (bottom hb a x, top hb a (rotate a d x)) = (i,j) at hw
      exact (Prod.mk.inj hw).1.symm ▸ (Prod.mk.inj hw).2.symm ▸ hij
    have h1 := (rotate a d x).isLt
    simp only [Fin.lt_def,bottom,top] at e
    omega
  simp [Sweep.matrix,he,hij.ne]

lemma lower_det : (lowerSweep hb).matrix.det = 1 := by
  rw [det_of_isLowerTriangular _ (lower_unit hb)]
  simp [Sweep.diag]

end
end RhoFloor.Track65
