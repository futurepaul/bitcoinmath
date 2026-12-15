module

public import RhoFloor.Frontier.Track82Mixed

/-! Specialization of Track 67's Prescription proof to unrounded field degrees. -/
@[expose] public section
noncomputable section
namespace RhoFloor.Track82
open Track67 Finset Module Submodule
variable {n r k d : ℕ}

namespace Plan
variable (L : Plan n r k)

def test (i : Row n k) := Mono (L.row i).val

theorem triangular (hr : 0 < r) (T : Table n k) (hg : Graded T)
    (i : Row n k) (t : Finset (Fin n)) (ht : t.card ≤ k+1) (hd : t.card ≤ i.1.card) :
    moment (L.test i) (mon (coords (L.perm T)) t) = T (i,col t ht) := by
  let s := (L.row i).val
  have hs : s.card = r := (L.row i).property
  have hh : s.card + t.card < n := by have := L.window; omega
  have hu : s.card + t.card < saltSize r k := by unfold saltSize; omega
  have hzero : moment (Mono s) (Mono t) = 0 :=
    low_moment (mon_mem _ le_rfl) (mon_mem _ le_rfl) (by simpa using hh)
  have he : mon (coords (L.perm T)) t = Mono t ∘ L.perm T := by
    ext; simp [Mono,coords]
  rw [he]
  change moment (Mono s) _ = _
  rw [← add_zero (moment _ _),← hzero,← change_sum]
  have hh' (a) := L.block T a s t hu hr (fun ht' => (hg _ ht').1)
  simp_rw [hh']
  have hd' (a : Key n k) :
      T a * faceSum (L.left a) (L.base a 0) (Mono s) *
        faceSum (right a) (L.base a 1) (Mono t) = if a = (i,col t ht) then T a else 0 := by
    rcases bit (T a) with hz|ho
    · simp [hz]
    rw [face_exact _ (by rw [hs,L.left_size])]
    by_cases hl : L.left a = s
    · have ha : a.1 = i := L.row.injective (Subtype.ext hl)
      have hd'' : t.card ≤ (right a).card := by change t.card ≤ (Layout.right a).card; rw [(hg _ ho).2,ha]; exact hd
      rw [ite_eq_left hl,face_exact _ hd'',mul_one]
      by_cases hq : right a = t
      · have hkey : a = (i,col t ht) := Prod.ext ha (Subtype.ext hq)
        rw [ite_eq_left hq,ite_eq_left hkey,mul_one]
      · rw [ite_eq_right hq,ite_eq_right (show a ≠ (i,col t ht) by rintro rfl; exact hq rfl),mul_zero]
    · rw [ite_eq_right hl,ite_eq_right (show a ≠ (i,col t ht) by rintro rfl; exact hl rfl),mul_zero,zero_mul]
  simp_rw [hd']
  simp

end Plan

namespace Plan
variable (L : Plan n r k)
def family := L.perm (prescription n k)
def backward := L.inverse (prescription n k)

def blockRead (d : ℕ) : Word (Cube n) →+ Wedge (Ext n) (2*k) d where
  toFun f := (wedgeBits n k d).symm fun s => (fieldBits n).symm
    (fun j => moment (L.test (s.val,j)) f)
  map_zero' := by simp; ext s; exact map_zero _
  map_add' f g := by
    apply (wedgeBits n k d).injective
    simp only [map_add,LinearEquiv.apply_symm_apply]
    ext s
    apply (fieldBits n).injective
    simp; rfl

theorem read_bit (s : Layer (Fin (2*k)) d) (j) (f) :
    fieldBits n (wedgeBits n k d (L.blockRead d f) s) j = moment (L.test (s.val,j)) f := by
  simp [blockRead]

private theorem same_entry (s : Finset (Fin (2*k))) (t : Finset (Fin n))
    (hs : s.card = d) (ht : t.card = d) (he : t.card = s.card) (j : Fin (width n)) :
    fieldBits n (wedgeBits n k s.card (column n k ⟨t,he⟩) ⟨s,rfl⟩) j =
    fieldBits n (wedgeBits n k d (column n k ⟨t,ht⟩) ⟨s,hs⟩) j := by subst d; rfl

theorem realizes (hr : 0 < r) (hd : d ≤ k) :
    Reads (coords L.family) (liftF L.family k) (d+1) (L.blockRead (d+1)) := by
  constructor
  · intro t ht
    apply Track67.Layout.wedge_ext
    intro s j
    have hs : s.val.card = d+1 := s.property
    rw [read_bit,family,L.triangular hr _ prescription_graded _ _ (by omega)
      (by change t.card ≤ s.val.card; omega)]
    rw [map_zero,Pi.zero_apply,map_zero,Pi.zero_apply]
    rcases bit (prescription n k ((s.val,j),col t (by omega))) with hz|ho
    · exact hz
    · have he : t.card = s.val.card := (prescription_graded _ ho).2; omega
  · intro t
    rw [← column_eq]
    apply Track67.Layout.wedge_ext
    intro s j
    have hs : s.val.card = d+1 := s.property
    have ht : t.val.card = d+1 := t.property
    rw [read_bit,family,L.triangular hr _ prescription_graded _ _ (by omega)
      (by change t.val.card ≤ s.val.card; omega)]
    have he : t.val.card = s.val.card := by omega
    simp only [prescription,col]
    erw [dite_eq_left (show 0 < t.val.card by omega),dite_eq_left he]
    exact same_entry s.val t.val hs ht he j

theorem detects (hr : 0 < r) : Track67.Layout.Detects L.family r k := by
  intro f hf hz
  apply exterior_detect (moore_preserves (sample L.family) (sample_faithful _) (2*k))
    le_rfl (by have := L.pos; omega) hf
  intro d hd
  refine ⟨L.blockRead (d+1),L.realizes hr hd,?_⟩
  apply Track67.Layout.wedge_ext
  intro s j
  rw [read_bit,map_zero,Pi.zero_apply,map_zero,Pi.zero_apply]
  exact hz _ (L.row _).property

end Plan

end RhoFloor.Track82
