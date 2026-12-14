module

public import RhoFloor.Frontier.Track67Mixed

/-!
# Realizing the prescribed exterior coordinates through every tested degree

Paper proofs from cave-math/geometry/reverse/ (commit 00150da).
-/

@[expose] public section
noncomputable section
namespace RhoFloor.Track67
open Finset Module Submodule

variable {n r k d : ℕ}

def Graded (T : Table n k) := ∀ a, T a = 1 →
  0 < (Layout.right a).card ∧ (Layout.right a).card = a.1.1.card

def col (s : Finset (Fin n)) (h : s.card ≤ k+1) : Col n k :=
  ⟨s,mem_filter.mpr ⟨mem_univ _,h⟩⟩

namespace Layout
variable (L : Layout n r k)

def test (i : Row n k) := Mono (L.row i).val

theorem triangular (hr : 0 < r) (T : Table n k) (hg : Graded T)
    (i : Row n k) (t : Finset (Fin n)) (ht : t.card ≤ k+1) (hd : t.card ≤ i.1.card) :
    moment (L.test i) (mon (coords (L.perm T)) t) = T (i,col t ht) := by
  let s := (L.row i).val
  have hs : s.card = r := (L.row i).property
  have hh : s.card + t.card < n := by have := L.window; omega
  have hu : s.card + t.card < U r k := lt_of_lt_of_le (by omega) (width_ge (r+k+2))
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
      have hd'' : t.card ≤ (right a).card := by rw [(hg _ ho).2,ha]; exact hd
      rw [ite_eq_left hl,face_exact _ hd'',mul_one]
      by_cases hq : right a = t
      · have hkey : a = (i,col t ht) := Prod.ext ha (Subtype.ext hq)
        rw [ite_eq_left hq,ite_eq_left hkey,mul_one]
      · rw [ite_eq_right hq,ite_eq_right (show a ≠ (i,col t ht) by rintro rfl; exact hq rfl),mul_zero]
    · rw [ite_eq_right hl,ite_eq_right (show a ≠ (i,col t ht) by rintro rfl; exact hl rfl),mul_zero,zero_mul]
  simp_rw [hd']
  simp

end Layout

abbrev Ext (n : ℕ) := GaloisField 2 (width n)
def insertBits (n : ℕ) := Fin.castLEEmb (width_ge n)

def sample (F : Equiv.Perm (Cube n)) : Word (Cube n) →ₗ[B] Ext n :=
  ((fieldBits n).symm.toLinearMap.comp (padMap (insertBits n))).comp
    (LinearMap.pi (fun i => LinearMap.proj (F.symm (Pi.single i 1))))

theorem sample_at (F : Equiv.Perm (Cube n)) (i : Fin n) :
    sample F (coords F i) = sample (Equiv.refl _) (coords id i) := by
  simp [sample]; congr 1; ext j; simp [LinearMap.pi_apply,coords]

theorem sample_faithful (F : Equiv.Perm (Cube n)) (f : Word (Cube n))
    (hf : f ∈ lin (coords F)) (hz : sample F f = 0) : f = 0 := by
  have hpad : pad (insertBits n) (fun i => f (F.symm (Pi.single i 1))) = 0 :=
    (fieldBits n).symm.injective (hz.trans (map_zero _).symm)
  obtain ⟨c,rfl⟩ := (mem_span_range_iff_exists_fun B).mp hf
  have hc (i) : c i = 0 := by
    have he := congrFun hpad (insertBits n i)
    rw [pad_at] at he
    simpa [coords,Pi.single_apply] using he
  simp [hc]

def liftF (F : Equiv.Perm (Cube n)) (k : ℕ) := moore (sample F) (2*k)

def column (n k : ℕ) (s : Layer (Fin n) d) : Wedge (Ext n) (2*k) d :=
  minorCol (coords id) (liftF (Equiv.refl _) k) s

theorem column_eq (F : Equiv.Perm (Cube n)) (s : Layer (Fin n) d) :
    column n k s = minorCol (coords F) (liftF F k) s := by
  have he : liftF F k ∘ coords F = liftF (Equiv.refl _) k ∘ coords id := by
    ext i; simp [liftF,moore,sample_at]
  rw [column,minorCol,minorCol,he]

def wedgeBits (n k d : ℕ) :=
  ((Pi.basisFun (Ext n) (Fin (2*k))).exteriorPower d).equivFun

/-- In the monomial bases these are precisely binary coordinates of Moore minors. -/
def prescription (n k : ℕ) : Table n k := fun a =>
  let s := a.1.1
  let t := a.2.val
  if _ : 0 < t.card then
    if h : t.card = s.card then
      fieldBits n (wedgeBits n k s.card (column n k ⟨t,h⟩) ⟨s,rfl⟩) a.1.2
    else 0
  else 0

theorem prescription_graded : Graded (prescription n k) := by
  intro a h
  simp only [prescription] at h
  split_ifs at h with hp he
  · exact ⟨hp,he⟩
  · contradiction
  · contradiction

namespace Layout
variable (L : Layout n r k)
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

theorem wedge_ext {x y : Wedge (Ext n) (2*k) d}
    (h : ∀ s j, fieldBits n (wedgeBits n k d x s) j = fieldBits n (wedgeBits n k d y s) j) :
    x = y := (wedgeBits n k d).injective (funext fun s => (fieldBits n).injective (funext (h s)))

private theorem same_entry (s : Finset (Fin (2*k))) (t : Finset (Fin n))
    (hs : s.card = d) (ht : t.card = d) (he : t.card = s.card) (j : Fin (width n)) :
    fieldBits n (wedgeBits n k s.card (column n k ⟨t,he⟩) ⟨s,rfl⟩) j =
    fieldBits n (wedgeBits n k d (column n k ⟨t,ht⟩) ⟨s,hs⟩) j := by subst d; rfl

theorem realizes (hr : 0 < r) (hd : d ≤ k) :
    Reads (coords L.family) (liftF L.family k) (d+1) (L.blockRead (d+1)) := by
  constructor
  · intro t ht
    apply wedge_ext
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
    apply wedge_ext
    intro s j
    have hs : s.val.card = d+1 := s.property
    have ht : t.val.card = d+1 := t.property
    rw [read_bit,family,L.triangular hr _ prescription_graded _ _ (by omega)
      (by change t.val.card ≤ s.val.card; omega)]
    have he : t.val.card = s.val.card := by omega
    simp only [prescription,col]
    erw [dite_eq_left (show 0 < t.val.card by omega),dite_eq_left he]
    exact same_entry s.val t.val hs ht he j

def Detects (F : Equiv.Perm (Cube n)) (r k : ℕ) :=
  ∀ f, Cheap (aff (coords F)) k f →
    (∀ s : Finset (Fin n), s.card = r → moment (Mono s) f = 0) → f ∈ (1 : Space (Cube n))

theorem detects (hr : 0 < r) : Detects L.family r k := by
  intro f hf hz
  apply exterior_detect (moore_preserves (sample L.family) (sample_faithful _) (2*k))
    le_rfl (by have := L.pos; omega) hf
  intro d hd
  refine ⟨L.blockRead (d+1),L.realizes hr hd,?_⟩
  apply wedge_ext
  intro s j
  rw [read_bit,map_zero,Pi.zero_apply,map_zero,Pi.zero_apply]
  exact hz _ (L.row _).property

end Layout

end RhoFloor.Track67
