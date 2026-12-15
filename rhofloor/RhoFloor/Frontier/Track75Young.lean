import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Fintype.Perm
import Mathlib.Order.Interval.Finset.Fin

/-! The dual Jacobi–Trudi formula for the immanant, in principal minors.
A labeling of a diagram can use any finite type of cells. -/
noncomputable section
namespace RhoFloor.Track75
open Finset Matrix
variable {α : Type} [Fintype α] [DecidableEq α] {w h : ℕ}

/-- Left-justified rows. Row order is immaterial. The width parameter is the last index. -/
structure Diagram (α : Type) (w h : ℕ) where
  row : α → Fin h
  col : α → Fin (w+1)
  unique : ∀ i j, row i = row j → col i = col j → i = j
  left : ∀ i j, j ≤ col i → ∃ y, row y = row i ∧ col y = j
  full : ∀ r, ∃ y, row y = r ∧ col y = 0

abbrev Label (α : Type) (w : ℕ) := α → Fin (w+1)

def countCol (c : Label α w) (j : Fin (w+1)) : ℕ := #{x | c x = j}

def compatible (D : Diagram α w h) (σ : Equiv.Perm (Fin (w+1))) (c : Label α w) :=
  ∀ j, countCol c j + j.val = countCol D.col j + (σ j).val

instance (D : Diagram α w h) (σ : Equiv.Perm (Fin (w+1))) (c : Label α w) :
    Decidable (compatible D σ c) := by unfold compatible; infer_instance

def distinctRows (D : Diagram α w h) (c : Label α w) :=
  ∀ i j, D.row i = D.row j → c i = c j → i = j

omit [DecidableEq α] in
theorem first_height (D : Diagram α w h) : countCol D.col 0 = h := by
  let f : {x // D.col x = 0} → Fin h := fun x => D.row x
  have bij : Function.Bijective f := by
    constructor
    · exact fun i j e => Subtype.ext (D.unique i j e (i.property.trans j.property.symm))
    · intro r
      obtain ⟨y,hy,hc⟩ := D.full r
      exact ⟨⟨y,hc⟩,hy⟩
  simpa [Fintype.card_subtype,countCol] using Fintype.card_congr (Equiv.ofBijective f bij)

omit [DecidableEq α] in
private theorem dominance (D : Diagram α w h) (c : Label α w)
    (hd : distinctRows D c) (t : Fin (w+1)) :
    ∑ j ∈ Iic t, countCol c j ≤ ∑ j ∈ Iic t, countCol D.col j := by
  classical
  unfold countCol
  rw [sum_card_fiberwise_eq_card_filter, sum_card_fiberwise_eq_card_filter]
  let long := fun i => ∃ z, D.row z = D.row i ∧ t ≤ D.col z
  have pick : ∀ i, long i → c i ≤ t → ∃ y, D.row y = D.row i ∧ D.col y = c i := by
    rintro i ⟨z,e,hz⟩ hi
    obtain ⟨y,hy,cy⟩ := D.left z (c i) (hi.trans hz)
    exact ⟨y,hy.trans e,cy⟩
  let f (i : α) := if h : long i ∧ c i ≤ t then (pick i h.1 h.2).choose else i
  have aux (i : α) (hi : c i ≤ t) :
      D.row (f i) = D.row i ∧ D.col (f i) ≤ t ∧
      (long i → D.col (f i) = c i) ∧ (¬long i → f i = i) := by
    by_cases hl : long i
    · have e := (pick i hl hi).choose_spec
      simp only [f, dite_eq_left (And.intro hl hi),e.1,e.2]
      exact ⟨trivial,hi,fun _ => trivial,fun h => (h hl).elim⟩
    · have ht : D.col i < t := lt_of_not_ge fun e => hl ⟨i,rfl,e⟩
      simp [f,hl,ht.le]
  apply card_le_card_of_injOn f
  · intro i hi
    simp only [mem_coe,mem_filter,mem_univ,mem_Iic,true_and] at hi ⊢
    exact (aux i hi).2.1
  · intro i hi j hj he
    simp only [mem_coe,mem_filter,mem_univ,mem_Iic,true_and] at hi hj
    obtain ⟨ei,_,ci,fi⟩ := aux i hi
    obtain ⟨ej,_,cj,fj⟩ := aux j hj
    have er := ei.symm.trans ((congrArg D.row he).trans ej)
    have el : long i ↔ long j := by unfold long; rw [er]
    by_cases hl : long i
    · exact hd i j er ((ci hl).symm.trans ((congrArg D.col he).trans (cj (el.mp hl))))
    · exact (fi hl).symm.trans (he.trans (fj (mt el.mpr hl)))

omit [DecidableEq α] in
theorem compatible_identity (D : Diagram α w h) (c : Label α w)
    (σ : Equiv.Perm (Fin (w+1))) (hc : compatible D σ c) (hd : distinctRows D c) :
    σ = 1 := by
  apply Equiv.ext
  intro i
  change σ i = i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have h : ∑ j ∈ Iio i, countCol c j = ∑ j ∈ Iio i, countCol D.col j :=
      Finset.sum_congr rfl fun j hj => by
        have eq := hc j
        rw [ih j (mem_Iio.mp hj)] at eq
        exact Nat.add_right_cancel eq
    have d := dominance D c hd i
    rw [← sum_Iio_add_eq_sum_Iic, ← sum_Iio_add_eq_sum_Iic, h] at d
    have e := hc i
    apply le_antisymm
    · omega
    · exact le_of_not_gt fun lt => (ne_of_lt lt) (σ.injective (ih (σ i) lt))

def minorProduct (c : Label α w) (M : Matrix α α ℚ) :=
  ∏ j, (M.submatrix (fun x : {x // c x = j} => x.val) (fun x => x.val)).det

/-- Dual Jacobi–Trudi expansion with the elementary functions polarized to principal minors. -/
def immanant (D : Diagram α w h) (M : Matrix α α ℚ) :=
  ∑ σ : Equiv.Perm (Fin (w+1)), ((Equiv.Perm.sign σ : ℤ) : ℚ) *
    ∑ c : Label α w, if compatible D σ c then minorProduct c M else 0

theorem immanant_zero (D : Diagram α w h) (M : Matrix α α ℚ) (hr : M.rank < h) :
    immanant D M = 0 := by
  apply sum_eq_zero
  intro σ _
  apply mul_eq_zero_of_right
  apply sum_eq_zero
  intro c _
  split
  · rename_i hc
    apply Finset.prod_eq_zero (Finset.mem_univ 0)
    by_contra nz
    have eq := Matrix.rank_of_det_ne_zero nz
    have le := M.rank_submatrix_le (fun x : {x // c x = 0} => x.val)
      (fun x : {x // c x = 0} => x.val)
    rw [eq, Fintype.card_subtype] at le
    change countCol c 0 ≤ M.rank at le
    have e := hc 0
    rw [first_height,Fin.val_zero] at e
    omega
  · rfl

end RhoFloor.Track75
