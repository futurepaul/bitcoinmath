module

public import RhoFloor.Frontier.Track66Reversible
@[expose] public section
namespace RhoFloor.Track66
open Matrix Finset
open scoped Matrix
noncomputable section

open Track57 Track60

variable {m l q r : ℕ} {E : Type} [Fintype E] [DecidableEq E]
abbrev Level (m l : ℕ) := {S : Finset (Fin m) // S.card = l}

def bits (S : Finset (Fin m)) : Dial m := fun i => if i ∈ S then 1 else 0

def EvenCoverGirth (H : E → Finset (Fin m)) (g : ℕ) :=
  ∀ F : Finset E, F.card ≤ g → ∑ e ∈ F, bits (H e) = 0 → F = ∅

def kikuchi (H : E → Finset (Fin m)) (w : E → ℝ) (l : ℕ) :
    Matrix (Level m l) (Level m l) ℝ :=
  of fun x y => ∑ e, if bits x.val + bits y.val = bits (H e) then w e else 0

def sgn (x : ℝ) : ℝ := if x < 0 then -1 else 1

private theorem sgn_abs (x : ℝ) : sgn x * x = |x| := by
  unfold sgn
  split
  · next h => rw [neg_one_mul, abs_of_neg h]
  next h => rw [one_mul, abs_of_nonneg (le_of_not_gt h)]

omit [Fintype E] in
private theorem toggle (H : E → Finset (Fin m)) (w : E → ℝ) (e : E) (F : Finset E) :
    ∃ U : Finset E, U.card ≤ F.card+1 ∧
      (∑ j ∈ U, bits (H j)) = bits (H e) + ∑ j ∈ F, bits (H j) ∧
      (∏ j ∈ U, sgn (w j)) = sgn (w e) * ∏ j ∈ F, sgn (w j) := by
  by_cases he : e ∈ F
  · refine ⟨F.erase e, by rw [card_erase_of_mem he]; omega, ?_, ?_⟩
    · conv_rhs => rw [← add_sum_erase F _ he, ← add_assoc, twice_zero, zero_add]
    conv_rhs =>
      rw [← mul_prod_erase F _ he, ← mul_assoc, show sgn (w e) * sgn (w e) = 1 by
        unfold sgn; split <;> norm_num, one_mul]
  exact ⟨insert e F, (card_insert_of_notMem he).le, sum_insert he, prod_insert he⟩

/-- Carry the set of edges of odd multiplicity along a walk. -/
theorem kikuchi_walk (H : E → Finset (Fin m)) (w : E → ℝ) (d : Level m l → ℝ)
    (hg : EvenCoverGirth H q) (n : ℕ) (x y : Level m l) (F : Finset E)
    (hc : F.card + n ≤ q) (hf : ∑ j ∈ F, bits (H j) = bits x.val + bits y.val) :
    (∏ j ∈ F, sgn (w j)) * ((normalizeBy d (kikuchi H w l))^n) x y =
      ((normalizeBy d (kikuchi H (fun e => |w e|) l))^n) x y := by
  induction n generalizing x F with
  | zero =>
    by_cases h : x = y
    · subst y
      rw [twice_zero] at hf
      rw [hg F (by omega) hf, prod_empty, one_mul, pow_zero, pow_zero]
    simp [h]
  | succ n ih =>
    rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
    apply sum_congr rfl
    intro z _
    have entry (u : E → ℝ) : normalizeBy d (kikuchi H u l) x z =
        (d x)⁻¹ * ∑ e, if bits x.val + bits z.val = bits (H e) then u e else 0 := rfl
    rw [entry, entry]
    simp only [Finset.mul_sum, Finset.sum_mul]
    apply sum_congr rfl
    intro e _
    split
    · next he =>
      obtain ⟨U,hu,hs,hp⟩ := toggle H w e F
      have hsy : ∑ j ∈ U, bits (H j) = bits z.val + bits y.val := by
        rw [hs, ← he, hf, add_add_add_comm, twice_zero, zero_add]
      have hh := ih z U (by omega) hsy
      rw [hp] at hh
      rw [← hh, ← sgn_abs (w e)]
      unfold sgn
      split <;> ring
    simp

omit [Fintype E] [DecidableEq E] in
private theorem bits_split (S : Finset (Fin m)) (hS : S.card = 4)
    (hl : 2 ≤ l) (hm : l+2 ≤ m) :
    ∃ x y : Level m l, bits x.val + bits y.val = bits S := by
  obtain ⟨T,ht,htc⟩ := exists_subset_card_eq (s := S) (n := 2) (by omega)
  obtain ⟨U,hu,huc⟩ := exists_subset_card_eq (s := Sᶜ) (n := l-2)
    (by rw [card_compl, Fintype.card_fin]; omega)
  have hdis : Disjoint S U := disjoint_left.mpr fun i hi hj => mem_compl.mp (hu hj) hi
  have hx : (T ∪ U).card = l := by
    rw [card_union_of_disjoint (hdis.mono_left ht)]; omega
  have hy : (S \ T ∪ U).card = l := by
    rw [card_union_of_disjoint (hdis.mono_left sdiff_subset), card_sdiff_of_subset ht]; omega
  refine ⟨⟨_,hx⟩,⟨_,hy⟩,?_⟩
  funext i
  change bits (T ∪ U) i + bits (S \ T ∪ U) i = bits S i
  by_cases hi : i ∈ S
  · have hn := disjoint_left.mp hdis hi
    by_cases hj : i ∈ T <;> simp [bits,hi,hn,hj]
  have hn : i ∉ T := fun h => hi (ht h)
  simp [bits,hi,hn,twice_zero]

theorem kikuchi_evenCoverGirth_trace_invariance_ge_one
    (H : E → Finset (Fin m)) (hH : ∀ e, (H e).card = 4) (hg : EvenCoverGirth H (2*q))
    (hl : 2 ≤ l) (hm : l+2 ≤ m) (_hr : 1 ≤ r) (hrq : r ≤ q)
    (w : E → ℝ) (hw : w ≠ 0) :
    let U := kikuchi H (fun e => |w e|) l
    let d := degree U
    ((normalizeBy d (kikuchi H w l))^(2*r)).trace = ((normalizeBy d U)^(2*r)).trace ∧
      1 ≤ ((normalizeBy d U)^(2*r)).trace := by
  intro U d
  have hn (i j) : 0 ≤ U i j := by
    apply sum_nonneg
    intro e _
    split
    · exact abs_nonneg _
    exact le_rfl
  constructor
  · apply sum_congr rfl
    intro i _
    simpa only [prod_empty,one_mul,diag_apply] using kikuchi_walk H w d hg (2*r) i i ∅
      (by simp; omega) (by rw [sum_empty, twice_zero])
  apply normalized_trace _ hn
  · intro i j
    exact sum_congr rfl fun _ _ => by rw [add_comm (bits i.val)]
  obtain ⟨e,he⟩ := Function.ne_iff.mp hw
  obtain ⟨x,y,hxy⟩ := bits_split _ (hH e) hl hm
  refine ⟨x,y,?_⟩
  unfold U kikuchi
  rw [of_apply]
  apply lt_of_lt_of_le _ (single_le_sum _ (mem_univ e))
  · rw [ite_eq_left hxy]
    exact abs_pos.mpr he
  intro i _
  split
  · exact abs_nonneg _
  exact le_rfl
