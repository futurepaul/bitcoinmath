module

public import RhoFloor.Frontier.Track83Randomness
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Order.Interval.Finset.Fin

@[expose] public section
namespace RhoFloor.Track83
open Track73 Finset Matrix
noncomputable section

variable {n : ℕ}

/-- Ordinary row number with the scalar row first. A lower row h is h+1. -/
def rowNo (i : Unit ⊕ Fin n) := i.elim (fun _ => 0) (fun h => h.val+1)

def slots (i : Unit ⊕ Fin n) (j : ℕ) :=
  univ.filter (fun h : Fin n => rowNo i ≤ h.val ∧ h.val < j)

private theorem slot_map (i : Unit ⊕ Fin n) (j : ℕ) (hj : j ≤ n) :
    (slots i j).map Fin.valEmbedding = Ico (rowNo i) j := by
  ext h
  simp only [slots,mem_map,mem_filter,mem_univ,true_and,mem_Ico,Fin.valEmbedding_apply]
  constructor
  · rintro ⟨p,hp,rfl⟩; exact hp
  intro he
  exact ⟨⟨h,he.2.trans_le hj⟩,he,rfl⟩

theorem slot_count (i : Unit ⊕ Fin n) (j : ℕ) (hj : j ≤ n) :
    (slots i j).card = j-rowNo i := by
  rw [← Nat.card_Ico,← slot_map i j hj,card_map]

theorem last_slot_count (i : Unit ⊕ Fin n) :
    3*(slots i n).card = 3*(n-rowNo i) ∧
    (∑ j ∈ slots i n, (slots i j.val).card) = (n-rowNo i).choose 2 := by
  refine ⟨by rw [slot_count i n le_rfl],?_⟩
  have he (j : Fin n) : (slots i j.val).card = j.val-rowNo i := slot_count i _ j.isLt.le
  simp_rw [he]
  change (∑ x ∈ slots i n, (Fin.valEmbedding x - rowNo i)) = _
  rw [← sum_map (slots i n) Fin.valEmbedding (fun v => v-rowNo i),slot_map i n le_rfl,
    sum_Ico_eq_sum_range]
  simpa using column_sum (n-rowNo i)

variable (t r : RBits n) (a : Matrix Unit Unit F)

private theorem left_entry (i j : Unit ⊕ Fin n) :
    (leftMask r * board t a) i j = board t a i j +
      ∑ h ∈ slots i n, leftMask r i (.inr h) * board t a (.inr h) j := by
  rw [Matrix.mul_apply,Fintype.sum_sum_type,Fintype.sum_unique,slots,sum_filter]
  cases i with
  | inl u =>
    cases u
    simp [leftMask,rowNo]
  | inr p =>
    simp only [leftMask,fromBlocks_apply₂₁,fromBlocks_apply₂₂,Matrix.zero_apply,zero_mul,zero_add]
    rw [← add_sum_erase _ _ (mem_univ p),r.1.property.2,one_mul]
    congr 1
    rw [← add_sum_erase univ _ (mem_univ p)]
    simp only [rowNo,Sum.elim_inr,Nat.not_succ_le_self,false_and,ite_false,zero_add]
    apply sum_congr rfl
    intro h hh
    rcases lt_or_gt_of_ne (mem_erase.mp hh).1 with e|e
    · rw [r.1.property.1 e,zero_mul]; simp
    simp [show p.val+1 ≤ h.val from e]

private theorem unchanged (i : Unit ⊕ Fin n) (j : Fin n) :
    randomized (board t a) r i (.inr j) = (leftMask r * board t a) i (.inr j) := by
  rw [randomized,Matrix.mul_apply,Fintype.sum_sum_type]
  simp [rightMask,Matrix.one_apply]

def products (i : Unit ⊕ Fin n) (j : Fin n) :=
  ∑ h ∈ slots i j.val, leftMask r i (.inr h) * t.1.val h j

theorem regular_entry (i : Unit ⊕ Fin n) (j : Fin n) (hj : rowNo i ≤ j.val) :
    randomized (board t a) r i (.inr j) =
      board t a i (.inr j) + leftMask r i (.inr j) + products t r i j := by
  rw [unchanged,left_entry,add_assoc,products,
    ← add_sum_erase _ _ (show j ∈ slots i n by simp [slots,hj])]
  simp only [board,fromBlocks_apply₂₂,t.1.property.2,mul_one]
  congr 2
  symm
  apply sum_subset
  · intro h hm
    simp [slots] at hm ⊢
    exact ⟨by omega,hm.1⟩
  intro h hm he
  simp [slots] at hm he
  rw [t.1.property.1 (show j < h by omega),mul_zero]

def subdiagTerm (r : RBits n) (i : Unit ⊕ Fin n) :=
  i.elim (fun _ => 0) (fun j => r.2.2 j ())

private theorem right_sum (i : Unit ⊕ Fin n) :
    (∑ j : Fin n, randomized (board t a) r i (.inr j) * r.2.2 j ()) =
      subdiagTerm r i +
      ∑ j ∈ slots i n, randomized (board t a) r i (.inr j) * r.2.2 j () := by
  cases i with
  | inl u => simp [subdiagTerm,slots,rowNo]
  | inr p =>
    rw [random_expansion,← add_sum_erase _ _ (mem_univ p)]
    simp only [subdiagTerm,Sum.elim_inr,board,fromBlocks_apply₂₂,
      (freePart t r).1.property.2,one_mul]
    congr 1
    symm
    apply sum_subset
    · intro j hj
      simp [slots,rowNo] at hj
      simp; omega
    intro j hj he
    simp [slots,rowNo] at he
    have h := (mem_erase.mp hj).1
    rw [(freePart t r).1.property.1 (show j < p by omega),zero_mul]

/-- Each outer slot contributes three quadratic products. Its inner slots
index cubic products. Only the first row lacks a subdiagonal literal. -/
theorem last_entry (i : Unit ⊕ Fin n) :
    randomized (board t a) r i (.inl ()) =
      board t a i (.inl ()) + subdiagTerm r i +
      ∑ j ∈ slots i n, (leftMask r i (.inr j) * t.2.2 j () +
        board t a i (.inr j) * r.2.2 j () + leftMask r i (.inr j) * r.2.2 j () +
        products t r i j * r.2.2 j ()) := by
  have e : randomized (board t a) r i (.inl ()) =
      (leftMask r * board t a) i (.inl ()) +
      ∑ j : Fin n, randomized (board t a) r i (.inr j) * r.2.2 j () := by
    conv_lhs => rw [randomized,Matrix.mul_apply,Fintype.sum_sum_type]
    simp_rw [unchanged]
    simp [rightMask]
  rw [e,left_entry,right_sum]
  have hh (j : Fin n) : board t a (.inr j) (.inl ()) = t.2.2 j () := rfl
  simp_rw [hh]
  rw [add_add_add_comm,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [regular_entry t r a i j (mem_filter.mp hj).2.1]
  ring
