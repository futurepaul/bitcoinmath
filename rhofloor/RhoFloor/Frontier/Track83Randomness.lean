module

public import RhoFloor.Frontier.Track83IK02
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
namespace RhoFloor.Track83
open Track73 Finset Matrix
open scoped Matrix
noncomputable section

def triangleEquiv (n : ℕ) : Tri n ≃ ((j : Fin n) → Fin j.val → F) where
  toFun t j i := t.val ⟨i.val,lt_trans i.isLt j.isLt⟩ j
  invFun f := ⟨Matrix.of fun i j => if h : i.val < j.val then f j ⟨i.val,h⟩
      else if i = j then 1 else 0, by
    constructor
    · intro i j h
      change j < i at h
      simp [not_lt_of_ge h.le,h.ne']
    intro i
    simp⟩
  left_inv t := by
    apply Subtype.ext
    ext i j
    simp only [of_apply]
    split
    · rfl
    split
    · subst j; exact (t.property.2 _).symm
    exact (t.property.1 (show j < i by omega)).symm
  right_inv f := by
    funext j i; simp only [of_apply,dite_eq_left i.isLt]

theorem column_sum (n : ℕ) : ∑ j ∈ range n, j = n.choose 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih,Nat.choose_succ_succ,Nat.choose_one_right,add_comm]

theorem triple_sum (n : ℕ) : ∑ j ∈ range n, j.choose 2 = n.choose 3 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih,Nat.choose_succ_succ,add_comm]

theorem matrix_randomness (n : ℕ) :
    Nat.card (RBits n) = 2^((n+1).choose 2+n) := by
  classical
  have e : Fintype.card (Tri n) = 2^(n.choose 2) := by
    rw [Fintype.card_congr (triangleEquiv n),Fintype.card_pi]
    simp only [Fintype.card_fun,Fintype.card_fin,F,ZMod.card,Finset.prod_pow_eq_pow_sum]
    rw [← column_sum,← Fin.sum_univ_eq_sum_range]
  have row : Fintype.card (Matrix Unit (Fin n) F) = 2^n := by
    change Fintype.card (Unit → Fin n → F) = _
    simp [F,ZMod.card]
  have col : Fintype.card (Matrix (Fin n) Unit F) = 2^n := by
    change Fintype.card (Fin n → Unit → F) = _
    simp [F,ZMod.card]
  rw [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_prod,e,row,col,
    ← pow_add,← pow_add,Nat.choose_succ_succ,Nat.choose_one_right]
  change 2^(n.choose 2+(n+n)) = (2:ℕ)^(n+n.choose 2+n)
  congr 1
  omega

/-- Number of extra XOR gates forced by a connected mask tree. -/
theorem tree_slots (m l x : ℕ) (h : 1 ≤ m+x) :
    2*(m+x-1)+l ≤ m+3*x ↔ m+l-2 ≤ x := by omega

def splits (m l : ℕ) := m+(m+l-2)-1

def regularMasks (n : ℕ) := ∑ j ∈ range n, ∑ t ∈ range (j+1), splits t 2

def lastMasks (n : ℕ) := ∑ t ∈ range (n+1),
  splits (3*t+t.choose 2) (if t = n then 1 else 2)

def aikBits (k : ℕ) := 4*k.choose 3 + 6*k.choose 2 + k - 2

theorem monomial_census (n : ℕ) :
    (∑ t ∈ range (n+1), t.choose 2) = (n+1).choose 3 ∧
    (∑ j ∈ range n, ∑ t ∈ range (j+1), t) + (∑ t ∈ range (n+1), 3*t) =
      (n+1).choose 3 + 3*(n+1).choose 2 := by
  refine ⟨triple_sum _,?_⟩
  rw [← Finset.mul_sum,column_sum]
  simp_rw [column_sum]
  have h : (∑ j ∈ range n, (j+1).choose 2) = (n+1).choose 3 := by
    rw [← triple_sum,sum_range_succ']; simp
  rw [h]

private theorem regular_sum (n : ℕ) :
    regularMasks n + n.choose 2 = 2*(n+1).choose 3 := by
  have h (j : ℕ) : (∑ t ∈ range (j+1), splits t 2) + j = 2*(j+1).choose 2 := by
    rw [← column_sum,Finset.mul_sum,sum_range_succ',sum_range_succ']
    simp only [splits,Nat.add_sub_cancel,Nat.zero_add,add_zero,mul_zero,
      Nat.sub_eq_zero_of_le (by decide : 0 ≤ 1)]
    have hj : j = ∑ _ ∈ range j, 1 := by simp
    conv_lhs => rhs; rw [hj]
    rw [← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by omega
  rw [regularMasks,← column_sum,← sum_add_distrib]
  simp_rw [h,← Finset.mul_sum]
  rw [← triple_sum,sum_range_succ']
  simp

private theorem last_sum (n : ℕ) (hn : 0 < n) :
    lastMasks n + n + 1 = 6*(n+1).choose 2 + 2*(n+1).choose 3 := by
  let f (t : ℕ) := splits (3*t+t.choose 2) (if t = n then 1 else 2)
  have he (t : ℕ) (ht : t ∈ range (n+1)) :
      f t + (if t = 0 then 0 else 1) + (if t = n then 1 else 0) =
      6*t + 2*t.choose 2 := by
    unfold f splits
    by_cases h : t = 0
    · subst t; simp [hn.ne]
    split_ifs <;> omega
  have e := sum_congr rfl he
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← Finset.mul_sum,
    ← Finset.mul_sum,column_sum,triple_sum] at e
  have h : (∑ t ∈ range (n+1), if t = 0 then 0 else 1) = n := by
    rw [sum_range_succ']; simp
  rw [h] at e
  simpa only [lastMasks,f,sum_ite_eq',mem_range,Nat.lt_succ_self,ite_true] using e

theorem aik_count (n : ℕ) (hn : 0 < n) :
    (n+1).choose 2+n + regularMasks n + lastMasks n = aikBits (n+1) := by
  have h := regular_sum n
  have k := last_sum n hn
  have e : (n+1).choose 2 = n+n.choose 2 := by rw [Nat.choose_succ_succ,Nat.choose_one_right]
  unfold aikBits
  omega

theorem aik_cubic (k : ℕ) (hk : 2 ≤ k) :
    3*aikBits k + 2*k + 6 = 2*k^3+3*k^2 := by
  have h (n : ℕ) : 2*n.choose 2+n = n^2 := by
    induction n with
    | zero => decide
    | succ n ih => rw [Nat.choose_succ_succ,Nat.choose_one_right]; nlinarith
  have j (n : ℕ) : 6*n.choose 3 + 3*n^2 = n^3+2*n := by
    induction n with
    | zero => decide
    | succ n ih => rw [Nat.choose_succ_succ]; nlinarith [h n]
  unfold aikBits
  have := h k
  have := j k
  omega
