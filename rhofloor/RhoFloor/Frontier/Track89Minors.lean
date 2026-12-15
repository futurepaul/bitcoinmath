module

public import RhoFloor.Frontier.Track89Calculus

@[expose] public section
namespace RhoFloor.Track89
open Matrix MvPolynomial Finset
open scoped Matrix
noncomputable section

variable {m n r s : ℕ} {σ : Type}

def uvMinor (U : Matrix (Fin m) (Fin r) (Polynomial σ)) (I : Fin s → Fin m)
    (K : Fin s → Fin r) := (U.submatrix I K).det

theorem minor_degree (U : Matrix (Fin m) (Fin r) (Polynomial σ))
    (h : ∀ i k, (U i k).totalDegree ≤ 1) (I : Fin s → Fin m) (K : Fin s → Fin r) :
    (uvMinor U I K).totalDegree ≤ s := by
  induction s with
  | zero => simp [uvMinor]
  | succ s ih =>
    have e : -(1 : Polynomial σ) = 1 := neg_eq_of_add_eq_zero_left (binary_cancel _)
    rw [uvMinor,det_succ_column_zero]
    apply totalDegree_finsetSum_le
    intro i _
    rw [e,one_pow,one_mul,submatrix_submatrix]
    exact (totalDegree_mul _ _).trans ((Nat.add_le_add (h _ _) (ih _ _)).trans (by omega))

def prepend {α : Type} (a : α) (f : Fin s → α) : Fin (s+1) → α :=
  Fin.cons a f

theorem expand_minor (U : Matrix (Fin m) (Fin r) (Polynomial σ))
    (I : Fin (s+1) → Fin m) (K : Fin s → Fin r) (k : Fin r) :
    uvMinor U I (prepend k K) =
    ∑ i, U (I i) k * uvMinor U (I ∘ i.succAbove) K := by
  have e : -(1 : Polynomial σ) = 1 := neg_eq_of_add_eq_zero_left (binary_cancel _)
  rw [uvMinor,det_succ_column_zero]
  simp only [e,one_pow,one_mul,submatrix_apply,prepend,Fin.cons_zero,
    submatrix_submatrix,Function.comp_def,Fin.cons_succ,uvMinor]

private theorem long_minor (U : Matrix (Fin m) (Fin r) (Polynomial σ))
    (I : Fin s → Fin m) (K : Fin s → Fin r) (h : r < s) : uvMinor U I K = 0 := by
  obtain ⟨i,j,hne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt K (by simpa using h)
  exact det_zero_of_column_eq hne (fun _ => by simp [e])

def newColumn (m r : ℕ) (b : Fin n → Bit) (k : Fin r) : Polynomial (Slots m n r) :=
  ∑ j, rightVars m n r k j * C (b j)

private theorem column_degree (b : Fin n → Bit) (k : Fin r) :
    (newColumn m r b k).totalDegree ≤ 1 := by
  apply totalDegree_finsetSum_le
  intro j _
  apply (totalDegree_mul _ _).trans
  simp [rightVars]

def rowForm (Y : Matrix (Fin m) (Fin n) Bit) (r : ℕ) (b : Fin n → Bit) (i : Fin m) :=
  C ((Y *ᵥ b) i) + ∑ k, leftVars m n r i k * newColumn m r b k

private theorem form_degree (Y : Matrix (Fin m) (Fin n) Bit) (b : Fin n → Bit) (i : Fin m) :
    (rowForm Y r b i).totalDegree ≤ 2 := by
  apply (totalDegree_add _ _).trans
  refine max_le (by simp) (totalDegree_finsetSum_le fun k _ => ?_)
  apply (totalDegree_mul _ _).trans
  have h := column_degree (m := m) b k
  simpa [leftVars] using Nat.add_le_add_left h 1

private theorem derived_form (Y : Matrix (Fin m) (Fin n) Bit) (b : Fin n → Bit) (i : Fin m) :
    PC (uvSystem r Y) (r+2) (rowForm Y r b i) := by
  have e : rowForm Y r b i =
      ∑ j, ((leftVars m n r * rightVars m n r) i j + C (Y i j)) * C (b j) := by
    simp only [rowForm,newColumn,mulVec,dotProduct,map_sum,map_mul,
      Matrix.mul_apply,add_mul,Finset.mul_sum,Finset.sum_mul,sum_add_distrib,mul_assoc]
    rw [sum_comm,add_comm]
  rw [e]
  apply pc_sum
  intro j _
  have hd : ((leftVars m n r * rightVars m n r) i j + C (Y i j)).totalDegree ≤ 2 := by
    rw [Matrix.mul_apply]
    apply (totalDegree_add _ _).trans
    refine max_le (totalDegree_finsetSum_le fun k _ => ?_) (by simp)
    apply (totalDegree_mul _ _).trans
    simp [leftVars,rightVars]
  exact pc_multiply (.initial ⟨i,j,rfl⟩ (by omega)) _ (by rw [totalDegree_C]; omega)

theorem descent_identity (Y : Matrix (Fin m) (Fin n) Bit) (b : Fin n → Bit)
    (I : Fin s → Fin m) (K : Fin s → Fin r) (j : Fin m)
    (hj : (Y *ᵥ b) j = 1) (hi : ∀ i, (Y *ᵥ b) (I i) = 0) :
    let J := prepend j I
    let U := leftVars m n r
    (∑ i, rowForm Y r b (J i) * uvMinor U (J ∘ i.succAbove) K) =
      uvMinor U I K + ∑ k, uvMinor U J (prepend k K) * newColumn m r b k := by
  intro J U
  simp only [rowForm,add_mul,Finset.sum_mul,sum_add_distrib]
  congr 1
  · rw [Fin.sum_univ_succ]
    simp only [J,prepend,Fin.cons_zero,Fin.cons_succ,hj,hi,map_zero,map_one,one_mul,
      zero_mul,sum_const_zero,add_zero,Fin.succAbove_zero,Function.comp_def]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [expand_minor,Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  exact mul_right_comm _ _ _

theorem minor_descent (Y : Matrix (Fin m) (Fin n) Bit) (hr : r < Y.rank)
    (I : Fin s → Fin m) (K : Fin s → Fin r) :
    PC (uvSystem r Y) (r+2) (uvMinor (leftVars m n r) I K) := by
  suffices h : ∀ t : ℕ, ∀ s : ℕ, r < s+t → ∀ (I : Fin s → Fin m) (K : Fin s → Fin r),
      PC (uvSystem r Y) (r+2) (uvMinor (leftVars m n r) I K) from h (r+1) s (by omega) I K
  intro t
  induction t with
  | zero =>
    intro s hs I K
    rw [long_minor _ _ _ (by omega)]
    exact .zero
  | succ t ih =>
    intro s hs I K
    by_cases hl : r < s
    · rw [long_minor _ _ _ hl]; exact .zero
    obtain ⟨b,j,hj,hi⟩ := missing_column Y (by omega) I
    have hu (a k) : (leftVars m n r a k).totalDegree ≤ 1 := by simp [leftVars]
    apply pc_clear (q := ∑ k, uvMinor (leftVars m n r) (prepend j I) (prepend k K) * newColumn m r b k)
    · rw [← descent_identity Y b I K j hj hi]
      apply pc_sum
      intro i _
      apply pc_multiply (derived_form _ _ _)
      exact (Nat.add_le_add (form_degree _ _ _) (minor_degree _ hu _ _)).trans (by omega)
    apply pc_sum
    intro k _
    apply pc_multiply (ih (s+1) (by omega) _ _)
    exact (Nat.add_le_add (minor_degree _ hu _ _) (column_degree _ _)).trans (by omega)

theorem pc_upper (Y : Matrix (Fin m) (Fin n) Bit) (hr : r < Y.rank) :
    PC (uvSystem r Y) (r+2) 1 := by
  simpa [uvMinor] using minor_descent Y hr (s := 0) Fin.elim0 Fin.elim0
