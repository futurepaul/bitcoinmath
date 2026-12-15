module

public import RhoFloor.Frontier.Track81Cross

@[expose] public section
namespace RhoFloor.Track81
open Track73 Track73.Atlas
noncomputable section

open Finset
variable {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]

omit [DecidableEq J] in
private theorem pile_square (a : J → I) (w : J → ℚ) (k : I → ℚ) :
    ∑ v, (pile a v w)^2 / k v =
      ∑ i, ∑ j, if a i = a j then w i * w j / k (a i) else 0 := by
  simp only [pile,sq,Finset.sum_mul,Finset.mul_sum,div_eq_mul_inv]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_eq_single (a i)]
  · by_cases h : a i = a j <;> simp [h,Ne.symm,mul_comm]
  · intro v _ hv; simp [Ne.symm hv]
  simp

omit [DecidableEq J] in
private theorem pile_diag (a : J → I) (k : I → ℚ) (hk : ∀ v, deg a v ≤ k v)
    (hp : ∀ v, 0 < k v) : ∑ i, 1/k (a i) ≤ Fintype.card I := by
  rw [← pile_all a]
  calc
    _ ≤ ∑ v, deg a v / k v := by
      apply sum_le_sum
      intro v _
      simp only [deg,pile,div_eq_mul_inv,Finset.sum_mul]
      apply sum_le_sum
      intro i _
      split <;> simp_all only [zero_mul,le_refl]
    _ ≤ _ := by simpa using sum_le_sum (s := univ) fun v _ => (div_le_one (hp v)).mpr (hk v)

def edgeValue (a b c : J → I) (w : J → ℚ) (k : I → ℚ) (s : Cube J) (x : Cube I) :=
  ∑ e, crossWeight a w k e * phase s ((doubles J).lab e) *
    ((sign (x (b e.1)) * sign (x (b e.2))) * (sign (x (c e.1)) * sign (x (c e.2))))

theorem kikuchi_square (a b c : J → I) (w : J → ℚ) (k : I → ℚ) (hk : ∀ v, deg a v ≤ k v)
    (hp : ∀ v, 0 < k v) (hw : ∀ i, |w i| ≤ 1) (s : Cube J) (x : Cube I) :
    (cubicSum a b c w s x)^2 ≤ (∑ v, k v) * (Fintype.card I + edgeValue a b c w k s x) := by
  let y i := w i * sign (s i) * (sign (x (b i)) * sign (x (c i)))
  have he : cubicSum a b c w s x = ∑ v, sign (x v) * pile a v y := by
    unfold cubicSum pile
    simp only [Finset.mul_sum,mul_ite,mul_zero]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    simp [y]; ring
  rw [he]
  calc
    _ ≤ (∑ v, k v) * ∑ v, (pile a v y)^2 / k v := by
      apply sum_sq_le_sum_mul_sum_of_sq_le_mul
      · exact fun i _ => (hp i).le
      · exact fun i _ => div_nonneg (sq_nonneg _) (hp i).le
      intro i _
      rw [mul_pow,sign_square,one_mul,mul_div_cancel₀ _ (hp i).ne']
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (sum_nonneg fun i _ => (hp i).le)
      apply le_trans _ (add_le_add_left (pile_diag a k hk hp) _)
      rw [pile_square,edgeValue,Fintype.sum_prod_type,← sum_add_distrib]
      apply sum_le_sum
      intro i _
      have eq : 1 / k (a i) = ∑ j : J, if j = i then 1 / k (a j) else 0 := by simp
      rw [eq]
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro j _
      by_cases h : i = j
      · subst j
        have hu := pow_le_pow_left₀ (abs_nonneg _) (hw i) 2
        rw [sq_abs,one_pow] at hu
        have hy : y i * y i = w i ^ 2 := by simp [← sq,y,mul_pow,sign_square]
        simpa [crossWeight,hy] using div_le_div_of_nonneg_right hu (hp (a i)).le
      by_cases ha : a i = a j
      · simp [crossWeight,doubles,phase,h,ha,y,Ne.symm h]
        exact le_of_eq (by ring)
      simp [crossWeight,ha,h,Ne.symm h]
