module

public import RhoFloor.Frontier.Track100Switch
public import RhoFloor.Frontier.Track100Directional

@[expose] public section
noncomputable section
open Finset Module
namespace RhoFloor.Track100

variable {R : ℕ} {K : Type} [Field K]

def orderAt (i : Fin R) := 4*R-2-2*i.val

abbrev Slots (I : Finset (Fin R)) := Σ i : I, Fin (orderAt i.val)

def switched {I : Finset (Fin R)} (x : Fin R → K) (v : Slots I → Fin R → K)
    (a : Slots I → Bool) := x + ∑ i, if a i then v i else 0

def baseFactors (J : Finset (Fin R)) (x : Fin R → K) (j : Slots J) :=
  x j.1.val ^ (2^j.2.val)

theorem powered (J : Finset (Fin R)) (x : Fin R → K) :
    (∏ j : Slots J, baseFactors J x j) = ∏ i ∈ J, x i ^ (2^orderAt i-1) := by
  rw [Fintype.prod_sigma]
  conv_rhs => rw [← prod_attach]
  rw [attach_eq_univ]
  apply prod_congr rfl
  intro i _
  simp only [baseFactors,prod_pow_eq_pow_sum]
  have e := geom_sum_mul_add (1:ℕ) (orderAt i.val)
  rw [mul_one,show (1:ℕ)+1 = 2 by rfl] at e
  rw [Fin.sum_univ_eq_sum_range (fun j => (2:ℕ)^j)]
  congr 1
  omega

variable [CharP K 2] {I J : Finset (Fin R)}

private theorem linear_factors (x : Fin R → K) (v : Slots I → Fin R → K)
    (a : Slots I → Bool) (j : Slots J) :
    baseFactors J (switched x v a) j = baseFactors J x j +
      ∑ i, if a i then baseFactors J (v i) j else 0 := by
  simp only [baseFactors,switched,Pi.add_apply,Finset.sum_apply,← iterateFrobenius_def 2,
    map_add,map_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  split <;> simp

private def slotEquiv (i : I) :
    Fin (orderAt i.val) ≃ {s : Slots I // s.1 = i} where
  toFun j := ⟨⟨i,j⟩,rfl⟩
  invFun s := s.property ▸ s.val.2
  left_inv _ := rfl
  right_inv := by rintro ⟨⟨j,k⟩,rfl⟩; rfl

omit [CharP K 2] in
private theorem triangular (v : Slots I → Fin R → K)
    (early : ∀ i : Slots I, ∀ j < i.1.val, v i j = 0) :
    (Matrix.of (fun i j : Slots I => baseFactors I (v i) j)).det =
      ∏ i : I, (Matrix.of (fun j k : Fin (orderAt i.val) =>
        v ⟨i,j⟩ i.val ^ (2^k.val))).det := by
  let M := Matrix.of (fun i j : Slots I => baseFactors I (v i) j)
  have h : M.BlockTriangular (fun s => s.1) := by
    intro i j lt
    simp [M,baseFactors,early i _ lt]
  rw [h.det_fintype]
  refine prod_congr rfl fun i _ => ?_
  rw [← Matrix.det_submatrix_equiv_self (slotEquiv i)]
  rfl

theorem diagonal_sum (x : Fin R → K) (v : Slots I → Fin R → K)
    (early : ∀ i : Slots I, ∀ j < i.1.val, v i j = 0) :
    (∑ a : Slots I → Bool, ∏ j, baseFactors I (switched x v a) j) =
      ∏ i : I, (Matrix.of (fun j k : Fin (orderAt i.val) =>
        v ⟨i,j⟩ i.val ^ (2^k.val))).det := by
  rw [← triangular v early,← switch_det (baseFactors I x)]
  simp only [linear_factors,Matrix.of_apply]


private theorem capacity_sum (I : Finset (Fin R)) (w : Fin R → ℝ) :
    (∑ i : Slots I, w i.1.val) = ∑ i ∈ I, (orderAt i : ℝ)*w i := by
  rw [Fintype.sum_sigma]
  conv_rhs => rw [← sum_attach]
  simp

private theorem missing_weights (hr : 2 ≤ R) (same : I.card = J.card)
    (a : Fin R) (ha : a ∈ I) (out : a ∉ J) :
    ∃ w : Fin R → ℝ, ∃ v : Option (Slots J) → ℝ,
      (∀ j, 0 ≤ v j) ∧ (∀ i, w i ≤ v none) ∧
      (∀ i (j : Slots J), i ≤ j.1.val → w i ≤ v (some j)) ∧
      ∑ j, v j < ∑ i : Slots I, w i.1.val := by
  have lo (i : Fin R) : (2:ℝ)*R ≤ orderAt i := by
    exact_mod_cast (show 2*R ≤ orderAt i by unfold orderAt; omega)
  have low (i : Fin R) : (2:ℝ) < orderAt i := (by exact_mod_cast (show 2 < 2*R by omega) :
    (2:ℝ) < 2*R).trans_le (lo i)
  have high : (orderAt a : ℝ) < 4*R := by
    exact_mod_cast (show orderAt a < 4*R by unfold orderAt; omega)
  let w := fun i => if i = a then 1 / ((orderAt a:ℝ)-2) else 1 / (orderAt i:ℝ)
  let b := max (1 / (2*(R:ℝ))) (1 / ((orderAt a:ℝ)-2))
  let v : Option (Slots J) → ℝ := fun j => j.elim b fun k => 1/(orderAt k.1.val:ℝ)
  have D : (2:ℝ) < orderAt a := low _
  have pos : 0 < (orderAt a:ℝ)-2 := by linarith
  have rp : (0:ℝ) < R := by positivity
  refine ⟨w,v,?_,?_,?_,?_⟩
  · rintro (_|j)
    · exact le_trans (by positivity) (le_max_left ..)
    · change 0 ≤ 1/(orderAt j.1.val:ℝ)
      positivity
  · intro i
    change w i ≤ b
    unfold w
    split
    · exact le_max_right ..
    exact (one_div_le_one_div_of_le (by positivity) (lo i)).trans (le_max_left ..)
  · intro i j le
    change w i ≤ 1/(orderAt j.1.val:ℝ)
    have dp := low j.1.val
    unfold w
    split
    · rename_i h
      subst i
      have ne : a ≠ j.1.val := fun e => out (e.symm ▸ j.1.property)
      have lt : a < j.1.val := lt_of_le_of_ne le ne
      have h : (orderAt j.1.val:ℝ)+2 ≤ orderAt a := by
        exact_mod_cast (show orderAt j.1.val+2 ≤ orderAt a by unfold orderAt; omega)
      exact one_div_le_one_div_of_le (by linarith) (by linarith)
    exact one_div_le_one_div_of_le (by linarith) (by
      exact_mod_cast (show orderAt j.1.val ≤ orderAt i by unfold orderAt; omega))
  · have bill : (∑ j, v j) = b + J.card := by
      rw [Fintype.sum_option]
      change b + (∑ i : Slots J, 1 / (orderAt i.1.val:ℝ)) = _
      rw [capacity_sum J (fun i => 1/(orderAt i:ℝ))]
      have e (i : Fin R) : (orderAt i : ℝ)*(1/orderAt i) = 1 := by
        have := low i
        field_simp
      simp_rw [e]; simp
    have charge (i : Fin R) : (orderAt i : ℝ)*w i =
        1 + if i = a then 2 / ((orderAt a:ℝ)-2) else 0 := by
      unfold w; split
      · subst i; field_simp; ring
      have hi := low i
      field_simp; simp
    have gap : b < 2/((orderAt a:ℝ)-2) := by
      apply max_lt <;> field_simp <;> linarith
    rw [bill,capacity_sum]
    simp_rw [charge]
    rw [sum_add_distrib]
    simp [ha,same]
    linarith


theorem off_diagonal [NeZero R] (hr : 2 ≤ R) (same : I.card = J.card) (ne : I ≠ J)
    (x : Fin R → K) (v : Slots I → Fin R → K)
    (early : ∀ i : Slots I, ∀ j < i.1.val, v i j = 0) :
    (∑ b : Slots I → Bool, switched x v b (∑ i ∈ J, i) *
      ∏ j, baseFactors J (switched x v b) j) = 0 := by
  have sub : ¬I ⊆ J := fun h => ne (eq_of_subset_of_card_le h same.ge)
  obtain ⟨a,ha,out⟩ := not_subset.mp sub
  obtain ⟨w,c,pos,noneBound,cross,gap⟩ := missing_weights hr same a ha out
  let factor (y : Fin R → K) (j : Option (Slots J)) := j.elim (y (∑ i ∈ J,i)) (baseFactors J y)
  let A := Matrix.of fun i j => factor (v i) j
  have edge (i : Slots I) (j) (nz : A i j ≠ 0) : w i.1.val ≤ c j := by
    cases j with
    | none => exact noneBound _
    | some k =>
      apply cross
      by_contra! lt
      exact nz (by simp [A,factor,baseFactors,early i _ lt])
  have lin (b : Slots I → Bool) (j : Option (Slots J)) :
      factor (switched x v b) j = factor x j + ∑ i, if b i then A i j else 0 := by
    cases j with
    | none => simp [factor,switched,A,Finset.sum_apply,ite_apply]
    | some j => exact linear_factors x v b j
  rw [← switch_capacity (factor x) A (fun i => w i.1.val) c pos edge gap]
  simp_rw [← lin,Fintype.prod_option]
  rfl

theorem full_mixed [NeZero R] (hr : 2 ≤ R) (x : Fin R → K) (v : Slots I → Fin R → K)
    (early : ∀ i : Slots I, ∀ j < i.1.val, v i j = 0)
    (fixed : ∀ i, v i (∑ j ∈ I, j) = 0) :
    (∑ b : Slots I → Bool, directionalPolynomial I.card (switched x v b)) =
    x (∑ j ∈ I, j) * ∏ i : I, (Matrix.of (fun j k : Fin (orderAt i.val) =>
        v ⟨i,j⟩ i.val ^ (2^k.val))).det := by
  have pin (b : Slots I → Bool) : switched x v b (∑ j ∈ I, j) = x (∑ j ∈ I, j) := by
    simp [switched,Finset.sum_apply,ite_apply,fixed]
  unfold directionalPolynomial
  simp_rw [← show ∀ (J : Finset (Fin R)) (y : Fin R → K),
      (∏ j : Slots J, baseFactors J y j) = ∏ i ∈ J, y i ^ (2^(4*R-2-2*i.val)-1) from powered]
  rw [sum_comm,sum_eq_single I]
  · simp_rw [pin,← Finset.mul_sum,diagonal_sum x v early]
  · intro J h ne
    exact off_diagonal hr (mem_powersetCard.mp h).2.symm (Ne.symm ne) x v early
  simp

end RhoFloor.Track100
