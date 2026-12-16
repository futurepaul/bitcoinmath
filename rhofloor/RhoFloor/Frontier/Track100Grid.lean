module

public import RhoFloor.Frontier.Track100Restricted
public import Mathlib.Combinatorics.Nullstellensatz
public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.LinearAlgebra.Vandermonde

@[expose] public section
noncomputable section
open Finset MvPolynomial Matrix
namespace RhoFloor.Track100

variable {t R : ℕ}

private theorem perm_coeff (d v : Fin t →₀ ℕ) (n : ℕ)
    (deg : d.degree = v.degree + n) :
    (∏ i, ((d i).factorial : ZMod R)) *
      (((∑ i, X i : MvPolynomial (Fin t) (ZMod R)) ^ n) * monomial v 1).coeff d =
    (n.factorial : ZMod R) * ∏ i, ((d i).descFactorial (v i) : ZMod R) := by
  rw [coeff_mul_monomial']
  split
  next le =>
    have eq : ∑ i, (d-v) i = n := by
      have h := congrArg Finsupp.degree (tsub_add_cancel_of_le le)
      rw [map_add] at h
      rw [← Finsupp.degree_eq_sum]
      omega
    rw [coeff_sum_X_pow_of_fintype,Finsupp.sum_fintype _ _ (by simp),ite_eq_left eq,mul_one,
      Finsupp.multinomial_eq_of_support_subset (subset_univ _)]
    have a := Nat.multinomial_spec univ (d-v)
    rw [eq] at a
    have b : ∏ i, (d i).factorial =
        (∏ i, ((d-v) i).factorial) * ∏ i, (d i).descFactorial (v i) := by
      rw [← prod_mul_distrib]
      exact prod_congr rfl fun i _ => (Nat.factorial_mul_descFactorial (le i)).symm
    rw [← Nat.cast_prod,b,← a,← Nat.cast_prod]
    push_cast
    ring
  next h =>
    obtain ⟨i,ne⟩ := not_forall.mp (show ¬∀ i, v i ≤ d i from h)
    have zero := Nat.descFactorial_eq_zero_iff_lt.mpr (not_le.mp ne)
    rw [prod_eq_zero (s := univ) (f := fun j => ((d j).descFactorial (v j) : ZMod R))
      (mem_univ i) (by rw [zero,Nat.cast_zero]),mul_zero,mul_zero]

private theorem perm_degree (σ : Equiv.Perm (Fin t)) :
    (Finsupp.indicator univ (fun i _ => (σ i).val)).degree = t*(t-1)/2 := by
  rw [Finsupp.degree_eq_sum]
  simp only [Finsupp.indicator_of_mem (mem_univ _)]
  rw [Equiv.sum_comp σ Fin.val,Fin.sum_univ_eq_sum_range (fun i => i),sum_range_id]

/-- Expand the transposed determinant to put one permutation exponent
on each fixed variable. The denominator-cleared coefficient is another
Vandermonde determinant, evaluated in the falling factorial basis. -/
theorem grid_coefficient [Fact R.Prime] (d : Fin t →₀ ℕ) (n : ℕ) (degree : d.degree = t*(t-1)/2+n) :
    let A := Matrix.vandermonde (X : Fin t → MvPolynomial (Fin t) (ZMod R))
    (∏ i, ((d i).factorial : ZMod R)) * (((∑ i, X i)^n) * A.det).coeff d =
      (n.factorial : ZMod R) * (Matrix.vandermonde (fun i => (d i : ZMod R))).det := by
  intro A
  rw [det_eval_matrixOfPolynomials_eq_det_vandermonde (fun i => (d i : ZMod R))
    (fun i => descPochhammer (ZMod R) i) (fun i => descPochhammer_natDegree _ _)
    (fun i => monic_descPochhammer _ _)]
  rw [← det_transpose A,← det_transpose (Matrix.of _),det_apply',det_apply',
    mul_sum,coeff_sum,mul_sum,mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  simp only [transpose_apply,of_apply,A,vandermonde_apply,descPochhammer_eval_eq_descFactorial]
  let v := Finsupp.indicator univ (fun i _ => (σ i).val)
  have deg : d.degree = v.degree+n := by rw [degree,show v.degree = _ from perm_degree σ]
  have value (i) : v i = (σ i).val := Finsupp.indicator_of_mem (mem_univ _) _
  have each := perm_coeff (R := R) d v n deg
  simp_rw [value] at each
  rw [prod_X_pow (fun i => (σ i).val),mul_left_comm _ (Int.cast _),
    ← map_intCast (MvPolynomial.C : ZMod R →+* MvPolynomial (Fin t) (ZMod R)),coeff_C_mul,
    mul_left_comm,each]
  ring


private theorem det_degree [Fact R.Prime] :
    (Matrix.vandermonde (X : Fin t → MvPolynomial (Fin t) (ZMod R))).det.totalDegree ≤ t*(t-1)/2 := by
  rw [← det_transpose, det_apply']
  apply totalDegree_finsetSum_le
  intro σ _
  simp only [transpose_apply,vandermonde_apply]
  rw [prod_X_pow (fun i => (σ i).val),
    ← map_intCast (MvPolynomial.C : ZMod R →+* MvPolynomial (Fin t) (ZMod R))]
  apply (totalDegree_mul ..).trans
  rw [totalDegree_C,zero_add,← perm_degree σ]
  exact totalDegree_monomial_le ..

theorem zero_sum_grid [Fact R.Prime] {H : ℕ} (ht : 0 < t) (htH : t ≤ H)
    (hH : H < R) (room : R-1 ≤ t*(H-t)) (S : Finset (ZMod R)) (size : H ≤ S.card) :
    ∃ x : Fin t → ZMod R, Function.Injective x ∧ (∀ i, x i ∈ S) ∧ ∑ i, x i = 0 := by
  have hp : R.Prime := Fact.out
  obtain ⟨inc,bd,deg⟩ := exponent_choice R t H ht htH room
  let d : Fin t →₀ ℕ := Finsupp.indicator univ (fun i _ => exponent R t i)
  have value (i) : d i = exponent R t i := Finsupp.indicator_of_mem (mem_univ _) _
  have degD : d.degree = t*(t-1)/2+(R-1) := by
    rw [Finsupp.degree_eq_sum]
    simp_rw [value]
    rw [Fin.sum_univ_eq_sum_range]
    omega
  have inj : Function.Injective (fun i => (d i : ZMod R)) := by
    intro i j e
    have h (a : Fin t) := (bd a.val a.isLt).trans hH
    have ev := congrArg ZMod.val e
    simp only [value,ZMod.val_natCast_of_lt (h _)] at ev
    exact Fin.ext (inc.injective ev)
  let A := Matrix.vandermonde (X : Fin t → MvPolynomial (Fin t) (ZMod R))
  let P : MvPolynomial (Fin t) (ZMod R) := ((∑ i, X i)^(R-1)-1)*A.det
  have bound : A.det.totalDegree ≤ t*(t-1)/2 := det_degree
  have nz : P.coeff d ≠ 0 := by
    have de : A.det.coeff d = 0 := by
      apply coeff_eq_zero_of_totalDegree_lt
      rw [← Finsupp.degree_apply,degD]
      have := hp.two_le
      omega
    unfold P
    rw [sub_mul,one_mul,coeff_sub,de,sub_zero]
    intro zero
    have h := grid_coefficient (R := R) d (R-1) degD
    have fac : (Nat.factorial (R-1) : ZMod R) ≠ 0 := by
      rw [ne_eq,ZMod.natCast_eq_zero_iff,hp.dvd_factorial]
      omega
    exact mul_ne_zero fac (det_vandermonde_ne_zero_iff.mpr inj) (h.symm.trans (by rw [zero,mul_zero]))
  have eq : P.totalDegree = d.degree := by
    refine le_antisymm ?_ (le_totalDegree (mem_support_iff.mpr nz))
    apply (totalDegree_mul ..).trans
    rw [degD,add_comm (t*_ / 2)]
    apply Nat.add_le_add _ bound
    refine (totalDegree_sub ..).trans (max_le ((totalDegree_pow ..).trans ?_) (by simp))
    have lin : (∑ i : Fin t, X i : MvPolynomial (Fin t) (ZMod R)).totalDegree ≤ 1 :=
      totalDegree_finsetSum_le fun _ _ => (totalDegree_X _).le
    exact (Nat.mul_le_mul_left _ lin).trans (by simp)
  obtain ⟨x,hx,nonzero⟩ := combinatorial_nullstellensatz_exists_eval_ne_zero P d nz eq
    (fun _ => S) (fun i => by rw [value]; exact (bd _ i.isLt).trans_le size)
  have mapped : (eval x).mapMatrix A = Matrix.vandermonde x := by
    ext i j
    simp [A,vandermonde_apply]
  simp only [P,map_mul,map_sub,map_pow,map_sum,eval_X,map_one,RingHom.map_det,mapped] at nonzero
  refine ⟨x,det_vandermonde_ne_zero_iff.mp (right_ne_zero_of_mul nonzero),hx,?_⟩
  by_contra hn
  have pow := FiniteField.pow_card_sub_one_eq_one _ hn
  rw [ZMod.card] at pow
  exact nonzero (by rw [pow,sub_self,zero_mul])

/-- Dias da Silva–Hamidoune in the all-residue regime. Translate every
index by -a/t before the grid argument, then translate the solution back. -/
theorem restricted_sums [Fact R.Prime] {H : ℕ} (ht : 0 < t) (htH : t ≤ H)
    (hH : H < R) (room : R-1 ≤ t*(H-t)) (S : Finset (ZMod R)) (size : H ≤ S.card)
    (a : ZMod R) : ∃ I ∈ S.powersetCard t, ∑ i ∈ I, i = a := by
  let b := a/t
  have nz : (t : ZMod R) ≠ 0 := by
    rw [ne_eq,ZMod.natCast_eq_zero_iff]
    exact fun h => (htH.trans_lt hH).not_ge (Nat.le_of_dvd ht h)
  let shift := fun x : ZMod R => x-b
  have si : Function.Injective shift := fun _ _ e => sub_left_inj.mp e
  obtain ⟨x,inj,mem,eq⟩ := zero_sum_grid ht htH hH room (S.image shift)
    (by rw [card_image_of_injective _ si]; exact size)
  let y (i) := x i + b
  have yi : Function.Injective y := fun _ _ e => inj (add_right_cancel e)
  refine ⟨univ.image y,mem_powersetCard.mpr ⟨?_,by simp [card_image_of_injective _ yi]⟩,?_⟩
  · intro u hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    obtain ⟨v,hv,e⟩ := mem_image.mp (mem i)
    simpa [y,← e,shift] using hv
  rw [sum_image yi.injOn]
  simp [y,sum_add_distrib,eq,nsmul_eq_mul,b,mul_div_cancel₀ _ nz]

end RhoFloor.Track100
