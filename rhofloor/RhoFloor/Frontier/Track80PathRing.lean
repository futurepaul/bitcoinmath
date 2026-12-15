module

public import RhoFloor.Frontier.Track80Etale

/-! The square-zero variables and the three edge monomials of the path. -/

@[expose] public section
noncomputable section
namespace RhoFloor.Track80.PathRing
open MvPolynomial

variable (k : Type*) [Field k]
abbrev Poly := MvPolynomial (Fin 4) k

def relations : Ideal (Poly k) := Ideal.span
  {p | ∃ i j : Fin 4, (i = j ∨ i.val+1 = j.val) ∧ p = X i * X j}

abbrev Ring4 := Poly k ⧸ relations k
abbrev mk := Ideal.Quotient.mk (relations k)
def x (i : Fin 4) : Ring4 k := mk k (X i)

theorem kill (i j : Fin 4) (h : i = j ∨ i.val+1 = j.val) : x k i * x k j = 0 := by
  rw [x,x,← map_mul]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i,j,h,rfl⟩)

theorem artinian : IsArtinianRing (Ring4 k) := by
  let S := Algebra.adjoin k (Set.range (x k))
  have finite : Module.Finite k S := by
    apply Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range _)
    rintro _ ⟨i,rfl⟩
    apply IsIntegral.of_pow (by decide : 0 < 2)
    rw [sq,kill k i i (.inl rfl)]
    exact isIntegral_zero
  have surj : Function.Surjective S.val.toLinearMap := by
    intro a
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
    suffices h : mk k p ∈ S from ⟨⟨_,h⟩,rfl⟩
    induction p using MvPolynomial.induction_on with
    | C a => exact S.algebraMap_mem a
    | add p q hp hq => rw [map_add]; exact S.add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul]
      exact S.mul_mem hp (Algebra.subset_adjoin (show x k i ∈ Set.range (x k) from ⟨i,rfl⟩))
  have : Module.Finite k (Ring4 k) := Module.Finite.of_surjective S.val.toLinearMap surj
  exact IsArtinianRing.of_finite k _

abbrev mono (i : Fin 4) : Fin 4 →₀ ℕ := Finsupp.single i 1


private theorem missing {i j a : Fin 4} (ha : a ≠ i) (hb : a ≠ j) (p : Poly k) :
    (p*X a).coeff (mono i + mono j) = 0 := by
  rw [coeff_mul_X',ite_eq_right]
  simp [Finsupp.mem_support_iff,mono, Ne.symm ha,Ne.symm hb]

private theorem missing_single {i a : Fin 4} (ha : a ≠ i) (p : Poly k) :
    (p*X a).coeff (mono i) = 0 := by
  rw [coeff_mul_X',ite_eq_right]
  simp [mono,ha]

theorem vanishes {i j : Fin 4} (h : i.val+1 < j.val) {p : Poly k} (hp : p ∈ relations k) :
    p.coeff (mono i + mono j) = 0 := by
  suffices g : ∀ r, (r*p).coeff (mono i + mono j) = 0 by simpa using g 1
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨a,b,hab,rfl⟩ := hp
    intro r
    rw [← mul_assoc]
    by_cases eb : b = j
    · subst b
      rw [mono,mono,coeff_mul_X]
      exact missing_single k (by omega) _
    by_cases ea : b = i
    · subst b
      rw [add_comm,mono,mono,coeff_mul_X]
      exact missing_single k (by omega) _
    exact missing k ea eb _
  | zero => simp
  | add p q _ _ hp hq => intro r; rw [mul_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,hp,hq,add_zero]
  | smul c p _ hp => intro r; rw [smul_eq_mul,← mul_assoc]; exact hp _

theorem read_pair {i j : Fin 4} (h : i.val+1 < j.val) {p q : Poly k}
    (e : mk k p = mk k q) :
    p.coeff (mono i + mono j) = q.coeff (mono i + mono j) := by
  have z := vanishes k h (Ideal.Quotient.eq.mp e)
  rwa [coeff_sub,sub_eq_zero] at z

/-- Read the 02 and 13 entries of the two boundary equations before reading 03.
The four coefficients may be arbitrary ring elements. -/
theorem separate (a b c d : Ring4 k)
    (h : a*x k 2 + b*x k 3 = x k 0*x k 2)
    (g : c*x k 0 + d*x k 1 = 0) :
    a*x k 3 + x k 0*d ≠ 0 := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨q,rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective c
  obtain ⟨s,rfl⟩ := Ideal.Quotient.mk_surjective d
  intro he
  have hp := read_pair k (i := 0) (j := 2) (by decide)
    (p := p*X 2+q*X 3) (q := X 0*X 2) (by simpa only [x,mk,map_add,map_mul] using h)
  have hs := read_pair k (i := 1) (j := 3) (by decide)
    (p := r*X 0+s*X 1) (q := 0) (by simpa only [x,mk,map_add,map_mul,map_zero] using g)
  have ht := read_pair k (i := 0) (j := 3) (by decide)
    (p := p*X 3+X 0*s) (q := 0) (by simpa only [x,mk,map_add,map_mul,map_zero] using he)
  rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,missing k (a := 3) (by decide) (by decide),mono,mono,coeff_mul_X,coeff_mul_X,
    add_zero,coeff_X,ite_eq_left rfl] at hp
  rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,missing k (a := 0) (by decide) (by decide),zero_add,
    add_comm (mono 1),mono,mono,coeff_mul_X] at hs
  rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,mono,mono,coeff_mul_X,coeff_X_mul,hp,hs] at ht
  simp at ht

end RhoFloor.Track80.PathRing
