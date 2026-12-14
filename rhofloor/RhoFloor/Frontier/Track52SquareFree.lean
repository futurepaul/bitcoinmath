module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.Ring.MinimalAxioms

/-! Square-free coefficients over a commutative ring with disjoint-union multiplication.
The generators of the determinantal ideal are ordinary signed determinants in this ring. -/

@[expose] public section

namespace RhoFloor.Frontier.Track52

noncomputable section

open Finset

abbrev Edges (m n : ℕ) := Finset (Fin m × Fin n)

/-- Coefficients indexed by square-free monomials. -/
def SFPoly (R : Type*) (m n : ℕ) := Edges m n → R

variable {R : Type*} [CommRing R] {m n k : ℕ}

namespace SFPoly

instance additive : AddCommGroup (SFPoly R m n) := inferInstanceAs (AddCommGroup (Edges m n → R))

def term (E : Edges m n) (a : R) : SFPoly R m n := Pi.single E a

def coeff (E : Edges m n) : SFPoly R m n →+ R where
  toFun f := f E
  map_zero' := rfl
  map_add' _ _ := rfl

lemma coeff_term (E F : Edges m n) (a : R) : coeff F (term E a) = if F = E then a else 0 :=
  Pi.single_apply _ _ _

@[simp] lemma term_zero (E : Edges m n) : term E (0:R) = 0 := Pi.single_zero _

lemma decomp (f : SFPoly R m n) : (∑ E, term E (coeff E f)) = f := by
  funext F
  change coeff F (∑ E, term E (coeff E f)) = coeff F f
  simp [map_sum,coeff_term]

instance one : One (SFPoly R m n) := ⟨term ∅ 1⟩

/-- Disjoint-union convolution. -/
instance mult : Mul (SFPoly R m n) where
  mul f g := ∑ E, ∑ F, if Disjoint E F then term (E ∪ F) (coeff E f * coeff F g) else 0

lemma comm (f g : SFPoly R m n) : f*g = g*f := by
  unfold HMul.hMul instHMul mult
  dsimp
  rw [sum_comm]
  exact sum_congr rfl fun E _ => sum_congr rfl fun F _ => by
    simp only [disjoint_comm (a := F), union_comm F E,mul_comm (coeff F f)]

lemma distrib (f g h : SFPoly R m n) : f*(g+h) = f*g + f*h := by
  have he (E : Edges m n) (a b : R) : term E (a+b) = term E a + term E b := Pi.single_add ..
  unfold HMul.hMul instHMul mult
  dsimp
  simp only [map_add,mul_add,he,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by split <;> simp

private lemma mzero (f : SFPoly R m n) : f*0 = 0 := by
  unfold HMul.hMul instHMul mult
  dsimp
  simp

private def times (f : SFPoly R m n) : SFPoly R m n →+ SFPoly R m n where
  toFun g := f*g
  map_zero' := mzero f
  map_add' := distrib f

private lemma msum {I : Type*} (s : Finset I) (f : SFPoly R m n) (g : I → SFPoly R m n) :
    f * ∑ i ∈ s, g i = ∑ i ∈ s, f*g i := map_sum (times f) _ _

private lemma smul' {I : Type*} (s : Finset I) (f : SFPoly R m n) (g : I → SFPoly R m n) :
    (∑ i ∈ s, g i) * f = ∑ i ∈ s, g i * f := by
  rw [comm,msum]
  exact sum_congr rfl fun _ _ => comm ..

lemma term_mul (E F : Edges m n) (a b : R) :
    term E a * term F b = if Disjoint E F then term (E ∪ F) (a*b) else 0 := by
  unfold HMul.hMul instHMul mult
  dsimp
  rw [sum_eq_single E]
  · rw [sum_eq_single F]
    · simp [coeff_term]; rfl
    · intro i _ hi; simp [coeff_term,hi]
    · simp
  · intro i _ hi; simp [coeff_term,hi]
  · simp

lemma assoc (f g h : SFPoly R m n) : f*g*h = f*(g*h) := by
  rw [← decomp f,← decomp g,← decomp h]
  simp only [smul',msum]
  refine sum_congr rfl fun E _ => sum_congr rfl fun F _ => sum_congr rfl fun G _ => ?_
  rw [term_mul,term_mul F E]
  have hz (x : SFPoly R m n) : 0*x = 0 := (comm ..).trans (mzero _)
  split_ifs <;> simp_all only [term_mul,disjoint_union_left,disjoint_union_right,mul_assoc,
    union_assoc,mzero] <;> grind

lemma unit (f : SFPoly R m n) : 1*f = f := by
  rw [← decomp f,msum]
  exact sum_congr rfl fun E _ => by
    rw [show (1:SFPoly R m n) = term ∅ 1 from rfl,term_mul]
    simp

instance ring : CommRing (SFPoly R m n) :=
  CommRing.ofMinimalAxioms add_assoc zero_add neg_add_cancel assoc comm unit distrib

end SFPoly

def sfMonomial (R : Type*) [CommRing R] (E : Edges m n) : SFPoly R m n := SFPoly.term E 1

lemma sf_mul (E F : Edges m n) : sfMonomial R E * sfMonomial R F =
    if Disjoint E F then sfMonomial R (E ∪ F) else 0 := by
  simp only [sfMonomial,SFPoly.term_mul,one_mul]

def sfX (R : Type*) [CommRing R] (i : Fin m) (j : Fin n) : SFPoly R m n :=
  sfMonomial R {(i,j)}

lemma sf_sq (i : Fin m) (j : Fin n) : sfX R i j * sfX R i j = 0 := by
  simp [sfX,sf_mul]

lemma sf_prod (E : Edges m n) :
    ∏ e ∈ E, sfX R e.1 e.2 = sfMonomial R E := by
  induction E using Finset.induction_on with
  | empty => rw [prod_empty]; rfl
  | @insert a E ha ih => rw [prod_insert ha,ih,sfX,sf_mul]; simp [ha]

def minor {I J : Type*} (X : I → J → R) {s : ℕ} (u : Fin s → I) (v : Fin s → J) :=
  (Matrix.of fun i j => X (u i) (v j)).det

def sfMinor (R : Type*) [CommRing R] (u : Fin (k+1) ↪ Fin m) (v : Fin (k+1) ↪ Fin n) :=
  minor (sfX R) u v

def sfMinorIdeal (R : Type*) [CommRing R] (m n k : ℕ) : Ideal (SFPoly R m n) :=
  Ideal.span {x | ∃ (u : Fin (k+1) ↪ Fin m) (v : Fin (k+1) ↪ Fin n), x = sfMinor R u v}

def SFTop (R : Type*) [CommRing R] (m n k : ℕ) : Prop :=
  ∀ E : Edges m n, k*n < E.card → sfMonomial R E ∈ sfMinorIdeal R m n k

lemma sf_upward {E F : Edges m n} (h : E ⊆ F) (he : sfMonomial R E ∈ sfMinorIdeal R m n k) :
    sfMonomial R F ∈ sfMinorIdeal R m n k := by
  have h' := (sfMinorIdeal R m n k).mul_mem_left (sfMonomial R (F \ E)) he
  rwa [sf_mul,ite_eq_left (sdiff_disjoint),sdiff_union_of_subset h] at h'
