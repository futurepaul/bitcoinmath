import RhoFloor.Frontier.Track75Equality
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.ComputeDegree

/-! A gate bound with only two shared values between successive layers.
The entries may be independent indeterminates in a polynomial ring. -/
noncomputable section
namespace RhoFloor.Track75
open Polynomial

variable {R : Type} [CommRing R] {k : ℕ}

/-- A binary arithmetic formula over available inputs, with its gate count. -/
inductive Formula (S : Set R) : ℕ → R → Prop where
  | leaf {x} : x ∈ S → Formula S 0 x
  | add {a b x y} : Formula S a x → Formula S b y → Formula S (a+b+1) (x+y)
  | sub {a b x y} : Formula S a x → Formula S b y → Formula S (a+b+1) (x-y)
  | mul {a b x y} : Formula S a x → Formula S b y → Formula S (a+b+1) (x*y)

/-- The two outputs of a layer may be reused as leaves in the next layer. -/
inductive Layers (S : Set R) : ℕ → R → R → Prop where
  | init : 1 ∈ S → 0 ∈ S → Layers S 0 1 0
  | step {n a b p q x y} : Layers S n p q →
      Formula (insert p (insert q S)) a x → Formula (insert p (insert q S)) b y →
      Layers S (n+a+b) x y

private theorem bit_gates {S : Set R} {u v : R}
    (one : 1 ∈ S) (two : 2 ∈ S) (hu : u ∈ S) (hv : v ∈ S) :
    Formula S 5 (eqBit u v) :=
  ((Formula.leaf one).sub (.leaf hu) |>.sub (.leaf hv)).add
    (((Formula.leaf two).mul (.leaf hu)).mul (.leaf hv))

private theorem error_gates {S : Set R} {u v z w : R}
    (one : 1 ∈ S) (two : 2 ∈ S) (four : 4 ∈ S)
    (hu : u ∈ S) (hv : v ∈ S) (hz : z ∈ S) (hw : w ∈ S) :
    Formula S 16 (localError u v z w) := by
  have a := (Formula.leaf one).sub ((Formula.leaf two).mul (.leaf hv))
  have b := (Formula.leaf one).sub ((Formula.leaf two).mul (.leaf hu))
  rw [localError,pow_two,pow_two]
  exact ((((a.mul a).mul (.leaf hz)).add ((b.mul b).mul (.leaf hw))).sub
    (((Formula.leaf four).mul (.leaf hz)).mul (.leaf hw)))

private theorem register_gates (S : Set R) (zero : 0 ∈ S) (one : 1 ∈ S)
    (two : 2 ∈ S) (four : 4 ∈ S) (u v z w : Fin k → R)
    (hs : ∀ i, u i ∈ S ∧ v i ∈ S ∧ z i ∈ S ∧ w i ∈ S) :
    let t := registers k (fun i => eqBit (u i) (v i))
      (fun i => localError (u i) (v i) (z i) (w i))
    Layers S (36*k) t.1 t.2 := by
  induction k with
  | zero => exact .init one zero
  | succ k ih =>
    have h := ih (u ∘ Fin.succ) (v ∘ Fin.succ) (z ∘ Fin.succ) (w ∘ Fin.succ)
      (fun i => hs i.succ)
    let t := registers k (fun i => eqBit (u i.succ) (v i.succ))
      (fun i => localError (u i.succ) (v i.succ) (z i.succ) (w i.succ))
    let T := insert t.1 (insert t.2 S)
    have inc : S ⊆ T := fun _ hx => Or.inr (Or.inr hx)
    have p : Formula T 0 t.1 := .leaf (Or.inl rfl)
    have q : Formula T 0 t.2 := .leaf (Or.inr (Or.inl rfl))
    obtain ⟨hu,hv,hz,hw⟩ := hs 0
    have a := bit_gates (inc one) (inc two) (inc hu) (inc hv)
    have b := error_gates (inc one) (inc two) (inc four) (inc hu) (inc hv) (inc hz) (inc hw)
    have l := h.step (a.mul p) ((b.mul p).add ((a.mul a).mul q))
    rw [show 36*(k+1) = 36*k+6+30 by omega]
    simpa only [registers,Function.comp_def,pow_two,t] using l

def gates (S : Set R) (n : ℕ) (x : R) :=
  ∃ a b p q, a+b = n ∧ Layers S a p q ∧ Formula (insert p (insert q S)) b x

theorem certificate_gates (half : R) (u v : Fin k → R) (y : R) (z w : Fin k → R) :
    gates ({0,1,2,3,4,half,y} ∪ Set.range u ∪ Set.range v ∪ Set.range z ∪ Set.range w)
      (36*k+5) (eqCertificate half u v y z w) := by
  let S := ({0,1,2,3,4,half,y} ∪ Set.range u ∪ Set.range v ∪ Set.range z ∪ Set.range w)
  have h := register_gates S (by simp [S]) (by simp [S]) (by simp [S]) (by simp [S])
    u v z w (by intro i; simp [S])
  refine ⟨36*k,5,_,_,rfl,h,?_⟩
  unfold eqCertificate
  rw [pow_two]
  exact (Formula.leaf (by simp)).mul
    ((((Formula.leaf (by simp)).mul (.leaf (by simp))).sub
      ((Formula.leaf (by simp)).mul (.leaf (by simp)))).add (.leaf (by simp)))

theorem certificate_degree [Nontrivial R] (half : R) (hh : half*2 = 1) (e : R) :
    (C half * (3*X - X^2 + C e)).natDegree = 2 := by
  have u : IsUnit half := .of_mul_eq_one _ hh
  rw [natDegree_C_mul_of_isUnit u,natDegree_add_C,
    natDegree_sub_eq_right_of_natDegree_lt, natDegree_X_pow]
  rw [natDegree_X_pow]
  exact lt_of_le_of_lt (show (3*X : R[X]).natDegree ≤ 1 by compute_degree) (by decide)

private theorem register_constants (a b : Fin k → R) :
    registers k (C ∘ a) (C ∘ b) =
      (C (registers k a b).1,C (registers k a b).2) := by
  induction k with
  | zero => simp [registers]
  | succ k ih =>
    rw [registers,registers,Function.comp_assoc,Function.comp_assoc,ih]
    simp only [Function.comp_apply,map_add,map_mul,map_pow]

theorem equality_degree [Nontrivial R] (half : R) (hh : half*2 = 1)
    (u v z w : Fin k → R) :
    (eqCertificate (C half) (C ∘ u) (C ∘ v) X (C ∘ z) (C ∘ w)).natDegree = 2 := by
  let a := fun i => eqBit (u i) (v i)
  let b := fun i => localError (u i) (v i) (z i) (w i)
  have e : (fun i => eqBit ((C ∘ u) i) ((C ∘ v) i)) = C ∘ a := by
    funext i
    simp [a,eqBit,map_ofNat]
  have f : (fun i => localError ((C ∘ u) i) ((C ∘ v) i) ((C ∘ z) i) ((C ∘ w) i)) = C ∘ b := by
    funext i
    simp [b,localError,map_ofNat]
  rw [eqCertificate,e,f,register_constants]
  exact certificate_degree half hh _

end RhoFloor.Track75
