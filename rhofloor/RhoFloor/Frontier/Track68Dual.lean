module

public import RhoFloor.Frontier.Track68Resolvent
public import Mathlib.Algebra.DualNumber

/-! The first variation of the actual determinant, including singular borders. -/
@[expose] public section
noncomputable section
namespace RhoFloor.Track68
open Matrix TrivSqZeroExt

abbrev D := DualNumber Bit
def liftBit : Bit →+* D := inlHom Bit Bit
def base : D →+* Bit := (fstHom Bit Bit Bit).toRingHom

variable {ι : Type} [DecidableEq ι]

theorem product_rule (s : Finset ι) (a : ι → D) :
    snd (∏ i ∈ s, a i) = ∑ j ∈ s, ∏ i ∈ s, if i = j then snd (a i) else fst (a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b s hb ih =>
    have ef : fst (∏ i ∈ s, a i) = ∏ i ∈ s, fst (a i) := map_prod base _ _
    rw [Finset.prod_insert hb, DualNumber.snd_mul, ih, ef, Finset.sum_insert hb,
      Finset.prod_insert hb, ite_eq_left rfl, add_comm, Finset.mul_sum]
    congr 1
    · congr 1
      exact Finset.prod_congr rfl fun i hi => (ite_eq_right (fun e : i = b => hb (e ▸ hi))).symm
    · apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.prod_insert hb, ite_eq_right (show b ≠ j from fun e => hb (e ▸ hj))]

variable [Fintype ι]

theorem jacobi (A : Matrix ι ι D) :
    snd A.det = ((A.map fst).adjugate * A.map snd).trace := by
  have htr : ((A.map fst).adjugate * A.map snd).trace =
      ∑ j, ((A.map fst).updateCol j (fun i => snd (A i j))).det := by
    apply Finset.sum_congr rfl
    intro j _
    rw [← cramer_apply, cramer_eq_adjugate_mulVec]
    rfl
  rw [htr, det_apply', snd_sum]
  simp only [DualNumber.snd_mul, snd_intCast, fst_intCast, zero_mul, add_zero, product_rule,
    Finset.mul_sum, det_apply']
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro σ _
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  simp only [updateCol_apply, map_apply]
  split <;> simp_all

variable {n t : ℕ} {R S : Type} [CommRing R] [CommRing S]

def Port.map (φ : R →+* S) (p : Port n t R) : Port n t S :=
  ⟨φ p.bias, φ ∘ p.inp, φ ∘ p.wire⟩

def Net.map (φ : R →+* S) (C : Net n t R) : Net n t S :=
  ⟨fun i => (C.a i).map φ, fun i => (C.b i).map φ, C.out.map φ⟩

theorem Port.map_eval (φ : R →+* S) (p : Port n t R) (x : Fin n → R) (w : Fin t → R) :
    (p.map φ).eval (φ ∘ x) (φ ∘ w) = φ (p.eval x w) := by
  simp [Port.map, Port.eval, dotProduct, map_sum]

namespace Net
variable (C : Net n t R) (φ : R →+* S)

theorem map_legal (h : C.Legal) : (C.map φ).Legal := by
  intro i j hj
  simp [map, Port.map, (h i j hj).1, (h i j hj).2]

theorem map_run (h : C.Legal) (x : Fin n → R) :
    (C.map φ).run (φ ∘ x) = φ ∘ C.run x := by
  symm
  apply unique _ (C.map_legal φ h)
  intro i
  simp only [Function.comp_apply, map, Port.map_eval, C.run_fixed h x i, map_mul]

theorem map_eval (h : C.Legal) (x : Fin n → R) :
    (C.map φ).eval (φ ∘ x) = φ (C.eval x) := by
  rw [eval, map_run _ _ h]
  exact Port.map_eval _ _ _ _

variable (T : Net n t D)

def delta (k : Fin n) (x y : Input n) := snd (T.psi k (liftBit ∘ x) (liftBit ∘ y))
def variation (x : Input n) := snd (T.eval (liftBit ∘ x))

theorem tangent (h : T.Legal) : T.delta ∈ MKW T.variation := by
  intro x y
  have e := congrArg snd (T.compiled h (liftBit ∘ x) (liftBit ∘ y))
  simpa only [snd_sum, DualNumber.snd_mul, fst_sub, snd_sub, Function.comp_apply,
    show ∀ b, liftBit b = inl b from fun _ => rfl, snd_inl, fst_inl, sub_zero, zero_mul,
    add_zero, CharTwo.sub_eq_add] using! e

theorem trace_tangent (h : T.Legal) (x y : Input n) :
    ∑ k, (x k + y k) *
      (let A := T.mat (T.left (liftBit ∘ x)) (T.right (liftBit ∘ y)) k
       ((A.map fst).adjugate * A.map snd).trace) = T.variation x + T.variation y := by
  have e := T.tangent h x y
  simp only [delta, psi, jacobi] at e
  exact e

end Net
end RhoFloor.Track68
