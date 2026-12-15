import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! A syntactic certificate and the exact exceptional characteristics for the linear multiplier. -/
noncomputable section
namespace RhoFloor.Track75

def eqBit {R : Type} [CommRing R] (u v : R) := 1 - u - v + 2*u*v

def eqInput {R : Type} [CommRing R] {k : ℕ} (u v : Fin k → R) :=
  2 - ∏ i, eqBit (u i) (v i)

section Certificate
variable {R : Type} [CommRing R]

def localError (u v z w : R) :=
  (1 - 2*v)^2 * z + (1 - 2*u)^2 * w - 4*z*w

theorem local_identity (u v : R) :
    localError u v (u^2-u) (v^2-v) = (eqBit u v)^2 - eqBit u v := by
  unfold localError eqBit
  ring

/-- Two registers holding the product and the accumulated correction. -/
def registers : (k : ℕ) → (Fin k → R) → (Fin k → R) → R × R
  | 0, _, _ => (1,0)
  | k+1, a, r =>
    let t := registers k (a ∘ Fin.succ) (r ∘ Fin.succ)
    (a 0 * t.1, r 0 * t.1 + (a 0)^2 * t.2)

theorem registers_zero (k : ℕ) (a : Fin k → R) :
    (registers k a 0).2 = 0 := by
  induction k with
  | zero => rfl
  | succ n ih =>
    simp only [registers, Pi.zero_apply, zero_mul, zero_add]
    rw [show ((0 : Fin (n+1) → R) ∘ Fin.succ) = 0 from rfl, ih, mul_zero]

theorem registers_correct (k : ℕ) (a : Fin k → R) :
    registers k a (fun i => (a i)^2 - a i) =
      (∏ i, a i, (∏ i, a i)^2 - ∏ i, a i) := by
  induction k with
  | zero => simp [registers]
  | succ n ih =>
    rw [registers,Fin.prod_univ_succ]
    have e := ih (a ∘ Fin.succ)
    simp only [Function.comp_def] at e ⊢
    rw [e]
    simp only [Prod.mk.injEq, true_and]
    ring

def eqCertificate {k : ℕ} (half : R) (u v : Fin k → R) (y : R) (z w : Fin k → R) :=
  half * (3*y - y^2 + (registers k (fun i => eqBit (u i) (v i))
    (fun i => localError (u i) (v i) (z i) (w i))).2)

theorem equality_ips {k : ℕ} (half : R) (hh : half*2 = 1) (u v : Fin k → R) :
    eqCertificate half u v 0 0 0 = 0 ∧
    eqCertificate half u v (eqInput u v) (fun i => (u i)^2 - u i)
      (fun i => (v i)^2 - v i) = 1 := by
  constructor
  · have e : (fun i => localError (u i) (v i) 0 0) = 0 := by
      funext i
      simp [localError]
    simp only [eqCertificate, Pi.zero_apply, e, registers_zero]
    ring
  · simp only [eqCertificate, local_identity, eqInput]
    rw [registers_correct k (fun i => eqBit (u i) (v i))]
    convert hh using 1
    ring

end Certificate

abbrev Bits (k : ℕ) := Fin k → Bool

variable {K : Type} [Field K] {k : ℕ}

def bitValue (b : Bool) : K := if b then 1 else 0

def inverseTable (k : ℕ) (K : Type) [Field K] : Matrix (Bits k) (Bits k) K :=
  Matrix.of fun u v => (eqInput (bitValue ∘ u) (bitValue ∘ v) : K)⁻¹

theorem bool_input (u v : Bits k) :
    (eqInput (bitValue ∘ u) (bitValue ∘ v) : K) = if u = v then 1 else 2 := by
  have e (b c : Bool) : eqBit (bitValue b) (bitValue c) = if b = c then (1 : K) else 0 := by
    cases b <;> cases c <;> simp [eqBit,bitValue]; ring
  simp only [eqInput,Function.comp_apply,e]
  split
  · subst v
    simp
    ring
  · rename_i h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), sub_zero]

theorem inverse_det (h2 : (2 : K) ≠ 0) (k : ℕ) :
    (inverseTable k K).det = (2 : K)⁻¹ ^ (2^k) * (1 + (2 : K)^k) := by
  let w : Bits k → K := fun _ => 1
  have e : inverseTable k K =
      (2 : K)⁻¹ • (1 + Matrix.replicateCol Unit w * Matrix.replicateRow Unit w) := by
    ext i j
    simp [inverseTable, bool_input, Matrix.one_apply, Matrix.mul_apply, w]
    split <;> field_simp <;> ring
  rw [e, Matrix.det_smul, Matrix.det_one_add_replicateCol_mul_replicateRow]
  simp [dotProduct, w, Bits]

theorem equality_rank (h2 : (2 : K) ≠ 0) (k : ℕ) (hk : 1 + (2 : K)^k ≠ 0) :
    (inverseTable k K).rank = 2^k := by
  have h : (inverseTable k K).det ≠ 0 := by
    rw [inverse_det h2]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero h2)) hk
  simpa [Bits] using Matrix.rank_of_det_ne_zero h

end RhoFloor.Track75
