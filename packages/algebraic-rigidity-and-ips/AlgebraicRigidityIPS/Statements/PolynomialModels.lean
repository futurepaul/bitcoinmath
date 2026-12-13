module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

namespace AlgebraicRigidityIPS.PolynomialModels

open Finset MvPolynomial Matrix

open scoped BigOperators

/-- Hamiltonian cycle polynomial evaluation of a weighted adjacency matrix `A`
(matching `anthropics/formal-math/vp-vnp/Nc/Hc/Segments.lean:hcSum`). -/
noncomputable def hcSum {R : Type*} [CommSemiring R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) : R :=
  open Classical in
  ∑ σ : Equiv.Perm (Fin n) with σ.IsCycleOn Set.univ, ∏ i, A i (σ i)

/-- Formal generic Hamiltonian cycle polynomial over `𝔽₂`
(matching `anthropics/formal-math/vp-vnp/Statement.lean:hc`). -/
noncomputable def hcPolyF2 (n : ℕ) : MvPolynomial (Fin n × Fin n) (ZMod 2) :=
  hcSum (Matrix.of fun i j => (X (i, j) : MvPolynomial (Fin n × Fin n) (ZMod 2)))

/-- Embedding `Bool → R` sending `false ↦ 0`, `true ↦ 1`. -/
def boolToRing {R : Type*} [Zero R] [One R] (b : Bool) : R :=
  if b then 1 else 0

/-- Linear **`IPS_LIN`** refutation of `axioms` over `{0, 1}^V`:
`∑ i, cofactors i * axioms i + ∑ v, boolCofactors v * (X v ^ 2 - X v) = 1`. -/
structure IPSLinRefutation (K V : Type*) [CommRing K] [Fintype V] {m : ℕ}
    (axioms : Fin m → MvPolynomial V K) where
  cofactors : Fin m → MvPolynomial V K
  boolCofactors : V → MvPolynomial V K
  refutes :
    (∑ i : Fin m, cofactors i * axioms i) +
    (∑ v : V, boolCofactors v * ((X v : MvPolynomial V K) ^ 2 - X v)) = 1

/-- A rank-`≤ w` separated functional factorization across a single variable cut `A | B`
(ordinary width-`w` layered roABPs yield such a factorization across every prefix cut, allowing
arbitrary individual degree in every variable; no layered graph type is defined here). -/
structure CutRoABP (K A B : Type*) [CommSemiring K] (w : ℕ) where
  leftEval : (A → Bool) → Fin w → K
  rightEval : Fin w → (B → Bool) → K

/-- Functional evaluation of a `CutRoABP` on Boolean inputs `(a, b)`. -/
def CutRoABP.evalBool {K A B : Type*} [CommSemiring K] {w : ℕ}
    (P : CutRoABP K A B w) (a : A → Bool) (b : B → Bool) : K :=
  ∑ r : Fin w, P.leftEval a r * P.rightEval r b

end AlgebraicRigidityIPS.PolynomialModels
