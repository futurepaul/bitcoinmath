module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Interval
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

namespace AlgebraicRigidityIPS.PolynomialCalculus

/-- A **Nullstellensatz refutation (`NSProof`)** of a finite system of polynomial equations
`axioms : Fin r → MvPolynomial (Fin m) K` over a field `K`: a tuple of cofactor polynomials
certifying the Bézout identity `∑ i, cofactors i * axioms i = 1`. -/
structure NSProof (K : Type*) [Field K] (m : ℕ) {r : ℕ}
    (axioms : Fin r → MvPolynomial (Fin m) K) where
  cofactors : Fin r → MvPolynomial (Fin m) K
  cert : ∑ i : Fin r, cofactors i * axioms i = 1

/-- **Nullstellensatz Degree**: the maximum total degree `max_i (cofactors i * axioms i).totalDegree`
across all cofactor–axiom products (the standard BIKPP'94 / IPS'99 measure). -/
noncomputable def NSProof.degree {K : Type*} [Field K] {m r : ℕ}
    {axioms : Fin r → MvPolynomial (Fin m) K} (pf : NSProof K m axioms) : ℕ :=
  Finset.univ.sup fun i => (pf.cofactors i * axioms i).totalDegree

/-- A single inference rule justifying line `idx` in a Polynomial Calculus derivation relative to
strictly earlier lines (`< idx`): axiom introduction, `K`-linear combination, or multiplication by
a variable `X_v`. -/
inductive PCStep (K : Type*) [Field K] (m r : ℕ)
    (axioms : Fin r → MvPolynomial (Fin m) K)
    (lines : List (MvPolynomial (Fin m) K)) (idx : ℕ) (p : MvPolynomial (Fin m) K) : Prop where
  | axiom_ (i : Fin r) (hp : p = axioms i) : PCStep K m r axioms lines idx p
  | linComb (a b : K) (j k : ℕ) (hj : j < idx) (hk : k < idx)
      (hj_lt : j < lines.length) (hk_lt : k < lines.length)
      (hp : p = MvPolynomial.C a * lines[j] + MvPolynomial.C b * lines[k]) :
      PCStep K m r axioms lines idx p
  | varMul (v : Fin m) (j : ℕ) (hj : j < idx) (hj_lt : j < lines.length)
      (hp : p = MvPolynomial.X v * lines[j]) :
      PCStep K m r axioms lines idx p

/-- A sequence of polynomial lines is a valid Polynomial Calculus derivation prefix from `axioms`. -/
def IsPCValid {K : Type*} [Field K] {m r : ℕ}
    (axioms : Fin r → MvPolynomial (Fin m) K)
    (lines : List (MvPolynomial (Fin m) K)) : Prop :=
  ∀ (idx : ℕ) (hidx : idx < lines.length), PCStep K m r axioms lines idx lines[idx]

/-- A **Polynomial Calculus refutation (`PCProof`)** of `axioms : Fin r → MvPolynomial (Fin m) K`:
a valid straight-line derivation ending in `1`. -/
structure PCProof (K : Type*) [Field K] (m : ℕ) {r : ℕ}
    (axioms : Fin r → MvPolynomial (Fin m) K) where
  lines : List (MvPolynomial (Fin m) K)
  valid : IsPCValid axioms lines
  refutes : lines.getLast? = some 1

/-- Maximum number of distinct variables appearing in any monomial of a polynomial `p`. -/
noncomputable def polyVarDegree {K : Type*} [Field K] {m : ℕ}
    (p : MvPolynomial (Fin m) K) : ℕ :=
  p.support.sup fun μ => μ.support.card

/-- **Variable-Support Degree (`PCProof.varDegree`)**: maximum number of distinct variables
`μ.support.card` appearing in any monomial `μ` of any line of `pf`. Always satisfies
`pf.varDegree ≤ pf.degree`, and coincides with `pf.degree` on multilinear proofs. -/
noncomputable def PCProof.varDegree {K : Type*} [Field K] {m r : ℕ}
    {axioms : Fin r → MvPolynomial (Fin m) K} (pf : PCProof K m axioms) : ℕ :=
  pf.lines.foldr (fun p acc => max (polyVarDegree p) acc) 0

/-- **Polynomial Calculus Monomial Size (`PCProof.monomialSize`)**: the sum of support cardinalities
`∑_ℓ |supp(L_ℓ)|` across all lines of `pf` (the standard Impagliazzo–Pudlák–Sgall size measure). -/
noncomputable def PCProof.monomialSize {K : Type*} [Field K] {m r : ℕ}
    {axioms : Fin r → MvPolynomial (Fin m) K} (pf : PCProof K m axioms) : ℕ :=
  (pf.lines.map fun p => p.support.card).sum

end AlgebraicRigidityIPS.PolynomialCalculus
