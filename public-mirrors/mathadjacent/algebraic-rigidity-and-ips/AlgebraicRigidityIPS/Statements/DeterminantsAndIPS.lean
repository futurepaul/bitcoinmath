module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Block
public import AlgebraicRigidityIPS.Statements.PolynomialModels

@[expose] public section

namespace AlgebraicRigidityIPS.DeterminantsAndIPS

open Finset MvPolynomial Matrix AlgebraicRigidityIPS.PolynomialModels

open scoped BigOperators

/-- Affine-linear `n × n` matrix determinant polynomial `det(A₀ + ∑ v, X v • A v)` over any `CommRing K`. -/
noncomputable def affineMatrixPoly {K V : Type*} [CommRing K] [Fintype V] (n : ℕ)
    (A₀ : Matrix (Fin n) (Fin n) K) (A : V → Matrix (Fin n) (Fin n) K) : MvPolynomial V K :=
  (Matrix.of fun i j => C (A₀ i j) + ∑ v : V, C (A v i j) * X v).det

/-- Exact determinantal representation of size `n` over `K`. -/
def HasExactDet {K V : Type*} [CommRing K] [Fintype V] (n : ℕ) (f : MvPolynomial V K) : Prop :=
  0 < n ∧ ∃ (A₀ : Matrix (Fin n) (Fin n) K) (A : V → Matrix (Fin n) (Fin n) K),
    affineMatrixPoly n A₀ A = f

/-- Formal Hessian matrix `(H_f(a))_{i,j} = (∂_i ∂_j f)(a)` over any `CommRing K`. -/
noncomputable def hessianMatrix {K V : Type*} [CommRing K]
    (f : MvPolynomial V K) (a : V → K) : Matrix V V K :=
  Matrix.of fun i j => MvPolynomial.eval a (pderiv i (pderiv j f))

/-- Explicit 9-edge zero of `hcPolyF2 4` over `ZMod 2`: `K_4` minus directed path `0 → 1 → 2 → 3`. -/
def hc4ZeroWitness : Fin 4 × Fin 4 → ZMod 2
  | (i, j) =>
    if i = j then 0
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) then 0
    else 1

/-- Edge index type `{p : Fin (2 * m) × Fin (2 * m) // p.1 < p.2}` for `K_{2m}`. -/
abbrev K2mEdge (m : ℕ) := {p : Fin (2 * m) × Fin (2 * m) // p.1 < p.2}

/-- Variable type for the order-oblivious split system: `2m` vertex bits + `C(2m, 2)` edge selectors. -/
abbrev ObliviousVar (m : ℕ) := Fin (2 * m) ⊕ K2mEdge m

/-- Arbitrary-order width-`w` functional `roABP` on `V`: given an arbitrary ordering
`ord : V ≃ Fin (Fintype.card V)`, every prefix/suffix cut `L = {v | ord v < c}`, `R = {v | c ≤ ord v}`
has a width-`w` `CutRoABP` computing the polynomial functionally on `{0, 1}^V`! -/
structure AnyOrderRoABP (K V : Type*) [CommSemiring K] [Fintype V]
    (ord : V ≃ Fin (Fintype.card V)) (w : ℕ) (f : MvPolynomial V K) where
  cutProg : ∀ c : ℕ, CutRoABP K {v : V // (ord v).val < c} {v : V // c ≤ (ord v).val} w
  computes : ∀ (c : ℕ) (a : {v : V // (ord v).val < c} → Bool) (b : {v : V // c ≤ (ord v).val} → Bool),
    (cutProg c).evalBool a b =
      MvPolynomial.eval (fun v => boolToRing (R := K)
        (if h : (ord v).val < c then a ⟨v, h⟩ else b ⟨v, Nat.le_of_not_lt h⟩)) f

/-- Order-oblivious `K_{2m}` selector split system over `ZMod 2`:
- `2 * C(2m, 2)` 3-CNF clauses `F_{e,0} = s_e x_u (1 + x_v)`, `F_{e,1} = s_e (1 + x_u) x_v`,
- `1` depth-3 product axiom `G₀ = ∏_e (1 + s_e (x_u + x_v))`. -/
noncomputable def obliviousFAxiomsF2 (m : ℕ) :
    K2mEdge m × Bool → MvPolynomial (ObliviousVar m) (ZMod 2)
  | (e, false) => X (Sum.inr e) * X (Sum.inl e.1.1) * (1 + X (Sum.inl e.1.2))
  | (e, true)  => X (Sum.inr e) * (1 + X (Sum.inl e.1.1)) * X (Sum.inl e.1.2)

noncomputable def obliviousG0F2 (m : ℕ) : MvPolynomial (ObliviousVar m) (ZMod 2) :=
  ∏ e : K2mEdge m, (1 + X (Sum.inr e) * (X (Sum.inl e.1.1) + X (Sum.inl e.1.2)))

noncomputable def obliviousAxiomsF2 (m : ℕ) :
    Fin (Fintype.card (K2mEdge m × Bool) + 1) → MvPolynomial (ObliviousVar m) (ZMod 2) :=
  Fin.snoc (fun i => obliviousFAxiomsF2 m ((Fintype.equivFin (K2mEdge m × Bool)).symm i))
    (obliviousG0F2 m)

end AlgebraicRigidityIPS.DeterminantsAndIPS
