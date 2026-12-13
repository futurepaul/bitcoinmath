module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Sym.Card
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

namespace AlgebraicRigidityIPS.LocalMaps

open scoped BigOperators

private local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem f2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr rfl

@[simp] theorem f2_add_self (z : ZMod 2) : z + z = 0 := by
  fin_cases z <;> decide

/-- All strictly ordered quadratic dial pairs `(a, b)` with `a < b` on `Fin m`. -/
def upperPairs (m : ℕ) : Finset (Fin m × Fin m) :=
  Finset.univ.filter fun p : Fin m × Fin m => p.1 < p.2

/-- Degree-2 `𝔽₂` printer mapping `m` input dials to `N` output pins:
output `i` evaluates `constBit i + ∑ a, lin i a * x a + ∑_{a < b} quad i a b * x a * x b`. -/
structure QuadPrinter (m N : ℕ) where
  constBit : Fin N → ZMod 2
  lin : Fin N → Fin m → ZMod 2
  quad : Fin N → Fin m → Fin m → ZMod 2

/-- Evaluate a `QuadPrinter m N` on input dial vector `x : Fin m → ZMod 2`. -/
def QuadPrinter.eval {m N : ℕ} (G : QuadPrinter m N) (x : Fin m → ZMod 2) : Fin N → ZMod 2 :=
  fun i =>
    G.constBit i + (∑ a : Fin m, G.lin i a * x a) +
      ∑ p ∈ upperPairs m, G.quad i p.1 p.2 * x p.1 * x p.2

/-- Range avoidance for a `QuadPrinter m N`: no dial setting `x` prints `y`. -/
def QuadPrinter.Avoids {m N : ℕ} (G : QuadPrinter m N) (y : Fin N → ZMod 2) : Prop :=
  ∀ x : Fin m → ZMod 2, G.eval x ≠ y

/-- Exact single-dial substitution `x h := val` on a `QuadPrinter m N`:
every quadratic term touching dial `h` collapses into a linear term, and `lin i h * val` folds
into `constBit i`. -/
def QuadPrinter.subst {m N : ℕ} (G : QuadPrinter m N) (h : Fin m) (val : ZMod 2) :
    QuadPrinter m N where
  constBit i := G.constBit i + G.lin i h * val
  lin i a :=
    if a = h then 0
    else G.lin i a + (if h < a then G.quad i h a else G.quad i a h) * val
  quad i a b :=
    if a = h ∨ b = h then 0 else G.quad i a b

/-- Goldreich `NC⁰_4` printer embedded into `QuadPrinter m N` (evaluating to
`c_i + x_{a₁_i} + x_{a₂_i} + x_{b_i} * x_{c_i}` whenever `b i ≠ c i`). -/
def goldreich4Printer {m N : ℕ} (constBit : Fin N → ZMod 2)
    (a₁ a₂ b c : Fin N → Fin m) : QuadPrinter m N where
  constBit := constBit
  lin i u := (if u = a₁ i then 1 else 0) + (if u = a₂ i then 1 else 0)
  quad i u v := if (u = b i ∧ v = c i) ∨ (u = c i ∧ v = b i) then 1 else 0

/-- Purely algebraic, polynomial-time-checkable `BeamNull` crosstalk-cancellation certificate
for `(G, y)`: a beam weight vector `v : Fin N → ZMod 2` canceling every quadratic pair and every
linear dial while hitting a `0 = 1` parity contradiction against `y`. -/
structure BeamNullCert {m N : ℕ} (G : QuadPrinter m N) (y : Fin N → ZMod 2) where
  v : Fin N → ZMod 2
  hQuad : ∀ a b : Fin m, a < b → ∑ i : Fin N, v i * G.quad i a b = 0
  hLin : ∀ a : Fin m, ∑ i : Fin N, v i * G.lin i a = 0
  hMismatch : ∑ i : Fin N, v i * (G.constBit i + y i) = 1

/-- Self-verifying recursive `SplitBranch` refutation tree for `(G, y)`:
* `leaf cert`: direct `BeamNullCert G y` contradiction (`0 = 1`);
* `branch h left right`: splits on hub dial `x h ∈ {0, 1}` against the SAME global output `y`. -/
inductive SplitBranchTree {m N : ℕ} : QuadPrinter m N → (Fin N → ZMod 2) → Type where
  | leaf {G : QuadPrinter m N} {y : Fin N → ZMod 2} (cert : BeamNullCert G y) :
      SplitBranchTree G y
  | branch {G : QuadPrinter m N} {y : Fin N → ZMod 2} (h : Fin m)
      (left : SplitBranchTree (G.subst h 0) y)
      (right : SplitBranchTree (G.subst h 1) y) :
      SplitBranchTree G y

/-- Maximum split depth of a `SplitBranchTree`. -/
def SplitBranchTree.depth {m N : ℕ} {G : QuadPrinter m N} {y : Fin N → ZMod 2} :
    SplitBranchTree G y → ℕ
  | .leaf _ => 0
  | .branch _ l r => 1 + max l.depth r.depth

end AlgebraicRigidityIPS.LocalMaps
