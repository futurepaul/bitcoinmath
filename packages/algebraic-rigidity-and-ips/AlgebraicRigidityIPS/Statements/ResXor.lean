module

public import AlgebraicRigidityIPS.Statements.Expansion
public import AlgebraicRigidityIPS.Statements.LocalMaps
public import AlgebraicRigidityIPS.Statements.HybridSwap
public import AlgebraicRigidityIPS.Statements.PolynomialCalculus
public import AlgebraicRigidityIPS.Statements.BooleanPolynomials

@[expose] public section

namespace AlgebraicRigidityIPS.ResXor

open AlgebraicRigidityIPS.LocalMaps

open AlgebraicRigidityIPS.Expansion

open AlgebraicRigidityIPS.BooleanPolynomials

open AlgebraicRigidityIPS.HybridSwap

open AlgebraicRigidityIPS.PolynomialCalculus

open scoped BigOperators Classical

private local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

section Section1IPBentAndQuadricObstruction

/-- Ambient `2b`-bit block space `𝔽₂^b × 𝔽₂^b`. -/
abbrev IPVec (b : ℕ) := (Fin b → ZMod 2) × (Fin b → ZMod 2)

/-- Inner product gadget `IP_b(x, y) = ∑ j, x j * y j` over `ZMod 2`. -/
def ipGadget (b : ℕ) (x y : Fin b → ZMod 2) : ZMod 2 :=
  ∑ j : Fin b, x j * y j

/-- Exact `±1` character of `ZMod 2` in `ℤ`. -/
def signZ2 (z : ZMod 2) : ℤ :=
  if z = 0 then 1 else -1

/-- Exact fiber `Q_z = IP_b⁻¹(z)` in `IPVec b`. -/
def ipFiber (b : ℕ) (z : ZMod 2) : Finset (IPVec b) :=
  Finset.univ.filter fun w => ipGadget b w.1 w.2 = z

end Section1IPBentAndQuadricObstruction


section Section3Bounty4BProofComplexityFallout

/-- Standard `4 * m` `PCR` Boolean + twin axioms over any field `K` in `2 * m` literals:
  `X_u^2 - X_u`, `X_{2v} + X_{2v+1} - 1`, and `X_{2v} * X_{2v+1}`. -/
noncomputable def pcrTwinAxioms (K : Type*) [Field K] (m : ℕ) (idx : Fin (4 * m)) :
    MvPolynomial (Fin (2 * m)) K :=
  if h1 : idx.val < 2 * m then
    MvPolynomial.X ⟨idx.val, h1⟩ * MvPolynomial.X ⟨idx.val, h1⟩ - MvPolynomial.X ⟨idx.val, h1⟩
  else if h2 : idx.val < 3 * m then
    let v := idx.val - 2 * m
    MvPolynomial.X ⟨2 * v, by omega⟩ + MvPolynomial.X ⟨2 * v + 1, by omega⟩ - 1
  else
    let v := idx.val - 3 * m
    MvPolynomial.X ⟨2 * v, by omega⟩ * MvPolynomial.X ⟨2 * v + 1, by omega⟩

/-- Full `PCR` axiom system combining `N` problem equations with the `4 * m` standard `PCR` axioms. -/
noncomputable def pcrAxioms (K : Type*) [Field K] {m N : ℕ}
    (prob : Fin N → MvPolynomial (Fin (2 * m)) K) (idx : Fin (N + 4 * m)) :
    MvPolynomial (Fin (2 * m)) K :=
  if h : idx.val < N then prob ⟨idx.val, h⟩
  else pcrTwinAxioms K m ⟨idx.val - N, by omega⟩

/-- Positive-variable `Goldreich4` pin polynomial in `MvPolynomial (Fin m) (ZMod 2)`. -/
noncomputable def goldreich4MvPin {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q)
    (y : Fin N → ZMod 2) (i : Fin N) : MvPolynomial (Fin m) (ZMod 2) :=
  MvPolynomial.X (spec.a₁ i) + MvPolynomial.X (spec.a₂ i) +
    MvPolynomial.X (spec.b i) * MvPolynomial.X (spec.c i) +
    MvPolynomial.C (spec.constBit i + y i)

/-- Standard `PC`/`NS` axiom system for `Goldreich4` over `ZMod 2` (`N` pins + `m` Boolean axioms). -/
noncomputable def goldreich4PCAxioms {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q)
    (y : Fin N → ZMod 2) (idx : Fin (N + m)) : MvPolynomial (Fin m) (ZMod 2) :=
  if h : idx.val < N then goldreich4MvPin spec y ⟨idx.val, h⟩
  else
    let v : Fin m := ⟨idx.val - N, by omega⟩
    MvPolynomial.X v * MvPolynomial.X v - MvPolynomial.X v

/-- Embedding of `Fin m` variables into even (positive) `PCR` literals `Fin (2 * m)`. -/
noncomputable def embedPosHom (K : Type*) [Field K] (m : ℕ) :
    MvPolynomial (Fin m) K →+* MvPolynomial (Fin (2 * m)) K :=
  (MvPolynomial.rename (R := K) fun v : Fin m => (⟨2 * v.val, by omega⟩ : Fin (2 * m))).toRingHom

/-- `Goldreich4` pin equations embedded in even `PCR` literals `Fin (2 * m)` (degree `≤ 2`). -/
noncomputable def goldreich4PCRProbAxioms {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q)
    (y : Fin N → ZMod 2) (i : Fin N) : MvPolynomial (Fin (2 * m)) (ZMod 2) :=
  embedPosHom (ZMod 2) m (goldreich4MvPin spec y i)

/-- Full `PCR` axiom system for `Goldreich4` over `ZMod 2`. -/
noncomputable def goldreich4PCRAxioms {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q)
    (y : Fin N → ZMod 2) : Fin (N + 4 * m) → MvPolynomial (Fin (2 * m)) (ZMod 2) :=
  pcrAxioms (ZMod 2) (goldreich4PCRProbAxioms spec y)

/-- A linear literal `⟨a, x⟩ = c` over `ZMod 2`. -/
structure ResXorLit (m : ℕ) where
  coeff : Fin m → ZMod 2
  rhs : ZMod 2

/-- Falsity polynomial `⟨a, x⟩ + c` in `BoolPoly m` (equals `0` iff the literal is satisfied). -/
def ResXorLit.falsityPoly {m : ℕ} (l : ResXorLit m) : BoolPoly m :=
  (∑ v : Fin m, l.coeff v • BoolPoly.var v) + BoolPoly.const l.rhs

/-- A `Res(⊕)` linear clause: a list of linear literals. -/
abbrev ResXorClause (m : ℕ) := List (ResXorLit m)

/-- Direct semantic satisfaction of a linear literal `⟨a, x⟩ = c` at assignment `x : Fin m → ZMod 2`. -/
def ResXorLit.satisfied {m : ℕ} (l : ResXorLit m) (x : Fin m → ZMod 2) : Prop :=
  (∑ v : Fin m, l.coeff v * x v) = l.rhs

/-- Direct semantic satisfaction of a linear clause `C` (disjunction of linear equations) at `x`. -/
def ResXorClause.satisfied {m : ℕ} (C : ResXorClause m) (x : Fin m → ZMod 2) : Prop :=
  ∃ l ∈ C, l.satisfied x

/-- Falsity polynomial `∏_{l ∈ C} falsityPoly(l)` in `BoolPoly m` (degree `≤ C.length`). -/
def clauseFalsityPoly {m : ℕ} : ResXorClause m → BoolPoly m
  | [] => 1
  | l :: ls => l.falsityPoly * clauseFalsityPoly ls

/-- General-DAG `Res(⊕)` (`Res-Lin` / `Sem-Lin`) derivation step for a `Goldreich4` instance
`(spec, y)`, combining the published Itsykson–Sokolov inference rules (`semWeak`, `res`, `sem2`)
with an enlarged `Goldreich4` axiom set:
  - `axiom_`: any linear clause `C` whose falsity polynomial is `q * pinPoly spec.toPrinter y i`
    with `q.deg ≤ 3` (an enlarged axiom set admitting both all 4 three-literal linear clauses and
    all 8 four-CNF clauses of every `Goldreich4` pin, so width lower bounds transfer directly to
    both standard encodings);
  - `semWeak`: semantic weakening (`lines[j] ⊨ C`, subsuming literal weakening, permutation,
    duplicate contraction, and deleting semantically redundant disjuncts);
  - `res`: general-side-clause resolution from `(⟨a, 0⟩ :: D₁)` and `(⟨a, 1⟩ :: D₂)` to
    `D₁ ++ D₂` (with arbitrary side clauses `D₁, D₂`);
  - `sem2`: `Sem-Lin` two-premise semantic implication (`lines[j] ∧ lines[k] ⊨ C`). -/
inductive ResXorStep {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q) (y : Fin N → ZMod 2)
    (lines : List (ResXorClause m)) (idx : ℕ) (C : ResXorClause m) : Prop where
  | axiom_ (i : Fin N) (q : BoolPoly m) (hqDeg : q.deg ≤ 3)
      (hC : clauseFalsityPoly C = q * pinPoly spec.toPrinter y i) :
      ResXorStep spec y lines idx C
  | semWeak (j : ℕ) (hj : j < idx) (hj_lt : j < lines.length)
      (himp : ∀ x : Fin m → ZMod 2, lines[j].satisfied x → C.satisfied x) :
      ResXorStep spec y lines idx C
  | res (a : Fin m → ZMod 2) (D₁ D₂ : ResXorClause m) (j k : ℕ)
      (hj : j < idx) (hk : k < idx) (hj_lt : j < lines.length) (hk_lt : k < lines.length)
      (h0 : lines[j] = ⟨a, 0⟩ :: D₁) (h1 : lines[k] = ⟨a, 1⟩ :: D₂) (hC : C = D₁ ++ D₂) :
      ResXorStep spec y lines idx C
  | sem2 (j k : ℕ) (hj : j < idx) (hk : k < idx)
      (hj_lt : j < lines.length) (hk_lt : k < lines.length)
      (himp : ∀ x : Fin m → ZMod 2, lines[j].satisfied x → lines[k].satisfied x → C.satisfied x) :
      ResXorStep spec y lines idx C

/-- A General-DAG `Res(⊕)` (`Res-Lin` / `Sem-Lin`) refutation of `(spec, y)` ending in `[]`. -/
structure ResXorProof {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q) (y : Fin N → ZMod 2) where
  lines : List (ResXorClause m)
  valid : ∀ (idx : ℕ) (hidx : idx < lines.length), ResXorStep spec y lines idx lines[idx]
  refutes : lines.getLast? = some []

/-- Maximum falsity-polynomial degree `max_{C ∈ lines} deg(clauseFalsityPoly C)` across all lines
(bounded above by the maximum across all clauses of semantic affine-codimension width, duplicate-free
literal count, and raw list length `maxWidth`). -/
def ResXorProof.maxPolyDeg {m N Δ_Q : ℕ} {spec : Goldreich4Spec m N Δ_Q} {y : Fin N → ZMod 2}
    (pf : ResXorProof spec y) : ℕ :=
  pf.lines.foldr (fun C acc => max (clauseFalsityPoly C).deg acc) 0

/-- Maximum raw literal-list length across all lines of a General-DAG `Res(⊕)` refutation. -/
def ResXorProof.maxWidth {m N Δ_Q : ℕ} {spec : Goldreich4Spec m N Δ_Q} {y : Fin N → ZMod 2}
    (pf : ResXorProof spec y) : ℕ :=
  pf.lines.foldr (fun C acc => max C.length acc) 0

end Section3Bounty4BProofComplexityFallout


theorem evenLiteralIndex_lt {w : ℕ} (j : Fin w) : 2 * j.val < 2 * w := by
  have hj := j.isLt
  omega

theorem oddLiteralIndex_lt {w : ℕ} (j : Fin w) : 2 * j.val + 1 < 2 * w := by
  have hj := j.isLt
  omega

end AlgebraicRigidityIPS.ResXor
