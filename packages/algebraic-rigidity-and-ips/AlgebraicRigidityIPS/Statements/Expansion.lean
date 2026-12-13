module

public import AlgebraicRigidityIPS.Statements.LocalMaps

@[expose] public section

namespace AlgebraicRigidityIPS.Expansion

open AlgebraicRigidityIPS.LocalMaps

open scoped BigOperators

private local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Structured `Goldreich4` printer specification (`g_i(x) = constBit_i + x_{a₁_i} + x_{a₂_i} + x_{b_i} x_{c_i}`)
with `4` distinct wires per pin, pairwise distinct quadratic pairs `{b_i, c_i}`, and max quadratic
dial degree `≤ Δ_Q`. -/
structure Goldreich4Spec (m N Δ_Q : ℕ) where
  constBit : Fin N → ZMod 2
  a₁ : Fin N → Fin m
  a₂ : Fin N → Fin m
  b : Fin N → Fin m
  c : Fin N → Fin m
  hDistinct : ∀ i : Fin N,
    a₁ i ≠ a₂ i ∧ a₁ i ≠ b i ∧ a₁ i ≠ c i ∧ a₂ i ≠ b i ∧ a₂ i ≠ c i ∧ b i ≠ c i
  hQuadDistinct : ∀ i j : Fin N, i ≠ j →
    ({b i, c i} : Finset (Fin m)) ≠ {b j, c j}
  hQuadDeg : ∀ v : Fin m, (Finset.univ.filter fun i : Fin N => b i = v ∨ c i = v).card ≤ Δ_Q

/-- Underlying `QuadPrinter m N` of a `Goldreich4Spec`. -/
def Goldreich4Spec.toPrinter {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q) : QuadPrinter m N :=
  goldreich4Printer spec.constBit spec.a₁ spec.a₂ spec.b spec.c

/-- Exact 4-wire variable set `{a₁ i, a₂ i, b i, c i}` of pin `i`. -/
def Goldreich4Spec.vars {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q) (i : Fin N) : Finset (Fin m) :=
  {spec.a₁ i, spec.a₂ i, spec.b i, spec.c i}

/-- Neighborhood `N_S(U) = ⋃_{i ∈ U} spec.vars i` in the 4-variable constraint graph. -/
def Goldreich4Spec.nbrs {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q) (U : Finset (Fin N)) :
    Finset (Fin m) :=
  U.biUnion spec.vars

/-- **4-Variable Boundary Expansion (`IsGoldreich4BoundaryExpander spec s_max`):**
Every nonempty pin subset `U` of size `≤ s_max` spans at least `(23/8) |U|` dials (`8 |N_S(U)| ≥ 23 |U|`),
which forces unique-neighbor boundary expansion `|∂₁^S(U)| ≥ (7/4) |U| > |U|`! -/
def IsGoldreich4BoundaryExpander {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q) (s_max : ℕ) : Prop :=
  ∀ U : Finset (Fin N), 1 ≤ U.card → U.card ≤ s_max → 23 * U.card ≤ 8 * (spec.nbrs U).card

end AlgebraicRigidityIPS.Expansion
