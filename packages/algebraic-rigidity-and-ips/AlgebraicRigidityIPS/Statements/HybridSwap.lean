module

public import AlgebraicRigidityIPS.Statements.Expansion
public import AlgebraicRigidityIPS.Statements.LocalMaps
public import AlgebraicRigidityIPS.Statements.BooleanPolynomials

@[expose] public section

namespace AlgebraicRigidityIPS.HybridSwap

open AlgebraicRigidityIPS.LocalMaps

open AlgebraicRigidityIPS.Expansion

open AlgebraicRigidityIPS.BooleanPolynomials

open scoped BigOperators

private local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

section Section1Wave35BCore

/-- Exact 1-bit Kronecker delta over `ℤ`. -/
def deltaInt (a b : Bool) : ℤ := if a = b then 1 else 0

/-- Exact 1-bit `SWAP` crossing operator `[x = v] * [y = u]` over `ℤ`. -/
def swap1Bit (x y u v : Bool) : ℤ := deltaInt x v * deltaInt y u

/-- Exact 1-bit `I` identity crossing operator `[x = u] * [y = v]` over `ℤ`. -/
def id1Bit (x y u v : Bool) : ℤ := deltaInt x u * deltaInt y v

/-- Exact 1-bit unnormalized singlet factor `[x ≠ y] * (-1)^x` over `ℤ`. -/
def singlet1Bit (x y : Bool) : ℤ :=
  if x = y then 0 else (if x then -1 else 1)

/-- Binomial-sum quantity `R_row(λ, i) = ∑_{k=i}^λ C(λ, k) * 3^(λ - k)` (motivated by row-flattening
upper bounds for piece `i` in `λ`-bit `SWAP`). -/
def swapRowRank (lam i : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc i lam, Nat.choose lam k * 3 ^ (lam - k)

/-- Binomial-sum quantity `R_col(λ, i) = ∑_{m=0}^i C(λ, m) * 3^m` (motivated by column-flattening
upper bounds for piece `i` in `λ`-bit `SWAP`). -/
def swapColRank (lam i : ℕ) : ℕ :=
  ∑ m ∈ Finset.range (i + 1), Nat.choose lam m * 3 ^ m

/-- Balanced binary Counting-Tree Tensor Network (TTN) edge-bit budget for a fan-in-`f` `MAJ` gate. -/
def ttnBits : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | f + 2 =>
      let n := f + 2
      ttnBits (n / 2) + ttnBits (n - n / 2) + (Nat.log2 n + 1)
termination_by f => f
decreasing_by
  · omega
  · omega

end Section1Wave35BCore




end AlgebraicRigidityIPS.HybridSwap
