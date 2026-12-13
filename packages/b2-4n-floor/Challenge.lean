module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Challenge Interface: `4n - 8d` Full-`B_2` Circuit Lower Bounds, Computable BSK Variant, and Rational Farkas LP Barriers

Pure-Mathlib4 statement interface declaring full-16-gate `B_2` Boolean circuits (`B2Circuit`),
`d`-dimensional affine dispersers (`IsAffineDisperser`), Walsh–Hadamard coefficients (`walshCoeff`),
the computable bit-vector Ben-Sasson–Kopparty variant (`bskFnBits`, `bskDimTight`, `monicPolyOfBits`),
and rational LP specifications for the pairing, tuple, and extended local-potential transition systems,
together with the 16 `sorry`-stubbed headline theorems exported without `sorry` by `Solution.lean`.
(Uniform polynomial-time parameter selection and Turing-machine runtime bounds are not formalized.)
-/

@[expose] public section

namespace B2FourNFloor

open scoped BigOperators

/-! ## Full 16-Gate Binary Basis `B_2` Circuits -/

/-- All 16 binary Boolean operations `Bool → Bool → Bool`, each at unit gate cost `1`. -/
abbrev B2Op : Type := Bool → Bool → Bool

/-- A wire in a `B_2` circuit with `n` primary inputs and `g` earlier gates. -/
inductive B2Wire (n g : ℕ) : Type where
  | input (i : Fin n) : B2Wire n g
  | gate (u : Fin g) : B2Wire n g
deriving DecidableEq

/-- A single unit-cost `B_2` gate reading two strictly earlier wires. -/
structure B2Gate (n g : ℕ) : Type where
  op : B2Op
  left : B2Wire n g
  right : B2Wire n g

/-- Straight-line acyclic `B_2` program of `g` unit-cost gates on `n` Boolean inputs. -/
inductive B2Program (n : ℕ) : ℕ → Type where
  | empty : B2Program n 0
  | gate {g : ℕ} (prev : B2Program n g) (line : B2Gate n g) : B2Program n (g + 1)

/-- Multi-output Boolean circuit over the full 16-gate binary basis `B_2`. -/
structure B2Circuit (n m : ℕ) : Type where
  size : ℕ
  program : B2Program n size
  outputs : Fin m → B2Wire n size

/-- Evaluate every gate in a `B2Program` on input vector `x : Fin n → Bool`. -/
def B2Program.eval {n : ℕ} : ∀ {g : ℕ}, B2Program n g → (Fin n → Bool) → Fin g → Bool
  | 0, .empty, _ => Fin.elim0
  | _ + 1, .gate prev line, x =>
      let prevEval := prev.eval x
      let tracePrev : B2Wire n _ → Bool := fun w =>
        match w with | .input i => x i | .gate u => prevEval u
      Fin.lastCases (line.op (tracePrev line.left) (tracePrev line.right)) prevEval

/-- Evaluate any wire (input or gate) in a `B2Program`. -/
def B2Program.trace {n g : ℕ} (P : B2Program n g) (x : Fin n → Bool) : B2Wire n g → Bool
  | .input i => x i
  | .gate u => P.eval x u

/-- Evaluate a `B2Circuit n m` on `x : Fin n → Bool`. -/
def B2Circuit.eval {n m : ℕ} (C : B2Circuit n m) (x : Fin n → Bool) : Fin m → Bool :=
  fun j => C.program.trace x (C.outputs j)

/-! ## `𝔽_2` Conversions, Affine Dispersers, and Walsh–Hadamard Coefficients -/

/-- Map `Bool` to `ZMod 2`. -/
def boolToZ2 (b : Bool) : ZMod 2 := if b then 1 else 0

/-- Map `ZMod 2` to `Bool`. -/
def z2ToBool (z : ZMod 2) : Bool := decide (z = 1)

/-- Coordinatewise `Bool → ZMod 2` vector conversion. -/
def boolVecToZ2 {n : ℕ} (x : Fin n → Bool) : Fin n → ZMod 2 := fun i => boolToZ2 (x i)

/-- Membership of `x : Fin n → Bool` in the affine subspace `x₀ + W ⊆ 𝔽_2^n`. -/
def inAff {n : ℕ} (x₀ : Fin n → ZMod 2) (W : Submodule (ZMod 2) (Fin n → ZMod 2))
    (x : Fin n → Bool) : Prop :=
  boolVecToZ2 x - x₀ ∈ W

/-- **Affine Disperser of Dimension `d`:** `f : (Fin n → Bool) → Bool` is non-constant on every
affine subspace `x₀ + W ⊆ 𝔽_2^n` of dimension at least `d`. -/
def IsAffineDisperser {n : ℕ} (f : (Fin n → Bool) → Bool) (d : ℕ) : Prop :=
  ∀ (x₀ : Fin n → ZMod 2) (W : Submodule (ZMod 2) (Fin n → ZMod 2)),
    d ≤ Module.finrank (ZMod 2) W →
    ∃ x y : Fin n → Bool, inAff x₀ W x ∧ inAff x₀ W y ∧ f x ≠ f y

/-- Explicit `O(log n)` dimension budget for probabilistic affine dispersers. -/
def logDisperserDim (n : ℕ) : ℕ :=
  Nat.log 2 n + Nat.log 2 (Nat.log 2 n + 2) + 3

def z2Sign (z : ZMod 2) : ℤ := if z = 0 then 1 else -1
def boolSign (b : Bool) : ℤ := if b then -1 else 1
def z2Dot {n : ℕ} (a b : Fin n → ZMod 2) : ZMod 2 := ∑ i : Fin n, a i * b i

/-- Exact integer Walsh–Hadamard coefficient `W_f(α) = ∑_x (-1)^{f(x) + α · x}`. -/
def walshCoeff {n : ℕ} (f : (Fin n → Bool) → Bool) (α : Fin n → ZMod 2) : ℤ :=
  ∑ x : Fin n → Bool, boolSign (f x) * z2Sign (z2Dot α (boolVecToZ2 x))

/-! ## Computable Bit-Vector Ben-Sasson–Kopparty Affine Disperser Variant -/

/-- Pad an `M`-bit Boolean function to `N ≥ M` bits by ignoring trailing coordinates. -/
def padBoolFn {M N : ℕ} (hMN : M ≤ N) (f : (Fin M → Bool) → Bool) : (Fin N → Bool) → Bool :=
  fun x => f (fun i => x (Fin.castLE hMN i))

/-- Strictly decreasing positive block weights `w(i) = r - i` (`r, r-1, ..., 1`). -/
def bskWeight (r : ℕ) (i : Fin r) : ℕ := r - i.val

/-- Tightened Ben-Sasson–Kopparty affine-disperser dimension threshold on `N = r * n` bits. -/
def bskDimTight (n r t : ℕ) : ℕ :=
  max ((t - 1) * n + (r - t + 1) * (r + t - 2) / 2)
      (r * (r + 1) / 2 + (n - 2) + (r - t) * ((n - 2) / t)) + 1

def gf2Zero (n : ℕ) : Vector Bool n := Vector.ofFn fun _ => false
def gf2One (n : ℕ) : Vector Bool n := Vector.ofFn fun j => decide (j.val = 0)
def gf2Add {n : ℕ} (a b : Vector Bool n) : Vector Bool n :=
  Vector.ofFn fun j => xor (a.get j) (b.get j)
def gf2MulX {n : ℕ} (pLow : Fin n → Bool) (a : Vector Bool n) : Vector Bool n :=
  let top : Bool := if h : 0 < n then a.get ⟨n - 1, Nat.sub_lt h Nat.zero_lt_one⟩ else false
  Vector.ofFn fun j =>
    let shifted : Bool :=
      if h : 0 < j.val then a.get ⟨j.val - 1, Nat.lt_trans (Nat.sub_lt h Nat.zero_lt_one) j.isLt⟩ else false
    xor shifted (top && pLow j)
def gf2MulList {n : ℕ} (pLow : Fin n → Bool) (a : Vector Bool n) : List Bool → Vector Bool n
  | [] => gf2Zero n
  | bit :: rest =>
      let cur := gf2MulX pLow (gf2MulList pLow a rest)
      if bit then gf2Add a cur else cur
def gf2Mul {n : ℕ} (pLow : Fin n → Bool) (a b : Vector Bool n) : Vector Bool n :=
  gf2MulList pLow a b.toList
def gf2Sq {n : ℕ} (pLow : Fin n → Bool) (a : Vector Bool n) : Vector Bool n :=
  gf2Mul pLow a a
def gf2Pow2m1 {n : ℕ} (pLow : Fin n → Bool) (x : Vector Bool n) : ℕ → Vector Bool n
  | 0 => gf2One n
  | w + 1 => gf2Mul pLow x (gf2Sq pLow (gf2Pow2m1 pLow x w))
def symDPStepBits {n : ℕ} (pLow : Fin n → Bool) (y : Vector Bool n) :
    List (Vector Bool n) → List (Vector Bool n)
  | [] => []
  | d0 :: rest =>
      d0 :: List.zipWith (fun cur prev => gf2Add cur (gf2Mul pLow y prev)) rest (d0 :: rest)
def symDPBits {n : ℕ} (pLow : Fin n → Bool) (t : ℕ) (ys : List (Vector Bool n)) :
    List (Vector Bool n) :=
  ys.foldl (fun dp y => symDPStepBits pLow y dp) (gf2One n :: List.replicate t (gf2Zero n))

/-- **Computable Bit-Vector BSK Variant `bskFnBits`:**
Evaluates bit 0 of `Sym_t^r(x_0^(2^r - 1), ..., x_{r-1}^(2^1 - 1))` in `𝔽_2[X] / (X^n + pLow)`
given `(n, r, t)` and the low `n` bits `pLow` of a monic degree-`n` modulus. -/
def bskFnBits {n : ℕ} (pLow : Fin n → Bool) (r t : ℕ) (x : Fin (r * n) → Bool) : Bool :=
  let blocks : List (Vector Bool n) :=
    List.ofFn fun i : Fin r =>
      gf2Pow2m1 pLow (Vector.ofFn fun j : Fin n => x (finProdFinEquiv (i, j))) (bskWeight r i)
  let res : Vector Bool n := (symDPBits pLow t blocks).getD t (gf2Zero n)
  if h : 0 < n then res.get ⟨0, h⟩ else false

/-- The monic degree-`n` polynomial `X^n + ∑ j : Fin n, pLow_j X^j` over `ZMod 2`. -/
noncomputable def monicPolyOfBits {n : ℕ} (pLow : Fin n → Bool) : Polynomial (ZMod 2) :=
  Polynomial.X ^ n + ∑ j : Fin n, Polynomial.C (boolToZ2 (pLow j)) * Polynomial.X ^ j.val

/-! ## Beyond-`4n` Farkas Barrier LP Specifications -/
structure UniversalPairPotential (c γ α β : ℚ) : Prop where
  case1a : (1 - c) * γ + (1 - c) * α - β ≤ 0
  case1b : (1 - c) * γ + (2 - c) * α - β ≤ 2
  case2 : (1 - c) * γ + (1 - c) * α - β ≤ 1
  case3 : (1 - c) * γ + (2 - c) * α - β ≤ 2
  case4 : c * γ - (2 - c) * α + β ≤ 2
  case5_k1 : (2 - c) * γ + (1 - c) * α - β ≤ 3
  case5_k2 : (3 - 2 * c) * γ + (3 - 2 * c) * α - 2 * β ≤ 4
structure PureANDChainTripletPotential (γ α β₃ : ℚ) : Prop where
  t3_case1a : α - β₃ ≤ 1
  t3_case1b : 2 * α - β₃ ≤ 2
  t3_case4 : γ - 2 * α + β₃ ≤ 3
  t3_case5_k1 : γ + α - β₃ ≤ 3
  t3_case5_k2 : γ + 3 * α - 2 * β₃ ≤ 4
structure FullB2HybridPairTripletPotential (γ α β₂ β₃ : ℚ) : Prop where
  p2_case1a : -β₂ ≤ 0
  p2_case1b : α - β₂ ≤ 2
  p2_case3 : α - β₂ ≤ 2
  p2_case4_xor : γ - α + β₂ ≤ 2
  p2_case5_k1 : γ - β₂ ≤ 3
  p2_case5_k2 : γ + α - 2 * β₂ ≤ 4
  t3_case1a : α - β₃ ≤ 1
  t3_case1b : 2 * α - β₃ ≤ 2
  t3_case4_and : γ - 2 * α + β₃ ≤ 3
  t3_case5_k1 : γ + α - β₃ ≤ 3
  t3_case5_k2 : γ + 3 * α - 2 * β₃ ≤ 4
  mix_case5 : γ + 2 * α - β₂ - β₃ ≤ 4
structure ExtendedLocalPotential (γ wA wX α β₂ β₃ δ : ℚ) : Prop where
  norm_wA : wA ≤ 1
  norm_wX : wX ≤ 1
  norm_delta : δ ≤ α
  case4_xor_deg3 : γ - α + β₂ - wA - wX ≤ 0
  case1b_2eqs_deg2 : α - β₂ - 2 * wX ≤ 0
  case4_oppAND_deg3 : γ - α + β₂ - 2 * wA ≤ 0
  case1b_1eq_1AND_deg2 : α - β₂ - wA - wX ≤ 0
  case3_oppAND_eq : α - β₂ - wA - wX ≤ 0
  case1b_r_deg1 : α - δ - β₂ - 2 * wX ≤ 0
  case4_deg1_deg1 : γ - α + 2 * δ - wA - wX ≤ 0
  case5_k1 : γ - β₂ - 2 * wA - wX ≤ 0
  case5_k2 : γ + α - 2 * β₂ - 3 * wA - wX ≤ 0
  t3_case1b : 2 * α - β₃ - 2 * wX ≤ 0
  t3_case4 : γ - 2 * α + β₃ - 3 * wA ≤ 0
  t3_case5_k2 : γ + 3 * α - 2 * β₃ - 4 * wA ≤ 0
  direct_xor_gadget : γ - wA - 3 * wX ≤ 0
  direct_and_gadget : γ - 3 * wA - wX ≤ 0
/-! ## Headline Theorems -/
theorem affineDisperser_b2_size_ge_3n {n d : ℕ} {f : (Fin n → Bool) → Bool}
    (hf : IsAffineDisperser f d) (C : B2Circuit n 1)
    (hcomp : ∀ x : Fin n → Bool, C.eval x 0 = f x) :
    3 * n ≤ C.size + 4 * d := by sorry

theorem mishra_santhanam_4n_minus_10d {n d : ℕ} {f : (Fin n → Bool) → Bool}
    (hf : IsAffineDisperser f d) (C : B2Circuit n 1)
    (hcomp : ∀ x : Fin n → Bool, C.eval x 0 = f x) :
    4 * n ≤ C.size + 10 * d := by sorry

theorem affineDisperser_b2_size_ge_4n_minus_8d {n d : ℕ} {f : (Fin n → Bool) → Bool}
    (hf : IsAffineDisperser f d) (C : B2Circuit n 1)
    (hcomp : ∀ x : Fin n → Bool, C.eval x 0 = f x) :
    4 * n ≤ C.size + 8 * d := by sorry

theorem exists_func_b2_size_ge_4n_sub_log (n : ℕ) (hn : 1 ≤ n) :
    ∃ f : (Fin n → Bool) → Bool,
      ∀ (C : B2Circuit n 1), (∀ x : Fin n → Bool, C.eval x 0 = f x) →
        4 * n ≤ C.size + 8 * logDisperserDim n := by sorry

theorem walsh_parseval_barrier {n : ℕ} (f : (Fin n → Bool) → Bool) :
    ∃ α : Fin n → ZMod 2, (2 ^ n : ℤ) ≤ (walshCoeff f α) ^ 2 := by sorry

theorem bskFnBits_b2_size_ge_4n_minus_8d {n r t : ℕ} (hn_prime : Nat.Prime n)
    (ht : 1 ≤ t) (htr : t ≤ r) (hrn : r ≤ n)
    (pLow : Fin n → Bool) (hp_irred : Irreducible (monicPolyOfBits pLow))
    (C : B2Circuit (r * n) 1) (hcomp : ∀ x : Fin (r * n) → Bool, C.eval x 0 = bskFnBits pLow r t x) :
    4 * (r * n) ≤ C.size + 8 * bskDimTight n r t := by sorry

theorem exists_irred_monicPolyOfBits (n : ℕ) (hn : 1 ≤ n) :
    ∃ pLow : Fin n → Bool, Irreducible (monicPolyOfBits pLow) := by sorry

theorem explicit_bsk_milestone_gt_3n
    (pLow : Fin 1801 → Bool) (hp_irred : Irreducible (monicPolyOfBits pLow))
    (C : B2Circuit (90 * 1801) 1)
    (hcomp : ∀ x, C.eval x 0 = bskFnBits pLow 90 10 x) :
    486640 ≤ C.size ∧ 3 * (90 * 1801) < C.size := by sorry

theorem explicit_bsk_milestone_gt_3_5n
    (pLow : Fin 22027 → Bool) (hp_irred : Irreducible (monicPolyOfBits pLow))
    (C : B2Circuit (306 * 22027) 1)
    (hcomp : ∀ x, C.eval x 0 = bskFnBits pLow 306 18 x) :
    23591280 ≤ C.size ∧ 7 * (306 * 22027) < 2 * C.size := by sorry

theorem explicit_computable_bskBits_asymptotic_4n_sub_4_5 :
    ∀ K : ℕ, 1 ≤ K → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ (n r t : ℕ) (hMN : r * n ≤ N) (pLow : Fin n → Bool),
        Nat.Prime n ∧ Irreducible (monicPolyOfBits pLow) ∧
        let f : (Fin N → Bool) → Bool := padBoolFn hMN (bskFnBits pLow r t)
        ∀ C : B2Circuit N 1, (∀ x, C.eval x 0 = f x) →
          (4 * K - 1) * N ≤ K * C.size := by sorry

theorem explicit_computable_bskBits_4n_sub_n45 :
    ∀ N : ℕ, 2 ^ 50 ≤ N →
      ∃ (n r t : ℕ) (hMN : r * n ≤ N) (pLow : Fin n → Bool),
        Nat.Prime n ∧ Irreducible (monicPolyOfBits pLow) ∧
        let f : (Fin N → Bool) → Bool := padBoolFn hMN (bskFnBits pLow r t)
        ∀ C : B2Circuit N 1, (∀ x, C.eval x 0 = f x) →
          4 * N ≤ C.size + 2 ^ 15 * 2 ^ (4 * (Nat.log 2 N / 5)) ∧
          (2 ^ (4 * (Nat.log 2 N / 5))) ^ 5 ≤ N ^ 4 := by sorry

theorem universal_pair_farkas_le_4 {c γ α β : ℚ} (h : UniversalPairPotential c γ α β) :
    γ ≤ 4 := by sorry

theorem universal_pair_farkas_alpha_ge_4 {c α β : ℚ} (h : UniversalPairPotential c 4 α β) :
    4 ≤ α ∧ 8 ≤ 4 + α := by sorry

theorem triplet_pure_and_chain_5n_tight :
    PureANDChainTripletPotential 5 5 8 ∧
    (∀ γ α β₃, PureANDChainTripletPotential γ α β₃ → γ ≤ 5) ∧
    (∀ α β₃, PureANDChainTripletPotential 5 α β₃ → 5 ≤ α) := by sorry

theorem full_b2_hybrid_triplet_barrier_4n :
    FullB2HybridPairTripletPotential 4 4 2 6 ∧
    (∀ γ α β₂ β₃, FullB2HybridPairTripletPotential γ α β₂ β₃ → γ ≤ 4) ∧
    (∀ α β₂ β₃, FullB2HybridPairTripletPotential 4 α β₂ β₃ → 4 ≤ α) := by sorry

theorem extended_local_potential_barrier_4n :
    ExtendedLocalPotential 4 1 1 4 2 6 0 ∧
    (∀ γ wA wX α β₂ β₃ δ, ExtendedLocalPotential γ wA wX α β₂ β₃ δ → γ ≤ 4) := by sorry

end B2FourNFloor
