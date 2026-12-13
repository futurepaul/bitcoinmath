module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Ring

/-!
# Models for the standalone Challenge

These are the model declarations and supporting facts used by the Challenge
statements, extracted from the corresponding proof modules.
-/

@[expose] public section

set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

open scoped BigOperators Matrix ComplexConjugate Polynomial

/-! ## Full-basis circuits and curve pullbacks -/

namespace RhoFloor.FullB2Beyond3nFloor

/-- All 16 binary Boolean operations `Bool → Bool → Bool`, each at unit gate cost `1`. -/
abbrev B2Op : Type := Bool → Bool → Bool

/-- A wire in a `B_2` circuit with `n` primary inputs and `g` earlier gates. -/
inductive B2Wire (n g : ℕ) : Type where
  | input (i : Fin n) : B2Wire n g
  | gate (u : Fin g) : B2Wire n g
deriving DecidableEq

/-- Embed a wire from `g` gates into `g + 1` gates. -/
def B2Wire.castSucc {n g : ℕ} : B2Wire n g → B2Wire n (g + 1)
  | .input i => .input i
  | .gate u => .gate u.castSucc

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

/-- Map `Bool` to `ZMod 2`. -/
def boolToZ2 (b : Bool) : ZMod 2 := if b then 1 else 0

/-- Map `ZMod 2` to `Bool`. -/
def z2ToBool (z : ZMod 2) : Bool := decide (z = 1)

/-- Coordinatewise `Bool ↔ ZMod 2` vector conversions. -/
def boolVecToZ2 {n : ℕ} (x : Fin n → Bool) : Fin n → ZMod 2 := fun i => boolToZ2 (x i)

/-- Membership of `x : Fin n → Bool` in the affine subspace `x₀ + W ⊆ 𝔽_2^n`. -/
def inAff {n : ℕ} (x₀ : Fin n → ZMod 2) (W : Submodule (ZMod 2) (Fin n → ZMod 2))
    (x : Fin n → Bool) : Prop :=
  boolVecToZ2 x - x₀ ∈ W

/-- **Affine Disperser of Dimension `d`:** `f : (Fin n → Bool) → Bool` is non-constant on EVERY
affine subspace `x₀ + W ⊆ 𝔽_2^n` of dimension `≥ d`. -/
def IsAffineDisperser {n : ℕ} (f : (Fin n → Bool) → Bool) (d : ℕ) : Prop :=
  ∀ (x₀ : Fin n → ZMod 2) (W : Submodule (ZMod 2) (Fin n → ZMod 2)),
    d ≤ Module.finrank (ZMod 2) W →
    ∃ x y : Fin n → Bool, inAff x₀ W x ∧ inAff x₀ W y ∧ f x ≠ f y

/-- Exact concrete sublinear dimension `d(n) = ⌊log₂ n⌋ + ⌊log₂(⌊log₂ n⌋ + 2)⌋ + 3`. -/
def logDisperserDim (n : ℕ) : ℕ :=
  Nat.log 2 n + Nat.log 2 (Nat.log 2 n + 2) + 3

def z2Sign (z : ZMod 2) : ℤ := if z = 0 then 1 else -1

def boolSign (b : Bool) : ℤ := if b then -1 else 1

def z2Dot {n : ℕ} (a b : Fin n → ZMod 2) : ZMod 2 := ∑ i : Fin n, a i * b i

/-- Exact integer Walsh–Hadamard coefficient `W_f(α) = ∑_x (-1)^{f(x) + α·x}`. -/
def walshCoeff {n : ℕ} (f : (Fin n → Bool) → Bool) (α : Fin n → ZMod 2) : ℤ :=
  ∑ x : Fin n → Bool, boolSign (f x) * z2Sign (z2Dot α (boolVecToZ2 x))

/-- Block encoding mapping `x : Fin m → Bool` to `m` blocks of `L` bits using `(u₀, u₁)`. -/
def blockEncode {m L : ℕ} (u₀ u₁ : Fin L → Bool) (x : Fin m → Bool) : Fin (m * L) → Bool :=
  fun idx =>
    if hq : idx.val / L < m then
      if hr : idx.val % L < L then
        if x ⟨idx.val / L, hq⟩ then u₁ ⟨idx.val % L, hr⟩ else u₀ ⟨idx.val % L, hr⟩
      else false
    else false

/-- Canonical `(2 * L)`-bit affine point encoding `(x, y)` (little-endian `x` in `0..L-1`, `y` in `L..2L-1`). -/
def ecPointBits (L x y : ℕ) : Fin (2 * L) → Bool :=
  fun i => if i.val < L then x.testBit i.val else y.testBit (i.val - L)

def secp256k1_p : ℕ := 2 ^ 256 - 2 ^ 32 - 977

def secp256k1_Gx : ℕ := 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798

def secp256k1_Gy : ℕ := 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8

def secp256k1_G2x : ℕ := 0xC6047F9441ED7D6D3045406E95C07CD85C778E4B8CEF3CA7ABAC09B95C709EE5

def secp256k1_G2y : ℕ := 0x1AE168FEA63DC339A3C58419466CEAEEF7F632653266D0E1236431A950CFE52A

def p521_p : ℕ := 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff

def p521_a : ℕ := p521_p - 3

def p521_b : ℕ := 0x0051953EB9618E1C9A1F929A21A0B68540EEA2DA725B99B315F3B8B489918EF109E156193951EC7E937B1652C0BD3BB1BF073573DF883D2C34F1EF451FD46B503F00

def p521_Gx : ℕ := 0x00C6858E06B70404E9CD9E3ECB662395B4429C648139053FB521F828AF606B4D3DBAA14B5E77EFE75928FE1DC127A2FFA8DE3348B3C1856A429BF97E7E31C2E5BD66

def p521_Gy : ℕ := 0x011839296A789A3BC0045C8A5FB42C7D1BD998F54449579B446817AFBD17273E662C97EE72995EF42640C550B9013FAD0761353C7086A272C24088BE94769FD16650

def p521_G2x : ℕ := 0x433C219024277E7E682FCB288148C282747403279B1CCC06352C6E5505D769BE97B3B204DA6EF55507AA104A3A35C5AF41CF2FA364D60FD967F43E3933BA6D783D

def p521_G2y : ℕ := 0xF4BB8CC7F86DB26700A7F3ECEEEED3F0B5C6B5107C4DA97740AB21A29906C42DBBB3E377DE9F251F6B93937FA99A3248F4EAFCBE95EDC0F4F71BE356D661F41B02

def smart11_p : ℕ := 11

def smart11_a : ℕ := 1

def smart11_b : ℕ := 5

def smart11_Gx : ℕ := 0

def smart11_Gy : ℕ := 4

def smart11_G2x : ℕ := 5

def smart11_G2y : ℕ := 5

end RhoFloor.FullB2Beyond3nFloor

/-! ## Explicit dispersers and gate-elimination potentials -/

namespace RhoFloor.Explicit4nAffineDisperserFloor

open RhoFloor.FullB2Beyond3nFloor

/-- Strictly decreasing positive block weights `w(i) = r - i` (`r, r-1, ..., 1`). -/
def bskWeight (r : ℕ) (i : Fin r) : ℕ := r - i.val

/-- Frobenius product `bskPow x w = ∏_{b < w} x^(2^b) = x^(2^w - 1)` (computed in `O(w)` ops!). -/
def bskPow {R : Type*} [CommSemiring R] (x : R) (w : ℕ) : R :=
  ∏ b : Fin w, x ^ (2 ^ b.val)

/-- One `O(t)` dynamic-programming update step for elementary symmetric polynomials. -/
def symDPStep {R : Type*} [CommSemiring R] (y : R) : List R → List R
  | [] => []
  | d0 :: rest => d0 :: List.zipWith (fun cur prev => cur + y * prev) rest (d0 :: rest)

/-- Polynomial-time `O(r · t)` DP evaluator for all elementary symmetric polynomials `0..t`. -/
def symDP {R : Type*} [CommSemiring R] (t : ℕ) (ys : List R) : List R :=
  ys.foldl (fun dp y => symDPStep y dp) (1 :: List.replicate t 0)

/-- Explicit `O(r^2)`-field-op DP evaluator for `bskSym r t x`! -/
def bskSymDP {R : Type*} [CommSemiring R] (r t : ℕ) (x : Fin r → R) : R :=
  (symDP t (List.ofFn fun i : Fin r => bskPow (x i) (bskWeight r i))).getD t 0

/-- Exact tightened Ben-Sasson–Kopparty affine-disperser dimension threshold on `N = r * n` bits. -/
def bskDimTight (n r t : ℕ) : ℕ :=
  max ((t - 1) * n + (r - t + 1) * (r + t - 2) / 2)
      (r * (r + 1) / 2 + (n - 2) + (r - t) * ((n - 2) / t)) + 1

/-- Block-reshaping linear equivalence `(Fin (r * n) → ZMod 2) ≃ₗ[ZMod 2] (Fin r → K)`
from any `ZMod 2`-linear isomorphism `e : (Fin n → ZMod 2) ≃ₗ[ZMod 2] K`. -/
def blockFieldEquiv {K : Type*} [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (e : (Fin n → ZMod 2) ≃ₗ[ZMod 2] K) (r : ℕ) :
    (Fin (r * n) → ZMod 2) ≃ₗ[ZMod 2] (Fin r → K) where
  toFun := fun v i => e (fun j => v (finProdFinEquiv (i, j)))
  invFun := fun w idx => e.symm (w (finProdFinEquiv.symm idx).1) (finProdFinEquiv.symm idx).2
  left_inv := fun v => by
    funext idx
    dsimp only
    rw [e.symm_apply_apply]
    have hidx : finProdFinEquiv ((finProdFinEquiv.symm idx).1, (finProdFinEquiv.symm idx).2) = idx := by
      rw [Prod.mk.eta, finProdFinEquiv.apply_symm_apply]
    rw [hidx]
  right_inv := fun w => by
    funext i
    dsimp only
    have h : (fun j : Fin n => e.symm (w (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1)
        (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2) = e.symm (w i) := by
      funext j; simp
    rw [h, e.apply_symm_apply]
  map_add' := fun u v => by
    funext i
    change e ((fun j => u (finProdFinEquiv (i, j))) + (fun j => v (finProdFinEquiv (i, j)))) = _
    exact e.map_add _ _
  map_smul' := fun c v => by
    funext i
    change e (c • (fun j => v (finProdFinEquiv (i, j)))) = _
    exact e.map_smul _ _

/-- **EXPLICIT POLYNOMIAL-TIME AFFINE DISPERSER (`bskFn`):**
Evaluates `π(bskSymDP r t (blockFieldEquiv e r (boolVecToZ2 x)))` in `O(r^2)` field operations
(`O(N^2)` bit operations)! -/
def bskFn {K : Type*} [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (e : (Fin n → ZMod 2) ≃ₗ[ZMod 2] K) (π : K →ₗ[ZMod 2] ZMod 2)
    (r t : ℕ) (x : Fin (r * n) → Bool) : Bool :=
  z2ToBool (π (bskSymDP r t (blockFieldEquiv e r (boolVecToZ2 x))))

/-- Canonical basis equivalence `(Fin n → ZMod 2) ≃ₗ[ZMod 2] GaloisField 2 n` for `n ≥ 1`. -/
noncomputable def galoisBasisEquiv (n : ℕ) (hn : n ≠ 0) :
    (Fin n → ZMod 2) ≃ₗ[ZMod 2] GaloisField 2 n :=
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (finCongr (GaloisField.finrank 2 hn))).trans
    (Module.finBasis (ZMod 2) (GaloisField 2 n)).equivFun.symm

/-- Canonical nonzero linear projection `GaloisField 2 n →ₗ[ZMod 2] ZMod 2` (coordinate 0). -/
noncomputable def galoisCoord0 (n : ℕ) (hn : 1 ≤ n) : GaloisField 2 n →ₗ[ZMod 2] ZMod 2 :=
  (LinearMap.proj (⟨0, hn⟩ : Fin n)).comp (galoisBasisEquiv n (by omega)).symm.toLinearMap

/-- Canonical explicit `bskFn` instantiated on `GaloisField 2 n`. -/
noncomputable def galoisBskFn (n r t : ℕ) (hn : 1 ≤ n) : (Fin (r * n) → Bool) → Bool :=
  bskFn (galoisBasisEquiv n (by omega)) (galoisCoord0 n hn) r t

/-- Padding lemma: extending an `M`-bit `D`-affine disperser to `N ≥ M` bits (ignoring the
trailing `N - M` coordinates) produces an explicit `(D + (N - M))`-affine disperser! -/
def padBoolFn {M N : ℕ} (hMN : M ≤ N) (f : (Fin M → Bool) → Bool) : (Fin N → Bool) → Bool :=
  fun x => f (fun i => x (Fin.castLE hMN i))

/-- Zero vector in `𝔽_2^n` (100% computable, strict `Vector Bool n`). -/
def gf2Zero (n : ℕ) : Vector Bool n := Vector.ofFn fun _ => false

/-- Multiplicative identity `1` in `𝔽_2[X]/(p)` (`bit 0 = true`, others `false`; strict `Vector Bool n`). -/
def gf2One (n : ℕ) : Vector Bool n := Vector.ofFn fun j => decide (j.val = 0)

/-- Bitwise XOR addition in `𝔽_2[X]/(p)` (100% computable, strict `O(n)`). -/
def gf2Add {n : ℕ} (a b : Vector Bool n) : Vector Bool n :=
  Vector.ofFn fun j => xor a[j.val] b[j.val]

/-- Multiply a degree-`< n` bit-vector polynomial by `X` modulo `X^n + pLow` (100% computable, strict `O(n)`). -/
def gf2MulX {n : ℕ} (pLow : Fin n → Bool) (a : Vector Bool n) : Vector Bool n :=
  let top : Bool := if h : 0 < n then a[n - 1]'(by omega) else false
  Vector.ofFn fun j =>
    let shifted : Bool := if h : 0 < j.val then a[j.val - 1]'(by omega) else false
    xor shifted (top && pLow j)

/-- Horner polynomial multiplication `a * (∑ k, bs[k] X^k)` modulo `X^n + pLow` (100% computable). -/
def gf2MulList {n : ℕ} (pLow : Fin n → Bool) (a : Vector Bool n) : List Bool → Vector Bool n
  | [] => gf2Zero n
  | bit :: rest =>
      let cur := gf2MulX pLow (gf2MulList pLow a rest)
      if bit then gf2Add a cur else cur

/-- Exact multiplication in `𝔽_2[X]/(X^n + pLow)` in strict `O(n^2)` bit operations (100% computable). -/
def gf2Mul {n : ℕ} (pLow : Fin n → Bool) (a b : Vector Bool n) : Vector Bool n :=
  gf2MulList pLow a b.toList

/-- Squaring in `𝔽_2[X]/(X^n + pLow)` (100% computable, strict `O(n^2)`). -/
def gf2Sq {n : ℕ} (pLow : Fin n → Bool) (a : Vector Bool n) : Vector Bool n :=
  gf2Mul pLow a a

/-- Computes `x^(2^w - 1)` in `𝔽_2[X]/(X^n + pLow)` via `x * (x^(2^(w-1)-1))^2` in `O(w)` field ops
(100% computable, strict `O(w * n^2)`!). -/
def gf2Pow2m1 {n : ℕ} (pLow : Fin n → Bool) (x : Vector Bool n) : ℕ → Vector Bool n
  | 0 => gf2One n
  | w + 1 => gf2Mul pLow x (gf2Sq pLow (gf2Pow2m1 pLow x w))

/-- One DP transition step of elementary symmetric polynomial `Sym_t^r` over `Vector Bool n` (100% computable). -/
def symDPStepBits {n : ℕ} (pLow : Fin n → Bool) (y : Vector Bool n) :
    List (Vector Bool n) → List (Vector Bool n)
  | [] => []
  | d0 :: rest =>
      d0 :: List.zipWith (fun cur prev => gf2Add cur (gf2Mul pLow y prev)) rest (d0 :: rest)

/-- Dynamic programming evaluator for `Sym_t^r` over `Vector Bool n` in `O(r * t)` field ops (100% computable). -/
def symDPBits {n : ℕ} (pLow : Fin n → Bool) (t : ℕ) (ys : List (Vector Bool n)) :
    List (Vector Bool n) :=
  ys.foldl (fun dp y => symDPStepBits pLow y dp) (gf2One n :: List.replicate t (gf2Zero n))

/-- **100% COMPUTABLE (STRICT `O(N^2)`-TIME, ZERO `noncomputable`, ZERO `Classical.choose`)
EXPLICIT BSK AFFINE DISPERSER `bskFnBits`:**
Given the low `n` bits `pLow : Fin n → Bool` of a monic irreducible degree-`n` polynomial over `𝔽_2`,
evaluates bit 0 of `Sym_t^r(x_0^(2^r-1), ..., x_{r-1}^(2^1-1))` modulo `X^n + pLow` using strict
`Array`-backed `Vector Bool n` XORs, shifts, and the `O(r^2)` DP! -/
def bskFnBits {n : ℕ} (pLow : Fin n → Bool) (r t : ℕ) (x : Fin (r * n) → Bool) : Bool :=
  let blocks : List (Vector Bool n) :=
    List.ofFn fun i : Fin r =>
      gf2Pow2m1 pLow (Vector.ofFn fun j : Fin n => x (finProdFinEquiv (i, j))) (bskWeight r i)
  let res : Vector Bool n := (symDPBits pLow t blocks).getD t (gf2Zero n)
  if h : 0 < n then res[0]'h else false

/-- The monic degree-`n` polynomial `X^n + ∑ j : Fin n, pLow_j X^j` over `ZMod 2`. -/
noncomputable def monicPolyOfBits {n : ℕ} (pLow : Fin n → Bool) : Polynomial (ZMod 2) :=
  Polynomial.X ^ n + ∑ j : Fin n, Polynomial.C (boolToZ2 (pLow j)) * Polynomial.X ^ j.val

/-- **Universal `c`-Parameterized Pairing-Promise LP (`UniversalPairPotential`):**
Captures ANY pairing-promise gate-elimination potential `W = s + β * q + α * I` with slope `γ`
when imposing a single quadratic pair constraint `(u + a)(v + b) = 0` costs `c ∈ [0, 1]` bits of
effective entropy/dimension:
- `c = 1`: affine dispersers (Mishra–Santhanam `ECCC TR26-260` + `FullB2Beyond3nFloor`)
- `c = log₂(4/3) ≈ 0.4150375`: quadratic-variety dispersers (`|{(u,v) : uv = 0}| = 3 = (3/4)·4`)
- `c = 0`: hypothetical zero-cost pairing oracle!

Every branch inequality enforces `-ΔW ≥ γ * (-ΔH)` where `H` is remaining effective dimension. -/
structure UniversalPairPotential (c γ α β : ℚ) : Prop where
  case1a : (1 - c) * γ + (1 - c) * α - β ≤ 0
  case1b : (1 - c) * γ + (2 - c) * α - β ≤ 2
  case2 : (1 - c) * γ + (1 - c) * α - β ≤ 1
  case3 : (1 - c) * γ + (2 - c) * α - β ≤ 2
  case4 : c * γ - (2 - c) * α + β ≤ 2
  case5_k1 : (2 - c) * γ + (1 - c) * α - β ≤ 3
  case5_k2 : (3 - 2 * c) * γ + (3 - 2 * c) * α - 2 * β ≤ 4

/-- **Pure-`AND`-Chain Triplet (`k = 3`) Promise LP (`PureANDChainTripletPotential`):**
When every top `AND` gate feeds a killing-polarity `AND` gate (`(u+a)(v+b)(w+c) = 0`), creating a
triplet kills 3 gates (2 `AND`s + child) and consumes 2 unpaired variables! -/
structure PureANDChainTripletPotential (γ α β₃ : ℚ) : Prop where
  t3_case1a : α - β₃ ≤ 1
  t3_case1b : 2 * α - β₃ ≤ 2
  t3_case4 : γ - 2 * α + β₃ ≤ 3
  t3_case5_k1 : γ + α - β₃ ≤ 3
  t3_case5_k2 : γ + 3 * α - 2 * β₃ ≤ 4

/-- **Full-`B_2` Hybrid Pair + Triplet Promise LP (`FullB2HybridPairTripletPotential`):**
Even when BOTH pair promises (`q₂`, weight `β₂`) AND triplet promises (`q₃`, weight `β₃`) are
simultaneously tracked, full-`B_2` circuits contain `XOR`-child Case 4 gates (`p2_case4_xor_child`),
which lock the entire hybrid engine back at **`γ ≤ 4`**! -/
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

/-- **Extended Local Potential LP (`ExtendedLocalPotential`):**
Allows ALL local structural credits simultaneously:
`W = wA * s_AND + wX * s_XOR + β₂ * q₂ + β₃ * q₃ + α * I - δ * I₁`,
subject to `wA ≤ 1, wX ≤ 1` (required for `W₀ ≤ |C| + α n`) and `δ ≤ α`.
Includes BOTH the `XOR`-heavy tight gadget (`Gadget4n_XOR`: `1 AND + 3 XOR`) AND the asymmetric
`AND`-heavy tight gadget (`Gadget4n_AND_asym`: `3 AND + 1 XOR`), where the residual partner `r`
remains degree `≥ 2` (`ΔI₁ = 0`). -/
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

end RhoFloor.Explicit4nAffineDisperserFloor
