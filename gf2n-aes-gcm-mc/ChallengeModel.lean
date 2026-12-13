module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Tactic

/-!
# Models for the standalone Challenge

These are the model declarations and supporting facts used by the Challenge
statements, extracted from the corresponding proof modules.
-/

@[expose] public section

set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

open scoped BigOperators Matrix ComplexConjugate Polynomial

/-! ## Multiplicative complexity model -/

namespace RhoFloor.MulMCSuperLogStarFloor

open Polynomial

lemma z2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

@[simp] lemma z2_add_self (a : ZMod 2) : a + a = 0 := by
  rcases z2_eq_zero_or_one a with rfl | rfl <;> decide

lemma z2_two_eq_zero : (2 : ZMod 2) = 0 := rfl

lemma z2_four_eq_zero : (4 : ZMod 2) = 0 := rfl

lemma z2_eq_iff_add_eq_zero (a b : ZMod 2) : a = b ↔ a + b = 0 := by
  rcases z2_eq_zero_or_one a with rfl | rfl <;> rcases z2_eq_zero_or_one b with rfl | rfl <;> decide

def boolToZ2 : Bool → ZMod 2
  | false => 0
  | true => 1

def z2ToBool (a : ZMod 2) : Bool :=
  a == 1

/-- An `𝔽₂`-affine linear form `const ⊕ ⨁_i (mask i ∧ v i)` over `k` Boolean wires. -/
structure MCAffine (k : ℕ) : Type where
  const : Bool
  mask : Fin k → Bool

def MCAffine.eval {k : ℕ} (L : MCAffine k) (v : Fin k → Bool) : Bool :=
  (List.finRange k).foldl (fun acc i => xor acc (L.mask i && v i)) L.const

/-- One `AND` gate multiplying two arbitrary `𝔽₂`-affine combinations of the `k` existing wires. -/
structure MCGate (k : ℕ) : Type where
  left : MCAffine k
  right : MCAffine k

/-- A straight-line program of `g` `AND` gates over `n` primary Boolean inputs. -/
inductive MCProgram (n : ℕ) : ℕ → Type where
  | nil : MCProgram n 0
  | snoc {k : ℕ} (prev : MCProgram n k) (gate : MCGate (n + k)) : MCProgram n (k + 1)

def MCProgram.evalWires {n : ℕ} : {k : ℕ} → MCProgram n k → (Fin n → Bool) → Fin (n + k) → Bool
  | 0, .nil, x => fun i => x (Fin.cast (Nat.add_zero n) i)
  | _ + 1, .snoc prev gate, x =>
      let w := prev.evalWires x
      let out := gate.left.eval w && gate.right.eval w
      Fin.snoc (α := fun _ => Bool) w out

/-- An unrestricted non-bilinear `AND/XOR/1` circuit with `mcSize` `AND` gates and `m` outputs. -/
structure MCCircuit (n m : ℕ) : Type where
  mcSize : ℕ
  prog : MCProgram n mcSize
  outputs : Fin m → MCAffine (n + mcSize)

def MCCircuit.eval {n m : ℕ} (C : MCCircuit n m) (x : Fin n → Bool) : Fin m → Bool :=
  fun j => (C.outputs j).eval (C.prog.evalWires x)

def MCCircuit.computes {n m : ℕ} (C : MCCircuit n m) (F : (Fin n → Bool) → Fin m → Bool) : Prop :=
  ∀ x, C.eval x = F x

abbrev F2Fun (E : Type) := E → ZMod 2

/-- Discrete directional derivative `(Δ_a f)(x) = f(x + a) + f(x)` over `𝔽₂`. -/
def f2Deriv {E : Type} [AddCommGroup E] (a : E) (f : F2Fun E) : F2Fun E :=
  fun x => f (x + a) + f x

/-- Purely quadratic + affine functions (`deg_ANF ≤ 2`): all 3rd discrete derivatives vanish. -/
def IsQuad {E : Type} [AddCommGroup E] (f : F2Fun E) : Prop :=
  ∀ a b c : E, f2Deriv a (f2Deriv b (f2Deriv c f)) = 0

/-- Polar bilinear form `B_f(a, b) = f(a + b) + f(a) + f(b) + f(0)` of a function `f`. -/
def polarVal {E : Type} [AddCommGroup E] (f : F2Fun E) (a b : E) : ZMod 2 :=
  f (a + b) + f a + f b + f 0

lemma isQuad_iff_deriv2_const {E : Type} [AddCommGroup E] (f : F2Fun E) :
    IsQuad f ↔ ∀ a b x : E, f2Deriv a (f2Deriv b f) x = polarVal f a b := by
  constructor
  · intro h a b x
    have h0 : f2Deriv x (f2Deriv a (f2Deriv b f)) 0 = 0 := congrFun (h x a b) 0
    simp only [f2Deriv, zero_add] at h0
    have heq := (z2_eq_iff_add_eq_zero _ _).mpr h0
    simpa [f2Deriv, polarVal, add_comm, add_left_comm, add_assoc] using heq
  · intro h a b c
    funext x
    change f2Deriv b (f2Deriv c f) (x + a) + f2Deriv b (f2Deriv c f) x = 0
    rw [h b c (x + a), h b c x, z2_add_self]

lemma polarVal_symm {E : Type} [AddCommGroup E] (f : F2Fun E) (a b : E) :
    polarVal f a b = polarVal f b a := by
  simp only [polarVal, add_comm a b]; ring

lemma polarVal_add_left {E : Type} [AddCommGroup E] {f : F2Fun E} (hf : IsQuad f) (a₁ a₂ b : E) :
    polarVal f (a₁ + a₂) b = polarVal f a₁ b + polarVal f a₂ b := by
  have hc := (isQuad_iff_deriv2_const f).mp hf
  have h1 := hc a₂ b a₁
  simp only [f2Deriv] at h1
  have h2 : polarVal f (a₁ + a₂) b + polarVal f a₁ b =
      (f (a₁ + a₂ + b) + f (a₁ + a₂)) + (f (a₁ + b) + f a₁) := by
    simp only [polarVal]
    rcases z2_eq_zero_or_one (f (a₁ + a₂ + b)) with h1' | h1' <;>
    rcases z2_eq_zero_or_one (f (a₁ + a₂)) with h2' | h2' <;>
    rcases z2_eq_zero_or_one (f (a₁ + b)) with h3' | h3' <;>
    rcases z2_eq_zero_or_one (f a₁) with h4' | h4' <;>
    rcases z2_eq_zero_or_one (f b) with h5' | h5' <;>
    rcases z2_eq_zero_or_one (f 0) with h6' | h6' <;>
    simp [h1', h2', h3', h4', h5', h6']
  have hsum : polarVal f (a₁ + a₂) b + polarVal f a₁ b = polarVal f a₂ b := by rw [h2, h1]
  calc polarVal f (a₁ + a₂) b
      = polarVal f (a₁ + a₂) b + (polarVal f a₁ b + polarVal f a₁ b) := by simp
    _ = (polarVal f (a₁ + a₂) b + polarVal f a₁ b) + polarVal f a₁ b := by rw [add_assoc]
    _ = polarVal f a₂ b + polarVal f a₁ b := by rw [hsum]
    _ = polarVal f a₁ b + polarVal f a₂ b := add_comm _ _

/-- The alternating bilinear polar form `E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2` of any `IsQuad f`. -/
def polarForm {E : Type} [AddCommGroup E] [Module (ZMod 2) E] {f : F2Fun E} (hf : IsQuad f) :
    E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2 where
  toFun a :=
    { toFun := fun b => polarVal f a b
      map_add' := fun b₁ b₂ => by
        rw [polarVal_symm f a (b₁ + b₂), polarVal_add_left hf b₁ b₂ a,
            polarVal_symm f b₁ a, polarVal_symm f b₂ a]
      map_smul' := fun r b => by
        rcases z2_eq_zero_or_one r with rfl | rfl
        · simp only [zero_smul, polarVal, add_zero, smul_eq_mul]
          ring_nf; simp [z2_two_eq_zero]
        · simp }
  map_add' a₁ a₂ := by
    ext b; exact polarVal_add_left hf a₁ a₂ b
  map_smul' r a := by
    ext b
    rcases z2_eq_zero_or_one r with rfl | rfl
    · simp only [zero_smul, LinearMap.coe_mk, AddHom.coe_mk, polarVal, zero_add]
      ring_nf; simp [z2_two_eq_zero]
    · simp

/-- Alternating rank of an alternating bilinear form `B : E →ₗ E →ₗ ZMod 2`. -/
noncomputable def altRank {E : Type} [AddCommGroup E] [Module (ZMod 2) E]
    (B : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2) : ℕ :=
  Module.finrank (ZMod 2) (LinearMap.range B)

/-- Alternating rank of any quadratic function `f ∈ quadSubspace E`. -/
noncomputable def quadRank {E : Type} [AddCommGroup E] [Module (ZMod 2) E]
    {f : F2Fun E} (hf : IsQuad f) : ℕ :=
  altRank (polarForm hf)

/-- An arbitrary-depth non-bilinear `deg ≤ 2` circuit: every wire has ANF degree `≤ 2`. -/
def IsDeg2Program {d m : ℕ} (P : MCProgram d m) : Prop :=
  ∀ i : Fin (d + m),
    IsQuad (fun x : Fin d → ZMod 2 => boolToZ2 (P.evalWires (fun j => z2ToBool (x j)) i))

end RhoFloor.MulMCSuperLogStarFloor

/-! ## Multiplicative-depth model -/

namespace RhoFloor.MulMCBoundedDepthLinearFloor

open RhoFloor.MulMCSuperLogStarFloor

/-- Multiplicative depth of an `MCAffine k` form given the depths `dep : Fin k → ℕ` of existing wires. -/
def affDepth {k : ℕ} (dep : Fin k → ℕ) (L : MCAffine k) : ℕ :=
  (Finset.univ.filter fun i : Fin k => L.mask i = true).sup dep

/-- Multiplicative depth of every wire `i : Fin (n + k)` in an `MCProgram n k`.
Primary inputs (`i < n`) have depth `0`; each `AND` gate `L · R` has depth
`1 + max (affDepth dep L) (affDepth dep R)`. -/
def progWireDepth {n : ℕ} : {k : ℕ} → MCProgram n k → Fin (n + k) → ℕ
  | 0, .nil => fun _ => 0
  | _ + 1, .snoc prev gate =>
      let dep := (progWireDepth prev)
      let gdep := 1 + max (affDepth dep gate.left) (affDepth dep gate.right)
      Fin.snoc (α := fun _ => ℕ) dep gdep

/-- Multiplicative depth of an `MCProgram n k`: maximum wire depth across all wires. -/
def progMultDepth {n k : ℕ} (P : MCProgram n k) : ℕ :=
  Finset.univ.sup (progWireDepth P)

/-- Multiplicative depth `d_nl(C)` of an unrestricted `MCCircuit`. -/
def mcCircuit_multDepth {n m : ℕ} (C : MCCircuit n m) : ℕ :=
  (progMultDepth C.prog)

lemma progWireDepth_gate_pos {d m : ℕ} (P : MCProgram d m) (g : Fin m) :
    1 ≤ (progWireDepth P) ⟨d + g.1, by omega⟩ := by
  induction P with
  | nil => exact g.elim0
  | @snoc k prev gate ih =>
      by_cases hgk : g.1 < k
      · have hcast : (⟨d + g.1, by omega⟩ : Fin (d + (k + 1))) =
            (⟨d + g.1, by omega⟩ : Fin (d + k)).castSucc := rfl
        rw [hcast]
        change 1 ≤ Fin.snoc (α := fun _ => ℕ) (progWireDepth prev) _ _
        rw [Fin.snoc_castSucc]
        exact ih ⟨g.1, hgk⟩
      · have hlast : (⟨d + g.1, by omega⟩ : Fin (d + (k + 1))) = Fin.last (d + k) := by
          apply Fin.ext; dsimp [Fin.last]; omega
        rw [hlast]
        change 1 ≤ Fin.snoc (α := fun _ => ℕ) (progWireDepth prev) _ (Fin.last (d + k))
        rw [Fin.snoc_last]
        omega

/-- Number of `AND` gates in `P` at exact depth `j`, at depth `≤ j`, and at depth `> j`. -/
def progLayerCount {d m : ℕ} (P : MCProgram d m) (j : ℕ) : ℕ :=
  (Finset.univ.filter fun g : Fin m => (progWireDepth P) ⟨d + g.1, by omega⟩ = j).card

end RhoFloor.MulMCBoundedDepthLinearFloor

/-! ## Finite-field multiplication -/

namespace RhoFloor.FiniteFieldMulMCFloor

open Polynomial RhoFloor.MulMCSuperLogStarFloor RhoFloor.MulMCBoundedDepthLinearFloor

/-- General basis-independent `GF(2^n)` multiplication over ANY field `K` of degree `n` over `𝔽₂`
and ANY `𝔽₂`-basis `b : Module.Basis (Fin n) (ZMod 2) K` (covers polynomial, normal, dual, and
Canright tower-field bases simultaneously!). -/
noncomputable def fieldMulBool {K : Type} [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (b : Module.Basis (Fin n) (ZMod 2) K) (x : Fin (n + n) → Bool) : Fin n → Bool :=
  let a : K := b.equivFun.symm fun i : Fin n =>
    boolToZ2 (x ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n n)⟩)
  let c : K := b.equivFun.symm fun j : Fin n =>
    boolToZ2 (x ⟨n + j.1, Nat.add_lt_add_left j.isLt n⟩)
  fun k => z2ToBool (b.repr (a * c) k)

/-- Concrete polynomial-modulus `GF(2^n)` multiplication `a(X) · b(X) mod P(X)` on bit-vectors
`Fin (n + n) → Bool → Fin n → Bool` for ANY polynomial `P : Polynomial (ZMod 2)`. -/
noncomputable def gf2nMul (P : Polynomial (ZMod 2)) (n : ℕ)
    (x : Fin (n + n) → Bool) : Fin n → Bool :=
  let a : Polynomial (ZMod 2) :=
    ∑ i : Fin n, Polynomial.C (boolToZ2 (x ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n n)⟩)) *
      Polynomial.X ^ i.1
  let b : Polynomial (ZMod 2) :=
    ∑ j : Fin n, Polynomial.C (boolToZ2 (x ⟨n + j.1, Nat.add_lt_add_left j.isLt n⟩)) *
      Polynomial.X ^ j.1
  fun k => z2ToBool (((a * b) % P).coeff k.1)

/-- Canonical `GaloisField 2 n` multiplication (exists unconditionally for EVERY `n ≥ 1` with zero
irreducibility proof obligation, giving immediate concrete definitions for `AES (n=8)`,
`GCM (n=128)`, `NIST B-233`, `NIST B-283`). -/
noncomputable def galoisFieldBasis (n : ℕ) (hn : 1 ≤ n) :
    Module.Basis (Fin n) (ZMod 2) (GaloisField 2 n) :=
  Module.finBasisOfFinrankEq (ZMod 2) (GaloisField 2 n) (GaloisField.finrank 2 (by omega : n ≠ 0))

noncomputable def gf2nGaloisMul (n : ℕ) (hn : 1 ≤ n) : (Fin (n + n) → Bool) → Fin n → Bool :=
  fieldMulBool (galoisFieldBasis n hn)

/-- For any `𝔽₂`-linear functional `λ : K →ₗ ZMod 2`, the quadratic form `q_λ(a, b) = λ(a * b)` on `K × K`. -/
def fieldMulQuad {K : Type} [Field K] [Algebra (ZMod 2) K]
    (lam : K →ₗ[ZMod 2] ZMod 2) : F2Fun (K × K) :=
  fun ab => lam (ab.1 * ab.2)

lemma fieldMulQuad_polarVal {K : Type} [Field K] [Algebra (ZMod 2) K]
    (lam : K →ₗ[ZMod 2] ZMod 2) (x y : K × K) :
    polarVal (fieldMulQuad lam) x y = lam (x.1 * y.2) + lam (y.1 * x.2) := by
  unfold polarVal fieldMulQuad
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero, mul_zero, map_zero, add_zero]
  have hmul : (x.1 + y.1) * (x.2 + y.2) = x.1 * x.2 + x.1 * y.2 + y.1 * x.2 + y.1 * y.2 := by ring
  rw [hmul, map_add, map_add, map_add]
  ring_nf
  simp [z2_two_eq_zero]

lemma fieldMulQuad_isQuad {K : Type} [Field K] [Algebra (ZMod 2) K]
    (lam : K →ₗ[ZMod 2] ZMod 2) : IsQuad (fieldMulQuad lam) := by
  rw [isQuad_iff_deriv2_const]
  intro a b x
  rw [fieldMulQuad_polarVal]
  unfold f2Deriv fieldMulQuad
  simp only [Prod.fst_add, Prod.snd_add]
  have h1 : ((x.1 + a.1) + b.1) * ((x.2 + a.2) + b.2) =
      x.1 * x.2 + x.1 * a.2 + x.1 * b.2 + a.1 * x.2 + a.1 * a.2 + a.1 * b.2 +
      b.1 * x.2 + b.1 * a.2 + b.1 * b.2 := by ring
  have h2 : (x.1 + a.1) * (x.2 + a.2) = x.1 * x.2 + x.1 * a.2 + a.1 * x.2 + a.1 * a.2 := by ring
  have h3 : (x.1 + b.1) * (x.2 + b.2) = x.1 * x.2 + x.1 * b.2 + b.1 * x.2 + b.1 * b.2 := by ring
  rw [h1, h2, h3]
  simp only [map_add]
  ring_nf
  simp [z2_two_eq_zero, z2_four_eq_zero]

abbrev B2Op : Type := Bool → Bool → Bool

def isEssentialB2Op (op : B2Op) : Bool :=
  (!(op false false == op false true && op true false == op true true)) &&
  (!(op false false == op true false && op false true == op true true))

def isLinearB2Op (op : B2Op) : Bool :=
  (op false false == op true true) &&
  (op false true == op true false) &&
  (op false false != op false true)

def isAndTypeB2Op (op : B2Op) : Bool :=
  isEssentialB2Op op && !isLinearB2Op op

inductive B2Wire (n g : ℕ) : Type where
  | input (i : Fin n) : B2Wire n g
  | gate (u : Fin g) : B2Wire n g
deriving DecidableEq

def B2Wire.castSucc {n g : ℕ} : B2Wire n g → B2Wire n (g + 1)
  | .input i => .input i
  | .gate u => .gate u.castSucc

structure B2Gate (n g : ℕ) : Type where
  op : B2Op
  left : B2Wire n g
  right : B2Wire n g

def B2Gate.mapWires {n g n' g' : ℕ} (f : B2Wire n g → B2Wire n' g') (line : B2Gate n g) :
    B2Gate n' g' :=
  ⟨line.op, f line.left, f line.right⟩

inductive B2Program (n : ℕ) : ℕ → Type where
  | empty : B2Program n 0
  | gate {g : ℕ} (prev : B2Program n g) (line : B2Gate n g) : B2Program n (g + 1)

structure B2Circuit (n m : ℕ) : Type where
  size : ℕ
  program : B2Program n size
  outputs : Fin m → B2Wire n size

def B2Program.eval {n : ℕ} : ∀ {g : ℕ}, B2Program n g → (Fin n → Bool) → Fin g → Bool
  | 0, .empty, _ => Fin.elim0
  | _ + 1, .gate prev line, x =>
      let prevEval := prev.eval x
      let tracePrev : B2Wire n _ → Bool := fun w =>
        match w with | .input i => x i | .gate u => prevEval u
      Fin.lastCases (line.op (tracePrev line.left) (tracePrev line.right)) prevEval

def B2Program.trace {n g : ℕ} (P : B2Program n g) (x : Fin n → Bool) : B2Wire n g → Bool
  | .input i => x i
  | .gate u => P.eval x u

def B2Circuit.eval {n m : ℕ} (C : B2Circuit n m) (x : Fin n → Bool) : Fin m → Bool :=
  fun j => C.program.trace x (C.outputs j)

def B2Circuit.computes {n m : ℕ} (C : B2Circuit n m) (F : (Fin n → Bool) → Fin m → Bool) : Prop :=
  ∀ x, C.eval x = F x

def B2Program.lines {n : ℕ} : ∀ {g : ℕ}, B2Program n g → Fin g → B2Gate n g
  | 0, .empty => Fin.elim0
  | _ + 1, .gate prev line =>
      Fin.lastCases (line.mapWires B2Wire.castSucc) (fun u => (prev.lines u).mapWires B2Wire.castSucc)

def B2Program.nonlinearGateCount {n g : ℕ} (P : B2Program n g) : ℕ :=
  (Finset.univ.filter fun u : Fin g => isAndTypeB2Op (P.lines u).op = true).card

def B2Circuit.nonlinearGateCount {n m : ℕ} (C : B2Circuit n m) : ℕ :=
  C.program.nonlinearGateCount

/-- Standard `GF(2^2)` polynomial `X² + X + 1`. -/
noncomputable def polyGF4 : Polynomial (ZMod 2) := X ^ 2 + X + 1

/-- Standard `GF(2^3)` polynomial `X³ + X + 1`. -/
noncomputable def polyGF8 : Polynomial (ZMod 2) := X ^ 3 + X + 1

/-- Standard `GF(2^4)` polynomial `X⁴ + X + 1`. -/
noncomputable def polyGF16 : Polynomial (ZMod 2) := X ^ 4 + X + 1

/-- Standard `AES` (`Rijndael`) `GF(2^8)` polynomial `X⁸ + X⁴ + X³ + X + 1`. -/
noncomputable def polyAES : Polynomial (ZMod 2) := X ^ 8 + X ^ 4 + X ^ 3 + X + 1

end RhoFloor.FiniteFieldMulMCFloor
