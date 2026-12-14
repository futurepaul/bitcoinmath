module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Standalone Challenge Specification for `bias-sharing-gf2n-mc`

Self-contained pure-Mathlib4 statement interface for:
1. Unrestricted arbitrary-depth non-quadratic Walsh-bias-sharing lower bounds
   (`≥ d + m - 1`, `≥ d + m` for `m ≥ 3`, and `≥ d + m + 1` for `m ≥ 5`) across abstract
   product programs, `MCCircuit`, and full 16-gate `B2Circuit` nonlinear gate count.
2. Exact threshold sharpness witnesses at `(m = 2, d = 2)` (`3 = d + m - 1` AND gates) and
   `(m = 4, d = 2)` (`6 = d + m` AND gates).
3. Universal quadratic-map polar-rank sharing bounds (`quadRank ≥ 2m`).
4. Unrestricted arbitrary-depth, basis-independent and modulus-independent `GF(2^n)`
   multiplication corollaries (`≥ 2n` for all `n ≥ 3`, `≥ 2n + 1` for all `n ≥ 5`) and
   concrete cryptographic floors for `GF(2^5)`, AES `GF(2^8)`, GCM `GF(2^{128})`,
   NIST B-233 `GF(2^{233})`, and NIST B-283 `GF(2^{283})`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace BiasSharingGF2n

open scoped BigOperators Polynomial
open Polynomial Finset

/-! ### Boolean / `𝔽₂` Conversions -/

/-- Convert a Boolean bit to `𝔽₂ = ZMod 2`. -/
def boolToZ2 : Bool → ZMod 2
  | false => 0
  | true => 1

/-- Convert an element of `𝔽₂ = ZMod 2` back to `Bool`. -/
def z2ToBool (a : ZMod 2) : Bool :=
  a == 1

/-- Canonical coordinate equivalence between `(Fin N → Bool)` and `(Fin N → ZMod 2)`. -/
def boolVecToZ2 (N : ℕ) : (Fin N → Bool) ≃ (Fin N → ZMod 2) where
  toFun x i := boolToZ2 (x i)
  invFun v i := z2ToBool (v i)
  left_inv x := by
    funext i
    dsimp only
    cases x i <;> rfl
  right_inv v := by
    funext i
    dsimp only
    match v i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl

/-! ### Unrestricted Arbitrary-Depth Multiplicative-Complexity Circuit Model (`MCCircuit`) -/

/-- An `𝔽₂`-affine linear form `const ⊕ ⨁_i (mask i ∧ v i)` over `k` Boolean wires. -/
structure MCAffine (k : ℕ) : Type where
  const : Bool
  mask : Fin k → Bool

/-- Evaluate an `𝔽₂`-affine form on `k` Boolean wires. -/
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

/-- Evaluate all `n + k` wires (inputs followed by gate outputs) of an `MCProgram`. -/
def MCProgram.evalWires {n : ℕ} : {k : ℕ} → MCProgram n k → (Fin n → Bool) → Fin (n + k) → Bool
  | 0, .nil, x => fun i => x (Fin.cast (Nat.add_zero n) i)
  | _ + 1, .snoc prev gate, x =>
      let w := prev.evalWires x
      let out := gate.left.eval w && gate.right.eval w
      Fin.snoc (α := fun _ => Bool) w out

/-- An unrestricted arbitrary-depth `AND/XOR/1` circuit with `mcSize` `AND` gates and `m` outputs. -/
structure MCCircuit (n m : ℕ) : Type where
  mcSize : ℕ
  prog : MCProgram n mcSize
  outputs : Fin m → MCAffine (n + mcSize)

/-- Evaluate an `MCCircuit` on an `n`-bit input vector. -/
def MCCircuit.eval {n m : ℕ} (C : MCCircuit n m) (x : Fin n → Bool) : Fin m → Bool :=
  fun j => (C.outputs j).eval (C.prog.evalWires x)

/-- Predicate stating that `C` computes the vector-valued Boolean map `F`. -/
def MCCircuit.computes {n m : ℕ} (C : MCCircuit n m) (F : (Fin n → Bool) → Fin m → Bool) : Prop :=
  ∀ x, C.eval x = F x

/-! ### Full 16-Gate Binary Basis `B₂` Circuit Model (`B2Circuit`) -/

/-- An arbitrary two-input Boolean gate operation over `B₂`. -/
abbrev B2Op : Type := Bool → Bool → Bool

/-- Whether a two-input Boolean gate depends nontrivially on both inputs. -/
def isEssentialB2Op (op : B2Op) : Bool :=
  (!(op false false == op false true && op true false == op true true)) &&
  (!(op false false == op true false && op false true == op true true))

/-- Whether a two-input Boolean gate is `XOR` or `XNOR`. -/
def isLinearB2Op (op : B2Op) : Bool :=
  (op false false == op true true) &&
  (op false true == op true false) &&
  (op false false != op false true)

/-- Whether a two-input Boolean gate is one of the 8 nonlinear (`AND`-type) gates in `B₂`. -/
def isAndTypeB2Op (op : B2Op) : Bool :=
  isEssentialB2Op op && !isLinearB2Op op

/-- Wire reference in a `B₂` straight-line program with `n` inputs and `g` preceding gates. -/
inductive B2Wire (n g : ℕ) : Type where
  | input (i : Fin n) : B2Wire n g
  | gate (u : Fin g) : B2Wire n g
deriving DecidableEq

/-- Lift a wire reference across one additional gate. -/
def B2Wire.castSucc {n g : ℕ} : B2Wire n g → B2Wire n (g + 1)
  | .input i => .input i
  | .gate u => .gate u.castSucc

/-- Single gate in a `B₂` straight-line program. -/
structure B2Gate (n g : ℕ) : Type where
  op : B2Op
  left : B2Wire n g
  right : B2Wire n g

/-- Remap wire references inside a `B2Gate`. -/
def B2Gate.mapWires {n g n' g' : ℕ} (f : B2Wire n g → B2Wire n' g') (line : B2Gate n g) :
    B2Gate n' g' :=
  ⟨line.op, f line.left, f line.right⟩

/-- Straight-line program over the full 16-gate binary basis `B₂`. -/
inductive B2Program (n : ℕ) : ℕ → Type where
  | empty : B2Program n 0
  | gate {g : ℕ} (prev : B2Program n g) (line : B2Gate n g) : B2Program n (g + 1)

/-- Multi-output circuit over the full 16-gate binary basis `B₂`. -/
structure B2Circuit (n m : ℕ) : Type where
  size : ℕ
  program : B2Program n size
  outputs : Fin m → B2Wire n size

/-- Evaluate all gate outputs of a `B2Program`. -/
def B2Program.eval {n : ℕ} : ∀ {g : ℕ}, B2Program n g → (Fin n → Bool) → Fin g → Bool
  | 0, .empty, _ => Fin.elim0
  | _ + 1, .gate prev line, x =>
      let prevEval := prev.eval x
      let tracePrev : B2Wire n _ → Bool := fun w =>
        match w with | .input i => x i | .gate u => prevEval u
      Fin.lastCases (line.op (tracePrev line.left) (tracePrev line.right)) prevEval

/-- Evaluate any wire reference in a `B2Program`. -/
def B2Program.trace {n g : ℕ} (P : B2Program n g) (x : Fin n → Bool) : B2Wire n g → Bool
  | .input i => x i
  | .gate u => P.eval x u

/-- Evaluate a `B2Circuit` on an `n`-bit input vector. -/
def B2Circuit.eval {n m : ℕ} (C : B2Circuit n m) (x : Fin n → Bool) : Fin m → Bool :=
  fun j => C.program.trace x (C.outputs j)

/-- Predicate stating that a `B2Circuit` computes the vector-valued Boolean map `F`. -/
def B2Circuit.computes {n m : ℕ} (C : B2Circuit n m) (F : (Fin n → Bool) → Fin m → Bool) : Prop :=
  ∀ x, C.eval x = F x

/-- Extract all gates of a `B2Program` indexed by `Fin g`. -/
def B2Program.lines {n : ℕ} : ∀ {g : ℕ}, B2Program n g → Fin g → B2Gate n g
  | 0, .empty => Fin.elim0
  | _ + 1, .gate prev line =>
      Fin.lastCases (line.mapWires B2Wire.castSucc) (fun u => (prev.lines u).mapWires B2Wire.castSucc)

/-- Number of nonlinear (`AND`-type) gates in a `B2Program`. -/
def B2Program.nonlinearGateCount {n g : ℕ} (P : B2Program n g) : ℕ :=
  (Finset.univ.filter fun u : Fin g => isAndTypeB2Op (P.lines u).op = true).card

/-- Number of nonlinear (`AND`-type) gates in a `B2Circuit`. -/
def B2Circuit.nonlinearGateCount {n m : ℕ} (C : B2Circuit n m) : ℕ :=
  C.program.nonlinearGateCount

/-! ### Product Programs, Affine Subspace, & Uniform Walsh Bias Cap -/

/-- Pointwise `𝔽₂`-linear combination `∑ j : Fin h, c j • g j` in `X → ZMod 2`. -/
def linComb {X : Type*} {h : ℕ} (c : Fin h → ZMod 2) (g : Fin h → (X → ZMod 2)) : X → ZMod 2 :=
  ∑ j : Fin h, c j • g j

/-- Subspace spanned by `V` and the first `k` gates of `p`. -/
def prefixSpan {X : Type*} (V : Submodule (ZMod 2) (X → ZMod 2)) {G : ℕ}
    (p : Fin G → (X → ZMod 2)) (k : ℕ) : Submodule (ZMod 2) (X → ZMod 2) :=
  V ⊔ Submodule.span (ZMod 2) {f | ∃ j : Fin G, j.1 < k ∧ p j = f}

/-- A straight-line `G`-gate product program above an arbitrary `𝔽₂`-subspace `V` of signals on `X`. -/
def IsProductProgram {X : Type*} (V : Submodule (ZMod 2) (X → ZMod 2)) {G : ℕ}
    (p : Fin G → (X → ZMod 2)) : Prop :=
  ∀ t : Fin G, ∃ L R : X → ZMod 2,
    L ∈ prefixSpan V p t.1 ∧ R ∈ prefixSpan V p t.1 ∧ p t = L * R

/-- The `𝔽₂`-subspace of all affine Boolean functions on `Fin n → Bool`. -/
def affSubspace (n : ℕ) : Submodule (ZMod 2) ((Fin n → Bool) → ZMod 2) :=
  Submodule.span (ZMod 2)
    ({(fun _ => (1 : ZMod 2))} ∪ Set.range (fun i : Fin n => fun x : Fin n → Bool => boolToZ2 (x i)))

/-- Sign character `(-1)^b` in `ℚ`. -/
def chi (b : ZMod 2) : ℚ := if b = 0 then 1 else -1

/-- Uniform Walsh bias cap `|∑_x (-1)^{w(x)}| ≤ |X| · 2^{-m}` for every word `w ∈ S \ V`. -/
def HasBiasBound {X : Type*} [Fintype X]
    (V S : Submodule (ZMod 2) (X → ZMod 2)) (m : ℕ) : Prop :=
  ∀ w : X → ZMod 2, w ∈ S → w ∉ V →
    |∑ x : X, chi (w x)| ≤ (Fintype.card X : ℚ) * ((2 : ℚ) ^ m)⁻¹

/-! ### Quadratic Forms, Polar Form, & Polar Rank -/

/-- Boolean function on an `𝔽₂`-vector space `E`. -/
abbrev F2Fun (E : Type) := E → ZMod 2

/-- Discrete directional derivative `(Δ_a f)(x) = f(x + a) + f(x)` over `𝔽₂`. -/
def f2Deriv {E : Type} [AddCommGroup E] (a : E) (f : F2Fun E) : F2Fun E :=
  fun x => f (x + a) + f x

/-- Purely quadratic + affine functions (`deg ≤ 2`): all third discrete derivatives vanish. -/
def IsQuad {E : Type} [AddCommGroup E] (f : F2Fun E) : Prop :=
  ∀ a b c : E, f2Deriv a (f2Deriv b (f2Deriv c f)) = 0

/-- Polar value `B_f(a, b) = f(a + b) + f(a) + f(b) + f(0)`. -/
def polarVal {E : Type} [AddCommGroup E] (f : F2Fun E) (a b : E) : ZMod 2 :=
  f (a + b) + f a + f b + f 0

/-- Alternating bilinear polar form associated with a quadratic function `f : E → 𝔽₂`. -/
def polarForm {E : Type} [AddCommGroup E] [Module (ZMod 2) E] {f : F2Fun E} (hf : IsQuad f) :
    E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2 :=
  have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := fun z =>
    match z with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl
  have hself : ∀ z : ZMod 2, z + z = 0 := fun z =>
    match z with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  have heq : ∀ x y : ZMod 2, x + y = 0 → x = y := fun x y h => by
    rw [← add_zero x, ← hself y, ← add_assoc, h, zero_add]
  have hsymm : ∀ a b : E, polarVal f a b = polarVal f b a := fun a b => by
    unfold polarVal
    rw [add_comm a b, add_right_comm (f (b + a)) (f a) (f b)]
  have haddL : ∀ a₁ a₂ b : E, polarVal f (a₁ + a₂) b = polarVal f a₁ b + polarVal f a₂ b := by
    intro a₁ a₂ b
    have h0 : f2Deriv a₁ (f2Deriv a₂ (f2Deriv b f)) 0 = 0 := congrFun (hf a₁ a₂ b) 0
    simp only [f2Deriv, zero_add] at h0
    apply heq
    unfold polarVal
    have hsum :
        f (a₁ + a₂ + b) + f (a₁ + a₂) + f b + f 0 +
          (f (a₁ + b) + f a₁ + f b + f 0 + (f (a₂ + b) + f a₂ + f b + f 0)) =
        (f (a₁ + a₂ + b) + f (a₁ + a₂) + (f (a₁ + b) + f a₁) +
          (f (a₂ + b) + f a₂ + (f b + f 0))) + (f b + f b) + (f 0 + f 0) := by
      ac_rfl
    rw [hsum, h0, hself (f b), hself (f 0), add_zero, add_zero]
  have hzero : ∀ b : E, polarVal f 0 b = 0 := fun b => by
    unfold polarVal
    rw [zero_add]
    have hsum : f b + f 0 + f b + f 0 = (f b + f b) + (f 0 + f 0) := by ac_rfl
    rw [hsum, hself, hself, add_zero]
  { toFun := fun a =>
      { toFun := fun b => polarVal f a b
        map_add' := fun b₁ b₂ => by
          rw [hsymm a (b₁ + b₂), haddL b₁ b₂ a, hsymm b₁ a, hsymm b₂ a]
        map_smul' := fun r b => by
          rcases hz2 r with rfl | rfl
          · simp only [zero_smul, RingHom.id_apply, smul_eq_mul, zero_mul]
            rw [hsymm a 0, hzero a]
          · simp }
    map_add' := fun a₁ a₂ => by
      ext b; exact haddL a₁ a₂ b
    map_smul' := fun r a => by
      ext b
      rcases hz2 r with rfl | rfl
      · simp only [zero_smul, LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply]
        exact hzero b
      · simp }

/-- Rank of an alternating bilinear form `B : E →ₗ[𝔽₂] E →ₗ[𝔽₂] 𝔽₂`. -/
noncomputable def altRank {E : Type} [AddCommGroup E] [Module (ZMod 2) E]
    (B : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2) : ℕ :=
  Module.finrank (ZMod 2) (LinearMap.range B)

/-- Polar rank of a quadratic Boolean function `f : E → 𝔽₂`. -/
noncomputable def quadRank {E : Type} [AddCommGroup E] [Module (ZMod 2) E]
    {f : F2Fun E} (hf : IsQuad f) : ℕ :=
  altRank (polarForm hf)

/-! ### Finite-Field Multiplication Models (`fieldMulBool`, `gf2nMul`, `gf2nGaloisMul`) -/

/-- Multiplication in any finite extension `K / 𝔽₂` expressed in an arbitrary `𝔽₂`-basis `b`. -/
noncomputable def fieldMulBool {K : Type} [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (b : Module.Basis (Fin n) (ZMod 2) K) (x : Fin (n + n) → Bool) : Fin n → Bool :=
  let a : K := b.equivFun.symm fun i : Fin n =>
    boolToZ2 (x ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n n)⟩)
  let c : K := b.equivFun.symm fun j : Fin n =>
    boolToZ2 (x ⟨n + j.1, Nat.add_lt_add_left j.isLt n⟩)
  fun k => z2ToBool (b.repr (a * c) k)

/-- Multiplication in `𝔽₂[X] / (P)` in the standard polynomial basis `1, X, …, X^{n-1}`. -/
noncomputable def gf2nMul (P : Polynomial (ZMod 2)) (n : ℕ)
    (x : Fin (n + n) → Bool) : Fin n → Bool :=
  let a : Polynomial (ZMod 2) :=
    ∑ i : Fin n, Polynomial.C (boolToZ2 (x ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n n)⟩)) *
      Polynomial.X ^ i.1
  let b : Polynomial (ZMod 2) :=
    ∑ j : Fin n, Polynomial.C (boolToZ2 (x ⟨n + j.1, Nat.add_lt_add_left j.isLt n⟩)) *
      Polynomial.X ^ j.1
  fun k => z2ToBool (((a * b) % P).coeff k.1)

/-- Canonical `𝔽₂`-basis of Mathlib's `GaloisField 2 n` (`n ≥ 1`). -/
noncomputable def galoisFieldBasis (n : ℕ) (hn : 1 ≤ n) :
    Module.Basis (Fin n) (ZMod 2) (GaloisField 2 n) :=
  Module.finBasisOfFinrankEq (ZMod 2) (GaloisField 2 n) (GaloisField.finrank 2 (by omega : n ≠ 0))

/-- Multiplication in Mathlib's canonical `GaloisField 2 n` (`n ≥ 1`). -/
noncomputable def gf2nGaloisMul (n : ℕ) (hn : 1 ≤ n) : (Fin (n + n) → Bool) → Fin n → Bool :=
  fieldMulBool (galoisFieldBasis n hn)

/-- Standard irreducible degree-5 polynomial `X^5 + X^2 + 1` over `𝔽₂`. -/
noncomputable def polyGF32 : Polynomial (ZMod 2) := X ^ 5 + X ^ 2 + 1

/-- Standard AES irreducible degree-8 polynomial `X^8 + X^4 + X^3 + X + 1` over `𝔽₂`. -/
noncomputable def polyAES : Polynomial (ZMod 2) := X ^ 8 + X ^ 4 + X ^ 3 + X + 1

/-! ### Part I: Unrestricted Non-Quadratic Bias-Sharing Lower Bounds -/

/-- Baseline abstract product-program bias-sharing lower bound: `d + m - 1 ≤ G` for `d ≥ 2`. -/
theorem sharing_program_ge_d_add_m_sub_1 {X : Type*} [Fintype X] [Nonempty X]
    {V S : Submodule (ZMod 2) (X → ZMod 2)} (hVS : V ≤ S)
    {G d m : ℕ} (hd : 2 ≤ d) (hbias : HasBiasBound V S m)
    {p : Fin G → (X → ZMod 2)} (hp : IsProductProgram V p)
    {F : Fin d → (X → ZMod 2)} (hFS : ∀ i, F i ∈ S)
    (hFindep : ∀ c : Fin d → ZMod 2, linComb c F ∈ V → c = 0)
    (hS : S ≤ prefixSpan V p G) :
    d + m - 1 ≤ G := by
  sorry

/-- Equality-slack abstract product-program bias-sharing lower bound: `d + m ≤ G` for all
`d ≥ 2` and `m ≥ 3`. -/
theorem sharing_program_ge_d_add_m {X : Type*} [Fintype X] [Nonempty X]
    {V S : Submodule (ZMod 2) (X → ZMod 2)} (hVS : V ≤ S)
    {G d m : ℕ} (hd : 2 ≤ d) (hm : 3 ≤ m) (hbias : HasBiasBound V S m)
    {p : Fin G → (X → ZMod 2)} (hp : IsProductProgram V p)
    {F : Fin d → (X → ZMod 2)} (hFS : ∀ i, F i ∈ S)
    (hFindep : ∀ c : Fin d → ZMod 2, linComb c F ∈ V → c = 0)
    (hS : S ≤ prefixSpan V p G) :
    d + m ≤ G := by
  sorry

/-- Main abstract product-program bias-sharing lower bound: `d + m + 1 ≤ G` for all
`d ≥ 2` and `m ≥ 5`. -/
theorem sharing_program_ge_d_add_m_add_1 {X : Type*} [Fintype X] [Nonempty X]
    {V S : Submodule (ZMod 2) (X → ZMod 2)} (hVS : V ≤ S)
    {G d m : ℕ} (hd : 2 ≤ d) (hm : 5 ≤ m) (hbias : HasBiasBound V S m)
    {p : Fin G → (X → ZMod 2)} (hp : IsProductProgram V p)
    {F : Fin d → (X → ZMod 2)} (hFS : ∀ i, F i ∈ S)
    (hFindep : ∀ c : Fin d → ZMod 2, linComb c F ∈ V → c = 0)
    (hS : S ≤ prefixSpan V p G) :
    d + m + 1 ≤ G := by
  sorry

/-- Unrestricted arbitrary-depth `MCCircuit` bias-sharing lower bound: `d + m ≤ C.mcSize`
for all `d ≥ 2` and `m ≥ 3`. -/
theorem sharing_mcCircuit_ge_d_add_m {N d m : ℕ} (hd : 2 ≤ d) (hm : 3 ≤ m)
    {F : (Fin N → Bool) → Fin d → Bool}
    (hFindep : ∀ c : Fin d → ZMod 2, linComb c (fun i x => boolToZ2 (F x i)) ∈ affSubspace N → c = 0)
    (hbias : HasBiasBound (affSubspace N)
      (affSubspace N ⊔ Submodule.span (ZMod 2) (Set.range fun i : Fin d => fun x => boolToZ2 (F x i))) m)
    (C : MCCircuit N d) (hC : C.computes F) :
    d + m ≤ C.mcSize := by
  sorry

/-- Main unrestricted arbitrary-depth `MCCircuit` bias-sharing lower bound: `d + m + 1 ≤ C.mcSize`
for all `d ≥ 2` and `m ≥ 5`. -/
theorem sharing_mcCircuit_ge_d_add_m_add_1 {N d m : ℕ} (hd : 2 ≤ d) (hm : 5 ≤ m)
    {F : (Fin N → Bool) → Fin d → Bool}
    (hFindep : ∀ c : Fin d → ZMod 2, linComb c (fun i x => boolToZ2 (F x i)) ∈ affSubspace N → c = 0)
    (hbias : HasBiasBound (affSubspace N)
      (affSubspace N ⊔ Submodule.span (ZMod 2) (Set.range fun i : Fin d => fun x => boolToZ2 (F x i))) m)
    (C : MCCircuit N d) (hC : C.computes F) :
    d + m + 1 ≤ C.mcSize := by
  sorry

/-- Unrestricted arbitrary-depth full-`B₂` nonlinear-gate bias-sharing lower bound:
`d + m ≤ C.nonlinearGateCount` for all `d ≥ 2` and `m ≥ 3`. -/
theorem sharing_b2Circuit_nl_ge_d_add_m {N d m : ℕ} (hd : 2 ≤ d) (hm : 3 ≤ m)
    {F : (Fin N → Bool) → Fin d → Bool}
    (hFindep : ∀ c : Fin d → ZMod 2, linComb c (fun i x => boolToZ2 (F x i)) ∈ affSubspace N → c = 0)
    (hbias : HasBiasBound (affSubspace N)
      (affSubspace N ⊔ Submodule.span (ZMod 2) (Set.range fun i : Fin d => fun x => boolToZ2 (F x i))) m)
    (C : B2Circuit N d) (hC : C.computes F) :
    d + m ≤ C.nonlinearGateCount := by
  sorry

/-- Main unrestricted arbitrary-depth full-`B₂` nonlinear-gate bias-sharing lower bound:
`d + m + 1 ≤ C.nonlinearGateCount` for all `d ≥ 2` and `m ≥ 5`. -/
theorem sharing_b2Circuit_nl_ge_d_add_m_add_1 {N d m : ℕ} (hd : 2 ≤ d) (hm : 5 ≤ m)
    {F : (Fin N → Bool) → Fin d → Bool}
    (hFindep : ∀ c : Fin d → ZMod 2, linComb c (fun i x => boolToZ2 (F x i)) ∈ affSubspace N → c = 0)
    (hbias : HasBiasBound (affSubspace N)
      (affSubspace N ⊔ Submodule.span (ZMod 2) (Set.range fun i : Fin d => fun x => boolToZ2 (F x i))) m)
    (C : B2Circuit N d) (hC : C.computes F) :
    d + m + 1 ≤ C.nonlinearGateCount := by
  sorry

/-! ### Part II: Formal Threshold Sharpness Witnesses -/

/-- Exactness of the `m ≥ 3` threshold for `d + m`: at `d = 2, m = 2`, there exist a map `F`
and an `MCCircuit (3 + 3) 2` of size `3 = d + m - 1` computing `F` whose outputs are linearly
independent modulo affine functions and satisfy `HasBiasBound` with parameter `m = 2`. -/
theorem sharpness_m2_d2_three_ands :
    ∃ (F : (Fin (3 + 3) → Bool) → Fin 2 → Bool) (C : MCCircuit (3 + 3) 2),
      C.mcSize = 3 ∧ C.computes F ∧
      (∀ c : Fin 2 → ZMod 2, linComb c (fun i x => boolToZ2 (F x i)) ∈ affSubspace (3 + 3) → c = 0) ∧
      HasBiasBound (affSubspace (3 + 3))
        (affSubspace (3 + 3) ⊔ Submodule.span (ZMod 2)
          (Set.range fun i : Fin 2 => fun x => boolToZ2 (F x i))) 2 := by
  sorry

/-- Exactness of the `m ≥ 5` threshold for `d + m + 1`: at `d = 2, m = 4`, there exist a map `F`
and an `MCCircuit (6 + 6) 2` of size `6 = d + m` computing `F` whose outputs are linearly
independent modulo affine functions and satisfy `HasBiasBound` with parameter `m = 4`. -/
theorem sharpness_m4_d2_six_ands :
    ∃ (F : (Fin (6 + 6) → Bool) → Fin 2 → Bool) (C : MCCircuit (6 + 6) 2),
      C.mcSize = 6 ∧ C.computes F ∧
      (∀ c : Fin 2 → ZMod 2, linComb c (fun i x => boolToZ2 (F x i)) ∈ affSubspace (6 + 6) → c = 0) ∧
      HasBiasBound (affSubspace (6 + 6))
        (affSubspace (6 + 6) ⊔ Submodule.span (ZMod 2)
          (Set.range fun i : Fin 2 => fun x => boolToZ2 (F x i))) 4 := by
  sorry

/-! ### Part III: Universal Quadratic-Map Polar-Rank Sharing Bounds -/

/-- Universal quadratic-map sharing bound (`d + m` for `d ≥ 2, m ≥ 3`): any quadratic map whose
nonzero output combinations all have polar rank `≥ 2m` requires at least `d + m` AND gates. -/
theorem quadMap_mcCircuit_ge_d_add_m {N d m : ℕ} (hd : 2 ≤ d) (hm : 3 ≤ m)
    (F : (Fin N → Bool) → Fin d → Bool)
    (Q : Fin d → F2Fun (Fin N → ZMod 2))
    (hFQ : ∀ x i, boolToZ2 (F x i) = Q i (boolVecToZ2 N x))
    (hrk : ∀ c : Fin d → ZMod 2, c ≠ 0 →
      ∃ hq : IsQuad (fun v => ∑ i : Fin d, c i * Q i v), 2 * m ≤ quadRank hq)
    (C : MCCircuit N d) (hC : C.computes F) :
    d + m ≤ C.mcSize := by
  sorry

/-- Universal quadratic-map sharing bound (`d + m + 1` for `d ≥ 2, m ≥ 5`): any quadratic map whose
nonzero output combinations all have polar rank `≥ 2m` requires at least `d + m + 1` AND gates. -/
theorem quadMap_mcCircuit_ge_d_add_m_add_1 {N d m : ℕ} (hd : 2 ≤ d) (hm : 5 ≤ m)
    (F : (Fin N → Bool) → Fin d → Bool)
    (Q : Fin d → F2Fun (Fin N → ZMod 2))
    (hFQ : ∀ x i, boolToZ2 (F x i) = Q i (boolVecToZ2 N x))
    (hrk : ∀ c : Fin d → ZMod 2, c ≠ 0 →
      ∃ hq : IsQuad (fun v => ∑ i : Fin d, c i * Q i v), 2 * m ≤ quadRank hq)
    (C : MCCircuit N d) (hC : C.computes F) :
    d + m + 1 ≤ C.mcSize := by
  sorry

/-! ### Part IV: General Unrestricted `GF(2^n)` Multiplication Corollaries -/

/-- Basis-independent unrestricted `GF(2^n)` multiplication lower bound: `2n ≤ C.mcSize`
for all `n ≥ 3`. -/
theorem mc_fieldMulBool_ge_two_n {K : Type} [Field K] [Algebra (ZMod 2) K]
    {n : ℕ} (hn : 3 ≤ n) (b : Module.Basis (Fin n) (ZMod 2) K)
    (C : MCCircuit (n + n) n) (hC : C.computes (fieldMulBool b)) :
    2 * n ≤ C.mcSize := by
  sorry

/-- Basis-independent unrestricted `GF(2^n)` multiplication lower bound: `2n + 1 ≤ C.mcSize`
for all `n ≥ 5`. -/
theorem mc_fieldMulBool_ge_two_n_add_1 {K : Type} [Field K] [Algebra (ZMod 2) K]
    {n : ℕ} (hn : 5 ≤ n) (b : Module.Basis (Fin n) (ZMod 2) K)
    (C : MCCircuit (n + n) n) (hC : C.computes (fieldMulBool b)) :
    2 * n + 1 ≤ C.mcSize := by
  sorry

/-- Polynomial-modulus unrestricted `GF(2^n)` multiplication lower bound: `2n ≤ C.mcSize`
for all `n ≥ 3` and every irreducible degree-`n` modulus `P`. -/
theorem mc_gf2nMul_ge_two_n {P : Polynomial (ZMod 2)} {n : ℕ} (hn : 3 ≤ n)
    (hP : Irreducible P) (hdeg : P.natDegree = n)
    (C : MCCircuit (n + n) n) (hC : C.computes (gf2nMul P n)) :
    2 * n ≤ C.mcSize := by
  sorry

/-- Polynomial-modulus unrestricted `GF(2^n)` multiplication lower bound: `2n + 1 ≤ C.mcSize`
for all `n ≥ 5` and every irreducible degree-`n` modulus `P`. -/
theorem mc_gf2nMul_ge_two_n_add_1 {P : Polynomial (ZMod 2)} {n : ℕ} (hn : 5 ≤ n)
    (hP : Irreducible P) (hdeg : P.natDegree = n)
    (C : MCCircuit (n + n) n) (hC : C.computes (gf2nMul P n)) :
    2 * n + 1 ≤ C.mcSize := by
  sorry

/-- Unrestricted `GaloisField 2 n` multiplication lower bound: `2n ≤ C.mcSize` for all `n ≥ 3`. -/
theorem mc_gf2nGaloisMul_ge_two_n {n : ℕ} (hn : 3 ≤ n)
    (C : MCCircuit (n + n) n) (hC : C.computes (gf2nGaloisMul n (by omega))) :
    2 * n ≤ C.mcSize := by
  sorry

/-- Unrestricted `GaloisField 2 n` multiplication lower bound: `2n + 1 ≤ C.mcSize` for all `n ≥ 5`. -/
theorem mc_gf2nGaloisMul_ge_two_n_add_1 {n : ℕ} (hn : 5 ≤ n)
    (C : MCCircuit (n + n) n) (hC : C.computes (gf2nGaloisMul n (by omega))) :
    2 * n + 1 ≤ C.mcSize := by
  sorry

/-- Basis-independent full-`B₂` nonlinear-gate lower bound for `GF(2^n)`:
`2n ≤ C.nonlinearGateCount` for all `n ≥ 3`. -/
theorem b2_nl_fieldMulBool_ge_two_n {K : Type} [Field K] [Algebra (ZMod 2) K]
    {n : ℕ} (hn : 3 ≤ n) (b : Module.Basis (Fin n) (ZMod 2) K)
    (C : B2Circuit (n + n) n) (hC : C.computes (fieldMulBool b)) :
    2 * n ≤ C.nonlinearGateCount := by
  sorry

/-- Basis-independent full-`B₂` nonlinear-gate lower bound for `GF(2^n)`:
`2n + 1 ≤ C.nonlinearGateCount` for all `n ≥ 5`. -/
theorem b2_nl_fieldMulBool_ge_two_n_add_1 {K : Type} [Field K] [Algebra (ZMod 2) K]
    {n : ℕ} (hn : 5 ≤ n) (b : Module.Basis (Fin n) (ZMod 2) K)
    (C : B2Circuit (n + n) n) (hC : C.computes (fieldMulBool b)) :
    2 * n + 1 ≤ C.nonlinearGateCount := by
  sorry

/-- Polynomial-modulus full-`B₂` nonlinear-gate lower bound for `GF(2^n)`:
`2n + 1 ≤ C.nonlinearGateCount` for all `n ≥ 5` and every irreducible degree-`n` modulus `P`. -/
theorem b2_nl_gf2nMul_ge_two_n_add_1 {P : Polynomial (ZMod 2)} {n : ℕ} (hn : 5 ≤ n)
    (hP : Irreducible P) (hdeg : P.natDegree = n)
    (C : B2Circuit (n + n) n) (hC : C.computes (gf2nMul P n)) :
    2 * n + 1 ≤ C.nonlinearGateCount := by
  sorry

/-- Canonical `GaloisField 2 n` full-`B₂` nonlinear-gate lower bound:
`2n + 1 ≤ C.nonlinearGateCount` for all `n ≥ 5`. -/
theorem b2_nl_gf2nGaloisMul_ge_two_n_add_1 {n : ℕ} (hn : 5 ≤ n)
    (C : B2Circuit (n + n) n) (hC : C.computes (gf2nGaloisMul n (by omega))) :
    2 * n + 1 ≤ C.nonlinearGateCount := by
  sorry

/-! ### Part V: Concrete Cryptographic Unrestricted Multiplication Floors -/

/-- `GF(2^5)` (`X^5 + X^2 + 1`): unrestricted `MCCircuit` lower bound `11 ≤ C.mcSize`. -/
theorem mc_gf2_5_ge_11 (C : MCCircuit (5 + 5) 5) (hC : C.computes (gf2nMul polyGF32 5)) :
    11 ≤ C.mcSize := by
  sorry

/-- AES `GF(2^8)` (`X^8 + X^4 + X^3 + X + 1`): unrestricted `MCCircuit` lower bound `17 ≤ C.mcSize`. -/
theorem mc_aes_gf2_8_ge_17 (C : MCCircuit (8 + 8) 8) (hC : C.computes (gf2nMul polyAES 8)) :
    17 ≤ C.mcSize := by
  sorry

/-- AES `GF(2^8)` (`X^8 + X^4 + X^3 + X + 1`): unrestricted full-`B₂` nonlinear-gate lower bound
`17 ≤ C.nonlinearGateCount`. -/
theorem b2_nl_aes_gf2_8_ge_17 (C : B2Circuit (8 + 8) 8) (hC : C.computes (gf2nMul polyAES 8)) :
    17 ≤ C.nonlinearGateCount := by
  sorry

/-- GCM `GF(2^{128})`: unrestricted `MCCircuit` lower bound `257 ≤ C.mcSize`. -/
theorem mc_gcm_gf2_128_ge_257
    (C : MCCircuit (128 + 128) 128) (hC : C.computes (gf2nGaloisMul 128 (by omega))) :
    257 ≤ C.mcSize := by
  sorry

/-- GCM `GF(2^{128})`: unrestricted full-`B₂` nonlinear-gate lower bound
`257 ≤ C.nonlinearGateCount`. -/
theorem b2_nl_gcm_gf2_128_ge_257
    (C : B2Circuit (128 + 128) 128) (hC : C.computes (gf2nGaloisMul 128 (by omega))) :
    257 ≤ C.nonlinearGateCount := by
  sorry

/-- NIST B-233 `GF(2^{233})`: unrestricted `MCCircuit` lower bound `467 ≤ C.mcSize`. -/
theorem mc_nist_b233_ge_467
    (C : MCCircuit (233 + 233) 233) (hC : C.computes (gf2nGaloisMul 233 (by omega))) :
    467 ≤ C.mcSize := by
  sorry

/-- NIST B-233 `GF(2^{233})`: unrestricted full-`B₂` nonlinear-gate lower bound
`467 ≤ C.nonlinearGateCount`. -/
theorem b2_nl_nist_b233_ge_467
    (C : B2Circuit (233 + 233) 233) (hC : C.computes (gf2nGaloisMul 233 (by omega))) :
    467 ≤ C.nonlinearGateCount := by
  sorry

/-- NIST B-283 `GF(2^{283})`: unrestricted `MCCircuit` lower bound `567 ≤ C.mcSize`. -/
theorem mc_nist_b283_ge_567
    (C : MCCircuit (283 + 283) 283) (hC : C.computes (gf2nGaloisMul 283 (by omega))) :
    567 ≤ C.mcSize := by
  sorry

/-- NIST B-283 `GF(2^{283})`: unrestricted full-`B₂` nonlinear-gate lower bound
`567 ≤ C.nonlinearGateCount`. -/
theorem b2_nl_nist_b283_ge_567
    (C : B2Circuit (283 + 283) 283) (hC : C.computes (gf2nGaloisMul 283 (by omega))) :
    567 ≤ C.nonlinearGateCount := by
  sorry

end BiasSharingGF2n
