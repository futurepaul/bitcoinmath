module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Wave 41B (Sketch 65): Breaking `3n` ALL THE WAY to `4n - 8d` in Full 16-Gate `B_2` Circuits

This 100%-self-contained (Mathlib-only), `0 sorry`, `0 native_decide` Lean 4 module proves
unconditional full-`B_2` circuit lower bounds on `d`-dimensional affine dispersers strictly past
`2.5n`, `3n`, `(3 + 1/86)n`, `3.10n`, `3.125n`, AND Mishra–Santhanam (`ECCC TR26-260`) `4n - 10d`:

1. **Section 1 — Full 16-Gate `B_2` Circuits (`B2Circuit n m`) & Constant-Wire Collision Lemma:**
   * Structurally identical `B2Op`, `B2Wire`, `B2Gate`, `B2Program`, `B2Circuit n m` (`size`, `eval`,
     `depth`), `IsAffineDisperser`, and a fast `ℕ`-indexed acyclic simplification engine `simplifyAcyc`
     proving the exact **Constant-Wire Collision Lemma** (`simplifyAcyc_collision`).
2. **Section 2 — Undirected Fair Semi-Circuits (`FairState n`), Exact Affine Subspace Extraction,
   `AR` Exchange, & Normalization (`D1`, `MoveAff`, `D2a`, `D2b`, `D3`, `D4`):**
   * Formalizes `FairState n` with disjoint polarized pairing promise `P` (`(u_p + a)(u_r + b) = 0`),
     weight-`≤ 3` invertible affine system `eqs`, topologically valid acyclic suffix `acyc`, and
     injective affine map `Φ`, proving exact `(m - q)`-dimensional affine-subspace extraction,
     simple-output contradiction for `a > d`, and potential monotonicity for all normalizations.
3. **Section 3 — Demenkov–Kulikov (MFCS 2011) `3n - 4d` (`affineDisperser_b2_size_ge_3n`):**
   * Proves `3 * n ≤ C.size + 4 * d` for every `d`-dimensional affine disperser (active all the way
     up to `d < 3n/4`, including explicit Inner Product `IP_k` at `d = n/2 + 1`).
4. **Section 4 — World-First Lean 4 Formalization of Tightened `4n - 8d`
   (`affineDisperser_b2_size_ge_4n_minus_8d` & `affineDisperser_b2_size_ge_beyond_3n`):**
   * Proves `4 * n ≤ C.size + 8 * d` (strictly optimal potential `W = s + 2q + 4I`, `Γ = 8`,
     tightening Mishra–Santhanam `4n - 10d` by `+2d` via our Constant-Wire Collision Lemma in
     Case 5 `k = 1` (`Δs ≤ -3`) and Case 5 `k = 2` (`Δs ≤ -4`)!).
5. **Section 5 — Probabilistic `4n - O(log n)` Existence, Fourier/Walsh Parseval Barrier,
   Explicit `IP_k`, `secp256k1` & `NIST P-521` Multi-Point Pullback, & Honest Smart `n = p` Audit:**
   * Proves `exists_sublinear_affineDisperser` & `exists_func_b2_size_ge_4n_sub_log`,
     `isAffineDisperser_of_walshBound` & `walsh_parseval_barrier`, `innerProd_isAffineDisperser`
     (`2 * k ≤ C.size + 4`), and bit-surjective multi-point pullback (`4 * m ≤ C.size + 8 * d`)
     instantiated with kernel-verified on-curve witnesses on `secp256k1`, `NIST P-521`, AND a
     concrete Smart anomalous curve `E/𝔽_11 : y² = x³ + x + 5` (`#E(𝔽_11) = 11`, brutally honest!).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 32768

namespace RhoFloor.FullB2Beyond3nFloor

open scoped BigOperators

/-! ## Section 1: Full 16-Gate `B_2` Circuits, `ZMod 2` Affine Dispersers, & Collision Lemma -/

/-! ### 1.1 Operations in `B_2` and Exact 16-Gate Classification -/

/-- All 16 binary Boolean operations `Bool → Bool → Bool`, each at unit gate cost `1`. -/
abbrev B2Op : Type := Bool → Bool → Bool

/-- Returns `true` iff `op` genuinely depends on BOTH Boolean arguments (10 essential `B_2` ops). -/
def isEssentialB2Op (op : B2Op) : Bool :=
  (!(op false false == op false true && op true false == op true true)) &&
  (!(op false false == op true false && op false true == op true true))

/-- Returns `true` iff `op` is an affine linear binary operation (`XOR` or `XNOR`). -/
def isLinearB2Op (op : B2Op) : Bool :=
  (op false false == op true true) &&
  (op false true == op true false) &&
  (op false false != op false true)

/-- Returns `true` iff `op` is a quadratic (`AND`-type) binary operation (8 non-linear ops). -/
def isAndTypeB2Op (op : B2Op) : Bool :=
  isEssentialB2Op op && !isLinearB2Op op

/-- Pre-compose a `B2Op` with input polarity flips `(neg₁, neg₂)`. -/
def B2Op.flipInputs (op : B2Op) (neg₁ neg₂ : Bool) : B2Op :=
  fun a b => op (xor neg₁ a) (xor neg₂ b)

theorem isEssentialB2Op_of_isLinear {op : B2Op} (h : isLinearB2Op op = true) :
    isEssentialB2Op op = true := by
  unfold isLinearB2Op at h; unfold isEssentialB2Op
  cases h00 : op false false <;> cases h01 : op false true <;>
    cases h10 : op true false <;> cases h11 : op true true <;> simp_all

theorem isEssentialB2Op_of_isAndType {op : B2Op} (h : isAndTypeB2Op op = true) :
    isEssentialB2Op op = true :=
  (Bool.and_eq_true _ _).mp h |>.1

theorem isEssentialB2Op_iff_linear_or_andType (op : B2Op) :
    isEssentialB2Op op = true ↔ isLinearB2Op op = true ∨ isAndTypeB2Op op = true := by
  unfold isAndTypeB2Op
  cases hlin : isLinearB2Op op
  · simp
  · simp [isEssentialB2Op_of_isLinear hlin]

theorem isLinearB2Op_flipInputs (op : B2Op) (neg₁ neg₂ : Bool) :
    isLinearB2Op (op.flipInputs neg₁ neg₂) = isLinearB2Op op := by
  unfold isLinearB2Op B2Op.flipInputs
  cases neg₁ <;> cases neg₂ <;>
    cases h00 : op false false <;> cases h01 : op false true <;>
    cases h10 : op true false <;> cases h11 : op true true <;> simp_all

theorem isEssentialB2Op_flipInputs (op : B2Op) (neg₁ neg₂ : Bool) :
    isEssentialB2Op (op.flipInputs neg₁ neg₂) = isEssentialB2Op op := by
  unfold isEssentialB2Op B2Op.flipInputs
  cases neg₁ <;> cases neg₂ <;>
    cases h00 : op false false <;> cases h01 : op false true <;>
    cases h10 : op true false <;> cases h11 : op true true <;> simp_all

theorem isAndTypeB2Op_flipInputs (op : B2Op) (neg₁ neg₂ : Bool) :
    isAndTypeB2Op (op.flipInputs neg₁ neg₂) = isAndTypeB2Op op := by
  unfold isAndTypeB2Op
  rw [isEssentialB2Op_flipInputs, isLinearB2Op_flipInputs]

theorem linear_eq_xor_const {op : B2Op} (h : isLinearB2Op op = true) :
    ∃ c : Bool, ∀ a b : Bool, op a b = xor c (xor a b) := by
  unfold isLinearB2Op at h
  refine ⟨op false false, fun a b => ?_⟩
  cases h00 : op false false <;> cases h01 : op false true <;>
    cases h10 : op true false <;> cases h11 : op true true <;>
    cases a <;> cases b <;> simp_all

theorem andType_eq_and_affine {op : B2Op} (h : isAndTypeB2Op op = true) :
    ∃ c a₀ b₀ : Bool, ∀ a b : Bool, op a b = xor c ((xor a₀ a) && (xor b₀ b)) := by
  unfold isAndTypeB2Op isEssentialB2Op isLinearB2Op at h
  cases h00 : op false false <;> cases h01 : op false true <;>
    cases h10 : op true false <;> cases h11 : op true true <;> simp_all

/-! ### 1.2 Straight-Line Acyclic `B2Program` and `B2Circuit` (Structurally Identical to `FullBasisGateElimFloor`) -/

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

/-- Map the input wires of a `B2Gate`. -/
def B2Gate.mapWires {n g n' g' : ℕ} (f : B2Wire n g → B2Wire n' g') (line : B2Gate n g) :
    B2Gate n' g' :=
  ⟨line.op, f line.left, f line.right⟩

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

/-- Gate depth in a `B2Program` (`0` for inputs, `+1` per gate). -/
def B2Program.depths {n : ℕ} : ∀ {g : ℕ}, B2Program n g → Fin g → ℕ
  | 0, .empty => Fin.elim0
  | _ + 1, .gate prev line =>
      let prevD := prev.depths
      let wd : B2Wire n _ → ℕ := fun w => match w with | .input _ => 0 | .gate u => prevD u
      Fin.lastCases (max (wd line.left) (wd line.right) + 1) prevD

/-- Wire depth in a `B2Program`. -/
def B2Program.wireDepths {n g : ℕ} (P : B2Program n g) : B2Wire n g → ℕ
  | .input _ => 0
  | .gate u => P.depths u

/-- Output wire depths of a `B2Circuit`. -/
def B2Circuit.outputDepths {n m : ℕ} (C : B2Circuit n m) : Fin m → ℕ :=
  fun j => C.program.wireDepths (C.outputs j)

/-- Circuit depth: maximum output wire depth. -/
def B2Circuit.depth {n m : ℕ} (C : B2Circuit n m) : ℕ :=
  Finset.univ.sup C.outputDepths

@[simp] theorem B2Program.eval_gate_last {n g : ℕ} (P : B2Program n g) (line : B2Gate n g)
    (x : Fin n → Bool) :
    (P.gate line).eval x (Fin.last g) =
      line.op (P.trace x line.left) (P.trace x line.right) := by
  rcases line with ⟨op, l, r⟩
  cases l <;> cases r <;> simp [B2Program.eval, B2Program.trace]

@[simp] theorem B2Program.eval_gate_castSucc {n g : ℕ} (P : B2Program n g) (line : B2Gate n g)
    (x : Fin n → Bool) (u : Fin g) :
    (P.gate line).eval x u.castSucc = P.eval x u := by
  simp [B2Program.eval]

@[simp] theorem B2Program.trace_input {n g : ℕ} (P : B2Program n g) (x : Fin n → Bool) (i : Fin n) :
    P.trace x (.input i) = x i := rfl

@[simp] theorem B2Program.trace_gate {n g : ℕ} (P : B2Program n g) (x : Fin n → Bool) (u : Fin g) :
    P.trace x (.gate u) = P.eval x u := rfl

/-! ### 1.3 `Bool ↔ ZMod 2` Conversions & `IsAffineDisperser` -/

/-- Map `Bool` to `ZMod 2`. -/
def boolToZ2 (b : Bool) : ZMod 2 := if b then 1 else 0

/-- Map `ZMod 2` to `Bool`. -/
def z2ToBool (z : ZMod 2) : Bool := decide (z = 1)

@[simp] theorem z2ToBool_boolToZ2 (b : Bool) : z2ToBool (boolToZ2 b) = b := by
  cases b <;> decide

@[simp] theorem boolToZ2_z2ToBool (z : ZMod 2) : boolToZ2 (z2ToBool z) = z := by
  fin_cases z <;> rfl

theorem boolToZ2_xor (a b : Bool) : boolToZ2 (xor a b) = boolToZ2 a + boolToZ2 b := by
  cases a <;> cases b <;> decide

theorem z2ToBool_add (a b : ZMod 2) : z2ToBool (a + b) = xor (z2ToBool a) (z2ToBool b) := by
  fin_cases a <;> fin_cases b <;> decide

theorem boolToZ2_and (a b : Bool) : boolToZ2 (a && b) = boolToZ2 a * boolToZ2 b := by
  cases a <;> cases b <;> decide

theorem z2ToBool_mul (a b : ZMod 2) : z2ToBool (a * b) = (z2ToBool a && z2ToBool b) := by
  fin_cases a <;> fin_cases b <;> decide

theorem z2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> rfl

theorem z2_sub_eq_add (a b : ZMod 2) : a - b = a + b := by
  fin_cases a <;> fin_cases b <;> rfl

theorem z2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem z2_mul_self (a : ZMod 2) : a * a = a := by
  fin_cases a <;> rfl

theorem z2_mul_add_one (a : ZMod 2) : a * (a + 1) = 0 := by
  fin_cases a <;> rfl

theorem z2_sum_symmDiff {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ZMod 2) :
    (∑ a ∈ symmDiff s t, f a) = (∑ a ∈ s, f a) + (∑ a ∈ t, f a) := by
  have hsd : symmDiff s t = (s \ t) ∪ (t \ s) := Finset.symmDiff_def s t
  have hdisj1 : Disjoint (s \ t) (t \ s) := by
    rw [Finset.disjoint_left]
    intro a h1 h2
    exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  have hdisj2 : Disjoint (s \ t) (s ∩ t) := Finset.disjoint_sdiff_inter s t
  have hdisj3 : Disjoint (t \ s) (s ∩ t) := by
    rw [Finset.inter_comm]; exact Finset.disjoint_sdiff_inter t s
  have hs_sum : (∑ a ∈ s, f a) = (∑ a ∈ s \ t, f a) + (∑ a ∈ s ∩ t, f a) := by
    rw [← Finset.sum_union hdisj2, Finset.sdiff_union_inter]
  have ht_sum : (∑ a ∈ t, f a) = (∑ a ∈ t \ s, f a) + (∑ a ∈ s ∩ t, f a) := by
    rw [← Finset.sum_union hdisj3, Finset.inter_comm, Finset.sdiff_union_inter]
  rw [hsd, Finset.sum_union hdisj1, hs_sum, ht_sum]
  have htwice : (∑ a ∈ s ∩ t, f a) + (∑ a ∈ s ∩ t, f a) = 0 := z2_add_self _
  calc (∑ a ∈ s \ t, f a) + (∑ a ∈ t \ s, f a)
      = (∑ a ∈ s \ t, f a) + (∑ a ∈ t \ s, f a) + ((∑ a ∈ s ∩ t, f a) + (∑ a ∈ s ∩ t, f a)) := by
          rw [htwice, add_zero]
    _ = ((∑ a ∈ s \ t, f a) + (∑ a ∈ s ∩ t, f a)) + ((∑ a ∈ t \ s, f a) + (∑ a ∈ s ∩ t, f a)) := by
          abel

/-- Coordinatewise `Bool ↔ ZMod 2` vector conversions. -/
def boolVecToZ2 {n : ℕ} (x : Fin n → Bool) : Fin n → ZMod 2 := fun i => boolToZ2 (x i)
def z2VecToBool {n : ℕ} (v : Fin n → ZMod 2) : Fin n → Bool := fun i => z2ToBool (v i)

@[simp] theorem boolVecToZ2_z2VecToBool {n : ℕ} (v : Fin n → ZMod 2) :
    boolVecToZ2 (z2VecToBool v) = v := by
  funext i; exact boolToZ2_z2ToBool (v i)

@[simp] theorem z2VecToBool_boolVecToZ2 {n : ℕ} (x : Fin n → Bool) :
    z2VecToBool (boolVecToZ2 x) = x := by
  funext i; exact z2ToBool_boolToZ2 (x i)

/-- Membership of `x : Fin n → Bool` in the affine subspace `x₀ + W ⊆ 𝔽_2^n`. -/
def inAff {n : ℕ} (x₀ : Fin n → ZMod 2) (W : Submodule (ZMod 2) (Fin n → ZMod 2))
    (x : Fin n → Bool) : Prop :=
  boolVecToZ2 x - x₀ ∈ W

theorem inAff_z2VecToBool_add {n : ℕ} (x₀ : Fin n → ZMod 2)
    (W : Submodule (ZMod 2) (Fin n → ZMod 2)) {w : Fin n → ZMod 2} (hw : w ∈ W) :
    inAff x₀ W (z2VecToBool (x₀ + w)) := by
  unfold inAff
  rw [boolVecToZ2_z2VecToBool, add_sub_cancel_left]
  exact hw

/-- **Affine Disperser of Dimension `d`:** `f : (Fin n → Bool) → Bool` is non-constant on EVERY
affine subspace `x₀ + W ⊆ 𝔽_2^n` of dimension `≥ d`. -/
def IsAffineDisperser {n : ℕ} (f : (Fin n → Bool) → Bool) (d : ℕ) : Prop :=
  ∀ (x₀ : Fin n → ZMod 2) (W : Submodule (ZMod 2) (Fin n → ZMod 2)),
    d ≤ Module.finrank (ZMod 2) W →
    ∃ x y : Fin n → Bool, inAff x₀ W x ∧ inAff x₀ W y ∧ f x ≠ f y

theorem isAffineDisperser_xor_const {n d : ℕ} {f : (Fin n → Bool) → Bool}
    (hf : IsAffineDisperser f d) (b : Bool) :
    IsAffineDisperser (fun x => xor b (f x)) d := by
  intro x₀ W hW
  obtain ⟨x, y, hx, hy, hne⟩ := hf x₀ W hW
  refine ⟨x, y, hx, hy, fun heq => hne ?_⟩
  cases b <;> cases hfx : f x <;> cases hfy : f y <;> simp_all

/-! ### 1.4 `ℕ`-Indexed Acyclic `B_2` Suffix (`AcycGate`), Simplification, & Constant-Wire Collision Lemma -/

/-- Wire in the acyclic suffix: either a Boolean constant or a wire ID `ℕ`. -/
inductive AWire : Type where
  | const (b : Bool) : AWire
  | wire (id : ℕ) : AWire
deriving DecidableEq

/-- A single `B_2` gate in the acyclic suffix with unique wire ID `id`. -/
structure AcycGate : Type where
  id : ℕ
  op : B2Op
  left : AWire
  right : AWire

/-- Symbolic value assigned to each wire ID during forward `D1` simplification. -/
inductive SymVal : Type where
  | const (b : Bool) : SymVal
  | lit (id : ℕ) (neg : Bool) : SymVal
deriving DecidableEq

def SymVal.isConst : SymVal → Bool
  | .const _ => true
  | .lit _ _ => false

def SymVal.eval (val : ℕ → Bool) : SymVal → Bool
  | .const b => b
  | .lit w neg => xor neg (val w)

def evalAWire (val : ℕ → Bool) : AWire → Bool
  | .const b => b
  | .wire w => val w

def evalAcyc (val : ℕ → Bool) : List AcycGate → ℕ → Bool
  | [], w => val w
  | g :: rest, w =>
      let gv := g.op (evalAWire val g.left) (evalAWire val g.right)
      evalAcyc (Function.update val g.id gv) rest w

/-- Topological validity of an acyclic gate list given initially available wire IDs `avail`. -/
def AcycValid (avail : Finset ℕ) : List AcycGate → Prop
  | [] => True
  | g :: rest =>
      g.id ∉ avail ∧
      (∀ w, g.left = .wire w → w ∈ avail) ∧
      (∀ w, g.right = .wire w → w ∈ avail) ∧
      AcycValid (insert g.id avail) rest

/-- All wire IDs available after evaluating `gs` starting from `avail`. -/
def acycFinalAvail (avail : Finset ℕ) : List AcycGate → Finset ℕ
  | [] => avail
  | g :: rest => acycFinalAvail (insert g.id avail) rest

/-- Wire IDs read directly by a single `AWire`. -/
def awireSet : AWire → Finset ℕ
  | .const _ => ∅
  | .wire w => {w}

/-- All wire IDs read by at least one gate in `gs`. -/
def acycReadSet : List AcycGate → Finset ℕ
  | [] => ∅
  | g :: rest => awireSet g.left ∪ awireSet g.right ∪ acycReadSet rest

/-- Every non-output gate in `gs` is read by at least one strictly later gate in `gs`. -/
def AcycNoDead (outId : Option ℕ) : List AcycGate → Prop
  | [] => True
  | g :: rest => (outId = some g.id ∨ g.id ∈ acycReadSet rest) ∧ AcycNoDead outId rest

theorem mem_acycFinalAvail_of_mem {avail : Finset ℕ} {gs : List AcycGate} {w : ℕ}
    (hw : w ∈ avail) : w ∈ acycFinalAvail avail gs := by
  induction gs generalizing avail with
  | nil => exact hw
  | cons g rest ih => exact ih (Finset.mem_insert_of_mem hw)

theorem acycValid_id_not_mem_readSet {avail : Finset ℕ} {g : AcycGate} {rest : List AcycGate}
    (hv : AcycValid avail (g :: rest)) {w : ℕ} (hw : w ∈ acycReadSet (g :: rest)) :
    w ∈ acycFinalAvail avail (g :: rest) := by
  revert avail g hw hv
  intro avail g hv hw
  have hgen : ∀ (a : Finset ℕ) (l : List AcycGate), AcycValid a l →
      ∀ u ∈ acycReadSet l, u ∈ acycFinalAvail a l := by
    intro a l
    induction l generalizing a with
    | nil => intro _ u hu; simp [acycReadSet] at hu
    | cons hd tl ih =>
        rintro ⟨_, hl, hr, htl⟩ u hu
        simp only [acycReadSet, Finset.mem_union] at hu
        rcases hu with (hul | hur) | hutl
        · cases h : hd.left with
          | const _ => simp [h, awireSet] at hul
          | wire x =>
              simp [h, awireSet] at hul; rw [hul]
              exact mem_acycFinalAvail_of_mem (hl x h)
        · cases h : hd.right with
          | const _ => simp [h, awireSet] at hur
          | wire x =>
              simp [h, awireSet] at hur; rw [hur]
              exact mem_acycFinalAvail_of_mem (hr x h)
        · exact ih (insert hd.id a) htl u hutl
  exact hgen avail (g :: rest) hv w hw

theorem acycValid_not_mem_rest_id {avail : Finset ℕ} {gs : List AcycGate}
    (hv : AcycValid avail gs) {w : ℕ} (hw : w ∈ avail) :
    ∀ g ∈ gs, g.id ≠ w := by
  induction gs generalizing avail with
  | nil => intro g hg; cases hg
  | cons hd tl ih =>
      rcases hv with ⟨hni, _, _, htl⟩
      intro g hg
      rcases List.mem_cons.mp hg with rfl | hmem
      · intro heq; exact hni (heq ▸ hw)
      · exact ih htl (Finset.mem_insert_of_mem hw) g hmem

theorem evalAcyc_unchanged_of_not_mem {val : ℕ → Bool} {gs : List AcycGate} {w : ℕ}
    (h : ∀ g ∈ gs, g.id ≠ w) : evalAcyc val gs w = val w := by
  induction gs generalizing val with
  | nil => rfl
  | cons g rest ih =>
      simp only [evalAcyc]
      rw [ih (fun g' hg' => h g' (List.mem_cons_of_mem g hg'))]
      exact Function.update_of_ne (h g List.mem_cons_self).symm _ _

theorem evalAcyc_congr {val₁ val₂ : ℕ → Bool} {avail : Finset ℕ} {gs : List AcycGate}
    (hv : AcycValid avail gs) (heq : ∀ w ∈ avail, val₁ w = val₂ w) :
    ∀ w ∈ acycFinalAvail avail gs, evalAcyc val₁ gs w = evalAcyc val₂ gs w := by
  induction gs generalizing avail val₁ val₂ with
  | nil => exact heq
  | cons g rest ih =>
      rcases hv with ⟨_, hl, hr, htl⟩
      have hleft : evalAWire val₁ g.left = evalAWire val₂ g.left := by
        cases h : g.left with
        | const _ => rfl
        | wire lx => exact heq lx (hl lx h)
      have hright : evalAWire val₁ g.right = evalAWire val₂ g.right := by
        cases h : g.right with
        | const _ => rfl
        | wire rx => exact heq rx (hr rx h)
      simp only [evalAcyc, acycFinalAvail, hleft, hright]
      apply ih htl
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hmem
      · simp
      · by_cases hwg : w = g.id
        · subst hwg; simp
        · simp [Function.update_of_ne hwg, heq w hmem]

/-- Resolve an `AWire` through `env : ℕ → SymVal`. -/
def resolveAWire (env : ℕ → SymVal) : AWire → SymVal
  | .const b => .const b
  | .wire w => env w

/-- Simplify a unary Boolean function applied to a literal `.lit w neg`. -/
def symUnary (f : Bool → Bool) (w : ℕ) (neg : Bool) : SymVal :=
  let v0 := f (xor neg false)
  let v1 := f (xor neg true)
  if v0 == v1 then .const v0 else .lit w v0

theorem symUnary_eval (val : ℕ → Bool) (f : Bool → Bool) (w : ℕ) (neg : Bool) :
    (symUnary f w neg).eval val = f (xor neg (val w)) := by
  unfold symUnary
  cases hv0 : f (xor neg false) <;> cases hv1 : f (xor neg true) <;>
    cases neg <;> cases hvw : val w <;> simp_all [SymVal.eval]

theorem symUnary_lit_eq {f : Bool → Bool} {w u : ℕ} {neg uneg : Bool}
    (h : symUnary f w neg = .lit u uneg) : u = w := by
  unfold symUnary at h
  dsimp only at h
  split_ifs at h
  · injection h with hu _; exact hu.symm

/-- Result of simplifying a single `AcycGate` under `env`. -/
inductive SimpGateRes : Type where
  | elim (sv : SymVal) : SimpGateRes
  | keep (g' : AcycGate) : SimpGateRes

/-- Simplify one `AcycGate` under `env`, eliminating constant-input, same-wire, and non-essential gates. -/
def simplifyOneGate (env : ℕ → SymVal) (g : AcycGate) : SimpGateRes :=
  match resolveAWire env g.left, resolveAWire env g.right with
  | .const a, .const b => .elim (.const (g.op a b))
  | .const a, .lit w neg => .elim (symUnary (fun b => g.op a b) w neg)
  | .lit w neg, .const b => .elim (symUnary (fun a => g.op a b) w neg)
  | .lit w₁ neg₁, .lit w₂ neg₂ =>
      if w₁ = w₂ then
        .elim (symUnary (fun a => g.op a (xor neg₁ (xor neg₂ a))) w₁ neg₁)
      else
        let op' := g.op.flipInputs neg₁ neg₂
        if !isEssentialB2Op op' then
          if op' false false == op' false true && op' true false == op' true true then
            .elim (symUnary (fun a => op' a false) w₁ false)
          else
            .elim (symUnary (fun b => op' false b) w₂ false)
        else
          .keep ⟨g.id, op', .wire w₁, .wire w₂⟩

theorem simplifyOneGate_elim_eval (val : ℕ → Bool) (env : ℕ → SymVal) (g : AcycGate) (sv : SymVal)
    (h : simplifyOneGate env g = .elim sv) :
    sv.eval val = g.op ((resolveAWire env g.left).eval val) ((resolveAWire env g.right).eval val) := by
  unfold simplifyOneGate at h
  cases hl : resolveAWire env g.left with
  | const a =>
      cases hr : resolveAWire env g.right with
      | const b =>
          simp [hl, hr] at h; subst h; rfl
      | lit w neg =>
          simp [hl, hr] at h; subst h
          simpa [SymVal.eval] using symUnary_eval val (fun b => g.op a b) w neg
  | lit w₁ neg₁ =>
      cases hr : resolveAWire env g.right with
      | const b =>
          simp [hl, hr] at h; subst h
          simpa [SymVal.eval] using symUnary_eval val (fun a => g.op a b) w₁ neg₁
      | lit w₂ neg₂ =>
          simp only [hl, hr] at h
          split_ifs at h with hw hessen hdep
          · subst hw
            injection h with h; subst h
            rw [symUnary_eval]
            simp only [SymVal.eval]
            cases neg₁ <;> cases neg₂ <;> cases val w₁ <;> simp
          · injection h with h; subst h
            rw [symUnary_eval]
            simp only [SymVal.eval, Bool.false_xor]
            have h1 : g.op.flipInputs neg₁ neg₂ false false = g.op.flipInputs neg₁ neg₂ false true ∧
                      g.op.flipInputs neg₁ neg₂ true false = g.op.flipInputs neg₁ neg₂ true true := by
              simpa using hdep
            cases hv1 : val w₁ <;> cases hv2 : val w₂ <;>
              simp [B2Op.flipInputs] at h1 ⊢ <;>
              cases neg₁ <;> cases neg₂ <;> simp_all
          · injection h with h; subst h
            rw [symUnary_eval]
            simp only [SymVal.eval, Bool.false_xor]
            unfold isEssentialB2Op at hessen
            have h2 : g.op.flipInputs neg₁ neg₂ false false = g.op.flipInputs neg₁ neg₂ true false ∧
                      g.op.flipInputs neg₁ neg₂ false true = g.op.flipInputs neg₁ neg₂ true true := by
              cases h00 : g.op.flipInputs neg₁ neg₂ false false <;>
              cases h01 : g.op.flipInputs neg₁ neg₂ false true <;>
              cases h10 : g.op.flipInputs neg₁ neg₂ true false <;>
              cases h11 : g.op.flipInputs neg₁ neg₂ true true <;>
              simp_all
            cases hv1 : val w₁ <;> cases hv2 : val w₂ <;>
              simp [B2Op.flipInputs] at h2 ⊢ <;>
              cases neg₁ <;> cases neg₂ <;> simp_all

theorem simplifyOneGate_keep_spec (env : ℕ → SymVal) (g g' : AcycGate)
    (h : simplifyOneGate env g = .keep g') :
    g'.id = g.id ∧
    (∃ w₁ w₂ neg₁ neg₂,
      resolveAWire env g.left = .lit w₁ neg₁ ∧
      resolveAWire env g.right = .lit w₂ neg₂ ∧
      w₁ ≠ w₂ ∧
      g'.left = .wire w₁ ∧ g'.right = .wire w₂ ∧
      g'.op = g.op.flipInputs neg₁ neg₂ ∧
      isEssentialB2Op g'.op = true) := by
  unfold simplifyOneGate at h
  cases hl : resolveAWire env g.left with
  | const a =>
      cases hr : resolveAWire env g.right <;> simp [hl, hr] at h
  | lit w₁ neg₁ =>
      cases hr : resolveAWire env g.right with
      | const b => simp [hl, hr] at h
      | lit w₂ neg₂ =>
          simp only [hl, hr] at h
          split_ifs at h with hw hessen hdep
          · injection h with h; subst h
            refine ⟨rfl, w₁, w₂, neg₁, neg₂, rfl, rfl, hw, rfl, rfl, rfl, ?_⟩
            cases hE : isEssentialB2Op (g.op.flipInputs neg₁ neg₂) <;> simp_all

/-- Forward simplification pass over `gs : List AcycGate`, returning `(keptGates, finalEnv)`. -/
def simplifyAcyc (env : ℕ → SymVal) : List AcycGate → List AcycGate × (ℕ → SymVal)
  | [] => ([], env)
  | g :: rest =>
      match simplifyOneGate env g with
      | .elim sv => simplifyAcyc (Function.update env g.id sv) rest
      | .keep g' =>
          let res := simplifyAcyc (Function.update env g.id (.lit g.id false)) rest
          (g' :: res.1, res.2)

theorem simplifyAcyc_length_le (env : ℕ → SymVal) (gs : List AcycGate) :
    (simplifyAcyc env gs).1.length ≤ gs.length := by
  induction gs generalizing env with
  | nil => simp [simplifyAcyc]
  | cons g rest ih =>
      simp only [simplifyAcyc]
      cases h : simplifyOneGate env g with
      | elim sv =>
          have := ih (Function.update env g.id sv)
          simp only [List.length_cons]
          omega
      | keep g' =>
          simp only [List.length_cons]
          have := ih (Function.update env g.id (.lit g.id false))
          omega

theorem simplifyAcyc_env_unchanged (env : ℕ → SymVal) (gs : List AcycGate) {w : ℕ}
    (h : ∀ g ∈ gs, g.id ≠ w) : (simplifyAcyc env gs).2 w = env w := by
  induction gs generalizing env with
  | nil => rfl
  | cons g rest ih =>
      simp only [simplifyAcyc]
      have hg : g.id ≠ w := h g List.mem_cons_self
      have hrest : ∀ g' ∈ rest, g'.id ≠ w := fun g' hg' => h g' (List.mem_cons_of_mem g hg')
      cases simplifyOneGate env g with
      | elim sv =>
          rw [ih _ hrest, Function.update_of_ne hg.symm]
      | keep g' =>
          rw [ih _ hrest, Function.update_of_ne hg.symm]

/-- Validity of `env` relative to source wire set `src` and current `avail`:
every wire in `avail` maps either to `.const _` or to `.lit w _` with `w ∈ src`. -/
def EnvMapsTo (avail src : Finset ℕ) (env : ℕ → SymVal) : Prop :=
  ∀ w ∈ avail, ∀ u neg, env w = .lit u neg → u ∈ src

theorem simplifyOneGate_elim_mapsTo {avail src : Finset ℕ} {env : ℕ → SymVal} {g : AcycGate}
    {sv : SymVal}
    (hgl : ∀ w, g.left = .wire w → w ∈ avail)
    (hgr : ∀ w, g.right = .wire w → w ∈ avail)
    (henv : EnvMapsTo avail src env)
    (hstep : simplifyOneGate env g = .elim sv) :
    ∀ u neg, sv = .lit u neg → u ∈ src := by
  intro u neg hwu
  have hres : ∀ aw, (∀ w, aw = .wire w → w ∈ avail) → ∀ x nx, resolveAWire env aw = .lit x nx → x ∈ src := by
    intro aw haw x nx hrx
    cases haw' : aw with
    | const _ => simp [haw', resolveAWire] at hrx
    | wire lx => simp [haw', resolveAWire] at hrx; exact henv lx (haw lx haw') x nx hrx
  unfold simplifyOneGate at hstep
  cases hl : resolveAWire env g.left with
  | const a =>
      cases hr : resolveAWire env g.right with
      | const b => simp [hl, hr] at hstep; subst hstep; simp at hwu
      | lit x nx =>
          simp [hl, hr] at hstep; subst hstep
          rw [symUnary_lit_eq hwu]; exact hres g.right hgr x nx hr
  | lit x₁ nx₁ =>
      cases hr : resolveAWire env g.right with
      | const b =>
          simp [hl, hr] at hstep; subst hstep
          rw [symUnary_lit_eq hwu]; exact hres g.left hgl x₁ nx₁ hl
      | lit x₂ nx₂ =>
          simp only [hl, hr] at hstep
          split_ifs at hstep with hxx hessen hdep
          · injection hstep with hstep; subst hstep
            rw [symUnary_lit_eq hwu]; exact hres g.left hgl x₁ nx₁ hl
          · injection hstep with hstep; subst hstep
            rw [symUnary_lit_eq hwu]; exact hres g.left hgl x₁ nx₁ hl
          · injection hstep with hstep; subst hstep
            rw [symUnary_lit_eq hwu]; exact hres g.right hgr x₂ nx₂ hr

theorem simplifyAcyc_valid_and_env (avail src : Finset ℕ) (env : ℕ → SymVal) (gs : List AcycGate)
    (hv : AcycValid avail gs) (henv : EnvMapsTo avail src env)
    (hdisj : ∀ g ∈ gs, g.id ∉ src) :
    AcycValid src (simplifyAcyc env gs).1 ∧
    EnvMapsTo (acycFinalAvail avail gs) (acycFinalAvail src (simplifyAcyc env gs).1)
      (simplifyAcyc env gs).2 ∧
    (∀ w ∈ acycReadSet (simplifyAcyc env gs).1,
      w ∈ src ∨ ∃ g ∈ gs, g.id = w) := by
  induction gs generalizing avail src env with
  | nil =>
      refine ⟨trivial, henv, fun w hw => by simp [simplifyAcyc, acycReadSet] at hw⟩
  | cons g rest ih =>
      rcases hv with ⟨hg_ni, hgl, hgr, hrest⟩
      have hdisj_rest : ∀ g' ∈ rest, g'.id ∉ src :=
        fun g' hg' => hdisj g' (List.mem_cons_of_mem g hg')
      have hgid_not_src : g.id ∉ src := hdisj g List.mem_cons_self
      have hgid_not_rest : ∀ g' ∈ rest, g'.id ≠ g.id :=
        fun g' hg' => acycValid_not_mem_rest_id hrest (Finset.mem_insert_self g.id avail) g' hg'
      simp only [simplifyAcyc, acycFinalAvail]
      cases hstep : simplifyOneGate env g with
      | elim sv =>
          have hMaps : EnvMapsTo (insert g.id avail) src (Function.update env g.id sv) := by
            intro w hw u neg hwu
            rcases Finset.mem_insert.mp hw with rfl | hmem
            · simp only [Function.update_self] at hwu
              exact simplifyOneGate_elim_mapsTo hgl hgr henv hstep u neg hwu
            · have hne : w ≠ g.id := fun h => hg_ni (h ▸ hmem)
              rw [Function.update_of_ne hne] at hwu
              exact henv w hmem u neg hwu
          obtain ⟨h1, h2, h3⟩ := ih (insert g.id avail) src (Function.update env g.id sv)
            hrest hMaps hdisj_rest
          refine ⟨h1, h2, fun w hw => ?_⟩
          rcases h3 w hw with hs | ⟨g', hg', rfl⟩
          · exact Or.inl hs
          · exact Or.inr ⟨g', List.mem_cons_of_mem g hg', rfl⟩
      | keep g' =>
          obtain ⟨hid, w₁, w₂, neg₁, neg₂, hrl, hrr, _, hgl', hgr', _, _⟩ :=
            simplifyOneGate_keep_spec env g g' hstep
          have hw₁_src : w₁ ∈ src := by
            cases h : g.left with
            | const _ => simp [h, resolveAWire] at hrl
            | wire lx => simp [h, resolveAWire] at hrl; exact henv lx (hgl lx h) w₁ neg₁ hrl
          have hw₂_src : w₂ ∈ src := by
            cases h : g.right with
            | const _ => simp [h, resolveAWire] at hrr
            | wire rx => simp [h, resolveAWire] at hrr; exact henv rx (hgr rx h) w₂ neg₂ hrr
          have hMaps : EnvMapsTo (insert g.id avail) (insert g.id src)
              (Function.update env g.id (.lit g.id false)) := by
            intro w hw u neg hwu
            rcases Finset.mem_insert.mp hw with rfl | hmem
            · simp only [Function.update_self] at hwu
              injection hwu with hu _; subst hu
              exact Finset.mem_insert_self _ _
            · have hne : w ≠ g.id := fun h => hg_ni (h ▸ hmem)
              rw [Function.update_of_ne hne] at hwu
              exact Finset.mem_insert_of_mem (henv w hmem u neg hwu)
          have hdisj_rest' : ∀ g'' ∈ rest, g''.id ∉ insert g.id src := by
            intro g'' hg'' hmem
            rcases Finset.mem_insert.mp hmem with heq | hsrc
            · exact hgid_not_rest g'' hg'' heq
            · exact hdisj_rest g'' hg'' hsrc
          obtain ⟨h1, h2, h3⟩ := ih (insert g.id avail) (insert g.id src)
            (Function.update env g.id (.lit g.id false)) hrest hMaps hdisj_rest'
          refine ⟨?_, ?_, ?_⟩
          · refine ⟨hid.symm ▸ hgid_not_src, ?_, ?_, ?_⟩
            · intro w hw; rw [hgl'] at hw; injection hw with hw; exact hw ▸ hw₁_src
            · intro w hw; rw [hgr'] at hw; injection hw with hw; exact hw ▸ hw₂_src
            · simpa [hid] using h1
          · simpa [acycFinalAvail, hid] using h2
          · intro w hw
            simp only [acycReadSet, hgl', hgr', awireSet, Finset.mem_union,
              Finset.mem_singleton] at hw
            rcases hw with (rfl | rfl) | hrestw
            · exact Or.inl hw₁_src
            · exact Or.inl hw₂_src
            · rcases h3 w hrestw with hmem | ⟨g'', hg'', rfl⟩
              · rcases Finset.mem_insert.mp hmem with rfl | hsrc
                · exact Or.inr ⟨g, List.mem_cons_self, rfl⟩
                · exact Or.inl hsrc
              · exact Or.inr ⟨g'', List.mem_cons_of_mem g hg'', rfl⟩

/-- Semantic soundness of `simplifyAcyc`: evaluating `gs` on `valOrig` matches evaluating
`(simplifyAcyc env gs).1` on `valNew` via the final `env' = (simplifyAcyc env gs).2`! -/
theorem simplifyAcyc_sound (avail src : Finset ℕ) (env : ℕ → SymVal) (gs : List AcycGate)
    (valOrig valNew : ℕ → Bool)
    (hv : AcycValid avail gs) (henv : EnvMapsTo avail src env)
    (hdisj : ∀ g ∈ gs, g.id ∉ src)
    (hagree : ∀ w ∈ avail, valOrig w = (env w).eval valNew) :
    ∀ w ∈ acycFinalAvail avail gs,
      evalAcyc valOrig gs w = ((simplifyAcyc env gs).2 w).eval (evalAcyc valNew (simplifyAcyc env gs).1) := by
  induction gs generalizing avail src env valOrig valNew with
  | nil =>
      intro w hw
      simpa [simplifyAcyc, evalAcyc, acycFinalAvail] using hagree w hw
  | cons g rest ih =>
      rcases hv with ⟨hg_ni, hgl, hgr, hrest⟩
      have hdisj_rest : ∀ g' ∈ rest, g'.id ∉ src :=
        fun g' hg' => hdisj g' (List.mem_cons_of_mem g hg')
      have hgid_not_src : g.id ∉ src := hdisj g List.mem_cons_self
      have hgid_not_rest : ∀ g' ∈ rest, g'.id ≠ g.id :=
        fun g' hg' => acycValid_not_mem_rest_id hrest (Finset.mem_insert_self g.id avail) g' hg'
      have hl_eq : evalAWire valOrig g.left = (resolveAWire env g.left).eval valNew := by
        cases h : g.left with
        | const _ => rfl
        | wire lx => exact hagree lx (hgl lx h)
      have hr_eq : evalAWire valOrig g.right = (resolveAWire env g.right).eval valNew := by
        cases h : g.right with
        | const _ => rfl
        | wire rx => exact hagree rx (hgr rx h)
      simp only [simplifyAcyc, evalAcyc, acycFinalAvail]
      cases hstep : simplifyOneGate env g with
      | elim sv =>
          have hMaps : EnvMapsTo (insert g.id avail) src (Function.update env g.id sv) := by
            intro w hw u neg hwu
            rcases Finset.mem_insert.mp hw with rfl | hmem
            · simp only [Function.update_self] at hwu
              exact simplifyOneGate_elim_mapsTo hgl hgr henv hstep u neg hwu
            · have hne : w ≠ g.id := fun h => hg_ni (h ▸ hmem)
              rw [Function.update_of_ne hne] at hwu
              exact henv w hmem u neg hwu
          have hagree' : ∀ w ∈ insert g.id avail,
              Function.update valOrig g.id (g.op (evalAWire valOrig g.left) (evalAWire valOrig g.right)) w =
              (Function.update env g.id sv w).eval valNew := by
            intro w hw
            rcases Finset.mem_insert.mp hw with rfl | hmem
            · simp only [Function.update_self, hl_eq, hr_eq]
              exact (simplifyOneGate_elim_eval valNew env g sv hstep).symm
            · have hne : w ≠ g.id := fun h => hg_ni (h ▸ hmem)
              simp only [Function.update_of_ne hne]
              exact hagree w hmem
          exact ih (insert g.id avail) src (Function.update env g.id sv)
            (Function.update valOrig g.id _) valNew hrest hMaps hdisj_rest hagree'
      | keep g' =>
          obtain ⟨hid, w₁, w₂, neg₁, neg₂, hrl, hrr, _, hgl', hgr', hop', _⟩ :=
            simplifyOneGate_keep_spec env g g' hstep
          have hMaps : EnvMapsTo (insert g.id avail) (insert g.id src)
              (Function.update env g.id (.lit g.id false)) := by
            intro w hw u neg hwu
            rcases Finset.mem_insert.mp hw with rfl | hmem
            · simp only [Function.update_self] at hwu
              injection hwu with hu _; subst hu; exact Finset.mem_insert_self _ _
            · have hne : w ≠ g.id := fun h => hg_ni (h ▸ hmem)
              rw [Function.update_of_ne hne] at hwu
              exact Finset.mem_insert_of_mem (henv w hmem u neg hwu)
          have hdisj_rest' : ∀ g'' ∈ rest, g''.id ∉ insert g.id src := by
            intro g'' hg'' hmem
            rcases Finset.mem_insert.mp hmem with heq | hsrc
            · exact hgid_not_rest g'' hg'' heq
            · exact hdisj_rest g'' hg'' hsrc
          let valNew' := Function.update valNew g'.id
            (g'.op (evalAWire valNew g'.left) (evalAWire valNew g'.right))
          have hgv : g'.op (evalAWire valNew g'.left) (evalAWire valNew g'.right) =
              g.op (evalAWire valOrig g.left) (evalAWire valOrig g.right) := by
            rw [hl_eq, hr_eq, hrl, hrr, hgl', hgr', hop']
            rfl
          have hagree' : ∀ w ∈ insert g.id avail,
              Function.update valOrig g.id (g.op (evalAWire valOrig g.left) (evalAWire valOrig g.right)) w =
              (Function.update env g.id (.lit g.id false) w).eval valNew' := by
            intro w hw
            rcases Finset.mem_insert.mp hw with rfl | hmem
            · simp only [Function.update_self, SymVal.eval, Bool.false_xor, valNew', hid]
              exact hgv.symm
            · have hne : w ≠ g.id := fun h => hg_ni (h ▸ hmem)
              rw [Function.update_of_ne hne, Function.update_of_ne hne, hagree w hmem]
              cases hew : env w with
              | const b => rfl
              | lit u neg =>
                  have hu_src : u ∈ src := henv w hmem u neg hew
                  have hu_ne : u ≠ g'.id := fun heq => hgid_not_src (hid ▸ heq ▸ hu_src)
                  simp [SymVal.eval, valNew', Function.update_of_ne hu_ne]
          exact ih (insert g.id avail) (insert g.id src)
            (Function.update env g.id (.lit g.id false))
            (Function.update valOrig g.id _) valNew' hrest hMaps hdisj_rest' hagree'

/-- Active raw constant sources: wire IDs mapped to `.const _` by `env` that appear in `acycReadSet gs`. -/
def activeConstSources (env : ℕ → SymVal) (gs : List AcycGate) : Finset ℕ :=
  (acycReadSet gs).filter (fun w => (env w).isConst)

theorem awireSet_card_le_one (w : AWire) : (awireSet w).card ≤ 1 := by
  cases w <;> simp [awireSet]

/-- **Constant-Wire Collision Lemma (`simplifyAcyc_collision`):**
If `gs` is topologically valid with no dead non-output gates (`AcycNoDead outId gs`), no future
gate ID is pre-marked constant (`hfresh`), and `simplifyAcyc env gs` does NOT collapse `outId`
to a constant, then the number of deleted gates is AT LEAST `(activeConstSources env gs).card`!
In particular, `2` active constant sources delete `≥ 2` gates (`+ G = ≥ 3` in Case 5 `k = 1` & `DK-1`),
and `3` active constant sources delete `≥ 3` gates (`+ G = ≥ 4` in Case 5 `k = 2`)! -/
theorem simplifyAcyc_collision (avail : Finset ℕ) (outId : Option ℕ)
    (env : ℕ → SymVal) (gs : List AcycGate)
    (hv : AcycValid avail gs) (hnd : AcycNoDead outId gs)
    (hfresh : ∀ g' ∈ gs, (env g'.id).isConst = false)
    (hnotc : ∀ o, outId = some o → ((simplifyAcyc env gs).2 o).isConst = false) :
    (activeConstSources env gs).card + (simplifyAcyc env gs).1.length ≤ gs.length := by
  induction gs generalizing avail env with
  | nil =>
      simp [activeConstSources, acycReadSet, simplifyAcyc]
  | cons g rest ih =>
      rcases hv with ⟨hg_ni, hgl, hgr, hrest⟩
      rcases hnd with ⟨hg_live, hnd_rest⟩
      have hgid_not_rest : ∀ g' ∈ rest, g'.id ≠ g.id :=
        fun g' hg' => acycValid_not_mem_rest_id hrest (Finset.mem_insert_self g.id avail) g' hg'
      have hg_fresh : (env g.id).isConst = false := hfresh g List.mem_cons_self
      have hfresh_rest : ∀ sv, ∀ g' ∈ rest, (Function.update env g.id sv g'.id).isConst = false := by
        intro sv g' hg'
        rw [Function.update_of_ne (hgid_not_rest g' hg')]
        exact hfresh g' (List.mem_cons_of_mem g hg')
      simp only [simplifyAcyc] at hnotc ⊢
      cases hstep : simplifyOneGate env g with
      | elim sv =>
          simp only [hstep] at hnotc
          have hih := ih (insert g.id avail) (Function.update env g.id sv)
            hrest hnd_rest (hfresh_rest sv) hnotc
          cases hsv : sv with
          | const b =>
              have hne_out : outId ≠ some g.id := by
                intro ho
                have hfc := hnotc g.id ho
                rw [simplifyAcyc_env_unchanged _ rest hgid_not_rest, Function.update_self, hsv] at hfc
                simp [SymVal.isConst] at hfc
              have hg_in_rest : g.id ∈ acycReadSet rest := hg_live.resolve_left hne_out
              have hg_in_act : g.id ∈ activeConstSources (Function.update env g.id (.const b)) rest := by
                exact Finset.mem_filter.mpr ⟨hg_in_rest, by simp [SymVal.isConst]⟩
              have hsub : activeConstSources env (g :: rest) ⊆
                  (awireSet g.left ∪ awireSet g.right) ∪
                  (activeConstSources (Function.update env g.id (.const b)) rest).erase g.id := by
                intro w hw
                simp only [activeConstSources, acycReadSet, Finset.mem_filter, Finset.mem_union] at hw
                rcases hw with ⟨(hwl | hwr) | hwrest, hwc⟩
                · exact Finset.mem_union_left _ (Finset.mem_union_left _ hwl)
                · exact Finset.mem_union_left _ (Finset.mem_union_right _ hwr)
                · have hwg : w ≠ g.id := by intro heq; subst heq; simp [hg_fresh] at hwc
                  refine Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hwg, ?_⟩)
                  simp [activeConstSources, hwrest, Function.update_of_ne hwg, hwc]
              have hcard_le := Finset.card_le_card hsub
              have hu1 := Finset.card_union_le (awireSet g.left ∪ awireSet g.right)
                ((activeConstSources (Function.update env g.id (.const b)) rest).erase g.id)
              have hu2 := Finset.card_union_le (awireSet g.left) (awireSet g.right)
              have hl1 := awireSet_card_le_one g.left
              have hr1 := awireSet_card_le_one g.right
              have herase : ((activeConstSources (Function.update env g.id (.const b)) rest).erase g.id).card + 1 =
                  (activeConstSources (Function.update env g.id (.const b)) rest).card :=
                Finset.card_erase_add_one hg_in_act
              simp only [List.length_cons, hsv] at hih ⊢
              omega
          | lit u neg =>
              -- Since sv is a lit, at most ONE of g.left, g.right was a constant wire!
              have hnot_both : ¬ ((∀ a, g.left = .wire a → (env a).isConst = true) ∧
                  (∀ b, g.right = .wire b → (env b).isConst = true) ∧
                  (∃ a, g.left = .wire a) ∧ (∃ b, g.right = .wire b)) := by
                rintro ⟨hlc, hrc, ⟨a, ha⟩, ⟨b, hb⟩⟩
                have ha' : ∃ ca, env a = .const ca := by
                  cases h : env a <;> simp_all [SymVal.isConst]
                have hb' : ∃ cb, env b = .const cb := by
                  cases h : env b <;> simp_all [SymVal.isConst]
                rcases ha' with ⟨ca, hca⟩; rcases hb' with ⟨cb, hcb⟩
                simp [simplifyOneGate, ha, hb, resolveAWire, hca, hcb] at hstep
                rw [hsv] at hstep; cases hstep
              have hpair_le : ((awireSet g.left ∪ awireSet g.right).filter (fun w => (env w).isConst)).card ≤ 1 := by
                cases hgl' : g.left with
                | const _ =>
                    calc ((awireSet (.const _) ∪ awireSet g.right).filter (fun w => (env w).isConst)).card
                        ≤ (awireSet g.right).card := by
                          simpa [awireSet] using Finset.card_filter_le (awireSet g.right) _
                      _ ≤ 1 := awireSet_card_le_one g.right
                | wire a =>
                    cases hgr' : g.right with
                    | const _ =>
                        calc ((awireSet (.wire a) ∪ awireSet (.const _)).filter (fun w => (env w).isConst)).card
                            ≤ (awireSet (.wire a)).card := by
                              simpa [awireSet] using Finset.card_filter_le (awireSet (.wire a)) _
                          _ ≤ 1 := awireSet_card_le_one (.wire a)
                    | wire b =>
                        by_cases ha : (env a).isConst = true
                        · have hb : (env b).isConst = false := by
                            cases hcb : (env b).isConst
                            · rfl
                            · exfalso; apply hnot_both
                              refine ⟨fun x hx => by rw [hgl'] at hx; injection hx with hx; exact hx ▸ ha,
                                fun y hy => by rw [hgr'] at hy; injection hy with hy; exact hy ▸ hcb,
                                ⟨a, hgl'⟩, ⟨b, hgr'⟩⟩
                          have hsub1 : (awireSet (.wire a) ∪ awireSet (.wire b)).filter (fun w => (env w).isConst) ⊆ {a} := by
                            intro w hw
                            simp only [awireSet, Finset.mem_filter, Finset.mem_union, Finset.mem_singleton] at hw ⊢
                            rcases hw with ⟨rfl | rfl, hwc⟩
                            · rfl
                            · simp [hb] at hwc
                          exact (Finset.card_le_card hsub1).trans (by simp)
                        · have ha_f : (env a).isConst = false := Bool.eq_false_iff.mpr ha
                          have hsub1 : (awireSet (.wire a) ∪ awireSet (.wire b)).filter (fun w => (env w).isConst) ⊆ {b} := by
                            intro w hw
                            simp only [awireSet, Finset.mem_filter, Finset.mem_union, Finset.mem_singleton] at hw ⊢
                            rcases hw with ⟨rfl | rfl, hwc⟩
                            · simp [ha_f] at hwc
                            · rfl
                          exact (Finset.card_le_card hsub1).trans (by simp)
              have hsub : activeConstSources env (g :: rest) ⊆
                  ((awireSet g.left ∪ awireSet g.right).filter (fun w => (env w).isConst)) ∪
                  activeConstSources (Function.update env g.id (.lit u neg)) rest := by
                intro w hw
                simp only [activeConstSources, acycReadSet, Finset.mem_filter, Finset.mem_union] at hw
                rcases hw with ⟨(hwl | hwr) | hwrest, hwc⟩
                · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hwl, hwc⟩)
                · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hwr, hwc⟩)
                · have hwg : w ≠ g.id := by intro heq; subst heq; simp [hg_fresh] at hwc
                  exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwrest, by simp [Function.update_of_ne hwg, hwc]⟩)
              have hcard_le := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
              simp only [List.length_cons, hsv] at hih ⊢
              omega
      | keep g' =>
          simp only [hstep] at hnotc
          obtain ⟨_, w₁, w₂, neg₁, neg₂, hrl, hrr, _, _, _, _, _⟩ :=
            simplifyOneGate_keep_spec env g g' hstep
          have hih := ih (insert g.id avail) (Function.update env g.id (.lit g.id false))
            hrest hnd_rest (hfresh_rest (.lit g.id false)) hnotc
          have hsub : activeConstSources env (g :: rest) ⊆
              activeConstSources (Function.update env g.id (.lit g.id false)) rest := by
            intro w hw
            simp only [activeConstSources, acycReadSet, Finset.mem_filter, Finset.mem_union] at hw ⊢
            rcases hw with ⟨(hwl | hwr) | hwrest, hwc⟩
            · exfalso
              cases h : g.left with
              | const _ => simp [h, awireSet] at hwl
              | wire lx =>
                  simp [h, awireSet] at hwl; subst hwl
                  simp [h, resolveAWire] at hrl; rw [hrl] at hwc; simp [SymVal.isConst] at hwc
            · exfalso
              cases h : g.right with
              | const _ => simp [h, awireSet] at hwr
              | wire rx =>
                  simp [h, awireSet] at hwr; subst hwr
                  simp [h, resolveAWire] at hrr; rw [hrr] at hwc; simp [SymVal.isConst] at hwc
            · have hwg : w ≠ g.id := by intro heq; subst heq; simp [hg_fresh] at hwc
              exact ⟨hwrest, by simp [Function.update_of_ne hwg, hwc]⟩
          have hcard_le := Finset.card_le_card hsub
          simp only [List.length_cons] at hih ⊢
          omega

/-! ## Section 2: Undirected Fair Semi-Circuits (`FairState n`), Affine Solver, & Subspace Extraction -/

/-! ### 2.1 Polarized Disjoint Pairing Promises `P` & Weight-`≤ 3` Invertible Affine Systems -/

/-- A polarized pairing entry `((p, a), (r, b))` enforcing `(u p + a) * (u r + b) = 0`. -/
structure PairEntry : Type where
  p : ℕ
  a : ZMod 2
  r : ℕ
  b : ZMod 2
deriving DecidableEq

/-- All parameter IDs appearing in a list of pair entries. -/
def pairedSet : List PairEntry → Finset ℕ
  | [] => ∅
  | pr :: rest => insert pr.p (insert pr.r (pairedSet rest))

/-- Disjointness and membership validity of a pairing list inside `params`. -/
def PairsValid (params : Finset ℕ) : List PairEntry → Prop
  | [] => True
  | pr :: rest =>
      pr.p ∈ params ∧ pr.r ∈ params ∧ pr.p ≠ pr.r ∧
      pr.p ∉ pairedSet rest ∧ pr.r ∉ pairedSet rest ∧
      PairsValid params rest

/-- Zero set `Z(P) = { u | ∀ (p,a,r,b) ∈ P, (u p + a) * (u r + b) = 0 }`. -/
def inPairZeroSet (ps : List PairEntry) (u : ℕ → ZMod 2) : Prop :=
  ∀ pr ∈ ps, (u pr.p + pr.a) * (u pr.r + pr.b) = 0

/-- First coordinates `pr.p` of all pairs in `ps` (used for `(m - q)`-dim subspace extraction). -/
def pairFirstSet : List PairEntry → Finset ℕ
  | [] => ∅
  | pr :: rest => insert pr.p (pairFirstSet rest)

theorem pairFirstSet_subset_pairedSet (ps : List PairEntry) :
    pairFirstSet ps ⊆ pairedSet ps := by
  induction ps with
  | nil => exact Finset.Subset.refl _
  | cons pr rest ih =>
      intro w hw
      simp only [pairFirstSet, pairedSet, Finset.mem_insert] at hw ⊢
      rcases hw with rfl | hmem
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (ih hmem))

theorem pairedSet_subset_params {params : Finset ℕ} {ps : List PairEntry}
    (hp : PairsValid params ps) : pairedSet ps ⊆ params := by
  induction ps with
  | nil => exact Finset.empty_subset _
  | cons pr rest ih =>
      rcases hp with ⟨hp1, hr1, _, _, _, hrest⟩
      intro w hw
      simp only [pairedSet, Finset.mem_insert] at hw
      rcases hw with rfl | rfl | hmem
      · exact hp1
      · exact hr1
      · exact ih hrest hmem

theorem pairFirstSet_card {params : Finset ℕ} {ps : List PairEntry}
    (hp : PairsValid params ps) : (pairFirstSet ps).card = ps.length := by
  induction ps with
  | nil => rfl
  | cons pr rest ih =>
      rcases hp with ⟨_, _, _, hpni, _, hrest⟩
      have hni : pr.p ∉ pairFirstSet rest := fun h => hpni (pairFirstSet_subset_pairedSet rest h)
      simp [pairFirstSet, Finset.card_insert_of_notMem hni, ih hrest]

theorem pairs_length_le_params {params : Finset ℕ} {ps : List PairEntry}
    (hp : PairsValid params ps) : ps.length ≤ params.card := by
  rw [← pairFirstSet_card hp]
  exact Finset.card_le_card ((pairFirstSet_subset_pairedSet ps).trans (pairedSet_subset_params hp))

theorem pairedSet_card {params : Finset ℕ} {ps : List PairEntry}
    (hp : PairsValid params ps) : (pairedSet ps).card = 2 * ps.length := by
  induction ps with
  | nil => rfl
  | cons pr rest ih =>
      rcases hp with ⟨_, _, hne, hpni, hrni, hrest⟩
      have h1 : pr.p ∉ insert pr.r (pairedSet rest) := by
        simp [hne, hpni]
      simp [pairedSet, Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem hrni,
        ih hrest]
      omega

theorem pairsValid_mono {p₁ p₂ : Finset ℕ} {ps : List PairEntry}
    (hsub : p₁ ⊆ p₂) (hp : PairsValid p₁ ps) : PairsValid p₂ ps := by
  induction ps with
  | nil => trivial
  | cons pr rest ih =>
      rcases hp with ⟨hp1, hr1, hne, h1, h2, hrest⟩
      exact ⟨hsub hp1, hsub hr1, hne, h1, h2, ih hrest⟩

theorem pairsValid_erase {params : Finset ℕ} {ps : List PairEntry} {u : ℕ}
    (hp : PairsValid params ps) (hni : u ∉ pairedSet ps) :
    PairsValid (params.erase u) ps := by
  induction ps with
  | nil => trivial
  | cons pr rest ih =>
      rcases hp with ⟨hp1, hr1, hne, h1, h2, hrest⟩
      simp only [pairedSet, Finset.mem_insert, not_or] at hni
      rcases hni with ⟨hup, hur, hurest⟩
      exact ⟨Finset.mem_erase.mpr ⟨Ne.symm hup, hp1⟩,
        Finset.mem_erase.mpr ⟨Ne.symm hur, hr1⟩, hne, h1, h2, ih hrest hurest⟩

/-- An `𝔽_2`-affine equation `∑_{w ∈ vars} w = rhs` of weight `≤ 3`. -/
structure AffEq : Type where
  vars : Finset ℕ
  rhs : ZMod 2
deriving DecidableEq

def evalAffEq (e : AffEq) (val : ℕ → ZMod 2) : ZMod 2 :=
  ∑ w ∈ e.vars, val w

/-- Fairness & weight-`≤ 3` validity of an affine equation system `eqs` over `(params, auxs)`. -/
structure EqsValid (params auxs : Finset ℕ) (eqs : List AffEq) : Prop where
  hlen : eqs.length = auxs.card
  hsub : ∀ e ∈ eqs, e.vars ⊆ params ∪ auxs
  hwt  : ∀ e ∈ eqs, e.vars.card ≤ 3
  hFair : ∀ val : ℕ → ZMod 2,
    (∀ w ∈ params, val w = 0) →
    (∀ e ∈ eqs, evalAffEq e val = 0) →
    ∀ w ∈ auxs, val w = 0

/-- Homogeneous `ZMod 2`-linear operator `A : (auxs → ZMod 2) →ₗ (Fin eqs.length → ZMod 2)`. -/
def affMatLin (auxs : Finset ℕ) (eqs : List AffEq) :
    (auxs → ZMod 2) →ₗ[ZMod 2] (Fin eqs.length → ZMod 2) where
  toFun v i := ∑ w : auxs, if w.val ∈ (eqs[i]).vars then v w else 0
  map_add' v₁ v₂ := by
    funext i
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs <;> simp
  map_smul' c v := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs <;> simp

theorem affMatLin_bijective {params auxs : Finset ℕ} {eqs : List AffEq}
    (hdisj : Disjoint params auxs) (heq : EqsValid params auxs eqs) :
    Function.Bijective (affMatLin auxs eqs) := by
  have hinj : Function.Injective (affMatLin auxs eqs) := by
    intro v₁ v₂ h12
    have hdiff : affMatLin auxs eqs (v₁ - v₂) = 0 := by
      rw [map_sub, h12, sub_self]
    let val : ℕ → ZMod 2 := fun w => if hw : w ∈ auxs then (v₁ - v₂) ⟨w, hw⟩ else 0
    have hpar : ∀ w ∈ params, val w = 0 := by
      intro w hw
      have hni : w ∉ auxs := Finset.disjoint_left.mp hdisj hw
      simp [val, hni]
    have heqs0 : ∀ e ∈ eqs, evalAffEq e val = 0 := by
      intro e he
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp he
      have hi := congrFun hdiff i
      simp only [affMatLin, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hi
      unfold evalAffEq
      have h1 : (∑ w ∈ (eqs.get i).vars, val w) =
          ∑ w ∈ (eqs.get i).vars ∩ auxs, val w := by
        symm
        refine Finset.sum_subset Finset.inter_subset_left fun w hw hni => ?_
        have hw_na : w ∉ auxs := fun ha => hni (Finset.mem_inter.mpr ⟨hw, ha⟩)
        simp [val, hw_na]
      rw [h1]
      have h2 : (∑ w ∈ (eqs.get i).vars ∩ auxs, val w) =
          ∑ w : auxs, if w.val ∈ (eqs.get i).vars then (v₁ - v₂) w else 0 := by
        have hfeq : auxs.filter (fun w => w ∈ (eqs.get i).vars) = (eqs.get i).vars ∩ auxs := by
          ext w; simp [and_comm]
        rw [← hfeq, Finset.sum_filter]
        rw [Finset.sum_subtype auxs (fun _ => Iff.rfl)
          (fun w => if w ∈ (eqs.get i).vars then val w else 0)]
        refine Finset.sum_congr rfl fun w _ => ?_
        simp [val, w.property]
      rw [h2]
      have h3 : (∑ w : auxs, if w.val ∈ (eqs.get i).vars then (v₁ - v₂) w else 0) =
          ∑ w : auxs, if w.val ∈ (eqs[i]).vars then (v₁ - v₂) w else 0 := rfl
      rw [h3]; exact hi
    have hzero := heq.hFair val hpar heqs0
    funext ⟨w, hw⟩
    have hzw := hzero w hw
    simp only [val, hw, dite_true, Pi.sub_apply] at hzw
    exact sub_eq_zero.mp hzw
  have hcard : Fintype.card (auxs → ZMod 2) = Fintype.card (Fin eqs.length → ZMod 2) := by
    simp [heq.hlen]
  exact (Fintype.bijective_iff_injective_and_card (affMatLin auxs eqs)).mpr ⟨hinj, hcard⟩

/-- Exact unique auxiliary-variable solver given parameter assignment `u : ℕ → ZMod 2`. -/
noncomputable def solAuxVal {params auxs : Finset ℕ} {eqs : List AffEq}
    (hdisj : Disjoint params auxs) (heq : EqsValid params auxs eqs)
    (u : ℕ → ZMod 2) : ℕ → ZMod 2 :=
  let E := LinearEquiv.ofBijective (affMatLin auxs eqs) (affMatLin_bijective hdisj heq)
  let rhs : Fin eqs.length → ZMod 2 := fun i =>
    (eqs[i]).rhs + ∑ w ∈ (eqs[i]).vars ∩ params, u w
  fun w => if hw : w ∈ auxs then E.symm rhs ⟨w, hw⟩ else u w

theorem solAuxVal_param {params auxs : Finset ℕ} {eqs : List AffEq}
    (hdisj : Disjoint params auxs) (heq : EqsValid params auxs eqs)
    (u : ℕ → ZMod 2) {w : ℕ} (hw : w ∈ params) :
    solAuxVal hdisj heq u w = u w := by
  have hni : w ∉ auxs := Finset.disjoint_left.mp hdisj hw
  simp [solAuxVal, hni]

theorem solAuxVal_eq {params auxs : Finset ℕ} {eqs : List AffEq}
    (hdisj : Disjoint params auxs) (heq : EqsValid params auxs eqs)
    (u : ℕ → ZMod 2) :
    ∀ e ∈ eqs, evalAffEq e (solAuxVal hdisj heq u) = e.rhs := by
  intro e he
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp he
  let E := LinearEquiv.ofBijective (affMatLin auxs eqs) (affMatLin_bijective hdisj heq)
  let rhs : Fin eqs.length → ZMod 2 := fun j =>
    (eqs[j]).rhs + ∑ w ∈ (eqs[j]).vars ∩ params, u w
  have hE := congrFun (E.apply_symm_apply rhs) i
  have hsub := heq.hsub (eqs.get i) (List.get_mem eqs i)
  have hpart : (eqs.get i).vars = ((eqs.get i).vars ∩ params) ∪ ((eqs.get i).vars ∩ auxs) := by
    ext w
    simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · intro hw
      rcases Finset.mem_union.mp (hsub hw) with hp | ha
      · exact Or.inl ⟨hw, hp⟩
      · exact Or.inr ⟨hw, ha⟩
    · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
  have hdisj_i : Disjoint ((eqs.get i).vars ∩ params) ((eqs.get i).vars ∩ auxs) :=
    Finset.disjoint_left.mpr fun w h1 h2 =>
      Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
  unfold evalAffEq
  rw [hpart, Finset.sum_union hdisj_i]
  have hp_sum : (∑ w ∈ (eqs.get i).vars ∩ params, solAuxVal hdisj heq u w) =
      ∑ w ∈ (eqs.get i).vars ∩ params, u w :=
    Finset.sum_congr rfl fun w hw => solAuxVal_param hdisj heq u (Finset.mem_inter.mp hw).2
  have ha_sum : (∑ w ∈ (eqs.get i).vars ∩ auxs, solAuxVal hdisj heq u w) = rhs i := by
    have hconv : (∑ w ∈ (eqs.get i).vars ∩ auxs, solAuxVal hdisj heq u w) =
        ∑ w : auxs, if w.val ∈ (eqs[i]).vars then E.symm rhs w else 0 := by
      have hfeq : auxs.filter (fun w => w ∈ (eqs.get i).vars) = (eqs.get i).vars ∩ auxs := by
        ext w; simp [and_comm]
      rw [← hfeq, Finset.sum_filter]
      rw [Finset.sum_subtype auxs (fun _ => Iff.rfl)
        (fun w => if w ∈ (eqs.get i).vars then solAuxVal hdisj heq u w else 0)]
      refine Finset.sum_congr rfl fun w _ => ?_
      change (if w.val ∈ (eqs[i]).vars then solAuxVal hdisj heq u w.val else 0) = _
      unfold solAuxVal
      simp [w.property, E, rhs]
    rw [hconv]
    exact hE
  rw [hp_sum, ha_sum]
  dsimp only [rhs]
  have hget : eqs.get i = eqs[i] := rfl
  rw [hget]
  have htwice : (∑ w ∈ (eqs[i]).vars ∩ params, u w) + (∑ w ∈ (eqs[i]).vars ∩ params, u w) = 0 :=
    z2_add_self _
  calc (∑ w ∈ (eqs[i]).vars ∩ params, u w) + ((eqs[i]).rhs + ∑ w ∈ (eqs[i]).vars ∩ params, u w)
      = (eqs[i]).rhs + ((∑ w ∈ (eqs[i]).vars ∩ params, u w) + ∑ w ∈ (eqs[i]).vars ∩ params, u w) := by
          abel
    _ = (eqs[i]).rhs := by rw [htwice, add_zero]

theorem solAuxVal_unique {params auxs : Finset ℕ} {eqs : List AffEq}
    (hdisj : Disjoint params auxs) (heq : EqsValid params auxs eqs)
    (u val : ℕ → ZMod 2)
    (hpar : ∀ w ∈ params, val w = u w)
    (heqs : ∀ e ∈ eqs, evalAffEq e val = e.rhs) :
    ∀ w ∈ params ∪ auxs, val w = solAuxVal hdisj heq u w := by
  let diff : ℕ → ZMod 2 := fun w => val w + solAuxVal hdisj heq u w
  have hd_par : ∀ w ∈ params, diff w = 0 := by
    intro w hw; simp [diff, hpar w hw, solAuxVal_param hdisj heq u hw, z2_add_self]
  have hd_eqs : ∀ e ∈ eqs, evalAffEq e diff = 0 := by
    intro e he
    have h1 : evalAffEq e diff = evalAffEq e val + evalAffEq e (solAuxVal hdisj heq u) := by
      simp [evalAffEq, diff, Finset.sum_add_distrib]
    rw [h1, heqs e he, solAuxVal_eq hdisj heq u e he, z2_add_self]
  have hd_aux := heq.hFair diff hd_par hd_eqs
  intro w hw
  rcases Finset.mem_union.mp hw with hp | ha
  · rw [hpar w hp, solAuxVal_param hdisj heq u hp]
  · have h0 := hd_aux w ha
    simp only [diff] at h0
    have := congrArg (· + solAuxVal hdisj heq u w) h0
    simpa [add_assoc, z2_add_self] using this

theorem solAuxVal_congr {params auxs : Finset ℕ} {eqs : List AffEq}
    (hdisj : Disjoint params auxs) (heq : EqsValid params auxs eqs)
    {u₁ u₂ : ℕ → ZMod 2} (hu : ∀ w ∈ params, u₁ w = u₂ w) :
    ∀ w ∈ params ∪ auxs, solAuxVal hdisj heq u₁ w = solAuxVal hdisj heq u₂ w :=
  solAuxVal_unique hdisj heq u₂ (solAuxVal hdisj heq u₁)
    (fun w hw => by rw [solAuxVal_param hdisj heq u₁ hw, hu w hw])
    (solAuxVal_eq hdisj heq u₁)

/-- Constant term `solConst w` and linear coefficient `solCoeff w p` of the unique affine
solution for wire `w ∈ params ∪ auxs` in terms of `params`. -/
noncomputable def solConst {params auxs : Finset ℕ} {eqs : List AffEq}
    (hdisj : Disjoint params auxs) (heq : EqsValid params auxs eqs) (w : ℕ) : ZMod 2 :=
  solAuxVal hdisj heq (fun _ => 0) w

noncomputable def solCoeff {params auxs : Finset ℕ} {eqs : List AffEq}
    (hdisj : Disjoint params auxs) (heq : EqsValid params auxs eqs) (w p : ℕ) : ZMod 2 :=
  solAuxVal hdisj heq (fun x => if x = p then 1 else 0) w + solConst hdisj heq w

theorem solConst_param {params auxs : Finset ℕ} {eqs : List AffEq}
    (hdisj : Disjoint params auxs) (heq : EqsValid params auxs eqs) {w : ℕ} (hw : w ∈ params) :
    solConst hdisj heq w = 0 :=
  solAuxVal_param hdisj heq (fun _ => 0) hw

theorem solCoeff_param {params auxs : Finset ℕ} {eqs : List AffEq}
    (hdisj : Disjoint params auxs) (heq : EqsValid params auxs eqs) {w : ℕ} (hw : w ∈ params)
    (p : ℕ) :
    solCoeff hdisj heq w p = if w = p then 1 else 0 := by
  simp [solCoeff, solAuxVal_param hdisj heq _ hw, solConst_param hdisj heq hw]

theorem solAuxVal_affine {params auxs : Finset ℕ} {eqs : List AffEq}
    (hdisj : Disjoint params auxs) (heq : EqsValid params auxs eqs) (u : ℕ → ZMod 2) :
    ∀ w ∈ params ∪ auxs,
      solAuxVal hdisj heq u w =
        solConst hdisj heq w + ∑ p ∈ params, u p * solCoeff hdisj heq w p := by
  let val : ℕ → ZMod 2 := fun w =>
    solConst hdisj heq w + ∑ p ∈ params, u p * solCoeff hdisj heq w p
  have hpar : ∀ w ∈ params, val w = u w := by
    intro w hw
    simp only [val, solConst_param hdisj heq hw, zero_add]
    have hsum : (∑ p ∈ params, u p * solCoeff hdisj heq w p) =
        ∑ p ∈ params, if p = w then u p else 0 := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [solCoeff_param hdisj heq hw p]
      by_cases hpw : p = w
      · subst hpw; simp
      · have hwp : w ≠ p := Ne.symm hpw; simp [hpw, hwp]
    rw [hsum, Finset.sum_ite_eq' params w u]
    simp [hw]
  have heqs : ∀ e ∈ eqs, evalAffEq e val = e.rhs := by
    intro e he
    simp only [evalAffEq, val, Finset.sum_add_distrib]
    have h0 : (∑ w ∈ e.vars, solConst hdisj heq w) = e.rhs :=
      solAuxVal_eq hdisj heq (fun _ => 0) e he
    have hlin : (∑ w ∈ e.vars, ∑ p ∈ params, u p * solCoeff hdisj heq w p) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun p _ => ?_
      rw [← Finset.mul_sum]
      have hp0 : (∑ w ∈ e.vars, solCoeff hdisj heq w p) = 0 := by
        have hsp : (∑ w ∈ e.vars, solCoeff hdisj heq w p) =
            evalAffEq e (solAuxVal hdisj heq (fun x => if x = p then 1 else 0)) +
              (∑ w ∈ e.vars, solConst hdisj heq w) := by
          simp [evalAffEq, solCoeff, Finset.sum_add_distrib]
        rw [hsp, solAuxVal_eq hdisj heq (fun x => if x = p then 1 else 0) e he, h0, z2_add_self]
      rw [hp0, mul_zero]
    rw [h0, hlin, add_zero]
  intro w hw
  exact (solAuxVal_unique hdisj heq u val hpar heqs w hw).symm

theorem solAuxVal_hom {params auxs : Finset ℕ} {eqs : List AffEq}
    (hdisj : Disjoint params auxs) (heq : EqsValid params auxs eqs) (val : ℕ → ZMod 2)
    (heqs0 : ∀ e ∈ eqs, evalAffEq e val = 0) :
    ∀ w ∈ params ∪ auxs, val w = ∑ p ∈ params, val p * solCoeff hdisj heq w p := by
  let val' : ℕ → ZMod 2 := fun w => val w + solConst hdisj heq w
  have hpar' : ∀ w ∈ params, val' w = val w := by
    intro w hw; simp [val', solConst_param hdisj heq hw]
  have heqs' : ∀ e ∈ eqs, evalAffEq e val' = e.rhs := by
    intro e he
    have hsp : evalAffEq e val' = evalAffEq e val + evalAffEq e (solAuxVal hdisj heq (fun _ => 0)) := by
      simp [evalAffEq, val', solConst, Finset.sum_add_distrib]
    rw [hsp, heqs0 e he, zero_add, solAuxVal_eq hdisj heq (fun _ => 0) e he]
  have huniq := solAuxVal_unique hdisj heq val val' hpar' heqs'
  intro w hw
  have h1 := huniq w hw
  rw [solAuxVal_affine hdisj heq val w hw] at h1
  simp only [val'] at h1
  have := congrArg (· + solConst hdisj heq w) h1
  have h2 : val w + (solConst hdisj heq w + solConst hdisj heq w) =
      (∑ p ∈ params, val p * solCoeff hdisj heq w p) +
        (solConst hdisj heq w + solConst hdisj heq w) := by
    calc val w + (solConst hdisj heq w + solConst hdisj heq w)
        = (val w + solConst hdisj heq w) + solConst hdisj heq w := by abel
      _ = (solConst hdisj heq w + ∑ p ∈ params, val p * solCoeff hdisj heq w p) +
            solConst hdisj heq w := this
      _ = (∑ p ∈ params, val p * solCoeff hdisj heq w p) +
            (solConst hdisj heq w + solConst hdisj heq w) := by abel
  simpa [z2_add_self] using h2

/-- Every equation in a fair system contains at least one auxiliary variable! -/
theorem eqsValid_exists_aux_in_eq {params auxs : Finset ℕ} {eqs : List AffEq}
    (hdisj : Disjoint params auxs) (heq : EqsValid params auxs eqs)
    {e : AffEq} (he : e ∈ eqs) :
    ∃ v ∈ auxs, v ∈ e.vars := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp he
  have hsurj := (affMatLin_bijective hdisj heq).2
  obtain ⟨v, hv⟩ := hsurj (Pi.single i 1)
  have hi := congrFun hv i
  simp only [affMatLin, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_eq_same] at hi
  by_contra hnone
  push Not at hnone
  have h0 : (∑ w : auxs, if w.val ∈ (eqs[i]).vars then v w else 0) = 0 := by
    refine Finset.sum_eq_zero fun w _ => ?_
    have hni : w.val ∉ (eqs[i]).vars := hnone w.val w.property
    exact ite_eq_right_iff.mpr fun h => absurd h hni
  rw [h0] at hi
  exact zero_ne_one hi

/-- Every auxiliary variable in a fair system appears in at least one equation! -/
theorem eqsValid_exists_eq_of_aux {params auxs : Finset ℕ} {eqs : List AffEq}
    (hdisj : Disjoint params auxs) (heq : EqsValid params auxs eqs)
    {v : ℕ} (hv : v ∈ auxs) :
    ∃ e ∈ eqs, v ∈ e.vars := by
  by_contra hnone
  push Not at hnone
  let val : ℕ → ZMod 2 := fun w => if w = v then 1 else 0
  have hpar : ∀ w ∈ params, val w = 0 := by
    intro w hw
    have hne : w ≠ v := fun h => Finset.disjoint_left.mp hdisj hw (h ▸ hv)
    simp [val, hne]
  have he0 : ∀ e ∈ eqs, evalAffEq e val = 0 := by
    intro e he
    refine Finset.sum_eq_zero fun w hw => ?_
    have hne : w ≠ v := fun h => hnone e he (h ▸ hw)
    simp [val, hne]
  have h0 := heq.hFair val hpar he0 v hv
  simp [val] at h0

/-- If `u ∈ params` appears in ONLY ONE equation `e ∈ eqs`, then there exists `q ∈ auxs`
with `solCoeff q u = 1` (enabling `D4` via `AR(u ↔ q)`!). -/
theorem eqsValid_exists_ar_partner_of_unique_eq {params auxs : Finset ℕ} {eqs : List AffEq}
    (hdisj : Disjoint params auxs) (heq : EqsValid params auxs eqs)
    {u : ℕ} (hu : u ∈ params) {e₀ : AffEq} (he₀ : e₀ ∈ eqs) (hu_in : u ∈ e₀.vars)
    (_huniq_eq : ∀ e ∈ eqs, u ∈ e.vars → e = e₀) :
    ∃ q ∈ auxs, solCoeff hdisj heq q u = 1 := by
  by_contra hnone
  push Not at hnone
  have h0_aux : ∀ q ∈ auxs, solCoeff hdisj heq q u = 0 := by
    intro q hq
    rcases z2_eq_zero_or_one (solCoeff hdisj heq q u) with h0 | h1
    · exact h0
    · exact absurd h1 (hnone q hq)
  let dvec : ℕ → ZMod 2 := fun w => solCoeff hdisj heq w u
  have he_dvec : evalAffEq e₀ dvec = 0 := by
    have hsp : evalAffEq e₀ dvec =
        evalAffEq e₀ (solAuxVal hdisj heq (fun x => if x = u then 1 else 0)) +
          evalAffEq e₀ (solAuxVal hdisj heq (fun _ => 0)) := by
      simp [evalAffEq, dvec, solCoeff, solConst, Finset.sum_add_distrib]
    rw [hsp, solAuxVal_eq hdisj heq _ e₀ he₀, solAuxVal_eq hdisj heq _ e₀ he₀, z2_add_self]
  have he_one : evalAffEq e₀ dvec = 1 := by
    have hsum : (∑ w ∈ e₀.vars, dvec w) = ∑ w ∈ e₀.vars, if w = u then 1 else 0 := by
      refine Finset.sum_congr rfl fun w hw => ?_
      rcases Finset.mem_union.mp (heq.hsub e₀ he₀ hw) with hp | ha
      · exact solCoeff_param hdisj heq hp u
      · have hne : w ≠ u := fun h => Finset.disjoint_left.mp hdisj hu (h ▸ ha)
        simp [dvec, h0_aux w ha, hne]
    unfold evalAffEq
    rw [hsum, Finset.sum_ite_eq' e₀.vars u (fun _ => (1 : ZMod 2))]
    simp [hu_in]
  rw [he_one] at he_dvec
  exact one_ne_zero he_dvec

/-! ### 2.2 Undirected Fair Semi-Circuit State (`FairState n`), Initial Embedding, & Simple-Output Contradiction -/

/-- Undirected fair semi-circuit state `(params, auxs, pairs, eqs, acyc, out, Φ)` computing a
Boolean function `f : (Fin n → Bool) → Bool` on `Z(pairs)`. -/
structure FairState (n : ℕ) : Type where
  params   : Finset ℕ
  auxs     : Finset ℕ
  pairs    : List PairEntry
  eqs      : List AffEq
  acyc     : List AcycGate
  outWire  : AWire
  outNeg   : Bool
  phiConst : Fin n → ZMod 2
  phiCol   : ℕ → (Fin n → ZMod 2)
  hDisjPA  : Disjoint params auxs
  hPairs   : PairsValid params pairs
  hEqs     : EqsValid params auxs eqs
  hAcyc    : AcycValid (params ∪ auxs) acyc
  hOut     : ∀ w, outWire = .wire w → w ∈ acycFinalAvail (params ∪ auxs) acyc
  hPhiInj  : ∀ u : ℕ → ZMod 2, (∑ w ∈ params, u w • phiCol w) = 0 → ∀ w ∈ params, u w = 0

namespace FairState

/-- Affine embedding `Φ(u) = phiConst + ∑_{w ∈ params} u w • phiCol w ∈ 𝔽_2^n`. -/
def phiMap {n : ℕ} (S : FairState n) (u : ℕ → ZMod 2) : Fin n → ZMod 2 :=
  S.phiConst + ∑ w ∈ S.params, u w • S.phiCol w

/-- Evaluate the fair semi-circuit on parameter assignment `u : ℕ → ZMod 2`. -/
noncomputable def eval {n : ℕ} (S : FairState n) (u : ℕ → ZMod 2) : Bool :=
  let initBool : ℕ → Bool := fun w => z2ToBool (solAuxVal S.hDisjPA S.hEqs u w)
  xor S.outNeg (evalAWire (evalAcyc initBool S.acyc) S.outWire)

/-- `S` computes `f` on `Z(S.pairs)` via `Φ`. -/
def Computes {n : ℕ} (S : FairState n) (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ u : ℕ → ZMod 2, inPairZeroSet S.pairs u → S.eval u = f (z2VecToBool (S.phiMap u))

/-- Total circuit size `s = |eqs| + |acyc|`. -/
def size {n : ℕ} (S : FairState n) : ℕ := S.eqs.length + S.acyc.length

/-- Active dimension `a = m - q = |params| - |pairs|`. -/
def activeDim {n : ℕ} (S : FairState n) : ℕ := S.params.card - S.pairs.length

/-- Whether wire `w` is referenced anywhere in `eqs`, `acyc`, or `outWire`. -/
def wireUsed {n : ℕ} (S : FairState n) (w : ℕ) : Prop :=
  (∃ e ∈ S.eqs, w ∈ e.vars) ∨ w ∈ acycReadSet S.acyc ∨ S.outWire = .wire w

open Classical in
/-- Finset of used unpaired parameters (`I = S.unpairedUsed.card`). -/
noncomputable def unpairedUsed {n : ℕ} (S : FairState n) : Finset ℕ :=
  S.params.filter (fun w => w ∉ pairedSet S.pairs ∧ S.wireUsed w)

/-- Count `I` of used unpaired parameters. -/
noncomputable def I {n : ℕ} (S : FairState n) : ℕ := S.unpairedUsed.card

/-- Demenkov–Kulikov `3n - 4d` potential: `Φ_DK = s + I`. -/
noncomputable def potDK {n : ℕ} (S : FairState n) : ℕ := S.size + S.I

/-- Tightened optimal `4n - 8d` potential: `W = s + 2q + 4I` (`Γ = 8`). -/
noncomputable def pot4n8d {n : ℕ} (S : FairState n) : ℕ :=
  S.size + 2 * S.pairs.length + 4 * S.I

theorem I_le_params_card {n : ℕ} (S : FairState n) : S.I ≤ S.params.card := by
  classical
  unfold I unpairedUsed
  exact Finset.card_filter_le _ _

theorem mem_unpairedUsed_iff {n : ℕ} (S : FairState n) {w : ℕ} :
    w ∈ S.unpairedUsed ↔ w ∈ S.params ∧ w ∉ pairedSet S.pairs ∧ S.wireUsed w := by
  classical
  unfold unpairedUsed
  simp

/-- Free parameter set `S.params \ pairFirstSet S.pairs` of exact cardinality `S.activeDim`. -/
def freeSet {n : ℕ} (S : FairState n) : Finset ℕ := S.params \ pairFirstSet S.pairs

/-- Simple output: `outWire` is constant, in `params ∪ auxs`, or an acyclic gate whose both inputs
lie in `params ∪ auxs`. -/
def IsSimpleOutput {n : ℕ} (S : FairState n) : Prop :=
  (∃ b : Bool, S.outWire = .const b) ∨
  (∃ w ∈ S.params ∪ S.auxs, S.outWire = .wire w) ∨
  (∃ g ∈ S.acyc, S.outWire = .wire g.id ∧
    (∀ w, g.left = .wire w → w ∈ S.params ∪ S.auxs) ∧
    (∀ w, g.right = .wire w → w ∈ S.params ∪ S.auxs))

/-- Extract an exact `(S.activeDim)`-dimensional affine parametrization `v ↦ S.phiMap (uOf v)`
lying entirely inside `Z(S.pairs)`. -/
noncomputable def pairFixedVal : List PairEntry → ℕ → ZMod 2
  | [], _ => 0
  | pr :: rest, w => if w = pr.p then pr.a else pairFixedVal rest w

theorem mem_pairedSet_of_mem {ps : List PairEntry} {pr : PairEntry} (h : pr ∈ ps) :
    pr.p ∈ pairedSet ps := by
  induction ps with
  | nil => cases h
  | cons a b ih =>
      rcases List.mem_cons.mp h with rfl | hb
      · simp [pairedSet]
      · simp [pairedSet, ih hb]

theorem pairFixedVal_eq {params : Finset ℕ} {ps : List PairEntry} (hp : PairsValid params ps) :
    ∀ pr ∈ ps, pairFixedVal ps pr.p = pr.a := by
  induction ps with
  | nil => intro pr hpr; cases hpr
  | cons hd tl ih =>
      rcases hp with ⟨_, _, _, hpni, _, htl⟩
      intro pr hpr
      rcases List.mem_cons.mp hpr with rfl | hmem
      · simp [pairFixedVal]
      · have hne : pr.p ≠ hd.p := fun heq => hpni (heq ▸ mem_pairedSet_of_mem hmem)
        simp [pairFixedVal, hne, ih htl pr hmem]

/-- Exact `(S.activeDim)`-dim subspace parametrization inside `Z(S.pairs)`. -/
noncomputable def freeSubspaceMap {n : ℕ} (S : FairState n) :
    (S.freeSet → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) where
  toFun v := ∑ w : S.freeSet, v w • S.phiCol w.val
  map_add' v₁ v₂ := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum]

theorem freeSubspaceMap_injective {n : ℕ} (S : FairState n) :
    Function.Injective S.freeSubspaceMap := by
  intro v₁ v₂ h12
  have hsub : S.freeSubspaceMap (v₁ - v₂) = 0 := by rw [map_sub, h12, sub_self]
  let u : ℕ → ZMod 2 := fun w => if h : w ∈ S.freeSet then (v₁ - v₂) ⟨w, h⟩ else 0
  have hsum : (∑ w ∈ S.params, u w • S.phiCol w) = 0 := by
    have h1 : (∑ w ∈ S.params, u w • S.phiCol w) = ∑ w ∈ S.freeSet, u w • S.phiCol w := by
      symm
      refine Finset.sum_subset Finset.sdiff_subset fun w _ hni => ?_
      simp [u, hni]
    rw [h1]
    have h2 : (∑ w ∈ S.freeSet, u w • S.phiCol w) = S.freeSubspaceMap (v₁ - v₂) := by
      rw [Finset.sum_subtype S.freeSet (fun _ => Iff.rfl) (fun w => u w • S.phiCol w)]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp [u, w.property]
    rw [h2, hsub]
  have hzero := S.hPhiInj u hsum
  funext ⟨w, hw⟩
  have hzw := hzero w (Finset.sdiff_subset hw)
  simp only [u, hw, dite_true, Pi.sub_apply] at hzw
  exact sub_eq_zero.mp hzw

/-- Construct the full assignment `uOf S v : ℕ → ZMod 2` in `Z(S.pairs)` from free coordinates `v`. -/
noncomputable def uOfFree {n : ℕ} (S : FairState n)
    (v : S.freeSet → ZMod 2) : ℕ → ZMod 2 :=
  fun w => if hw : w ∈ S.freeSet then v ⟨w, hw⟩ else pairFixedVal S.pairs w

theorem mem_pairFirstSet_of_mem {ps : List PairEntry} {pr : PairEntry} (h : pr ∈ ps) :
    pr.p ∈ pairFirstSet ps := by
  induction ps with
  | nil => cases h
  | cons a b ih =>
      rcases List.mem_cons.mp h with rfl | hb
      · simp [pairFirstSet]
      · simp [pairFirstSet, ih hb]

theorem uOfFree_inPairZeroSet {n : ℕ} (S : FairState n)
    (v : S.freeSet → ZMod 2) :
    inPairZeroSet S.pairs (S.uOfFree v) := by
  intro pr hpr
  have hmem : pr.p ∈ pairFirstSet S.pairs := mem_pairFirstSet_of_mem hpr
  have hni : pr.p ∉ S.freeSet := fun h => (Finset.mem_sdiff.mp h).2 hmem
  have hval : S.uOfFree v pr.p = pr.a := by
    simp [uOfFree, hni, pairFixedVal_eq S.hPairs pr hpr]
  rw [hval, z2_add_self, zero_mul]

theorem phiMap_uOfFree {n : ℕ} (S : FairState n)
    (v : S.freeSet → ZMod 2) :
    S.phiMap (S.uOfFree v) =
      (S.phiConst + ∑ w ∈ pairFirstSet S.pairs, pairFixedVal S.pairs w • S.phiCol w) +
      S.freeSubspaceMap v := by
  unfold phiMap
  have hsub : pairFirstSet S.pairs ⊆ S.params :=
    (pairFirstSet_subset_pairedSet S.pairs).trans (pairedSet_subset_params S.hPairs)
  have hpart : S.params = pairFirstSet S.pairs ∪ S.freeSet :=
    (Finset.union_sdiff_of_subset hsub).symm
  have hdisj : Disjoint (pairFirstSet S.pairs) S.freeSet := Finset.disjoint_sdiff
  rw [hpart, Finset.sum_union hdisj, ← add_assoc]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun w hw => ?_
    have hni : w ∉ S.freeSet := fun h => (Finset.mem_sdiff.mp h).2 hw
    simp [uOfFree, hni]
  · rw [Finset.sum_subtype S.freeSet (fun _ => Iff.rfl)
      (fun w => S.uOfFree v w • S.phiCol w)]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp [uOfFree, w.property]

theorem freeSet_card {n : ℕ} (S : FairState n) :
    S.freeSet.card = S.activeDim := by
  have hsub : pairFirstSet S.pairs ⊆ S.params :=
    (pairFirstSet_subset_pairedSet S.pairs).trans (pairedSet_subset_params S.hPairs)
  rw [freeSet, Finset.card_sdiff_of_subset hsub, pairFirstSet_card S.hPairs]
  rfl

/-- Affine linear functional of wire `w ∈ S.params ∪ S.auxs` restricted to free coordinates `v`. -/
noncomputable def wireFreeLin {n : ℕ} (S : FairState n) (w : ℕ) :
    (S.freeSet → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun v := ∑ p : S.freeSet, v p * solCoeff S.hDisjPA S.hEqs w p.val
  map_add' v₁ v₂ := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

noncomputable def wireFreeConst {n : ℕ} (S : FairState n) (w : ℕ) : ZMod 2 :=
  solConst S.hDisjPA S.hEqs w +
    ∑ p ∈ pairFirstSet S.pairs, pairFixedVal S.pairs p * solCoeff S.hDisjPA S.hEqs w p

theorem solAuxVal_uOfFree {n : ℕ} (S : FairState n)
    (v : S.freeSet → ZMod 2) {w : ℕ} (hw : w ∈ S.params ∪ S.auxs) :
    solAuxVal S.hDisjPA S.hEqs (S.uOfFree v) w = S.wireFreeConst w + S.wireFreeLin w v := by
  rw [solAuxVal_affine S.hDisjPA S.hEqs (S.uOfFree v) w hw]
  unfold wireFreeConst wireFreeLin
  have hsub : pairFirstSet S.pairs ⊆ S.params :=
    (pairFirstSet_subset_pairedSet S.pairs).trans (pairedSet_subset_params S.hPairs)
  have hpart : pairFirstSet S.pairs ∪ S.freeSet = S.params :=
    Finset.union_sdiff_of_subset hsub
  have hdisj : Disjoint (pairFirstSet S.pairs) S.freeSet := Finset.disjoint_sdiff
  have hsplit : (∑ p ∈ S.params, S.uOfFree v p * solCoeff S.hDisjPA S.hEqs w p) =
      (∑ p ∈ pairFirstSet S.pairs, S.uOfFree v p * solCoeff S.hDisjPA S.hEqs w p) +
      (∑ p ∈ S.freeSet, S.uOfFree v p * solCoeff S.hDisjPA S.hEqs w p) := by
    rw [← Finset.sum_union hdisj, hpart]
  rw [hsplit, ← add_assoc]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun p hp => ?_
    have hni : p ∉ S.freeSet := fun h => (Finset.mem_sdiff.mp h).2 hp
    simp [uOfFree, hni]
  · simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_subtype S.freeSet (fun _ => Iff.rfl)
      (fun p => S.uOfFree v p * solCoeff S.hDisjPA S.hEqs w p)]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [uOfFree, p.property]

/-- Helper: if `f` is constant on `x₀ + S.freeSubspaceMap '' (v₀ + K)` for a submodule `K` of
`finrank ≥ d`, then `f` cannot be a `d`-dimensional affine disperser. -/
theorem contradiction_of_const_on_freeCoset {n d : ℕ} {f : (Fin n → Bool) → Bool}
    (hf : IsAffineDisperser f d) (S : FairState n) (hcomp : S.Computes f)
    (v₀ : S.freeSet → ZMod 2)
    (K : Submodule (ZMod 2) (S.freeSet → ZMod 2))
    (hK : d ≤ Module.finrank (ZMod 2) K)
    (c : Bool) (hconst : ∀ k ∈ K, S.eval (S.uOfFree (v₀ + k)) = c) : False := by
  let x₀ : Fin n → ZMod 2 :=
    (S.phiConst + ∑ w ∈ pairFirstSet S.pairs, pairFixedVal S.pairs w • S.phiCol w) +
      S.freeSubspaceMap v₀
  let W : Submodule (ZMod 2) (Fin n → ZMod 2) := K.map S.freeSubspaceMap
  have hW : d ≤ Module.finrank (ZMod 2) W := by
    let eK : K ≃ₗ[ZMod 2] W :=
      LinearEquiv.ofInjective (S.freeSubspaceMap.comp K.subtype)
        (S.freeSubspaceMap_injective.comp Subtype.val_injective) |>.trans
        (LinearEquiv.ofEq _ _ (by
          ext y
          simp [W, LinearMap.mem_range, Submodule.mem_map]))
    have heq : Module.finrank (ZMod 2) K = Module.finrank (ZMod 2) W := eK.finrank_eq
    omega
  obtain ⟨x, y, hx, hy, hne⟩ := hf x₀ W hW
  have hval : ∀ z : Fin n → Bool, inAff x₀ W z → f z = c := by
    intro z hz
    unfold inAff at hz
    rcases Submodule.mem_map.mp hz with ⟨k, hkK, hk_eq⟩
    have hz_eq : boolVecToZ2 z = S.phiMap (S.uOfFree (v₀ + k)) := by
      rw [phiMap_uOfFree, map_add, ← add_assoc]
      have h1 : boolVecToZ2 z - x₀ = S.freeSubspaceMap k := hk_eq.symm
      have h2 := congrArg (· + x₀) h1
      simpa [x₀, add_comm, add_left_comm, add_assoc] using h2
    have hfz : f z = S.eval (S.uOfFree (v₀ + k)) := by
      have := hcomp (S.uOfFree (v₀ + k)) (S.uOfFree_inPairZeroSet (v₀ + k))
      rw [← hz_eq, z2VecToBool_boolVecToZ2] at this
      exact this.symm
    rw [hfz, hconst k hkK]
  exact hne ((hval x hx).trans (hval y hy).symm)

theorem finrank_ker_ge_pred {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ℓ : (ι → ZMod 2) →ₗ[ZMod 2] ZMod 2) :
    Fintype.card ι - 1 ≤ Module.finrank (ZMod 2) (LinearMap.ker ℓ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hrk := LinearMap.finrank_range_add_finrank_ker ℓ
  have hdom : Module.finrank (ZMod 2) (ι → ZMod 2) = Fintype.card ι :=
    Module.finrank_fintype_fun_eq_card (ZMod 2)
  have hrng : Module.finrank (ZMod 2) (LinearMap.range ℓ) ≤ 1 := by
    calc Module.finrank (ZMod 2) (LinearMap.range ℓ)
        ≤ Module.finrank (ZMod 2) (ZMod 2) := Submodule.finrank_le _
      _ = 1 := Module.finrank_self (ZMod 2)
  omega

/-- **Constant-Output Contradiction (`d ≤ S.activeDim`):**
Used when the Constant-Wire Collision Lemma collapses `outWire` to `.const b` at `a' = a - 1 ≥ d`! -/
theorem const_output_contradiction {n d : ℕ} {f : (Fin n → Bool) → Bool}
    (hf : IsAffineDisperser f d) (S : FairState n) (hcomp : S.Computes f)
    {b : Bool} (hb : S.outWire = .const b) (hd : d ≤ S.activeDim) : False := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have htop : d ≤ Module.finrank (ZMod 2)
      (⊤ : Submodule (ZMod 2) (S.freeSet → ZMod 2)) := by
    rw [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_coe, freeSet_card]
    exact hd
  exact contradiction_of_const_on_freeCoset hf S hcomp 0 ⊤ htop (xor S.outNeg b) fun k _ => by
    simp [eval, hb, evalAWire]

/-- **Simple-Output Contradiction (`d < S.activeDim`):**
Whenever `S.IsSimpleOutput` holds and `d < S.activeDim`, `S` is constant on a `d`-dimensional
affine subspace inside `Z(S.pairs)`, contradicting `IsAffineDisperser f d`! -/
theorem simple_output_contradiction {n d : ℕ} {f : (Fin n → Bool) → Bool}
    (hf : IsAffineDisperser f d) (S : FairState n) (hcomp : S.Computes f)
    (hsimp : S.IsSimpleOutput) (hd : d < S.activeDim) : False := by
  rcases hsimp with ⟨b, hb⟩ | ⟨w, hw, hwo⟩ | ⟨g, hg, hgo, hgl, hgr⟩
  · exact const_output_contradiction hf S hcomp hb (Nat.le_of_lt hd)
  · let ℓ := S.wireFreeLin w
    have hK : d ≤ Module.finrank (ZMod 2) (LinearMap.ker ℓ) := by
      have h1 := finrank_ker_ge_pred ℓ
      rw [Fintype.card_coe, freeSet_card] at h1
      omega
    have hnot : ∀ g' ∈ S.acyc, g'.id ≠ w := acycValid_not_mem_rest_id S.hAcyc hw
    exact contradiction_of_const_on_freeCoset hf S hcomp 0 (LinearMap.ker ℓ) hK
      (xor S.outNeg (z2ToBool (S.wireFreeConst w))) fun k hk => by
        simp only [eval, hwo, evalAWire, zero_add]
        rw [evalAcyc_unchanged_of_not_mem hnot, solAuxVal_uOfFree S k hw]
        have hk0 : ℓ k = 0 := LinearMap.mem_ker.mp hk
        simp [ℓ, hk0]
  · have hAcycEval : ∀ v, evalAcyc (fun x => z2ToBool (solAuxVal S.hDisjPA S.hEqs (S.uOfFree v) x))
        S.acyc g.id =
        g.op (evalAWire (fun x => z2ToBool (solAuxVal S.hDisjPA S.hEqs (S.uOfFree v) x)) g.left)
             (evalAWire (fun x => z2ToBool (solAuxVal S.hDisjPA S.hEqs (S.uOfFree v) x)) g.right) := by
      intro v
      have hgen : ∀ (avail : Finset ℕ) (gs : List AcycGate) (val : ℕ → Bool),
          AcycValid avail gs → g ∈ gs →
          (∀ w, g.left = .wire w → w ∈ avail) →
          (∀ w, g.right = .wire w → w ∈ avail) →
          evalAcyc val gs g.id = g.op (evalAWire val g.left) (evalAWire val g.right) := by
        intro avail gs
        induction gs generalizing avail with
        | nil => intro _ _ hmem; cases hmem
        | cons hdG tl ih =>
            intro val hv hmem hgl' hgr'
            rcases hv with ⟨hd_ni, _, _, htl⟩
            rcases List.mem_cons.mp hmem with rfl | hmem_tl
            · simp only [evalAcyc]
              rw [evalAcyc_unchanged_of_not_mem
                (acycValid_not_mem_rest_id htl (Finset.mem_insert_self g.id avail))]
              simp
            · simp only [evalAcyc]
              have hgl'' : ∀ w, g.left = .wire w → w ∈ insert hdG.id avail :=
                fun w hw => Finset.mem_insert_of_mem (hgl' w hw)
              have hgr'' : ∀ w, g.right = .wire w → w ∈ insert hdG.id avail :=
                fun w hw => Finset.mem_insert_of_mem (hgr' w hw)
              rw [ih (insert hdG.id avail) _ htl hmem_tl hgl'' hgr'']
              congr 1
              · cases h : g.left with
                | const _ => rfl
                | wire lx =>
                    have hne : lx ≠ hdG.id := fun heq => hd_ni (heq ▸ hgl' lx h)
                    simp [evalAWire, Function.update_of_ne hne]
              · cases h : g.right with
                | const _ => rfl
                | wire rx =>
                    have hne : rx ≠ hdG.id := fun heq => hd_ni (heq ▸ hgr' rx h)
                    simp [evalAWire, Function.update_of_ne hne]
      exact hgen (S.params ∪ S.auxs) S.acyc _ S.hAcyc hg hgl hgr
    let c₁ : ZMod 2 := match g.left with | .const b => boolToZ2 b | .wire w => S.wireFreeConst w
    let ℓ₁ : (S.freeSet → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      match g.left with | .const _ => 0 | .wire w => S.wireFreeLin w
    let c₂ : ZMod 2 := match g.right with | .const b => boolToZ2 b | .wire w => S.wireFreeConst w
    let ℓ₂ : (S.freeSet → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      match g.right with | .const _ => 0 | .wire w => S.wireFreeLin w
    have hev₁ : ∀ v, evalAWire (fun x => z2ToBool (solAuxVal S.hDisjPA S.hEqs (S.uOfFree v) x))
        g.left = z2ToBool (c₁ + ℓ₁ v) := by
      intro v
      cases h : g.left with
      | const b => simp [c₁, ℓ₁, h, evalAWire]
      | wire w => simp [c₁, ℓ₁, h, evalAWire, solAuxVal_uOfFree S v (hgl w h)]
    have hev₂ : ∀ v, evalAWire (fun x => z2ToBool (solAuxVal S.hDisjPA S.hEqs (S.uOfFree v) x))
        g.right = z2ToBool (c₂ + ℓ₂ v) := by
      intro v
      cases h : g.right with
      | const b => simp [c₂, ℓ₂, h, evalAWire]
      | wire w => simp [c₂, ℓ₂, h, evalAWire, solAuxVal_uOfFree S v (hgr w h)]
    have hgeval : ∀ v, S.eval (S.uOfFree v) =
        xor S.outNeg (g.op (z2ToBool (c₁ + ℓ₁ v)) (z2ToBool (c₂ + ℓ₂ v))) := by
      intro v
      simp only [eval, hgo, evalAWire]
      rw [hAcycEval v, hev₁ v, hev₂ v]
    have hker_ge : ∀ ℓ : (S.freeSet → ZMod 2) →ₗ[ZMod 2] ZMod 2,
        d ≤ Module.finrank (ZMod 2) (LinearMap.ker ℓ) := by
      intro ℓ
      have h1 := finrank_ker_ge_pred ℓ
      rw [Fintype.card_coe, freeSet_card] at h1
      omega
    by_cases hlin : isLinearB2Op g.op = true
    · obtain ⟨cop, hcop⟩ := linear_eq_xor_const hlin
      exact contradiction_of_const_on_freeCoset hf S hcomp 0 (LinearMap.ker (ℓ₁ + ℓ₂))
        (hker_ge (ℓ₁ + ℓ₂)) (xor S.outNeg (xor cop (z2ToBool (c₁ + c₂)))) fun k hk => by
          rw [hgeval (0 + k), zero_add, hcop]
          have hk0 : ℓ₁ k + ℓ₂ k = 0 := LinearMap.mem_ker.mp hk
          rw [← z2ToBool_add]
          have hsum : (c₁ + ℓ₁ k) + (c₂ + ℓ₂ k) = c₁ + c₂ := by
            calc (c₁ + ℓ₁ k) + (c₂ + ℓ₂ k) = (c₁ + c₂) + (ℓ₁ k + ℓ₂ k) := by abel
              _ = c₁ + c₂ := by rw [hk0, add_zero]
          rw [hsum]
    · by_cases hand : isAndTypeB2Op g.op = true
      · obtain ⟨cop, a₀, b₀, hcop⟩ := andType_eq_and_affine hand
        by_cases hℓ₁ : ℓ₁ = 0
        · exact contradiction_of_const_on_freeCoset hf S hcomp 0 (LinearMap.ker ℓ₂)
            (hker_ge ℓ₂) (xor S.outNeg (g.op (z2ToBool c₁) (z2ToBool c₂))) fun k hk => by
              rw [hgeval (0 + k), zero_add, hℓ₁, LinearMap.zero_apply, add_zero,
                LinearMap.mem_ker.mp hk, add_zero]
        · have hex : ∃ v₀, c₁ + ℓ₁ v₀ = boolToZ2 a₀ := by
            by_cases hc : c₁ = boolToZ2 a₀
            · exact ⟨0, by simp [hc]⟩
            · have hne : ∃ v₁, ℓ₁ v₁ ≠ 0 := by
                by_contra hall; push Not at hall
                exact hℓ₁ (LinearMap.ext hall)
              rcases hne with ⟨v₁, hv₁⟩
              have hv₁_1 : ℓ₁ v₁ = 1 := (z2_eq_zero_or_one (ℓ₁ v₁)).resolve_left hv₁
              refine ⟨v₁, ?_⟩
              rw [hv₁_1]
              rcases z2_eq_zero_or_one c₁ with hc0 | hc1
              · rw [hc0] at hc ⊢
                cases a₀
                · exact absurd rfl hc
                · simp [boolToZ2]
              · rw [hc1] at hc ⊢
                cases a₀
                · simp [boolToZ2, z2_add_self]
                · exact absurd rfl hc
          obtain ⟨v₀, hv₀⟩ := hex
          exact contradiction_of_const_on_freeCoset hf S hcomp v₀ (LinearMap.ker ℓ₁)
            (hker_ge ℓ₁) (xor S.outNeg cop) fun k hk => by
              rw [hgeval (v₀ + k), map_add, LinearMap.mem_ker.mp hk, add_zero, hv₀, hcop,
                z2ToBool_boolToZ2]
              cases a₀ <;> simp
      · have hne_ess : isEssentialB2Op g.op = false := by
          cases hE : isEssentialB2Op g.op
          · rfl
          · exfalso
            rcases (isEssentialB2Op_iff_linear_or_andType g.op).mp hE with hl | ha
            · exact hlin hl
            · exact hand ha
        unfold isEssentialB2Op at hne_ess
        by_cases hdepL : g.op false false = g.op false true ∧ g.op true false = g.op true true
        · exact contradiction_of_const_on_freeCoset hf S hcomp 0 (LinearMap.ker ℓ₁)
            (hker_ge ℓ₁) (xor S.outNeg (g.op (z2ToBool c₁) false)) fun k hk => by
              rw [hgeval (0 + k), zero_add, LinearMap.mem_ker.mp hk, add_zero]
              cases z2ToBool c₁ <;> cases z2ToBool (c₂ + ℓ₂ k) <;> simp [hdepL.1, hdepL.2]
        · have hdepR : g.op false false = g.op true false ∧ g.op false true = g.op true true := by
            cases h00 : g.op false false <;> cases h01 : g.op false true <;>
              cases h10 : g.op true false <;> cases h11 : g.op true true <;> simp_all
          exact contradiction_of_const_on_freeCoset hf S hcomp 0 (LinearMap.ker ℓ₂)
            (hker_ge ℓ₂) (xor S.outNeg (g.op false (z2ToBool c₂))) fun k hk => by
              rw [hgeval (0 + k), zero_add, LinearMap.mem_ker.mp hk, add_zero]
              cases z2ToBool (c₁ + ℓ₁ k) <;> cases z2ToBool c₂ <;> simp [hdepR.1, hdepR.2]

end FairState

/-! ### 2.3 Faithful Embedding `B2Circuit n 1 → FairState n` -/

/-- Translate a `B2Wire n g` into an `AWire`: input `i` → `i.val`, gate `u` → `n + u.val`. -/
def b2WireToAWire {n g : ℕ} : B2Wire n g → AWire
  | .input i => .wire i.val
  | .gate u => .wire (n + u.val)

/-- Translate a `B2Program n g` into a topologically ordered `List AcycGate` of length `g`. -/
def b2ProgramToAcyc {n : ℕ} : ∀ {g : ℕ}, B2Program n g → List AcycGate
  | 0, .empty => []
  | g + 1, .gate prev line =>
      b2ProgramToAcyc prev ++
        [⟨n + g, line.op, b2WireToAWire line.left, b2WireToAWire line.right⟩]

theorem b2ProgramToAcyc_length {n : ℕ} :
    ∀ {g : ℕ} (P : B2Program n g), (b2ProgramToAcyc P).length = g
  | 0, .empty => rfl
  | _ + 1, .gate prev _ => by simp [b2ProgramToAcyc, b2ProgramToAcyc_length prev]

theorem acycValid_append {avail : Finset ℕ} {gs₁ gs₂ : List AcycGate}
    (h1 : AcycValid avail gs₁) (h2 : AcycValid (acycFinalAvail avail gs₁) gs₂) :
    AcycValid avail (gs₁ ++ gs₂) := by
  induction gs₁ generalizing avail with
  | nil => exact h2
  | cons g rest ih =>
      rcases h1 with ⟨hni, hl, hr, hrest⟩
      exact ⟨hni, hl, hr, ih hrest h2⟩

theorem acycFinalAvail_append (avail : Finset ℕ) (gs₁ gs₂ : List AcycGate) :
    acycFinalAvail avail (gs₁ ++ gs₂) = acycFinalAvail (acycFinalAvail avail gs₁) gs₂ := by
  induction gs₁ generalizing avail with
  | nil => rfl
  | cons g rest ih => exact ih (insert g.id avail)

theorem evalAcyc_append (val : ℕ → Bool) (gs₁ gs₂ : List AcycGate) (w : ℕ) :
    evalAcyc val (gs₁ ++ gs₂) w = evalAcyc (evalAcyc val gs₁) gs₂ w := by
  induction gs₁ generalizing val with
  | nil => rfl
  | cons g rest ih => exact ih _

theorem b2ProgramToAcyc_valid_and_avail {n : ℕ} :
    ∀ {g : ℕ} (P : B2Program n g),
      AcycValid (Finset.range n) (b2ProgramToAcyc P) ∧
      acycFinalAvail (Finset.range n) (b2ProgramToAcyc P) = Finset.range (n + g)
  | 0, .empty => ⟨trivial, by simp [b2ProgramToAcyc, acycFinalAvail]⟩
  | g + 1, .gate prev line => by
      obtain ⟨hv, ha⟩ := b2ProgramToAcyc_valid_and_avail prev
      have hlast : AcycValid (Finset.range (n + g))
          [⟨n + g, line.op, b2WireToAWire line.left, b2WireToAWire line.right⟩] := by
        refine ⟨by simp, ?_, ?_, trivial⟩
        · intro w hw
          cases hl : line.left with
          | input i => simp [hl, b2WireToAWire] at hw; subst hw; simp; omega
          | gate u => simp [hl, b2WireToAWire] at hw; subst hw; simp
        · intro w hw
          cases hr : line.right with
          | input i => simp [hr, b2WireToAWire] at hw; subst hw; simp; omega
          | gate u => simp [hr, b2WireToAWire] at hw; subst hw; simp
      refine ⟨acycValid_append hv (ha.symm ▸ hlast), ?_⟩
      rw [b2ProgramToAcyc, acycFinalAvail_append, ha]
      simp only [acycFinalAvail]
      ext w
      simp only [Finset.mem_insert, Finset.mem_range]
      omega

theorem b2ProgramToAcyc_eval {n : ℕ} :
    ∀ {g : ℕ} (P : B2Program n g) (val : ℕ → Bool),
      (∀ i : Fin n, val i.val = val i.val) →
      (∀ i : Fin n, evalAcyc val (b2ProgramToAcyc P) i.val = val i.val) ∧
      (∀ u : Fin g, evalAcyc val (b2ProgramToAcyc P) (n + u.val) =
        P.eval (fun i => val i.val) u)
  | 0, .empty, val, _ => ⟨fun _ => rfl, fun u => Fin.elim0 u⟩
  | g + 1, .gate prev line, val, htriv => by
      obtain ⟨hi_prev, hu_prev⟩ := b2ProgramToAcyc_eval prev val htriv
      have htrace : ∀ w : B2Wire n g,
          evalAWire (evalAcyc val (b2ProgramToAcyc prev)) (b2WireToAWire w) =
            prev.trace (fun i => val i.val) w := by
        intro w
        cases w with
        | input i => exact hi_prev i
        | gate u => exact hu_prev u
      constructor
      · intro i
        rw [b2ProgramToAcyc, evalAcyc_append]
        simp only [evalAcyc]
        have hne : i.val ≠ n + g := by omega
        rw [Function.update_of_ne hne, hi_prev i]
      · intro u
        rw [b2ProgramToAcyc, evalAcyc_append]
        simp only [evalAcyc]
        cases u using Fin.lastCases with
        | last =>
            simp only [Fin.val_last, Function.update_self, B2Program.eval_gate_last, htrace]
        | cast u' =>
            have hne : n + u'.val ≠ n + g := by omega
            simp only [Fin.val_castSucc, Function.update_of_ne hne, B2Program.eval_gate_castSucc]
            exact hu_prev u'

/-- Faithfully embed any standard `B2Circuit n 1` (computing `x ↦ xor b (f x)`) into `FairState n`
with `size = C.size`, `pairs = []`, `eqs = []`, `params = range n`, `activeDim = n`. -/
def b2CircuitToFairState {n : ℕ} (C : B2Circuit n 1) (b : Bool) : FairState n where
  params := Finset.range n
  auxs := ∅
  pairs := []
  eqs := []
  acyc := b2ProgramToAcyc C.program
  outWire := b2WireToAWire (C.outputs 0)
  outNeg := b
  phiConst := 0
  phiCol := fun w => if h : w < n then Pi.single (⟨w, h⟩ : Fin n) (1 : ZMod 2) else 0
  hDisjPA := Finset.disjoint_empty_right _
  hPairs := trivial
  hEqs :=
    { hlen := rfl
      hsub := fun _ h => by cases h
      hwt := fun _ h => by cases h
      hFair := fun _ _ _ _ h => (Finset.notMem_empty _ h).elim }
  hAcyc := by
    simpa [Finset.union_empty] using (b2ProgramToAcyc_valid_and_avail C.program).1
  hOut := by
    intro w hw
    rw [Finset.union_empty, (b2ProgramToAcyc_valid_and_avail C.program).2]
    cases h : C.outputs 0 with
    | input i => simp [h, b2WireToAWire] at hw; subst hw; simp; omega
    | gate u => simp [h, b2WireToAWire] at hw; subst hw; simp
  hPhiInj := by
    intro u hsum w hw
    have hlt : w < n := Finset.mem_range.mp hw
    have hc := congrFun hsum ⟨w, hlt⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hc
    have hite : (∑ k ∈ Finset.range n,
        u k * (if hk : k < n then (Pi.single (⟨k, hk⟩ : Fin n) (1 : ZMod 2) : Fin n → ZMod 2) else 0) ⟨w, hlt⟩) =
        ∑ k ∈ Finset.range n, if k = w then u k else 0 := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hklt : k < n := Finset.mem_range.mp hk
      simp only [hklt, dite_true]
      by_cases hkw : k = w
      · subst hkw; simp
      · have hne : (⟨w, hlt⟩ : Fin n) ≠ ⟨k, hklt⟩ := by intro h; exact hkw (congrArg Fin.val h).symm
        simp [hkw]
    rw [hite, Finset.sum_ite_eq' (Finset.range n) w u] at hc
    simpa [hw] using hc

theorem b2CircuitToFairState_computes {n : ℕ} {f : (Fin n → Bool) → Bool}
    (C : B2Circuit n 1) (b : Bool)
    (hcomp : ∀ x : Fin n → Bool, C.eval x 0 = xor b (f x)) :
    (b2CircuitToFairState C b).Computes f := by
  intro u _
  let S := b2CircuitToFairState C b
  have hphi : z2VecToBool (S.phiMap u) = fun i : Fin n => z2ToBool (u i.val) := by
    funext i
    simp only [z2VecToBool, FairState.phiMap, S, b2CircuitToFairState, zero_add,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    congr 1
    have hite : (∑ w ∈ Finset.range n,
        u w * (if h : w < n then (Pi.single (⟨w, h⟩ : Fin n) (1 : ZMod 2) : Fin n → ZMod 2) else 0) i) =
        ∑ w ∈ Finset.range n, if w = i.val then u w else 0 := by
      refine Finset.sum_congr rfl fun w hw => ?_
      have hwlt : w < n := Finset.mem_range.mp hw
      simp only [hwlt, dite_true]
      by_cases hwi : w = i.val
      · have heq : (⟨w, hwlt⟩ : Fin n) = i := Fin.ext hwi
        rw [heq, Pi.single_eq_same, mul_one]
        simp [hwi]
      · have hne : i ≠ ⟨w, hwlt⟩ := fun h => hwi (congrArg Fin.val h).symm
        rw [Pi.single_eq_of_ne hne, mul_zero]
        simp [hwi]
    rw [hite, Finset.sum_ite_eq' (Finset.range n) i.val u]
    simp [Finset.mem_range.mpr i.isLt]
  rw [hphi]
  have hsol : (fun w => z2ToBool (solAuxVal S.hDisjPA S.hEqs u w)) = fun w => z2ToBool (u w) := by
    funext w
    have hni : w ∉ S.auxs := Finset.notMem_empty w
    unfold solAuxVal
    simp [hni]
  have hev := b2ProgramToAcyc_eval C.program (fun w => z2ToBool (u w)) (fun _ => rfl)
  have hout : evalAWire (evalAcyc (fun w => z2ToBool (u w)) (b2ProgramToAcyc C.program))
      (b2WireToAWire (C.outputs 0)) = C.eval (fun i => z2ToBool (u i.val)) 0 := by
    cases h : C.outputs 0 with
    | input i => simpa [b2WireToAWire, evalAWire, B2Circuit.eval, h] using hev.1 i
    | gate v => simpa [b2WireToAWire, evalAWire, B2Circuit.eval, h] using hev.2 v
  show xor b (evalAWire (evalAcyc (fun w => z2ToBool (solAuxVal S.hDisjPA S.hEqs u w))
    (b2ProgramToAcyc C.program)) (b2WireToAWire (C.outputs 0))) = f (fun i => z2ToBool (u i.val))
  rw [hsol, hout, hcomp]
  cases b <;> cases f (fun i => z2ToBool (u i.val)) <;> rfl

theorem b2CircuitToFairState_size {n : ℕ} (C : B2Circuit n 1) (b : Bool) :
    (b2CircuitToFairState C b).size = C.size := by
  simp [FairState.size, b2CircuitToFairState, b2ProgramToAcyc_length]

theorem b2CircuitToFairState_activeDim {n : ℕ} (C : B2Circuit n 1) (b : Bool) :
    (b2CircuitToFairState C b).activeDim = n := by
  simp [FairState.activeDim, b2CircuitToFairState]

theorem b2CircuitToFairState_pot4n8d_le {n : ℕ} (C : B2Circuit n 1) (b : Bool) :
    (b2CircuitToFairState C b).pot4n8d ≤ C.size + 4 * n := by
  have hI : (b2CircuitToFairState C b).I ≤ n := by
    simpa [b2CircuitToFairState] using (b2CircuitToFairState C b).I_le_params_card
  have hq : (b2CircuitToFairState C b).pairs.length = 0 := rfl
  unfold FairState.pot4n8d
  rw [b2CircuitToFairState_size, hq]
  omega

theorem b2CircuitToFairState_potDK_le {n : ℕ} (C : B2Circuit n 1) (b : Bool) :
    (b2CircuitToFairState C b).potDK ≤ C.size + n := by
  have hI : (b2CircuitToFairState C b).I ≤ n := by
    simpa [b2CircuitToFairState] using (b2CircuitToFairState C b).I_le_params_card
  unfold FairState.potDK
  rw [b2CircuitToFairState_size]
  omega

/-! ### 2.4 Core `FairState` Primitives (`Simplify/D1`, `MoveAff`, `D2a`, `D2b`, `D3`, `AR`, `D4`, `UF`, `PC`, `PF`) -/

namespace FairState

/-- Identity symbolic environment `w ↦ .lit w false`. -/
def idEnv : ℕ → SymVal := fun w => .lit w false

/-- Substitute `v ↦ c` into an `AffEq`. -/
def substAffEqConst (v : ℕ) (c : ZMod 2) (e : AffEq) : AffEq :=
  if v ∈ e.vars then ⟨e.vars.erase v, e.rhs + c⟩ else e

/-- Substitute `v ↦ w + c` (`w ≠ v`) into an `AffEq`. -/
def substAffEqLit (v w : ℕ) (c : ZMod 2) (e : AffEq) : AffEq :=
  if v ∈ e.vars then ⟨symmDiff (e.vars.erase v) {w}, e.rhs + c⟩ else e

theorem substAffEqConst_eval (v : ℕ) (c : ZMod 2) (e : AffEq) (val : ℕ → ZMod 2) :
    evalAffEq (substAffEqConst v c e) val + (if v ∈ e.vars then c else 0) =
      evalAffEq e (Function.update val v c) := by
  unfold substAffEqConst evalAffEq
  by_cases hv : v ∈ e.vars
  · simp only [hv, ite_true]
    rw [← Finset.add_sum_erase e.vars (Function.update val v c) hv, Function.update_self]
    have hcongr : (∑ x ∈ e.vars.erase v, val x) =
        ∑ x ∈ e.vars.erase v, Function.update val v c x :=
      Finset.sum_congr rfl fun x hx => (Function.update_of_ne (Finset.ne_of_mem_erase hx) _ _).symm
    rw [hcongr, add_comm]
  · simp only [hv, ite_false, add_zero]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hne : x ≠ v := fun h => hv (h ▸ hx)
    exact (Function.update_of_ne hne _ _).symm

theorem substAffEqConst_sat (v : ℕ) (c : ZMod 2) (e : AffEq) (val : ℕ → ZMod 2) :
    evalAffEq (substAffEqConst v c e) val = (substAffEqConst v c e).rhs ↔
    evalAffEq e (Function.update val v c) = e.rhs := by
  have h := substAffEqConst_eval v c e val
  unfold substAffEqConst at h ⊢
  by_cases hv : v ∈ e.vars
  · simp only [hv, ite_true] at h ⊢
    constructor
    · intro h1; rw [← h, h1, add_assoc, z2_add_self, add_zero]
    · intro h2
      have := congrArg (· + c) h
      rw [h2, add_assoc, z2_add_self, add_zero] at this
      exact this
  · simp only [hv, ite_false, add_zero] at h ⊢
    rw [← h]

theorem substAffEqConst_card_le (v : ℕ) (c : ZMod 2) (e : AffEq) :
    (substAffEqConst v c e).vars.card ≤ e.vars.card := by
  unfold substAffEqConst
  split_ifs
  · exact Finset.card_erase_le
  · exact le_rfl

theorem substAffEqConst_card_lt (v : ℕ) (c : ZMod 2) (e : AffEq) (hv : v ∈ e.vars) :
    (substAffEqConst v c e).vars.card + 1 = e.vars.card := by
  simp only [substAffEqConst, hv, ite_true]
  exact Finset.card_erase_add_one hv

theorem substAffEqConst_vars_subset (v : ℕ) (c : ZMod 2) (e : AffEq) :
    (substAffEqConst v c e).vars ⊆ e.vars.erase v := by
  unfold substAffEqConst
  split_ifs with hv
  · exact Finset.Subset.refl _
  · intro x hx; exact Finset.mem_erase.mpr ⟨fun h => hv (h ▸ hx), hx⟩

theorem substAffEqLit_eval (v w : ℕ) (c : ZMod 2) (e : AffEq) (val : ℕ → ZMod 2)
    (_hne : w ≠ v) :
    evalAffEq (substAffEqLit v w c e) val + (if v ∈ e.vars then c else 0) =
      evalAffEq e (Function.update val v (val w + c)) := by
  unfold substAffEqLit evalAffEq
  by_cases hv : v ∈ e.vars
  · simp only [hv, ite_true]
    rw [z2_sum_symmDiff, Finset.sum_singleton]
    rw [← Finset.add_sum_erase e.vars (Function.update val v (val w + c)) hv, Function.update_self]
    have hcongr : (∑ x ∈ e.vars.erase v, val x) =
        ∑ x ∈ e.vars.erase v, Function.update val v (val w + c) x :=
      Finset.sum_congr rfl fun x hx => (Function.update_of_ne (Finset.ne_of_mem_erase hx) _ _).symm
    rw [hcongr]
    abel
  · simp only [hv, ite_false, add_zero]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxv : x ≠ v := fun h => hv (h ▸ hx)
    exact (Function.update_of_ne hxv _ _).symm

theorem substAffEqLit_sat (v w : ℕ) (c : ZMod 2) (e : AffEq) (val : ℕ → ZMod 2) (hne : w ≠ v) :
    evalAffEq (substAffEqLit v w c e) val = (substAffEqLit v w c e).rhs ↔
    evalAffEq e (Function.update val v (val w + c)) = e.rhs := by
  have h := substAffEqLit_eval v w c e val hne
  unfold substAffEqLit at h ⊢
  by_cases hv : v ∈ e.vars
  · simp only [hv, ite_true] at h ⊢
    constructor
    · intro h1; rw [← h, h1, add_assoc, z2_add_self, add_zero]
    · intro h2
      have := congrArg (· + c) h
      rw [h2, add_assoc, z2_add_self, add_zero] at this
      exact this
  · simp only [hv, ite_false, add_zero] at h ⊢
    rw [← h]

theorem substAffEqLit_card_le (v w : ℕ) (c : ZMod 2) (e : AffEq) :
    (substAffEqLit v w c e).vars.card ≤ e.vars.card := by
  unfold substAffEqLit
  split_ifs with hv
  · have hsub : symmDiff (e.vars.erase v) {w} ⊆ insert w (e.vars.erase v) := by
      intro x hx
      rcases Finset.mem_symmDiff.mp hx with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Finset.mem_insert_of_mem h1
      · exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp h1))
    calc (symmDiff (e.vars.erase v) {w}).card
        ≤ (insert w (e.vars.erase v)).card := Finset.card_le_card hsub
      _ ≤ (e.vars.erase v).card + 1 := Finset.card_insert_le _ _
      _ = e.vars.card := Finset.card_erase_add_one hv
  · exact le_rfl

theorem substAffEqLit_vars_subset (v w : ℕ) (c : ZMod 2) (e : AffEq) (_hne : w ≠ v) :
    (substAffEqLit v w c e).vars ⊆ insert w (e.vars.erase v) := by
  unfold substAffEqLit
  split_ifs with hv
  · intro x hx
    rcases Finset.mem_symmDiff.mp hx with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Finset.mem_insert_of_mem h1
    · exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp h1))
  · intro x hx
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => hv (h ▸ hx), hx⟩)

theorem substAffEqLit_not_mem_v (v w : ℕ) (c : ZMod 2) (e : AffEq) (hne : w ≠ v) :
    v ∉ (substAffEqLit v w c e).vars := by
  intro hmem
  have := substAffEqLit_vars_subset v w c e hne hmem
  rcases Finset.mem_insert.mp this with rfl | h2
  · exact hne rfl
  · exact (Finset.mem_erase.mp h2).1 rfl

/-- Update output `(outWire, outNeg)` via a `SymVal` environment `env`. -/
def mapOutByEnv (env : ℕ → SymVal) (ow : AWire) (on : Bool) : AWire × Bool :=
  match resolveAWire env ow with
  | .const b => (.const (xor on b), false)
  | .lit w neg => (.wire w, xor on neg)

theorem mapOutByEnv_eval (env : ℕ → SymVal) (ow : AWire) (on : Bool) (val : ℕ → Bool) :
    xor (mapOutByEnv env ow on).2 (evalAWire val (mapOutByEnv env ow on).1) =
      xor on ((resolveAWire env ow).eval val) := by
  unfold mapOutByEnv
  cases h : resolveAWire env ow with
  | const b => simp [evalAWire, SymVal.eval]
  | lit w neg =>
      simp only [evalAWire, SymVal.eval]
      cases on <;> cases neg <;> cases val w <;> rfl

/-- **Primitive 1 (`simplifyWithEnv`):** Run `simplifyAcyc env` on `S.acyc` (keeping `params, auxs,
pairs, eqs, Φ` fixed!). Used for syntactic `D1`, linear-dependence `D1`, and pair-killed `D1`. -/
def simplifyWithEnv {n : ℕ} (S : FairState n) (env : ℕ → SymVal)
    (henv : EnvMapsTo (S.params ∪ S.auxs) (S.params ∪ S.auxs) env) : FairState n :=
  let res := simplifyAcyc env S.acyc
  let out' := mapOutByEnv res.2 S.outWire S.outNeg
  have hv := simplifyAcyc_valid_and_env (S.params ∪ S.auxs) (S.params ∪ S.auxs) env S.acyc
    S.hAcyc henv (fun g hg => fun hm => acycValid_not_mem_rest_id S.hAcyc hm g hg rfl)
  { params := S.params
    auxs := S.auxs
    pairs := S.pairs
    eqs := S.eqs
    acyc := res.1
    outWire := out'.1
    outNeg := out'.2
    phiConst := S.phiConst
    phiCol := S.phiCol
    hDisjPA := S.hDisjPA
    hPairs := S.hPairs
    hEqs := S.hEqs
    hAcyc := hv.1
    hOut := by
      intro w hw
      dsimp only [out', mapOutByEnv] at hw
      cases hres : resolveAWire res.2 S.outWire with
      | const b => simp [hres] at hw
      | lit u neg =>
          simp only [hres] at hw
          injection hw with hw; subst hw
          cases how : S.outWire with
          | const b => simp [how, resolveAWire] at hres
          | wire x =>
              simp only [how, resolveAWire] at hres
              exact hv.2.1 x (S.hOut x how) u neg hres
    hPhiInj := S.hPhiInj }

theorem simplifyWithEnv_computes {n : ℕ} {f : (Fin n → Bool) → Bool}
    (S : FairState n) (hcomp : S.Computes f) (env : ℕ → SymVal)
    (henv : EnvMapsTo (S.params ∪ S.auxs) (S.params ∪ S.auxs) env)
    (hagree : ∀ u, inPairZeroSet S.pairs u → ∀ w ∈ S.params ∪ S.auxs,
      z2ToBool (solAuxVal S.hDisjPA S.hEqs u w) =
        (env w).eval (fun x => z2ToBool (solAuxVal S.hDisjPA S.hEqs u x))) :
    (S.simplifyWithEnv env henv).Computes f := by
  intro u hu
  let S' := S.simplifyWithEnv env henv
  have hphi_eq : S'.phiMap u = S.phiMap u := rfl
  change S'.eval u = f (z2VecToBool (S'.phiMap u))
  rw [hphi_eq, ← hcomp u hu]
  let val0 : ℕ → Bool := fun w => z2ToBool (solAuxVal S.hDisjPA S.hEqs u w)
  have hsol_eq : (fun w => z2ToBool (solAuxVal S'.hDisjPA S'.hEqs u w)) = val0 := rfl
  have hsnd := simplifyAcyc_sound (S.params ∪ S.auxs) (S.params ∪ S.auxs) env S.acyc val0 val0
    S.hAcyc henv (fun g hg => fun hm => acycValid_not_mem_rest_id S.hAcyc hm g hg rfl)
    (hagree u hu)
  show xor S'.outNeg (evalAWire (evalAcyc (fun w => z2ToBool (solAuxVal S'.hDisjPA S'.hEqs u w))
    S'.acyc) S'.outWire) = xor S.outNeg (evalAWire (evalAcyc val0 S.acyc) S.outWire)
  rw [hsol_eq]
  change xor (mapOutByEnv (simplifyAcyc env S.acyc).2 S.outWire S.outNeg).2
    (evalAWire (evalAcyc val0 (simplifyAcyc env S.acyc).1)
      (mapOutByEnv (simplifyAcyc env S.acyc).2 S.outWire S.outNeg).1) = _
  rw [mapOutByEnv_eval]
  congr 1
  cases how : S.outWire with
  | const b => rfl
  | wire x => exact (hsnd x (S.hOut x how)).symm

/-- Delete the HEAD gate `g` of `S.acyc = g :: rest` using an exact semantic replacement `sv`
(which only references wires in `S.params ∪ S.auxs`), then run `simplifyAcyc` on `rest`! -/
def elimHeadAcyc {n : ℕ} (S : FairState n) (g : AcycGate) (rest : List AcycGate)
    (hacyc : S.acyc = g :: rest) (sv : SymVal)
    (hsv : ∀ u neg, sv = .lit u neg → u ∈ S.params ∪ S.auxs) : FairState n :=
  let env := Function.update idEnv g.id sv
  let res := simplifyAcyc env rest
  let out' := mapOutByEnv res.2 S.outWire S.outNeg
  have hv_all : AcycValid (S.params ∪ S.auxs) (g :: rest) := hacyc ▸ S.hAcyc
  have hv_rest : AcycValid (insert g.id (S.params ∪ S.auxs)) rest := hv_all.2.2.2
  have henv : EnvMapsTo (insert g.id (S.params ∪ S.auxs)) (S.params ∪ S.auxs) env := by
    intro w hw u neg hwu
    rcases Finset.mem_insert.mp hw with rfl | hmem
    · simp only [env, Function.update_self] at hwu
      exact hsv u neg hwu
    · have hne : w ≠ g.id := fun h => hv_all.1 (h ▸ hmem)
      simp only [env, Function.update_of_ne hne, idEnv] at hwu
      injection hwu with hu _; exact hu ▸ hmem
  have hdisj : ∀ g' ∈ rest, g'.id ∉ S.params ∪ S.auxs :=
    fun g' hg' hm => acycValid_not_mem_rest_id hv_rest (Finset.mem_insert_of_mem hm) g' hg' rfl
  have hv := simplifyAcyc_valid_and_env (insert g.id (S.params ∪ S.auxs)) (S.params ∪ S.auxs)
    env rest hv_rest henv hdisj
  { params := S.params
    auxs := S.auxs
    pairs := S.pairs
    eqs := S.eqs
    acyc := res.1
    outWire := out'.1
    outNeg := out'.2
    phiConst := S.phiConst
    phiCol := S.phiCol
    hDisjPA := S.hDisjPA
    hPairs := S.hPairs
    hEqs := S.hEqs
    hAcyc := hv.1
    hOut := by
      intro w hw
      dsimp only [out', mapOutByEnv] at hw
      cases hres : resolveAWire res.2 S.outWire with
      | const b => simp [hres] at hw
      | lit u neg =>
          simp only [hres] at hw
          injection hw with hw; subst hw
          cases how : S.outWire with
          | const b => simp [how, resolveAWire] at hres
          | wire x =>
              simp only [how, resolveAWire] at hres
              have hx : x ∈ acycFinalAvail (insert g.id (S.params ∪ S.auxs)) rest := by
                have := S.hOut x how; rwa [hacyc, acycFinalAvail] at this
              exact hv.2.1 x hx u neg hres
    hPhiInj := S.hPhiInj }

theorem elimHeadAcyc_computes {n : ℕ} {f : (Fin n → Bool) → Bool}
    (S : FairState n) (hcomp : S.Computes f) (g : AcycGate) (rest : List AcycGate)
    (hacyc : S.acyc = g :: rest) (sv : SymVal)
    (hsv : ∀ u neg, sv = .lit u neg → u ∈ S.params ∪ S.auxs)
    (heval_g : ∀ u, inPairZeroSet S.pairs u →
      g.op (evalAWire (fun w => z2ToBool (solAuxVal S.hDisjPA S.hEqs u w)) g.left)
           (evalAWire (fun w => z2ToBool (solAuxVal S.hDisjPA S.hEqs u w)) g.right) =
      sv.eval (fun w => z2ToBool (solAuxVal S.hDisjPA S.hEqs u w))) :
    (S.elimHeadAcyc g rest hacyc sv hsv).Computes f := by
  intro u hu
  let S' := S.elimHeadAcyc g rest hacyc sv hsv
  have hphi_eq : S'.phiMap u = S.phiMap u := rfl
  change S'.eval u = f (z2VecToBool (S'.phiMap u))
  rw [hphi_eq, ← hcomp u hu]
  let val0 : ℕ → Bool := fun w => z2ToBool (solAuxVal S.hDisjPA S.hEqs u w)
  let gv := g.op (evalAWire val0 g.left) (evalAWire val0 g.right)
  have hv_all : AcycValid (S.params ∪ S.auxs) (g :: rest) := hacyc ▸ S.hAcyc
  have hv_rest : AcycValid (insert g.id (S.params ∪ S.auxs)) rest := hv_all.2.2.2
  have henv : EnvMapsTo (insert g.id (S.params ∪ S.auxs)) (S.params ∪ S.auxs)
      (Function.update idEnv g.id sv) := by
    intro w hw u' neg hwu
    rcases Finset.mem_insert.mp hw with rfl | hmem
    · simp only [Function.update_self] at hwu; exact hsv u' neg hwu
    · have hne : w ≠ g.id := fun h => hv_all.1 (h ▸ hmem)
      simp only [Function.update_of_ne hne, idEnv] at hwu
      injection hwu with hu' _; exact hu' ▸ hmem
  have hdisj : ∀ g' ∈ rest, g'.id ∉ S.params ∪ S.auxs :=
    fun g' hg' hm => acycValid_not_mem_rest_id hv_rest (Finset.mem_insert_of_mem hm) g' hg' rfl
  have hagree : ∀ w ∈ insert g.id (S.params ∪ S.auxs),
      Function.update val0 g.id gv w = (Function.update idEnv g.id sv w).eval val0 := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hmem
    · simp only [Function.update_self]; exact heval_g u hu
    · have hne : w ≠ g.id := fun h => hv_all.1 (h ▸ hmem)
      simp [Function.update_of_ne hne, idEnv, SymVal.eval]
  have hsnd := simplifyAcyc_sound (insert g.id (S.params ∪ S.auxs)) (S.params ∪ S.auxs)
    (Function.update idEnv g.id sv) rest (Function.update val0 g.id gv) val0 hv_rest henv hdisj hagree
  show xor S'.outNeg (evalAWire (evalAcyc val0 S'.acyc) S'.outWire) =
    xor S.outNeg (evalAWire (evalAcyc val0 S.acyc) S.outWire)
  change xor (mapOutByEnv (simplifyAcyc (Function.update idEnv g.id sv) rest).2 S.outWire S.outNeg).2
    (evalAWire (evalAcyc val0 (simplifyAcyc (Function.update idEnv g.id sv) rest).1)
      (mapOutByEnv (simplifyAcyc (Function.update idEnv g.id sv) rest).2 S.outWire S.outNeg).1) = _
  rw [mapOutByEnv_eval]
  congr 1
  cases how : S.outWire with
  | const b => rfl
  | wire x =>
      have hx : x ∈ acycFinalAvail (insert g.id (S.params ∪ S.auxs)) rest := by
        have := S.hOut x how; rwa [hacyc, acycFinalAvail] at this
      have h1 := (hsnd x hx).symm
      rw [hacyc]
      simpa [evalAcyc, evalAWire, resolveAWire, gv] using h1

/-- Helper: if `env` maps every wire in `avail` either to `.const _` or to `.lit u _` with
`u ∈ avail` and `u` already `S.wireUsed` whenever `u ≠ w`, then `simplifyAcyc` never creates new
used wires in `S.params`. -/
theorem simplifyAcyc_readSet_subset_of_env {avail : Finset ℕ} {gs : List AcycGate}
    {env : ℕ → SymVal} {P : ℕ → Prop}
    (hv : AcycValid avail gs)
    (henvP : ∀ w ∈ acycReadSet gs, ∀ u neg, env w = .lit u neg → P u)
    (hgateP : ∀ g ∈ gs, ∀ u neg, env g.id = .lit u neg → P u) :
    (∀ w ∈ acycReadSet (simplifyAcyc env gs).1, (w ∈ avail → P w)) ∧
    (∀ w ∈ acycReadSet gs ∪ (gs.map AcycGate.id).toFinset, ∀ u neg,
      (simplifyAcyc env gs).2 w = .lit u neg → (u ∈ avail → P u)) := by
  induction gs generalizing avail env P with
  | nil =>
      refine ⟨fun w hw => by simp [simplifyAcyc, acycReadSet] at hw,
        fun w hw => by simp [acycReadSet] at hw⟩
  | cons g rest ih =>
      rcases hv with ⟨hg_ni, hgl, hgr, hrest⟩
      have hread_g : ∀ aw, (aw = g.left ∨ aw = g.right) → ∀ x nx,
          resolveAWire env aw = .lit x nx → P x := by
        intro aw haw x nx hrx
        cases haw' : aw with
        | const _ => simp [haw', resolveAWire] at hrx
        | wire lx =>
            simp only [haw', resolveAWire] at hrx
            have hlx_mem : lx ∈ acycReadSet (g :: rest) := by
              simp only [acycReadSet, Finset.mem_union]
              rcases haw with rfl | rfl
              · exact Or.inl (Or.inl (by simp [haw', awireSet]))
              · exact Or.inl (Or.inr (by simp [haw', awireSet]))
            exact henvP lx hlx_mem x nx hrx
      have hsub_rest : ∀ w ∈ acycReadSet rest, w ∈ acycReadSet (g :: rest) :=
        fun w hw => by simp [acycReadSet, hw]
      have hgid_not_rest : ∀ g' ∈ rest, g'.id ≠ g.id :=
        fun g' hg' => acycValid_not_mem_rest_id hrest (Finset.mem_insert_self g.id avail) g' hg'
      simp only [simplifyAcyc]
      cases hstep : simplifyOneGate env g with
      | elim sv =>
          have hsvP : ∀ u neg, sv = .lit u neg → P u := by
            intro u neg hsu
            unfold simplifyOneGate at hstep
            cases hl : resolveAWire env g.left with
            | const a =>
                cases hr : resolveAWire env g.right with
                | const b => simp [hl, hr] at hstep; subst hstep; simp at hsu
                | lit x nx =>
                    simp [hl, hr] at hstep; subst hstep
                    rw [symUnary_lit_eq hsu]; exact hread_g g.right (Or.inr rfl) x nx hr
            | lit x₁ nx₁ =>
                cases hr : resolveAWire env g.right with
                | const b =>
                    simp [hl, hr] at hstep; subst hstep
                    rw [symUnary_lit_eq hsu]; exact hread_g g.left (Or.inl rfl) x₁ nx₁ hl
                | lit x₂ nx₂ =>
                    simp only [hl, hr] at hstep
                    split_ifs at hstep with hxx hessen hdep
                    · injection hstep with hstep; subst hstep
                      rw [symUnary_lit_eq hsu]; exact hread_g g.left (Or.inl rfl) x₁ nx₁ hl
                    · injection hstep with hstep; subst hstep
                      rw [symUnary_lit_eq hsu]; exact hread_g g.left (Or.inl rfl) x₁ nx₁ hl
                    · injection hstep with hstep; subst hstep
                      rw [symUnary_lit_eq hsu]; exact hread_g g.right (Or.inr rfl) x₂ nx₂ hr
          have henvP' : ∀ w ∈ acycReadSet rest, ∀ u neg,
              Function.update env g.id sv w = .lit u neg → P u := by
            intro w hw u neg hwu
            by_cases hwg : w = g.id
            · subst hwg; simp only [Function.update_self] at hwu; exact hsvP u neg hwu
            · rw [Function.update_of_ne hwg] at hwu; exact henvP w (hsub_rest w hw) u neg hwu
          have hgateP' : ∀ g' ∈ rest, ∀ u neg,
              Function.update env g.id sv g'.id = .lit u neg → P u := by
            intro g' hg' u neg hwu
            rw [Function.update_of_ne (hgid_not_rest g' hg')] at hwu
            exact hgateP g' (List.mem_cons_of_mem g hg') u neg hwu
          obtain ⟨h1, h2⟩ := ih hrest henvP' hgateP'
          refine ⟨fun w hw haw => h1 w hw (Finset.mem_insert_of_mem haw), ?_⟩
          intro w hw u neg hwu huav
          by_cases hwg : w = g.id
          · subst hwg
            rw [simplifyAcyc_env_unchanged _ rest hgid_not_rest, Function.update_self] at hwu
            exact hsvP u neg hwu
          · by_cases hw_rest : w ∈ acycReadSet rest ∪ (rest.map AcycGate.id).toFinset
            · exact h2 w hw_rest u neg hwu (Finset.mem_insert_of_mem huav)
            · have hnot_in_rest_id : ∀ g' ∈ rest, g'.id ≠ w := by
                intro g' hg' heq
                exact hw_rest (Finset.mem_union_right _
                  (List.mem_toFinset.mpr (List.mem_map.mpr ⟨g', hg', heq⟩)))
              rw [simplifyAcyc_env_unchanged _ rest hnot_in_rest_id, Function.update_of_ne hwg] at hwu
              simp only [acycReadSet, List.map_cons, List.toFinset_cons, Finset.mem_union,
                Finset.mem_insert] at hw
              rcases hw with ((hwl | hwr) | hwrest) | (rfl | hwids)
              · exact henvP w (by simp [acycReadSet, hwl]) u neg hwu
              · exact henvP w (by simp [acycReadSet, hwr]) u neg hwu
              · exact absurd (Finset.mem_union_left _ hwrest) hw_rest
              · exact absurd rfl hwg
              · exact absurd (Finset.mem_union_right _ hwids) hw_rest
      | keep g' =>
          obtain ⟨hid, w₁, w₂, neg₁, neg₂, hrl, hrr, _, hgl', hgr', _, _⟩ :=
            simplifyOneGate_keep_spec env g g' hstep
          have hP1 : P w₁ := hread_g g.left (Or.inl rfl) w₁ neg₁ hrl
          have hP2 : P w₂ := hread_g g.right (Or.inr rfl) w₂ neg₂ hrr
          have henvP' : ∀ w ∈ acycReadSet rest, ∀ u neg,
              Function.update env g.id (.lit g.id false) w = .lit u neg → (u ∈ avail → P u) := by
            intro w hw u neg hwu huav
            by_cases hwg : w = g.id
            · subst hwg; simp only [Function.update_self] at hwu
              injection hwu with hu _; exact absurd (hu ▸ huav) hg_ni
            · rw [Function.update_of_ne hwg] at hwu; exact henvP w (hsub_rest w hw) u neg hwu
          -- Notice we only need P u when u ∈ avail! Strengthen P to (fun u => u ∈ avail → P u) cleanly:
          have h12 := ih (P := fun u => u ∈ avail → P u) hrest henvP' (fun g'' hg'' u neg hwu _ => by
            rw [Function.update_of_ne (hgid_not_rest g'' hg'')] at hwu
            exact hgateP g'' (List.mem_cons_of_mem g hg'') u neg hwu)
          refine ⟨?_, ?_⟩
          · intro w hw haw
            simp only [acycReadSet, hgl', hgr', awireSet, Finset.mem_union, Finset.mem_singleton] at hw
            rcases hw with (rfl | rfl) | hwr
            · exact hP1
            · exact hP2
            · exact h12.1 w hwr (Finset.mem_insert_of_mem haw) haw
          · intro w hw u neg hwu huav
            by_cases hwg : w = g.id
            · subst hwg
              rw [simplifyAcyc_env_unchanged _ rest hgid_not_rest, Function.update_self] at hwu
              injection hwu with hu _; exact absurd (hu ▸ huav) hg_ni
            · by_cases hw_rest : w ∈ acycReadSet rest ∪ (rest.map AcycGate.id).toFinset
              · exact h12.2 w hw_rest u neg hwu (Finset.mem_insert_of_mem huav) huav
              · have hnot_in_rest_id : ∀ g'' ∈ rest, g''.id ≠ w := by
                  intro g'' hg'' heq
                  exact hw_rest (Finset.mem_union_right _
                    (List.mem_toFinset.mpr (List.mem_map.mpr ⟨g'', hg'', heq⟩)))
                rw [simplifyAcyc_env_unchanged _ rest hnot_in_rest_id, Function.update_of_ne hwg] at hwu
                simp only [acycReadSet, List.map_cons, List.toFinset_cons, Finset.mem_union,
                  Finset.mem_insert] at hw
                rcases hw with ((hwl | hwr) | hwrest) | (rfl | hwids)
                · exact henvP w (by simp [acycReadSet, hwl]) u neg hwu
                · exact henvP w (by simp [acycReadSet, hwr]) u neg hwu
                · exact absurd (Finset.mem_union_left _ hwrest) hw_rest
                · exact absurd rfl hwg
                · exact absurd (Finset.mem_union_right _ hwids) hw_rest

theorem acycFinalAvail_subset_union_ids {avail : Finset ℕ} {gs : List AcycGate} :
    acycFinalAvail avail gs ⊆ avail ∪ (gs.map AcycGate.id).toFinset := by
  induction gs generalizing avail with
  | nil => simp [acycFinalAvail]
  | cons g rest ih =>
      intro w hw
      have h1 := ih (avail := insert g.id avail) hw
      simp only [List.map_cons, List.toFinset_cons, Finset.mem_union, Finset.mem_insert] at h1 ⊢
      tauto

theorem elimHeadAcyc_I_le {n : ℕ} (S : FairState n) (g : AcycGate) (rest : List AcycGate)
    (hacyc : S.acyc = g :: rest) (sv : SymVal)
    (hsv : ∀ u neg, sv = .lit u neg → u ∈ S.params ∪ S.auxs)
    (hsv_used : ∀ u neg, sv = .lit u neg → u ∈ S.params → S.wireUsed u) :
    (S.elimHeadAcyc g rest hacyc sv hsv).I ≤ S.I := by
  let S' := S.elimHeadAcyc g rest hacyc sv hsv
  have hsub : S'.unpairedUsed ⊆ S.unpairedUsed := by
    intro w hw
    rw [mem_unpairedUsed_iff] at hw ⊢
    rcases hw with ⟨hwp, hwnp, hwused⟩
    refine ⟨hwp, hwnp, ?_⟩
    rcases hwused with heq | hread | hout
    · exact Or.inl heq
    · have hv_all : AcycValid (S.params ∪ S.auxs) (g :: rest) := hacyc ▸ S.hAcyc
      have hv_rest : AcycValid (insert g.id (S.params ∪ S.auxs)) rest := hv_all.2.2.2
      have hne_g : ∀ g' ∈ rest, g'.id ≠ g.id :=
        fun g' hg' => acycValid_not_mem_rest_id hv_rest (Finset.mem_insert_self g.id _) g' hg'
      have h12 := simplifyAcyc_readSet_subset_of_env
        (avail := insert g.id (S.params ∪ S.auxs)) (gs := rest)
        (env := Function.update idEnv g.id sv)
        (P := fun u => u ∈ S.params → S.wireUsed u) hv_rest
        (fun x hx u neg hxu hup => by
          by_cases hxg : x = g.id
          · subst hxg; simp only [Function.update_self] at hxu; exact hsv_used u neg hxu hup
          · rw [Function.update_of_ne hxg] at hxu
            simp only [idEnv] at hxu; injection hxu with hu _; subst hu
            exact Or.inr (Or.inl (by rw [hacyc]; simp [acycReadSet, hx])))
        (fun g' hg' u neg hgu hup => by
          rw [Function.update_of_ne (hne_g g' hg')] at hgu
          simp only [idEnv] at hgu; injection hgu with hu _; subst hu
          exact absurd (Finset.mem_union_left _ hup)
            (fun hm => acycValid_not_mem_rest_id hv_rest (Finset.mem_insert_of_mem hm) g' hg' rfl))
      exact h12.1 w hread (Finset.mem_insert_of_mem (Finset.mem_union_left _ hwp)) hwp
    · -- S'.outWire = .wire w came from mapOutByEnv on S.outWire
      dsimp only [S', elimHeadAcyc, mapOutByEnv] at hout
      cases hres : resolveAWire (simplifyAcyc (Function.update idEnv g.id sv) rest).2 S.outWire with
      | const b => simp [hres] at hout
      | lit u neg =>
          simp only [hres] at hout
          injection hout with hu; subst hu
          cases how : S.outWire with
          | const b => simp [how, resolveAWire] at hres
          | wire x =>
              simp only [how, resolveAWire] at hres
              by_cases hxr : x ∈ acycReadSet rest ∪ (rest.map AcycGate.id).toFinset
              · have hv_all : AcycValid (S.params ∪ S.auxs) (g :: rest) := hacyc ▸ S.hAcyc
                have hv_rest : AcycValid (insert g.id (S.params ∪ S.auxs)) rest := hv_all.2.2.2
                have hne_g : ∀ g' ∈ rest, g'.id ≠ g.id :=
                  fun g' hg' => acycValid_not_mem_rest_id hv_rest (Finset.mem_insert_self g.id _) g' hg'
                have h12 := simplifyAcyc_readSet_subset_of_env
                  (avail := insert g.id (S.params ∪ S.auxs)) (gs := rest)
                  (env := Function.update idEnv g.id sv)
                  (P := fun u => u ∈ S.params → S.wireUsed u) hv_rest
                  (fun y hy u' neg' hyu hup => by
                    by_cases hyg : y = g.id
                    · subst hyg; simp only [Function.update_self] at hyu; exact hsv_used u' neg' hyu hup
                    · rw [Function.update_of_ne hyg] at hyu
                      simp only [idEnv] at hyu; injection hyu with hu' _; subst hu'
                      exact Or.inr (Or.inl (by rw [hacyc]; simp [acycReadSet, hy])))
                  (fun g' hg' u' neg' hgu hup => by
                    rw [Function.update_of_ne (hne_g g' hg')] at hgu
                    simp only [idEnv] at hgu; injection hgu with hu' _; subst hu'
                    exact absurd (Finset.mem_union_left _ hup)
                      (fun hm => acycValid_not_mem_rest_id hv_rest (Finset.mem_insert_of_mem hm) g' hg' rfl))
                exact h12.2 x hxr u neg hres (Finset.mem_insert_of_mem (Finset.mem_union_left _ hwp)) hwp
              · have hnot_in_rest : ∀ g' ∈ rest, g'.id ≠ x := fun g' hg' heq =>
                  hxr (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨g', hg', heq⟩)))
                rw [simplifyAcyc_env_unchanged _ rest hnot_in_rest] at hres
                by_cases hxg : x = g.id
                · subst hxg; simp only [Function.update_self] at hres; exact hsv_used u neg hres hwp
                · rw [Function.update_of_ne hxg] at hres
                  simp only [idEnv] at hres; injection hres with hu _; subst hu
                  exact Or.inr (Or.inr how)
  exact Finset.card_le_card hsub

/-- **Primitive 2 (`applyMoveAff`):** Move a linear (`XOR`/`XNOR`) HEAD gate `g` of `S.acyc = g :: rest`
with two distinct inputs `w₁ ≠ w₂` in `S.params ∪ S.auxs` into `auxs` + `eqs` (`Δs = 0`, `ΔI = 0`,
strictly decreasing `acyc.length` by `1`)! -/
def applyMoveAff {n : ℕ} (S : FairState n) (g : AcycGate) (rest : List AcycGate)
    (hacyc : S.acyc = g :: rest) (w₁ w₂ : ℕ) (hgl : g.left = .wire w₁) (hgr : g.right = .wire w₂)
    (hne : w₁ ≠ w₂) (cop : Bool) (_hop : ∀ a b, g.op a b = xor cop (xor a b)) : FairState n :=
  have hv_all : AcycValid (S.params ∪ S.auxs) (g :: rest) := hacyc ▸ S.hAcyc
  have hg_ni : g.id ∉ S.params ∪ S.auxs := hv_all.1
  have hw₁ : w₁ ∈ S.params ∪ S.auxs := hv_all.2.1 w₁ hgl
  have hw₂ : w₂ ∈ S.params ∪ S.auxs := hv_all.2.2.1 w₂ hgr
  have hg_np : g.id ∉ S.params := fun h => hg_ni (Finset.mem_union_left _ h)
  have hg_na : g.id ∉ S.auxs := fun h => hg_ni (Finset.mem_union_right _ h)
  let e_new : AffEq := ⟨{g.id, w₁, w₂}, boolToZ2 cop⟩
  { params := S.params
    auxs := insert g.id S.auxs
    pairs := S.pairs
    eqs := e_new :: S.eqs
    acyc := rest
    outWire := S.outWire
    outNeg := S.outNeg
    phiConst := S.phiConst
    phiCol := S.phiCol
    hDisjPA := Finset.disjoint_insert_right.mpr ⟨hg_np, S.hDisjPA⟩
    hPairs := S.hPairs
    hEqs :=
      { hlen := by simp [S.hEqs.hlen, Finset.card_insert_of_notMem hg_na]
        hsub := by
          intro e he
          rcases List.mem_cons.mp he with rfl | hmem
          · intro x hx
            simp only [e_new, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl
            · exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
            · rcases Finset.mem_union.mp hw₁ with hp | ha
              · exact Finset.mem_union_left _ hp
              · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem ha)
            · rcases Finset.mem_union.mp hw₂ with hp | ha
              · exact Finset.mem_union_left _ hp
              · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem ha)
          · intro x hx
            rcases Finset.mem_union.mp (S.hEqs.hsub e hmem hx) with hp | ha
            · exact Finset.mem_union_left _ hp
            · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem ha)
        hwt := by
          intro e he
          rcases List.mem_cons.mp he with rfl | hmem
          · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
          · exact S.hEqs.hwt e hmem
        hFair := by
          intro val hpar heqs0 w hw
          have hold : ∀ x ∈ S.auxs, val x = 0 :=
            S.hEqs.hFair val hpar (fun e he => heqs0 e (List.mem_cons_of_mem _ he))
          have hzero_old : ∀ x ∈ S.params ∪ S.auxs, val x = 0 := fun x hx =>
            (Finset.mem_union.mp hx).elim (hpar x) (hold x)
          rcases Finset.mem_insert.mp hw with rfl | hmem
          · have he0 := heqs0 e_new List.mem_cons_self
            have hg_ne1 : g.id ≠ w₁ := fun h => hg_ni (h ▸ hw₁)
            have hg_ne2 : g.id ≠ w₂ := fun h => hg_ni (h ▸ hw₂)
            have h12 : g.id ∉ ({w₁, w₂} : Finset ℕ) := by simp [hg_ne1, hg_ne2]
            simp only [evalAffEq, e_new, Finset.sum_insert h12,
              Finset.sum_pair hne, hzero_old w₁ hw₁, hzero_old w₂ hw₂, add_zero] at he0
            exact he0
          · exact hold w hmem }
    hAcyc := by
      have h_eq : S.params ∪ insert g.id S.auxs = insert g.id (S.params ∪ S.auxs) := by
        ext x; simp
      rw [h_eq]; exact hv_all.2.2.2
    hOut := by
      intro w hw
      have h_eq : S.params ∪ insert g.id S.auxs = insert g.id (S.params ∪ S.auxs) := by
        ext x; simp
      rw [h_eq]
      have := S.hOut w hw
      rwa [hacyc, acycFinalAvail] at this
    hPhiInj := S.hPhiInj }

theorem applyMoveAff_spec {n : ℕ} {f : (Fin n → Bool) → Bool}
    (S : FairState n) (hcomp : S.Computes f) (g : AcycGate) (rest : List AcycGate)
    (hacyc : S.acyc = g :: rest) (w₁ w₂ : ℕ) (hgl : g.left = .wire w₁) (hgr : g.right = .wire w₂)
    (hne : w₁ ≠ w₂) (cop : Bool) (hop : ∀ a b, g.op a b = xor cop (xor a b)) :
    let S' := S.applyMoveAff g rest hacyc w₁ w₂ hgl hgr hne cop hop
    S'.Computes f ∧ S'.size = S.size ∧ S'.acyc.length + 1 = S.acyc.length ∧
    S'.activeDim = S.activeDim ∧ S'.pairs = S.pairs ∧ S'.I = S.I := by
  let S' := S.applyMoveAff g rest hacyc w₁ w₂ hgl hgr hne cop hop
  have hv_all : AcycValid (S.params ∪ S.auxs) (g :: rest) := hacyc ▸ S.hAcyc
  have hg_ni : g.id ∉ S.params ∪ S.auxs := hv_all.1
  have hw₁ : w₁ ∈ S.params ∪ S.auxs := hv_all.2.1 w₁ hgl
  have hw₂ : w₂ ∈ S.params ∪ S.auxs := hv_all.2.2.1 w₂ hgr
  have hg_ne1 : g.id ≠ w₁ := fun h => hg_ni (h ▸ hw₁)
  have hg_ne2 : g.id ≠ w₂ := fun h => hg_ni (h ▸ hw₂)
  have h12 : g.id ∉ ({w₁, w₂} : Finset ℕ) := by simp [hg_ne1, hg_ne2]
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_⟩
  · intro u hu
    have hphi_eq : S'.phiMap u = S.phiMap u := rfl
    change S'.eval u = f (z2VecToBool (S'.phiMap u))
    rw [hphi_eq, ← hcomp u hu]
    let v0 := solAuxVal S.hDisjPA S.hEqs u
    let gv_z2 : ZMod 2 := boolToZ2 cop + v0 w₁ + v0 w₂
    let v_ext := Function.update v0 g.id gv_z2
    have hv_eq : ∀ w ∈ S'.params ∪ S'.auxs, v_ext w = solAuxVal S'.hDisjPA S'.hEqs u w := by
      refine solAuxVal_unique S'.hDisjPA S'.hEqs u v_ext ?_ ?_
      · intro w hw
        have hwg : w ≠ g.id := fun h => hg_ni (Finset.mem_union_left _ (h ▸ hw))
        simp [v_ext, Function.update_of_ne hwg, v0, solAuxVal_param S.hDisjPA S.hEqs u hw]
      · intro e he
        rcases List.mem_cons.mp he with rfl | hmem
        · simp only [evalAffEq, Finset.sum_insert h12, Finset.sum_pair hne, v_ext,
            Function.update_self, Function.update_of_ne hg_ne1.symm, Function.update_of_ne hg_ne2.symm, gv_z2]
          calc (boolToZ2 cop + v0 w₁ + v0 w₂) + (v0 w₁ + v0 w₂)
              = boolToZ2 cop + ((v0 w₁ + v0 w₁) + (v0 w₂ + v0 w₂)) := by abel
            _ = boolToZ2 cop := by simp [z2_add_self]
        · have hcongr : evalAffEq e v_ext = evalAffEq e v0 := by
            refine Finset.sum_congr rfl fun x hx => ?_
            have hne' : x ≠ g.id := fun h => hg_ni (h ▸ S.hEqs.hsub e hmem hx)
            simp [v_ext, Function.update_of_ne hne']
          rw [hcongr]; exact solAuxVal_eq S.hDisjPA S.hEqs u e hmem
    have hcongr_b : ∀ w ∈ insert g.id (S.params ∪ S.auxs),
        z2ToBool (solAuxVal S'.hDisjPA S'.hEqs u w) =
          Function.update (fun x => z2ToBool (v0 x)) g.id
            (g.op (evalAWire (fun x => z2ToBool (v0 x)) g.left)
                  (evalAWire (fun x => z2ToBool (v0 x)) g.right)) w := by
      intro w hw
      have hw' : w ∈ S'.params ∪ S'.auxs := by
        rcases Finset.mem_insert.mp hw with rfl | hm
        · exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
        · rcases Finset.mem_union.mp hm with hp | ha
          · exact Finset.mem_union_left _ hp
          · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem ha)
      rw [← hv_eq w hw']
      rcases Finset.mem_insert.mp hw with rfl | hm
      · simp only [v_ext, Function.update_self, gv_z2, hgl, hgr, evalAWire, hop]
        rw [z2ToBool_add, z2ToBool_add, z2ToBool_boolToZ2, Bool.xor_assoc]
      · have hwg : w ≠ g.id := fun h => hg_ni (h ▸ hm)
        simp [v_ext, Function.update_of_ne hwg]
    show xor S.outNeg (evalAWire (evalAcyc (fun w => z2ToBool (solAuxVal S'.hDisjPA S'.hEqs u w)) rest) S.outWire) =
      xor S.outNeg (evalAWire (evalAcyc (fun w => z2ToBool (v0 w)) S.acyc) S.outWire)
    congr 1
    cases how : S.outWire with
    | const b => rfl
    | wire x =>
        have hx : x ∈ acycFinalAvail (insert g.id (S.params ∪ S.auxs)) rest := by
          have := S.hOut x how; rwa [hacyc, acycFinalAvail] at this
        have := evalAcyc_congr hv_all.2.2.2 hcongr_b x hx
        simpa [hacyc, evalAcyc, evalAWire] using this
  · simp [applyMoveAff, size, hacyc]; omega
  · simp [applyMoveAff, hacyc]
  · unfold I
    congr 1
    ext w
    rw [mem_unpairedUsed_iff, mem_unpairedUsed_iff]
    simp only [applyMoveAff, wireUsed, List.mem_cons, exists_eq_or_imp, hacyc, acycReadSet,
      hgl, hgr, awireSet, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
    constructor
    · rintro ⟨hwp, hwnp, (hwg | heq) | hrest | hout⟩
      · rcases hwg with rfl | rfl | rfl
        · exact absurd (Finset.mem_union_left _ hwp) hg_ni
        · exact ⟨hwp, hwnp, Or.inr (Or.inl (Or.inl (Or.inl rfl)))⟩
        · exact ⟨hwp, hwnp, Or.inr (Or.inl (Or.inl (Or.inr rfl)))⟩
      · exact ⟨hwp, hwnp, Or.inl heq⟩
      · exact ⟨hwp, hwnp, Or.inr (Or.inl (Or.inr hrest))⟩
      · exact ⟨hwp, hwnp, Or.inr (Or.inr hout)⟩
    · rintro ⟨hwp, hwnp, heq | ((rfl | rfl) | hrest) | hout⟩
      · exact ⟨hwp, hwnp, Or.inl (Or.inr heq)⟩
      · exact ⟨hwp, hwnp, Or.inl (Or.inl (Or.inr (Or.inl rfl)))⟩
      · exact ⟨hwp, hwnp, Or.inl (Or.inl (Or.inr (Or.inr rfl)))⟩
      · exact ⟨hwp, hwnp, Or.inr (Or.inl hrest)⟩
      · exact ⟨hwp, hwnp, Or.inr (Or.inr hout)⟩

/-- Helper to delete a dead gate at list position from `gs` (preserves `AcycValid` & evaluation of all other wires!). -/
def eraseDeadAcyc (targetId : ℕ) : List AcycGate → List AcycGate
  | [] => []
  | g :: rest => if g.id = targetId then rest else g :: eraseDeadAcyc targetId rest

theorem eraseDeadAcyc_spec (avail : Finset ℕ) (targetId : ℕ) (gs : List AcycGate)
    (hv : AcycValid avail gs) (hmem : ∃ g ∈ gs, g.id = targetId)
    (hdead : ∀ g ∈ gs, g.id = targetId → targetId ∉ acycReadSet gs) :
    AcycValid avail (eraseDeadAcyc targetId gs) ∧
    (eraseDeadAcyc targetId gs).length + 1 = gs.length ∧
    acycReadSet (eraseDeadAcyc targetId gs) ⊆ acycReadSet gs ∧
    (∀ w ∈ acycFinalAvail avail gs, w ≠ targetId →
      w ∈ acycFinalAvail avail (eraseDeadAcyc targetId gs)) ∧
    (∀ (val : ℕ → Bool) (w : ℕ), w ≠ targetId →
      evalAcyc val (eraseDeadAcyc targetId gs) w = evalAcyc val gs w) := by
  induction gs generalizing avail with
  | nil => rcases hmem with ⟨g, hg, _⟩; cases hg
  | cons g rest ih =>
      rcases hv with ⟨hg_ni, hgl, hgr, hrest⟩
      by_cases heq : g.id = targetId
      · subst heq
        have hnot_rest : g.id ∉ acycReadSet rest := by
          have h := hdead g List.mem_cons_self rfl
          intro hr; exact h (by simp [acycReadSet, hr])
        -- Since g.id is never read in rest, AcycValid avail rest holds!
        have hv_drop : ∀ (a : Finset ℕ) (l : List AcycGate),
            AcycValid (insert g.id a) l → g.id ∉ acycReadSet l →
            AcycValid a l ∧
            (∀ w ∈ acycFinalAvail (insert g.id a) l, w ≠ g.id → w ∈ acycFinalAvail a l) ∧
            (∀ (val : ℕ → Bool) (gv : Bool) (w : ℕ), w ≠ g.id →
              evalAcyc val l w = evalAcyc (Function.update val g.id gv) l w) := by
          intro a l
          induction l generalizing a with
          | nil =>
              intro _ _
              refine ⟨trivial, fun w hw hne => by
                simp only [acycFinalAvail, Finset.mem_insert] at hw
                exact hw.resolve_left hne, fun val gv w hne => by
                simp [evalAcyc, Function.update_of_ne hne]⟩
          | cons h tl ihl =>
              rintro ⟨hni, hl, hr, htl⟩ hnr
              have hnr_l : g.id ∉ awireSet h.left := fun m => hnr (by simp [acycReadSet, m])
              have hnr_r : g.id ∉ awireSet h.right := fun m => hnr (by simp [acycReadSet, m])
              have hnr_tl : g.id ∉ acycReadSet tl := fun m => hnr (by simp [acycReadSet, m])
              have hne_hg : h.id ≠ g.id := fun e => hni (Finset.mem_insert.mpr (Or.inl e))
              have hswap : insert h.id (insert g.id a) = insert g.id (insert h.id a) := Finset.insert_comm _ _ _
              obtain ⟨h1, h2, h3⟩ := ihl (insert h.id a) (hswap ▸ htl) hnr_tl
              refine ⟨⟨fun m => hni (Finset.mem_insert_of_mem m), ?_, ?_, h1⟩, ?_, ?_⟩
              · intro x hx
                rcases Finset.mem_insert.mp (hl x hx) with rfl | ma
                · exact absurd (by simp [hx, awireSet]) hnr_l
                · exact ma
              · intro x hx
                rcases Finset.mem_insert.mp (hr x hx) with rfl | ma
                · exact absurd (by simp [hx, awireSet]) hnr_r
                · exact ma
              · intro w hw hne
                exact h2 w (by simpa [acycFinalAvail, hswap] using hw) hne
              · intro val gv w hne
                have hl_eq : evalAWire val h.left = evalAWire (Function.update val g.id gv) h.left := by
                  cases hh : h.left with
                  | const _ => rfl
                  | wire lx =>
                      have hne' : lx ≠ g.id := fun e => hnr_l (by simp [hh, awireSet, e])
                      simp [evalAWire, Function.update_of_ne hne']
                have hr_eq : evalAWire val h.right = evalAWire (Function.update val g.id gv) h.right := by
                  cases hh : h.right with
                  | const _ => rfl
                  | wire rx =>
                      have hne' : rx ≠ g.id := fun e => hnr_r (by simp [hh, awireSet, e])
                      simp [evalAWire, Function.update_of_ne hne']
                simp only [evalAcyc, hl_eq, hr_eq]
                rw [h3 _ gv w hne, Function.update_comm hne_hg.symm]
        obtain ⟨hv1, hv2, hv3⟩ := hv_drop avail rest hrest hnot_rest
        refine ⟨by simpa [eraseDeadAcyc] using hv1, by simp [eraseDeadAcyc], ?_, ?_, ?_⟩
        · simp only [eraseDeadAcyc, ite_true]
          intro x hx; simp [acycReadSet, hx]
        · intro w hw hne; simp only [eraseDeadAcyc, ite_true]
          exact hv2 w hw hne
        · intro val w hne; simp only [eraseDeadAcyc, ite_true, evalAcyc]
          exact hv3 val _ w hne
      · have hmem_rest : ∃ g' ∈ rest, g'.id = targetId := by
          rcases hmem with ⟨g', hg', hid⟩
          rcases List.mem_cons.mp hg' with rfl | hr
          · exact absurd hid heq
          · exact ⟨g', hr, hid⟩
        have hdead_rest : ∀ g' ∈ rest, g'.id = targetId → targetId ∉ acycReadSet rest := by
          intro g' hg' hid hr
          exact hdead g' (List.mem_cons_of_mem g hg') hid (by simp [acycReadSet, hr])
        obtain ⟨h1, h2, h3, h4, h5⟩ := ih (insert g.id avail) hrest hmem_rest hdead_rest
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · simp only [eraseDeadAcyc, heq, ite_false]
          exact ⟨hg_ni, hgl, hgr, h1⟩
        · simp only [eraseDeadAcyc, heq, ite_false, List.length_cons]; omega
        · simp only [eraseDeadAcyc, heq, ite_false, acycReadSet]
          intro x hx
          simp only [Finset.mem_union] at hx ⊢
          rcases hx with hlr | hr
          · exact Or.inl hlr
          · exact Or.inr (h3 hr)
        · intro w hw hne
          simp only [eraseDeadAcyc, heq, ite_false, acycFinalAvail] at hw ⊢
          exact h4 w hw hne
        · intro val w hne
          simp only [eraseDeadAcyc, heq, ite_false, evalAcyc]
          exact h5 _ w hne

/-- **Primitive 3 (`applyD2a`):** Delete a dead non-output gate `g ∈ S.acyc` (`g.id ∉ acycReadSet S.acyc`
and `S.outWire ≠ .wire g.id`), giving `size' = S.size - 1`, `I' ≤ S.I`! -/
def applyD2a {n : ℕ} (S : FairState n) (targetId : ℕ)
    (hmem : ∃ g ∈ S.acyc, g.id = targetId)
    (hdead : targetId ∉ acycReadSet S.acyc)
    (hnotout : S.outWire ≠ .wire targetId) : FairState n :=
  have hsp := eraseDeadAcyc_spec (S.params ∪ S.auxs) targetId S.acyc S.hAcyc hmem (fun _ _ _ => hdead)
  { params := S.params
    auxs := S.auxs
    pairs := S.pairs
    eqs := S.eqs
    acyc := eraseDeadAcyc targetId S.acyc
    outWire := S.outWire
    outNeg := S.outNeg
    phiConst := S.phiConst
    phiCol := S.phiCol
    hDisjPA := S.hDisjPA
    hPairs := S.hPairs
    hEqs := S.hEqs
    hAcyc := hsp.1
    hOut := by
      intro w hw
      have hne : w ≠ targetId := fun h => hnotout (h ▸ hw)
      exact hsp.2.2.2.1 w (S.hOut w hw) hne
    hPhiInj := S.hPhiInj }

theorem applyD2a_spec {n : ℕ} {f : (Fin n → Bool) → Bool}
    (S : FairState n) (hcomp : S.Computes f) (targetId : ℕ)
    (hmem : ∃ g ∈ S.acyc, g.id = targetId)
    (hdead : targetId ∉ acycReadSet S.acyc)
    (hnotout : S.outWire ≠ .wire targetId) :
    let S' := S.applyD2a targetId hmem hdead hnotout
    S'.Computes f ∧ S'.size + 1 = S.size ∧ S'.activeDim = S.activeDim ∧
    S'.pairs = S.pairs ∧ S'.I ≤ S.I := by
  let S' := S.applyD2a targetId hmem hdead hnotout
  have hsp := eraseDeadAcyc_spec (S.params ∪ S.auxs) targetId S.acyc S.hAcyc hmem (fun _ _ _ => hdead)
  refine ⟨?_, ?_, rfl, rfl, ?_⟩
  · intro u hu
    have hphi_eq : S'.phiMap u = S.phiMap u := rfl
    change S'.eval u = f (z2VecToBool (S'.phiMap u))
    rw [hphi_eq, ← hcomp u hu]
    show xor S.outNeg (evalAWire (evalAcyc (fun w => z2ToBool (solAuxVal S.hDisjPA S.hEqs u w))
      (eraseDeadAcyc targetId S.acyc)) S.outWire) = _
    congr 1
    cases how : S.outWire with
    | const b => rfl
    | wire w =>
        have hne : w ≠ targetId := fun h => hnotout (h ▸ how)
        exact hsp.2.2.2.2 _ w hne
  · simp [applyD2a, size]; omega
  · refine Finset.card_le_card fun w hw => ?_
    rw [mem_unpairedUsed_iff] at hw ⊢
    rcases hw with ⟨hwp, hwnp, heq | hread | hout⟩
    · exact ⟨hwp, hwnp, Or.inl heq⟩
    · exact ⟨hwp, hwnp, Or.inr (Or.inl (hsp.2.2.1 hread))⟩
    · exact ⟨hwp, hwnp, Or.inr (Or.inr hout)⟩

/-- Helper: drop `v ∈ avail` with `v ∉ acycReadSet gs` from `avail` in `AcycValid` and `acycFinalAvail`. -/
theorem acycValid_erase_unused {avail : Finset ℕ} {v : ℕ} {gs : List AcycGate}
    (hv : AcycValid avail gs) (hv_mem : v ∈ avail) (hnot : v ∉ acycReadSet gs) :
    AcycValid (avail.erase v) gs ∧
    (∀ w ∈ acycFinalAvail avail gs, w ≠ v → w ∈ acycFinalAvail (avail.erase v) gs) ∧
    (∀ (val₁ val₂ : ℕ → Bool), (∀ x ∈ avail.erase v, val₁ x = val₂ x) →
      ∀ w ∈ acycFinalAvail avail gs, w ≠ v → evalAcyc val₁ gs w = evalAcyc val₂ gs w) := by
  induction gs generalizing avail with
  | nil =>
      refine ⟨trivial, fun w hw hne => Finset.mem_erase.mpr ⟨hne, hw⟩,
        fun val₁ val₂ h w hw hne => h w (Finset.mem_erase.mpr ⟨hne, hw⟩)⟩
  | cons g rest ih =>
      rcases hv with ⟨hg_ni, hgl, hgr, hrest⟩
      have hnl : v ∉ awireSet g.left := fun m => hnot (by simp [acycReadSet, m])
      have hnr : v ∉ awireSet g.right := fun m => hnot (by simp [acycReadSet, m])
      have hnrest : v ∉ acycReadSet rest := fun m => hnot (by simp [acycReadSet, m])
      have hne_gv : g.id ≠ v := fun h => hg_ni (h ▸ hv_mem)
      have hcomm : (insert g.id avail).erase v = insert g.id (avail.erase v) := by
        ext x; simp only [Finset.mem_erase, Finset.mem_insert]; constructor
        · rintro ⟨hxv, rfl | hx⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hxv, hx⟩
        · rintro (rfl | ⟨hxv, hx⟩)
          · exact ⟨hne_gv, Or.inl rfl⟩
          · exact ⟨hxv, Or.inr hx⟩
      obtain ⟨h1, h2, h3⟩ := ih hrest (Finset.mem_insert_of_mem hv_mem) hnrest
      rw [hcomm] at h1 h2
      refine ⟨⟨fun hm => hg_ni (Finset.mem_of_mem_erase hm), ?_, ?_, h1⟩, ?_, ?_⟩
      · intro x hx
        have hxv : x ≠ v := fun h => hnl (by simp [hx, awireSet, h])
        exact Finset.mem_erase.mpr ⟨hxv, hgl x hx⟩
      · intro x hx
        have hxv : x ≠ v := fun h => hnr (by simp [hx, awireSet, h])
        exact Finset.mem_erase.mpr ⟨hxv, hgr x hx⟩
      · intro w hw hne; exact h2 w hw hne
      · intro val₁ val₂ heq w hw hne
        have hl_eq : evalAWire val₁ g.left = evalAWire val₂ g.left := by
          cases hh : g.left with
          | const _ => rfl
          | wire lx =>
              have hne' : lx ≠ v := fun h => hnl (by simp [hh, awireSet, h])
              exact heq lx (Finset.mem_erase.mpr ⟨hne', hgl lx hh⟩)
        have hr_eq : evalAWire val₁ g.right = evalAWire val₂ g.right := by
          cases hh : g.right with
          | const _ => rfl
          | wire rx =>
              have hne' : rx ≠ v := fun h => hnr (by simp [hh, awireSet, h])
              exact heq rx (Finset.mem_erase.mpr ⟨hne', hgr rx hh⟩)
        simp only [evalAcyc, hl_eq, hr_eq]
        refine h3 _ _ (fun x hx => ?_) w hw hne
        rw [hcomm] at hx
        rcases Finset.mem_insert.mp hx with rfl | hxm
        · simp
        · by_cases hxg : x = g.id
          · subst hxg; simp
          · simp [Function.update_of_ne hxg, heq x hxm]

/-- Helper: exact characterization of membership in `l.eraseIdx i.val`. -/
theorem mem_eraseIdx_imp_mem {α : Type*} {l : List α} {i : ℕ} {x : α}
    (hx : x ∈ l.eraseIdx i) : x ∈ l :=
  List.mem_of_mem_eraseIdx hx

theorem mem_eraseIdx_iff_exists_ne {α : Type*} {l : List α} (i : Fin l.length) {x : α} :
    x ∈ l.eraseIdx i.val ↔ ∃ j : Fin l.length, j ≠ i ∧ l[j] = x := by
  have hlen : (l.eraseIdx i.val).length = l.length - 1 := List.length_eraseIdx_of_lt i.isLt
  constructor
  · intro hx
    obtain ⟨k, hk_lt, hk_eq⟩ := List.mem_iff_getElem.mp hx
    rw [List.getElem_eraseIdx] at hk_eq
    by_cases hki : k < i.val
    · simp only [hki, dite_true] at hk_eq
      exact ⟨⟨k, by omega⟩, Fin.ne_of_val_ne (by dsimp; omega), hk_eq⟩
    · simp only [hki, dite_false] at hk_eq
      exact ⟨⟨k + 1, by omega⟩, Fin.ne_of_val_ne (by dsimp; omega), hk_eq⟩
  · rintro ⟨j, hji, rfl⟩
    by_cases hlt : j.val < i.val
    · refine List.mem_iff_getElem.mpr ⟨j.val, by omega, ?_⟩
      rw [List.getElem_eraseIdx]; simp [hlt]
    · have hgt : i.val < j.val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Fin.val_ne_of_ne hji).symm
      refine List.mem_iff_getElem.mpr ⟨j.val - 1, by omega, ?_⟩
      rw [List.getElem_eraseIdx]
      have hnl : ¬ (j.val - 1 < i.val) := by omega
      simp only [hnl, dite_false]
      have hsub1 : j.val - 1 + 1 = j.val := by omega
      simp [hsub1]

/-- **Primitive 4 (`applyD2b`):** Delete a dead auxiliary variable `v ∈ S.auxs` (`S.outWire ≠ .wire v`,
`v ∉ acycReadSet S.acyc`) that appears ONLY in equation `eqs[i]` (`v ∈ eqs[i].vars`, and
`∀ j ≠ i, v ∉ eqs[j].vars`)! Gives `size' = S.size - 1`, `I' ≤ S.I`! -/
def applyD2b {n : ℕ} (S : FairState n) (v : ℕ) (hv : v ∈ S.auxs)
    (i : Fin S.eqs.length) (hv_in : v ∈ (S.eqs[i]).vars)
    (hv_only : ∀ j : Fin S.eqs.length, j ≠ i → v ∉ (S.eqs[j]).vars)
    (hdead : v ∉ acycReadSet S.acyc)
    (hnotout : S.outWire ≠ .wire v) : FairState n :=
  have hv_np : v ∉ S.params := Finset.disjoint_right.mp S.hDisjPA hv
  have hunion : S.params ∪ S.auxs.erase v = (S.params ∪ S.auxs).erase v := by
    ext x; simp only [Finset.mem_union, Finset.mem_erase]
    constructor
    · rintro (hp | ⟨hne, ha⟩)
      · exact ⟨fun h => hv_np (h ▸ hp), Or.inl hp⟩
      · exact ⟨hne, Or.inr ha⟩
    · rintro ⟨hne, hp | ha⟩
      · exact Or.inl hp
      · exact Or.inr ⟨hne, ha⟩
  have hac := acycValid_erase_unused S.hAcyc (Finset.mem_union_right _ hv) hdead
  have hnot_in_rest : ∀ e ∈ S.eqs.eraseIdx i.val, v ∉ e.vars := by
    intro e he
    obtain ⟨j, hji, rfl⟩ := (mem_eraseIdx_iff_exists_ne i).mp he
    exact hv_only j hji
  { params := S.params
    auxs := S.auxs.erase v
    pairs := S.pairs
    eqs := S.eqs.eraseIdx i.val
    acyc := S.acyc
    outWire := S.outWire
    outNeg := S.outNeg
    phiConst := S.phiConst
    phiCol := S.phiCol
    hDisjPA := Finset.disjoint_of_subset_right (Finset.erase_subset v S.auxs) S.hDisjPA
    hPairs := S.hPairs
    hEqs :=
      { hlen := by
          rw [List.length_eraseIdx_of_lt i.isLt, S.hEqs.hlen, Finset.card_erase_of_mem hv]
        hsub := by
          intro e he x hx
          have hmem := mem_eraseIdx_imp_mem he
          have hxv : x ≠ v := fun h => hnot_in_rest e he (h ▸ hx)
          rw [hunion]; exact Finset.mem_erase.mpr ⟨hxv, S.hEqs.hsub e hmem hx⟩
        hwt := fun e he => S.hEqs.hwt e (mem_eraseIdx_imp_mem he)
        hFair := by
          intro val hpar heqs0 w hw
          let vval : ZMod 2 := ∑ x ∈ (S.eqs[i]).vars.erase v, val x
          let val' := Function.update val v vval
          have hpar' : ∀ x ∈ S.params, val' x = 0 := by
            intro x hx
            have hne : x ≠ v := fun h => hv_np (h ▸ hx)
            simp [val', Function.update_of_ne hne, hpar x hx]
          have heqs' : ∀ e ∈ S.eqs, evalAffEq e val' = 0 := by
            intro e he
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
            let jf : Fin S.eqs.length := ⟨j, hj⟩
            by_cases hji : jf = i
            · subst hji
              change evalAffEq (S.eqs[jf]) val' = 0
              unfold evalAffEq
              rw [← Finset.add_sum_erase (S.eqs[jf]).vars val' hv_in]
              have hself : val' v = vval := Function.update_self v vval val
              have hcongr : (∑ x ∈ (S.eqs[jf]).vars.erase v, val' x) = vval :=
                Finset.sum_congr rfl fun x hx => Function.update_of_ne (Finset.ne_of_mem_erase hx) _ _
              rw [hself, hcongr, z2_add_self]
            · have hmem_er : S.eqs[jf] ∈ S.eqs.eraseIdx i.val :=
                (mem_eraseIdx_iff_exists_ne i).mpr ⟨jf, hji, rfl⟩
              have hnv : v ∉ (S.eqs[jf]).vars := hv_only jf hji
              have hcongr : evalAffEq (S.eqs[jf]) val' = evalAffEq (S.eqs[jf]) val := by
                refine Finset.sum_congr rfl fun x hx => ?_
                have hxv : x ≠ v := fun h => hnv (h ▸ hx)
                exact Function.update_of_ne hxv _ _
              change evalAffEq (S.eqs[jf]) val' = 0
              rw [hcongr]; exact heqs0 _ hmem_er
          have h0 := S.hEqs.hFair val' hpar' heqs' w (Finset.mem_of_mem_erase hw)
          have hupd : val' w = val w := Function.update_of_ne (Finset.ne_of_mem_erase hw) vval val
          exact hupd.symm.trans h0 }
    hAcyc := hunion.symm ▸ hac.1
    hOut := by
      intro w hw
      have hne : w ≠ v := fun h => hnotout (h ▸ hw)
      rw [hunion]; exact hac.2.1 w (S.hOut w hw) hne
    hPhiInj := S.hPhiInj }

theorem applyD2b_spec {n : ℕ} {f : (Fin n → Bool) → Bool}
    (S : FairState n) (hcomp : S.Computes f) (v : ℕ) (hv : v ∈ S.auxs)
    (i : Fin S.eqs.length) (hv_in : v ∈ (S.eqs[i]).vars)
    (hv_only : ∀ j : Fin S.eqs.length, j ≠ i → v ∉ (S.eqs[j]).vars)
    (hdead : v ∉ acycReadSet S.acyc)
    (hnotout : S.outWire ≠ .wire v) :
    let S' := S.applyD2b v hv i hv_in hv_only hdead hnotout
    S'.Computes f ∧ S'.size + 1 = S.size ∧ S'.activeDim = S.activeDim ∧
    S'.pairs = S.pairs ∧ S'.I ≤ S.I := by
  let S' := S.applyD2b v hv i hv_in hv_only hdead hnotout
  have hv_np : v ∉ S.params := Finset.disjoint_right.mp S.hDisjPA hv
  have hunion : S.params ∪ S.auxs.erase v = (S.params ∪ S.auxs).erase v := by
    ext x; simp only [Finset.mem_union, Finset.mem_erase]
    constructor
    · rintro (hp | ⟨hne, ha⟩)
      · exact ⟨fun h => hv_np (h ▸ hp), Or.inl hp⟩
      · exact ⟨hne, Or.inr ha⟩
    · rintro ⟨hne, hp | ha⟩
      · exact Or.inl hp
      · exact Or.inr ⟨hne, ha⟩
  have hac := acycValid_erase_unused S.hAcyc (Finset.mem_union_right _ hv) hdead
  refine ⟨?_, ?_, rfl, rfl, ?_⟩
  · intro u hu
    have hphi_eq : S'.phiMap u = S.phiMap u := rfl
    change S'.eval u = f (z2VecToBool (S'.phiMap u))
    rw [hphi_eq, ← hcomp u hu]
    have hsol_agree : ∀ x ∈ (S.params ∪ S.auxs).erase v,
        solAuxVal S'.hDisjPA S'.hEqs u x = solAuxVal S.hDisjPA S.hEqs u x := by
      have huniq := solAuxVal_unique S'.hDisjPA S'.hEqs u (solAuxVal S.hDisjPA S.hEqs u)
        (fun w hw => solAuxVal_param S.hDisjPA S.hEqs u hw)
        (fun e he => solAuxVal_eq S.hDisjPA S.hEqs u e (mem_eraseIdx_imp_mem he))
      intro x hx
      exact (huniq x (hunion.symm ▸ hx)).symm
    show xor S.outNeg (evalAWire (evalAcyc (fun w => z2ToBool (solAuxVal S'.hDisjPA S'.hEqs u w))
      S.acyc) S.outWire) =
      xor S.outNeg (evalAWire (evalAcyc (fun w => z2ToBool (solAuxVal S.hDisjPA S.hEqs u w))
        S.acyc) S.outWire)
    congr 1
    cases how : S.outWire with
    | const b => rfl
    | wire w =>
        have hne : w ≠ v := fun h => hnotout (h ▸ how)
        exact hac.2.2 _ _ (fun x hx => by simp [hsol_agree x hx]) w (S.hOut w how) hne
  · simp only [applyD2b, size, List.length_eraseIdx_of_lt i.isLt]
    have hpos : 0 < S.eqs.length := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
    omega
  · refine Finset.card_le_card fun w hw => ?_
    rw [mem_unpairedUsed_iff] at hw ⊢
    rcases hw with ⟨hwp, hwnp, ⟨e, he, hwe⟩ | hread | hout⟩
    · exact ⟨hwp, hwnp, Or.inl ⟨e, mem_eraseIdx_imp_mem he, hwe⟩⟩
    · exact ⟨hwp, hwnp, Or.inr (Or.inl hread)⟩
    · exact ⟨hwp, hwnp, Or.inr (Or.inr hout)⟩

/-- Helper: substitute wire `v ↦ sv` (`sv` in `src` or constant) directly into an `AcycGate` list
via `simplifyAcyc`, deleting `v` from `avail` (with `src = avail.erase v`)! -/
theorem applySubstWireAcyc {avail : Finset ℕ} {v : ℕ} {sv : SymVal} {gs : List AcycGate}
    (hv : AcycValid avail gs) (hv_mem : v ∈ avail)
    (hsv : ∀ u neg, sv = .lit u neg → u ∈ avail.erase v) :
    let env := Function.update idEnv v sv
    let res := simplifyAcyc env gs
    AcycValid (avail.erase v) res.1 ∧
    res.1.length ≤ gs.length ∧
    EnvMapsTo (acycFinalAvail avail gs) (acycFinalAvail (avail.erase v) res.1) res.2 ∧
    (∀ (valOrig valNew : ℕ → Bool),
      (∀ x ∈ avail.erase v, valOrig x = valNew x) →
      valOrig v = sv.eval valNew →
      ∀ w ∈ acycFinalAvail avail gs,
        evalAcyc valOrig gs w = (res.2 w).eval (evalAcyc valNew res.1)) := by
  intro env res
  have henv : EnvMapsTo avail (avail.erase v) env := by
    intro w hw u neg hwu
    by_cases hwv : w = v
    · subst hwv; simp only [env, Function.update_self] at hwu; exact hsv u neg hwu
    · simp only [env, Function.update_of_ne hwv, idEnv] at hwu
      injection hwu with hu _; subst hu; exact Finset.mem_erase.mpr ⟨hwv, hw⟩
  have hdisj : ∀ g ∈ gs, g.id ∉ avail.erase v :=
    fun g hg hm => acycValid_not_mem_rest_id hv (Finset.mem_of_mem_erase hm) g hg rfl
  have hv_res := simplifyAcyc_valid_and_env avail (avail.erase v) env gs hv henv hdisj
  refine ⟨hv_res.1, simplifyAcyc_length_le env gs, hv_res.2.1, ?_⟩
  intro valOrig valNew hagree hv_eq
  refine simplifyAcyc_sound avail (avail.erase v) env gs valOrig valNew hv henv hdisj ?_
  intro w hw
  by_cases hwv : w = v
  · subst hwv; simp only [env, Function.update_self]; exact hv_eq
  · simp only [env, Function.update_of_ne hwv, idEnv, SymVal.eval, Bool.false_xor]
    exact hagree w (Finset.mem_erase.mpr ⟨hwv, hw⟩)

/-- If `env p = .lit p false` and `p` is read in `gs` (with no gate ID equal to `p`), then
`simplifyAcyc env gs` EITHER deletes at least one gate OR preserves `p ∈ acycReadSet`! -/
theorem simplifyAcyc_keep_preserves_read {env : ℕ → SymVal} {gs : List AcycGate} {p : ℕ}
    (hp_id : env p = .lit p false) (hnot_gid : ∀ g ∈ gs, g.id ≠ p)
    (hread : p ∈ acycReadSet gs) :
    (simplifyAcyc env gs).1.length < gs.length ∨ p ∈ acycReadSet (simplifyAcyc env gs).1 := by
  induction gs generalizing env with
  | nil => simp [acycReadSet] at hread
  | cons g rest ih =>
      have hgp : g.id ≠ p := hnot_gid g List.mem_cons_self
      have hrest_gid : ∀ g' ∈ rest, g'.id ≠ p := fun g' hg' => hnot_gid g' (List.mem_cons_of_mem g hg')
      simp only [simplifyAcyc]
      cases hstep : simplifyOneGate env g with
      | elim sv =>
          left
          have := simplifyAcyc_length_le (Function.update env g.id sv) rest
          simp only [List.length_cons]; omega
      | keep g' =>
          obtain ⟨_, w₁, w₂, neg₁, neg₂, hrl, hrr, _, hgl', hgr', _, _⟩ :=
            simplifyOneGate_keep_spec env g g' hstep
          simp only [acycReadSet, Finset.mem_union] at hread
          rcases hread with (hl | hr) | hrest
          · right
            cases h : g.left with
            | const _ => simp [h, awireSet] at hl
            | wire lx =>
                simp [h, awireSet] at hl; subst hl
                simp [h, resolveAWire, hp_id] at hrl
                rcases hrl with ⟨rfl, _⟩
                simp [acycReadSet, hgl', awireSet]
          · right
            cases h : g.right with
            | const _ => simp [h, awireSet] at hr
            | wire rx =>
                simp [h, awireSet] at hr; subst hr
                simp [h, resolveAWire, hp_id] at hrr
                rcases hrr with ⟨rfl, _⟩
                simp [acycReadSet, hgr', awireSet]
          · have hp' : Function.update env g.id (.lit g.id false) p = .lit p false := by
              rw [Function.update_of_ne hgp.symm, hp_id]
            rcases ih hp' hrest_gid hrest with hlt | hmem
            · left; simp only [List.length_cons]; omega
            · right; simp [acycReadSet, hmem]

/-- Core helper for `applyD3` parameterized explicitly by `otherOpt : Option ℕ` (`none` for
`e₀.vars = {v}`, `some w` for `e₀.vars = {v, w}`). -/
def applyD3Core {n : ℕ} (S : FairState n) (i : Fin S.eqs.length)
    (v : ℕ) (hv_aux : v ∈ S.auxs) (hv_in : v ∈ (S.eqs[i]).vars)
    (otherOpt : Option ℕ)
    (hother : match otherOpt with
      | none => (S.eqs[i]).vars = {v}
      | some w => w ≠ v ∧ (S.eqs[i]).vars = {v, w}) :
    { S' : FairState n //
      (∀ f, S.Computes f → S'.Computes f) ∧
      S'.params = S.params ∧ S'.pairs = S.pairs ∧ S'.activeDim = S.activeDim ∧
      S'.eqs.length + 1 = S.eqs.length ∧ S'.acyc.length ≤ S.acyc.length ∧
      S'.size + 1 ≤ S.size ∧ S'.I ≤ S.I ∧
      (∀ j : Fin S.eqs.length, j ≠ i →
        ∃ e' ∈ S'.eqs,
          e'.vars.card ≤ (S.eqs[j]).vars.card ∧
          (∀ p, p ∉ (S.eqs[i]).vars → (p ∈ e'.vars ↔ p ∈ (S.eqs[j]).vars))) ∧
      (∀ p ∈ S.params, p ∉ (S.eqs[i]).vars → p ∉ acycReadSet S.acyc → S.outWire ≠ .wire p →
        p ∉ acycReadSet S'.acyc ∧ S'.outWire ≠ .wire p) ∧
      (∀ p, p ∉ (S.eqs[i]).vars → ∀ e' ∈ S'.eqs, p ∈ e'.vars →
        ∃ j : Fin S.eqs.length, j ≠ i ∧ p ∈ (S.eqs[j]).vars) ∧
      (∀ p ∈ S.params, p ∈ acycReadSet S.acyc → p ∉ (S.eqs[i]).vars →
        (S'.acyc.length < S.acyc.length ∨ p ∈ acycReadSet S'.acyc)) ∧
      (∀ p, p ∉ (S.eqs[i]).vars →
        (∀ j₁ j₂ : Fin S.eqs.length, p ∈ (S.eqs[j₁]).vars → p ∈ (S.eqs[j₂]).vars → j₁ = j₂) →
        ∀ m₁ m₂ : Fin S'.eqs.length, p ∈ (S'.eqs[m₁]).vars → p ∈ (S'.eqs[m₂]).vars → m₁ = m₂) } := by
  let e₀ := S.eqs[i]
  have he₀_mem : e₀ ∈ S.eqs := List.getElem_mem i.isLt
  have hv_np : v ∉ S.params := Finset.disjoint_right.mp S.hDisjPA hv_aux
  have hunion : S.params ∪ S.auxs.erase v = (S.params ∪ S.auxs).erase v := by
    ext x; simp only [Finset.mem_union, Finset.mem_erase]
    constructor
    · rintro (hp | ⟨hne, ha⟩)
      · exact ⟨fun h => hv_np (h ▸ hp), Or.inl hp⟩
      · exact ⟨hne, Or.inr ha⟩
    · rintro ⟨hne, hp | ha⟩
      · exact Or.inl hp
      · exact Or.inr ⟨hne, ha⟩
  let substEq : AffEq → AffEq :=
    match otherOpt with
    | none => substAffEqConst v e₀.rhs
    | some w => substAffEqLit v w e₀.rhs
  let sv : SymVal :=
    match otherOpt with
    | none => .const (z2ToBool e₀.rhs)
    | some w => .lit w (z2ToBool e₀.rhs)
  have hother_w : ∀ w, otherOpt = some w → w ∈ e₀.vars ∧ w ≠ v ∧ e₀.vars = {v, w} ∧ w ∈ (S.params ∪ S.auxs).erase v := by
    intro w hw; subst hw
    rcases hother with ⟨hwne, hveq⟩
    have hw_in : w ∈ e₀.vars := by change w ∈ (S.eqs[i]).vars; rw [hveq]; simp
    exact ⟨hw_in, hwne, hveq, Finset.mem_erase.mpr ⟨hwne, S.hEqs.hsub e₀ he₀_mem hw_in⟩⟩
  have hsv_maps : ∀ u neg, sv = .lit u neg → u ∈ (S.params ∪ S.auxs).erase v := by
    cases otherOpt with
    | none => intro u neg h; simp [sv] at h
    | some w =>
        intro u neg h; simp only [sv] at h; injection h with hu _; subst hu
        exact (hother_w w rfl).2.2.2
  have hsv_in_e0 : ∀ u neg, sv = .lit u neg → u ∈ e₀.vars := by
    cases otherOpt with
    | none => intro u neg h; simp [sv] at h
    | some w =>
        intro u neg h; simp only [sv] at h; injection h with hu _; subst hu
        exact (hother_w w rfl).1
  let eqs' := (S.eqs.eraseIdx i.val).map substEq
  let env := Function.update idEnv v sv
  let acycRes := simplifyAcyc env S.acyc
  let out' := mapOutByEnv acycRes.2 S.outWire S.outNeg
  have hac := applySubstWireAcyc S.hAcyc (Finset.mem_union_right _ hv_aux) hsv_maps
  let vvalSat (val : ℕ → ZMod 2) : ZMod 2 := Option.elim otherOpt e₀.rhs (fun w => val w + e₀.rhs)
  let vvalHom (val : ℕ → ZMod 2) : ZMod 2 := Option.elim otherOpt 0 val
  have hsubst_sat : ∀ (val : ℕ → ZMod 2),
      evalAffEq e₀ (Function.update val v (vvalSat val)) = e₀.rhs ∧
      (∀ e, evalAffEq (substEq e) val = (substEq e).rhs ↔
        evalAffEq e (Function.update val v (vvalSat val)) = e.rhs) := by
    cases otherOpt with
    | none =>
        intro val
        refine ⟨?_, fun e => substAffEqConst_sat v e₀.rhs e val⟩
        have hv1 : e₀.vars = {v} := hother
        simp [evalAffEq, hv1, vvalSat]
    | some w =>
        intro val
        obtain ⟨_, hwne, hveq, _⟩ := hother_w w rfl
        refine ⟨?_, fun e => substAffEqLit_sat v w e₀.rhs e val hwne⟩
        simp only [evalAffEq, hveq, Finset.sum_pair hwne.symm, Function.update_self,
          Function.update_of_ne hwne, vvalSat, Option.elim_some]
        calc (val w + e₀.rhs) + val w = e₀.rhs + (val w + val w) := by abel
          _ = e₀.rhs := by rw [z2_add_self, add_zero]
  have hsubst_hom : ∀ (val : ℕ → ZMod 2),
      evalAffEq e₀ (Function.update val v (vvalHom val)) = 0 ∧
      (∀ e, evalAffEq (substEq e) val = 0 ↔
        evalAffEq e (Function.update val v (vvalHom val)) = 0) := by
    cases otherOpt with
    | none =>
        intro val
        have hv1 : e₀.vars = {v} := hother
        refine ⟨by simp [evalAffEq, hv1, vvalHom], fun e => ?_⟩
        have h1 := substAffEqConst_eval v 0 e val
        unfold substAffEqConst at h1
        by_cases hve : v ∈ e.vars
        · simp only [hve, ite_true, add_zero] at h1
          have hsame : evalAffEq (substEq e) val = evalAffEq ⟨e.vars.erase v, e.rhs⟩ val := by
            simp [substEq, substAffEqConst, hve, evalAffEq]
          rw [hsame, h1]; rfl
        · simp only [hve, ite_false, add_zero] at h1
          have hsame : evalAffEq (substEq e) val = evalAffEq e val := by
            simp [substEq, substAffEqConst, hve]
          rw [hsame, h1]; rfl
    | some w =>
        intro val
        obtain ⟨_, hwne, hveq, _⟩ := hother_w w rfl
        refine ⟨by simp [evalAffEq, hveq, Finset.sum_pair hwne.symm, Function.update_of_ne hwne, vvalHom, z2_add_self], fun e => ?_⟩
        have h1 := substAffEqLit_eval v w 0 e val hwne
        unfold substAffEqLit at h1
        by_cases hve : v ∈ e.vars
        · simp only [hve, ite_true, add_zero] at h1
          have hsame : evalAffEq (substEq e) val = evalAffEq ⟨symmDiff (e.vars.erase v) {w}, e.rhs⟩ val := by
            simp [substEq, substAffEqLit, hve, evalAffEq]
          rw [hsame, h1]; rfl
        · simp only [hve, ite_false, add_zero] at h1
          have hsame : evalAffEq (substEq e) val = evalAffEq e val := by
            simp [substEq, substAffEqLit, hve]
          rw [hsame, h1]; rfl
  have hsubst_vars : ∀ e ∈ S.eqs, (substEq e).vars ⊆ S.params ∪ S.auxs.erase v := by
    cases otherOpt with
    | none =>
        intro e he x hx; rw [hunion]
        have h1 := substAffEqConst_vars_subset v e₀.rhs e hx
        exact Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase h1, S.hEqs.hsub e he (Finset.mem_of_mem_erase h1)⟩
    | some w =>
        intro e he x hx; rw [hunion]
        obtain ⟨_, hwne, _, hw_er⟩ := hother_w w rfl
        have h1 := substAffEqLit_vars_subset v w e₀.rhs e hwne hx
        rcases Finset.mem_insert.mp h1 with rfl | h2
        · exact hw_er
        · exact Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase h2, S.hEqs.hsub e he (Finset.mem_of_mem_erase h2)⟩
  have hsubst_card : ∀ e, (substEq e).vars.card ≤ e.vars.card := by
    cases otherOpt with
    | none => exact substAffEqConst_card_le v e₀.rhs
    | some w => exact substAffEqLit_card_le v w e₀.rhs
  let S' : FairState n :=
    { params := S.params
      auxs := S.auxs.erase v
      pairs := S.pairs
      eqs := eqs'
      acyc := acycRes.1
      outWire := out'.1
      outNeg := out'.2
      phiConst := S.phiConst
      phiCol := S.phiCol
      hDisjPA := Finset.disjoint_of_subset_right (Finset.erase_subset v S.auxs) S.hDisjPA
      hPairs := S.hPairs
      hEqs :=
        { hlen := by
            simp only [eqs', List.length_map, List.length_eraseIdx_of_lt i.isLt,
              S.hEqs.hlen, Finset.card_erase_of_mem hv_aux]
          hsub := by
            intro e' he'
            rcases List.mem_map.mp he' with ⟨e, he_er, rfl⟩
            exact hsubst_vars e (mem_eraseIdx_imp_mem he_er)
          hwt := by
            intro e' he'
            rcases List.mem_map.mp he' with ⟨e, he_er, rfl⟩
            exact (hsubst_card e).trans (S.hEqs.hwt e (mem_eraseIdx_imp_mem he_er))
          hFair := by
            intro val hpar heqs0 x hx
            let val' := Function.update val v (vvalHom val)
            have hpar' : ∀ y ∈ S.params, val' y = 0 := by
              intro y hy
              have hne : y ≠ v := fun h => hv_np (h ▸ hy)
              simp [val', Function.update_of_ne hne, hpar y hy]
            have heqs' : ∀ e ∈ S.eqs, evalAffEq e val' = 0 := by
              intro e he
              obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
              let jf : Fin S.eqs.length := ⟨j, hj⟩
              by_cases hji : jf = i
              · subst hji; exact (hsubst_hom val).1
              · have hmem_er : S.eqs[jf] ∈ S.eqs.eraseIdx i.val :=
                  (mem_eraseIdx_iff_exists_ne i).mpr ⟨jf, hji, rfl⟩
                exact ((hsubst_hom val).2 (S.eqs[jf])).mp
                  (heqs0 _ (List.mem_map.mpr ⟨S.eqs[jf], hmem_er, rfl⟩))
            have h0 := S.hEqs.hFair val' hpar' heqs' x (Finset.mem_of_mem_erase hx)
            have hupd : val' x = val x := Function.update_of_ne (Finset.ne_of_mem_erase hx) (vvalHom val) val
            exact hupd.symm.trans h0 }
      hAcyc := hunion.symm ▸ hac.1
      hOut := by
        intro w hw
        dsimp only [out', mapOutByEnv] at hw
        cases hres : resolveAWire acycRes.2 S.outWire with
        | const b => simp [hres] at hw
        | lit u neg =>
            simp only [hres] at hw
            injection hw with hw; subst hw
            cases how : S.outWire with
            | const b => simp [how, resolveAWire] at hres
            | wire x =>
                simp only [how, resolveAWire] at hres
                rw [hunion]; exact hac.2.2.1 x (S.hOut x how) u neg hres
      hPhiInj := S.hPhiInj }
  refine ⟨S', ?_, rfl, rfl, rfl, ?_, hac.2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Computes f
    intro f hcomp u hu
    have hphi_eq : S'.phiMap u = S.phiMap u := rfl
    change S'.eval u = f (z2VecToBool (S'.phiMap u))
    rw [hphi_eq, ← hcomp u hu]
    let valNew := solAuxVal S'.hDisjPA S'.hEqs u
    let valExt := Function.update valNew v (vvalSat valNew)
    have hsol_ext : ∀ x ∈ S.params ∪ S.auxs, valExt x = solAuxVal S.hDisjPA S.hEqs u x := by
      refine solAuxVal_unique S.hDisjPA S.hEqs u valExt ?_ ?_
      · intro x hx
        have hne : x ≠ v := fun h => hv_np (h ▸ hx)
        simp [valExt, Function.update_of_ne hne, valNew, solAuxVal_param S'.hDisjPA S'.hEqs u hx]
      · intro e he
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
        let jf : Fin S.eqs.length := ⟨j, hj⟩
        by_cases hji : jf = i
        · subst hji; exact (hsubst_sat valNew).1
        · have hmem_er : S.eqs[jf] ∈ S.eqs.eraseIdx i.val :=
            (mem_eraseIdx_iff_exists_ne i).mpr ⟨jf, hji, rfl⟩
          exact ((hsubst_sat valNew).2 (S.eqs[jf])).mp
            (solAuxVal_eq S'.hDisjPA S'.hEqs u _ (List.mem_map.mpr ⟨S.eqs[jf], hmem_er, rfl⟩))
    have hagree : ∀ x ∈ (S.params ∪ S.auxs).erase v,
        z2ToBool (solAuxVal S.hDisjPA S.hEqs u x) = z2ToBool (valNew x) := by
      intro x hx
      rw [← hsol_ext x (Finset.mem_of_mem_erase hx)]
      simp [valExt, Function.update_of_ne (Finset.ne_of_mem_erase hx)]
    have hv_bool : z2ToBool (solAuxVal S.hDisjPA S.hEqs u v) = sv.eval (fun x => z2ToBool (valNew x)) := by
      rw [← hsol_ext v (Finset.mem_union_right _ hv_aux)]
      cases otherOpt with
      | none => simp [valExt, vvalSat, sv, SymVal.eval]
      | some w => simp [valExt, vvalSat, sv, SymVal.eval, z2ToBool_add, Bool.xor_comm]
    have hsnd := hac.2.2.2 (fun x => z2ToBool (solAuxVal S.hDisjPA S.hEqs u x))
      (fun x => z2ToBool (valNew x)) hagree hv_bool
    show xor S'.outNeg (evalAWire (evalAcyc (fun x => z2ToBool (valNew x)) acycRes.1) S'.outWire) =
      xor S.outNeg (evalAWire (evalAcyc (fun x => z2ToBool (solAuxVal S.hDisjPA S.hEqs u x)) S.acyc) S.outWire)
    change xor (mapOutByEnv acycRes.2 S.outWire S.outNeg).2
      (evalAWire (evalAcyc (fun x => z2ToBool (valNew x)) acycRes.1)
        (mapOutByEnv acycRes.2 S.outWire S.outNeg).1) = _
    rw [mapOutByEnv_eval]
    congr 1
    cases how : S.outWire with
    | const b => rfl
    | wire x => exact (hsnd x (S.hOut x how)).symm
  · simp only [S', eqs', List.length_map, List.length_eraseIdx_of_lt i.isLt]
    have hpos : 0 < S.eqs.length := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
    omega
  · simp only [S', size, eqs', List.length_map, List.length_eraseIdx_of_lt i.isLt]
    have hpos : 0 < S.eqs.length := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
    have hle : acycRes.1.length ≤ S.acyc.length := hac.2.1
    omega
  · refine Finset.card_le_card fun w hw => ?_
    rw [mem_unpairedUsed_iff] at hw ⊢
    rcases hw with ⟨hwp, hwnp, hwused⟩
    refine ⟨hwp, hwnp, ?_⟩
    rcases hwused with ⟨e', he', hwe'⟩ | hread | hout
    · rcases List.mem_map.mp he' with ⟨e, he_er, rfl⟩
      cases otherOpt with
      | none =>
          exact Or.inl ⟨e, mem_eraseIdx_imp_mem he_er,
            Finset.mem_of_mem_erase (substAffEqConst_vars_subset v e₀.rhs e hwe')⟩
      | some w₀ =>
          obtain ⟨hw0_e, hw0_ne, _, _⟩ := hother_w w₀ rfl
          rcases Finset.mem_insert.mp (substAffEqLit_vars_subset v w₀ e₀.rhs e hw0_ne hwe') with rfl | h2
          · exact Or.inl ⟨e₀, he₀_mem, hw0_e⟩
          · exact Or.inl ⟨e, mem_eraseIdx_imp_mem he_er, Finset.mem_of_mem_erase h2⟩
    · have h12 := simplifyAcyc_readSet_subset_of_env
        (avail := S.params ∪ S.auxs) (gs := S.acyc) (env := env)
        (P := fun u => u ∈ S.params → S.wireUsed u) S.hAcyc
        (fun x hx u neg hxu hup => by
          by_cases hxv : x = v
          · subst hxv; simp only [env, Function.update_self] at hxu
            exact Or.inl ⟨e₀, he₀_mem, hsv_in_e0 u neg hxu⟩
          · simp only [env, Function.update_of_ne hxv, idEnv] at hxu
            injection hxu with hu _; subst hu; exact Or.inr (Or.inl hx))
        (fun g hg u neg hgu hup => by
          have hne : g.id ≠ v := acycValid_not_mem_rest_id S.hAcyc (Finset.mem_union_right _ hv_aux) g hg
          simp only [env, Function.update_of_ne hne, idEnv] at hgu
          injection hgu with hu _; subst hu
          exact absurd (Finset.mem_union_left _ hup)
            (fun hm => acycValid_not_mem_rest_id S.hAcyc hm g hg rfl))
      exact h12.1 w hread (Finset.mem_union_left _ hwp) hwp
    · dsimp only [S', out', mapOutByEnv] at hout
      cases hres : resolveAWire acycRes.2 S.outWire with
      | const b => simp [hres] at hout
      | lit u neg =>
          simp only [hres] at hout; injection hout with hu; subst hu
          cases how : S.outWire with
          | const b => simp [how, resolveAWire] at hres
          | wire x =>
              simp only [how, resolveAWire] at hres
              by_cases hxr : x ∈ acycReadSet S.acyc ∪ (S.acyc.map AcycGate.id).toFinset
              · have h12 := simplifyAcyc_readSet_subset_of_env
                  (avail := S.params ∪ S.auxs) (gs := S.acyc) (env := env)
                  (P := fun u => u ∈ S.params → S.wireUsed u) S.hAcyc
                  (fun y hy u' neg' hyu hup => by
                    by_cases hyv : y = v
                    · subst hyv; simp only [env, Function.update_self] at hyu
                      exact Or.inl ⟨e₀, he₀_mem, hsv_in_e0 u' neg' hyu⟩
                    · simp only [env, Function.update_of_ne hyv, idEnv] at hyu
                      injection hyu with hu' _; subst hu'; exact Or.inr (Or.inl hy))
                  (fun g hg u' neg' hgu hup => by
                    have hne : g.id ≠ v := acycValid_not_mem_rest_id S.hAcyc (Finset.mem_union_right _ hv_aux) g hg
                    simp only [env, Function.update_of_ne hne, idEnv] at hgu
                    injection hgu with hu' _; subst hu'
                    exact absurd (Finset.mem_union_left _ hup)
                      (fun hm => acycValid_not_mem_rest_id S.hAcyc hm g hg rfl))
                exact h12.2 x hxr u neg hres (Finset.mem_union_left _ hwp) hwp
              · have hnot_g : ∀ g ∈ S.acyc, g.id ≠ x := fun g hg heq =>
                  hxr (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨g, hg, heq⟩)))
                rw [simplifyAcyc_env_unchanged _ S.acyc hnot_g] at hres
                by_cases hxv : x = v
                · subst hxv; simp only [env, Function.update_self] at hres
                  exact Or.inl ⟨e₀, he₀_mem, hsv_in_e0 u neg hres⟩
                · simp only [env, Function.update_of_ne hxv, idEnv] at hres
                  injection hres with hu _; subst hu; exact Or.inr (Or.inr how)
  · intro j hji
    have hmem_er : S.eqs[j] ∈ S.eqs.eraseIdx i.val := (mem_eraseIdx_iff_exists_ne i).mpr ⟨j, hji, rfl⟩
    refine ⟨substEq (S.eqs[j]), List.mem_map.mpr ⟨S.eqs[j], hmem_er, rfl⟩, hsubst_card _, ?_⟩
    intro p hp_not
    have hp_ne_v : p ≠ v := fun h => hp_not (h ▸ hv_in)
    cases otherOpt with
    | none =>
        simp only [substEq, substAffEqConst]
        split_ifs <;> simp [hp_ne_v]
    | some w₀ =>
        obtain ⟨hw0_e, _, _, _⟩ := hother_w w₀ rfl
        have hp_ne_w : p ≠ w₀ := fun h => hp_not (h ▸ hw0_e)
        simp only [substEq, substAffEqLit]
        split_ifs
        · simp [Finset.mem_symmDiff, hp_ne_v, hp_ne_w]
        · rfl
  · intro p hp_par hp_not hp_nread hp_nout
    have h12 := simplifyAcyc_readSet_subset_of_env
      (avail := S.params ∪ S.auxs) (gs := S.acyc) (env := env)
      (P := fun u => u ≠ p) S.hAcyc
      (fun x hx u neg hxu => by
        by_cases hxv : x = v
        · subst hxv; simp only [env, Function.update_self] at hxu
          intro heq; exact hp_not (heq ▸ hsv_in_e0 u neg hxu)
        · simp only [env, Function.update_of_ne hxv, idEnv] at hxu
          injection hxu with hu _; subst hu; intro heq; exact hp_nread (heq ▸ hx))
      (fun g hg u neg hgu => by
        have hne : g.id ≠ v := acycValid_not_mem_rest_id S.hAcyc (Finset.mem_union_right _ hv_aux) g hg
        simp only [env, Function.update_of_ne hne, idEnv] at hgu
        injection hgu with hu _; subst hu
        exact acycValid_not_mem_rest_id S.hAcyc (Finset.mem_union_left _ hp_par) g hg)
    constructor
    · intro hmem; exact h12.1 p hmem (Finset.mem_union_left _ hp_par) rfl
    · intro hout
      dsimp only [S', out', mapOutByEnv] at hout
      cases hres : resolveAWire acycRes.2 S.outWire with
      | const b => simp [hres] at hout
      | lit u neg =>
          simp only [hres] at hout; injection hout with hu
          cases how : S.outWire with
          | const b => simp [how, resolveAWire] at hres
          | wire x =>
              simp only [how, resolveAWire] at hres
              rw [hu] at hres
              by_cases hxr : x ∈ acycReadSet S.acyc ∪ (S.acyc.map AcycGate.id).toFinset
              · exact h12.2 x hxr p neg hres (Finset.mem_union_left _ hp_par) rfl
              · have hnot_g : ∀ g ∈ S.acyc, g.id ≠ x := fun g hg heq =>
                  hxr (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨g, hg, heq⟩)))
                rw [simplifyAcyc_env_unchanged _ S.acyc hnot_g] at hres
                by_cases hxv : x = v
                · subst hxv; simp only [env, Function.update_self] at hres
                  exact hp_not (hsv_in_e0 p neg hres)
                · simp only [env, Function.update_of_ne hxv, idEnv] at hres
                  injection hres with hu' _; subst hu'; exact hp_nout how
  · intro p hp_not e' he' hpe'
    rcases List.mem_map.mp he' with ⟨e, he_er, rfl⟩
    obtain ⟨j, hji, rfl⟩ := (mem_eraseIdx_iff_exists_ne i).mp he_er
    have hpe : p ∈ (S.eqs[j]).vars := by
      cases otherOpt with
      | none => exact Finset.mem_of_mem_erase (substAffEqConst_vars_subset v e₀.rhs _ hpe')
      | some w₀ =>
          obtain ⟨hw0_e, hw0_ne, _, _⟩ := hother_w w₀ rfl
          rcases Finset.mem_insert.mp (substAffEqLit_vars_subset v w₀ e₀.rhs _ hw0_ne hpe') with rfl | h2
          · exact absurd hw0_e hp_not
          · exact Finset.mem_of_mem_erase h2
    exact ⟨j, hji, hpe⟩
  · intro p hp_par hp_read hp_not
    have hp_ne_v : p ≠ v := fun h => hp_not (h ▸ hv_in)
    have hp_env : env p = .lit p false := by simp [env, Function.update_of_ne hp_ne_v, idEnv]
    have hp_ngid : ∀ g ∈ S.acyc, g.id ≠ p := acycValid_not_mem_rest_id S.hAcyc (Finset.mem_union_left _ hp_par)
    exact simplifyAcyc_keep_preserves_read hp_env hp_ngid hp_read
  · intro p hp_not huniq m₁ m₂ hm₁ hm₂
    have hpull : ∀ m : Fin S'.eqs.length, p ∈ (S'.eqs[m]).vars →
        ∃ j : Fin S.eqs.length, j.val = (if m.val < i.val then m.val else m.val + 1) ∧ p ∈ (S.eqs[j]).vars := by
      intro m hm
      have hget1 : S'.eqs[m] = substEq ((S.eqs.eraseIdx i.val)[m.val]'(by
          have hlt := m.isLt; simp only [S', eqs', List.length_map] at hlt; exact hlt)) := by
        dsimp only [S', eqs']
        exact List.getElem_map (f := substEq)
      rw [hget1] at hm
      have hlen_er : m.val < (S.eqs.eraseIdx i.val).length := by
        have hlt := m.isLt; simp only [S', eqs', List.length_map] at hlt; exact hlt
      have hget2 := List.getElem_eraseIdx (l := S.eqs) (i := i.val) (j := m.val) hlen_er
      rw [hget2] at hm
      have hj_lt : (if m.val < i.val then m.val else m.val + 1) < S.eqs.length := by
        rw [List.length_eraseIdx_of_lt i.isLt] at hlen_er
        split_ifs <;> omega
      have hpe : p ∈ (S.eqs[if m.val < i.val then m.val else m.val + 1]'hj_lt).vars := by
        split_ifs at hm ⊢ with hlt
        · cases otherOpt with
          | none => exact Finset.mem_of_mem_erase (substAffEqConst_vars_subset v e₀.rhs _ hm)
          | some w₀ =>
              obtain ⟨hw0_e, hw0_ne, _, _⟩ := hother_w w₀ rfl
              rcases Finset.mem_insert.mp (substAffEqLit_vars_subset v w₀ e₀.rhs _ hw0_ne hm) with rfl | h2
              · exact absurd hw0_e hp_not
              · exact Finset.mem_of_mem_erase h2
        · cases otherOpt with
          | none => exact Finset.mem_of_mem_erase (substAffEqConst_vars_subset v e₀.rhs _ hm)
          | some w₀ =>
              obtain ⟨hw0_e, hw0_ne, _, _⟩ := hother_w w₀ rfl
              rcases Finset.mem_insert.mp (substAffEqLit_vars_subset v w₀ e₀.rhs _ hw0_ne hm) with rfl | h2
              · exact absurd hw0_e hp_not
              · exact Finset.mem_of_mem_erase h2
      exact ⟨⟨if m.val < i.val then m.val else m.val + 1, hj_lt⟩, rfl, hpe⟩
    obtain ⟨j₁, hj₁, hp₁⟩ := hpull m₁ hm₁
    obtain ⟨j₂, hj₂, hp₂⟩ := hpull m₂ hm₂
    have heq := huniq j₁ j₂ hp₁ hp₂
    have hval : j₁.val = j₂.val := congrArg Fin.val heq
    rw [hj₁, hj₂] at hval
    apply Fin.ext
    split_ifs at hval <;> omega

/-- **Primitive 5 (`applyD3`):** Eliminate an affine equation `e₀ = S.eqs[i]` of weight `≤ 2`! -/
noncomputable def applyD3 {n : ℕ} (S : FairState n) (i : Fin S.eqs.length)
    (hwt2 : (S.eqs[i]).vars.card ≤ 2) :=
  let he₀_mem : S.eqs[i] ∈ S.eqs := List.getElem_mem i.isLt
  let hex_v := eqsValid_exists_aux_in_eq S.hDisjPA S.hEqs he₀_mem
  let v := Classical.choose hex_v
  let hv_spec : v ∈ S.auxs ∧ v ∈ (S.eqs[i]).vars := Classical.choose_spec hex_v
  letI := Classical.dec ((S.eqs[i]).vars.erase v).Nonempty
  if hne : ((S.eqs[i]).vars.erase v).Nonempty then
    let w := Classical.choose hne
    have hw_mem : w ∈ (S.eqs[i]).vars.erase v := Classical.choose_spec hne
    have hw_ne : w ≠ v := Finset.ne_of_mem_erase hw_mem
    have hveq : (S.eqs[i]).vars = {v, w} := by
      have her_card : ((S.eqs[i]).vars.erase v).card = 1 := by
        have h1 := Finset.card_erase_add_one hv_spec.2
        have hpos := Finset.card_pos.mpr hne
        omega
      have heq_er : (S.eqs[i]).vars.erase v = {w} :=
        (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hw_mem)
          (by rw [Finset.card_singleton, her_card])).symm
      rw [← Finset.insert_erase hv_spec.2, heq_er]
    S.applyD3Core i v hv_spec.1 hv_spec.2 (some w) ⟨hw_ne, hveq⟩
  else
    have hveq : (S.eqs[i]).vars = {v} := by
      have hem : (S.eqs[i]).vars.erase v = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      rw [← Finset.insert_erase hv_spec.2, hem]; rfl
    S.applyD3Core i v hv_spec.1 hv_spec.2 none hveq

/-- Count of gates in `gs` that directly read wire `u` (as `left` or `right`). -/
def acycReadCount (u : ℕ) : List AcycGate → ℕ
  | [] => 0
  | g :: rest =>
      (if g.left = .wire u ∨ g.right = .wire u then 1 else 0) + acycReadCount u rest

theorem acycReadCount_pos_iff {u : ℕ} {gs : List AcycGate} :
    0 < acycReadCount u gs ↔ u ∈ acycReadSet gs := by
  induction gs with
  | nil => simp [acycReadCount, acycReadSet]
  | cons g rest ih =>
      simp only [acycReadCount, acycReadSet, Finset.mem_union]
      have hlr : (g.left = .wire u ∨ g.right = .wire u) ↔ (u ∈ awireSet g.left ∨ u ∈ awireSet g.right) := by
        cases g.left <;> cases g.right <;> simp [awireSet, eq_comm]
      by_cases h : g.left = .wire u ∨ g.right = .wire u
      · have hm := hlr.mp h
        simp only [h, ite_true, hm, true_or, iff_true]
        omega
      · have hnr : ¬(u ∈ awireSet g.left ∨ u ∈ awireSet g.right) := fun m => h (hlr.mpr m)
        simp only [h, ite_false, zero_add, hnr, false_or, ih]

/-- Every gate directly reading a wire mapped to `.const _` by `env` is ALWAYS eliminated by `simplifyAcyc`! -/
theorem simplifyAcyc_elim_ge_readCount (env : ℕ → SymVal) (gs : List AcycGate) (u : ℕ) (b : Bool)
    (hu : env u = .const b) (hng : ∀ g ∈ gs, g.id ≠ u) :
    acycReadCount u gs + (simplifyAcyc env gs).1.length ≤ gs.length := by
  induction gs generalizing env with
  | nil => simp [acycReadCount, simplifyAcyc]
  | cons g rest ih =>
      have hgu : g.id ≠ u := hng g List.mem_cons_self
      have hrest : ∀ g' ∈ rest, g'.id ≠ u := fun g' hg' => hng g' (List.mem_cons_of_mem g hg')
      simp only [acycReadCount, simplifyAcyc]
      by_cases hr : g.left = .wire u ∨ g.right = .wire u
      · have helim : ∃ sv, simplifyOneGate env g = .elim sv := by
          rcases hr with hl | hr'
          · have hl' : resolveAWire env g.left = .const b := by rw [hl, resolveAWire, hu]
            unfold simplifyOneGate; rw [hl']
            cases resolveAWire env g.right <;> exact ⟨_, rfl⟩
          · have hr'' : resolveAWire env g.right = .const b := by rw [hr', resolveAWire, hu]
            unfold simplifyOneGate; rw [hr'']
            cases resolveAWire env g.left <;> exact ⟨_, rfl⟩
        rcases helim with ⟨sv, hstep⟩
        rw [hstep]
        dsimp only
        have hu' : Function.update env g.id sv u = .const b := by
          rw [Function.update_of_ne hgu.symm, hu]
        have hih := ih (Function.update env g.id sv) hu' hrest
        simp only [hr, ite_true, List.length_cons]
        omega
      · simp only [hr, ite_false, zero_add, List.length_cons]
        cases hstep : simplifyOneGate env g with
        | elim sv =>
            dsimp only
            have hu' : Function.update env g.id sv u = .const b := by
              rw [Function.update_of_ne hgu.symm, hu]
            have hih := ih (Function.update env g.id sv) hu' hrest
            omega
        | keep g' =>
            dsimp only
            have hu' : Function.update env g.id (.lit g.id false) u = .const b := by
              rw [Function.update_of_ne hgu.symm, hu]
            have hih := ih (Function.update env g.id (.lit g.id false)) hu' hrest
            simp only [List.length_cons]
            omega

theorem mem_pairedSet_r_of_mem {ps : List PairEntry} {pr : PairEntry} (h : pr ∈ ps) :
    pr.r ∈ pairedSet ps := by
  induction ps with
  | nil => cases h
  | cons hd tl ih =>
      rcases List.mem_cons.mp h with rfl | htl
      · simp [pairedSet]
      · simp [pairedSet, ih htl]

theorem pairedSet_eraseIdx_subset (ps : List PairEntry) (k : ℕ) :
    pairedSet (ps.eraseIdx k) ⊆ pairedSet ps := by
  induction ps generalizing k with
  | nil => simp [pairedSet]
  | cons hd tl ih =>
      cases k with
      | zero =>
          intro w hw
          simp only [List.eraseIdx_zero, List.tail_cons] at hw
          simp [pairedSet, hw]
      | succ k' =>
          intro w hw
          simp only [List.eraseIdx_cons_succ, pairedSet, Finset.mem_insert] at hw ⊢
          rcases hw with rfl | rfl | hm
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (ih k' hm))

/-- If `solCoeff q u = 1` (`u ∈ params`, `q ∈ auxs`), then `u` MUST appear in at least one `e ∈ eqs`! -/
theorem exists_eq_of_solCoeff_eq_one {params auxs : Finset ℕ} {eqs : List AffEq}
    (hdisj : Disjoint params auxs) (heq : EqsValid params auxs eqs)
    {u q : ℕ} (hu : u ∈ params) (hq : q ∈ auxs)
    (h1 : solCoeff hdisj heq q u = 1) :
    ∃ e ∈ eqs, u ∈ e.vars := by
  by_contra hnone
  push Not at hnone
  let v0 := solAuxVal hdisj heq (fun _ => 0)
  let v1 := Function.update v0 u 1
  have hv1_eq : ∀ w ∈ params ∪ auxs, v1 w = solAuxVal hdisj heq (fun x => if x = u then 1 else 0) w := by
    refine solAuxVal_unique hdisj heq (fun x => if x = u then 1 else 0) v1 ?_ ?_
    · intro w hw
      by_cases hwu : w = u
      · subst hwu; simp [v1]
      · simp [v1, v0, solAuxVal_param hdisj heq _ hw, hwu]
    · intro e he
      have hcongr : evalAffEq e v1 = evalAffEq e v0 := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hxu : x ≠ u := fun h => hnone e he (h ▸ hx)
        simp [v1, Function.update_of_ne hxu]
      rw [hcongr]; exact solAuxVal_eq hdisj heq (fun _ => 0) e he
  have hqu : q ≠ u := fun h => Finset.disjoint_left.mp hdisj hu (h ▸ hq)
  have hq_same : solAuxVal hdisj heq (fun x => if x = u then 1 else 0) q = solConst hdisj heq q := by
    rw [← hv1_eq q (Finset.mem_union_right _ hq)]
    simp [v1, Function.update_of_ne hqu, v0, solConst]
  unfold solCoeff at h1
  rw [hq_same, z2_add_self] at h1
  exact zero_ne_one h1

/-- **Primitive 6 (`applyAR`):** Affine Reparametrization swapping unpaired `u ∈ S.params` with
`q ∈ S.auxs` whenever `solCoeff q u = 1`! Leaves `eqs`, `acyc`, `pairs`, `outWire`, `outNeg`,
`size`, `activeDim` IDENTICAL and preserves `Computes f` and `S'.I ≤ S.I`! -/
noncomputable def applyAR {n : ℕ} (S : FairState n) (u q : ℕ)
    (hu : u ∈ S.params) (hu_np : u ∉ pairedSet S.pairs)
    (hq : q ∈ S.auxs) (hcoeff : solCoeff S.hDisjPA S.hEqs q u = 1) : FairState n :=
  have hu_na : u ∉ S.auxs := Finset.disjoint_left.mp S.hDisjPA hu
  have hq_np : q ∉ S.params := Finset.disjoint_right.mp S.hDisjPA hq
  have hqu : q ≠ u := fun h => hq_np (h ▸ hu)
  have hunion : insert q (S.params.erase u) ∪ insert u (S.auxs.erase q) = S.params ∪ S.auxs := by
    ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ((rfl | ⟨_, hp⟩) | (rfl | ⟨_, ha⟩))
      · exact Or.inr hq
      · exact Or.inl hp
      · exact Or.inl hu
      · exact Or.inr ha
    · rintro (hp | ha)
      · by_cases hxu : x = u
        · exact Or.inr (Or.inl hxu)
        · exact Or.inl (Or.inr ⟨hxu, hp⟩)
      · by_cases hxq : x = q
        · exact Or.inl (Or.inl hxq)
        · exact Or.inr (Or.inr ⟨hxq, ha⟩)
  let c_q := solConst S.hDisjPA S.hEqs q
  let α : ℕ → ZMod 2 := fun w => solCoeff S.hDisjPA S.hEqs q w
  { params := insert q (S.params.erase u)
    auxs := insert u (S.auxs.erase q)
    pairs := S.pairs
    eqs := S.eqs
    acyc := S.acyc
    outWire := S.outWire
    outNeg := S.outNeg
    phiConst := S.phiConst + c_q • S.phiCol u
    phiCol := fun w => if w = q then S.phiCol u else S.phiCol w + α w • S.phiCol u
    hDisjPA := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_insert, Finset.mem_erase] at hx1 hx2
      rcases hx1 with rfl | ⟨hxu, hxp⟩
      · rcases hx2 with hqu' | ⟨hqq, _⟩
        · exact hqu hqu'
        · exact hqq rfl
      · rcases hx2 with rfl | ⟨_, hxa⟩
        · exact hxu rfl
        · exact Finset.disjoint_left.mp S.hDisjPA hxp hxa
    hPairs := pairsValid_mono (Finset.subset_insert q _) (pairsValid_erase S.hPairs hu_np)
    hEqs :=
      { hlen := by
          have hu_ni : u ∉ S.auxs.erase q := fun h => hu_na (Finset.mem_of_mem_erase h)
          rw [S.hEqs.hlen, Finset.card_insert_of_notMem hu_ni, Finset.card_erase_add_one hq]
        hsub := fun e he => by rw [hunion]; exact S.hEqs.hsub e he
        hwt := S.hEqs.hwt
        hFair := by
          intro val hpar' heqs0 w hw
          have hhom := solAuxVal_hom S.hDisjPA S.hEqs val heqs0
          have hq_val : val q = ∑ p ∈ S.params, val p * α p := hhom q (Finset.mem_union_right _ hq)
          have hq0 : val q = 0 := hpar' q (Finset.mem_insert_self _ _)
          have hsum_er : (∑ p ∈ S.params.erase u, val p * α p) = 0 := by
            refine Finset.sum_eq_zero fun p hp => ?_
            rw [hpar' p (Finset.mem_insert_of_mem hp), zero_mul]
          rw [← Finset.add_sum_erase S.params (fun p => val p * α p) hu, hsum_er, add_zero] at hq_val
          simp only [α, hcoeff, mul_one] at hq_val
          have hu0 : val u = 0 := hq_val.symm.trans hq0
          have hpar_old : ∀ p ∈ S.params, val p = 0 := by
            intro p hp
            by_cases hpu : p = u
            · exact hpu ▸ hu0
            · exact hpar' p (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hpu, hp⟩))
          rcases Finset.mem_insert.mp hw with rfl | hwa
          · exact hu0
          · exact S.hEqs.hFair val hpar_old heqs0 w (Finset.mem_of_mem_erase hwa) }
    hAcyc := hunion.symm ▸ S.hAcyc
    hOut := fun w hw => hunion.symm ▸ S.hOut w hw
    hPhiInj := by
      intro u' hsum w hw
      have hq_ni : q ∉ S.params.erase u := fun h => hq_np (Finset.mem_of_mem_erase h)
      rw [Finset.sum_insert hq_ni] at hsum
      simp only [ite_true] at hsum
      have hrest_eq : (∑ x ∈ S.params.erase u, u' x • (if x = q then S.phiCol u else S.phiCol x + α x • S.phiCol u)) =
          (∑ x ∈ S.params.erase u, u' x • S.phiCol x) +
          (∑ x ∈ S.params.erase u, (u' x * α x) • S.phiCol u) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hxq : x ≠ q := fun h => hq_ni (h ▸ hx)
        simp only [hxq, ite_false, smul_add, mul_smul]
      rw [hrest_eq, ← Finset.sum_smul] at hsum
      let u_val : ZMod 2 := u' q + ∑ x ∈ S.params.erase u, u' x * α x
      let u_old : ℕ → ZMod 2 := Function.update u' u u_val
      have hsum_old : (∑ x ∈ S.params, u_old x • S.phiCol x) = 0 := by
        rw [← Finset.add_sum_erase S.params (fun x => u_old x • S.phiCol x) hu]
        have hu_self : u_old u = u_val := Function.update_self u u_val u'
        rw [hu_self]
        have hcongr : (∑ x ∈ S.params.erase u, u_old x • S.phiCol x) =
            ∑ x ∈ S.params.erase u, u' x • S.phiCol x :=
          Finset.sum_congr rfl fun x hx => by simp [u_old, Function.update_of_ne (Finset.ne_of_mem_erase hx)]
        rw [hcongr]
        calc u_val • S.phiCol u + ∑ x ∈ S.params.erase u, u' x • S.phiCol x
            = u' q • S.phiCol u + ((∑ x ∈ S.params.erase u, u' x • S.phiCol x) +
                (∑ x ∈ S.params.erase u, u' x * α x) • S.phiCol u) := by
                  simp only [u_val, add_smul]; abel
          _ = 0 := hsum
      have hzero := S.hPhiInj u_old hsum_old
      have hzero_er : ∀ x ∈ S.params.erase u, u' x = 0 := by
        intro x hx
        have h1 := hzero x (Finset.mem_of_mem_erase hx)
        simpa [u_old, Function.update_of_ne (Finset.ne_of_mem_erase hx)] using h1
      rcases Finset.mem_insert.mp hw with rfl | hwer
      · have hu0 := hzero u hu
        simp only [u_old, Function.update_self, u_val] at hu0
        have hs0 : (∑ x ∈ S.params.erase u, u' x * α x) = 0 :=
          Finset.sum_eq_zero fun x hx => by rw [hzero_er x hx, zero_mul]
        simpa [hs0] using hu0
      · exact hzero_er w hwer }

theorem applyAR_spec {n : ℕ} {f : (Fin n → Bool) → Bool}
    (S : FairState n) (hcomp : S.Computes f) (u q : ℕ)
    (hu : u ∈ S.params) (hu_np : u ∉ pairedSet S.pairs)
    (hq : q ∈ S.auxs) (hcoeff : solCoeff S.hDisjPA S.hEqs q u = 1) :
    let S' := S.applyAR u q hu hu_np hq hcoeff
    S'.Computes f ∧ S'.size = S.size ∧ S'.pairs = S.pairs ∧
    S'.eqs = S.eqs ∧ S'.acyc = S.acyc ∧ S'.outWire = S.outWire ∧
    S'.params.card = S.params.card ∧ S'.activeDim = S.activeDim ∧ S'.I ≤ S.I := by
  let S' := S.applyAR u q hu hu_np hq hcoeff
  have hq_np : q ∉ S.params := Finset.disjoint_right.mp S.hDisjPA hq
  have hq_ni : q ∉ S.params.erase u := fun h => hq_np (Finset.mem_of_mem_erase h)
  have hcard : S'.params.card = S.params.card := by
    change (insert q (S.params.erase u)).card = S.params.card
    rw [Finset.card_insert_of_notMem hq_ni, Finset.card_erase_add_one hu]
  have hused_u : S.wireUsed u := Or.inl (exists_eq_of_solCoeff_eq_one S.hDisjPA S.hEqs hu hq hcoeff)
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, hcard, by unfold activeDim; rw [hcard]; rfl, ?_⟩
  · -- Computes f
    intro u' hu'
    let c_q := solConst S.hDisjPA S.hEqs q
    let α : ℕ → ZMod 2 := fun w => solCoeff S.hDisjPA S.hEqs q w
    let u_val : ZMod 2 := c_q + u' q + ∑ x ∈ S.params.erase u, u' x * α x
    let u_old : ℕ → ZMod 2 := Function.update u' u u_val
    have hu_old_pair : inPairZeroSet S.pairs u_old := by
      intro pr hpr
      have hpr_p_ne : pr.p ≠ u := fun h => hu_np (h ▸ mem_pairedSet_of_mem hpr)
      have hpr_r_ne : pr.r ≠ u := fun h => hu_np (h ▸ mem_pairedSet_r_of_mem hpr)
      simp only [u_old, Function.update_of_ne hpr_p_ne, Function.update_of_ne hpr_r_ne]
      exact hu' pr hpr
    have hphi_eq : S'.phiMap u' = S.phiMap u_old := by
      unfold phiMap
      dsimp only [S', applyAR]
      rw [Finset.sum_insert hq_ni]
      simp only [ite_true]
      have hrest_eq : (∑ x ∈ S.params.erase u, u' x • (if x = q then S.phiCol u else S.phiCol x + α x • S.phiCol u)) =
          (∑ x ∈ S.params.erase u, u' x • S.phiCol x) +
          (∑ x ∈ S.params.erase u, u' x * α x) • S.phiCol u := by
        rw [Finset.sum_smul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hxq : x ≠ q := fun h => hq_ni (h ▸ hx)
        simp only [hxq, ite_false, smul_add, mul_smul]
      rw [hrest_eq]
      rw [← Finset.add_sum_erase S.params (fun x => u_old x • S.phiCol x) hu]
      have hu_self : u_old u = u_val := Function.update_self u u_val u'
      rw [hu_self]
      have hcongr : (∑ x ∈ S.params.erase u, u_old x • S.phiCol x) =
          ∑ x ∈ S.params.erase u, u' x • S.phiCol x :=
        Finset.sum_congr rfl fun x hx => by simp [u_old, Function.update_of_ne (Finset.ne_of_mem_erase hx)]
      rw [hcongr]
      simp only [u_val, add_smul]
      abel
    have hsol_eq : ∀ w ∈ S'.params ∪ S'.auxs,
        solAuxVal S.hDisjPA S.hEqs u_old w = solAuxVal S'.hDisjPA S'.hEqs u' w := by
      refine solAuxVal_unique S'.hDisjPA S'.hEqs u' (solAuxVal S.hDisjPA S.hEqs u_old) ?_ ?_
      · intro w hw
        rcases Finset.mem_insert.mp hw with hwq | hwer
        · rw [hwq]
          rw [solAuxVal_affine S.hDisjPA S.hEqs u_old q (Finset.mem_union_right _ hq)]
          change c_q + ∑ p ∈ S.params, u_old p * α p = u' q
          rw [← Finset.add_sum_erase S.params (fun p => u_old p * α p) hu]
          have hu_self : u_old u = u_val := Function.update_self u u_val u'
          rw [hu_self]
          simp only [α, hcoeff, mul_one]
          have hcongr : (∑ p ∈ S.params.erase u, u_old p * α p) =
              ∑ p ∈ S.params.erase u, u' p * α p :=
            Finset.sum_congr rfl fun p hp => by simp [u_old, Function.update_of_ne (Finset.ne_of_mem_erase hp)]
          rw [hcongr]
          simp only [u_val]
          calc c_q + (c_q + u' q + ∑ p ∈ S.params.erase u, u' p * α p + ∑ p ∈ S.params.erase u, u' p * α p)
              = u' q + ((c_q + c_q) + ((∑ p ∈ S.params.erase u, u' p * α p) +
                  ∑ p ∈ S.params.erase u, u' p * α p)) := by abel
            _ = u' q := by simp [z2_add_self]
        · rw [solAuxVal_param S.hDisjPA S.hEqs u_old (Finset.mem_of_mem_erase hwer)]
          exact Function.update_of_ne (Finset.ne_of_mem_erase hwer) _ _
      · exact solAuxVal_eq S.hDisjPA S.hEqs u_old
    rw [hphi_eq, ← hcomp u_old hu_old_pair]
    show xor S.outNeg (evalAWire (evalAcyc (fun w => z2ToBool (solAuxVal S'.hDisjPA S'.hEqs u' w)) S.acyc) S.outWire) =
      xor S.outNeg (evalAWire (evalAcyc (fun w => z2ToBool (solAuxVal S.hDisjPA S.hEqs u_old w)) S.acyc) S.outWire)
    congr 1
    cases how : S.outWire with
    | const b => rfl
    | wire x =>
        exact (evalAcyc_congr S'.hAcyc (fun w hw => by rw [hsol_eq w hw]) x (S'.hOut x how)).symm
  · -- S'.I ≤ S.I
    have hsub : S'.unpairedUsed ⊆ insert q (S.unpairedUsed.erase u) := by
      intro w hw
      rw [mem_unpairedUsed_iff] at hw
      rcases hw with ⟨hwp', hwnp, hwused⟩
      change w ∈ insert q (S.params.erase u) at hwp'
      rcases Finset.mem_insert.mp hwp' with rfl | hwer
      · exact Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hwer, ?_⟩)
        rw [mem_unpairedUsed_iff]
        exact ⟨Finset.mem_of_mem_erase hwer, hwnp, hwused⟩
    have hu_in_I : u ∈ S.unpairedUsed := (mem_unpairedUsed_iff S).mpr ⟨hu, hu_np, hused_u⟩
    calc S'.I = S'.unpairedUsed.card := rfl
      _ ≤ (insert q (S.unpairedUsed.erase u)).card := Finset.card_le_card hsub
      _ ≤ (S.unpairedUsed.erase u).card + 1 := Finset.card_insert_le _ _
      _ = S.unpairedUsed.card := Finset.card_erase_add_one hu_in_I

/-- **Primitive 7 (`applyD4`):** Eliminate an unpaired parameter `u ∈ S.params` (`u ∉ pairedSet S.pairs`,
`S.outWire ≠ .wire u`, `u ∉ acycReadSet S.acyc`) that appears ONLY in equation `S.eqs[i]`!
Composed directly from `applyAR` + `applyD2b` (`size' = S.size - 1`, `I' ≤ S.I`)! -/
noncomputable def applyD4 {n : ℕ} (S : FairState n) (u : ℕ)
    (hu : u ∈ S.params) (hu_np : u ∉ pairedSet S.pairs)
    (i : Fin S.eqs.length) (hu_in : u ∈ (S.eqs[i]).vars)
    (hu_only : ∀ j : Fin S.eqs.length, j ≠ i → u ∉ (S.eqs[j]).vars)
    (hdead : u ∉ acycReadSet S.acyc)
    (hnotout : S.outWire ≠ .wire u) :
    { S' : FairState n //
      (∀ f, S.Computes f → S'.Computes f) ∧
      S'.size + 1 = S.size ∧ S'.pairs = S.pairs ∧ S'.activeDim = S.activeDim ∧
      S'.I ≤ S.I } := by
  have he₀_mem : S.eqs[i] ∈ S.eqs := List.getElem_mem i.isLt
  have huniq : ∀ e ∈ S.eqs, u ∈ e.vars → e = S.eqs[i] := by
    intro e he hue
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
    let jf : Fin S.eqs.length := ⟨j, hj⟩
    by_cases hji : jf = i
    · subst hji; rfl
    · exact absurd hue (hu_only jf hji)
  have hex_q := eqsValid_exists_ar_partner_of_unique_eq S.hDisjPA S.hEqs hu he₀_mem hu_in huniq
  let q := Classical.choose hex_q
  have hq_spec : q ∈ S.auxs ∧ solCoeff S.hDisjPA S.hEqs q u = 1 := Classical.choose_spec hex_q
  let S₁ := S.applyAR u q hu hu_np hq_spec.1 hq_spec.2
  have hu_aux1 : u ∈ S₁.auxs := Finset.mem_insert_self _ _
  let S₂ := S₁.applyD2b u hu_aux1 i hu_in hu_only hdead hnotout
  refine ⟨S₂, ?_, ?_, rfl, ?_, ?_⟩
  · intro f hcomp
    have h1 := (S.applyAR_spec hcomp u q hu hu_np hq_spec.1 hq_spec.2).1
    exact (S₁.applyD2b_spec h1 u hu_aux1 i hu_in hu_only hdead hnotout).1
  · have hsz1 : S₁.size = S.size := rfl
    have hsz2 : S₂.size + 1 = S₁.size := by
      change (S.eqs.eraseIdx i.val).length + S.acyc.length + 1 = S.eqs.length + S.acyc.length
      rw [List.length_eraseIdx_of_lt i.isLt]
      have hpos : 0 < S.eqs.length := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
      omega
    omega
  · have hq_np : q ∉ S.params := Finset.disjoint_right.mp S.hDisjPA hq_spec.1
    have hq_ni : q ∉ S.params.erase u := fun h => hq_np (Finset.mem_of_mem_erase h)
    change (insert q (S.params.erase u)).card - S.pairs.length = S.params.card - S.pairs.length
    rw [Finset.card_insert_of_notMem hq_ni, Finset.card_erase_add_one hu]
  · -- S₂.I ≤ S₁.I ≤ S.I (directly without Computes f!)
    have h2 : S₂.I ≤ S₁.I := by
      refine Finset.card_le_card fun w hw => ?_
      rw [mem_unpairedUsed_iff] at hw ⊢
      rcases hw with ⟨hwp, hwnp, ⟨e, he, hwe⟩ | hread | hout⟩
      · exact ⟨hwp, hwnp, Or.inl ⟨e, mem_eraseIdx_imp_mem he, hwe⟩⟩
      · exact ⟨hwp, hwnp, Or.inr (Or.inl hread)⟩
      · exact ⟨hwp, hwnp, Or.inr (Or.inr hout)⟩
    have h1 : S₁.I ≤ S.I := by
      have hused_u : S.wireUsed u := Or.inl ⟨S.eqs[i], he₀_mem, hu_in⟩
      have hsub : S₁.unpairedUsed ⊆ insert q (S.unpairedUsed.erase u) := by
        intro w hw
        rw [mem_unpairedUsed_iff] at hw
        rcases hw with ⟨hwp', hwnp, hwused⟩
        change w ∈ insert q (S.params.erase u) at hwp'
        rcases Finset.mem_insert.mp hwp' with rfl | hwer
        · exact Finset.mem_insert_self _ _
        · refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hwer, ?_⟩)
          rw [mem_unpairedUsed_iff]
          exact ⟨Finset.mem_of_mem_erase hwer, hwnp, hwused⟩
      have hu_in_I : u ∈ S.unpairedUsed := (mem_unpairedUsed_iff S).mpr ⟨hu, hu_np, hused_u⟩
      calc S₁.I ≤ (insert q (S.unpairedUsed.erase u)).card := Finset.card_le_card hsub
        _ ≤ (S.unpairedUsed.erase u).card + 1 := Finset.card_insert_le _ _
        _ = S.unpairedUsed.card := Finset.card_erase_add_one hu_in_I
    exact h2.trans h1

/-- **Unified Constant-Substitution Primitive (`applySubstConst`):**
Simultaneously removes `u ∈ S.params`, fixes `u := c`, updates `pairs` to any valid `pairs'`
whose zero set embeds via `Function.update · u c` into `Z(S.pairs)`, substitutes `u ↦ c` into
`eqs` and simplifies `acyc` via `simplifyAcyc`! Handles BOTH `UF` and `PFConst` in one primitive! -/
def applySubstConst {n : ℕ} (S : FairState n) (u : ℕ) (hu : u ∈ S.params) (c : ZMod 2)
    (pairs' : List PairEntry) (hp' : PairsValid (S.params.erase u) pairs') : FairState n :=
  have hu_na : u ∉ S.auxs := Finset.disjoint_left.mp S.hDisjPA hu
  have hunion : S.params.erase u ∪ S.auxs = (S.params ∪ S.auxs).erase u := by
    ext x; simp only [Finset.mem_union, Finset.mem_erase]
    constructor
    · rintro (⟨hne, hp⟩ | ha)
      · exact ⟨hne, Or.inl hp⟩
      · exact ⟨fun h => hu_na (h ▸ ha), Or.inr ha⟩
    · rintro ⟨hne, hp | ha⟩
      · exact Or.inl ⟨hne, hp⟩
      · exact Or.inr ha
  let env := Function.update idEnv u (.const (z2ToBool c))
  let acycRes := simplifyAcyc env S.acyc
  let out' := mapOutByEnv acycRes.2 S.outWire S.outNeg
  have hac := applySubstWireAcyc S.hAcyc (Finset.mem_union_left _ hu)
    (v := u) (sv := .const (z2ToBool c)) (fun _ _ h => by cases h)
  { params := S.params.erase u
    auxs := S.auxs
    pairs := pairs'
    eqs := S.eqs.map (substAffEqConst u c)
    acyc := acycRes.1
    outWire := out'.1
    outNeg := out'.2
    phiConst := S.phiConst + c • S.phiCol u
    phiCol := S.phiCol
    hDisjPA := Finset.disjoint_of_subset_left (Finset.erase_subset u S.params) S.hDisjPA
    hPairs := hp'
    hEqs :=
      { hlen := by simp [S.hEqs.hlen]
        hsub := by
          intro e' he' x hx
          rcases List.mem_map.mp he' with ⟨e, he, rfl⟩
          rw [hunion]
          have h1 := substAffEqConst_vars_subset u c e hx
          exact Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase h1, S.hEqs.hsub e he (Finset.mem_of_mem_erase h1)⟩
        hwt := by
          intro e' he'
          rcases List.mem_map.mp he' with ⟨e, he, rfl⟩
          exact (substAffEqConst_card_le u c e).trans (S.hEqs.hwt e he)
        hFair := by
          intro val hpar heqs0 w hw
          let val' := Function.update val u 0
          have hpar' : ∀ x ∈ S.params, val' x = 0 := by
            intro x hx
            by_cases hxu : x = u
            · subst hxu; simp [val']
            · simp [val', Function.update_of_ne hxu, hpar x (Finset.mem_erase.mpr ⟨hxu, hx⟩)]
          have heqs' : ∀ e ∈ S.eqs, evalAffEq e val' = 0 := by
            intro e he
            have h1 := substAffEqConst_eval u 0 e val
            unfold substAffEqConst at h1
            have h0 := heqs0 (substAffEqConst u c e) (List.mem_map.mpr ⟨e, he, rfl⟩)
            by_cases hue : u ∈ e.vars
            · simp only [hue, ite_true, add_zero] at h1
              have hsame : evalAffEq (substAffEqConst u c e) val =
                  evalAffEq ⟨e.vars.erase u, e.rhs⟩ val := by
                simp [substAffEqConst, hue, evalAffEq]
              rw [hsame, h1] at h0; exact h0
            · simp only [hue, ite_false, add_zero] at h1
              have hsame : evalAffEq (substAffEqConst u c e) val = evalAffEq e val := by
                simp [substAffEqConst, hue]
              rw [hsame, h1] at h0; exact h0
          have h0 := S.hEqs.hFair val' hpar' heqs' w hw
          have hwu : w ≠ u := fun h => hu_na (h ▸ hw)
          have hupd : val' w = val w := Function.update_of_ne hwu 0 val
          exact hupd.symm.trans h0 }
    hAcyc := hunion.symm ▸ hac.1
    hOut := by
      intro w hw
      dsimp only [out', mapOutByEnv] at hw
      cases hres : resolveAWire acycRes.2 S.outWire with
      | const b => simp [hres] at hw
      | lit x neg =>
          simp only [hres] at hw; injection hw with hw; subst hw
          cases how : S.outWire with
          | const b => simp [how, resolveAWire] at hres
          | wire y =>
              simp only [how, resolveAWire] at hres
              rw [hunion]; exact hac.2.2.1 y (S.hOut y how) x neg hres
    hPhiInj := by
      intro u' hsum w hw
      let u_ext := Function.update u' u 0
      have hsum_ext : (∑ x ∈ S.params, u_ext x • S.phiCol x) = 0 := by
        rw [← Finset.add_sum_erase S.params (fun x => u_ext x • S.phiCol x) hu]
        have hu0 : u_ext u = 0 := Function.update_self u 0 u'
        rw [hu0, zero_smul, zero_add]
        have hcongr : (∑ x ∈ S.params.erase u, u_ext x • S.phiCol x) =
            ∑ x ∈ S.params.erase u, u' x • S.phiCol x :=
          Finset.sum_congr rfl fun x hx => by simp [u_ext, Function.update_of_ne (Finset.ne_of_mem_erase hx)]
        rw [hcongr]; exact hsum
      have h0 := S.hPhiInj u_ext hsum_ext w (Finset.mem_of_mem_erase hw)
      simpa [u_ext, Function.update_of_ne (Finset.ne_of_mem_erase hw)] using h0 }

theorem applySubstConst_spec {n : ℕ} {f : (Fin n → Bool) → Bool}
    (S : FairState n) (hcomp : S.Computes f) (u : ℕ) (hu : u ∈ S.params) (c : ZMod 2)
    (pairs' : List PairEntry) (hp' : PairsValid (S.params.erase u) pairs')
    (hpair_emb : ∀ u', inPairZeroSet pairs' u' → inPairZeroSet S.pairs (Function.update u' u c)) :
    let S' := S.applySubstConst u hu c pairs' hp'
    S'.Computes f ∧ S'.eqs.length = S.eqs.length ∧
    acycReadCount u S.acyc + S'.acyc.length ≤ S.acyc.length ∧
    (∀ w ∈ S'.params, S'.wireUsed w → S.wireUsed w) ∧
    (∀ j : Fin S.eqs.length, (S'.eqs[j]'(by simp [S', applySubstConst])).vars.card =
      if u ∈ (S.eqs[j]).vars then (S.eqs[j]).vars.card - 1 else (S.eqs[j]).vars.card) := by
  let S' := S.applySubstConst u hu c pairs' hp'
  have hu_na : u ∉ S.auxs := Finset.disjoint_left.mp S.hDisjPA hu
  have hac := applySubstWireAcyc S.hAcyc (Finset.mem_union_left _ hu)
    (v := u) (sv := .const (z2ToBool c)) (fun _ _ h => by cases h)
  refine ⟨?_, by simp [applySubstConst], ?_, ?_, ?_⟩
  · -- Computes f
    intro u' hu'
    let u_orig := Function.update u' u c
    have hphi : S'.phiMap u' = S.phiMap u_orig := by
      unfold phiMap; dsimp only [S', applySubstConst]
      rw [← Finset.add_sum_erase S.params (fun x => u_orig x • S.phiCol x) hu]
      have huc : u_orig u = c := Function.update_self u c u'
      rw [huc]
      have hcongr : (∑ x ∈ S.params.erase u, u_orig x • S.phiCol x) =
          ∑ x ∈ S.params.erase u, u' x • S.phiCol x :=
        Finset.sum_congr rfl fun x hx => by simp [u_orig, Function.update_of_ne (Finset.ne_of_mem_erase hx)]
      rw [hcongr]; abel
    rw [hphi, ← hcomp u_orig (hpair_emb u' hu')]
    let valNew := solAuxVal S'.hDisjPA S'.hEqs u'
    let valExt := Function.update valNew u c
    have hsol_ext : ∀ x ∈ S.params ∪ S.auxs, valExt x = solAuxVal S.hDisjPA S.hEqs u_orig x := by
      refine solAuxVal_unique S.hDisjPA S.hEqs u_orig valExt ?_ ?_
      · intro x hx
        by_cases hxu : x = u
        · subst hxu; simp [valExt, u_orig]
        · simp [valExt, u_orig, Function.update_of_ne hxu, valNew,
            solAuxVal_param S'.hDisjPA S'.hEqs u' (Finset.mem_erase.mpr ⟨hxu, hx⟩)]
      · intro e he
        exact (substAffEqConst_sat u c e valNew).mp
          (solAuxVal_eq S'.hDisjPA S'.hEqs u' _ (List.mem_map.mpr ⟨e, he, rfl⟩))
    have hagree : ∀ x ∈ (S.params ∪ S.auxs).erase u,
        z2ToBool (solAuxVal S.hDisjPA S.hEqs u_orig x) = z2ToBool (valNew x) := by
      intro x hx
      rw [← hsol_ext x (Finset.mem_of_mem_erase hx)]
      simp [valExt, Function.update_of_ne (Finset.ne_of_mem_erase hx)]
    have hu_bool : z2ToBool (solAuxVal S.hDisjPA S.hEqs u_orig u) =
        (SymVal.const (z2ToBool c)).eval (fun x => z2ToBool (valNew x)) := by
      rw [← hsol_ext u (Finset.mem_union_left _ hu)]
      simp [valExt, SymVal.eval]
    have hsnd := hac.2.2.2 (fun x => z2ToBool (solAuxVal S.hDisjPA S.hEqs u_orig x))
      (fun x => z2ToBool (valNew x)) hagree hu_bool
    show xor S'.outNeg (evalAWire (evalAcyc (fun x => z2ToBool (valNew x)) S'.acyc) S'.outWire) =
      xor S.outNeg (evalAWire (evalAcyc (fun x => z2ToBool (solAuxVal S.hDisjPA S.hEqs u_orig x)) S.acyc) S.outWire)
    change xor (mapOutByEnv (simplifyAcyc (Function.update idEnv u (.const (z2ToBool c))) S.acyc).2 S.outWire S.outNeg).2
      (evalAWire (evalAcyc (fun x => z2ToBool (valNew x))
        (simplifyAcyc (Function.update idEnv u (.const (z2ToBool c))) S.acyc).1)
        (mapOutByEnv (simplifyAcyc (Function.update idEnv u (.const (z2ToBool c))) S.acyc).2 S.outWire S.outNeg).1) = _
    rw [mapOutByEnv_eval]
    congr 1
    cases how : S.outWire with
    | const b => rfl
    | wire x => exact (hsnd x (S.hOut x how)).symm
  · -- acycReadCount u S.acyc + S'.acyc.length ≤ S.acyc.length
    exact simplifyAcyc_elim_ge_readCount (Function.update idEnv u (.const (z2ToBool c))) S.acyc
      u (z2ToBool c) (Function.update_self _ _ _)
      (acycValid_not_mem_rest_id S.hAcyc (Finset.mem_union_left _ hu))
  · -- wireUsed monotonicity
    intro w hw hwused
    have hwu : w ≠ u := Finset.ne_of_mem_erase hw
    have hwp : w ∈ S.params := Finset.mem_of_mem_erase hw
    rcases hwused with ⟨e', he', hwe'⟩ | hread | hout
    · rcases List.mem_map.mp he' with ⟨e, he, rfl⟩
      exact Or.inl ⟨e, he, Finset.mem_of_mem_erase (substAffEqConst_vars_subset u c e hwe')⟩
    · have h12 := simplifyAcyc_readSet_subset_of_env
        (avail := S.params ∪ S.auxs) (gs := S.acyc)
        (env := Function.update idEnv u (.const (z2ToBool c)))
        (P := fun x => x ∈ S.params → S.wireUsed x) S.hAcyc
        (fun x hx y neg hxy hyp => by
          by_cases hxu : x = u
          · subst hxu; simp at hxy
          · rw [Function.update_of_ne hxu] at hxy; simp only [idEnv] at hxy
            injection hxy with hy _; subst hy; exact Or.inr (Or.inl hx))
        (fun g hg y neg hgy hyp => by
          have hne : g.id ≠ u := acycValid_not_mem_rest_id S.hAcyc (Finset.mem_union_left _ hu) g hg
          rw [Function.update_of_ne hne] at hgy; simp only [idEnv] at hgy
          injection hgy with hy _; subst hy
          exact absurd (Finset.mem_union_left _ hyp)
            (fun hm => acycValid_not_mem_rest_id S.hAcyc hm g hg rfl))
      exact h12.1 w hread (Finset.mem_union_left _ hwp) hwp
    · dsimp only [S', applySubstConst, mapOutByEnv] at hout
      cases hres : resolveAWire (simplifyAcyc (Function.update idEnv u (.const (z2ToBool c))) S.acyc).2 S.outWire with
      | const b => simp [hres] at hout
      | lit y neg =>
          simp only [hres] at hout; injection hout with hy; subst y
          cases how : S.outWire with
          | const b => simp [how, resolveAWire] at hres
          | wire x =>
              simp only [how, resolveAWire] at hres
              by_cases hxr : x ∈ acycReadSet S.acyc ∪ (S.acyc.map AcycGate.id).toFinset
              · have h12 := simplifyAcyc_readSet_subset_of_env
                  (avail := S.params ∪ S.auxs) (gs := S.acyc)
                  (env := Function.update idEnv u (.const (z2ToBool c)))
                  (P := fun z => z ∈ S.params → S.wireUsed z) S.hAcyc
                  (fun z hz y' neg' hzy hyp => by
                    by_cases hzu : z = u
                    · subst hzu; simp at hzy
                    · rw [Function.update_of_ne hzu] at hzy; simp only [idEnv] at hzy
                      injection hzy with hy' _; subst hy'; exact Or.inr (Or.inl hz))
                  (fun g hg y' neg' hgy hyp => by
                    have hne : g.id ≠ u := acycValid_not_mem_rest_id S.hAcyc (Finset.mem_union_left _ hu) g hg
                    rw [Function.update_of_ne hne] at hgy; simp only [idEnv] at hgy
                    injection hgy with hy' _; subst hy'
                    exact absurd (Finset.mem_union_left _ hyp)
                      (fun hm => acycValid_not_mem_rest_id S.hAcyc hm g hg rfl))
                exact h12.2 x hxr w neg hres (Finset.mem_union_left _ hwp) hwp
              · have hnot_g : ∀ g ∈ S.acyc, g.id ≠ x := fun g hg heq =>
                  hxr (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨g, hg, heq⟩)))
                rw [simplifyAcyc_env_unchanged _ S.acyc hnot_g] at hres
                by_cases hxu : x = u
                · subst hxu; simp at hres
                · rw [Function.update_of_ne hxu] at hres; simp only [idEnv] at hres
                  injection hres with hy _; subst hy; exact Or.inr (Or.inr how)
  · intro j
    have hget : (S'.eqs[j]'(by simp [S', applySubstConst])) = substAffEqConst u c (S.eqs[j]) := by
      dsimp only [S', applySubstConst]
      exact List.getElem_map (f := substAffEqConst u c) (l := S.eqs) (i := j.val)
    rw [hget]
    unfold substAffEqConst
    split_ifs with h
    · exact Finset.card_erase_of_mem h
    · rfl

/-- **Primitive 8a (`applyPC`):** Pair Creation `⟨x, a, y, b⟩ :: S.pairs` on two distinct unpaired
parameters `x, y ∈ S.params`! Leaves `eqs, acyc, outWire, outNeg, Φ` identical! -/
def applyPC {n : ℕ} (S : FairState n) (x y : ℕ) (a b : ZMod 2)
    (hx : x ∈ S.params) (hy : y ∈ S.params) (hne : x ≠ y)
    (hx_np : x ∉ pairedSet S.pairs) (hy_np : y ∉ pairedSet S.pairs) : FairState n :=
  { S with
    pairs := ⟨x, a, y, b⟩ :: S.pairs
    hPairs := ⟨hx, hy, hne, hx_np, hy_np, S.hPairs⟩ }

theorem applyPC_spec {n : ℕ} {f : (Fin n → Bool) → Bool}
    (S : FairState n) (hcomp : S.Computes f) (x y : ℕ) (a b : ZMod 2)
    (hx : x ∈ S.params) (hy : y ∈ S.params) (hne : x ≠ y)
    (hx_np : x ∉ pairedSet S.pairs) (hy_np : y ∉ pairedSet S.pairs) :
    let S' := S.applyPC x y a b hx hy hne hx_np hy_np
    S'.Computes f ∧ S'.size = S.size ∧ S'.pairs.length = S.pairs.length + 1 ∧
    S'.activeDim + 1 = S.activeDim ∧
    S'.unpairedUsed = (S.unpairedUsed.erase x).erase y := by
  let S' := S.applyPC x y a b hx hy hne hx_np hy_np
  have hle_pairs : S.pairs.length + 1 ≤ S.params.card := by
    have := pairs_length_le_params S'.hPairs
    simpa [S', applyPC] using this
  have hwu : ∀ w, S'.wireUsed w ↔ S.wireUsed w := fun _ => Iff.rfl
  refine ⟨fun u hu => hcomp u (fun pr hpr => hu pr (List.mem_cons_of_mem _ hpr)), rfl, rfl, ?_, ?_⟩
  · change S.params.card - (S.pairs.length + 1) + 1 = S.params.card - S.pairs.length
    omega
  · ext w
    simp only [mem_unpairedUsed_iff, Finset.mem_erase, applyPC, pairedSet, Finset.mem_insert,
      not_or]
    tauto

/-- **Primitive 8b (`applyPFXor`):** Remove pair `pr = S.pairs[idx]` and substitute
`pr.p := pr.r + (pr.a + pr.b + 1)` into `eqs`, `acyc`, `outWire`, and `Φ`!
Used in Case 2 (`H ∈ eqs` or `H ∈ acyc` with opposite polarities). -/
def applyPFXor {n : ℕ} (S : FairState n) (idx : Fin S.pairs.length) : FairState n :=
  let pr := S.pairs[idx]
  let c : ZMod 2 := pr.a + pr.b + 1
  have hpr_info : pr.p ∈ S.params ∧ pr.r ∈ S.params ∧ pr.p ≠ pr.r ∧
      pr.p ∉ pairedSet (S.pairs.eraseIdx idx.val) ∧
      PairsValid (S.params.erase pr.p) (S.pairs.eraseIdx idx.val) := by
    have hgen : ∀ (ps : List PairEntry) (k : Fin ps.length), PairsValid S.params ps →
        let q := ps[k]
        q.p ∈ S.params ∧ q.r ∈ S.params ∧ q.p ≠ q.r ∧
        q.p ∉ pairedSet (ps.eraseIdx k.val) ∧
        PairsValid (S.params.erase q.p) (ps.eraseIdx k.val) := by
      intro ps
      induction ps with
      | nil => intro k; exact Fin.elim0 k
      | cons hd tl ih =>
          intro k hpv
          rcases hpv with ⟨hp1, hr1, hne1, hpni, hrni, htl⟩
          cases k using Fin.cases with
          | zero =>
              refine ⟨hp1, hr1, hne1, hpni, pairsValid_erase htl hpni⟩
          | succ k' =>
              obtain ⟨hp2, hr2, hne2, hpni2, hval2⟩ := ih k' htl
              have hq_mem : tl[k'] ∈ tl := List.getElem_mem k'.isLt
              have hqp_in_tl : (tl[k']).p ∈ pairedSet tl := mem_pairedSet_of_mem hq_mem
              have hqp_ne_hdp : (tl[k']).p ≠ hd.p := fun h => hpni (h ▸ hqp_in_tl)
              have hqp_ne_hdr : (tl[k']).p ≠ hd.r := fun h => hrni (h ▸ hqp_in_tl)
              have hsub_ps : pairedSet (tl.eraseIdx k'.val) ⊆ pairedSet tl :=
                pairedSet_eraseIdx_subset tl k'.val
              refine ⟨hp2, hr2, hne2, ?_, ?_⟩
              · simp only [Fin.val_succ, List.eraseIdx_cons_succ, pairedSet, Finset.mem_insert, not_or]
                exact ⟨hqp_ne_hdp, hqp_ne_hdr, hpni2⟩
              · simp only [Fin.val_succ, List.eraseIdx_cons_succ, PairsValid]
                exact ⟨Finset.mem_erase.mpr ⟨Ne.symm hqp_ne_hdp, hp1⟩,
                  Finset.mem_erase.mpr ⟨Ne.symm hqp_ne_hdr, hr1⟩,
                  hne1, fun m => hpni (hsub_ps m), fun m => hrni (hsub_ps m), hval2⟩
    exact hgen S.pairs idx S.hPairs
  have hp_in : pr.p ∈ S.params := hpr_info.1
  have hr_in : pr.r ∈ S.params := hpr_info.2.1
  have hne : pr.r ≠ pr.p := hpr_info.2.2.1.symm
  have hp_na : pr.p ∉ S.auxs := Finset.disjoint_left.mp S.hDisjPA hp_in
  have hunion : S.params.erase pr.p ∪ S.auxs = (S.params ∪ S.auxs).erase pr.p := by
    ext x; simp only [Finset.mem_union, Finset.mem_erase]
    constructor
    · rintro (⟨h1, h2⟩ | ha)
      · exact ⟨h1, Or.inl h2⟩
      · exact ⟨fun h => hp_na (h ▸ ha), Or.inr ha⟩
    · rintro ⟨h1, hp | ha⟩
      · exact Or.inl ⟨h1, hp⟩
      · exact Or.inr ha
  let env := Function.update idEnv pr.p (.lit pr.r (z2ToBool c))
  let acycRes := simplifyAcyc env S.acyc
  let out' := mapOutByEnv acycRes.2 S.outWire S.outNeg
  have hac := applySubstWireAcyc S.hAcyc (Finset.mem_union_left _ hp_in)
    (v := pr.p) (sv := .lit pr.r (z2ToBool c))
    (fun u _ h => by injection h with hu _; subst hu; exact Finset.mem_erase.mpr ⟨hne, Finset.mem_union_left _ hr_in⟩)
  { params := S.params.erase pr.p
    auxs := S.auxs
    pairs := S.pairs.eraseIdx idx.val
    eqs := S.eqs.map (substAffEqLit pr.p pr.r c)
    acyc := acycRes.1
    outWire := out'.1
    outNeg := out'.2
    phiConst := S.phiConst + c • S.phiCol pr.p
    phiCol := Function.update S.phiCol pr.r (S.phiCol pr.r + S.phiCol pr.p)
    hDisjPA := Finset.disjoint_of_subset_left (Finset.erase_subset pr.p S.params) S.hDisjPA
    hPairs := hpr_info.2.2.2.2
    hEqs :=
      { hlen := by simp [S.hEqs.hlen]
        hsub := by
          intro e' he' x hx
          rcases List.mem_map.mp he' with ⟨e, he, rfl⟩
          rw [hunion]
          rcases Finset.mem_insert.mp (substAffEqLit_vars_subset pr.p pr.r c e hne hx) with rfl | h2
          · exact Finset.mem_erase.mpr ⟨hne, Finset.mem_union_left _ hr_in⟩
          · exact Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase h2, S.hEqs.hsub e he (Finset.mem_of_mem_erase h2)⟩
        hwt := by
          intro e' he'
          rcases List.mem_map.mp he' with ⟨e, he, rfl⟩
          exact (substAffEqLit_card_le pr.p pr.r c e).trans (S.hEqs.hwt e he)
        hFair := by
          intro val hpar heqs0 w hw
          let val' := Function.update val pr.p (val pr.r)
          have hr0 : val pr.r = 0 := hpar pr.r (Finset.mem_erase.mpr ⟨hne, hr_in⟩)
          have hpar' : ∀ x ∈ S.params, val' x = 0 := by
            intro x hx
            by_cases hxp : x = pr.p
            · subst hxp; simp [val', hr0]
            · simp [val', Function.update_of_ne hxp, hpar x (Finset.mem_erase.mpr ⟨hxp, hx⟩)]
          have heqs' : ∀ e ∈ S.eqs, evalAffEq e val' = 0 := by
            intro e he
            have h1 := substAffEqLit_eval pr.p pr.r 0 e val hne
            unfold substAffEqLit at h1
            have h0 := heqs0 (substAffEqLit pr.p pr.r c e) (List.mem_map.mpr ⟨e, he, rfl⟩)
            by_cases hpe : pr.p ∈ e.vars
            · simp only [hpe, ite_true, add_zero] at h1
              have hsame : evalAffEq (substAffEqLit pr.p pr.r c e) val =
                  evalAffEq ⟨symmDiff (e.vars.erase pr.p) {pr.r}, e.rhs⟩ val := by
                simp [substAffEqLit, hpe, evalAffEq]
              rw [hsame, h1] at h0; exact h0
            · simp only [hpe, ite_false, add_zero] at h1
              have hsame : evalAffEq (substAffEqLit pr.p pr.r c e) val = evalAffEq e val := by
                simp [substAffEqLit, hpe]
              rw [hsame, h1] at h0; exact h0
          have h0 := S.hEqs.hFair val' hpar' heqs' w hw
          have hwp : w ≠ pr.p := fun h => hp_na (h ▸ hw)
          have hupd : val' w = val w := Function.update_of_ne hwp (val pr.r) val
          exact hupd.symm.trans h0 }
    hAcyc := hunion.symm ▸ hac.1
    hOut := by
      intro w hw
      dsimp only [out', mapOutByEnv] at hw
      cases hres : resolveAWire acycRes.2 S.outWire with
      | const b => simp [hres] at hw
      | lit x neg =>
          simp only [hres] at hw; injection hw with hw; subst hw
          cases how : S.outWire with
          | const b => simp [how, resolveAWire] at hres
          | wire y =>
              simp only [how, resolveAWire] at hres
              rw [hunion]; exact hac.2.2.1 y (S.hOut y how) x neg hres
    hPhiInj := by
      intro u' hsum w hw
      let u_ext := Function.update u' pr.p (u' pr.r)
      have hr_er : pr.r ∈ S.params.erase pr.p := Finset.mem_erase.mpr ⟨hne, hr_in⟩
      have hsum_ext : (∑ x ∈ S.params, u_ext x • S.phiCol x) = 0 := by
        rw [← Finset.add_sum_erase S.params (fun x => u_ext x • S.phiCol x) hp_in]
        have hup : u_ext pr.p = u' pr.r := Function.update_self pr.p (u' pr.r) u'
        rw [hup]
        rw [← Finset.add_sum_erase (S.params.erase pr.p) (fun x => u' x • Function.update S.phiCol pr.r (S.phiCol pr.r + S.phiCol pr.p) x) hr_er] at hsum
        rw [← Finset.add_sum_erase (S.params.erase pr.p) (fun x => u_ext x • S.phiCol x) hr_er]
        have hcongr : (∑ x ∈ (S.params.erase pr.p).erase pr.r, u_ext x • S.phiCol x) =
            ∑ x ∈ (S.params.erase pr.p).erase pr.r,
              u' x • Function.update S.phiCol pr.r (S.phiCol pr.r + S.phiCol pr.p) x :=
          Finset.sum_congr rfl fun x hx => by
            have hxr : x ≠ pr.r := Finset.ne_of_mem_erase hx
            have hxp : x ≠ pr.p := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
            simp [u_ext, Function.update_of_ne hxp, Function.update_of_ne hxr]
        rw [hcongr]
        simp only [u_ext, Function.update_of_ne hne, Function.update_self, smul_add] at hsum ⊢
        calc u' pr.r • S.phiCol pr.p + (u' pr.r • S.phiCol pr.r +
              ∑ x ∈ (S.params.erase pr.p).erase pr.r,
                u' x • Function.update S.phiCol pr.r (S.phiCol pr.r + S.phiCol pr.p) x)
            = (u' pr.r • S.phiCol pr.r + u' pr.r • S.phiCol pr.p) +
              ∑ x ∈ (S.params.erase pr.p).erase pr.r,
                u' x • Function.update S.phiCol pr.r (S.phiCol pr.r + S.phiCol pr.p) x := by abel
          _ = 0 := hsum
      have h0 := S.hPhiInj u_ext hsum_ext w (Finset.mem_of_mem_erase hw)
      simpa [u_ext, Function.update_of_ne (Finset.ne_of_mem_erase hw)] using h0 }

theorem applyPFXor_computes {n : ℕ} {f : (Fin n → Bool) → Bool}
    (S : FairState n) (hcomp : S.Computes f) (idx : Fin S.pairs.length) :
    (S.applyPFXor idx).Computes f := by
  let S' := S.applyPFXor idx
  let pr := S.pairs[idx]
  let c : ZMod 2 := pr.a + pr.b + 1
  have hpr_mem : pr ∈ S.pairs := List.getElem_mem idx.isLt
  have hp_in : pr.p ∈ S.params := pairedSet_subset_params S.hPairs (mem_pairedSet_of_mem hpr_mem)
  have hr_in : pr.r ∈ S.params := pairedSet_subset_params S.hPairs (mem_pairedSet_r_of_mem hpr_mem)
  have hne : pr.r ≠ pr.p := by
    have hgen : ∀ (ps : List PairEntry), PairsValid S.params ps → ∀ q ∈ ps, q.r ≠ q.p := by
      intro ps; induction ps with
      | nil => intro _ _ h; cases h
      | cons a b ih =>
          rintro ⟨_, _, hne1, _, _, hb⟩ q hq
          rcases List.mem_cons.mp hq with rfl | ht
          · exact hne1.symm
          · exact ih hb q ht
    exact hgen S.pairs S.hPairs pr hpr_mem
  have hr_er : pr.r ∈ S.params.erase pr.p := Finset.mem_erase.mpr ⟨hne, hr_in⟩
  intro u' hu'
  let u_orig := Function.update u' pr.p (u' pr.r + c)
  have hu_orig_pair : inPairZeroSet S.pairs u_orig := by
    intro q hq
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
    let jf : Fin S.pairs.length := ⟨j, hj⟩
    by_cases hji : jf = idx
    · subst hji
      change (u_orig pr.p + pr.a) * (u_orig pr.r + pr.b) = 0
      simp only [u_orig, Function.update_self, Function.update_of_ne hne, c]
      have h1 : u' pr.r + (pr.a + pr.b + 1) + pr.a = (u' pr.r + pr.b) + 1 := by
        calc u' pr.r + (pr.a + pr.b + 1) + pr.a = (u' pr.r + pr.b) + 1 + (pr.a + pr.a) := by abel
          _ = (u' pr.r + pr.b) + 1 := by rw [z2_add_self, add_zero]
      rw [h1, mul_comm, z2_mul_add_one]
    · have hmem_er : S.pairs[jf] ∈ S.pairs.eraseIdx idx.val :=
        (mem_eraseIdx_iff_exists_ne idx).mpr ⟨jf, hji, rfl⟩
      have hne_p : (S.pairs[jf]).p ≠ pr.p :=
        Finset.ne_of_mem_erase (pairedSet_subset_params S'.hPairs (mem_pairedSet_of_mem hmem_er))
      have hne_r : (S.pairs[jf]).r ≠ pr.p :=
        Finset.ne_of_mem_erase (pairedSet_subset_params S'.hPairs (mem_pairedSet_r_of_mem hmem_er))
      change (u_orig (S.pairs[jf]).p + (S.pairs[jf]).a) *
        (u_orig (S.pairs[jf]).r + (S.pairs[jf]).b) = 0
      simp only [u_orig, Function.update_of_ne hne_p, Function.update_of_ne hne_r]
      exact hu' (S.pairs[jf]) hmem_er
  have hphi : S'.phiMap u' = S.phiMap u_orig := by
    unfold phiMap; dsimp only [S', applyPFXor]
    rw [← Finset.add_sum_erase S.params (fun x => u_orig x • S.phiCol x) hp_in]
    have hup : u_orig pr.p = u' pr.r + c := Function.update_self pr.p (u' pr.r + c) u'
    rw [hup]
    rw [← Finset.add_sum_erase (S.params.erase pr.p) (fun x => u' x • Function.update S.phiCol pr.r (S.phiCol pr.r + S.phiCol pr.p) x) hr_er]
    rw [← Finset.add_sum_erase (S.params.erase pr.p) (fun x => u_orig x • S.phiCol x) hr_er]
    have hcongr : (∑ x ∈ (S.params.erase pr.p).erase pr.r, u_orig x • S.phiCol x) =
        ∑ x ∈ (S.params.erase pr.p).erase pr.r,
          u' x • Function.update S.phiCol pr.r (S.phiCol pr.r + S.phiCol pr.p) x :=
      Finset.sum_congr rfl fun x hx => by
        have hxr : x ≠ pr.r := Finset.ne_of_mem_erase hx
        have hxp : x ≠ pr.p := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
        simp [u_orig, Function.update_of_ne hxp, Function.update_of_ne hxr]
    rw [hcongr]
    simp only [u_orig, Function.update_of_ne hne, Function.update_self, c, pr, add_smul, smul_add]
    abel
  rw [hphi, ← hcomp u_orig hu_orig_pair]
  let valNew := solAuxVal S'.hDisjPA S'.hEqs u'
  let valExt := Function.update valNew pr.p (valNew pr.r + c)
  have hsol_ext : ∀ x ∈ S.params ∪ S.auxs, valExt x = solAuxVal S.hDisjPA S.hEqs u_orig x := by
    refine solAuxVal_unique S.hDisjPA S.hEqs u_orig valExt ?_ ?_
    · intro x hx
      by_cases hxp : x = pr.p
      · subst hxp
        simp [valExt, u_orig, valNew, solAuxVal_param S'.hDisjPA S'.hEqs u' hr_er]
      · simp [valExt, u_orig, Function.update_of_ne hxp, valNew,
          solAuxVal_param S'.hDisjPA S'.hEqs u' (Finset.mem_erase.mpr ⟨hxp, hx⟩)]
    · intro e he
      exact (substAffEqLit_sat pr.p pr.r c e valNew hne).mp
        (solAuxVal_eq S'.hDisjPA S'.hEqs u' _ (List.mem_map.mpr ⟨e, he, rfl⟩))
  have hagree : ∀ x ∈ (S.params ∪ S.auxs).erase pr.p,
      z2ToBool (solAuxVal S.hDisjPA S.hEqs u_orig x) = z2ToBool (valNew x) := by
    intro x hx
    rw [← hsol_ext x (Finset.mem_of_mem_erase hx)]
    simp [valExt, Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  have hp_bool : z2ToBool (solAuxVal S.hDisjPA S.hEqs u_orig pr.p) =
      (SymVal.lit pr.r (z2ToBool c)).eval (fun x => z2ToBool (valNew x)) := by
    rw [← hsol_ext pr.p (Finset.mem_union_left _ hp_in)]
    simp [valExt, SymVal.eval, z2ToBool_add, Bool.xor_comm]
  have hac := applySubstWireAcyc S.hAcyc (Finset.mem_union_left _ hp_in)
    (v := pr.p) (sv := .lit pr.r (z2ToBool c))
    (fun u _ h => by injection h with hu _; subst hu; exact Finset.mem_erase.mpr ⟨hne, Finset.mem_union_left _ hr_in⟩)
  have hsnd := hac.2.2.2 (fun x => z2ToBool (solAuxVal S.hDisjPA S.hEqs u_orig x))
    (fun x => z2ToBool (valNew x)) hagree hp_bool
  show xor S'.outNeg (evalAWire (evalAcyc (fun x => z2ToBool (valNew x)) S'.acyc) S'.outWire) =
    xor S.outNeg (evalAWire (evalAcyc (fun x => z2ToBool (solAuxVal S.hDisjPA S.hEqs u_orig x)) S.acyc) S.outWire)
  change xor (mapOutByEnv (simplifyAcyc (Function.update idEnv pr.p (.lit pr.r (z2ToBool c))) S.acyc).2 S.outWire S.outNeg).2
    (evalAWire (evalAcyc (fun x => z2ToBool (valNew x))
      (simplifyAcyc (Function.update idEnv pr.p (.lit pr.r (z2ToBool c))) S.acyc).1)
      (mapOutByEnv (simplifyAcyc (Function.update idEnv pr.p (.lit pr.r (z2ToBool c))) S.acyc).2 S.outWire S.outNeg).1) = _
  rw [mapOutByEnv_eval]
  congr 1
  cases how : S.outWire with
  | const b => rfl
  | wire x => exact (hsnd x (S.hOut x how)).symm

/-! ### 2.5 Multi-Constant Substitution, Collision Wrapper, Normalization, & Head-AR Promotion -/

/-- Extract the output wire ID as an `Option ℕ` (`none` if `outWire` is constant). -/
def outIdOf {n : ℕ} (S : FairState n) : Option ℕ :=
  match S.outWire with
  | .const _ => none
  | .wire w => some w

theorem z2_eq_zero_of_ne_one {a : ZMod 2} (h : a ≠ 1) : a = 0 :=
  (z2_eq_zero_or_one a).resolve_right h

theorem isLinearB2Op_spec (op : B2Op) (h : isLinearB2Op op = true) :
    ∃ cop : Bool, ∀ a b, op a b = xor cop (xor a b) := by
  refine ⟨op false false, fun a b => ?_⟩
  unfold isLinearB2Op at h
  cases h00 : op false false <;> cases h01 : op false true <;>
    cases h10 : op true false <;> cases h11 : op true true <;>
    cases a <;> cases b <;> simp_all

theorem finset_sum_sdiff_add_inter {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    (s t : Finset α) (f : α → β) :
    (∑ x ∈ s \ t, f x) + (∑ x ∈ s ∩ t, f x) = ∑ x ∈ s, f x := by
  rw [← Finset.sum_union (Finset.disjoint_sdiff_inter s t), Finset.sdiff_union_inter]

theorem mem_acycReadSet_iff_exists {r : ℕ} {gs : List AcycGate} :
    r ∈ acycReadSet gs ↔ ∃ g ∈ gs, r ∈ awireSet g.left ∨ r ∈ awireSet g.right := by
  induction gs with
  | nil => simp [acycReadSet]
  | cons a b ih =>
      simp only [acycReadSet, Finset.mem_union, List.mem_cons, exists_eq_or_imp, ih]

/-- Substitute every `u ∈ K` to `c u` simultaneously in an `AffEq`. -/
def substAffEqConstSet (K : Finset ℕ) (c : ℕ → ZMod 2) (e : AffEq) : AffEq :=
  ⟨e.vars \ K, e.rhs + ∑ u ∈ e.vars ∩ K, c u⟩

theorem substAffEqConstSet_vars_subset (K : Finset ℕ) (c : ℕ → ZMod 2) (e : AffEq) :
    (substAffEqConstSet K c e).vars ⊆ e.vars \ K := Finset.Subset.rfl

theorem substAffEqConstSet_card_le (K : Finset ℕ) (c : ℕ → ZMod 2) (e : AffEq) :
    (substAffEqConstSet K c e).vars.card ≤ e.vars.card :=
  Finset.card_le_card Finset.sdiff_subset

theorem substAffEqConstSet_eval (K : Finset ℕ) (c : ℕ → ZMod 2) (e : AffEq) (val : ℕ → ZMod 2) :
    evalAffEq e (fun x => if x ∈ K then c x else val x) =
      evalAffEq (substAffEqConstSet K c e) val + ∑ u ∈ e.vars ∩ K, c u := by
  unfold evalAffEq substAffEqConstSet
  rw [← finset_sum_sdiff_add_inter e.vars K (fun x => if x ∈ K then c x else val x)]
  congr 1
  · refine Finset.sum_congr rfl fun x hx => ?_
    simp [(Finset.mem_sdiff.mp hx).2]
  · refine Finset.sum_congr rfl fun x hx => ?_
    simp [(Finset.mem_inter.mp hx).2]

theorem substAffEqConstSet_sat (K : Finset ℕ) (c : ℕ → ZMod 2) (e : AffEq) (val : ℕ → ZMod 2) :
    evalAffEq (substAffEqConstSet K c e) val = (substAffEqConstSet K c e).rhs ↔
      evalAffEq e (fun x => if x ∈ K then c x else val x) = e.rhs := by
  rw [substAffEqConstSet_eval]
  dsimp only [substAffEqConstSet]
  constructor
  · intro h; rw [h]
    calc e.rhs + ∑ u ∈ e.vars ∩ K, c u + ∑ u ∈ e.vars ∩ K, c u
        = e.rhs + ((∑ u ∈ e.vars ∩ K, c u) + ∑ u ∈ e.vars ∩ K, c u) := by abel
      _ = e.rhs := by simp [z2_add_self]
  · intro h
    have h1 := congrArg (· + ∑ u ∈ e.vars ∩ K, c u) h
    have h2 : evalAffEq ⟨e.vars \ K, e.rhs + ∑ u ∈ e.vars ∩ K, c u⟩ val +
        ∑ u ∈ e.vars ∩ K, c u + ∑ u ∈ e.vars ∩ K, c u =
        evalAffEq ⟨e.vars \ K, e.rhs + ∑ u ∈ e.vars ∩ K, c u⟩ val := by
      calc _ = evalAffEq ⟨e.vars \ K, e.rhs + ∑ u ∈ e.vars ∩ K, c u⟩ val +
            ((∑ u ∈ e.vars ∩ K, c u) + ∑ u ∈ e.vars ∩ K, c u) := by abel
        _ = _ := by simp [z2_add_self]
    exact h2.symm.trans h1

/-- Environment mapping every wire `w ∈ K` to `.const (z2ToBool (c w))` and all others to `.lit w false`. -/
def constSetEnv (K : Finset ℕ) (c : ℕ → ZMod 2) : ℕ → SymVal :=
  fun w => if w ∈ K then .const (z2ToBool (c w)) else .lit w false

/-- **Simultaneous Multi-Constant Substitution (`applySubstConstSet`):**
Fixes all parameters `u ∈ K ⊆ S.params` to `c u` in ONE single `simplifyAcyc` pass!
Powers `DK-1`, `DK-2`, and `Case 5 (k = 1, 2)` via `simplifyAcyc_collision`! -/
def applySubstConstSet {n : ℕ} (S : FairState n) (K : Finset ℕ) (hK : K ⊆ S.params)
    (c : ℕ → ZMod 2) (pairs' : List PairEntry) (hp' : PairsValid (S.params \ K) pairs') :
    FairState n :=
  have hK_na : Disjoint K S.auxs := Finset.disjoint_of_subset_left hK S.hDisjPA
  have hunion : S.params \ K ∪ S.auxs = (S.params ∪ S.auxs) \ K := by
    ext x; simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (⟨hp, hnK⟩ | ha)
      · exact ⟨Or.inl hp, hnK⟩
      · exact ⟨Or.inr ha, fun hxK => Finset.disjoint_left.mp hK_na hxK ha⟩
    · rintro ⟨hp | ha, hnK⟩
      · exact Or.inl ⟨hp, hnK⟩
      · exact Or.inr ha
  let env := constSetEnv K c
  have henv : EnvMapsTo (S.params ∪ S.auxs) ((S.params ∪ S.auxs) \ K) env := by
    intro w hw u neg hwu
    by_cases hwK : w ∈ K
    · simp [env, constSetEnv, hwK] at hwu
    · simp only [env, constSetEnv, hwK, ite_false] at hwu
      injection hwu with hu _; subst hu
      exact Finset.mem_sdiff.mpr ⟨hw, hwK⟩
  have hdisj_acyc : ∀ g ∈ S.acyc, g.id ∉ (S.params ∪ S.auxs) \ K :=
    fun g hg hm => acycValid_not_mem_rest_id S.hAcyc (Finset.mem_sdiff.mp hm).1 g hg rfl
  let acycRes := simplifyAcyc env S.acyc
  let out' := mapOutByEnv acycRes.2 S.outWire S.outNeg
  have hac := simplifyAcyc_valid_and_env (S.params ∪ S.auxs) ((S.params ∪ S.auxs) \ K)
    env S.acyc S.hAcyc henv hdisj_acyc
  { params := S.params \ K
    auxs := S.auxs
    pairs := pairs'
    eqs := S.eqs.map (substAffEqConstSet K c)
    acyc := acycRes.1
    outWire := out'.1
    outNeg := out'.2
    phiConst := S.phiConst + ∑ u ∈ K, c u • S.phiCol u
    phiCol := S.phiCol
    hDisjPA := Finset.disjoint_of_subset_left Finset.sdiff_subset S.hDisjPA
    hPairs := hp'
    hEqs :=
      { hlen := by simp [S.hEqs.hlen]
        hsub := by
          intro e' he' x hx
          rcases List.mem_map.mp he' with ⟨e, he, rfl⟩
          rw [hunion]
          rcases Finset.mem_sdiff.mp hx with ⟨hxe, hxnK⟩
          exact Finset.mem_sdiff.mpr ⟨S.hEqs.hsub e he hxe, hxnK⟩
        hwt := by
          intro e' he'
          rcases List.mem_map.mp he' with ⟨e, he, rfl⟩
          exact (substAffEqConstSet_card_le K c e).trans (S.hEqs.hwt e he)
        hFair := by
          intro val hpar heqs0 w hw
          let val' : ℕ → ZMod 2 := fun x => if x ∈ K then 0 else val x
          have hpar' : ∀ x ∈ S.params, val' x = 0 := by
            intro x hx
            by_cases hxK : x ∈ K
            · simp [val', hxK]
            · simp [val', hxK, hpar x (Finset.mem_sdiff.mpr ⟨hx, hxK⟩)]
          have heqs' : ∀ e ∈ S.eqs, evalAffEq e val' = 0 := by
            intro e he
            have h1 := substAffEqConstSet_eval K (fun _ => 0) e val
            have h0 := heqs0 (substAffEqConstSet K c e) (List.mem_map.mpr ⟨e, he, rfl⟩)
            have hsame : evalAffEq (substAffEqConstSet K (fun _ => 0) e) val =
                evalAffEq (substAffEqConstSet K c e) val := rfl
            have hsum0 : (∑ u ∈ e.vars ∩ K, (0 : ZMod 2)) = 0 := Finset.sum_const_zero
            rw [h1, hsum0, add_zero, hsame, h0]
          have h0 := S.hEqs.hFair val' hpar' heqs' w hw
          have hwnK : w ∉ K := fun hm => Finset.disjoint_left.mp hK_na hm hw
          simpa [val', hwnK] using h0 }
    hAcyc := hunion.symm ▸ hac.1
    hOut := by
      intro w hw
      dsimp only [out', mapOutByEnv] at hw
      cases hres : resolveAWire acycRes.2 S.outWire with
      | const b => simp [hres] at hw
      | lit x neg =>
          simp only [hres] at hw; injection hw with hw; subst hw
          cases how : S.outWire with
          | const b => simp [how, resolveAWire] at hres
          | wire y =>
              simp only [how, resolveAWire] at hres
              rw [hunion]; exact hac.2.1 y (S.hOut y how) x neg hres
    hPhiInj := by
      intro u' hsum w hw
      let u_ext : ℕ → ZMod 2 := fun x => if x ∈ K then 0 else u' x
      have hsum_ext : (∑ x ∈ S.params, u_ext x • S.phiCol x) = 0 := by
        rw [← finset_sum_sdiff_add_inter S.params K (fun x => u_ext x • S.phiCol x)]
        have h1 : (∑ x ∈ S.params \ K, u_ext x • S.phiCol x) = ∑ x ∈ S.params \ K, u' x • S.phiCol x :=
          Finset.sum_congr rfl fun x hx => by simp [u_ext, (Finset.mem_sdiff.mp hx).2]
        have h2 : (∑ x ∈ S.params ∩ K, u_ext x • S.phiCol x) = 0 :=
          Finset.sum_eq_zero fun x hx => by simp [u_ext, (Finset.mem_inter.mp hx).2]
        rw [h1, h2, add_zero]; exact hsum
      have h0 := S.hPhiInj u_ext hsum_ext w (Finset.mem_sdiff.mp hw).1
      simpa [u_ext, (Finset.mem_sdiff.mp hw).2] using h0 }

theorem applySubstConstSet_spec {n : ℕ} {f : (Fin n → Bool) → Bool}
    (S : FairState n) (hcomp : S.Computes f) (K : Finset ℕ) (hK : K ⊆ S.params)
    (c : ℕ → ZMod 2) (pairs' : List PairEntry) (hp' : PairsValid (S.params \ K) pairs')
    (hpair_emb : ∀ u', inPairZeroSet pairs' u' →
      inPairZeroSet S.pairs (fun x => if x ∈ K then c x else u' x)) :
    let S' := S.applySubstConstSet K hK c pairs' hp'
    S'.Computes f ∧ S'.eqs.length = S.eqs.length ∧
    S'.params.card + K.card = S.params.card ∧
    (∀ w ∈ S'.params, S'.wireUsed w → S.wireUsed w) := by
  let S' := S.applySubstConstSet K hK c pairs' hp'
  have hK_na : Disjoint K S.auxs := Finset.disjoint_of_subset_left hK S.hDisjPA
  have hcard : S'.params.card + K.card = S.params.card := by
    change (S.params \ K).card + K.card = S.params.card
    exact Finset.card_sdiff_add_card_eq_card hK
  refine ⟨?_, by simp [applySubstConstSet], hcard, ?_⟩
  · intro u' hu'
    let u_orig : ℕ → ZMod 2 := fun x => if x ∈ K then c x else u' x
    have hphi : S'.phiMap u' = S.phiMap u_orig := by
      unfold phiMap; dsimp only [S', applySubstConstSet]
      rw [← finset_sum_sdiff_add_inter S.params K (fun x => u_orig x • S.phiCol x)]
      have h1 : (∑ x ∈ S.params \ K, u_orig x • S.phiCol x) = ∑ x ∈ S.params \ K, u' x • S.phiCol x :=
        Finset.sum_congr rfl fun x hx => by simp [u_orig, (Finset.mem_sdiff.mp hx).2]
      have h2 : (∑ x ∈ S.params ∩ K, u_orig x • S.phiCol x) = ∑ x ∈ K, c x • S.phiCol x := by
        rw [Finset.inter_eq_right.mpr hK]
        exact Finset.sum_congr rfl fun x hx => by simp [u_orig, hx]
      rw [h1, h2]; abel
    rw [hphi, ← hcomp u_orig (hpair_emb u' hu')]
    let valNew := solAuxVal S'.hDisjPA S'.hEqs u'
    let valExt : ℕ → ZMod 2 := fun x => if x ∈ K then c x else valNew x
    have hsol_ext : ∀ x ∈ S.params ∪ S.auxs, valExt x = solAuxVal S.hDisjPA S.hEqs u_orig x := by
      refine solAuxVal_unique S.hDisjPA S.hEqs u_orig valExt ?_ ?_
      · intro x hx
        by_cases hxK : x ∈ K
        · simp [valExt, u_orig, hxK]
        · simp [valExt, u_orig, hxK, valNew,
            solAuxVal_param S'.hDisjPA S'.hEqs u' (Finset.mem_sdiff.mpr ⟨hx, hxK⟩)]
      · intro e he
        exact (substAffEqConstSet_sat K c e valNew).mp
          (solAuxVal_eq S'.hDisjPA S'.hEqs u' _ (List.mem_map.mpr ⟨e, he, rfl⟩))
    have henv : EnvMapsTo (S.params ∪ S.auxs) ((S.params ∪ S.auxs) \ K) (constSetEnv K c) := by
      intro w hw u neg hwu
      by_cases hwK : w ∈ K
      · simp [constSetEnv, hwK] at hwu
      · simp only [constSetEnv, hwK, ite_false] at hwu
        injection hwu with hu _; subst hu
        exact Finset.mem_sdiff.mpr ⟨hw, hwK⟩
    have hdisj_acyc : ∀ g ∈ S.acyc, g.id ∉ (S.params ∪ S.auxs) \ K :=
      fun g hg hm => acycValid_not_mem_rest_id S.hAcyc (Finset.mem_sdiff.mp hm).1 g hg rfl
    have hagree : ∀ w ∈ S.params ∪ S.auxs,
        z2ToBool (solAuxVal S.hDisjPA S.hEqs u_orig w) =
          (constSetEnv K c w).eval (fun x => z2ToBool (valNew x)) := by
      intro w hw
      rw [← hsol_ext w hw]
      by_cases hwK : w ∈ K
      · simp [valExt, constSetEnv, hwK, SymVal.eval]
      · simp [valExt, constSetEnv, hwK, SymVal.eval]
    have hsnd := simplifyAcyc_sound (S.params ∪ S.auxs) ((S.params ∪ S.auxs) \ K)
      (constSetEnv K c) S.acyc (fun x => z2ToBool (solAuxVal S.hDisjPA S.hEqs u_orig x))
      (fun x => z2ToBool (valNew x)) S.hAcyc henv hdisj_acyc hagree
    show xor S'.outNeg (evalAWire (evalAcyc (fun x => z2ToBool (valNew x)) S'.acyc) S'.outWire) =
      xor S.outNeg (evalAWire (evalAcyc (fun x => z2ToBool (solAuxVal S.hDisjPA S.hEqs u_orig x)) S.acyc) S.outWire)
    change xor (mapOutByEnv (simplifyAcyc (constSetEnv K c) S.acyc).2 S.outWire S.outNeg).2
      (evalAWire (evalAcyc (fun x => z2ToBool (valNew x))
        (simplifyAcyc (constSetEnv K c) S.acyc).1)
        (mapOutByEnv (simplifyAcyc (constSetEnv K c) S.acyc).2 S.outWire S.outNeg).1) = _
    rw [mapOutByEnv_eval]
    congr 1
    cases how : S.outWire with
    | const b => rfl
    | wire x => exact (hsnd x (S.hOut x how)).symm
  · intro w hw hwused
    have hwp : w ∈ S.params := (Finset.mem_sdiff.mp hw).1
    rcases hwused with ⟨e', he', hwe'⟩ | hread | hout
    · rcases List.mem_map.mp he' with ⟨e, he, rfl⟩
      exact Or.inl ⟨e, he, (Finset.mem_sdiff.mp hwe').1⟩
    · have h12 := simplifyAcyc_readSet_subset_of_env
        (avail := S.params ∪ S.auxs) (gs := S.acyc) (env := constSetEnv K c)
        (P := fun x => x ∈ S.params → S.wireUsed x) S.hAcyc
        (fun x hx y neg hxy hyp => by
          by_cases hxK : x ∈ K
          · simp [constSetEnv, hxK] at hxy
          · simp only [constSetEnv, hxK, ite_false] at hxy
            injection hxy with hy _; subst hy; exact Or.inr (Or.inl hx))
        (fun g hg y neg hgy hyp => by
          have hne : g.id ∉ K := fun hm => acycValid_not_mem_rest_id S.hAcyc (Finset.mem_union_left _ (hK hm)) g hg rfl
          simp only [constSetEnv, hne, ite_false] at hgy
          injection hgy with hy _; subst hy
          exact absurd (Finset.mem_union_left _ hyp)
            (fun hm => acycValid_not_mem_rest_id S.hAcyc hm g hg rfl))
      exact h12.1 w hread (Finset.mem_union_left _ hwp) hwp
    · dsimp only [S', applySubstConstSet, mapOutByEnv] at hout
      cases hres : resolveAWire (simplifyAcyc (constSetEnv K c) S.acyc).2 S.outWire with
      | const b => simp [hres] at hout
      | lit y neg =>
          simp only [hres] at hout; injection hout with hy; subst y
          cases how : S.outWire with
          | const b => simp [how, resolveAWire] at hres
          | wire x =>
              simp only [how, resolveAWire] at hres
              by_cases hxr : x ∈ acycReadSet S.acyc ∪ (S.acyc.map AcycGate.id).toFinset
              · have h12 := simplifyAcyc_readSet_subset_of_env
                  (avail := S.params ∪ S.auxs) (gs := S.acyc) (env := constSetEnv K c)
                  (P := fun z => z ∈ S.params → S.wireUsed z) S.hAcyc
                  (fun z hz y' neg' hzy hyp => by
                    by_cases hzK : z ∈ K
                    · simp [constSetEnv, hzK] at hzy
                    · simp only [constSetEnv, hzK, ite_false] at hzy
                      injection hzy with hy' _; subst hy'; exact Or.inr (Or.inl hz))
                  (fun g hg y' neg' hgy hyp => by
                    have hne : g.id ∉ K := fun hm =>
                      acycValid_not_mem_rest_id S.hAcyc (Finset.mem_union_left _ (hK hm)) g hg rfl
                    simp only [constSetEnv, hne, ite_false] at hgy
                    injection hgy with hy' _; subst hy'
                    exact absurd (Finset.mem_union_left _ hyp)
                      (fun hm => acycValid_not_mem_rest_id S.hAcyc hm g hg rfl))
                exact h12.2 x hxr w neg hres (Finset.mem_union_left _ hwp) hwp
              · have hnot_g : ∀ g ∈ S.acyc, g.id ≠ x := fun g hg heq =>
                  hxr (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨g, hg, heq⟩)))
                rw [simplifyAcyc_env_unchanged _ S.acyc hnot_g] at hres
                by_cases hxK : x ∈ K
                · simp [constSetEnv, hxK] at hres
                · simp only [constSetEnv, hxK, ite_false] at hres
                  injection hres with hy _; subst hy; exact Or.inr (Or.inr how)

/-- **Head-Collision + Unused-Partner Lemma for `applySubstConstSet`:**
When `S.acyc = g :: rest`, `AcycNoDead (outIdOf S) S.acyc`, `S.outWire ≠ .wire g.id`,
`simplifyOneGate (constSetEnv K c) g = .elim (.const c_g)`, and `S'` computes a `d`-disperser `f`
with `d ≤ S'.activeDim`:
1. Every subset `T ⊆ insert g.id K` with `T ⊆ acycReadSet rest` deletes `≥ T.card + 1` gates in `S.acyc`!
2. Any surviving wire `w ∈ S'.params` not appearing in `S.eqs`, `acycReadSet rest`, or `S.outWire`
   satisfies `¬ S'.wireUsed w`! -/
theorem applySubstConstSet_head_collision {n d : ℕ} {f : (Fin n → Bool) → Bool}
    (hf : IsAffineDisperser f d) (S : FairState n)
    (K : Finset ℕ) (hK : K ⊆ S.params) (c : ℕ → ZMod 2)
    (pairs' : List PairEntry) (hp' : PairsValid (S.params \ K) pairs')
    (hcomp' : (S.applySubstConstSet K hK c pairs' hp').Computes f)
    (hd' : d ≤ (S.applySubstConstSet K hK c pairs' hp').activeDim)
    (g : AcycGate) (rest : List AcycGate) (hacyc : S.acyc = g :: rest)
    (hnd : AcycNoDead (outIdOf S) S.acyc) (hout_ne : S.outWire ≠ .wire g.id)
    (c_g : Bool) (hhead : simplifyOneGate (constSetEnv K c) g = .elim (.const c_g)) :
    let S' := S.applySubstConstSet K hK c pairs' hp'
    (∀ T : Finset ℕ, (∀ s ∈ T, s = g.id ∨ s ∈ K) → (∀ s ∈ T, s ∈ acycReadSet rest) →
      S'.acyc.length + (T.card + 1) ≤ S.acyc.length) ∧
    (∀ w ∈ S'.params, (∀ e ∈ S.eqs, w ∉ e.vars) → w ∉ acycReadSet rest →
      S.outWire ≠ .wire w → ¬ S'.wireUsed w) := by
  let S' := S.applySubstConstSet K hK c pairs' hp'
  have hv_all : AcycValid (S.params ∪ S.auxs) (g :: rest) := hacyc ▸ S.hAcyc
  have hv_rest : AcycValid (insert g.id (S.params ∪ S.auxs)) rest := hv_all.2.2.2
  have hnd_rest : AcycNoDead (outIdOf S) rest := (hacyc ▸ hnd).2
  let env1 := Function.update (constSetEnv K c) g.id (.const c_g)
  have hsimp_eq : simplifyAcyc (constSetEnv K c) S.acyc = simplifyAcyc env1 rest := by
    rw [hacyc, simplifyAcyc, hhead]
  have hfresh : ∀ g' ∈ rest, (env1 g'.id).isConst = false := by
    intro g' hg'
    have hne_g : g'.id ≠ g.id := acycValid_not_mem_rest_id hv_rest (Finset.mem_insert_self g.id _) g' hg'
    have hni_K : g'.id ∉ K := fun hm =>
      acycValid_not_mem_rest_id hv_rest (Finset.mem_insert_of_mem (Finset.mem_union_left _ (hK hm))) g' hg' rfl
    simp [env1, Function.update_of_ne hne_g, constSetEnv, hni_K, SymVal.isConst]
  have hnotc : ∀ o, outIdOf S = some o → ((simplifyAcyc env1 rest).2 o).isConst = false := by
    intro o ho
    cases hco : ((simplifyAcyc env1 rest).2 o).isConst
    · rfl
    · exfalso
      have hex_b : ∃ b, (simplifyAcyc env1 rest).2 o = .const b := by
        cases hv2 : (simplifyAcyc env1 rest).2 o <;> simp_all [SymVal.isConst]
      rcases hex_b with ⟨b, hb⟩
      have how : S.outWire = .wire o := by
        cases h : S.outWire <;> simp [outIdOf, h] at ho
        subst ho; rfl
      have hsout : S'.outWire = .const (xor S.outNeg b) := by
        change (mapOutByEnv (simplifyAcyc (constSetEnv K c) S.acyc).2 S.outWire S.outNeg).1 =
          .const (xor S.outNeg b)
        rw [hsimp_eq, how, mapOutByEnv, resolveAWire, hb]
      exact const_output_contradiction hf S' hcomp' hsout hd'
  constructor
  · intro T hTK hTread
    have hcol := simplifyAcyc_collision (insert g.id (S.params ∪ S.auxs)) (outIdOf S)
      env1 rest hv_rest hnd_rest hfresh hnotc
    have hTsub : T ⊆ activeConstSources env1 rest := by
      intro s hs
      refine Finset.mem_filter.mpr ⟨hTread s hs, ?_⟩
      rcases hTK s hs with rfl | hsK
      · simp [env1, SymVal.isConst]
      · by_cases hsg : s = g.id
        · subst hsg; simp [env1, SymVal.isConst]
        · simp [env1, Function.update_of_ne hsg, constSetEnv, hsK, SymVal.isConst]
    have hcard := Finset.card_le_card hTsub
    have hacyc' : S'.acyc = (simplifyAcyc env1 rest).1 := by
      change (simplifyAcyc (constSetEnv K c) S.acyc).1 = _
      rw [hsimp_eq]
    rw [hacyc', hacyc, List.length_cons]
    omega
  · intro w hw hweq hwrest hwout hwused
    have hwp : w ∈ S.params := (Finset.mem_sdiff.mp hw).1
    have hwnK : w ∉ K := (Finset.mem_sdiff.mp hw).2
    have hwg : w ≠ g.id := fun h => hv_all.1 (h ▸ Finset.mem_union_left _ hwp)
    rcases hwused with ⟨e', he', hwe'⟩ | hread | hout
    · rcases List.mem_map.mp he' with ⟨e, he, rfl⟩
      exact hweq e he (Finset.mem_sdiff.mp hwe').1
    · have hread' : w ∈ acycReadSet (simplifyAcyc env1 rest).1 := by
        change w ∈ acycReadSet (simplifyAcyc (constSetEnv K c) S.acyc).1 at hread
        rwa [hsimp_eq] at hread
      have h12 := simplifyAcyc_readSet_subset_of_env
        (avail := insert g.id (S.params ∪ S.auxs)) (gs := rest) (env := env1)
        (P := fun u => u ≠ w) hv_rest
        (fun x hx u neg hxu => by
          by_cases hxg : x = g.id
          · subst hxg; simp [env1] at hxu
          · by_cases hxK : x ∈ K
            · simp [env1, Function.update_of_ne hxg, constSetEnv, hxK] at hxu
            · simp only [env1, Function.update_of_ne hxg, constSetEnv, hxK, ite_false] at hxu
              injection hxu with hu _; subst hu; intro heq; exact hwrest (heq ▸ hx))
        (fun g' hg' u neg hgu => by
          have hne_g : g'.id ≠ g.id := acycValid_not_mem_rest_id hv_rest (Finset.mem_insert_self g.id _) g' hg'
          have hni_K : g'.id ∉ K := fun hm =>
            acycValid_not_mem_rest_id hv_rest (Finset.mem_insert_of_mem (Finset.mem_union_left _ (hK hm))) g' hg' rfl
          simp only [env1, Function.update_of_ne hne_g, constSetEnv, hni_K, ite_false] at hgu
          injection hgu with hu _; subst hu
          exact acycValid_not_mem_rest_id hv_rest (Finset.mem_insert_of_mem (Finset.mem_union_left _ hwp)) g' hg')
      exact h12.1 w hread' (Finset.mem_insert_of_mem (Finset.mem_union_left _ hwp)) rfl
    · change (mapOutByEnv (simplifyAcyc (constSetEnv K c) S.acyc).2 S.outWire S.outNeg).1 = .wire w at hout
      rw [hsimp_eq] at hout
      dsimp only [mapOutByEnv] at hout
      cases hres : resolveAWire (simplifyAcyc env1 rest).2 S.outWire with
      | const b => simp [hres] at hout
      | lit y neg =>
          simp only [hres] at hout; injection hout with hy; subst y
          cases how : S.outWire with
          | const b => simp [how, resolveAWire] at hres
          | wire x =>
              simp only [how, resolveAWire] at hres
              by_cases hxr : x ∈ acycReadSet rest ∪ (rest.map AcycGate.id).toFinset
              · have h12 := simplifyAcyc_readSet_subset_of_env
                  (avail := insert g.id (S.params ∪ S.auxs)) (gs := rest) (env := env1)
                  (P := fun u => u ≠ w) hv_rest
                  (fun z hz u neg' hzu => by
                    by_cases hzg : z = g.id
                    · subst hzg; simp [env1] at hzu
                    · by_cases hzK : z ∈ K
                      · simp [env1, Function.update_of_ne hzg, constSetEnv, hzK] at hzu
                      · simp only [env1, Function.update_of_ne hzg, constSetEnv, hzK, ite_false] at hzu
                        injection hzu with hu _; subst hu; intro heq; exact hwrest (heq ▸ hz))
                  (fun g' hg' u neg' hgu => by
                    have hne_g : g'.id ≠ g.id := acycValid_not_mem_rest_id hv_rest (Finset.mem_insert_self g.id _) g' hg'
                    have hni_K : g'.id ∉ K := fun hm =>
                      acycValid_not_mem_rest_id hv_rest (Finset.mem_insert_of_mem (Finset.mem_union_left _ (hK hm))) g' hg' rfl
                    simp only [env1, Function.update_of_ne hne_g, constSetEnv, hni_K, ite_false] at hgu
                    injection hgu with hu _; subst hu
                    exact acycValid_not_mem_rest_id hv_rest (Finset.mem_insert_of_mem (Finset.mem_union_left _ hwp)) g' hg')
                exact h12.2 x hxr w neg hres (Finset.mem_insert_of_mem (Finset.mem_union_left _ hwp)) rfl
              · have hnot_g : ∀ g' ∈ rest, g'.id ≠ x := fun g' hg' heq =>
                  hxr (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨g', hg', heq⟩)))
                rw [simplifyAcyc_env_unchanged _ rest hnot_g] at hres
                by_cases hxg : x = g.id
                · exact hout_ne (hxg ▸ how)
                · by_cases hxK : x ∈ K
                  · simp [env1, Function.update_of_ne hxg, constSetEnv, hxK] at hres
                  · simp only [env1, Function.update_of_ne hxg, constSetEnv, hxK, ite_false] at hres
                    injection hres with hx' _; exact hwout (hx' ▸ how)

/-- Symmetric pair lookup: for any `u ∈ pairedSet ps`, find its index `idx`, partner `r`,
and polarities `(a, b)` together with `PairsValid` after erasing `u` (or `r`, or both)! -/
theorem findPairPartner {params : Finset ℕ} {ps : List PairEntry} (hpv : PairsValid params ps)
    {u : ℕ} (hu : u ∈ pairedSet ps) :
    ∃ (idx : Fin ps.length) (r : ℕ) (a b : ZMod 2),
      u ∈ params ∧ r ∈ params ∧ u ≠ r ∧
      u ∉ pairedSet (ps.eraseIdx idx.val) ∧
      r ∉ pairedSet (ps.eraseIdx idx.val) ∧
      PairsValid (params.erase u) (ps.eraseIdx idx.val) ∧
      PairsValid (params.erase r) (ps.eraseIdx idx.val) ∧
      PairsValid (params \ {u, r}) (ps.eraseIdx idx.val) ∧
      ((ps[idx].p = u ∧ ps[idx].r = r ∧ ps[idx].a = a ∧ ps[idx].b = b) ∨
       (ps[idx].p = r ∧ ps[idx].r = u ∧ ps[idx].a = b ∧ ps[idx].b = a)) := by
  induction ps with
  | nil => simp [pairedSet] at hu
  | cons hd tl ih =>
      rcases hpv with ⟨hp1, hr1, hne1, hpni, hrni, htl⟩
      simp only [pairedSet, Finset.mem_insert] at hu
      rcases hu with rfl | rfl | hu_tl
      · refine ⟨⟨0, Nat.succ_pos _⟩, hd.r, hd.a, hd.b, hp1, hr1, hne1, hpni, hrni,
          pairsValid_erase htl hpni, pairsValid_erase htl hrni, ?_, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
        have hsub : params \ {hd.p, hd.r} = (params.erase hd.p).erase hd.r := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]; tauto
        rw [hsub]
        exact pairsValid_erase (pairsValid_erase htl hpni) hrni
      · refine ⟨⟨0, Nat.succ_pos _⟩, hd.p, hd.b, hd.a, hr1, hp1, hne1.symm, hrni, hpni,
          pairsValid_erase htl hrni, pairsValid_erase htl hpni, ?_, Or.inr ⟨rfl, rfl, rfl, rfl⟩⟩
        have hsub : params \ {hd.r, hd.p} = (params.erase hd.r).erase hd.p := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]; tauto
        rw [hsub]
        exact pairsValid_erase (pairsValid_erase htl hrni) hpni
      · obtain ⟨idx', r, a, b, hup, hrp, hne, huni, hrni', hpu, hpr, hpur, hcase⟩ := ih htl hu_tl
        have hsub_ps : pairedSet (tl.eraseIdx idx'.val) ⊆ pairedSet tl :=
          pairedSet_eraseIdx_subset tl idx'.val
        have hr_in_tl : r ∈ pairedSet tl := by
          rcases hcase with ⟨_, hr_eq, _, _⟩ | ⟨hp_eq, _, _, _⟩
          · exact hr_eq ▸ mem_pairedSet_r_of_mem (List.getElem_mem idx'.isLt)
          · exact hp_eq ▸ mem_pairedSet_of_mem (List.getElem_mem idx'.isLt)
        have hu_ne_hdp : u ≠ hd.p := fun h => hpni (h ▸ hu_tl)
        have hu_ne_hdr : u ≠ hd.r := fun h => hrni (h ▸ hu_tl)
        have hr_ne_hdp : r ≠ hd.p := fun h => hpni (h ▸ hr_in_tl)
        have hr_ne_hdr : r ≠ hd.r := fun h => hrni (h ▸ hr_in_tl)
        refine ⟨idx'.succ, r, a, b, hup, hrp, hne, ?_, ?_, ?_, ?_, ?_, hcase⟩
        · simp only [Fin.val_succ, List.eraseIdx_cons_succ, pairedSet, Finset.mem_insert, not_or]
          exact ⟨hu_ne_hdp, hu_ne_hdr, huni⟩
        · simp only [Fin.val_succ, List.eraseIdx_cons_succ, pairedSet, Finset.mem_insert, not_or]
          exact ⟨hr_ne_hdp, hr_ne_hdr, hrni'⟩
        · simp only [Fin.val_succ, List.eraseIdx_cons_succ, PairsValid]
          exact ⟨Finset.mem_erase.mpr ⟨hu_ne_hdp.symm, hp1⟩,
            Finset.mem_erase.mpr ⟨hu_ne_hdr.symm, hr1⟩,
            hne1, fun m => hpni (hsub_ps m), fun m => hrni (hsub_ps m), hpu⟩
        · simp only [Fin.val_succ, List.eraseIdx_cons_succ, PairsValid]
          exact ⟨Finset.mem_erase.mpr ⟨hr_ne_hdp.symm, hp1⟩,
            Finset.mem_erase.mpr ⟨hr_ne_hdr.symm, hr1⟩,
            hne1, fun m => hpni (hsub_ps m), fun m => hrni (hsub_ps m), hpr⟩
        · simp only [Fin.val_succ, List.eraseIdx_cons_succ, PairsValid]
          refine ⟨Finset.mem_sdiff.mpr ⟨hp1, by simp [hu_ne_hdp.symm, hr_ne_hdp.symm]⟩,
            Finset.mem_sdiff.mpr ⟨hr1, by simp [hu_ne_hdr.symm, hr_ne_hdr.symm]⟩,
            hne1, fun m => hpni (hsub_ps m), fun m => hrni (hsub_ps m), hpur⟩

/-- Pair-elimination embedding: fixing `u := a` satisfies pair `idx` while leaving all other pairs
in `ps.eraseIdx idx.val` untouched! -/
theorem inPairZeroSet_eraseIdx_const {params : Finset ℕ} {ps : List PairEntry}
    (_hpv : PairsValid params ps) (idx : Fin ps.length) {u r : ℕ} {a b : ZMod 2}
    (hcase : (ps[idx].p = u ∧ ps[idx].r = r ∧ ps[idx].a = a ∧ ps[idx].b = b) ∨
             (ps[idx].p = r ∧ ps[idx].r = u ∧ ps[idx].a = b ∧ ps[idx].b = a))
    (hu_ni : u ∉ pairedSet (ps.eraseIdx idx.val))
    (u' : ℕ → ZMod 2) (hu' : inPairZeroSet (ps.eraseIdx idx.val) u') :
    inPairZeroSet ps (Function.update u' u a) := by
  intro q hq
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
  let jf : Fin ps.length := ⟨j, hj⟩
  by_cases hji : jf = idx
  · subst hji
    change (Function.update u' u a (ps[jf]).p + (ps[jf]).a) *
      (Function.update u' u a (ps[jf]).r + (ps[jf]).b) = 0
    rcases hcase with ⟨hp, _, ha, _⟩ | ⟨_, hr, _, hb⟩
    · rw [hp, ha, Function.update_self, z2_add_self, zero_mul]
    · rw [hr, hb, Function.update_self, z2_add_self, mul_zero]
  · have hmem : ps[jf] ∈ ps.eraseIdx idx.val := (mem_eraseIdx_iff_exists_ne idx).mpr ⟨jf, hji, rfl⟩
    have hnp : (ps[jf]).p ≠ u := fun h => hu_ni (h ▸ mem_pairedSet_of_mem hmem)
    have hnr : (ps[jf]).r ≠ u := fun h => hu_ni (h ▸ mem_pairedSet_r_of_mem hmem)
    change (Function.update u' u a (ps[jf]).p + (ps[jf]).a) *
      (Function.update u' u a (ps[jf]).r + (ps[jf]).b) = 0
    rw [Function.update_of_ne hnp, Function.update_of_ne hnr]
    exact hu' (ps[jf]) hmem

/-- **All-16 `B2Op` Pair-Collapse Lemma (Case 2, `H ∈ acyc`):**
For ANY 2-input Boolean gate `op` and ANY polarity bits `a, b : Bool`, at least one of:
1. fixing `x := a`,
2. fixing `y := b`, or
3. setting `x := y ^^ (a ^^ b ^^ true)` (`PFXor`)
collapses `op x y` to a CONSTANT independent of the remaining variable! -/
theorem b2Op_pair_collapse (op : B2Op) (a b : Bool) :
    (∀ y, op a y = op a false) ∨
    (∀ x, op x b = op false b) ∨
    (∀ y, op (xor y (xor a (xor b true))) y = op (xor a (xor b true)) false) := by
  have h1 : ∀ (f00 f01 f10 f11 a b : Bool),
      (∀ y, (match a, y with | false, false => f00 | false, true => f01 | true, false => f10 | true, true => f11) =
            (match a, false with | false, false => f00 | false, true => f01 | true, false => f10 | true, true => f11)) ∨
      (∀ x, (match x, b with | false, false => f00 | false, true => f01 | true, false => f10 | true, true => f11) =
            (match false, b with | false, false => f00 | false, true => f01 | true, false => f10 | true, true => f11)) ∨
      (∀ y, (match xor y (xor a (xor b true)), y with | false, false => f00 | false, true => f01 | true, false => f10 | true, true => f11) =
            (match xor a (xor b true), false with | false, false => f00 | false, true => f01 | true, false => f10 | true, true => f11)) := by
    decide
  have hspec := h1 (op false false) (op false true) (op true false) (op true true) a b
  have hm : ∀ x y, (match x, y with
      | false, false => op false false | false, true => op false true
      | true, false => op true false | true, true => op true true) = op x y := by
    intro x y; cases x <;> cases y <;> rfl
  rcases hspec with h | h | h
  · exact Or.inl fun y => by simpa only [hm] using h y
  · exact Or.inr (Or.inl fun x => by simpa only [hm] using h x)
  · exact Or.inr (Or.inr fun y => by simpa only [hm] using h y)

/-- **Clean Case-2 `H ∈ acyc` Elimination Lemma:**
When `H ∈ gs` has BOTH inputs in `avail`, `simplifyOneGate env H = .elim (.const c_H)`,
no other gate in `gs` reads `r ∈ avail`, and no wire `w ≠ r` in `acycReadSet gs` maps to `.lit r _`:
then `simplifyAcyc env gs` deletes `≥ 1` gate, `r ∉ acycReadSet (simplifyAcyc env gs).1`, and
no wire `w ≠ r` in `acycReadSet gs ∪ ids(gs)` maps to `.lit r _` in the final env! -/
theorem simplifyAcyc_elim_const_gate_clean {avail : Finset ℕ} {gs : List AcycGate}
    (hv : AcycValid avail gs) (env : ℕ → SymVal) (H : AcycGate) (hH : H ∈ gs)
    (hH_l : ∀ x, H.left = .wire x → x ∈ avail) (hH_r : ∀ x, H.right = .wire x → x ∈ avail)
    (r : ℕ) (hr_av : r ∈ avail)
    (hbefore_id : ∀ g ∈ gs, env g.id = .lit g.id false)
    (hother_no_r : ∀ g ∈ gs, g ≠ H → r ∉ awireSet g.left ∧ r ∉ awireSet g.right)
    (hother_no_r_env : ∀ w ∈ acycReadSet gs, w ≠ r → ∀ neg, env w ≠ .lit r neg)
    (hH_const : ∃ c_H, simplifyOneGate env H = .elim (.const c_H)) :
    (simplifyAcyc env gs).1.length + 1 ≤ gs.length ∧
    r ∉ acycReadSet (simplifyAcyc env gs).1 ∧
    (∀ w ∈ acycReadSet gs ∪ (gs.map AcycGate.id).toFinset, w ≠ r → ∀ neg, (simplifyAcyc env gs).2 w ≠ .lit r neg) := by
  induction gs generalizing avail env with
  | nil => cases hH
  | cons g rest ih =>
      rcases hv with ⟨hg_ni, hgl, hgr, hrest⟩
      have hgid_not_rest : ∀ g' ∈ rest, g'.id ≠ g.id :=
        fun g' hg' => acycValid_not_mem_rest_id hrest (Finset.mem_insert_self g.id avail) g' hg'
      rcases List.mem_cons.mp hH with hHg | hH_rest
      · subst H
        rcases hH_const with ⟨c_H, hstep⟩
        simp only [simplifyAcyc, hstep]
        let env' := Function.update env g.id (.const c_H)
        have hlen_le : (simplifyAcyc env' rest).1.length ≤ rest.length :=
          simplifyAcyc_length_le env' rest
        have hr_not_rest : r ∉ acycReadSet rest := by
          intro hmem
          obtain ⟨g', hg', hlr⟩ := mem_acycReadSet_iff_exists.mp hmem
          have hne_g' : g' ≠ g := fun heq => hgid_not_rest g' hg' (congrArg AcycGate.id heq)
          have hno := hother_no_r g' (List.mem_cons_of_mem g hg') hne_g'
          rcases hlr with hl | hr
          · exact hno.1 hl
          · exact hno.2 hr
        have h12 := simplifyAcyc_readSet_subset_of_env
          (avail := insert g.id avail) (gs := rest) (env := env')
          (P := fun u => u ≠ r) hrest
          (fun x hx u neg hxu => by
            by_cases hxg : x = g.id
            · subst hxg; simp [env'] at hxu
            · simp only [env', Function.update_of_ne hxg] at hxu
              intro hur; subst u
              have hxr : x ≠ r := fun h => hr_not_rest (h ▸ hx)
              exact hother_no_r_env x (by simp [acycReadSet, hx]) hxr neg hxu)
          (fun g' hg' u neg hgu => by
            simp only [env', Function.update_of_ne (hgid_not_rest g' hg'),
              hbefore_id g' (List.mem_cons_of_mem g hg')] at hgu
            injection hgu with hu _; subst hu
            exact acycValid_not_mem_rest_id hrest (Finset.mem_insert_of_mem hr_av) g' hg')
        refine ⟨by change (simplifyAcyc env' rest).1.length + 1 ≤ (g :: rest).length; simp only [List.length_cons]; omega,
          fun hmem => h12.1 r hmem (Finset.mem_insert_of_mem hr_av) rfl, ?_⟩
        intro w hw hwr neg hres
        by_cases hwg : w = g.id
        · subst hwg
          rw [simplifyAcyc_env_unchanged _ rest hgid_not_rest] at hres
          simp at hres
        · by_cases hw_rest : w ∈ acycReadSet rest ∪ (rest.map AcycGate.id).toFinset
          · exact h12.2 w hw_rest r neg hres (Finset.mem_insert_of_mem hr_av) rfl
          · have hnot_in_rest : ∀ g' ∈ rest, g'.id ≠ w := fun g' hg' heq =>
              hw_rest (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨g', hg', heq⟩)))
            rw [simplifyAcyc_env_unchanged _ rest hnot_in_rest, Function.update_of_ne hwg] at hres
            simp only [acycReadSet, List.map_cons, List.toFinset_cons, Finset.mem_union,
              Finset.mem_insert] at hw
            rcases hw with ((hwl | hwr') | hwrest) | (rfl | hwids)
            · exact hother_no_r_env w (by simp [acycReadSet, hwl]) hwr neg hres
            · exact hother_no_r_env w (by simp [acycReadSet, hwr']) hwr neg hres
            · exact absurd (Finset.mem_union_left _ hwrest) hw_rest
            · exact absurd rfl hwg
            · exact absurd (Finset.mem_union_right _ hwids) hw_rest
      · have hg_ne_H : g ≠ H := fun heq => hgid_not_rest H hH_rest (congrArg AcycGate.id heq).symm
        have hno_r_g := hother_no_r g List.mem_cons_self hg_ne_H
        have hread_not_r : ∀ aw, (aw = g.left ∨ aw = g.right) → ∀ neg, resolveAWire env aw ≠ .lit r neg := by
          intro aw haw neg hres
          cases haw' : aw with
          | const _ => simp [haw', resolveAWire] at hres
          | wire x =>
              simp only [haw', resolveAWire] at hres
              have hxr : x ≠ r := by
                rcases haw with rfl | rfl
                · intro h; exact hno_r_g.1 (by simp [haw', awireSet, h])
                · intro h; exact hno_r_g.2 (by simp [haw', awireSet, h])
              have hxmem : x ∈ acycReadSet (g :: rest) := by
                rcases haw with rfl | rfl
                · simp [acycReadSet, haw', awireSet]
                · simp [acycReadSet, haw', awireSet]
              exact hother_no_r_env x hxmem hxr neg hres
        have hH_unchanged : ∀ sv, simplifyOneGate (Function.update env g.id sv) H = simplifyOneGate env H := by
          intro sv
          have hrl : resolveAWire (Function.update env g.id sv) H.left = resolveAWire env H.left := by
            cases hl : H.left with
            | const _ => rfl
            | wire x =>
                have hne : x ≠ g.id := fun h => hg_ni (h ▸ hH_l x hl)
                simp [resolveAWire, Function.update_of_ne hne]
          have hrr : resolveAWire (Function.update env g.id sv) H.right = resolveAWire env H.right := by
            cases hr : H.right with
            | const _ => rfl
            | wire x =>
                have hne : x ≠ g.id := fun h => hg_ni (h ▸ hH_r x hr)
                simp [resolveAWire, Function.update_of_ne hne]
          simp only [simplifyOneGate, hrl, hrr]
        have hbefore_rest : ∀ sv, ∀ g' ∈ rest, Function.update env g.id sv g'.id = .lit g'.id false := by
          intro sv g' hg'
          rw [Function.update_of_ne (hgid_not_rest g' hg')]
          exact hbefore_id g' (List.mem_cons_of_mem g hg')
        have hother_rest : ∀ g' ∈ rest, g' ≠ H → r ∉ awireSet g'.left ∧ r ∉ awireSet g'.right :=
          fun g' hg' => hother_no_r g' (List.mem_cons_of_mem g hg')
        simp only [simplifyAcyc]
        cases hstep : simplifyOneGate env g with
        | elim sv =>
            have hsv_not_r : ∀ neg, sv ≠ .lit r neg := by
              intro neg hsv
              unfold simplifyOneGate at hstep
              cases hl : resolveAWire env g.left with
              | const a =>
                  cases hr : resolveAWire env g.right with
                  | const b => simp [hl, hr] at hstep; rw [← hstep] at hsv; cases hsv
                  | lit x nx =>
                      simp [hl, hr] at hstep; subst hstep
                      have hxr := symUnary_lit_eq hsv; rw [← hxr] at hr; exact hread_not_r g.right (Or.inr rfl) nx hr
              | lit x₁ nx₁ =>
                  cases hr : resolveAWire env g.right with
                  | const b =>
                      simp [hl, hr] at hstep; subst hstep
                      have hxr := symUnary_lit_eq hsv; rw [← hxr] at hl; exact hread_not_r g.left (Or.inl rfl) nx₁ hl
                  | lit x₂ nx₂ =>
                      simp only [hl, hr] at hstep
                      split_ifs at hstep with hxx hessen hdep
                      · injection hstep with hstep; subst hstep
                        have hxr := symUnary_lit_eq hsv; rw [← hxr] at hl; exact hread_not_r g.left (Or.inl rfl) nx₁ hl
                      · injection hstep with hstep; subst hstep
                        have hxr := symUnary_lit_eq hsv; rw [← hxr] at hl; exact hread_not_r g.left (Or.inl rfl) nx₁ hl
                      · injection hstep with hstep; subst hstep
                        have hxr := symUnary_lit_eq hsv; rw [← hxr] at hr; exact hread_not_r g.right (Or.inr rfl) nx₂ hr
            have hih := ih hrest (Function.update env g.id sv) hH_rest
              (fun x hx => Finset.mem_insert_of_mem (hH_l x hx))
              (fun x hx => Finset.mem_insert_of_mem (hH_r x hx))
              (Finset.mem_insert_of_mem hr_av) (hbefore_rest sv) hother_rest
              (fun w hw hwr neg hwu => by
                by_cases hwg : w = g.id
                · subst hwg; simp only [Function.update_self] at hwu; exact hsv_not_r neg hwu
                · rw [Function.update_of_ne hwg] at hwu
                  exact hother_no_r_env w (by simp [acycReadSet, hw]) hwr neg hwu)
              (by rcases hH_const with ⟨c_H, hc⟩; exact ⟨c_H, by rw [hH_unchanged, hc]⟩)
            refine ⟨by simp only [List.length_cons]; omega, hih.2.1, ?_⟩
            intro w hw hwr neg hres
            by_cases hwg : w = g.id
            · subst hwg
              rw [simplifyAcyc_env_unchanged _ rest hgid_not_rest, Function.update_self] at hres
              exact hsv_not_r neg hres
            · by_cases hw_rest : w ∈ acycReadSet rest ∪ (rest.map AcycGate.id).toFinset
              · exact hih.2.2 w hw_rest hwr neg hres
              · have hnot_in_rest : ∀ g' ∈ rest, g'.id ≠ w := fun g' hg' heq =>
                  hw_rest (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨g', hg', heq⟩)))
                rw [simplifyAcyc_env_unchanged _ rest hnot_in_rest, Function.update_of_ne hwg] at hres
                simp only [acycReadSet, List.map_cons, List.toFinset_cons, Finset.mem_union,
                  Finset.mem_insert] at hw
                rcases hw with ((hwl | hwr') | hwrest) | (rfl | hwids)
                · exact hother_no_r_env w (by simp [acycReadSet, hwl]) hwr neg hres
                · exact hother_no_r_env w (by simp [acycReadSet, hwr']) hwr neg hres
                · exact absurd (Finset.mem_union_left _ hwrest) hw_rest
                · exact absurd rfl hwg
                · exact absurd (Finset.mem_union_right _ hwids) hw_rest
        | keep g' =>
            obtain ⟨hid, w₁, w₂, neg₁, neg₂, hrl, hrr, _, hgl', hgr', _, _⟩ :=
              simplifyOneGate_keep_spec env g g' hstep
            have hw1_ne : w₁ ≠ r := fun h => hread_not_r g.left (Or.inl rfl) neg₁ (h ▸ hrl)
            have hw2_ne : w₂ ≠ r := fun h => hread_not_r g.right (Or.inr rfl) neg₂ (h ▸ hrr)
            have hgid_ne_r : g.id ≠ r := fun h => hg_ni (h ▸ hr_av)
            have hih := ih hrest (Function.update env g.id (.lit g.id false)) hH_rest
              (fun x hx => Finset.mem_insert_of_mem (hH_l x hx))
              (fun x hx => Finset.mem_insert_of_mem (hH_r x hx))
              (Finset.mem_insert_of_mem hr_av) (hbefore_rest (.lit g.id false)) hother_rest
              (fun w hw hwr neg hwu => by
                by_cases hwg : w = g.id
                · subst hwg; simp only [Function.update_self] at hwu
                  injection hwu with h1 _; exact hgid_ne_r h1
                · rw [Function.update_of_ne hwg] at hwu
                  exact hother_no_r_env w (by simp [acycReadSet, hw]) hwr neg hwu)
              (by rcases hH_const with ⟨c_H, hc⟩; exact ⟨c_H, by rw [hH_unchanged, hc]⟩)
            refine ⟨by simp only [List.length_cons]; omega, ?_, ?_⟩
            · simp only [acycReadSet, hgl', hgr', awireSet, Finset.mem_union, Finset.mem_singleton]
              rintro ((h1 | h2) | h3)
              · exact hw1_ne h1.symm
              · exact hw2_ne h2.symm
              · exact hih.2.1 h3
            · intro w hw hwr neg hres
              by_cases hwg : w = g.id
              · subst hwg
                rw [simplifyAcyc_env_unchanged _ rest hgid_not_rest, Function.update_self] at hres
                injection hres with h1 _; exact hgid_ne_r h1
              · by_cases hw_rest : w ∈ acycReadSet rest ∪ (rest.map AcycGate.id).toFinset
                · exact hih.2.2 w hw_rest hwr neg hres
                · have hnot_in_rest : ∀ g'' ∈ rest, g''.id ≠ w := fun g'' hg'' heq =>
                    hw_rest (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨g'', hg'', heq⟩)))
                  rw [simplifyAcyc_env_unchanged _ rest hnot_in_rest, Function.update_of_ne hwg] at hres
                  simp only [acycReadSet, List.map_cons, List.toFinset_cons, Finset.mem_union,
                    Finset.mem_insert] at hw
                  rcases hw with ((hwl | hwr') | hwrest) | (rfl | hwids)
                  · exact hother_no_r_env w (by simp [acycReadSet, hwl]) hwr neg hres
                  · exact hother_no_r_env w (by simp [acycReadSet, hwr']) hwr neg hres
                  · exact absurd (Finset.mem_union_left _ hwrest) hw_rest
                  · exact absurd rfl hwg
                  · exact absurd (Finset.mem_union_right _ hwids) hw_rest

/-- If `¬ AcycNoDead outId gs` with `AcycValid avail gs`, there exists a dead non-output gate `g ∈ gs`
with `g.id ∉ acycReadSet gs` and `outId ≠ some g.id`! -/
theorem exists_dead_of_not_acycNoDead {avail : Finset ℕ} {outId : Option ℕ} {gs : List AcycGate}
    (hv : AcycValid avail gs) (hnd : ¬ AcycNoDead outId gs) :
    ∃ g ∈ gs, g.id ∉ acycReadSet gs ∧ outId ≠ some g.id := by
  induction gs generalizing avail with
  | nil => exact absurd trivial hnd
  | cons g rest ih =>
      rcases hv with ⟨hg_ni, hgl, hgr, hrest⟩
      by_cases hlive : outId = some g.id ∨ g.id ∈ acycReadSet rest
      · have hnd_rest : ¬ AcycNoDead outId rest := fun h => hnd ⟨hlive, h⟩
        obtain ⟨g', hg', hdead', hout'⟩ := ih hrest hnd_rest
        have hnot_g_lr : g'.id ∉ awireSet g.left ∪ awireSet g.right := by
          intro hm
          have hmem_av : g'.id ∈ avail := by
            simp only [Finset.mem_union] at hm
            rcases hm with hl | hr
            · cases hh : g.left with
              | const _ => simp [hh, awireSet] at hl
              | wire x => simp [hh, awireSet] at hl; exact hl ▸ hgl x hh
            · cases hh : g.right with
              | const _ => simp [hh, awireSet] at hr
              | wire x => simp [hh, awireSet] at hr; exact hr ▸ hgr x hh
          exact acycValid_not_mem_rest_id hrest (Finset.mem_insert_of_mem hmem_av) g' hg' rfl
        refine ⟨g', List.mem_cons_of_mem g hg', ?_, hout'⟩
        simp only [acycReadSet, Finset.mem_union, not_or]
        exact ⟨not_or.mp (by simpa [Finset.mem_union] using hnot_g_lr), hdead'⟩
      · push Not at hlive
        have hnot_l : g.id ∉ awireSet g.left := by
          cases hh : g.left with
          | const _ => simp [awireSet]
          | wire x => simp [awireSet]; intro h; exact hg_ni (h ▸ hgl x hh)
        have hnot_r : g.id ∉ awireSet g.right := by
          cases hh : g.right with
          | const _ => simp [awireSet]
          | wire x => simp [awireSet]; intro h; exact hg_ni (h ▸ hgr x hh)
        refine ⟨g, List.mem_cons_self, ?_, hlive.1⟩
        simp only [acycReadSet, Finset.mem_union, not_or]
        exact ⟨⟨hnot_l, hnot_r⟩, hlive.2⟩

/-- A `FairState` is **normalized** when:
1. No dead non-output gates in `acyc` (`AcycNoDead (outIdOf S) S.acyc`);
2. Every affine equation in `eqs` has exact weight `3`;
3. If `acyc = g :: rest`, then the head gate `g` is an `AND`-type gate on two distinct wire inputs! -/
def IsNormalized {n : ℕ} (S : FairState n) : Prop :=
  AcycNoDead (outIdOf S) S.acyc ∧
  (∀ e ∈ S.eqs, e.vars.card = 3) ∧
  (∀ g rest, S.acyc = g :: rest →
    ∃ w₁ w₂, g.left = .wire w₁ ∧ g.right = .wire w₂ ∧ w₁ ≠ w₂ ∧ isAndTypeB2Op g.op = true)

/-- **Normalization Step Lemma:** Whenever `¬ S.IsNormalized`, there exists a strictly smaller state `S'`
in lex measure `(params.card + size, acyc.length)` with identical `pairs` and `activeDim`, and
non-increasing `potDK` AND `pot4n8d`! -/
theorem exists_normalize_step {n : ℕ} {f : (Fin n → Bool) → Bool}
    (S : FairState n) (hcomp : S.Computes f) (hnn : ¬ S.IsNormalized) :
    ∃ S' : FairState n,
      S'.Computes f ∧ S'.pairs = S.pairs ∧ S'.activeDim = S.activeDim ∧
      S'.potDK ≤ S.potDK ∧ S'.pot4n8d ≤ S.pot4n8d ∧
      (S'.params.card + S'.size < S.params.card + S.size ∨
        (S'.params.card + S'.size = S.params.card + S.size ∧ S'.acyc.length < S.acyc.length)) := by
  by_cases hnd : AcycNoDead (outIdOf S) S.acyc
  · by_cases hwt3 : ∀ e ∈ S.eqs, e.vars.card = 3
    · -- Head gate g of S.acyc must be degenerate or linear!
      have hhead_bad : ¬ (∀ g rest, S.acyc = g :: rest →
          ∃ w₁ w₂, g.left = .wire w₁ ∧ g.right = .wire w₂ ∧ w₁ ≠ w₂ ∧ isAndTypeB2Op g.op = true) :=
        fun h => hnn ⟨hnd, hwt3, h⟩
      push Not at hhead_bad
      rcases hhead_bad with ⟨g, rest, hacyc, hbad⟩
      cases hstep : simplifyOneGate idEnv g with
      | elim sv =>
          -- Syntactic D1 on head gate g!
          have hv_all : AcycValid (S.params ∪ S.auxs) (g :: rest) := hacyc ▸ S.hAcyc
          have hsv : ∀ u neg, sv = .lit u neg → u ∈ S.params ∪ S.auxs := by
            intro u neg hsu
            exact simplifyOneGate_elim_mapsTo (avail := S.params ∪ S.auxs) (src := S.params ∪ S.auxs)
              (env := idEnv) (g := g) (sv := sv) hv_all.2.1 hv_all.2.2.1
              (fun w hw x nx hwx => by simp only [idEnv] at hwx; injection hwx with h1 _; exact h1 ▸ hw)
              hstep u neg hsu
          have hsv_used : ∀ u neg, sv = .lit u neg → u ∈ S.params → S.wireUsed u := by
            intro u neg hsu _
            unfold simplifyOneGate at hstep
            cases hl : resolveAWire idEnv g.left with
            | const a =>
                cases hr : resolveAWire idEnv g.right with
                | const b => simp [hl, hr] at hstep; rw [← hstep] at hsu; cases hsu
                | lit x nx =>
                    simp [hl, hr] at hstep; subst hstep
                    have hux := symUnary_lit_eq hsu; rw [← hux] at hr
                    cases hgr : g.right with
                    | const _ => simp [hgr, resolveAWire] at hr
                    | wire w =>
                        simp [hgr, resolveAWire, idEnv] at hr
                        exact Or.inr (Or.inl (by rw [hacyc]; simp [acycReadSet, hgr, awireSet, hr.1]))
            | lit x₁ nx₁ =>
                cases hr : resolveAWire idEnv g.right with
                | const b =>
                    simp [hl, hr] at hstep; subst hstep
                    have hux := symUnary_lit_eq hsu; rw [← hux] at hl
                    cases hgl : g.left with
                    | const _ => simp [hgl, resolveAWire] at hl
                    | wire w =>
                        simp [hgl, resolveAWire, idEnv] at hl
                        exact Or.inr (Or.inl (by rw [hacyc]; simp [acycReadSet, hgl, awireSet, hl.1]))
                | lit x₂ nx₂ =>
                    simp only [hl, hr] at hstep
                    split_ifs at hstep with hxx hessen hdep
                    · injection hstep with hstep; subst hstep
                      have hux := symUnary_lit_eq hsu; rw [← hux] at hl
                      cases hgl : g.left with
                      | const _ => simp [hgl, resolveAWire] at hl
                      | wire w =>
                          simp [hgl, resolveAWire, idEnv] at hl
                          exact Or.inr (Or.inl (by rw [hacyc]; simp [acycReadSet, hgl, awireSet, hl.1]))
                    · injection hstep with hstep; subst hstep
                      have hux := symUnary_lit_eq hsu; rw [← hux] at hl
                      cases hgl : g.left with
                      | const _ => simp [hgl, resolveAWire] at hl
                      | wire w =>
                          simp [hgl, resolveAWire, idEnv] at hl
                          exact Or.inr (Or.inl (by rw [hacyc]; simp [acycReadSet, hgl, awireSet, hl.1]))
                    · injection hstep with hstep; subst hstep
                      have hux := symUnary_lit_eq hsu; rw [← hux] at hr
                      cases hgr : g.right with
                      | const _ => simp [hgr, resolveAWire] at hr
                      | wire w =>
                          simp [hgr, resolveAWire, idEnv] at hr
                          exact Or.inr (Or.inl (by rw [hacyc]; simp [acycReadSet, hgr, awireSet, hr.1]))
          have heval_g : ∀ u, inPairZeroSet S.pairs u →
              g.op (evalAWire (fun w => z2ToBool (solAuxVal S.hDisjPA S.hEqs u w)) g.left)
                   (evalAWire (fun w => z2ToBool (solAuxVal S.hDisjPA S.hEqs u w)) g.right) =
              sv.eval (fun w => z2ToBool (solAuxVal S.hDisjPA S.hEqs u w)) := by
            intro u _
            let val0 := fun w => z2ToBool (solAuxVal S.hDisjPA S.hEqs u w)
            have h1 := simplifyOneGate_elim_eval val0 idEnv g sv hstep
            have hl0 : evalAWire val0 g.left = (resolveAWire idEnv g.left).eval val0 := by
              cases g.left <;> simp [evalAWire, resolveAWire, idEnv, SymVal.eval]
            have hr0 : evalAWire val0 g.right = (resolveAWire idEnv g.right).eval val0 := by
              cases g.right <;> simp [evalAWire, resolveAWire, idEnv, SymVal.eval]
            rw [hl0, hr0]; exact h1.symm
          let S' := S.elimHeadAcyc g rest hacyc sv hsv
          have hcomp' : S'.Computes f := S.elimHeadAcyc_computes hcomp g rest hacyc sv hsv heval_g
          have hI' : S'.I ≤ S.I := S.elimHeadAcyc_I_le g rest hacyc sv hsv hsv_used
          have hsz' : S'.size < S.size := by
            have hle := simplifyAcyc_length_le (Function.update idEnv g.id sv) rest
            change S.eqs.length + (simplifyAcyc (Function.update idEnv g.id sv) rest).1.length <
              S.eqs.length + S.acyc.length
            rw [hacyc, List.length_cons]; omega
          refine ⟨S', hcomp', rfl, rfl, ?_, ?_, Or.inl ?_⟩
          · unfold potDK; omega
          · unfold pot4n8d; change S'.size + 2 * S.pairs.length + 4 * S'.I ≤ _; omega
          · change S.params.card + S'.size < S.params.card + S.size; omega
      | keep g' =>
          -- g has two distinct wire inputs w₁ ≠ w₂ and isEssentialB2Op g.op = true;
          -- since ¬ isAndTypeB2Op g.op, it MUST be linear! Apply MoveAff!
          obtain ⟨_, w₁, w₂, neg₁, neg₂, hrl, hrr, hne, _, _, hop', hess⟩ :=
            simplifyOneGate_keep_spec idEnv g g' hstep
          have hgl : g.left = .wire w₁ ∧ neg₁ = false := by
            cases h : g.left with
            | const _ => simp [h, resolveAWire] at hrl
            | wire x =>
                simp [h, resolveAWire, idEnv] at hrl
                exact ⟨congrArg AWire.wire hrl.1, hrl.2⟩
          have hgr : g.right = .wire w₂ ∧ neg₂ = false := by
            cases h : g.right with
            | const _ => simp [h, resolveAWire] at hrr
            | wire x =>
                simp [h, resolveAWire, idEnv] at hrr
                exact ⟨congrArg AWire.wire hrr.1, hrr.2⟩
          have hess_op : isEssentialB2Op g.op = true := by
            have hfl : g'.op = g.op := by
              rw [hop']; funext a b; simp [B2Op.flipInputs, hgl.2, hgr.2]
            rwa [hfl] at hess
          have hlin : isLinearB2Op g.op = true := by
            rcases (isEssentialB2Op_iff_linear_or_andType g.op).mp hess_op with hl | ha
            · exact hl
            · exact absurd ha (hbad w₁ w₂ hgl.1 hgr.1 hne)
          obtain ⟨cop, hcop⟩ := isLinearB2Op_spec g.op hlin
          let S' := S.applyMoveAff g rest hacyc w₁ w₂ hgl.1 hgr.1 hne cop hcop
          have hspec := S.applyMoveAff_spec hcomp g rest hacyc w₁ w₂ hgl.1 hgr.1 hne cop hcop
          have hcomp' : S'.Computes f := hspec.1
          have hsz' : S'.size = S.size := hspec.2.1
          have hact' : S'.activeDim = S.activeDim := hspec.2.2.2.1
          have hpar' : S'.pairs = S.pairs := hspec.2.2.2.2.1
          have hI' : S'.I = S.I := hspec.2.2.2.2.2
          refine ⟨S', hcomp', hpar', hact', ?_, ?_, Or.inr ⟨?_, ?_⟩⟩
          · unfold potDK; omega
          · unfold pot4n8d; rw [hpar']; omega
          · change S.params.card + S'.size = S.params.card + S.size; omega
          · change rest.length < S.acyc.length; rw [hacyc, List.length_cons]; omega
    · -- Some equation has weight ≤ 2: apply D3!
      push Not at hwt3
      rcases hwt3 with ⟨e, he, hne3⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
      let ifin : Fin S.eqs.length := ⟨i, hi⟩
      have hwt2 : (S.eqs[ifin]).vars.card ≤ 2 := by
        have hle := S.hEqs.hwt (S.eqs[ifin]) (List.getElem_mem hi)
        change (S.eqs[i]).vars.card ≤ 2
        have hle' : (S.eqs[i]).vars.card ≤ 3 := hle
        omega
      obtain ⟨S', hcomp', hpar, hpairs, hact, _, _, hsz, hI, _, _, _, _, _⟩ := S.applyD3 ifin hwt2
      refine ⟨S', hcomp' f hcomp, hpairs, hact, ?_, ?_, Or.inl ?_⟩
      · unfold potDK; omega
      · unfold pot4n8d; rw [hpairs]; omega
      · rw [hpar]; omega
  · -- Dead gate in S.acyc: apply D2a!
    obtain ⟨g, hg, hdead, hout_ne⟩ := exists_dead_of_not_acycNoDead S.hAcyc hnd
    have hnotout : S.outWire ≠ .wire g.id := by
      intro h; exact hout_ne (by simp [outIdOf, h])
    let S' := S.applyD2a g.id ⟨g, hg, rfl⟩ hdead hnotout
    have hspec := S.applyD2a_spec hcomp g.id ⟨g, hg, rfl⟩ hdead hnotout
    have hcomp' : S'.Computes f := hspec.1
    have hsz' : S'.size + 1 = S.size := hspec.2.1
    have hact' : S'.activeDim = S.activeDim := hspec.2.2.1
    have hpairs' : S'.pairs = S.pairs := hspec.2.2.2.1
    have hI' : S'.I ≤ S.I := hspec.2.2.2.2
    refine ⟨S', hcomp', hpairs', hact', ?_, ?_, Or.inl ?_⟩
    · unfold potDK; omega
    · unfold pot4n8d; rw [hpairs']; omega
    · change S.params.card + S'.size < S.params.card + S.size; omega

/-- **Head-AR Promotion Helper (`promoteHeadInputs`):**
Given a normalized state `S` with `S.acyc = g :: rest` and NO paired parameter in `S.eqs`,
either collapses `g` semantically via `elimHeadAcyc` (strictly reducing `size` at `ΔactiveDim = 0, Δq = 0, ΔI ≤ 0`),
OR produces a state `S₂` (after 0, 1, or 2 `applyAR` calls) with identical `eqs, acyc, pairs, outWire, size, activeDim`,
`S₂.I ≤ S.I`, and BOTH inputs `w₁ ≠ w₂` of `g` lying in `S₂.params`! -/
theorem promoteHeadInputs {n : ℕ} {f : (Fin n → Bool) → Bool}
    (S : FairState n) (hcomp : S.Computes f) (hnorm : S.IsNormalized)
    (g : AcycGate) (rest : List AcycGate) (hacyc : S.acyc = g :: rest)
    (hno_pair_eq : ∀ e ∈ S.eqs, ∀ p ∈ pairedSet S.pairs, p ∉ e.vars) :
    (∃ S' : FairState n,
      S'.Computes f ∧ S'.pairs = S.pairs ∧ S'.activeDim = S.activeDim ∧
      S'.potDK ≤ S.potDK ∧ S'.pot4n8d ≤ S.pot4n8d ∧
      S'.params.card + S'.size < S.params.card + S.size) ∨
    (∃ (S₂ : FairState n) (w₁ w₂ : ℕ),
      S₂.Computes f ∧ S₂.IsNormalized ∧ S₂.pairs = S.pairs ∧ S₂.eqs = S.eqs ∧
      S₂.acyc = S.acyc ∧ S₂.outWire = S.outWire ∧ S₂.activeDim = S.activeDim ∧
      S₂.params.card = S.params.card ∧ S₂.size = S.size ∧ S₂.I ≤ S.I ∧
      g.left = .wire w₁ ∧ g.right = .wire w₂ ∧ w₁ ≠ w₂ ∧ isAndTypeB2Op g.op = true ∧
      w₁ ∈ S₂.params ∧ w₂ ∈ S₂.params) := by
  obtain ⟨w₁, w₂, hgl, hgr, hne, hand⟩ := hnorm.2.2 g rest hacyc
  have hv_all : AcycValid (S.params ∪ S.auxs) (g :: rest) := hacyc ▸ S.hAcyc
  have hw₁_av : w₁ ∈ S.params ∪ S.auxs := hv_all.2.1 w₁ hgl
  have hw₂_av : w₂ ∈ S.params ∪ S.auxs := hv_all.2.2.1 w₂ hgr
  -- Helper: semantic collapse of g when w₁ is constant or w₂ depends only on w₁
  have hcollapse_left_const : ∀ (T : FairState n), T.Computes f → T.pairs = S.pairs →
      T.eqs = S.eqs → T.acyc = g :: rest → T.activeDim = S.activeDim →
      T.params.card = S.params.card → T.size = S.size → T.I ≤ S.I →
      (∀ u ∈ T.params, solCoeff T.hDisjPA T.hEqs w₁ u = 0) →
      ∃ S' : FairState n, S'.Computes f ∧ S'.pairs = S.pairs ∧ S'.activeDim = S.activeDim ∧
        S'.potDK ≤ S.potDK ∧ S'.pot4n8d ≤ S.pot4n8d ∧
        S'.params.card + S'.size < S.params.card + S.size := by
    intro T hTc hTp hTe hTa hTact hTpc hTsz hTI hzero1
    have hvT : AcycValid (T.params ∪ T.auxs) (g :: rest) := hTa ▸ T.hAcyc
    have hw1T : w₁ ∈ T.params ∪ T.auxs := hvT.2.1 w₁ hgl
    have hw2T : w₂ ∈ T.params ∪ T.auxs := hvT.2.2.1 w₂ hgr
    let c1 := solConst T.hDisjPA T.hEqs w₁
    let sv := symUnary (fun b => g.op (z2ToBool c1) b) w₂ false
    have hsv : ∀ u neg, sv = .lit u neg → u ∈ T.params ∪ T.auxs := by
      intro u neg hsu; rw [symUnary_lit_eq hsu]; exact hw2T
    have hsv_used : ∀ u neg, sv = .lit u neg → u ∈ T.params → T.wireUsed u := by
      intro u neg hsu _
      rw [symUnary_lit_eq hsu]
      exact Or.inr (Or.inl (by rw [hTa]; simp [acycReadSet, hgr, awireSet]))
    have hev : ∀ u, inPairZeroSet T.pairs u →
        g.op (evalAWire (fun w => z2ToBool (solAuxVal T.hDisjPA T.hEqs u w)) g.left)
             (evalAWire (fun w => z2ToBool (solAuxVal T.hDisjPA T.hEqs u w)) g.right) =
        sv.eval (fun w => z2ToBool (solAuxVal T.hDisjPA T.hEqs u w)) := by
      intro u _
      have h1 : solAuxVal T.hDisjPA T.hEqs u w₁ = c1 := by
        rw [solAuxVal_affine T.hDisjPA T.hEqs u w₁ hw1T]
        have hs : (∑ p ∈ T.params, u p * solCoeff T.hDisjPA T.hEqs w₁ p) = 0 :=
          Finset.sum_eq_zero fun p hp => by rw [hzero1 p hp, mul_zero]
        rw [hs, add_zero]
      simp only [hgl, hgr, evalAWire, h1, sv, symUnary_eval, Bool.false_xor]
    let S' := T.elimHeadAcyc g rest hTa sv hsv
    have hcomp' : S'.Computes f := T.elimHeadAcyc_computes hTc g rest hTa sv hsv hev
    have hI' : S'.I ≤ S.I := (T.elimHeadAcyc_I_le g rest hTa sv hsv hsv_used).trans hTI
    have hsz' : S'.size < S.size := by
      have hle := simplifyAcyc_length_le (Function.update idEnv g.id sv) rest
      have h1 : S'.size < T.size := by
        change T.eqs.length + (simplifyAcyc (Function.update idEnv g.id sv) rest).1.length <
          T.eqs.length + T.acyc.length
        rw [hTa, List.length_cons]; omega
      omega
    refine ⟨S', hcomp', hTp, hTact, ?_, ?_, ?_⟩
    · unfold potDK; omega
    · unfold pot4n8d; change S'.size + 2 * T.pairs.length + 4 * S'.I ≤ _; rw [hTp]; omega
    · change T.params.card + S'.size < S.params.card + S.size; omega
  -- Step 1: Promote w₁ into params (0 or 1 applyAR)
  have hstep1 : (∃ S' : FairState n, S'.Computes f ∧ S'.pairs = S.pairs ∧ S'.activeDim = S.activeDim ∧
      S'.potDK ≤ S.potDK ∧ S'.pot4n8d ≤ S.pot4n8d ∧
      S'.params.card + S'.size < S.params.card + S.size) ∨
      (∃ S₁ : FairState n, S₁.Computes f ∧ S₁.IsNormalized ∧ S₁.pairs = S.pairs ∧ S₁.eqs = S.eqs ∧
        S₁.acyc = S.acyc ∧ S₁.outWire = S.outWire ∧ S₁.activeDim = S.activeDim ∧
        S₁.params.card = S.params.card ∧ S₁.size = S.size ∧ S₁.I ≤ S.I ∧ w₁ ∈ S₁.params) := by
    rcases Finset.mem_union.mp hw₁_av with hw1p | hw1a
    · exact Or.inr ⟨S, hcomp, hnorm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, le_rfl, hw1p⟩
    · by_cases hex1 : ∃ u₁ ∈ S.params, solCoeff S.hDisjPA S.hEqs w₁ u₁ = 1
      · rcases hex1 with ⟨u₁, hu1p, hcoeff1⟩
        have hu1_np : u₁ ∉ pairedSet S.pairs := by
          intro hmem
          obtain ⟨e, he, hu1e⟩ := exists_eq_of_solCoeff_eq_one S.hDisjPA S.hEqs hu1p hw1a hcoeff1
          exact hno_pair_eq e he u₁ hmem hu1e
        let S₁ := S.applyAR u₁ w₁ hu1p hu1_np hw1a hcoeff1
        obtain ⟨h1c, h1sz, h1p, h1e, h1a, h1o, h1pc, h1act, h1I⟩ :=
          S.applyAR_spec hcomp u₁ w₁ hu1p hu1_np hw1a hcoeff1
        have h1norm : S₁.IsNormalized := by
          refine ⟨?_, ?_, ?_⟩
          · change AcycNoDead (outIdOf S) S.acyc; exact hnorm.1
          · exact hnorm.2.1
          · exact hnorm.2.2
        exact Or.inr ⟨S₁, h1c, h1norm, h1p, h1e, h1a, h1o, h1act, h1pc, h1sz, h1I,
          Finset.mem_insert_self _ _⟩
      · push Not at hex1
        exact Or.inl (hcollapse_left_const S hcomp rfl rfl hacyc rfl rfl rfl le_rfl
          (fun u hu => z2_eq_zero_of_ne_one (hex1 u hu)))
  rcases hstep1 with hshort | ⟨S₁, h1c, h1norm, h1p, h1e, h1a, h1o, h1act, h1pc, h1sz, h1I, hw1_p1⟩
  · exact Or.inl hshort
  -- Step 2: Promote w₂ into S₁.params using u₂ ∈ S₁.params \ {w₁} (0 or 1 applyAR)
  have h1acyc : S₁.acyc = g :: rest := h1a.trans hacyc
  have hv1 : AcycValid (S₁.params ∪ S₁.auxs) (g :: rest) := h1acyc ▸ S₁.hAcyc
  have hw2_av1 : w₂ ∈ S₁.params ∪ S₁.auxs := hv1.2.2.1 w₂ hgr
  rcases Finset.mem_union.mp hw2_av1 with hw2_p1 | hw2_a1
  · exact Or.inr ⟨S₁, w₁, w₂, h1c, h1norm, h1p, h1e, h1a, h1o, h1act, h1pc, h1sz, h1I,
      hgl, hgr, hne, hand, hw1_p1, hw2_p1⟩
  · by_cases hex2 : ∃ u₂ ∈ S₁.params, u₂ ≠ w₁ ∧ solCoeff S₁.hDisjPA S₁.hEqs w₂ u₂ = 1
    · rcases hex2 with ⟨u₂, hu2p, hu2_ne, hcoeff2⟩
      have hu2_np : u₂ ∉ pairedSet S₁.pairs := by
        intro hmem
        obtain ⟨e, he, hu2e⟩ := exists_eq_of_solCoeff_eq_one S₁.hDisjPA S₁.hEqs hu2p hw2_a1 hcoeff2
        rw [h1e] at he; rw [h1p] at hmem
        exact hno_pair_eq e he u₂ hmem hu2e
      let S₂ := S₁.applyAR u₂ w₂ hu2p hu2_np hw2_a1 hcoeff2
      obtain ⟨h2c, h2sz, h2p, h2e, h2a, h2o, h2pc, h2act, h2I⟩ :=
        S₁.applyAR_spec h1c u₂ w₂ hu2p hu2_np hw2_a1 hcoeff2
      have h2norm : S₂.IsNormalized := by
        refine ⟨?_, ?_, ?_⟩
        · change AcycNoDead (outIdOf S₁) S₁.acyc; exact h1norm.1
        · exact h1norm.2.1
        · exact h1norm.2.2
      have hw1_p2 : w₁ ∈ S₂.params :=
        Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hu2_ne.symm, hw1_p1⟩)
      exact Or.inr ⟨S₂, w₁, w₂, h2c, h2norm, h2p.trans h1p, h2e.trans h1e, h2a.trans h1a,
        h2o.trans h1o, h2act.trans h1act, h2pc.trans h1pc, h2sz.trans h1sz, h2I.trans h1I,
        hgl, hgr, hne, hand, hw1_p2, Finset.mem_insert_self _ _⟩
    · -- w₂ depends ONLY on w₁ (constant or affine in w₁) ⇒ collapse g on S₁!
      push Not at hex2
      let c2 := solConst S₁.hDisjPA S₁.hEqs w₂
      let α21 := solCoeff S₁.hDisjPA S₁.hEqs w₂ w₁
      let sv := symUnary (fun a => g.op a (z2ToBool (c2 + boolToZ2 a * α21))) w₁ false
      have hsv : ∀ u neg, sv = .lit u neg → u ∈ S₁.params ∪ S₁.auxs := by
        intro u neg hsu; rw [symUnary_lit_eq hsu]; exact Finset.mem_union_left _ hw1_p1
      have hsv_used : ∀ u neg, sv = .lit u neg → u ∈ S₁.params → S₁.wireUsed u := by
        intro u neg hsu _
        rw [symUnary_lit_eq hsu]
        exact Or.inr (Or.inl (by rw [h1acyc]; simp [acycReadSet, hgl, awireSet]))
      have hev : ∀ u, inPairZeroSet S₁.pairs u →
          g.op (evalAWire (fun w => z2ToBool (solAuxVal S₁.hDisjPA S₁.hEqs u w)) g.left)
               (evalAWire (fun w => z2ToBool (solAuxVal S₁.hDisjPA S₁.hEqs u w)) g.right) =
          sv.eval (fun w => z2ToBool (solAuxVal S₁.hDisjPA S₁.hEqs u w)) := by
        intro u _
        have hw1_val : solAuxVal S₁.hDisjPA S₁.hEqs u w₁ = u w₁ :=
          solAuxVal_param S₁.hDisjPA S₁.hEqs u hw1_p1
        have hw2_val : solAuxVal S₁.hDisjPA S₁.hEqs u w₂ = c2 + u w₁ * α21 := by
          rw [solAuxVal_affine S₁.hDisjPA S₁.hEqs u w₂ hw2_av1]
          rw [← Finset.add_sum_erase S₁.params (fun p => u p * solCoeff S₁.hDisjPA S₁.hEqs w₂ p) hw1_p1]
          have hs0 : (∑ p ∈ S₁.params.erase w₁, u p * solCoeff S₁.hDisjPA S₁.hEqs w₂ p) = 0 :=
            Finset.sum_eq_zero fun p hp => by
              have h0 := z2_eq_zero_of_ne_one (hex2 p (Finset.mem_of_mem_erase hp) (Finset.ne_of_mem_erase hp))
              rw [h0, mul_zero]
          rw [hs0, add_zero]
        simp only [hgl, hgr, evalAWire, hw1_val, hw2_val, sv, symUnary_eval, Bool.false_xor,
          boolToZ2_z2ToBool]
      let S' := S₁.elimHeadAcyc g rest h1acyc sv hsv
      have hcomp' : S'.Computes f := S₁.elimHeadAcyc_computes h1c g rest h1acyc sv hsv hev
      have hI' : S'.I ≤ S.I := (S₁.elimHeadAcyc_I_le g rest h1acyc sv hsv hsv_used).trans h1I
      have hsz' : S'.size < S.size := by
        have hle := simplifyAcyc_length_le (Function.update idEnv g.id sv) rest
        have h1 : S'.size < S₁.size := by
          change S₁.eqs.length + (simplifyAcyc (Function.update idEnv g.id sv) rest).1.length <
            S₁.eqs.length + S₁.acyc.length
          rw [h1acyc, List.length_cons]; omega
        omega
      refine Or.inl ⟨S', hcomp', h1p, h1act, ?_, ?_, ?_⟩
      · unfold potDK; omega
      · unfold pot4n8d; change S'.size + 2 * S₁.pairs.length + 4 * S'.I ≤ _; rw [h1p]; omega
      · change S₁.params.card + S'.size < S.params.card + S.size; omega

theorem isAndTypeB2Op_spec (op : B2Op) (h : isAndTypeB2Op op = true) :
    ∃ a₁ a₂ c₀ : Bool,
      (∀ y, op a₁ y = c₀) ∧ (∀ x, op x a₂ = c₀) ∧
      (∀ x y, op x y = xor c₀ (and (xor x a₁) (xor y a₂))) := by
  have h1 : ∀ (f00 f01 f10 f11 : Bool),
      (xor (xor f00 f01) (xor f10 f11) = true) →
      ∃ a₁ a₂ c₀ : Bool,
        (∀ y, (match a₁, y with | false, false => f00 | false, true => f01 | true, false => f10 | true, true => f11) = c₀) ∧
        (∀ x, (match x, a₂ with | false, false => f00 | false, true => f01 | true, false => f10 | true, true => f11) = c₀) ∧
        (∀ x y, (match x, y with | false, false => f00 | false, true => f01 | true, false => f10 | true, true => f11) =
          xor c₀ (and (xor x a₁) (xor y a₂))) := by
    decide
  have hxor : xor (xor (op false false) (op false true)) (xor (op true false) (op true true)) = true := by
    unfold isAndTypeB2Op isEssentialB2Op isLinearB2Op at h
    cases h00 : op false false <;> cases h01 : op false true <;>
      cases h10 : op true false <;> cases h11 : op true true <;> simp_all
  have hspec := h1 (op false false) (op false true) (op true false) (op true true) hxor
  have hm : ∀ x y, (match x, y with
      | false, false => op false false | false, true => op false true
      | true, false => op true false | true, true => op true true) = op x y := by
    intro x y; cases x <;> cases y <;> rfl
  rcases hspec with ⟨a₁, a₂, c₀, hL, hR, hF⟩
  exact ⟨a₁, a₂, c₀, fun y => by simpa only [hm] using hL y,
    fun x => by simpa only [hm] using hR x, fun x y => by simpa only [hm] using hF x y⟩

theorem simplifyOneGate_left_const_elim (env : ℕ → SymVal) (g : AcycGate) (w₁ : ℕ) (a₁ c₀ : Bool)
    (hgl : g.left = .wire w₁) (henv : env w₁ = .const a₁) (hann : ∀ y, g.op a₁ y = c₀) :
    simplifyOneGate env g = .elim (.const c₀) := by
  have hrl : resolveAWire env g.left = .const a₁ := by rw [hgl, resolveAWire, henv]
  unfold simplifyOneGate; rw [hrl]
  cases hr : resolveAWire env g.right with
  | const b => simp [hann b]
  | lit w neg => simp [symUnary, hann]

theorem simplifyOneGate_right_const_elim (env : ℕ → SymVal) (g : AcycGate) (w₂ : ℕ) (a₂ c₀ : Bool)
    (hgr : g.right = .wire w₂) (henv : env w₂ = .const a₂) (hann : ∀ x, g.op x a₂ = c₀) :
    simplifyOneGate env g = .elim (.const c₀) := by
  have hrr : resolveAWire env g.right = .const a₂ := by rw [hgr, resolveAWire, henv]
  unfold simplifyOneGate; rw [hrr]
  cases hl : resolveAWire env g.left with
  | const a => simp [hann a]
  | lit w neg => simp [symUnary, hann]

theorem acyc_nonempty_of_not_simple {n : ℕ} (S : FairState n) (hns : ¬ S.IsSimpleOutput) :
    ∃ g rest, S.acyc = g :: rest := by
  cases ha : S.acyc with
  | cons g rest => exact ⟨g, rest, rfl⟩
  | nil =>
      exfalso; apply hns
      cases how : S.outWire with
      | const b => exact Or.inl ⟨b, how⟩
      | wire w =>
          have hw := S.hOut w how
          rw [ha, acycFinalAvail] at hw
          exact Or.inr (Or.inl ⟨w, hw, how⟩)

theorem head_not_out_of_not_simple {n : ℕ} (S : FairState n) (hns : ¬ S.IsSimpleOutput)
    {g : AcycGate} {rest : List AcycGate} (hacyc : S.acyc = g :: rest) :
    S.outWire ≠ .wire g.id := by
  intro how
  have hv_all : AcycValid (S.params ∪ S.auxs) (g :: rest) := hacyc ▸ S.hAcyc
  exact hns (Or.inr (Or.inr ⟨g, hacyc ▸ List.mem_cons_self, how, hv_all.2.1, hv_all.2.2.1⟩))

theorem param_not_out_of_not_simple {n : ℕ} (S : FairState n) (hns : ¬ S.IsSimpleOutput)
    {w : ℕ} (hw : w ∈ S.params) : S.outWire ≠ .wire w := by
  intro how
  exact hns (Or.inr (Or.inl ⟨w, Finset.mem_union_left _ hw, how⟩))

end FairState

/-! ## Section 3: Part 1 — Demenkov–Kulikov `3n - 4d` in Full 16-Gate `B_2` -/

/-- **Demenkov–Kulikov Potential Bound (`potDK_bound`):**
For every pair-free `FairState n` (`S.pairs = []`) computing a `d`-dimensional affine disperser `f`,
`4 * (S.activeDim - d) ≤ S.potDK` (`= S.size + S.I`). -/
theorem potDK_bound {n d : ℕ} {f : (Fin n → Bool) → Bool} (hf : IsAffineDisperser f d) :
    ∀ (N M : ℕ) (S : FairState n),
      S.params.card + S.size ≤ N → S.acyc.length ≤ M →
      S.Computes f → S.pairs = [] →
      4 * (S.activeDim - d) ≤ S.potDK := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ihN =>
      intro M
      induction M using Nat.strong_induction_on with
      | ind M ihM =>
          intro S hN hM hcomp hpairs
          by_cases hle : S.activeDim ≤ d
          · have h0 : S.activeDim - d = 0 := Nat.sub_eq_zero_of_le hle
            rw [h0]; omega
          · have hlt : d < S.activeDim := Nat.lt_of_not_ge hle
            by_cases hnorm : S.IsNormalized
            · have hns : ¬ S.IsSimpleOutput := fun hs => S.simple_output_contradiction hf hcomp hs hlt
              obtain ⟨g, rest, hacyc⟩ := S.acyc_nonempty_of_not_simple hns
              have hno_pair : ∀ e ∈ S.eqs, ∀ p ∈ pairedSet S.pairs, p ∉ e.vars := by
                intro e _ p hp; rw [hpairs] at hp; simp [pairedSet] at hp
              rcases S.promoteHeadInputs hcomp hnorm g rest hacyc hno_pair with
                ⟨S', hcomp', hpairs', hact', hpot', _, hmeas'⟩ |
                ⟨S₂, w₁, w₂, h2c, h2norm, h2p, _, h2a, _, h2act, h2pc, h2sz, h2I,
                  hgl, hgr, hne, hand, hw1_p, hw2_p⟩
              · have hih := ihN (S'.params.card + S'.size) (by omega) S'.acyc.length S' le_rfl le_rfl
                  hcomp' (hpairs'.trans hpairs)
                rw [hact'] at hih; omega
              · -- S₂ is normalized, pair-free, head g = AND-type(w₁, w₂) with w₁, w₂ ∈ S₂.params!
                have h2p0 : S₂.pairs = [] := h2p.trans hpairs
                have h2acyc : S₂.acyc = g :: rest := h2a.trans hacyc
                have h2lt : d < S₂.activeDim := h2act.symm ▸ hlt
                have h2ns : ¬ S₂.IsSimpleOutput := fun hs => S₂.simple_output_contradiction hf h2c hs h2lt
                have hg_nout : S₂.outWire ≠ .wire g.id := S₂.head_not_out_of_not_simple h2ns h2acyc
                have hw1_nout : S₂.outWire ≠ .wire w₁ := S₂.param_not_out_of_not_simple h2ns hw1_p
                have hw2_nout : S₂.outWire ≠ .wire w₂ := S₂.param_not_out_of_not_simple h2ns hw2_p
                have hg_in_rest : g.id ∈ acycReadSet rest := by
                  have hnd_g := (h2acyc ▸ h2norm.1).1
                  refine hnd_g.resolve_left ?_
                  intro ho; apply hg_nout
                  cases how : S₂.outWire <;> simp [FairState.outIdOf, how] at ho
                  subst ho; rfl
                have hpot2_le : S₂.potDK ≤ S.potDK := by unfold FairState.potDK; omega
                have hN2 : S₂.params.card + S₂.size ≤ N := by omega
                have hw1_unp : w₁ ∈ S₂.unpairedUsed := by
                  rw [FairState.mem_unpairedUsed_iff]
                  refine ⟨hw1_p, by simp [h2p0, pairedSet], Or.inr (Or.inl ?_)⟩
                  rw [h2acyc]; simp [acycReadSet, hgl, awireSet]
                have hw2_unp : w₂ ∈ S₂.unpairedUsed := by
                  rw [FairState.mem_unpairedUsed_iff]
                  refine ⟨hw2_p, by simp [h2p0, pairedSet], Or.inr (Or.inl ?_)⟩
                  rw [h2acyc]; simp [acycReadSet, hgr, awireSet]
                obtain ⟨a₁, a₂, c₀, hann₁, hann₂, _⟩ := FairState.isAndTypeB2Op_spec g.op hand
                -- Reusable DK-1 handler for either x ∈ {w₁, w₂} having an extra child in eqs or rest
                have hDK1 : ∀ (x : ℕ) (hx : x ∈ S₂.params) (hx_unp : x ∈ S₂.unpairedUsed) (ax : Bool),
                    simplifyOneGate (FairState.constSetEnv {x} (fun _ => boolToZ2 ax)) g = .elim (.const c₀) →
                    ((∃ i : Fin S₂.eqs.length, x ∈ (S₂.eqs[i]).vars) ∨ x ∈ acycReadSet rest) →
                    4 * (S₂.activeDim - d) ≤ S₂.potDK := by
                  intro x hx hx_unp ax hhead_x hextra
                  let K : Finset ℕ := {x}
                  let cfn : ℕ → ZMod 2 := fun _ => boolToZ2 ax
                  have hK : K ⊆ S₂.params := Finset.singleton_subset_iff.mpr hx
                  let S₃ := S₂.applySubstConstSet K hK cfn [] trivial
                  have hpair_emb : ∀ u', inPairZeroSet [] u' →
                      inPairZeroSet S₂.pairs (fun z => if z ∈ K then cfn z else u' z) := by
                    intro _ _ pr hpr; rw [h2p0] at hpr; cases hpr
                  obtain ⟨h3c, h3eqlen, h3pcard, h3used⟩ :=
                    S₂.applySubstConstSet_spec h2c K hK cfn [] trivial hpair_emb
                  have h3eqlen' : S₃.eqs.length = S₂.eqs.length := h3eqlen
                  have h3pcard' : S₃.params.card + 1 = S₂.params.card := by
                    simpa [K] using h3pcard
                  have h3act : S₃.activeDim + 1 = S₂.activeDim := by
                    change S₃.params.card - 0 + 1 = S₂.params.card - S₂.pairs.length
                    rw [h2p0]; simp; omega
                  have hd3 : d ≤ S₃.activeDim := by omega
                  have h3I : S₃.I + 1 ≤ S₂.I := by
                    have hsub : S₃.unpairedUsed ⊆ S₂.unpairedUsed.erase x := by
                      intro w hw
                      rw [FairState.mem_unpairedUsed_iff] at hw
                      rcases hw with ⟨hwp3, _, hwused3⟩
                      have hwx : w ≠ x := by
                        have := (Finset.mem_sdiff.mp hwp3).2; simpa [K] using this
                      refine Finset.mem_erase.mpr ⟨hwx, (FairState.mem_unpairedUsed_iff S₂).mpr ?_⟩
                      exact ⟨(Finset.mem_sdiff.mp hwp3).1, by simp [h2p0, pairedSet], h3used w hwp3 hwused3⟩
                    have h1 := Finset.card_le_card hsub
                    have h2 := Finset.card_erase_add_one hx_unp
                    change S₃.unpairedUsed.card + 1 ≤ S₂.unpairedUsed.card; omega
                  have hcol := S₂.applySubstConstSet_head_collision hf K hK cfn [] trivial
                    h3c hd3 g rest h2acyc h2norm.1 hg_nout c₀ hhead_x
                  rcases hextra with ⟨i, hxi⟩ | hxrest
                  · -- DK-1a: x ∈ S₂.eqs[i] ⇒ -2 acyc + D3(-1 eq) = -3 size, -1 I ⇒ -4 potDK!
                    have hacyc3 : S₃.acyc.length + 2 ≤ S₂.acyc.length := by
                      have h1 := hcol.1 {g.id} (fun s hs => by simp at hs; exact Or.inl hs)
                        (fun s hs => by simp at hs; exact hs ▸ hg_in_rest)
                      simpa using h1
                    let i3 : Fin S₃.eqs.length := ⟨i.val, h3eqlen.symm ▸ i.isLt⟩
                    have hwt2 : (S₃.eqs[i3]).vars.card ≤ 2 := by
                      have hget : S₃.eqs[i3] = FairState.substAffEqConstSet K cfn (S₂.eqs[i]) := by
                        dsimp only [S₃, FairState.applySubstConstSet]
                        exact List.getElem_map (f := FairState.substAffEqConstSet K cfn)
                      rw [hget]
                      change ((S₂.eqs[i]).vars \ {x}).card ≤ 2
                      have hcard3 : (S₂.eqs[i]).vars.card = 3 := h2norm.2.1 (S₂.eqs[i]) (List.getElem_mem i.isLt)
                      have hsdiff : ((S₂.eqs[i]).vars \ {x}).card = ((S₂.eqs[i]).vars.erase x).card := by
                        congr 1; ext z; simp [Finset.mem_sdiff, Finset.mem_erase, and_comm]
                      rw [hsdiff, Finset.card_erase_of_mem hxi, hcard3]
                    obtain ⟨S₄, h4c, h4par, h4pairs, h4act, _, _, h4sz, h4I, _, _, _, _, _⟩ := S₃.applyD3 i3 hwt2
                    have h3sz : S₃.size + 2 ≤ S₂.size := by
                      unfold FairState.size; omega
                    have h4sz2 : S₄.size + 3 ≤ S₂.size := by omega
                    have h4par' : S₄.params.card + 1 = S₂.params.card := by rw [h4par]; exact h3pcard'
                    have h4act' : S₄.activeDim + 1 = S₂.activeDim := by rw [h4act]; exact h3act
                    have hih := ihN (S₄.params.card + S₄.size) (by omega) S₄.acyc.length S₄ le_rfl le_rfl
                      (h4c f h3c) h4pairs
                    unfold FairState.potDK at hih ⊢
                    omega
                  · -- DK-1b: x ∈ acycReadSet rest ⇒ collision on {g.id, x} gives -3 acyc, -1 I ⇒ -4 potDK!
                    have hgx : g.id ≠ x := fun h =>
                      (h2acyc ▸ S₂.hAcyc).1 (h ▸ Finset.mem_union_left _ hx)
                    have hacyc3 : S₃.acyc.length + 3 ≤ S₂.acyc.length := by
                      have h1 := hcol.1 {g.id, x}
                        (fun s hs => by simp only [Finset.mem_insert, Finset.mem_singleton] at hs
                                        rcases hs with rfl | rfl
                                        · exact Or.inl rfl
                                        · exact Or.inr (by simp [K]))
                        (fun s hs => by simp only [Finset.mem_insert, Finset.mem_singleton] at hs
                                        rcases hs with rfl | rfl
                                        · exact hg_in_rest
                                        · exact hxrest)
                      rw [Finset.card_pair hgx] at h1; exact h1
                    have h3sz : S₃.size + 3 ≤ S₂.size := by unfold FairState.size; omega
                    have hih := ihN (S₃.params.card + S₃.size) (by omega) S₃.acyc.length S₃ le_rfl le_rfl
                      h3c rfl
                    unfold FairState.potDK at hih ⊢
                    omega
                -- Now split: DK-1 on w₁, else DK-1 on w₂, else DK-2!
                have hhead1 : simplifyOneGate (FairState.constSetEnv {w₁} (fun _ => boolToZ2 a₁)) g = .elim (.const c₀) :=
                  FairState.simplifyOneGate_left_const_elim _ g w₁ a₁ c₀ hgl
                    (by simp [FairState.constSetEnv, z2ToBool_boolToZ2]) hann₁
                have hhead2 : simplifyOneGate (FairState.constSetEnv {w₂} (fun _ => boolToZ2 a₂)) g = .elim (.const c₀) :=
                  FairState.simplifyOneGate_right_const_elim _ g w₂ a₂ c₀ hgr
                    (by simp [FairState.constSetEnv, z2ToBool_boolToZ2]) hann₂
                by_cases hex1 : (∃ i : Fin S₂.eqs.length, w₁ ∈ (S₂.eqs[i]).vars) ∨ w₁ ∈ acycReadSet rest
                · have h := hDK1 w₁ hw1_p hw1_unp a₁ hhead1 hex1
                  rw [← h2act]; exact h.trans hpot2_le
                · by_cases hex2 : (∃ i : Fin S₂.eqs.length, w₂ ∈ (S₂.eqs[i]).vars) ∨ w₂ ∈ acycReadSet rest
                  · have h := hDK1 w₂ hw2_p hw2_unp a₂ hhead2 hex2
                    rw [← h2act]; exact h.trans hpot2_le
                  · -- Case DK-2: Neither w₁ nor w₂ appears in S₂.eqs or acycReadSet rest!
                    push Not at hex2
                    have hw2_noeq : ∀ e ∈ S₂.eqs, w₂ ∉ e.vars := by
                      intro e he
                      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
                      exact hex2.1 ⟨i, hi⟩
                    let K : Finset ℕ := {w₁}
                    let cfn : ℕ → ZMod 2 := fun _ => boolToZ2 a₁
                    have hK : K ⊆ S₂.params := Finset.singleton_subset_iff.mpr hw1_p
                    let S₃ := S₂.applySubstConstSet K hK cfn [] trivial
                    have hpair_emb : ∀ u', inPairZeroSet [] u' →
                        inPairZeroSet S₂.pairs (fun z => if z ∈ K then cfn z else u' z) := by
                      intro _ _ pr hpr; rw [h2p0] at hpr; cases hpr
                    obtain ⟨h3c, h3eqlen, h3pcard, h3used⟩ :=
                      S₂.applySubstConstSet_spec h2c K hK cfn [] trivial hpair_emb
                    have h3eqlen' : S₃.eqs.length = S₂.eqs.length := h3eqlen
                    have h3pcard' : S₃.params.card + 1 = S₂.params.card := by simpa [K] using h3pcard
                    have h3act : S₃.activeDim + 1 = S₂.activeDim := by
                      change S₃.params.card - 0 + 1 = S₂.params.card - S₂.pairs.length
                      rw [h2p0]; simp; omega
                    have hd3 : d ≤ S₃.activeDim := by omega
                    have hcol := S₂.applySubstConstSet_head_collision hf K hK cfn [] trivial
                      h3c hd3 g rest h2acyc h2norm.1 hg_nout c₀ hhead1
                    have hacyc3 : S₃.acyc.length + 2 ≤ S₂.acyc.length := by
                      have h1 := hcol.1 {g.id} (fun s hs => by simp at hs; exact Or.inl hs)
                        (fun s hs => by simp at hs; exact hs ▸ hg_in_rest)
                      simpa using h1
                    have h3sz : S₃.size + 2 ≤ S₂.size := by unfold FairState.size; omega
                    have hw2_p3 : w₂ ∈ S₃.params := Finset.mem_sdiff.mpr ⟨hw2_p, by simp [K, hne.symm]⟩
                    have hw2_nused : ¬ S₃.wireUsed w₂ := hcol.2 w₂ hw2_p3 hw2_noeq hex2.2 hw2_nout
                    have h3I : S₃.I + 2 ≤ S₂.I := by
                      have hsub : S₃.unpairedUsed ⊆ (S₂.unpairedUsed.erase w₁).erase w₂ := by
                        intro w hw
                        rw [FairState.mem_unpairedUsed_iff] at hw
                        rcases hw with ⟨hwp3, _, hwused3⟩
                        have hw_ne2 : w ≠ w₂ := fun h => hw2_nused (h ▸ hwused3)
                        have hw_ne1 : w ≠ w₁ := by
                          have := (Finset.mem_sdiff.mp hwp3).2; simpa [K] using this
                        refine Finset.mem_erase.mpr ⟨hw_ne2, Finset.mem_erase.mpr ⟨hw_ne1, ?_⟩⟩
                        exact (FairState.mem_unpairedUsed_iff S₂).mpr
                          ⟨(Finset.mem_sdiff.mp hwp3).1, by simp [h2p0, pairedSet], h3used w hwp3 hwused3⟩
                      have h1 := Finset.card_le_card hsub
                      have hw2_in_er : w₂ ∈ S₂.unpairedUsed.erase w₁ :=
                        Finset.mem_erase.mpr ⟨hne.symm, hw2_unp⟩
                      have h2 := Finset.card_erase_add_one hw2_in_er
                      have h3 := Finset.card_erase_add_one hw1_unp
                      change S₃.unpairedUsed.card + 2 ≤ S₂.unpairedUsed.card; omega
                    have hih := ihN (S₃.params.card + S₃.size) (by omega) S₃.acyc.length S₃ le_rfl le_rfl
                      h3c rfl
                    unfold FairState.potDK at hih hpot2_le ⊢
                    rw [← h2act]; omega
            · -- Not normalized: take a normalization step!
              obtain ⟨S', hcomp', hpairs', hact', hpot', _, hlex⟩ := S.exists_normalize_step hcomp hnorm
              rcases hlex with hltN | ⟨heqN, hltM⟩
              · have hih := ihN (S'.params.card + S'.size) (by omega) S'.acyc.length S' le_rfl le_rfl
                  hcomp' (hpairs'.trans hpairs)
                rw [hact'] at hih; omega
              · have hih := ihM S'.acyc.length (by omega) S' (by omega) le_rfl
                  hcomp' (hpairs'.trans hpairs)
                rw [hact'] at hih; omega

/-- **FLAGSHIP THEOREM #1 — Demenkov–Kulikov (2011) `3n - 4d` in Full 16-Gate `B_2`:**
Every unrestricted `B_2` Boolean circuit computing a `d`-dimensional affine disperser
`f : (Fin n → Bool) → Bool` has size at least `3 * n - 4 * d` (`3 * n ≤ C.size + 4 * d`)! -/
theorem affineDisperser_b2_size_ge_3n {n d : ℕ} {f : (Fin n → Bool) → Bool}
    (hf : IsAffineDisperser f d) (C : B2Circuit n 1)
    (hcomp : ∀ x : Fin n → Bool, C.eval x 0 = f x) :
    3 * n ≤ C.size + 4 * d := by
  let S₀ := b2CircuitToFairState C false
  have hcomp0 : S₀.Computes f := b2CircuitToFairState_computes C false (by simpa using hcomp)
  have hbound := potDK_bound hf (S₀.params.card + S₀.size) S₀.acyc.length S₀ le_rfl le_rfl hcomp0 rfl
  have hact : S₀.activeDim = n := b2CircuitToFairState_activeDim C false
  have hpot : S₀.potDK ≤ C.size + n := b2CircuitToFairState_potDK_le C false
  rw [hact] at hbound
  omega

/-! ## Section 4: Part 2 — World-First Lean 4 Formalization Pushing Strictly Past `3n` to Tightened `4n - 8d` -/

section
open FairState

/-- Count of equations in `eqs` containing wire `u`. -/
def eqCount (u : ℕ) : List AffEq → ℕ
  | [] => 0
  | e :: rest => (if u ∈ e.vars then 1 else 0) + eqCount u rest

theorem eqCount_pos_iff {u : ℕ} {eqs : List AffEq} :
    0 < eqCount u eqs ↔ ∃ i : Fin eqs.length, u ∈ (eqs[i]).vars := by
  induction eqs with
  | nil =>
      constructor
      · intro h; simp [eqCount] at h
      · rintro ⟨i, _⟩; exact Fin.elim0 i
  | cons e rest ih =>
      simp only [eqCount]
      by_cases h : u ∈ e.vars
      · simp only [h, ite_true]
        exact ⟨fun _ => ⟨⟨0, Nat.succ_pos _⟩, h⟩, fun _ => by omega⟩
      · simp only [h, ite_false, zero_add]
        rw [ih]
        constructor
        · rintro ⟨i, hi⟩; exact ⟨i.succ, hi⟩
        · rintro ⟨i, hi⟩
          cases i using Fin.cases with
          | zero => exact absurd hi h
          | succ i' => exact ⟨i', hi⟩

theorem eqCount_ge_two_iff {u : ℕ} {eqs : List AffEq} :
    2 ≤ eqCount u eqs ↔
      ∃ i₁ i₂ : Fin eqs.length, i₁ ≠ i₂ ∧ u ∈ (eqs[i₁]).vars ∧ u ∈ (eqs[i₂]).vars := by
  induction eqs with
  | nil =>
      constructor
      · intro h; simp [eqCount] at h
      · rintro ⟨i, _⟩; exact Fin.elim0 i
  | cons e rest ih =>
      simp only [eqCount]
      by_cases h : u ∈ e.vars
      · simp only [h, ite_true]
        constructor
        · intro hge
          have hpos : 0 < eqCount u rest := by omega
          obtain ⟨j, hj⟩ := eqCount_pos_iff.mp hpos
          exact ⟨⟨0, Nat.succ_pos _⟩, j.succ, (Fin.succ_ne_zero j).symm, h, hj⟩
        · rintro ⟨i₁, i₂, hne, h1, h2⟩
          cases i₁ using Fin.cases with
          | zero =>
              cases i₂ using Fin.cases with
              | zero => exact absurd rfl hne
              | succ j₂ =>
                  have hp : 0 < eqCount u rest := eqCount_pos_iff.mpr ⟨j₂, h2⟩
                  omega
          | succ j₁ =>
              have hp : 0 < eqCount u rest := eqCount_pos_iff.mpr ⟨j₁, h1⟩
              omega
      · simp only [h, ite_false, zero_add]
        rw [ih]
        constructor
        · rintro ⟨j₁, j₂, hne, h1, h2⟩
          exact ⟨j₁.succ, j₂.succ, fun heq => hne (Fin.succ_inj.mp heq), h1, h2⟩
        · rintro ⟨i₁, i₂, hne, h1, h2⟩
          cases i₁ using Fin.cases with
          | zero => exact absurd h1 h
          | succ j₁ =>
              cases i₂ using Fin.cases with
              | zero => exact absurd h2 h
              | succ j₂ =>
                  exact ⟨j₁, j₂, fun heq => hne (congrArg Fin.succ heq), h1, h2⟩

theorem eqCount_eq_one_unique {u : ℕ} {eqs : List AffEq} (h1 : eqCount u eqs = 1) :
    ∀ i₁ i₂ : Fin eqs.length, u ∈ (eqs[i₁]).vars → u ∈ (eqs[i₂]).vars → i₁ = i₂ := by
  intro i₁ i₂ h₁ h₂
  by_contra hne
  have hge : 2 ≤ eqCount u eqs := eqCount_ge_two_iff.mpr ⟨i₁, i₂, hne, h₁, h₂⟩
  omega

theorem acycReadCount_eq_one_spec {u : ℕ} {gs : List AcycGate} (h1 : acycReadCount u gs = 1) :
    ∃ H ∈ gs, (H.left = .wire u ∨ H.right = .wire u) ∧
      (∀ g ∈ gs, g ≠ H → u ∉ awireSet g.left ∧ u ∉ awireSet g.right) := by
  induction gs with
  | nil => simp [acycReadCount] at h1
  | cons g rest ih =>
      simp only [acycReadCount] at h1
      by_cases h : g.left = .wire u ∨ g.right = .wire u
      · simp only [h, ite_true] at h1
        have h0 : acycReadCount u rest = 0 := by omega
        have hnr : u ∉ acycReadSet rest := fun m => by
          have := acycReadCount_pos_iff.mpr m; omega
        refine ⟨g, List.mem_cons_self, h, fun g' hg' hne => ?_⟩
        rcases List.mem_cons.mp hg' with rfl | hrest
        · exact absurd rfl hne
        · constructor
          · intro hl; exact hnr (mem_acycReadSet_iff_exists.mpr ⟨g', hrest, Or.inl hl⟩)
          · intro hr; exact hnr (mem_acycReadSet_iff_exists.mpr ⟨g', hrest, Or.inr hr⟩)
      · simp only [h, ite_false, zero_add] at h1
        obtain ⟨H, hH, hHlr, hother⟩ := ih h1
        have hg_no : u ∉ awireSet g.left ∧ u ∉ awireSet g.right := by
          constructor
          · cases hl : g.left with
            | const _ => simp [awireSet]
            | wire x => simp [awireSet]; intro hx; exact h (Or.inl (by rw [hl, hx]))
          · cases hr : g.right with
            | const _ => simp [awireSet]
            | wire x => simp [awireSet]; intro hx; exact h (Or.inr (by rw [hr, hx]))
        refine ⟨H, List.mem_cons_of_mem g hH, hHlr, fun g' hg' hne => ?_⟩
        rcases List.mem_cons.mp hg' with rfl | hrest
        · exact hg_no
        · exact hother g' hrest hne

/-- A single productive step for the `4n - 8d` potential (`pot4n8d = size + 2*q + 4*I`):
strictly shrinks `params.card + size` while either keeping `activeDim` and `pot4n8d ≤`,
or dropping `activeDim` by `1` while dropping `pot4n8d` by at least `8`! -/
def GoodStep4n8d {n : ℕ} (f : (Fin n → Bool) → Bool) (S S' : FairState n) : Prop :=
  S'.Computes f ∧
  S'.params.card + S'.size < S.params.card + S.size ∧
  ((S'.activeDim = S.activeDim ∧ S'.pot4n8d ≤ S.pot4n8d) ∨
   (S'.activeDim + 1 = S.activeDim ∧ S'.pot4n8d + 8 ≤ S.pot4n8d))

/-- Helper: `S.pairs.length ≤ S.params.card` for any `FairState`. -/
theorem FairState.pairs_le_params {n : ℕ} (S : FairState n) : S.pairs.length ≤ S.params.card :=
  pairs_length_le_params S.hPairs

/-- **Case 1a:** An unused paired parameter `p ∈ pairedSet S.pairs` (`¬ S.wireUsed p`).
Fix its partner `r := b` via `PFConst`: `Δa = 0, Δq = -1, ΔI ≤ 0, Δs ≤ 0 ⇒ ΔW ≤ -2`! -/
theorem step4n8d_case1a {n : ℕ} {f : (Fin n → Bool) → Bool}
    (S : FairState n) (hcomp : S.Computes f)
    (p : ℕ) (hp : p ∈ pairedSet S.pairs) (hnused : ¬ S.wireUsed p) :
    ∃ S' : FairState n, GoodStep4n8d f S S' := by
  obtain ⟨idx, r, a, b, hp_par, hr_par, hne, hp_ni, hr_ni, _, hval_r, _, hcase⟩ :=
    FairState.findPairPartner S.hPairs hp
  have hcase_r : (S.pairs[idx].p = r ∧ S.pairs[idx].r = p ∧ S.pairs[idx].a = b ∧ S.pairs[idx].b = a) ∨
      (S.pairs[idx].p = p ∧ S.pairs[idx].r = r ∧ S.pairs[idx].a = a ∧ S.pairs[idx].b = b) :=
    hcase.symm
  let S' := S.applySubstConst r hr_par b (S.pairs.eraseIdx idx.val) hval_r
  have hpair_emb : ∀ u', inPairZeroSet (S.pairs.eraseIdx idx.val) u' →
      inPairZeroSet S.pairs (Function.update u' r b) :=
    FairState.inPairZeroSet_eraseIdx_const S.hPairs idx hcase_r hr_ni
  obtain ⟨hcomp', heqlen', hacyc', hused', _⟩ :=
    S.applySubstConst_spec hcomp r hr_par b (S.pairs.eraseIdx idx.val) hval_r hpair_emb
  have heqlen'' : S'.eqs.length = S.eqs.length := heqlen'
  have hacyc'' : acycReadCount r S.acyc + S'.acyc.length ≤ S.acyc.length := hacyc'
  have hp_card : S'.params.card + 1 = S.params.card := by
    change (S.params.erase r).card + 1 = S.params.card
    exact Finset.card_erase_add_one hr_par
  have hq_len : S'.pairs.length + 1 = S.pairs.length := by
    change (S.pairs.eraseIdx idx.val).length + 1 = S.pairs.length
    rw [List.length_eraseIdx_of_lt idx.isLt]; have := idx.isLt; omega
  have hle_pq := S.pairs_le_params
  have hact' : S'.activeDim = S.activeDim := by
    unfold FairState.activeDim; omega
  have hsz' : S'.size ≤ S.size := by
    unfold FairState.size; omega
  have hI' : S'.I ≤ S.I := by
    refine Finset.card_le_card fun w hw => ?_
    rw [FairState.mem_unpairedUsed_iff] at hw ⊢
    rcases hw with ⟨hwp', hwnp', hwused'⟩
    have hwp : w ∈ S.params := Finset.mem_of_mem_erase hwp'
    have hwr : w ≠ r := Finset.ne_of_mem_erase hwp'
    have hwused : S.wireUsed w := hused' w hwp' hwused'
    have hwp_ne : w ≠ p := fun h => hnused (h ▸ hwused)
    have hwnp : w ∉ pairedSet S.pairs := by
      intro hm
      obtain ⟨j, hmem_j⟩ : ∃ j : Fin S.pairs.length, w = (S.pairs[j]).p ∨ w = (S.pairs[j]).r := by
        clear hcomp' hcomp hpair_emb hused' hwused hwused' hact' hsz' hp_card hq_len hle_pq heqlen'' hacyc''
        have hgen : ∀ (ps : List PairEntry), w ∈ pairedSet ps →
            ∃ j : Fin ps.length, w = (ps[j]).p ∨ w = (ps[j]).r := by
          intro ps
          induction ps with
          | nil => intro h; simp [pairedSet] at h
          | cons hd tl ih =>
              intro h; simp only [pairedSet, Finset.mem_insert] at h
              rcases h with rfl | rfl | htl
              · exact ⟨⟨0, Nat.succ_pos _⟩, Or.inl rfl⟩
              · exact ⟨⟨0, Nat.succ_pos _⟩, Or.inr rfl⟩
              · obtain ⟨j, hj⟩ := ih htl; exact ⟨j.succ, hj⟩
        exact hgen S.pairs hm
      by_cases hji : j = idx
      · subst hji
        rcases hcase with ⟨h1, h2, _, _⟩ | ⟨h1, h2, _, _⟩
        · rw [h1, h2] at hmem_j; exact hmem_j.elim hwp_ne hwr
        · rw [h1, h2] at hmem_j; exact hmem_j.elim hwr hwp_ne
      · have hmem_er : S.pairs[j] ∈ S.pairs.eraseIdx idx.val :=
          (mem_eraseIdx_iff_exists_ne idx).mpr ⟨j, hji, rfl⟩
        rcases hmem_j with rfl | rfl
        · exact hwnp' (mem_pairedSet_of_mem hmem_er)
        · exact hwnp' (mem_pairedSet_r_of_mem hmem_er)
    exact ⟨hwp, hwnp, hwused⟩
  refine ⟨S', hcomp', by omega, Or.inl ⟨hact', ?_⟩⟩
  unfold FairState.pot4n8d; omega

/-- Helper: `pairedSet ps \ pairedSet (ps.eraseIdx idx)` is contained in `{ps[idx].p, ps[idx].r}`! -/
theorem mem_pairedSet_of_not_mem_eraseIdx {ps : List PairEntry} (idx : Fin ps.length)
    {w : ℕ} (hw : w ∈ pairedSet ps) (hni : w ∉ pairedSet (ps.eraseIdx idx.val)) :
    w = (ps[idx]).p ∨ w = (ps[idx]).r := by
  have hgen : ∀ (l : List PairEntry) (w : ℕ), w ∈ pairedSet l →
      ∃ j : Fin l.length, w = (l[j]).p ∨ w = (l[j]).r := by
    intro l w
    induction l with
    | nil => intro h; simp [pairedSet] at h
    | cons hd tl ih =>
        intro h; simp only [pairedSet, Finset.mem_insert] at h
        rcases h with rfl | rfl | htl
        · exact ⟨⟨0, Nat.succ_pos _⟩, Or.inl rfl⟩
        · exact ⟨⟨0, Nat.succ_pos _⟩, Or.inr rfl⟩
        · obtain ⟨j, hj⟩ := ih htl; exact ⟨j.succ, hj⟩
  obtain ⟨j, hj⟩ := hgen ps w hw
  by_cases hji : j = idx
  · exact hji ▸ hj
  · exfalso
    have hmem : ps[j] ∈ ps.eraseIdx idx.val := (mem_eraseIdx_iff_exists_ne idx).mpr ⟨j, hji, rfl⟩
    rcases hj with rfl | rfl
    · exact hni (mem_pairedSet_of_mem hmem)
    · exact hni (mem_pairedSet_r_of_mem hmem)

/-- **Case 1b:** A paired parameter `p ∈ pairedSet S.pairs` with `deg(p) ≥ 2` (`eqCount + acycReadCount ≥ 2`).
Fix `p := a` via `PFConst` (+ 0, 1, or 2 `D3` steps): `Δa = 0, Δq = -1, ΔI ≤ +1, Δs ≤ -2 ⇒ ΔW ≤ 0`! -/
theorem step4n8d_case1b {n : ℕ} {f : (Fin n → Bool) → Bool}
    (S : FairState n) (hcomp : S.Computes f) (hnorm : S.IsNormalized)
    (p : ℕ) (hp : p ∈ pairedSet S.pairs)
    (hdeg : 2 ≤ eqCount p S.eqs + acycReadCount p S.acyc) :
    ∃ S' : FairState n, GoodStep4n8d f S S' := by
  obtain ⟨idx, r, a, b, hp_par, hr_par, hne, hp_ni, hr_ni, hval_p, _, _, hcase⟩ :=
    FairState.findPairPartner S.hPairs hp
  let S₁ := S.applySubstConst p hp_par a (S.pairs.eraseIdx idx.val) hval_p
  have hpair_emb : ∀ u', inPairZeroSet (S.pairs.eraseIdx idx.val) u' →
      inPairZeroSet S.pairs (Function.update u' p a) :=
    FairState.inPairZeroSet_eraseIdx_const S.hPairs idx hcase hp_ni
  obtain ⟨h1c, h1eqlen, h1acyc, h1used, h1cards⟩ :=
    S.applySubstConst_spec hcomp p hp_par a (S.pairs.eraseIdx idx.val) hval_p hpair_emb
  have h1eqlen' : S₁.eqs.length = S.eqs.length := h1eqlen
  have h1acyc' : acycReadCount p S.acyc + S₁.acyc.length ≤ S.acyc.length := h1acyc
  have h1pcard : S₁.params.card + 1 = S.params.card := by
    change (S.params.erase p).card + 1 = S.params.card
    exact Finset.card_erase_add_one hp_par
  have h1qlen : S₁.pairs.length + 1 = S.pairs.length := by
    change (S.pairs.eraseIdx idx.val).length + 1 = S.pairs.length
    rw [List.length_eraseIdx_of_lt idx.isLt]; have := idx.isLt; omega
  have hle_pq := S.pairs_le_params
  have h1act : S₁.activeDim = S.activeDim := by unfold FairState.activeDim; omega
  have h1I : S₁.I ≤ S.I + 1 := by
    have hsub : S₁.unpairedUsed ⊆ insert r S.unpairedUsed := by
      intro w hw
      rw [FairState.mem_unpairedUsed_iff] at hw
      rcases hw with ⟨hwp1, hwnp1, hwused1⟩
      by_cases hwr : w = r
      · exact hwr ▸ Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem ((FairState.mem_unpairedUsed_iff S).mpr ?_)
        have hwp : w ∈ S.params := Finset.mem_of_mem_erase hwp1
        have hwp_ne : w ≠ p := Finset.ne_of_mem_erase hwp1
        have hwnp : w ∉ pairedSet S.pairs := by
          intro hm
          rcases mem_pairedSet_of_not_mem_eraseIdx idx hm hwnp1 with h1 | h2
          · rcases hcase with ⟨e1, _, _, _⟩ | ⟨e1, _, _, _⟩ <;> simp_all
          · rcases hcase with ⟨_, e2, _, _⟩ | ⟨_, e2, _, _⟩ <;> simp_all
        exact ⟨hwp, hwnp, h1used w hwp1 hwused1⟩
    calc S₁.I ≤ (insert r S.unpairedUsed).card := Finset.card_le_card hsub
      _ ≤ S.unpairedUsed.card + 1 := Finset.card_insert_le _ _
  -- Split on acycReadCount p S.acyc ≥ 2, vs (≥ 1 and eqCount ≥ 1), vs eqCount ≥ 2!
  by_cases ha2 : 2 ≤ acycReadCount p S.acyc
  · have h1sz : S₁.size + 2 ≤ S.size := by unfold FairState.size; omega
    refine ⟨S₁, h1c, by omega, Or.inl ⟨h1act, ?_⟩⟩
    unfold FairState.pot4n8d; omega
  · by_cases ha1 : 1 ≤ acycReadCount p S.acyc
    · have he1 : 0 < eqCount p S.eqs := by omega
      obtain ⟨j, hj⟩ := eqCount_pos_iff.mp he1
      let j1 : Fin S₁.eqs.length := ⟨j.val, h1eqlen'.symm ▸ j.isLt⟩
      have hwt2 : (S₁.eqs[j1]).vars.card ≤ 2 := by
        have hc : (S₁.eqs[j1]).vars.card =
            if p ∈ (S.eqs[j]).vars then (S.eqs[j]).vars.card - 1 else (S.eqs[j]).vars.card := h1cards j
        have h3 : (S.eqs[j]).vars.card = 3 := hnorm.2.1 (S.eqs[j]) (List.getElem_mem j.isLt)
        rw [hc]; simp only [hj, ite_true, h3]; omega
      obtain ⟨S₂, h2c, h2par, h2pairs, h2act, _, _, h2sz, h2I, _, _, _, _, _⟩ := S₁.applyD3 j1 hwt2
      have h1sz : S₁.size + 1 ≤ S.size := by unfold FairState.size; omega
      refine ⟨S₂, h2c f h1c, by rw [h2par]; omega, Or.inl ⟨h2act.trans h1act, ?_⟩⟩
      unfold FairState.pot4n8d; rw [h2pairs]; omega
    · have he2 : 2 ≤ eqCount p S.eqs := by omega
      obtain ⟨j₁, j₂, hjne, hj₁, hj₂⟩ := eqCount_ge_two_iff.mp he2
      let j1 : Fin S₁.eqs.length := ⟨j₁.val, h1eqlen'.symm ▸ j₁.isLt⟩
      let j2 : Fin S₁.eqs.length := ⟨j₂.val, h1eqlen'.symm ▸ j₂.isLt⟩
      have hj12_ne : j2 ≠ j1 := fun h => hjne (Fin.ext (congrArg Fin.val h).symm)
      have hwt_j1 : (S₁.eqs[j1]).vars.card ≤ 2 := by
        have hc : (S₁.eqs[j1]).vars.card =
            if p ∈ (S.eqs[j₁]).vars then (S.eqs[j₁]).vars.card - 1 else (S.eqs[j₁]).vars.card := h1cards j₁
        have h3 : (S.eqs[j₁]).vars.card = 3 := hnorm.2.1 (S.eqs[j₁]) (List.getElem_mem j₁.isLt)
        rw [hc]; simp only [hj₁, ite_true, h3]; omega
      have hwt_j2 : (S₁.eqs[j2]).vars.card ≤ 2 := by
        have hc : (S₁.eqs[j2]).vars.card =
            if p ∈ (S.eqs[j₂]).vars then (S.eqs[j₂]).vars.card - 1 else (S.eqs[j₂]).vars.card := h1cards j₂
        have h3 : (S.eqs[j₂]).vars.card = 3 := hnorm.2.1 (S.eqs[j₂]) (List.getElem_mem j₂.isLt)
        rw [hc]; simp only [hj₂, ite_true, h3]; omega
      obtain ⟨S₂, h2c, h2par, h2pairs, h2act, _, _, h2sz, h2I, h2map, _, _, _, _⟩ := S₁.applyD3 j1 hwt_j1
      obtain ⟨e', he', he'card, _⟩ := h2map j2 hj12_ne
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he'
      let kfin : Fin S₂.eqs.length := ⟨k, hk⟩
      have hwt_k : (S₂.eqs[kfin]).vars.card ≤ 2 := he'card.trans hwt_j2
      obtain ⟨S₃, h3c, h3par, h3pairs, h3act, _, _, h3sz, h3I, _, _, _, _, _⟩ := S₂.applyD3 kfin hwt_k
      have h1sz : S₁.size ≤ S.size := by unfold FairState.size; omega
      refine ⟨S₃, h3c f (h2c f h1c), by rw [h3par, h2par]; omega, Or.inl ⟨(h3act.trans h2act).trans h1act, ?_⟩⟩
      unfold FairState.pot4n8d; rw [h3pairs, h2pairs]; omega

/-- **Case 2a (`H ∈ eqs`):** Pair `pr = S.pairs[idx]` has both `pr.p` and `pr.r` appearing in the
SAME equation `S.eqs[i]` (and nowhere else in `eqs`, `acyc`, or `outWire`).
`PFXor` cancels BOTH from `S.eqs[i]` (weight `3 → 1`), then `D3` deletes it while `pr.r` is unused! -/
theorem step4n8d_case2_eq {n : ℕ} {f : (Fin n → Bool) → Bool}
    (S : FairState n) (hcomp : S.Computes f) (hnorm : S.IsNormalized) (hns : ¬ S.IsSimpleOutput)
    (idx : Fin S.pairs.length) (i : Fin S.eqs.length)
    (hp_in : (S.pairs[idx]).p ∈ (S.eqs[i]).vars) (hr_in : (S.pairs[idx]).r ∈ (S.eqs[i]).vars)
    (hp_deg : eqCount (S.pairs[idx]).p S.eqs + acycReadCount (S.pairs[idx]).p S.acyc = 1)
    (hr_deg : eqCount (S.pairs[idx]).r S.eqs + acycReadCount (S.pairs[idx]).r S.acyc = 1) :
    ∃ S' : FairState n, GoodStep4n8d f S S' := by
  let pr := S.pairs[idx]
  have hp_in' : pr.p ∈ (S.eqs[i]).vars := hp_in
  have hr_in' : pr.r ∈ (S.eqs[i]).vars := hr_in
  have hp_deg' : eqCount pr.p S.eqs + acycReadCount pr.p S.acyc = 1 := hp_deg
  have hr_deg' : eqCount pr.r S.eqs + acycReadCount pr.r S.acyc = 1 := hr_deg
  have hpr_mem : pr ∈ S.pairs := List.getElem_mem idx.isLt
  have hp_par : pr.p ∈ S.params := pairedSet_subset_params S.hPairs (mem_pairedSet_of_mem hpr_mem)
  have hr_par : pr.r ∈ S.params := pairedSet_subset_params S.hPairs (mem_pairedSet_r_of_mem hpr_mem)
  have hne : pr.r ≠ pr.p := by
    have hgen : ∀ (ps : List PairEntry), PairsValid S.params ps → ∀ q ∈ ps, q.r ≠ q.p := by
      intro ps; induction ps with
      | nil => intro _ _ h; cases h
      | cons hd tl ih =>
          rintro ⟨_, _, hne1, _, _, htl⟩ q hq
          rcases List.mem_cons.mp hq with rfl | ht
          · exact hne1.symm
          · exact ih htl q ht
    exact hgen S.pairs S.hPairs pr hpr_mem
  have hp_eq1 : eqCount pr.p S.eqs = 1 := by
    have := eqCount_pos_iff.mpr ⟨i, hp_in'⟩; omega
  have hr_eq1 : eqCount pr.r S.eqs = 1 := by
    have := eqCount_pos_iff.mpr ⟨i, hr_in'⟩; omega
  have hp_nread : pr.p ∉ acycReadSet S.acyc := fun m => by
    have := acycReadCount_pos_iff.mpr m; omega
  have hr_nread : pr.r ∉ acycReadSet S.acyc := fun m => by
    have := acycReadCount_pos_iff.mpr m; omega
  have hp_nout : S.outWire ≠ .wire pr.p := S.param_not_out_of_not_simple hns hp_par
  have hr_nout : S.outWire ≠ .wire pr.r := S.param_not_out_of_not_simple hns hr_par
  let S₁ := S.applyPFXor idx
  have h1c : S₁.Computes f := S.applyPFXor_computes hcomp idx
  let c : ZMod 2 := pr.a + pr.b + 1
  have h1eqlen : S₁.eqs.length = S.eqs.length := by simp [S₁, FairState.applyPFXor]
  have h1pcard : S₁.params.card + 1 = S.params.card := by
    change (S.params.erase pr.p).card + 1 = S.params.card
    exact Finset.card_erase_add_one hp_par
  have h1qlen : S₁.pairs.length + 1 = S.pairs.length := by
    change (S.pairs.eraseIdx idx.val).length + 1 = S.pairs.length
    rw [List.length_eraseIdx_of_lt idx.isLt]; have := idx.isLt; omega
  have hle_pq := S.pairs_le_params
  have h1act : S₁.activeDim = S.activeDim := by unfold FairState.activeDim; omega
  have h1acyc_le : S₁.acyc.length ≤ S.acyc.length :=
    simplifyAcyc_length_le _ S.acyc
  -- Check that pr.r is completely unused in S₁!
  have hr_nused1 : ¬ S₁.wireUsed pr.r := by
    rintro (⟨e', he', hre'⟩ | hread | hout)
    · rcases List.mem_map.mp he' with ⟨e, he, rfl⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
      let jf : Fin S.eqs.length := ⟨j, hj⟩
      change pr.r ∈ (FairState.substAffEqLit pr.p pr.r c (S.eqs[jf])).vars at hre'
      by_cases hji : jf = i
      · subst hji
        unfold FairState.substAffEqLit at hre'
        simp only [hp_in', ite_true] at hre'
        rw [Finset.mem_symmDiff] at hre'
        rcases hre' with ⟨_, hnr⟩ | ⟨_, hne2⟩
        · exact hnr (Finset.mem_singleton_self _)
        · exact hne2 (Finset.mem_erase.mpr ⟨hne, hr_in'⟩)
      · have hp_nj : pr.p ∉ (S.eqs[jf]).vars := fun m => hji (eqCount_eq_one_unique hp_eq1 jf i m hp_in')
        have hr_nj : pr.r ∉ (S.eqs[jf]).vars := fun m => hji (eqCount_eq_one_unique hr_eq1 jf i m hr_in')
        unfold FairState.substAffEqLit at hre'
        simp only [hp_nj, ite_false] at hre'
        exact hr_nj hre'
    · have h12 := FairState.simplifyAcyc_readSet_subset_of_env
        (avail := S.params ∪ S.auxs) (gs := S.acyc)
        (env := Function.update FairState.idEnv pr.p (.lit pr.r (z2ToBool c)))
        (P := fun x => x ≠ pr.r) S.hAcyc
        (fun x hx u neg hxu => by
          by_cases hxp : x = pr.p
          · exact absurd (hxp ▸ hx) hp_nread
          · simp only [Function.update_of_ne hxp, FairState.idEnv] at hxu
            injection hxu with hu _; subst hu; intro h; exact hr_nread (h ▸ hx))
        (fun g hg u neg hgu => by
          have hne_g : g.id ≠ pr.p := acycValid_not_mem_rest_id S.hAcyc (Finset.mem_union_left _ hp_par) g hg
          simp only [Function.update_of_ne hne_g, FairState.idEnv] at hgu
          injection hgu with hu _; subst hu
          exact acycValid_not_mem_rest_id S.hAcyc (Finset.mem_union_left _ hr_par) g hg)
      exact h12.1 pr.r hread (Finset.mem_union_left _ hr_par) rfl
    · change (mapOutByEnv (simplifyAcyc (Function.update FairState.idEnv pr.p (.lit pr.r (z2ToBool c))) S.acyc).2
        S.outWire S.outNeg).1 = .wire pr.r at hout
      dsimp only [mapOutByEnv] at hout
      cases hres : resolveAWire (simplifyAcyc (Function.update FairState.idEnv pr.p (.lit pr.r (z2ToBool c))) S.acyc).2 S.outWire with
      | const b => simp [hres] at hout
      | lit y neg =>
          simp only [hres] at hout; injection hout with hy; subst y
          cases how : S.outWire with
          | const b => simp [how, resolveAWire] at hres
          | wire x =>
              simp only [how, resolveAWire] at hres
              by_cases hxr : x ∈ acycReadSet S.acyc ∪ (S.acyc.map AcycGate.id).toFinset
              · have h12 := FairState.simplifyAcyc_readSet_subset_of_env
                  (avail := S.params ∪ S.auxs) (gs := S.acyc)
                  (env := Function.update FairState.idEnv pr.p (.lit pr.r (z2ToBool c)))
                  (P := fun u => u ≠ pr.r) S.hAcyc
                  (fun z hz u neg' hzu => by
                    by_cases hzp : z = pr.p
                    · exact absurd (hzp ▸ hz) hp_nread
                    · simp only [Function.update_of_ne hzp, FairState.idEnv] at hzu
                      injection hzu with hu _; subst hu; intro h; exact hr_nread (h ▸ hz))
                  (fun g hg u neg' hgu => by
                    have hne_g : g.id ≠ pr.p := acycValid_not_mem_rest_id S.hAcyc (Finset.mem_union_left _ hp_par) g hg
                    simp only [Function.update_of_ne hne_g, FairState.idEnv] at hgu
                    injection hgu with hu _; subst hu
                    exact acycValid_not_mem_rest_id S.hAcyc (Finset.mem_union_left _ hr_par) g hg)
                exact h12.2 x hxr pr.r neg hres (Finset.mem_union_left _ hr_par) rfl
              · have hnot_g : ∀ g ∈ S.acyc, g.id ≠ x := fun g hg heq =>
                  hxr (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨g, hg, heq⟩)))
                rw [simplifyAcyc_env_unchanged _ S.acyc hnot_g] at hres
                by_cases hxp : x = pr.p
                · exact hp_nout (hxp ▸ how)
                · simp only [Function.update_of_ne hxp, FairState.idEnv] at hres
                  injection hres with hx' _; exact hr_nout (hx' ▸ how)
  -- Every used wire in S₁ (other than pr.r, which is unused!) was already used in S!
  have h1I : S₁.I ≤ S.I := by
    refine Finset.card_le_card fun w hw => ?_
    rw [FairState.mem_unpairedUsed_iff] at hw ⊢
    rcases hw with ⟨hwp1, hwnp1, hwused1⟩
    have hwp : w ∈ S.params := Finset.mem_of_mem_erase hwp1
    have hwp_ne : w ≠ pr.p := Finset.ne_of_mem_erase hwp1
    have hwr_ne : w ≠ pr.r := fun h => hr_nused1 (h ▸ hwused1)
    have hwnp : w ∉ pairedSet S.pairs := by
      intro hm
      rcases mem_pairedSet_of_not_mem_eraseIdx idx hm hwnp1 with h1 | h2
      · exact hwp_ne h1
      · exact hwr_ne h2
    refine ⟨hwp, hwnp, ?_⟩
    rcases hwused1 with ⟨e', he', hwe'⟩ | hread | hout
    · rcases List.mem_map.mp he' with ⟨e, he, rfl⟩
      rcases Finset.mem_insert.mp (FairState.substAffEqLit_vars_subset pr.p pr.r c e hne hwe') with rfl | h2
      · exact absurd rfl hwr_ne
      · exact Or.inl ⟨e, he, Finset.mem_of_mem_erase h2⟩
    · have h12 := FairState.simplifyAcyc_readSet_subset_of_env
        (avail := S.params ∪ S.auxs) (gs := S.acyc)
        (env := Function.update FairState.idEnv pr.p (.lit pr.r (z2ToBool c)))
        (P := fun x => x = pr.r ∨ (x ∈ S.params → S.wireUsed x)) S.hAcyc
        (fun x hx u neg hxu => by
          by_cases hxp : x = pr.p
          · subst hxp; simp only [Function.update_self] at hxu; injection hxu with hu _; exact Or.inl hu.symm
          · simp only [Function.update_of_ne hxp, FairState.idEnv] at hxu
            injection hxu with hu _; subst hu; exact Or.inr fun _ => Or.inr (Or.inl hx))
        (fun g hg u neg hgu => by
          have hne_g : g.id ≠ pr.p := acycValid_not_mem_rest_id S.hAcyc (Finset.mem_union_left _ hp_par) g hg
          simp only [Function.update_of_ne hne_g, FairState.idEnv] at hgu
          injection hgu with hu _; subst hu
          exact Or.inr fun hgp => absurd (Finset.mem_union_left _ hgp)
            (fun hm => acycValid_not_mem_rest_id S.hAcyc hm g hg rfl))
      exact (h12.1 w hread (Finset.mem_union_left _ hwp)).resolve_left hwr_ne hwp
    · change (mapOutByEnv (simplifyAcyc (Function.update FairState.idEnv pr.p (.lit pr.r (z2ToBool c))) S.acyc).2
        S.outWire S.outNeg).1 = .wire w at hout
      dsimp only [mapOutByEnv] at hout
      cases hres : resolveAWire (simplifyAcyc (Function.update FairState.idEnv pr.p (.lit pr.r (z2ToBool c))) S.acyc).2 S.outWire with
      | const b => simp [hres] at hout
      | lit y neg =>
          simp only [hres] at hout; injection hout with hy; subst y
          cases how : S.outWire with
          | const b => simp [how, resolveAWire] at hres
          | wire x =>
              simp only [how, resolveAWire] at hres
              by_cases hxr : x ∈ acycReadSet S.acyc ∪ (S.acyc.map AcycGate.id).toFinset
              · have h12 := FairState.simplifyAcyc_readSet_subset_of_env
                  (avail := S.params ∪ S.auxs) (gs := S.acyc)
                  (env := Function.update FairState.idEnv pr.p (.lit pr.r (z2ToBool c)))
                  (P := fun u => u = pr.r ∨ (u ∈ S.params → S.wireUsed u)) S.hAcyc
                  (fun z hz u neg' hzu => by
                    by_cases hzp : z = pr.p
                    · subst hzp; simp only [Function.update_self] at hzu; injection hzu with hu _; exact Or.inl hu.symm
                    · simp only [Function.update_of_ne hzp, FairState.idEnv] at hzu
                      injection hzu with hu _; subst hu; exact Or.inr fun _ => Or.inr (Or.inl hz))
                  (fun g hg u neg' hgu => by
                    have hne_g : g.id ≠ pr.p := acycValid_not_mem_rest_id S.hAcyc (Finset.mem_union_left _ hp_par) g hg
                    simp only [Function.update_of_ne hne_g, FairState.idEnv] at hgu
                    injection hgu with hu _; subst hu
                    exact Or.inr fun hgp => absurd (Finset.mem_union_left _ hgp)
                      (fun hm => acycValid_not_mem_rest_id S.hAcyc hm g hg rfl))
                exact (h12.2 x hxr w neg hres (Finset.mem_union_left _ hwp)).resolve_left hwr_ne hwp
              · have hnot_g : ∀ g ∈ S.acyc, g.id ≠ x := fun g hg heq =>
                  hxr (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨g, hg, heq⟩)))
                rw [simplifyAcyc_env_unchanged _ S.acyc hnot_g] at hres
                by_cases hxp : x = pr.p
                · subst hxp; simp only [Function.update_self] at hres; injection hres with hw' _
                  exact absurd hw'.symm hwr_ne
                · simp only [Function.update_of_ne hxp, FairState.idEnv] at hres
                  injection hres with hw' _; subst hw'; exact Or.inr (Or.inr how)
  -- Equation i in S₁ has weight ≤ 1 ≤ 2 ⇒ apply D3!
  let i1 : Fin S₁.eqs.length := ⟨i.val, h1eqlen.symm ▸ i.isLt⟩
  have hwt2 : (S₁.eqs[i1]).vars.card ≤ 2 := by
    have hget : S₁.eqs[i1] = FairState.substAffEqLit pr.p pr.r c (S.eqs[i]) := by
      dsimp only [S₁, FairState.applyPFXor]
      exact List.getElem_map (f := FairState.substAffEqLit pr.p pr.r c)
    rw [hget]
    unfold FairState.substAffEqLit
    simp only [hp_in', ite_true]
    have hsub : symmDiff ((S.eqs[i]).vars.erase pr.p) {pr.r} ⊆ ((S.eqs[i]).vars.erase pr.p).erase pr.r := by
      intro x hx
      rw [Finset.mem_symmDiff] at hx
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Finset.mem_erase.mpr ⟨by simpa using h2, h1⟩
      · exact absurd (Finset.mem_erase.mpr ⟨hne, hr_in'⟩) (by rwa [← Finset.mem_singleton.mp h1])
    have h3 : (S.eqs[i]).vars.card = 3 := hnorm.2.1 (S.eqs[i]) (List.getElem_mem i.isLt)
    have hr_er : pr.r ∈ (S.eqs[i]).vars.erase pr.p := Finset.mem_erase.mpr ⟨hne, hr_in⟩
    calc (symmDiff ((S.eqs[i]).vars.erase pr.p) {pr.r}).card
        ≤ (((S.eqs[i]).vars.erase pr.p).erase pr.r).card := Finset.card_le_card hsub
      _ = ((S.eqs[i]).vars.erase pr.p).card - 1 := Finset.card_erase_of_mem hr_er
      _ = (S.eqs[i]).vars.card - 1 - 1 := by rw [Finset.card_erase_of_mem hp_in]
      _ ≤ 2 := by omega
  obtain ⟨S₂, h2c, h2par, h2pairs, h2act, _, _, h2sz, h2I, _, _, _, _, _⟩ := S₁.applyD3 i1 hwt2
  have h1sz : S₁.size ≤ S.size := by unfold FairState.size; omega
  refine ⟨S₂, h2c f h1c, by rw [h2par]; omega, Or.inl ⟨h2act.trans h1act, ?_⟩⟩
  unfold FairState.pot4n8d; rw [h2pairs]; omega

/-- **Case 2b (`H ∈ acyc`):** Pair `pr = S.pairs[idx]` has both `pr.p` and `pr.r` feeding ONLY
the single acyclic gate `H ∈ S.acyc` (and nowhere in `eqs` or `outWire`).
By `b2Op_pair_collapse`, one of `pr.p := pr.a`, `pr.r := pr.b`, or `PFXor` turns `H` into a constant
(`.elim (.const _)`) so `H` is deleted AND the surviving partner becomes unused (`ΔW ≤ -3`)! -/
theorem step4n8d_case2_acyc {n : ℕ} {f : (Fin n → Bool) → Bool}
    (S : FairState n) (hcomp : S.Computes f) (hns : ¬ S.IsSimpleOutput)
    (idx : Fin S.pairs.length) (H : AcycGate) (hH : H ∈ S.acyc)
    (hp_inH : H.left = .wire (S.pairs[idx]).p ∨ H.right = .wire (S.pairs[idx]).p)
    (hr_inH : H.left = .wire (S.pairs[idx]).r ∨ H.right = .wire (S.pairs[idx]).r)
    (hp_deg : eqCount (S.pairs[idx]).p S.eqs + acycReadCount (S.pairs[idx]).p S.acyc = 1)
    (hr_deg : eqCount (S.pairs[idx]).r S.eqs + acycReadCount (S.pairs[idx]).r S.acyc = 1) :
    ∃ S' : FairState n, GoodStep4n8d f S S' := by
  let pr := S.pairs[idx]
  have hp_inH' : H.left = .wire pr.p ∨ H.right = .wire pr.p := hp_inH
  have hr_inH' : H.left = .wire pr.r ∨ H.right = .wire pr.r := hr_inH
  have hp_deg' : eqCount pr.p S.eqs + acycReadCount pr.p S.acyc = 1 := hp_deg
  have hr_deg' : eqCount pr.r S.eqs + acycReadCount pr.r S.acyc = 1 := hr_deg
  have hpr_mem : pr ∈ S.pairs := List.getElem_mem idx.isLt
  obtain ⟨idx', r', a', b', hp_par, hr'_par, hne', hp_ni', hr'_ni', hval_p', hval_r', _, hcase'⟩ :=
    FairState.findPairPartner S.hPairs (mem_pairedSet_of_mem hpr_mem)
  -- Recover idx' = idx, r' = pr.r, a' = pr.a, b' = pr.b directly!
  have hidx_eq : idx' = idx := by
    by_contra hne_i
    have hmem_er : S.pairs[idx] ∈ S.pairs.eraseIdx idx'.val :=
      (mem_eraseIdx_iff_exists_ne idx').mpr ⟨idx, Ne.symm hne_i, rfl⟩
    exact hp_ni' (mem_pairedSet_of_mem hmem_er)
  subst idx'
  have hpr_eq : r' = pr.r ∧ a' = pr.a ∧ b' = pr.b := by
    rcases hcase' with ⟨_, h1, h2, h3⟩ | ⟨h1, _, _, _⟩
    · exact ⟨h1.symm, h2.symm, h3.symm⟩
    · exact absurd h1 hne'
  rcases hpr_eq with ⟨rfl, rfl, rfl⟩
  have hne : pr.p ≠ pr.r := hne'
  have hp_eq0 : ∀ e ∈ S.eqs, pr.p ∉ e.vars := by
    intro e he hmem
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
    have hp1 : 0 < eqCount pr.p S.eqs := eqCount_pos_iff.mpr ⟨⟨j, hj⟩, hmem⟩
    have ha1 : 0 < acycReadCount pr.p S.acyc :=
      acycReadCount_pos_iff.mpr (mem_acycReadSet_iff_exists.mpr ⟨H, hH, by
        rcases hp_inH' with hl | hr
        · exact Or.inl (by simp [hl, awireSet])
        · exact Or.inr (by simp [hr, awireSet])⟩)
    omega
  have hr_eq0 : ∀ e ∈ S.eqs, pr.r ∉ e.vars := by
    intro e he hmem
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
    have hr1 : 0 < eqCount pr.r S.eqs := eqCount_pos_iff.mpr ⟨⟨j, hj⟩, hmem⟩
    have ha1 : 0 < acycReadCount pr.r S.acyc :=
      acycReadCount_pos_iff.mpr (mem_acycReadSet_iff_exists.mpr ⟨H, hH, by
        rcases hr_inH' with hl | hr
        · exact Or.inl (by simp [hl, awireSet])
        · exact Or.inr (by simp [hr, awireSet])⟩)
    omega
  have hp_a1 : acycReadCount pr.p S.acyc = 1 := by
    have ha1 : 0 < acycReadCount pr.p S.acyc :=
      acycReadCount_pos_iff.mpr (mem_acycReadSet_iff_exists.mpr ⟨H, hH, by
        rcases hp_inH' with hl | hr
        · exact Or.inl (by simp [hl, awireSet])
        · exact Or.inr (by simp [hr, awireSet])⟩)
    omega
  have hr_a1 : acycReadCount pr.r S.acyc = 1 := by
    have ha1 : 0 < acycReadCount pr.r S.acyc :=
      acycReadCount_pos_iff.mpr (mem_acycReadSet_iff_exists.mpr ⟨H, hH, by
        rcases hr_inH' with hl | hr
        · exact Or.inl (by simp [hl, awireSet])
        · exact Or.inr (by simp [hr, awireSet])⟩)
    omega
  have hp_other : ∀ g ∈ S.acyc, g ≠ H → pr.p ∉ awireSet g.left ∧ pr.p ∉ awireSet g.right := by
    obtain ⟨H', hH', hH'lr, hoth⟩ := acycReadCount_eq_one_spec hp_a1
    have hHH' : H = H' := by
      by_contra hneH
      have hno := hoth H hH hneH
      rcases hp_inH' with hl | hr
      · exact hno.1 (by simp [hl, awireSet])
      · exact hno.2 (by simp [hr, awireSet])
    exact hHH' ▸ hoth
  have hr_other : ∀ g ∈ S.acyc, g ≠ H → pr.r ∉ awireSet g.left ∧ pr.r ∉ awireSet g.right := by
    obtain ⟨H', hH', hH'lr, hoth⟩ := acycReadCount_eq_one_spec hr_a1
    have hHH' : H = H' := by
      by_contra hneH
      have hno := hoth H hH hneH
      rcases hr_inH' with hl | hr
      · exact hno.1 (by simp [hl, awireSet])
      · exact hno.2 (by simp [hr, awireSet])
    exact hHH' ▸ hoth
  have hH_lr : (H.left = .wire pr.p ∧ H.right = .wire pr.r) ∨ (H.left = .wire pr.r ∧ H.right = .wire pr.p) := by
    rcases hp_inH' with hl | hr <;> rcases hr_inH' with hl' | hr'
    · rw [hl] at hl'; injection hl' with e; exact absurd e hne
    · exact Or.inl ⟨hl, hr'⟩
    · exact Or.inr ⟨hl', hr⟩
    · rw [hr] at hr'; injection hr' with e; exact absurd e hne
  have hH_av_l : ∀ x, H.left = .wire x → x ∈ S.params ∪ S.auxs := by
    intro x hx
    rcases hH_lr with ⟨hl, _⟩ | ⟨hl, _⟩
    · rw [hl] at hx; injection hx with hx; exact hx ▸ Finset.mem_union_left _ hp_par
    · rw [hl] at hx; injection hx with hx; exact hx ▸ Finset.mem_union_left _ hr'_par
  have hH_av_r : ∀ x, H.right = .wire x → x ∈ S.params ∪ S.auxs := by
    intro x hx
    rcases hH_lr with ⟨_, hr⟩ | ⟨_, hr⟩
    · rw [hr] at hx; injection hx with hx; exact hx ▸ Finset.mem_union_left _ hr'_par
    · rw [hr] at hx; injection hx with hx; exact hx ▸ Finset.mem_union_left _ hp_par
  have hp_nout : S.outWire ≠ .wire pr.p := S.param_not_out_of_not_simple hns hp_par
  have hr_nout : S.outWire ≠ .wire pr.r := S.param_not_out_of_not_simple hns hr'_par
  have hle_pq := S.pairs_le_params
  -- Helper for fixing one endpoint `u := val_u` when H becomes constant under `u := val_u`
  have hconst_branch : ∀ (u s : ℕ) (val_u : ZMod 2)
      (hu_par : u ∈ S.params) (hs_par : s ∈ S.params) (hus : u ≠ s)
      (hval_u : PairsValid (S.params.erase u) (S.pairs.eraseIdx idx.val))
      (hpair_emb : ∀ u', inPairZeroSet (S.pairs.eraseIdx idx.val) u' →
        inPairZeroSet S.pairs (Function.update u' u val_u))
      (hpair_eq : (pr.p = u ∧ pr.r = s) ∨ (pr.p = s ∧ pr.r = u))
      (hs_eq0 : ∀ e ∈ S.eqs, s ∉ e.vars) (hs_nout : S.outWire ≠ .wire s)
      (hs_other : ∀ g ∈ S.acyc, g ≠ H → s ∉ awireSet g.left ∧ s ∉ awireSet g.right)
      (hH_c : ∃ c_H, simplifyOneGate (Function.update FairState.idEnv u (.const (z2ToBool val_u))) H =
        .elim (.const c_H)),
      ∃ S' : FairState n, GoodStep4n8d f S S' := by
    intro u s val_u hu_par hs_par hus hval_u hpair_emb hpair_eq hs_eq0 hs_nout hs_other hH_c
    let S' := S.applySubstConst u hu_par val_u (S.pairs.eraseIdx idx.val) hval_u
    obtain ⟨hcomp', heqlen', _, hused', _⟩ :=
      S.applySubstConst_spec hcomp u hu_par val_u (S.pairs.eraseIdx idx.val) hval_u hpair_emb
    let env := Function.update FairState.idEnv u (.const (z2ToBool val_u))
    have hclean := FairState.simplifyAcyc_elim_const_gate_clean S.hAcyc env H hH hH_av_l hH_av_r
      s (Finset.mem_union_left _ hs_par)
      (fun g hg => by
        have hne_g : g.id ≠ u := acycValid_not_mem_rest_id S.hAcyc (Finset.mem_union_left _ hu_par) g hg
        simp [env, Function.update_of_ne hne_g, FairState.idEnv])
      hs_other
      (fun w _ hws neg hwu => by
        by_cases hwu' : w = u
        · subst hwu'; simp [env] at hwu
        · simp only [env, Function.update_of_ne hwu', FairState.idEnv] at hwu
          injection hwu with h1 _; exact hws h1)
      hH_c
    have hsz' : S'.size + 1 ≤ S.size := by
      have hlen : S'.acyc.length + 1 ≤ S.acyc.length := hclean.1
      have heq : S'.eqs.length = S.eqs.length := heqlen'
      unfold FairState.size; omega
    have hs_nused : ¬ S'.wireUsed s := by
      rintro (⟨e', he', hse'⟩ | hread | hout)
      · rcases List.mem_map.mp he' with ⟨e, he, rfl⟩
        exact hs_eq0 e he (Finset.mem_of_mem_erase (FairState.substAffEqConst_vars_subset u val_u e hse'))
      · exact hclean.2.1 hread
      · change (mapOutByEnv (simplifyAcyc env S.acyc).2 S.outWire S.outNeg).1 = .wire s at hout
        dsimp only [mapOutByEnv] at hout
        cases hres : resolveAWire (simplifyAcyc env S.acyc).2 S.outWire with
        | const _ => simp [hres] at hout
        | lit y neg =>
            simp only [hres] at hout; injection hout with hy; subst y
            cases how : S.outWire with
            | const _ => simp [how, resolveAWire] at hres
            | wire x =>
                simp only [how, resolveAWire] at hres
                have hxs : x ≠ s := fun h => hs_nout (h ▸ how)
                by_cases hxr : x ∈ acycReadSet S.acyc ∪ (S.acyc.map AcycGate.id).toFinset
                · exact hclean.2.2 x hxr hxs neg hres
                · have hnot_g : ∀ g ∈ S.acyc, g.id ≠ x := fun g hg heq =>
                    hxr (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨g, hg, heq⟩)))
                  rw [simplifyAcyc_env_unchanged _ S.acyc hnot_g] at hres
                  by_cases hxu : x = u
                  · subst hxu; simp [env] at hres
                  · simp only [env, Function.update_of_ne hxu, FairState.idEnv] at hres
                    injection hres with hx' _; exact hxs hx'
    have hI' : S'.I ≤ S.I := by
      refine Finset.card_le_card fun w hw => ?_
      rw [FairState.mem_unpairedUsed_iff] at hw ⊢
      rcases hw with ⟨hwp', hwnp', hwused'⟩
      have hwu_ne : w ≠ u := Finset.ne_of_mem_erase hwp'
      have hws_ne : w ≠ s := fun h => hs_nused (h ▸ hwused')
      have hwnp : w ∉ pairedSet S.pairs := by
        intro hm
        rcases mem_pairedSet_of_not_mem_eraseIdx idx hm hwnp' with h1 | h2
        · rcases hpair_eq with ⟨e1, _⟩ | ⟨e1, _⟩
          · exact hwu_ne (h1.trans e1)
          · exact hws_ne (h1.trans e1)
        · rcases hpair_eq with ⟨_, e2⟩ | ⟨_, e2⟩
          · exact hws_ne (h2.trans e2)
          · exact hwu_ne (h2.trans e2)
      exact ⟨Finset.mem_of_mem_erase hwp', hwnp, hused' w hwp' hwused'⟩
    have hp_card : S'.params.card + 1 = S.params.card := by
      change (S.params.erase u).card + 1 = S.params.card
      exact Finset.card_erase_add_one hu_par
    have hq_len : S'.pairs.length + 1 = S.pairs.length := by
      change (S.pairs.eraseIdx idx.val).length + 1 = S.pairs.length
      rw [List.length_eraseIdx_of_lt idx.isLt]; have := idx.isLt; omega
    have hact' : S'.activeDim = S.activeDim := by unfold FairState.activeDim; omega
    refine ⟨S', hcomp', by omega, Or.inl ⟨hact', ?_⟩⟩
    unfold FairState.pot4n8d; omega
  -- Helper for the PFXor branch when H becomes constant under `pr.p := pr.r + (pr.a + pr.b + 1)`
  have hxor_branch : ∀ (hH_c : ∃ c_H,
      simplifyOneGate (Function.update FairState.idEnv pr.p (.lit pr.r (z2ToBool (pr.a + pr.b + 1)))) H =
        .elim (.const c_H)),
      ∃ S' : FairState n, GoodStep4n8d f S S' := by
    intro hH_c
    let c : ZMod 2 := pr.a + pr.b + 1
    let S' := S.applyPFXor idx
    have hcomp' : S'.Computes f := S.applyPFXor_computes hcomp idx
    let env := Function.update FairState.idEnv pr.p (.lit pr.r (z2ToBool c))
    -- Note: pr.p is in acycReadSet S.acyc (at H), and env pr.p = .lit pr.r _!
    -- Wait: in `simplifyAcyc_elim_const_gate_clean`, we need no OTHER gate to read `pr.p` EITHER!
    -- Even better: for `w ≠ pr.r`, if `w = pr.p`, `pr.p` ONLY appears in H!
    -- Let's prove the 3 properties directly via induction on `S.acyc`, OR note `env` only differs at `pr.p`
    -- which never appears in any `g ≠ H`! So `simplifyAcyc env` on gates before `H` equals `simplifyAcyc idEnv`?
    -- Actually `simplifyAcyc_elim_const_gate_clean` only used `hother_no_r_env` for `g ≠ H` (and after `H`),
    -- NEVER on `H` itself! Wait: `hother_no_r_env` says `∀ w ∈ acycReadSet gs, w ≠ r → env w ≠ .lit r _`,
    -- which FAILS at `w = pr.p`!
    -- Let's replace `env` on `rest_after_H` — NO, even simpler: prove a 25-line direct lemma on `S.acyc`
    -- where BOTH `pr.p` AND `pr.r` appear ONLY in `H`!
    have hclean : (simplifyAcyc env S.acyc).1.length + 1 ≤ S.acyc.length ∧
        pr.r ∉ acycReadSet (simplifyAcyc env S.acyc).1 ∧
        (∀ w ∈ acycReadSet S.acyc ∪ (S.acyc.map AcycGate.id).toFinset,
          w ≠ pr.p → w ≠ pr.r → ∀ neg, (simplifyAcyc env S.acyc).2 w ≠ .lit pr.r neg) := by
      have hgen : ∀ (avail : Finset ℕ) (gs : List AcycGate),
          AcycValid avail gs → H ∈ gs →
          (∀ x, H.left = .wire x → x ∈ avail) → (∀ x, H.right = .wire x → x ∈ avail) →
          pr.p ∈ avail → pr.r ∈ avail →
          ∀ (e : ℕ → SymVal),
            (∀ g ∈ gs, e g.id = .lit g.id false) →
            (∀ g ∈ gs, g ≠ H → pr.p ∉ awireSet g.left ∧ pr.p ∉ awireSet g.right ∧
              pr.r ∉ awireSet g.left ∧ pr.r ∉ awireSet g.right) →
            (∀ w ∈ acycReadSet gs, w ≠ pr.p → w ≠ pr.r → ∀ neg, e w ≠ .lit pr.r neg) →
            (∃ c_H, simplifyOneGate e H = .elim (.const c_H)) →
            (simplifyAcyc e gs).1.length + 1 ≤ gs.length ∧
            pr.r ∉ acycReadSet (simplifyAcyc e gs).1 ∧
            (∀ w ∈ acycReadSet gs ∪ (gs.map AcycGate.id).toFinset,
              w ≠ pr.p → w ≠ pr.r → ∀ neg, (simplifyAcyc e gs).2 w ≠ .lit pr.r neg) := by
        intro avail gs
        induction gs generalizing avail with
        | nil => intro _ h; cases h
        | cons g rest ih =>
            intro hv hmem hHl hHr hpa hra e hbid hoth hne_e hHc
            rcases hv with ⟨hg_ni, hgl, hgr, hrest⟩
            have hgid_nr : ∀ g' ∈ rest, g'.id ≠ g.id :=
              fun g' hg' => acycValid_not_mem_rest_id hrest (Finset.mem_insert_self g.id avail) g' hg'
            rcases List.mem_cons.mp hmem with hHg | hH_rest
            · subst H
              rcases hHc with ⟨c_H, hstep⟩
              simp only [simplifyAcyc, hstep]
              let e' := Function.update e g.id (.const c_H)
              have hlen_le := simplifyAcyc_length_le e' rest
              have hpr_nr : pr.p ∉ acycReadSet rest ∧ pr.r ∉ acycReadSet rest := by
                constructor <;> intro hm <;>
                · obtain ⟨g', hg', hlr⟩ := mem_acycReadSet_iff_exists.mp hm
                  have hne_g' : g' ≠ g := fun eq => hgid_nr g' hg' (congrArg AcycGate.id eq)
                  have ho := hoth g' (List.mem_cons_of_mem g hg') hne_g'
                  rcases hlr with hl | hr
                  · first | exact ho.1 hl | exact ho.2.2.1 hl
                  · first | exact ho.2.1 hr | exact ho.2.2.2 hr
              have h12 := FairState.simplifyAcyc_readSet_subset_of_env
                (avail := insert g.id avail) (gs := rest) (env := e') (P := fun u => u ≠ pr.r) hrest
                (fun x hx u neg hxu => by
                  by_cases hxg : x = g.id
                  · subst hxg; simp [e'] at hxu
                  · simp only [e', Function.update_of_ne hxg] at hxu
                    intro hur; subst u
                    exact hne_e x (by simp [acycReadSet, hx])
                      (fun h => hpr_nr.1 (h ▸ hx)) (fun h => hpr_nr.2 (h ▸ hx)) neg hxu)
                (fun g' hg' u neg hgu => by
                  simp only [e', Function.update_of_ne (hgid_nr g' hg'),
                    hbid g' (List.mem_cons_of_mem g hg')] at hgu
                  injection hgu with hu _; subst hu
                  exact acycValid_not_mem_rest_id hrest (Finset.mem_insert_of_mem hra) g' hg')
              refine ⟨by change (simplifyAcyc e' rest).1.length + 1 ≤ (g :: rest).length; simp only [List.length_cons]; omega,
                fun hm => h12.1 pr.r hm (Finset.mem_insert_of_mem hra) rfl, ?_⟩
              intro w hw hwp hwr neg hres
              by_cases hwg : w = g.id
              · subst hwg; rw [simplifyAcyc_env_unchanged _ rest hgid_nr] at hres; simp at hres
              · by_cases hw_r : w ∈ acycReadSet rest ∪ (rest.map AcycGate.id).toFinset
                · exact h12.2 w hw_r pr.r neg hres (Finset.mem_insert_of_mem hra) rfl
                · have hng : ∀ g' ∈ rest, g'.id ≠ w := fun g' hg' eq =>
                    hw_r (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨g', hg', eq⟩)))
                  rw [simplifyAcyc_env_unchanged _ rest hng] at hres
                  simp only [Function.update_of_ne hwg] at hres
                  simp only [acycReadSet, List.map_cons, List.toFinset_cons, Finset.mem_union,
                    Finset.mem_insert] at hw
                  rcases hw with ((hwl | hwr') | hwrst) | (rfl | hwids)
                  · exact hne_e w (by simp [acycReadSet, hwl]) hwp hwr neg hres
                  · exact hne_e w (by simp [acycReadSet, hwr']) hwp hwr neg hres
                  · exact absurd (Finset.mem_union_left _ hwrst) hw_r
                  · exact absurd rfl hwg
                  · exact absurd (Finset.mem_union_right _ hwids) hw_r
            · have hg_ne_H : g ≠ H := fun eq => hgid_nr H hH_rest (congrArg AcycGate.id eq).symm
              have hno_g := hoth g List.mem_cons_self hg_ne_H
              have hread_not_r : ∀ aw, (aw = g.left ∨ aw = g.right) → ∀ neg, resolveAWire e aw ≠ .lit pr.r neg := by
                intro aw haw neg hres
                cases haw' : aw with
                | const _ => simp [haw', resolveAWire] at hres
                | wire x =>
                    simp only [haw', resolveAWire] at hres
                    have hxp : x ≠ pr.p := by
                      rcases haw with rfl | rfl
                      · intro h; exact hno_g.1 (by simp [haw', awireSet, h])
                      · intro h; exact hno_g.2.1 (by simp [haw', awireSet, h])
                    have hxr : x ≠ pr.r := by
                      rcases haw with rfl | rfl
                      · intro h; exact hno_g.2.2.1 (by simp [haw', awireSet, h])
                      · intro h; exact hno_g.2.2.2 (by simp [haw', awireSet, h])
                    have hxmem : x ∈ acycReadSet (g :: rest) := by
                      rcases haw with rfl | rfl <;> simp [acycReadSet, haw', awireSet]
                    exact hne_e x hxmem hxp hxr neg hres
              have hH_unch : ∀ sv, simplifyOneGate (Function.update e g.id sv) H = simplifyOneGate e H := by
                intro sv
                have hrl : resolveAWire (Function.update e g.id sv) H.left = resolveAWire e H.left := by
                  cases hl : H.left with
                  | const _ => rfl
                  | wire x =>
                      have hne_xg : x ≠ g.id := fun h => hg_ni (h ▸ hHl x hl)
                      simp [resolveAWire, Function.update_of_ne hne_xg]
                have hrr : resolveAWire (Function.update e g.id sv) H.right = resolveAWire e H.right := by
                  cases hr : H.right with
                  | const _ => rfl
                  | wire x =>
                      have hne_xg : x ≠ g.id := fun h => hg_ni (h ▸ hHr x hr)
                      simp [resolveAWire, Function.update_of_ne hne_xg]
                simp only [simplifyOneGate, hrl, hrr]
              have hbid_r : ∀ sv, ∀ g' ∈ rest, Function.update e g.id sv g'.id = .lit g'.id false := by
                intro sv g' hg'
                rw [Function.update_of_ne (hgid_nr g' hg')]
                exact hbid g' (List.mem_cons_of_mem g hg')
              simp only [simplifyAcyc]
              cases hstep : simplifyOneGate e g with
              | elim sv =>
                  have hsv_nr : ∀ neg, sv ≠ .lit pr.r neg := by
                    intro neg hsv
                    unfold simplifyOneGate at hstep
                    cases hl : resolveAWire e g.left with
                    | const a =>
                        cases hr : resolveAWire e g.right with
                        | const b => simp [hl, hr] at hstep; rw [← hstep] at hsv; cases hsv
                        | lit x nx =>
                            simp [hl, hr] at hstep; subst hstep
                            have h1 := symUnary_lit_eq hsv; rw [← h1] at hr; exact hread_not_r g.right (Or.inr rfl) nx hr
                    | lit x₁ nx₁ =>
                        cases hr : resolveAWire e g.right with
                        | const b =>
                            simp [hl, hr] at hstep; subst hstep
                            have h1 := symUnary_lit_eq hsv; rw [← h1] at hl; exact hread_not_r g.left (Or.inl rfl) nx₁ hl
                        | lit x₂ nx₂ =>
                            simp only [hl, hr] at hstep
                            split_ifs at hstep with hxx hessen hdep
                            · injection hstep with hstep; subst hstep
                              have h1 := symUnary_lit_eq hsv; rw [← h1] at hl; exact hread_not_r g.left (Or.inl rfl) nx₁ hl
                            · injection hstep with hstep; subst hstep
                              have h1 := symUnary_lit_eq hsv; rw [← h1] at hl; exact hread_not_r g.left (Or.inl rfl) nx₁ hl
                            · injection hstep with hstep; subst hstep
                              have h1 := symUnary_lit_eq hsv; rw [← h1] at hr; exact hread_not_r g.right (Or.inr rfl) nx₂ hr
                  have hih := ih (insert g.id avail) hrest hH_rest
                    (fun x hx => Finset.mem_insert_of_mem (hHl x hx))
                    (fun x hx => Finset.mem_insert_of_mem (hHr x hx))
                    (Finset.mem_insert_of_mem hpa) (Finset.mem_insert_of_mem hra)
                    (Function.update e g.id sv) (hbid_r sv)
                    (fun g' hg' => hoth g' (List.mem_cons_of_mem g hg'))
                    (fun w hw hwp hwr neg hwu => by
                      by_cases hwg : w = g.id
                      · subst hwg; simp only [Function.update_self] at hwu; exact hsv_nr neg hwu
                      · rw [Function.update_of_ne hwg] at hwu
                        exact hne_e w (by simp [acycReadSet, hw]) hwp hwr neg hwu)
                    (by rcases hHc with ⟨c_H, hc⟩; exact ⟨c_H, by rw [hH_unch, hc]⟩)
                  refine ⟨by simp only [List.length_cons]; omega, hih.2.1, ?_⟩
                  intro w hw hwp hwr neg hres
                  by_cases hwg : w = g.id
                  · subst hwg; rw [simplifyAcyc_env_unchanged _ rest hgid_nr, Function.update_self] at hres
                    exact hsv_nr neg hres
                  · by_cases hw_r : w ∈ acycReadSet rest ∪ (rest.map AcycGate.id).toFinset
                    · exact hih.2.2 w hw_r hwp hwr neg hres
                    · have hng : ∀ g' ∈ rest, g'.id ≠ w := fun g' hg' eq =>
                        hw_r (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨g', hg', eq⟩)))
                      rw [simplifyAcyc_env_unchanged _ rest hng, Function.update_of_ne hwg] at hres
                      simp only [acycReadSet, List.map_cons, List.toFinset_cons, Finset.mem_union,
                        Finset.mem_insert] at hw
                      rcases hw with ((hwl | hwr') | hwrst) | (rfl | hwids)
                      · exact hne_e w (by simp [acycReadSet, hwl]) hwp hwr neg hres
                      · exact hne_e w (by simp [acycReadSet, hwr']) hwp hwr neg hres
                      · exact absurd (Finset.mem_union_left _ hwrst) hw_r
                      · exact absurd rfl hwg
                      · exact absurd (Finset.mem_union_right _ hwids) hw_r
              | keep g' =>
                  obtain ⟨_, w₁, w₂, neg₁, neg₂, hrl, hrr, _, hgl', hgr', _, _⟩ :=
                    simplifyOneGate_keep_spec e g g' hstep
                  have hw1_ne : w₁ ≠ pr.r := fun h => hread_not_r g.left (Or.inl rfl) neg₁ (h ▸ hrl)
                  have hw2_ne : w₂ ≠ pr.r := fun h => hread_not_r g.right (Or.inr rfl) neg₂ (h ▸ hrr)
                  have hgid_ne : g.id ≠ pr.r := fun h => hg_ni (h ▸ hra)
                  have hih := ih (insert g.id avail) hrest hH_rest
                    (fun x hx => Finset.mem_insert_of_mem (hHl x hx))
                    (fun x hx => Finset.mem_insert_of_mem (hHr x hx))
                    (Finset.mem_insert_of_mem hpa) (Finset.mem_insert_of_mem hra)
                    (Function.update e g.id (.lit g.id false)) (hbid_r (.lit g.id false))
                    (fun g'' hg'' => hoth g'' (List.mem_cons_of_mem g hg''))
                    (fun w hw hwp hwr neg hwu => by
                      by_cases hwg : w = g.id
                      · subst hwg; simp only [Function.update_self] at hwu; injection hwu with h1 _; exact hgid_ne h1
                      · rw [Function.update_of_ne hwg] at hwu
                        exact hne_e w (by simp [acycReadSet, hw]) hwp hwr neg hwu)
                    (by rcases hHc with ⟨c_H, hc⟩; exact ⟨c_H, by rw [hH_unch, hc]⟩)
                  refine ⟨by simp only [List.length_cons]; omega, ?_, ?_⟩
                  · simp only [acycReadSet, hgl', hgr', awireSet, Finset.mem_union, Finset.mem_singleton]
                    rintro ((h1 | h2) | h3)
                    · exact hw1_ne h1.symm
                    · exact hw2_ne h2.symm
                    · exact hih.2.1 h3
                  · intro w hw hwp hwr neg hres
                    by_cases hwg : w = g.id
                    · subst hwg; rw [simplifyAcyc_env_unchanged _ rest hgid_nr, Function.update_self] at hres
                      injection hres with h1 _; exact hgid_ne h1
                    · by_cases hw_r : w ∈ acycReadSet rest ∪ (rest.map AcycGate.id).toFinset
                      · exact hih.2.2 w hw_r hwp hwr neg hres
                      · have hng : ∀ g'' ∈ rest, g''.id ≠ w := fun g'' hg'' eq =>
                          hw_r (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨g'', hg'', eq⟩)))
                        rw [simplifyAcyc_env_unchanged _ rest hng, Function.update_of_ne hwg] at hres
                        simp only [acycReadSet, List.map_cons, List.toFinset_cons, Finset.mem_union,
                          Finset.mem_insert] at hw
                        rcases hw with ((hwl | hwr') | hwrst) | (rfl | hwids)
                        · exact hne_e w (by simp [acycReadSet, hwl]) hwp hwr neg hres
                        · exact hne_e w (by simp [acycReadSet, hwr']) hwp hwr neg hres
                        · exact absurd (Finset.mem_union_left _ hwrst) hw_r
                        · exact absurd rfl hwg
                        · exact absurd (Finset.mem_union_right _ hwids) hw_r
      exact hgen (S.params ∪ S.auxs) S.acyc S.hAcyc hH hH_av_l hH_av_r
        (Finset.mem_union_left _ hp_par) (Finset.mem_union_left _ hr'_par) env
        (fun g hg => by
          have hne_g : g.id ≠ pr.p := acycValid_not_mem_rest_id S.hAcyc (Finset.mem_union_left _ hp_par) g hg
          simp [env, Function.update_of_ne hne_g, FairState.idEnv])
        (fun g hg hneH => ⟨(hp_other g hg hneH).1, (hp_other g hg hneH).2,
          (hr_other g hg hneH).1, (hr_other g hg hneH).2⟩)
        (fun w _ hwp hwr neg hwu => by
          simp only [env, Function.update_of_ne hwp, FairState.idEnv] at hwu
          injection hwu with h1 _; exact hwr h1)
        hH_c
    have hr_nused : ¬ S'.wireUsed pr.r := by
      rintro (⟨e', he', hre'⟩ | hread | hout)
      · rcases List.mem_map.mp he' with ⟨e, he, rfl⟩
        change pr.r ∈ (FairState.substAffEqLit pr.p pr.r c e).vars at hre'
        unfold FairState.substAffEqLit at hre'
        simp only [hp_eq0 e he, ite_false] at hre'
        exact hr_eq0 e he hre'
      · exact hclean.2.1 hread
      · change (mapOutByEnv (simplifyAcyc env S.acyc).2 S.outWire S.outNeg).1 = .wire pr.r at hout
        dsimp only [mapOutByEnv] at hout
        cases hres : resolveAWire (simplifyAcyc env S.acyc).2 S.outWire with
        | const _ => simp [hres] at hout
        | lit y neg =>
            simp only [hres] at hout; injection hout with hy; subst y
            cases how : S.outWire with
            | const _ => simp [how, resolveAWire] at hres
            | wire x =>
                simp only [how, resolveAWire] at hres
                have hxp : x ≠ pr.p := fun h => hp_nout (h ▸ how)
                have hxr : x ≠ pr.r := fun h => hr_nout (h ▸ how)
                by_cases hxr' : x ∈ acycReadSet S.acyc ∪ (S.acyc.map AcycGate.id).toFinset
                · exact hclean.2.2 x hxr' hxp hxr neg hres
                · have hng : ∀ g ∈ S.acyc, g.id ≠ x := fun g hg eq =>
                    hxr' (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨g, hg, eq⟩)))
                  rw [simplifyAcyc_env_unchanged _ S.acyc hng] at hres
                  simp only [env, Function.update_of_ne hxp, FairState.idEnv] at hres
                  injection hres with hx' _; exact hxr hx'
    have hI' : S'.I ≤ S.I := by
      refine Finset.card_le_card fun w hw => ?_
      rw [FairState.mem_unpairedUsed_iff] at hw ⊢
      rcases hw with ⟨hwp', hwnp', hwused'⟩
      have hwp : w ∈ S.params := Finset.mem_of_mem_erase hwp'
      have hwp_ne : w ≠ pr.p := Finset.ne_of_mem_erase hwp'
      have hwr_ne : w ≠ pr.r := fun h => hr_nused (h ▸ hwused')
      have hwnp : w ∉ pairedSet S.pairs := by
        intro hm
        rcases mem_pairedSet_of_not_mem_eraseIdx idx hm hwnp' with h1 | h2
        · exact hwp_ne h1
        · exact hwr_ne h2
      refine ⟨hwp, hwnp, ?_⟩
      rcases hwused' with ⟨e', he', hwe'⟩ | hread | hout
      · rcases List.mem_map.mp he' with ⟨e, he, rfl⟩
        rcases Finset.mem_insert.mp (FairState.substAffEqLit_vars_subset pr.p pr.r c e hne.symm hwe') with rfl | h2
        · exact absurd rfl hwr_ne
        · exact Or.inl ⟨e, he, Finset.mem_of_mem_erase h2⟩
      · have h12 := FairState.simplifyAcyc_readSet_subset_of_env
          (avail := S.params ∪ S.auxs) (gs := S.acyc) (env := env)
          (P := fun x => x = pr.r ∨ (x ∈ S.params → S.wireUsed x)) S.hAcyc
          (fun x hx u neg hxu => by
            by_cases hxp : x = pr.p
            · subst hxp; simp only [env, Function.update_self] at hxu; injection hxu with hu _; exact Or.inl hu.symm
            · simp only [env, Function.update_of_ne hxp, FairState.idEnv] at hxu
              injection hxu with hu _; subst hu; exact Or.inr fun _ => Or.inr (Or.inl hx))
          (fun g hg u neg hgu => by
            have hne_g : g.id ≠ pr.p := acycValid_not_mem_rest_id S.hAcyc (Finset.mem_union_left _ hp_par) g hg
            simp only [env, Function.update_of_ne hne_g, FairState.idEnv] at hgu
            injection hgu with hu _; subst hu
            exact Or.inr fun hgp => absurd (Finset.mem_union_left _ hgp)
              (fun hm => acycValid_not_mem_rest_id S.hAcyc hm g hg rfl))
        exact (h12.1 w hread (Finset.mem_union_left _ hwp)).resolve_left hwr_ne hwp
      · change (mapOutByEnv (simplifyAcyc env S.acyc).2 S.outWire S.outNeg).1 = .wire w at hout
        dsimp only [mapOutByEnv] at hout
        cases hres : resolveAWire (simplifyAcyc env S.acyc).2 S.outWire with
        | const _ => simp [hres] at hout
        | lit y neg =>
            simp only [hres] at hout; injection hout with hy; subst y
            cases how : S.outWire with
            | const _ => simp [how, resolveAWire] at hres
            | wire x =>
                simp only [how, resolveAWire] at hres
                by_cases hxr' : x ∈ acycReadSet S.acyc ∪ (S.acyc.map AcycGate.id).toFinset
                · have h12 := FairState.simplifyAcyc_readSet_subset_of_env
                    (avail := S.params ∪ S.auxs) (gs := S.acyc) (env := env)
                    (P := fun u => u = pr.r ∨ (u ∈ S.params → S.wireUsed u)) S.hAcyc
                    (fun z hz u neg' hzu => by
                      by_cases hzp : z = pr.p
                      · subst hzp; simp only [env, Function.update_self] at hzu; injection hzu with hu _; exact Or.inl hu.symm
                      · simp only [env, Function.update_of_ne hzp, FairState.idEnv] at hzu
                        injection hzu with hu _; subst hu; exact Or.inr fun _ => Or.inr (Or.inl hz))
                    (fun g hg u neg' hgu => by
                      have hne_g : g.id ≠ pr.p := acycValid_not_mem_rest_id S.hAcyc (Finset.mem_union_left _ hp_par) g hg
                      simp only [env, Function.update_of_ne hne_g, FairState.idEnv] at hgu
                      injection hgu with hu _; subst hu
                      exact Or.inr fun hgp => absurd (Finset.mem_union_left _ hgp)
                        (fun hm => acycValid_not_mem_rest_id S.hAcyc hm g hg rfl))
                  exact (h12.2 x hxr' w neg hres (Finset.mem_union_left _ hwp)).resolve_left hwr_ne hwp
                · have hng : ∀ g ∈ S.acyc, g.id ≠ x := fun g hg eq =>
                    hxr' (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨g, hg, eq⟩)))
                  rw [simplifyAcyc_env_unchanged _ S.acyc hng] at hres
                  by_cases hxp : x = pr.p
                  · subst hxp; simp only [env, Function.update_self] at hres; injection hres with hw' _
                    exact absurd hw'.symm hwr_ne
                  · simp only [env, Function.update_of_ne hxp, FairState.idEnv] at hres
                    injection hres with hw' _; subst hw'; exact Or.inr (Or.inr how)
    have hsz' : S'.size + 1 ≤ S.size := by
      have hlen : S'.acyc.length + 1 ≤ S.acyc.length := hclean.1
      have heq : S'.eqs.length = S.eqs.length := by simp [S', FairState.applyPFXor]
      unfold FairState.size; omega
    have hp_card : S'.params.card + 1 = S.params.card := by
      change (S.params.erase pr.p).card + 1 = S.params.card
      exact Finset.card_erase_add_one hp_par
    have hq_len : S'.pairs.length + 1 = S.pairs.length := by
      change (S.pairs.eraseIdx idx.val).length + 1 = S.pairs.length
      rw [List.length_eraseIdx_of_lt idx.isLt]; have := idx.isLt; omega
    have hact' : S'.activeDim = S.activeDim := by unfold FairState.activeDim; omega
    refine ⟨S', hcomp', by omega, Or.inl ⟨hact', ?_⟩⟩
    unfold FairState.pot4n8d; omega
  -- Now dispatch using b2Op_pair_collapse on H.op!
  have hz2c : z2ToBool (pr.a + pr.b + 1) = xor (z2ToBool pr.a) (xor (z2ToBool pr.b) true) := by
    rw [z2ToBool_add, z2ToBool_add]; change xor (xor (z2ToBool pr.a) (z2ToBool pr.b)) true = _
    cases z2ToBool pr.a <;> cases z2ToBool pr.b <;> rfl
  rcases hH_lr with ⟨hHl, hHr⟩ | ⟨hHl, hHr⟩
  · rcases FairState.b2Op_pair_collapse H.op (z2ToBool pr.a) (z2ToBool pr.b) with h1 | h2 | h3
    · refine hconst_branch pr.p pr.r pr.a hp_par hr'_par hne hval_p'
        (FairState.inPairZeroSet_eraseIdx_const S.hPairs idx hcase' hp_ni') (Or.inl ⟨rfl, rfl⟩)
        hr_eq0 hr_nout hr_other ⟨H.op (z2ToBool pr.a) false, ?_⟩
      exact FairState.simplifyOneGate_left_const_elim _ H pr.p (z2ToBool pr.a) (H.op (z2ToBool pr.a) false)
        hHl (Function.update_self _ _ _) h1
    · refine hconst_branch pr.r pr.p pr.b hr'_par hp_par hne.symm hval_r'
        (FairState.inPairZeroSet_eraseIdx_const S.hPairs idx hcase'.symm hr'_ni') (Or.inr ⟨rfl, rfl⟩)
        hp_eq0 hp_nout hp_other ⟨H.op false (z2ToBool pr.b), ?_⟩
      exact FairState.simplifyOneGate_right_const_elim _ H pr.r (z2ToBool pr.b) (H.op false (z2ToBool pr.b))
        hHr (Function.update_self _ _ _) h2
    · refine hxor_branch ⟨H.op (xor (z2ToBool pr.a) (xor (z2ToBool pr.b) true)) false, ?_⟩
      unfold simplifyOneGate
      have hrl : resolveAWire (Function.update FairState.idEnv pr.p (.lit pr.r (z2ToBool (pr.a + pr.b + 1)))) H.left =
          .lit pr.r (z2ToBool (pr.a + pr.b + 1)) := by
        rw [hHl, resolveAWire, Function.update_self]
      have hrr : resolveAWire (Function.update FairState.idEnv pr.p (.lit pr.r (z2ToBool (pr.a + pr.b + 1)))) H.right =
          .lit pr.r false := by
        rw [hHr, resolveAWire, Function.update_of_ne hne.symm, FairState.idEnv]
      rw [hrl, hrr]; simp only [ite_true]
      congr 1; unfold symUnary
      have hf : ∀ y, H.op y (z2ToBool (pr.a + pr.b + 1) ^^ (false ^^ y)) =
          H.op (xor (z2ToBool pr.a) (xor (z2ToBool pr.b) true)) false := by
        intro y
        have harg : (z2ToBool (pr.a + pr.b + 1) ^^ (false ^^ y)) =
            xor y (xor (z2ToBool pr.a) (xor (z2ToBool pr.b) true)) := by
          rw [hz2c]; cases y <;> cases z2ToBool pr.a <;> cases z2ToBool pr.b <;> rfl
        have hy_swap := h3 (xor y (xor (z2ToBool pr.a) (xor (z2ToBool pr.b) true)))
        have hsimp : xor (xor y (xor (z2ToBool pr.a) (xor (z2ToBool pr.b) true)))
            (xor (z2ToBool pr.a) (xor (z2ToBool pr.b) true)) = y := by
          cases y <;> cases z2ToBool pr.a <;> cases z2ToBool pr.b <;> rfl
        rw [harg, ← hy_swap, hsimp]
      dsimp only; rw [hf _, hf _]; simp
  · rcases FairState.b2Op_pair_collapse (fun x y => H.op y x) (z2ToBool pr.a) (z2ToBool pr.b) with h1 | h2 | h3
    · refine hconst_branch pr.p pr.r pr.a hp_par hr'_par hne hval_p'
        (FairState.inPairZeroSet_eraseIdx_const S.hPairs idx hcase' hp_ni') (Or.inl ⟨rfl, rfl⟩)
        hr_eq0 hr_nout hr_other ⟨H.op false (z2ToBool pr.a), ?_⟩
      exact FairState.simplifyOneGate_right_const_elim _ H pr.p (z2ToBool pr.a) (H.op false (z2ToBool pr.a))
        hHr (Function.update_self _ _ _) h1
    · refine hconst_branch pr.r pr.p pr.b hr'_par hp_par hne.symm hval_r'
        (FairState.inPairZeroSet_eraseIdx_const S.hPairs idx hcase'.symm hr'_ni') (Or.inr ⟨rfl, rfl⟩)
        hp_eq0 hp_nout hp_other ⟨H.op (z2ToBool pr.b) false, ?_⟩
      exact FairState.simplifyOneGate_left_const_elim _ H pr.r (z2ToBool pr.b) (H.op (z2ToBool pr.b) false)
        hHl (Function.update_self _ _ _) h2
    · refine hxor_branch ⟨H.op false (xor (z2ToBool pr.a) (xor (z2ToBool pr.b) true)), ?_⟩
      unfold simplifyOneGate
      have hrl : resolveAWire (Function.update FairState.idEnv pr.p (.lit pr.r (z2ToBool (pr.a + pr.b + 1)))) H.left =
          .lit pr.r false := by
        rw [hHl, resolveAWire, Function.update_of_ne hne.symm, FairState.idEnv]
      have hrr : resolveAWire (Function.update FairState.idEnv pr.p (.lit pr.r (z2ToBool (pr.a + pr.b + 1)))) H.right =
          .lit pr.r (z2ToBool (pr.a + pr.b + 1)) := by
        rw [hHr, resolveAWire, Function.update_self]
      rw [hrl, hrr]; simp only [ite_true]
      congr 1; unfold symUnary
      have hf : ∀ y, H.op y (false ^^ (z2ToBool (pr.a + pr.b + 1) ^^ y)) =
          H.op false (xor (z2ToBool pr.a) (xor (z2ToBool pr.b) true)) := by
        intro y
        have harg : (false ^^ (z2ToBool (pr.a + pr.b + 1) ^^ y)) =
            xor y (xor (z2ToBool pr.a) (xor (z2ToBool pr.b) true)) := by
          rw [hz2c]; cases y <;> cases z2ToBool pr.a <;> cases z2ToBool pr.b <;> rfl
        rw [harg]; exact h3 y
      dsimp only; rw [hf _, hf _]; simp

/-- **Case 3:** Some paired parameter `p ∈ pairedSet S.pairs` has unique child `S.eqs[i]`, while
its partner `r` has a DISTINCT unique child `H_r` (in `acyc` or `eqs[k]`, `k ≠ i`).
Fix `r := b` (deleting `H_r`, `-1` size), then `applyD4 p` deletes `S.eqs[i]` (`-1` size):
`Δa = 0, Δq = -1, ΔI ≤ +1, Δs ≤ -2 ⇒ ΔW ≤ 0`! -/
theorem step4n8d_case3 {n d : ℕ} {f : (Fin n → Bool) → Bool}
    (hf : IsAffineDisperser f d) (S : FairState n) (hcomp : S.Computes f)
    (hnorm : S.IsNormalized) (hd : d < S.activeDim)
    (p : ℕ) (hp : p ∈ pairedSet S.pairs) (i : Fin S.eqs.length) (hp_in : p ∈ (S.eqs[i]).vars)
    (hdeg_all : ∀ w ∈ pairedSet S.pairs, eqCount w S.eqs + acycReadCount w S.acyc = 1)
    (hno_c2 : ∀ (j : Fin S.pairs.length) (k : Fin S.eqs.length),
      ¬((S.pairs[j]).p ∈ (S.eqs[k]).vars ∧ (S.pairs[j]).r ∈ (S.eqs[k]).vars)) :
    ∃ S' : FairState n, GoodStep4n8d f S S' := by
  obtain ⟨idx, r, a, b, hp_par, hr_par, hne, hp_ni, hr_ni, _, hval_r, _, hcase⟩ :=
    FairState.findPairPartner S.hPairs hp
  have hr_pair : r ∈ pairedSet S.pairs := by
    rcases hcase with ⟨_, h2, _, _⟩ | ⟨h1, _, _, _⟩
    · exact h2 ▸ mem_pairedSet_r_of_mem (List.getElem_mem idx.isLt)
    · exact h1 ▸ mem_pairedSet_of_mem (List.getElem_mem idx.isLt)
  have hp_deg := hdeg_all p hp
  have hr_deg := hdeg_all r hr_pair
  have hp_eq1 : eqCount p S.eqs = 1 := by
    have := eqCount_pos_iff.mpr ⟨i, hp_in⟩; omega
  have hp_nread : p ∉ acycReadSet S.acyc := fun m => by
    have := acycReadCount_pos_iff.mpr m; omega
  have hr_not_i : r ∉ (S.eqs[i]).vars := by
    intro hri
    rcases hcase with ⟨h1, h2, _, _⟩ | ⟨h1, h2, _, _⟩
    · exact hno_c2 idx i ⟨h1.symm ▸ hp_in, h2.symm ▸ hri⟩
    · exact hno_c2 idx i ⟨h1.symm ▸ hri, h2.symm ▸ hp_in⟩
  let S₁ := S.applySubstConst r hr_par b (S.pairs.eraseIdx idx.val) hval_r
  have hpair_emb : ∀ u', inPairZeroSet (S.pairs.eraseIdx idx.val) u' →
      inPairZeroSet S.pairs (Function.update u' r b) :=
    FairState.inPairZeroSet_eraseIdx_const S.hPairs idx hcase.symm hr_ni
  obtain ⟨h1c, h1eqlen, h1acyc, h1used, h1cards⟩ :=
    S.applySubstConst_spec hcomp r hr_par b (S.pairs.eraseIdx idx.val) hval_r hpair_emb
  have h1eqlen' : S₁.eqs.length = S.eqs.length := h1eqlen
  have h1acyc' : acycReadCount r S.acyc + S₁.acyc.length ≤ S.acyc.length := h1acyc
  have h1pcard : S₁.params.card + 1 = S.params.card := by
    change (S.params.erase r).card + 1 = S.params.card
    exact Finset.card_erase_add_one hr_par
  have h1qlen : S₁.pairs.length + 1 = S.pairs.length := by
    change (S.pairs.eraseIdx idx.val).length + 1 = S.pairs.length
    rw [List.length_eraseIdx_of_lt idx.isLt]; have := idx.isLt; omega
  have hle_pq := S.pairs_le_params
  have h1act : S₁.activeDim = S.activeDim := by unfold FairState.activeDim; omega
  have h1I : S₁.I ≤ S.I + 1 := by
    have hsub : S₁.unpairedUsed ⊆ insert p S.unpairedUsed := by
      intro w hw
      rw [FairState.mem_unpairedUsed_iff] at hw
      rcases hw with ⟨hwp1, hwnp1, hwused1⟩
      by_cases hwp' : w = p
      · exact hwp' ▸ Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem ((FairState.mem_unpairedUsed_iff S).mpr ?_)
        have hwr_ne : w ≠ r := Finset.ne_of_mem_erase hwp1
        have hwnp : w ∉ pairedSet S.pairs := by
          intro hm
          rcases mem_pairedSet_of_not_mem_eraseIdx idx hm hwnp1 with h1 | h2
          · rcases hcase with ⟨e1, _, _, _⟩ | ⟨e1, _, _, _⟩ <;> simp_all
          · rcases hcase with ⟨_, e2, _, _⟩ | ⟨_, e2, _, _⟩ <;> simp_all
        exact ⟨Finset.mem_of_mem_erase hwp1, hwnp, h1used w hwp1 hwused1⟩
    calc S₁.I ≤ (insert p S.unpairedUsed).card := Finset.card_le_card hsub
      _ ≤ S.unpairedUsed.card + 1 := Finset.card_insert_le _ _
  have hp_par1 : p ∈ S₁.params := Finset.mem_erase.mpr ⟨hne, hp_par⟩
  have hp_nread1 : p ∉ acycReadSet S₁.acyc := by
    intro hmem
    have h12 := FairState.simplifyAcyc_readSet_subset_of_env
      (avail := S.params ∪ S.auxs) (gs := S.acyc)
      (env := Function.update FairState.idEnv r (.const (z2ToBool b)))
      (P := fun x => x ≠ p) S.hAcyc
      (fun x hx u neg hxu => by
        by_cases hxr : x = r
        · subst hxr; simp at hxu
        · simp only [Function.update_of_ne hxr, FairState.idEnv] at hxu
          injection hxu with hu _; subst hu; intro h; exact hp_nread (h ▸ hx))
      (fun g hg u neg hgu => by
        have hne_g : g.id ≠ r := acycValid_not_mem_rest_id S.hAcyc (Finset.mem_union_left _ hr_par) g hg
        simp only [Function.update_of_ne hne_g, FairState.idEnv] at hgu
        injection hgu with hu _; subst hu
        exact acycValid_not_mem_rest_id S.hAcyc (Finset.mem_union_left _ hp_par) g hg)
    exact h12.1 p hmem (Finset.mem_union_left _ hp_par) rfl
  have hp_eq1_iff : ∀ j : Fin S.eqs.length,
      p ∈ (S₁.eqs[j.val]'(h1eqlen'.symm ▸ j.isLt)).vars ↔ p ∈ (S.eqs[j]).vars := by
    intro j
    have hget : S₁.eqs[j.val]'(h1eqlen'.symm ▸ j.isLt) = FairState.substAffEqConst r b (S.eqs[j]) := by
      dsimp only [S₁, FairState.applySubstConst]
      exact List.getElem_map (f := FairState.substAffEqConst r b)
    rw [hget]; unfold FairState.substAffEqConst
    split_ifs <;> simp [Finset.mem_erase, hne]
  have h1ns : ¬ S₁.IsSimpleOutput := fun hs => S₁.simple_output_contradiction hf h1c hs (h1act.symm ▸ hd)
  have hp_nout1 : S₁.outWire ≠ .wire p := S₁.param_not_out_of_not_simple h1ns hp_par1
  -- Split on whether r's unique child was in acyc or in eqs[k] (k ≠ i)!
  by_cases hr_ac : acycReadCount r S.acyc = 1
  · -- Subcase 3a: r was in acyc ⇒ S₁.size + 1 ≤ S.size; apply D4 on p directly in S₁!
    let i1 : Fin S₁.eqs.length := ⟨i.val, h1eqlen'.symm ▸ i.isLt⟩
    have hp_in1 : p ∈ (S₁.eqs[i1]).vars := (hp_eq1_iff i).mpr hp_in
    have hp_only1 : ∀ j : Fin S₁.eqs.length, j ≠ i1 → p ∉ (S₁.eqs[j]).vars := by
      intro j hji hmem
      let j0 : Fin S.eqs.length := ⟨j.val, h1eqlen' ▸ j.isLt⟩
      have hmem' : p ∈ (S₁.eqs[j0.val]'(h1eqlen'.symm ▸ j0.isLt)).vars := hmem
      have hmem0 : p ∈ (S.eqs[j0]).vars := (hp_eq1_iff j0).mp hmem'
      have hval : j0.val = i.val := congrArg Fin.val (eqCount_eq_one_unique hp_eq1 j0 i hmem0 hp_in)
      exact hji (Fin.ext hval)
    obtain ⟨S₂, h2c, h2sz, h2pairs, h2act, h2I⟩ :=
      S₁.applyD4 p hp_par1 hp_ni i1 hp_in1 hp_only1 hp_nread1 hp_nout1
    have h1sz : S₁.size + 1 ≤ S.size := by unfold FairState.size; omega
    have h2pcard : S₂.params.card = S₁.params.card := by
      have hle2 := S₂.pairs_le_params
      have hle1 := S₁.pairs_le_params
      unfold FairState.activeDim at h2act; rw [h2pairs] at h2act hle2; omega
    refine ⟨S₂, h2c f h1c, by omega, Or.inl ⟨h2act.trans h1act, ?_⟩⟩
    unfold FairState.pot4n8d; rw [h2pairs]; omega
  · -- Subcase 3b: r was in eqs[k] (k ≠ i) ⇒ apply D3 on k in S₁, then D4 on p in S₂!
    have hr_eq1 : 0 < eqCount r S.eqs := by omega
    obtain ⟨k, hk_in⟩ := eqCount_pos_iff.mp hr_eq1
    have hki : k ≠ i := fun h => hr_not_i (h ▸ hk_in)
    let k1 : Fin S₁.eqs.length := ⟨k.val, h1eqlen'.symm ▸ k.isLt⟩
    let i1 : Fin S₁.eqs.length := ⟨i.val, h1eqlen'.symm ▸ i.isLt⟩
    have hi1_ne_k1 : i1 ≠ k1 := fun h => hki (Fin.ext (congrArg Fin.val h).symm)
    have hp_not_k1 : p ∉ (S₁.eqs[k1]).vars := fun m =>
      hki (eqCount_eq_one_unique hp_eq1 k i ((hp_eq1_iff k).mp m) hp_in)
    have hwt_k1 : (S₁.eqs[k1]).vars.card ≤ 2 := by
      have hc : (S₁.eqs[k1]).vars.card =
          if r ∈ (S.eqs[k]).vars then (S.eqs[k]).vars.card - 1 else (S.eqs[k]).vars.card := h1cards k
      have h3 : (S.eqs[k]).vars.card = 3 := hnorm.2.1 (S.eqs[k]) (List.getElem_mem k.isLt)
      rw [hc]; simp only [hk_in, ite_true, h3]; omega
    obtain ⟨S₂, h2c, h2par, h2pairs, h2act, _, _, h2sz, h2I, h2map, h2nread, _, _, h2uniq⟩ :=
      S₁.applyD3 k1 hwt_k1
    obtain ⟨e', he', _, he'_iff⟩ := h2map i1 hi1_ne_k1
    have hp_in_e' : p ∈ e'.vars := (he'_iff p hp_not_k1).mpr ((hp_eq1_iff i).mpr hp_in)
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp he'
    let m2 : Fin S₂.eqs.length := ⟨m, hm⟩
    have hp_uniq1 : ∀ j₁ j₂ : Fin S₁.eqs.length, p ∈ (S₁.eqs[j₁]).vars → p ∈ (S₁.eqs[j₂]).vars → j₁ = j₂ := by
      intro j₁ j₂ h₁ h₂
      let j₁' : Fin S.eqs.length := ⟨j₁.val, h1eqlen' ▸ j₁.isLt⟩
      let j₂' : Fin S.eqs.length := ⟨j₂.val, h1eqlen' ▸ j₂.isLt⟩
      have h₁' : p ∈ (S₁.eqs[j₁'.val]'(h1eqlen'.symm ▸ j₁'.isLt)).vars := h₁
      have h₂' : p ∈ (S₁.eqs[j₂'.val]'(h1eqlen'.symm ▸ j₂'.isLt)).vars := h₂
      have hval : j₁'.val = j₂'.val := congrArg Fin.val (eqCount_eq_one_unique hp_eq1 j₁' j₂' ((hp_eq1_iff j₁').mp h₁') ((hp_eq1_iff j₂').mp h₂'))
      exact Fin.ext hval
    have hp_only2 : ∀ m' : Fin S₂.eqs.length, m' ≠ m2 → p ∉ (S₂.eqs[m']).vars :=
      fun m' hne' hm' => hne' (h2uniq p hp_not_k1 hp_uniq1 m' m2 hm' hp_in_e')
    obtain ⟨hp_nread2, hp_nout2⟩ := h2nread p hp_par1 hp_not_k1 hp_nread1 hp_nout1
    have hp_par2 : p ∈ S₂.params := h2par.symm ▸ hp_par1
    have hp_ni2 : p ∉ pairedSet S₂.pairs := h2pairs.symm ▸ hp_ni
    obtain ⟨S₃, h3c, h3sz, h3pairs, h3act, h3I⟩ :=
      S₂.applyD4 p hp_par2 hp_ni2 m2 hp_in_e' hp_only2 hp_nread2 hp_nout2
    have h1sz : S₁.size ≤ S.size := by unfold FairState.size; omega
    have h3pcard : S₃.params.card = S₂.params.card := by
      have hle3 := S₃.pairs_le_params
      have hle2 := S₂.pairs_le_params
      unfold FairState.activeDim at h3act; rw [h3pairs] at h3act hle3; omega
    refine ⟨S₃, h3c f (h2c f h1c), by rw [h3pcard, h2par]; omega,
      Or.inl ⟨(h3act.trans h2act).trans h1act, ?_⟩⟩
    unfold FairState.pot4n8d; rw [h3pairs, h2pairs]; omega

/-- **Case 4:** Head `AND`-type gate `g` has BOTH inputs `w₁, w₂ ∈ S₂.params` UNPAIRED!
`PC(w₁, a₁; w₂, a₂)` + `elimHeadAcyc(.const c₀)`: `Δa = -1, Δs ≤ -2, Δq = +1, ΔI ≤ -2 ⇒ ΔW ≤ -8`! -/
theorem step4n8d_case4 {n : ℕ} {f : (Fin n → Bool) → Bool}
    (S₂ : FairState n) (h2c : S₂.Computes f) (h2norm : S₂.IsNormalized) (h2ns : ¬ S₂.IsSimpleOutput)
    (g : AcycGate) (rest : List AcycGate) (h2acyc : S₂.acyc = g :: rest)
    (w₁ w₂ : ℕ) (hgl : g.left = .wire w₁) (hgr : g.right = .wire w₂) (hne : w₁ ≠ w₂)
    (hand : isAndTypeB2Op g.op = true)
    (hw1_p : w₁ ∈ S₂.params) (hw2_p : w₂ ∈ S₂.params)
    (hw1_np : w₁ ∉ pairedSet S₂.pairs) (hw2_np : w₂ ∉ pairedSet S₂.pairs) :
    ∃ S' : FairState n, GoodStep4n8d f S₂ S' := by
  obtain ⟨a₁, a₂, c₀, hann₁, hann₂, _⟩ := FairState.isAndTypeB2Op_spec g.op hand
  have hg_nout : S₂.outWire ≠ .wire g.id := S₂.head_not_out_of_not_simple h2ns h2acyc
  have hg_in_rest : g.id ∈ acycReadSet rest := by
    refine (h2acyc ▸ h2norm.1).1.resolve_left ?_
    intro ho; apply hg_nout
    cases how : S₂.outWire <;> simp [FairState.outIdOf, how] at ho; subst ho; rfl
  have hw1_unp : w₁ ∈ S₂.unpairedUsed := (FairState.mem_unpairedUsed_iff S₂).mpr
    ⟨hw1_p, hw1_np, Or.inr (Or.inl (by rw [h2acyc]; simp [acycReadSet, hgl, awireSet]))⟩
  have hw2_unp : w₂ ∈ S₂.unpairedUsed := (FairState.mem_unpairedUsed_iff S₂).mpr
    ⟨hw2_p, hw2_np, Or.inr (Or.inl (by rw [h2acyc]; simp [acycReadSet, hgr, awireSet]))⟩
  let S₃ := S₂.applyPC w₁ w₂ (boolToZ2 a₁) (boolToZ2 a₂) hw1_p hw2_p hne hw1_np hw2_np
  obtain ⟨h3c, h3sz, h3q, h3act, h3unp⟩ :=
    S₂.applyPC_spec h2c w₁ w₂ (boolToZ2 a₁) (boolToZ2 a₂) hw1_p hw2_p hne hw1_np hw2_np
  have heval_g : ∀ u, inPairZeroSet S₃.pairs u →
      g.op (evalAWire (fun w => z2ToBool (solAuxVal S₃.hDisjPA S₃.hEqs u w)) g.left)
           (evalAWire (fun w => z2ToBool (solAuxVal S₃.hDisjPA S₃.hEqs u w)) g.right) =
      (SymVal.const c₀).eval (fun w => z2ToBool (solAuxVal S₃.hDisjPA S₃.hEqs u w)) := by
    intro u hu
    have hpair := hu ⟨w₁, boolToZ2 a₁, w₂, boolToZ2 a₂⟩ List.mem_cons_self
    have h1 := solAuxVal_param S₃.hDisjPA S₃.hEqs u hw1_p
    have h2 := solAuxVal_param S₃.hDisjPA S₃.hEqs u hw2_p
    simp only [hgl, hgr, evalAWire, h1, h2, SymVal.eval]
    have hor : u w₁ + boolToZ2 a₁ = 0 ∨ u w₂ + boolToZ2 a₂ = 0 := mul_eq_zero.mp hpair
    rcases hor with hl | hr
    · have hu1 : u w₁ = boolToZ2 a₁ := by
        have := congrArg (· + boolToZ2 a₁) hl; simpa [add_assoc, z2_add_self] using this
      rw [hu1, z2ToBool_boolToZ2]; exact hann₁ _
    · have hu2 : u w₂ = boolToZ2 a₂ := by
        have := congrArg (· + boolToZ2 a₂) hr; simpa [add_assoc, z2_add_self] using this
      rw [hu2, z2ToBool_boolToZ2]; exact hann₂ _
  let S₄ := S₃.elimHeadAcyc g rest h2acyc (.const c₀) (fun _ _ h => by cases h)
  have h4c : S₄.Computes f := S₃.elimHeadAcyc_computes h3c g rest h2acyc (.const c₀) (fun _ _ h => by cases h) heval_g
  have h4I_le : S₄.I ≤ S₃.I := S₃.elimHeadAcyc_I_le g rest h2acyc (.const c₀) (fun _ _ h => by cases h) (fun _ _ h => by cases h)
  have h3I : S₃.I + 2 = S₂.I := by
    change S₃.unpairedUsed.card + 2 = S₂.unpairedUsed.card
    rw [h3unp]
    have hw2_er : w₂ ∈ S₂.unpairedUsed.erase w₁ := Finset.mem_erase.mpr ⟨hne.symm, hw2_unp⟩
    have h1 := Finset.card_erase_add_one hw2_er
    have h2 := Finset.card_erase_add_one hw1_unp
    omega
  have h4acyc : S₄.acyc.length + 2 ≤ S₂.acyc.length := by
    have hv_rest : AcycValid (insert g.id (S₂.params ∪ S₂.auxs)) rest := (h2acyc ▸ S₂.hAcyc).2.2.2
    have hng : ∀ g' ∈ rest, g'.id ≠ g.id :=
      fun g' hg' => acycValid_not_mem_rest_id hv_rest (Finset.mem_insert_self g.id _) g' hg'
    have hrc := FairState.simplifyAcyc_elim_ge_readCount (Function.update FairState.idEnv g.id (.const c₀))
      rest g.id c₀ (Function.update_self _ _ _) hng
    have hpos : 0 < acycReadCount g.id rest := acycReadCount_pos_iff.mpr hg_in_rest
    change (simplifyAcyc (Function.update FairState.idEnv g.id (.const c₀)) rest).1.length + 2 ≤ S₂.acyc.length
    rw [h2acyc, List.length_cons]; omega
  have h4sz : S₄.size + 2 ≤ S₂.size := by
    change S₂.eqs.length + S₄.acyc.length + 2 ≤ S₂.eqs.length + S₂.acyc.length; omega
  refine ⟨S₄, h4c, by change S₂.params.card + S₄.size < S₂.params.card + S₂.size; omega,
    Or.inr ⟨h3act, ?_⟩⟩
  have h3q' : S₃.pairs.length = S₂.pairs.length + 1 := h3q
  unfold FairState.pot4n8d
  change S₄.size + 2 * S₃.pairs.length + 4 * S₄.I + 8 ≤ S₂.size + 2 * S₂.pairs.length + 4 * S₂.I
  omega

/-- **Case 5 (`k = 1`):** One input `x` of head `AND`-type gate `g` is unpaired, the other `y` is
paired with `r`. Fix `K = {x, r}` to `(a_x, b_r)` in ONE pass: collision on `{g.id, r}` deletes
`≥ 3` acyc gates, `y` becomes unused, `Δa = -1, Δs ≤ -3, Δq = -1, ΔI ≤ -1 ⇒ ΔW ≤ -9 ≤ -8`! -/
theorem step4n8d_case5_k1 {n d : ℕ} {f : (Fin n → Bool) → Bool}
    (hf : IsAffineDisperser f d) (S₂ : FairState n) (h2c : S₂.Computes f)
    (h2norm : S₂.IsNormalized) (hd : d < S₂.activeDim)
    (g : AcycGate) (rest : List AcycGate) (h2acyc : S₂.acyc = g :: rest)
    (x y : ℕ) (hxy : x ≠ y) (hglr : (g.left = .wire x ∧ g.right = .wire y) ∨ (g.left = .wire y ∧ g.right = .wire x))
    (ax c₀ : Bool)
    (hhead_ax : ∀ env : ℕ → SymVal, env x = .const ax → simplifyOneGate env g = .elim (.const c₀))
    (hx_p : x ∈ S₂.params) (hy_p : y ∈ S₂.params)
    (hx_np : x ∉ pairedSet S₂.pairs) (hy_pair : y ∈ pairedSet S₂.pairs)
    (hpair_eq0 : ∀ w ∈ pairedSet S₂.pairs, eqCount w S₂.eqs = 0)
    (hpair_ac1 : ∀ w ∈ pairedSet S₂.pairs, acycReadCount w S₂.acyc = 1) :
    ∃ S' : FairState n, GoodStep4n8d f S₂ S' := by
  have h2ns : ¬ S₂.IsSimpleOutput := fun hs => S₂.simple_output_contradiction hf h2c hs hd
  have hg_nout : S₂.outWire ≠ .wire g.id := S₂.head_not_out_of_not_simple h2ns h2acyc
  have hy_nout : S₂.outWire ≠ .wire y := S₂.param_not_out_of_not_simple h2ns hy_p
  have hg_in_rest : g.id ∈ acycReadSet rest := by
    refine (h2acyc ▸ h2norm.1).1.resolve_left ?_
    intro ho; apply hg_nout
    cases how : S₂.outWire <;> simp [FairState.outIdOf, how] at ho; subst ho; rfl
  obtain ⟨idx, r, ay, br, _, hr_p, hyr, hy_ni, hr_ni, _, hval_r, _, hcase⟩ :=
    FairState.findPairPartner S₂.hPairs hy_pair
  have hr_pair : r ∈ pairedSet S₂.pairs := by
    rcases hcase with ⟨_, h2, _, _⟩ | ⟨h1, _, _, _⟩
    · exact h2 ▸ mem_pairedSet_r_of_mem (List.getElem_mem idx.isLt)
    · exact h1 ▸ mem_pairedSet_of_mem (List.getElem_mem idx.isLt)
  have hxr : x ≠ r := fun h => hx_np (h ▸ hr_pair)
  let K : Finset ℕ := {x, r}
  have hK : K ⊆ S₂.params := by
    intro z hz; simp only [K, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have hK_card : K.card = 2 := Finset.card_pair hxr
  let cfn : ℕ → ZMod 2 := fun z => if z = x then boolToZ2 ax else br
  have hpv' : PairsValid (S₂.params \ K) (S₂.pairs.eraseIdx idx.val) := by
    have hs : S₂.params \ K = (S₂.params.erase r).erase x := by
      ext z; simp only [K, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]; tauto
    rw [hs]
    exact pairsValid_erase hval_r (fun hm => hx_np (pairedSet_eraseIdx_subset S₂.pairs idx.val hm))
  let S₃ := S₂.applySubstConstSet K hK cfn (S₂.pairs.eraseIdx idx.val) hpv'
  have hpair_emb : ∀ u', inPairZeroSet (S₂.pairs.eraseIdx idx.val) u' →
      inPairZeroSet S₂.pairs (fun z => if z ∈ K then cfn z else u' z) := by
    intro u' hu' q hq
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
    let jf : Fin S₂.pairs.length := ⟨j, hj⟩
    by_cases hji : jf = idx
    · subst hji
      have hr_val : (if r ∈ K then cfn r else u' r) = br := by
        simp [K, cfn, hxr.symm]
      change ((if (S₂.pairs[jf]).p ∈ K then cfn (S₂.pairs[jf]).p else u' (S₂.pairs[jf]).p) + (S₂.pairs[jf]).a) *
        ((if (S₂.pairs[jf]).r ∈ K then cfn (S₂.pairs[jf]).r else u' (S₂.pairs[jf]).r) + (S₂.pairs[jf]).b) = 0
      rcases hcase with ⟨_, hr_e, _, hb_e⟩ | ⟨hp_e, _, ha_e, _⟩
      · rw [hr_e, hb_e, hr_val, z2_add_self, mul_zero]
      · rw [hp_e, ha_e, hr_val, z2_add_self, zero_mul]
    · have hmem_er : S₂.pairs[jf] ∈ S₂.pairs.eraseIdx idx.val :=
        (mem_eraseIdx_iff_exists_ne idx).mpr ⟨jf, hji, rfl⟩
      have hnp : (S₂.pairs[jf]).p ∉ K := by
        simp only [K, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => hx_np (h ▸ mem_pairedSet_of_mem (List.getElem_mem hj)),
          fun h => hr_ni (h ▸ mem_pairedSet_of_mem hmem_er)⟩
      have hnr : (S₂.pairs[jf]).r ∉ K := by
        simp only [K, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => hx_np (h ▸ mem_pairedSet_r_of_mem (List.getElem_mem hj)),
          fun h => hr_ni (h ▸ mem_pairedSet_r_of_mem hmem_er)⟩
      change ((if (S₂.pairs[jf]).p ∈ K then cfn (S₂.pairs[jf]).p else u' (S₂.pairs[jf]).p) + (S₂.pairs[jf]).a) *
        ((if (S₂.pairs[jf]).r ∈ K then cfn (S₂.pairs[jf]).r else u' (S₂.pairs[jf]).r) + (S₂.pairs[jf]).b) = 0
      simp only [hnp, hnr, ite_false]
      exact hu' (S₂.pairs[jf]) hmem_er
  obtain ⟨h3c, h3eqlen, h3pcard, h3used⟩ :=
    S₂.applySubstConstSet_spec h2c K hK cfn (S₂.pairs.eraseIdx idx.val) hpv' hpair_emb
  have h3eqlen' : S₃.eqs.length = S₂.eqs.length := h3eqlen
  have h3pcard' : S₃.params.card + 2 = S₂.params.card := by rwa [hK_card] at h3pcard
  have h3qlen : S₃.pairs.length + 1 = S₂.pairs.length := by
    change (S₂.pairs.eraseIdx idx.val).length + 1 = S₂.pairs.length
    rw [List.length_eraseIdx_of_lt idx.isLt]; have := idx.isLt; omega
  have hle_pq := S₂.pairs_le_params
  have hle_pq3 := S₃.pairs_le_params
  have h3act : S₃.activeDim + 1 = S₂.activeDim := by unfold FairState.activeDim; omega
  have hd3 : d ≤ S₃.activeDim := by omega
  have hhead : simplifyOneGate (FairState.constSetEnv K cfn) g = .elim (.const c₀) :=
    hhead_ax _ (by simp [FairState.constSetEnv, K, cfn, z2ToBool_boolToZ2])
  have hcol := S₂.applySubstConstSet_head_collision hf K hK cfn (S₂.pairs.eraseIdx idx.val) hpv'
    h3c hd3 g rest h2acyc h2norm.1 hg_nout c₀ hhead
  -- r ∈ acycReadSet rest (since acycReadCount r (g :: rest) = 1 and g reads {x, y}, r ∉ {x, y})!
  have hr_in_rest : r ∈ acycReadSet rest := by
    have hr1 := hpair_ac1 r hr_pair
    rw [h2acyc, acycReadCount] at hr1
    have hnotg : ¬ (g.left = .wire r ∨ g.right = .wire r) := by
      rcases hglr with ⟨hl, hr⟩ | ⟨hl, hr⟩
      · rw [hl, hr]; rintro (h | h) <;> injection h with h <;> first | exact hxr h | exact hyr h
      · rw [hl, hr]; rintro (h | h) <;> injection h with h <;> first | exact hyr h | exact hxr h
    simp only [hnotg, ite_false, zero_add] at hr1
    exact acycReadCount_pos_iff.mp (by omega)
  have hgr_ne : g.id ≠ r := fun h => (h2acyc ▸ S₂.hAcyc).1 (h ▸ Finset.mem_union_left _ hr_p)
  have h3acyc : S₃.acyc.length + 3 ≤ S₂.acyc.length := by
    have h1 := hcol.1 {g.id, r}
      (fun s hs => by simp only [Finset.mem_insert, Finset.mem_singleton] at hs
                      rcases hs with rfl | rfl
                      · exact Or.inl rfl
                      · exact Or.inr (by simp [K]))
      (fun s hs => by simp only [Finset.mem_insert, Finset.mem_singleton] at hs
                      rcases hs with rfl | rfl
                      · exact hg_in_rest
                      · exact hr_in_rest)
    rw [Finset.card_pair hgr_ne] at h1; exact h1
  have h3sz : S₃.size + 3 ≤ S₂.size := by unfold FairState.size; omega
  -- y is completely unused in S₃!
  have hy_p3 : y ∈ S₃.params := Finset.mem_sdiff.mpr ⟨hy_p, by simp [K, hxy.symm, hyr]⟩
  have hy_noeq : ∀ e ∈ S₂.eqs, y ∉ e.vars := by
    intro e he hm
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
    have := eqCount_pos_iff.mpr ⟨⟨j, hj⟩, hm⟩
    have := hpair_eq0 y hy_pair; omega
  have hy_nrest : y ∉ acycReadSet rest := by
    have hy1 := hpair_ac1 y hy_pair
    rw [h2acyc, acycReadCount] at hy1
    have hgy : g.left = .wire y ∨ g.right = .wire y := by
      rcases hglr with ⟨_, hr⟩ | ⟨hl, _⟩
      · exact Or.inr hr
      · exact Or.inl hl
    simp only [hgy, ite_true] at hy1
    intro hm; have := acycReadCount_pos_iff.mpr hm; omega
  have hy_nused : ¬ S₃.wireUsed y := hcol.2 y hy_p3 hy_noeq hy_nrest hy_nout
  have hx_unp : x ∈ S₂.unpairedUsed := (FairState.mem_unpairedUsed_iff S₂).mpr
    ⟨hx_p, hx_np, Or.inr (Or.inl (by
      rw [h2acyc]
      rcases hglr with ⟨hl, _⟩ | ⟨_, hr⟩
      · simp [acycReadSet, hl, awireSet]
      · simp [acycReadSet, hr, awireSet]))⟩
  have h3I : S₃.I + 1 ≤ S₂.I := by
    have hsub : S₃.unpairedUsed ⊆ S₂.unpairedUsed.erase x := by
      intro w hw
      rw [FairState.mem_unpairedUsed_iff] at hw
      rcases hw with ⟨hwp3, hwnp3, hwused3⟩
      have hwnK : w ∉ K := (Finset.mem_sdiff.mp hwp3).2
      have hwx : w ≠ x := fun h => hwnK (by simp [K, h])
      have hwr : w ≠ r := fun h => hwnK (by simp [K, h])
      have hwy : w ≠ y := fun h => hy_nused (h ▸ hwused3)
      have hwnp2 : w ∉ pairedSet S₂.pairs := by
        intro hm
        rcases mem_pairedSet_of_not_mem_eraseIdx idx hm hwnp3 with h1 | h2
        · rcases hcase with ⟨e1, _, _, _⟩ | ⟨e1, _, _, _⟩ <;> simp_all
        · rcases hcase with ⟨_, e2, _, _⟩ | ⟨_, e2, _, _⟩ <;> simp_all
      exact Finset.mem_erase.mpr ⟨hwx, (FairState.mem_unpairedUsed_iff S₂).mpr
        ⟨(Finset.mem_sdiff.mp hwp3).1, hwnp2, h3used w hwp3 hwused3⟩⟩
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_erase_add_one hx_unp
    change S₃.unpairedUsed.card + 1 ≤ S₂.unpairedUsed.card; omega
  refine ⟨S₃, h3c, by omega, Or.inr ⟨h3act, ?_⟩⟩
  unfold FairState.pot4n8d; omega

/-- **Case 5 (`k = 2`):** BOTH inputs `w₁, w₂` of head `AND`-type gate `g` are paired (in DISTINCT
pairs `{w₁, r₁}` and `{w₂, r₂}` since Case 2 failed!). Fix `K = {w₁, r₁, r₂}` to `(a₁, b₁, b₂)`:
collision on `{g.id, r₁, r₂}` deletes `≥ 4` acyc gates, `w₂` becomes unused,
`Δa = -1, Δs ≤ -4, Δq = -2, ΔI ≤ 0 ⇒ ΔW ≤ -8`! -/
theorem step4n8d_case5_k2 {n d : ℕ} {f : (Fin n → Bool) → Bool}
    (hf : IsAffineDisperser f d) (S₂ : FairState n) (h2c : S₂.Computes f)
    (h2norm : S₂.IsNormalized) (hd : d < S₂.activeDim)
    (g : AcycGate) (rest : List AcycGate) (h2acyc : S₂.acyc = g :: rest)
    (w₁ w₂ : ℕ) (hgl : g.left = .wire w₁) (hgr : g.right = .wire w₂) (hne : w₁ ≠ w₂)
    (hand : isAndTypeB2Op g.op = true)
    (hw1_pair : w₁ ∈ pairedSet S₂.pairs) (hw2_pair : w₂ ∈ pairedSet S₂.pairs)
    (hpair_eq0 : ∀ w ∈ pairedSet S₂.pairs, eqCount w S₂.eqs = 0)
    (hpair_ac1 : ∀ w ∈ pairedSet S₂.pairs, acycReadCount w S₂.acyc = 1)
    (hno_c2_ac : ∀ (j : Fin S₂.pairs.length) (H : AcycGate), H ∈ S₂.acyc →
      ¬((H.left = .wire (S₂.pairs[j]).p ∨ H.right = .wire (S₂.pairs[j]).p) ∧
        (H.left = .wire (S₂.pairs[j]).r ∨ H.right = .wire (S₂.pairs[j]).r))) :
    ∃ S' : FairState n, GoodStep4n8d f S₂ S' := by
  have h2ns : ¬ S₂.IsSimpleOutput := fun hs => S₂.simple_output_contradiction hf h2c hs hd
  have hg_nout : S₂.outWire ≠ .wire g.id := S₂.head_not_out_of_not_simple h2ns h2acyc
  have hg_in_rest : g.id ∈ acycReadSet rest := by
    refine (h2acyc ▸ h2norm.1).1.resolve_left ?_
    intro ho; apply hg_nout
    cases how : S₂.outWire <;> simp [FairState.outIdOf, how] at ho; subst ho; rfl
  obtain ⟨a₁, a₂, c₀, hann₁, _, _⟩ := FairState.isAndTypeB2Op_spec g.op hand
  obtain ⟨idx₁, r₁, _, b₁, hw1_p, hr1_p, hw1_r1, hw1_ni1, hr1_ni1, _, _, hval1_both, hcase1⟩ :=
    FairState.findPairPartner S₂.hPairs hw1_pair
  have hr1_pair : r₁ ∈ pairedSet S₂.pairs := by
    rcases hcase1 with ⟨_, h2, _, _⟩ | ⟨h1, _, _, _⟩
    · exact h2 ▸ mem_pairedSet_r_of_mem (List.getElem_mem idx₁.isLt)
    · exact h1 ▸ mem_pairedSet_of_mem (List.getElem_mem idx₁.isLt)
  have hw2_ne_r1 : w₂ ≠ r₁ := by
    intro h; subst h
    have hg_mem : g ∈ S₂.acyc := h2acyc ▸ List.mem_cons_self
    rcases hcase1 with ⟨hp, hr, _, _⟩ | ⟨hp, hr, _, _⟩
    · exact hno_c2_ac idx₁ g hg_mem ⟨Or.inl (hp ▸ hgl), Or.inr (hr ▸ hgr)⟩
    · exact hno_c2_ac idx₁ g hg_mem ⟨Or.inr (hp ▸ hgr), Or.inl (hr ▸ hgl)⟩
  let ps₁ := S₂.pairs.eraseIdx idx₁.val
  have hw2_in_ps1 : w₂ ∈ pairedSet ps₁ := by
    by_contra hni
    rcases mem_pairedSet_of_not_mem_eraseIdx idx₁ hw2_pair hni with h1 | h2
    · rcases hcase1 with ⟨e1, _, _, _⟩ | ⟨e1, _, _, _⟩
      · exact hne.symm (h1.trans e1)
      · exact hw2_ne_r1 (h1.trans e1)
    · rcases hcase1 with ⟨_, e2, _, _⟩ | ⟨_, e2, _, _⟩
      · exact hw2_ne_r1 (h2.trans e2)
      · exact hne.symm (h2.trans e2)
  obtain ⟨idx₂, r₂, _, b₂, hw2_p1, hr2_p1, hw2_r2, hw2_ni2, hr2_ni2, _, hval2_r2, _, hcase2⟩ :=
    FairState.findPairPartner hval1_both hw2_in_ps1
  have hw2_p : w₂ ∈ S₂.params := (Finset.mem_sdiff.mp hw2_p1).1
  have hr2_p : r₂ ∈ S₂.params := (Finset.mem_sdiff.mp hr2_p1).1
  have hr2_ne_w1 : r₂ ≠ w₁ := fun h => (Finset.mem_sdiff.mp hr2_p1).2 (by simp [h])
  have hr2_ne_r1 : r₂ ≠ r₁ := fun h => (Finset.mem_sdiff.mp hr2_p1).2 (by simp [h])
  have hr2_pair : r₂ ∈ pairedSet S₂.pairs := by
    have hm1 : r₂ ∈ pairedSet ps₁ := by
      rcases hcase2 with ⟨_, h2, _, _⟩ | ⟨h1, _, _, _⟩
      · exact h2 ▸ mem_pairedSet_r_of_mem (List.getElem_mem idx₂.isLt)
      · exact h1 ▸ mem_pairedSet_of_mem (List.getElem_mem idx₂.isLt)
    exact pairedSet_eraseIdx_subset S₂.pairs idx₁.val hm1
  have hw2_nout : S₂.outWire ≠ .wire w₂ := S₂.param_not_out_of_not_simple h2ns hw2_p
  let ps₂ := ps₁.eraseIdx idx₂.val
  let K : Finset ℕ := {w₁, r₁, r₂}
  have hK : K ⊆ S₂.params := by
    intro z hz; simp only [K, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have hK_card : K.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hw1_r1, hr2_ne_w1.symm]), Finset.card_pair hr2_ne_r1.symm]
  have hpv2 : PairsValid (S₂.params \ K) ps₂ := by
    have hs : S₂.params \ K = (S₂.params \ {w₁, r₁}).erase r₂ := by
      ext z
      simp only [K, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase, not_or]
      exact ⟨fun ⟨hp, h1, h2, h3⟩ => ⟨h3, hp, h1, h2⟩, fun ⟨h3, hp, h1, h2⟩ => ⟨hp, h1, h2, h3⟩⟩
    rw [hs]; exact hval2_r2
  let cfn : ℕ → ZMod 2 := fun z => if z = w₁ then boolToZ2 a₁ else if z = r₁ then b₁ else b₂
  let S₃ := S₂.applySubstConstSet K hK cfn ps₂ hpv2
  have hsub_ps2_ps1 : pairedSet ps₂ ⊆ pairedSet ps₁ := pairedSet_eraseIdx_subset ps₁ idx₂.val
  have hpair_emb : ∀ u', inPairZeroSet ps₂ u' →
      inPairZeroSet S₂.pairs (fun z => if z ∈ K then cfn z else u' z) := by
    intro u' hu' q hq
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
    let jf : Fin S₂.pairs.length := ⟨j, hj⟩
    by_cases hji1 : jf = idx₁
    · subst hji1
      have hr1_val : (if r₁ ∈ K then cfn r₁ else u' r₁) = b₁ := by
        simp [K, cfn, hw1_r1.symm]
      change ((if (S₂.pairs[jf]).p ∈ K then cfn (S₂.pairs[jf]).p else u' (S₂.pairs[jf]).p) + (S₂.pairs[jf]).a) *
        ((if (S₂.pairs[jf]).r ∈ K then cfn (S₂.pairs[jf]).r else u' (S₂.pairs[jf]).r) + (S₂.pairs[jf]).b) = 0
      rcases hcase1 with ⟨_, hr_e, _, hb_e⟩ | ⟨hp_e, _, ha_e, _⟩
      · rw [hr_e, hb_e, hr1_val, z2_add_self, mul_zero]
      · rw [hp_e, ha_e, hr1_val, z2_add_self, zero_mul]
    · have hmem1 : S₂.pairs[jf] ∈ ps₁ := (mem_eraseIdx_iff_exists_ne idx₁).mpr ⟨jf, hji1, rfl⟩
      obtain ⟨j', hj', hget'⟩ := List.mem_iff_getElem.mp hmem1
      let jf' : Fin ps₁.length := ⟨j', hj'⟩
      by_cases hji2 : jf' = idx₂
      · subst hji2
        have hr2_val : (if r₂ ∈ K then cfn r₂ else u' r₂) = b₂ := by
          simp [K, cfn, hr2_ne_w1, hr2_ne_r1]
        change ((if (S₂.pairs[jf]).p ∈ K then cfn (S₂.pairs[jf]).p else u' (S₂.pairs[jf]).p) + (S₂.pairs[jf]).a) *
          ((if (S₂.pairs[jf]).r ∈ K then cfn (S₂.pairs[jf]).r else u' (S₂.pairs[jf]).r) + (S₂.pairs[jf]).b) = 0
        rw [← hget']
        change ((if (ps₁[jf']).p ∈ K then cfn (ps₁[jf']).p else u' (ps₁[jf']).p) + (ps₁[jf']).a) *
          ((if (ps₁[jf']).r ∈ K then cfn (ps₁[jf']).r else u' (ps₁[jf']).r) + (ps₁[jf']).b) = 0
        rcases hcase2 with ⟨_, hr_e, _, hb_e⟩ | ⟨hp_e, _, ha_e, _⟩
        · rw [hr_e, hb_e, hr2_val, z2_add_self, mul_zero]
        · rw [hp_e, ha_e, hr2_val, z2_add_self, zero_mul]
      · have hmem2 : S₂.pairs[jf] ∈ ps₂ := by
          rw [← hget']; exact (mem_eraseIdx_iff_exists_ne idx₂).mpr ⟨jf', hji2, rfl⟩
        have hnp : (S₂.pairs[jf]).p ∉ K := by
          simp only [K, Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => hw1_ni1 (h ▸ mem_pairedSet_of_mem hmem1),
            fun h => hr1_ni1 (h ▸ mem_pairedSet_of_mem hmem1),
            fun h => hr2_ni2 (h ▸ mem_pairedSet_of_mem hmem2)⟩
        have hnr : (S₂.pairs[jf]).r ∉ K := by
          simp only [K, Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => hw1_ni1 (h ▸ mem_pairedSet_r_of_mem hmem1),
            fun h => hr1_ni1 (h ▸ mem_pairedSet_r_of_mem hmem1),
            fun h => hr2_ni2 (h ▸ mem_pairedSet_r_of_mem hmem2)⟩
        change ((if (S₂.pairs[jf]).p ∈ K then cfn (S₂.pairs[jf]).p else u' (S₂.pairs[jf]).p) + (S₂.pairs[jf]).a) *
          ((if (S₂.pairs[jf]).r ∈ K then cfn (S₂.pairs[jf]).r else u' (S₂.pairs[jf]).r) + (S₂.pairs[jf]).b) = 0
        simp only [hnp, hnr, ite_false]
        exact hu' (S₂.pairs[jf]) hmem2
  obtain ⟨h3c, h3eqlen, h3pcard, h3used⟩ :=
    S₂.applySubstConstSet_spec h2c K hK cfn ps₂ hpv2 hpair_emb
  have h3eqlen' : S₃.eqs.length = S₂.eqs.length := h3eqlen
  have h3pcard' : S₃.params.card + 3 = S₂.params.card := by rwa [hK_card] at h3pcard
  have h3qlen : S₃.pairs.length + 2 = S₂.pairs.length := by
    have hl1 : ps₁.length + 1 = S₂.pairs.length := by
      change (S₂.pairs.eraseIdx idx₁.val).length + 1 = S₂.pairs.length
      rw [List.length_eraseIdx_of_lt idx₁.isLt]; have := idx₁.isLt; omega
    have hl2 : ps₂.length + 1 = ps₁.length := by
      change (ps₁.eraseIdx idx₂.val).length + 1 = ps₁.length
      have hlt2 : idx₂.val < ps₁.length := idx₂.isLt
      rw [List.length_eraseIdx_of_lt hlt2]; omega
    change ps₂.length + 2 = S₂.pairs.length; omega
  have hle_pq := S₂.pairs_le_params
  have hle_pq3 := S₃.pairs_le_params
  have h3act : S₃.activeDim + 1 = S₂.activeDim := by unfold FairState.activeDim; omega
  have hd3 : d ≤ S₃.activeDim := by omega
  have hhead : simplifyOneGate (FairState.constSetEnv K cfn) g = .elim (.const c₀) :=
    FairState.simplifyOneGate_left_const_elim _ g w₁ a₁ c₀ hgl
      (by simp [FairState.constSetEnv, K, cfn, z2ToBool_boolToZ2]) hann₁
  have hcol := S₂.applySubstConstSet_head_collision hf K hK cfn ps₂ hpv2
    h3c hd3 g rest h2acyc h2norm.1 hg_nout c₀ hhead
  -- Both r₁ and r₂ are in acycReadSet rest (and distinct from each other and g.id)!
  have hr1_in_rest : r₁ ∈ acycReadSet rest := by
    have hr1 := hpair_ac1 r₁ hr1_pair
    rw [h2acyc, acycReadCount] at hr1
    have hnotg : ¬ (g.left = .wire r₁ ∨ g.right = .wire r₁) := by
      rw [hgl, hgr]; rintro (h | h) <;> injection h with h
      · exact hw1_r1 h
      · exact hw2_ne_r1 h
    simp only [hnotg, ite_false, zero_add] at hr1
    exact acycReadCount_pos_iff.mp (by omega)
  have hr2_in_rest : r₂ ∈ acycReadSet rest := by
    have hr2 := hpair_ac1 r₂ hr2_pair
    rw [h2acyc, acycReadCount] at hr2
    have hnotg : ¬ (g.left = .wire r₂ ∨ g.right = .wire r₂) := by
      rw [hgl, hgr]; rintro (h | h) <;> injection h with h
      · exact hr2_ne_w1 h.symm
      · exact hw2_r2 h
    simp only [hnotg, ite_false, zero_add] at hr2
    exact acycReadCount_pos_iff.mp (by omega)
  have hgr1_ne : g.id ≠ r₁ := fun h => (h2acyc ▸ S₂.hAcyc).1 (h ▸ Finset.mem_union_left _ hr1_p)
  have hgr2_ne : g.id ≠ r₂ := fun h => (h2acyc ▸ S₂.hAcyc).1 (h ▸ Finset.mem_union_left _ hr2_p)
  have h3acyc : S₃.acyc.length + 4 ≤ S₂.acyc.length := by
    have h1 := hcol.1 {g.id, r₁, r₂}
      (fun s hs => by simp only [Finset.mem_insert, Finset.mem_singleton] at hs
                      rcases hs with rfl | rfl | rfl
                      · exact Or.inl rfl
                      · exact Or.inr (by simp [K])
                      · exact Or.inr (by simp [K]))
      (fun s hs => by simp only [Finset.mem_insert, Finset.mem_singleton] at hs
                      rcases hs with rfl | rfl | rfl
                      · exact hg_in_rest
                      · exact hr1_in_rest
                      · exact hr2_in_rest)
    have hTcard : ({g.id, r₁, r₂} : Finset ℕ).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hgr1_ne, hgr2_ne]), Finset.card_pair hr2_ne_r1.symm]
    rw [hTcard] at h1; exact h1
  have h3sz : S₃.size + 4 ≤ S₂.size := by unfold FairState.size; omega
  -- w₂ is completely unused in S₃!
  have hw2_p3 : w₂ ∈ S₃.params := Finset.mem_sdiff.mpr ⟨hw2_p, by simp [K, hne.symm, hw2_ne_r1, hw2_r2]⟩
  have hw2_noeq : ∀ e ∈ S₂.eqs, w₂ ∉ e.vars := by
    intro e he hm
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
    have := eqCount_pos_iff.mpr ⟨⟨j, hj⟩, hm⟩
    have := hpair_eq0 w₂ hw2_pair; omega
  have hw2_nrest : w₂ ∉ acycReadSet rest := by
    have hw2_1 := hpair_ac1 w₂ hw2_pair
    rw [h2acyc, acycReadCount] at hw2_1
    have hgw2 : g.left = .wire w₂ ∨ g.right = .wire w₂ := Or.inr hgr
    simp only [hgw2, ite_true] at hw2_1
    intro hm; have := acycReadCount_pos_iff.mpr hm; omega
  have hw2_nused : ¬ S₃.wireUsed w₂ := hcol.2 w₂ hw2_p3 hw2_noeq hw2_nrest hw2_nout
  have h3I : S₃.I ≤ S₂.I := by
    refine Finset.card_le_card fun w hw => ?_
    rw [FairState.mem_unpairedUsed_iff] at hw ⊢
    rcases hw with ⟨hwp3, hwnp3, hwused3⟩
    have hwnK : w ∉ K := (Finset.mem_sdiff.mp hwp3).2
    have hw_ne_w1 : w ≠ w₁ := fun h => hwnK (by simp [K, h])
    have hw_ne_r1 : w ≠ r₁ := fun h => hwnK (by simp [K, h])
    have hw_ne_r2 : w ≠ r₂ := fun h => hwnK (by simp [K, h])
    have hw_ne_w2 : w ≠ w₂ := fun h => hw2_nused (h ▸ hwused3)
    have hwnp2 : w ∉ pairedSet S₂.pairs := by
      intro hm
      by_cases hm1 : w ∈ pairedSet ps₁
      · rcases mem_pairedSet_of_not_mem_eraseIdx idx₂ hm1 hwnp3 with h1 | h2
        · rcases hcase2 with ⟨e1, _, _, _⟩ | ⟨e1, _, _, _⟩ <;> simp_all
        · rcases hcase2 with ⟨_, e2, _, _⟩ | ⟨_, e2, _, _⟩ <;> simp_all
      · rcases mem_pairedSet_of_not_mem_eraseIdx idx₁ hm hm1 with h1 | h2
        · rcases hcase1 with ⟨e1, _, _, _⟩ | ⟨e1, _, _, _⟩ <;> simp_all
        · rcases hcase1 with ⟨_, e2, _, _⟩ | ⟨_, e2, _, _⟩ <;> simp_all
    exact ⟨(Finset.mem_sdiff.mp hwp3).1, hwnp2, h3used w hwp3 hwused3⟩
  refine ⟨S₃, h3c, by omega, Or.inr ⟨h3act, ?_⟩⟩
  unfold FairState.pot4n8d; omega

/-- **Master `4n - 8d` Potential Bound (`pot4n8d_bound`):**
For EVERY `FairState n` computing a `d`-dimensional affine disperser `f`,
`8 * (S.activeDim - d) ≤ S.pot4n8d` (`= S.size + 2 * S.pairs.length + 4 * S.I`)! -/
theorem pot4n8d_bound {n d : ℕ} {f : (Fin n → Bool) → Bool} (hf : IsAffineDisperser f d) :
    ∀ (N M : ℕ) (S : FairState n),
      S.params.card + S.size ≤ N → S.acyc.length ≤ M →
      S.Computes f →
      8 * (S.activeDim - d) ≤ S.pot4n8d := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ihN =>
      intro M
      induction M using Nat.strong_induction_on with
      | ind M ihM =>
          intro S hN hM hcomp
          by_cases hle : S.activeDim ≤ d
          · have h0 : S.activeDim - d = 0 := Nat.sub_eq_zero_of_le hle
            rw [h0]; omega
          · have hlt : d < S.activeDim := Nat.lt_of_not_ge hle
            by_cases hnorm : S.IsNormalized
            · have hns : ¬ S.IsSimpleOutput := fun hs => S.simple_output_contradiction hf hcomp hs hlt
              -- Helper: finish immediately from any GoodStep4n8d!
              have hfinish : ∀ (S' : FairState n), GoodStep4n8d f S S' →
                  8 * (S.activeDim - d) ≤ S.pot4n8d := by
                rintro S' ⟨hcomp', hltN, ⟨hact', hpot'⟩ | ⟨hact', hpot'⟩⟩
                · have hih := ihN (S'.params.card + S'.size) (by omega) S'.acyc.length S' le_rfl le_rfl hcomp'
                  rw [hact'] at hih; omega
                · have hih := ihN (S'.params.card + S'.size) (by omega) S'.acyc.length S' le_rfl le_rfl hcomp'
                  omega
              -- Case 1a: unused paired param
              by_cases hc1a : ∃ p ∈ pairedSet S.pairs, ¬ S.wireUsed p
              · rcases hc1a with ⟨p, hp, hnu⟩
                obtain ⟨S', hg⟩ := step4n8d_case1a S hcomp p hp hnu
                exact hfinish S' hg
              · push Not at hc1a
                -- Case 1b: paired param of deg ≥ 2
                by_cases hc1b : ∃ p ∈ pairedSet S.pairs, 2 ≤ eqCount p S.eqs + acycReadCount p S.acyc
                · rcases hc1b with ⟨p, hp, hdeg⟩
                  obtain ⟨S', hg⟩ := step4n8d_case1b S hcomp hnorm p hp hdeg
                  exact hfinish S' hg
                · push Not at hc1b
                  have hdeg_all : ∀ w ∈ pairedSet S.pairs, eqCount w S.eqs + acycReadCount w S.acyc = 1 := by
                    intro w hw
                    have hlt2 := hc1b w hw
                    have hpar : w ∈ S.params := pairedSet_subset_params S.hPairs hw
                    have hnout : S.outWire ≠ .wire w := S.param_not_out_of_not_simple hns hpar
                    have hpos : 0 < eqCount w S.eqs + acycReadCount w S.acyc := by
                      rcases hc1a w hw with ⟨e, he, hwe⟩ | hread | hout
                      · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
                        have := eqCount_pos_iff.mpr ⟨⟨j, hj⟩, hwe⟩; omega
                      · have := acycReadCount_pos_iff.mpr hread; omega
                      · exact absurd hout hnout
                    omega
                  -- Case 2a: pair sharing an equation
                  by_cases hc2e : ∃ (idx : Fin S.pairs.length) (i : Fin S.eqs.length),
                      (S.pairs[idx]).p ∈ (S.eqs[i]).vars ∧ (S.pairs[idx]).r ∈ (S.eqs[i]).vars
                  · rcases hc2e with ⟨idx, i, hpin, hrin⟩
                    obtain ⟨S', hg⟩ := step4n8d_case2_eq S hcomp hnorm hns idx i hpin hrin
                      (hdeg_all _ (mem_pairedSet_of_mem (List.getElem_mem idx.isLt)))
                      (hdeg_all _ (mem_pairedSet_r_of_mem (List.getElem_mem idx.isLt)))
                    exact hfinish S' hg
                  · push Not at hc2e
                    -- Case 2b: pair sharing an acyclic gate
                    by_cases hc2a : ∃ (idx : Fin S.pairs.length) (H : AcycGate), H ∈ S.acyc ∧
                        (H.left = .wire (S.pairs[idx]).p ∨ H.right = .wire (S.pairs[idx]).p) ∧
                        (H.left = .wire (S.pairs[idx]).r ∨ H.right = .wire (S.pairs[idx]).r)
                    · rcases hc2a with ⟨idx, H, hH, hpH, hrH⟩
                      obtain ⟨S', hg⟩ := step4n8d_case2_acyc S hcomp hns idx H hH hpH hrH
                        (hdeg_all _ (mem_pairedSet_of_mem (List.getElem_mem idx.isLt)))
                        (hdeg_all _ (mem_pairedSet_r_of_mem (List.getElem_mem idx.isLt)))
                      exact hfinish S' hg
                    · push Not at hc2a
                      -- Case 3: any paired param in S.eqs
                      by_cases hc3 : ∃ (p : ℕ) (_ : p ∈ pairedSet S.pairs) (i : Fin S.eqs.length),
                          p ∈ (S.eqs[i]).vars
                      · rcases hc3 with ⟨p, hp, i, hpi⟩
                        have hno_c2 : ∀ (j : Fin S.pairs.length) (k : Fin S.eqs.length),
                            ¬((S.pairs[j]).p ∈ (S.eqs[k]).vars ∧ (S.pairs[j]).r ∈ (S.eqs[k]).vars) :=
                          fun j k h => hc2e j k h.1 h.2
                        obtain ⟨S', hg⟩ := step4n8d_case3 hf S hcomp hnorm hlt p hp i hpi hdeg_all hno_c2
                        exact hfinish S' hg
                      · -- Cases 4 & 5: NO paired param in S.eqs; every paired param has acycReadCount = 1!
                        have hno_pair_eq : ∀ e ∈ S.eqs, ∀ p ∈ pairedSet S.pairs, p ∉ e.vars := by
                          intro e he p hp hpe
                          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
                          exact hc3 ⟨p, hp, ⟨i, hi⟩, hpe⟩
                        obtain ⟨g, rest, hacyc⟩ := S.acyc_nonempty_of_not_simple hns
                        rcases S.promoteHeadInputs hcomp hnorm g rest hacyc hno_pair_eq with
                          ⟨S', hcomp', _, hact', _, hpot', hmeas'⟩ |
                          ⟨S₂, w₁, w₂, h2c, h2norm, h2p, h2e, h2a, _, h2act, h2pc, h2sz, h2I,
                            hgl, hgr, hne, hand, hw1_p, hw2_p⟩
                        · exact hfinish S' ⟨hcomp', hmeas', Or.inl ⟨hact', hpot'⟩⟩
                        · have h2acyc : S₂.acyc = g :: rest := h2a.trans hacyc
                          have h2lt : d < S₂.activeDim := h2act.symm ▸ hlt
                          have h2ns : ¬ S₂.IsSimpleOutput :=
                            fun hs => S₂.simple_output_contradiction hf h2c hs h2lt
                          have hpot2_le : S₂.pot4n8d ≤ S.pot4n8d := by
                            unfold FairState.pot4n8d; rw [h2p]; omega
                          have hfinish2 : ∀ S', GoodStep4n8d f S₂ S' →
                              8 * (S.activeDim - d) ≤ S.pot4n8d := by
                            rintro S' ⟨hcomp', hlt2, ⟨hact', hpot'⟩ | ⟨hact', hpot'⟩⟩
                            · have hih := ihN (S'.params.card + S'.size) (by omega) S'.acyc.length S' le_rfl le_rfl hcomp'
                              rw [hact', h2act] at hih; omega
                            · have hih := ihN (S'.params.card + S'.size) (by omega) S'.acyc.length S' le_rfl le_rfl hcomp'
                              rw [h2act] at hact'; omega
                          have hpair_eq0 : ∀ w ∈ pairedSet S₂.pairs, eqCount w S₂.eqs = 0 := by
                            intro w hw
                            by_contra hnz
                            obtain ⟨i, hi⟩ := eqCount_pos_iff.mp (Nat.pos_of_ne_zero hnz)
                            have hmem : S₂.eqs[i] ∈ S.eqs := h2e ▸ List.getElem_mem i.isLt
                            exact hno_pair_eq (S₂.eqs[i]) hmem w (h2p ▸ hw) hi
                          have hpair_ac1 : ∀ w ∈ pairedSet S₂.pairs, acycReadCount w S₂.acyc = 1 := by
                            intro w hw
                            have h1 := hdeg_all w (h2p ▸ hw)
                            have h0 := hpair_eq0 w hw
                            rw [h2e] at h0; rw [h2a]; omega
                          obtain ⟨a₁, a₂, c₀, hann₁, hann₂, _⟩ := FairState.isAndTypeB2Op_spec g.op hand
                          by_cases hp1 : w₁ ∈ pairedSet S₂.pairs
                          · by_cases hp2 : w₂ ∈ pairedSet S₂.pairs
                            · -- Case 5, k = 2!
                              have hno_c2_ac : ∀ (j : Fin S₂.pairs.length) (H : AcycGate), H ∈ S₂.acyc →
                                  ¬((H.left = .wire (S₂.pairs[j]).p ∨ H.right = .wire (S₂.pairs[j]).p) ∧
                                    (H.left = .wire (S₂.pairs[j]).r ∨ H.right = .wire (S₂.pairs[j]).r)) := by
                                intro j H hH hboth
                                have hmem_j : S₂.pairs[j] ∈ S.pairs := h2p ▸ List.getElem_mem j.isLt
                                obtain ⟨j', hj', heqj⟩ := List.mem_iff_getElem.mp hmem_j
                                have hno := hc2a ⟨j', hj'⟩ H (h2a ▸ hH) (heqj ▸ hboth.1)
                                rcases heqj ▸ hboth.2 with hl | hr
                                · exact hno.1 hl
                                · exact hno.2 hr
                              obtain ⟨S', hg⟩ := step4n8d_case5_k2 hf S₂ h2c h2norm h2lt g rest h2acyc
                                w₁ w₂ hgl hgr hne hand hp1 hp2 hpair_eq0 hpair_ac1 hno_c2_ac
                              exact hfinish2 S' hg
                            · -- Case 5, k = 1 (w₂ unpaired, w₁ paired)!
                              obtain ⟨S', hg⟩ := step4n8d_case5_k1 hf S₂ h2c h2norm h2lt g rest h2acyc
                                w₂ w₁ hne.symm (Or.inr ⟨hgl, hgr⟩) a₂ c₀
                                (fun env he => FairState.simplifyOneGate_right_const_elim env g w₂ a₂ c₀ hgr he hann₂)
                                hw2_p hw1_p hp2 hp1 hpair_eq0 hpair_ac1
                              exact hfinish2 S' hg
                          · by_cases hp2 : w₂ ∈ pairedSet S₂.pairs
                            · -- Case 5, k = 1 (w₁ unpaired, w₂ paired)!
                              obtain ⟨S', hg⟩ := step4n8d_case5_k1 hf S₂ h2c h2norm h2lt g rest h2acyc
                                w₁ w₂ hne (Or.inl ⟨hgl, hgr⟩) a₁ c₀
                                (fun env he => FairState.simplifyOneGate_left_const_elim env g w₁ a₁ c₀ hgl he hann₁)
                                hw1_p hw2_p hp1 hp2 hpair_eq0 hpair_ac1
                              exact hfinish2 S' hg
                            · -- Case 4 (both w₁, w₂ unpaired)!
                              obtain ⟨S', hg⟩ := step4n8d_case4 S₂ h2c h2norm h2ns g rest h2acyc
                                w₁ w₂ hgl hgr hne hand hw1_p hw2_p hp1 hp2
                              exact hfinish2 S' hg
            · -- Not normalized: take a normalization step!
              obtain ⟨S', hcomp', _, hact', _, hpot', hlex⟩ := S.exists_normalize_step hcomp hnorm
              rcases hlex with hltN | ⟨heqN, hltM⟩
              · have hih := ihN (S'.params.card + S'.size) (by omega) S'.acyc.length S' le_rfl le_rfl hcomp'
                rw [hact'] at hih; omega
              · have hih := ihM S'.acyc.length (by omega) S' (by omega) le_rfl hcomp'
                rw [hact'] at hih; omega

end

/-- **FLAGSHIP THEOREM #2 — World-First Lean 4 Formalization of Tightened `4n - 8d` in Full 16-Gate `B_2`:**
Every unrestricted `B_2` Boolean circuit computing a `d`-dimensional affine disperser
`f : (Fin n → Bool) → Bool` has size at least `4 * n - 8 * d` (`4 * n ≤ C.size + 8 * d`),
strictly beating Demenkov–Kulikov `3n`, FGHK16 `(3 + 1/86)n`, Li–Yang `3.10n`, Wave 28D `3.125n - 5d`,
AND tightening Mishra–Santhanam `4n - 10d` by `+2d` via the exact potential `W = s + 2q + 4I`! -/
theorem affineDisperser_b2_size_ge_4n_minus_8d {n d : ℕ} {f : (Fin n → Bool) → Bool}
    (hf : IsAffineDisperser f d) (C : B2Circuit n 1)
    (hcomp : ∀ x : Fin n → Bool, C.eval x 0 = f x) :
    4 * n ≤ C.size + 8 * d := by
  let S₀ := b2CircuitToFairState C false
  have hcomp0 : S₀.Computes f := b2CircuitToFairState_computes C false (by simpa using hcomp)
  have hbound := pot4n8d_bound hf (S₀.params.card + S₀.size) S₀.acyc.length S₀ le_rfl le_rfl hcomp0
  have hact : S₀.activeDim = n := b2CircuitToFairState_activeDim C false
  have hpot : S₀.pot4n8d ≤ C.size + 4 * n := b2CircuitToFairState_pot4n8d_le C false
  rw [hact] at hbound
  omega

/-- Immediate corollary recovering Mishra–Santhanam (2026) `4n - 10d` in full `B_2`. -/
theorem mishra_santhanam_4n_minus_10d {n d : ℕ} {f : (Fin n → Bool) → Bool}
    (hf : IsAffineDisperser f d) (C : B2Circuit n 1)
    (hcomp : ∀ x : Fin n → Bool, C.eval x 0 = f x) :
    4 * n ≤ C.size + 10 * d := by
  have h := affineDisperser_b2_size_ge_4n_minus_8d hf C hcomp
  omega

/-- **Bundled Beyond-`3n` Theorem (`affineDisperser_b2_size_ge_beyond_3n`):**
Simultaneously proves `4n - 8d`, `3n - 4d`, and strict breaking of `3n` whenever `8 * d < n`
(in fact `C.size > 3.5 * n` whenever `16 * d < n` and `C.size ≥ 4n - 8d` for all `d = o(n)`)! -/
theorem affineDisperser_b2_size_ge_beyond_3n {n d : ℕ} {f : (Fin n → Bool) → Bool}
    (hf : IsAffineDisperser f d) (C : B2Circuit n 1)
    (hcomp : ∀ x : Fin n → Bool, C.eval x 0 = f x) :
    4 * n ≤ C.size + 8 * d ∧
    3 * n ≤ C.size + 4 * d ∧
    (8 * d < n → 3 * n < C.size) := by
  have h4 := affineDisperser_b2_size_ge_4n_minus_8d hf C hcomp
  have h3 := affineDisperser_b2_size_ge_3n hf C hcomp
  exact ⟨h4, h3, fun hd => by omega⟩

/-! ## Section 5: Part 3 — Probabilistic `4n - O(log n)` Existence, Walsh/Parseval Barrier,
Explicit `IP_k`, `secp256k1` & `NIST P-521` Multi-Point Pullback, & Brutally Honest Smart `n = p` Audit -/

/-! ### 5.1 Probabilistic Existence of `O(log n)`-Dimensional Affine Dispersers -/

/-- Exact concrete sublinear dimension `d(n) = ⌊log₂ n⌋ + ⌊log₂(⌊log₂ n⌋ + 2)⌋ + 3`. -/
def logDisperserDim (n : ℕ) : ℕ :=
  Nat.log 2 n + Nat.log 2 (Nat.log 2 n + 2) + 3

theorem logDisperserDim_budget (n : ℕ) (hn : 1 ≤ n) :
    n * (logDisperserDim n + 1) + 1 < 2 ^ (logDisperserDim n) := by
  set k := Nat.log 2 n
  set m := Nat.log 2 (k + 2)
  have h1 : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have h2 : k + 2 < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) (k + 2)
  have hm_lt : m < k + 2 := Nat.log_lt_self 2 (by omega)
  have hle_n : n + 1 ≤ 2 ^ (k + 1) := h1
  have hle_d : logDisperserDim n + 2 ≤ 2 ^ (m + 2) := by
    have hpow : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by ring
    change k + m + 3 + 2 ≤ 2 ^ (m + 2)
    omega
  have hp1 : 2 ≤ 2 ^ (k + 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hp2 : 4 ≤ 2 ^ (m + 2) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (m + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hmul : (n + 1) * (logDisperserDim n + 2) ≤ 2 ^ (k + 1) * 2 ^ (m + 2) :=
    Nat.mul_le_mul hle_n hle_d
  have hpow_eq : 2 ^ (k + 1) * 2 ^ (m + 2) = 2 ^ (logDisperserDim n) := by
    rw [← pow_add]; congr 1
    change k + 1 + (m + 2) = k + m + 3
    omega
  have hexp : (n + 1) * (logDisperserDim n + 2) =
      n * (logDisperserDim n + 1) + n + (logDisperserDim n + 2) := by ring
  omega

/-- **Probabilistic Counting Theorem (`exists_affineDisperser_of_budget`):**
Whenever `n * (d + 1) + 1 < 2 ^ d`, there exists a `d`-dimensional affine disperser
`f : (Fin n → Bool) → Bool`! (Pure exact finite counting, `0 sorry`.) -/
theorem exists_affineDisperser_of_budget {n d : ℕ} (hbud : n * (d + 1) + 1 < 2 ^ d) :
    ∃ f : (Fin n → Bool) → Bool, IsAffineDisperser f d := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_cases hdn : d ≤ n
  · -- Count functions constant on at least one d-dim affine subspace spanned by (x₀, v₁..v_d)
    let Cfg := (Fin n → ZMod 2) × (Fin d → (Fin n → ZMod 2))
    let affImg : Cfg → Finset (Fin n → Bool) := fun cfg =>
      Finset.univ.image (fun t : Fin d → ZMod 2 =>
        z2VecToBool (cfg.1 + ∑ i : Fin d, t i • cfg.2 i))
    let constOn : Finset (Fin n → Bool) → Finset ((Fin n → Bool) → Bool) := fun S =>
      Finset.univ.filter (fun f => ∃ b : Bool, ∀ x ∈ S, f x = b)
    have hcard_img : ∀ cfg : Cfg, LinearIndependent (ZMod 2) cfg.2 → (affImg cfg).card = 2 ^ d := by
      intro cfg hli
      have hinj : Function.Injective (fun t : Fin d → ZMod 2 =>
          z2VecToBool (cfg.1 + ∑ i : Fin d, t i • cfg.2 i)) := by
        intro t₁ t₂ heq
        have h1 : cfg.1 + ∑ i : Fin d, t₁ i • cfg.2 i = cfg.1 + ∑ i : Fin d, t₂ i • cfg.2 i := by
          have := congrArg boolVecToZ2 heq
          simpa [boolVecToZ2_z2VecToBool] using this
        have h2 : (∑ i : Fin d, t₁ i • cfg.2 i) = ∑ i : Fin d, t₂ i • cfg.2 i := add_left_cancel h1
        have h3 : (∑ i : Fin d, (t₁ i - t₂ i) • cfg.2 i) = 0 := by
          simp only [sub_smul, Finset.sum_sub_distrib, h2, sub_self]
        have h4 := (Fintype.linearIndependent_iff.mp hli) (fun i => t₁ i - t₂ i) h3
        funext i; exact sub_eq_zero.mp (h4 i)
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
        ZMod.card, Fintype.card_fin]
    have hcard_const : ∀ S : Finset (Fin n → Bool),
        (constOn S).card ≤ 2 * 2 ^ (2 ^ n - S.card) := by
      intro S
      let enc : ((Fin n → Bool) → Bool) → Bool × ({x : Fin n → Bool // x ∉ S} → Bool) :=
        fun f => (if h : S.Nonempty then f h.choose else false, fun y => f y.val)
      have hinj : Set.InjOn enc (constOn S : Set ((Fin n → Bool) → Bool)) := by
        intro f₁ hf₁ f₂ hf₂ heq
        have h1 := (Finset.mem_filter.mp hf₁).2
        have h2 := (Finset.mem_filter.mp hf₂).2
        rcases h1 with ⟨b₁, hb₁⟩
        rcases h2 with ⟨b₂, hb₂⟩
        funext x
        by_cases hx : x ∈ S
        · have hne : S.Nonempty := ⟨x, hx⟩
          have hfirst : (enc f₁).1 = (enc f₂).1 := congrArg Prod.fst heq
          simp only [enc, hne, dite_true] at hfirst
          rw [hb₁ x hx, hb₂ x hx, ← hb₁ hne.choose hne.choose_spec, ← hb₂ hne.choose hne.choose_spec, hfirst]
        · have hsec : (enc f₁).2 ⟨x, hx⟩ = (enc f₂).2 ⟨x, hx⟩ :=
            congrFun (congrArg Prod.snd heq) ⟨x, hx⟩
          exact hsec
      have hcard_le : (constOn S).card ≤ Fintype.card (Bool × ({x : Fin n → Bool // x ∉ S} → Bool)) := by
        rw [← Finset.card_image_of_injOn hinj]
        exact Finset.card_le_univ _
      have hsub_card : Fintype.card {x : Fin n → Bool // x ∉ S} = 2 ^ n - S.card := by
        rw [Fintype.card_subtype_compl, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_coe]
      rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, Fintype.card_bool, hsub_card] at hcard_le
      exact hcard_le
    let validCfgs : Finset Cfg := Finset.univ.filter (fun cfg => LinearIndependent (ZMod 2) cfg.2)
    let badFns : Finset ((Fin n → Bool) → Bool) := validCfgs.biUnion (fun cfg => constOn (affImg cfg))
    have hpow_le : 2 ^ d ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hdn
    have hbad_card : badFns.card < Fintype.card ((Fin n → Bool) → Bool) := by
      have h1 : badFns.card ≤ ∑ cfg ∈ validCfgs, (constOn (affImg cfg)).card := Finset.card_biUnion_le
      have h2 : (∑ cfg ∈ validCfgs, (constOn (affImg cfg)).card) ≤
          ∑ _cfg ∈ validCfgs, (2 * 2 ^ (2 ^ n - 2 ^ d)) := by
        refine Finset.sum_le_sum fun cfg hcfg => ?_
        rw [← hcard_img cfg (Finset.mem_filter.mp hcfg).2]
        exact hcard_const (affImg cfg)
      have h3 : validCfgs.card ≤ Fintype.card Cfg := Finset.card_le_univ _
      have hcfg_card : Fintype.card Cfg = 2 ^ (n * (d + 1)) := by
        dsimp only [Cfg]
        rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fun,
          ZMod.card, Fintype.card_fin, Fintype.card_fin, ← pow_mul, ← pow_add]
        congr 1; ring
      have htot : Fintype.card ((Fin n → Bool) → Bool) = 2 ^ (2 ^ n) := by
        rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      have h4 : badFns.card ≤ 2 ^ (n * (d + 1) + 1 + (2 ^ n - 2 ^ d)) := by
        calc badFns.card
            ≤ validCfgs.card * (2 * 2 ^ (2 ^ n - 2 ^ d)) := by simpa using h1.trans h2
          _ ≤ 2 ^ (n * (d + 1)) * (2 * 2 ^ (2 ^ n - 2 ^ d)) := by
              rw [← hcfg_card]; exact Nat.mul_le_mul_right _ h3
          _ = 2 ^ (n * (d + 1) + 1 + (2 ^ n - 2 ^ d)) := by
              rw [pow_add, pow_add, pow_one, mul_assoc]
      have hlt_exp : n * (d + 1) + 1 + (2 ^ n - 2 ^ d) < 2 ^ n := by omega
      rw [htot]
      exact lt_of_le_of_lt h4 (Nat.pow_lt_pow_right (by norm_num) hlt_exp)
    have hne_univ : badFns ≠ Finset.univ := by
      intro h; rw [h, Finset.card_univ] at hbad_card; exact lt_irrefl _ hbad_card
    have hex_f : ∃ f : (Fin n → Bool) → Bool, f ∉ badFns := by
      by_contra hall; push Not at hall
      exact hne_univ (Finset.eq_univ_iff_forall.mpr hall)
    rcases hex_f with ⟨f, hf_not_bad⟩
    refine ⟨f, ?_⟩
    intro x₀ V hV
    by_contra hconst
    push Not at hconst
    -- Every x, y in x₀ + V have f x = f y!
    have hconst_val : ∃ b : Bool, ∀ x : Fin n → Bool, boolVecToZ2 x - x₀ ∈ V → f x = b := by
      refine ⟨f (z2VecToBool x₀), fun x hx => ?_⟩
      exact hconst x (z2VecToBool x₀) hx (by
        change boolVecToZ2 (z2VecToBool x₀) - x₀ ∈ V
        rw [boolVecToZ2_z2VecToBool, sub_self]; exact V.zero_mem)
    -- Extract d linearly independent vectors in V via Module.finBasis!
    let bV := Module.finBasis (ZMod 2) V
    let v : Fin d → (Fin n → ZMod 2) := fun i => (bV (Fin.castLE hV i)).val
    have hv_li : LinearIndependent (ZMod 2) v := by
      have h1 : LinearIndependent (ZMod 2) (fun i : Fin d => bV (Fin.castLE hV i)) :=
        bV.linearIndependent.comp (Fin.castLE hV) (Fin.castLE_injective hV)
      exact h1.map' V.subtype V.ker_subtype
    have hf_in_const : f ∈ constOn (affImg (x₀, v)) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases hconst_val with ⟨b, hb⟩
      refine ⟨b, fun x hx => ?_⟩
      rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩
      apply hb
      rw [boolVecToZ2_z2VecToBool, add_sub_cancel_left]
      exact V.sum_mem fun i _ => V.smul_mem (t i) (bV (Fin.castLE hV i)).property
    have hf_bad : f ∈ badFns :=
      Finset.mem_biUnion.mpr ⟨(x₀, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_li⟩, hf_in_const⟩
    exact hf_not_bad hf_bad
  · -- d > n: vacuously every function is a d-disperser!
    refine ⟨fun _ => false, fun x₀ V hV => ?_⟩
    have hle : Module.finrank (ZMod 2) V ≤ n := by
      calc Module.finrank (ZMod 2) V
          ≤ Module.finrank (ZMod 2) (Fin n → ZMod 2) := Submodule.finrank_le V
        _ = n := by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    omega

/-- Unconditional existence of an `O(log n)`-dimensional affine disperser for every `n ≥ 1`. -/
theorem exists_sublinear_affineDisperser (n : ℕ) (hn : 1 ≤ n) :
    ∃ f : (Fin n → Bool) → Bool, IsAffineDisperser f (logDisperserDim n) :=
  exists_affineDisperser_of_budget (logDisperserDim_budget n hn)

/-- **Unconditional `4n - O(log n)` Full-`B_2` Circuit Lower Bound:**
For every `n ≥ 1`, there exists `f : (Fin n → Bool) → Bool` such that EVERY unrestricted 16-gate `B_2`
circuit computing `f` has size `C.size ≥ 4 * n - 8 * logDisperserDim n` (`= 4n - O(log n)`)! -/
theorem exists_func_b2_size_ge_4n_sub_log (n : ℕ) (hn : 1 ≤ n) :
    ∃ f : (Fin n → Bool) → Bool,
      ∀ (C : B2Circuit n 1), (∀ x : Fin n → Bool, C.eval x 0 = f x) →
        4 * n ≤ C.size + 8 * logDisperserDim n := by
  obtain ⟨f, hf⟩ := exists_sublinear_affineDisperser n hn
  exact ⟨f, fun C hcomp => affineDisperser_b2_size_ge_4n_minus_8d hf C hcomp⟩

/-! ### 5.2 Walsh–Hadamard Criterion & Parseval Barrier (Why Single-Key Weil `p^{-1/8}` Is Vacuous) -/

def z2Sign (z : ZMod 2) : ℤ := if z = 0 then 1 else -1

def boolSign (b : Bool) : ℤ := if b then -1 else 1

def z2Dot {n : ℕ} (a b : Fin n → ZMod 2) : ZMod 2 := ∑ i : Fin n, a i * b i

/-- Exact integer Walsh–Hadamard coefficient `W_f(α) = ∑_x (-1)^{f(x) + α·x}`. -/
def walshCoeff {n : ℕ} (f : (Fin n → Bool) → Bool) (α : Fin n → ZMod 2) : ℤ :=
  ∑ x : Fin n → Bool, boolSign (f x) * z2Sign (z2Dot α (boolVecToZ2 x))

theorem z2Sign_add (a b : ZMod 2) : z2Sign (a + b) = z2Sign a * z2Sign b := by
  fin_cases a <;> fin_cases b <;> decide

theorem z2Sign_sq (a : ZMod 2) : z2Sign a * z2Sign a = 1 := by
  fin_cases a <;> decide

theorem boolSign_sq (b : Bool) : boolSign b * boolSign b = 1 := by
  cases b <;> decide

theorem z2Dot_add_left {n : ℕ} (a b c : Fin n → ZMod 2) :
    z2Dot (a + b) c = z2Dot a c + z2Dot b c := by
  simp only [z2Dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem z2Dot_add_right {n : ℕ} (a b c : Fin n → ZMod 2) :
    z2Dot a (b + c) = z2Dot a b + z2Dot a c := by
  simp only [z2Dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem z2Dot_sub_right {n : ℕ} (a b c : Fin n → ZMod 2) :
    z2Dot a (b - c) = z2Dot a b + z2Dot a c := by
  have h : b - c = b + c := by funext i; exact z2_sub_eq_add (b i) (c i)
  rw [h, z2Dot_add_right]

theorem sum_z2Sign_dot {n : ℕ} (v : Fin n → ZMod 2) :
    (∑ α : Fin n → ZMod 2, z2Sign (z2Dot α v)) = if v = 0 then (2 ^ n : ℤ) else 0 := by
  by_cases hv : v = 0
  · subst hv
    have h0 : ∀ α : Fin n → ZMod 2, z2Sign (z2Dot α 0) = 1 := fun α => by
      simp [z2Dot, z2Sign]
    simp [h0, ZMod.card, Fintype.card_fin]
  · simp only [hv, ite_false]
    have hex : ∃ i : Fin n, v i = 1 := by
      by_contra hall; push Not at hall
      apply hv; funext i
      rcases z2_eq_zero_or_one (v i) with h0 | h1
      · exact h0
      · exact absurd h1 (hall i)
    rcases hex with ⟨i₀, hi₀⟩
    let e : (Fin n → ZMod 2) ≃ (Fin n → ZMod 2) :=
      { toFun := fun α => α + Pi.single i₀ 1
        invFun := fun α => α + Pi.single i₀ 1
        left_inv := fun α => by funext i; simp [add_assoc, z2_add_self]
        right_inv := fun α => by funext i; simp [add_assoc, z2_add_self] }
    have hflip : ∀ α, z2Sign (z2Dot (e α) v) = - z2Sign (z2Dot α v) := by
      intro α
      have hdot : z2Dot (Pi.single i₀ (1 : ZMod 2)) v = 1 := by
        unfold z2Dot
        rw [Finset.sum_eq_single i₀]
        · simp [hi₀]
        · intro j _ hji; simp [Pi.single_eq_of_ne hji]
        · intro h; exact absurd (Finset.mem_univ i₀) h
      have h1 : z2Dot (e α) v = z2Dot α v + 1 := by
        change z2Dot (α + Pi.single i₀ 1) v = _; rw [z2Dot_add_left, hdot]
      rw [h1, z2Sign_add]
      have hneg : z2Sign 1 = -1 := by decide
      rw [hneg]; ring
    have hsum : (∑ α : Fin n → ZMod 2, z2Sign (z2Dot α v)) =
        ∑ α : Fin n → ZMod 2, z2Sign (z2Dot (e α) v) :=
      (Equiv.sum_comp e (fun α => z2Sign (z2Dot α v))).symm
    have hneg_sum : (∑ α : Fin n → ZMod 2, z2Sign (z2Dot (e α) v)) =
        - ∑ α : Fin n → ZMod 2, z2Sign (z2Dot α v) := by
      simp only [hflip, Finset.sum_neg_distrib]
    linarith

/-- **Exact Walsh–Hadamard Parseval Identity:** `∑_α W_f(α)^2 = 4^n`. -/
theorem walsh_parseval {n : ℕ} (f : (Fin n → Bool) → Bool) :
    (∑ α : Fin n → ZMod 2, (walshCoeff f α) ^ 2) = (2 ^ n : ℤ) * (2 ^ n : ℤ) := by
  have hexp : ∀ α : Fin n → ZMod 2, (walshCoeff f α) ^ 2 =
      ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
        boolSign (f x) * boolSign (f y) * z2Sign (z2Dot α (boolVecToZ2 x + boolVecToZ2 y)) := by
    intro α
    rw [sq, walshCoeff, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [z2Dot_add_right, z2Sign_add]; ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hinner : ∀ x : Fin n → Bool,
      (∑ α : Fin n → ZMod 2, ∑ y : Fin n → Bool,
        boolSign (f x) * boolSign (f y) * z2Sign (z2Dot α (boolVecToZ2 x + boolVecToZ2 y))) = (2 ^ n : ℤ) := by
    intro x
    rw [Finset.sum_comm]
    have hterm : ∀ y : Fin n → Bool,
        (∑ α : Fin n → ZMod 2,
          boolSign (f x) * boolSign (f y) * z2Sign (z2Dot α (boolVecToZ2 x + boolVecToZ2 y))) =
        if y = x then (2 ^ n : ℤ) else 0 := by
      intro y
      rw [← Finset.mul_sum, sum_z2Sign_dot]
      by_cases hyx : y = x
      · subst hyx
        have h0 : boolVecToZ2 y + boolVecToZ2 y = 0 := by funext i; exact z2_add_self _
        simp [h0, boolSign_sq]
      · have hnz : boolVecToZ2 x + boolVecToZ2 y ≠ 0 := by
          intro h0; apply hyx; funext i
          have hi : boolToZ2 (x i) + boolToZ2 (y i) = 0 := congrFun h0 i
          cases hx : x i <;> cases hy : y i <;> simp [hx, hy, boolToZ2] at hi ⊢
        simp [hyx, hnz]
    simp [hterm]
  simp [hinner, Fintype.card_bool, Fintype.card_fin]

/-- **Parseval Barrier (`walsh_parseval_barrier`):**
Every Boolean function `f : (Fin n → Bool) → Bool` has some `α` with `W_f(α)^2 ≥ 2^n`,
so `max_α |W_f(α)| ≥ 2^{n/2}`. Consequently, Walsh/Fourier bounds (including single-key Weil `p^{-1/8}`)
can NEVER establish `d < n/2 + 1` and are mathematically blocked from giving nontrivial `4n - 8d` bounds! -/
theorem walsh_parseval_barrier {n : ℕ} (f : (Fin n → Bool) → Bool) :
    ∃ α : Fin n → ZMod 2, (2 ^ n : ℤ) ≤ (walshCoeff f α) ^ 2 := by
  by_contra hall
  push Not at hall
  have hlt : (∑ α : Fin n → ZMod 2, (walshCoeff f α) ^ 2) <
      ∑ _α : Fin n → ZMod 2, (2 ^ n : ℤ) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun α _ => hall α
  rw [walsh_parseval] at hlt
  have hcard : (∑ _α : Fin n → ZMod 2, (2 ^ n : ℤ)) = (2 ^ n : ℤ) * (2 ^ n : ℤ) := by
    simp [ZMod.card, Fintype.card_fin]
  omega

/-- Helper: every linear functional `ℓ : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2` equals `z2Dot α`. -/
theorem exists_z2Dot_of_linearMap {n : ℕ} (ℓ : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2) :
    ∃ α : Fin n → ZMod 2, ∀ v, ℓ v = z2Dot α v := by
  refine ⟨fun i => ℓ (Pi.single i 1), fun v => ?_⟩
  have hv : v = ∑ i : Fin n, v i • Pi.single i (1 : ZMod 2) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  unfold z2Dot
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]

/-- Helper: for any subspace `V` and vector `u ∉ V`, there exists `α` orthogonal to `V` with `z2Dot α u = 1`. -/
theorem exists_orth_vec_ne_zero {n : ℕ} (V : Submodule (ZMod 2) (Fin n → ZMod 2))
    {u : Fin n → ZMod 2} (hu : u ∉ V) :
    ∃ α : Fin n → ZMod 2, (∀ v ∈ V, z2Dot α v = 0) ∧ z2Dot α u = 1 := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨W, hcompl⟩ := Submodule.exists_isCompl V
  -- Decompose u = v₀ + w₀ with v₀ ∈ V, w₀ ∈ W, w₀ ≠ 0!
  have hmem_sup : u ∈ V ⊔ W := by rw [hcompl.sup_eq_top]; exact Submodule.mem_top
  rcases Submodule.mem_sup.mp hmem_sup with ⟨v₀, hv₀, w₀, hw₀, huvw⟩
  have hw₀_ne : w₀ ≠ 0 := by
    intro h0; rw [h0, add_zero] at huvw; exact hu (huvw ▸ hv₀)
  -- Build a linear functional on W mapping w₀ ↦ 1 (using complement of span {w₀} in W)
  let L : Submodule (ZMod 2) W := Submodule.span (ZMod 2) {⟨w₀, hw₀⟩}
  obtain ⟨W', hW'⟩ := Submodule.exists_isCompl L
  -- Define functional on V ⊕ W via (v, w) ↦ coord of w in L
  let projW : (Fin n → ZMod 2) →ₗ[ZMod 2] W :=
    (Submodule.projectionOnto W V hcompl.symm)
  let projL : W →ₗ[ZMod 2] L :=
    (Submodule.projectionOnto L W' hW')
  -- On L = span {w₀}, every element is c • w₀ uniquely (since w₀ ≠ 0 in ZMod 2: either 0 or w₀!)
  let toZ2 : L →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun x => if x.val.val = 0 then 0 else 1
      map_add' := by
        intro x y
        have hmem : ∀ z : L, z.val.val = 0 ∨ z.val.val = w₀ := by
          intro z
          rcases Submodule.mem_span_singleton.mp z.property with ⟨c, hc⟩
          have hc' : c • w₀ = z.val.val := congrArg Subtype.val hc
          rcases z2_eq_zero_or_one c with rfl | rfl
          · left; rw [← hc', zero_smul]
          · right; rw [← hc', one_smul]
        rcases hmem x with hx | hx <;> rcases hmem y with hy | hy
        · simp [hx, hy]
        · simp [hx, hy, hw₀_ne]
        · simp [hx, hy, hw₀_ne]
        · have hw00 : w₀ + w₀ = 0 := by funext i; exact z2_add_self _
          simp [hx, hy, hw₀_ne, hw00, z2_add_self]
      map_smul' := by
        intro c x
        rcases z2_eq_zero_or_one c with rfl | rfl
        · simp
        · simp }
  let ℓ : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 := toZ2.comp (projL.comp projW)
  obtain ⟨α, hα⟩ := exists_z2Dot_of_linearMap ℓ
  refine ⟨α, fun v hv => ?_, ?_⟩
  · rw [← hα]
    have hpw : projW v = 0 := Submodule.projectionOnto_apply_right hcompl.symm ⟨v, hv⟩
    simp [ℓ, hpw]
  · rw [← hα, ← huvw, map_add]
    have hpw_v : projW v₀ = 0 := Submodule.projectionOnto_apply_right hcompl.symm ⟨v₀, hv₀⟩
    have hpw_w : projW w₀ = ⟨w₀, hw₀⟩ := Submodule.projectionOnto_apply_left hcompl.symm ⟨w₀, hw₀⟩
    have hpl_w : projL ⟨w₀, hw₀⟩ = ⟨⟨w₀, hw₀⟩, Submodule.subset_span (Set.mem_singleton _)⟩ :=
      Submodule.projectionOnto_apply_left hW' ⟨⟨w₀, hw₀⟩, Submodule.subset_span (Set.mem_singleton _)⟩
    simp [ℓ, hpw_v, hpw_w, hpl_w, toZ2, hw₀_ne]

/-- **Fourier / Walsh Affine-Disperser Criterion (`isAffineDisperser_of_walshBound`):**
If `|W_f(α)| < 2^d` for EVERY `α ∈ 𝔽₂ⁿ`, then `f` is a `d`-dimensional affine disperser! -/
theorem isAffineDisperser_of_walshBound {n d : ℕ} {f : (Fin n → Bool) → Bool}
    (hW : ∀ α : Fin n → ZMod 2, |walshCoeff f α| < (2 ^ d : ℤ)) :
    IsAffineDisperser f d := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro x₀ V hV
  by_contra hconst
  push Not at hconst
  obtain ⟨b, hb⟩ : ∃ b : Bool, ∀ x : Fin n → Bool, boolVecToZ2 x - x₀ ∈ V → f x = b :=
    ⟨f (z2VecToBool x₀), fun x hx =>
      hconst x (z2VecToBool x₀) hx (by
        change boolVecToZ2 (z2VecToBool x₀) - x₀ ∈ V
        rw [boolVecToZ2_z2VecToBool, sub_self]; exact V.zero_mem)⟩
  let Vorth : Finset (Fin n → ZMod 2) := Finset.univ.filter (fun α => ∀ v ∈ V, z2Dot α v = 0)
  have h0_mem : (0 : Fin n → ZMod 2) ∈ Vorth :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v _ => by simp [z2Dot]⟩
  have hVorth_ne : Vorth.Nonempty := ⟨0, h0_mem⟩
  -- Orthogonality sum over V⊥
  have horth_sum : ∀ u : Fin n → ZMod 2,
      (∑ α ∈ Vorth, z2Sign (z2Dot α u)) = if u ∈ V then (Vorth.card : ℤ) else 0 := by
    intro u
    by_cases hu : u ∈ V
    · simp only [hu, ite_true]
      have hall1 : ∀ α ∈ Vorth, z2Sign (z2Dot α u) = 1 := fun α hα => by
        rw [(Finset.mem_filter.mp hα).2 u hu]; rfl
      rw [Finset.sum_congr rfl hall1, Finset.sum_const, nsmul_eq_mul, mul_one]
    · simp only [hu, ite_false]
      obtain ⟨β, hβV, hβu⟩ := exists_orth_vec_ne_zero V hu
      have hshift : ∀ α, α ∈ Vorth ↔ α + β ∈ Vorth := by
        intro α; simp only [Vorth, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h v hv; rw [z2Dot_add_left, h v hv, hβV v hv, add_zero]
        · intro h v hv
          have := h v hv; rw [z2Dot_add_left, hβV v hv, add_zero] at this; exact this
      have hsum_eq : (∑ α ∈ Vorth, z2Sign (z2Dot (α + β) u)) = ∑ α ∈ Vorth, z2Sign (z2Dot α u) := by
        refine Finset.sum_bij (fun α _ => α + β) (fun α hα => (hshift α).mp hα) ?_ ?_ (fun _ _ => rfl)
        · intro a₁ _ a₂ _ heq; exact add_right_cancel heq
        · intro a ha
          refine ⟨a + β, (hshift (a + β)).mpr ?_, ?_⟩
          · have hcancel : a + β + β = a := by funext i; simp [add_assoc, z2_add_self]
            rwa [hcancel]
          · funext i; simp [add_assoc, z2_add_self]
      have hflip : ∀ α, z2Sign (z2Dot (α + β) u) = - z2Sign (z2Dot α u) := by
        intro α; rw [z2Dot_add_left, hβu, z2Sign_add]
        have h1 : z2Sign 1 = -1 := rfl
        rw [h1]; ring
      rw [Finset.sum_congr rfl (fun α _ => hflip α), Finset.sum_neg_distrib] at hsum_eq
      linarith
  -- Compute S_tot = ∑_{α ∈ V⊥} z2Sign(α·x₀) * walshCoeff f α
  let Stot : ℤ := ∑ α ∈ Vorth, z2Sign (z2Dot α x₀) * walshCoeff f α
  have hStot_eq : Stot = (Vorth.card : ℤ) * (boolSign b * (Fintype.card V : ℤ)) := by
    dsimp only [Stot, walshCoeff]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ x : Fin n → Bool,
        (∑ α ∈ Vorth, z2Sign (z2Dot α x₀) * (boolSign (f x) * z2Sign (z2Dot α (boolVecToZ2 x)))) =
        if boolVecToZ2 x - x₀ ∈ V then (Vorth.card : ℤ) * boolSign b else 0 := by
      intro x
      have hfact : ∀ α ∈ Vorth,
          z2Sign (z2Dot α x₀) * (boolSign (f x) * z2Sign (z2Dot α (boolVecToZ2 x))) =
          boolSign (f x) * z2Sign (z2Dot α (boolVecToZ2 x - x₀)) := by
        intro α _
        rw [z2Dot_sub_right, z2Sign_add]; ring
      rw [Finset.sum_congr rfl hfact, ← Finset.mul_sum, horth_sum]
      by_cases hx : boolVecToZ2 x - x₀ ∈ V
      · simp [hx, hb x hx, mul_comm]
      · simp [hx]
    simp_rw [hinner, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hcard_coset : (Finset.univ.filter (fun x : Fin n → Bool => boolVecToZ2 x - x₀ ∈ V)).card = Fintype.card V := by
      refine Finset.card_bij (fun x hx => ⟨boolVecToZ2 x - x₀, (Finset.mem_filter.mp hx).2⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_ |>.trans (Finset.card_univ)
      · intro x₁ _ x₂ _ heq
        have h1 : boolVecToZ2 x₁ - x₀ = boolVecToZ2 x₂ - x₀ := congrArg Subtype.val heq
        have h2 : boolVecToZ2 x₁ = boolVecToZ2 x₂ := sub_left_inj.mp h1
        have h3 := congrArg z2VecToBool h2
        simpa [z2VecToBool_boolVecToZ2] using h3
      · intro v _
        refine ⟨z2VecToBool (x₀ + v.val), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [boolVecToZ2_z2VecToBool, add_sub_cancel_left]; exact v.property
        · apply Subtype.ext
          change boolVecToZ2 (z2VecToBool (x₀ + v.val)) - x₀ = v.val
          rw [boolVecToZ2_z2VecToBool, add_sub_cancel_left]
    rw [hcard_coset]; ring
  -- Lower bound |Stot| ≥ |V⊥| * 2^d
  have hcardV : Fintype.card V = 2 ^ Module.finrank (ZMod 2) V := by
    have he := Module.finBasis (ZMod 2) V |>.equivFun
    rw [Fintype.card_congr he.toEquiv, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hge_pow : (2 ^ d : ℤ) ≤ (Fintype.card V : ℤ) := by
    rw [hcardV]; exact_mod_cast Nat.pow_le_pow_right (by norm_num) hV
  have habs_Stot : (Vorth.card : ℤ) * (2 ^ d : ℤ) ≤ |Stot| := by
    have hb1 : |boolSign b| = 1 := by cases b <;> decide
    rw [hStot_eq, abs_mul, abs_mul, hb1, one_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left hge_pow (Nat.cast_nonneg _)
  -- Upper bound |Stot| < |V⊥| * 2^d
  have hlt_Stot : |Stot| < (Vorth.card : ℤ) * (2 ^ d : ℤ) := by
    calc |Stot|
        ≤ ∑ α ∈ Vorth, |z2Sign (z2Dot α x₀) * walshCoeff f α| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ α ∈ Vorth, |walshCoeff f α| := by
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [abs_mul]
          have h1 : |z2Sign (z2Dot α x₀)| = 1 := by
            unfold z2Sign; split_ifs <;> decide
          rw [h1, one_mul]
      _ < ∑ _α ∈ Vorth, (2 ^ d : ℤ) := Finset.sum_lt_sum_of_nonempty hVorth_ne fun α _ => hW α
      _ = (Vorth.card : ℤ) * (2 ^ d : ℤ) := by rw [Finset.sum_const, nsmul_eq_mul]
  omega

/-! ### 5.3 Explicit Inner Product `IP_k` (`d = k + 1`, `2 * k ≤ C.size + 4`) -/

/-- Explicit Inner Product function `IP_k(x₁..x_k, y₁..y_k) = ∑_{i=1}^k x_i y_i (mod 2)`. -/
def innerProdFn (k : ℕ) (x : Fin (2 * k) → Bool) : Bool :=
  z2ToBool (∑ i : Fin k, boolToZ2 (x ⟨i.val, by omega⟩) * boolToZ2 (x ⟨k + i.val, by omega⟩))

/-- **Explicit Disperser Proof (`innerProd_isAffineDisperser`):**
`IP_k` is a `(k + 1)`-dimensional affine disperser on `2k` bits! (Totally-isotropic symplectic proof.) -/
theorem innerProd_isAffineDisperser (k : ℕ) : IsAffineDisperser (innerProdFn k) (k + 1) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro x₀ V hV
  by_contra hconst
  push Not at hconst
  have hip : ∀ u : Fin (2 * k) → ZMod 2,
      boolToZ2 (innerProdFn k (z2VecToBool u)) =
        ∑ i : Fin k, u ⟨i.val, by omega⟩ * u ⟨k + i.val, by omega⟩ := by
    intro u
    unfold innerProdFn
    rw [boolToZ2_z2ToBool]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [z2VecToBool, boolToZ2_z2ToBool]
  -- Define the symplectic swap involution J : i ↔ k + i
  let J : (Fin (2 * k) → ZMod 2) →ₗ[ZMod 2] (Fin (2 * k) → ZMod 2) :=
    { toFun := fun v j => if h : j.val < k then v ⟨k + j.val, by omega⟩ else v ⟨j.val - k, by omega⟩
      map_add' := fun u v => by funext j; simp only [Pi.add_apply]; split_ifs <;> rfl
      map_smul' := fun c v => by funext j; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> rfl }
  have hJ_dot : ∀ u v : Fin (2 * k) → ZMod 2,
      z2Dot (J u) v = ∑ i : Fin k, (u ⟨k + i.val, by omega⟩ * v ⟨i.val, by omega⟩ +
        u ⟨i.val, by omega⟩ * v ⟨k + i.val, by omega⟩) := by
    intro u v
    unfold z2Dot
    have hsplit : (∑ j : Fin (2 * k), J u j * v j) =
        (∑ i : Fin k, J u ⟨i.val, by omega⟩ * v ⟨i.val, by omega⟩) +
        (∑ i : Fin k, J u ⟨k + i.val, by omega⟩ * v ⟨k + i.val, by omega⟩) := by
      have hcast : ∀ (m : ℕ) (f : Fin (m + m) → ZMod 2),
          (∑ j : Fin (m + m), f j) =
          (∑ i : Fin m, f (Fin.castAdd m i)) + (∑ i : Fin m, f (Fin.natAdd m i)) :=
        fun m f => Fin.sum_univ_add f
      have h2k : 2 * k = k + k := by omega
      let f' : Fin (k + k) → ZMod 2 := fun j => J u ⟨j.val, by omega⟩ * v ⟨j.val, by omega⟩
      have hsum_eq : (∑ j : Fin (2 * k), J u j * v j) = ∑ j : Fin (k + k), f' j := by
        refine Finset.sum_bij (fun j _ => ⟨j.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (@congrArg (Fin (k + k)) ℕ _ _ Fin.val h))
          (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun _ _ => rfl)
      rw [hsum_eq, hcast k f']
      rfl
    rw [hsplit, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : J u ⟨i.val, by omega⟩ = u ⟨k + i.val, by omega⟩ := by simp [J, i.isLt]
    have h2 : J u ⟨k + i.val, by omega⟩ = u ⟨i.val, by omega⟩ := by
      have hnot : ¬ (k + i.val < k) := by omega
      have hsub : k + i.val - k = i.val := by omega
      simp only [J, LinearMap.coe_mk, AddHom.coe_mk, hnot, dite_false, hsub]
    rw [h1, h2]
  -- Since IP_k is constant on x₀ + V, for all u, v ∈ V, z2Dot (J u) v = 0!
  have hiso : ∀ u ∈ V, ∀ v ∈ V, z2Dot (J u) v = 0 := by
    intro u hu v hv
    have hval_eq : ∀ w ∈ V,
        boolToZ2 (innerProdFn k (z2VecToBool (x₀ + w))) = boolToZ2 (innerProdFn k (z2VecToBool x₀)) := by
      intro w hw
      congr 1
      exact hconst (z2VecToBool (x₀ + w)) (z2VecToBool x₀)
        (by change boolVecToZ2 (z2VecToBool (x₀ + w)) - x₀ ∈ V; rw [boolVecToZ2_z2VecToBool, add_sub_cancel_left]; exact hw)
        (by change boolVecToZ2 (z2VecToBool x₀) - x₀ ∈ V; rw [boolVecToZ2_z2VecToBool, sub_self]; exact V.zero_mem)
    have h1 := hval_eq (u + v) (V.add_mem hu hv)
    have h2 := hval_eq u hu
    have h3 := hval_eq v hv
    rw [hip, hip] at h1 h2 h3
    have h4 : (∑ i : Fin k, ((x₀ + (u + v)) ⟨i.val, by omega⟩ * (x₀ + (u + v)) ⟨k + i.val, by omega⟩ +
        (x₀ + u) ⟨i.val, by omega⟩ * (x₀ + u) ⟨k + i.val, by omega⟩ +
        (x₀ + v) ⟨i.val, by omega⟩ * (x₀ + v) ⟨k + i.val, by omega⟩ +
        x₀ ⟨i.val, by omega⟩ * x₀ ⟨k + i.val, by omega⟩)) = 0 := by
      simp only [Finset.sum_add_distrib]
      rw [h1, h2, h3]
      calc _ = ((∑ i : Fin k, x₀ ⟨i.val, by omega⟩ * x₀ ⟨k + i.val, by omega⟩) +
                (∑ i : Fin k, x₀ ⟨i.val, by omega⟩ * x₀ ⟨k + i.val, by omega⟩)) +
               ((∑ i : Fin k, x₀ ⟨i.val, by omega⟩ * x₀ ⟨k + i.val, by omega⟩) +
                (∑ i : Fin k, x₀ ⟨i.val, by omega⟩ * x₀ ⟨k + i.val, by omega⟩)) := by abel
        _ = 0 := by simp [z2_add_self]
    rw [hJ_dot, ← h4]
    have hpol : ∀ a b c d e g : ZMod 2,
        d * e + c * g =
          (a + (c + e)) * (b + (d + g)) + (a + c) * (b + d) + (a + e) * (b + g) + a * b := by
      intro a b c d e g
      have h2 : (2 : ZMod 2) = 0 := rfl
      have h4 : (4 : ZMod 2) = 0 := rfl
      calc d * e + c * g
          = d * e + c * g + 4 * (a * b) + 2 * (a * d + a * g + b * c + b * e + c * d + e * g) := by
              rw [h2, h4]; ring
        _ = _ := by ring
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply]
    exact hpol _ _ _ _ _ _
  -- Show finrank V ≤ 2k - finrank V via V ⊆ ker (evV ∘ J) where evV is surjective onto V → ZMod 2!
  let bV := Module.finBasis (ZMod 2) V
  let evV : (Fin (2 * k) → ZMod 2) →ₗ[ZMod 2] (Fin (Module.finrank (ZMod 2) V) → ZMod 2) :=
    { toFun := fun α r => z2Dot α (bV r).val
      map_add' := fun a b => by funext r; exact z2Dot_add_left a b _
      map_smul' := fun c a => by
        funext r; simp only [z2Dot, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum] }
  let Φ := evV.comp J
  have hsub_ker : V ≤ LinearMap.ker Φ := by
    intro u hu
    rw [LinearMap.mem_ker]
    funext r
    exact hiso u hu (bV r).val (bV r).property
  have hJ_surj : Function.Surjective J := by
    intro y
    refine ⟨J y, ?_⟩
    funext j
    by_cases hj : j.val < k
    · have hnot : ¬ (k + j.val < k) := by omega
      have hsub : k + j.val - k = j.val := by omega
      simp [J, hj, hnot, hsub]
    · have hlt : j.val - k < k := by omega
      have hadd : k + (j.val - k) = j.val := by omega
      simp [J, hj, hlt, hadd]
  have hevV_surj : Function.Surjective evV := by
    intro t
    -- Build functional on V sending bV r ↦ t r, extend to Fin (2k) → ZMod 2 via complement!
    obtain ⟨W, hW⟩ := Submodule.exists_isCompl V
    let projV : (Fin (2 * k) → ZMod 2) →ₗ[ZMod 2] V := Submodule.projectionOnto V W hW
    let gV : V →ₗ[ZMod 2] ZMod 2 := bV.constr (ZMod 2) t
    obtain ⟨α, hα⟩ := exists_z2Dot_of_linearMap (gV.comp projV)
    refine ⟨α, ?_⟩
    funext r
    change z2Dot α (bV r).val = t r
    rw [← hα]
    have hp : projV (bV r).val = bV r := Submodule.projectionOnto_apply_left hW (bV r)
    simp [gV, hp]
  have hΦ_surj : Function.Surjective Φ := hevV_surj.comp hJ_surj
  have hrk := LinearMap.finrank_range_add_finrank_ker Φ
  have hrng : Module.finrank (ZMod 2) (LinearMap.range Φ) = Module.finrank (ZMod 2) V := by
    rw [LinearMap.range_eq_top.mpr hΦ_surj, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hdom : Module.finrank (ZMod 2) (Fin (2 * k) → ZMod 2) = 2 * k := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hle_ker : Module.finrank (ZMod 2) V ≤ Module.finrank (ZMod 2) (LinearMap.ker Φ) :=
    Submodule.finrank_mono hsub_ker
  omega

/-- Immediate explicit full-`B_2` lower bound on `IP_k` from Demenkov–Kulikov `3n - 4d`:
`2 * k ≤ C.size + 4` for every unrestricted `B_2` circuit computing `IP_k`! -/
theorem innerProd_b2_size_ge (k : ℕ) (C : B2Circuit (2 * k) 1)
    (hcomp : ∀ x : Fin (2 * k) → Bool, C.eval x 0 = innerProdFn k x) :
    2 * k ≤ C.size + 4 := by
  have h := affineDisperser_b2_size_ge_3n (innerProd_isAffineDisperser k) C hcomp
  omega

/-! ### 5.4 Bit-Surjective Multi-Point Pullback (`B2Circuit (m * L) 1 → FairState m`) -/

/-- Block encoding mapping `x : Fin m → Bool` to `m` blocks of `L` bits using `(u₀, u₁)`. -/
def blockEncode {m L : ℕ} (u₀ u₁ : Fin L → Bool) (x : Fin m → Bool) : Fin (m * L) → Bool :=
  fun idx =>
    if hq : idx.val / L < m then
      if hr : idx.val % L < L then
        if x ⟨idx.val / L, hq⟩ then u₁ ⟨idx.val % L, hr⟩ else u₀ ⟨idx.val % L, hr⟩
      else false
    else false

/-- Pull a `B2Wire (m * L) g` back to `(AWire, Bool)` (wire + input polarity) under `blockEncode u₀ u₁`. -/
def blockPullWire {m L g : ℕ} (hL : 0 < L) (u₀ u₁ : Fin L → Bool) : B2Wire (m * L) g → AWire × Bool
  | .gate v => (.wire (m + v.val), false)
  | .input idx =>
      let r : Fin L := ⟨idx.val % L, Nat.mod_lt idx.val hL⟩
      if u₀ r = u₁ r then (.const (u₀ r), false)
      else (.wire (idx.val / L), u₀ r)

/-- Pull a `B2Program (m * L) g` back into a topologically ordered `List AcycGate` on `m` inputs! -/
def b2ProgramBlockPull {m L : ℕ} (hL : 0 < L) (u₀ u₁ : Fin L → Bool) :
    ∀ {g : ℕ}, B2Program (m * L) g → List AcycGate
  | 0, .empty => []
  | g + 1, .gate prev line =>
      let pl := blockPullWire hL u₀ u₁ line.left
      let pr := blockPullWire hL u₀ u₁ line.right
      b2ProgramBlockPull hL u₀ u₁ prev ++
        [⟨m + g, line.op.flipInputs pl.2 pr.2, pl.1, pr.1⟩]

theorem b2ProgramBlockPull_length {m L : ℕ} (hL : 0 < L) (u₀ u₁ : Fin L → Bool) :
    ∀ {g : ℕ} (P : B2Program (m * L) g), (b2ProgramBlockPull hL u₀ u₁ P).length = g
  | 0, .empty => rfl
  | _ + 1, .gate prev _ => by simp [b2ProgramBlockPull, b2ProgramBlockPull_length hL u₀ u₁ prev]

theorem bool_xor_ite_of_ne {b₀ b₁ x : Bool} (hne : b₀ ≠ b₁) :
    xor b₀ x = if x = true then b₁ else b₀ := by
  cases b₀ <;> cases b₁ <;> cases x <;> simp_all

theorem b2ProgramBlockPull_valid_and_avail {m L : ℕ} (hL : 0 < L) (u₀ u₁ : Fin L → Bool) :
    ∀ {g : ℕ} (P : B2Program (m * L) g),
      AcycValid (Finset.range m) (b2ProgramBlockPull hL u₀ u₁ P) ∧
      acycFinalAvail (Finset.range m) (b2ProgramBlockPull hL u₀ u₁ P) = Finset.range (m + g)
  | 0, .empty => ⟨trivial, by simp [b2ProgramBlockPull, acycFinalAvail]⟩
  | g + 1, .gate prev line => by
      obtain ⟨hv, ha⟩ := b2ProgramBlockPull_valid_and_avail hL u₀ u₁ prev
      have hwire_av : ∀ (w : B2Wire (m * L) g) (x : ℕ),
          (blockPullWire hL u₀ u₁ w).1 = .wire x → x ∈ Finset.range (m + g) := by
        intro w x hx
        cases w with
        | gate v =>
            simp only [blockPullWire] at hx; injection hx with hx; subst hx
            simp
        | input idx =>
            simp only [blockPullWire] at hx
            by_cases heq : u₀ ⟨idx.val % L, Nat.mod_lt idx.val hL⟩ = u₁ ⟨idx.val % L, Nat.mod_lt idx.val hL⟩
            · simp [heq] at hx
            · simp only [heq, ite_false] at hx; injection hx with hx; subst hx
              have hq : idx.val / L < m :=
                Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (Nat.mul_comm m L))
              simp; omega
      have hlast : AcycValid (Finset.range (m + g))
          [⟨m + g, line.op.flipInputs (blockPullWire hL u₀ u₁ line.left).2 (blockPullWire hL u₀ u₁ line.right).2,
            (blockPullWire hL u₀ u₁ line.left).1, (blockPullWire hL u₀ u₁ line.right).1⟩] :=
        ⟨by simp, hwire_av line.left, hwire_av line.right, trivial⟩
      refine ⟨acycValid_append hv (ha.symm ▸ hlast), ?_⟩
      rw [b2ProgramBlockPull, acycFinalAvail_append, ha]
      simp only [acycFinalAvail]
      ext w; simp only [Finset.mem_insert, Finset.mem_range]; omega

theorem b2ProgramBlockPull_eval {m L : ℕ} (hL : 0 < L) (u₀ u₁ : Fin L → Bool) :
    ∀ {g : ℕ} (P : B2Program (m * L) g) (val : ℕ → Bool),
      (∀ i : Fin m, evalAcyc val (b2ProgramBlockPull hL u₀ u₁ P) i.val = val i.val) ∧
      (∀ u : Fin g, evalAcyc val (b2ProgramBlockPull hL u₀ u₁ P) (m + u.val) =
        P.eval (blockEncode u₀ u₁ (fun i => val i.val)) u)
  | 0, .empty, val => ⟨fun _ => rfl, fun u => Fin.elim0 u⟩
  | g + 1, .gate prev line, val => by
      obtain ⟨hi_prev, hu_prev⟩ := b2ProgramBlockPull_eval hL u₀ u₁ prev val
      have hpull_wire : ∀ w : B2Wire (m * L) g,
          xor (blockPullWire hL u₀ u₁ w).2
            (evalAWire (evalAcyc val (b2ProgramBlockPull hL u₀ u₁ prev)) (blockPullWire hL u₀ u₁ w).1) =
          prev.trace (blockEncode u₀ u₁ (fun i => val i.val)) w := by
        intro w
        cases w with
        | gate v => simpa [blockPullWire, evalAWire, B2Program.trace] using hu_prev v
        | input idx =>
            have hq : idx.val / L < m :=
              Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (Nat.mul_comm m L))
            have hr : idx.val % L < L := Nat.mod_lt idx.val hL
            simp only [blockPullWire, B2Program.trace, blockEncode, hq, hr, dite_true]
            by_cases heq : u₀ ⟨idx.val % L, hr⟩ = u₁ ⟨idx.val % L, hr⟩
            · simp [heq, evalAWire]
            · simp only [heq, ite_false, evalAWire, hi_prev ⟨idx.val / L, hq⟩]
              exact bool_xor_ite_of_ne heq
      constructor
      · intro i
        rw [b2ProgramBlockPull, evalAcyc_append]; simp only [evalAcyc]
        have hne : i.val ≠ m + g := by omega
        rw [Function.update_of_ne hne, hi_prev i]
      · intro u
        rw [b2ProgramBlockPull, evalAcyc_append]; simp only [evalAcyc]
        cases u using Fin.lastCases with
        | last =>
            simp only [Fin.val_last, Function.update_self, B2Program.eval_gate_last, B2Op.flipInputs]
            rw [hpull_wire line.left, hpull_wire line.right]
        | cast u' =>
            have hne : m + u'.val ≠ m + g := by omega
            simp only [Fin.val_castSucc, Function.update_of_ne hne, B2Program.eval_gate_castSucc]
            exact hu_prev u'

/-- Compile a multi-point `B2Circuit (m * L) 1` on `blockEncode u₀ u₁` into a `FairState m`
with IDENTICAL gate count `size = C.size` and `pairs = []`, `activeDim = m`! -/
def b2CircuitBlockPullback {m L : ℕ} (hL : 0 < L) (u₀ u₁ : Fin L → Bool)
    (C : B2Circuit (m * L) 1) : FairState m where
  params := Finset.range m
  auxs := ∅
  pairs := []
  eqs := []
  acyc := b2ProgramBlockPull hL u₀ u₁ C.program
  outWire := (blockPullWire hL u₀ u₁ (C.outputs 0)).1
  outNeg := (blockPullWire hL u₀ u₁ (C.outputs 0)).2
  phiConst := 0
  phiCol := fun w => if h : w < m then Pi.single (⟨w, h⟩ : Fin m) (1 : ZMod 2) else 0
  hDisjPA := Finset.disjoint_empty_right _
  hPairs := trivial
  hEqs :=
    { hlen := rfl
      hsub := fun _ h => by cases h
      hwt := fun _ h => by cases h
      hFair := fun _ _ _ _ h => (Finset.notMem_empty _ h).elim }
  hAcyc := by simpa [Finset.union_empty] using (b2ProgramBlockPull_valid_and_avail hL u₀ u₁ C.program).1
  hOut := by
    intro w hw
    rw [Finset.union_empty, (b2ProgramBlockPull_valid_and_avail hL u₀ u₁ C.program).2]
    cases h : C.outputs 0 with
    | gate v => simp [h, blockPullWire] at hw; subst hw; simp
    | input idx =>
        simp only [h, blockPullWire] at hw
        by_cases heq : u₀ ⟨idx.val % L, Nat.mod_lt idx.val hL⟩ = u₁ ⟨idx.val % L, Nat.mod_lt idx.val hL⟩
        · simp [heq] at hw
        · simp only [heq, ite_false] at hw; injection hw with hw; subst hw
          have hq : idx.val / L < m :=
            Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (Nat.mul_comm m L))
          simp; omega
  hPhiInj := by
    intro u hsum w hw
    have hlt : w < m := Finset.mem_range.mp hw
    have hc := congrFun hsum ⟨w, hlt⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hc
    have hite : (∑ k ∈ Finset.range m,
        u k * (if hk : k < m then (Pi.single (⟨k, hk⟩ : Fin m) (1 : ZMod 2) : Fin m → ZMod 2) else 0) ⟨w, hlt⟩) =
        ∑ k ∈ Finset.range m, if k = w then u k else 0 := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hklt : k < m := Finset.mem_range.mp hk
      simp only [hklt, dite_true]
      by_cases hkw : k = w
      · subst hkw; simp
      · have hne : (⟨w, hlt⟩ : Fin m) ≠ ⟨k, hklt⟩ := by intro h; exact hkw (congrArg Fin.val h).symm
        simp [hkw]
    rw [hite, Finset.sum_ite_eq' (Finset.range m) w u] at hc
    simpa [hw] using hc

theorem b2CircuitBlockPullback_computes {m L : ℕ} (hL : 0 < L) (u₀ u₁ : Fin L → Bool)
    {f : (Fin m → Bool) → Bool} (C : B2Circuit (m * L) 1)
    (hcomp : ∀ x : Fin m → Bool, C.eval (blockEncode u₀ u₁ x) 0 = f x) :
    (b2CircuitBlockPullback hL u₀ u₁ C).Computes f := by
  intro u _
  let S := b2CircuitBlockPullback hL u₀ u₁ C
  have hphi : z2VecToBool (S.phiMap u) = fun i : Fin m => z2ToBool (u i.val) := by
    funext i
    simp only [z2VecToBool, FairState.phiMap, S, b2CircuitBlockPullback, zero_add,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    congr 1
    have hite : (∑ w ∈ Finset.range m,
        u w * (if h : w < m then (Pi.single (⟨w, h⟩ : Fin m) (1 : ZMod 2) : Fin m → ZMod 2) else 0) i) =
        ∑ w ∈ Finset.range m, if w = i.val then u w else 0 := by
      refine Finset.sum_congr rfl fun w hw => ?_
      have hwlt : w < m := Finset.mem_range.mp hw
      simp only [hwlt, dite_true]
      by_cases hwi : w = i.val
      · have heq : (⟨w, hwlt⟩ : Fin m) = i := Fin.ext hwi
        rw [heq, Pi.single_eq_same, mul_one]; simp [hwi]
      · have hne : i ≠ ⟨w, hwlt⟩ := fun h => hwi (congrArg Fin.val h).symm
        rw [Pi.single_eq_of_ne hne, mul_zero]; simp [hwi]
    rw [hite, Finset.sum_ite_eq' (Finset.range m) i.val u]
    simp [Finset.mem_range.mpr i.isLt]
  rw [hphi]
  have hsol : (fun w => z2ToBool (solAuxVal S.hDisjPA S.hEqs u w)) = fun w => z2ToBool (u w) := by
    funext w; unfold solAuxVal; simp [S, b2CircuitBlockPullback]
  obtain ⟨hi_ev, hu_ev⟩ := b2ProgramBlockPull_eval hL u₀ u₁ C.program (fun w => z2ToBool (u w))
  show xor (blockPullWire hL u₀ u₁ (C.outputs 0)).2
    (evalAWire (evalAcyc (fun w => z2ToBool (solAuxVal S.hDisjPA S.hEqs u w))
      (b2ProgramBlockPull hL u₀ u₁ C.program)) (blockPullWire hL u₀ u₁ (C.outputs 0)).1) =
    f (fun i => z2ToBool (u i.val))
  rw [hsol, ← hcomp (fun i => z2ToBool (u i.val))]
  cases how : C.outputs 0 with
  | gate v => simpa [blockPullWire, evalAWire, B2Circuit.eval, B2Program.trace, how] using hu_ev v
  | input idx =>
      have hq : idx.val / L < m :=
        Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (Nat.mul_comm m L))
      have hr : idx.val % L < L := Nat.mod_lt idx.val hL
      simp only [blockPullWire, B2Circuit.eval, B2Program.trace, blockEncode, how, hq, hr, dite_true]
      by_cases heq : u₀ ⟨idx.val % L, hr⟩ = u₁ ⟨idx.val % L, hr⟩
      · simp [heq, evalAWire]
      · simp only [heq, ite_false, evalAWire, hi_ev ⟨idx.val / L, hq⟩]
        exact bool_xor_ite_of_ne heq

/-- **Multi-Point Bit-Surjective Pullback (`4m - 8d` in Full `B_2`):**
Any unrestricted `B_2` circuit `C` on `m` blocks of `L` bits computing a `d`-dimensional affine
disperser `f` on `blockEncode u₀ u₁` has size `4 * m ≤ C.size + 8 * d`! -/
theorem bitSurjective_pullback_b2_size_ge_4m_minus_8d {m L d : ℕ} (hL : 0 < L)
    (u₀ u₁ : Fin L → Bool) {f : (Fin m → Bool) → Bool} (hf : IsAffineDisperser f d)
    (C : B2Circuit (m * L) 1)
    (hcomp : ∀ x : Fin m → Bool, C.eval (blockEncode u₀ u₁ x) 0 = f x) :
    4 * m ≤ C.size + 8 * d := by
  let S₀ := b2CircuitBlockPullback hL u₀ u₁ C
  have hcomp0 := b2CircuitBlockPullback_computes hL u₀ u₁ C hcomp
  have hbound := pot4n8d_bound hf (S₀.params.card + S₀.size) S₀.acyc.length S₀ le_rfl le_rfl hcomp0
  have hact : S₀.activeDim = m := by simp [S₀, FairState.activeDim, b2CircuitBlockPullback]
  have hsz : S₀.size = C.size := by simp [S₀, FairState.size, b2CircuitBlockPullback, b2ProgramBlockPull_length]
  have hI : S₀.I ≤ m := by simpa [S₀, b2CircuitBlockPullback] using S₀.I_le_params_card
  have hpot : S₀.pot4n8d ≤ C.size + 4 * m := by
    unfold FairState.pot4n8d; change S₀.size + 2 * 0 + 4 * S₀.I ≤ _; omega
  rw [hact] at hbound; omega

/-- **Multi-Point Bit-Surjective Pullback (`3m - 4d` in Full `B_2`):**
Complementary `3 * m ≤ C.size + 4 * d` bound (useful when `m / 4 < d < 3 * m / 4`, e.g., `IP_k`). -/
theorem bitSurjective_pullback_b2_size_ge_3m_minus_4d {m L d : ℕ} (hL : 0 < L)
    (u₀ u₁ : Fin L → Bool) {f : (Fin m → Bool) → Bool} (hf : IsAffineDisperser f d)
    (C : B2Circuit (m * L) 1)
    (hcomp : ∀ x : Fin m → Bool, C.eval (blockEncode u₀ u₁ x) 0 = f x) :
    3 * m ≤ C.size + 4 * d := by
  let S₀ := b2CircuitBlockPullback hL u₀ u₁ C
  have hcomp0 := b2CircuitBlockPullback_computes hL u₀ u₁ C hcomp
  have hbound := potDK_bound hf (S₀.params.card + S₀.size) S₀.acyc.length S₀ le_rfl le_rfl hcomp0 rfl
  have hact : S₀.activeDim = m := by simp [S₀, FairState.activeDim, b2CircuitBlockPullback]
  have hsz : S₀.size = C.size := by simp [S₀, FairState.size, b2CircuitBlockPullback, b2ProgramBlockPull_length]
  have hI : S₀.I ≤ m := by simpa [S₀, b2CircuitBlockPullback] using S₀.I_le_params_card
  have hpot : S₀.potDK ≤ C.size + m := by unfold FairState.potDK; omega
  rw [hact] at hbound; omega

/-! ### 5.5 Concrete Kernel-Verified Curve Witnesses: `secp256k1`, `NIST P-521`, & Brutally Honest Smart `E/𝔽_11` -/

/-- Canonical `(2 * L)`-bit affine point encoding `(x, y)` (little-endian `x` in `0..L-1`, `y` in `L..2L-1`). -/
def ecPointBits (L x y : ℕ) : Fin (2 * L) → Bool :=
  fun i => if i.val < L then x.testBit i.val else y.testBit (i.val - L)

/-! #### 5.5.1 `secp256k1` (`y² = x³ + 7 mod p`, `p = 2²⁵⁶ - 2³² - 977`) -/

def secp256k1_p : ℕ := 2 ^ 256 - 2 ^ 32 - 977
def secp256k1_Gx : ℕ := 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
def secp256k1_Gy : ℕ := 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
def secp256k1_G2x : ℕ := 0xC6047F9441ED7D6D3045406E95C07CD85C778E4B8CEF3CA7ABAC09B95C709EE5
def secp256k1_G2y : ℕ := 0x1AE168FEA63DC339A3C58419466CEAEEF7F632653266D0E1236431A950CFE52A

theorem secp256k1_G_on_curve :
    (secp256k1_Gy ^ 2) % secp256k1_p = (secp256k1_Gx ^ 3 + 7) % secp256k1_p := by
  norm_num [secp256k1_p, secp256k1_Gx, secp256k1_Gy]

theorem secp256k1_G2_on_curve :
    (secp256k1_G2y ^ 2) % secp256k1_p = (secp256k1_G2x ^ 3 + 7) % secp256k1_p := by
  norm_num [secp256k1_p, secp256k1_G2x, secp256k1_G2y]

theorem secp256k1_opposite_lsb :
    secp256k1_Gx % 2 = 0 ∧ secp256k1_G2x % 2 = 1 := by
  norm_num [secp256k1_Gx, secp256k1_G2x]

/-- **Multi-Point `secp256k1` Pullback (`4m - 8d` in Full `B_2`):**
Every unrestricted `B_2` circuit taking `m` affine `secp256k1` points `(x_i, y_i)` (`512` bits each)
and computing a `d`-dimensional affine disperser of their `x`-LSBs (evaluated on `{G, 2G}^m`)
requires at least `4 * m - 8 * d` gates! -/
theorem secp256k1_multipoint_b2_size_ge_4m_minus_8d {m d : ℕ}
    {f : (Fin m → Bool) → Bool} (hf : IsAffineDisperser f d)
    (C : B2Circuit (m * (2 * 256)) 1)
    (hcomp : ∀ x : Fin m → Bool,
      C.eval (blockEncode (ecPointBits 256 secp256k1_Gx secp256k1_Gy)
        (ecPointBits 256 secp256k1_G2x secp256k1_G2y) x) 0 = f x) :
    4 * m ≤ C.size + 8 * d :=
  bitSurjective_pullback_b2_size_ge_4m_minus_8d (by norm_num)
    (ecPointBits 256 secp256k1_Gx secp256k1_Gy)
    (ecPointBits 256 secp256k1_G2x secp256k1_G2y) hf C hcomp

/-! #### 5.5.2 `NIST P-521` (`y² = x³ - 3x + b mod (2⁵²¹ - 1)`) -/

def p521_p : ℕ := 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff

theorem p521_p_eq : p521_p = 2 ^ 521 - 1 := by
  have h : (2 : ℕ) ^ 521 = (2 ^ 256) * (2 ^ 256) * (2 ^ 9) := by
    rw [← pow_add, ← pow_add]
  rw [h]
  norm_num [p521_p]

def p521_a : ℕ := p521_p - 3
def p521_b : ℕ := 0x0051953EB9618E1C9A1F929A21A0B68540EEA2DA725B99B315F3B8B489918EF109E156193951EC7E937B1652C0BD3BB1BF073573DF883D2C34F1EF451FD46B503F00
def p521_Gx : ℕ := 0x00C6858E06B70404E9CD9E3ECB662395B4429C648139053FB521F828AF606B4D3DBAA14B5E77EFE75928FE1DC127A2FFA8DE3348B3C1856A429BF97E7E31C2E5BD66
def p521_Gy : ℕ := 0x011839296A789A3BC0045C8A5FB42C7D1BD998F54449579B446817AFBD17273E662C97EE72995EF42640C550B9013FAD0761353C7086A272C24088BE94769FD16650
def p521_G2x : ℕ := 0x433C219024277E7E682FCB288148C282747403279B1CCC06352C6E5505D769BE97B3B204DA6EF55507AA104A3A35C5AF41CF2FA364D60FD967F43E3933BA6D783D
def p521_G2y : ℕ := 0xF4BB8CC7F86DB26700A7F3ECEEEED3F0B5C6B5107C4DA97740AB21A29906C42DBBB3E377DE9F251F6B93937FA99A3248F4EAFCBE95EDC0F4F71BE356D661F41B02

theorem p521_G_on_curve :
    (p521_Gy ^ 2) % p521_p = (p521_Gx ^ 3 + p521_a * p521_Gx + p521_b) % p521_p := by
  norm_num [p521_p, p521_a, p521_b, p521_Gx, p521_Gy]

theorem p521_G2_on_curve :
    (p521_G2y ^ 2) % p521_p = (p521_G2x ^ 3 + p521_a * p521_G2x + p521_b) % p521_p := by
  norm_num [p521_p, p521_a, p521_b, p521_G2x, p521_G2y]

theorem p521_opposite_lsb :
    p521_Gx % 2 = 0 ∧ p521_G2x % 2 = 1 := by
  norm_num [p521_Gx, p521_G2x]

/-- **Multi-Point `NIST P-521` Pullback (`4m - 8d` in Full `B_2`):**
Identical `4 * m ≤ C.size + 8 * d` bound on `m` affine `NIST P-521` points (`1042` bits each)! -/
theorem p521_multipoint_b2_size_ge_4m_minus_8d {m d : ℕ}
    {f : (Fin m → Bool) → Bool} (hf : IsAffineDisperser f d)
    (C : B2Circuit (m * (2 * 521)) 1)
    (hcomp : ∀ x : Fin m → Bool,
      C.eval (blockEncode (ecPointBits 521 p521_Gx p521_Gy)
        (ecPointBits 521 p521_G2x p521_G2y) x) 0 = f x) :
    4 * m ≤ C.size + 8 * d :=
  bitSurjective_pullback_b2_size_ge_4m_minus_8d (by norm_num)
    (ecPointBits 521 p521_Gx p521_Gy)
    (ecPointBits 521 p521_G2x p521_G2y) hf C hcomp

/-! #### 5.5.3 Brutally Honest Audit — Concrete Smart Anomalous Curve `E/𝔽₁₁ : y² = x³ + x + 5` (`#E(𝔽₁₁) = 11`) -/

def smart11_p : ℕ := 11
def smart11_a : ℕ := 1
def smart11_b : ℕ := 5
def smart11_Gx : ℕ := 0
def smart11_Gy : ℕ := 4
def smart11_G2x : ℕ := 5
def smart11_G2y : ℕ := 5

theorem smart11_nonsingular :
    (4 * smart11_a ^ 3 + 27 * smart11_b ^ 2) % smart11_p ≠ 0 := by
  decide

/-- Kernel-verified exact Smart anomalous condition `#E(𝔽₁₁) = 11 = p` (`10` affine points + `∞`)! -/
theorem smart11_anomalous_order :
    ((Finset.univ : Finset (ZMod 11 × ZMod 11)).filter
      (fun pt => pt.2 ^ 2 = pt.1 ^ 3 + pt.1 + 5)).card + 1 = 11 := by
  decide

theorem smart11_G_and_G2_witness :
    (smart11_Gy ^ 2) % smart11_p = (smart11_Gx ^ 3 + smart11_a * smart11_Gx + smart11_b) % smart11_p ∧
    (smart11_G2y ^ 2) % smart11_p = (smart11_G2x ^ 3 + smart11_a * smart11_G2x + smart11_b) % smart11_p ∧
    smart11_Gx % 2 = 0 ∧ smart11_G2x % 2 = 1 := by
  decide

/-- **Brutally Honest Non-Separation Theorem (`smart_anomalous_multipoint_b2_size_ge_4m_minus_8d`):**
The EXACT SAME `4 * m ≤ C.size + 8 * d` multi-point pullback bound holds unconditionally on the
concrete Smart-attackable anomalous curve `E/𝔽₁₁ : y² = x³ + x + 5` (`#E(𝔽₁₁) = 11 = p`,
where ECDLP is solved in linear `p`-adic time by Smart 1999)!
This proves formally that multi-point gate-elimination pullback is a circuit-composition theorem on
bit-surjective point encodings, NOT a cryptographic separation of `secp256k1` from Smart's curve. -/
theorem smart_anomalous_multipoint_b2_size_ge_4m_minus_8d {m d : ℕ}
    {f : (Fin m → Bool) → Bool} (hf : IsAffineDisperser f d)
    (C : B2Circuit (m * (2 * 4)) 1)
    (hcomp : ∀ x : Fin m → Bool,
      C.eval (blockEncode (ecPointBits 4 smart11_Gx smart11_Gy)
        (ecPointBits 4 smart11_G2x smart11_G2y) x) 0 = f x) :
    4 * m ≤ C.size + 8 * d :=
  bitSurjective_pullback_b2_size_ge_4m_minus_8d (by norm_num)
    (ecPointBits 4 smart11_Gx smart11_Gy)
    (ecPointBits 4 smart11_G2x smart11_G2y) hf C hcomp

end RhoFloor.FullB2Beyond3nFloor
