module

public import RhoFloor.ConcreteCircuitPush
public import RhoFloor.MAJ3SpectralPush

/-!
# Breaking Past `2n` in the Full 16-Gate `B_2` Boolean Circuit Basis

This module formalizes Boolean circuits over the **full 16-gate binary basis `B_2`** (including
unit-cost `XOR`, `XNOR`, `NAND`, `NOR`, `IMP`, `NIMP`, `AND`, `OR`, projections, negations, and
constants) and proves unconditional lower bounds strictly breaking past the `2n` barrier — together
with sharp pullbacks onto Bitcoin's `secp256k1` elliptic curve:

1. **Part 1 — Full 16-Gate Basis `B_2` (`B2Circuit n m`), Constructive Simplification Engine,
   `Cslib` Bi-Directional Embedding, & Exact `Parity` Separation:**
   * Defines `B2Op := Bool → Bool → Bool`, straight-line acyclic `B2Program` / `B2Circuit`,
     exact classification into linear (`XOR`/`XNOR`), quadratic (`AND`-type), and degenerate ops,
     `size`, `depth`, `inputSupport`, `linearGateCount`, `nonlinearGateCount`, fan-in-2 cone and
     spanning-tree bounds, exact DAG port-degree identity, and a unified symbolic simplification &
     gate-override engine `b2SimplifyProgramOv` with exact gate/linear/nonlinear conservation.
   * Proves bi-directional `Cslib` `BoolCircuit` compilation:
     `boolCircuit_to_b2Circuit` (`size ≤ binaryGateCount C + m`) and
     `b2Circuit_to_boolCircuit` (`size ≤ 4 * C.size`).
   * Constructs `parityB2Circuit n : B2Circuit n 1` computing `Parity n` in **`n - 1`** `B_2` gates
     (contrasting sharply with `GateElimSharp.redkin_parity_size_ge`'s `4 * (n - 1)` in `U_2`).

2. **Part 2 — Schnorr's (1974) `2n - 3` Full-`B_2` Gate-Elimination Lower Bound (`Q_{2,3}` +
   `MOD_3` + Multi-Point `secp256k1` `MOD_3`):**
   * Formalizes Schnorr's `Q_{2,3}` property (`HasQ23`, `HasInductiveQ23`) and proves
     `schnorr_b2_2n_minus_3` (`2 * n - 3 ≤ C.size` for all `n ≥ 2`).
   * Instantiates on `mod3Fn n r` (`mod3_b2_size_ge_2n_minus_3`) and pulls back unconditionally onto
     `m`-point `secp256k1` summation (`secp256k1_iterAdd_mod3_b2_size_ge_2m_minus_3`,
     `secp256k1_compressed_iterAdd_mod3_b2_size_ge_2m_minus_3`).

3. **Part 3 — Breaking Strictly Past `2n` in Full `B_2`:**
   * **3A — Subspace Gate Elimination `2.5n - 3d` (`5 * n + 1 ≤ 2 * C.size + 6 * d`) on Affine
     Dispersers (`affineDisperser_b2_size_ge_2_5n`) + Probabilistic `2.5n - O(log n)` Existence:**
     Using `ZMod 2` linear-algebraic subspace tracking `(W, K(W, S), E(W, S))`, proves
     `5 * n + 1 ≤ 2 * C.size + 6 * d` for every affine disperser of dimension `d`, together with
     existence of dimension-`O(log n)` affine dispersers (`exists_affineDisperser_of_budget`).
   * **3B — Explicit Breakthrough Past `2n`: `(11/5) n - 22/5` (`11 * n - 22 ≤ 5 * C.size`, i.e.,
     `2.2 n - 4.4`) & Multiplicative Complexity `n - 2 ≤ nonlinearGateCount C` on `MOD_3` and
     Multi-Point `secp256k1` Summation (`dlog % 3 = 0`):**
     Proves Boyar–Peralta–Pochuev's degree bound `f2Degree ≤ nonlinearGateCount + 1`, proves
     `MOD_3` has `𝔽_2`-degree `≥ n - 1` (`n - 2 ≤ nonlinearGateCount C`), proves the weighted
     gate-elimination bound `9 * n - 18 ≤ 5 * linearGateCount C + 3 * nonlinearGateCount C`,
     and combines them to obtain **`11 * n - 22 ≤ 5 * C.size`** (`2.2 n - 4.4`) on `MOD_3` and on
     `m`-point (plain and compressed) `secp256k1` summation (`dlog % 3 = 0`).
   * **3C — Paul's (1977) Storage Access `SA_k` & Indirect Storage Access `ISA_k` (`2 * 2^k - 2`
     / `2 * (2^k - k) - 2`) + `secp256k1`-Addressed Key Lookup:**
     Proves `paul_general_access_b2_size_ge`, `paul_storageAccess_b2_size_ge`,
     `paul_isa_b2_size_ge`, and `secp256k1_addressed_key_lookup_b2_size_ge`.

4. **Part 4 — Concrete Bitcoin `secp256k1` Full-`B_2` Floors (`SolvesSecpExactB2` &
   `isValidSecpXBool`):**
   * On `SolvesSecpExactB2 (C : B2Circuit 513 256)`: proves `256 ≤ C.inputSupport.card`,
     `∀ j : Fin 256, 2 ≤ C.outputDepths j`, `2 ≤ C.depth`, `257 ≤ C.size`, and the cone-depth
     bound `256 ≤ ∑ j, 2 ^ C.outputDepths j` in full `B_2` (refuting all 16 binary gates at depth
     `1` directly via `secp256k1` witness pairs).
   * On `isValidSecpXBool (C : B2Circuit 256 1)`: proves `8 ≤ C.depth` AND proves the root-type
     conflict theorem `b2_strict_tree_size_ge_n_of_root_conflict` with a fast `p ≡ 3 (mod 4)`
     kernel certificate for all `255` pairs `(0, j)` (`1 ≤ j < 256`), breaking past the `255`-gate
     spanning-tree floor to **`256 ≤ C.size`** unconditionally in full `B_2`!
-/

@[expose] public section

set_option maxRecDepth 32768
set_option exponentiation.threshold 600

namespace RhoFloor.FullBasisGateElimFloor

open scoped BigOperators
open Cslib.Circuits
open RhoFloor.Secp256k1
open RhoFloor.CircuitDefs
open RhoFloor.CircuitEdge
open RhoFloor.CircuitFloor2
open RhoFloor.AC0Floor
open RhoFloor.AC0ECBridge
open RhoFloor.GateElimFloor
open RhoFloor.GateElimSharp
open RhoFloor.ConcreteCircuitPush
open RhoFloor.PTFSensitivityFloor
open RhoFloor.MAJ3SpectralPush

/-! ## Part 1: Full 16-Gate Binary Basis `B_2` (`B2Circuit n m`) & `Cslib` Comparison -/

/-! ### 1.1 Operations in `B_2` and Exact 16-Gate Classification -/

/-- All 16 binary Boolean operations `Bool → Bool → Bool`, each at unit gate cost `1`. -/
abbrev B2Op : Type := Bool → Bool → Bool

/-- Returns `true` iff `op` genuinely depends on BOTH Boolean arguments (the 10 essential `B_2`
operations: 8 `AND`-type quadratic gates + 2 linear gates `XOR` / `XNOR`). -/
def isEssentialB2Op (op : B2Op) : Bool :=
  (!(op false false == op false true && op true false == op true true)) &&
  (!(op false false == op true false && op false true == op true true))

/-- Returns `true` iff `op` is an affine linear binary operation (`XOR` or `XNOR`). -/
def isLinearB2Op (op : B2Op) : Bool :=
  (op false false == op true true) &&
  (op false true == op true false) &&
  (op false false != op false true)

/-- Returns `true` iff `op` is a quadratic (`AND`-type) binary operation (the 8 essential
non-linear gates in `B_2`, each admitting a controlling value on both inputs). -/
def isAndTypeB2Op (op : B2Op) : Bool :=
  isEssentialB2Op op && !isLinearB2Op op

/-- Pre-compose a `B2Op` with input polarity flips `(neg₁, neg₂)`. -/
def B2Op.flipInputs (op : B2Op) (neg₁ neg₂ : Bool) : B2Op :=
  fun a b => op (xor neg₁ a) (xor neg₂ b)

theorem isEssentialB2Op_of_isLinear {op : B2Op} (h : isLinearB2Op op = true) :
    isEssentialB2Op op = true := by
  unfold isLinearB2Op at h
  unfold isEssentialB2Op
  cases h00 : op false false <;> cases h01 : op false true <;>
    cases h10 : op true false <;> cases h11 : op true true <;> simp_all

theorem isEssentialB2Op_of_isAndType {op : B2Op} (h : isAndTypeB2Op op = true) :
    isEssentialB2Op op = true := by
  unfold isAndTypeB2Op at h
  exact (Bool.and_eq_true _ _).mp h |>.1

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

/-- Every linear `B_2` gate (`XOR` or `XNOR`) has the form `a, b ↦ xor c (xor a b)`. -/
theorem linear_eq_xor_const {op : B2Op} (h : isLinearB2Op op = true) :
    ∃ c : Bool, ∀ a b : Bool, op a b = xor c (xor a b) := by
  unfold isLinearB2Op at h
  refine ⟨op false false, fun a b => ?_⟩
  cases h00 : op false false <;> cases h01 : op false true <;>
    cases h10 : op true false <;> cases h11 : op true true <;>
    cases a <;> cases b <;> simp_all

/-- Every `AND`-type `B_2` gate has a controlling value on its left input. -/
theorem andType_exists_controlling_left {op : B2Op} (h : isAndTypeB2Op op = true) :
    ∃ a c : Bool, (∀ b : Bool, op a b = c) ∧ op (!a) false ≠ op (!a) true := by
  unfold isAndTypeB2Op isEssentialB2Op isLinearB2Op at h
  cases h00 : op false false <;> cases h01 : op false true <;>
    cases h10 : op true false <;> cases h11 : op true true <;> simp_all

/-- Every `AND`-type `B_2` gate has a controlling value on its right input. -/
theorem andType_exists_controlling_right {op : B2Op} (h : isAndTypeB2Op op = true) :
    ∃ b c : Bool, (∀ a : Bool, op a b = c) ∧ op false (!b) ≠ op true (!b) := by
  unfold isAndTypeB2Op isEssentialB2Op isLinearB2Op at h
  cases h00 : op false false <;> cases h01 : op false true <;>
    cases h10 : op true false <;> cases h11 : op true true <;> simp_all

/-- Every `AND`-type `B_2` gate is of the form `a, b ↦ xor c ((xor a₀ a) && (xor b₀ b))`. -/
theorem andType_eq_and_affine {op : B2Op} (h : isAndTypeB2Op op = true) :
    ∃ c a₀ b₀ : Bool, ∀ a b : Bool, op a b = xor c ((xor a₀ a) && (xor b₀ b)) := by
  unfold isAndTypeB2Op isEssentialB2Op isLinearB2Op at h
  cases h00 : op false false <;> cases h01 : op false true <;>
    cases h10 : op true false <;> cases h11 : op true true <;> simp_all

/-! ### 1.2 Straight-Line Acyclic `B2Program` and `B2Circuit` -/

/-- A wire in a `B_2` circuit with `n` primary inputs and `g` earlier gates. -/
inductive B2Wire (n g : ℕ) : Type where
  | input (i : Fin n) : B2Wire n g
  | gate (u : Fin g) : B2Wire n g
deriving DecidableEq

/-- Embed a wire from `g` gates into `g + 1` gates. -/
def B2Wire.castSucc {n g : ℕ} : B2Wire n g → B2Wire n (g + 1)
  | .input i => .input i
  | .gate u => .gate u.castSucc

theorem B2Wire.castSucc_injective {n g : ℕ} : Function.Injective (@B2Wire.castSucc n g) := by
  intro w₁ w₂ h
  cases w₁ <;> cases w₂ <;> simp [B2Wire.castSucc] at h
  · rw [h]
  · rw [h]

/-- A single unit-cost `B_2` gate reading two strictly earlier wires. -/
structure B2Gate (n g : ℕ) : Type where
  op : B2Op
  left : B2Wire n g
  right : B2Wire n g

/-- Map the input wires of a `B2Gate`. -/
def B2Gate.mapWires {n g n' g' : ℕ} (f : B2Wire n g → B2Wire n' g') (line : B2Gate n g) :
    B2Gate n' g' :=
  ⟨line.op, f line.left, f line.right⟩

@[simp] theorem B2Gate.mapWires_op {n g n' g' : ℕ} (f : B2Wire n g → B2Wire n' g') (line : B2Gate n g) :
    (line.mapWires f).op = line.op := rfl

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

@[simp] theorem B2Program.trace_gate_castSucc {n g : ℕ} (P : B2Program n g) (line : B2Gate n g)
    (x : Fin n → Bool) (w : B2Wire n g) :
    (P.gate line).trace x w.castSucc = P.trace x w := by
  cases w <;> simp [B2Wire.castSucc]

/-- Inspect gate `u` of `P`, with its input wires cast into `B2Wire n g`. -/
def B2Program.lines {n : ℕ} : ∀ {g : ℕ}, B2Program n g → Fin g → B2Gate n g
  | 0, .empty => Fin.elim0
  | _ + 1, .gate prev line =>
      Fin.lastCases
        (line.mapWires B2Wire.castSucc)
        (fun u => (prev.lines u).mapWires B2Wire.castSucc)

@[simp] theorem B2Program.lines_gate_last {n g : ℕ} (P : B2Program n g) (line : B2Gate n g) :
    (P.gate line).lines (Fin.last g) = line.mapWires B2Wire.castSucc := by
  simp [B2Program.lines]

@[simp] theorem B2Program.lines_gate_castSucc {n g : ℕ} (P : B2Program n g) (line : B2Gate n g)
    (u : Fin g) :
    (P.gate line).lines u.castSucc = (P.lines u).mapWires B2Wire.castSucc := by
  simp [B2Program.lines]

/-- Every gate evaluates via its `lines` description. -/
theorem B2Program.eval_eq_lines {n : ℕ} :
    ∀ {g : ℕ} (P : B2Program n g) (x : Fin n → Bool) (u : Fin g),
      P.eval x u = (P.lines u).op (P.trace x (P.lines u).left) (P.trace x (P.lines u).right)
  | 0, .empty, _, u => Fin.elim0 u
  | _ + 1, .gate prev line, x, u => by
      cases u using Fin.lastCases with
      | last =>
          simp [B2Gate.mapWires]
      | cast u' =>
          simp only [B2Program.eval_gate_castSucc, B2Program.lines_gate_castSucc,
            B2Gate.mapWires, B2Program.trace_gate_castSucc]
          exact prev.eval_eq_lines x u'

/-- Topological strict-earlier predicate on `B2Wire n g`. -/
def b2WireLt {n g : ℕ} (w : B2Wire n g) (u : Fin g) : Prop :=
  match w with
  | .input _ => True
  | .gate v => v.val < u.val

theorem B2Program.lines_left_lt {n : ℕ} :
    ∀ {g : ℕ} (P : B2Program n g) (u : Fin g), b2WireLt (P.lines u).left u
  | 0, .empty, u => Fin.elim0 u
  | g + 1, .gate prev line, u => by
      cases u using Fin.lastCases with
      | last =>
          simp only [B2Program.lines_gate_last, B2Gate.mapWires]
          cases line.left with
          | input _ => trivial
          | gate v => exact v.isLt
      | cast u' =>
          simp only [B2Program.lines_gate_castSucc, B2Gate.mapWires]
          have ih := prev.lines_left_lt u'
          cases hw : (prev.lines u').left with
          | input _ => trivial
          | gate v => rw [hw] at ih; exact ih

theorem B2Program.lines_right_lt {n : ℕ} :
    ∀ {g : ℕ} (P : B2Program n g) (u : Fin g), b2WireLt (P.lines u).right u
  | 0, .empty, u => Fin.elim0 u
  | g + 1, .gate prev line, u => by
      cases u using Fin.lastCases with
      | last =>
          simp only [B2Program.lines_gate_last, B2Gate.mapWires]
          cases line.right with
          | input _ => trivial
          | gate v => exact v.isLt
      | cast u' =>
          simp only [B2Program.lines_gate_castSucc, B2Gate.mapWires]
          have ih := prev.lines_right_lt u'
          cases hw : (prev.lines u').right with
          | input _ => trivial
          | gate v => rw [hw] at ih; exact ih

/-! ### 1.3 Depth, Input Support, Linear/Nonlinear Counts, & Exact DAG Degree Identity -/

/-- Gate depth in a `B2Program` (primary inputs have depth `0`, each `B_2` gate adds `+1`). -/
def B2Program.depths {n : ℕ} : ∀ {g : ℕ}, B2Program n g → Fin g → ℕ
  | 0, .empty => Fin.elim0
  | _ + 1, .gate prev line =>
      let prevD := prev.depths
      let wd : B2Wire n _ → ℕ := fun w => match w with | .input _ => 0 | .gate u => prevD u
      Fin.lastCases (max (wd line.left) (wd line.right) + 1) prevD

/-- Wire depth in a `B2Program` (`0` for primary inputs, `P.depths u` for gate `u`). -/
def B2Program.wireDepths {n g : ℕ} (P : B2Program n g) : B2Wire n g → ℕ
  | .input _ => 0
  | .gate u => P.depths u

/-- Output wire depths of a `B2Circuit`. -/
def B2Circuit.outputDepths {n m : ℕ} (C : B2Circuit n m) : Fin m → ℕ :=
  fun j => C.program.wireDepths (C.outputs j)

/-- Circuit depth: maximum output wire depth (or `0` if `m = 0`). -/
def B2Circuit.depth {n m : ℕ} (C : B2Circuit n m) : ℕ :=
  Finset.univ.sup C.outputDepths

theorem B2Circuit.outputDepths_le_depth {n m : ℕ} (C : B2Circuit n m) (j : Fin m) :
    C.outputDepths j ≤ C.depth :=
  Finset.le_sup (f := C.outputDepths) (Finset.mem_univ j)

@[simp] theorem B2Program.depths_gate_last {n g : ℕ} (P : B2Program n g) (line : B2Gate n g) :
    (P.gate line).depths (Fin.last g) =
      max (P.wireDepths line.left) (P.wireDepths line.right) + 1 := by
  rcases line with ⟨op, l, r⟩
  cases l <;> cases r <;> simp [B2Program.depths, B2Program.wireDepths]

@[simp] theorem B2Program.depths_gate_castSucc {n g : ℕ} (P : B2Program n g) (line : B2Gate n g)
    (u : Fin g) :
    (P.gate line).depths u.castSucc = P.depths u := by
  simp [B2Program.depths]

@[simp] theorem B2Program.wireDepths_gate_castSucc {n g : ℕ} (P : B2Program n g) (line : B2Gate n g)
    (w : B2Wire n g) :
    (P.gate line).wireDepths w.castSucc = P.wireDepths w := by
  cases w <;> simp [B2Wire.castSucc, B2Program.wireDepths]

theorem B2Program.depths_pos {n : ℕ} :
    ∀ {g : ℕ} (P : B2Program n g) (u : Fin g), 0 < P.depths u
  | 0, .empty, u => Fin.elim0 u
  | _ + 1, .gate prev line, u => by
      cases u using Fin.lastCases with
      | last => simp
      | cast u' => simpa using prev.depths_pos u'

theorem B2Program.depths_eq_lines {n : ℕ} :
    ∀ {g : ℕ} (P : B2Program n g) (u : Fin g),
      P.depths u = max (P.wireDepths (P.lines u).left) (P.wireDepths (P.lines u).right) + 1
  | 0, .empty, u => Fin.elim0 u
  | _ + 1, .gate prev line, u => by
      cases u using Fin.lastCases with
      | last => simp [B2Gate.mapWires]
      | cast u' =>
          simp only [B2Program.depths_gate_castSucc, B2Program.lines_gate_castSucc,
            B2Gate.mapWires, B2Program.wireDepths_gate_castSucc]
          exact prev.depths_eq_lines u'

/-- Primary inputs in the backward cone of gate `u`. -/
def B2Program.gateSupport {n : ℕ} : ∀ {g : ℕ}, B2Program n g → Fin g → Finset (Fin n)
  | 0, .empty => Fin.elim0
  | _ + 1, .gate prev line =>
      let prevS := prev.gateSupport
      let ws : B2Wire n _ → Finset (Fin n) := fun w =>
        match w with | .input i => {i} | .gate u => prevS u
      Fin.lastCases (ws line.left ∪ ws line.right) prevS

/-- Primary inputs in the backward cone of wire `w`. -/
def B2Program.wireSupport {n g : ℕ} (P : B2Program n g) : B2Wire n g → Finset (Fin n)
  | .input i => {i}
  | .gate u => P.gateSupport u

/-- Primary inputs read by any output cone of `C`. -/
def B2Circuit.inputSupport {n m : ℕ} (C : B2Circuit n m) : Finset (Fin n) :=
  Finset.univ.biUnion fun j => C.program.wireSupport (C.outputs j)

@[simp] theorem B2Program.gateSupport_gate_last {n g : ℕ} (P : B2Program n g) (line : B2Gate n g) :
    (P.gate line).gateSupport (Fin.last g) =
      P.wireSupport line.left ∪ P.wireSupport line.right := by
  rcases line with ⟨op, l, r⟩
  cases l <;> cases r <;> simp [B2Program.gateSupport, B2Program.wireSupport]

@[simp] theorem B2Program.gateSupport_gate_castSucc {n g : ℕ} (P : B2Program n g)
    (line : B2Gate n g) (u : Fin g) :
    (P.gate line).gateSupport u.castSucc = P.gateSupport u := by
  simp [B2Program.gateSupport]

@[simp] theorem B2Program.wireSupport_gate_castSucc {n g : ℕ} (P : B2Program n g)
    (line : B2Gate n g) (w : B2Wire n g) :
    (P.gate line).wireSupport w.castSucc = P.wireSupport w := by
  cases w <;> simp [B2Wire.castSucc, B2Program.wireSupport]

@[simp] theorem B2Program.wireSupport_gate_gate_castSucc {n g : ℕ} (P : B2Program n g)
    (line : B2Gate n g) (u : Fin g) :
    (P.gate line).wireSupport (.gate u.castSucc) = P.wireSupport (.gate u) := by
  simp [B2Program.wireSupport]

theorem B2Program.gateSupport_eq_lines {n : ℕ} :
    ∀ {g : ℕ} (P : B2Program n g) (u : Fin g),
      P.gateSupport u = P.wireSupport (P.lines u).left ∪ P.wireSupport (P.lines u).right
  | 0, .empty, u => Fin.elim0 u
  | _ + 1, .gate prev line, u => by
      cases u using Fin.lastCases with
      | last => simp [B2Gate.mapWires]
      | cast u' =>
          simp only [B2Program.gateSupport_gate_castSucc, B2Program.lines_gate_castSucc,
            B2Gate.mapWires, B2Program.wireSupport_gate_castSucc]
          exact prev.gateSupport_eq_lines u'

/-- `P.trace x w` depends ONLY on inputs in `P.wireSupport w`. -/
theorem B2Program.dependsOn_trace {n : ℕ} :
    ∀ {g : ℕ} (P : B2Program n g) (w : B2Wire n g) {x y : Fin n → Bool},
      (∀ i ∈ P.wireSupport w, x i = y i) → P.trace x w = P.trace y w
  | 0, .empty, .input i, _, _, h => h i (by simp [B2Program.wireSupport])
  | 0, .empty, .gate u, _, _, _ => Fin.elim0 u
  | g + 1, .gate prev line, w, x, y, h => by
      cases w with
      | input i => exact h i (by simp [B2Program.wireSupport])
      | gate u =>
          cases u using Fin.lastCases with
          | last =>
              simp only [B2Program.trace_gate, B2Program.eval_gate_last]
              rw [B2Program.wireSupport, B2Program.gateSupport_gate_last] at h
              have hl := prev.dependsOn_trace line.left (fun i hi => h i (Finset.mem_union_left _ hi))
              have hr := prev.dependsOn_trace line.right (fun i hi => h i (Finset.mem_union_right _ hi))
              rw [hl, hr]
          | cast u' =>
              simp only [B2Program.trace_gate, B2Program.eval_gate_castSucc]
              rw [B2Program.wireSupport, B2Program.gateSupport_gate_castSucc] at h
              exact prev.dependsOn_trace (.gate u') h

theorem B2Circuit.dependsOn_eval {n m : ℕ} (C : B2Circuit n m) {x y : Fin n → Bool}
    (h : ∀ i ∈ C.inputSupport, x i = y i) :
    C.eval x = C.eval y := by
  funext j
  exact C.program.dependsOn_trace (C.outputs j) fun i hi =>
    h i (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hi⟩)

/-- **Fan-In-2 Cone Depth Bound in `B_2`:** `|wireSupport w| ≤ 2 ^ wireDepths w`. -/
theorem B2Program.wireSupport_card_le_pow_depth {n : ℕ} :
    ∀ {g : ℕ} (P : B2Program n g) (w : B2Wire n g),
      (P.wireSupport w).card ≤ 2 ^ (P.wireDepths w)
  | 0, .empty, .input i => by simp [B2Program.wireSupport, B2Program.wireDepths]
  | 0, .empty, .gate u => Fin.elim0 u
  | g + 1, .gate prev line, w => by
      cases w with
      | input i => simp [B2Program.wireSupport, B2Program.wireDepths]
      | gate u =>
          cases u using Fin.lastCases with
          | last =>
              simp only [B2Program.wireSupport, B2Program.gateSupport_gate_last,
                B2Program.wireDepths, B2Program.depths_gate_last]
              have hl := prev.wireSupport_card_le_pow_depth line.left
              have hr := prev.wireSupport_card_le_pow_depth line.right
              have hml : 2 ^ prev.wireDepths line.left ≤
                  2 ^ max (prev.wireDepths line.left) (prev.wireDepths line.right) :=
                Nat.pow_le_pow_right (by decide) (le_max_left _ _)
              have hmr : 2 ^ prev.wireDepths line.right ≤
                  2 ^ max (prev.wireDepths line.left) (prev.wireDepths line.right) :=
                Nat.pow_le_pow_right (by decide) (le_max_right _ _)
              calc (prev.wireSupport line.left ∪ prev.wireSupport line.right).card
                  ≤ (prev.wireSupport line.left).card + (prev.wireSupport line.right).card :=
                    Finset.card_union_le _ _
                _ ≤ 2 ^ max (prev.wireDepths line.left) (prev.wireDepths line.right) +
                    2 ^ max (prev.wireDepths line.left) (prev.wireDepths line.right) := by omega
                _ = 2 ^ (max (prev.wireDepths line.left) (prev.wireDepths line.right) + 1) := by
                    rw [pow_succ]; omega
          | cast u' =>
              simp only [B2Program.wireSupport, B2Program.gateSupport_gate_castSucc,
                B2Program.wireDepths, B2Program.depths_gate_castSucc]
              exact prev.wireSupport_card_le_pow_depth (.gate u')

/-- Linear (`XOR`/`XNOR`) gate indices in a `B2Program`. -/
def B2Program.linearGates {n g : ℕ} (P : B2Program n g) : Finset (Fin g) :=
  Finset.univ.filter fun u => isLinearB2Op (P.lines u).op = true

/-- Nonlinear (`AND`-type) gate indices in a `B2Program`. -/
def B2Program.nonlinearGates {n g : ℕ} (P : B2Program n g) : Finset (Fin g) :=
  Finset.univ.filter fun u => isAndTypeB2Op (P.lines u).op = true

/-- Number of linear (`XOR`/`XNOR`) gates in `P`. -/
def B2Program.linearGateCount {n g : ℕ} (P : B2Program n g) : ℕ :=
  P.linearGates.card

/-- Number of nonlinear (`AND`-type) gates in `P`. -/
def B2Program.nonlinearGateCount {n g : ℕ} (P : B2Program n g) : ℕ :=
  P.nonlinearGates.card

/-- Number of linear (`XOR`/`XNOR`) gates in a `B2Circuit`. -/
def B2Circuit.linearGateCount {n m : ℕ} (C : B2Circuit n m) : ℕ :=
  C.program.linearGateCount

/-- Number of nonlinear (`AND`-type) gates in a `B2Circuit`. -/
def B2Circuit.nonlinearGateCount {n m : ℕ} (C : B2Circuit n m) : ℕ :=
  C.program.nonlinearGateCount

theorem B2Program.disjoint_linear_nonlinear {n g : ℕ} (P : B2Program n g) :
    Disjoint P.linearGates P.nonlinearGates := by
  rw [Finset.disjoint_left]
  intro u hl hnl
  have h1 := (Finset.mem_filter.mp hl).2
  have h2 := (Finset.mem_filter.mp hnl).2
  unfold isAndTypeB2Op at h2
  simp [h1] at h2

theorem B2Program.linear_add_nonlinear_le_size {n g : ℕ} (P : B2Program n g) :
    P.linearGateCount + P.nonlinearGateCount ≤ g := by
  unfold B2Program.linearGateCount B2Program.nonlinearGateCount
  rw [← Finset.card_union_of_disjoint P.disjoint_linear_nonlinear]
  calc (P.linearGates ∪ P.nonlinearGates).card
      ≤ (Finset.univ : Finset (Fin g)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = g := by simp

theorem B2Circuit.linear_add_nonlinear_le_size {n m : ℕ} (C : B2Circuit n m) :
    C.linearGateCount + C.nonlinearGateCount ≤ C.size :=
  C.program.linear_add_nonlinear_le_size

theorem B2Program.linearGates_gate {n g : ℕ} (P : B2Program n g) (line : B2Gate n g) :
    (P.gate line).linearGates =
      if isLinearB2Op line.op = true then
        insert (Fin.last g) (P.linearGates.map Fin.castSuccEmb)
      else P.linearGates.map Fin.castSuccEmb := by
  ext u
  cases u using Fin.lastCases with
  | last =>
      cases h : isLinearB2Op line.op
      · simp only [B2Program.linearGates, Finset.mem_filter, Finset.mem_univ, true_and,
          B2Program.lines_gate_last, B2Gate.mapWires, h, Bool.false_eq_true, ↓reduceIte,
          Finset.mem_map, false_iff, not_exists, not_and]
        intro v _ hv; exact Fin.castSucc_ne_last v hv
      · simp [B2Program.linearGates, B2Gate.mapWires, h]
  | cast u' =>
      cases h : isLinearB2Op line.op
      · simp only [B2Program.linearGates, Finset.mem_filter, Finset.mem_univ, true_and,
          B2Program.lines_gate_castSucc, B2Gate.mapWires, Bool.false_eq_true, ↓reduceIte,
          Finset.mem_map]
        constructor
        · intro hu; exact ⟨u', hu, rfl⟩
        · rintro ⟨v, hv, hveq⟩; rw [← Fin.castSucc_injective g hveq]; exact hv
      · simp only [B2Program.linearGates, Finset.mem_filter, Finset.mem_univ, true_and,
          B2Program.lines_gate_castSucc, B2Gate.mapWires, ↓reduceIte, Finset.mem_insert,
          Finset.mem_map]
        constructor
        · intro hu; right; exact ⟨u', hu, rfl⟩
        · rintro (hlast | ⟨v, hv, hveq⟩)
          · exact absurd hlast (Fin.castSucc_ne_last u')
          · rw [← Fin.castSucc_injective g hveq]; exact hv

theorem B2Program.nonlinearGates_gate {n g : ℕ} (P : B2Program n g) (line : B2Gate n g) :
    (P.gate line).nonlinearGates =
      if isAndTypeB2Op line.op = true then
        insert (Fin.last g) (P.nonlinearGates.map Fin.castSuccEmb)
      else P.nonlinearGates.map Fin.castSuccEmb := by
  ext u
  cases u using Fin.lastCases with
  | last =>
      cases h : isAndTypeB2Op line.op
      · simp only [B2Program.nonlinearGates, Finset.mem_filter, Finset.mem_univ, true_and,
          B2Program.lines_gate_last, B2Gate.mapWires, h, Bool.false_eq_true, ↓reduceIte,
          Finset.mem_map, false_iff, not_exists, not_and]
        intro v _ hv; exact Fin.castSucc_ne_last v hv
      · simp [B2Program.nonlinearGates, B2Gate.mapWires, h]
  | cast u' =>
      cases h : isAndTypeB2Op line.op
      · simp only [B2Program.nonlinearGates, Finset.mem_filter, Finset.mem_univ, true_and,
          B2Program.lines_gate_castSucc, B2Gate.mapWires, Bool.false_eq_true, ↓reduceIte,
          Finset.mem_map]
        constructor
        · intro hu; exact ⟨u', hu, rfl⟩
        · rintro ⟨v, hv, hveq⟩; rw [← Fin.castSucc_injective g hveq]; exact hv
      · simp only [B2Program.nonlinearGates, Finset.mem_filter, Finset.mem_univ, true_and,
          B2Program.lines_gate_castSucc, B2Gate.mapWires, ↓reduceIte, Finset.mem_insert,
          Finset.mem_map]
        constructor
        · intro hu; right; exact ⟨u', hu, rfl⟩
        · rintro (hlast | ⟨v, hv, hveq⟩)
          · exact absurd hlast (Fin.castSucc_ne_last u')
          · rw [← Fin.castSucc_injective g hveq]; exact hv

theorem B2Program.linearGateCount_gate {n g : ℕ} (P : B2Program n g) (line : B2Gate n g) :
    (P.gate line).linearGateCount =
      P.linearGateCount + if isLinearB2Op line.op = true then 1 else 0 := by
  unfold B2Program.linearGateCount
  rw [P.linearGates_gate line]
  cases isLinearB2Op line.op
  · simp
  · have hnot : Fin.last g ∉ P.linearGates.map Fin.castSuccEmb := by
      intro hm; rcases Finset.mem_map.mp hm with ⟨v, _, hv⟩; exact Fin.castSucc_ne_last v hv
    simp [Finset.card_insert_of_notMem hnot]

theorem B2Program.nonlinearGateCount_gate {n g : ℕ} (P : B2Program n g) (line : B2Gate n g) :
    (P.gate line).nonlinearGateCount =
      P.nonlinearGateCount + if isAndTypeB2Op line.op = true then 1 else 0 := by
  unfold B2Program.nonlinearGateCount
  rw [P.nonlinearGates_gate line]
  cases isAndTypeB2Op line.op
  · simp
  · have hnot : Fin.last g ∉ P.nonlinearGates.map Fin.castSuccEmb := by
      intro hm; rcases Finset.mem_map.mp hm with ⟨v, _, hv⟩; exact Fin.castSucc_ne_last v hv
    simp [Finset.card_insert_of_notMem hnot]

/-- Fan-out set of wire `w` in `P`: gates `u` reading `w` on either input port. -/
def B2Program.wireReaders {n g : ℕ} (P : B2Program n g) (w : B2Wire n g) : Finset (Fin g) :=
  Finset.univ.filter fun u => (P.lines u).left = w ∨ (P.lines u).right = w

/-- Number of gates reading wire `w` on at least one port. -/
def B2Program.wireFanout {n g : ℕ} (P : B2Program n g) (w : B2Wire n g) : ℕ :=
  (P.wireReaders w).card

/-- Exact port-count identity: when every gate has `left ≠ right`, the sum of wire fan-outs across
all inputs and gates equals `2 * g`. -/
theorem B2Program.sum_wireFanout_eq_two_mul {n g : ℕ} (P : B2Program n g)
    (hneq : ∀ u : Fin g, (P.lines u).left ≠ (P.lines u).right) :
    (∑ i : Fin n, P.wireFanout (.input i)) + (∑ v : Fin g, P.wireFanout (.gate v)) = 2 * g := by
  have hstep : ∀ w : B2Wire n g,
      P.wireFanout w = ∑ u : Fin g,
        ((if (P.lines u).left = w then 1 else 0) + (if (P.lines u).right = w then 1 else 0)) := by
    intro w
    unfold B2Program.wireFanout B2Program.wireReaders
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hl : (P.lines u).left = w <;> by_cases hr : (P.lines u).right = w
    · exfalso; exact hneq u (hl.trans hr.symm)
    · simp [hl, hr]
    · simp [hl, hr]
    · simp [hl, hr]
  simp_rw [hstep]
  have h1s : (∑ i : Fin n, ∑ u : Fin g,
      ((if (P.lines u).left = .input i then 1 else 0) +
       (if (P.lines u).right = .input i then 1 else 0))) =
      ∑ u : Fin g, ∑ i : Fin n,
      ((if (P.lines u).left = .input i then 1 else 0) +
       (if (P.lines u).right = .input i then 1 else 0)) := Finset.sum_comm
  have h2s : (∑ v : Fin g, ∑ u : Fin g,
      ((if (P.lines u).left = .gate v then 1 else 0) +
       (if (P.lines u).right = .gate v then 1 else 0))) =
      ∑ u : Fin g, ∑ v : Fin g,
      ((if (P.lines u).left = .gate v then 1 else 0) +
       (if (P.lines u).right = .gate v then 1 else 0)) := Finset.sum_comm
  rw [h1s, h2s, ← Finset.sum_add_distrib]
  have hper : ∀ u : Fin g,
      (∑ i : Fin n, ((if (P.lines u).left = .input i then 1 else 0) +
                     (if (P.lines u).right = .input i then 1 else 0))) +
      (∑ v : Fin g, ((if (P.lines u).left = .gate v then 1 else 0) +
                     (if (P.lines u).right = .gate v then 1 else 0))) = 2 := by
    intro u
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have h1 : ∀ w : B2Wire n g,
        (∑ i : Fin n, if w = .input i then (1 : ℕ) else 0) +
        (∑ v : Fin g, if w = .gate v then (1 : ℕ) else 0) = 1 := by
      intro w
      cases w with
      | input a =>
          have ha : (∑ i : Fin n, if B2Wire.input (g := g) a = .input i then (1 : ℕ) else 0) = 1 := by
            simp
          have hb : (∑ v : Fin g, if B2Wire.input (g := g) a = .gate v then (1 : ℕ) else 0) = 0 := by
            simp
          omega
      | gate b =>
          have ha : (∑ i : Fin n, if B2Wire.gate (n := n) b = .input i then (1 : ℕ) else 0) = 0 := by
            simp
          have hb : (∑ v : Fin g, if B2Wire.gate (n := n) b = .gate v then (1 : ℕ) else 0) = 1 := by
            simp
          omega
    have hl := h1 (P.lines u).left
    have hr := h1 (P.lines u).right
    omega
  simp_rw [hper]
  simp [mul_comm]

/-- Spanning-tree bound in `B_2`: any wire's input support has cardinality at most `g + 1`. -/
theorem B2Program.wireSupport_card_le_size_add_one {n : ℕ} :
    ∀ {g : ℕ} (P : B2Program n g) (w : B2Wire n g),
      (P.wireSupport w).card ≤ g + 1 := by
  intro g P
  have hall : ∀ (S : Finset (B2Wire n g)),
      (S.biUnion fun w => P.wireSupport w).card ≤ S.card + g := by
    induction P with
    | empty =>
        intro S
        have hsub : (S.biUnion fun w => B2Program.empty.wireSupport w) =
            S.image (fun w => match w with | .input i => i | .gate u => Fin.elim0 u) := by
          ext i
          simp only [Finset.mem_biUnion, Finset.mem_image]
          constructor
          · rintro ⟨w, hw, hi⟩
            cases w with
            | input a =>
                simp only [B2Program.wireSupport, Finset.mem_singleton] at hi
                exact ⟨.input a, hw, hi.symm⟩
            | gate u => exact Fin.elim0 u
          · rintro ⟨w, hw, rfl⟩
            cases w with
            | input a => exact ⟨.input a, hw, by simp [B2Program.wireSupport]⟩
            | gate u => exact Fin.elim0 u
        rw [hsub, add_zero]
        exact Finset.card_image_le
    | @gate g prev line ih =>
        intro S
        let lastW : B2Wire n (g + 1) := .gate (Fin.last g)
        let S_prev : Finset (B2Wire n g) :=
          (S.erase lastW).attach.image fun ⟨w, hw⟩ =>
            match w with
            | .input i => .input i
            | .gate u =>
                if hlt : u.val < g then .gate ⟨u.val, hlt⟩
                else line.left
        have hcard_prev : S_prev.card ≤ (S.erase lastW).card := by
          exact Finset.card_image_le.trans (by simp)
        by_cases hmem : lastW ∈ S
        · let S' : Finset (B2Wire n g) := insert line.left (insert line.right S_prev)
          have hsub : (S.biUnion fun w => (prev.gate line).wireSupport w) ⊆
              S'.biUnion fun w => prev.wireSupport w := by
            intro a ha
            rcases Finset.mem_biUnion.mp ha with ⟨w, hwS, haw⟩
            by_cases hwlast : w = lastW
            · subst hwlast
              simp only [lastW, B2Program.wireSupport, B2Program.gateSupport_gate_last,
                Finset.mem_union] at haw
              rcases haw with hl | hr
              · exact Finset.mem_biUnion.mpr ⟨line.left, Finset.mem_insert_self _ _, hl⟩
              · exact Finset.mem_biUnion.mpr
                  ⟨line.right, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hr⟩
            · have hwe : w ∈ S.erase lastW := Finset.mem_erase.mpr ⟨hwlast, hwS⟩
              cases w with
              | input i =>
                  refine Finset.mem_biUnion.mpr ⟨.input i, ?_, by simpa [B2Program.wireSupport] using haw⟩
                  apply Finset.mem_insert_of_mem
                  apply Finset.mem_insert_of_mem
                  exact Finset.mem_image.mpr ⟨⟨.input i, hwe⟩, Finset.mem_attach _ _, rfl⟩
              | gate u =>
                  have hlt : u.val < g := by
                    have hu := u.isLt
                    have hne : u.val ≠ g := fun h => hwlast (congrArg B2Wire.gate (Fin.ext h))
                    omega
                  have hueq : u = (⟨u.val, hlt⟩ : Fin g).castSucc := Fin.ext rfl
                  rw [hueq] at haw
                  simp only [B2Program.wireSupport, B2Program.gateSupport_gate_castSucc] at haw
                  refine Finset.mem_biUnion.mpr ⟨.gate ⟨u.val, hlt⟩, ?_, haw⟩
                  apply Finset.mem_insert_of_mem
                  apply Finset.mem_insert_of_mem
                  refine Finset.mem_image.mpr ⟨⟨.gate u, hwe⟩, Finset.mem_attach _ _, ?_⟩
                  simp [hlt]
          have hS'card : S'.card ≤ S_prev.card + 2 := by
            calc S'.card ≤ (insert line.right S_prev).card + 1 := Finset.card_insert_le _ _
              _ ≤ (S_prev.card + 1) + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
              _ = S_prev.card + 2 := by omega
          have herase : (S.erase lastW).card + 1 = S.card := Finset.card_erase_add_one hmem
          have hrec := ih S'
          calc (S.biUnion fun w => (prev.gate line).wireSupport w).card
              ≤ (S'.biUnion fun w => prev.wireSupport w).card := Finset.card_le_card hsub
            _ ≤ S'.card + g := hrec
            _ ≤ S.card + (g + 1) := by omega
        · have hsub : (S.biUnion fun w => (prev.gate line).wireSupport w) ⊆
              S_prev.biUnion fun w => prev.wireSupport w := by
            intro a ha
            rcases Finset.mem_biUnion.mp ha with ⟨w, hwS, haw⟩
            have hwlast : w ≠ lastW := fun h => hmem (h ▸ hwS)
            have hwe : w ∈ S.erase lastW := Finset.mem_erase.mpr ⟨hwlast, hwS⟩
            cases w with
            | input i =>
                refine Finset.mem_biUnion.mpr ⟨.input i, ?_, by simpa [B2Program.wireSupport] using haw⟩
                exact Finset.mem_image.mpr ⟨⟨.input i, hwe⟩, Finset.mem_attach _ _, rfl⟩
            | gate u =>
                have hlt : u.val < g := by
                  have hu := u.isLt
                  have hne : u.val ≠ g := fun h => hwlast (congrArg B2Wire.gate (Fin.ext h))
                  omega
                have hueq : u = (⟨u.val, hlt⟩ : Fin g).castSucc := Fin.ext rfl
                rw [hueq] at haw
                simp only [B2Program.wireSupport, B2Program.gateSupport_gate_castSucc] at haw
                refine Finset.mem_biUnion.mpr ⟨.gate ⟨u.val, hlt⟩, ?_, haw⟩
                refine Finset.mem_image.mpr ⟨⟨.gate u, hwe⟩, Finset.mem_attach _ _, ?_⟩
                simp [hlt]
          have herase : (S.erase lastW).card ≤ S.card := Finset.card_erase_le
          have hrec := ih S_prev
          calc (S.biUnion fun w => (prev.gate line).wireSupport w).card
              ≤ (S_prev.biUnion fun w => prev.wireSupport w).card := Finset.card_le_card hsub
            _ ≤ S_prev.card + g := hrec
            _ ≤ S.card + (g + 1) := by omega
  intro w
  have hw := hall {w}
  simp only [Finset.singleton_biUnion, Finset.card_singleton] at hw
  omega

/-! ### 1.4 Unified Symbolic Simplification, Restriction, & Gate-Override Engine -/

/-- Symbolic value of a wire during forward `B_2` constant/polarity folding:
either a constant `Bool`, or a (possibly negated) wire in the simplified program. -/
inductive B2SymWire (n k : ℕ) : Type where
  | const (b : Bool) : B2SymWire n k
  | wire (neg : Bool) (w : B2Wire n k) : B2SymWire n k
deriving DecidableEq

/-- Evaluate a symbolic wire in a `B2Program`. -/
def B2SymWire.eval {n k : ℕ} (P : B2Program n k) (x : Fin n → Bool) : B2SymWire n k → Bool
  | .const b => b
  | .wire neg w => xor neg (P.trace x w)

/-- Cast a symbolic wire from `k` gates into `k + 1` gates. -/
def B2SymWire.castSucc {n k : ℕ} : B2SymWire n k → B2SymWire n (k + 1)
  | .const b => .const b
  | .wire neg w => .wire neg w.castSucc

@[simp] theorem B2SymWire.eval_castSucc {n k : ℕ} (P : B2Program n k) (line : B2Gate n k)
    (x : Fin n → Bool) (s : B2SymWire n k) :
    s.castSucc.eval (P.gate line) x = s.eval P x := by
  cases s <;> simp [B2SymWire.castSucc, B2SymWire.eval]

/-- Collapse a unary function `f : Bool → Bool` applied to wire `w` into a `B2SymWire`. -/
def b2SymUnary {n k : ℕ} (f : Bool → Bool) (w : B2Wire n k) : B2SymWire n k :=
  if f false == f true then .const (f false)
  else .wire (f false) w

theorem b2SymUnary_eval {n k : ℕ} (P : B2Program n k) (x : Fin n → Bool)
    (f : Bool → Bool) (w : B2Wire n k) :
    (b2SymUnary f w).eval P x = f (P.trace x w) := by
  unfold b2SymUnary
  cases h0 : f false <;> cases h1 : f true <;> cases hw : P.trace x w <;>
    simp [B2SymWire.eval, h0, h1, hw]

/-- Result of simplifying a single `B2Gate`. -/
inductive B2SimplifyGateResult (n' k : ℕ) : Type where
  | elim (val : B2SymWire n' k) : B2SimplifyGateResult n' k
  | keep (line' : B2Gate n' k) : B2SimplifyGateResult n' k

/-- Constructive `B_2` gate simplification: folds constants, collapses equal wires and degenerate
(≤ 1-input) operations, and absorbs input negations into `B2Op` at zero extra gate cost. -/
def b2SimplifyGate {n g n' k : ℕ} (env : B2Wire n g → B2SymWire n' k) (line : B2Gate n g) :
    B2SimplifyGateResult n' k :=
  match env line.left, env line.right with
  | .const c₁, .const c₂ => .elim (.const (line.op c₁ c₂))
  | .const c₁, .wire neg₂ w₂ => .elim (b2SymUnary (fun b => line.op c₁ (xor neg₂ b)) w₂)
  | .wire neg₁ w₁, .const c₂ => .elim (b2SymUnary (fun a => line.op (xor neg₁ a) c₂) w₁)
  | .wire neg₁ w₁, .wire neg₂ w₂ =>
      let op' := line.op.flipInputs neg₁ neg₂
      if w₁ = w₂ then
        .elim (b2SymUnary (fun a => op' a a) w₁)
      else if op' false false == op' false true && op' true false == op' true true then
        .elim (b2SymUnary (fun a => op' a false) w₁)
      else if op' false false == op' true false && op' false true == op' true true then
        .elim (b2SymUnary (fun b => op' false b) w₂)
      else
        .keep ⟨op', w₁, w₂⟩

theorem b2SimplifyGate_elim_eval {n g n' k : ℕ}
    (P : B2Program n g) (P' : B2Program n' k)
    (x : Fin n → Bool) (x' : Fin n' → Bool)
    (env : B2Wire n g → B2SymWire n' k)
    (henv : ∀ w, (env w).eval P' x' = P.trace x w)
    (line : B2Gate n g) (val : B2SymWire n' k)
    (h : b2SimplifyGate env line = .elim val) :
    val.eval P' x' = line.op (P.trace x line.left) (P.trace x line.right) := by
  rw [← henv line.left, ← henv line.right]
  unfold b2SimplifyGate at h
  cases h1 : env line.left with
  | const c₁ =>
      cases h2 : env line.right with
      | const c₂ =>
          simp only [h1, h2, B2SimplifyGateResult.elim.injEq] at h
          subst h; rfl
      | wire neg₂ w₂ =>
          simp only [h1, h2, B2SimplifyGateResult.elim.injEq] at h
          subst h
          simpa [B2SymWire.eval] using b2SymUnary_eval P' x' (fun b => line.op c₁ (xor neg₂ b)) w₂
  | wire neg₁ w₁ =>
      cases h2 : env line.right with
      | const c₂ =>
          simp only [h1, h2, B2SimplifyGateResult.elim.injEq] at h
          subst h
          simpa [B2SymWire.eval] using b2SymUnary_eval P' x' (fun a => line.op (xor neg₁ a) c₂) w₁
      | wire neg₂ w₂ =>
          simp only [h1, h2] at h
          split_ifs at h with hweq hdep2 hdep1
          · injection h with hval; subst hval; subst hweq
            simpa [B2SymWire.eval, B2Op.flipInputs] using
              b2SymUnary_eval P' x' (fun a => line.op.flipInputs neg₁ neg₂ a a) w₁
          · injection h with hval; subst hval
            rw [b2SymUnary_eval]
            simp only [Bool.and_eq_true, beq_iff_eq] at hdep2
            simp only [B2SymWire.eval, B2Op.flipInputs] at hdep2 ⊢
            cases ha : P'.trace x' w₁ <;> cases hb : P'.trace x' w₂ <;> simp_all
          · injection h with hval; subst hval
            rw [b2SymUnary_eval]
            simp only [Bool.and_eq_true, beq_iff_eq] at hdep1
            simp only [B2SymWire.eval, B2Op.flipInputs] at hdep1 ⊢
            cases ha : P'.trace x' w₁ <;> cases hb : P'.trace x' w₂ <;> simp_all

theorem b2SimplifyGate_keep_spec {n g n' k : ℕ}
    (env : B2Wire n g → B2SymWire n' k) (line : B2Gate n g) (line' : B2Gate n' k)
    (h : b2SimplifyGate env line = .keep line') :
    line'.left ≠ line'.right ∧
    isEssentialB2Op line'.op = true ∧
    isLinearB2Op line'.op = isLinearB2Op line.op ∧
    isAndTypeB2Op line'.op = isAndTypeB2Op line.op ∧
    ∃ neg₁ neg₂ : Bool,
      env line.left = .wire neg₁ line'.left ∧
      env line.right = .wire neg₂ line'.right ∧
      line'.op = line.op.flipInputs neg₁ neg₂ := by
  unfold b2SimplifyGate at h
  cases h1 : env line.left with
  | const c₁ => cases h2 : env line.right <;> simp [h1, h2] at h
  | wire neg₁ w₁ =>
      cases h2 : env line.right with
      | const c₂ => simp [h1, h2] at h
      | wire neg₂ w₂ =>
          simp only [h1, h2] at h
          split_ifs at h with hweq hdep2 hdep1
          injection h with hline'
          subst hline'
          have hess : isEssentialB2Op (line.op.flipInputs neg₁ neg₂) = true := by
            unfold isEssentialB2Op
            simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
              beq_eq_false_iff_ne]
            have h2' : ¬((line.op.flipInputs neg₁ neg₂ false false ==
                line.op.flipInputs neg₁ neg₂ false true) &&
                (line.op.flipInputs neg₁ neg₂ true false ==
                line.op.flipInputs neg₁ neg₂ true true)) = true := hdep2
            have h1' : ¬((line.op.flipInputs neg₁ neg₂ false false ==
                line.op.flipInputs neg₁ neg₂ true false) &&
                (line.op.flipInputs neg₁ neg₂ false true ==
                line.op.flipInputs neg₁ neg₂ true true)) = true := hdep1
            constructor
            · cases a : (line.op.flipInputs neg₁ neg₂ false false ==
                  line.op.flipInputs neg₁ neg₂ false true) <;>
              cases b : (line.op.flipInputs neg₁ neg₂ true false ==
                  line.op.flipInputs neg₁ neg₂ true true) <;> simp_all
            · cases a : (line.op.flipInputs neg₁ neg₂ false false ==
                  line.op.flipInputs neg₁ neg₂ true false) <;>
              cases b : (line.op.flipInputs neg₁ neg₂ false true ==
                  line.op.flipInputs neg₁ neg₂ true true) <;> simp_all
          exact ⟨hweq, hess, isLinearB2Op_flipInputs line.op neg₁ neg₂,
            isAndTypeB2Op_flipInputs line.op neg₁ neg₂,
            neg₁, neg₂, rfl, rfl, rfl⟩

/-- Result of simplifying a `B2Program n g` into `n'` inputs. -/
structure B2SimplifiedProgram (n g n' : ℕ) : Type where
  size : ℕ
  program : B2Program n' size
  env : B2Wire n g → B2SymWire n' size
  eliminated : Finset (Fin g)

/-- Helper: lift an environment `B2Wire n g → α` to `B2Wire n (g + 1) → α` by specifying the value
at the newly appended gate `Fin.last g`. -/
def b2WireLastCases {n g : ℕ} {α : Type*} (lastVal : α) (prev : B2Wire n g → α) :
    B2Wire n (g + 1) → α
  | .input i => prev (.input i)
  | .gate u => Fin.lastCases lastVal (fun u' => prev (.gate u')) u

@[simp] theorem b2WireLastCases_input {n g : ℕ} {α : Type*} (lastVal : α) (prev : B2Wire n g → α)
    (i : Fin n) :
    b2WireLastCases lastVal prev (.input i) = prev (.input i) := rfl

@[simp] theorem b2WireLastCases_gate_last {n g : ℕ} {α : Type*} (lastVal : α)
    (prev : B2Wire n g → α) :
    b2WireLastCases lastVal prev (.gate (Fin.last g)) = lastVal := by
  simp [b2WireLastCases]

@[simp] theorem b2WireLastCases_gate_castSucc {n g : ℕ} {α : Type*} (lastVal : α)
    (prev : B2Wire n g → α) (u : Fin g) :
    b2WireLastCases lastVal prev (.gate u.castSucc) = prev (.gate u) := by
  simp [b2WireLastCases]

@[simp] theorem b2WireLastCases_castSucc {n g : ℕ} {α : Type*} (lastVal : α)
    (prev : B2Wire n g → α) (w : B2Wire n g) :
    b2WireLastCases lastVal prev w.castSucc = prev w := by
  cases w <;> simp [B2Wire.castSucc, b2WireLastCases]

/-- Unified forward `B_2` simplification pass with arbitrary symbolic input map `inMap` and optional
gate constant overrides `gateOv`. -/
def b2SimplifyProgramOv {n n' : ℕ} (inMap : Fin n → B2SymWire n' 0) :
    ∀ {g : ℕ}, (Fin g → Option Bool) → B2Program n g → B2SimplifiedProgram n g n'
  | 0, _, .empty =>
      { size := 0
        program := .empty
        env := fun w => match w with | .input i => inMap i | .gate u => Fin.elim0 u
        eliminated := ∅ }
  | g + 1, gateOv, .gate prev line =>
      let prevS := b2SimplifyProgramOv inMap (fun u => gateOv u.castSucc) prev
      match gateOv (Fin.last g) with
      | some b =>
          { size := prevS.size
            program := prevS.program
            env := b2WireLastCases (.const b) prevS.env
            eliminated := insert (Fin.last g) (prevS.eliminated.map Fin.castSuccEmb) }
      | none =>
          match b2SimplifyGate prevS.env line with
          | .elim val =>
              { size := prevS.size
                program := prevS.program
                env := b2WireLastCases val prevS.env
                eliminated := insert (Fin.last g) (prevS.eliminated.map Fin.castSuccEmb) }
          | .keep line' =>
              { size := prevS.size + 1
                program := prevS.program.gate line'
                env := b2WireLastCases (.wire false (.gate (Fin.last prevS.size)))
                  (fun w => (prevS.env w).castSucc)
                eliminated := prevS.eliminated.map Fin.castSuccEmb }

/-- Standard simplification pass without gate overrides. -/
def b2SimplifyProgram {n n' g : ℕ} (inMap : Fin n → B2SymWire n' 0) (P : B2Program n g) :
    B2SimplifiedProgram n g n' :=
  b2SimplifyProgramOv inMap (fun _ => none) P

/-- Identity symbolic input map `i ↦ .wire false (.input i)`. -/
def idSymInMap (n : ℕ) : Fin n → B2SymWire n 0 :=
  fun i => .wire false (.input i)

/-- Exact total-gate conservation for `b2SimplifyProgramOv`. -/
theorem b2SimplifyProgramOv_size_add_eliminated {n n' : ℕ} (inMap : Fin n → B2SymWire n' 0) :
    ∀ {g : ℕ} (gateOv : Fin g → Option Bool) (P : B2Program n g),
      (b2SimplifyProgramOv inMap gateOv P).size +
        (b2SimplifyProgramOv inMap gateOv P).eliminated.card = g
  | 0, _, .empty => by simp [b2SimplifyProgramOv]
  | g + 1, gateOv, .gate prev line => by
      have ih := b2SimplifyProgramOv_size_add_eliminated inMap (fun u => gateOv u.castSucc) prev
      rw [b2SimplifyProgramOv]
      set prevS := b2SimplifyProgramOv inMap (fun u => gateOv u.castSucc) prev
      have hnot : Fin.last g ∉ prevS.eliminated.map Fin.castSuccEmb := by
        intro hm; rcases Finset.mem_map.mp hm with ⟨v, _, hv⟩; exact Fin.castSucc_ne_last v hv
      cases hOv : gateOv (Fin.last g) with
      | some b =>
          dsimp only
          rw [Finset.card_insert_of_notMem hnot, Finset.card_map]
          omega
      | none =>
          dsimp only
          cases b2SimplifyGate prevS.env line with
          | elim val =>
              dsimp only
              rw [Finset.card_insert_of_notMem hnot, Finset.card_map]
              omega
          | keep line' =>
              dsimp only
              rw [Finset.card_map]
              omega

/-- Exact linear-gate conservation for `b2SimplifyProgramOv`. -/
theorem b2SimplifyProgramOv_linear_add_eliminated {n n' : ℕ} (inMap : Fin n → B2SymWire n' 0) :
    ∀ {g : ℕ} (gateOv : Fin g → Option Bool) (P : B2Program n g),
      (b2SimplifyProgramOv inMap gateOv P).program.linearGateCount +
        (P.linearGates ∩ (b2SimplifyProgramOv inMap gateOv P).eliminated).card =
        P.linearGateCount
  | 0, _, .empty => by
      simp [b2SimplifyProgramOv, B2Program.linearGateCount, B2Program.linearGates,
        Finset.eq_empty_of_isEmpty]
  | g + 1, gateOv, .gate prev line => by
      have ih := b2SimplifyProgramOv_linear_add_eliminated inMap (fun u => gateOv u.castSucc) prev
      rw [b2SimplifyProgramOv]
      set prevS := b2SimplifyProgramOv inMap (fun u => gateOv u.castSucc) prev
      have hnot : ∀ S : Finset (Fin g), Fin.last g ∉ S.map Fin.castSuccEmb := by
        intro S hm; rcases Finset.mem_map.mp hm with ⟨v, _, hv⟩; exact Fin.castSucc_ne_last v hv
      have hmap_inter : prev.linearGates.map Fin.castSuccEmb ∩
          prevS.eliminated.map Fin.castSuccEmb =
          (prev.linearGates ∩ prevS.eliminated).map Fin.castSuccEmb := by
        ext u; simp only [Finset.mem_inter, Finset.mem_map]
        constructor
        · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, hba⟩⟩
          have := Fin.castSucc_injective g hba; subst this; exact ⟨b, ⟨ha, hb⟩, rfl⟩
        · rintro ⟨a, ⟨ha, hb⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, ⟨a, hb, rfl⟩⟩
      rw [prev.linearGateCount_gate line, prev.linearGates_gate line]
      have helim_case : ∀ (hlin : Bool),
          (if hlin = true then insert (Fin.last g) (prev.linearGates.map Fin.castSuccEmb)
            else prev.linearGates.map Fin.castSuccEmb) ∩
            insert (Fin.last g) (prevS.eliminated.map Fin.castSuccEmb) =
          if hlin = true then
            insert (Fin.last g) ((prev.linearGates ∩ prevS.eliminated).map Fin.castSuccEmb)
          else (prev.linearGates ∩ prevS.eliminated).map Fin.castSuccEmb := by
        intro hlin; cases hlin
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [Finset.inter_insert_of_notMem (hnot _), hmap_inter]
        · simp only [↓reduceIte]
          ext u; simp only [Finset.mem_inter, Finset.mem_insert]
          by_cases hu : u = Fin.last g
          · subst hu; simp
          · simp [hu, ← hmap_inter]
      cases hOv : gateOv (Fin.last g) with
      | some b =>
          rw [helim_case]
          cases isLinearB2Op line.op
          · simp [Finset.card_map]; omega
          · simp only [↓reduceIte, Finset.card_insert_of_notMem (hnot _), Finset.card_map]; omega
      | none =>
          cases hsg : b2SimplifyGate prevS.env line with
          | elim val =>
              rw [helim_case]
              cases isLinearB2Op line.op
              · simp [Finset.card_map]; omega
              · simp only [↓reduceIte, Finset.card_insert_of_notMem (hnot _), Finset.card_map]; omega
          | keep line' =>
              have hspec := b2SimplifyGate_keep_spec prevS.env line line' hsg
              rw [prevS.program.linearGateCount_gate line', hspec.2.2.1]
              cases isLinearB2Op line.op
              · simp only [Bool.false_eq_true, ↓reduceIte, hmap_inter, Finset.card_map]; omega
              · simp only [↓reduceIte, Finset.insert_inter_of_notMem (hnot _), hmap_inter,
                  Finset.card_map]; omega

/-- Exact nonlinear (`AND`-type) gate conservation for `b2SimplifyProgramOv`. -/
theorem b2SimplifyProgramOv_nonlinear_add_eliminated {n n' : ℕ} (inMap : Fin n → B2SymWire n' 0) :
    ∀ {g : ℕ} (gateOv : Fin g → Option Bool) (P : B2Program n g),
      (b2SimplifyProgramOv inMap gateOv P).program.nonlinearGateCount +
        (P.nonlinearGates ∩ (b2SimplifyProgramOv inMap gateOv P).eliminated).card =
        P.nonlinearGateCount
  | 0, _, .empty => by
      simp [b2SimplifyProgramOv, B2Program.nonlinearGateCount, B2Program.nonlinearGates,
        Finset.eq_empty_of_isEmpty]
  | g + 1, gateOv, .gate prev line => by
      have ih := b2SimplifyProgramOv_nonlinear_add_eliminated inMap (fun u => gateOv u.castSucc) prev
      rw [b2SimplifyProgramOv]
      set prevS := b2SimplifyProgramOv inMap (fun u => gateOv u.castSucc) prev
      have hnot : ∀ S : Finset (Fin g), Fin.last g ∉ S.map Fin.castSuccEmb := by
        intro S hm; rcases Finset.mem_map.mp hm with ⟨v, _, hv⟩; exact Fin.castSucc_ne_last v hv
      have hmap_inter : prev.nonlinearGates.map Fin.castSuccEmb ∩
          prevS.eliminated.map Fin.castSuccEmb =
          (prev.nonlinearGates ∩ prevS.eliminated).map Fin.castSuccEmb := by
        ext u; simp only [Finset.mem_inter, Finset.mem_map]
        constructor
        · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, hba⟩⟩
          have := Fin.castSucc_injective g hba; subst this; exact ⟨b, ⟨ha, hb⟩, rfl⟩
        · rintro ⟨a, ⟨ha, hb⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, ⟨a, hb, rfl⟩⟩
      rw [prev.nonlinearGateCount_gate line, prev.nonlinearGates_gate line]
      have helim_case : ∀ (hnl : Bool),
          (if hnl = true then insert (Fin.last g) (prev.nonlinearGates.map Fin.castSuccEmb)
            else prev.nonlinearGates.map Fin.castSuccEmb) ∩
            insert (Fin.last g) (prevS.eliminated.map Fin.castSuccEmb) =
          if hnl = true then
            insert (Fin.last g) ((prev.nonlinearGates ∩ prevS.eliminated).map Fin.castSuccEmb)
          else (prev.nonlinearGates ∩ prevS.eliminated).map Fin.castSuccEmb := by
        intro hnl; cases hnl
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [Finset.inter_insert_of_notMem (hnot _), hmap_inter]
        · simp only [↓reduceIte]
          ext u; simp only [Finset.mem_inter, Finset.mem_insert]
          by_cases hu : u = Fin.last g
          · subst hu; simp
          · simp [hu, ← hmap_inter]
      cases hOv : gateOv (Fin.last g) with
      | some b =>
          rw [helim_case]
          cases isAndTypeB2Op line.op
          · simp [Finset.card_map]; omega
          · simp only [↓reduceIte, Finset.card_insert_of_notMem (hnot _), Finset.card_map]; omega
      | none =>
          cases hsg : b2SimplifyGate prevS.env line with
          | elim val =>
              rw [helim_case]
              cases isAndTypeB2Op line.op
              · simp [Finset.card_map]; omega
              · simp only [↓reduceIte, Finset.card_insert_of_notMem (hnot _), Finset.card_map]; omega
          | keep line' =>
              have hspec := b2SimplifyGate_keep_spec prevS.env line line' hsg
              rw [prevS.program.nonlinearGateCount_gate line', hspec.2.2.2.1]
              cases isAndTypeB2Op line.op
              · simp only [Bool.false_eq_true, ↓reduceIte, hmap_inter, Finset.card_map]; omega
              · simp only [↓reduceIte, Finset.insert_inter_of_notMem (hnot _), hmap_inter,
                  Finset.card_map]; omega

/-- Every surviving gate of `b2SimplifyProgramOv` is essential (`isEssentialB2Op = true`) with
distinct inputs (`left ≠ right`). -/
theorem b2SimplifyProgramOv_normalized {n n' : ℕ} (inMap : Fin n → B2SymWire n' 0) :
    ∀ {g : ℕ} (gateOv : Fin g → Option Bool) (P : B2Program n g)
      (u : Fin (b2SimplifyProgramOv inMap gateOv P).size),
      let line := (b2SimplifyProgramOv inMap gateOv P).program.lines u
      line.left ≠ line.right ∧ isEssentialB2Op line.op = true
  | 0, _, .empty, u => Fin.elim0 u
  | g + 1, gateOv, .gate prev line, u => by
      have ih := b2SimplifyProgramOv_normalized inMap (fun v => gateOv v.castSucc) prev
      revert u
      rw [b2SimplifyProgramOv]
      set prevS := b2SimplifyProgramOv inMap (fun v => gateOv v.castSucc) prev
      cases hOv : gateOv (Fin.last g) with
      | some b => exact ih
      | none =>
          cases hsg : b2SimplifyGate prevS.env line with
          | elim val => exact ih
          | keep line' =>
              have hspec := b2SimplifyGate_keep_spec prevS.env line line' hsg
              intro u
              cases u using Fin.lastCases with
              | last =>
                  simp only [B2Program.lines_gate_last, B2Gate.mapWires]
                  exact ⟨fun h => hspec.1 (B2Wire.castSucc_injective h), hspec.2.1⟩
              | cast u' =>
                  simp only [B2Program.lines_gate_castSucc, B2Gate.mapWires]
                  have hu' := ih u'
                  exact ⟨fun h => hu'.1 (B2Wire.castSucc_injective h), hu'.2⟩

/-- Semantic soundness of `b2SimplifyProgramOv`. -/
theorem b2SimplifyProgramOv_sound {n n' : ℕ} (inMap : Fin n → B2SymWire n' 0) :
    ∀ {g : ℕ} (gateOv : Fin g → Option Bool) (P : B2Program n g) (x' : Fin n' → Bool)
      (_ : ∀ (u : Fin g) (b : Bool), gateOv u = some b →
        P.eval (fun i => (inMap i).eval .empty x') u = b)
      (w : B2Wire n g),
      ((b2SimplifyProgramOv inMap gateOv P).env w).eval
        (b2SimplifyProgramOv inMap gateOv P).program x' =
      P.trace (fun i => (inMap i).eval .empty x') w
  | 0, _, .empty, x', _, w => by
      cases w with
      | input i => rfl
      | gate u => exact Fin.elim0 u
  | g + 1, gateOv, .gate prev line, x', hov, w => by
      have hov_prev : ∀ (u : Fin g) (b : Bool), gateOv u.castSucc = some b →
          prev.eval (fun i => (inMap i).eval .empty x') u = b := fun u b hb => by
        simpa using hov u.castSucc b hb
      have ih := b2SimplifyProgramOv_sound inMap (fun u => gateOv u.castSucc) prev x' hov_prev
      rw [b2SimplifyProgramOv]
      set prevS := b2SimplifyProgramOv inMap (fun u => gateOv u.castSucc) prev
      cases hOv : gateOv (Fin.last g) with
      | some b =>
          cases w with
          | input i => exact ih (.input i)
          | gate u =>
              cases u using Fin.lastCases with
              | last =>
                  have hlast := hov (Fin.last g) b hOv
                  simpa [B2SymWire.eval] using hlast.symm
              | cast u' =>
                  simpa using ih (.gate u')
      | none =>
          cases hsg : b2SimplifyGate prevS.env line with
          | elim val =>
              cases w with
              | input i => exact ih (.input i)
              | gate u =>
                  cases u using Fin.lastCases with
                  | last =>
                      simp only [b2WireLastCases_gate_last, B2Program.trace_gate,
                        B2Program.eval_gate_last]
                      exact b2SimplifyGate_elim_eval prev prevS.program
                        (fun i => (inMap i).eval .empty x') x' prevS.env ih line val hsg
                  | cast u' =>
                      simpa using ih (.gate u')
          | keep line' =>
              have hspec := b2SimplifyGate_keep_spec prevS.env line line' hsg
              cases w with
              | input i =>
                  simp only [b2WireLastCases_input, B2SymWire.eval_castSucc]
                  exact ih (.input i)
              | gate u =>
                  cases u using Fin.lastCases with
                  | last =>
                      rcases hspec.2.2.2.2 with ⟨neg₁, neg₂, hl, hr, hop⟩
                      simp only [b2WireLastCases_gate_last, B2SymWire.eval, Bool.false_xor,
                        B2Program.trace_gate, B2Program.eval_gate_last, hop, B2Op.flipInputs]
                      have h1 := ih line.left
                      have h2 := ih line.right
                      rw [hl] at h1; rw [hr] at h2
                      simp only [B2SymWire.eval] at h1 h2
                      rw [h1, h2]
                  | cast u' =>
                      simp only [b2WireLastCases_gate_castSucc, B2SymWire.eval_castSucc]
                      simpa using ih (.gate u')

/-- Helper: symbolic wire cast preservation of `.const`. -/
theorem b2SimplifyProgramOv_env_const_gate {n n' g : ℕ}
    (inMap : Fin n → B2SymWire n' 0) (gateOv : Fin (g + 1) → Option Bool)
    (prev : B2Program n g) (line : B2Gate n g) (w : B2Wire n g) (b : Bool) :
    (b2SimplifyProgramOv inMap gateOv (prev.gate line)).env w.castSucc = .const b ↔
      (b2SimplifyProgramOv inMap (fun u => gateOv u.castSucc) prev).env w = .const b := by
  rw [b2SimplifyProgramOv]
  cases gateOv (Fin.last g) with
  | some _ => simp
  | none =>
      cases b2SimplifyGate (b2SimplifyProgramOv inMap (fun u => gateOv u.castSucc) prev).env line with
      | elim _ => simp
      | keep _ =>
          dsimp only
          rw [b2WireLastCases_castSucc]
          cases (b2SimplifyProgramOv inMap (fun u => gateOv u.castSucc) prev).env w <;>
            simp [B2SymWire.castSucc]

/-- If an argument wire of gate `u` simplifies to `.const c` (or gate `u` is overridden), then gate
`u` is eliminated by `b2SimplifyProgramOv`. -/
theorem b2SimplifyProgramOv_elim_of_const_arg {n n' : ℕ} (inMap : Fin n → B2SymWire n' 0) :
    ∀ {g : ℕ} (gateOv : Fin g → Option Bool) (P : B2Program n g) (u : Fin g) (c : Bool),
      ((b2SimplifyProgramOv inMap gateOv P).env (P.lines u).left = .const c ∨
       (b2SimplifyProgramOv inMap gateOv P).env (P.lines u).right = .const c) →
      u ∈ (b2SimplifyProgramOv inMap gateOv P).eliminated
  | 0, _, .empty, u, _, _ => Fin.elim0 u
  | g + 1, gateOv, .gate prev line, u, c, harg => by
      cases u using Fin.lastCases with
      | last =>
          simp only [B2Program.lines_gate_last, B2Gate.mapWires] at harg
          have harg' :
              (b2SimplifyProgramOv inMap (fun v => gateOv v.castSucc) prev).env line.left = .const c ∨
              (b2SimplifyProgramOv inMap (fun v => gateOv v.castSucc) prev).env line.right = .const c := by
            rcases harg with hl | hr
            · left; exact (b2SimplifyProgramOv_env_const_gate inMap gateOv prev line line.left c).mp hl
            · right; exact (b2SimplifyProgramOv_env_const_gate inMap gateOv prev line line.right c).mp hr
          rw [b2SimplifyProgramOv]
          cases gateOv (Fin.last g) with
          | some _ => exact Finset.mem_insert_self _ _
          | none =>
              rcases harg' with hl | hr
              · unfold b2SimplifyGate
                rw [hl]
                cases (b2SimplifyProgramOv inMap (fun v => gateOv v.castSucc) prev).env line.right <;>
                  exact Finset.mem_insert_self _ _
              · unfold b2SimplifyGate
                rw [hr]
                cases (b2SimplifyProgramOv inMap (fun v => gateOv v.castSucc) prev).env line.left <;>
                  exact Finset.mem_insert_self _ _
      | cast u' =>
          simp only [B2Program.lines_gate_castSucc, B2Gate.mapWires] at harg
          have harg' :
              (b2SimplifyProgramOv inMap (fun v => gateOv v.castSucc) prev).env (prev.lines u').left = .const c ∨
              (b2SimplifyProgramOv inMap (fun v => gateOv v.castSucc) prev).env (prev.lines u').right = .const c := by
            rcases harg with hl | hr
            · left; exact (b2SimplifyProgramOv_env_const_gate inMap gateOv prev line _ c).mp hl
            · right; exact (b2SimplifyProgramOv_env_const_gate inMap gateOv prev line _ c).mp hr
          have helim := b2SimplifyProgramOv_elim_of_const_arg inMap (fun v => gateOv v.castSucc) prev u' c harg'
          rw [b2SimplifyProgramOv]
          cases gateOv (Fin.last g) with
          | some _ => exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨u', helim, rfl⟩)
          | none =>
              cases b2SimplifyGate (b2SimplifyProgramOv inMap (fun v => gateOv v.castSucc) prev).env line with
              | elim _ => exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨u', helim, rfl⟩)
              | keep _ => exact Finset.mem_map.mpr ⟨u', helim, rfl⟩

/-- If gate `u` has `gateOv u = some b`, then `u ∈ eliminated` and `env (.gate u) = .const b`. -/
theorem b2SimplifyProgramOv_of_override {n n' : ℕ} (inMap : Fin n → B2SymWire n' 0) :
    ∀ {g : ℕ} (gateOv : Fin g → Option Bool) (P : B2Program n g) (u : Fin g) (b : Bool),
      gateOv u = some b →
      u ∈ (b2SimplifyProgramOv inMap gateOv P).eliminated ∧
      (b2SimplifyProgramOv inMap gateOv P).env (.gate u) = .const b
  | 0, _, .empty, u, _, _ => Fin.elim0 u
  | g + 1, gateOv, .gate prev line, u, b, hov => by
      cases u using Fin.lastCases with
      | last =>
          rw [b2SimplifyProgramOv]
          rw [hov]
          exact ⟨Finset.mem_insert_self _ _, by simp⟩
      | cast u' =>
          obtain ⟨helim, hconst⟩ := b2SimplifyProgramOv_of_override inMap
            (fun v => gateOv v.castSucc) prev u' b hov
          refine ⟨?_, (b2SimplifyProgramOv_env_const_gate inMap gateOv prev line (.gate u') b).mpr hconst⟩
          rw [b2SimplifyProgramOv]
          cases gateOv (Fin.last g) with
          | some _ => exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨u', helim, rfl⟩)
          | none =>
              cases b2SimplifyGate (b2SimplifyProgramOv inMap (fun v => gateOv v.castSucc) prev).env line with
              | elim _ => exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨u', helim, rfl⟩)
              | keep _ => exact Finset.mem_map.mpr ⟨u', helim, rfl⟩

/-- If an input `i` maps to `.const b` under `inMap`, then `env (.input i) = .const b`. -/
theorem b2SimplifyProgramOv_env_input_const {n n' : ℕ} (inMap : Fin n → B2SymWire n' 0)
    (i : Fin n) (b : Bool) (hi : inMap i = .const b) :
    ∀ {g : ℕ} (gateOv : Fin g → Option Bool) (P : B2Program n g),
      (b2SimplifyProgramOv inMap gateOv P).env (.input i) = .const b
  | 0, _, .empty => hi
  | g + 1, gateOv, .gate prev line => by
      have ih := b2SimplifyProgramOv_env_input_const inMap i b hi (fun v => gateOv v.castSucc) prev
      exact (b2SimplifyProgramOv_env_const_gate inMap gateOv prev line (.input i) b).mpr ih

/-- If gate `u` has a controlling constant on its left (or right) input, it simplifies to `.const c`
and is eliminated! -/
theorem b2SimplifyProgramOv_const_of_controlling_left {n n' : ℕ} (inMap : Fin n → B2SymWire n' 0) :
    ∀ {g : ℕ} (gateOv : Fin g → Option Bool) (P : B2Program n g) (u : Fin g) (a c : Bool),
      gateOv u = none →
      (∀ b : Bool, (P.lines u).op a b = c) →
      (b2SimplifyProgramOv inMap gateOv P).env (P.lines u).left = .const a →
      u ∈ (b2SimplifyProgramOv inMap gateOv P).eliminated ∧
      (b2SimplifyProgramOv inMap gateOv P).env (.gate u) = .const c
  | 0, _, .empty, u, _, _, _, _, _ => Fin.elim0 u
  | g + 1, gateOv, .gate prev line, u, a, c, hnone, hctrl, hleft => by
      cases u using Fin.lastCases with
      | last =>
          simp only [B2Program.lines_gate_last, B2Gate.mapWires] at hctrl hleft
          have hleft' := (b2SimplifyProgramOv_env_const_gate inMap gateOv prev line line.left a).mp hleft
          rw [b2SimplifyProgramOv]
          rw [hnone]
          have hsg : b2SimplifyGate (b2SimplifyProgramOv inMap (fun v => gateOv v.castSucc) prev).env line =
              .elim (.const c) := by
            unfold b2SimplifyGate
            rw [hleft']
            cases (b2SimplifyProgramOv inMap (fun v => gateOv v.castSucc) prev).env line.right with
            | const c₂ => simp [hctrl c₂]
            | wire neg₂ w₂ =>
                unfold b2SymUnary
                simp [hctrl]
          rw [hsg]
          exact ⟨Finset.mem_insert_self _ _, by simp⟩
      | cast u' =>
          simp only [B2Program.lines_gate_castSucc, B2Gate.mapWires] at hctrl hleft
          have hleft' := (b2SimplifyProgramOv_env_const_gate inMap gateOv prev line _ a).mp hleft
          obtain ⟨helim, hconst⟩ := b2SimplifyProgramOv_const_of_controlling_left inMap
            (fun v => gateOv v.castSucc) prev u' a c hnone hctrl hleft'
          refine ⟨?_, (b2SimplifyProgramOv_env_const_gate inMap gateOv prev line (.gate u') c).mpr hconst⟩
          rw [b2SimplifyProgramOv]
          cases gateOv (Fin.last g) with
          | some _ => exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨u', helim, rfl⟩)
          | none =>
              cases b2SimplifyGate (b2SimplifyProgramOv inMap (fun v => gateOv v.castSucc) prev).env line with
              | elim _ => exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨u', helim, rfl⟩)
              | keep _ => exact Finset.mem_map.mpr ⟨u', helim, rfl⟩

/-- Right-port analogue of `b2SimplifyProgramOv_const_of_controlling_left`. -/
theorem b2SimplifyProgramOv_const_of_controlling_right {n n' : ℕ} (inMap : Fin n → B2SymWire n' 0) :
    ∀ {g : ℕ} (gateOv : Fin g → Option Bool) (P : B2Program n g) (u : Fin g) (b c : Bool),
      gateOv u = none →
      (∀ a : Bool, (P.lines u).op a b = c) →
      (b2SimplifyProgramOv inMap gateOv P).env (P.lines u).right = .const b →
      u ∈ (b2SimplifyProgramOv inMap gateOv P).eliminated ∧
      (b2SimplifyProgramOv inMap gateOv P).env (.gate u) = .const c
  | 0, _, .empty, u, _, _, _, _, _ => Fin.elim0 u
  | g + 1, gateOv, .gate prev line, u, b, c, hnone, hctrl, hright => by
      cases u using Fin.lastCases with
      | last =>
          simp only [B2Program.lines_gate_last, B2Gate.mapWires] at hctrl hright
          have hright' := (b2SimplifyProgramOv_env_const_gate inMap gateOv prev line line.right b).mp hright
          rw [b2SimplifyProgramOv]
          rw [hnone]
          have hsg : b2SimplifyGate (b2SimplifyProgramOv inMap (fun v => gateOv v.castSucc) prev).env line =
              .elim (.const c) := by
            unfold b2SimplifyGate
            rw [hright']
            cases (b2SimplifyProgramOv inMap (fun v => gateOv v.castSucc) prev).env line.left with
            | const c₁ => simp [hctrl c₁]
            | wire neg₁ w₁ =>
                unfold b2SymUnary
                simp [hctrl]
          rw [hsg]
          exact ⟨Finset.mem_insert_self _ _, by simp⟩
      | cast u' =>
          simp only [B2Program.lines_gate_castSucc, B2Gate.mapWires] at hctrl hright
          have hright' := (b2SimplifyProgramOv_env_const_gate inMap gateOv prev line _ b).mp hright
          obtain ⟨helim, hconst⟩ := b2SimplifyProgramOv_const_of_controlling_right inMap
            (fun v => gateOv v.castSucc) prev u' b c hnone hctrl hright'
          refine ⟨?_, (b2SimplifyProgramOv_env_const_gate inMap gateOv prev line (.gate u') c).mpr hconst⟩
          rw [b2SimplifyProgramOv]
          cases gateOv (Fin.last g) with
          | some _ => exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨u', helim, rfl⟩)
          | none =>
              cases b2SimplifyGate (b2SimplifyProgramOv inMap (fun v => gateOv v.castSucc) prev).env line with
              | elim _ => exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨u', helim, rfl⟩)
              | keep _ => exact Finset.mem_map.mpr ⟨u', helim, rfl⟩

/-- If BOTH inputs of gate `u` simplify to constants, then `u` simplifies to `.const` and is eliminated. -/
theorem b2SimplifyProgramOv_const_of_both_const {n n' : ℕ} (inMap : Fin n → B2SymWire n' 0) :
    ∀ {g : ℕ} (gateOv : Fin g → Option Bool) (P : B2Program n g) (u : Fin g) (c₁ c₂ : Bool),
      (b2SimplifyProgramOv inMap gateOv P).env (P.lines u).left = .const c₁ →
      (b2SimplifyProgramOv inMap gateOv P).env (P.lines u).right = .const c₂ →
      ∃ c : Bool, u ∈ (b2SimplifyProgramOv inMap gateOv P).eliminated ∧
        (b2SimplifyProgramOv inMap gateOv P).env (.gate u) = .const c
  | 0, _, .empty, u, _, _, _, _ => Fin.elim0 u
  | g + 1, gateOv, .gate prev line, u, c₁, c₂, hl, hr => by
      cases u using Fin.lastCases with
      | last =>
          simp only [B2Program.lines_gate_last, B2Gate.mapWires] at hl hr
          have hl' := (b2SimplifyProgramOv_env_const_gate inMap gateOv prev line line.left c₁).mp hl
          have hr' := (b2SimplifyProgramOv_env_const_gate inMap gateOv prev line line.right c₂).mp hr
          rw [b2SimplifyProgramOv]
          cases gateOv (Fin.last g) with
          | some b => exact ⟨b, Finset.mem_insert_self _ _, by simp⟩
          | none =>
              have hsg : b2SimplifyGate (b2SimplifyProgramOv inMap (fun v => gateOv v.castSucc) prev).env line =
                  .elim (.const (line.op c₁ c₂)) := by
                unfold b2SimplifyGate; rw [hl', hr']
              rw [hsg]
              exact ⟨line.op c₁ c₂, Finset.mem_insert_self _ _, by simp⟩
      | cast u' =>
          simp only [B2Program.lines_gate_castSucc, B2Gate.mapWires] at hl hr
          have hl' := (b2SimplifyProgramOv_env_const_gate inMap gateOv prev line _ c₁).mp hl
          have hr' := (b2SimplifyProgramOv_env_const_gate inMap gateOv prev line _ c₂).mp hr
          obtain ⟨c, helim, hconst⟩ := b2SimplifyProgramOv_const_of_both_const inMap
            (fun v => gateOv v.castSucc) prev u' c₁ c₂ hl' hr'
          refine ⟨c, ?_, (b2SimplifyProgramOv_env_const_gate inMap gateOv prev line (.gate u') c).mpr hconst⟩
          rw [b2SimplifyProgramOv]
          cases gateOv (Fin.last g) with
          | some _ => exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨u', helim, rfl⟩)
          | none =>
              cases b2SimplifyGate (b2SimplifyProgramOv inMap (fun v => gateOv v.castSucc) prev).env line with
              | elim _ => exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨u', helim, rfl⟩)
              | keep _ => exact Finset.mem_map.mpr ⟨u', helim, rfl⟩

/-- Symbolic wire support inside a simplified program (`∅` for constants). -/
def B2SymWire.support {n k : ℕ} (P : B2Program n k) : B2SymWire n k → Finset (Fin n)
  | .const _ => ∅
  | .wire _ w => P.wireSupport w

@[simp] theorem B2SymWire.support_castSucc {n k : ℕ} (P : B2Program n k) (line : B2Gate n k)
    (s : B2SymWire n k) :
    s.castSucc.support (P.gate line) = s.support P := by
  cases s <;> simp [B2SymWire.castSucc, B2SymWire.support]

/-- Under `inMap = idSymInMap n`, `b2SimplifyProgramOv` NEVER introduces new input wires into any
wire's support! -/
theorem b2SimplifyProgramOv_id_support_subset {n : ℕ} :
    ∀ {g : ℕ} (gateOv : Fin g → Option Bool) (P : B2Program n g) (w : B2Wire n g),
      ((b2SimplifyProgramOv (idSymInMap n) gateOv P).env w).support
        (b2SimplifyProgramOv (idSymInMap n) gateOv P).program ⊆ P.wireSupport w
  | 0, _, .empty, .input i => by simp [b2SimplifyProgramOv, idSymInMap, B2SymWire.support, B2Program.wireSupport]
  | 0, _, .empty, .gate u => Fin.elim0 u
  | g + 1, gateOv, .gate prev line, w => by
      have ih := b2SimplifyProgramOv_id_support_subset (fun v => gateOv v.castSucc) prev
      rw [b2SimplifyProgramOv]
      set prevS := b2SimplifyProgramOv (idSymInMap n) (fun v => gateOv v.castSucc) prev
      have hsymU : ∀ (f : Bool → Bool) (w' : B2Wire n prevS.size),
          (b2SymUnary f w').support prevS.program ⊆ prevS.program.wireSupport w' := by
        intro f w'; unfold b2SymUnary; split_ifs <;> simp [B2SymWire.support]
      cases hOv : gateOv (Fin.last g) with
      | some b =>
          cases w with
          | input i => exact ih (.input i)
          | gate u =>
              cases u using Fin.lastCases with
              | last => simp [B2SymWire.support]
              | cast u' => simpa using ih (.gate u')
      | none =>
          cases hsg : b2SimplifyGate prevS.env line with
          | elim val =>
              cases w with
              | input i => exact ih (.input i)
              | gate u =>
                  cases u using Fin.lastCases with
                  | last =>
                      simp only [b2WireLastCases_gate_last, B2Program.wireSupport,
                        B2Program.gateSupport_gate_last]
                      have hsub_val : val.support prevS.program ⊆
                          (prevS.env line.left).support prevS.program ∪
                          (prevS.env line.right).support prevS.program := by
                        unfold b2SimplifyGate at hsg
                        cases h1 : prevS.env line.left with
                        | const c₁ =>
                            cases h2 : prevS.env line.right with
                            | const c₂ =>
                                simp only [h1, h2, B2SimplifyGateResult.elim.injEq] at hsg
                                subst hsg; simp [B2SymWire.support]
                            | wire neg₂ w₂ =>
                                simp only [h1, h2, B2SimplifyGateResult.elim.injEq] at hsg
                                subst hsg
                                exact (hsymU _ w₂).trans (by simp [B2SymWire.support])
                        | wire neg₁ w₁ =>
                            cases h2 : prevS.env line.right with
                            | const c₂ =>
                                simp only [h1, h2, B2SimplifyGateResult.elim.injEq] at hsg
                                subst hsg
                                exact (hsymU _ w₁).trans (by simp [B2SymWire.support])
                            | wire neg₂ w₂ =>
                                simp only [h1, h2] at hsg
                                split_ifs at hsg with hweq hdep2 hdep1
                                · injection hsg with hv; subst hv
                                  exact (hsymU _ w₁).trans (by simp [B2SymWire.support])
                                · injection hsg with hv; subst hv
                                  exact (hsymU _ w₁).trans (by simp [B2SymWire.support])
                                · injection hsg with hv; subst hv
                                  exact (hsymU _ w₂).trans (by simp [B2SymWire.support])
                      exact hsub_val.trans (Finset.union_subset_union (ih line.left) (ih line.right))
                  | cast u' => simpa using ih (.gate u')
          | keep line' =>
              have hspec := b2SimplifyGate_keep_spec prevS.env line line' hsg
              cases w with
              | input i =>
                  simp only [b2WireLastCases_input, B2SymWire.support_castSucc]
                  exact ih (.input i)
              | gate u =>
                  cases u using Fin.lastCases with
                  | last =>
                      rcases hspec.2.2.2.2 with ⟨neg₁, neg₂, hl, hr, _⟩
                      simp only [b2WireLastCases_gate_last, B2SymWire.support, B2Program.wireSupport,
                        B2Program.gateSupport_gate_last]
                      have h1 := ih line.left; rw [hl] at h1
                      have h2 := ih line.right; rw [hr] at h2
                      exact Finset.union_subset_union h1 h2
                  | cast u' =>
                      simp only [b2WireLastCases_gate_castSucc, B2SymWire.support_castSucc]
                      simpa using ih (.gate u')

/-- Helper: in the `none / elim` branch, if `env (.gate (Fin.last g)) = .const c`, then `val = .const c`. -/
theorem b2SimplifyProgramOv_env_last_elim_const {n n' g : ℕ}
    (inMap : Fin n → B2SymWire n' 0) (gateOv : Fin (g + 1) → Option Bool)
    (prev : B2Program n g) (line : B2Gate n g)
    (hOv : gateOv (Fin.last g) = none)
    {val : B2SymWire n' (b2SimplifyProgramOv inMap (fun u => gateOv u.castSucc) prev).size}
    (hsg : b2SimplifyGate (b2SimplifyProgramOv inMap (fun u => gateOv u.castSucc) prev).env line =
      .elim val) (c : Bool)
    (hc : (b2SimplifyProgramOv inMap gateOv (prev.gate line)).env (.gate (Fin.last g)) = .const c) :
    val = .const c := by
  rw [b2SimplifyProgramOv] at hc
  generalize h1 : gateOv (Fin.last g) = o at hc
  rw [hOv] at h1; subst h1
  dsimp only at hc
  generalize h2 : b2SimplifyGate (b2SimplifyProgramOv inMap (fun u => gateOv u.castSucc) prev).env line = r at hc
  rw [hsg] at h2; subst h2
  simpa using hc

/-- Helper: in the `none / keep` branch, `env (.gate (Fin.last g))` is NEVER `.const c`. -/
theorem b2SimplifyProgramOv_env_last_keep_ne_const {n n' g : ℕ}
    (inMap : Fin n → B2SymWire n' 0) (gateOv : Fin (g + 1) → Option Bool)
    (prev : B2Program n g) (line : B2Gate n g)
    (hOv : gateOv (Fin.last g) = none)
    {line' : B2Gate n' (b2SimplifyProgramOv inMap (fun u => gateOv u.castSucc) prev).size}
    (hsg : b2SimplifyGate (b2SimplifyProgramOv inMap (fun u => gateOv u.castSucc) prev).env line =
      .keep line') (c : Bool) :
    (b2SimplifyProgramOv inMap gateOv (prev.gate line)).env (.gate (Fin.last g)) ≠ .const c := by
  intro hc
  rw [b2SimplifyProgramOv] at hc
  generalize h1 : gateOv (Fin.last g) = o at hc
  rw [hOv] at h1; subst h1
  dsimp only at hc
  generalize h2 : b2SimplifyGate (b2SimplifyProgramOv inMap (fun u => gateOv u.castSucc) prev).env line = r at hc
  rw [hsg] at h2; subst h2
  simp at hc

/-- If `inMap` maps `i₀` to `.const b` and every other `i ≠ i₀` to `.wire false (.input i)`,
AND `x_{j₀}` is ONLY read by gates in `P` that are eliminated into `.const`, then `j₀` does not
appear in ANY surviving gate or wire's support (for any wire `w ≠ .input j₀`). -/
theorem b2SimplifyProgramOv_not_mem_support_of_sole_const {n : ℕ}
    (inMap : Fin n → B2SymWire n 0) (j₀ : Fin n)
    (hin : ∀ i : Fin n, i ≠ j₀ → j₀ ∉ (inMap i).support .empty) :
    ∀ {g : ℕ} (gateOv : Fin g → Option Bool) (P : B2Program n g),
      (∀ u : Fin g, ((P.lines u).left = .input j₀ ∨ (P.lines u).right = .input j₀) →
        ∃ c : Bool, (b2SimplifyProgramOv inMap gateOv P).env (.gate u) = .const c) →
      ∀ w : B2Wire n g, w ≠ .input j₀ →
        j₀ ∉ ((b2SimplifyProgramOv inMap gateOv P).env w).support
          (b2SimplifyProgramOv inMap gateOv P).program
  | 0, _, .empty, _, w, hne => by
      cases w with
      | input i =>
          have hij : i ≠ j₀ := fun h => hne (congrArg B2Wire.input h)
          exact hin i hij
      | gate u => exact Fin.elim0 u
  | g + 1, gateOv, .gate prev line, hsole, w, hne => by
      have hsole_prev : ∀ u : Fin g,
          ((prev.lines u).left = .input j₀ ∨ (prev.lines u).right = .input j₀) →
          ∃ c : Bool, (b2SimplifyProgramOv inMap (fun v => gateOv v.castSucc) prev).env (.gate u) = .const c := by
        intro u hu
        have hu' : ((prev.gate line).lines u.castSucc).left = .input j₀ ∨
            ((prev.gate line).lines u.castSucc).right = .input j₀ := by
          simp only [B2Program.lines_gate_castSucc, B2Gate.mapWires]
          rcases hu with hl | hr
          · left; rw [hl]; rfl
          · right; rw [hr]; rfl
        obtain ⟨c, hc⟩ := hsole u.castSucc hu'
        exact ⟨c, (b2SimplifyProgramOv_env_const_gate inMap gateOv prev line (.gate u) c).mp hc⟩
      have ih := b2SimplifyProgramOv_not_mem_support_of_sole_const inMap j₀ hin
        (fun v => gateOv v.castSucc) prev hsole_prev
      rw [b2SimplifyProgramOv]
      set prevS := b2SimplifyProgramOv inMap (fun v => gateOv v.castSucc) prev
      have hsymU : ∀ (f : Bool → Bool) (w' : B2Wire n prevS.size),
          j₀ ∉ prevS.program.wireSupport w' → j₀ ∉ (b2SymUnary f w').support prevS.program := by
        intro f w' hnot; unfold b2SymUnary; split_ifs <;> simp [B2SymWire.support, hnot]
      cases hOv : gateOv (Fin.last g) with
      | some b =>
          dsimp only
          cases w with
          | input i => exact ih (.input i) (fun h => hne (by cases h; rfl))
          | gate u =>
              cases u using Fin.lastCases with
              | last => simp [B2SymWire.support]
              | cast u' =>
                  simp only [b2WireLastCases_gate_castSucc]
                  exact ih (.gate u') (by intro h; cases h)
      | none =>
          dsimp only
          cases hsg : b2SimplifyGate prevS.env line with
          | elim val =>
              dsimp only
              cases w with
              | input i => exact ih (.input i) (fun h => hne (by cases h; rfl))
              | gate u =>
                  cases u using Fin.lastCases with
                  | last =>
                      by_cases hlinj : line.left = .input j₀ ∨ line.right = .input j₀
                      · have hu' : ((prev.gate line).lines (Fin.last g)).left = .input j₀ ∨
                            ((prev.gate line).lines (Fin.last g)).right = .input j₀ := by
                          simp only [B2Program.lines_gate_last, B2Gate.mapWires]
                          rcases hlinj with hl | hr
                          · left; rw [hl]; rfl
                          · right; rw [hr]; rfl
                        obtain ⟨c, hc⟩ := hsole (Fin.last g) hu'
                        have hval : val = .const c :=
                          b2SimplifyProgramOv_env_last_elim_const inMap gateOv prev line hOv hsg c hc
                        simp only [b2WireLastCases_gate_last, hval, B2SymWire.support,
                          Finset.notMem_empty, not_false_eq_true]
                      · push Not at hlinj
                        have hnl := ih line.left hlinj.1
                        have hnr := ih line.right hlinj.2
                        simp only [b2WireLastCases_gate_last]
                        unfold b2SimplifyGate at hsg
                        cases h1 : prevS.env line.left with
                        | const c₁ =>
                            cases h2 : prevS.env line.right with
                            | const c₂ =>
                                simp only [h1, h2, B2SimplifyGateResult.elim.injEq] at hsg
                                subst hsg; simp [B2SymWire.support]
                            | wire neg₂ w₂ =>
                                simp only [h1, h2, B2SimplifyGateResult.elim.injEq] at hsg
                                subst hsg; rw [h2] at hnr
                                exact hsymU _ w₂ hnr
                        | wire neg₁ w₁ =>
                            cases h2 : prevS.env line.right with
                            | const c₂ =>
                                simp only [h1, h2, B2SimplifyGateResult.elim.injEq] at hsg
                                subst hsg; rw [h1] at hnl
                                exact hsymU _ w₁ hnl
                            | wire neg₂ w₂ =>
                                simp only [h1, h2] at hsg
                                rw [h1] at hnl; rw [h2] at hnr
                                split_ifs at hsg with hweq hdep2 hdep1
                                · injection hsg with hv; subst hv; exact hsymU _ w₁ hnl
                                · injection hsg with hv; subst hv; exact hsymU _ w₁ hnl
                                · injection hsg with hv; subst hv; exact hsymU _ w₂ hnr
                  | cast u' =>
                      simp only [b2WireLastCases_gate_castSucc]
                      exact ih (.gate u') (by intro h; cases h)
          | keep line' =>
              dsimp only
              have hspec := b2SimplifyGate_keep_spec prevS.env line line' hsg
              cases w with
              | input i =>
                  simp only [b2WireLastCases_input, B2SymWire.support_castSucc]
                  exact ih (.input i) (fun h => hne (by cases h; rfl))
              | gate u =>
                  cases u using Fin.lastCases with
                  | last =>
                      have hlinj : line.left ≠ .input j₀ ∧ line.right ≠ .input j₀ := by
                        constructor <;> intro heq
                        · have hu' : ((prev.gate line).lines (Fin.last g)).left = .input j₀ ∨
                              ((prev.gate line).lines (Fin.last g)).right = .input j₀ := by
                            left; simp [B2Program.lines_gate_last, B2Gate.mapWires, heq]; rfl
                          obtain ⟨c, hc⟩ := hsole (Fin.last g) hu'
                          exact b2SimplifyProgramOv_env_last_keep_ne_const inMap gateOv prev line hOv hsg c hc
                        · have hu' : ((prev.gate line).lines (Fin.last g)).left = .input j₀ ∨
                              ((prev.gate line).lines (Fin.last g)).right = .input j₀ := by
                            right; simp [B2Program.lines_gate_last, B2Gate.mapWires, heq]; rfl
                          obtain ⟨c, hc⟩ := hsole (Fin.last g) hu'
                          exact b2SimplifyProgramOv_env_last_keep_ne_const inMap gateOv prev line hOv hsg c hc
                      rcases hspec.2.2.2.2 with ⟨neg₁, neg₂, hl, hr, _⟩
                      have hnl := ih line.left hlinj.1; rw [hl] at hnl
                      have hnr := ih line.right hlinj.2; rw [hr] at hnr
                      simp only [b2WireLastCases_gate_last, B2SymWire.support, B2Program.wireSupport,
                        B2Program.gateSupport_gate_last, Finset.mem_union, not_or]
                      exact ⟨hnl, hnr⟩
                  | cast u' =>
                      simp only [b2WireLastCases_gate_castSucc, B2SymWire.support_castSucc]
                      exact ih (.gate u') (by intro h; cases h)

/-! ### 1.5 Minimal-Circuit Surgery Primitives on `B2Program` -/

/-- Delete a dead gate `u` (never read by any gate in `P`) while preserving the evaluation of every
other wire, total size (`-1`), and linear/nonlinear counts (`≤`). -/
theorem b2_exists_deleteDeadGate {n : ℕ} :
    ∀ {g : ℕ} (P : B2Program n g) (u : Fin g) (_hn : 0 < n)
      (_ : ∀ v : Fin g, (P.lines v).left ≠ .gate u ∧ (P.lines v).right ≠ .gate u),
      ∃ (k : ℕ) (_ : k + 1 = g) (Q : B2Program n k) (ρ : B2Wire n g → B2Wire n k),
        (∀ x w, w ≠ .gate u → Q.trace x (ρ w) = P.trace x w) ∧
        (∀ w, w ≠ .gate u → Q.wireSupport (ρ w) ⊆ P.wireSupport w) ∧
        Q.linearGateCount + (if isLinearB2Op (P.lines u).op = true then 1 else 0) =
          P.linearGateCount ∧
        Q.nonlinearGateCount + (if isAndTypeB2Op (P.lines u).op = true then 1 else 0) =
          P.nonlinearGateCount
  | 0, .empty, u, _, _ => Fin.elim0 u
  | g + 1, .gate prev line, u, hn, hdead => by
      cases u using Fin.lastCases with
      | last =>
          refine ⟨g, rfl, prev, b2WireLastCases (.input ⟨0, hn⟩) id, ?_, ?_, ?_, ?_⟩
          · intro x w hw
            cases w with
            | input i => rfl
            | gate v =>
                cases v using Fin.lastCases with
                | last => exact absurd rfl hw
                | cast v' => simp
          · intro w hw
            cases w with
            | input i => simp [B2Program.wireSupport]
            | gate v =>
                cases v using Fin.lastCases with
                | last => exact absurd rfl hw
                | cast v' => simp [B2Program.wireSupport]
          · rw [prev.linearGateCount_gate line, B2Program.lines_gate_last, B2Gate.mapWires]
          · rw [prev.nonlinearGateCount_gate line, B2Program.lines_gate_last, B2Gate.mapWires]
      | cast u' =>
          have hdead_line : line.left ≠ .gate u' ∧ line.right ≠ .gate u' := by
            have h1 := hdead (Fin.last g)
            simp only [B2Program.lines_gate_last, B2Gate.mapWires] at h1
            exact ⟨fun h => h1.1 (by rw [h]; rfl), fun h => h1.2 (by rw [h]; rfl)⟩
          have hdead_prev : ∀ v : Fin g, (prev.lines v).left ≠ .gate u' ∧
              (prev.lines v).right ≠ .gate u' := by
            intro v
            have h1 := hdead v.castSucc
            simp only [B2Program.lines_gate_castSucc, B2Gate.mapWires] at h1
            exact ⟨fun h => h1.1 (by rw [h]; rfl), fun h => h1.2 (by rw [h]; rfl)⟩
          obtain ⟨k, hk, Q, ρ, hρ, hsupp, hlin, hnl⟩ := b2_exists_deleteDeadGate prev u' hn hdead_prev
          refine ⟨k + 1, by omega, Q.gate (line.mapWires ρ),
            b2WireLastCases (.gate (Fin.last k)) (fun w => (ρ w).castSucc), ?_, ?_, ?_, ?_⟩
          · intro x w hw
            cases w with
            | input i =>
                simp only [b2WireLastCases_input, B2Program.trace_gate_castSucc]
                exact hρ x (.input i) (by intro h; cases h)
            | gate v =>
                cases v using Fin.lastCases with
                | last =>
                    simp only [b2WireLastCases_gate_last, B2Program.trace_gate,
                      B2Program.eval_gate_last, B2Gate.mapWires]
                    rw [hρ x line.left hdead_line.1, hρ x line.right hdead_line.2]
                | cast v' =>
                    have hvne : B2Wire.gate (n := n) v' ≠ .gate u' := fun h => hw (by cases h; rfl)
                    simp only [b2WireLastCases_gate_castSucc, B2Program.trace_gate_castSucc]
                    simpa using hρ x (.gate v') hvne
          · intro w hw
            cases w with
            | input i =>
                simp only [b2WireLastCases_input, B2Program.wireSupport_gate_castSucc]
                exact hsupp (.input i) (by intro h; cases h)
            | gate v =>
                cases v using Fin.lastCases with
                | last =>
                    simp only [b2WireLastCases_gate_last, B2Program.wireSupport,
                      B2Program.gateSupport_gate_last, B2Gate.mapWires]
                    exact Finset.union_subset_union (hsupp line.left hdead_line.1)
                      (hsupp line.right hdead_line.2)
                | cast v' =>
                    have hvne : B2Wire.gate (n := n) v' ≠ .gate u' := fun h => hw (by cases h; rfl)
                    simp only [b2WireLastCases_gate_castSucc, B2Program.wireSupport_gate_castSucc,
                      B2Program.wireSupport_gate_gate_castSucc]
                    exact hsupp (.gate v') hvne
          · rw [Q.linearGateCount_gate, prev.linearGateCount_gate, B2Program.lines_gate_castSucc,
              B2Gate.mapWires_op, B2Gate.mapWires_op, Nat.add_right_comm, hlin]
          · rw [Q.nonlinearGateCount_gate, prev.nonlinearGateCount_gate, B2Program.lines_gate_castSucc,
              B2Gate.mapWires_op, B2Gate.mapWires_op, Nat.add_right_comm, hnl]

/-- Replace gate `u` in-place with an alternative gate `op', l', r'` using strictly earlier wires,
preserving all other lines and (if semantically equivalent on `Dom`) preserving evaluation on `Dom`. -/
theorem b2_exists_replaceGate_on {n : ℕ} (Dom : (Fin n → Bool) → Prop) :
    ∀ {g : ℕ} (P : B2Program n g) (u : Fin g)
      (op' : B2Op) (l' r' : B2Wire n g)
      (_ : b2WireLt l' u) (_ : b2WireLt r' u)
      (_ : ∀ x, Dom x → op' (P.trace x l') (P.trace x r') = P.eval x u),
      ∃ Q : B2Program n g,
        (∀ x, Dom x → Q.eval x = P.eval x) ∧
        Q.lines u = ⟨op', l', r'⟩ ∧
        (∀ v : Fin g, v ≠ u → Q.lines v = P.lines v) ∧
        Q.linearGateCount + (if isLinearB2Op (P.lines u).op = true then 1 else 0) =
          P.linearGateCount + (if isLinearB2Op op' = true then 1 else 0) ∧
        Q.nonlinearGateCount + (if isAndTypeB2Op (P.lines u).op = true then 1 else 0) =
          P.nonlinearGateCount + (if isAndTypeB2Op op' = true then 1 else 0)
  | 0, .empty, u, _, _, _, _, _, _ => Fin.elim0 u
  | g + 1, .gate prev line, u, op', l', r', hl_lt, hr_lt, heq => by
      cases u using Fin.lastCases with
      | last =>
          have hcast : ∀ w : B2Wire n (g + 1), b2WireLt w (Fin.last g) →
              ∃ w₀ : B2Wire n g, w = w₀.castSucc := by
            intro w hw
            cases w with
            | input i => exact ⟨.input i, rfl⟩
            | gate v => exact ⟨.gate ⟨v.val, hw⟩, rfl⟩
          obtain ⟨l₀, rfl⟩ := hcast l' hl_lt
          obtain ⟨r₀, rfl⟩ := hcast r' hr_lt
          refine ⟨prev.gate ⟨op', l₀, r₀⟩, ?_, ?_, ?_, ?_, ?_⟩
          · intro x hx
            funext v
            cases v using Fin.lastCases with
            | last =>
                have h1 := heq x hx
                simp only [B2Program.trace_gate_castSucc, B2Program.eval_gate_last] at h1 ⊢
                exact h1
            | cast v' => simp
          · simp [B2Gate.mapWires]
          · intro v hv
            cases v using Fin.lastCases with
            | last => exact absurd rfl hv
            | cast v' => simp
          · rw [prev.linearGateCount_gate, prev.linearGateCount_gate, B2Program.lines_gate_last,
              B2Gate.mapWires_op]
            exact Nat.add_right_comm _ _ _
          · rw [prev.nonlinearGateCount_gate, prev.nonlinearGateCount_gate, B2Program.lines_gate_last,
              B2Gate.mapWires_op]
            exact Nat.add_right_comm _ _ _
      | cast u' =>
          have hcast : ∀ w : B2Wire n (g + 1), b2WireLt w u'.castSucc →
              ∃ w₀ : B2Wire n g, w = w₀.castSucc ∧ b2WireLt w₀ u' := by
            intro w hw
            cases w with
            | input i => exact ⟨.input i, rfl, trivial⟩
            | gate v =>
                have hvlt : v.val < u'.val := hw
                exact ⟨.gate ⟨v.val, lt_trans hvlt u'.isLt⟩, rfl, hvlt⟩
          obtain ⟨l₀, rfl, hl₀⟩ := hcast l' hl_lt
          obtain ⟨r₀, rfl, hr₀⟩ := hcast r' hr_lt
          have heq₀ : ∀ x, Dom x → op' (prev.trace x l₀) (prev.trace x r₀) = prev.eval x u' := by
            intro x hx
            simpa only [B2Program.trace_gate_castSucc, B2Program.eval_gate_castSucc] using heq x hx
          obtain ⟨Q₀, hQ₀_ev, hQ₀_u, hQ₀_ne, hQ₀_lin, hQ₀_nl⟩ :=
            b2_exists_replaceGate_on Dom prev u' op' l₀ r₀ hl₀ hr₀ heq₀
          refine ⟨Q₀.gate line, ?_, ?_, ?_, ?_, ?_⟩
          · intro x hx
            funext v
            cases v using Fin.lastCases with
            | last =>
                simp only [B2Program.eval_gate_last]
                have htr : ∀ w : B2Wire n g, Q₀.trace x w = prev.trace x w := by
                  intro w; cases w with
                  | input _ => rfl
                  | gate a => exact congrFun (hQ₀_ev x hx) a
                rw [htr line.left, htr line.right]
            | cast v' =>
                simp only [B2Program.eval_gate_castSucc]
                exact congrFun (hQ₀_ev x hx) v'
          · rw [B2Program.lines_gate_castSucc, hQ₀_u]; rfl
          · intro v hv
            cases v using Fin.lastCases with
            | last => simp
            | cast v' =>
                have hne' : v' ≠ u' := fun h => hv (congrArg Fin.castSucc h)
                rw [B2Program.lines_gate_castSucc, B2Program.lines_gate_castSucc, hQ₀_ne v' hne']
          · rw [Q₀.linearGateCount_gate, prev.linearGateCount_gate, B2Program.lines_gate_castSucc,
              B2Gate.mapWires_op, Nat.add_right_comm, hQ₀_lin, Nat.add_right_comm]
          · rw [Q₀.nonlinearGateCount_gate, prev.nonlinearGateCount_gate, B2Program.lines_gate_castSucc,
              B2Gate.mapWires_op, Nat.add_right_comm, hQ₀_nl, Nat.add_right_comm]

/-- Delete a gate `u` that computes `xor neg (P.trace x w_rep)` on `Dom` for a strictly earlier wire
`w_rep < u`, absorbing the polarity `neg` into every successor gate at zero extra gate cost! -/
theorem b2_exists_deleteGate_of_equiv_on {n : ℕ} (Dom : (Fin n → Bool) → Prop) :
    ∀ {g : ℕ} (P : B2Program n g) (u : Fin g) (neg : Bool) (w_rep : B2Wire n g)
      (_ : b2WireLt w_rep u)
      (_ : ∀ x, Dom x → xor neg (P.trace x w_rep) = P.eval x u),
      ∃ (k : ℕ) (_ : k + 1 = g) (Q : B2Program n k) (ρ : B2Wire n g → Bool × B2Wire n k),
        (∀ x w, Dom x → xor (ρ w).1 (Q.trace x (ρ w).2) = P.trace x w) ∧
        Q.linearGateCount + (if isLinearB2Op (P.lines u).op = true then 1 else 0) =
          P.linearGateCount ∧
        Q.nonlinearGateCount + (if isAndTypeB2Op (P.lines u).op = true then 1 else 0) =
          P.nonlinearGateCount
  | 0, .empty, u, _, _, _, _ => Fin.elim0 u
  | g + 1, .gate prev line, u, neg, w_rep, hlt, heq => by
      cases u using Fin.lastCases with
      | last =>
          have hcast : ∃ w₀ : B2Wire n g, w_rep = w₀.castSucc := by
            cases w_rep with
            | input i => exact ⟨.input i, rfl⟩
            | gate v => exact ⟨.gate ⟨v.val, hlt⟩, rfl⟩
          obtain ⟨w₀, rfl⟩ := hcast
          refine ⟨g, rfl, prev, b2WireLastCases (neg, w₀) (fun w => (false, w)), ?_, ?_, ?_⟩
          · intro x w hx
            cases w with
            | input i => simp
            | gate v =>
                cases v using Fin.lastCases with
                | last =>
                    have h1 := heq x hx
                    simpa only [b2WireLastCases_gate_last, B2Program.trace_gate_castSucc,
                      B2Program.trace_gate] using h1
                | cast v' => simp
          · rw [prev.linearGateCount_gate, B2Program.lines_gate_last, B2Gate.mapWires]
          · rw [prev.nonlinearGateCount_gate, B2Program.lines_gate_last, B2Gate.mapWires]
      | cast u' =>
          have hcast : ∃ w₀ : B2Wire n g, w_rep = w₀.castSucc ∧ b2WireLt w₀ u' := by
            cases w_rep with
            | input i => exact ⟨.input i, rfl, trivial⟩
            | gate v =>
                have hvlt : v.val < u'.val := hlt
                exact ⟨.gate ⟨v.val, lt_trans hvlt u'.isLt⟩, rfl, hvlt⟩
          obtain ⟨w₀, rfl, hlt₀⟩ := hcast
          have heq₀ : ∀ x, Dom x → xor neg (prev.trace x w₀) = prev.eval x u' := by
            intro x hx
            simpa only [B2Program.trace_gate_castSucc, B2Program.eval_gate_castSucc] using heq x hx
          obtain ⟨k, hk, Q, ρ, hρ, hlin, hnl⟩ :=
            b2_exists_deleteGate_of_equiv_on Dom prev u' neg w₀ hlt₀ heq₀
          let line' : B2Gate n k :=
            ⟨line.op.flipInputs (ρ line.left).1 (ρ line.right).1, (ρ line.left).2, (ρ line.right).2⟩
          refine ⟨k + 1, by omega, Q.gate line',
            b2WireLastCases (false, .gate (Fin.last k)) (fun w => ((ρ w).1, (ρ w).2.castSucc)),
            ?_, ?_, ?_⟩
          · intro x w hx
            cases w with
            | input i =>
                simp only [b2WireLastCases_input, B2Program.trace_gate_castSucc]
                exact hρ x (.input i) hx
            | gate v =>
                cases v using Fin.lastCases with
                | last =>
                    simp only [b2WireLastCases_gate_last, Bool.false_xor, B2Program.trace_gate,
                      B2Program.eval_gate_last, line', B2Op.flipInputs]
                    rw [hρ x line.left hx, hρ x line.right hx]
                | cast v' =>
                    simp only [b2WireLastCases_gate_castSucc, B2Program.trace_gate_castSucc]
                    simpa using hρ x (.gate v') hx
          · rw [Q.linearGateCount_gate, prev.linearGateCount_gate, B2Program.lines_gate_castSucc,
              B2Gate.mapWires_op]
            have hl' : isLinearB2Op line'.op = isLinearB2Op line.op := isLinearB2Op_flipInputs _ _ _
            rw [hl', Nat.add_right_comm, hlin]
          · rw [Q.nonlinearGateCount_gate, prev.nonlinearGateCount_gate, B2Program.lines_gate_castSucc,
              B2Gate.mapWires_op]
            have hnl' : isAndTypeB2Op line'.op = isAndTypeB2Op line.op := isAndTypeB2Op_flipInputs _ _ _
            rw [hnl', Nat.add_right_comm, hnl]

/-! ### 1.6 Bi-Directional `Cslib` `BoolCircuit` Embedding (`boolCircuit_to_b2Circuit` & `b2Circuit_to_boolCircuit`) -/

/-- Compile a `Cslib` `Program Boolean.signature n g` into a `B2Program n k` while absorbing all
unary `.not` and `.const` gates into `B2SymWire`s at zero binary-gate cost! -/
structure BoolToB2Acc (n g : ℕ) : Type where
  size : ℕ
  program : B2Program n size
  env : Wire n g → B2SymWire n size

def boolProgramToB2Acc {n : ℕ} :
    ∀ {g : ℕ}, Program Boolean.signature n g → BoolToB2Acc n g
  | 0, .empty =>
      { size := 0
        program := .empty
        env := fun w => match w with | .input i => .wire false (.input i) | .gate u => Fin.elim0 u }
  | _ + 1, .gate prev line =>
      let acc := boolProgramToB2Acc prev
      match line with
      | ⟨.const b, _⟩ =>
          { size := acc.size
            program := acc.program
            env := Wire.lastCases (.const b) acc.env }
      | ⟨.not, wires⟩ =>
          let s := acc.env (wires 0)
          let s' : B2SymWire n acc.size := match s with
            | .const b => .const (!b)
            | .wire neg w => .wire (!neg) w
          { size := acc.size
            program := acc.program
            env := Wire.lastCases s' acc.env }
      | ⟨.and, wires⟩ =>
          match acc.env (wires 0), acc.env (wires 1) with
          | .const c₁, .const c₂ =>
              { size := acc.size, program := acc.program,
                env := Wire.lastCases (.const (c₁ && c₂)) acc.env }
          | .const c₁, .wire neg₂ w₂ =>
              { size := acc.size, program := acc.program,
                env := Wire.lastCases (b2SymUnary (fun b => c₁ && xor neg₂ b) w₂) acc.env }
          | .wire neg₁ w₁, .const c₂ =>
              { size := acc.size, program := acc.program,
                env := Wire.lastCases (b2SymUnary (fun a => xor neg₁ a && c₂) w₁) acc.env }
          | .wire neg₁ w₁, .wire neg₂ w₂ =>
              let g' : B2Gate n acc.size := ⟨B2Op.flipInputs (fun a b => a && b) neg₁ neg₂, w₁, w₂⟩
              { size := acc.size + 1
                program := acc.program.gate g'
                env := Wire.lastCases (.wire false (.gate (Fin.last acc.size)))
                  (fun w => (acc.env w).castSucc) }
      | ⟨.or, wires⟩ =>
          match acc.env (wires 0), acc.env (wires 1) with
          | .const c₁, .const c₂ =>
              { size := acc.size, program := acc.program,
                env := Wire.lastCases (.const (c₁ || c₂)) acc.env }
          | .const c₁, .wire neg₂ w₂ =>
              { size := acc.size, program := acc.program,
                env := Wire.lastCases (b2SymUnary (fun b => c₁ || xor neg₂ b) w₂) acc.env }
          | .wire neg₁ w₁, .const c₂ =>
              { size := acc.size, program := acc.program,
                env := Wire.lastCases (b2SymUnary (fun a => xor neg₁ a || c₂) w₁) acc.env }
          | .wire neg₁ w₁, .wire neg₂ w₂ =>
              let g' : B2Gate n acc.size := ⟨B2Op.flipInputs (fun a b => a || b) neg₁ neg₂, w₁, w₂⟩
              { size := acc.size + 1
                program := acc.program.gate g'
                env := Wire.lastCases (.wire false (.gate (Fin.last acc.size)))
                  (fun w => (acc.env w).castSucc) }

theorem boolProgramToB2Acc_size_le {n : ℕ} :
    ∀ {g : ℕ} (P : Program Boolean.signature n g),
      (boolProgramToB2Acc P).size ≤ programBinaryGateCount P
  | 0, .empty => by simp [boolProgramToB2Acc, programBinaryGateCount_empty]
  | _, .gate prev ⟨op, wires⟩ => by
      have ih := boolProgramToB2Acc_size_le prev
      rw [programBinaryGateCount_gate]
      cases op with
      | const _ => simpa [boolProgramToB2Acc, isBinaryOp] using ih
      | not => simpa [boolProgramToB2Acc, isBinaryOp] using ih
      | and =>
          simp only [boolProgramToB2Acc, isBinaryOp, ↓reduceIte]
          cases (boolProgramToB2Acc prev).env (wires 0) <;>
            cases (boolProgramToB2Acc prev).env (wires 1) <;> dsimp only <;> omega
      | or =>
          simp only [boolProgramToB2Acc, isBinaryOp, ↓reduceIte]
          cases (boolProgramToB2Acc prev).env (wires 0) <;>
            cases (boolProgramToB2Acc prev).env (wires 1) <;> dsimp only <;> omega

theorem boolProgramToB2Acc_sound {n : ℕ} :
    ∀ {g : ℕ} (P : Program Boolean.signature n g) (x : Fin n → Bool) (w : Wire n g),
      ((boolProgramToB2Acc P).env w).eval (boolProgramToB2Acc P).program x =
        P.trace Boolean.interpretation x w
  | 0, .empty, x, w => by
      cases w with
      | input i => simp [boolProgramToB2Acc, B2SymWire.eval]
      | gate u => exact Fin.elim0 u
  | g + 1, .gate prev ⟨op, wires⟩, x, w => by
      have ih := boolProgramToB2Acc_sound prev x
      have hwc : ∀ {k : ℕ} (a : B2SymWire n k) (f : Wire n g → B2SymWire n k) (w' : Wire n g),
          Wire.lastCases (motive := fun _ => B2SymWire n k) a f w'.castSucc = f w' := fun a f w' => by
        cases w' <;> simp [Wire.lastCases]
      have hwl : ∀ {k : ℕ} (a : B2SymWire n k) (f : Wire n g → B2SymWire n k),
          Wire.lastCases (motive := fun _ => B2SymWire n k) a f (.gate (Fin.last g)) = a := fun _ _ => by
        simp [Wire.lastCases]
      cases op with
      | const b =>
          rw [boolProgramToB2Acc]
          dsimp only
          refine Wire.lastCases ?_ (fun w' => ?_) w
          · rw [hwl]; simp [B2SymWire.eval, Program.trace_gateWire, Line.eval, Boolean.interpretation]
          · rw [hwc, Program.trace_gate_castSucc]; exact ih w'
      | not =>
          rw [boolProgramToB2Acc]
          dsimp only
          refine Wire.lastCases ?_ (fun w' => ?_) w
          · rw [hwl]
            have h0 := ih (wires 0)
            have htr : (prev.gate ⟨.not, wires⟩).trace Boolean.interpretation x (.gate (Fin.last g)) =
                !(prev.trace Boolean.interpretation x (wires 0)) := by
              simp [Line.eval, Boolean.interpretation, Program.trace]
            rw [htr, ← h0]
            cases (boolProgramToB2Acc prev).env (wires 0) with
            | const b => rfl
            | wire neg u =>
                simp only [B2SymWire.eval]
                cases neg <;> cases (boolProgramToB2Acc prev).program.trace x u <;> rfl
          · rw [hwc, Program.trace_gate_castSucc]; exact ih w'
      | and =>
          rw [boolProgramToB2Acc]
          have htr : (prev.gate ⟨.and, wires⟩).trace Boolean.interpretation x (.gate (Fin.last g)) =
              (prev.trace Boolean.interpretation x (wires 0) &&
               prev.trace Boolean.interpretation x (wires 1)) := by
            simp [Line.eval, Boolean.interpretation, Program.trace]
          cases h0 : (boolProgramToB2Acc prev).env (wires 0) with
          | const c₁ =>
              cases h1 : (boolProgramToB2Acc prev).env (wires 1) with
              | const c₂ =>
                  dsimp only
                  refine Wire.lastCases ?_ (fun w' => ?_) w
                  · rw [hwl, htr]
                    have e0 := ih (wires 0); rw [h0] at e0
                    have e1 := ih (wires 1); rw [h1] at e1
                    rw [← e0, ← e1]; rfl
                  · rw [hwc, Program.trace_gate_castSucc]; exact ih w'
              | wire neg₂ w₂ =>
                  dsimp only
                  refine Wire.lastCases ?_ (fun w' => ?_) w
                  · rw [hwl, htr, b2SymUnary_eval]
                    have e0 := ih (wires 0); rw [h0] at e0
                    have e1 := ih (wires 1); rw [h1] at e1
                    rw [← e0, ← e1]; rfl
                  · rw [hwc, Program.trace_gate_castSucc]; exact ih w'
          | wire neg₁ w₁ =>
              cases h1 : (boolProgramToB2Acc prev).env (wires 1) with
              | const c₂ =>
                  dsimp only
                  refine Wire.lastCases ?_ (fun w' => ?_) w
                  · rw [hwl, htr, b2SymUnary_eval]
                    have e0 := ih (wires 0); rw [h0] at e0
                    have e1 := ih (wires 1); rw [h1] at e1
                    rw [← e0, ← e1]; rfl
                  · rw [hwc, Program.trace_gate_castSucc]; exact ih w'
              | wire neg₂ w₂ =>
                  dsimp only
                  refine Wire.lastCases ?_ (fun w' => ?_) w
                  · rw [hwl, htr]
                    have e0 := ih (wires 0); rw [h0] at e0
                    have e1 := ih (wires 1); rw [h1] at e1
                    simp only [B2SymWire.eval, Bool.false_xor, B2Program.trace_gate,
                      B2Program.eval_gate_last, B2Op.flipInputs]
                    rw [← e0, ← e1]; rfl
                  · rw [hwc, B2SymWire.eval_castSucc, Program.trace_gate_castSucc]; exact ih w'
      | or =>
          rw [boolProgramToB2Acc]
          have htr : (prev.gate ⟨.or, wires⟩).trace Boolean.interpretation x (.gate (Fin.last g)) =
              (prev.trace Boolean.interpretation x (wires 0) ||
               prev.trace Boolean.interpretation x (wires 1)) := by
            simp [Line.eval, Boolean.interpretation, Program.trace]
          cases h0 : (boolProgramToB2Acc prev).env (wires 0) with
          | const c₁ =>
              cases h1 : (boolProgramToB2Acc prev).env (wires 1) with
              | const c₂ =>
                  dsimp only
                  refine Wire.lastCases ?_ (fun w' => ?_) w
                  · rw [hwl, htr]
                    have e0 := ih (wires 0); rw [h0] at e0
                    have e1 := ih (wires 1); rw [h1] at e1
                    rw [← e0, ← e1]; rfl
                  · rw [hwc, Program.trace_gate_castSucc]; exact ih w'
              | wire neg₂ w₂ =>
                  dsimp only
                  refine Wire.lastCases ?_ (fun w' => ?_) w
                  · rw [hwl, htr, b2SymUnary_eval]
                    have e0 := ih (wires 0); rw [h0] at e0
                    have e1 := ih (wires 1); rw [h1] at e1
                    rw [← e0, ← e1]; rfl
                  · rw [hwc, Program.trace_gate_castSucc]; exact ih w'
          | wire neg₁ w₁ =>
              cases h1 : (boolProgramToB2Acc prev).env (wires 1) with
              | const c₂ =>
                  dsimp only
                  refine Wire.lastCases ?_ (fun w' => ?_) w
                  · rw [hwl, htr, b2SymUnary_eval]
                    have e0 := ih (wires 0); rw [h0] at e0
                    have e1 := ih (wires 1); rw [h1] at e1
                    rw [← e0, ← e1]; rfl
                  · rw [hwc, Program.trace_gate_castSucc]; exact ih w'
              | wire neg₂ w₂ =>
                  dsimp only
                  refine Wire.lastCases ?_ (fun w' => ?_) w
                  · rw [hwl, htr]
                    have e0 := ih (wires 0); rw [h0] at e0
                    have e1 := ih (wires 1); rw [h1] at e1
                    simp only [B2SymWire.eval, Bool.false_xor, B2Program.trace_gate,
                      B2Program.eval_gate_last, B2Op.flipInputs]
                    rw [← e0, ← e1]; rfl
                  · rw [hwc, B2SymWire.eval_castSucc, Program.trace_gate_castSucc]; exact ih w'

/-- Lift a `B2Wire n g` into a larger gate count `g' ≥ g`. -/
def B2Wire.lift {n g g' : ℕ} (h : g ≤ g') : B2Wire n g → B2Wire n g'
  | .input i => .input i
  | .gate u => .gate ⟨u.val, Nat.lt_of_lt_of_le u.isLt h⟩

structure B2Materialized (n k m : ℕ) (P : B2Program n k)
    (outs : Fin m → B2SymWire n k) : Type where
  size : ℕ
  program : B2Program n size
  outputs : Fin m → B2Wire n size
  le_size : k ≤ size
  size_le : size ≤ k + m
  prefix_eval : ∀ (x : Fin n → Bool) (u : Fin k),
    program.eval x ⟨u.val, Nat.lt_of_lt_of_le u.isLt le_size⟩ = P.eval x u
  output_eval : ∀ (x : Fin n → Bool) (j : Fin m),
    program.trace x (outputs j) = (outs j).eval P x

theorem B2Materialized.prefix_trace {n k m : ℕ} {P : B2Program n k}
    {outs : Fin m → B2SymWire n k} (M : B2Materialized n k m P outs)
    (x : Fin n → Bool) (w : B2Wire n k) :
    M.program.trace x (w.lift M.le_size) = P.trace x w := by
  cases w with
  | input i => rfl
  | gate u => exact M.prefix_eval x u

def materializeOutputsAux {n k : ℕ} (hn : 0 < n) (P : B2Program n k) :
    ∀ (m : ℕ) (outs : Fin m → B2SymWire n k), B2Materialized n k m P outs
  | 0, outs =>
      { size := k
        program := P
        outputs := Fin.elim0
        le_size := le_rfl
        size_le := by omega
        prefix_eval := fun _ _ => rfl
        output_eval := fun _ j => Fin.elim0 j }
  | m + 1, outs =>
      let prev := materializeOutputsAux hn P m (fun j => outs j.castSucc)
      match hlast : outs (Fin.last m) with
      | .wire false w =>
          { size := prev.size
            program := prev.program
            outputs := Fin.lastCases (w.lift prev.le_size) prev.outputs
            le_size := prev.le_size
            size_le := by have := prev.size_le; omega
            prefix_eval := prev.prefix_eval
            output_eval := fun x j => by
              cases j using Fin.lastCases with
              | last =>
                  simp only [Fin.lastCases_last, hlast, B2SymWire.eval, Bool.false_xor]
                  exact prev.prefix_trace x w
              | cast j' =>
                  simpa using prev.output_eval x j' }
      | .wire true w =>
          let w' := w.lift prev.le_size
          let line : B2Gate n prev.size := ⟨fun a _ => !a, w', w'⟩
          { size := prev.size + 1
            program := prev.program.gate line
            outputs := Fin.lastCases (.gate (Fin.last prev.size)) (fun j => (prev.outputs j).castSucc)
            le_size := Nat.le_succ_of_le prev.le_size
            size_le := by have := prev.size_le; omega
            prefix_eval := fun x u => by
              have hlt : u.val < prev.size := Nat.lt_of_lt_of_le u.isLt prev.le_size
              have heq : (⟨u.val, Nat.lt_of_lt_of_le u.isLt (Nat.le_succ_of_le prev.le_size)⟩ :
                  Fin (prev.size + 1)) = (⟨u.val, hlt⟩ : Fin prev.size).castSucc := Fin.ext rfl
              rw [heq, B2Program.eval_gate_castSucc]
              exact prev.prefix_eval x u
            output_eval := fun x j => by
              cases j using Fin.lastCases with
              | last =>
                  simp only [Fin.lastCases_last, B2Program.trace_gate, B2Program.eval_gate_last,
                    line, w', hlast, B2SymWire.eval, Bool.true_xor]
                  rw [prev.prefix_trace x w]
              | cast j' =>
                  simp only [Fin.lastCases_castSucc, B2Program.trace_gate_castSucc]
                  exact prev.output_eval x j' }
      | .const b =>
          let w0 : B2Wire n prev.size := .input ⟨0, hn⟩
          let line : B2Gate n prev.size := ⟨fun _ _ => b, w0, w0⟩
          { size := prev.size + 1
            program := prev.program.gate line
            outputs := Fin.lastCases (.gate (Fin.last prev.size)) (fun j => (prev.outputs j).castSucc)
            le_size := Nat.le_succ_of_le prev.le_size
            size_le := by have := prev.size_le; omega
            prefix_eval := fun x u => by
              have hlt : u.val < prev.size := Nat.lt_of_lt_of_le u.isLt prev.le_size
              have heq : (⟨u.val, Nat.lt_of_lt_of_le u.isLt (Nat.le_succ_of_le prev.le_size)⟩ :
                  Fin (prev.size + 1)) = (⟨u.val, hlt⟩ : Fin prev.size).castSucc := Fin.ext rfl
              rw [heq, B2Program.eval_gate_castSucc]
              exact prev.prefix_eval x u
            output_eval := fun x j => by
              cases j using Fin.lastCases with
              | last =>
                  simp only [Fin.lastCases_last, B2Program.trace_gate, B2Program.eval_gate_last,
                    line, hlast, B2SymWire.eval]
              | cast j' =>
                  simp only [Fin.lastCases_castSucc, B2Program.trace_gate_castSucc]
                  exact prev.output_eval x j' }

/-- Compile any `Cslib` De Morgan `BoolCircuit n m` (`n > 0`) into a `B2Circuit n m`, absorbing all
internal `.not` and `.const` gates into `B2Op`s at zero extra cost (`size ≤ binaryGateCount C + m`). -/
def boolCircuit_to_b2Circuit {n m : ℕ} (hn : 0 < n) (C : BoolCircuit n m) : B2Circuit n m :=
  let acc := boolProgramToB2Acc C.program
  let mat := materializeOutputsAux hn acc.program m (fun j => acc.env (C.outputs j))
  ⟨mat.size, mat.program, mat.outputs⟩

theorem boolCircuit_to_b2Circuit_eval {n m : ℕ} (hn : 0 < n) (C : BoolCircuit n m)
    (x : Fin n → Bool) :
    (boolCircuit_to_b2Circuit hn C).eval x = evalBool C x := by
  funext j
  unfold boolCircuit_to_b2Circuit B2Circuit.eval evalBool Circuit.eval
  dsimp only [Function.comp_apply]
  rw [(materializeOutputsAux hn (boolProgramToB2Acc C.program).program m
    (fun j => (boolProgramToB2Acc C.program).env (C.outputs j))).output_eval x j]
  exact boolProgramToB2Acc_sound C.program x (C.outputs j)

theorem boolCircuit_to_b2Circuit_size_le {n m : ℕ} (hn : 0 < n) (C : BoolCircuit n m) :
    (boolCircuit_to_b2Circuit hn C).size ≤ binaryGateCount C + m := by
  unfold boolCircuit_to_b2Circuit binaryGateCount
  dsimp only
  have h1 := (materializeOutputsAux hn (boolProgramToB2Acc C.program).program m
    (fun j => (boolProgramToB2Acc C.program).env (C.outputs j))).size_le
  have h2 := boolProgramToB2Acc_size_le C.program
  omega

theorem boolCircuit_to_b2Circuit_size_le_total {n m : ℕ} (hn : 0 < n) (C : BoolCircuit n m) :
    (boolCircuit_to_b2Circuit hn C).size ≤ C.size + m :=
  le_trans (boolCircuit_to_b2Circuit_size_le hn C)
    (Nat.add_le_add_right (binaryGateCount_le_size C) m)

/-! #### Reverse Compilation: `B2Circuit n m` → `Cslib` `BoolCircuit n m` (`≤ 4 * size` gates) -/

structure BoolStep (n g : ℕ) (p : Program Boolean.signature n g)
    (f : (Fin n → Bool) → Bool) : Type where
  extra : ℕ
  extra_le : extra ≤ 4
  prog : Program Boolean.signature n (g + extra)
  out : Wire n (g + extra)
  ren : Wire n g → Wire n (g + extra)
  ren_eval : ∀ x w, prog.trace Boolean.interpretation x (ren w) = p.trace Boolean.interpretation x w
  out_eval : ∀ x, prog.trace Boolean.interpretation x out = f x

def mkBoolBinLine {n g : ℕ} (op : Boolean.Op) (_h : Boolean.signature.Arity op = 2)
    (w₁ w₂ : Wire n g) : Line Boolean.signature n g :=
  ⟨op, fun idx => if idx.val = 0 then w₁ else w₂⟩

def boolStep0 {n g : ℕ} (p : Program Boolean.signature n g) (w : Wire n g) :
    BoolStep n g p (fun x => p.trace Boolean.interpretation x w) where
  extra := 0
  extra_le := by omega
  prog := p
  out := w
  ren := id
  ren_eval := fun _ _ => rfl
  out_eval := fun _ => rfl

def boolStepConst {n g : ℕ} (p : Program Boolean.signature n g) (b : Bool) :
    BoolStep n g p (fun _ => b) where
  extra := 1
  extra_le := by omega
  prog := p.gate ⟨.const b, Fin.elim0⟩
  out := .gate (Fin.last g)
  ren := Wire.castSucc
  ren_eval := fun x w => by simp [Program.trace_gate_castSucc]
  out_eval := fun x => by
    simp [Program.trace_gateWire, Line.eval, Boolean.interpretation]

def boolStepNot {n g : ℕ} (p : Program Boolean.signature n g) (w : Wire n g) :
    BoolStep n g p (fun x => !(p.trace Boolean.interpretation x w)) where
  extra := 1
  extra_le := by omega
  prog := p.gate ⟨.not, fun _ => w⟩
  out := .gate (Fin.last g)
  ren := Wire.castSucc
  ren_eval := fun x u => by simp [Program.trace_gate_castSucc]
  out_eval := fun x => by
    simp [Line.eval, Boolean.interpretation, Program.trace]

def boolStepAnd {n g : ℕ} (p : Program Boolean.signature n g) (w₁ w₂ : Wire n g) :
    BoolStep n g p (fun x => p.trace Boolean.interpretation x w₁ && p.trace Boolean.interpretation x w₂) where
  extra := 1
  extra_le := by omega
  prog := p.gate (mkBoolBinLine .and rfl w₁ w₂)
  out := .gate (Fin.last g)
  ren := Wire.castSucc
  ren_eval := fun x u => by simp [Program.trace_gate_castSucc]
  out_eval := fun x => by
    simp [mkBoolBinLine, Line.eval, Boolean.interpretation, Program.trace]

def boolStepOr {n g : ℕ} (p : Program Boolean.signature n g) (w₁ w₂ : Wire n g) :
    BoolStep n g p (fun x => p.trace Boolean.interpretation x w₁ || p.trace Boolean.interpretation x w₂) where
  extra := 1
  extra_le := by omega
  prog := p.gate (mkBoolBinLine .or rfl w₁ w₂)
  out := .gate (Fin.last g)
  ren := Wire.castSucc
  ren_eval := fun x u => by simp [Program.trace_gate_castSucc]
  out_eval := fun x => by
    simp [mkBoolBinLine, Line.eval, Boolean.interpretation, Program.trace]

def boolStepNand {n g : ℕ} (p : Program Boolean.signature n g) (w₁ w₂ : Wire n g) :
    BoolStep n g p (fun x => !(p.trace Boolean.interpretation x w₁ && p.trace Boolean.interpretation x w₂)) :=
  let p1 := p.gate (mkBoolBinLine .and rfl w₁ w₂)
  let p2 := p1.gate ⟨.not, fun _ => .gate (Fin.last g)⟩
  { extra := 2
    extra_le := by omega
    prog := p2
    out := .gate (Fin.last (g + 1))
    ren := fun u => u.castSucc.castSucc
    ren_eval := fun x u => by simp [p2, p1, Program.trace_gate_castSucc]
    out_eval := fun x => by
      simp [p2, p1, mkBoolBinLine, Line.eval, Boolean.interpretation, Program.trace] }

def boolStepNor {n g : ℕ} (p : Program Boolean.signature n g) (w₁ w₂ : Wire n g) :
    BoolStep n g p (fun x => !(p.trace Boolean.interpretation x w₁ || p.trace Boolean.interpretation x w₂)) :=
  let p1 := p.gate (mkBoolBinLine .or rfl w₁ w₂)
  let p2 := p1.gate ⟨.not, fun _ => .gate (Fin.last g)⟩
  { extra := 2
    extra_le := by omega
    prog := p2
    out := .gate (Fin.last (g + 1))
    ren := fun u => u.castSucc.castSucc
    ren_eval := fun x u => by simp [p2, p1, Program.trace_gate_castSucc]
    out_eval := fun x => by
      simp [p2, p1, mkBoolBinLine, Line.eval, Boolean.interpretation, Program.trace] }

def boolStepAndNotR {n g : ℕ} (p : Program Boolean.signature n g) (w₁ w₂ : Wire n g) :
    BoolStep n g p (fun x => p.trace Boolean.interpretation x w₁ && !(p.trace Boolean.interpretation x w₂)) :=
  let p1 := p.gate ⟨.not, fun _ => w₂⟩
  let p2 := p1.gate (mkBoolBinLine .and rfl w₁.castSucc (.gate (Fin.last g)))
  { extra := 2
    extra_le := by omega
    prog := p2
    out := .gate (Fin.last (g + 1))
    ren := fun u => u.castSucc.castSucc
    ren_eval := fun x u => by simp [p2, p1, Program.trace_gate_castSucc]
    out_eval := fun x => by
      have hw₁ : p1.trace Boolean.interpretation x w₁.castSucc = p.trace Boolean.interpretation x w₁ :=
        Program.trace_gate_castSucc p _ Boolean.interpretation x w₁
      have hlast : p1.trace Boolean.interpretation x (.gate (Fin.last g)) =
          !(p.trace Boolean.interpretation x w₂) := by
        simp [p1, Line.eval, Boolean.interpretation, Program.trace]
      have h2 : p2.trace Boolean.interpretation x (.gate (Fin.last (g + 1))) =
          (p1.trace Boolean.interpretation x w₁.castSucc &&
           p1.trace Boolean.interpretation x (.gate (Fin.last g))) := by
        simp [p2, mkBoolBinLine, Line.eval, Boolean.interpretation, Program.trace]
      rw [h2, hw₁, hlast] }

def boolStepOrNotL {n g : ℕ} (p : Program Boolean.signature n g) (w₁ w₂ : Wire n g) :
    BoolStep n g p (fun x => !(p.trace Boolean.interpretation x w₁) || p.trace Boolean.interpretation x w₂) :=
  let p1 := p.gate ⟨.not, fun _ => w₁⟩
  let p2 := p1.gate (mkBoolBinLine .or rfl (.gate (Fin.last g)) w₂.castSucc)
  { extra := 2
    extra_le := by omega
    prog := p2
    out := .gate (Fin.last (g + 1))
    ren := fun u => u.castSucc.castSucc
    ren_eval := fun x u => by simp [p2, p1, Program.trace_gate_castSucc]
    out_eval := fun x => by
      have hw₂ : p1.trace Boolean.interpretation x w₂.castSucc = p.trace Boolean.interpretation x w₂ :=
        Program.trace_gate_castSucc p _ Boolean.interpretation x w₂
      have hlast : p1.trace Boolean.interpretation x (.gate (Fin.last g)) =
          !(p.trace Boolean.interpretation x w₁) := by
        simp [p1, Line.eval, Boolean.interpretation, Program.trace]
      have h2 : p2.trace Boolean.interpretation x (.gate (Fin.last (g + 1))) =
          (p1.trace Boolean.interpretation x (.gate (Fin.last g)) ||
           p1.trace Boolean.interpretation x w₂.castSucc) := by
        simp [p2, mkBoolBinLine, Line.eval, Boolean.interpretation, Program.trace]
      rw [h2, hw₂, hlast] }

def boolStepXor {n g : ℕ} (p : Program Boolean.signature n g) (w₁ w₂ : Wire n g) :
    BoolStep n g p (fun x => xor (p.trace Boolean.interpretation x w₁) (p.trace Boolean.interpretation x w₂)) :=
  let p1 := p.gate (mkBoolBinLine .and rfl w₁ w₂)
  let p2 := p1.gate (mkBoolBinLine .or rfl w₁.castSucc w₂.castSucc)
  let p3 := p2.gate ⟨.not, fun _ => .gate (Fin.last g).castSucc⟩
  let p4 := p3.gate (mkBoolBinLine .and rfl (.gate (Fin.last (g + 1)).castSucc) (.gate (Fin.last (g + 2))))
  { extra := 4
    extra_le := by omega
    prog := p4
    out := .gate (Fin.last (g + 3))
    ren := fun u => u.castSucc.castSucc.castSucc.castSucc
    ren_eval := fun x u => by simp [p4, p3, p2, p1, Program.trace_gate_castSucc]
    out_eval := fun x => by
      have h1 : p1.eval Boolean.interpretation x (Fin.last g) =
          (p.trace Boolean.interpretation x w₁ && p.trace Boolean.interpretation x w₂) := by
        simp [p1, mkBoolBinLine, Program.eval_gate_last, Line.eval, Boolean.interpretation, Program.trace]
      have hw1 : p1.trace Boolean.interpretation x w₁.castSucc = p.trace Boolean.interpretation x w₁ :=
        Program.trace_gate_castSucc p _ Boolean.interpretation x w₁
      have hw2 : p1.trace Boolean.interpretation x w₂.castSucc = p.trace Boolean.interpretation x w₂ :=
        Program.trace_gate_castSucc p _ Boolean.interpretation x w₂
      have h2 : p2.eval Boolean.interpretation x (Fin.last (g + 1)) =
          (p.trace Boolean.interpretation x w₁ || p.trace Boolean.interpretation x w₂) := by
        have h2' : p2.eval Boolean.interpretation x (Fin.last (g + 1)) =
            (p1.trace Boolean.interpretation x w₁.castSucc || p1.trace Boolean.interpretation x w₂.castSucc) := by
          simp [p2, mkBoolBinLine, Program.eval_gate_last, Line.eval, Boolean.interpretation, Program.trace]
        rw [h2', hw1, hw2]
      have h3 : p3.eval Boolean.interpretation x (Fin.last (g + 2)) =
          !(p.trace Boolean.interpretation x w₁ && p.trace Boolean.interpretation x w₂) := by
        simp [p3, p2, Program.eval_gate_last, Line.eval, Boolean.interpretation, Program.trace, h1]
      have h4 : p4.trace Boolean.interpretation x (.gate (Fin.last (g + 3))) =
          ((p.trace Boolean.interpretation x w₁ || p.trace Boolean.interpretation x w₂) &&
           !(p.trace Boolean.interpretation x w₁ && p.trace Boolean.interpretation x w₂)) := by
        have h4' : p4.trace Boolean.interpretation x (.gate (Fin.last (g + 3))) =
            (p3.eval Boolean.interpretation x (Fin.last (g + 1)).castSucc &&
             p3.eval Boolean.interpretation x (Fin.last (g + 2))) := by
          simp [p4, mkBoolBinLine, Line.eval, Boolean.interpretation, Program.trace]
        rw [h4', h3]
        simp only [p3, Program.eval_gate_castSucc, h2]
      rw [h4]
      cases p.trace Boolean.interpretation x w₁ <;> cases p.trace Boolean.interpretation x w₂ <;> rfl }

def boolStepXnor {n g : ℕ} (p : Program Boolean.signature n g) (w₁ w₂ : Wire n g) :
    BoolStep n g p (fun x => !(xor (p.trace Boolean.interpretation x w₁) (p.trace Boolean.interpretation x w₂))) :=
  let p1 := p.gate (mkBoolBinLine .and rfl w₁ w₂)
  let p2 := p1.gate (mkBoolBinLine .or rfl w₁.castSucc w₂.castSucc)
  let p3 := p2.gate ⟨.not, fun _ => .gate (Fin.last (g + 1))⟩
  let p4 := p3.gate (mkBoolBinLine .or rfl (.gate (Fin.last g).castSucc.castSucc) (.gate (Fin.last (g + 2))))
  { extra := 4
    extra_le := by omega
    prog := p4
    out := .gate (Fin.last (g + 3))
    ren := fun u => u.castSucc.castSucc.castSucc.castSucc
    ren_eval := fun x u => by simp [p4, p3, p2, p1, Program.trace_gate_castSucc]
    out_eval := fun x => by
      have h1 : p1.eval Boolean.interpretation x (Fin.last g) =
          (p.trace Boolean.interpretation x w₁ && p.trace Boolean.interpretation x w₂) := by
        simp [p1, mkBoolBinLine, Program.eval_gate_last, Line.eval, Boolean.interpretation, Program.trace]
      have hw1 : p1.trace Boolean.interpretation x w₁.castSucc = p.trace Boolean.interpretation x w₁ :=
        Program.trace_gate_castSucc p _ Boolean.interpretation x w₁
      have hw2 : p1.trace Boolean.interpretation x w₂.castSucc = p.trace Boolean.interpretation x w₂ :=
        Program.trace_gate_castSucc p _ Boolean.interpretation x w₂
      have h2 : p2.eval Boolean.interpretation x (Fin.last (g + 1)) =
          (p.trace Boolean.interpretation x w₁ || p.trace Boolean.interpretation x w₂) := by
        have h2' : p2.eval Boolean.interpretation x (Fin.last (g + 1)) =
            (p1.trace Boolean.interpretation x w₁.castSucc || p1.trace Boolean.interpretation x w₂.castSucc) := by
          simp [p2, mkBoolBinLine, Program.eval_gate_last, Line.eval, Boolean.interpretation, Program.trace]
        rw [h2', hw1, hw2]
      have h3 : p3.eval Boolean.interpretation x (Fin.last (g + 2)) =
          !(p.trace Boolean.interpretation x w₁ || p.trace Boolean.interpretation x w₂) := by
        simp [p3, Program.eval_gate_last, Line.eval, Boolean.interpretation, Program.trace, h2]
      have h4 : p4.trace Boolean.interpretation x (.gate (Fin.last (g + 3))) =
          ((p.trace Boolean.interpretation x w₁ && p.trace Boolean.interpretation x w₂) ||
           !(p.trace Boolean.interpretation x w₁ || p.trace Boolean.interpretation x w₂)) := by
        have h4' : p4.trace Boolean.interpretation x (.gate (Fin.last (g + 3))) =
            (p3.eval Boolean.interpretation x (Fin.last g).castSucc.castSucc ||
             p3.eval Boolean.interpretation x (Fin.last (g + 2))) := by
          simp [p4, mkBoolBinLine, Line.eval, Boolean.interpretation, Program.trace]
        rw [h4', h3]
        simp only [p3, p2, Program.eval_gate_castSucc, h1]
      rw [h4]
      cases p.trace Boolean.interpretation x w₁ <;> cases p.trace Boolean.interpretation x w₂ <;> rfl }

def boolStepCast {n g : ℕ} {p : Program Boolean.signature n g}
    {f₁ f₂ : (Fin n → Bool) → Bool} (h : ∀ x, f₁ x = f₂ x) (s : BoolStep n g p f₁) :
    BoolStep n g p f₂ where
  extra := s.extra
  extra_le := s.extra_le
  prog := s.prog
  out := s.out
  ren := s.ren
  ren_eval := s.ren_eval
  out_eval := fun x => (s.out_eval x).trans (h x)

/-- Compile any single `B2Op` applied to two wires in a `Cslib` `Program` using **at most `4`**
De Morgan `{AND, OR, NOT, const}` gates! -/
def compileB2Op {n g : ℕ} (p : Program Boolean.signature n g) (op : B2Op)
    (w₁ w₂ : Wire n g) :
    BoolStep n g p (fun x => op (p.trace Boolean.interpretation x w₁) (p.trace Boolean.interpretation x w₂)) :=
  match h00 : op false false, h01 : op false true, h10 : op true false, h11 : op true true with
  | false, false, false, false =>
      boolStepCast (fun x => by
        cases p.trace Boolean.interpretation x w₁ <;>
        cases p.trace Boolean.interpretation x w₂ <;> simp [h00, h01, h10, h11]) (boolStepConst p false)
  | true, true, true, true =>
      boolStepCast (fun x => by
        cases p.trace Boolean.interpretation x w₁ <;>
        cases p.trace Boolean.interpretation x w₂ <;> simp [h00, h01, h10, h11]) (boolStepConst p true)
  | false, false, true, true =>
      boolStepCast (fun x => by
        cases p.trace Boolean.interpretation x w₁ <;>
        cases p.trace Boolean.interpretation x w₂ <;> simp [h00, h01, h10, h11]) (boolStep0 p w₁)
  | true, true, false, false =>
      boolStepCast (fun x => by
        cases p.trace Boolean.interpretation x w₁ <;>
        cases p.trace Boolean.interpretation x w₂ <;> simp [h00, h01, h10, h11]) (boolStepNot p w₁)
  | false, true, false, true =>
      boolStepCast (fun x => by
        cases p.trace Boolean.interpretation x w₁ <;>
        cases p.trace Boolean.interpretation x w₂ <;> simp [h00, h01, h10, h11]) (boolStep0 p w₂)
  | true, false, true, false =>
      boolStepCast (fun x => by
        cases p.trace Boolean.interpretation x w₁ <;>
        cases p.trace Boolean.interpretation x w₂ <;> simp [h00, h01, h10, h11]) (boolStepNot p w₂)
  | false, false, false, true =>
      boolStepCast (fun x => by
        cases p.trace Boolean.interpretation x w₁ <;>
        cases p.trace Boolean.interpretation x w₂ <;> simp [h00, h01, h10, h11]) (boolStepAnd p w₁ w₂)
  | true, true, true, false =>
      boolStepCast (fun x => by
        cases p.trace Boolean.interpretation x w₁ <;>
        cases p.trace Boolean.interpretation x w₂ <;> simp [h00, h01, h10, h11]) (boolStepNand p w₁ w₂)
  | false, true, true, true =>
      boolStepCast (fun x => by
        cases p.trace Boolean.interpretation x w₁ <;>
        cases p.trace Boolean.interpretation x w₂ <;> simp [h00, h01, h10, h11]) (boolStepOr p w₁ w₂)
  | true, false, false, false =>
      boolStepCast (fun x => by
        cases p.trace Boolean.interpretation x w₁ <;>
        cases p.trace Boolean.interpretation x w₂ <;> simp [h00, h01, h10, h11]) (boolStepNor p w₁ w₂)
  | false, false, true, false =>
      boolStepCast (fun x => by
        cases p.trace Boolean.interpretation x w₁ <;>
        cases p.trace Boolean.interpretation x w₂ <;> simp [h00, h01, h10, h11]) (boolStepAndNotR p w₁ w₂)
  | true, true, false, true =>
      boolStepCast (fun x => by
        cases p.trace Boolean.interpretation x w₁ <;>
        cases p.trace Boolean.interpretation x w₂ <;> simp [h00, h01, h10, h11]) (boolStepOrNotL p w₁ w₂)
  | false, true, false, false =>
      boolStepCast (fun x => by
        cases p.trace Boolean.interpretation x w₁ <;>
        cases p.trace Boolean.interpretation x w₂ <;> simp [h00, h01, h10, h11]) (boolStepAndNotR p w₂ w₁)
  | true, false, true, true =>
      boolStepCast (fun x => by
        cases p.trace Boolean.interpretation x w₁ <;>
        cases p.trace Boolean.interpretation x w₂ <;> simp [h00, h01, h10, h11]) (boolStepOrNotL p w₂ w₁)
  | false, true, true, false =>
      boolStepCast (fun x => by
        cases p.trace Boolean.interpretation x w₁ <;>
        cases p.trace Boolean.interpretation x w₂ <;> simp [h00, h01, h10, h11]) (boolStepXor p w₁ w₂)
  | true, false, false, true =>
      boolStepCast (fun x => by
        cases p.trace Boolean.interpretation x w₁ <;>
        cases p.trace Boolean.interpretation x w₂ <;> simp [h00, h01, h10, h11]) (boolStepXnor p w₁ w₂)

structure B2ToBoolAcc (n g : ℕ) (P : B2Program n g) : Type where
  size : ℕ
  size_le : size ≤ 4 * g
  program : Program Boolean.signature n size
  env : B2Wire n g → Wire n size
  sound : ∀ x w, program.trace Boolean.interpretation x (env w) = P.trace x w

def b2ProgramToBoolAcc {n : ℕ} :
    ∀ {g : ℕ} (P : B2Program n g), B2ToBoolAcc n g P
  | 0, .empty =>
      { size := 0
        size_le := le_rfl
        program := .empty
        env := fun w => match w with | .input i => .input i | .gate u => Fin.elim0 u
        sound := fun x w => by
          cases w with
          | input i => rfl
          | gate u => exact Fin.elim0 u }
  | g + 1, .gate prev line =>
      let acc := b2ProgramToBoolAcc prev
      let step := compileB2Op acc.program line.op (acc.env line.left) (acc.env line.right)
      { size := acc.size + step.extra
        size_le := by have := acc.size_le; have := step.extra_le; omega
        program := step.prog
        env := b2WireLastCases step.out (fun w => step.ren (acc.env w))
        sound := fun x w => by
          cases w with
          | input i =>
              simp only [b2WireLastCases_input]
              rw [step.ren_eval, acc.sound x (.input i)]
              rfl
          | gate u =>
              cases u using Fin.lastCases with
              | last =>
                  simp only [b2WireLastCases_gate_last, B2Program.trace_gate, B2Program.eval_gate_last]
                  rw [step.out_eval, acc.sound x line.left, acc.sound x line.right]
              | cast u' =>
                  simp only [b2WireLastCases_gate_castSucc]
                  rw [step.ren_eval, acc.sound x (.gate u')]
                  simp }

/-- Compile any full-basis `B2Circuit n m` into a `Cslib` De Morgan `BoolCircuit n m` with
at most `4 * C.size` gates (`XOR`/`XNOR` cost 4 gates; all other 14 gates cost `≤ 2`). -/
def b2Circuit_to_boolCircuit {n m : ℕ} (C : B2Circuit n m) : BoolCircuit n m :=
  let acc := b2ProgramToBoolAcc C.program
  ⟨acc.program, fun j => acc.env (C.outputs j)⟩

theorem b2Circuit_to_boolCircuit_eval {n m : ℕ} (C : B2Circuit n m) (x : Fin n → Bool) :
    evalBool (b2Circuit_to_boolCircuit C) x = C.eval x := by
  funext j
  exact (b2ProgramToBoolAcc C.program).sound x (C.outputs j)

theorem b2Circuit_to_boolCircuit_size_le {n m : ℕ} (C : B2Circuit n m) :
    (b2Circuit_to_boolCircuit C).size ≤ 4 * C.size :=
  (b2ProgramToBoolAcc C.program).size_le

/-! ### 1.7 Exact `Parity` Separation Between `B_2` (`n - 1`) and `U_2` (`4(n - 1)`) -/

/-- Output wire of the `k`-gate iterative `XOR` chain in `B_2` (`k < n`). -/
def parityB2Wire (n : ℕ) : ∀ (k : ℕ), k < n → B2Wire n k
  | 0, hk => .input ⟨0, hk⟩
  | k' + 1, _ => .gate (Fin.last k')

/-- Iterative `B2Program` computing `x_0 ⊕ ... ⊕ x_k` in exactly `k` unit-cost `XOR` gates. -/
def parityB2Prog (n : ℕ) : ∀ (k : ℕ), k < n → B2Program n k
  | 0, _ => .empty
  | k' + 1, hk =>
      (parityB2Prog n k' (by omega)).gate
        ⟨xor, parityB2Wire n k' (by omega), .input ⟨k' + 1, hk⟩⟩

private theorem parityB2Prog_eval (n : ℕ) (x : Fin n → Bool) :
    ∀ (k : ℕ) (hk : k < n),
      (parityB2Prog n k hk).trace x (parityB2Wire n k hk) =
        ((List.finRange n).take (k + 1)).foldl (fun acc i => xor acc (x i)) false
  | 0, hk => by
      have hlen : 0 < (List.finRange n).length := by simp [hk]
      have htake : (List.finRange n).take 1 = [⟨0, hk⟩] := by
        rw [List.take_succ_eq_append_getElem hlen]; simp
      rw [htake]; simp [parityB2Prog, parityB2Wire]
  | k' + 1, hk => by
      have hlen : k' + 1 < (List.finRange n).length := by simp [hk]
      have htake : (List.finRange n).take (k' + 2) =
          (List.finRange n).take (k' + 1) ++ [⟨k' + 1, hk⟩] := by
        rw [List.take_succ_eq_append_getElem hlen]; simp
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have ih := parityB2Prog_eval n x k' (by omega)
      change ((parityB2Prog n k' (by omega)).gate
        ⟨xor, parityB2Wire n k' (by omega), .input ⟨k' + 1, hk⟩⟩).trace x (.gate (Fin.last k')) = _
      rw [B2Program.trace_gate, B2Program.eval_gate_last, B2Program.trace_input, ih]

/-- Explicit optimal `B2Circuit n 1` computing `Parity n` for `n ≥ 1` in exactly **`n - 1`**
unit-cost `B_2` gates — contrasting sharply with `GateElimSharp.redkin_parity_size_ge`'s
`4 * (n - 1)` total De Morgan gates (`3 * (n - 1)` binary gates) in `U_2`! -/
def parityB2Circuit (n : ℕ) (hn : 1 ≤ n) : B2Circuit n 1 :=
  ⟨n - 1, parityB2Prog n (n - 1) (by omega), fun _ => parityB2Wire n (n - 1) (by omega)⟩

theorem parityB2Circuit_eval (n : ℕ) (hn : 1 ≤ n) (x : Fin n → Bool) :
    (parityB2Circuit n hn).eval x 0 = AC0Floor.parityFn n x := by
  unfold parityB2Circuit B2Circuit.eval
  dsimp only
  rw [parityB2Prog_eval n x (n - 1) (by omega)]
  have h1 : n - 1 + 1 = n := by omega
  rw [h1, List.take_of_length_le (by simp)]
  rfl

theorem parityB2Circuit_size (n : ℕ) (hn : 1 ≤ n) :
    (parityB2Circuit n hn).size = n - 1 := rfl

/-- Matching spanning-tree lower bound: any `B2Circuit n 1` computing `xor b (parityFn n x)`
has size at least `n - 1` (so `parityB2Circuit` is strictly optimal in `B_2`). -/
theorem parity_b2_size_ge (n : ℕ) (b : Bool) (C : B2Circuit n 1)
    (hcomp : ∀ x : Fin n → Bool, C.eval x 0 = xor b (AC0Floor.parityFn n x)) :
    n - 1 ≤ C.size := by
  have hall : (C.program.wireSupport (C.outputs 0)).card = n := by
    have hsub : Finset.univ ⊆ C.program.wireSupport (C.outputs 0) := by
      intro i _
      by_contra hnot
      let x0 : Fin n → Bool := fun _ => false
      let x1 : Fin n → Bool := Function.update x0 i true
      have heq : C.eval x0 0 = C.eval x1 0 :=
        C.program.dependsOn_trace (C.outputs 0) fun j hj => by
          have hji : j ≠ i := fun h => hnot (h ▸ hj)
          simp [x0, x1, Function.update_of_ne hji]
      rw [hcomp x0, hcomp x1] at heq
      have hflip : AC0Floor.parityFn n x1 = !(AC0Floor.parityFn n x0) := by
        have hlist : ∀ (L : List (Fin n)) (acc : Bool),
            L.Nodup → i ∈ L →
            L.foldl (fun a k => xor a (x1 k)) acc = !(L.foldl (fun a k => xor a (x0 k)) acc) := by
          intro L
          induction L with
          | nil => intro _ _ h; cases h
          | cons a t ih =>
              intro acc hnd hmem
              rw [List.nodup_cons] at hnd
              simp only [List.foldl_cons]
              rcases List.mem_cons.mp hmem with hia | ht
              · subst hia
                have hrest : ∀ k ∈ t, x1 k = x0 k := fun k hk => by
                  have hki : k ≠ i := fun h => hnd.1 (h ▸ hk)
                  simp [x1, Function.update_of_ne hki]
                have hfold : ∀ (L' : List (Fin n)) (u : Bool),
                    (∀ k ∈ L', x1 k = x0 k) →
                    L'.foldl (fun q k => xor q (x1 k)) (!u) =
                    !(L'.foldl (fun q k => xor q (x0 k)) u) := by
                  intro L'; induction L' with
                  | nil => intro u _; rfl
                  | cons c r ihr =>
                      intro u hc
                      simp only [List.foldl_cons]
                      have h1 := hc c (List.mem_cons_self ..)
                      have h2 : xor (!u) (x1 c) = !(xor u (x0 c)) := by
                        rw [h1]; cases u <;> cases x0 c <;> rfl
                      rw [h2]
                      exact ihr (xor u (x0 c)) (fun k hk => hc k (List.mem_cons_of_mem _ hk))
                have hstep : xor acc (x1 i) = !(xor acc (x0 i)) := by
                  simp [x0, x1]
                rw [hstep]
                exact hfold t (xor acc (x0 i)) hrest
              · have hai : a ≠ i := fun h => hnd.1 (h ▸ ht)
                have hxa : x1 a = x0 a := by simp [x1, Function.update_of_ne hai]
                rw [hxa]
                exact ih (xor acc (x0 a)) hnd.2 ht
        exact hlist (List.finRange n) false (List.nodup_finRange n) (List.mem_finRange i)
      rw [hflip] at heq
      cases b <;> cases AC0Floor.parityFn n x0 <;> simp at heq
    have hle := Finset.card_le_univ (C.program.wireSupport (C.outputs 0))
    have hge := Finset.card_le_card hsub
    simp only [Finset.card_univ, Fintype.card_fin] at hle hge
    omega
  have hsp := C.program.wireSupport_card_le_size_add_one (C.outputs 0)
  omega

/-- **Exact `4×` Basis Separation Between `B_2` and `U_2` on `Parity n`:**
For every `n ≥ 1`, `Parity n` has an explicit `B_2` circuit of size `n - 1`, whereas EVERY
`Cslib` De Morgan (`U_2`) circuit for `Parity n` requires at least `4 * (n - 1)` gates! -/
theorem parity_b2_vs_u2_exact_separation (n : ℕ) (hn : 1 ≤ n) :
    (∃ C : B2Circuit n 1, (∀ x, C.eval x 0 = AC0Floor.parityFn n x) ∧ C.size = n - 1) ∧
    (∀ D : BoolCircuit n 1, (∀ x, evalBool D x 0 = AC0Floor.parityFn n x) → 4 * (n - 1) ≤ D.size) :=
  ⟨⟨parityB2Circuit n hn, parityB2Circuit_eval n hn, parityB2Circuit_size n hn⟩,
   fun D hD => redkin_parity_size_ge n false D (fun x => by simpa using hD x)⟩

/-! ## Part 2: Schnorr's (1974) `2n - 3` Full-`B_2` Gate-Elimination Lower Bound (`Q_{2,3}` + `MOD_3` + `secp256k1`) -/

/-! ### 2.1 Variable Restriction, `Q_{2,3}` Property, & Schnorr's `2n - 3` Theorem -/

/-- Fix coordinate `i : Fin (n + 1)` of a Boolean function `f` to `b : Bool`. -/
def restrictFn {n : ℕ} (f : (Fin (n + 1) → Bool) → Bool) (i : Fin (n + 1)) (b : Bool) :
    (Fin n → Bool) → Bool :=
  fun x => f (i.insertNth b x)

/-- Symbolic input map fixing variable `i : Fin (n + 1)` to `.const b` and shifting all remaining
inputs down to `Fin n`. -/
def b2RestrictInMap {n : ℕ} (i : Fin (n + 1)) (b : Bool) : Fin (n + 1) → B2SymWire n 0 :=
  Fin.succAboveCases i (.const b) (fun j => .wire false (.input j))

theorem b2RestrictInMap_self {n : ℕ} (i : Fin (n + 1)) (b : Bool) :
    b2RestrictInMap i b i = .const b := by
  simp [b2RestrictInMap]

theorem b2RestrictInMap_eval {n : ℕ} (i : Fin (n + 1)) (b : Bool) (x : Fin n → Bool) :
    (fun k => (b2RestrictInMap i b k).eval .empty x) = i.insertNth b x := by
  funext k
  refine Fin.succAboveCases i ?_ (fun j => ?_) k
  · simp [b2RestrictInMap, B2SymWire.eval]
  · simp [b2RestrictInMap, B2SymWire.eval]

/-- A Boolean function depends on every input variable. -/
def DependsOnAll {n : ℕ} (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ i : Fin n, ∃ x : Fin n → Bool, f x ≠ f (Function.update x i (!(x i)))

/-- **Schnorr's (1974) `Q_{2,3}` Property:** For every pair of distinct variables `i ≠ j`, the four
subfunctions obtained by fixing `(x_i, x_j)` contain at least **three** pairwise distinct functions. -/
def HasQ23 {n : ℕ} (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ (i j : Fin n), i ≠ j →
    ∃ (p₁ p₂ p₃ : Bool × Bool),
      (∃ x, f (Function.update (Function.update x i p₁.1) j p₁.2) ≠
            f (Function.update (Function.update x i p₂.1) j p₂.2)) ∧
      (∃ x, f (Function.update (Function.update x i p₁.1) j p₁.2) ≠
            f (Function.update (Function.update x i p₃.1) j p₃.2)) ∧
      (∃ x, f (Function.update (Function.update x i p₂.1) j p₂.2) ≠
            f (Function.update (Function.update x i p₃.1) j p₃.2))

/-- Inductive closure of Schnorr's `Q_{2,3}` property down to `n = 2` (where dependence on both
variables forces `≥ 1 = 2 * 2 - 3` gate). -/
inductive HasInductiveQ23 : ∀ {n : ℕ}, ((Fin n → Bool) → Bool) → Prop
  | base2 {f : (Fin 2 → Bool) → Bool} : DependsOnAll f → HasInductiveQ23 f
  | step {n : ℕ} {f : (Fin (n + 3) → Bool) → Bool} :
      HasQ23 f →
      (∀ (i : Fin (n + 3)) (b : Bool), HasInductiveQ23 (restrictFn f i b)) →
      HasInductiveQ23 f

theorem HasQ23.nonconst {n : ℕ} (hn : 2 ≤ n) {f : (Fin n → Bool) → Bool} (hf : HasQ23 f) :
    ∃ x y : Fin n → Bool, f x ≠ f y := by
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by intro h; cases h
  obtain ⟨p₁, p₂, _, ⟨x, hx⟩, _, _⟩ := hf ⟨0, by omega⟩ ⟨1, by omega⟩ h01
  exact ⟨_, _, hx⟩

theorem HasInductiveQ23.nonconst : ∀ {n : ℕ} {f : (Fin n → Bool) → Bool},
    HasInductiveQ23 f → ∃ x y : Fin n → Bool, f x ≠ f y
  | _, _, .base2 hdep => by
      obtain ⟨x, hx⟩ := hdep ⟨0, by omega⟩
      exact ⟨x, Function.update x ⟨0, by omega⟩ (!(x ⟨0, by omega⟩)), hx⟩
  | _, _, .step hq _ => hq.nonconst (by omega)

/-- Boolean XOR involution helper. -/
theorem bool_xor_eq_iff (a b c : Bool) : xor a b = c ↔ b = xor a c := by
  cases a <;> cases b <;> cases c <;> decide

theorem bool_xor_inj {a b c : Bool} (h : xor a b = xor a c) : b = c := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- Any `B2Circuit n 1` computing a `HasQ23` function `f` (up to output negation) cannot output a
primary input wire directly. -/
theorem HasQ23.output_ne_input {n : ℕ} (hn : 2 ≤ n) {f : (Fin n → Bool) → Bool} (hf : HasQ23 f)
    {b : Bool} {C : B2Circuit n 1}
    (hcomp : ∀ x, C.eval x 0 = xor b (f x)) (k : Fin n) :
    C.outputs 0 ≠ .input k := by
  intro hout
  have hex : ∃ j : Fin n, j ≠ k := by
    by_cases hk0 : k = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, by rw [hk0]; intro h; cases h⟩
    · exact ⟨⟨0, by omega⟩, fun h => hk0 h.symm⟩
  obtain ⟨j, hjk⟩ := hex
  obtain ⟨⟨a₁, c₁⟩, ⟨a₂, c₂⟩, ⟨a₃, c₃⟩, ⟨x₁₂, h₁₂⟩, ⟨x₁₃, h₁₃⟩, ⟨x₂₃, h₂₃⟩⟩ := hf k j hjk.symm
  have hval : ∀ (x : Fin n → Bool) (a c : Bool),
      f (Function.update (Function.update x k a) j c) = xor b a := by
    intro x a c
    have hc := hcomp (Function.update (Function.update x k a) j c)
    simp only [B2Circuit.eval, hout, B2Program.trace_input, Function.update_of_ne hjk.symm,
      Function.update_self] at hc
    exact (bool_xor_eq_iff b _ a).mp hc.symm
  rw [hval x₁₂ a₁ c₁, hval x₁₂ a₂ c₂] at h₁₂
  rw [hval x₁₃ a₁ c₁, hval x₁₃ a₃ c₃] at h₁₃
  rw [hval x₂₃ a₂ c₂, hval x₂₃ a₃ c₃] at h₂₃
  cases b <;> cases a₁ <;> cases a₂ <;> cases a₃ <;> simp at h₁₂ h₁₃ h₂₃

/-- **Core Schnorr Pigeonhole Lemma:** Under `HasQ23 f`, no single `B_2` gate `g₀` reading two
primary inputs `x_i ≠ x_j` can be the SOLE consumer of both `x_i` and `x_j`! -/
theorem HasQ23.exists_other_reader_of_input_gate {n : ℕ} (hn : 2 ≤ n)
    {f : (Fin n → Bool) → Bool} (hf : HasQ23 f)
    {b : Bool} {C : B2Circuit n 1}
    (hcomp : ∀ x, C.eval x 0 = xor b (f x))
    (g₀ : Fin C.size) {i j : Fin n} (hij : i ≠ j)
    (hl : (C.program.lines g₀).left = .input i)
    (hr : (C.program.lines g₀).right = .input j) :
    ∃ u : Fin C.size, u ≠ g₀ ∧
      ((C.program.lines u).left = .input i ∨ (C.program.lines u).right = .input i ∨
       (C.program.lines u).left = .input j ∨ (C.program.lines u).right = .input j) := by
  by_contra hnone
  push Not at hnone
  let op := (C.program.lines g₀).op
  obtain ⟨p₁, p₂, p₃, ⟨x₁₂, h₁₂⟩, ⟨x₁₃, h₁₃⟩, ⟨x₂₃, h₂₃⟩⟩ := hf i j hij
  have hex_eq : ∃ (a₁ b₁ a₂ b₂ : Bool) (x : Fin n → Bool),
      op a₁ b₁ = op a₂ b₂ ∧
      f (Function.update (Function.update x i a₁) j b₁) ≠
        f (Function.update (Function.update x i a₂) j b₂) := by
    cases h1 : op p₁.1 p₁.2 <;> cases h2 : op p₂.1 p₂.2 <;> cases h3 : op p₃.1 p₃.2
    · exact ⟨p₁.1, p₁.2, p₂.1, p₂.2, x₁₂, by rw [h1, h2], h₁₂⟩
    · exact ⟨p₁.1, p₁.2, p₂.1, p₂.2, x₁₂, by rw [h1, h2], h₁₂⟩
    · exact ⟨p₁.1, p₁.2, p₃.1, p₃.2, x₁₃, by rw [h1, h3], h₁₃⟩
    · exact ⟨p₂.1, p₂.2, p₃.1, p₃.2, x₂₃, by rw [h2, h3], h₂₃⟩
    · exact ⟨p₂.1, p₂.2, p₃.1, p₃.2, x₂₃, by rw [h2, h3], h₂₃⟩
    · exact ⟨p₁.1, p₁.2, p₃.1, p₃.2, x₁₃, by rw [h1, h3], h₁₃⟩
    · exact ⟨p₁.1, p₁.2, p₂.1, p₂.2, x₁₂, by rw [h1, h2], h₁₂⟩
    · exact ⟨p₁.1, p₁.2, p₂.1, p₂.2, x₁₂, by rw [h1, h2], h₁₂⟩
  obtain ⟨a₁, b₁, a₂, b₂, x, hop, hne⟩ := hex_eq
  let x₁ := Function.update (Function.update x i a₁) j b₁
  let x₂ := Function.update (Function.update x i a₂) j b₂
  have hx_eq : ∀ k : Fin n, k ≠ i → k ≠ j → x₁ k = x₂ k := fun k hki hkj => by
    simp [x₁, x₂, Function.update_of_ne hkj, Function.update_of_ne hki]
  -- By strong induction on gate index `u.val`, every gate evaluates identically on `x₁` and `x₂`!
  have hgates : ∀ (idx : ℕ) (hidx : idx < C.size),
      C.program.eval x₁ ⟨idx, hidx⟩ = C.program.eval x₂ ⟨idx, hidx⟩ := by
    intro idx
    induction idx using Nat.strong_induction_on with
    | ind idx ih =>
        intro hidx
        let u : Fin C.size := ⟨idx, hidx⟩
        rw [C.program.eval_eq_lines x₁ u, C.program.eval_eq_lines x₂ u]
        by_cases hug : u = g₀
        · subst hug
          rw [hl, hr]
          simp only [B2Program.trace_input, x₁, x₂, Function.update_of_ne hij, Function.update_self]
          exact hop
        · have hno := hnone u hug
          have htr : ∀ w : B2Wire n C.size, b2WireLt w u → w ≠ .input i → w ≠ .input j →
              C.program.trace x₁ w = C.program.trace x₂ w := by
            intro w hwlt hwi hwj
            cases w with
            | input k =>
                exact hx_eq k (fun h => hwi (congrArg B2Wire.input h))
                  (fun h => hwj (congrArg B2Wire.input h))
            | gate v =>
                exact ih v.val hwlt v.isLt
          rw [htr _ (C.program.lines_left_lt u) hno.1 hno.2.2.1,
              htr _ (C.program.lines_right_lt u) hno.2.1 hno.2.2.2]
  have hout_eq : C.eval x₁ 0 = C.eval x₂ 0 := by
    unfold B2Circuit.eval
    cases hout : C.outputs 0 with
    | input k => exact absurd hout (hf.output_ne_input hn hcomp k)
    | gate u => exact hgates u.val u.isLt
  rw [hcomp x₁, hcomp x₂] at hout_eq
  exact hne (bool_xor_inj hout_eq)

/-- **Schnorr's (1974) `2n - 3` Full-`B_2` Gate-Elimination Lower Bound (`schnorr_b2_2n_minus_3`):**
For EVERY `n : ℕ`, EVERY `f : (Fin n → Bool) → Bool` satisfying `HasInductiveQ23 f`, EVERY polarity
`b : Bool`, and EVERY full-16-gate `B2Circuit n 1` computing `x ↦ xor b (f x)`:
**`2 * n - 3 ≤ C.size`**! -/
theorem schnorr_b2_2n_minus_3 :
    ∀ {n : ℕ} {f : (Fin n → Bool) → Bool},
      HasInductiveQ23 f →
      ∀ (b : Bool) (C : B2Circuit n 1),
        (∀ x : Fin n → Bool, C.eval x 0 = xor b (f x)) →
        2 * n - 3 ≤ C.size
  | _, _, .base2 hdep, b, C, hcomp => by
      by_contra hlt
      have hsz0 : C.size = 0 := by omega
      cases hout : C.outputs 0 with
      | gate u => have := u.isLt; omega
      | input k =>
          let k' : Fin 2 := if k = 0 then 1 else 0
          have hne : k' ≠ k := by fin_cases k <;> decide
          obtain ⟨x, hx⟩ := hdep k'
          have hev : C.eval x 0 = C.eval (Function.update x k' (!(x k'))) 0 := by
            simp [B2Circuit.eval, hout, Function.update_of_ne hne.symm]
          rw [hcomp, hcomp] at hev
          exact hx (bool_xor_inj hev)
  | m + 3, f, .step hq hrec, b, C, hcomp => by
      -- First normalize `C` via `b2SimplifyProgram (idSymInMap _)` so every gate is essential with `left ≠ right`.
      let S₀ := b2SimplifyProgram (idSymInMap _) C.program
      have hS₀_le : S₀.size ≤ C.size := by
        have h1 := b2SimplifyProgramOv_size_add_eliminated (idSymInMap _) (fun _ => none) C.program
        change S₀.size + S₀.eliminated.card = C.size at h1
        omega
      have hS₀_sound : ∀ x, (S₀.env (C.outputs 0)).eval S₀.program x = xor b (f x) := by
        intro x
        have h1 := b2SimplifyProgramOv_sound (idSymInMap _) (fun _ => none) C.program x
          (fun _ _ h => by cases h) (C.outputs 0)
        have hin : (fun i => (idSymInMap _ i).eval .empty x) = x := by
          funext i; simp [idSymInMap, B2SymWire.eval]
        rw [hin] at h1
        exact h1.trans (hcomp x)
      cases hout₀ : S₀.env (C.outputs 0) with
      | const c =>
          exfalso
          obtain ⟨x, y, hxy⟩ := hq.nonconst (by omega)
          have hx := hS₀_sound x; rw [hout₀] at hx
          have hy := hS₀_sound y; rw [hout₀] at hy
          simp only [B2SymWire.eval] at hx hy
          exact hxy (bool_xor_inj (hx.symm.trans hy))
      | wire neg₀ w₀ =>
          let C₀ : B2Circuit _ 1 := ⟨S₀.size, S₀.program, fun _ => w₀⟩
          have hC₀_comp : ∀ x, C₀.eval x 0 = xor (xor b neg₀) (f x) := by
            intro x
            have h1 := hS₀_sound x
            rw [hout₀] at h1
            simp only [B2SymWire.eval] at h1
            change S₀.program.trace x w₀ = xor (xor b neg₀) (f x)
            have h2 := (bool_xor_eq_iff neg₀ (S₀.program.trace x w₀) (xor b (f x))).mp h1
            rw [h2]; cases b <;> cases neg₀ <;> cases f x <;> rfl
          -- `C₀.size ≥ 1` because `C₀.outputs 0` cannot be an input wire.
          have hpos : 0 < S₀.size := by
            by_contra h0
            have hsz0 : S₀.size = 0 := by omega
            cases hw : w₀ with
            | gate u => have := u.isLt; omega
            | input k => exact hq.output_ne_input (by omega) hC₀_comp k hw
          -- Look at the topologically FIRST gate `g₀ = ⟨0, hpos⟩`: both inputs are distinct primary inputs!
          let g₀ : Fin S₀.size := ⟨0, hpos⟩
          have hnorm := b2SimplifyProgramOv_normalized (idSymInMap _) (fun _ => none) C.program g₀
          have hleft_in : ∃ i, (S₀.program.lines g₀).left = .input i := by
            have hlt := S₀.program.lines_left_lt g₀
            cases hw : (S₀.program.lines g₀).left with
            | input i => exact ⟨i, rfl⟩
            | gate v => rw [hw] at hlt; exact absurd hlt (Nat.not_lt_zero _)
          have hright_in : ∃ j, (S₀.program.lines g₀).right = .input j := by
            have hlt := S₀.program.lines_right_lt g₀
            cases hw : (S₀.program.lines g₀).right with
            | input j => exact ⟨j, rfl⟩
            | gate v => rw [hw] at hlt; exact absurd hlt (Nat.not_lt_zero _)
          obtain ⟨i, hi⟩ := hleft_in
          obtain ⟨j, hj⟩ := hright_in
          have hij : i ≠ j := fun h => hnorm.1 (by change (S₀.program.lines g₀).left = (S₀.program.lines g₀).right; rw [hi, hj, h])
          obtain ⟨u, hug₀, hu_read⟩ :=
            hq.exists_other_reader_of_input_gate (by omega) hC₀_comp g₀ hij hi hj
          -- Helper: fixing `x_k := false` when BOTH `g₀` and `u ≠ g₀` read `.input k` kills `≥ 2` gates!
          have hkill2 : ∀ (k : Fin (m + 3)),
              ((S₀.program.lines g₀).left = .input k ∨ (S₀.program.lines g₀).right = .input k) →
              ((S₀.program.lines u).left = .input k ∨ (S₀.program.lines u).right = .input k) →
              2 * (m + 3) - 3 ≤ C.size := by
            intro k hgk huk
            let S₁ := b2SimplifyProgram (b2RestrictInMap k false) S₀.program
            have hk_const : S₁.env (.input k) = .const false :=
              b2SimplifyProgramOv_env_input_const (b2RestrictInMap k false) k false
                (b2RestrictInMap_self k false) (fun _ => none) S₀.program
            have hg₀_elim : g₀ ∈ S₁.eliminated := by
              apply b2SimplifyProgramOv_elim_of_const_arg (b2RestrictInMap k false) (fun _ => none)
                S₀.program g₀ false
              rcases hgk with h1 | h1
              · left; rw [h1]; exact hk_const
              · right; rw [h1]; exact hk_const
            have hu_elim : u ∈ S₁.eliminated := by
              apply b2SimplifyProgramOv_elim_of_const_arg (b2RestrictInMap k false) (fun _ => none)
                S₀.program u false
              rcases huk with h1 | h1
              · left; rw [h1]; exact hk_const
              · right; rw [h1]; exact hk_const
            have hcard2 : 2 ≤ S₁.eliminated.card := by
              have hsub : ({g₀, u} : Finset (Fin S₀.size)) ⊆ S₁.eliminated := by
                intro v hv
                simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                rcases hv with rfl | rfl <;> assumption
              calc 2 = ({g₀, u} : Finset (Fin S₀.size)).card := (Finset.card_pair hug₀.symm).symm
                _ ≤ S₁.eliminated.card := Finset.card_le_card hsub
            have hS₁_sound : ∀ x, (S₁.env w₀).eval S₁.program x =
                xor (xor b neg₀) (restrictFn f k false x) := by
              intro x
              have h1 := b2SimplifyProgramOv_sound (b2RestrictInMap k false) (fun _ => none)
                S₀.program x (fun _ _ h => by cases h) w₀
              rw [b2RestrictInMap_eval] at h1
              exact h1.trans (hC₀_comp (k.insertNth false x))
            cases hout₁ : S₁.env w₀ with
            | const c =>
                exfalso
                obtain ⟨x, y, hxy⟩ := (hrec k false).nonconst
                have hx := hS₁_sound x; rw [hout₁] at hx
                have hy := hS₁_sound y; rw [hout₁] at hy
                simp only [B2SymWire.eval] at hx hy
                exact hxy (bool_xor_inj (hx.symm.trans hy))
            | wire neg₁ w₁ =>
                let C₁ : B2Circuit _ 1 := ⟨S₁.size, S₁.program, fun _ => w₁⟩
                have hC₁_comp : ∀ x, C₁.eval x 0 = xor (xor (xor b neg₀) neg₁) (restrictFn f k false x) := by
                  intro x
                  have h1 := hS₁_sound x; rw [hout₁] at h1
                  simp only [B2SymWire.eval] at h1
                  change S₁.program.trace x w₁ = _
                  have h2 := (bool_xor_eq_iff neg₁ (S₁.program.trace x w₁) _).mp h1
                  rw [h2]; cases xor b neg₀ <;> cases neg₁ <;> cases restrictFn f k false x <;> rfl
                have hih := schnorr_b2_2n_minus_3 (hrec k false) (xor (xor b neg₀) neg₁) C₁ hC₁_comp
                have hacc := b2SimplifyProgramOv_size_add_eliminated (b2RestrictInMap k false)
                  (fun _ => none) S₀.program
                change S₁.size + S₁.eliminated.card = S₀.size at hacc
                change 2 * _ - 3 ≤ S₁.size at hih
                omega
          rcases hu_read with hu1 | hu2 | hu3 | hu4
          · exact hkill2 i (Or.inl hi) (Or.inl hu1)
          · exact hkill2 i (Or.inl hi) (Or.inr hu2)
          · exact hkill2 j (Or.inr hj) (Or.inl hu3)
          · exact hkill2 j (Or.inr hj) (Or.inr hu4)

/-! ### 2.2 `MOD_3` Instantiation & Multi-Point `secp256k1` Pullback (`dlog % 3 = 0`) -/

/-- The modular threshold function `MOD_3`: outputs `true` iff the Hamming weight of `x` is
congruent to `r` modulo `3`. -/
def mod3Fn (n : ℕ) (r : ZMod 3) (x : Fin n → Bool) : Bool :=
  decide ((∑ i : Fin n, if x i then (1 : ZMod 3) else 0) = r)

theorem restrictFn_mod3Fn {n : ℕ} (r : ZMod 3) (i : Fin (n + 1)) (b : Bool) :
    restrictFn (mod3Fn (n + 1) r) i b = mod3Fn n (r - if b then (1 : ZMod 3) else 0) := by
  funext x
  unfold restrictFn mod3Fn
  rw [Fin.sum_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  rw [decide_eq_decide]
  constructor <;> intro h
  · exact eq_sub_of_add_eq' h
  · rw [h, add_sub_cancel]

theorem mod3Fn_dependsOnAll {n : ℕ} (hn : 2 ≤ n) (r : ZMod 3) :
    DependsOnAll (mod3Fn n r) := by
  intro i
  -- Pick another index `j ≠ i`.
  have hex : ∃ j : Fin n, j ≠ i := by
    by_cases hi0 : i = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, by rw [hi0]; intro h; cases h⟩
    · exact ⟨⟨0, by omega⟩, fun h => hi0 h.symm⟩
  obtain ⟨j, hji⟩ := hex
  let z0 : Fin n → Bool := fun _ => false
  let z1 : Fin n → Bool := Function.update z0 j true
  have hsum_z0 : (∑ k : Fin n, if z0 k then (1 : ZMod 3) else 0) = 0 := by simp [z0]
  have hsum_z1 : (∑ k : Fin n, if z1 k then (1 : ZMod 3) else 0) = 1 := by
    rw [Finset.sum_eq_single j]
    · simp [z1]
    · intro k _ hkj; simp [z1, z0, Function.update_of_ne hkj]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hsum_upd : ∀ (x : Fin n → Bool), x i = false →
      (∑ k : Fin n, if Function.update x i true k then (1 : ZMod 3) else 0) =
      (∑ k : Fin n, if x k then (1 : ZMod 3) else 0) + 1 := by
    intro x hxi
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin n))
      (fun k => if Function.update x i true k then (1 : ZMod 3) else 0) (Finset.mem_univ i)
    have hsplit2 := Finset.add_sum_erase (Finset.univ : Finset (Fin n))
      (fun k => if x k then (1 : ZMod 3) else 0) (Finset.mem_univ i)
    have hrest : (∑ k ∈ Finset.univ.erase i,
        if Function.update x i true k then (1 : ZMod 3) else 0) =
        ∑ k ∈ Finset.univ.erase i, if x k then (1 : ZMod 3) else 0 := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    rw [← hsplit, ← hsplit2, hrest]
    simp [hxi, add_comm]
  have hz0i : z0 i = false := rfl
  have hz1i : z1 i = false := by simp [z1, z0, Function.update_of_ne hji.symm]
  fin_cases r
  · refine ⟨z0, ?_⟩
    unfold mod3Fn
    rw [hz0i, Bool.not_false, hsum_upd z0 hz0i, hsum_z0, zero_add]
    decide
  · refine ⟨z0, ?_⟩
    unfold mod3Fn
    rw [hz0i, Bool.not_false, hsum_upd z0 hz0i, hsum_z0, zero_add]
    decide
  · refine ⟨z1, ?_⟩
    unfold mod3Fn
    rw [hz1i, Bool.not_false, hsum_upd z1 hz1i, hsum_z1]
    decide

theorem mod3Fn_hasQ23 {n : ℕ} (hn : 3 ≤ n) (r : ZMod 3) :
    HasQ23 (mod3Fn n r) := by
  intro i j hij
  -- Pick a third coordinate `k ∉ {i, j}`.
  have hexk : ∃ k : Fin n, k ≠ i ∧ k ≠ j := by
    have hcard : ({i, j} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
      rw [Finset.card_pair hij, Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    exact ⟨k, hk.1, hk.2⟩
  obtain ⟨k, hki, hkj⟩ := hexk
  let z0 : Fin n → Bool := fun _ => false
  let z1 : Fin n → Bool := Function.update z0 k true
  have hsum2 : ∀ (x : Fin n → Bool) (a b : Bool), x i = false → x j = false →
      (∑ t : Fin n, if Function.update (Function.update x i a) j b t then (1 : ZMod 3) else 0) =
      (∑ t : Fin n, if x t then (1 : ZMod 3) else 0) +
        (if a then (1 : ZMod 3) else 0) + (if b then (1 : ZMod 3) else 0) := by
    intro x a b hxi hxj
    have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin n))
      (fun t => if Function.update (Function.update x i a) j b t then (1 : ZMod 3) else 0)
      (Finset.mem_univ j)
    have h2 := Finset.add_sum_erase (Finset.univ.erase j)
      (fun t => if Function.update (Function.update x i a) j b t then (1 : ZMod 3) else 0)
      (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
    have h1' := Finset.add_sum_erase (Finset.univ : Finset (Fin n))
      (fun t => if x t then (1 : ZMod 3) else 0) (Finset.mem_univ j)
    have h2' := Finset.add_sum_erase (Finset.univ.erase j)
      (fun t => if x t then (1 : ZMod 3) else 0) (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
    have hrest : (∑ t ∈ (Finset.univ.erase j).erase i,
        if Function.update (Function.update x i a) j b t then (1 : ZMod 3) else 0) =
        ∑ t ∈ (Finset.univ.erase j).erase i, if x t then (1 : ZMod 3) else 0 := by
      refine Finset.sum_congr rfl fun t ht => ?_
      have hti : t ≠ i := Finset.ne_of_mem_erase ht
      have htj : t ≠ j := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ht)
      rw [Function.update_of_ne htj, Function.update_of_ne hti]
    rw [← h1, ← h2, hrest]
    rw [← h1', ← h2']
    simp only [Function.update_self, Function.update_of_ne hij, hxi, hxj, Bool.false_eq_true,
      ↓reduceIte, zero_add]
    ring
  have hz0_sum : (∑ t : Fin n, if z0 t then (1 : ZMod 3) else 0) = 0 := by simp [z0]
  have hz1_sum : (∑ t : Fin n, if z1 t then (1 : ZMod 3) else 0) = 1 := by
    rw [Finset.sum_eq_single k]
    · simp [z1]
    · intro t _ htk; simp [z1, z0, Function.update_of_ne htk]
    · intro h; exact absurd (Finset.mem_univ k) h
  have hz1i : z1 i = false := by simp [z1, z0, Function.update_of_ne hki.symm]
  have hz1j : z1 j = false := by simp [z1, z0, Function.update_of_ne hkj.symm]
  refine ⟨(false, false), (true, false), (true, true), ?_, ?_, ?_⟩
  · fin_cases r
    · exact ⟨z0, by unfold mod3Fn; rw [hsum2 z0 _ _ rfl rfl, hsum2 z0 _ _ rfl rfl, hz0_sum]; decide⟩
    · exact ⟨z0, by unfold mod3Fn; rw [hsum2 z0 _ _ rfl rfl, hsum2 z0 _ _ rfl rfl, hz0_sum]; decide⟩
    · exact ⟨z1, by unfold mod3Fn; rw [hsum2 z1 _ _ hz1i hz1j, hsum2 z1 _ _ hz1i hz1j, hz1_sum]; decide⟩
  · fin_cases r
    · exact ⟨z0, by unfold mod3Fn; rw [hsum2 z0 _ _ rfl rfl, hsum2 z0 _ _ rfl rfl, hz0_sum]; decide⟩
    · exact ⟨z1, by unfold mod3Fn; rw [hsum2 z1 _ _ hz1i hz1j, hsum2 z1 _ _ hz1i hz1j, hz1_sum]; decide⟩
    · exact ⟨z0, by unfold mod3Fn; rw [hsum2 z0 _ _ rfl rfl, hsum2 z0 _ _ rfl rfl, hz0_sum]; decide⟩
  · fin_cases r
    · exact ⟨z1, by unfold mod3Fn; rw [hsum2 z1 _ _ hz1i hz1j, hsum2 z1 _ _ hz1i hz1j, hz1_sum]; decide⟩
    · exact ⟨z0, by unfold mod3Fn; rw [hsum2 z0 _ _ rfl rfl, hsum2 z0 _ _ rfl rfl, hz0_sum]; decide⟩
    · exact ⟨z0, by unfold mod3Fn; rw [hsum2 z0 _ _ rfl rfl, hsum2 z0 _ _ rfl rfl, hz0_sum]; decide⟩

theorem mod3Fn_hasInductiveQ23 : ∀ {n : ℕ}, 2 ≤ n → ∀ r : ZMod 3, HasInductiveQ23 (mod3Fn n r)
  | 0, hn, _ => by omega
  | 1, hn, _ => by omega
  | 2, _, r => .base2 (mod3Fn_dependsOnAll (by omega) r)
  | n + 3, _, r =>
      .step (mod3Fn_hasQ23 (by omega) r) fun i b => by
        rw [restrictFn_mod3Fn]
        exact mod3Fn_hasInductiveQ23 (by omega) _

/-- **Schnorr's (1974) `2n - 3` Full-`B_2` Lower Bound on `MOD_3`:**
For every `n ≥ 2`, `r : ZMod 3`, polarity `b : Bool`, and full-16-gate `B2Circuit n 1` computing
`x ↦ xor b (mod3Fn n r x)`, **`2 * n - 3 ≤ C.size`**! -/
theorem mod3_b2_size_ge_2n_minus_3 {n : ℕ} (hn : 2 ≤ n) (r : ZMod 3) (b : Bool)
    (C : B2Circuit n 1) (hcomp : ∀ x : Fin n → Bool, C.eval x 0 = xor b (mod3Fn n r x)) :
    2 * n - 3 ≤ C.size :=
  schnorr_b2_2n_minus_3 (mod3Fn_hasInductiveQ23 hn r) b C hcomp

/-- Helper: Hamming weight mod `3` matches `mod3Fn m 0` on `secpIterAdd m (fun i => bitToSecp (x i))`. -/
theorem secpDlog_iterAdd_mod3_eq_mod3Fn {m : ℕ} (hm : m < Secp256k1.n) (x : Fin m → Bool) :
    decide (secpDlog (secpIterAdd m (fun i => bitToSecp (x i))) % 3 = 0) = mod3Fn m 0 x := by
  rw [secpIterAdd_bitToSecp]
  have hcnt_lt : ((List.finRange m).countP fun i => x i) < Secp256k1.n :=
    lt_of_le_of_lt (le_trans List.countP_le_length (by simp)) hm
  rw [secpDlog_nsmul_gen hcnt_lt]
  have hcnt : ((List.finRange m).countP fun i => x i) =
      ∑ i : Fin m, if x i then (1 : ℕ) else 0 := by
    rw [List.countP_eq_length_filter]
    have hnod : ((List.finRange m).filter fun i => x i).Nodup :=
      (List.nodup_finRange m).filter _
    rw [← List.toFinset_card_of_nodup hnod]
    have hset : ((List.finRange m).filter fun i => x i).toFinset =
        Finset.univ.filter fun i : Fin m => x i = true := by
      ext i; simp
    rw [hset, Finset.card_filter]
  rw [hcnt]
  unfold mod3Fn
  have hiff : ((∑ i : Fin m, if x i then (1 : ℕ) else 0) % 3 = 0) ↔
      ((∑ i : Fin m, if x i then (1 : ZMod 3) else 0) = 0) := by
    have hcast : ((∑ i : Fin m, if x i then (1 : ℕ) else 0 : ℕ) : ZMod 3) =
        ∑ i : Fin m, if x i then (1 : ZMod 3) else 0 := by
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      cases x i <;> simp
    rw [← hcast, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
  rw [decide_eq_decide]
  exact hiff

/-- **Unconditional `secp256k1` Multi-Point Summation (`dlog % 3 = 0`) `2m - 3` Full-`B_2` Floor**
(directly on `{0, G}^m`, strictly beating `Parity`'s `m - 1` by `2×` in full `B_2`!): -/
theorem secp256k1_iterAdd_mod3_b2_size_ge_2m_minus_3 {m : ℕ} (hm2 : 2 ≤ m) (hmn : m < Secp256k1.n)
    (C : B2Circuit m 1)
    (hcomp : ∀ x : Fin m → Bool,
      C.eval x 0 = decide (secpDlog (secpIterAdd m (fun i => bitToSecp (x i))) % 3 = 0)) :
    2 * m - 3 ≤ C.size :=
  mod3_b2_size_ge_2n_minus_3 hm2 0 false C fun x => by
    rw [Bool.false_xor, ← secpDlog_iterAdd_mod3_eq_mod3Fn hmn x, hcomp x]

/-- Zero-overhead symbolic input pullback for compressed `m`-point `secp256k1` tuples in `B_2`. -/
noncomputable def b2CompressedBitSub (m : ℕ) : Fin (m * 257) → B2SymWire m 0 :=
  fun j =>
    if encodeCompressedSecp 1 ⟨j.val % 257, Nat.mod_lt _ (by decide)⟩ then
      .wire false (.input ⟨j.val / 257, Nat.div_lt_of_lt_mul (by omega)⟩)
    else
      .const false

theorem b2CompressedBitSub_eval {m : ℕ} (x : Fin m → Bool) :
    (fun j => (b2CompressedBitSub m j).eval .empty x) =
      encodeCompressedSecpTuple (fun i => bitToSecp (x i)) := by
  funext j
  unfold b2CompressedBitSub encodeCompressedSecpTuple bitToSecp encodeCompressedSecpPoint
  have h1 : Secp256k1.gen ≠ 0 := by
    intro h0
    have := secpDlog_gen
    rw [h0, secpDlog_zero] at this
    omega
  cases hx : x ⟨j.val / 257, Nat.div_lt_of_lt_mul (by omega)⟩
  · simp only [hx, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> simp [B2SymWire.eval, hx]
  · simp only [hx, ↓reduceIte, h1, secpDlog_gen]
    cases hb : encodeCompressedSecp 1 ⟨j.val % 257, Nat.mod_lt _ (by decide)⟩ <;>
      simp [B2SymWire.eval, hx]

/-- Pull back ANY `B2Circuit (m * 257) 1` on compressed `m`-point `secp256k1` tuples to a
`B2Circuit m 1` on `{0, G}^m` preserving `size`, `linearGateCount`, and `nonlinearGateCount`
(whenever the restricted function is non-constant). -/
theorem b2_compressed_secp_pullback {m : ℕ} (C : B2Circuit (m * 257) 1)
    {f : (Fin m → Bool) → Bool} (hnc : ∃ x y, f x ≠ f y)
    (hcomp : ∀ Ps : Fin m → Secp256k1.Subgroup,
      ∀ x : Fin m → Bool, Ps = (fun i => bitToSecp (x i)) →
        C.eval (encodeCompressedSecpTuple Ps) 0 = f x) :
    ∃ (neg : Bool) (C' : B2Circuit m 1),
      C'.size ≤ C.size ∧
      C'.linearGateCount ≤ C.linearGateCount ∧
      C'.nonlinearGateCount ≤ C.nonlinearGateCount ∧
      ∀ x : Fin m → Bool, C'.eval x 0 = xor neg (f x) := by
  let S := b2SimplifyProgram (b2CompressedBitSub m) C.program
  have hsound : ∀ x : Fin m → Bool, (S.env (C.outputs 0)).eval S.program x = f x := by
    intro x
    have h1 := b2SimplifyProgramOv_sound (b2CompressedBitSub m) (fun _ => none) C.program x
      (fun _ _ h => by cases h) (C.outputs 0)
    rw [b2CompressedBitSub_eval] at h1
    exact h1.trans (hcomp _ x rfl)
  cases hout : S.env (C.outputs 0) with
  | const c =>
      exfalso
      obtain ⟨x, y, hxy⟩ := hnc
      have hx := hsound x; rw [hout] at hx
      have hy := hsound y; rw [hout] at hy
      exact hxy (hx.symm.trans hy)
  | wire neg w =>
      refine ⟨neg, ⟨S.size, S.program, fun _ => w⟩, ?_, ?_, ?_, ?_⟩
      · have h := b2SimplifyProgramOv_size_add_eliminated (b2CompressedBitSub m) (fun _ => none) C.program
        change S.size + S.eliminated.card = C.size at h
        change S.size ≤ C.size; omega
      · have h := b2SimplifyProgramOv_linear_add_eliminated (b2CompressedBitSub m) (fun _ => none) C.program
        change S.program.linearGateCount + _ = C.program.linearGateCount at h
        change S.program.linearGateCount ≤ C.program.linearGateCount; omega
      · have h := b2SimplifyProgramOv_nonlinear_add_eliminated (b2CompressedBitSub m) (fun _ => none) C.program
        change S.program.nonlinearGateCount + _ = C.program.nonlinearGateCount at h
        change S.program.nonlinearGateCount ≤ C.program.nonlinearGateCount; omega
      · intro x
        have h1 := hsound x; rw [hout] at h1
        simp only [B2SymWire.eval] at h1
        change S.program.trace x w = xor neg (f x)
        exact (bool_xor_eq_iff neg (S.program.trace x w) (f x)).mp h1

/-- **Unconditional Compressed `m`-Point `secp256k1` Summation (`dlog % 3 = 0`) `2m - 3` Full-`B_2` Floor:**
Every full-16-gate `B2Circuit (m * 257) 1` reading `m` compressed 257-bit `secp256k1` public keys
and deciding `dlog_G (P₁ + ... + P_m) % 3 = 0` requires at least **`2 * m - 3`** `B_2` gates! -/
theorem secp256k1_compressed_iterAdd_mod3_b2_size_ge_2m_minus_3 {m : ℕ}
    (hm2 : 2 ≤ m) (hmn : m < Secp256k1.n)
    (C : B2Circuit (m * 257) 1)
    (hcomp : ∀ Ps : Fin m → Secp256k1.Subgroup,
      C.eval (encodeCompressedSecpTuple Ps) 0 = decide (secpDlog (secpIterAdd m Ps) % 3 = 0)) :
    2 * m - 3 ≤ C.size := by
  have hnc : ∃ x y : Fin m → Bool, mod3Fn m 0 x ≠ mod3Fn m 0 y :=
    (mod3Fn_hasInductiveQ23 hm2 0).nonconst
  obtain ⟨neg, C', hsz, _, _, hC'⟩ :=
    b2_compressed_secp_pullback C (f := mod3Fn m 0) hnc fun Ps x hPs => by
      subst hPs
      rw [hcomp, secpDlog_iterAdd_mod3_eq_mod3Fn hmn x]
  exact le_trans (mod3_b2_size_ge_2n_minus_3 hm2 0 neg C' hC') hsz

/-! ## Part 3: Breaking Strictly Past `2n` in Full `B_2` -/

/-! ### 3A. Subspace Gate Elimination `2.5n - 3d` on Affine Dispersers & `2.5n - O(log n)` Existence -/

/-- Symbolic input map fixing coordinate `i₀` to `.const a` while leaving all other coordinates
in place (staying in `Fin n` so `inputSupport` subsets compare directly!). -/
def b2FixOneInMap {n : ℕ} (i₀ : Fin n) (a : Bool) : Fin n → B2SymWire n 0 :=
  fun k => if k = i₀ then .const a else .wire false (.input k)

theorem b2FixOneInMap_self {n : ℕ} (i₀ : Fin n) (a : Bool) :
    b2FixOneInMap i₀ a i₀ = .const a := by
  simp [b2FixOneInMap]

theorem b2FixOneInMap_eval {n : ℕ} (i₀ : Fin n) (a : Bool) (x : Fin n → Bool) (hx : x i₀ = a) :
    (fun k => (b2FixOneInMap i₀ a k).eval .empty x) = x := by
  funext k
  unfold b2FixOneInMap
  split_ifs with hk
  · subst hk; simp [B2SymWire.eval, hx]
  · simp [B2SymWire.eval]

/-- Under `b2FixOneInMap i₀ a`, `b2SimplifyProgramOv` NEVER introduces new input wires and ALWAYS
removes `i₀` from every wire's support! -/
theorem b2SimplifyProgramOv_fixOne_support_subset {n : ℕ} (i₀ : Fin n) (a : Bool) :
    ∀ {g : ℕ} (gateOv : Fin g → Option Bool) (P : B2Program n g) (w : B2Wire n g),
      ((b2SimplifyProgramOv (b2FixOneInMap i₀ a) gateOv P).env w).support
        (b2SimplifyProgramOv (b2FixOneInMap i₀ a) gateOv P).program ⊆
        (P.wireSupport w).erase i₀
  | 0, _, .empty, .input k => by
      simp only [b2SimplifyProgramOv, b2FixOneInMap, B2Program.wireSupport]
      split_ifs with hk
      · subst hk; simp [B2SymWire.support]
      · intro t ht
        simp only [B2SymWire.support, B2Program.wireSupport, Finset.mem_singleton] at ht
        subst ht
        exact Finset.mem_erase.mpr ⟨hk, Finset.mem_singleton_self _⟩
  | 0, _, .empty, .gate u => Fin.elim0 u
  | g + 1, gateOv, .gate prev line, w => by
      have ih := b2SimplifyProgramOv_fixOne_support_subset i₀ a (fun v => gateOv v.castSucc) prev
      rw [b2SimplifyProgramOv]
      set prevS := b2SimplifyProgramOv (b2FixOneInMap i₀ a) (fun v => gateOv v.castSucc) prev
      have hsymU : ∀ (f : Bool → Bool) (w' : B2Wire n prevS.size),
          (b2SymUnary f w').support prevS.program ⊆ prevS.program.wireSupport w' := by
        intro f w'; unfold b2SymUnary; split_ifs <;> simp [B2SymWire.support]
      have hunion_erase : (prev.wireSupport line.left).erase i₀ ∪
          (prev.wireSupport line.right).erase i₀ =
          (prev.wireSupport line.left ∪ prev.wireSupport line.right).erase i₀ := by
        ext t; simp only [Finset.mem_union, Finset.mem_erase]; tauto
      cases hOv : gateOv (Fin.last g) with
      | some b =>
          dsimp only
          cases w with
          | input k => exact ih (.input k)
          | gate u =>
              cases u using Fin.lastCases with
              | last => simp [B2SymWire.support]
              | cast u' => simpa using ih (.gate u')
      | none =>
          dsimp only
          cases hsg : b2SimplifyGate prevS.env line with
          | elim val =>
              dsimp only
              cases w with
              | input k => exact ih (.input k)
              | gate u =>
                  cases u using Fin.lastCases with
                  | last =>
                      have hsub_val : val.support prevS.program ⊆
                          (prevS.env line.left).support prevS.program ∪
                          (prevS.env line.right).support prevS.program := by
                        unfold b2SimplifyGate at hsg
                        cases h1 : prevS.env line.left with
                        | const c₁ =>
                            cases h2 : prevS.env line.right with
                            | const c₂ =>
                                simp only [h1, h2, B2SimplifyGateResult.elim.injEq] at hsg
                                subst hsg; simp [B2SymWire.support]
                            | wire neg₂ w₂ =>
                                simp only [h1, h2, B2SimplifyGateResult.elim.injEq] at hsg
                                subst hsg
                                exact (hsymU _ w₂).trans (by simp [B2SymWire.support])
                        | wire neg₁ w₁ =>
                            cases h2 : prevS.env line.right with
                            | const c₂ =>
                                simp only [h1, h2, B2SimplifyGateResult.elim.injEq] at hsg
                                subst hsg
                                exact (hsymU _ w₁).trans (by simp [B2SymWire.support])
                            | wire neg₂ w₂ =>
                                simp only [h1, h2] at hsg
                                split_ifs at hsg with hweq hdep2 hdep1
                                · injection hsg with hv; subst hv
                                  exact (hsymU _ w₁).trans (by simp [B2SymWire.support])
                                · injection hsg with hv; subst hv
                                  exact (hsymU _ w₁).trans (by simp [B2SymWire.support])
                                · injection hsg with hv; subst hv
                                  exact (hsymU _ w₂).trans (by simp [B2SymWire.support])
                      simp only [b2WireLastCases_gate_last]
                      change val.support prevS.program ⊆ ((prev.gate line).gateSupport (Fin.last g)).erase i₀
                      rw [B2Program.gateSupport_gate_last, ← hunion_erase]
                      exact hsub_val.trans (Finset.union_subset_union (ih line.left) (ih line.right))
                  | cast u' => simpa using ih (.gate u')
          | keep line' =>
              dsimp only
              have hspec := b2SimplifyGate_keep_spec prevS.env line line' hsg
              cases w with
              | input k =>
                  simp only [b2WireLastCases_input, B2SymWire.support_castSucc]
                  exact ih (.input k)
              | gate u =>
                  cases u using Fin.lastCases with
                  | last =>
                      rcases hspec.2.2.2.2 with ⟨neg₁, neg₂, hl, hr, _⟩
                      have h1 := ih line.left; rw [hl] at h1
                      have h2 := ih line.right; rw [hr] at h2
                      simp only [b2WireLastCases_gate_last, B2SymWire.support]
                      change (prevS.program.gate line').gateSupport (Fin.last prevS.size) ⊆
                        ((prev.gate line).gateSupport (Fin.last g)).erase i₀
                      rw [B2Program.gateSupport_gate_last, B2Program.gateSupport_gate_last, ← hunion_erase]
                      exact Finset.union_subset_union h1 h2
                  | cast u' =>
                      simp only [b2WireLastCases_gate_castSucc, B2SymWire.support_castSucc]
                      simpa using ih (.gate u')

/-- Replacing gate `u` by `⟨op', l', r'⟩` whose arguments lie inside `P.gateSupport u` never grows
any wire's support. -/
theorem B2Program.wireSupport_subset_of_lines_replace {n g : ℕ}
    (P Q : B2Program n g) (u : Fin g) (op' : B2Op) (l' r' : B2Wire n g)
    (hu : Q.lines u = ⟨op', l', r'⟩)
    (hne : ∀ v : Fin g, v ≠ u → Q.lines v = P.lines v)
    (hsupp : P.wireSupport l' ∪ P.wireSupport r' ⊆ P.gateSupport u) :
    ∀ w : B2Wire n g, Q.wireSupport w ⊆ P.wireSupport w := by
  have hgates : ∀ (idx : ℕ) (hidx : idx < g),
      Q.gateSupport ⟨idx, hidx⟩ ⊆ P.gateSupport ⟨idx, hidx⟩ := by
    intro idx
    induction idx using Nat.strong_induction_on with
    | ind idx ih =>
        intro hidx
        let v : Fin g := ⟨idx, hidx⟩
        have htr : ∀ w : B2Wire n g, b2WireLt w v → Q.wireSupport w ⊆ P.wireSupport w := by
          intro w hw
          cases w with
          | input _ => exact Finset.Subset.rfl
          | gate a => exact ih a.val hw a.isLt
        rw [Q.gateSupport_eq_lines v]
        have hl := htr _ (Q.lines_left_lt v)
        have hr := htr _ (Q.lines_right_lt v)
        by_cases hvu : v = u
        · subst hvu
          rw [hu] at hl hr ⊢
          exact (Finset.union_subset_union hl hr).trans hsupp
        · rw [P.gateSupport_eq_lines v, hne v hvu]
          rw [hne v hvu] at hl hr
          exact Finset.union_subset_union hl hr
  intro w
  cases w with
  | input _ => exact Finset.Subset.rfl
  | gate v => exact hgates v.val v.isLt

/-- If a `B2Program` has no dead gates with respect to output wire `out`, then EVERY gate's backward
cone is contained in `P.wireSupport out`. -/
theorem B2Program.gateSupport_subset_output_of_no_dead {n g : ℕ}
    (P : B2Program n g) (out : B2Wire n g)
    (hused : ∀ u : Fin g, out = .gate u ∨
      ∃ v : Fin g, (P.lines v).left = .gate u ∨ (P.lines v).right = .gate u) :
    ∀ u : Fin g, P.gateSupport u ⊆ P.wireSupport out := by
  have hgo : ∀ (d : ℕ) (u : Fin g), g - u.val = d → P.gateSupport u ⊆ P.wireSupport out := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
        intro u hd
        rcases hused u with hout | ⟨v, hv⟩
        · rw [hout]; exact Finset.Subset.rfl
        · have huv : u.val < v.val := by
            rcases hv with hl | hr
            · have h := P.lines_left_lt v; rw [hl] at h; exact h
            · have h := P.lines_right_lt v; rw [hr] at h; exact h
          have hsub1 : P.gateSupport u ⊆ P.gateSupport v := by
            rw [P.gateSupport_eq_lines v]
            rcases hv with hl | hr
            · rw [hl]; exact Finset.subset_union_left
            · rw [hr]; exact Finset.subset_union_right
          have hsub2 : P.gateSupport v ⊆ P.wireSupport out :=
            ih (g - v.val) (by have := v.isLt; omega) v rfl
          exact hsub1.trans hsub2
  intro u
  exact hgo (g - u.val) u rfl

/-- Map `Bool` to `ZMod 2`. -/
def boolToZ2 (b : Bool) : ZMod 2 := if b then 1 else 0

/-- Map `ZMod 2` to `Bool`. -/
def z2ToBool (z : ZMod 2) : Bool := decide (z = 1)

@[simp] theorem z2ToBool_boolToZ2 (b : Bool) : z2ToBool (boolToZ2 b) = b := by
  cases b <;> decide

@[simp] theorem boolToZ2_z2ToBool (z : ZMod 2) : boolToZ2 (z2ToBool z) = z := by
  fin_cases z
  · rfl
  · rfl

theorem boolToZ2_xor (a b : Bool) : boolToZ2 (xor a b) = boolToZ2 a + boolToZ2 b := by
  cases a <;> cases b <;> decide

theorem z2ToBool_add (a b : ZMod 2) : z2ToBool (a + b) = xor (z2ToBool a) (z2ToBool b) := by
  fin_cases a <;> fin_cases b <;> decide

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

/-- Evaluate an affine linear form `x ↦ z2ToBool (c + ℓ (boolVecToZ2 x))`. -/
def affineEval {n : ℕ} (c : ZMod 2) (ℓ : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (x : Fin n → Bool) : Bool :=
  z2ToBool (c + ℓ (boolVecToZ2 x))

/-- Wire index strictly below `bound` (always true for primary inputs). -/
def b2WireLtNat {n g : ℕ} (w : B2Wire n g) (bound : ℕ) : Prop :=
  match w with
  | .input _ => True
  | .gate v => v.val < bound

/-- Every wire strictly before the first `AND`-type gate computes an `𝔽_2`-affine linear form! -/
theorem b2_prefix_linear_affine {n g : ℕ} (P : B2Program n g) (bound : ℕ)
    (hlin : ∀ v : Fin g, v.val < bound → isLinearB2Op (P.lines v).op = true) :
    ∀ w : B2Wire n g, b2WireLtNat w bound →
      ∃ (c : ZMod 2) (ℓ : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2),
        ∀ x : Fin n → Bool, P.trace x w = affineEval c ℓ x := by
  have hgates : ∀ (idx : ℕ) (hidx : idx < g), idx < bound →
      ∃ (c : ZMod 2) (ℓ : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2),
        ∀ x : Fin n → Bool, P.eval x ⟨idx, hidx⟩ = affineEval c ℓ x := by
    intro idx
    induction idx using Nat.strong_induction_on with
    | ind idx ih =>
        intro hidx hlt
        let v : Fin g := ⟨idx, hidx⟩
        obtain ⟨c₀, hc₀⟩ := linear_eq_xor_const (hlin v hlt)
        have hw_aff : ∀ w : B2Wire n g, b2WireLt w v →
            ∃ (c : ZMod 2) (ℓ : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2),
              ∀ x : Fin n → Bool, P.trace x w = affineEval c ℓ x := by
          intro w hw
          cases w with
          | input i =>
              exact ⟨0, LinearMap.proj i, fun x => by
                simp [affineEval, boolVecToZ2]⟩
          | gate a =>
              exact ih a.val hw a.isLt (lt_trans hw hlt)
        obtain ⟨c₁, ℓ₁, h₁⟩ := hw_aff _ (P.lines_left_lt v)
        obtain ⟨c₂, ℓ₂, h₂⟩ := hw_aff _ (P.lines_right_lt v)
        refine ⟨boolToZ2 c₀ + c₁ + c₂, ℓ₁ + ℓ₂, fun x => ?_⟩
        rw [P.eval_eq_lines x v, hc₀, h₁ x, h₂ x]
        unfold affineEval
        rw [LinearMap.add_apply]
        have hadd : boolToZ2 c₀ + c₁ + c₂ + (ℓ₁ (boolVecToZ2 x) + ℓ₂ (boolVecToZ2 x)) =
            boolToZ2 c₀ + ((c₁ + ℓ₁ (boolVecToZ2 x)) + (c₂ + ℓ₂ (boolVecToZ2 x))) := by ring
        rw [hadd]
        simp only [z2ToBool_add, z2ToBool_boolToZ2]
  intro w hw
  cases w with
  | input i => exact ⟨0, LinearMap.proj i, fun x => by simp [affineEval, boolVecToZ2]⟩
  | gate v => exact hgates v.val v.isLt hw

/-- Restricting an affine subspace `Aff(x₀, W)` by an affine linear form `(c, ℓ)` either finds it
already constant on `Aff(x₀, W)`, OR produces a codimension-`1` affine subspace `Aff(x₀', W')`
where `affineEval c ℓ` equals any chosen constant `a : Bool`! -/
theorem affine_restrict_hyperplane {n : ℕ}
    (x₀ : Fin n → ZMod 2) (W : Submodule (ZMod 2) (Fin n → ZMod 2))
    (c : ZMod 2) (ℓ : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2) :
    (∃ val : Bool, ∀ x, inAff x₀ W x → affineEval c ℓ x = val) ∨
    ∀ a : Bool, ∃ (x₀' : Fin n → ZMod 2) (W' : Submodule (ZMod 2) (Fin n → ZMod 2)),
      Module.finrank (ZMod 2) W' + 1 = Module.finrank (ZMod 2) W ∧
      (∀ x, inAff x₀' W' x → inAff x₀ W x ∧ affineEval c ℓ x = a) := by
  by_cases hzero : ∀ w ∈ W, ℓ w = 0
  · left
    refine ⟨affineEval c ℓ (z2VecToBool x₀), fun x hx => ?_⟩
    unfold affineEval
    have hdiff : boolVecToZ2 x = x₀ + (boolVecToZ2 x - x₀) := by abel
    rw [hdiff, map_add, hzero _ hx, add_zero, boolVecToZ2_z2VecToBool]
  · right
    push Not at hzero
    obtain ⟨w₀, hw₀W, hw₀_ne⟩ := hzero
    have hw₀_one : ℓ w₀ = 1 := by
      have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := fun z => by
        fin_cases z
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases h01 (ℓ w₀) with h0 | h1
      · exact absurd h0 hw₀_ne
      · exact h1
    let ℓW : W →ₗ[ZMod 2] ZMod 2 := ℓ.comp W.subtype
    have hsurj : LinearMap.range ℓW = ⊤ := by
      rw [eq_top_iff]
      intro z _
      refine ⟨z • ⟨w₀, hw₀W⟩, ?_⟩
      simp [ℓW, map_smul, hw₀_one]
    have hrk := LinearMap.finrank_range_add_finrank_ker ℓW
    rw [hsurj, finrank_top, Module.finrank_self] at hrk
    let W' : Submodule (ZMod 2) (Fin n → ZMod 2) := W ⊓ LinearMap.ker ℓ
    have hW'_eq : (LinearMap.ker ℓW).map W.subtype = W' := by
      ext v
      simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype, Submodule.mem_inf,
        W', ℓW, LinearMap.comp_apply]
      constructor
      · rintro ⟨⟨u, huW⟩, hu0, rfl⟩; exact ⟨huW, hu0⟩
      · rintro ⟨hvW, hv0⟩; exact ⟨⟨v, hvW⟩, hv0, rfl⟩
    have hW'_finrank : Module.finrank (ZMod 2) W' = Module.finrank (ZMod 2) (LinearMap.ker ℓW) := by
      rw [← hW'_eq]
      exact (Submodule.equivMapOfInjective W.subtype Subtype.val_injective (LinearMap.ker ℓW)).finrank_eq.symm
    intro a
    let x₀' : Fin n → ZMod 2 :=
      if affineEval c ℓ (z2VecToBool x₀) = a then x₀ else x₀ + w₀
    refine ⟨x₀', W', by omega, fun x hx => ?_⟩
    have hxW' : boolVecToZ2 x - x₀' ∈ W ∧ ℓ (boolVecToZ2 x - x₀') = 0 := by
      simpa [inAff, W', Submodule.mem_inf, LinearMap.mem_ker] using hx
    have hx₀'_diff : x₀' - x₀ ∈ W := by
      dsimp only [x₀']
      split_ifs
      · rw [sub_self]; exact W.zero_mem
      · rw [add_sub_cancel_left]; exact hw₀W
    constructor
    · unfold inAff
      have hdecomp : boolVecToZ2 x - x₀ = (boolVecToZ2 x - x₀') + (x₀' - x₀) := by abel
      rw [hdecomp]
      exact W.add_mem hxW'.1 hx₀'_diff
    · unfold affineEval
      have h1 : ℓ (boolVecToZ2 x) = ℓ x₀' := by
        have hsub : ℓ (boolVecToZ2 x) - ℓ x₀' = 0 := by
          rw [← map_sub]; exact hxW'.2
        exact sub_eq_zero.mp hsub
      rw [h1]
      dsimp only [x₀']
      split_ifs with h0
      · simpa [affineEval] using h0
      · rw [map_add, hw₀_one]
        have hbase : z2ToBool (c + ℓ x₀) ≠ a := by simpa [affineEval] using h0
        have hstep : z2ToBool (c + (ℓ x₀ + 1)) = !(z2ToBool (c + ℓ x₀)) := by
          have : c + (ℓ x₀ + 1) = (c + ℓ x₀) + 1 := by ring
          rw [this, z2ToBool_add]
          cases z2ToBool (c + ℓ x₀) <;> decide
        rw [hstep]
        cases ha : a <;> cases hz : z2ToBool (c + ℓ x₀) <;> simp_all

/-- **Main Potential Induction for Full-`B_2` Subspace Gate Elimination:**
For any `d`-dimensional affine disperser `f` and any affine subspace `Aff(x₀, W)` with
`d ≤ finrank W`, every `B2Circuit n 1` computing `xor b (f x)` on `Aff(x₀, W)` satisfies:
**`6 * finrank W + 1 ≤ 2 * C.size + C.inputSupport.card + 6 * d`**! -/
theorem affineDisperser_subspace_potential {n d : ℕ} {f : (Fin n → Bool) → Bool}
    (hf : IsAffineDisperser f d) :
    ∀ (m : ℕ), d ≤ m →
      ∀ (s : ℕ) (x₀ : Fin n → ZMod 2) (W : Submodule (ZMod 2) (Fin n → ZMod 2)),
        Module.finrank (ZMod 2) W = m →
        ∀ (b : Bool) (C : B2Circuit n 1),
          C.size = s →
          (∀ x, inAff x₀ W x → C.eval x 0 = xor b (f x)) →
          6 * m + 1 ≤ 2 * C.size + C.inputSupport.card + 6 * d := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih_m =>
      intro hdm s
      induction s using Nat.strong_induction_on with
      | ind s ih_s =>
          intro x₀ W hW b C hCsize hcomp
          by_cases hmd : m = d
          · -- Base case `m = d`: `f` is non-constant on `Aff(x₀, W)`, so `1 ≤ C.inputSupport.card`.
            subst hmd
            have hcard_pos : 1 ≤ C.inputSupport.card := by
              by_contra h0
              have hemp : C.inputSupport = ∅ := Finset.card_eq_zero.mp (by omega)
              obtain ⟨x, y, hx, hy, hne⟩ := hf x₀ W (by omega)
              have hev : C.eval x = C.eval y := C.dependsOn_eval fun i hi => by
                rw [hemp] at hi; exact absurd hi (Finset.notMem_empty i)
              have h0eq := congrFun hev 0
              rw [hcomp x hx, hcomp y hy] at h0eq
              exact hne (bool_xor_inj h0eq)
            omega
          · -- Inductive step `d < m`, so `m = m' + 1` with `d ≤ m'`.
            have hdm1 : d ≤ m - 1 := by omega
            have hm_pos : 0 < m := by omega
            have hn_pos : 0 < n := by
              by_contra hn0
              have h0 : n = 0 := by omega
              subst h0
              have hle : Module.finrank (ZMod 2) W ≤ Module.finrank (ZMod 2) (Fin 0 → ZMod 2) :=
                Submodule.finrank_le W
              have htop : Module.finrank (ZMod 2) (Fin 0 → ZMod 2) = 0 := by simp
              omega
            -- First normalize `C` once into `C₀` (with `C₀.size ≤ C.size`, `C₀.inputSupport ⊆ C.inputSupport`,
            -- and every gate essential with `left ≠ right`); proving the bound for any normalized circuit `≤ s` suffices!
            suffices hgo_norm : ∀ (b : Bool) (C : B2Circuit n 1), C.size ≤ s →
                (∀ u : Fin C.size,
                  (C.program.lines u).left ≠ (C.program.lines u).right ∧
                  isEssentialB2Op (C.program.lines u).op = true) →
                (∀ x, inAff x₀ W x → C.eval x 0 = xor b (f x)) →
                6 * m + 1 ≤ 2 * C.size + C.inputSupport.card + 6 * d by
              let S₀ := b2SimplifyProgram (idSymInMap n) C.program
              have hS₀_sound : ∀ x, inAff x₀ W x →
                  (S₀.env (C.outputs 0)).eval S₀.program x = xor b (f x) := by
                intro x hx
                have hin : (fun i => (idSymInMap n i).eval .empty x) = x := by
                  funext i; simp [idSymInMap, B2SymWire.eval]
                have h1 := b2SimplifyProgramOv_sound (idSymInMap n) (fun _ => none) C.program x
                  (fun _ _ h => by cases h) (C.outputs 0)
                rw [hin] at h1
                exact h1.trans (hcomp x hx)
              cases hout₀ : S₀.env (C.outputs 0) with
              | const c =>
                  exfalso
                  obtain ⟨x, y, hx, hy, hne⟩ := hf x₀ W (by omega)
                  have h1 := hS₀_sound x hx; rw [hout₀] at h1
                  have h2 := hS₀_sound y hy; rw [hout₀] at h2
                  exact hne (bool_xor_inj (h1.symm.trans h2))
              | wire neg₀ w₀ =>
                  let C₀ : B2Circuit n 1 := ⟨S₀.size, S₀.program, fun _ => w₀⟩
                  have hS₀_le : C₀.size ≤ C.size := by
                    have h1 := b2SimplifyProgramOv_size_add_eliminated (idSymInMap n) (fun _ => none) C.program
                    change C₀.size + S₀.eliminated.card = C.size at h1; omega
                  have hS₀_supp : C₀.inputSupport ⊆ C.inputSupport := by
                    have h1 := b2SimplifyProgramOv_id_support_subset (fun _ => none) C.program (C.outputs 0)
                    change (S₀.env (C.outputs 0)).support S₀.program ⊆ C.program.wireSupport (C.outputs 0) at h1
                    rw [hout₀] at h1
                    simpa [C₀, B2Circuit.inputSupport, B2SymWire.support] using h1
                  have hC₀_comp : ∀ x, inAff x₀ W x → C₀.eval x 0 = xor (xor b neg₀) (f x) := by
                    intro x hx
                    have h1 := hS₀_sound x hx; rw [hout₀] at h1
                    simp only [B2SymWire.eval] at h1
                    change S₀.program.trace x w₀ = xor (xor b neg₀) (f x)
                    have h2 := (bool_xor_eq_iff neg₀ (S₀.program.trace x w₀) _).mp h1
                    rw [h2]; cases b <;> cases neg₀ <;> cases f x <;> rfl
                  have hres := hgo_norm (xor b neg₀) C₀ (by omega)
                    (fun u => b2SimplifyProgramOv_normalized (idSymInMap n) (fun _ => none) C.program u)
                    hC₀_comp
                  have hcs : C₀.inputSupport.card ≤ C.inputSupport.card := Finset.card_le_card hS₀_supp
                  omega
            clear hCsize hcomp C b
            intro b C hCsize hnorm_all hcomp
            -- Helper to invoke the inner IH whenever we find a strictly smaller circuit with `S' ⊆ S`.
            have hsmaller : ∀ (b' : Bool) (C' : B2Circuit n 1),
                C'.size < C.size → C'.inputSupport ⊆ C.inputSupport →
                (∀ x, inAff x₀ W x → C'.eval x 0 = xor b' (f x)) →
                6 * m + 1 ≤ 2 * C.size + C.inputSupport.card + 6 * d := by
              intro b' C' hlt hsub hcomp'
              have hrec := ih_s C'.size (by omega) x₀ W hW b' C' rfl hcomp'
              have hcard : C'.inputSupport.card ≤ C.inputSupport.card := Finset.card_le_card hsub
              omega
            -- Helper to invoke the outer IH on a codimension-1 subspace `Aff(x₀', W')`.
            have hcodim1 : ∀ (x₀' : Fin n → ZMod 2) (W' : Submodule (ZMod 2) (Fin n → ZMod 2)),
                Module.finrank (ZMod 2) W' + 1 = m →
                ∀ (b' : Bool) (C' : B2Circuit n 1),
                  (∀ x, inAff x₀' W' x → C'.eval x 0 = xor b' (f x)) →
                  6 * (m - 1) + 1 ≤ 2 * C'.size + C'.inputSupport.card + 6 * d := by
              intro x₀' W' hW' b' C' hcomp'
              exact ih_m (m - 1) (by omega) hdm1 C'.size x₀' W' (by omega) b' C' rfl hcomp'
            -- Helper: simplifying with `idSymInMap n` and an optional valid override on `Aff(x₀, W)`.
            have hsimp_id_ov : ∀ (x₀' : Fin n → ZMod 2) (W' : Submodule (ZMod 2) (Fin n → ZMod 2)),
                (∀ x, inAff x₀' W' x → inAff x₀ W x) →
                d ≤ Module.finrank (ZMod 2) W' →
                ∀ (gateOv : Fin C.size → Option Bool),
                  (∀ x u c, inAff x₀' W' x → gateOv u = some c → C.program.eval x u = c) →
                  ∃ (b' : Bool) (C' : B2Circuit n 1),
                    C'.size + (b2SimplifyProgramOv (idSymInMap n) gateOv C.program).eliminated.card =
                      C.size ∧
                    C'.inputSupport ⊆ C.inputSupport ∧
                    ∀ x, inAff x₀' W' x → C'.eval x 0 = xor b' (f x) := by
              intro x₀' W' hsubAff hW'd gateOv hov
              let S := b2SimplifyProgramOv (idSymInMap n) gateOv C.program
              have hsound : ∀ x, inAff x₀' W' x →
                  (S.env (C.outputs 0)).eval S.program x = xor b (f x) := by
                intro x hx'
                have hin : (fun i => (idSymInMap n i).eval .empty x) = x := by
                  funext i; simp [idSymInMap, B2SymWire.eval]
                have h1 := b2SimplifyProgramOv_sound (idSymInMap n) gateOv C.program x
                  (fun u c hc => by rw [hin]; exact hov x u c hx' hc) (C.outputs 0)
                rw [hin] at h1
                exact h1.trans (hcomp x (hsubAff x hx'))
              cases hout : S.env (C.outputs 0) with
              | const c =>
                  exfalso
                  obtain ⟨x, y, hx, hy, hne⟩ := hf x₀' W' hW'd
                  have h1 := hsound x hx; rw [hout] at h1
                  have h2 := hsound y hy; rw [hout] at h2
                  exact hne (bool_xor_inj (h1.symm.trans h2))
              | wire neg w =>
                  refine ⟨xor b neg, ⟨S.size, S.program, fun _ => w⟩, ?_, ?_, ?_⟩
                  · exact b2SimplifyProgramOv_size_add_eliminated (idSymInMap n) gateOv C.program
                  · have hsub := b2SimplifyProgramOv_id_support_subset gateOv C.program (C.outputs 0)
                    rw [hout] at hsub
                    simpa [B2Circuit.inputSupport, B2SymWire.support] using hsub
                  · intro x hx'
                    have h1 := hsound x hx'; rw [hout] at h1
                    simp only [B2SymWire.eval] at h1
                    change S.program.trace x w = xor (xor b neg) (f x)
                    have h2 := (bool_xor_eq_iff neg (S.program.trace x w) _).mp h1
                    rw [h2]; cases b <;> cases neg <;> cases f x <;> rfl
            -- Helper: simplifying with `b2FixOneInMap i₀ a` on `Aff(x₀', W')` where `x i₀ = a`.
            have hsimp_fixOne : ∀ (x₀' : Fin n → ZMod 2) (W' : Submodule (ZMod 2) (Fin n → ZMod 2)),
                (∀ x, inAff x₀' W' x → inAff x₀ W x) →
                d ≤ Module.finrank (ZMod 2) W' →
                ∀ (i₀ : Fin n) (a : Bool),
                  (∀ x, inAff x₀' W' x → x i₀ = a) →
                  ∃ (b' : Bool) (C' : B2Circuit n 1),
                    C'.size + (b2SimplifyProgram (b2FixOneInMap i₀ a) C.program).eliminated.card =
                      C.size ∧
                    C'.inputSupport ⊆ (C.inputSupport).erase i₀ ∧
                    (∀ w, w = C.outputs 0 → C'.inputSupport =
                      ((b2SimplifyProgram (b2FixOneInMap i₀ a) C.program).env w).support
                        (b2SimplifyProgram (b2FixOneInMap i₀ a) C.program).program) ∧
                    ∀ x, inAff x₀' W' x → C'.eval x 0 = xor b' (f x) := by
              intro x₀' W' hsubAff hW'd i₀ a hfix
              let S := b2SimplifyProgram (b2FixOneInMap i₀ a) C.program
              have hsound : ∀ x, inAff x₀' W' x →
                  (S.env (C.outputs 0)).eval S.program x = xor b (f x) := by
                intro x hx'
                have hin := b2FixOneInMap_eval i₀ a x (hfix x hx')
                have h1 := b2SimplifyProgramOv_sound (b2FixOneInMap i₀ a) (fun _ => none) C.program x
                  (fun _ _ h => by cases h) (C.outputs 0)
                rw [hin] at h1
                exact h1.trans (hcomp x (hsubAff x hx'))
              cases hout : S.env (C.outputs 0) with
              | const c =>
                  exfalso
                  obtain ⟨x, y, hx, hy, hne⟩ := hf x₀' W' hW'd
                  have h1 := hsound x hx; rw [hout] at h1
                  have h2 := hsound y hy; rw [hout] at h2
                  exact hne (bool_xor_inj (h1.symm.trans h2))
              | wire neg w =>
                  refine ⟨xor b neg, ⟨S.size, S.program, fun _ => w⟩, ?_, ?_, ?_, ?_⟩
                  · exact b2SimplifyProgramOv_size_add_eliminated (b2FixOneInMap i₀ a) (fun _ => none) C.program
                  · have hsub := b2SimplifyProgramOv_fixOne_support_subset i₀ a (fun _ => none) C.program (C.outputs 0)
                    change (S.env (C.outputs 0)).support S.program ⊆ (C.program.wireSupport (C.outputs 0)).erase i₀ at hsub
                    rw [hout] at hsub
                    simpa [B2Circuit.inputSupport, B2SymWire.support] using hsub
                  · intro w₀ hw₀; subst hw₀
                    simp only [B2Circuit.inputSupport, Finset.univ_unique, Fin.default_eq_zero,
                      Finset.singleton_biUnion]
                    change S.program.wireSupport w = (S.env (C.outputs 0)).support S.program
                    rw [hout]; rfl
                  · intro x hx'
                    have h1 := hsound x hx'; rw [hout] at h1
                    simp only [B2SymWire.eval] at h1
                    change S.program.trace x w = xor (xor b neg) (f x)
                    have h2 := (bool_xor_eq_iff neg (S.program.trace x w) _).mp h1
                    rw [h2]; cases b <;> cases neg <;> cases f x <;> rfl
            -- P1: Assume no gate in `C` is dead (else `b2_exists_deleteDeadGate` shrinks `C.size`).
            by_cases hused : ∀ u : Fin C.size, C.outputs 0 = .gate u ∨
                ∃ v : Fin C.size, (C.program.lines v).left = .gate u ∨
                  (C.program.lines v).right = .gate u
            · -- `C` MUST contain at least one `AND`-type gate (else `C` is affine linear, constant on a hyperplane!).
                have hex_and : ∃ u : Fin C.size, isAndTypeB2Op (C.program.lines u).op = true := by
                  by_contra hno_and
                  push Not at hno_and
                  have hall_lin : ∀ v : Fin C.size, v.val < C.size →
                      isLinearB2Op (C.program.lines v).op = true := by
                    intro v _
                    rcases (isEssentialB2Op_iff_linear_or_andType _).mp (hnorm_all v).2 with hl | ha
                    · exact hl
                    · exact absurd ha (hno_and v)
                  have hw_lt : b2WireLtNat (C.outputs 0) C.size := by
                    cases C.outputs 0 with | input _ => trivial | gate v => exact v.isLt
                  obtain ⟨c, ℓ, haff⟩ := b2_prefix_linear_affine C.program C.size hall_lin (C.outputs 0) hw_lt
                  rcases affine_restrict_hyperplane x₀ W c ℓ with ⟨val, hconst⟩ | hhyp
                  · obtain ⟨x, y, hx, hy, hne⟩ := hf x₀ W (by omega)
                    have h1 : C.eval x 0 = val := (haff x).trans (hconst x hx)
                    have h2 : C.eval y 0 = val := (haff y).trans (hconst y hy)
                    rw [hcomp x hx] at h1; rw [hcomp y hy] at h2
                    exact hne (bool_xor_inj (h1.trans h2.symm))
                  · obtain ⟨x₀', W', hW', hfix⟩ := hhyp false
                    obtain ⟨x, y, hx, hy, hne⟩ := hf x₀' W' (by omega)
                    have h1 : C.eval x 0 = false := (haff x).trans (hfix x hx).2
                    have h2 : C.eval y 0 = false := (haff y).trans (hfix y hy).2
                    rw [hcomp x (hfix x hx).1] at h1; rw [hcomp y (hfix y hy).1] at h2
                    exact hne (bool_xor_inj (h1.trans h2.symm))
                -- Pick the topologically FIRST `AND`-type gate `A`!
                let andPred : ℕ → Prop := fun k => ∃ hk : k < C.size,
                  isAndTypeB2Op (C.program.lines ⟨k, hk⟩).op = true
                have hex_nat : ∃ k, andPred k := by
                  obtain ⟨u, hu⟩ := hex_and; exact ⟨u.val, u.isLt, hu⟩
                classical
                let kA := Nat.find hex_nat
                have hkA_spec : andPred kA := Nat.find_spec hex_nat
                obtain ⟨hkA_lt, hA_and⟩ := hkA_spec
                let A : Fin C.size := ⟨kA, hkA_lt⟩
                have hbefore_lin : ∀ v : Fin C.size, v.val < kA →
                    isLinearB2Op (C.program.lines v).op = true := by
                  intro v hv
                  rcases (isEssentialB2Op_iff_linear_or_andType _).mp (hnorm_all v).2 with hl | ha
                  · exact hl
                  · exact absurd ⟨v.isLt, ha⟩ (Nat.find_min hex_nat hv)
                -- Both inputs `w₁ = left A` and `w₂ = right A` compute affine linear forms!
                have hw₁_lt : b2WireLtNat (C.program.lines A).left kA := by
                  have h := C.program.lines_left_lt A
                  cases hw : (C.program.lines A).left with
                  | input _ => trivial
                  | gate v => rw [hw] at h; exact h
                have hw₂_lt : b2WireLtNat (C.program.lines A).right kA := by
                  have h := C.program.lines_right_lt A
                  cases hw : (C.program.lines A).right with
                  | input _ => trivial
                  | gate v => rw [hw] at h; exact h
                obtain ⟨c₁, ℓ₁, hL₁⟩ := b2_prefix_linear_affine C.program kA hbefore_lin _ hw₁_lt
                obtain ⟨c₂, ℓ₂, hL₂⟩ := b2_prefix_linear_affine C.program kA hbefore_lin _ hw₂_lt
                -- Helper: if ANY wire `w` is constant `val` on `Aff(x₀, W)` and is read by `A`, then `C` shrinks!
                have hshrink_of_const_wire : ∀ (w : B2Wire n C.size) (val : Bool),
                    ((C.program.lines A).left = w ∨ (C.program.lines A).right = w) →
                    (∀ x, inAff x₀ W x → C.program.trace x w = val) →
                    6 * m + 1 ≤ 2 * C.size + C.inputSupport.card + 6 * d := by
                  intro w val hread hcw
                  cases w with
                  | gate u =>
                      let gateOv : Fin C.size → Option Bool := fun v => if v = u then some val else none
                      obtain ⟨b', C', hsz', hsub', hcomp'⟩ :=
                        hsimp_id_ov x₀ W (fun _ h => h) (by omega) gateOv
                          (fun x v c hx hv => by
                            dsimp only [gateOv] at hv
                            split_ifs at hv with hvu
                            injection hv with hvc; subst hvu hvc; exact hcw x hx)
                      have hu_elim := (b2SimplifyProgramOv_of_override (idSymInMap n) gateOv
                        C.program u val (by simp [gateOv])).1
                      have hpos : 1 ≤ (b2SimplifyProgramOv (idSymInMap n) gateOv C.program).eliminated.card :=
                        Finset.card_pos.mpr ⟨u, hu_elim⟩
                      exact hsmaller b' C' (by omega) hsub' hcomp'
                  | input i =>
                      obtain ⟨b', C', hsz', hsub', _, hcomp'⟩ :=
                        hsimp_fixOne x₀ W (fun _ h => h) (by omega) i val hcw
                      have hi_const := b2SimplifyProgramOv_env_input_const (b2FixOneInMap i val)
                        i val (b2FixOneInMap_self i val) (fun _ => none) C.program
                      have hA_elim : A ∈ (b2SimplifyProgram (b2FixOneInMap i val) C.program).eliminated := by
                        apply b2SimplifyProgramOv_elim_of_const_arg (b2FixOneInMap i val) (fun _ => none)
                          C.program A val
                        rcases hread with hl | hr
                        · left; rw [hl]; exact hi_const
                        · right; rw [hr]; exact hi_const
                      have hpos : 1 ≤ (b2SimplifyProgram (b2FixOneInMap i val) C.program).eliminated.card :=
                        Finset.card_pos.mpr ⟨A, hA_elim⟩
                      exact hsmaller b' C' (by omega) (hsub'.trans (Finset.erase_subset i _)) hcomp'
                -- Check if `L₁` or `L₂` is constant on `Aff(x₀, W)`; otherwise BOTH admit codimension-1 hyperplanes!
                rcases affine_restrict_hyperplane x₀ W c₁ ℓ₁ with ⟨val₁, hconst₁⟩ | hhyp₁
                · exact hshrink_of_const_wire _ val₁ (Or.inl rfl) fun x hx => (hL₁ x).trans (hconst₁ x hx)
                · rcases affine_restrict_hyperplane x₀ W c₂ ℓ₂ with ⟨val₂, hconst₂⟩ | hhyp₂
                  · exact hshrink_of_const_wire _ val₂ (Or.inr rfl) fun x hx => (hL₂ x).trans (hconst₂ x hx)
                  · -- Get controlling values `(a₁, cL)` on left port and `(a₂, cR)` on right port of `A`!
                    obtain ⟨a₁, cL, hctrlL, _⟩ := andType_exists_controlling_left hA_and
                    obtain ⟨a₂, cR, hctrlR, _⟩ := andType_exists_controlling_right hA_and
                    -- `A` CANNOT be `C.outputs 0` (else `C.eval · 0 = cL` is constant on codim-1 hyperplane of dim `m-1 ≥ d`!).
                    have hA_not_out : C.outputs 0 ≠ .gate A := by
                      intro houtA
                      obtain ⟨x₀', W', hW', hfix⟩ := hhyp₁ a₁
                      obtain ⟨x, y, hx, hy, hne⟩ := hf x₀' W' (by omega)
                      have hev_c : ∀ z, inAff x₀' W' z → C.eval z 0 = cL := by
                        intro z hz
                        simp only [B2Circuit.eval, houtA, B2Program.trace_gate]
                        rw [C.program.eval_eq_lines z A, hL₁ z, (hfix z hz).2]
                        exact hctrlL _
                      have h1 := hev_c x hx; rw [hcomp x (hfix x hx).1] at h1
                      have h2 := hev_c y hy; rw [hcomp y (hfix y hy).1] at h2
                      exact hne (bool_xor_inj (h1.trans h2.symm))
                    -- Since `A` is not dead and not the output, `A` has at least one reader `h`!
                    have hex_h : ∃ h : Fin C.size,
                        (C.program.lines h).left = .gate A ∨ (C.program.lines h).right = .gate A := by
                      rcases hused A with houtA | hexh
                      · exact absurd houtA hA_not_out
                      · exact hexh
                    obtain ⟨h, hh_read⟩ := hex_h
                    have hA_lt_h : A.val < h.val := by
                      rcases hh_read with hl | hr
                      · have := C.program.lines_left_lt h; rw [hl] at this; exact this
                      · have := C.program.lines_right_lt h; rw [hr] at this; exact this
                    have hA_ne_h : A ≠ h := fun heq => Nat.ne_of_lt hA_lt_h (congrArg Fin.val heq)
                    -- Helper for eliminating 3 gates on a codim-1 subspace via `gateOv` or `fixOne`!
                    have hwin_left3 : ∀ (g1 g2 g3 : Fin C.size),
                        g1 ≠ g2 → g1 ≠ g3 → g2 ≠ g3 →
                        ∀ (x₀' : Fin n → ZMod 2) (W' : Submodule (ZMod 2) (Fin n → ZMod 2)),
                          Module.finrank (ZMod 2) W' + 1 = m →
                          (∀ x, inAff x₀' W' x → inAff x₀ W x ∧ C.program.trace x (C.program.lines A).left = a₁) →
                          (∀ (S : B2SimplifiedProgram n C.size n) (gateOv : Fin C.size → Option Bool),
                            S = (match (C.program.lines A).left with
                              | .gate u => b2SimplifyProgramOv (idSymInMap n)
                                  (fun v => if v = u then some a₁ else none) C.program
                              | .input i => b2SimplifyProgram (b2FixOneInMap i a₁) C.program) →
                            g1 ∈ S.eliminated → g2 ∈ S.eliminated → g3 ∈ S.eliminated →
                            6 * m + 1 ≤ 2 * C.size + C.inputSupport.card + 6 * d) := by
                      intro g1 g2 g3 h12 h13 h23 x₀' W' hW' hfix S _ hS hg1 hg2 hg3
                      have hcard3 : 3 ≤ S.eliminated.card := by
                        have hsub : ({g1, g2, g3} : Finset (Fin C.size)) ⊆ S.eliminated := by
                          intro v hv
                          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                          rcases hv with rfl | rfl | rfl <;> assumption
                        have hc : ({g1, g2, g3} : Finset (Fin C.size)).card = 3 := by
                          rw [Finset.card_insert_of_notMem, Finset.card_pair h23]
                          simp [h12, h13]
                        rw [← hc]; exact Finset.card_le_card hsub
                      cases hw : (C.program.lines A).left with
                      | gate u =>
                          rw [hw] at hS hfix
                          dsimp only at hS
                          let gateOv : Fin C.size → Option Bool := fun v => if v = u then some a₁ else none
                          obtain ⟨b', C', hsz', hsub', hcomp'⟩ :=
                            hsimp_id_ov x₀' W' (fun x hx => (hfix x hx).1) (by omega) gateOv
                              (fun x v c hx hv => by
                                dsimp only [gateOv] at hv
                                split_ifs at hv with hvu
                                injection hv with hvc; subst hvu hvc; exact (hfix x hx).2)
                          rw [← hS] at hsz'
                          have hrec := hcodim1 x₀' W' hW' b' C' hcomp'
                          have hcs : C'.inputSupport.card ≤ C.inputSupport.card := Finset.card_le_card hsub'
                          omega
                      | input i =>
                          rw [hw] at hS hfix
                          dsimp only at hS
                          obtain ⟨b', C', hsz', hsub', _, hcomp'⟩ :=
                            hsimp_fixOne x₀' W' (fun x hx => (hfix x hx).1) (by omega) i a₁
                              (fun x hx => (hfix x hx).2)
                          rw [← hS] at hsz'
                          have hrec := hcodim1 x₀' W' hW' b' C' hcomp'
                          have hcs : C'.inputSupport.card ≤ C.inputSupport.card :=
                            Finset.card_le_card (hsub'.trans (Finset.erase_subset i _))
                          omega
                    -- **CASE 1:** `A` has fan-out `≥ 2` (`∃ h₂ ≠ h` reading `.gate A`)!
                    by_cases hfan2 : ∃ h₂ : Fin C.size, h₂ ≠ h ∧
                        ((C.program.lines h₂).left = .gate A ∨ (C.program.lines h₂).right = .gate A)
                    · obtain ⟨h₂, hh₂_ne, hh₂_read⟩ := hfan2
                      have hA_lt_h₂ : A.val < h₂.val := by
                        rcases hh₂_read with hl | hr
                        · have := C.program.lines_left_lt h₂; rw [hl] at this; exact this
                        · have := C.program.lines_right_lt h₂; rw [hr] at this; exact this
                      have hA_ne_h₂ : A ≠ h₂ := fun heq => Nat.ne_of_lt hA_lt_h₂ (congrArg Fin.val heq)
                      obtain ⟨x₀', W', hW', hfix⟩ := hhyp₁ a₁
                      have hfix' : ∀ x, inAff x₀' W' x →
                          inAff x₀ W x ∧ C.program.trace x (C.program.lines A).left = a₁ :=
                        fun x hx => ⟨(hfix x hx).1, (hL₁ x).trans (hfix x hx).2⟩
                      cases hw₁ : (C.program.lines A).left with
                      | gate u =>
                          let gateOv : Fin C.size → Option Bool := fun v => if v = u then some a₁ else none
                          let S := b2SimplifyProgramOv (idSymInMap n) gateOv C.program
                          have hu_lt_A : u.val < A.val := by
                            have := C.program.lines_left_lt A; rw [hw₁] at this; exact this
                          have hA_ne_u : A ≠ u := fun heq => Nat.ne_of_lt hu_lt_A (congrArg Fin.val heq).symm
                          have hu_const : S.env (.gate u) = .const a₁ :=
                            (b2SimplifyProgramOv_of_override (idSymInMap n) gateOv C.program u a₁ (by simp [gateOv])).2
                          have hA_res : A ∈ S.eliminated ∧ S.env (.gate A) = .const cL :=
                            b2SimplifyProgramOv_const_of_controlling_left (idSymInMap n) gateOv C.program
                              A a₁ cL (by simp [gateOv, hA_ne_u]) hctrlL (by rw [hw₁]; exact hu_const)
                          have hh_elim : h ∈ S.eliminated := by
                            apply b2SimplifyProgramOv_elim_of_const_arg (idSymInMap n) gateOv C.program h cL
                            rcases hh_read with hl | hr
                            · left; rw [hl]; exact hA_res.2
                            · right; rw [hr]; exact hA_res.2
                          have hh₂_elim : h₂ ∈ S.eliminated := by
                            apply b2SimplifyProgramOv_elim_of_const_arg (idSymInMap n) gateOv C.program h₂ cL
                            rcases hh₂_read with hl | hr
                            · left; rw [hl]; exact hA_res.2
                            · right; rw [hr]; exact hA_res.2
                          exact hwin_left3 A h h₂ hA_ne_h hA_ne_h₂ hh₂_ne.symm x₀' W' (hW'.trans hW) hfix'
                            S gateOv (by rw [hw₁]) hA_res.1 hh_elim hh₂_elim
                      | input i =>
                          let S := b2SimplifyProgram (b2FixOneInMap i a₁) C.program
                          have hi_const : S.env (.input i) = .const a₁ :=
                            b2SimplifyProgramOv_env_input_const (b2FixOneInMap i a₁) i a₁
                              (b2FixOneInMap_self i a₁) (fun _ => none) C.program
                          have hA_res : A ∈ S.eliminated ∧ S.env (.gate A) = .const cL :=
                            b2SimplifyProgramOv_const_of_controlling_left (b2FixOneInMap i a₁) (fun _ => none)
                              C.program A a₁ cL rfl hctrlL (by rw [hw₁]; exact hi_const)
                          have hh_elim : h ∈ S.eliminated := by
                            apply b2SimplifyProgramOv_elim_of_const_arg (b2FixOneInMap i a₁) (fun _ => none)
                              C.program h cL
                            rcases hh_read with hl | hr
                            · left; rw [hl]; exact hA_res.2
                            · right; rw [hr]; exact hA_res.2
                          have hh₂_elim : h₂ ∈ S.eliminated := by
                            apply b2SimplifyProgramOv_elim_of_const_arg (b2FixOneInMap i a₁) (fun _ => none)
                              C.program h₂ cL
                            rcases hh₂_read with hl | hr
                            · left; rw [hl]; exact hA_res.2
                            · right; rw [hr]; exact hA_res.2
                          exact hwin_left3 A h h₂ hA_ne_h hA_ne_h₂ hh₂_ne.symm x₀' W' (hW'.trans hW) hfix'
                            S (fun _ => none) (by rw [hw₁]) hA_res.1 hh_elim hh₂_elim
                    · -- Now `h` is the UNIQUE reader of `A`!
                      push Not at hfan2
                      -- **CASE 2a:** `(C.program.lines A).left = .gate u` → override `u := a₁` kills `{u, A, h}`!
                      cases hw₁ : (C.program.lines A).left with
                      | gate u =>
                          obtain ⟨x₀', W', hW', hfix⟩ := hhyp₁ a₁
                          have hfix' : ∀ x, inAff x₀' W' x →
                              inAff x₀ W x ∧ C.program.trace x (C.program.lines A).left = a₁ :=
                            fun x hx => ⟨(hfix x hx).1, (hL₁ x).trans (hfix x hx).2⟩
                          let gateOv : Fin C.size → Option Bool := fun v => if v = u then some a₁ else none
                          let S := b2SimplifyProgramOv (idSymInMap n) gateOv C.program
                          have hu_lt_A : u.val < A.val := by
                            have := C.program.lines_left_lt A; rw [hw₁] at this; exact this
                          have hu_ne_A : u ≠ A := fun heq => Nat.ne_of_lt hu_lt_A (congrArg Fin.val heq)
                          have hu_ne_h : u ≠ h := fun heq => Nat.ne_of_lt (lt_trans hu_lt_A hA_lt_h) (congrArg Fin.val heq)
                          have hu_res := b2SimplifyProgramOv_of_override (idSymInMap n) gateOv C.program u a₁ (by simp [gateOv])
                          have hA_res := b2SimplifyProgramOv_const_of_controlling_left (idSymInMap n) gateOv C.program
                            A a₁ cL (by simp [gateOv, hu_ne_A.symm]) hctrlL (by rw [hw₁]; exact hu_res.2)
                          have hh_elim : h ∈ S.eliminated := by
                            apply b2SimplifyProgramOv_elim_of_const_arg (idSymInMap n) gateOv C.program h cL
                            rcases hh_read with hl | hr
                            · left; rw [hl]; exact hA_res.2
                            · right; rw [hr]; exact hA_res.2
                          exact hwin_left3 u A h hu_ne_A hu_ne_h hA_ne_h x₀' W' (hW'.trans hW) hfix'
                            S gateOv (by rw [hw₁]) hu_res.1 hA_res.1 hh_elim
                      | input i =>
                          -- **CASE 2b:** `(C.program.lines A).right = .gate u` → override `u := a₂` kills `{u, A, h}`!
                          cases hw₂ : (C.program.lines A).right with
                          | gate u =>
                              obtain ⟨x₀', W', hW', hfix⟩ := hhyp₂ a₂
                              let gateOv : Fin C.size → Option Bool := fun v => if v = u then some a₂ else none
                              let S := b2SimplifyProgramOv (idSymInMap n) gateOv C.program
                              have hu_lt_A : u.val < A.val := by
                                have := C.program.lines_right_lt A; rw [hw₂] at this; exact this
                              have hu_ne_A : u ≠ A := fun heq => Nat.ne_of_lt hu_lt_A (congrArg Fin.val heq)
                              have hu_ne_h : u ≠ h := fun heq => Nat.ne_of_lt (lt_trans hu_lt_A hA_lt_h) (congrArg Fin.val heq)
                              have hu_res := b2SimplifyProgramOv_of_override (idSymInMap n) gateOv C.program u a₂ (by simp [gateOv])
                              have hA_res := b2SimplifyProgramOv_const_of_controlling_right (idSymInMap n) gateOv C.program
                                A a₂ cR (by simp [gateOv, hu_ne_A.symm]) hctrlR (by rw [hw₂]; exact hu_res.2)
                              have hh_elim : h ∈ S.eliminated := by
                                apply b2SimplifyProgramOv_elim_of_const_arg (idSymInMap n) gateOv C.program h cR
                                rcases hh_read with hl | hr
                                · left; rw [hl]; exact hA_res.2
                                · right; rw [hr]; exact hA_res.2
                              have hcard3 : 3 ≤ S.eliminated.card := by
                                have hsub : ({u, A, h} : Finset (Fin C.size)) ⊆ S.eliminated := by
                                  intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                                  rcases hv with rfl | rfl | rfl
                                  · exact hu_res.1
                                  · exact hA_res.1
                                  · exact hh_elim
                                have hc : ({u, A, h} : Finset (Fin C.size)).card = 3 := by
                                  rw [Finset.card_insert_of_notMem, Finset.card_pair hA_ne_h]
                                  simp [hu_ne_A, hu_ne_h]
                                rw [← hc]; exact Finset.card_le_card hsub
                              obtain ⟨b', C', hsz', hsub', hcomp'⟩ :=
                                hsimp_id_ov x₀' W' (fun x hx => (hfix x hx).1) (by omega) gateOv
                                  (fun x v c hx hv => by
                                    dsimp only [gateOv] at hv
                                    split_ifs at hv with hvu
                                    injection hv with hvc; subst hvu hvc
                                    have h := (hL₂ x).trans (hfix x hx).2
                                    simpa [hw₂] using h)
                              have hrec := hcodim1 x₀' W' (hW'.trans hW) b' C' hcomp'
                              have hcs : C'.inputSupport.card ≤ C.inputSupport.card := Finset.card_le_card hsub'
                              change C'.size + S.eliminated.card = C.size at hsz'
                              omega
                          | input j =>
                              -- **CASE 3:** `A = op_A(x_i, x_j)` (`i ≠ j`), `h` is the UNIQUE reader of `A`!
                              have hij : i ≠ j := fun heq => (hnorm_all A).1 (by rw [hw₁, hw₂, heq])
                              -- First rule out `h` reading `.input i` or `.input j` (else collapse `A, h` into 1 gate!).
                              have hh_not_ij : (C.program.lines h).left ≠ .input i ∧
                                  (C.program.lines h).right ≠ .input i ∧
                                  (C.program.lines h).left ≠ .input j ∧
                                  (C.program.lines h).right ≠ .input j →
                                  6 * m + 1 ≤ 2 * C.size + C.inputSupport.card + 6 * d := by
                                intro hh_clean
                                -- Subcase 3a: another gate `g' ≠ A` reads `.input i` (so `g' ≠ h`!) → fix `x_i := a₁` kills `{A, g', h}`!
                                by_cases hex_gi : ∃ g' : Fin C.size, g' ≠ A ∧
                                    ((C.program.lines g').left = .input i ∨ (C.program.lines g').right = .input i)
                                · obtain ⟨g', hg'_ne_A, hg'_read⟩ := hex_gi
                                  have hg'_ne_h : g' ≠ h := by
                                    intro heq; subst heq
                                    rcases hg'_read with hl | hr
                                    · exact hh_clean.1 hl
                                    · exact hh_clean.2.1 hr
                                  obtain ⟨x₀', W', hW', hfix⟩ := hhyp₁ a₁
                                  have hfix' : ∀ x, inAff x₀' W' x →
                                      inAff x₀ W x ∧ C.program.trace x (C.program.lines A).left = a₁ :=
                                    fun x hx => ⟨(hfix x hx).1, (hL₁ x).trans (hfix x hx).2⟩
                                  let S := b2SimplifyProgram (b2FixOneInMap i a₁) C.program
                                  have hi_const : S.env (.input i) = .const a₁ :=
                                    b2SimplifyProgramOv_env_input_const (b2FixOneInMap i a₁) i a₁
                                      (b2FixOneInMap_self i a₁) (fun _ => none) C.program
                                  have hA_res := b2SimplifyProgramOv_const_of_controlling_left (b2FixOneInMap i a₁)
                                    (fun _ => none) C.program A a₁ cL rfl hctrlL (by rw [hw₁]; exact hi_const)
                                  have hg'_elim : g' ∈ S.eliminated := by
                                    apply b2SimplifyProgramOv_elim_of_const_arg (b2FixOneInMap i a₁) (fun _ => none)
                                      C.program g' a₁
                                    rcases hg'_read with hl | hr
                                    · left; rw [hl]; exact hi_const
                                    · right; rw [hr]; exact hi_const
                                  have hh_elim : h ∈ S.eliminated := by
                                    apply b2SimplifyProgramOv_elim_of_const_arg (b2FixOneInMap i a₁) (fun _ => none)
                                      C.program h cL
                                    rcases hh_read with hl | hr
                                    · left; rw [hl]; exact hA_res.2
                                    · right; rw [hr]; exact hA_res.2
                                  exact hwin_left3 A g' h hg'_ne_A.symm hA_ne_h hg'_ne_h x₀' W' (hW'.trans hW) hfix'
                                    S (fun _ => none) (by rw [hw₁]) hA_res.1 hg'_elim hh_elim
                                · -- Subcase 3b: another gate `g' ≠ A` reads `.input j` → fix `x_j := a₂` kills `{A, g', h}`!
                                  by_cases hex_gj : ∃ g' : Fin C.size, g' ≠ A ∧
                                      ((C.program.lines g').left = .input j ∨ (C.program.lines g').right = .input j)
                                  · obtain ⟨g', hg'_ne_A, hg'_read⟩ := hex_gj
                                    have hg'_ne_h : g' ≠ h := by
                                      intro heq; subst heq
                                      rcases hg'_read with hl | hr
                                      · exact hh_clean.2.2.1 hl
                                      · exact hh_clean.2.2.2 hr
                                    obtain ⟨x₀', W', hW', hfix⟩ := hhyp₂ a₂
                                    let S := b2SimplifyProgram (b2FixOneInMap j a₂) C.program
                                    have hj_const : S.env (.input j) = .const a₂ :=
                                      b2SimplifyProgramOv_env_input_const (b2FixOneInMap j a₂) j a₂
                                        (b2FixOneInMap_self j a₂) (fun _ => none) C.program
                                    have hA_res := b2SimplifyProgramOv_const_of_controlling_right (b2FixOneInMap j a₂)
                                      (fun _ => none) C.program A a₂ cR rfl hctrlR (by rw [hw₂]; exact hj_const)
                                    have hg'_elim : g' ∈ S.eliminated := by
                                      apply b2SimplifyProgramOv_elim_of_const_arg (b2FixOneInMap j a₂) (fun _ => none)
                                        C.program g' a₂
                                      rcases hg'_read with hl | hr
                                      · left; rw [hl]; exact hj_const
                                      · right; rw [hr]; exact hj_const
                                    have hh_elim : h ∈ S.eliminated := by
                                      apply b2SimplifyProgramOv_elim_of_const_arg (b2FixOneInMap j a₂) (fun _ => none)
                                        C.program h cR
                                      rcases hh_read with hl | hr
                                      · left; rw [hl]; exact hA_res.2
                                      · right; rw [hr]; exact hA_res.2
                                    have hcard3 : 3 ≤ S.eliminated.card := by
                                      have hsub : ({A, g', h} : Finset (Fin C.size)) ⊆ S.eliminated := by
                                        intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                                        rcases hv with rfl | rfl | rfl
                                        · exact hA_res.1
                                        · exact hg'_elim
                                        · exact hh_elim
                                      have hc : ({A, g', h} : Finset (Fin C.size)).card = 3 := by
                                        rw [Finset.card_insert_of_notMem, Finset.card_pair hg'_ne_h]
                                        simp [hg'_ne_A.symm, hA_ne_h]
                                      rw [← hc]; exact Finset.card_le_card hsub
                                    obtain ⟨b', C', hsz', hsub', _, hcomp'⟩ :=
                                      hsimp_fixOne x₀' W' (fun x hx => (hfix x hx).1) (by omega) j a₂
                                        (fun x hx => by have := (hL₂ x).trans (hfix x hx).2; simpa [hw₂] using this)
                                    have hrec := hcodim1 x₀' W' (hW'.trans hW) b' C' hcomp'
                                    have hcs : C'.inputSupport.card ≤ C.inputSupport.card :=
                                      Finset.card_le_card (hsub'.trans (Finset.erase_subset j _))
                                    change C'.size + S.eliminated.card = C.size at hsz'
                                    omega
                                  · -- **Subcase 3c (`fanout(x_i) = 1` AND `fanout(x_j) = 1` AND `fanout(A) = 1`):**
                                    -- Fix `x_i := a₁`! Kills `2` gates (`A, h`) AND removes BOTH `i` and `j` from `inputSupport`!
                                    push Not at hex_gj
                                    obtain ⟨x₀', W', hW', hfix⟩ := hhyp₁ a₁
                                    let S := b2SimplifyProgram (b2FixOneInMap i a₁) C.program
                                    have hi_const : S.env (.input i) = .const a₁ :=
                                      b2SimplifyProgramOv_env_input_const (b2FixOneInMap i a₁) i a₁
                                        (b2FixOneInMap_self i a₁) (fun _ => none) C.program
                                    have hA_res := b2SimplifyProgramOv_const_of_controlling_left (b2FixOneInMap i a₁)
                                      (fun _ => none) C.program A a₁ cL rfl hctrlL (by rw [hw₁]; exact hi_const)
                                    have hh_elim : h ∈ S.eliminated := by
                                      apply b2SimplifyProgramOv_elim_of_const_arg (b2FixOneInMap i a₁) (fun _ => none)
                                        C.program h cL
                                      rcases hh_read with hl | hr
                                      · left; rw [hl]; exact hA_res.2
                                      · right; rw [hr]; exact hA_res.2
                                    have hcard2 : 2 ≤ S.eliminated.card := by
                                      have hsub : ({A, h} : Finset (Fin C.size)) ⊆ S.eliminated := by
                                        intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                                        rcases hv with rfl | rfl
                                        · exact hA_res.1
                                        · exact hh_elim
                                      calc 2 = ({A, h} : Finset (Fin C.size)).card := (Finset.card_pair hA_ne_h).symm
                                        _ ≤ S.eliminated.card := Finset.card_le_card hsub
                                    obtain ⟨b', C', hsz', hsub', hC'supp, hcomp'⟩ :=
                                      hsimp_fixOne x₀' W' (fun x hx => (hfix x hx).1) (by omega) i a₁
                                        (fun x hx => by have := (hL₁ x).trans (hfix x hx).2; simpa [hw₁] using this)
                                    -- Show `C.outputs 0 ≠ .input j` (else `f` is linear `xor b (x j)`, constant on codim-1 hyperplane!).
                                    have hout_ne_j : C.outputs 0 ≠ .input j := by
                                      intro houtj
                                      obtain ⟨x₁', W₁', hW₁', hfix₁⟩ := hhyp₂ false
                                      obtain ⟨x, y, hx, hy, hne⟩ := hf x₁' W₁' (by omega)
                                      have hxj : ∀ z, inAff x₁' W₁' z → C.eval z 0 = false := by
                                        intro z hz
                                        have := (hL₂ z).trans (hfix₁ z hz).2
                                        simpa [B2Circuit.eval, houtj, hw₂] using this
                                      have h1 := hxj x hx; rw [hcomp x (hfix₁ x hx).1] at h1
                                      have h2 := hxj y hy; rw [hcomp y (hfix₁ y hy).1] at h2
                                      exact hne (bool_xor_inj (h1.trans h2.symm))
                                    -- Show `j ∉ C'.inputSupport` via `b2SimplifyProgramOv_not_mem_support_of_sole_const`!
                                    have hj_not_mem : j ∉ C'.inputSupport := by
                                      rw [hC'supp (C.outputs 0) rfl]
                                      apply b2SimplifyProgramOv_not_mem_support_of_sole_const
                                        (b2FixOneInMap i a₁) j
                                      · intro k hkj
                                        unfold b2FixOneInMap
                                        split_ifs
                                        · simp [B2SymWire.support]
                                        · simp [B2SymWire.support, B2Program.wireSupport, hkj.symm]
                                      · intro u hu
                                        by_cases huA : u = A
                                        · subst huA; exact ⟨cL, hA_res.2⟩
                                        · exfalso
                                          rcases hu with hl | hr
                                          · exact (hex_gj u huA).1 hl
                                          · exact (hex_gj u huA).2 hr
                                      · exact hout_ne_j
                                    -- Show `{i, j} ⊆ C.inputSupport` because `C` has no dead gates!
                                    have hA_supp_sub : C.program.gateSupport A ⊆ C.inputSupport := by
                                      have h1 := C.program.gateSupport_subset_output_of_no_dead (C.outputs 0) hused A
                                      simpa [B2Circuit.inputSupport] using h1
                                    have hi_mem : i ∈ C.inputSupport := by
                                      apply hA_supp_sub
                                      rw [C.program.gateSupport_eq_lines A, hw₁]
                                      simp [B2Program.wireSupport]
                                    have hj_mem : j ∈ C.inputSupport := by
                                      apply hA_supp_sub
                                      rw [C.program.gateSupport_eq_lines A, hw₂]
                                      simp [B2Program.wireSupport]
                                    have hsub_ij : C'.inputSupport ⊆ (C.inputSupport.erase i).erase j := by
                                      intro t ht
                                      exact Finset.mem_erase.mpr ⟨fun h => hj_not_mem (h ▸ ht), hsub' ht⟩
                                    have hcard_drop2 : C'.inputSupport.card + 2 ≤ C.inputSupport.card := by
                                      have h1 : C'.inputSupport.card ≤ ((C.inputSupport.erase i).erase j).card :=
                                        Finset.card_le_card hsub_ij
                                      have h2 : ((C.inputSupport.erase i).erase j).card + 1 =
                                          (C.inputSupport.erase i).card :=
                                        Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hij.symm, hj_mem⟩)
                                      have h3 : (C.inputSupport.erase i).card + 1 = C.inputSupport.card :=
                                        Finset.card_erase_add_one hi_mem
                                      omega
                                    have hrec := hcodim1 x₀' W' (hW'.trans hW) b' C' hcomp'
                                    change C'.size + S.eliminated.card = C.size at hsz'
                                    omega
                              -- Now check if `h` reads `.input i` or `.input j`; if so, collapse `h` into 1 gate on `(x_i, x_j)` and delete dead `A`!
                              by_cases hclean : (C.program.lines h).left ≠ .input i ∧
                                  (C.program.lines h).right ≠ .input i ∧
                                  (C.program.lines h).left ≠ .input j ∧
                                  (C.program.lines h).right ≠ .input j
                              · exact hh_not_ij hclean
                              · -- `h` reads `.gate A` AND one of `{.input i, .input j}`!
                                have hpair : ∃ op' : B2Op, ∀ x : Fin n → Bool,
                                    op' (x i) (x j) = C.program.eval x h := by
                                  have hA_ev : ∀ x, C.program.eval x A =
                                      (C.program.lines A).op (x i) (x j) := fun x => by
                                    rw [C.program.eval_eq_lines x A, hw₁, hw₂]; rfl
                                  rcases hh_read with hhl | hhr
                                  · have hhr_in : (C.program.lines h).right = .input i ∨
                                        (C.program.lines h).right = .input j := by
                                      by_contra hneither
                                      push Not at hneither
                                      apply hclean
                                      refine ⟨(by rw [hhl]; intro hc; cases hc), hneither.1,
                                        (by rw [hhl]; intro hc; cases hc), hneither.2⟩
                                    rcases hhr_in with hri | hrj
                                    · refine ⟨fun a c => (C.program.lines h).op ((C.program.lines A).op a c) a, fun x => ?_⟩
                                      rw [C.program.eval_eq_lines x h, hhl, hri, B2Program.trace_gate, hA_ev]; rfl
                                    · refine ⟨fun a c => (C.program.lines h).op ((C.program.lines A).op a c) c, fun x => ?_⟩
                                      rw [C.program.eval_eq_lines x h, hhl, hrj, B2Program.trace_gate, hA_ev]; rfl
                                  · have hhl_in : (C.program.lines h).left = .input i ∨
                                        (C.program.lines h).left = .input j := by
                                      by_contra hneither
                                      push Not at hneither
                                      apply hclean
                                      refine ⟨hneither.1, (by rw [hhr]; intro hc; cases hc),
                                        hneither.2, (by rw [hhr]; intro hc; cases hc)⟩
                                    rcases hhl_in with hli | hlj
                                    · refine ⟨fun a c => (C.program.lines h).op a ((C.program.lines A).op a c), fun x => ?_⟩
                                      rw [C.program.eval_eq_lines x h, hhr, hli, B2Program.trace_gate, hA_ev]; rfl
                                    · refine ⟨fun a c => (C.program.lines h).op c ((C.program.lines A).op a c), fun x => ?_⟩
                                      rw [C.program.eval_eq_lines x h, hhr, hlj, B2Program.trace_gate, hA_ev]; rfl
                                obtain ⟨op', hop'⟩ := hpair
                                obtain ⟨Q, hQ_ev, hQ_h, hQ_ne, _, _⟩ :=
                                  b2_exists_replaceGate_on (fun _ => True) C.program h op' (.input i) (.input j)
                                    trivial trivial (fun x _ => hop' x)
                                have hQ_supp : ∀ w, Q.wireSupport w ⊆ C.program.wireSupport w := by
                                  apply B2Program.wireSupport_subset_of_lines_replace C.program Q h op'
                                    (.input i) (.input j) hQ_h hQ_ne
                                  have hA_in_h : C.program.gateSupport A ⊆ C.program.gateSupport h := by
                                    rw [C.program.gateSupport_eq_lines h]
                                    rcases hh_read with hl | hr
                                    · rw [hl]; exact Finset.subset_union_left
                                    · rw [hr]; exact Finset.subset_union_right
                                  have hij_in_A : C.program.wireSupport (.input i) ∪
                                      C.program.wireSupport (.input j) ⊆ C.program.gateSupport A := by
                                    rw [C.program.gateSupport_eq_lines A, hw₁, hw₂]
                                  exact hij_in_A.trans hA_in_h
                                have hA_dead_Q : ∀ v : Fin C.size,
                                    (Q.lines v).left ≠ .gate A ∧ (Q.lines v).right ≠ .gate A := by
                                  intro v
                                  by_cases hvh : v = h
                                  · subst hvh; rw [hQ_h]; exact ⟨by simp, by simp⟩
                                  · rw [hQ_ne v hvh]
                                    exact hfan2 v hvh
                                obtain ⟨k, hk, Q', ρ, hρ_ev, hρ_supp, _, _⟩ :=
                                  b2_exists_deleteDeadGate Q A hn_pos hA_dead_Q
                                let C' : B2Circuit n 1 := ⟨k, Q', fun _ => ρ (C.outputs 0)⟩
                                have hC'_comp : ∀ x, inAff x₀ W x → C'.eval x 0 = xor b (f x) := by
                                  intro x hx
                                  change Q'.trace x (ρ (C.outputs 0)) = xor b (f x)
                                  rw [hρ_ev x (C.outputs 0) hA_not_out]
                                  have htr : Q.trace x (C.outputs 0) = C.program.trace x (C.outputs 0) := by
                                    cases C.outputs 0 with
                                    | input _ => rfl
                                    | gate v => exact congrFun (hQ_ev x trivial) v
                                  rw [htr]; exact hcomp x hx
                                have hC'_sub : C'.inputSupport ⊆ C.inputSupport := by
                                  have h1 := (hρ_supp (C.outputs 0) hA_not_out).trans (hQ_supp (C.outputs 0))
                                  simpa [C', B2Circuit.inputSupport] using h1
                                exact hsmaller b C' (by change k < C.size; omega) hC'_sub hC'_comp
            · -- Dead gate exists → delete via `b2_exists_deleteDeadGate` and apply inner IH!
                push Not at hused
                obtain ⟨u, hout_ne, hdead⟩ := hused
                obtain ⟨k, hk, Q, ρ, hρ_ev, hρ_supp, _, _⟩ :=
                  b2_exists_deleteDeadGate C.program u hn_pos hdead
                let C' : B2Circuit n 1 := ⟨k, Q, fun _ => ρ (C.outputs 0)⟩
                have hC'_comp : ∀ x, inAff x₀ W x → C'.eval x 0 = xor b (f x) := by
                  intro x hx
                  change Q.trace x (ρ (C.outputs 0)) = xor b (f x)
                  rw [hρ_ev x (C.outputs 0) hout_ne]
                  exact hcomp x hx
                have hC'_sub : C'.inputSupport ⊆ C.inputSupport := by
                  simpa [C', B2Circuit.inputSupport] using hρ_supp (C.outputs 0) hout_ne
                exact hsmaller b C' (by change k < C.size; omega) hC'_sub hC'_comp

/-- **Full-`B_2` `2.5n - 3d` Breakthrough on Affine Dispersers (`affineDisperser_b2_size_ge_2_5n`):**
For EVERY `n, d : ℕ` with `d ≤ n`, EVERY `d`-dimensional affine disperser `f : (Fin n → Bool) → Bool`,
EVERY polarity `b : Bool`, and EVERY full-16-gate `B2Circuit n 1` computing `x ↦ xor b (f x)`:
**`5 * n + 1 ≤ 2 * C.size + 6 * d`** (i.e. **`C.size ≥ 2.5 * n - 3 * d + 0.5`**, strictly breaking
past `2n` in full `B_2` with unit-cost `XOR`/`XNOR`)! -/
theorem affineDisperser_b2_size_ge_2_5n {n d : ℕ} (hdn : d ≤ n)
    {f : (Fin n → Bool) → Bool} (hf : IsAffineDisperser f d)
    (b : Bool) (C : B2Circuit n 1)
    (hcomp : ∀ x : Fin n → Bool, C.eval x 0 = xor b (f x)) :
    5 * n + 1 ≤ 2 * C.size + 6 * d := by
  have htop : Module.finrank (ZMod 2) (⊤ : Submodule (ZMod 2) (Fin n → ZMod 2)) = n := by
    rw [finrank_top, Module.finrank_pi]
    simp
  have hpot := affineDisperser_subspace_potential hf n hdn C.size 0 ⊤ htop b C rfl
    (fun x _ => hcomp x)
  have hcard : C.inputSupport.card ≤ n := by
    calc C.inputSupport.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
      _ = n := by simp
  omega

/-- **Elementary Counting Existence of `O(log n)`-Dimensional Affine Dispersers:**
Whenever `d ≤ n` and `n * (d + 1) + 1 < 2 ^ d`, there exists `f : (Fin n → Bool) → Bool`
satisfying `IsAffineDisperser f d`! -/
theorem exists_affineDisperser_of_budget {n d : ℕ} (hdn : d ≤ n)
    (hbudget : n * (d + 1) + 1 < 2 ^ d) :
    ∃ f : (Fin n → Bool) → Bool, IsAffineDisperser f d := by
  classical
  -- Parameterize every `d`-dim affine subspace by `(x₀, v)` where `v : Fin d → Fin n → ZMod 2` is linearly independent.
  let affSet (p : (Fin n → ZMod 2) × (Fin d → Fin n → ZMod 2)) : Finset (Fin n → Bool) :=
    Finset.univ.filter fun x => inAff p.1 (Submodule.span (ZMod 2) (Set.range p.2)) x
  let isConstOn (A : Finset (Fin n → Bool)) (f : (Fin n → Bool) → Bool) : Prop :=
    ∃ c : Bool, ∀ x ∈ A, f x = c
  -- Step 1: When `LinearIndependent (ZMod 2) v`, `affSet (x₀, v)` has cardinality `2 ^ d`.
  have hcard_aff : ∀ (x₀ : Fin n → ZMod 2) (v : Fin d → Fin n → ZMod 2),
      LinearIndependent (ZMod 2) v → (affSet (x₀, v)).card = 2 ^ d := by
    intro x₀ v hli
    let φ : (Fin d → ZMod 2) → (Fin n → Bool) :=
      fun u => z2VecToBool (x₀ + ∑ k : Fin d, u k • v k)
    have hφ_inj : Function.Injective φ := by
      intro u₁ u₂ heq
      have h1 : x₀ + ∑ k : Fin d, u₁ k • v k = x₀ + ∑ k : Fin d, u₂ k • v k := by
        have := congrArg boolVecToZ2 heq
        simpa [φ] using this
      have h2 : ∑ k : Fin d, (u₁ k - u₂ k) • v k = 0 := by
        have hsub : ∑ k : Fin d, u₁ k • v k = ∑ k : Fin d, u₂ k • v k := add_left_cancel h1
        simp only [sub_smul, Finset.sum_sub_distrib, hsub, sub_self]
      have hzero := Fintype.linearIndependent_iff.mp hli (fun k => u₁ k - u₂ k) h2
      funext k
      exact sub_eq_zero.mp (hzero k)
    have hφ_img : Finset.univ.image φ = affSet (x₀, v) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨u, rfl⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        unfold inAff
        simp only [φ, boolVecToZ2_z2VecToBool, add_sub_cancel_left]
        refine Submodule.sum_mem _ fun k _ => ?_
        exact Submodule.smul_mem (Submodule.span (ZMod 2) (Set.range v)) (u k)
          (Submodule.subset_span (Set.mem_range_self k))
      · intro hx
        have hx' : boolVecToZ2 x - x₀ ∈ Submodule.span (ZMod 2) (Set.range v) :=
          (Finset.mem_filter.mp hx).2
        rw [Submodule.mem_span_range_iff_exists_fun] at hx'
        rcases hx' with ⟨u, hu⟩
        refine ⟨u, ?_⟩
        change z2VecToBool (x₀ + ∑ k : Fin d, u k • v k) = x
        rw [← z2VecToBool_boolVecToZ2 x]
        apply congrArg z2VecToBool
        rw [hu]; abel
    rw [← hφ_img, Finset.card_image_of_injective _ hφ_inj, Finset.card_univ]
    simp [ZMod.card]
  -- Step 2: For any `A : Finset (Fin n → Bool)` of card `2 ^ d`, at most `2 * 2 ^ (2 ^ n - 2 ^ d)` functions are constant on `A`.
  have hbad_one : ∀ A : Finset (Fin n → Bool), A.card = 2 ^ d →
      (Finset.univ.filter fun f : (Fin n → Bool) → Bool => isConstOn A f).card ≤
        2 * 2 ^ (2 ^ n - 2 ^ d) := by
    intro A hAcard
    let B : Finset (Fin n → Bool) := Aᶜ
    have hBcard : B.card = 2 ^ n - 2 ^ d := by
      have h1 : B.card = Fintype.card (Fin n → Bool) - A.card := Finset.card_compl A
      rw [h1, hAcard]
      simp
    let emb : ((Fin n → Bool) → Bool) → Bool × ({ x // x ∈ B } → Bool) :=
      fun f => (if h : A.Nonempty then f h.choose else false, fun x => f x.1)
    have hpow_pos : 0 < 2 ^ d := Nat.pow_pos (by decide)
    have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
    have hinj : Set.InjOn emb (Finset.univ.filter fun f => isConstOn A f) := by
      intro f₁ hf₁ f₂ hf₂ heq
      rcases (Finset.mem_filter.mp hf₁).2 with ⟨c₁, hc₁⟩
      rcases (Finset.mem_filter.mp hf₂).2 with ⟨c₂, hc₂⟩
      have hfst : f₁ hAne.choose = f₂ hAne.choose := by
        have := congrArg Prod.fst heq
        simpa [emb, hAne] using this
      have hc12 : c₁ = c₂ := by
        rw [← hc₁ _ hAne.choose_spec, ← hc₂ _ hAne.choose_spec, hfst]
      have hsnd := congrArg Prod.snd heq
      funext x
      by_cases hxA : x ∈ A
      · rw [hc₁ x hxA, hc₂ x hxA, hc12]
      · have hxB : x ∈ B := Finset.mem_compl.mpr hxA
        exact congrFun hsnd ⟨x, hxB⟩
    calc (Finset.univ.filter fun f => isConstOn A f).card
        = ((Finset.univ.filter fun f => isConstOn A f).image emb).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Bool × ({ x // x ∈ B } → Bool))).card := Finset.card_le_univ _
      _ = 2 * 2 ^ (2 ^ n - 2 ^ d) := by
          simp [Fintype.card_prod, hBcard]
  -- Step 3: Union bound over all tuples `(x₀, v)` with `LinearIndependent (ZMod 2) v`.
  let goodParams : Finset ((Fin n → ZMod 2) × (Fin d → Fin n → ZMod 2)) :=
    Finset.univ.filter fun p => LinearIndependent (ZMod 2) p.2
  let badFns : Finset ((Fin n → Bool) → Bool) :=
    goodParams.biUnion fun p => Finset.univ.filter fun f => isConstOn (affSet p) f
  have hbad_le : badFns.card ≤ 2 ^ (n * (d + 1) + 1) * 2 ^ (2 ^ n - 2 ^ d) := by
    have h1 : badFns.card ≤ ∑ p ∈ goodParams,
        (Finset.univ.filter fun f : (Fin n → Bool) → Bool => isConstOn (affSet p) f).card :=
      Finset.card_biUnion_le
    have h2 : (∑ p ∈ goodParams,
        (Finset.univ.filter fun f : (Fin n → Bool) → Bool => isConstOn (affSet p) f).card) ≤
        ∑ _p ∈ goodParams, (2 * 2 ^ (2 ^ n - 2 ^ d)) := by
      refine Finset.sum_le_sum fun p hp => ?_
      exact hbad_one (affSet p) (hcard_aff p.1 p.2 (Finset.mem_filter.mp hp).2)
    have hgp_card : goodParams.card ≤ 2 ^ (n * (d + 1)) := by
      calc goodParams.card
          ≤ (Finset.univ : Finset ((Fin n → ZMod 2) × (Fin d → Fin n → ZMod 2))).card :=
            Finset.card_filter_le _ _
        _ = 2 ^ (n * (d + 1)) := by
            simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
              ZMod.card, ← pow_mul, ← pow_add]
            congr 1; ring
    have h3 : (∑ _p ∈ goodParams, (2 * 2 ^ (2 ^ n - 2 ^ d))) =
        goodParams.card * (2 * 2 ^ (2 ^ n - 2 ^ d)) := by
      simp
    calc badFns.card
        ≤ goodParams.card * (2 * 2 ^ (2 ^ n - 2 ^ d)) := h1.trans (h2.trans (le_of_eq h3))
      _ ≤ 2 ^ (n * (d + 1)) * (2 * 2 ^ (2 ^ n - 2 ^ d)) :=
          Nat.mul_le_mul_right _ hgp_card
      _ = 2 ^ (n * (d + 1) + 1) * 2 ^ (2 ^ n - 2 ^ d) := by
          rw [pow_succ]; ring
  have h2d_le_2n : 2 ^ d ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hdn
  have hstrict : badFns.card < (Finset.univ : Finset ((Fin n → Bool) → Bool)).card := by
    have hpow_lt : 2 ^ (n * (d + 1) + 1) < 2 ^ (2 ^ d) := Nat.pow_lt_pow_right (by decide) hbudget
    have hmul_lt : 2 ^ (n * (d + 1) + 1) * 2 ^ (2 ^ n - 2 ^ d) <
        2 ^ (2 ^ d) * 2 ^ (2 ^ n - 2 ^ d) :=
      Nat.mul_lt_mul_of_pos_right hpow_lt (Nat.pow_pos (by decide))
    have hpow_eq : 2 ^ (2 ^ d) * 2 ^ (2 ^ n - 2 ^ d) = 2 ^ (2 ^ n) := by
      rw [← pow_add, Nat.add_sub_of_le h2d_le_2n]
    have huniv : (Finset.univ : Finset ((Fin n → Bool) → Bool)).card = 2 ^ (2 ^ n) := by
      simp
    omega
  obtain ⟨f, _, hf_not_bad⟩ := Finset.exists_mem_notMem_of_card_lt_card hstrict
  refine ⟨f, fun x₀ W hWd => ?_⟩
  -- Extract a `d`-element linearly independent family `v : Fin d → W` from `d ≤ finrank W`!
  let B := Module.finBasis (ZMod 2) W
  let v : Fin d → Fin n → ZMod 2 := fun k => (B ⟨k.val, lt_of_lt_of_le k.isLt hWd⟩ : W).1
  have hv_li : LinearIndependent (ZMod 2) v := by
    have hinj : Function.Injective (fun k : Fin d =>
        (⟨k.val, lt_of_lt_of_le k.isLt hWd⟩ : Fin (Module.finrank (ZMod 2) W))) := by
      intro a b h
      exact Fin.ext (by simpa using congrArg Fin.val h)
    have h1 : LinearIndependent (ZMod 2) (fun k : Fin d => B ⟨k.val, lt_of_lt_of_le k.isLt hWd⟩) :=
      B.linearIndependent.comp _ hinj
    exact h1.map' W.subtype W.ker_subtype
  have hsubW : Submodule.span (ZMod 2) (Set.range v) ≤ W := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact (B _).2
  have hnot_const : ¬ isConstOn (affSet (x₀, v)) f := by
    intro hconst
    apply hf_not_bad
    refine Finset.mem_biUnion.mpr ⟨(x₀, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_li⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hconst⟩⟩
  have hne_aff : (affSet (x₀, v)).Nonempty := by
    refine ⟨z2VecToBool x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    unfold inAff; rw [boolVecToZ2_z2VecToBool, sub_self]; exact Submodule.zero_mem _
  obtain ⟨x, hxA⟩ := hne_aff
  have hex_y : ∃ y ∈ affSet (x₀, v), f x ≠ f y := by
    by_contra hall
    push Not at hall
    exact hnot_const ⟨f x, fun y hy => (hall y hy).symm⟩
  obtain ⟨y, hyA, hxy⟩ := hex_y
  exact ⟨x, y, hsubW (Finset.mem_filter.mp hxA).2, hsubW (Finset.mem_filter.mp hyA).2, hxy⟩

/-- **Unconditional `2.5n - O(log n)` Existence Theorem in Full `B_2`:**
Whenever `d ≤ n` and `n * (d + 1) + 1 < 2 ^ d`, there exists a Boolean function `f : (Fin n → Bool) → Bool`
whose EVERY full-16-gate `B2Circuit n 1` satisfies **`5 * n + 1 ≤ 2 * C.size + 6 * d`**! -/
theorem exists_b2_function_size_ge_2_5n_sub_log {n d : ℕ} (hdn : d ≤ n)
    (hbudget : n * (d + 1) + 1 < 2 ^ d) :
    ∃ f : (Fin n → Bool) → Bool,
      ∀ (b : Bool) (C : B2Circuit n 1),
        (∀ x, C.eval x 0 = xor b (f x)) → 5 * n + 1 ≤ 2 * C.size + 6 * d := by
  obtain ⟨f, hf⟩ := exists_affineDisperser_of_budget hdn hbudget
  exact ⟨f, fun b C hcomp => affineDisperser_b2_size_ge_2_5n hdn hf b C hcomp⟩

/-! ### 3B. Explicit `> 2n` Breakthrough in Full `B_2`: Boyar–Peralta–Pochuev Degree Bound & `2.2n - 4.4` on `MOD_3` + `secp256k1` Summation -/

theorem z2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> rfl

theorem z2_add_eq_iff (a b c : ZMod 2) : a + b = c ↔ b = a + c := by
  constructor <;> intro h
  · rw [← h, ← add_assoc, z2_add_self, zero_add]
  · rw [h, ← add_assoc, z2_add_self, zero_add]

theorem boolToZ2_and (a b : Bool) : boolToZ2 (a && b) = boolToZ2 a * boolToZ2 b := by
  cases a <;> cases b <;> rfl

/-- The Boolean subcube supported on `S : Finset (Fin n)`: all assignments with `x j = false`
outside `S`. -/
def f2Cube {n : ℕ} (S : Finset (Fin n)) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun x => ∀ j, j ∉ S → x j = false

/-- The Möbius / ANF (`𝔽_2`-polynomial) coefficient of the multilinear monomial `∏_{i ∈ S} x_i`
in `f : (Fin n → Bool) → Bool`, computed as the `ZMod 2` sum over `f2Cube S`. -/
def f2MonomialCoeff {n : ℕ} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n)) : ZMod 2 :=
  ∑ x ∈ f2Cube S, boolToZ2 (f x)

theorem f2MonomialCoeff_xor {n : ℕ} (f g : (Fin n → Bool) → Bool) (S : Finset (Fin n)) :
    f2MonomialCoeff (fun x => xor (f x) (g x)) S =
      f2MonomialCoeff f S + f2MonomialCoeff g S := by
  unfold f2MonomialCoeff
  simp only [boolToZ2_xor, Finset.sum_add_distrib]

theorem f2MonomialCoeff_split {n : ℕ} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n))
    {i : Fin n} (hi : i ∈ S) :
    f2MonomialCoeff f S =
      f2MonomialCoeff (fun x => f (Function.update x i false)) (S.erase i) +
      f2MonomialCoeff (fun x => f (Function.update x i true)) (S.erase i) := by
  classical
  unfold f2MonomialCoeff
  rw [← Finset.sum_filter_add_sum_filter_not (f2Cube S) (fun x => x i = false)]
  congr 1
  · have hfilter : (f2Cube S).filter (fun x => x i = false) = f2Cube (S.erase i) := by
      ext x
      simp only [Finset.mem_filter, f2Cube, Finset.mem_univ, true_and, Finset.mem_erase]
      constructor
      · rintro ⟨hx, hxi⟩ j hj
        by_cases hji : j = i
        · subst hji; exact hxi
        · exact hx j (fun h => hj ⟨hji, h⟩)
      · intro hx
        exact ⟨fun j hj => hx j (fun h => hj h.2), hx i (fun h => h.1 rfl)⟩
    rw [hfilter]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxi : x i = false := (Finset.mem_filter.mp hx).2 i (by simp)
    have hupd : Function.update x i false = x := by
      funext j; by_cases hji : j = i
      · subst hji; simp [hxi]
      · simp [Function.update_of_ne hji]
    dsimp only; rw [hupd]
  · refine Finset.sum_bij (fun x _ => Function.update x i false) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, f2Cube, Finset.mem_univ, true_and, Finset.mem_erase] at hx ⊢
      intro j hj
      by_cases hji : j = i
      · subst hji; simp
      · rw [Function.update_of_ne hji]
        exact hx.1 j (fun h => hj ⟨hji, h⟩)
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [Finset.mem_filter] at hx₁ hx₂
      have h1t : x₁ i = true := by cases h : x₁ i <;> simp_all
      have h2t : x₂ i = true := by cases h : x₂ i <;> simp_all
      funext j
      by_cases hji : j = i
      · subst hji; rw [h1t, h2t]
      · have := congrFun heq j
        simpa [Function.update_of_ne hji] using this
    · intro y hy
      refine ⟨Function.update y i true, ?_, ?_⟩
      · simp only [Finset.mem_filter, f2Cube, Finset.mem_univ, true_and, Finset.mem_erase] at hy ⊢
        refine ⟨fun j hj => ?_, by simp⟩
        have hji : j ≠ i := fun h => hj (h ▸ hi)
        rw [Function.update_of_ne hji]
        exact hy j (fun h => hj h.2)
      · funext j
        by_cases hji : j = i
        · subst hji
          have hyi : y j = false := (Finset.mem_filter.mp hy).2 j (by simp)
          simp [hyi]
        · simp [Function.update_of_ne hji]
    · intro x hx
      simp only [Finset.mem_filter] at hx
      have hxt : x i = true := by cases h : x i <;> simp_all
      have hupd : Function.update (Function.update x i false) i true = x := by
        funext j; by_cases hji : j = i
        · subst hji; simp [hxt]
        · simp [Function.update_of_ne hji]
      dsimp only; rw [hupd]

theorem f2MonomialCoeff_of_indep {n : ℕ} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n))
    {i : Fin n} (hi : i ∈ S)
    (hind : ∀ x : Fin n → Bool, f (Function.update x i false) = f (Function.update x i true)) :
    f2MonomialCoeff f S = 0 := by
  rw [f2MonomialCoeff_split f S hi]
  have h : (fun x => f (Function.update x i true)) = (fun x => f (Function.update x i false)) := by
    funext x; exact (hind x).symm
  rw [h, z2_add_self]

theorem f2MonomialCoeff_const {n : ℕ} (c : Bool) (S : Finset (Fin n)) (hS : S.Nonempty) :
    f2MonomialCoeff (fun _ => c) S = 0 := by
  obtain ⟨i, hi⟩ := hS
  exact f2MonomialCoeff_of_indep (fun _ => c) S hi (fun _ => rfl)

theorem f2MonomialCoeff_coord {n : ℕ} (j : Fin n) (S : Finset (Fin n)) (hcard : 2 ≤ S.card) :
    f2MonomialCoeff (fun x => x j) S = 0 := by
  have hex : ∃ i ∈ S, i ≠ j := by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    by_cases haj : a = j
    · exact ⟨b, hb, fun h => hab (haj.trans h.symm)⟩
    · exact ⟨a, ha, haj⟩
  obtain ⟨i, hi, hij⟩ := hex
  exact f2MonomialCoeff_of_indep (fun x => x j) S hi (fun x => by
    simp [Function.update_of_ne hij.symm])

theorem affineEval_boolToZ2_eq {n : ℕ} (c : ZMod 2) (ℓ : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (x : Fin n → Bool) :
    boolToZ2 (affineEval c ℓ x) =
      c + ∑ j : Fin n, ℓ (Pi.single j 1) * boolToZ2 (x j) := by
  unfold affineEval
  rw [boolToZ2_z2ToBool]
  congr 1
  have hvec : boolVecToZ2 x = ∑ j : Fin n, boolToZ2 (x j) • Pi.single j (1 : ZMod 2) := by
    funext k
    simp [Finset.sum_apply, Pi.single_apply, boolVecToZ2]
  conv_lhs => rw [hvec]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.map_smul, smul_eq_mul, mul_comm]

theorem f2MonomialCoeff_affine {n : ℕ} (c : ZMod 2) (ℓ : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (S : Finset (Fin n)) (hcard : 2 ≤ S.card) :
    f2MonomialCoeff (affineEval c ℓ) S = 0 := by
  unfold f2MonomialCoeff
  simp_rw [affineEval_boolToZ2_eq]
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  have h1 : (∑ _x ∈ f2Cube S, c) = 0 := by
    have hconst := f2MonomialCoeff_const (z2ToBool c) S (Finset.card_pos.mp (by omega))
    unfold f2MonomialCoeff at hconst
    simpa [boolToZ2_z2ToBool] using hconst
  have h2 : ∀ j : Fin n, (∑ x ∈ f2Cube S, ℓ (Pi.single j 1) * boolToZ2 (x j)) = 0 := by
    intro j
    rw [← Finset.mul_sum]
    have hc := f2MonomialCoeff_coord j S hcard
    unfold f2MonomialCoeff at hc
    rw [hc, mul_zero]
  rw [h1, Finset.sum_eq_zero (fun j _ => h2 j), add_zero]

theorem f2MonomialCoeff_and_coord_notMem {n : ℕ} (j : Fin n) (g : (Fin n → Bool) → Bool)
    (S : Finset (Fin n)) (hj : j ∉ S) :
    f2MonomialCoeff (fun x => x j && g x) S = 0 := by
  unfold f2MonomialCoeff
  refine Finset.sum_eq_zero fun x hx => ?_
  have hxj : x j = false := (Finset.mem_filter.mp hx).2 j hj
  simp [hxj, boolToZ2]

theorem f2MonomialCoeff_and_coord_mem {n : ℕ} (j : Fin n) (g : (Fin n → Bool) → Bool)
    (S : Finset (Fin n)) (hj : j ∈ S) :
    f2MonomialCoeff (fun x => x j && g x) S =
      f2MonomialCoeff g S + f2MonomialCoeff g (S.erase j) := by
  have hsplit := f2MonomialCoeff_split (fun x => x j && g x) S hj
  have hzero : f2MonomialCoeff (fun x => Function.update x j false j && g (Function.update x j false))
      (S.erase j) = 0 := by
    unfold f2MonomialCoeff
    refine Finset.sum_eq_zero fun x _ => by simp [boolToZ2]
  have htrue : f2MonomialCoeff (fun x => Function.update x j true j && g (Function.update x j true))
      (S.erase j) = f2MonomialCoeff (fun x => g (Function.update x j true)) (S.erase j) := by
    unfold f2MonomialCoeff
    refine Finset.sum_congr rfl fun x _ => by simp
  rw [hzero, htrue, zero_add] at hsplit
  have hgsplit := f2MonomialCoeff_split g S hj
  have hgfalse : f2MonomialCoeff (fun x => g (Function.update x j false)) (S.erase j) =
      f2MonomialCoeff g (S.erase j) := by
    unfold f2MonomialCoeff
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxj : x j = false := (Finset.mem_filter.mp hx).2 j (by simp)
    have hupd : Function.update x j false = x := by
      funext k; by_cases hkj : k = j
      · subst hkj; simp [hxj]
      · simp [Function.update_of_ne hkj]
    dsimp only; rw [hupd]
  rw [hgfalse] at hgsplit
  rw [hsplit]
  have hadd := (z2_add_eq_iff (f2MonomialCoeff g (S.erase j))
    (f2MonomialCoeff (fun x => g (Function.update x j true)) (S.erase j))
    (f2MonomialCoeff g S)).mp hgsplit.symm
  rw [hadd, add_comm]

theorem f2MonomialCoeff_and_affine {n : ℕ} (c : ZMod 2)
    (ℓ : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2) (g : (Fin n → Bool) → Bool)
    (S : Finset (Fin n))
    (hne : f2MonomialCoeff (fun x => affineEval c ℓ x && g x) S ≠ 0) :
    ∃ S' ⊆ S, S.card ≤ S'.card + 1 ∧ f2MonomialCoeff g S' ≠ 0 := by
  have hexpand : f2MonomialCoeff (fun x => affineEval c ℓ x && g x) S =
      c * f2MonomialCoeff g S +
      ∑ j : Fin n, ℓ (Pi.single j 1) * f2MonomialCoeff (fun x => x j && g x) S := by
    unfold f2MonomialCoeff
    have hpt : ∀ x : Fin n → Bool,
        boolToZ2 (affineEval c ℓ x && g x) =
          c * boolToZ2 (g x) + ∑ j : Fin n, ℓ (Pi.single j 1) * boolToZ2 (x j && g x) := by
      intro x
      rw [boolToZ2_and, affineEval_boolToZ2_eq, add_mul, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [boolToZ2_and, mul_assoc]
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum]
  rw [hexpand] at hne
  by_cases hgS : f2MonomialCoeff g S ≠ 0
  · exact ⟨S, Finset.Subset.refl _, by omega, hgS⟩
  · push Not at hgS
    rw [hgS, mul_zero, zero_add] at hne
    have hex_j : ∃ j : Fin n, ℓ (Pi.single j 1) * f2MonomialCoeff (fun x => x j && g x) S ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (Finset.sum_eq_zero fun j _ => hall j)
    obtain ⟨j, hjne⟩ := hex_j
    have hcoeff_ne : f2MonomialCoeff (fun x => x j && g x) S ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hjne; exact hjne rfl
    have hj_mem : j ∈ S := by
      by_contra hnot
      exact hcoeff_ne (f2MonomialCoeff_and_coord_notMem j g S hnot)
    rw [f2MonomialCoeff_and_coord_mem j g S hj_mem, hgS, zero_add] at hcoeff_ne
    refine ⟨S.erase j, Finset.erase_subset j S, ?_, hcoeff_ne⟩
    have hcard := Finset.card_erase_of_mem hj_mem
    have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨j, hj_mem⟩
    omega

theorem B2Program.linearGateCount_add_nonlinearGateCount_eq_of_essential {n g : ℕ}
    (P : B2Program n g) (hess : ∀ u : Fin g, isEssentialB2Op (P.lines u).op = true) :
    P.linearGateCount + P.nonlinearGateCount = g := by
  unfold B2Program.linearGateCount B2Program.nonlinearGateCount
  rw [← Finset.card_union_of_disjoint P.disjoint_linear_nonlinear]
  have hunion : P.linearGates ∪ P.nonlinearGates = Finset.univ := by
    ext u
    simp only [Finset.mem_union, B2Program.linearGates, B2Program.nonlinearGates,
      Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact (isEssentialB2Op_iff_linear_or_andType _).mp (hess u)
  rw [hunion, Finset.card_univ, Fintype.card_fin]

theorem B2Program.exists_andType_of_nonlinearGateCount_pos {n g : ℕ}
    (P : B2Program n g) (hpos : 0 < P.nonlinearGateCount) :
    ∃ u : Fin g, isAndTypeB2Op (P.lines u).op = true := by
  unfold B2Program.nonlinearGateCount at hpos
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
  exact ⟨u, (Finset.mem_filter.mp hu).2⟩

/-- **Boyar–Peralta–Pochuev Multiplicative Complexity Theorem (`deg_{𝔽_2}(f) ≤ #AND(C) + 1`):**
For EVERY full-16-gate `B2Circuit n 1`, every nonzero `𝔽_2`-monomial `S` in `x ↦ xor b (C.eval x 0)`
has degree **`S.card ≤ C.nonlinearGateCount + 1`**! -/
theorem b2_f2Degree_le_nonlinear_add_one {n : ℕ} :
    ∀ (k : ℕ) (b : Bool) (C : B2Circuit n 1),
      C.nonlinearGateCount ≤ k →
      ∀ (S : Finset (Fin n)),
        f2MonomialCoeff (fun x => xor b (C.eval x 0)) S ≠ 0 →
        S.card ≤ k + 1 := by
  intro k
  induction k with
  | zero =>
      intro b C hnl S hne
      -- Normalize `C`: every kept gate is essential, and `nonlinearGateCount = 0` so every gate is linear!
      let SN := b2SimplifyProgram (idSymInMap n) C.program
      have hnl_SN : SN.program.nonlinearGateCount = 0 := by
        have h := b2SimplifyProgramOv_nonlinear_add_eliminated (idSymInMap n) (fun _ => none) C.program
        change SN.program.nonlinearGateCount + _ = C.nonlinearGateCount at h
        omega
      have hnorm_SN := b2SimplifyProgramOv_normalized (idSymInMap n) (fun _ => none) C.program
      have hsound_SN : ∀ x, (SN.env (C.outputs 0)).eval SN.program x = C.eval x 0 := by
        intro x
        have h := b2SimplifyProgramOv_sound (idSymInMap n) (fun _ => none) C.program x
          (fun _ _ h => by cases h) (C.outputs 0)
        have hmap : (fun i => (idSymInMap n i).eval .empty x) = x := by
          funext i; simp [idSymInMap, B2SymWire.eval]
        rw [hmap] at h; exact h
      cases hout : SN.env (C.outputs 0) with
      | const c =>
          have hfn : (fun x => xor b (C.eval x 0)) = fun _ => xor b c := by
            funext x; have h := hsound_SN x; rw [hout] at h; rw [← h]; rfl
          rw [hfn] at hne
          by_contra hgt
          exact hne (f2MonomialCoeff_const (xor b c) S (Finset.card_pos.mp (by omega)))
      | wire neg w =>
          have hall_lin : ∀ v : Fin SN.size, v.val < SN.size →
              isLinearB2Op (SN.program.lines v).op = true := by
            intro v _
            rcases (isEssentialB2Op_iff_linear_or_andType _).mp (hnorm_SN v).2 with hl | ha
            · exact hl
            · exfalso
              have hmem : v ∈ SN.program.nonlinearGates :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
              have hpos : 0 < SN.program.nonlinearGateCount :=
                Finset.card_pos.mpr ⟨v, hmem⟩
              omega
          have hw_lt : b2WireLtNat w SN.size := by
            cases w with | input _ => trivial | gate v => exact v.isLt
          obtain ⟨c, ℓ, haff⟩ := b2_prefix_linear_affine SN.program SN.size hall_lin w hw_lt
          have hfn : (fun x => xor b (C.eval x 0)) = affineEval (c + boolToZ2 (xor b neg)) ℓ := by
            funext x
            have h := hsound_SN x; rw [hout] at h
            simp only [B2SymWire.eval] at h
            rw [← h, haff x]
            unfold affineEval
            rw [add_right_comm c (boolToZ2 (xor b neg)) (ℓ (boolVecToZ2 x)),
              z2ToBool_add (c + ℓ (boolVecToZ2 x)) (boolToZ2 (xor b neg)), z2ToBool_boolToZ2]
            cases b <;> cases neg <;> cases z2ToBool (c + ℓ (boolVecToZ2 x)) <;> rfl
          rw [hfn] at hne
          by_contra hgt
          exact hne (f2MonomialCoeff_affine _ ℓ S (by omega))
  | succ k ih =>
      intro b C hnl S hne
      let SN := b2SimplifyProgram (idSymInMap n) C.program
      have hnl_SN : SN.program.nonlinearGateCount ≤ k + 1 := by
        have h := b2SimplifyProgramOv_nonlinear_add_eliminated (idSymInMap n) (fun _ => none) C.program
        change SN.program.nonlinearGateCount + _ = C.nonlinearGateCount at h
        omega
      have hnorm_SN := b2SimplifyProgramOv_normalized (idSymInMap n) (fun _ => none) C.program
      have hsound_SN : ∀ x, (SN.env (C.outputs 0)).eval SN.program x = C.eval x 0 := by
        intro x
        have h := b2SimplifyProgramOv_sound (idSymInMap n) (fun _ => none) C.program x
          (fun _ _ h => by cases h) (C.outputs 0)
        have hmap : (fun i => (idSymInMap n i).eval .empty x) = x := by
          funext i; simp [idSymInMap, B2SymWire.eval]
        rw [hmap] at h; exact h
      cases hout : SN.env (C.outputs 0) with
      | const c =>
          have hfn : (fun x => xor b (C.eval x 0)) = fun _ => xor b c := by
            funext x; have h := hsound_SN x; rw [hout] at h; rw [← h]; rfl
          rw [hfn] at hne
          by_contra hgt
          exact hne (f2MonomialCoeff_const (xor b c) S (Finset.card_pos.mp (by omega)))
      | wire neg w =>
          by_cases hnl_le : SN.program.nonlinearGateCount ≤ k
          · have hC0 : ∀ x, xor (xor b neg) (SN.program.trace x w) = xor b (C.eval x 0) := by
              intro x; have h := hsound_SN x; rw [hout] at h
              simp only [B2SymWire.eval] at h
              rw [← h]; cases b <;> cases neg <;> cases SN.program.trace x w <;> rfl
            have hne' : f2MonomialCoeff (fun x => xor (xor b neg)
                ((⟨SN.size, SN.program, fun _ => w⟩ : B2Circuit n 1).eval x 0)) S ≠ 0 := by
              have hfun : (fun x => xor (xor b neg)
                  ((⟨SN.size, SN.program, fun _ => w⟩ : B2Circuit n 1).eval x 0)) =
                  fun x => xor b (C.eval x 0) := funext hC0
              rw [hfun]; exact hne
            have hle := ih (xor b neg) ⟨SN.size, SN.program, fun _ => w⟩ hnl_le S hne'
            omega
          · -- `SN.program.nonlinearGateCount = k + 1 > 0`: pick the topologically FIRST `AND`-type gate `A`!
            have hex_and := SN.program.exists_andType_of_nonlinearGateCount_pos (by omega)
            let andPred : ℕ → Prop := fun idx =>
              ∃ hidx : idx < SN.size, isAndTypeB2Op (SN.program.lines ⟨idx, hidx⟩).op = true
            have hex_nat : ∃ idx, andPred idx := by
              obtain ⟨u, hu⟩ := hex_and; exact ⟨u.val, u.isLt, hu⟩
            classical
            let kA := Nat.find hex_nat
            obtain ⟨hkA_lt, hA_and⟩ := Nat.find_spec hex_nat
            let A : Fin SN.size := ⟨kA, hkA_lt⟩
            have hbefore_lin : ∀ v : Fin SN.size, v.val < kA →
                isLinearB2Op (SN.program.lines v).op = true := by
              intro v hv
              rcases (isEssentialB2Op_iff_linear_or_andType _).mp (hnorm_SN v).2 with hl | ha
              · exact hl
              · exact absurd ⟨v.isLt, ha⟩ (Nat.find_min hex_nat hv)
            have hw₁_lt : b2WireLtNat (SN.program.lines A).left kA := by
              have hlt := SN.program.lines_left_lt A
              cases h : (SN.program.lines A).left with
              | input _ => trivial
              | gate v => rw [h] at hlt; exact hlt
            obtain ⟨c₁, ℓ₁, hL₁⟩ :=
              b2_prefix_linear_affine SN.program kA hbefore_lin (SN.program.lines A).left hw₁_lt
            obtain ⟨c₀, a₀, b₀, hopA⟩ := andType_eq_and_affine hA_and
            -- Branch 0: override gate `A` to constant `c₀` (matches when `left(A) = a₀`, i.e., `xor a₀ L₁ = false`).
            let ov₀ : Fin SN.size → Option Bool := fun u => if u = A then some c₀ else none
            let S₀ := b2SimplifyProgramOv (idSymInMap n) ov₀ SN.program
            have hA_elim₀ : A ∈ SN.program.nonlinearGates ∩ S₀.eliminated := by
              refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA_and⟩, ?_⟩
              exact (b2SimplifyProgramOv_of_override (idSymInMap n) ov₀ SN.program A c₀ (by simp [ov₀])).1
            have hnl_S₀ : S₀.program.nonlinearGateCount ≤ k := by
              have h := b2SimplifyProgramOv_nonlinear_add_eliminated (idSymInMap n) ov₀ SN.program
              change S₀.program.nonlinearGateCount + (SN.program.nonlinearGates ∩ S₀.eliminated).card =
                SN.program.nonlinearGateCount at h
              have hcard : 1 ≤ (SN.program.nonlinearGates ∩ S₀.eliminated).card :=
                Finset.card_pos.mpr ⟨A, hA_elim₀⟩
              omega
            let g₀ : (Fin n → Bool) → Bool := fun x => xor (xor b neg) ((S₀.env w).eval S₀.program x)
            have hg₀_deg : ∀ T : Finset (Fin n), f2MonomialCoeff g₀ T ≠ 0 → T.card ≤ k + 1 := by
              intro T hTne
              cases h0 : S₀.env w with
              | const c' =>
                  have hfn : g₀ = fun _ => xor (xor b neg) c' := by
                    funext x; simp [g₀, h0, B2SymWire.eval]
                  rw [hfn] at hTne
                  by_contra hgt
                  exact hTne (f2MonomialCoeff_const _ T (Finset.card_pos.mp (by omega)))
              | wire neg₀ w₀ =>
                  have hfn : g₀ = fun x => xor (xor (xor b neg) neg₀)
                      ((⟨S₀.size, S₀.program, fun _ => w₀⟩ : B2Circuit n 1).eval x 0) := by
                    funext x
                    simp only [g₀, h0, B2SymWire.eval, B2Circuit.eval]
                    cases b <;> cases neg <;> cases neg₀ <;> cases S₀.program.trace x w₀ <;> rfl
                  rw [hfn] at hTne
                  exact ih _ ⟨S₀.size, S₀.program, fun _ => w₀⟩ hnl_S₀ T hTne
            have hg₀_eq : ∀ x, xor a₀ (affineEval c₁ ℓ₁ x) = false →
                g₀ x = xor b (C.eval x 0) := by
              intro x hx
              have hleft : SN.program.trace x (SN.program.lines A).left = a₀ := by
                rw [hL₁ x]
                cases ha₀ : a₀ <;> cases hl : affineEval c₁ ℓ₁ x <;> simp_all
              have hA_val : SN.program.eval x A = c₀ := by
                rw [SN.program.eval_eq_lines x A, hopA, hleft]
                cases a₀ <;> cases c₀ <;> simp
              have hsound₀ := b2SimplifyProgramOv_sound (idSymInMap n) ov₀ SN.program x (fun u c hu => by
                dsimp only [ov₀] at hu
                split_ifs at hu with hEq
                subst hEq; cases hu
                have hmap : (fun i => (idSymInMap n i).eval .empty x) = x := by
                  funext i; simp [idSymInMap, B2SymWire.eval]
                rw [hmap]; exact hA_val) w
              have hmap : (fun i => (idSymInMap n i).eval .empty x) = x := by
                funext i; simp [idSymInMap, B2SymWire.eval]
              rw [hmap] at hsound₀
              change (S₀.env w).eval S₀.program x = SN.program.trace x w at hsound₀
              have hsN := hsound_SN x; rw [hout] at hsN
              simp only [B2SymWire.eval] at hsN
              simp only [g₀, hsound₀, ← hsN]
              cases b <;> cases neg <;> cases SN.program.trace x w <;> rfl
            -- Branch 1: delete gate `A` on `Dom := fun x => xor a₀ (affineEval c₁ ℓ₁ x) = true`!
            let Dom : (Fin n → Bool) → Prop := fun x => xor a₀ (affineEval c₁ ℓ₁ x) = true
            have hA_equiv : ∀ x, Dom x →
                xor (xor c₀ b₀) (SN.program.trace x (SN.program.lines A).right) =
                  SN.program.eval x A := by
              intro x hx
              rw [SN.program.eval_eq_lines x A, hopA, hL₁ x]
              change xor a₀ (affineEval c₁ ℓ₁ x) = true at hx
              rw [hx, Bool.true_and]
              cases c₀ <;> cases b₀ <;> cases SN.program.trace x (SN.program.lines A).right <;> rfl
            obtain ⟨kQ, _, Q, ρ, hρ_ev, _, hQ_nl⟩ :=
              b2_exists_deleteGate_of_equiv_on Dom SN.program A (xor c₀ b₀)
                (SN.program.lines A).right (SN.program.lines_right_lt A) hA_equiv
            have hnl_Q : Q.nonlinearGateCount ≤ k := by
              have hA_and' : isAndTypeB2Op (SN.program.lines A).op = true := hA_and
              simp only [hA_and', ↓reduceIte] at hQ_nl
              omega
            let g₁ : (Fin n → Bool) → Bool := fun x => xor (xor b neg) (xor (ρ w).1 (Q.trace x (ρ w).2))
            have hg₁_deg : ∀ T : Finset (Fin n), f2MonomialCoeff g₁ T ≠ 0 → T.card ≤ k + 1 := by
              intro T hTne
              have hfn : g₁ = fun x => xor (xor (xor b neg) (ρ w).1)
                  ((⟨kQ, Q, fun _ => (ρ w).2⟩ : B2Circuit n 1).eval x 0) := by
                funext x
                simp only [g₁, B2Circuit.eval]
                cases b <;> cases neg <;> cases (ρ w).1 <;> cases Q.trace x (ρ w).2 <;> rfl
              rw [hfn] at hTne
              exact ih _ ⟨kQ, Q, fun _ => (ρ w).2⟩ hnl_Q T hTne
            have hg₁_eq : ∀ x, xor a₀ (affineEval c₁ ℓ₁ x) = true →
                g₁ x = xor b (C.eval x 0) := by
              intro x hx
              have hsN := hsound_SN x; rw [hout] at hsN
              simp only [B2SymWire.eval] at hsN
              have hQ := hρ_ev x w hx
              simp only [g₁, hQ, ← hsN]
              cases b <;> cases neg <;> cases SN.program.trace x w <;> rfl
            -- Combine via `f(x) = g₀(x) ⊕ (L'(x) && (g₀(x) ⊕ g₁(x)))`!
            have hdecomp : (fun x => xor b (C.eval x 0)) =
                fun x => xor (g₀ x) (affineEval (c₁ + boolToZ2 a₀) ℓ₁ x && xor (g₀ x) (g₁ x)) := by
              funext x
              have hL' : affineEval (c₁ + boolToZ2 a₀) ℓ₁ x = xor a₀ (affineEval c₁ ℓ₁ x) := by
                unfold affineEval
                rw [add_right_comm, z2ToBool_add, z2ToBool_boolToZ2, Bool.xor_comm]
              rw [hL']
              cases hval : xor a₀ (affineEval c₁ ℓ₁ x)
              · simp [hg₀_eq x hval]
              · rw [Bool.true_and, ← hg₁_eq x hval]
                cases g₀ x <;> cases g₁ x <;> rfl
            rw [hdecomp, f2MonomialCoeff_xor] at hne
            by_cases h0ne : f2MonomialCoeff g₀ S ≠ 0
            · exact le_trans (hg₀_deg S h0ne) (by omega)
            · push Not at h0ne
              rw [h0ne, zero_add] at hne
              obtain ⟨S', _, hScard, hS'ne⟩ := f2MonomialCoeff_and_affine _ ℓ₁ _ S hne
              rw [f2MonomialCoeff_xor] at hS'ne
              have hS'le : S'.card ≤ k + 1 := by
                by_cases h0' : f2MonomialCoeff g₀ S' ≠ 0
                · exact hg₀_deg S' h0'
                · push Not at h0'
                  rw [h0', zero_add] at hS'ne
                  exact hg₁_deg S' hS'ne
              omega

/-- Period-3 recurrence for the `𝔽_2`-parity of `#{y : Fin k → Bool | wt(y) ≡ r mod 3}`. -/
def mod3ParitySeq : ℕ → ZMod 3 → ZMod 2
  | 0, r => if r = 0 then 1 else 0
  | k + 1, r => mod3ParitySeq k r + mod3ParitySeq k (r - 1)

theorem mod3ParitySeq_period3 : ∀ k : ℕ, mod3ParitySeq (k + 4) = mod3ParitySeq (k + 1)
  | 0 => by
      funext r
      fin_cases r <;> decide
  | k + 1 => by
      funext r
      change mod3ParitySeq (k + 4) r + mod3ParitySeq (k + 4) (r - 1) =
        mod3ParitySeq (k + 1) r + mod3ParitySeq (k + 1) (r - 1)
      rw [mod3ParitySeq_period3 k]

theorem mod3ParitySeq_adjacent_nonzero :
    ∀ k : ℕ, 1 ≤ k → ∀ r : ZMod 3, mod3ParitySeq k r ≠ 0 ∨ mod3ParitySeq (k + 1) r ≠ 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      intro hk1 r
      by_cases h1 : k = 1
      · subst h1; fin_cases r <;> decide
      · by_cases h2 : k = 2
        · subst h2; fin_cases r <;> decide
        · by_cases h3 : k = 3
          · subst h3; fin_cases r <;> decide
          · have hk4 : 4 ≤ k := by omega
            have h1' := congrFun (mod3ParitySeq_period3 (k - 4)) r
            have h2' := congrFun (mod3ParitySeq_period3 (k - 3)) r
            have heq1 : k - 4 + 4 = k := by omega
            have heq2 : k - 4 + 1 = k - 3 := by omega
            have heq3 : k - 3 + 4 = k + 1 := by omega
            have heq4 : k - 3 + 1 = k - 3 + 1 := rfl
            rw [heq1, heq2] at h1'
            rw [heq3] at h2'
            rw [h1', h2']
            exact ih (k - 3) (by omega) (by omega) r

theorem f2MonomialCoeff_mod3Fn {n : ℕ} (S : Finset (Fin n)) :
    ∀ r : ZMod 3, f2MonomialCoeff (mod3Fn n r) S = mod3ParitySeq S.card r := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      intro r
      unfold f2MonomialCoeff mod3ParitySeq
      have hcube : f2Cube (∅ : Finset (Fin n)) = {fun _ => false} := by
        ext x
        simp only [f2Cube, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          not_false_eq_true, forall_const, Finset.mem_singleton]
        constructor
        · intro hx; funext j; exact hx j
        · rintro rfl j; rfl
      rw [hcube, Finset.sum_singleton]
      unfold mod3Fn
      simp only [Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero]
      by_cases hr : r = 0
      · subst hr; rfl
      · have hne : (0 : ZMod 3) ≠ r := fun h => hr h.symm
        simp [hr, hne, boolToZ2]
  | @insert i S hi ih =>
      intro r
      rw [f2MonomialCoeff_split (mod3Fn n r) (insert i S) (Finset.mem_insert_self i S)]
      have herase : (insert i S).erase i = S := Finset.erase_insert hi
      rw [herase, Finset.card_insert_of_notMem hi, mod3ParitySeq]
      have hfalse : f2MonomialCoeff (fun x => mod3Fn n r (Function.update x i false)) S =
          f2MonomialCoeff (mod3Fn n r) S := by
        unfold f2MonomialCoeff
        refine Finset.sum_congr rfl fun x hx => ?_
        have hxi : x i = false := (Finset.mem_filter.mp hx).2 i hi
        have hupd : Function.update x i false = x := by
          funext j; by_cases hji : j = i
          · subst hji; simp [hxi]
          · simp [Function.update_of_ne hji]
        dsimp only; rw [hupd]
      have htrue : f2MonomialCoeff (fun x => mod3Fn n r (Function.update x i true)) S =
          f2MonomialCoeff (mod3Fn n (r - 1)) S := by
        unfold f2MonomialCoeff
        refine Finset.sum_congr rfl fun x hx => ?_
        have hxi : x i = false := (Finset.mem_filter.mp hx).2 i hi
        have hsum : (∑ j : Fin n, if Function.update x i true j then (1 : ZMod 3) else 0) =
            (∑ j : Fin n, if x j then (1 : ZMod 3) else 0) + 1 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          simp only [Function.update_self, ↓reduceIte, hxi, Bool.false_eq_true, zero_add]
          rw [add_comm]
          congr 1
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        congr 1
        dsimp only
        unfold mod3Fn
        rw [hsum, decide_eq_decide]
        constructor <;> intro h
        · exact eq_sub_of_add_eq h
        · rw [h, sub_add_cancel]
      rw [hfalse, htrue, ih r, ih (r - 1)]

/-- **Unconditional Multiplicative Complexity of `MOD_3` in Full `B_2` (`n - 2 ≤ #AND(C)`):**
Every full-16-gate `B2Circuit n 1` computing `xor b (mod3Fn n r x)` for `n ≥ 2` requires at least
**`n - 2`** nonlinear (`AND`-type) gates (no matter how many free `XOR`/`XNOR` gates it uses)! -/
theorem mod3_b2_nonlinear_ge_n_sub_2 {n : ℕ} (hn : 2 ≤ n) (r : ZMod 3) (b : Bool)
    (C : B2Circuit n 1) (hcomp : ∀ x, C.eval x 0 = xor b (mod3Fn n r x)) :
    n - 2 ≤ C.nonlinearGateCount := by
  have hfn : (fun x => xor b (C.eval x 0)) = mod3Fn n r := by
    funext x; rw [hcomp x]; cases b <;> cases mod3Fn n r x <;> rfl
  rcases mod3ParitySeq_adjacent_nonzero (n - 1) (by omega) r with h1 | h2
  · let S : Finset (Fin n) := Finset.univ.erase ⟨0, by omega⟩
    have hScard : S.card = n - 1 := by
      simp [S, Finset.card_erase_of_mem]
    have hne : f2MonomialCoeff (fun x => xor b (C.eval x 0)) S ≠ 0 := by
      rw [hfn, f2MonomialCoeff_mod3Fn, hScard]; exact h1
    have hle := b2_f2Degree_le_nonlinear_add_one C.nonlinearGateCount b C le_rfl S hne
    omega
  · have hEq : n - 1 + 1 = n := by omega
    rw [hEq] at h2
    have hne : f2MonomialCoeff (fun x => xor b (C.eval x 0)) Finset.univ ≠ 0 := by
      rw [hfn, f2MonomialCoeff_mod3Fn, Finset.card_univ, Fintype.card_fin]; exact h2
    have hle := b2_f2Degree_le_nonlinear_add_one C.nonlinearGateCount b C le_rfl Finset.univ hne
    rw [Finset.card_univ, Fintype.card_fin] at hle
    omega

/-- Weighted gate count `5 * #XOR + 3 * #AND` for full-`B_2` gate elimination on `MOD_3`. -/
def B2Program.weightedSize {n g : ℕ} (P : B2Program n g) : ℕ :=
  5 * P.linearGateCount + 3 * P.nonlinearGateCount

def B2Circuit.weightedSize {n m : ℕ} (C : B2Circuit n m) : ℕ :=
  C.program.weightedSize

/-- Total weight of a subset `E` of gates in `P` (`5` per linear gate, `3` per nonlinear gate). -/
def B2Program.gateSetWeight {n g : ℕ} (P : B2Program n g) (E : Finset (Fin g)) : ℕ :=
  5 * (P.linearGates ∩ E).card + 3 * (P.nonlinearGates ∩ E).card

theorem b2SimplifyProgramOv_weighted_add_eliminated {n n' g : ℕ}
    (inMap : Fin n → B2SymWire n' 0) (gateOv : Fin g → Option Bool) (P : B2Program n g) :
    (b2SimplifyProgramOv inMap gateOv P).program.weightedSize +
      P.gateSetWeight (b2SimplifyProgramOv inMap gateOv P).eliminated = P.weightedSize := by
  have hl := b2SimplifyProgramOv_linear_add_eliminated inMap gateOv P
  have hnl := b2SimplifyProgramOv_nonlinear_add_eliminated inMap gateOv P
  unfold B2Program.weightedSize B2Program.gateSetWeight
  omega

theorem B2Program.gateSetWeight_mono {n g : ℕ} (P : B2Program n g)
    {E₁ E₂ : Finset (Fin g)} (h : E₁ ⊆ E₂) :
    P.gateSetWeight E₁ ≤ P.gateSetWeight E₂ := by
  unfold B2Program.gateSetWeight
  have h1 := Finset.card_le_card (Finset.inter_subset_inter (Finset.Subset.refl P.linearGates) h)
  have h2 := Finset.card_le_card (Finset.inter_subset_inter (Finset.Subset.refl P.nonlinearGates) h)
  omega

theorem B2Program.gateSetWeight_eq_sum_of_essential {n g : ℕ} (P : B2Program n g)
    (hess : ∀ u : Fin g, isEssentialB2Op (P.lines u).op = true) (E : Finset (Fin g)) :
    P.gateSetWeight E = ∑ u ∈ E, if isLinearB2Op (P.lines u).op = true then 5 else 3 := by
  classical
  have hsplit := (Finset.sum_filter_add_sum_filter_not E
    (fun u => isLinearB2Op (P.lines u).op = true)
    (fun u => if isLinearB2Op (P.lines u).op = true then 5 else 3)).symm
  rw [hsplit]
  have h1 : E.filter (fun u => isLinearB2Op (P.lines u).op = true) = P.linearGates ∩ E := by
    ext u; simp [B2Program.linearGates, and_comm]
  have h2 : E.filter (fun u => ¬ isLinearB2Op (P.lines u).op = true) = P.nonlinearGates ∩ E := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_inter, B2Program.nonlinearGates, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨huE, hnot⟩
      rcases (isEssentialB2Op_iff_linear_or_andType _).mp (hess u) with hl | ha
      · exact absurd hl hnot
      · exact ⟨ha, huE⟩
    · rintro ⟨ha, huE⟩
      refine ⟨huE, fun hl => ?_⟩
      unfold isAndTypeB2Op at ha; simp [hl] at ha
  have hs1 : (∑ u ∈ E.filter (fun u => isLinearB2Op (P.lines u).op = true),
      if isLinearB2Op (P.lines u).op = true then 5 else 3) =
      5 * (P.linearGates ∩ E).card := by
    calc (∑ u ∈ E.filter (fun u => isLinearB2Op (P.lines u).op = true),
            if isLinearB2Op (P.lines u).op = true then 5 else 3)
        = ∑ _u ∈ E.filter (fun u => isLinearB2Op (P.lines u).op = true), 5 :=
            Finset.sum_congr rfl fun u hu => by simp [(Finset.mem_filter.mp hu).2]
      _ = 5 * (P.linearGates ∩ E).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm, h1]
  have hs2 : (∑ u ∈ E.filter (fun u => ¬ isLinearB2Op (P.lines u).op = true),
      if isLinearB2Op (P.lines u).op = true then 5 else 3) =
      3 * (P.nonlinearGates ∩ E).card := by
    calc (∑ u ∈ E.filter (fun u => ¬ isLinearB2Op (P.lines u).op = true),
            if isLinearB2Op (P.lines u).op = true then 5 else 3)
        = ∑ _u ∈ E.filter (fun u => ¬ isLinearB2Op (P.lines u).op = true), 3 :=
            Finset.sum_congr rfl fun u hu => by simp [(Finset.mem_filter.mp hu).2]
      _ = 3 * (P.nonlinearGates ∩ E).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm, h2]
  rw [hs1, hs2]; rfl

theorem B2Program.gateSetWeight_ge_three_mul {n g : ℕ} (P : B2Program n g)
    (hess : ∀ u : Fin g, isEssentialB2Op (P.lines u).op = true) (E : Finset (Fin g)) :
    3 * E.card ≤ P.gateSetWeight E := by
  rw [P.gateSetWeight_eq_sum_of_essential hess E]
  calc 3 * E.card = ∑ _u ∈ E, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ u ∈ E, if isLinearB2Op (P.lines u).op = true then 5 else 3 := by
        refine Finset.sum_le_sum fun u _ => ?_
        split_ifs <;> omega

/-- Two-variable symbolic restriction map on `Fin (m + 2)` fixing coordinate `i` to `a` and
coordinate `i.succAbove j'` to `b`. -/
def b2Restrict2InMap {m : ℕ} (i : Fin (m + 2)) (j' : Fin (m + 1)) (a b : Bool) :
    Fin (m + 2) → B2SymWire m 0 :=
  Fin.succAboveCases i (.const a) (b2RestrictInMap j' b)

theorem b2Restrict2InMap_self_left {m : ℕ} (i : Fin (m + 2)) (j' : Fin (m + 1)) (a b : Bool) :
    b2Restrict2InMap i j' a b i = .const a := by
  simp [b2Restrict2InMap]

theorem b2Restrict2InMap_self_right {m : ℕ} (i : Fin (m + 2)) (j' : Fin (m + 1)) (a b : Bool) :
    b2Restrict2InMap i j' a b (i.succAbove j') = .const b := by
  simp [b2Restrict2InMap, b2RestrictInMap_self]

theorem b2Restrict2InMap_eval {m : ℕ} (i : Fin (m + 2)) (j' : Fin (m + 1)) (a b : Bool)
    (y : Fin m → Bool) :
    (fun u => (b2Restrict2InMap i j' a b u).eval .empty y) =
      i.insertNth a (j'.insertNth b y) := by
  funext u
  refine Fin.succAboveCases i ?_ (fun v => ?_) u
  · simp [b2Restrict2InMap, B2SymWire.eval]
  · simp only [b2Restrict2InMap, Fin.insertNth_apply_succAbove]
    simpa using congrFun (b2RestrictInMap_eval j' b y) v

theorem mod3Fn_insertNth2 {m : ℕ} (r : ZMod 3) (i : Fin (m + 2)) (j' : Fin (m + 1))
    (a b : Bool) (y : Fin m → Bool) :
    mod3Fn (m + 2) r (i.insertNth a (j'.insertNth b y)) =
      mod3Fn m (r - (if a then (1 : ZMod 3) else 0) - (if b then (1 : ZMod 3) else 0)) y := by
  have h1 := congrFun (restrictFn_mod3Fn (n := m + 1) r i a) (j'.insertNth b y)
  have h2 := congrFun (restrictFn_mod3Fn (n := m) (r - if a then (1 : ZMod 3) else 0) j' b) y
  exact h1.trans h2

theorem mod3Fn_insertNth2_comp {m : ℕ} (r : ZMod 3) (i : Fin (m + 2)) (j' : Fin (m + 1))
    (a : Bool) (y : Fin m → Bool) :
    mod3Fn (m + 2) r (i.insertNth a (j'.insertNth (!a) y)) = mod3Fn m (r - 1) y := by
  rw [mod3Fn_insertNth2]
  cases a <;> simp

/-- Generalized semantic soundness of `b2SimplifyProgramOv` when inputs in `S_ign` are never read
by any non-overridden gate: `inMap` only needs to match `x` outside `S_ign`! -/
theorem b2SimplifyProgramOv_sound_off {n n' : ℕ} (inMap : Fin n → B2SymWire n' 0)
    (S_ign : Finset (Fin n)) (x : Fin n → Bool) (x' : Fin n' → Bool)
    (hmatch : ∀ k, k ∉ S_ign → (inMap k).eval .empty x' = x k) :
    ∀ {g : ℕ} (gateOv : Fin g → Option Bool) (P : B2Program n g)
      (_ : ∀ u : Fin g, gateOv u = none → ∀ k ∈ S_ign,
        (P.lines u).left ≠ .input k ∧ (P.lines u).right ≠ .input k)
      (_ : ∀ (u : Fin g) (c : Bool), gateOv u = some c → P.eval x u = c)
      (w : B2Wire n g),
      (∀ k ∈ S_ign, w ≠ .input k) →
      ((b2SimplifyProgramOv inMap gateOv P).env w).eval
        (b2SimplifyProgramOv inMap gateOv P).program x' = P.trace x w
  | 0, _, .empty, _, _, w, hw => by
      cases w with
      | input k =>
          have hk : k ∉ S_ign := fun hm => hw k hm rfl
          simpa [b2SimplifyProgramOv] using hmatch k hk
      | gate u => exact Fin.elim0 u
  | g + 1, gateOv, .gate prev line, hguard, hov, w, hw => by
      have hguard_prev : ∀ u : Fin g, gateOv u.castSucc = none → ∀ k ∈ S_ign,
          (prev.lines u).left ≠ .input k ∧ (prev.lines u).right ≠ .input k := by
        intro u hu k hk
        have hg := hguard u.castSucc hu k hk
        rw [B2Program.lines_gate_castSucc] at hg
        exact ⟨fun hl => hg.1 (by simp [B2Gate.mapWires, hl, B2Wire.castSucc]),
               fun hr => hg.2 (by simp [B2Gate.mapWires, hr, B2Wire.castSucc])⟩
      have hov_prev : ∀ (u : Fin g) (c : Bool), gateOv u.castSucc = some c → prev.eval x u = c := by
        intro u c hc
        simpa [B2Program.eval_gate_castSucc] using hov u.castSucc c hc
      have ih := b2SimplifyProgramOv_sound_off inMap S_ign x x' hmatch
        (fun u => gateOv u.castSucc) prev hguard_prev hov_prev
      rw [b2SimplifyProgramOv]
      set prevS := b2SimplifyProgramOv inMap (fun u => gateOv u.castSucc) prev
      have hprev_w : ∀ w₀ : B2Wire n g, (∀ k ∈ S_ign, w₀.castSucc ≠ .input k) →
          (prevS.env w₀).eval prevS.program x' = prev.trace x w₀ := by
        intro w₀ hw₀
        apply ih w₀
        intro k hk hEq; exact hw₀ k hk (by rw [hEq]; rfl)
      cases hOv : gateOv (Fin.last g) with
      | some c =>
          cases w with
          | input k =>
              simpa [b2WireLastCases] using hprev_w (.input k) hw
          | gate u =>
              cases u using Fin.lastCases with
              | last =>
                  simp only [b2WireLastCases_gate_last, B2SymWire.eval, B2Program.trace_gate]
                  exact (hov (Fin.last g) c hOv).symm
              | cast u' =>
                  simpa [b2WireLastCases, B2Program.trace_gate_castSucc] using
                    hprev_w (.gate u') (fun k hk h => by cases h)
      | none =>
          have hline_guard : ∀ k ∈ S_ign, line.left ≠ .input k ∧ line.right ≠ .input k := by
            intro k hk
            have hg := hguard (Fin.last g) hOv k hk
            rw [B2Program.lines_gate_last] at hg
            exact ⟨fun hl => hg.1 (by simp [B2Gate.mapWires, hl, B2Wire.castSucc]),
                   fun hr => hg.2 (by simp [B2Gate.mapWires, hr, B2Wire.castSucc])⟩
          have hL : (prevS.env line.left).eval prevS.program x' = prev.trace x line.left :=
            ih line.left (fun k hk => (hline_guard k hk).1)
          have hR : (prevS.env line.right).eval prevS.program x' = prev.trace x line.right :=
            ih line.right (fun k hk => (hline_guard k hk).2)
          cases hsg : b2SimplifyGate prevS.env line with
          | elim val =>
              cases w with
              | input k =>
                  simpa [b2WireLastCases] using hprev_w (.input k) hw
              | gate u =>
                  cases u using Fin.lastCases with
                  | last =>
                      simp only [b2WireLastCases_gate_last, B2Program.trace_gate,
                        B2Program.eval_gate_last]
                      let env' : B2Wire n g → B2SymWire n' prevS.size :=
                        fun ww => if ww = line.left then prevS.env line.left
                          else if ww = line.right then prevS.env line.right
                          else .const (prev.trace x ww)
                      have hsg' : b2SimplifyGate env' line = .elim val := by
                        have hl' : env' line.left = prevS.env line.left := by simp [env']
                        have hr' : env' line.right = prevS.env line.right := by
                          dsimp only [env']
                          split_ifs with h1 h2
                          · rw [h1]
                          · rfl
                          · exact absurd rfl h2
                        unfold b2SimplifyGate at hsg ⊢
                        rw [hl', hr']; exact hsg
                      exact b2SimplifyGate_elim_eval prev prevS.program x x' env' (fun ww => by
                        dsimp only [env']
                        split_ifs with h1 h2
                        · rw [h1]; exact hL
                        · rw [h2]; exact hR
                        · rfl) line val hsg'
                  | cast u' =>
                      simpa [b2WireLastCases, B2Program.trace_gate_castSucc] using
                        hprev_w (.gate u') (fun k hk h => by cases h)
          | keep line' =>
              have hspec := b2SimplifyGate_keep_spec prevS.env line line' hsg
              cases w with
              | input k =>
                  simp only [b2WireLastCases, B2SymWire.eval_castSucc]
                  exact hprev_w (.input k) hw
              | gate u =>
                  cases u using Fin.lastCases with
                  | last =>
                      simp only [b2WireLastCases_gate_last, B2SymWire.eval, B2Program.trace_gate,
                        B2Program.eval_gate_last, Bool.false_xor]
                      obtain ⟨neg₁, neg₂, hL', hR', hop'⟩ := hspec.2.2.2.2
                      rw [hop']
                      simp only [B2Op.flipInputs]
                      rw [← hL, ← hR, hL', hR']
                      simp [B2SymWire.eval]
                  | cast u' =>
                      dsimp only
                      rw [b2WireLastCases, Fin.lastCases_castSucc, B2SymWire.eval_castSucc,
                        B2Program.trace_gate, B2Program.eval_gate_castSucc]
                      exact hprev_w (.gate u') (fun k hk h => by cases h)

/-- Helper: on `m ≥ 2` variables, every residue `t : ZMod 3` is attained by some `y : Fin m → Bool`. -/
theorem exists_vec_sum_mod3 {m : ℕ} (hm : 2 ≤ m) (t : ZMod 3) :
    ∃ y : Fin m → Bool, (∑ k : Fin m, if y k then (1 : ZMod 3) else 0) = t := by
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  have hne01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  fin_cases t
  · refine ⟨fun _ => false, by simp; rfl⟩
  · refine ⟨Function.update (fun _ => false) i0 true, ?_⟩
    rw [Finset.sum_eq_single i0]
    · simp; rfl
    · intro k _ hk; simp [Function.update_of_ne hk]
    · intro h; exact absurd (Finset.mem_univ i0) h
  · let y : Fin m → Bool := Function.update (Function.update (fun _ => false) i0 true) i1 true
    refine ⟨y, ?_⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i1)]
    have hy1 : y i1 = true := by simp [y]
    rw [hy1]; simp only [↓reduceIte]
    have hrest : (∑ k ∈ Finset.univ.erase i1, if y k then (1 : ZMod 3) else 0) = 1 := by
      rw [Finset.sum_eq_single i0]
      · simp [y, Function.update_of_ne hne01]
      · intro k hk hki0
        have hki1 : k ≠ i1 := Finset.ne_of_mem_erase hk
        simp [y, Function.update_of_ne hki1, Function.update_of_ne hki0]
      · intro h; exact absurd (Finset.mem_erase.mpr ⟨hne01, Finset.mem_univ i0⟩) h
    rw [hrest]; rfl

theorem isEssentialB2Op_swap (op : B2Op) (h : isEssentialB2Op op = true) :
    isEssentialB2Op (fun a b => op b a) = true := by
  unfold isEssentialB2Op at h ⊢
  cases op false false <;> cases op false true <;>
    cases op true false <;> cases op true true <;> simp_all

theorem b2_no_essential_merge_op (op : B2Op) (hess : isEssentialB2Op op = true) (c₀ c' wy : Bool)
    (h1 : op (xor c₀ true) (xor c' wy) ≠ op (xor c₀ false) (xor c' wy))
    (h2 : op (xor c₀ true) (xor c' wy) ≠ op (xor c₀ false) (xor c' (!wy)))
    (h3 : op (xor c₀ true) (xor c' (!wy)) ≠ op (xor c₀ false) (xor c' wy))
    (h4 : op (xor c₀ true) (xor c' (!wy)) ≠ op (xor c₀ false) (xor c' (!wy))) : False := by
  let u₀ := xor c₀ false
  let u₁ := xor c₀ true
  let v₀ := xor c' wy
  let v₁ := xor c' (!wy)
  have hu : u₁ = !u₀ := by cases c₀ <;> rfl
  have hv : v₁ = !v₀ := by cases c' <;> cases wy <;> rfl
  have heq0 : op u₀ v₀ = op u₀ v₁ := by
    cases ha : op u₁ v₀ <;> cases hb : op u₀ v₀ <;> cases hc : op u₀ v₁ <;> simp_all [u₀, u₁, v₀, v₁]
  have heq1 : op u₁ v₀ = op u₁ v₁ := by
    cases ha : op u₀ v₀ <;> cases hb : op u₁ v₀ <;> cases hc : op u₁ v₁ <;> simp_all [u₀, u₁, v₀, v₁]
  have hind : ∀ u : Bool, op u false = op u true := by
    intro u
    have hu_cases : u = u₀ ∨ u = u₁ := by rw [hu]; cases u <;> cases u₀ <;> simp
    have hpair : op u v₀ = op u v₁ := by rcases hu_cases with rfl | rfl; exact heq0; exact heq1
    rw [hv] at hpair
    cases hv₀ : v₀
    · simpa [hv₀] using hpair
    · simpa [hv₀] using hpair.symm
  unfold isEssentialB2Op at hess
  rw [hind false, hind true] at hess
  simp at hess

/-- Refutation of Subcase 3a-i for `MOD_3`: if two linear gates `g₀(x_i, x_j)` and `g'(x_i, w)`
are the sole readers of `(x_i, x_j)` and BOTH feed ONLY a single essential gate `h(g₀, g')`,
then the circuit CANNOT compute `xor b (mod3Fn (m + 2) r x)` for `m ≥ 2`! -/
theorem mod3_refute_single_gate_merge {m g : ℕ} (hm : 2 ≤ m) (r : ZMod 3) (b : Bool)
    (P : B2Program (m + 2) g) (out : B2Wire (m + 2) g)
    (i : Fin (m + 2)) (j' : Fin (m + 1))
    (g₀ g' h : Fin g)
    (hg₀_ne_g' : g₀ ≠ g')
    (hg₀_lin : isLinearB2Op (P.lines g₀).op = true)
    (hg'_lin : isLinearB2Op (P.lines g').op = true)
    (hh_ess : isEssentialB2Op (P.lines h).op = true)
    (hg₀_in : ((P.lines g₀).left = .input i ∧ (P.lines g₀).right = .input (i.succAbove j')) ∨
              ((P.lines g₀).left = .input (i.succAbove j') ∧ (P.lines g₀).right = .input i))
    (w : B2Wire (m + 2) g) (hw_lt : b2WireLt w g') (hw_ne_i : w ≠ .input i)
    (hg'_in : ((P.lines g').left = .input i ∧ (P.lines g').right = w) ∨
              ((P.lines g').left = w ∧ (P.lines g').right = .input i))
    (hh_in : ((P.lines h).left = .gate g₀ ∧ (P.lines h).right = .gate g') ∨
             ((P.lines h).left = .gate g' ∧ (P.lines h).right = .gate g₀))
    (hg'_lt_h : g'.val < h.val)
    (hout_ne : out ≠ .input i ∧ out ≠ .input (i.succAbove j') ∧
               out ≠ .gate g₀ ∧ out ≠ .gate g')
    (hno_i : ∀ u : Fin g, u ≠ g₀ → u ≠ g' →
      (P.lines u).left ≠ .input i ∧ (P.lines u).right ≠ .input i)
    (hno_j : ∀ u : Fin g, u ≠ g₀ →
      (P.lines u).left ≠ .input (i.succAbove j') ∧ (P.lines u).right ≠ .input (i.succAbove j'))
    (hno_g₀ : ∀ u : Fin g, u ≠ h →
      (P.lines u).left ≠ .gate g₀ ∧ (P.lines u).right ≠ .gate g₀)
    (hno_g' : ∀ u : Fin g, u ≠ h →
      (P.lines u).left ≠ .gate g' ∧ (P.lines u).right ≠ .gate g')
    (hcomp : ∀ x : Fin (m + 2) → Bool, P.trace x out = xor b (mod3Fn (m + 2) r x)) :
    False := by
  let j : Fin (m + 2) := i.succAbove j'
  obtain ⟨y, hy_sum⟩ := exists_vec_sum_mod3 hm (r - 1)
  let xOf : Bool → Bool → (Fin (m + 2) → Bool) := fun a₁ a₂ =>
    i.insertNth a₁ (j'.insertNth a₂ y)
  have hxOf_i : ∀ a₁ a₂, xOf a₁ a₂ i = a₁ := fun a₁ a₂ => by simp [xOf]
  have hxOf_j : ∀ a₁ a₂, xOf a₁ a₂ j = a₂ := fun a₁ a₂ => by simp [xOf, j]
  have hxOf_other : ∀ a₁ a₂ b₁ b₂ (k : Fin (m + 2)), k ≠ i → k ≠ j →
      xOf a₁ a₂ k = xOf b₁ b₂ k := by
    intro a₁ a₂ b₁ b₂ k hki hkj
    obtain ⟨v, rfl⟩ := Fin.exists_succAbove_eq hki
    have hvj : v ≠ j' := fun heq => hkj (congrArg i.succAbove heq)
    obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq hvj
    simp [xOf]
  -- Step 1: Every gate `v < h` outside `{g₀, g'}` is constant across all `(a₁, a₂)`.
  have hindep_lt : ∀ (idx : ℕ) (hidx : idx < g), idx < h.val →
      ∀ (a₁ a₂ : Bool), ⟨idx, hidx⟩ ≠ g₀ → ⟨idx, hidx⟩ ≠ g' →
        P.eval (xOf a₁ a₂) ⟨idx, hidx⟩ = P.eval (xOf false false) ⟨idx, hidx⟩ := by
    intro idx
    induction idx using Nat.strong_induction_on with
    | ind idx ih =>
        intro hidx hlt a₁ a₂ hne0 hne'
        let u : Fin g := ⟨idx, hidx⟩
        have hne_h : u ≠ h := fun heq => by have := congrArg Fin.val heq; simp only [u] at this; omega
        have htr : ∀ ww : B2Wire (m + 2) g, b2WireLt ww u →
            ww ≠ .input i → ww ≠ .input j → ww ≠ .gate g₀ → ww ≠ .gate g' →
            P.trace (xOf a₁ a₂) ww = P.trace (xOf false false) ww := by
          intro ww hww hiw hjw h0w h'w
          cases ww with
          | input k =>
              exact hxOf_other a₁ a₂ false false k (fun heq => hiw (by rw [heq])) (fun heq => hjw (by rw [heq]))
          | gate v =>
              exact ih v.val hww v.isLt (lt_trans hww hlt) a₁ a₂
                (fun heq => h0w (by rw [← heq])) (fun heq => h'w (by rw [← heq]))
        rw [P.eval_eq_lines _ u, P.eval_eq_lines _ u]
        have hli := hno_i u hne0 hne'
        have hlj := hno_j u hne0
        have hl0 := hno_g₀ u hne_h
        have hl' := hno_g' u hne_h
        rw [htr _ (P.lines_left_lt u) hli.1 hlj.1 hl0.1 hl'.1,
            htr _ (P.lines_right_lt u) hli.2 hlj.2 hl0.2 hl'.2]
  -- Hence `w` (the other input of `g'`) has a fixed value `wy` independent of `(a₁, a₂)`.
  let wy : Bool := P.trace (xOf false false) w
  have hw_const : ∀ a₁ a₂, P.trace (xOf a₁ a₂) w = wy := by
    intro a₁ a₂
    have hne_h : g' ≠ h := fun heq => by have := congrArg Fin.val heq; omega
    have hw_ne_j : w ≠ .input j := by
      have hlj := hno_j g' hg₀_ne_g'.symm
      rcases hg'_in with ⟨_, hr⟩ | ⟨hl, _⟩
      · rw [← hr]; exact hlj.2
      · rw [← hl]; exact hlj.1
    have hw_ne_0 : w ≠ .gate g₀ := by
      have hl0 := hno_g₀ g' hne_h
      rcases hg'_in with ⟨_, hr⟩ | ⟨hl, _⟩
      · rw [← hr]; exact hl0.2
      · rw [← hl]; exact hl0.1
    dsimp only [wy]
    cases hw : w with
    | input k =>
        exact hxOf_other a₁ a₂ false false k
          (fun heq => hw_ne_i (by rw [hw, heq])) (fun heq => hw_ne_j (by rw [hw, heq]))
    | gate v =>
        rw [hw] at hw_lt hw_ne_0
        have hv_lt_g' : v.val < g'.val := hw_lt
        have hv_lt_h : v.val < h.val := lt_trans hv_lt_g' hg'_lt_h
        have hv_ne_0 : v ≠ g₀ := fun heq => hw_ne_0 (by rw [heq])
        have hv_ne_' : v ≠ g' := fun heq => by have := congrArg Fin.val heq; omega
        exact hindep_lt v.val v.isLt hv_lt_h a₁ a₂ hv_ne_0 hv_ne_'
  -- Step 2: Every gate outside `{g₀, g'}` depends on `(a₁, a₂)` ONLY through `P.eval (xOf a₁ a₂) h`.
  have hfactor : ∀ (a₁ a₂ b₁ b₂ : Bool),
      P.eval (xOf a₁ a₂) h = P.eval (xOf b₁ b₂) h →
      ∀ (idx : ℕ) (hidx : idx < g), ⟨idx, hidx⟩ ≠ g₀ → ⟨idx, hidx⟩ ≠ g' →
        P.eval (xOf a₁ a₂) ⟨idx, hidx⟩ = P.eval (xOf b₁ b₂) ⟨idx, hidx⟩ := by
    intro a₁ a₂ b₁ b₂ hh_eq idx
    induction idx using Nat.strong_induction_on with
    | ind idx ih =>
        intro hidx hne0 hne'
        let u : Fin g := ⟨idx, hidx⟩
        by_cases huh : u = h
        · subst huh; exact hh_eq
        · have htr : ∀ ww : B2Wire (m + 2) g, b2WireLt ww u →
              ww ≠ .input i → ww ≠ .input j → ww ≠ .gate g₀ → ww ≠ .gate g' →
              P.trace (xOf a₁ a₂) ww = P.trace (xOf b₁ b₂) ww := by
            intro ww hww hiw hjw h0w h'w
            cases ww with
            | input k =>
                exact hxOf_other a₁ a₂ b₁ b₂ k (fun heq => hiw (by rw [heq])) (fun heq => hjw (by rw [heq]))
            | gate v =>
                exact ih v.val hww v.isLt (fun heq => h0w (by rw [← heq])) (fun heq => h'w (by rw [← heq]))
          rw [P.eval_eq_lines _ u, P.eval_eq_lines _ u]
          have hli := hno_i u hne0 hne'
          have hlj := hno_j u hne0
          have hl0 := hno_g₀ u huh
          have hl' := hno_g' u huh
          rw [htr _ (P.lines_left_lt u) hli.1 hlj.1 hl0.1 hl'.1,
              htr _ (P.lines_right_lt u) hli.2 hlj.2 hl0.2 hl'.2]
  have hout_eq : ∀ a₁ a₂ b₁ b₂,
      P.eval (xOf a₁ a₂) h = P.eval (xOf b₁ b₂) h →
      mod3Fn (m + 2) r (xOf a₁ a₂) = mod3Fn (m + 2) r (xOf b₁ b₂) := by
    intro a₁ a₂ b₁ b₂ hh_eq
    have htr : P.trace (xOf a₁ a₂) out = P.trace (xOf b₁ b₂) out := by
      cases hout : out with
      | input k =>
          exact hxOf_other a₁ a₂ b₁ b₂ k
            (fun heq => hout_ne.1 (by rw [hout, heq]))
            (fun heq => hout_ne.2.1 (by rw [hout, heq]))
      | gate v =>
          exact hfactor a₁ a₂ b₁ b₂ hh_eq v.val v.isLt
            (fun heq => hout_ne.2.2.1 (by rw [hout, ← heq]))
            (fun heq => hout_ne.2.2.2 (by rw [hout, ← heq]))
    rw [hcomp, hcomp] at htr
    exact bool_xor_inj htr
  -- Step 3: Check `mod3Fn` on the 4 pairs `(0,0), (0,1), (1,0), (1,1)` at `y` (`∑ y = r - 1`).
  have hmod : ∀ a₁ a₂, mod3Fn (m + 2) r (xOf a₁ a₂) =
      decide ((r - 1 + (if a₁ then (1 : ZMod 3) else 0) + (if a₂ then (1 : ZMod 3) else 0)) = r) := by
    intro a₁ a₂
    change mod3Fn (m + 2) r (i.insertNth a₁ (j'.insertNth a₂ y)) = _
    rw [mod3Fn_insertNth2]
    unfold mod3Fn
    rw [hy_sum, decide_eq_decide]
    constructor <;> intro heq
    · linear_combination heq
    · linear_combination heq
  have hm00 : mod3Fn (m + 2) r (xOf false false) = false := by
    rw [hmod]; simp only [Bool.false_eq_true, ↓reduceIte, add_zero, decide_eq_false_iff_not]
    intro heq; have h1 : (-1 : ZMod 3) = 0 := by linear_combination heq
    revert h1; decide
  have hm01 : mod3Fn (m + 2) r (xOf false true) = true := by
    rw [hmod]; simp
  have hm10 : mod3Fn (m + 2) r (xOf true false) = true := by
    rw [hmod]; simp
  have hm11 : mod3Fn (m + 2) r (xOf true true) = false := by
    rw [hmod]; simp only [↓reduceIte, decide_eq_false_iff_not]
    intro heq; have h1 : (1 : ZMod 3) = 0 := by linear_combination heq
    revert h1; decide
  have hne_01_00 : P.eval (xOf false true) h ≠ P.eval (xOf false false) h := by
    intro heq; have := hout_eq _ _ _ _ heq; rw [hm01, hm00] at this; cases this
  have hne_01_11 : P.eval (xOf false true) h ≠ P.eval (xOf true true) h := by
    intro heq; have := hout_eq _ _ _ _ heq; rw [hm01, hm11] at this; cases this
  have hne_10_00 : P.eval (xOf true false) h ≠ P.eval (xOf false false) h := by
    intro heq; have := hout_eq _ _ _ _ heq; rw [hm10, hm00] at this; cases this
  have hne_10_11 : P.eval (xOf true false) h ≠ P.eval (xOf true true) h := by
    intro heq; have := hout_eq _ _ _ _ heq; rw [hm10, hm11] at this; cases this
  -- Step 4: Expand `g₀`, `g'`, `h` on `(a₁, a₂)`: `h` cannot be an essential `B2Op`!
  obtain ⟨c₀, hc₀⟩ := linear_eq_xor_const hg₀_lin
  obtain ⟨c', hc'⟩ := linear_eq_xor_const hg'_lin
  have hg₀_ev : ∀ a₁ a₂, P.eval (xOf a₁ a₂) g₀ = xor c₀ (xor a₁ a₂) := by
    intro a₁ a₂
    rw [P.eval_eq_lines _ g₀, hc₀]
    rcases hg₀_in with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · rw [hl, hr]; change xor c₀ (xor (xOf a₁ a₂ i) (xOf a₁ a₂ j)) = _; rw [hxOf_i, hxOf_j]
    · rw [hl, hr]; change xor c₀ (xor (xOf a₁ a₂ j) (xOf a₁ a₂ i)) = _
      rw [hxOf_i, hxOf_j]; cases c₀ <;> cases a₁ <;> cases a₂ <;> rfl
  have hg'_ev : ∀ a₁ a₂, P.eval (xOf a₁ a₂) g' = xor c' (xor a₁ wy) := by
    intro a₁ a₂
    rw [P.eval_eq_lines _ g', hc']
    rcases hg'_in with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · rw [hl, hr]; simp only [B2Program.trace_input, hxOf_i, hw_const]
    · rw [hl, hr]; simp only [B2Program.trace_input, hxOf_i, hw_const, Bool.xor_comm]
  have hh_ev : ∀ a₁ a₂,
      P.eval (xOf a₁ a₂) h =
        (P.lines h).op (P.trace (xOf a₁ a₂) (P.lines h).left)
                       (P.trace (xOf a₁ a₂) (P.lines h).right) :=
    fun a₁ a₂ => P.eval_eq_lines (xOf a₁ a₂) h
  rcases hh_in with ⟨hhl, hhr⟩ | ⟨hhl, hhr⟩
  · simp only [hh_ev, hhl, hhr, B2Program.trace_gate, hg₀_ev, hg'_ev, Bool.false_xor, Bool.true_xor,
      Bool.xor_self] at hne_01_00 hne_01_11 hne_10_00 hne_10_11
    exact b2_no_essential_merge_op (P.lines h).op hh_ess c₀ c' wy
      (by simpa [Bool.false_xor, Bool.true_xor] using hne_01_00)
      (by simpa [Bool.false_xor, Bool.true_xor] using hne_01_11)
      (by simpa [Bool.false_xor, Bool.true_xor] using hne_10_00)
      (by simpa [Bool.false_xor, Bool.true_xor] using hne_10_11)
  · let op_sw : B2Op := fun a₁ a₂ => (P.lines h).op a₂ a₁
    have hop_sw_ess : isEssentialB2Op op_sw = true := isEssentialB2Op_swap (P.lines h).op hh_ess
    simp only [hh_ev, hhl, hhr, B2Program.trace_gate, hg₀_ev, hg'_ev, Bool.false_xor, Bool.true_xor,
      Bool.xor_self] at hne_01_00 hne_01_11 hne_10_00 hne_10_11
    exact b2_no_essential_merge_op op_sw hop_sw_ess c₀ c' wy
      (by simpa [op_sw, Bool.false_xor, Bool.true_xor] using hne_01_00)
      (by simpa [op_sw, Bool.false_xor, Bool.true_xor] using hne_01_11)
      (by simpa [op_sw, Bool.false_xor, Bool.true_xor] using hne_10_00)
      (by simpa [op_sw, Bool.false_xor, Bool.true_xor] using hne_10_11)

/-- **Weighted Full-`B_2` Gate Elimination on `MOD_3` (`9 * n - 18 ≤ 5 * #XOR + 3 * #AND`):**
Every full-16-gate `B2Circuit n 1` computing `xor b (mod3Fn n r x)` for `n ≥ 2` satisfies
**`9 * n - 18 ≤ 5 * C.linearGateCount + 3 * C.nonlinearGateCount`**! -/
theorem mod3_b2_weighted_ge_9n_sub_18 :
    ∀ (n : ℕ), 2 ≤ n → ∀ (r : ZMod 3) (b : Bool) (C : B2Circuit n 1),
      (∀ x, C.eval x 0 = xor b (mod3Fn n r x)) →
      9 * n - 18 ≤ C.weightedSize := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih_n =>
      intro hn2
      by_cases hn2eq : n = 2
      · subst hn2eq; intro _ _ _ _; omega
      · by_cases hn3eq : n = 3
        · subst hn3eq
          intro r b C hcomp
          let SN := b2SimplifyProgram (idSymInMap 3) C.program
          have hnorm := b2SimplifyProgramOv_normalized (idSymInMap 3) (fun _ => none) C.program
          have hwt_le : SN.program.weightedSize ≤ C.weightedSize := by
            have h := b2SimplifyProgramOv_weighted_add_eliminated (idSymInMap 3) (fun _ => none) C.program
            change SN.program.weightedSize + _ = C.weightedSize at h
            omega
          have hsound : ∀ x, (SN.env (C.outputs 0)).eval SN.program x = xor b (mod3Fn 3 r x) := by
            intro x
            have h := b2SimplifyProgramOv_sound (idSymInMap 3) (fun _ => none) C.program x
              (fun _ _ h => by cases h) (C.outputs 0)
            have hmap : (fun i => (idSymInMap 3 i).eval .empty x) = x := by
              funext i; simp [idSymInMap, B2SymWire.eval]
            rw [hmap] at h; exact h.trans (hcomp x)
          cases hout : SN.env (C.outputs 0) with
          | const c =>
              exfalso
              obtain ⟨x, y, hxy⟩ := (mod3Fn_hasQ23 (n := 3) (by omega) r).nonconst (by omega)
              have hx := hsound x; rw [hout] at hx
              have hy := hsound y; rw [hout] at hy
              exact hxy (bool_xor_inj (hx.symm.trans hy))
          | wire neg w =>
              let C' : B2Circuit 3 1 := ⟨SN.size, SN.program, fun _ => w⟩
              have hcomp' : ∀ x, C'.eval x 0 = xor (xor b neg) (mod3Fn 3 r x) := by
                intro x
                have h := hsound x; rw [hout] at h
                simp only [B2SymWire.eval] at h
                change SN.program.trace x w = xor (xor b neg) (mod3Fn 3 r x)
                have h2 := (bool_xor_eq_iff neg (SN.program.trace x w) _).mp h
                rw [h2]; cases b <;> cases neg <;> cases mod3Fn 3 r x <;> rfl
              have hsz3 : 3 ≤ C'.size := mod3_b2_size_ge_2n_minus_3 (by omega) r (xor b neg) C' hcomp'
              have hsum := SN.program.linearGateCount_add_nonlinearGateCount_eq_of_essential
                (fun u => (hnorm u).2)
              unfold B2Circuit.weightedSize B2Program.weightedSize at hwt_le ⊢
              change 3 ≤ SN.size at hsz3
              omega
        · -- `4 ≤ n`! Write `n = m + 2` with `2 ≤ m` so `Fin (m + 2)` matches `b2Restrict2InMap`.
          obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
          have hm2 : 2 ≤ m := by omega
          -- Inner strong induction on `s = C.size`!
          suffices hinner : ∀ (s : ℕ) (r : ZMod 3) (b : Bool) (C : B2Circuit (m + 2) 1),
              C.size = s →
              (∀ x, C.eval x 0 = xor b (mod3Fn (m + 2) r x)) →
              9 * (m + 2) - 18 ≤ C.weightedSize from
            fun r b C hcomp => hinner C.size r b C rfl hcomp
          intro s
          induction s using Nat.strong_induction_on with
          | ind s ih_s =>
              intro r b C hCsize hcomp
              -- Normalize `C` upfront: WLOG every gate has `left ≠ right` and `isEssentialB2Op = true`.
              suffices hnorm_goal : ∀ (b : Bool) (C : B2Circuit (m + 2) 1),
                  C.size ≤ s →
                  (∀ u : Fin C.size, (C.program.lines u).left ≠ (C.program.lines u).right ∧
                    isEssentialB2Op (C.program.lines u).op = true) →
                  (∀ x, C.eval x 0 = xor b (mod3Fn (m + 2) r x)) →
                  9 * (m + 2) - 18 ≤ C.weightedSize by
                let SN := b2SimplifyProgram (idSymInMap (m + 2)) C.program
                have hsz_SN : SN.size ≤ s := by
                  have h := b2SimplifyProgramOv_size_add_eliminated (idSymInMap (m + 2)) (fun _ => none) C.program
                  change SN.size + _ = C.size at h; omega
                have hwt_SN : SN.program.weightedSize ≤ C.weightedSize := by
                  have h := b2SimplifyProgramOv_weighted_add_eliminated (idSymInMap (m + 2)) (fun _ => none) C.program
                  change SN.program.weightedSize + _ = C.weightedSize at h; omega
                have hsound : ∀ x, (SN.env (C.outputs 0)).eval SN.program x = xor b (mod3Fn (m + 2) r x) := by
                  intro x
                  have h := b2SimplifyProgramOv_sound (idSymInMap (m + 2)) (fun _ => none) C.program x
                    (fun _ _ h => by cases h) (C.outputs 0)
                  have hmap : (fun i => (idSymInMap (m + 2) i).eval .empty x) = x := by
                    funext i; simp [idSymInMap, B2SymWire.eval]
                  rw [hmap] at h; exact h.trans (hcomp x)
                cases hout : SN.env (C.outputs 0) with
                | const c =>
                    exfalso
                    obtain ⟨x, y, hxy⟩ := (mod3Fn_hasQ23 (n := m + 2) (by omega) r).nonconst (by omega)
                    have hx := hsound x; rw [hout] at hx
                    have hy := hsound y; rw [hout] at hy
                    exact hxy (bool_xor_inj (hx.symm.trans hy))
                | wire neg w =>
                    let C' : B2Circuit (m + 2) 1 := ⟨SN.size, SN.program, fun _ => w⟩
                    have hcomp' : ∀ x, C'.eval x 0 = xor (xor b neg) (mod3Fn (m + 2) r x) := by
                      intro x
                      have h := hsound x; rw [hout] at h
                      simp only [B2SymWire.eval] at h
                      change SN.program.trace x w = xor (xor b neg) (mod3Fn (m + 2) r x)
                      have h2 := (bool_xor_eq_iff neg (SN.program.trace x w) _).mp h
                      rw [h2]; cases b <;> cases neg <;> cases mod3Fn (m + 2) r x <;> rfl
                    exact le_trans (hnorm_goal (xor b neg) C' hsz_SN
                      (b2SimplifyProgramOv_normalized (idSymInMap (m + 2)) (fun _ => none) C.program)
                      hcomp') hwt_SN
              clear b C hCsize hcomp
              intro b C hCsize hnorm hcomp
              have hsmaller : ∀ (b' : Bool) (C' : B2Circuit (m + 2) 1),
                  C'.size < C.size → C'.weightedSize ≤ C.weightedSize →
                  (∀ x, C'.eval x 0 = xor b' (mod3Fn (m + 2) r x)) →
                  9 * (m + 2) - 18 ≤ C.weightedSize := fun b' C' hlt hwt hcp =>
                le_trans (ih_s C'.size (by omega) r b' C' rfl hcp) hwt
              have hfin_pos : 0 < m + 2 := by omega
              -- P1: Eliminate dead gates via `b2_exists_deleteDeadGate`.
              by_cases hused : ∀ u : Fin C.size, C.outputs 0 = .gate u ∨
                  ∃ v : Fin C.size, (C.program.lines v).left = .gate u ∨
                    (C.program.lines v).right = .gate u
              · -- Helper: 1-variable restriction `x_i := a` winning whenever `9 ≤ gateSetWeight S.eliminated`.
                have hwin_1var : ∀ (i : Fin (m + 2)) (a : Bool),
                    let S := b2SimplifyProgram (b2RestrictInMap i a) C.program
                    9 ≤ C.program.gateSetWeight S.eliminated →
                    9 * (m + 2) - 18 ≤ C.weightedSize := by
                  intro i a S hwt9
                  let r' : ZMod 3 := r - if a then (1 : ZMod 3) else 0
                  have hsound : ∀ y : Fin (m + 1) → Bool,
                      (S.env (C.outputs 0)).eval S.program y = xor b (mod3Fn (m + 1) r' y) := by
                    intro y
                    have h := b2SimplifyProgramOv_sound (b2RestrictInMap i a) (fun _ => none) C.program y
                      (fun _ _ h => by cases h) (C.outputs 0)
                    rw [b2RestrictInMap_eval] at h
                    have hm' := congrFun (restrictFn_mod3Fn (n := m + 1) r i a) y
                    exact h.trans ((hcomp _).trans (congrArg (xor b) hm'))
                  cases hout : S.env (C.outputs 0) with
                  | const c =>
                      exfalso
                      obtain ⟨x, y, hxy⟩ := (mod3Fn_hasQ23 (n := m + 1) (by omega) r').nonconst (by omega)
                      have hx := hsound x; rw [hout] at hx
                      have hy := hsound y; rw [hout] at hy
                      exact hxy (bool_xor_inj (hx.symm.trans hy))
                  | wire neg w =>
                      let C' : B2Circuit (m + 1) 1 := ⟨S.size, S.program, fun _ => w⟩
                      have hcomp' : ∀ y, C'.eval y 0 = xor (xor b neg) (mod3Fn (m + 1) r' y) := by
                        intro y
                        have h := hsound y; rw [hout] at h
                        simp only [B2SymWire.eval] at h
                        change S.program.trace y w = xor (xor b neg) (mod3Fn (m + 1) r' y)
                        have h2 := (bool_xor_eq_iff neg (S.program.trace y w) _).mp h
                        rw [h2]; cases b <;> cases neg <;> cases mod3Fn (m + 1) r' y <;> rfl
                      have hrec := ih_n (m + 1) (by omega) (by omega) r' (xor b neg) C' hcomp'
                      have hcons := b2SimplifyProgramOv_weighted_add_eliminated (b2RestrictInMap i a) (fun _ => none) C.program
                      change C'.weightedSize + C.program.gateSetWeight S.eliminated = C.weightedSize at hcons
                      omega
                -- **Case 1:** Some input `i` feeds `≥ 3` distinct gates → fix `x_i := false`, kills `≥ 3` gates (wt `≥ 9`).
                by_cases hcase1 : ∃ (i : Fin (m + 2)) (g₁ g₂ g₃ : Fin C.size),
                    g₁ ≠ g₂ ∧ g₁ ≠ g₃ ∧ g₂ ≠ g₃ ∧
                    ((C.program.lines g₁).left = .input i ∨ (C.program.lines g₁).right = .input i) ∧
                    ((C.program.lines g₂).left = .input i ∨ (C.program.lines g₂).right = .input i) ∧
                    ((C.program.lines g₃).left = .input i ∨ (C.program.lines g₃).right = .input i)
                · obtain ⟨i, g₁, g₂, g₃, h12, h13, h23, hr1, hr2, hr3⟩ := hcase1
                  apply hwin_1var i false
                  let S := b2SimplifyProgram (b2RestrictInMap i false) C.program
                  have hi_const : S.env (.input i) = .const false :=
                    b2SimplifyProgramOv_env_input_const (b2RestrictInMap i false) i false
                      (b2RestrictInMap_self i false) (fun _ => none) C.program
                  have he : ∀ u : Fin C.size,
                      ((C.program.lines u).left = .input i ∨ (C.program.lines u).right = .input i) →
                      u ∈ S.eliminated := by
                    intro u hru
                    apply b2SimplifyProgramOv_elim_of_const_arg (b2RestrictInMap i false) (fun _ => none)
                      C.program u false
                    rcases hru with hl | hr
                    · left; rw [hl]; exact hi_const
                    · right; rw [hr]; exact hi_const
                  have hsub : ({g₁, g₂, g₃} : Finset (Fin C.size)) ⊆ S.eliminated := by
                    intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                    rcases hv with rfl | rfl | rfl
                    · exact he v hr1
                    · exact he v hr2
                    · exact he v hr3
                  have hcard : ({g₁, g₂, g₃} : Finset (Fin C.size)).card = 3 := by
                    rw [Finset.card_insert_of_notMem, Finset.card_pair h23]
                    simp [h12, h13]
                  have hwt3 := C.program.gateSetWeight_ge_three_mul (fun u => (hnorm u).2) {g₁, g₂, g₃}
                  have hmono := C.program.gateSetWeight_mono hsub
                  exact le_trans (by omega : 9 ≤ C.program.gateSetWeight {g₁, g₂, g₃}) hmono
                · -- **Case 2:** Some input `i` feeds `≥ 2` distinct gates, one of which `g₁` is `AND`-type!
                  by_cases hcase2 : ∃ (i : Fin (m + 2)) (g₁ g₂ : Fin C.size),
                      g₁ ≠ g₂ ∧ isAndTypeB2Op (C.program.lines g₁).op = true ∧
                      ((C.program.lines g₁).left = .input i ∨ (C.program.lines g₁).right = .input i) ∧
                      ((C.program.lines g₂).left = .input i ∨ (C.program.lines g₂).right = .input i)
                  · obtain ⟨i, g₁, g₂, h12, hg₁_and, hr1, hr2⟩ := hcase2
                    -- Choose the controlling value `a` of `g₁` on the side reading `.input i`!
                    have hctrl : ∃ a c : Bool,
                        let S := b2SimplifyProgram (b2RestrictInMap i a) C.program
                        g₁ ∈ S.eliminated ∧ S.env (.gate g₁) = .const c := by
                      rcases hr1 with hl | hr
                      · obtain ⟨a, c, hc, _⟩ := andType_exists_controlling_left hg₁_and
                        refine ⟨a, c, b2SimplifyProgramOv_const_of_controlling_left
                          (b2RestrictInMap i a) (fun _ => none) C.program g₁ a c rfl hc ?_⟩
                        rw [hl]
                        exact b2SimplifyProgramOv_env_input_const (b2RestrictInMap i a) i a
                          (b2RestrictInMap_self i a) (fun _ => none) C.program
                      · obtain ⟨a, c, hc, _⟩ := andType_exists_controlling_right hg₁_and
                        refine ⟨a, c, b2SimplifyProgramOv_const_of_controlling_right
                          (b2RestrictInMap i a) (fun _ => none) C.program g₁ a c rfl hc ?_⟩
                        rw [hr]
                        exact b2SimplifyProgramOv_env_input_const (b2RestrictInMap i a) i a
                          (b2RestrictInMap_self i a) (fun _ => none) C.program
                    obtain ⟨a, c, hg₁_elim, hg₁_const⟩ := hctrl
                    let S := b2SimplifyProgram (b2RestrictInMap i a) C.program
                    have hi_const : S.env (.input i) = .const a :=
                      b2SimplifyProgramOv_env_input_const (b2RestrictInMap i a) i a
                        (b2RestrictInMap_self i a) (fun _ => none) C.program
                    have hg₂_elim : g₂ ∈ S.eliminated := by
                      apply b2SimplifyProgramOv_elim_of_const_arg (b2RestrictInMap i a) (fun _ => none)
                        C.program g₂ a
                      rcases hr2 with hl | hr
                      · left; rw [hl]; exact hi_const
                      · right; rw [hr]; exact hi_const
                    -- `g₁` cannot be output (else `MOD_3` on `m + 1 ≥ 3` vars is constant!).
                    have hg₁_not_out : C.outputs 0 ≠ .gate g₁ := by
                      intro hout
                      let r' : ZMod 3 := r - if a then (1 : ZMod 3) else 0
                      obtain ⟨x, y, hxy⟩ := (mod3Fn_hasQ23 (n := m + 1) (by omega) r').nonconst (by omega)
                      have hsound : ∀ z : Fin (m + 1) → Bool,
                          (S.env (C.outputs 0)).eval S.program z = xor b (mod3Fn (m + 1) r' z) := by
                        intro z
                        have h := b2SimplifyProgramOv_sound (b2RestrictInMap i a) (fun _ => none)
                          C.program z (fun _ _ h => by cases h) (C.outputs 0)
                        rw [b2RestrictInMap_eval] at h
                        exact h.trans ((hcomp _).trans (congrArg (xor b)
                          (congrFun (restrictFn_mod3Fn (n := m + 1) r i a) z)))
                      have hx := hsound x; rw [hout, hg₁_const] at hx
                      have hy := hsound y; rw [hout, hg₁_const] at hy
                      exact hxy (bool_xor_inj (hx.symm.trans hy))
                    -- Check if `g₁` has ANY reader `h ≠ g₂`!
                    by_cases hex_h : ∃ h : Fin C.size, h ≠ g₂ ∧
                        ((C.program.lines h).left = .gate g₁ ∨ (C.program.lines h).right = .gate g₁)
                    · obtain ⟨h, hh_ne_g₂, hh_read⟩ := hex_h
                      have hg₁_ne_h : g₁ ≠ h := by
                        intro heq; subst heq
                        rcases hh_read with hl | hr
                        · have hlt := C.program.lines_left_lt g₁; rw [hl] at hlt; exact lt_irrefl _ hlt
                        · have hlt := C.program.lines_right_lt g₁; rw [hr] at hlt; exact lt_irrefl _ hlt
                      have hh_elim : h ∈ S.eliminated := by
                        apply b2SimplifyProgramOv_elim_of_const_arg (b2RestrictInMap i a) (fun _ => none)
                          C.program h c
                        rcases hh_read with hl | hr
                        · left; rw [hl]; exact hg₁_const
                        · right; rw [hr]; exact hg₁_const
                      apply hwin_1var i a
                      have hsub : ({g₁, g₂, h} : Finset (Fin C.size)) ⊆ S.eliminated := by
                        intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                        rcases hv with rfl | rfl | rfl
                        · exact hg₁_elim
                        · exact hg₂_elim
                        · exact hh_elim
                      have hcard : ({g₁, g₂, h} : Finset (Fin C.size)).card = 3 := by
                        rw [Finset.card_insert_of_notMem, Finset.card_pair hh_ne_g₂.symm]
                        simp [h12, hg₁_ne_h]
                      have hwt3 := C.program.gateSetWeight_ge_three_mul (fun u => (hnorm u).2) {g₁, g₂, h}
                      have hmono := C.program.gateSetWeight_mono hsub
                      exact le_trans (by omega : 9 ≤ C.program.gateSetWeight {g₁, g₂, h}) hmono
                    · -- `g₂` is the SOLE reader of `g₁` (and reads BOTH `.gate g₁` and `.input i`)!
                      -- Replace `g₂` with a single gate `op'(x_i, w_other)` and delete dead `g₁`!
                      -- Weight drops strictly from `3 + w(g₂) ≥ 6` to `≤ 5`, AND `size` drops by `1`!
                      push Not at hex_h
                      have hg₂_reads_g₁ : (C.program.lines g₂).left = .gate g₁ ∨
                          (C.program.lines g₂).right = .gate g₁ := by
                        rcases hused g₁ with hout | ⟨v, hv⟩
                        · exact absurd hout hg₁_not_out
                        · by_cases hvg₂ : v = g₂
                          · subst hvg₂; exact hv
                          · rcases hv with hl | hr
                            · exact absurd hl (hex_h v hvg₂).1
                            · exact absurd hr (hex_h v hvg₂).2
                      have hg₁_lt_g₂ : g₁.val < g₂.val := by
                        rcases hg₂_reads_g₁ with hl | hr
                        · have hlt := C.program.lines_left_lt g₂; rw [hl] at hlt; exact hlt
                        · have hlt := C.program.lines_right_lt g₂; rw [hr] at hlt; exact hlt
                      -- Extract `w_other` (the other input of `g₁`, strictly before `g₁ < g₂`).
                      have hw_other_ex : ∃ (w_other : B2Wire (m + 2) C.size) (op' : B2Op),
                          b2WireLt w_other g₁ ∧ b2WireLt w_other g₂ ∧
                          ∀ x : Fin (m + 2) → Bool,
                            op' (x i) (C.program.trace x w_other) = C.program.eval x g₂ := by
                        have htr_lt : ∀ ww : B2Wire (m + 2) C.size, b2WireLt ww g₁ → b2WireLt ww g₂ := by
                          intro ww hww; cases ww with
                          | input _ => trivial
                          | gate v => exact lt_trans hww hg₁_lt_g₂
                        rcases hr1 with h1l | h1r
                        · let w_o := (C.program.lines g₁).right
                          have hwlt1 : b2WireLt w_o g₁ := C.program.lines_right_lt g₁
                          have hwlt : b2WireLt w_o g₂ := htr_lt w_o hwlt1
                          rcases hg₂_reads_g₁ with h2l | h2r
                          · have h2r_i : (C.program.lines g₂).right = .input i := by
                              rcases hr2 with h2il | h2ir
                              · exfalso; rw [h2l] at h2il; cases h2il
                              · exact h2ir
                            refine ⟨w_o, fun a₁ a₂ => (C.program.lines g₂).op ((C.program.lines g₁).op a₁ a₂) a₁,
                              hwlt1, hwlt, fun x => ?_⟩
                            rw [C.program.eval_eq_lines x g₂, h2l, h2r_i, B2Program.trace_gate,
                              B2Program.trace_input, C.program.eval_eq_lines x g₁, h1l, B2Program.trace_input]
                          · have h2l_i : (C.program.lines g₂).left = .input i := by
                              rcases hr2 with h2il | h2ir
                              · exact h2il
                              · exfalso; rw [h2r] at h2ir; cases h2ir
                            refine ⟨w_o, fun a₁ a₂ => (C.program.lines g₂).op a₁ ((C.program.lines g₁).op a₁ a₂),
                              hwlt1, hwlt, fun x => ?_⟩
                            rw [C.program.eval_eq_lines x g₂, h2l_i, h2r, B2Program.trace_gate,
                              B2Program.trace_input, C.program.eval_eq_lines x g₁, h1l, B2Program.trace_input]
                        · let w_o := (C.program.lines g₁).left
                          have hwlt1 : b2WireLt w_o g₁ := C.program.lines_left_lt g₁
                          have hwlt : b2WireLt w_o g₂ := htr_lt w_o hwlt1
                          rcases hg₂_reads_g₁ with h2l | h2r
                          · have h2r_i : (C.program.lines g₂).right = .input i := by
                              rcases hr2 with h2il | h2ir
                              · exfalso; rw [h2l] at h2il; cases h2il
                              · exact h2ir
                            refine ⟨w_o, fun a₁ a₂ => (C.program.lines g₂).op ((C.program.lines g₁).op a₂ a₁) a₁,
                              hwlt1, hwlt, fun x => ?_⟩
                            rw [C.program.eval_eq_lines x g₂, h2l, h2r_i, B2Program.trace_gate,
                              B2Program.trace_input, C.program.eval_eq_lines x g₁, h1r, B2Program.trace_input]
                          · have h2l_i : (C.program.lines g₂).left = .input i := by
                              rcases hr2 with h2il | h2ir
                              · exact h2il
                              · exfalso; rw [h2r] at h2ir; cases h2ir
                            refine ⟨w_o, fun a₁ a₂ => (C.program.lines g₂).op a₁ ((C.program.lines g₁).op a₂ a₁),
                              hwlt1, hwlt, fun x => ?_⟩
                            rw [C.program.eval_eq_lines x g₂, h2l_i, h2r, B2Program.trace_gate,
                              B2Program.trace_input, C.program.eval_eq_lines x g₁, h1r, B2Program.trace_input]
                      obtain ⟨w_other, op', hw_lt_g₁, hw_lt_g₂, hop'⟩ := hw_other_ex
                      obtain ⟨Q, hQ_ev, hQ_g₂, hQ_ne, hQ_lin, hQ_nl⟩ :=
                        b2_exists_replaceGate_on (fun _ => True) C.program g₂ op' (.input i) w_other
                          trivial hw_lt_g₂ (fun x _ => hop' x)
                      have hdead_Q : ∀ v : Fin C.size,
                          (Q.lines v).left ≠ .gate g₁ ∧ (Q.lines v).right ≠ .gate g₁ := by
                        intro v
                        by_cases hvg₂ : v = g₂
                        · subst hvg₂; rw [hQ_g₂]
                          refine ⟨by simp, fun hEq => ?_⟩
                          cases w_other with
                          | input _ => simp at hEq
                          | gate u =>
                              have hu : u = g₁ := by simpa using hEq
                              subst hu; exact lt_irrefl _ hw_lt_g₁
                        · rw [hQ_ne v hvg₂]; exact hex_h v hvg₂
                      obtain ⟨k, hk, Q', ρ, hρ_ev, _, hQ'_lin, hQ'_nl⟩ :=
                        b2_exists_deleteDeadGate Q g₁ hfin_pos hdead_Q
                      let C' : B2Circuit (m + 2) 1 := ⟨k, Q', fun _ => ρ (C.outputs 0)⟩
                      have hC'_comp : ∀ x, C'.eval x 0 = xor b (mod3Fn (m + 2) r x) := by
                        intro x
                        change Q'.trace x (ρ (C.outputs 0)) = xor b (mod3Fn (m + 2) r x)
                        rw [hρ_ev x (C.outputs 0) hg₁_not_out]
                        have htr : Q.trace x (C.outputs 0) = C.program.trace x (C.outputs 0) := by
                          cases C.outputs 0 with
                          | input _ => rfl
                          | gate v => exact congrFun (hQ_ev x trivial) v
                        rw [htr]; exact hcomp x
                      have hC'_wt : C'.weightedSize ≤ C.weightedSize := by
                        have hQ_g₁ : Q.lines g₁ = C.program.lines g₁ := hQ_ne g₁ h12
                        rw [hQ_g₁] at hQ'_lin hQ'_nl
                        have hg₂_wt : 3 ≤ 5 * (if isLinearB2Op (C.program.lines g₂).op = true then 1 else 0) +
                            3 * (if isAndTypeB2Op (C.program.lines g₂).op = true then 1 else 0) := by
                          rcases (isEssentialB2Op_iff_linear_or_andType _).mp (hnorm g₂).2 with hl | ha
                          · simp [hl]; omega
                          · simp [ha]
                        have hop'_wt : 5 * (if isLinearB2Op op' = true then 1 else 0) +
                            3 * (if isAndTypeB2Op op' = true then 1 else 0) ≤ 5 := by
                          by_cases hl : isLinearB2Op op' = true
                          · have ha : isAndTypeB2Op op' = false := by unfold isAndTypeB2Op; simp [hl]
                            simp [hl, ha]
                          · split_ifs <;> simp_all
                        have hg₁_lin_f : isLinearB2Op (C.program.lines g₁).op = false := by
                          cases hl : isLinearB2Op (C.program.lines g₁).op
                          · rfl
                          · unfold isAndTypeB2Op at hg₁_and; simp [hl] at hg₁_and
                        simp only [hg₁_and, hg₁_lin_f, Bool.false_eq_true, ↓reduceIte, add_zero] at hQ'_lin hQ'_nl
                        dsimp only [C', B2Circuit.weightedSize, B2Program.weightedSize]
                        omega
                      exact hsmaller b C' (by change k < C.size; omega) hC'_wt hC'_comp
                  · -- **Case 3:** Every input has `fanout ≤ 2`, AND every `fanout = 2` input feeds ONLY linear gates!
                    push Not at hcase1 hcase2
                    -- `C.size > 0` because `mod3Fn (m + 2) r` cannot be a single input wire!
                    have hCpos : 0 < C.size := by
                      by_contra h0
                      have hsz0 : C.size = 0 := by omega
                      cases hout : C.outputs 0 with
                      | gate u => have := u.isLt; omega
                      | input k =>
                          exact HasQ23.output_ne_input (by omega) (mod3Fn_hasQ23 (n := m + 2) (by omega) r) hcomp k hout
                    let g₀ : Fin C.size := ⟨0, hCpos⟩
                    have hg₀_inputs : ∃ i j : Fin (m + 2),
                        (C.program.lines g₀).left = .input i ∧ (C.program.lines g₀).right = .input j ∧ i ≠ j := by
                      cases hl : (C.program.lines g₀).left with
                      | gate v =>
                          have hlt := C.program.lines_left_lt g₀; rw [hl] at hlt; simp [g₀, b2WireLt] at hlt
                      | input i =>
                          cases hr : (C.program.lines g₀).right with
                          | gate v =>
                              have hlt := C.program.lines_right_lt g₀; rw [hr] at hlt; simp [g₀, b2WireLt] at hlt
                          | input j =>
                              refine ⟨i, j, rfl, rfl, fun heq => (hnorm g₀).1 (by rw [hl, hr, heq])⟩
                    obtain ⟨i₀, j₀, hgl₀, hgr₀, hij₀⟩ := hg₀_inputs
                    -- By `HasQ23`, at least one of `i₀, j₀` has another reader `g' ≠ g₀`!
                    have hex_other := HasQ23.exists_other_reader_of_input_gate (by omega)
                      (mod3Fn_hasQ23 (n := m + 2) (by omega) r) hcomp g₀ hij₀ hgl₀ hgr₀
                    -- Orient `(i, j)` symmetrically so `i` ALWAYS has another reader `g' ≠ g₀`!
                    have horient : ∃ (i : Fin (m + 2)) (j' : Fin (m + 1)) (g' : Fin C.size),
                        g' ≠ g₀ ∧
                        (((C.program.lines g₀).left = .input i ∧ (C.program.lines g₀).right = .input (i.succAbove j')) ∨
                         ((C.program.lines g₀).left = .input (i.succAbove j') ∧ (C.program.lines g₀).right = .input i)) ∧
                        ((C.program.lines g').left = .input i ∨ (C.program.lines g').right = .input i) := by
                      rcases hex_other with ⟨g', hg'ne, hg'il | hg'ir | hg'jl | hg'jr⟩
                      · obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hij₀.symm
                        exact ⟨i₀, j', g', hg'ne, Or.inl ⟨hgl₀, by rw [hgr₀, hj']⟩, Or.inl hg'il⟩
                      · obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hij₀.symm
                        exact ⟨i₀, j', g', hg'ne, Or.inl ⟨hgl₀, by rw [hgr₀, hj']⟩, Or.inr hg'ir⟩
                      · obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hij₀
                        exact ⟨j₀, j', g', hg'ne, Or.inr ⟨by rw [hgl₀, hj'], hgr₀⟩, Or.inl hg'jl⟩
                      · obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hij₀
                        exact ⟨j₀, j', g', hg'ne, Or.inr ⟨by rw [hgl₀, hj'], hgr₀⟩, Or.inr hg'jr⟩
                    obtain ⟨i, j', g', hg'_ne_0, hg₀_in, hg'_reads_i⟩ := horient
                    let j : Fin (m + 2) := i.succAbove j'
                    have hij : i ≠ j := (Fin.succAbove_ne i j').symm
                    have hg₀_reads_i : (C.program.lines g₀).left = .input i ∨ (C.program.lines g₀).right = .input i := by
                      rcases hg₀_in with ⟨hl, _⟩ | ⟨_, hr⟩
                      · exact Or.inl hl
                      · exact Or.inr hr
                    have hg₀_reads_j : (C.program.lines g₀).left = .input j ∨ (C.program.lines g₀).right = .input j := by
                      rcases hg₀_in with ⟨_, hr⟩ | ⟨hl, _⟩
                      · exact Or.inr hr
                      · exact Or.inl hl
                    -- Because `fanout(i) ≥ 2` and Cases 1–2 failed: `g₀` and `g'` are the ONLY readers of `i`, and BOTH are linear!
                    have hno_other_i : ∀ u : Fin C.size, u ≠ g₀ → u ≠ g' →
                        (C.program.lines u).left ≠ .input i ∧ (C.program.lines u).right ≠ .input i := by
                      intro u hu0 hu'
                      exact hcase1 i g₀ g' u hg'_ne_0.symm hu0.symm hu'.symm hg₀_reads_i hg'_reads_i
                    have hg₀_lin : isLinearB2Op (C.program.lines g₀).op = true := by
                      rcases (isEssentialB2Op_iff_linear_or_andType _).mp (hnorm g₀).2 with hl | ha
                      · exact hl
                      · exfalso
                        have hcon := hcase2 i g₀ g' hg'_ne_0.symm ha hg₀_reads_i
                        rcases hg'_reads_i with hli | hri
                        · exact hcon.1 hli
                        · exact hcon.2 hri
                    have hg'_lin : isLinearB2Op (C.program.lines g').op = true := by
                      rcases (isEssentialB2Op_iff_linear_or_andType _).mp (hnorm g').2 with hl | ha
                      · exact hl
                      · exfalso
                        have hcon := hcase2 i g' g₀ hg'_ne_0 ha hg'_reads_i
                        rcases hg₀_reads_i with hli | hri
                        · exact hcon.1 hli
                        · exact hcon.2 hri
                    obtain ⟨c₀, hc₀⟩ := linear_eq_xor_const hg₀_lin
                    obtain ⟨c', hc'⟩ := linear_eq_xor_const hg'_lin
                    have hg₀_ev : ∀ x : Fin (m + 2) → Bool, C.program.eval x g₀ = xor c₀ (xor (x i) (x j)) := by
                      intro x
                      rw [C.program.eval_eq_lines x g₀, hc₀]
                      rcases hg₀_in with ⟨hl, hr⟩ | ⟨hl, hr⟩
                      · rw [hl, hr]; rfl
                      · rw [hl, hr]; change xor c₀ (xor (x j) (x i)) = _
                        cases c₀ <;> cases x i <;> cases x j <;> rfl
                    -- Helper: delete a linear gate `u` equivalent to `xor neg w_rep` (`w_rep < u`) via inner IH!
                    have hdel_equiv : ∀ (u : Fin C.size) (neg : Bool) (w_rep : B2Wire (m + 2) C.size),
                        b2WireLt w_rep u →
                        (∀ x, xor neg (C.program.trace x w_rep) = C.program.eval x u) →
                        9 * (m + 2) - 18 ≤ C.weightedSize := by
                      intro u neg w_rep hlt heq
                      obtain ⟨k, hk, Q, ρ, hρ_ev, hQ_lin, hQ_nl⟩ :=
                        b2_exists_deleteGate_of_equiv_on (fun _ => True) C.program u neg w_rep hlt (fun x _ => heq x)
                      let C' : B2Circuit (m + 2) 1 := ⟨k, Q, fun _ => (ρ (C.outputs 0)).2⟩
                      have hC'_comp : ∀ x, C'.eval x 0 = xor (xor b (ρ (C.outputs 0)).1) (mod3Fn (m + 2) r x) := by
                        intro x
                        have h1 := hρ_ev x (C.outputs 0) trivial
                        rw [show C.program.trace x (C.outputs 0) = xor b (mod3Fn (m + 2) r x) from hcomp x] at h1
                        change Q.trace x (ρ (C.outputs 0)).2 = _
                        have h2 := (bool_xor_eq_iff (ρ (C.outputs 0)).1 (Q.trace x (ρ (C.outputs 0)).2) _).mp h1
                        rw [h2]; cases b <;> cases (ρ (C.outputs 0)).1 <;> cases mod3Fn (m + 2) r x <;> rfl
                      have hC'_wt : C'.weightedSize ≤ C.weightedSize := by
                        dsimp only [C', B2Circuit.weightedSize, B2Program.weightedSize]; omega
                      exact hsmaller _ C' (by change k < C.size; omega) hC'_wt hC'_comp
                    -- Rule out `g'` reading `.gate g₀` (since `x_i ⊕ (x_i ⊕ x_j) = x_j`!) or `.input j` (since `g' = g₀ ⊕ c`!)
                    by_cases hg'_reads_g₀ : (C.program.lines g').left = .gate g₀ ∨ (C.program.lines g').right = .gate g₀
                    · apply hdel_equiv g' (xor c' c₀) (.input j) trivial
                      intro x
                      rw [C.program.eval_eq_lines x g', hc']
                      rcases hg'_reads_g₀ with hl0 | hr0
                      · have hri : (C.program.lines g').right = .input i := by
                          rcases hg'_reads_i with hli | hri
                          · exfalso; rw [hl0] at hli; cases hli
                          · exact hri
                        simp only [hl0, hri, B2Program.trace_gate, B2Program.trace_input, hg₀_ev x]
                        cases c' <;> cases c₀ <;> cases x i <;> cases x j <;> rfl
                      · have hli : (C.program.lines g').left = .input i := by
                          rcases hg'_reads_i with hli | hri
                          · exact hli
                          · exfalso; rw [hr0] at hri; cases hri
                        simp only [hli, hr0, B2Program.trace_gate, B2Program.trace_input, hg₀_ev x]
                        cases c' <;> cases c₀ <;> cases x i <;> cases x j <;> rfl
                    · by_cases hg'_reads_j : (C.program.lines g').left = .input j ∨ (C.program.lines g').right = .input j
                      · have hg₀_lt_g' : b2WireLt (.gate g₀ : B2Wire (m + 2) C.size) g' := by
                          change (0 : ℕ) < g'.val
                          have hne : g'.val ≠ 0 := fun h => hg'_ne_0 (Fin.ext h)
                          omega
                        apply hdel_equiv g' (xor c' c₀) (.gate g₀) hg₀_lt_g'
                        intro x
                        rw [C.program.eval_eq_lines x g', hc', B2Program.trace_gate, hg₀_ev x]
                        rcases hg'_reads_j with hlj | hrj
                        · have hri : (C.program.lines g').right = .input i := by
                            rcases hg'_reads_i with hli | hri
                            · exfalso; rw [hlj] at hli; exact hij (by simpa using hli.symm)
                            · exact hri
                          rw [hlj, hri, B2Program.trace_input, B2Program.trace_input]
                          cases c' <;> cases c₀ <;> cases x i <;> cases x j <;> rfl
                        · have hli : (C.program.lines g').left = .input i := by
                            rcases hg'_reads_i with hli | hri
                            · exact hli
                            · exfalso; rw [hrj] at hri; exact hij (by simpa using hri.symm)
                          rw [hli, hrj, B2Program.trace_input, B2Program.trace_input]
                          cases c' <;> cases c₀ <;> cases x i <;> cases x j <;> rfl
                      · -- `g₀` cannot be `C.outputs 0` (since `m + 2 ≥ 4`, pick `k ∉ {i, j}`: `mod3Fn` depends on `k`, `g₀` doesn't!).
                        have hg₀_not_out : C.outputs 0 ≠ .gate g₀ := by
                          intro hout
                          obtain ⟨k', hk'⟩ : ∃ k : Fin (m + 2), k ≠ i ∧ k ≠ j := by
                            let T : Finset (Fin (m + 2)) := {i, j}
                            have hlt : T.card < (Finset.univ : Finset (Fin (m + 2))).card := by
                              have h1 : T.card ≤ 2 := Finset.card_le_two
                              have h2 : (Finset.univ : Finset (Fin (m + 2))).card = m + 2 := by simp
                              omega
                            obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
                            simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
                            exact ⟨k, hk.1, hk.2⟩
                          obtain ⟨x, hx⟩ := mod3Fn_dependsOnAll (n := m + 2) (by omega) r k'
                          have h1 := hcomp x
                          have h2 := hcomp (Function.update x k' (!x k'))
                          simp only [B2Circuit.eval, hout, B2Program.trace_gate, hg₀_ev,
                            Function.update_of_ne hk'.1.symm, Function.update_of_ne hk'.2.symm] at h1 h2
                          exact hx (bool_xor_inj (h1.symm.trans h2))
                        -- Now split on whether `j` has another reader `g'' ≠ g₀`!
                        by_cases hex_g'' : ∃ g'' : Fin C.size, g'' ≠ g₀ ∧
                            ((C.program.lines g'').left = .input j ∨ (C.program.lines g'').right = .input j)
                        · -- **Subcase 3b (`∃ g'' ≠ g₀` reading `.input j`):**
                          -- Fix `x_i := false, x_j := false`! Kills `{g₀ (5), g' (5), g'' (5), h (≥3)}` = weight `≥ 18`!
                          obtain ⟨g'', hg''_ne_0, hg''_reads_j⟩ := hex_g''
                          have hg''_ne_g' : g'' ≠ g' := by
                            intro heq; subst heq; exact hg'_reads_j hg''_reads_j
                          have hg''_lin : isLinearB2Op (C.program.lines g'').op = true := by
                            rcases (isEssentialB2Op_iff_linear_or_andType _).mp (hnorm g'').2 with hl | ha
                            · exact hl
                            · exfalso
                              have hcon := hcase2 j g'' g₀ hg''_ne_0 ha hg''_reads_j
                              rcases hg₀_reads_j with hlj | hrj
                              · exact hcon.1 hlj
                              · exact hcon.2 hrj
                          obtain ⟨c'', hc''⟩ := linear_eq_xor_const hg''_lin
                          -- Rule out `g''` reading `.gate g₀` (`x_j ⊕ (x_i ⊕ x_j) = x_i`!).
                          by_cases hg''_reads_g₀ : (C.program.lines g'').left = .gate g₀ ∨
                              (C.program.lines g'').right = .gate g₀
                          · apply hdel_equiv g'' (xor c'' c₀) (.input i) trivial
                            intro x
                            rw [C.program.eval_eq_lines x g'', hc'']
                            rcases hg''_reads_g₀ with hl0 | hr0
                            · have hrj : (C.program.lines g'').right = .input j := by
                                rcases hg''_reads_j with hlj | hrj
                                · exfalso; rw [hl0] at hlj; cases hlj
                                · exact hrj
                              simp only [hl0, hrj, B2Program.trace_gate, B2Program.trace_input, hg₀_ev x]
                              cases c'' <;> cases c₀ <;> cases x i <;> cases x j <;> rfl
                            · have hlj : (C.program.lines g'').left = .input j := by
                                rcases hg''_reads_j with hlj | hrj
                                · exact hlj
                                · exfalso; rw [hr0] at hrj; cases hrj
                              simp only [hlj, hr0, B2Program.trace_gate, B2Program.trace_input, hg₀_ev x]
                              cases c'' <;> cases c₀ <;> cases x i <;> cases x j <;> rfl
                          · -- `g₀` has a reader `h`, and `h ∉ {g₀, g', g''}`!
                            obtain ⟨h, hh_read⟩ : ∃ h : Fin C.size,
                                (C.program.lines h).left = .gate g₀ ∨ (C.program.lines h).right = .gate g₀ := by
                              rcases hused g₀ with hout | hv
                              · exact absurd hout hg₀_not_out
                              · exact hv
                            have hh_ne_0 : h ≠ g₀ := by
                              intro heq; subst heq
                              rcases hh_read with hl | hr
                              · have hlt := C.program.lines_left_lt g₀; rw [hl] at hlt; exact lt_irrefl _ hlt
                              · have hlt := C.program.lines_right_lt g₀; rw [hr] at hlt; exact lt_irrefl _ hlt
                            have hh_ne_g' : h ≠ g' := fun heq => hg'_reads_g₀ (heq ▸ hh_read)
                            have hh_ne_g'' : h ≠ g'' := fun heq => hg''_reads_g₀ (heq ▸ hh_read)
                            -- Apply `b2Restrict2InMap i j' false false`!
                            let S := b2SimplifyProgram (b2Restrict2InMap i j' false false) C.program
                            have hi_c : S.env (.input i) = .const false :=
                              b2SimplifyProgramOv_env_input_const (b2Restrict2InMap i j' false false) i false
                                (b2Restrict2InMap_self_left i j' false false) (fun _ => none) C.program
                            have hj_c : S.env (.input j) = .const false :=
                              b2SimplifyProgramOv_env_input_const (b2Restrict2InMap i j' false false) j false
                                (b2Restrict2InMap_self_right i j' false false) (fun _ => none) C.program
                            obtain ⟨c_g₀, hg₀_elim, hg₀_c⟩ : ∃ c_g₀ : Bool,
                                g₀ ∈ S.eliminated ∧ S.env (.gate g₀) = .const c_g₀ := by
                              apply b2SimplifyProgramOv_const_of_both_const (b2Restrict2InMap i j' false false)
                                (fun _ => none) C.program g₀ false false
                              · rcases hg₀_in with ⟨hl, _⟩ | ⟨hl, _⟩
                                · rw [hl]; exact hi_c
                                · rw [hl]; exact hj_c
                              · rcases hg₀_in with ⟨_, hr⟩ | ⟨_, hr⟩
                                · rw [hr]; exact hj_c
                                · rw [hr]; exact hi_c
                            have hg'_elim : g' ∈ S.eliminated := by
                              apply b2SimplifyProgramOv_elim_of_const_arg (b2Restrict2InMap i j' false false)
                                (fun _ => none) C.program g' false
                              rcases hg'_reads_i with hl | hr
                              · left; rw [hl]; exact hi_c
                              · right; rw [hr]; exact hi_c
                            have hg''_elim : g'' ∈ S.eliminated := by
                              apply b2SimplifyProgramOv_elim_of_const_arg (b2Restrict2InMap i j' false false)
                                (fun _ => none) C.program g'' false
                              rcases hg''_reads_j with hl | hr
                              · left; rw [hl]; exact hj_c
                              · right; rw [hr]; exact hj_c
                            have hh_elim : h ∈ S.eliminated := by
                              apply b2SimplifyProgramOv_elim_of_const_arg (b2Restrict2InMap i j' false false)
                                (fun _ => none) C.program h c_g₀
                              rcases hh_read with hl | hr
                              · left; rw [hl]; exact hg₀_c
                              · right; rw [hr]; exact hg₀_c
                            have hwt18 : 18 ≤ C.program.gateSetWeight S.eliminated := by
                              let E : Finset (Fin C.size) := {g₀, g', g'', h}
                              have hsub : E ⊆ S.eliminated := by
                                intro v hv; simp only [E, Finset.mem_insert, Finset.mem_singleton] at hv
                                rcases hv with rfl | rfl | rfl | rfl
                                · exact hg₀_elim
                                · exact hg'_elim
                                · exact hg''_elim
                                · exact hh_elim
                              have hsum := C.program.gateSetWeight_eq_sum_of_essential (fun u => (hnorm u).2) E
                              have hE_wt : 18 ≤ C.program.gateSetWeight E := by
                                rw [hsum]
                                simp only [E]
                                rw [Finset.sum_insert (by simp [hg'_ne_0.symm, hg''_ne_0.symm, hh_ne_0.symm]),
                                  Finset.sum_insert (by simp [hg''_ne_g'.symm, hh_ne_g'.symm]),
                                  Finset.sum_insert (by simp [hh_ne_g''.symm]),
                                  Finset.sum_singleton]
                                simp only [hg₀_lin, hg'_lin, hg''_lin, ↓reduceIte]
                                split_ifs <;> omega
                              exact le_trans hE_wt (C.program.gateSetWeight_mono hsub)
                            have hsound : ∀ y : Fin m → Bool,
                                (S.env (C.outputs 0)).eval S.program y = xor b (mod3Fn m r y) := by
                              intro y
                              have hs := b2SimplifyProgramOv_sound (b2Restrict2InMap i j' false false)
                                (fun _ => none) C.program y (fun _ _ h => by cases h) (C.outputs 0)
                              rw [b2Restrict2InMap_eval] at hs
                              have hm2 := mod3Fn_insertNth2 r i j' false false y
                              simp only [Bool.false_eq_true, ↓reduceIte, sub_zero] at hm2
                              exact hs.trans ((hcomp _).trans (congrArg (xor b) hm2))
                            cases hout : S.env (C.outputs 0) with
                            | const c =>
                                exfalso
                                obtain ⟨x, y, hxy⟩ := (mod3Fn_hasInductiveQ23 hm2 r).nonconst
                                have hx := hsound x; rw [hout] at hx
                                have hy := hsound y; rw [hout] at hy
                                exact hxy (bool_xor_inj (hx.symm.trans hy))
                            | wire neg w =>
                                let C' : B2Circuit m 1 := ⟨S.size, S.program, fun _ => w⟩
                                have hcomp' : ∀ y, C'.eval y 0 = xor (xor b neg) (mod3Fn m r y) := by
                                  intro y
                                  have hs := hsound y; rw [hout] at hs
                                  simp only [B2SymWire.eval] at hs
                                  change S.program.trace y w = xor (xor b neg) (mod3Fn m r y)
                                  have h2 := (bool_xor_eq_iff neg (S.program.trace y w) _).mp hs
                                  rw [h2]; cases b <;> cases neg <;> cases mod3Fn m r y <;> rfl
                                have hrec := ih_n m (by omega) hm2 r (xor b neg) C' hcomp'
                                have hcons := b2SimplifyProgramOv_weighted_add_eliminated
                                  (b2Restrict2InMap i j' false false) (fun _ => none) C.program
                                change C'.weightedSize + C.program.gateSetWeight S.eliminated = C.weightedSize at hcons
                                omega
                        · -- **Subcase 3a (`g₀` is the SOLE reader of `.input j`, and `{g₀, g'}` are the ONLY readers of `.input i`)!**
                          push Not at hex_g''
                          -- Extract the other input `w` of `g'` (`w < g'`, `w ≠ .input i`, `w ≠ .input j`, `w ≠ .gate g₀`).
                          have hw_ex : ∃ w : B2Wire (m + 2) C.size,
                              b2WireLt w g' ∧ w ≠ .input i ∧
                              (((C.program.lines g').left = .input i ∧ (C.program.lines g').right = w) ∨
                               ((C.program.lines g').left = w ∧ (C.program.lines g').right = .input i)) := by
                            rcases hg'_reads_i with hli | hri
                            · exact ⟨(C.program.lines g').right, C.program.lines_right_lt g',
                                fun h => (hnorm g').1 (hli.trans h.symm), Or.inl ⟨hli, rfl⟩⟩
                            · exact ⟨(C.program.lines g').left, C.program.lines_left_lt g',
                                fun h => (hnorm g').1 (h.trans hri.symm), Or.inr ⟨rfl, hri⟩⟩
                          obtain ⟨w, hw_lt, hw_ne_i, hg'_in⟩ := hw_ex
                          -- Under `x j = !x i`, EVERY gate `u < g'` has value independent of `x i`!
                          let c_fix : Bool := xor c₀ true
                          have hg₀_comp_val : ∀ (a : Bool) (y : Fin m → Bool),
                              C.program.eval (i.insertNth a (j'.insertNth (!a) y)) g₀ = c_fix := by
                            intro a y
                            rw [hg₀_ev]
                            simp only [j, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
                            cases a <;> rfl
                          have hindep_lt_g' : ∀ (idx : ℕ) (hidx : idx < C.size), idx < g'.val →
                              ∀ (a : Bool) (y : Fin m → Bool),
                                C.program.eval (i.insertNth a (j'.insertNth (!a) y)) ⟨idx, hidx⟩ =
                                  C.program.eval (i.insertNth false (j'.insertNth true y)) ⟨idx, hidx⟩ := by
                            intro idx
                            induction idx using Nat.strong_induction_on with
                            | ind idx ih =>
                                intro hidx hlt a y
                                let u : Fin C.size := ⟨idx, hidx⟩
                                by_cases hu0 : u = g₀
                                · change C.program.eval _ u = C.program.eval _ u
                                  rw [hu0]; exact (hg₀_comp_val a y).trans (hg₀_comp_val false y).symm
                                · have hu' : u ≠ g' := fun heq => by have := congrArg Fin.val heq; simp only [u] at this; omega
                                  have hli := hno_other_i u hu0 hu'
                                  have hlj := hex_g'' u hu0
                                  have htr : ∀ ww : B2Wire (m + 2) C.size, b2WireLt ww u →
                                      ww ≠ .input i → ww ≠ .input j →
                                      C.program.trace (i.insertNth a (j'.insertNth (!a) y)) ww =
                                        C.program.trace (i.insertNth false (j'.insertNth true y)) ww := by
                                    intro ww hww hwi hwj
                                    cases ww with
                                    | input k =>
                                        have hki : k ≠ i := fun h => hwi (by rw [h])
                                        have hkj : k ≠ j := fun h => hwj (by rw [h])
                                        obtain ⟨v, rfl⟩ := Fin.exists_succAbove_eq hki
                                        have hvj : v ≠ j' := fun h => hkj (congrArg i.succAbove h)
                                        obtain ⟨q, rfl⟩ := Fin.exists_succAbove_eq hvj
                                        simp
                                    | gate v => exact ih v.val hww v.isLt (lt_trans hww hlt) a y
                                  rw [C.program.eval_eq_lines _ u, C.program.eval_eq_lines _ u,
                                    htr _ (C.program.lines_left_lt u) hli.1 hlj.1,
                                    htr _ (C.program.lines_right_lt u) hli.2 hlj.2]
                          have hw_indep : ∀ (a : Bool) (y : Fin m → Bool),
                              C.program.trace (i.insertNth a (j'.insertNth (!a) y)) w =
                                C.program.trace (i.insertNth false (j'.insertNth true y)) w := by
                            intro a y
                            have hw_ne_j : w ≠ .input j := by
                              have hlj := hex_g'' g' hg'_ne_0
                              rcases hg'_in with ⟨_, hr⟩ | ⟨hl, _⟩
                              · rw [← hr]; exact hlj.2
                              · rw [← hl]; exact hlj.1
                            cases hw : w with
                            | input k =>
                                have hki : k ≠ i := fun h => hw_ne_i (by rw [hw, h])
                                have hkj : k ≠ j := fun h => hw_ne_j (by rw [hw, h])
                                obtain ⟨v, rfl⟩ := Fin.exists_succAbove_eq hki
                                have hvj : v ≠ j' := fun h => hkj (congrArg i.succAbove h)
                                obtain ⟨q, rfl⟩ := Fin.exists_succAbove_eq hvj
                                simp
                            | gate v =>
                                rw [hw] at hw_lt
                                exact hindep_lt_g' v.val v.isLt hw_lt a y
                          -- `C.outputs 0` is neither `.input i` nor `.input j`!
                          have hout_ne_i : C.outputs 0 ≠ .input i := fun h =>
                            HasQ23.output_ne_input (by omega) (mod3Fn_hasQ23 (n := m + 2) (by omega) r) hcomp i h
                          have hout_ne_j : C.outputs 0 ≠ .input j := fun h =>
                            HasQ23.output_ne_input (by omega) (mod3Fn_hasQ23 (n := m + 2) (by omega) r) hcomp j h
                          -- Master helper for Subcase 3a: for ANY chosen `c'_t : Bool`, overriding `(g₀ ↦ c_fix, g' ↦ c'_t)`
                          -- is semantically sound for `mod3Fn m (r - 1)` AND wins whenever `18 ≤ gateSetWeight S.eliminated`!
                          have hsub3a_sound : ∀ (c'_t : Bool),
                              let ov : Fin C.size → Option Bool :=
                                fun u => if u = g₀ then some c_fix else if u = g' then some c'_t else none
                              let S := b2SimplifyProgramOv (b2Restrict2InMap i j' false true) ov C.program
                              ∀ y : Fin m → Bool,
                                (S.env (C.outputs 0)).eval S.program y = xor b (mod3Fn m (r - 1) y) := by
                            intro c'_t ov S y
                            let a_y : Bool := xor (xor c' c'_t)
                              (C.program.trace (i.insertNth false (j'.insertNth true y)) w)
                            let x_y : Fin (m + 2) → Bool := i.insertNth a_y (j'.insertNth (!a_y) y)
                            have hguard : ∀ u : Fin C.size, ov u = none → ∀ k ∈ ({i, j} : Finset (Fin (m + 2))),
                                (C.program.lines u).left ≠ .input k ∧ (C.program.lines u).right ≠ .input k := by
                              intro u hu k hk
                              have hu0 : u ≠ g₀ := by intro h; simp [ov, h] at hu
                              have hu' : u ≠ g' := by intro h; subst h; simp [ov, hg'_ne_0] at hu
                              simp only [Finset.mem_insert, Finset.mem_singleton] at hk
                              rcases hk with rfl | rfl
                              · exact hno_other_i u hu0 hu'
                              · exact hex_g'' u hu0
                            have hov_ok : ∀ (u : Fin C.size) (c : Bool), ov u = some c → C.program.eval x_y u = c := by
                              intro u c hu
                              dsimp only [ov] at hu
                              split_ifs at hu with hu0 hu'
                              · subst hu0; cases hu; exact hg₀_comp_val a_y y
                              · subst hu'; cases hu
                                rw [C.program.eval_eq_lines x_y u, hc']
                                rcases hg'_in with ⟨hl, hr⟩ | ⟨hl, hr⟩
                                · rw [hl, hr, B2Program.trace_input, hw_indep a_y y]
                                  have hx_i : x_y i = a_y := by simp [x_y]
                                  rw [hx_i]
                                  dsimp only [a_y]
                                  cases c' <;> cases c'_t <;>
                                    cases C.program.trace (i.insertNth false (j'.insertNth true y)) w <;> rfl
                                · rw [hl, hr, B2Program.trace_input, hw_indep a_y y]
                                  have hx_i : x_y i = a_y := by simp [x_y]
                                  rw [hx_i]
                                  dsimp only [a_y]
                                  cases c' <;> cases c'_t <;>
                                    cases C.program.trace (i.insertNth false (j'.insertNth true y)) w <;> rfl
                            have hmatch : ∀ k : Fin (m + 2), k ∉ ({i, j} : Finset (Fin (m + 2))) →
                                (b2Restrict2InMap i j' false true k).eval .empty y = x_y k := by
                              intro k hk
                              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
                              rw [congrFun (b2Restrict2InMap_eval i j' false true y) k]
                              obtain ⟨v, rfl⟩ := Fin.exists_succAbove_eq hk.1
                              have hvj : v ≠ j' := fun h => hk.2 (congrArg i.succAbove h)
                              obtain ⟨q, rfl⟩ := Fin.exists_succAbove_eq hvj
                              simp [x_y]
                            have hs := b2SimplifyProgramOv_sound_off (b2Restrict2InMap i j' false true)
                              {i, j} x_y y hmatch ov C.program hguard hov_ok (C.outputs 0) (by
                                intro k hk
                                simp only [Finset.mem_insert, Finset.mem_singleton] at hk
                                rcases hk with rfl | rfl
                                · exact hout_ne_i
                                · exact hout_ne_j)
                            exact hs.trans ((hcomp x_y).trans (congrArg (xor b) (mod3Fn_insertNth2_comp r i j' a_y y)))
                          have hsub3a_win : ∀ (c'_t : Bool),
                              let ov : Fin C.size → Option Bool :=
                                fun u => if u = g₀ then some c_fix else if u = g' then some c'_t else none
                              let S := b2SimplifyProgramOv (b2Restrict2InMap i j' false true) ov C.program
                              18 ≤ C.program.gateSetWeight S.eliminated →
                              9 * (m + 2) - 18 ≤ C.weightedSize := by
                            intro c'_t ov S hwt18
                            have hsound := hsub3a_sound c'_t
                            cases hout : S.env (C.outputs 0) with
                            | const c =>
                                exfalso
                                obtain ⟨x, y, hxy⟩ := (mod3Fn_hasInductiveQ23 hm2 (r - 1)).nonconst
                                have hx := hsound x; rw [hout] at hx
                                have hy := hsound y; rw [hout] at hy
                                exact hxy (bool_xor_inj (hx.symm.trans hy))
                            | wire neg w_out =>
                                let C' : B2Circuit m 1 := ⟨S.size, S.program, fun _ => w_out⟩
                                have hcomp' : ∀ y, C'.eval y 0 = xor (xor b neg) (mod3Fn m (r - 1) y) := by
                                  intro y
                                  have hs := hsound y; rw [hout] at hs
                                  simp only [B2SymWire.eval] at hs
                                  change S.program.trace y w_out = xor (xor b neg) (mod3Fn m (r - 1) y)
                                  have h2 := (bool_xor_eq_iff neg (S.program.trace y w_out) _).mp hs
                                  rw [h2]; cases b <;> cases neg <;> cases mod3Fn m (r - 1) y <;> rfl
                                have hrec := ih_n m (by omega) hm2 (r - 1) (xor b neg) C' hcomp'
                                have hcons := b2SimplifyProgramOv_weighted_add_eliminated
                                  (b2Restrict2InMap i j' false true) ov C.program
                                change C'.weightedSize + C.program.gateSetWeight S.eliminated = C.weightedSize at hcons
                                omega
                          -- Neither `g₀` nor `g'` can be `C.outputs 0` (else `S.env (C.outputs 0) = .const _`!).
                          have hnot_out_of_const : ∀ (c'_t : Bool) (u : Fin C.size) (cu : Bool),
                              (b2SimplifyProgramOv (b2Restrict2InMap i j' false true)
                                (fun v => if v = g₀ then some c_fix else if v = g' then some c'_t else none)
                                C.program).env (.gate u) = .const cu →
                              C.outputs 0 ≠ .gate u := by
                            intro c'_t u cu hu hout
                            have hsound := hsub3a_sound c'_t
                            obtain ⟨x, y, hxy⟩ := (mod3Fn_hasInductiveQ23 hm2 (r - 1)).nonconst
                            have hx := hsound x; rw [hout, hu] at hx
                            have hy := hsound y; rw [hout, hu] at hy
                            exact hxy (bool_xor_inj (hx.symm.trans hy))
                          have hg'_not_out : C.outputs 0 ≠ .gate g' := by
                            apply hnot_out_of_const false g' false
                            exact (b2SimplifyProgramOv_of_override _ _ C.program g' false
                              (by simp [hg'_ne_0])).2
                          -- By no-dead-gates, `g₀` has a reader `h₀` and `g'` has a reader `h'`.
                          obtain ⟨h₀, hh₀_read⟩ : ∃ h₀ : Fin C.size,
                              (C.program.lines h₀).left = .gate g₀ ∨ (C.program.lines h₀).right = .gate g₀ := by
                            rcases hused g₀ with hout | hv
                            · exact absurd hout hg₀_not_out
                            · exact hv
                          obtain ⟨h', hh'_read⟩ : ∃ h' : Fin C.size,
                              (C.program.lines h').left = .gate g' ∨ (C.program.lines h').right = .gate g' := by
                            rcases hused g' with hout | hv
                            · exact absurd hout hg'_not_out
                            · exact hv
                          have hh₀_ne_0 : h₀ ≠ g₀ := by
                            intro heq; subst heq
                            rcases hh₀_read with hl | hr
                            · have hlt := C.program.lines_left_lt g₀; rw [hl] at hlt; exact lt_irrefl _ hlt
                            · have hlt := C.program.lines_right_lt g₀; rw [hr] at hlt; exact lt_irrefl _ hlt
                          have hh₀_ne_g' : h₀ ≠ g' := fun heq => hg'_reads_g₀ (heq ▸ hh₀_read)
                          have hh'_lt_inv : g'.val < h'.val := by
                            rcases hh'_read with hl | hr
                            · have hlt := C.program.lines_left_lt h'; rw [hl] at hlt; exact hlt
                            · have hlt := C.program.lines_right_lt h'; rw [hr] at hlt; exact hlt
                          have hh'_ne_0 : h' ≠ g₀ := fun heq => by have := congrArg Fin.val heq; simp [g₀] at this; omega
                          have hh'_ne_g' : h' ≠ g' := fun heq => by have := congrArg Fin.val heq; omega
                          -- Helper: for ANY `c'_t`, any reader of `g₀` or `g'` is eliminated, AND `g₀, g'` are eliminated!
                          have hreaders_elim : ∀ (c'_t : Bool),
                              let ov : Fin C.size → Option Bool :=
                                fun u => if u = g₀ then some c_fix else if u = g' then some c'_t else none
                              let S := b2SimplifyProgramOv (b2Restrict2InMap i j' false true) ov C.program
                              g₀ ∈ S.eliminated ∧ S.env (.gate g₀) = .const c_fix ∧
                              g' ∈ S.eliminated ∧ S.env (.gate g') = .const c'_t ∧
                              (∀ v : Fin C.size,
                                ((C.program.lines v).left = .gate g₀ ∨ (C.program.lines v).right = .gate g₀ ∨
                                 (C.program.lines v).left = .gate g' ∨ (C.program.lines v).right = .gate g') →
                                v ∈ S.eliminated) := by
                            intro c'_t ov S
                            have h0 := b2SimplifyProgramOv_of_override (b2Restrict2InMap i j' false true) ov C.program
                              g₀ c_fix (by simp [ov])
                            have h' := b2SimplifyProgramOv_of_override (b2Restrict2InMap i j' false true) ov C.program
                              g' c'_t (by simp [ov, hg'_ne_0])
                            refine ⟨h0.1, h0.2, h'.1, h'.2, fun v hv => ?_⟩
                            rcases hv with h1 | h2 | h3 | h4
                            · exact b2SimplifyProgramOv_elim_of_const_arg _ ov C.program v c_fix (Or.inl (by rw [h1]; exact h0.2))
                            · exact b2SimplifyProgramOv_elim_of_const_arg _ ov C.program v c_fix (Or.inr (by rw [h2]; exact h0.2))
                            · exact b2SimplifyProgramOv_elim_of_const_arg _ ov C.program v c'_t (Or.inl (by rw [h3]; exact h'.2))
                            · exact b2SimplifyProgramOv_elim_of_const_arg _ ov C.program v c'_t (Or.inr (by rw [h4]; exact h'.2))
                          -- Helper: any 3 distinct eliminated gates `u₁, u₂, u₃ ∉ {g₀, g'}` win immediately (`5+5+3+3+3 = 19 ≥ 18`)!
                          have hwin_5 : ∀ (c'_t : Bool) (u₁ u₂ u₃ : Fin C.size),
                              u₁ ≠ g₀ → u₁ ≠ g' → u₂ ≠ g₀ → u₂ ≠ g' → u₃ ≠ g₀ → u₃ ≠ g' →
                              u₁ ≠ u₂ → u₁ ≠ u₃ → u₂ ≠ u₃ →
                              let ov : Fin C.size → Option Bool :=
                                fun u => if u = g₀ then some c_fix else if u = g' then some c'_t else none
                              let S := b2SimplifyProgramOv (b2Restrict2InMap i j' false true) ov C.program
                              u₁ ∈ S.eliminated → u₂ ∈ S.eliminated → u₃ ∈ S.eliminated →
                              9 * (m + 2) - 18 ≤ C.weightedSize := by
                            intro c'_t u₁ u₂ u₃ h10 h1' h20 h2' h30 h3' h12 h13 h23 ov S he1 he2 he3
                            obtain ⟨he0, _, he', _, _⟩ := hreaders_elim c'_t
                            apply hsub3a_win c'_t
                            let E : Finset (Fin C.size) := {g₀, g', u₁, u₂, u₃}
                            have hsub : E ⊆ S.eliminated := by
                              intro v hv; simp only [E, Finset.mem_insert, Finset.mem_singleton] at hv
                              rcases hv with rfl | rfl | rfl | rfl | rfl
                              · exact he0
                              · exact he'
                              · exact he1
                              · exact he2
                              · exact he3
                            have hE_wt : 18 ≤ C.program.gateSetWeight E := by
                              rw [C.program.gateSetWeight_eq_sum_of_essential (fun u => (hnorm u).2) E]
                              simp only [E]
                              rw [Finset.sum_insert (by simp [hg'_ne_0.symm, h10.symm, h20.symm, h30.symm]),
                                Finset.sum_insert (by simp [h1'.symm, h2'.symm, h3'.symm]),
                                Finset.sum_insert (by simp [h12, h13]),
                                Finset.sum_insert (by simp [h23]),
                                Finset.sum_singleton]
                              simp only [hg₀_lin, hg'_lin, ↓reduceIte]
                              split_ifs <;> omega
                            exact le_trans hE_wt (C.program.gateSetWeight_mono hsub)
                          -- Case split on whether `h₀ = h'`!
                          by_cases hmerge : h₀ = h'
                          · subst hmerge
                            -- Both `g₀` and `g'` feed `h₀`! If there is ANY other reader `u ≠ h₀` of `g₀` or `g'`:
                            -- BOTH inputs of `h₀` are constant (`g₀` and `g'`), so `h₀` collapses to `.const`,
                            -- so `h₀` has a reader `m₁ > h₀` (`m₁ ∉ {g₀, g', h₀}`), wait: what if `m₁ = u`?
                            -- Even simpler: if `h₀` has a reader `m₁ > h₀` AND `g₀` or `g'` has a reader `u ≠ h₀`:
                            -- if `u ≠ m₁`, `{g₀, g', h₀, m₁, u}` are 5 distinct gates (`hwin_5`)!
                            -- Wait: if `u = m₁`, then `m₁` reads `h₀` AND (`g₀` or `g'`) — BOTH are `.const`!
                            -- So `m₁` collapses to `.const` TOO, and `m₁` has a reader `m₂ > m₁ > h₀` (`m₂ ∉ {g₀, g', h₀, m₁}`)!
                            by_cases hex_u : ∃ u : Fin C.size, u ≠ h₀ ∧
                                ((C.program.lines u).left = .gate g₀ ∨ (C.program.lines u).right = .gate g₀ ∨
                                 (C.program.lines u).left = .gate g' ∨ (C.program.lines u).right = .gate g')
                            · obtain ⟨u, hu_ne_h₀, hu_read⟩ := hex_u
                              have hu_ne_0 : u ≠ g₀ := by
                                intro heq; subst heq
                                rcases hu_read with hl | hr | hl | hr
                                · have hlt := C.program.lines_left_lt g₀; rw [hl] at hlt; exact lt_irrefl _ hlt
                                · have hlt := C.program.lines_right_lt g₀; rw [hr] at hlt; exact lt_irrefl _ hlt
                                · have hlt := C.program.lines_left_lt g₀; rw [hl] at hlt; simp [g₀, b2WireLt] at hlt
                                · have hlt := C.program.lines_right_lt g₀; rw [hr] at hlt; simp [g₀, b2WireLt] at hlt
                              have hu_ne_g' : u ≠ g' := by
                                intro heq; subst heq
                                rcases hu_read with hl | hr | hl | hr
                                · exact hg'_reads_g₀ (Or.inl hl)
                                · exact hg'_reads_g₀ (Or.inr hr)
                                · have hlt := C.program.lines_left_lt u; rw [hl] at hlt; exact lt_irrefl _ hlt
                                · have hlt := C.program.lines_right_lt u; rw [hr] at hlt; exact lt_irrefl _ hlt
                              obtain ⟨_, h0c, _, h'c, hrelim⟩ := hreaders_elim false
                              let ov : Fin C.size → Option Bool :=
                                fun v => if v = g₀ then some c_fix else if v = g' then some false else none
                              let S := b2SimplifyProgramOv (b2Restrict2InMap i j' false true) ov C.program
                              have hh₀_in_both : ((C.program.lines h₀).left = .gate g₀ ∧ (C.program.lines h₀).right = .gate g') ∨
                                  ((C.program.lines h₀).left = .gate g' ∧ (C.program.lines h₀).right = .gate g₀) := by
                                rcases hh₀_read with hl0 | hr0
                                · rcases hh'_read with hl' | hr'
                                  · exfalso; rw [hl0] at hl'; exact hg'_ne_0 (by simpa using hl'.symm)
                                  · exact Or.inl ⟨hl0, hr'⟩
                                · rcases hh'_read with hl' | hr'
                                  · exact Or.inr ⟨hl', hr0⟩
                                  · exfalso; rw [hr0] at hr'; exact hg'_ne_0 (by simpa using hr'.symm)
                              have hh₀_const : ∃ c_h₀ : Bool, h₀ ∈ S.eliminated ∧ S.env (.gate h₀) = .const c_h₀ := by
                                rcases hh₀_in_both with ⟨hl, hr⟩ | ⟨hl, hr⟩
                                · exact b2SimplifyProgramOv_const_of_both_const (b2Restrict2InMap i j' false true)
                                    ov C.program h₀ c_fix false (by rw [hl]; exact h0c) (by rw [hr]; exact h'c)
                                · exact b2SimplifyProgramOv_const_of_both_const (b2Restrict2InMap i j' false true)
                                    ov C.program h₀ false c_fix (by rw [hl]; exact h'c) (by rw [hr]; exact h0c)
                              obtain ⟨c_h₀, hh₀_elim, hh₀_c⟩ := hh₀_const
                              have hh₀_not_out : C.outputs 0 ≠ .gate h₀ := hnot_out_of_const false h₀ c_h₀ hh₀_c
                              obtain ⟨m₁, hm₁_read⟩ : ∃ m₁ : Fin C.size,
                                  (C.program.lines m₁).left = .gate h₀ ∨ (C.program.lines m₁).right = .gate h₀ := by
                                rcases hused h₀ with hout | hv
                                · exact absurd hout hh₀_not_out
                                · exact hv
                              have hh₀_lt_m₁ : h₀.val < m₁.val := by
                                rcases hm₁_read with hl | hr
                                · have hlt := C.program.lines_left_lt m₁; rw [hl] at hlt; exact hlt
                                · have hlt := C.program.lines_right_lt m₁; rw [hr] at hlt; exact hlt
                              have hm₁_ne_0 : m₁ ≠ g₀ := fun heq => by have := congrArg Fin.val heq; simp [g₀] at this; omega
                              have hm₁_ne_g' : m₁ ≠ g' := fun heq => by have := congrArg Fin.val heq; omega
                              have hm₁_ne_h₀ : m₁ ≠ h₀ := fun heq => by have := congrArg Fin.val heq; omega
                              have hm₁_elim : m₁ ∈ S.eliminated := by
                                apply b2SimplifyProgramOv_elim_of_const_arg _ ov C.program m₁ c_h₀
                                rcases hm₁_read with hl | hr
                                · left; rw [hl]; exact hh₀_c
                                · right; rw [hr]; exact hh₀_c
                              by_cases hm₁u : m₁ ≠ u
                              · exact hwin_5 false h₀ u m₁ hh₀_ne_0 hh₀_ne_g' hu_ne_0 hu_ne_g' hm₁_ne_0 hm₁_ne_g'
                                  hu_ne_h₀.symm hm₁_ne_h₀.symm hm₁u.symm hh₀_elim (hrelim u hu_read) hm₁_elim
                              · push Not at hm₁u; subst hm₁u
                                -- `m₁` reads BOTH `h₀` (const!) AND `g₀`/`g'` (const!) → `m₁` collapses to `.const`, so its reader `m₂ > m₁` dies!
                                have hm₁_const : ∃ c_m₁ : Bool, S.env (.gate m₁) = .const c_m₁ := by
                                  have hov_m₁ : ov m₁ = none := by simp [ov, hm₁_ne_0, hm₁_ne_g']
                                  have harg_c : ∀ ww : B2Wire (m + 2) C.size,
                                      (ww = .gate g₀ ∨ ww = .gate g' ∨ ww = .gate h₀) →
                                      ∃ cw : Bool, S.env ww = .const cw := by
                                    intro ww hww; rcases hww with rfl | rfl | rfl
                                    · exact ⟨c_fix, h0c⟩
                                    · exact ⟨false, h'c⟩
                                    · exact ⟨c_h₀, hh₀_c⟩
                                  have hboth : (∃ cl, S.env (C.program.lines m₁).left = .const cl) ∧
                                      (∃ cr, S.env (C.program.lines m₁).right = .const cr) := by
                                    rcases hm₁_read with hlh | hrh
                                    · refine ⟨⟨c_h₀, by rw [hlh]; exact hh₀_c⟩, ?_⟩
                                      rcases hu_read with h1 | h2 | h3 | h4
                                      · exfalso; rw [hlh] at h1; exact hh₀_ne_0 (by simpa using h1)
                                      · exact harg_c _ (Or.inl h2)
                                      · exfalso; rw [hlh] at h3; exact hh₀_ne_g' (by simpa using h3)
                                      · exact harg_c _ (Or.inr (Or.inl h4))
                                    · refine ⟨?_, ⟨c_h₀, by rw [hrh]; exact hh₀_c⟩⟩
                                      rcases hu_read with h1 | h2 | h3 | h4
                                      · exact harg_c _ (Or.inl h1)
                                      · exfalso; rw [hrh] at h2; exact hh₀_ne_0 (by simpa using h2)
                                      · exact harg_c _ (Or.inr (Or.inl h3))
                                      · exfalso; rw [hrh] at h4; exact hh₀_ne_g' (by simpa using h4)
                                  obtain ⟨⟨cl, hcl⟩, ⟨cr, hcr⟩⟩ := hboth
                                  obtain ⟨cm, _, hcm⟩ := b2SimplifyProgramOv_const_of_both_const
                                    (b2Restrict2InMap i j' false true) ov C.program m₁ cl cr hcl hcr
                                  exact ⟨cm, hcm⟩
                                obtain ⟨c_m₁, hm₁_c⟩ := hm₁_const
                                have hm₁_not_out : C.outputs 0 ≠ .gate m₁ := hnot_out_of_const false m₁ c_m₁ hm₁_c
                                obtain ⟨m₂, hm₂_read⟩ : ∃ m₂ : Fin C.size,
                                    (C.program.lines m₂).left = .gate m₁ ∨ (C.program.lines m₂).right = .gate m₁ := by
                                  rcases hused m₁ with hout | hv
                                  · exact absurd hout hm₁_not_out
                                  · exact hv
                                have hm₁_lt_m₂ : m₁.val < m₂.val := by
                                  rcases hm₂_read with hl | hr
                                  · have hlt := C.program.lines_left_lt m₂; rw [hl] at hlt; exact hlt
                                  · have hlt := C.program.lines_right_lt m₂; rw [hr] at hlt; exact hlt
                                have hm₂_elim : m₂ ∈ S.eliminated := by
                                  apply b2SimplifyProgramOv_elim_of_const_arg _ ov C.program m₂ c_m₁
                                  rcases hm₂_read with hl | hr
                                  · left; rw [hl]; exact hm₁_c
                                  · right; rw [hr]; exact hm₁_c
                                exact hwin_5 false h₀ m₁ m₂ hh₀_ne_0 hh₀_ne_g' hm₁_ne_0 hm₁_ne_g'
                                  (fun h => by have := congrArg Fin.val h; simp [g₀] at this; omega)
                                  (fun h => by have := congrArg Fin.val h; omega)
                                  hm₁_ne_h₀.symm
                                  (fun h => by have := congrArg Fin.val h; omega)
                                  (fun h => by have := congrArg Fin.val h; omega)
                                  hh₀_elim hm₁_elim hm₂_elim
                            · -- NO other reader of `g₀` or `g'` besides `h₀` → REFUTED by `mod3_refute_single_gate_merge`!
                              push Not at hex_u
                              exfalso
                              have hh₀_in_both : ((C.program.lines h₀).left = .gate g₀ ∧ (C.program.lines h₀).right = .gate g') ∨
                                  ((C.program.lines h₀).left = .gate g' ∧ (C.program.lines h₀).right = .gate g₀) := by
                                rcases hh₀_read with hl0 | hr0
                                · rcases hh'_read with hl' | hr'
                                  · exfalso; rw [hl0] at hl'; exact hg'_ne_0 (by simpa using hl'.symm)
                                  · exact Or.inl ⟨hl0, hr'⟩
                                · rcases hh'_read with hl' | hr'
                                  · exact Or.inr ⟨hl', hr0⟩
                                  · exfalso; rw [hr0] at hr'; exact hg'_ne_0 (by simpa using hr'.symm)
                              exact mod3_refute_single_gate_merge hm2 r b C.program (C.outputs 0) i j'
                                g₀ g' h₀ hg'_ne_0.symm hg₀_lin hg'_lin (hnorm h₀).2 hg₀_in w hw_lt hw_ne_i hg'_in
                                hh₀_in_both hh'_lt_inv ⟨hout_ne_i, hout_ne_j, hg₀_not_out, hg'_not_out⟩
                                hno_other_i hex_g''
                                (fun u hu => ⟨(hex_u u hu).1, (hex_u u hu).2.1⟩)
                                (fun u hu => ⟨(hex_u u hu).2.2.1, (hex_u u hu).2.2.2⟩) hcomp
                          · -- `h₀ ≠ h'`!
                            by_cases hh'_lin : isLinearB2Op (C.program.lines h').op = true
                            · -- `h'` is LINEAR (wt 5)! `{g₀ (5), g' (5), h' (5), h₀ (≥3)}` = weight `≥ 18`!
                              obtain ⟨he0, _, he', _, hrelim⟩ := hreaders_elim false
                              apply hsub3a_win false
                              let ov : Fin C.size → Option Bool :=
                                fun u => if u = g₀ then some c_fix else if u = g' then some false else none
                              let S := b2SimplifyProgramOv (b2Restrict2InMap i j' false true) ov C.program
                              let E : Finset (Fin C.size) := {g₀, g', h₀, h'}
                              have hsub : E ⊆ S.eliminated := by
                                intro v hv; simp only [E, Finset.mem_insert, Finset.mem_singleton] at hv
                                rcases hv with rfl | rfl | rfl | rfl
                                · exact he0
                                · exact he'
                                · exact hrelim v (by rcases hh₀_read with hl | hr; exact Or.inl hl; exact Or.inr (Or.inl hr))
                                · exact hrelim v (by rcases hh'_read with hl | hr; exact Or.inr (Or.inr (Or.inl hl)); exact Or.inr (Or.inr (Or.inr hr)))
                              have hE_wt : 18 ≤ C.program.gateSetWeight E := by
                                rw [C.program.gateSetWeight_eq_sum_of_essential (fun u => (hnorm u).2) E]
                                simp only [E]
                                rw [Finset.sum_insert (by simp [hg'_ne_0.symm, hh₀_ne_0.symm, hh'_ne_0.symm]),
                                  Finset.sum_insert (by simp [hh₀_ne_g'.symm, hh'_ne_g'.symm]),
                                  Finset.sum_insert (by simp [hmerge]),
                                  Finset.sum_singleton]
                                simp only [hg₀_lin, hg'_lin, hh'_lin, ↓reduceIte]
                                split_ifs <;> omega
                              exact le_trans hE_wt (C.program.gateSetWeight_mono hsub)
                            · -- `h'` is `AND`-type! Choose `c'_t` = controlling value of `h'` on the side reading `g'`!
                              have hh'_and : isAndTypeB2Op (C.program.lines h').op = true := by
                                rcases (isEssentialB2Op_iff_linear_or_andType _).mp (hnorm h').2 with hl | ha
                                · exact absurd hl hh'_lin
                                · exact ha
                              have hctrl_h' : ∃ c'_t c_h' : Bool,
                                  let ov : Fin C.size → Option Bool :=
                                    fun u => if u = g₀ then some c_fix else if u = g' then some c'_t else none
                                  let S := b2SimplifyProgramOv (b2Restrict2InMap i j' false true) ov C.program
                                  h' ∈ S.eliminated ∧ S.env (.gate h') = .const c_h' := by
                                rcases hh'_read with hl | hr
                                · obtain ⟨c'_t, c_h', hc, _⟩ := andType_exists_controlling_left hh'_and
                                  let ov : Fin C.size → Option Bool :=
                                    fun u => if u = g₀ then some c_fix else if u = g' then some c'_t else none
                                  have hov_h' : ov h' = none := by simp [ov, hh'_ne_0, hh'_ne_g']
                                  have h'c := (b2SimplifyProgramOv_of_override (b2Restrict2InMap i j' false true)
                                    ov C.program g' c'_t (by simp [ov, hg'_ne_0])).2
                                  exact ⟨c'_t, c_h', b2SimplifyProgramOv_const_of_controlling_left _ ov C.program
                                    h' c'_t c_h' hov_h' hc (by rw [hl]; exact h'c)⟩
                                · obtain ⟨c'_t, c_h', hc, _⟩ := andType_exists_controlling_right hh'_and
                                  let ov : Fin C.size → Option Bool :=
                                    fun u => if u = g₀ then some c_fix else if u = g' then some c'_t else none
                                  have hov_h' : ov h' = none := by simp [ov, hh'_ne_0, hh'_ne_g']
                                  have h'c := (b2SimplifyProgramOv_of_override (b2Restrict2InMap i j' false true)
                                    ov C.program g' c'_t (by simp [ov, hg'_ne_0])).2
                                  exact ⟨c'_t, c_h', b2SimplifyProgramOv_const_of_controlling_right _ ov C.program
                                    h' c'_t c_h' hov_h' hc (by rw [hr]; exact h'c)⟩
                              obtain ⟨c'_t, c_h', hh'_elim, hh'_c⟩ := hctrl_h'
                              let ov : Fin C.size → Option Bool :=
                                fun u => if u = g₀ then some c_fix else if u = g' then some c'_t else none
                              let S := b2SimplifyProgramOv (b2Restrict2InMap i j' false true) ov C.program
                              obtain ⟨_, h0c, _, _, hrelim⟩ := hreaders_elim c'_t
                              have hh₀_elim : h₀ ∈ S.eliminated :=
                                hrelim h₀ (by rcases hh₀_read with hl | hr; exact Or.inl hl; exact Or.inr (Or.inl hr))
                              have hh'_not_out : C.outputs 0 ≠ .gate h' := hnot_out_of_const c'_t h' c_h' hh'_c
                              obtain ⟨m₁, hm₁_read⟩ : ∃ m₁ : Fin C.size,
                                  (C.program.lines m₁).left = .gate h' ∨ (C.program.lines m₁).right = .gate h' := by
                                rcases hused h' with hout | hv
                                · exact absurd hout hh'_not_out
                                · exact hv
                              have hh'_lt_m₁ : h'.val < m₁.val := by
                                rcases hm₁_read with hl | hr
                                · have hlt := C.program.lines_left_lt m₁; rw [hl] at hlt; exact hlt
                                · have hlt := C.program.lines_right_lt m₁; rw [hr] at hlt; exact hlt
                              have hm₁_ne_0 : m₁ ≠ g₀ := fun h => by have := congrArg Fin.val h; simp [g₀] at this; omega
                              have hm₁_ne_g' : m₁ ≠ g' := fun h => by have := congrArg Fin.val h; omega
                              have hm₁_ne_h' : m₁ ≠ h' := fun h => by have := congrArg Fin.val h; omega
                              have hm₁_elim : m₁ ∈ S.eliminated := by
                                apply b2SimplifyProgramOv_elim_of_const_arg _ ov C.program m₁ c_h'
                                rcases hm₁_read with hl | hr
                                · left; rw [hl]; exact hh'_c
                                · right; rw [hr]; exact hh'_c
                              by_cases hm₁h₀ : m₁ ≠ h₀
                              · exact hwin_5 c'_t h₀ h' m₁ hh₀_ne_0 hh₀_ne_g' hh'_ne_0 hh'_ne_g'
                                  hm₁_ne_0 hm₁_ne_g' hmerge hm₁h₀.symm hm₁_ne_h'.symm hh₀_elim hh'_elim hm₁_elim
                              · push Not at hm₁h₀; subst hm₁h₀
                                -- `m₁ = h₀` reads BOTH `g₀` (`.const c_fix`) and `h'` (`.const c_h'`) → collapses to `.const`!
                                have hm₁_const : ∃ c_m₁ : Bool, S.env (.gate m₁) = .const c_m₁ := by
                                  rcases hm₁_read with hlh' | hrh'
                                  · rcases hh₀_read with hl0 | hr0
                                    · exfalso; rw [hlh'] at hl0; exact hh'_ne_0 (by simpa using hl0)
                                    · obtain ⟨cm, _, hcm⟩ := b2SimplifyProgramOv_const_of_both_const
                                        (b2Restrict2InMap i j' false true) ov C.program m₁ c_h' c_fix
                                        (by rw [hlh']; exact hh'_c) (by rw [hr0]; exact h0c)
                                      exact ⟨cm, hcm⟩
                                  · rcases hh₀_read with hl0 | hr0
                                    · obtain ⟨cm, _, hcm⟩ := b2SimplifyProgramOv_const_of_both_const
                                        (b2Restrict2InMap i j' false true) ov C.program m₁ c_fix c_h'
                                        (by rw [hl0]; exact h0c) (by rw [hrh']; exact hh'_c)
                                      exact ⟨cm, hcm⟩
                                    · exfalso; rw [hrh'] at hr0; exact hh'_ne_0 (by simpa using hr0)
                                obtain ⟨c_m₁, hm₁_c⟩ := hm₁_const
                                have hm₁_not_out : C.outputs 0 ≠ .gate m₁ := hnot_out_of_const c'_t m₁ c_m₁ hm₁_c
                                obtain ⟨m₂, hm₂_read⟩ : ∃ m₂ : Fin C.size,
                                    (C.program.lines m₂).left = .gate m₁ ∨ (C.program.lines m₂).right = .gate m₁ := by
                                  rcases hused m₁ with hout | hv
                                  · exact absurd hout hm₁_not_out
                                  · exact hv
                                have hm₁_lt_m₂ : m₁.val < m₂.val := by
                                  rcases hm₂_read with hl | hr
                                  · have hlt := C.program.lines_left_lt m₂; rw [hl] at hlt; exact hlt
                                  · have hlt := C.program.lines_right_lt m₂; rw [hr] at hlt; exact hlt
                                have hm₂_elim : m₂ ∈ S.eliminated := by
                                  apply b2SimplifyProgramOv_elim_of_const_arg _ ov C.program m₂ c_m₁
                                  rcases hm₂_read with hl | hr
                                  · left; rw [hl]; exact hm₁_c
                                  · right; rw [hr]; exact hm₁_c
                                exact hwin_5 c'_t m₁ h' m₂ hm₁_ne_0 hm₁_ne_g' hh'_ne_0 hh'_ne_g'
                                  (fun h => by have := congrArg Fin.val h; simp [g₀] at this; omega)
                                  (fun h => by have := congrArg Fin.val h; omega)
                                  hm₁_ne_h'
                                  (fun h => by have := congrArg Fin.val h; omega)
                                  (fun h => by have := congrArg Fin.val h; omega)
                                  hm₁_elim hh'_elim hm₂_elim
              · -- Dead gate exists → delete via `b2_exists_deleteDeadGate`!
                push Not at hused
                obtain ⟨u, hout_ne, hdead⟩ := hused
                obtain ⟨k, hk, Q, ρ, hρ_ev, _, hQ_lin, hQ_nl⟩ :=
                  b2_exists_deleteDeadGate C.program u hfin_pos hdead
                let C' : B2Circuit (m + 2) 1 := ⟨k, Q, fun _ => ρ (C.outputs 0)⟩
                have hC'_comp : ∀ x, C'.eval x 0 = xor b (mod3Fn (m + 2) r x) := by
                  intro x; change Q.trace x (ρ (C.outputs 0)) = _
                  rw [hρ_ev x (C.outputs 0) hout_ne]; exact hcomp x
                have hC'_wt : C'.weightedSize ≤ C.weightedSize := by
                  dsimp only [C', B2Circuit.weightedSize, B2Program.weightedSize]; omega
                exact hsmaller b C' (by change k < C.size; omega) hC'_wt hC'_comp

/-- **EXPLICIT BREAKTHROUGH STRICTLY PAST `2n` IN FULL `B_2` (`2.2n - 4.4` on `MOD_3`):**
Combining weighted gate elimination (`9 * n - 18 ≤ 5 * #XOR + 3 * #AND`) with Boyar–Peralta–Pochuev
multiplicative complexity (`n - 2 ≤ #AND`), EVERY full-16-gate `B2Circuit n 1` computing
`xor b (mod3Fn n r x)` for `n ≥ 2` requires **`11 * n - 22 ≤ 5 * C.size`**
(i.e. **`C.size ≥ 2.2 * n - 4.4`**, strictly surpassing the `2n` full-basis barrier on an explicit
symmetric function with unit-cost `XOR`/`XNOR`!) -/
theorem mod3_b2_size_ge_11_div_5 {n : ℕ} (hn : 2 ≤ n) (r : ZMod 3) (b : Bool)
    (C : B2Circuit n 1) (hcomp : ∀ x, C.eval x 0 = xor b (mod3Fn n r x)) :
    11 * n - 22 ≤ 5 * C.size := by
  have hwt := mod3_b2_weighted_ge_9n_sub_18 n hn r b C hcomp
  have hnl := mod3_b2_nonlinear_ge_n_sub_2 hn r b C hcomp
  have htot := C.linear_add_nonlinear_le_size
  unfold B2Circuit.weightedSize B2Program.weightedSize at hwt
  unfold B2Circuit.linearGateCount B2Circuit.nonlinearGateCount at hnl htot
  omega

/-- **Unconditional Multiplicative Complexity of `m`-Point `secp256k1` Summation (`dlog % 3 = 0`):**
Every full-16-gate `B2Circuit m 1` deciding `dlog_G (x₁·G + ... + x_m·G) % 3 = 0` requires at least
**`m - 2`** nonlinear (`AND`-type) gates! -/
theorem secp256k1_iterAdd_mod3_b2_nonlinear_ge_m_sub_2 {m : ℕ} (hm2 : 2 ≤ m) (hmn : m < Secp256k1.n)
    (C : B2Circuit m 1)
    (hcomp : ∀ x : Fin m → Bool,
      C.eval x 0 = decide (secpDlog (secpIterAdd m (fun i => bitToSecp (x i))) % 3 = 0)) :
    m - 2 ≤ C.nonlinearGateCount :=
  mod3_b2_nonlinear_ge_n_sub_2 hm2 0 false C fun x => by
    rw [hcomp x, secpDlog_iterAdd_mod3_eq_mod3Fn hmn x]; simp

/-- **Unconditional `2.2m - 4.4` Full-`B_2` Breakthrough on `m`-Point `secp256k1` Summation:**
Every full-16-gate `B2Circuit m 1` deciding `dlog_G (x₁·G + ... + x_m·G) % 3 = 0` requires
**`11 * m - 22 ≤ 5 * C.size`** (strictly past `2m` with unit-cost `XOR`/`XNOR`!) -/
theorem secp256k1_iterAdd_mod3_b2_size_ge_11_div_5 {m : ℕ} (hm2 : 2 ≤ m) (hmn : m < Secp256k1.n)
    (C : B2Circuit m 1)
    (hcomp : ∀ x : Fin m → Bool,
      C.eval x 0 = decide (secpDlog (secpIterAdd m (fun i => bitToSecp (x i))) % 3 = 0)) :
    11 * m - 22 ≤ 5 * C.size :=
  mod3_b2_size_ge_11_div_5 hm2 0 false C fun x => by
    rw [hcomp x, secpDlog_iterAdd_mod3_eq_mod3Fn hmn x]; simp

/-- **Unconditional Multiplicative Complexity of Compressed `m`-Point `secp256k1` Summation:**
Every full-16-gate `B2Circuit (m * 257) 1` reading `m` compressed 257-bit `secp256k1` public keys
and deciding `dlog_G (P₁ + ... + P_m) % 3 = 0` requires at least **`m - 2`** nonlinear (`AND`-type) gates! -/
theorem secp256k1_compressed_iterAdd_mod3_b2_nonlinear_ge_m_sub_2 {m : ℕ}
    (hm2 : 2 ≤ m) (hmn : m < Secp256k1.n)
    (C : B2Circuit (m * 257) 1)
    (hcomp : ∀ Ps : Fin m → Secp256k1.Subgroup,
      C.eval (encodeCompressedSecpTuple Ps) 0 = decide (secpDlog (secpIterAdd m Ps) % 3 = 0)) :
    m - 2 ≤ C.nonlinearGateCount := by
  have hnc : ∃ x y : Fin m → Bool, mod3Fn m 0 x ≠ mod3Fn m 0 y :=
    (mod3Fn_hasInductiveQ23 hm2 0).nonconst
  obtain ⟨neg, C', _, _, hnl, hC'⟩ :=
    b2_compressed_secp_pullback C (f := mod3Fn m 0) hnc fun Ps x hPs => by
      subst hPs; rw [hcomp, secpDlog_iterAdd_mod3_eq_mod3Fn hmn x]
  exact le_trans (mod3_b2_nonlinear_ge_n_sub_2 hm2 0 neg C' hC') hnl

/-- **Unconditional `2.2m - 4.4` Full-`B_2` Breakthrough on Compressed `m`-Point `secp256k1` Summation:**
Every full-16-gate `B2Circuit (m * 257) 1` reading `m` compressed 257-bit `secp256k1` public keys
and deciding `dlog_G (P₁ + ... + P_m) % 3 = 0` satisfies **`11 * m - 22 ≤ 5 * C.size`**! -/
theorem secp256k1_compressed_iterAdd_mod3_b2_size_ge_11_div_5 {m : ℕ}
    (hm2 : 2 ≤ m) (hmn : m < Secp256k1.n)
    (C : B2Circuit (m * 257) 1)
    (hcomp : ∀ Ps : Fin m → Secp256k1.Subgroup,
      C.eval (encodeCompressedSecpTuple Ps) 0 = decide (secpDlog (secpIterAdd m Ps) % 3 = 0)) :
    11 * m - 22 ≤ 5 * C.size := by
  have hnc : ∃ x y : Fin m → Bool, mod3Fn m 0 x ≠ mod3Fn m 0 y :=
    (mod3Fn_hasInductiveQ23 hm2 0).nonconst
  obtain ⟨neg, C', hsz, _, _, hC'⟩ :=
    b2_compressed_secp_pullback C (f := mod3Fn m 0) hnc fun Ps x hPs => by
      subst hPs; rw [hcomp, secpDlog_iterAdd_mod3_eq_mod3Fn hmn x]
  have h := mod3_b2_size_ge_11_div_5 hm2 0 neg C' hC'
  omega

/-! ### 3C. Paul's (1977) Storage Access `SA_k`, Indirect Storage Access `ISA_k`, & `secp256k1`-Addressed Key Lookup -/

/-- Little-endian binary decoding of a `k`-bit address into `ℕ`. -/
def decodeBitsNat : ∀ (k : ℕ), (Fin k → Bool) → ℕ
  | 0, _ => 0
  | k + 1, a => (if a 0 then 1 else 0) + 2 * decodeBitsNat k (fun i => a i.succ)

theorem decodeBitsNat_lt : ∀ (k : ℕ) (a : Fin k → Bool), decodeBitsNat k a < 2 ^ k
  | 0, _ => by simp [decodeBitsNat]
  | k + 1, a => by
      have ih := decodeBitsNat_lt k (fun i => a i.succ)
      simp only [decodeBitsNat, Nat.pow_succ]
      split_ifs <;> omega

/-- Little-endian binary decoding of a `k`-bit address into `Fin (2 ^ k)`. -/
def decodeBits (k : ℕ) (a : Fin k → Bool) : Fin (2 ^ k) :=
  ⟨decodeBitsNat k a, decodeBitsNat_lt k a⟩

/-- Little-endian `k`-bit binary encoding of a natural number `m`. -/
def encodeBitsNat (k : ℕ) (m : ℕ) : Fin k → Bool :=
  fun i => decide ((m / 2 ^ i.val) % 2 = 1)

theorem decodeBitsNat_encodeBitsNat : ∀ (k m : ℕ), m < 2 ^ k →
    decodeBitsNat k (encodeBitsNat k m) = m
  | 0, m, hm => by simp at hm; simp [decodeBitsNat, hm]
  | k + 1, m, hm => by
      have hsub : (fun i : Fin k => encodeBitsNat (k + 1) m i.succ) = encodeBitsNat k (m / 2) := by
        funext i
        unfold encodeBitsNat
        simp only [Fin.val_succ, Nat.pow_succ, Nat.div_div_eq_div_mul, mul_comm]
      have hdiv : m / 2 < 2 ^ k := by
        rw [Nat.pow_succ] at hm; omega
      simp only [decodeBitsNat, hsub, decodeBitsNat_encodeBitsNat k (m / 2) hdiv]
      unfold encodeBitsNat
      simp only [Fin.val_zero, pow_zero, Nat.div_one]
      have hmod : m % 2 = 0 ∨ m % 2 = 1 := Nat.mod_two_eq_zero_or_one m
      rcases hmod with h0 | h1
      · simp [h0]; omega
      · simp [h1]; omega

theorem decodeBits_encodeBitsNat (k : ℕ) (idx : Fin (2 ^ k)) :
    decodeBits k (encodeBitsNat k idx.val) = idx :=
  Fin.ext (decodeBitsNat_encodeBitsNat k idx.val idx.isLt)

/-- **Paul's (1977) Unified Full-`B_2` Access Lower Bound (`2 * |A| - 2 ≤ C.size`):**
For ANY `N, k : ℕ`, ANY injective `k`-bit address wire map `addrIn : Fin k → Fin N`,
ANY injective `2^k`-bit data wire map `dataIn : Fin (2^k) → Fin N`, and ANY active subset
`A ⊆ Fin (2^k)` (`2 ≤ A.card`) disjoint from `addrIn`:
every full-16-gate `B2Circuit N 1` (with unit-cost `XOR`/`XNOR`) that computes `xor b (x (dataIn idx))`
whenever `decodeBits k (addr x) = idx ∈ A` requires at least **`2 * A.card - 2`** gates! -/
theorem paul_general_access_b2_size_ge {N k : ℕ}
    (addrIn : Fin k → Fin N) (haddr_inj : Function.Injective addrIn)
    (dataIn : Fin (2 ^ k) → Fin N) (hdata_inj : Function.Injective dataIn) :
    ∀ (m : ℕ), 2 ≤ m →
      ∀ (A : Finset (Fin (2 ^ k))), A.card = m →
        (∀ (i : Fin k) (idx : Fin (2 ^ k)), idx ∈ A → addrIn i ≠ dataIn idx) →
        ∀ (s : ℕ) (b : Bool) (C : B2Circuit N 1), C.size = s →
          (∀ (idx : Fin (2 ^ k)), idx ∈ A → ∀ (x : Fin N → Bool),
            decodeBits k (fun i => x (addrIn i)) = idx →
            C.eval x 0 = xor b (x (dataIn idx))) →
          2 * m - 2 ≤ C.size := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih_m =>
      intro hm2 A hAcard hdisj s
      induction s using Nat.strong_induction_on with
      | ind s ih_s =>
          intro b C hCsize hcomp
          -- Normalize `C` upfront via `b2SimplifyProgram (idSymInMap N) C.program`.
          suffices hnorm_goal : ∀ (b : Bool) (C : B2Circuit N 1), C.size ≤ s →
              (∀ u : Fin C.size, (C.program.lines u).left ≠ (C.program.lines u).right ∧
                isEssentialB2Op (C.program.lines u).op = true) →
              (∀ (idx : Fin (2 ^ k)), idx ∈ A → ∀ (x : Fin N → Bool),
                decodeBits k (fun i => x (addrIn i)) = idx →
                C.eval x 0 = xor b (x (dataIn idx))) →
              2 * m - 2 ≤ C.size by
            let SN := b2SimplifyProgram (idSymInMap N) C.program
            have hsz_SN : SN.size ≤ C.size := by
              have h := b2SimplifyProgramOv_size_add_eliminated (idSymInMap N) (fun _ => none) C.program
              change SN.size + _ = C.size at h; omega
            have hsound : ∀ x, (SN.env (C.outputs 0)).eval SN.program x = C.eval x 0 := by
              intro x
              have h := b2SimplifyProgramOv_sound (idSymInMap N) (fun _ => none) C.program x
                (fun _ _ h => by cases h) (C.outputs 0)
              have hmap : (fun i => (idSymInMap N i).eval .empty x) = x := by
                funext i; simp [idSymInMap, B2SymWire.eval]
              rw [hmap] at h; exact h
            have hex_in : ∀ (idx : Fin (2 ^ k)), idx ∈ A → ∀ val : Bool,
                ∃ x : Fin N → Bool, decodeBits k (fun i => x (addrIn i)) = idx ∧ x (dataIn idx) = val := by
              classical
              intro idx hidx val
              refine ⟨fun u => if h : ∃ i : Fin k, addrIn i = u then
                encodeBitsNat k idx.val (Classical.choose h) else val, ?_, ?_⟩
              · have haddr : (fun i : Fin k => if h : ∃ i' : Fin k, addrIn i' = addrIn i then
                    encodeBitsNat k idx.val (Classical.choose h) else val) = encodeBitsNat k idx.val := by
                  funext i
                  have hex : ∃ i' : Fin k, addrIn i' = addrIn i := ⟨i, rfl⟩
                  simp only [hex, ↓reduceDIte]
                  have heq : Classical.choose hex = i := haddr_inj (Classical.choose_spec hex)
                  rw [heq]
                rw [haddr, decodeBits_encodeBitsNat]
              · have hno : ¬ ∃ i : Fin k, addrIn i = dataIn idx := by
                  rintro ⟨i, hi⟩; exact hdisj i idx hidx hi
                simp [hno]
            cases hout : SN.env (C.outputs 0) with
            | const c =>
                exfalso
                obtain ⟨idx, hidx⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
                obtain ⟨x0, ha0, hv0⟩ := hex_in idx hidx false
                obtain ⟨x1, ha1, hv1⟩ := hex_in idx hidx true
                have h0 := hsound x0; rw [hout, hcomp idx hidx x0 ha0, hv0] at h0
                have h1 := hsound x1; rw [hout, hcomp idx hidx x1 ha1, hv1] at h1
                have heq := bool_xor_inj (h0.symm.trans h1)
                cases heq
            | wire neg w =>
                let C' : B2Circuit N 1 := ⟨SN.size, SN.program, fun _ => w⟩
                have hcomp' : ∀ idx ∈ A, ∀ x, decodeBits k (fun i => x (addrIn i)) = idx →
                    C'.eval x 0 = xor (xor b neg) (x (dataIn idx)) := by
                  intro idx hidx x ha
                  have h := hsound x; rw [hout, hcomp idx hidx x ha] at h
                  simp only [B2SymWire.eval] at h
                  change SN.program.trace x w = _
                  have h2 := (bool_xor_eq_iff neg (SN.program.trace x w) _).mp h
                  rw [h2]; cases b <;> cases neg <;> cases x (dataIn idx) <;> rfl
                exact le_trans (hnorm_goal (xor b neg) C' (by change SN.size ≤ s; omega)
                  (b2SimplifyProgramOv_normalized (idSymInMap N) (fun _ => none) C.program)
                  hcomp') hsz_SN
          clear b C hCsize hcomp
          intro b C hCsize hnorm hcomp
          classical
          have hex_in : ∀ (idx : Fin (2 ^ k)), idx ∈ A → ∀ val : Bool,
              ∃ x : Fin N → Bool, decodeBits k (fun i => x (addrIn i)) = idx ∧ x (dataIn idx) = val := by
            intro idx hidx val
            refine ⟨fun u => if h : ∃ i : Fin k, addrIn i = u then
              encodeBitsNat k idx.val (Classical.choose h) else val, ?_, ?_⟩
            · have haddr : (fun i : Fin k => if h : ∃ i' : Fin k, addrIn i' = addrIn i then
                  encodeBitsNat k idx.val (Classical.choose h) else val) = encodeBitsNat k idx.val := by
                funext i
                have hex : ∃ i' : Fin k, addrIn i' = addrIn i := ⟨i, rfl⟩
                simp only [hex, ↓reduceDIte]
                have heq : Classical.choose hex = i := haddr_inj (Classical.choose_spec hex)
                rw [heq]
              rw [haddr, decodeBits_encodeBitsNat]
            · have hno : ¬ ∃ i : Fin k, addrIn i = dataIn idx := by
                rintro ⟨i, hi⟩; exact hdisj i idx hidx hi
              simp [hno]
          have hN_pos : 0 < N := by
            obtain ⟨idx, _⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
            exact (dataIn idx).pos
          by_cases hused : ∀ u : Fin C.size, C.outputs 0 = .gate u ∨
              ∃ v : Fin C.size, (C.program.lines v).left = .gate u ∨
                (C.program.lines v).right = .gate u
          · have hdep_A : ∀ idx ∈ A, ∃ x : Fin N → Bool,
                C.eval x 0 ≠ C.eval (Function.update x (dataIn idx) (!x (dataIn idx))) 0 := by
              intro idx hidx
              obtain ⟨x, ha, _⟩ := hex_in idx hidx false
              refine ⟨x, ?_⟩
              have ha' : decodeBits k (fun i => Function.update x (dataIn idx) (!x (dataIn idx)) (addrIn i)) = idx := by
                have heq : (fun i => Function.update x (dataIn idx) (!x (dataIn idx)) (addrIn i)) =
                    (fun i => x (addrIn i)) := by
                  funext i; exact Function.update_of_ne (hdisj i idx hidx) _ _
                rw [heq, ha]
              rw [hcomp idx hidx x ha, hcomp idx hidx _ ha', Function.update_self]
              cases b <;> cases x (dataIn idx) <;> decide
            have hout_ne_input : ∀ u : Fin N, C.outputs 0 ≠ .input u := by
              intro u hout
              obtain ⟨idx₁, h₁, idx₂, h₂, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
              have hex_diff : ∃ idx ∈ A, dataIn idx ≠ u := by
                by_cases heq1 : dataIn idx₁ = u
                · exact ⟨idx₂, h₂, fun h => hne12 (hdata_inj (heq1.trans h.symm))⟩
                · exact ⟨idx₁, h₁, heq1⟩
              obtain ⟨idx, hidx, hne⟩ := hex_diff
              obtain ⟨x, hx⟩ := hdep_A idx hidx
              simp only [B2Circuit.eval, hout, B2Program.trace_input,
                Function.update_of_ne hne.symm] at hx
              exact hx rfl
            have hread_A : ∀ idx ∈ A, ∃ u : Fin C.size,
                (C.program.lines u).left = .input (dataIn idx) ∨
                (C.program.lines u).right = .input (dataIn idx) := by
              intro idx hidx
              by_contra hno
              push Not at hno
              obtain ⟨x, hx⟩ := hdep_A idx hidx
              let x' := Function.update x (dataIn idx) (!x (dataIn idx))
              have hall_eq : ∀ (j : ℕ) (hj : j < C.size), C.program.eval x ⟨j, hj⟩ = C.program.eval x' ⟨j, hj⟩ := by
                intro j
                induction j using Nat.strong_induction_on with
                | ind j ih =>
                    intro hj
                    let u : Fin C.size := ⟨j, hj⟩
                    have htr : ∀ ww : B2Wire N C.size, b2WireLt ww u → ww ≠ .input (dataIn idx) →
                        C.program.trace x ww = C.program.trace x' ww := by
                      intro ww hww hne
                      cases ww with
                      | input r =>
                          have hne' : r ≠ dataIn idx := fun h => hne (by rw [h])
                          simp [x', Function.update_of_ne hne']
                      | gate v => exact ih v.val hww v.isLt
                    rw [C.program.eval_eq_lines x u, C.program.eval_eq_lines x' u,
                      htr _ (C.program.lines_left_lt u) (hno u).1,
                      htr _ (C.program.lines_right_lt u) (hno u).2]
              cases hout : C.outputs 0 with
              | input u => exact hout_ne_input u hout
              | gate v =>
                  simp only [B2Circuit.eval, hout, B2Program.trace_gate] at hx
                  exact hx (hall_eq v.val v.isLt)
            let activePred : ℕ → Prop := fun j => ∃ hj : j < C.size, ∃ idx ∈ A,
              (C.program.lines ⟨j, hj⟩).left = .input (dataIn idx) ∨
              (C.program.lines ⟨j, hj⟩).right = .input (dataIn idx)
            have hex_act : ∃ j, activePred j := by
              obtain ⟨idx, hidx⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
              obtain ⟨u, hu⟩ := hread_A idx hidx
              exact ⟨u.val, u.isLt, idx, hidx, hu⟩
            let jf := Nat.find hex_act
            obtain ⟨hjf_lt, idx₀, hidx₀, hgf_read⟩ := Nat.find_spec hex_act
            let gf : Fin C.size := ⟨jf, hjf_lt⟩
            let i₀ : Fin N := dataIn idx₀
            have hbefore_no_A : ∀ (v : Fin C.size), v.val < jf → ∀ idx ∈ A,
                (C.program.lines v).left ≠ .input (dataIn idx) ∧
                (C.program.lines v).right ≠ .input (dataIn idx) := by
              intro v hv idx hidx
              have hmin := Nat.find_min hex_act hv
              constructor
              · intro hl; exact hmin ⟨v.isLt, idx, hidx, Or.inl hl⟩
              · intro hr; exact hmin ⟨v.isLt, idx, hidx, Or.inr hr⟩
            have hwin_elim2 : ∀ (ov : Fin C.size → Option Bool) (a_def : Bool),
                let S := b2SimplifyProgramOv (b2FixOneInMap i₀ a_def) ov C.program
                2 ≤ S.eliminated.card →
                (∀ idx ∈ A.erase idx₀, ∀ x : Fin N → Bool,
                  decodeBits k (fun i => x (addrIn i)) = idx →
                  (S.env (C.outputs 0)).eval S.program x = xor b (x (dataIn idx))) →
                2 * m - 2 ≤ C.size := by
              intro ov a_def S hcard2 hsoundA
              have hcons := b2SimplifyProgramOv_size_add_eliminated (b2FixOneInMap i₀ a_def) ov C.program
              change S.size + S.eliminated.card = C.size at hcons
              by_cases hm2eq : m = 2
              · omega
              · have hA'_card : (A.erase idx₀).card = m - 1 := by
                  rw [Finset.card_erase_of_mem hidx₀, hAcard]
                cases hout : S.env (C.outputs 0) with
                | const c =>
                    exfalso
                    obtain ⟨idx₁, hidx₁⟩ := Finset.card_pos.mp (by omega : 0 < (A.erase idx₀).card)
                    have hidx₁A : idx₁ ∈ A := Finset.mem_of_mem_erase hidx₁
                    obtain ⟨x0, ha0, hv0⟩ := hex_in idx₁ hidx₁A false
                    obtain ⟨x1, ha1, hv1⟩ := hex_in idx₁ hidx₁A true
                    have h0 := hsoundA idx₁ hidx₁ x0 ha0; rw [hout, hv0] at h0
                    have h1 := hsoundA idx₁ hidx₁ x1 ha1; rw [hout, hv1] at h1
                    have heq := bool_xor_inj (h0.symm.trans h1)
                    cases heq
                | wire neg w_out =>
                    let C' : B2Circuit N 1 := ⟨S.size, S.program, fun _ => w_out⟩
                    have hcomp' : ∀ idx ∈ A.erase idx₀, ∀ x,
                        decodeBits k (fun i => x (addrIn i)) = idx →
                        C'.eval x 0 = xor (xor b neg) (x (dataIn idx)) := by
                      intro idx hidx x ha
                      have hs := hsoundA idx hidx x ha; rw [hout] at hs
                      simp only [B2SymWire.eval] at hs
                      change S.program.trace x w_out = _
                      have h2 := (bool_xor_eq_iff neg (S.program.trace x w_out) _).mp hs
                      rw [h2]; cases b <;> cases neg <;> cases x (dataIn idx) <;> rfl
                    have hrec := ih_m (m - 1) (by omega) (by omega) (A.erase idx₀) hA'_card
                      (fun i idx hidx => hdisj i idx (Finset.mem_of_mem_erase hidx))
                      C'.size (xor b neg) C' rfl hcomp'
                    change 2 * (m - 1) - 2 ≤ S.size at hrec
                    omega
            have hfix_sound : ∀ (a : Bool) (idx : Fin (2 ^ k)), idx ∈ A.erase idx₀ →
                ∀ x : Fin N → Bool, decodeBits k (fun i => x (addrIn i)) = idx →
                ((b2SimplifyProgram (b2FixOneInMap i₀ a) C.program).env (C.outputs 0)).eval
                  (b2SimplifyProgram (b2FixOneInMap i₀ a) C.program).program x =
                  xor b (x (dataIn idx)) := by
              intro a idx hidx x ha
              have hidxA : idx ∈ A := Finset.mem_of_mem_erase hidx
              have hne : idx ≠ idx₀ := Finset.ne_of_mem_erase hidx
              have hs := b2SimplifyProgramOv_sound (b2FixOneInMap i₀ a) (fun _ => none) C.program x
                (fun _ _ h => by cases h) (C.outputs 0)
              have hmap : (fun u => (b2FixOneInMap i₀ a u).eval .empty x) = Function.update x i₀ a := by
                funext u
                unfold b2FixOneInMap
                by_cases hu : u = i₀
                · subst hu; simp [B2SymWire.eval]
                · simp [hu, B2SymWire.eval]
              rw [hmap] at hs
              have ha' : decodeBits k (fun i => Function.update x i₀ a (addrIn i)) = idx := by
                have heq : (fun i => Function.update x i₀ a (addrIn i)) = (fun i => x (addrIn i)) := by
                  funext i; exact Function.update_of_ne (hdisj i idx₀ hidx₀) _ _
                rw [heq, ha]
              have hdata' : Function.update x i₀ a (dataIn idx) = x (dataIn idx) :=
                Function.update_of_ne (fun h => hne (hdata_inj h)) _ _
              exact hs.trans ((hcomp idx hidxA _ ha').trans (by rw [hdata']))
            -- **Case 1:** Some second gate `g₂ ≠ gf` ALSO reads `.input i₀`!
            by_cases hex_g₂ : ∃ g₂ : Fin C.size, g₂ ≠ gf ∧
                ((C.program.lines g₂).left = .input i₀ ∨ (C.program.lines g₂).right = .input i₀)
            · obtain ⟨g₂, hg₂_ne, hg₂_read⟩ := hex_g₂
              apply hwin_elim2 (fun _ => none) false
              · let S := b2SimplifyProgram (b2FixOneInMap i₀ false) C.program
                have hi_c : S.env (.input i₀) = .const false :=
                  b2SimplifyProgramOv_env_input_const (b2FixOneInMap i₀ false) i₀ false
                    (b2FixOneInMap_self i₀ false) (fun _ => none) C.program
                have hgf_e : gf ∈ S.eliminated := by
                  apply b2SimplifyProgramOv_elim_of_const_arg (b2FixOneInMap i₀ false) (fun _ => none)
                    C.program gf false
                  rcases hgf_read with hl | hr
                  · left; rw [hl]; exact hi_c
                  · right; rw [hr]; exact hi_c
                have hg₂_e : g₂ ∈ S.eliminated := by
                  apply b2SimplifyProgramOv_elim_of_const_arg (b2FixOneInMap i₀ false) (fun _ => none)
                    C.program g₂ false
                  rcases hg₂_read with hl | hr
                  · left; rw [hl]; exact hi_c
                  · right; rw [hr]; exact hi_c
                have hsub : ({gf, g₂} : Finset (Fin C.size)) ⊆ S.eliminated := by
                  intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                  rcases hv with rfl | rfl
                  · exact hgf_e
                  · exact hg₂_e
                calc 2 = ({gf, g₂} : Finset (Fin C.size)).card := (Finset.card_pair hg₂_ne.symm).symm
                  _ ≤ S.eliminated.card := Finset.card_le_card hsub
              · exact hfix_sound false
            · -- **Case 2:** `gf` is the SOLE reader of `.input i₀`!
              push Not at hex_g₂
              have hgf_not_out : C.outputs 0 ≠ .gate gf := by
                intro hout
                have hA'_pos : 0 < (A.erase idx₀).card := by
                  rw [Finset.card_erase_of_mem hidx₀, hAcard]; omega
                obtain ⟨idx₁, hidx₁e⟩ := Finset.card_pos.mp hA'_pos
                have hidx₁ : idx₁ ∈ A := Finset.mem_of_mem_erase hidx₁e
                have hne10 : idx₁ ≠ idx₀ := Finset.ne_of_mem_erase hidx₁e
                obtain ⟨w_other, hw_lt, hgf_in⟩ : ∃ w_other : B2Wire N C.size,
                    b2WireLt w_other gf ∧
                    (((C.program.lines gf).left = .input i₀ ∧ (C.program.lines gf).right = w_other) ∨
                     ((C.program.lines gf).left = w_other ∧ (C.program.lines gf).right = .input i₀)) := by
                  rcases hgf_read with hl | hr
                  · exact ⟨(C.program.lines gf).right, C.program.lines_right_lt gf, Or.inl ⟨hl, rfl⟩⟩
                  · exact ⟨(C.program.lines gf).left, C.program.lines_left_lt gf, Or.inr ⟨rfl, hr⟩⟩
                by_cases hw_i1 : w_other = .input (dataIn idx₁)
                · obtain ⟨x, ha, _⟩ := hex_in idx₀ hidx₀ false
                  have hne_i : i₀ ≠ dataIn idx₁ := fun h => hne10 (hdata_inj h.symm)
                  have hval : ∀ a₁ a₂ : Bool,
                      let x' := Function.update (Function.update x i₀ a₁) (dataIn idx₁) a₂
                      C.program.eval x' gf = xor b a₁ := by
                    intro a₁ a₂ x'
                    have ha' : decodeBits k (fun i => x' (addrIn i)) = idx₀ := by
                      have heq : (fun i => x' (addrIn i)) = (fun i => x (addrIn i)) := by
                        funext i
                        have h1 : addrIn i ≠ dataIn idx₁ := hdisj i idx₁ hidx₁
                        have h2 : addrIn i ≠ i₀ := hdisj i idx₀ hidx₀
                        simp [x', Function.update_of_ne h1, Function.update_of_ne h2]
                      rw [heq, ha]
                    have hc := hcomp idx₀ hidx₀ x' ha'
                    have hxi0 : x' i₀ = a₁ := by simp [x', Function.update_of_ne hne_i]
                    change C.program.trace x' (C.outputs 0) = xor b (x' i₀) at hc
                    rw [hout, B2Program.trace_gate, hxi0] at hc
                    exact hc
                  have hess := (hnorm gf).2
                  rcases hgf_in with ⟨hl, hr⟩ | ⟨hl, hr⟩
                  · have hpt : ∀ a₁ a₂ : Bool, (C.program.lines gf).op a₁ a₂ = xor b a₁ := by
                      intro a₁ a₂
                      have h1 := hval a₁ a₂
                      dsimp only at h1
                      rw [C.program.eval_eq_lines _ gf, hl, hr, hw_i1] at h1
                      simpa [B2Program.trace_input, Function.update_of_ne hne_i] using h1
                    unfold isEssentialB2Op at hess
                    simp [hpt] at hess
                  · have hpt : ∀ a₁ a₂ : Bool, (C.program.lines gf).op a₂ a₁ = xor b a₁ := by
                      intro a₁ a₂
                      have h1 := hval a₁ a₂
                      dsimp only at h1
                      rw [C.program.eval_eq_lines _ gf, hl, hr, hw_i1] at h1
                      simpa [B2Program.trace_input, Function.update_of_ne hne_i] using h1
                    unfold isEssentialB2Op at hess
                    simp [hpt] at hess
                · obtain ⟨x, hx⟩ := hdep_A idx₁ hidx₁
                  let x' := Function.update x (dataIn idx₁) (!x (dataIn idx₁))
                  have hbefore_eq : ∀ (j : ℕ) (hj : j < C.size), j < jf →
                      C.program.eval x ⟨j, hj⟩ = C.program.eval x' ⟨j, hj⟩ := by
                    intro j
                    induction j using Nat.strong_induction_on with
                    | ind j ih =>
                        intro hj hlt
                        let u : Fin C.size := ⟨j, hj⟩
                        have hno := hbefore_no_A u hlt idx₁ hidx₁
                        have htr : ∀ ww : B2Wire N C.size, b2WireLt ww u → ww ≠ .input (dataIn idx₁) →
                            C.program.trace x ww = C.program.trace x' ww := by
                          intro ww hww hne
                          cases ww with
                          | input r =>
                              have hne' : r ≠ dataIn idx₁ := fun h => hne (by rw [h])
                              simp [x', Function.update_of_ne hne']
                          | gate v => exact ih v.val hww v.isLt (lt_trans hww hlt)
                        rw [C.program.eval_eq_lines x u, C.program.eval_eq_lines x' u,
                          htr _ (C.program.lines_left_lt u) hno.1,
                          htr _ (C.program.lines_right_lt u) hno.2]
                  have hw_eq : C.program.trace x w_other = C.program.trace x' w_other := by
                    cases hw : w_other with
                    | input r =>
                        have hne' : r ≠ dataIn idx₁ := fun h => hw_i1 (by rw [hw, h])
                        simp [x', Function.update_of_ne hne']
                    | gate v =>
                        rw [hw] at hw_lt
                        exact hbefore_eq v.val v.isLt hw_lt
                  have hi0_eq : x i₀ = x' i₀ := by
                    have hne' : i₀ ≠ dataIn idx₁ := fun h => hne10 (hdata_inj h.symm)
                    simp [x', Function.update_of_ne hne']
                  have hgf_eq : C.program.eval x gf = C.program.eval x' gf := by
                    rw [C.program.eval_eq_lines x gf, C.program.eval_eq_lines x' gf]
                    rcases hgf_in with ⟨hl, hr⟩ | ⟨hl, hr⟩
                    · rw [hl, hr, B2Program.trace_input, B2Program.trace_input, hi0_eq, hw_eq]
                    · rw [hl, hr, B2Program.trace_input, B2Program.trace_input, hi0_eq, hw_eq]
                  simp only [B2Circuit.eval, hout, B2Program.trace_gate] at hx
                  exact hx hgf_eq
              obtain ⟨h, hh_read⟩ : ∃ h : Fin C.size,
                  (C.program.lines h).left = .gate gf ∨ (C.program.lines h).right = .gate gf := by
                rcases hused gf with hout | hv
                · exact absurd hout hgf_not_out
                · exact hv
              have hgf_ne_h : gf ≠ h := by
                intro heq; subst heq
                rcases hh_read with hl | hr
                · have hlt := C.program.lines_left_lt gf; rw [hl] at hlt; exact lt_irrefl _ hlt
                · have hlt := C.program.lines_right_lt gf; rw [hr] at hlt; exact lt_irrefl _ hlt
              rcases (isEssentialB2Op_iff_linear_or_andType _).mp (hnorm gf).2 with hgf_lin | hgf_and
              · -- **Subcase 2c (`gf` is linear):** override `gf` to `.const false` via `b2SimplifyProgramOv_sound_off`!
                obtain ⟨c₀, hc₀⟩ := linear_eq_xor_const hgf_lin
                obtain ⟨w_other, hw_lt, hw_ne_i0, hgf_in⟩ : ∃ w_other : B2Wire N C.size,
                    b2WireLt w_other gf ∧ w_other ≠ .input i₀ ∧
                    (((C.program.lines gf).left = .input i₀ ∧ (C.program.lines gf).right = w_other) ∨
                     ((C.program.lines gf).left = w_other ∧ (C.program.lines gf).right = .input i₀)) := by
                  rcases hgf_read with hl | hr
                  · exact ⟨(C.program.lines gf).right, C.program.lines_right_lt gf,
                      fun h => (hnorm gf).1 (hl.trans h.symm), Or.inl ⟨hl, rfl⟩⟩
                  · exact ⟨(C.program.lines gf).left, C.program.lines_left_lt gf,
                      fun h => (hnorm gf).1 (h.trans hr.symm), Or.inr ⟨rfl, hr⟩⟩
                have hbefore_indep : ∀ (j : ℕ) (hj : j < C.size), j < jf →
                    ∀ (x : Fin N → Bool) (a : Bool),
                      C.program.eval (Function.update x i₀ a) ⟨j, hj⟩ = C.program.eval x ⟨j, hj⟩ := by
                  intro j
                  induction j using Nat.strong_induction_on with
                  | ind j ih =>
                      intro hj hlt x a
                      let u : Fin C.size := ⟨j, hj⟩
                      have hne : u ≠ gf := fun heq => by have := congrArg Fin.val heq; simp only [u, gf] at this; omega
                      have hno := hex_g₂ u hne
                      have htr : ∀ ww : B2Wire N C.size, b2WireLt ww u → ww ≠ .input i₀ →
                          C.program.trace (Function.update x i₀ a) ww = C.program.trace x ww := by
                        intro ww hww hne_w
                        cases ww with
                        | input r =>
                            have hne' : r ≠ i₀ := fun h => hne_w (by rw [h])
                            simp [Function.update_of_ne hne']
                        | gate v => exact ih v.val hww v.isLt (lt_trans hww hlt) x a
                      rw [C.program.eval_eq_lines _ u, C.program.eval_eq_lines _ u,
                        htr _ (C.program.lines_left_lt u) hno.1,
                        htr _ (C.program.lines_right_lt u) hno.2]
                have hw_indep : ∀ (x : Fin N → Bool) (a : Bool),
                    C.program.trace (Function.update x i₀ a) w_other = C.program.trace x w_other := by
                  intro x a
                  cases hw : w_other with
                  | input r =>
                      have hne' : r ≠ i₀ := fun h => hw_ne_i0 (by rw [hw, h])
                      simp [Function.update_of_ne hne']
                  | gate v =>
                      rw [hw] at hw_lt
                      exact hbefore_indep v.val v.isLt hw_lt x a
                let ov : Fin C.size → Option Bool := fun u => if u = gf then some false else none
                apply hwin_elim2 ov false
                · let S := b2SimplifyProgramOv (b2FixOneInMap i₀ false) ov C.program
                  have hgf_ov := b2SimplifyProgramOv_of_override (b2FixOneInMap i₀ false) ov C.program
                    gf false (by simp [ov])
                  have hh_e : h ∈ S.eliminated := by
                    apply b2SimplifyProgramOv_elim_of_const_arg (b2FixOneInMap i₀ false) ov C.program h false
                    rcases hh_read with hl | hr
                    · left; rw [hl]; exact hgf_ov.2
                    · right; rw [hr]; exact hgf_ov.2
                  have hsub : ({gf, h} : Finset (Fin C.size)) ⊆ S.eliminated := by
                    intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                    rcases hv with rfl | rfl
                    · exact hgf_ov.1
                    · exact hh_e
                  calc 2 = ({gf, h} : Finset (Fin C.size)).card := (Finset.card_pair hgf_ne_h).symm
                    _ ≤ S.eliminated.card := Finset.card_le_card hsub
                · intro idx hidx x ha
                  have hidxA : idx ∈ A := Finset.mem_of_mem_erase hidx
                  have hne : idx ≠ idx₀ := Finset.ne_of_mem_erase hidx
                  let a_x : Bool := xor c₀ (C.program.trace x w_other)
                  let x' : Fin N → Bool := Function.update x i₀ a_x
                  have hmatch : ∀ r : Fin N, r ∉ ({i₀} : Finset (Fin N)) →
                      (b2FixOneInMap i₀ false r).eval .empty x = x' r := by
                    intro r hr
                    have hne_r : r ≠ i₀ := by simpa using hr
                    simp [b2FixOneInMap, hne_r, B2SymWire.eval, x']
                  have hguard : ∀ u : Fin C.size, ov u = none → ∀ r ∈ ({i₀} : Finset (Fin N)),
                      (C.program.lines u).left ≠ .input r ∧ (C.program.lines u).right ≠ .input r := by
                    intro u hu r hr
                    have hr' : r = i₀ := by simpa using hr
                    subst hr'
                    have hu_ne : u ≠ gf := by intro heq; simp [ov, heq] at hu
                    exact hex_g₂ u hu_ne
                  have hov_ok : ∀ (u : Fin C.size) (c : Bool), ov u = some c → C.program.eval x' u = c := by
                    intro u c hu
                    dsimp only [ov] at hu
                    split_ifs at hu with hEq
                    subst hEq; cases hu
                    rw [C.program.eval_eq_lines x' gf, hc₀]
                    rcases hgf_in with ⟨hl, hr⟩ | ⟨hl, hr⟩
                    · rw [hl, hr, B2Program.trace_input, hw_indep x a_x]
                      simp only [x', Function.update_self, a_x]
                      cases c₀ <;> cases C.program.trace x w_other <;> rfl
                    · rw [hl, hr, B2Program.trace_input, hw_indep x a_x]
                      simp only [x', Function.update_self, a_x]
                      cases c₀ <;> cases C.program.trace x w_other <;> rfl
                  have hs := b2SimplifyProgramOv_sound_off (b2FixOneInMap i₀ false) {i₀} x' x hmatch
                    ov C.program hguard hov_ok (C.outputs 0) (fun r _ => hout_ne_input r)
                  have ha' : decodeBits k (fun i => x' (addrIn i)) = idx := by
                    have heq : (fun i => x' (addrIn i)) = (fun i => x (addrIn i)) := by
                      funext i; exact Function.update_of_ne (hdisj i idx₀ hidx₀) _ _
                    rw [heq, ha]
                  have hdata' : x' (dataIn idx) = x (dataIn idx) :=
                    Function.update_of_ne (fun h => hne (hdata_inj h)) _ _
                  exact hs.trans ((hcomp idx hidxA x' ha').trans (by rw [hdata']))
              · -- **Subcase 2b (`gf` is `AND`-type):** fix `x i₀` to controlling value of `gf`! Kills `{gf, h}`!
                have hctrl : ∃ a c : Bool,
                    let S := b2SimplifyProgram (b2FixOneInMap i₀ a) C.program
                    gf ∈ S.eliminated ∧ S.env (.gate gf) = .const c := by
                  rcases hgf_read with hl | hr
                  · obtain ⟨a, c, hc, _⟩ := andType_exists_controlling_left hgf_and
                    refine ⟨a, c, b2SimplifyProgramOv_const_of_controlling_left
                      (b2FixOneInMap i₀ a) (fun _ => none) C.program gf a c rfl hc ?_⟩
                    rw [hl]
                    exact b2SimplifyProgramOv_env_input_const (b2FixOneInMap i₀ a) i₀ a
                      (b2FixOneInMap_self i₀ a) (fun _ => none) C.program
                  · obtain ⟨a, c, hc, _⟩ := andType_exists_controlling_right hgf_and
                    refine ⟨a, c, b2SimplifyProgramOv_const_of_controlling_right
                      (b2FixOneInMap i₀ a) (fun _ => none) C.program gf a c rfl hc ?_⟩
                    rw [hr]
                    exact b2SimplifyProgramOv_env_input_const (b2FixOneInMap i₀ a) i₀ a
                      (b2FixOneInMap_self i₀ a) (fun _ => none) C.program
                obtain ⟨a, c, hgf_e, hgf_c⟩ := hctrl
                apply hwin_elim2 (fun _ => none) a
                · let S := b2SimplifyProgram (b2FixOneInMap i₀ a) C.program
                  have hh_e : h ∈ S.eliminated := by
                    apply b2SimplifyProgramOv_elim_of_const_arg (b2FixOneInMap i₀ a) (fun _ => none)
                      C.program h c
                    rcases hh_read with hl | hr
                    · left; rw [hl]; exact hgf_c
                    · right; rw [hr]; exact hgf_c
                  have hsub : ({gf, h} : Finset (Fin C.size)) ⊆ S.eliminated := by
                    intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                    rcases hv with rfl | rfl
                    · exact hgf_e
                    · exact hh_e
                  calc 2 = ({gf, h} : Finset (Fin C.size)).card := (Finset.card_pair hgf_ne_h).symm
                    _ ≤ S.eliminated.card := Finset.card_le_card hsub
                · exact hfix_sound a
          · push Not at hused
            obtain ⟨u, hout_ne, hdead⟩ := hused
            obtain ⟨kQ, hkQ, Q, ρ, hρ_ev, _, _, _⟩ :=
              b2_exists_deleteDeadGate C.program u hN_pos hdead
            let C' : B2Circuit N 1 := ⟨kQ, Q, fun _ => ρ (C.outputs 0)⟩
            have hcomp' : ∀ idx ∈ A, ∀ x, decodeBits k (fun i => x (addrIn i)) = idx →
                C'.eval x 0 = xor b (x (dataIn idx)) := by
              intro idx hidx x ha
              change Q.trace x (ρ (C.outputs 0)) = _
              rw [hρ_ev x (C.outputs 0) hout_ne]
              exact hcomp idx hidx x ha
            have hrec := ih_s kQ (by omega) b C' rfl hcomp'
            change 2 * m - 2 ≤ kQ at hrec
            omega

/-- Address bits of `SA_k` / `ISA_k` (`0 .. k - 1`). -/
def saAddr {k : ℕ} (x : Fin (k + 2 ^ k) → Bool) : Fin k → Bool :=
  fun i => x ⟨i.val, Nat.lt_add_right (2 ^ k) i.isLt⟩

/-- Data wire index `k + idx` in `Fin (k + 2 ^ k)`. -/
def saDataIn (k : ℕ) (idx : Fin (2 ^ k)) : Fin (k + 2 ^ k) :=
  ⟨k + idx.val, Nat.add_lt_add_left idx.isLt k⟩

/-- **Paul's (1977) Storage Access Function `SA_k`:**
Reads `k`-bit address `a` and `2^k`-bit memory array `x`, outputting `x[a]`. -/
def storageAccess (k : ℕ) (x : Fin (k + 2 ^ k) → Bool) : Bool :=
  x (saDataIn k (decodeBits k (saAddr x)))

/-- **Paul's (1977) Storage Access Full-`B_2` Lower Bound (`2 * 2^k - 2 ≤ C.size`):**
For EVERY `k ≥ 1`, EVERY polarity `b : Bool`, and EVERY full-16-gate `B2Circuit (k + 2^k) 1`
computing `xor b (storageAccess k x)`: **`2 * 2 ^ k - 2 ≤ C.size`**! -/
theorem paul_storageAccess_b2_size_ge {k : ℕ} (hk : 1 ≤ k) (b : Bool)
    (C : B2Circuit (k + 2 ^ k) 1)
    (hcomp : ∀ x, C.eval x 0 = xor b (storageAccess k x)) :
    2 * 2 ^ k - 2 ≤ C.size := by
  let addrIn : Fin k → Fin (k + 2 ^ k) := fun i => ⟨i.val, Nat.lt_add_right (2 ^ k) i.isLt⟩
  have haddr_inj : Function.Injective addrIn := by
    intro i₁ i₂ h; exact Fin.ext (by simpa [addrIn] using congrArg Fin.val h)
  have hdata_inj : Function.Injective (saDataIn k) := by
    intro i₁ i₂ h; exact Fin.ext (by have := congrArg Fin.val h; simp [saDataIn] at this; omega)
  have h2k : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by simp
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
  have hcard : (Finset.univ : Finset (Fin (2 ^ k))).card = 2 ^ k := by simp
  exact paul_general_access_b2_size_ge addrIn haddr_inj (saDataIn k) hdata_inj
    (2 ^ k) h2k Finset.univ hcard (fun i idx _ h => by
      have := congrArg Fin.val h; simp [addrIn, saDataIn] at this; omega)
    C.size b C rfl (fun idx _ x ha => by
      rw [hcomp x]; unfold storageAccess
      have haddr_eq : saAddr x = fun i => x (addrIn i) := rfl
      rw [haddr_eq, ha])

/-- **Paul's (1977) Indirect Storage Access Function `ISA_k`:**
Reads a `k`-bit block pointer `p` and a `2^k`-bit array `x`, computes the indirect `k`-bit address
`a(j) := x[(p + j) mod 2^k]` from `x`, and outputs `x[a]`. -/
def indirectStorageAccess (k : ℕ) (x : Fin (k + 2 ^ k) → Bool) : Bool :=
  let base := decodeBitsNat k (saAddr x)
  let indAddr : Fin k → Bool := fun j =>
    x (saDataIn k ⟨(base + j.val) % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩)
  x (saDataIn k (decodeBits k indAddr))

/-- **Paul's (1977) Indirect Storage Access Full-`B_2` Lower Bound (`2 * (2^k - k) - 2 ≤ C.size`):**
For EVERY `k : ℕ` with `k + 2 ≤ 2 ^ k` (every `k ≥ 3`), EVERY polarity `b : Bool`, and EVERY
full-16-gate `B2Circuit (k + 2^k) 1` computing `xor b (indirectStorageAccess k x)`:
**`2 * (2 ^ k - k) - 2 ≤ C.size`**! -/
theorem paul_isa_b2_size_ge {k : ℕ} (hk : k + 2 ≤ 2 ^ k) (b : Bool)
    (C : B2Circuit (k + 2 ^ k) 1)
    (hcomp : ∀ x, C.eval x 0 = xor b (indirectStorageAccess k x)) :
    2 * (2 ^ k - k) - 2 ≤ C.size := by
  let inMap : Fin (k + 2 ^ k) → B2SymWire (2 ^ k) 0 := fun u =>
    if h : u.val < k then .const false
    else .wire false (.input ⟨u.val - k, by omega⟩)
  let S := b2SimplifyProgram inMap C.program
  have hsz_S : S.size ≤ C.size := by
    have h := b2SimplifyProgramOv_size_add_eliminated inMap (fun _ => none) C.program
    change S.size + _ = C.size at h; omega
  have hsound : ∀ y : Fin (2 ^ k) → Bool,
      (S.env (C.outputs 0)).eval S.program y =
        xor b (y (decodeBits k (fun j : Fin k => y ⟨j.val, lt_of_lt_of_le j.isLt (by omega)⟩))) := by
    intro y
    have hs := b2SimplifyProgramOv_sound inMap (fun _ => none) C.program y
      (fun _ _ h => by cases h) (C.outputs 0)
    change (S.env (C.outputs 0)).eval S.program y = C.eval (fun u => (inMap u).eval .empty y) 0 at hs
    rw [hs, hcomp]
    set x' : Fin (k + 2 ^ k) → Bool := fun u => (inMap u).eval .empty y
    have hp0 : decodeBitsNat k (saAddr x') = 0 := by
      have hall : saAddr x' = fun _ => false := by
        funext i; simp [saAddr, x', inMap, i.isLt, B2SymWire.eval]
      rw [hall]
      have hzero : ∀ t : ℕ, decodeBitsNat t (fun _ => false) = 0 := by
        intro t; induction t with
        | zero => rfl
        | succ t ih => simp [decodeBitsNat, ih]
      exact hzero k
    have hdata : ∀ idx : Fin (2 ^ k), x' (saDataIn k idx) = y idx := by
      intro idx
      have hnot : ¬ (k + idx.val < k) := by omega
      simp [x', inMap, saDataIn, hnot, B2SymWire.eval]
    unfold indirectStorageAccess
    simp only [hp0, zero_add]
    have hind : (fun j : Fin k =>
        x' (saDataIn k ⟨j.val % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩)) =
        fun j : Fin k => y ⟨j.val, lt_of_lt_of_le j.isLt (by omega)⟩ := by
      funext j
      rw [hdata]
      congr 1
      apply Fin.ext
      exact Nat.mod_eq_of_lt (lt_of_lt_of_le j.isLt (by omega))
    rw [hind, hdata]
  let A : Finset (Fin (2 ^ k)) := Finset.univ.filter fun idx => k ≤ idx.val
  have hAcard : A.card = 2 ^ k - k := by
    let B : Finset (Fin (2 ^ k)) := Finset.univ.filter fun idx => idx.val < k
    have hdisjAB : Disjoint A B := by
      rw [Finset.disjoint_left]; intro idx hA hB
      have := (Finset.mem_filter.mp hA).2
      have := (Finset.mem_filter.mp hB).2; omega
    have hunion : A ∪ B = Finset.univ := by
      ext idx; simp only [Finset.mem_union, A, B, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      omega
    have hBcard : B.card = k := by
      let φ : Fin k → Fin (2 ^ k) := fun j => ⟨j.val, lt_of_lt_of_le j.isLt (by omega)⟩
      have hφ_inj : Function.Injective φ := fun a b h => Fin.ext (by simpa [φ] using congrArg Fin.val h)
      have hφ_img : Finset.univ.image φ = B := by
        ext idx
        simp only [Finset.mem_image, Finset.mem_univ, true_and, B, Finset.mem_filter]
        constructor
        · rintro ⟨j, rfl⟩; exact j.isLt
        · intro hlt; exact ⟨⟨idx.val, hlt⟩, rfl⟩
      rw [← hφ_img, Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_fin]
    have htot := Finset.card_union_of_disjoint hdisjAB
    rw [hunion, Finset.card_univ, Fintype.card_fin, hBcard] at htot
    omega
  let addrIn : Fin k → Fin (2 ^ k) := fun j => ⟨j.val, lt_of_lt_of_le j.isLt (by omega)⟩
  have haddr_inj : Function.Injective addrIn := fun a b h => Fin.ext (by simpa [addrIn] using congrArg Fin.val h)
  cases hout : S.env (C.outputs 0) with
  | const c =>
      exfalso
      let idx₀ : Fin (2 ^ k) := ⟨k, by omega⟩
      have h0 : (S.env (C.outputs 0)).eval S.program
          (fun u => if h : u.val < k then encodeBitsNat k k ⟨u.val, h⟩ else false) = xor b false := by
        rw [hsound]
        have ha : decodeBits k (fun j : Fin k => if h : j.val < k then encodeBitsNat k k ⟨j.val, h⟩ else false) = idx₀ := by
          have heq : (fun j : Fin k => if h : j.val < k then encodeBitsNat k k ⟨j.val, h⟩ else false) =
              encodeBitsNat k k := by funext j; simp [j.isLt]
          rw [heq]; exact decodeBits_encodeBitsNat k idx₀
        rw [ha]; simp [idx₀]
      have h1 : (S.env (C.outputs 0)).eval S.program
          (fun u => if h : u.val < k then encodeBitsNat k k ⟨u.val, h⟩ else true) = xor b true := by
        rw [hsound]
        have ha : decodeBits k (fun j : Fin k => if h : j.val < k then encodeBitsNat k k ⟨j.val, h⟩ else true) = idx₀ := by
          have heq : (fun j : Fin k => if h : j.val < k then encodeBitsNat k k ⟨j.val, h⟩ else true) =
              encodeBitsNat k k := by funext j; simp [j.isLt]
          rw [heq]; exact decodeBits_encodeBitsNat k idx₀
        rw [ha]; simp [idx₀]
      rw [hout] at h0 h1
      have heq := bool_xor_inj (h0.symm.trans h1)
      cases heq
  | wire neg w_out =>
      let C' : B2Circuit (2 ^ k) 1 := ⟨S.size, S.program, fun _ => w_out⟩
      have hcomp' : ∀ idx ∈ A, ∀ y : Fin (2 ^ k) → Bool,
          decodeBits k (fun j => y (addrIn j)) = idx →
          C'.eval y 0 = xor (xor b neg) (y idx) := by
        intro idx _ y ha
        have hs := hsound y; rw [hout] at hs
        simp only [B2SymWire.eval] at hs
        change S.program.trace y w_out = _
        have ha' : decodeBits k (fun j : Fin k => y ⟨j.val, lt_of_lt_of_le j.isLt (by omega)⟩) = idx := ha
        rw [ha'] at hs
        have h2 := (bool_xor_eq_iff neg (S.program.trace y w_out) _).mp hs
        rw [h2]; cases b <;> cases neg <;> cases y idx <;> rfl
      have hlb := paul_general_access_b2_size_ge addrIn haddr_inj id Function.injective_id
        (2 ^ k - k) (by omega) A hAcard
        (fun i idx hidx h => by
          have hk_le : k ≤ idx.val := (Finset.mem_filter.mp hidx).2
          have := congrArg Fin.val h; simp [addrIn] at this; omega)
        C'.size (xor b neg) C' rfl hcomp'
      exact le_trans hlb hsz_S

/-- Encode a `k`-bit address `a` together with `2^k` compressed 257-bit `secp256k1` public keys
into `k + 2^k * 257` input bits. -/
noncomputable def encodeAddressedSecpKeys (k : ℕ) (a : Fin k → Bool)
    (Ps : Fin (2 ^ k) → Secp256k1.Subgroup) : Fin (k + 2 ^ k * 257) → Bool :=
  fun u =>
    if h : u.val < k then a ⟨u.val, h⟩
    else encodeCompressedSecpTuple Ps ⟨u.val - k, by omega⟩

/-- Symbolic pullback mapping `(k + 2^k * 257)` addressed-key inputs to `(k + 2^k)` `SA_k` inputs
by substituting `Ps idx := bitToSecp (x idx)`. -/
noncomputable def b2AddressedSecpSub (k : ℕ) : Fin (k + 2 ^ k * 257) → B2SymWire (k + 2 ^ k) 0 :=
  fun u =>
    if h : u.val < k then
      .wire false (.input ⟨u.val, by omega⟩)
    else
      let off := u.val - k
      if encodeCompressedSecp 1 ⟨off % 257, Nat.mod_lt _ (by decide)⟩ then
        .wire false (.input ⟨k + off / 257, by
          have hlt : off < 2 ^ k * 257 := by omega
          have hdiv : off / 257 < 2 ^ k := Nat.div_lt_of_lt_mul (by omega)
          omega⟩)
      else
        .const false

theorem b2AddressedSecpSub_eval (k : ℕ) (x : Fin (k + 2 ^ k) → Bool) :
    (fun u => (b2AddressedSecpSub k u).eval .empty x) =
      encodeAddressedSecpKeys k (saAddr x) (fun idx => bitToSecp (x (saDataIn k idx))) := by
  funext u
  unfold b2AddressedSecpSub encodeAddressedSecpKeys
  by_cases hu : u.val < k
  · simp [hu, saAddr, B2SymWire.eval]
  · simp only [hu, ↓reduceDIte]
    let off : Fin (2 ^ k * 257) := ⟨u.val - k, by omega⟩
    have h1 := congrFun (b2CompressedBitSub_eval (m := 2 ^ k) (fun idx => x (saDataIn k idx))) off
    dsimp only [b2CompressedBitSub] at h1
    rw [← h1]
    split_ifs <;> simp [B2SymWire.eval, saDataIn, off]

/-- **Unconditional Full-`B_2` Floor on `secp256k1`-Addressed Key Lookup (`2 * 2^k - 2 ≤ C.size`):**
Every full-16-gate `B2Circuit (k + 2^k * 257) 1` (with unit-cost `XOR`/`XNOR`) reading a `k`-bit
address `a` and `2^k` compressed 257-bit `secp256k1` public keys `(P_0, ..., P_{2^k - 1})` and
deciding the LSB of `dlog_G (P_a)` (`secpDlog (Ps (decodeBits k a)) % 2 = 1`) requires at least
**`2 * 2 ^ k - 2`** gates! -/
theorem secp256k1_addressed_key_lookup_b2_size_ge {k : ℕ} (hk : 1 ≤ k)
    (C : B2Circuit (k + 2 ^ k * 257) 1)
    (hcomp : ∀ (a : Fin k → Bool) (Ps : Fin (2 ^ k) → Secp256k1.Subgroup),
      C.eval (encodeAddressedSecpKeys k a Ps) 0 =
        decide (secpDlog (Ps (decodeBits k a)) % 2 = 1)) :
    2 * 2 ^ k - 2 ≤ C.size := by
  let S := b2SimplifyProgram (b2AddressedSecpSub k) C.program
  have hsz_S : S.size ≤ C.size := by
    have h := b2SimplifyProgramOv_size_add_eliminated (b2AddressedSecpSub k) (fun _ => none) C.program
    change S.size + _ = C.size at h; omega
  have hbit_dlog : ∀ b : Bool, decide (secpDlog (bitToSecp b) % 2 = 1) = b := by
    intro b; cases b
    · simp [bitToSecp, secpDlog_zero]
    · simp [bitToSecp, secpDlog_gen]
  have hsound : ∀ x : Fin (k + 2 ^ k) → Bool,
      (S.env (C.outputs 0)).eval S.program x = storageAccess k x := by
    intro x
    have hs := b2SimplifyProgramOv_sound (b2AddressedSecpSub k) (fun _ => none) C.program x
      (fun _ _ h => by cases h) (C.outputs 0)
    change (S.env (C.outputs 0)).eval S.program x =
      C.eval (fun u => (b2AddressedSecpSub k u).eval .empty x) 0 at hs
    rw [b2AddressedSecpSub_eval, hcomp, hbit_dlog] at hs
    exact hs
  cases hout : S.env (C.outputs 0) with
  | const c =>
      exfalso
      have h0 := hsound (fun _ => false); rw [hout] at h0
      have h1 := hsound (fun _ => true); rw [hout] at h1
      simp only [B2SymWire.eval, storageAccess] at h0 h1
      have heq := h0.symm.trans h1
      cases heq
  | wire neg w_out =>
      let C' : B2Circuit (k + 2 ^ k) 1 := ⟨S.size, S.program, fun _ => w_out⟩
      have hcomp' : ∀ x, C'.eval x 0 = xor neg (storageAccess k x) := by
        intro x
        have hs := hsound x; rw [hout] at hs
        simp only [B2SymWire.eval] at hs
        exact (bool_xor_eq_iff neg (S.program.trace x w_out) _).mp hs
      exact le_trans (paul_storageAccess_b2_size_ge hk neg C' hcomp') hsz_S

/-! ## Part 4: Concrete Unconditional Full-`B_2` Floors on Bitcoin `secp256k1` -/

/-! ### 4A. Exact `secp256k1` ECDLP Solver `SolvesSecpExactB2` (`B2Circuit 513 256`) -/

/-- A full-16-gate `B2Circuit 513 256` solves `secp256k1` ECDLP at scalar `x : ZMod n`. -/
def solvesSecpAtB2 (C : B2Circuit 513 256) (x : ZMod Secp256k1.n) : Prop :=
  (decodeNat (C.eval (encodeSecpPoint (x • Secp256k1.gen))) : ZMod Secp256k1.n) = x

/-- A full-16-gate `B2Circuit 513 256` (with unit-cost `XOR`/`XNOR`) solves `secp256k1` ECDLP
exactly on every scalar `x : ZMod n`. -/
def SolvesSecpExactB2 (C : B2Circuit 513 256) : Prop :=
  ∀ x : ZMod Secp256k1.n, solvesSecpAtB2 C x

theorem SolvesSecpExactB2.toBoolCircuit {C : B2Circuit 513 256} (hC : SolvesSecpExactB2 C) :
    SolvesSecpExact (b2Circuit_to_boolCircuit C) := by
  intro x
  unfold solvesSecpAt
  rw [b2Circuit_to_boolCircuit_eval]
  exact hC x

theorem b2_encodeSecpPoint_bit0_true_of_ne_zero {x : ZMod Secp256k1.n} (hx : x ≠ 0) :
    encodeSecpPoint (x • Secp256k1.gen) ⟨0, by decide⟩ = true := by
  have hne : x • Secp256k1.gen ≠ 0 := by
    intro h0
    have h0' : x • Secp256k1.gen = (0 : ZMod Secp256k1.n) • Secp256k1.gen := by simpa using h0
    exact hx (Secp256k1.smul_gen_bijective.1 h0')
  have hval_ne : (x • Secp256k1.gen).1 ≠ 0 := fun h0 => hne (Subtype.ext h0)
  unfold encodeSecpPoint encodeAffinePoint
  cases hpt : (x • Secp256k1.gen).1 with
  | zero => exact absurd hpt hval_ne
  | some ax ay hns => rfl

theorem b2_encodeSecpPoint_ne_zero_of_bit_true {x : ZMod Secp256k1.n} {a : Fin 513}
    (ht : encodeSecpPoint (x • Secp256k1.gen) a = true) : x ≠ 0 := by
  intro hx0
  subst hx0
  have h0 : encodeSecpPoint ((0 : ZMod Secp256k1.n) • Secp256k1.gen) a = false := by
    simp [encodeSecpPoint, encodeAffinePoint]
  rw [h0] at ht
  cases ht

/-- **Coordinate Input-Support Floor in Full `B_2` (`256 ≤ (C.inputSupport.erase 0).card`):**
Every exact `secp256k1` `B2Circuit 513 256` must read at least **`256`** distinct X/Y coordinate
input bits (even with unit-cost `XOR`/`XNOR`). -/
theorem secp256k1_exact_b2_coordSupport_ge_256 (C : B2Circuit 513 256) (hC : SolvesSecpExactB2 C) :
    256 ≤ (C.inputSupport.erase ⟨0, by decide⟩).card := by
  classical
  let coordSup : Finset (Fin 513) := C.inputSupport.erase ⟨0, by decide⟩
  let nz : Finset (ZMod Secp256k1.n) := Finset.univ.erase 0
  let f : {x : ZMod Secp256k1.n // x ∈ nz} → (coordSup → Bool) :=
    fun x i => encodeSecpPoint (x.1 • Secp256k1.gen) i.1
  have hfinj : Function.Injective f := by
    intro x y hxy
    have hxne : x.1 ≠ 0 := (Finset.mem_erase.mp x.2).1
    have hyne : y.1 ≠ 0 := (Finset.mem_erase.mp y.2).1
    have hagree : ∀ i ∈ C.inputSupport,
        encodeSecpPoint (x.1 • Secp256k1.gen) i = encodeSecpPoint (y.1 • Secp256k1.gen) i := by
      intro i hi
      by_cases hi0 : i = ⟨0, by decide⟩
      · subst hi0
        rw [b2_encodeSecpPoint_bit0_true_of_ne_zero hxne,
            b2_encodeSecpPoint_bit0_true_of_ne_zero hyne]
      · exact congrFun hxy ⟨i, Finset.mem_erase.mpr ⟨hi0, hi⟩⟩
    have heval : C.eval (encodeSecpPoint (x.1 • Secp256k1.gen)) =
        C.eval (encodeSecpPoint (y.1 • Secp256k1.gen)) := C.dependsOn_eval hagree
    have hx := hC x.1
    have hy := hC y.1
    unfold solvesSecpAtB2 at hx hy
    apply Subtype.ext
    rw [← hx, ← hy, heval]
  have hcard_le : nz.card ≤ 2 ^ coordSup.card := by
    have h1 := Fintype.card_le_of_injective f hfinj
    rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] at h1
    exact h1
  have hnz_card : nz.card = Secp256k1.n - 1 := by
    simp [nz, Finset.card_erase_of_mem, ZMod.card]
  have hgt : 2 ^ 255 < Secp256k1.n - 1 := by decide
  change 256 ≤ coordSup.card
  by_contra hlt
  have hle255 : coordSup.card ≤ 255 := by omega
  have hpow : 2 ^ coordSup.card ≤ 2 ^ 255 := Nat.pow_le_pow_right (by omega) hle255
  omega

/-- **Total Input-Support Floor in Full `B_2` (`256 ≤ C.inputSupport.card`):** -/
theorem secp256k1_exact_b2_inputSupport_ge_256 (C : B2Circuit 513 256) (hC : SolvesSecpExactB2 C) :
    256 ≤ C.inputSupport.card :=
  le_trans (secp256k1_exact_b2_coordSupport_ge_256 C hC) (Finset.card_le_card (Finset.erase_subset _ _))

/-- No output wire of an exact `secp256k1` `B2Circuit` can be a primary input wire. -/
theorem secp256k1_exact_b2_output_ne_input (C : B2Circuit 513 256) (hC : SolvesSecpExactB2 C)
    (j : Fin 256) (k : Fin 513) : C.outputs j ≠ .input k := by
  intro hout
  by_cases hk0 : k.val = 0
  · have hkeq : k = ⟨0, by decide⟩ := Fin.ext hk0
    subst hkeq
    obtain ⟨x, hx_out, hx_in⟩ := CircuitFloor2.exact_output_coord_all_four_patterns
      hC.toBoolCircuit j ⟨1, by decide⟩ (by decide) false true
    rw [b2Circuit_to_boolCircuit_eval] at hx_out
    have hxne := b2_encodeSecpPoint_ne_zero_of_bit_true hx_in
    have hbit0 := b2_encodeSecpPoint_bit0_true_of_ne_zero hxne
    simp only [B2Circuit.eval, hout, B2Program.trace_input, hbit0] at hx_out
    cases hx_out
  · obtain ⟨x, hx_out, hx_in⟩ := CircuitFloor2.exact_output_coord_all_four_patterns
      hC.toBoolCircuit j k (by omega) true false
    rw [b2Circuit_to_boolCircuit_eval] at hx_out
    simp only [B2Circuit.eval, hout, B2Program.trace_input, hx_in] at hx_out
    cases hx_out

/-- All `256` output wires of an exact `secp256k1` `B2Circuit` are pairwise distinct. -/
theorem secp256k1_exact_b2_outputs_injective (C : B2Circuit 513 256) (hC : SolvesSecpExactB2 C) :
    Function.Injective C.outputs := by
  intro j₁ j₂ h
  apply CircuitEdge.exact_outputs_injective hC.toBoolCircuit
  change (b2ProgramToBoolAcc C.program).env (C.outputs j₁) =
    (b2ProgramToBoolAcc C.program).env (C.outputs j₂)
  rw [h]

theorem program_lines_gate_last_wires0 {n g : ℕ} (P : Program Boolean.signature n g)
    (op : Boolean.Op) (h : Boolean.signature.Arity op = 2) (w₁ w₂ : Wire n g)
    (h0 : 0 < Boolean.signature.Arity ((P.gate (mkBoolBinLine op h w₁ w₂)).lines (Fin.last g)).op) :
    ((P.gate (mkBoolBinLine op h w₁ w₂)).lines (Fin.last g)).wires ⟨0, h0⟩ = w₁.castSucc := by
  have heq : (P.gate (mkBoolBinLine op h w₁ w₂)).lines (Fin.last g) =
      (mkBoolBinLine op h w₁ w₂).mapWires Wire.castSucc := by
    simp [Program.lines]; rfl
  have h1 : ∀ (l : Line Boolean.signature n (g + 1)) (hl : l = (mkBoolBinLine op h w₁ w₂).mapWires Wire.castSucc)
      (h0' : 0 < Boolean.signature.Arity l.op), l.wires ⟨0, h0'⟩ = w₁.castSucc := by
    rintro _ rfl h0'
    simp [mkBoolBinLine, Line.mapWires]
  exact h1 _ heq h0

theorem boolLine_depth_le_one_inputs {n g : ℕ} (P : Program Boolean.signature n g)
    (line : Line Boolean.signature n g)
    (hin : ∀ idx : Fin (Boolean.signature.Arity line.op), ∃ a : Fin n, line.wires idx = .input a) :
    (P.gate line).wireDepths (.gate (Fin.last g)) ≤ 1 := by
  rw [Program.wireDepths_gateWire, Program.depths_gate_last]
  refine (Line.depth_le_add_one_iff line P.wireDepths (d := 0)).mpr fun idx => ?_
  obtain ⟨a, ha⟩ := hin idx
  rw [ha]; simp [Program.wireDepths]

/-- Exact witness extraction from `ConcreteCircuitPush.secp256k1_exact_output_child_depth_ge_two_or_const`:
for EVERY exact `B2Circuit 513 256`, EVERY output bit `j : Fin 256`, and EVERY pair of coordinate
inputs `a, b : Fin 513` (`1 ≤ a, b`), there exists `x : ZMod n` with `out j = true`, `inp a = false`,
and `inp b = false` (refuting `XOR` and every `B2Op` with `op false false = false`)! -/
theorem secp256k1_exact_b2_exists_true_pair_false (C : B2Circuit 513 256) (hC : SolvesSecpExactB2 C)
    (j : Fin 256) (a b : Fin 513) (ha : 1 ≤ a.val) (hb : 1 ≤ b.val) :
    ∃ x : ZMod Secp256k1.n,
      C.eval (encodeSecpPoint (x • Secp256k1.gen)) j = true ∧
      encodeSecpPoint (x • Secp256k1.gen) a = false ∧
      encodeSecpPoint (x • Secp256k1.gen) b = false := by
  by_contra hno
  push Not at hno
  let C0 : BoolCircuit 513 256 := b2Circuit_to_boolCircuit C
  have hC0 : SolvesSecpExact C0 := hC.toBoolCircuit
  let st1 := boolStepOr C0.program (.input a) (.input b)
  let st2 := boolStepAnd st1.prog st1.out (st1.ren (C0.outputs j))
  let D : BoolCircuit 513 256 :=
    { program := st2.prog
      outputs := fun k => if k = j then st2.out else st2.ren (st1.ren (C0.outputs k)) }
  have hD : SolvesSecpExact D := by
    intro x
    have heval : evalBool D (encodeSecpPoint (x • Secp256k1.gen)) =
        evalBool C0 (encodeSecpPoint (x • Secp256k1.gen)) := by
      funext k
      unfold evalBool Circuit.eval
      simp only [Function.comp_apply, D]
      by_cases hkj : k = j
      · subst hkj
        simp only [↓reduceIte, st2.out_eval, st1.out_eval, st1.ren_eval]
        have hstep :
            ((C0.program.trace Boolean.interpretation (encodeSecpPoint (x • Secp256k1.gen)) (.input a) ||
              C0.program.trace Boolean.interpretation (encodeSecpPoint (x • Secp256k1.gen)) (.input b)) &&
             C0.program.trace Boolean.interpretation (encodeSecpPoint (x • Secp256k1.gen)) (C0.outputs k)) =
            C0.program.trace Boolean.interpretation (encodeSecpPoint (x • Secp256k1.gen)) (C0.outputs k) := by
          cases hc : C0.program.trace Boolean.interpretation (encodeSecpPoint (x • Secp256k1.gen)) (C0.outputs k)
          · simp
          · have hcC : C.eval (encodeSecpPoint (x • Secp256k1.gen)) k = true := by
              have h1 := congrFun (b2Circuit_to_boolCircuit_eval C (encodeSecpPoint (x • Secp256k1.gen))) k
              exact h1.symm.trans hc
            have hnotff := hno x hcC
            simp only [Program.trace, Wire.elim_input]
            cases ha_v : encodeSecpPoint (x • Secp256k1.gen) a <;>
              cases hb_v : encodeSecpPoint (x • Secp256k1.gen) b
            · exact absurd hb_v (hnotff ha_v)
            · rfl
            · rfl
            · rfl
        exact hstep
      · simp only [hkj, ↓reduceIte, st2.ren_eval, st1.ren_eval]
    unfold solvesSecpAt
    rw [heval]
    exact hC0 x
  have hD_out_j : D.outputs j = .gate (Fin.last (C0.size + 1)) := by
    simp [D, st2, boolStepAnd, st1, boolStepOr]
  have hline_op : (D.program.lines (Fin.last (C0.size + 1))).op = .and := by
    simp [D, st2, boolStepAnd, st1, boolStepOr, mkBoolBinLine, Line.mapWires]
  have hidx0 : 0 < Boolean.signature.Arity (D.program.lines (Fin.last (C0.size + 1))).op := by
    rw [hline_op]; decide
  have hcls := ConcreteCircuitPush.secp256k1_exact_output_child_depth_ge_two_or_const D hD j
    (Fin.last (C0.size + 1)) hD_out_j ⟨0, hidx0⟩
  have hwire0 : (D.program.lines (Fin.last (C0.size + 1))).wires ⟨0, hidx0⟩ =
      (.gate (Fin.last C0.size) : Wire 513 (C0.size + 1)).castSucc :=
    program_lines_gate_last_wires0 st1.prog .and rfl (.gate (Fin.last C0.size)) (st1.ren (C0.outputs j)) hidx0
  have hd1 : D.program.wireDepths ((D.program.lines (Fin.last (C0.size + 1))).wires ⟨0, hidx0⟩) ≤ 1 := by
    rw [hwire0]
    change (st1.prog.gate _).wireDepths (.castSucc (.gate (Fin.last C0.size))) ≤ 1
    rw [Program.wireDepths_gate_castSucc]
    exact boolLine_depth_le_one_inputs C0.program (mkBoolBinLine .or rfl (.input a) (.input b))
      fun idx => by
        dsimp only [mkBoolBinLine]
        split_ifs
        · exact ⟨a, rfl⟩
        · exact ⟨b, rfl⟩
  rcases hcls with hge2 | ⟨_, hallT⟩ | ⟨hor, _⟩
  · omega
  · let inp : Fin 513 → Bool := fun k => decide (k = ⟨0, by decide⟩)
    have h0 := hallT inp (by simp [inp])
    rw [hwire0] at h0
    change (st1.prog.gate _).trace Boolean.interpretation inp (.castSucc st1.out) = true at h0
    rw [Program.trace_gate_castSucc, st1.out_eval] at h0
    simp [Program.trace, inp] at h0
    rcases h0 with rfl | rfl <;> simp at ha hb
  · rw [hline_op] at hor; cases hor

/-- Dual witness extraction from `ConcreteCircuitPush.secp256k1_exact_output_child_depth_ge_two_or_const`:
there exists `x : ZMod n` with `out j = false`, `inp a = true`, and `inp b = true`
(refuting `XNOR` and every `B2Op` with `op true true = true`)! -/
theorem secp256k1_exact_b2_exists_false_pair_true (C : B2Circuit 513 256) (hC : SolvesSecpExactB2 C)
    (j : Fin 256) (a b : Fin 513) (_ha : 1 ≤ a.val) (_hb : 1 ≤ b.val) :
    ∃ x : ZMod Secp256k1.n,
      C.eval (encodeSecpPoint (x • Secp256k1.gen)) j = false ∧
      encodeSecpPoint (x • Secp256k1.gen) a = true ∧
      encodeSecpPoint (x • Secp256k1.gen) b = true := by
  by_contra hno
  push Not at hno
  let C0 : BoolCircuit 513 256 := b2Circuit_to_boolCircuit C
  have hC0 : SolvesSecpExact C0 := hC.toBoolCircuit
  let st1 := boolStepAnd C0.program (.input a) (.input b)
  let st2 := boolStepOr st1.prog st1.out (st1.ren (C0.outputs j))
  let D : BoolCircuit 513 256 :=
    { program := st2.prog
      outputs := fun k => if k = j then st2.out else st2.ren (st1.ren (C0.outputs k)) }
  have hD : SolvesSecpExact D := by
    intro x
    have heval : evalBool D (encodeSecpPoint (x • Secp256k1.gen)) =
        evalBool C0 (encodeSecpPoint (x • Secp256k1.gen)) := by
      funext k
      unfold evalBool Circuit.eval
      simp only [Function.comp_apply, D]
      by_cases hkj : k = j
      · subst hkj
        simp only [↓reduceIte, st2.out_eval, st1.out_eval, st1.ren_eval]
        have hstep :
            ((C0.program.trace Boolean.interpretation (encodeSecpPoint (x • Secp256k1.gen)) (.input a) &&
              C0.program.trace Boolean.interpretation (encodeSecpPoint (x • Secp256k1.gen)) (.input b)) ||
             C0.program.trace Boolean.interpretation (encodeSecpPoint (x • Secp256k1.gen)) (C0.outputs k)) =
            C0.program.trace Boolean.interpretation (encodeSecpPoint (x • Secp256k1.gen)) (C0.outputs k) := by
          cases hc : C0.program.trace Boolean.interpretation (encodeSecpPoint (x • Secp256k1.gen)) (C0.outputs k)
          · have hcC : C.eval (encodeSecpPoint (x • Secp256k1.gen)) k = false := by
              have h1 := congrFun (b2Circuit_to_boolCircuit_eval C (encodeSecpPoint (x • Secp256k1.gen))) k
              exact h1.symm.trans hc
            have hnottt := hno x hcC
            simp only [Program.trace, Wire.elim_input]
            cases ha_v : encodeSecpPoint (x • Secp256k1.gen) a <;>
              cases hb_v : encodeSecpPoint (x • Secp256k1.gen) b
            · rfl
            · rfl
            · rfl
            · exact absurd hb_v (hnottt ha_v)
          · simp
        exact hstep
      · simp only [hkj, ↓reduceIte, st2.ren_eval, st1.ren_eval]
    unfold solvesSecpAt
    rw [heval]
    exact hC0 x
  have hD_out_j : D.outputs j = .gate (Fin.last (C0.size + 1)) := by
    simp [D, st2, boolStepOr, st1, boolStepAnd]
  have hline_op : (D.program.lines (Fin.last (C0.size + 1))).op = .or := by
    simp [D, st2, boolStepOr, st1, boolStepAnd, mkBoolBinLine, Line.mapWires]
  have hidx0 : 0 < Boolean.signature.Arity (D.program.lines (Fin.last (C0.size + 1))).op := by
    rw [hline_op]; decide
  have hcls := ConcreteCircuitPush.secp256k1_exact_output_child_depth_ge_two_or_const D hD j
    (Fin.last (C0.size + 1)) hD_out_j ⟨0, hidx0⟩
  have hwire0 : (D.program.lines (Fin.last (C0.size + 1))).wires ⟨0, hidx0⟩ =
      (.gate (Fin.last C0.size) : Wire 513 (C0.size + 1)).castSucc :=
    program_lines_gate_last_wires0 st1.prog .or rfl (.gate (Fin.last C0.size)) (st1.ren (C0.outputs j)) hidx0
  have hd1 : D.program.wireDepths ((D.program.lines (Fin.last (C0.size + 1))).wires ⟨0, hidx0⟩) ≤ 1 := by
    rw [hwire0]
    change (st1.prog.gate _).wireDepths (.castSucc (.gate (Fin.last C0.size))) ≤ 1
    rw [Program.wireDepths_gate_castSucc]
    exact boolLine_depth_le_one_inputs C0.program (mkBoolBinLine .and rfl (.input a) (.input b))
      fun idx => by
        dsimp only [mkBoolBinLine]
        split_ifs
        · exact ⟨a, rfl⟩
        · exact ⟨b, rfl⟩
  rcases hcls with hge2 | ⟨hand, _⟩ | ⟨_, hallF⟩
  · omega
  · rw [hline_op] at hand; cases hand
  · have h0 := hallF (fun _ => true) rfl
    rw [hwire0] at h0
    change (st1.prog.gate _).trace Boolean.interpretation (fun _ => true) (.castSucc st1.out) = false at h0
    rw [Program.trace_gate_castSucc, st1.out_eval] at h0
    simp [Program.trace] at h0

/-- **Per-Output Full-`B_2` Depth `≥ 2` Theorem on `secp256k1` (`∀ j : Fin 256, 2 ≤ C.outputDepths j`):**
For EVERY exact `secp256k1` full-16-gate `B2Circuit 513 256` (including unit-cost `XOR`/`XNOR`),
NO output bit `j : Fin 256` can be computed at depth `≤ 1` (not even as `XOR`/`XNOR` of two
input bits)! -/
theorem secp256k1_exact_b2_every_output_depth_ge_two (C : B2Circuit 513 256) (hC : SolvesSecpExactB2 C)
    (j : Fin 256) : 2 ≤ C.outputDepths j := by
  by_contra hlt
  have hle1 : C.outputDepths j ≤ 1 := by omega
  cases hout : C.outputs j with
  | input k => exact secp256k1_exact_b2_output_ne_input C hC j k hout
  | gate u =>
      have hd_eq : C.program.depths u =
          max (C.program.wireDepths (C.program.lines u).left)
              (C.program.wireDepths (C.program.lines u).right) + 1 := C.program.depths_eq_lines u
      have hd_u : C.program.depths u ≤ 1 := by
        simpa [B2Circuit.outputDepths, hout, B2Program.wireDepths] using hle1
      have hdl : C.program.wireDepths (C.program.lines u).left = 0 := by omega
      have hdr : C.program.wireDepths (C.program.lines u).right = 0 := by omega
      have hleft_in : ∃ a : Fin 513, (C.program.lines u).left = .input a := by
        cases hl : (C.program.lines u).left with
        | input a => exact ⟨a, rfl⟩
        | gate v =>
            rw [hl, B2Program.wireDepths] at hdl
            have := C.program.depths_pos v; omega
      have hright_in : ∃ b : Fin 513, (C.program.lines u).right = .input b := by
        cases hr : (C.program.lines u).right with
        | input b => exact ⟨b, rfl⟩
        | gate v =>
            rw [hr, B2Program.wireDepths] at hdr
            have := C.program.depths_pos v; omega
      obtain ⟨a, ha_eq⟩ := hleft_in
      obtain ⟨b, hb_eq⟩ := hright_in
      let op := (C.program.lines u).op
      have hev_j : ∀ x : ZMod Secp256k1.n,
          C.eval (encodeSecpPoint (x • Secp256k1.gen)) j =
            op (encodeSecpPoint (x • Secp256k1.gen) a) (encodeSecpPoint (x • Secp256k1.gen) b) := by
        intro x
        change C.program.trace (encodeSecpPoint (x • Secp256k1.gen)) (C.outputs j) = _
        rw [hout, B2Program.trace_gate, C.program.eval_eq_lines, ha_eq, hb_eq]; rfl
      by_cases ha0 : a.val = 0
      · have ha' : a = ⟨0, by decide⟩ := Fin.ext ha0
        subst ha'
        by_cases hb0 : b.val = 0
        · have hb' : b = ⟨0, by decide⟩ := Fin.ext hb0
          subst hb'
          obtain ⟨x1, hx1_o, hx1_i⟩ := CircuitFloor2.exact_output_coord_all_four_patterns
            hC.toBoolCircuit j ⟨1, by decide⟩ (by decide) true true
          obtain ⟨x2, hx2_o, hx2_i⟩ := CircuitFloor2.exact_output_coord_all_four_patterns
            hC.toBoolCircuit j ⟨1, by decide⟩ (by decide) false true
          rw [b2Circuit_to_boolCircuit_eval, hev_j,
            b2_encodeSecpPoint_bit0_true_of_ne_zero (b2_encodeSecpPoint_ne_zero_of_bit_true hx1_i)] at hx1_o
          rw [b2Circuit_to_boolCircuit_eval, hev_j,
            b2_encodeSecpPoint_bit0_true_of_ne_zero (b2_encodeSecpPoint_ne_zero_of_bit_true hx2_i)] at hx2_o
          have := hx1_o.symm.trans hx2_o; cases this
        · obtain ⟨x1, hx1_o, hx1_i⟩ := CircuitFloor2.exact_output_coord_all_four_patterns
            hC.toBoolCircuit j b (by omega) true true
          obtain ⟨x2, hx2_o, hx2_i⟩ := CircuitFloor2.exact_output_coord_all_four_patterns
            hC.toBoolCircuit j b (by omega) false true
          rw [b2Circuit_to_boolCircuit_eval, hev_j, hx1_i,
            b2_encodeSecpPoint_bit0_true_of_ne_zero (b2_encodeSecpPoint_ne_zero_of_bit_true hx1_i)] at hx1_o
          rw [b2Circuit_to_boolCircuit_eval, hev_j, hx2_i,
            b2_encodeSecpPoint_bit0_true_of_ne_zero (b2_encodeSecpPoint_ne_zero_of_bit_true hx2_i)] at hx2_o
          have := hx1_o.symm.trans hx2_o; cases this
      · by_cases hb0 : b.val = 0
        · have hb' : b = ⟨0, by decide⟩ := Fin.ext hb0
          subst hb'
          obtain ⟨x1, hx1_o, hx1_i⟩ := CircuitFloor2.exact_output_coord_all_four_patterns
            hC.toBoolCircuit j a (by omega) true true
          obtain ⟨x2, hx2_o, hx2_i⟩ := CircuitFloor2.exact_output_coord_all_four_patterns
            hC.toBoolCircuit j a (by omega) false true
          rw [b2Circuit_to_boolCircuit_eval, hev_j, hx1_i,
            b2_encodeSecpPoint_bit0_true_of_ne_zero (b2_encodeSecpPoint_ne_zero_of_bit_true hx1_i)] at hx1_o
          rw [b2Circuit_to_boolCircuit_eval, hev_j, hx2_i,
            b2_encodeSecpPoint_bit0_true_of_ne_zero (b2_encodeSecpPoint_ne_zero_of_bit_true hx2_i)] at hx2_o
          have := hx1_o.symm.trans hx2_o; cases this
        · -- Both `1 ≤ a.val` and `1 ≤ b.val`! Refute ALL 16 `B2Op`s!
          have ha1 : 1 ≤ a.val := by omega
          have hb1 : 1 ≤ b.val := by omega
          cases h00 : op false false
          · obtain ⟨x, hxo, hxa, hxb⟩ := secp256k1_exact_b2_exists_true_pair_false C hC j a b ha1 hb1
            rw [hev_j, hxa, hxb, h00] at hxo; cases hxo
          · cases h11 : op true true
            · -- `op false false = true` and `op true true = false`: only `{¬a, ¬b, NAND, NOR}`, ALL `BoolCircuit` depth `≤ 2 < 3`!
              let C0 : BoolCircuit 513 256 := b2Circuit_to_boolCircuit C
              have hC0 : SolvesSecpExact C0 := hC.toBoolCircuit
              have hdepth_le2 : ∃ (D : BoolCircuit 513 256), SolvesSecpExact D ∧
                  D.program.wireDepths (D.outputs j) ≤ 2 := by
                cases h01 : op false true <;> cases h10 : op true false
                · -- `NOR`: `!(a || b)` (depth 2)
                  let st := boolStepNor C0.program (.input a) (.input b)
                  let D : BoolCircuit 513 256 :=
                    { program := st.prog
                      outputs := fun k => if k = j then st.out else st.ren (C0.outputs k) }
                  refine ⟨D, ?_, ?_⟩
                  · intro x; unfold solvesSecpAt
                    have heq : evalBool D (encodeSecpPoint (x • Secp256k1.gen)) =
                        evalBool C0 (encodeSecpPoint (x • Secp256k1.gen)) := by
                      funext k; unfold evalBool Circuit.eval; simp only [Function.comp_apply, D]
                      by_cases hkj : k = j
                      · subst hkj; simp only [↓reduceIte, st.out_eval]
                        have hc0 := congrFun (b2Circuit_to_boolCircuit_eval C (encodeSecpPoint (x • Secp256k1.gen))) k
                        change C0.program.trace Boolean.interpretation (encodeSecpPoint (x • Secp256k1.gen)) (C0.outputs k) = _ at hc0
                        rw [hc0, hev_j]
                        simp only [Program.trace, Wire.elim_input]
                        cases encodeSecpPoint (x • Secp256k1.gen) a <;>
                          cases encodeSecpPoint (x • Secp256k1.gen) b <;> simp [h00, h01, h10, h11]
                      · simp only [hkj, ↓reduceIte, st.ren_eval]
                    rw [heq]; exact hC0 x
                  · simp only [D, ↓reduceIte, st, boolStepNor]
                    rw [Program.wireDepths_gateWire, Program.depths_gate_last]
                    refine (Line.depth_le_add_one_iff _ _ (d := 1)).mpr fun _ => ?_
                    exact boolLine_depth_le_one_inputs C0.program (mkBoolBinLine .or rfl (.input a) (.input b))
                      fun idx => by dsimp only [mkBoolBinLine]; split_ifs <;> [exact ⟨a, rfl⟩; exact ⟨b, rfl⟩]
                · -- `¬b` (depth 1)
                  let st := boolStepNot C0.program (.input b)
                  let D : BoolCircuit 513 256 :=
                    { program := st.prog
                      outputs := fun k => if k = j then st.out else st.ren (C0.outputs k) }
                  refine ⟨D, ?_, ?_⟩
                  · intro x; unfold solvesSecpAt
                    have heq : evalBool D (encodeSecpPoint (x • Secp256k1.gen)) =
                        evalBool C0 (encodeSecpPoint (x • Secp256k1.gen)) := by
                      funext k; unfold evalBool Circuit.eval; simp only [Function.comp_apply, D]
                      by_cases hkj : k = j
                      · subst hkj; simp only [↓reduceIte, st.out_eval]
                        have hc0 := congrFun (b2Circuit_to_boolCircuit_eval C (encodeSecpPoint (x • Secp256k1.gen))) k
                        change C0.program.trace Boolean.interpretation (encodeSecpPoint (x • Secp256k1.gen)) (C0.outputs k) = _ at hc0
                        rw [hc0, hev_j]
                        simp only [Program.trace, Wire.elim_input]
                        cases encodeSecpPoint (x • Secp256k1.gen) a <;>
                          cases encodeSecpPoint (x • Secp256k1.gen) b <;> simp [h00, h01, h10, h11]
                      · simp only [hkj, ↓reduceIte, st.ren_eval]
                    rw [heq]; exact hC0 x
                  · simp only [D, ↓reduceIte, st, boolStepNot]
                    exact le_trans (boolLine_depth_le_one_inputs C0.program ⟨.not, fun _ => .input b⟩
                      fun _ => ⟨b, rfl⟩) (by omega)
                · -- `¬a` (depth 1)
                  let st := boolStepNot C0.program (.input a)
                  let D : BoolCircuit 513 256 :=
                    { program := st.prog
                      outputs := fun k => if k = j then st.out else st.ren (C0.outputs k) }
                  refine ⟨D, ?_, ?_⟩
                  · intro x; unfold solvesSecpAt
                    have heq : evalBool D (encodeSecpPoint (x • Secp256k1.gen)) =
                        evalBool C0 (encodeSecpPoint (x • Secp256k1.gen)) := by
                      funext k; unfold evalBool Circuit.eval; simp only [Function.comp_apply, D]
                      by_cases hkj : k = j
                      · subst hkj; simp only [↓reduceIte, st.out_eval]
                        have hc0 := congrFun (b2Circuit_to_boolCircuit_eval C (encodeSecpPoint (x • Secp256k1.gen))) k
                        change C0.program.trace Boolean.interpretation (encodeSecpPoint (x • Secp256k1.gen)) (C0.outputs k) = _ at hc0
                        rw [hc0, hev_j]
                        simp only [Program.trace, Wire.elim_input]
                        cases encodeSecpPoint (x • Secp256k1.gen) a <;>
                          cases encodeSecpPoint (x • Secp256k1.gen) b <;> simp [h00, h01, h10, h11]
                      · simp only [hkj, ↓reduceIte, st.ren_eval]
                    rw [heq]; exact hC0 x
                  · simp only [D, ↓reduceIte, st, boolStepNot]
                    exact le_trans (boolLine_depth_le_one_inputs C0.program ⟨.not, fun _ => .input a⟩
                      fun _ => ⟨a, rfl⟩) (by omega)
                · -- `NAND`: `!(a && b)` (depth 2)
                  let st := boolStepNand C0.program (.input a) (.input b)
                  let D : BoolCircuit 513 256 :=
                    { program := st.prog
                      outputs := fun k => if k = j then st.out else st.ren (C0.outputs k) }
                  refine ⟨D, ?_, ?_⟩
                  · intro x; unfold solvesSecpAt
                    have heq : evalBool D (encodeSecpPoint (x • Secp256k1.gen)) =
                        evalBool C0 (encodeSecpPoint (x • Secp256k1.gen)) := by
                      funext k; unfold evalBool Circuit.eval; simp only [Function.comp_apply, D]
                      by_cases hkj : k = j
                      · subst hkj; simp only [↓reduceIte, st.out_eval]
                        have hc0 := congrFun (b2Circuit_to_boolCircuit_eval C (encodeSecpPoint (x • Secp256k1.gen))) k
                        change C0.program.trace Boolean.interpretation (encodeSecpPoint (x • Secp256k1.gen)) (C0.outputs k) = _ at hc0
                        rw [hc0, hev_j]
                        simp only [Program.trace, Wire.elim_input]
                        cases encodeSecpPoint (x • Secp256k1.gen) a <;>
                          cases encodeSecpPoint (x • Secp256k1.gen) b <;> simp [h00, h01, h10, h11]
                      · simp only [hkj, ↓reduceIte, st.ren_eval]
                    rw [heq]; exact hC0 x
                  · simp only [D, ↓reduceIte, st, boolStepNand]
                    rw [Program.wireDepths_gateWire, Program.depths_gate_last]
                    refine (Line.depth_le_add_one_iff _ _ (d := 1)).mpr fun _ => ?_
                    exact boolLine_depth_le_one_inputs C0.program (mkBoolBinLine .and rfl (.input a) (.input b))
                      fun idx => by dsimp only [mkBoolBinLine]; split_ifs <;> [exact ⟨a, rfl⟩; exact ⟨b, rfl⟩]
              obtain ⟨D, hD, hD_le2⟩ := hdepth_le2
              have hD_ge3 := ConcreteCircuitPush.secp256k1_exact_every_output_depth_ge_three D hD j
              change 3 ≤ D.program.wireDepths (D.outputs j) at hD_ge3
              omega
            · obtain ⟨x, hxo, hxa, hxb⟩ := secp256k1_exact_b2_exists_false_pair_true C hC j a b ha1 hb1
              rw [hev_j, hxa, hxb, h11] at hxo; cases hxo

/-- **Global Full-`B_2` Depth Floor on `secp256k1` (`2 ≤ C.depth`):** -/
theorem secp256k1_exact_b2_depth_ge_two (C : B2Circuit 513 256) (hC : SolvesSecpExactB2 C) :
    2 ≤ C.depth :=
  le_trans (secp256k1_exact_b2_every_output_depth_ge_two C hC ⟨0, by decide⟩)
    (C.outputDepths_le_depth ⟨0, by decide⟩)

/-- **Concrete Full-`B_2` Gate-Count Floor on Exact `secp256k1` ECDLP (`257 ≤ C.size`):**
Every exact `secp256k1` `B2Circuit 513 256` (with unit-cost `XOR`/`XNOR`) has `256` distinct
output gates, AND the earliest output gate has depth `≥ 2`, forcing at least one strictly earlier
internal gate — hence **`257 ≤ C.size`**! -/
theorem secp256k1_exact_b2_size_ge_257 (C : B2Circuit 513 256) (hC : SolvesSecpExactB2 C) :
    257 ≤ C.size := by
  have hgate : ∀ j : Fin 256, ∃ u : Fin C.size, C.outputs j = .gate u := by
    intro j
    cases hw : C.outputs j with
    | input k => exact absurd hw (secp256k1_exact_b2_output_ne_input C hC j k)
    | gate u => exact ⟨u, rfl⟩
  choose g hg using hgate
  have hginj : Function.Injective g := by
    intro j₁ j₂ hij
    apply secp256k1_exact_b2_outputs_injective C hC
    rw [hg j₁, hg j₂, hij]
  let outSet : Finset (Fin C.size) := Finset.univ.image g
  have hout_card : outSet.card = 256 := by
    rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin]
  have hout_ne : outSet.Nonempty := Finset.card_pos.mp (by omega)
  let umin : Fin C.size := outSet.min' hout_ne
  have humin_mem : umin ∈ outSet := Finset.min'_mem outSet hout_ne
  obtain ⟨jmin, _, hjmin⟩ := Finset.mem_image.mp humin_mem
  have hd2 : 2 ≤ C.program.depths umin := by
    have h := secp256k1_exact_b2_every_output_depth_ge_two C hC jmin
    simpa [B2Circuit.outputDepths, hg jmin, hjmin, B2Program.wireDepths] using h
  have hd_eq := C.program.depths_eq_lines umin
  -- Since `depths umin ≥ 2`, at least one child of `umin` is a gate `v < umin`!
  have hex_child : ∃ v : Fin C.size, v.val < umin.val := by
    cases hl : (C.program.lines umin).left with
    | gate v =>
        have hlt := C.program.lines_left_lt umin; rw [hl] at hlt; exact ⟨v, hlt⟩
    | input _ =>
        cases hr : (C.program.lines umin).right with
        | gate v =>
            have hlt := C.program.lines_right_lt umin; rw [hr] at hlt; exact ⟨v, hlt⟩
        | input _ =>
            rw [hl, hr] at hd_eq
            simp [B2Program.wireDepths] at hd_eq
            omega
  obtain ⟨v, hv_lt⟩ := hex_child
  have hv_notMem : v ∉ outSet := by
    intro hv_mem
    have hle : umin ≤ v := Finset.min'_le outSet v hv_mem
    have : umin.val ≤ v.val := hle
    omega
  have h257 : (insert v outSet).card = 257 := by
    rw [Finset.card_insert_of_notMem hv_notMem, hout_card]
  calc 257 = (insert v outSet).card := h257.symm
    _ ≤ (Finset.univ : Finset (Fin C.size)).card := Finset.card_le_univ _
    _ = C.size := by simp

/-- **Per-Output Cone-Depth Kraft Sum in Full `B_2` (`256 ≤ ∑ j, 2 ^ C.outputDepths j`):** -/
theorem secp256k1_exact_b2_cone_depth_bound (C : B2Circuit 513 256) (hC : SolvesSecpExactB2 C) :
    256 ≤ ∑ j : Fin 256, 2 ^ C.outputDepths j := by
  calc 256 ≤ C.inputSupport.card := secp256k1_exact_b2_inputSupport_ge_256 C hC
    _ ≤ ∑ j : Fin 256, (C.program.wireSupport (C.outputs j)).card := Finset.card_biUnion_le
    _ ≤ ∑ j : Fin 256, 2 ^ C.outputDepths j :=
        Finset.sum_le_sum fun j _ => C.program.wireSupport_card_le_pow_depth (C.outputs j)

/-! ### 4B. Concrete Full-`B_2` Floors on Bitcoin `secp256k1` Curve-Membership `isValidSecpXBool` (`B2Circuit 256 1`) -/

theorem B2Program.wireSupport_nonempty {n : ℕ} :
    ∀ {g : ℕ} (P : B2Program n g) (w : B2Wire n g), (P.wireSupport w).Nonempty
  | 0, .empty, .input i => ⟨i, by simp [B2Program.wireSupport]⟩
  | 0, .empty, .gate u => Fin.elim0 u
  | g + 1, .gate prev line, w => by
      cases w with
      | input i => exact ⟨i, by simp [B2Program.wireSupport]⟩
      | gate u =>
          cases u using Fin.lastCases with
          | last =>
              rw [B2Program.wireSupport, B2Program.gateSupport_gate_last]
              obtain ⟨i, hi⟩ := prev.wireSupport_nonempty line.left
              exact ⟨i, Finset.mem_union_left _ hi⟩
          | cast u' =>
              rw [B2Program.wireSupport_gate_gate_castSucc]
              exact prev.wireSupport_nonempty (.gate u')

theorem B2Program.wireFanout_gate_castSucc {n g : ℕ} (P : B2Program n g) (line : B2Gate n g)
    (w : B2Wire n g) :
    (P.gate line).wireFanout w.castSucc =
      P.wireFanout w + (if line.left = w ∨ line.right = w then 1 else 0) := by
  unfold B2Program.wireFanout B2Program.wireReaders
  have hcast_inj : Function.Injective (B2Wire.castSucc (n := n) (g := g)) := by
    intro w₁ w₂ h
    cases w₁ <;> cases w₂ <;> simp [B2Wire.castSucc] at h
    · rw [h]
    · rw [h]
  have hset : (Finset.univ.filter fun u : Fin (g + 1) =>
      ((P.gate line).lines u).left = w.castSucc ∨ ((P.gate line).lines u).right = w.castSucc) =
      (if line.left = w ∨ line.right = w then
        insert (Fin.last g) ((Finset.univ.filter fun u : Fin g =>
          (P.lines u).left = w ∨ (P.lines u).right = w).map Fin.castSuccEmb)
      else
        (Finset.univ.filter fun u : Fin g =>
          (P.lines u).left = w ∨ (P.lines u).right = w).map Fin.castSuccEmb) := by
    ext u
    cases u using Fin.lastCases with
    | last =>
        have hnot : Fin.last g ∉ (Finset.univ.filter fun u : Fin g =>
            (P.lines u).left = w ∨ (P.lines u).right = w).map Fin.castSuccEmb := by
          intro hm; rcases Finset.mem_map.mp hm with ⟨v, _, hv⟩; exact Fin.castSucc_ne_last v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, B2Program.lines_gate_last,
          B2Gate.mapWires]
        split_ifs with hlr
        · simp only [Finset.mem_insert, true_or, iff_true]
          rcases hlr with hl | hr
          · exact Or.inl (by rw [hl])
          · exact Or.inr (by rw [hr])
        · simp only [hnot, iff_false]
          rintro (hl | hr)
          · exact hlr (Or.inl (hcast_inj hl))
          · exact hlr (Or.inr (hcast_inj hr))
    | cast u' =>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, B2Program.lines_gate_castSucc,
          B2Gate.mapWires]
        have hmem_map : u'.castSucc ∈ (Finset.univ.filter fun u : Fin g =>
            (P.lines u).left = w ∨ (P.lines u).right = w).map Fin.castSuccEmb ↔
            ((P.lines u').left = w ∨ (P.lines u').right = w) := by
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Fin.castSuccEmb_apply]
          constructor
          · rintro ⟨v, hv, hvu⟩; rw [← Fin.castSucc_injective g hvu]; exact hv
          · intro h; exact ⟨u', h, rfl⟩
        split_ifs
        · simp only [Finset.mem_insert, Fin.castSucc_ne_last, false_or, hmem_map]
          constructor
          · rintro (hl | hr); exact Or.inl (hcast_inj hl); exact Or.inr (hcast_inj hr)
          · rintro (hl | hr); exact Or.inl (by rw [hl]); exact Or.inr (by rw [hr])
        · rw [hmem_map]
          constructor
          · rintro (hl | hr); exact Or.inl (hcast_inj hl); exact Or.inr (hcast_inj hr)
          · rintro (hl | hr); exact Or.inl (by rw [hl]); exact Or.inr (by rw [hr])
  rw [hset]
  have hnot : Fin.last g ∉ (Finset.univ.filter fun u : Fin g =>
      (P.lines u).left = w ∨ (P.lines u).right = w).map Fin.castSuccEmb := by
    intro hm; rcases Finset.mem_map.mp hm with ⟨v, _, hv⟩; exact Fin.castSucc_ne_last v hv
  split_ifs
  · rw [Finset.card_insert_of_notMem hnot, Finset.card_map]
  · rw [Finset.card_map, add_zero]

/-- In any fanout-`≤ 1` `B2Program`, any two distinct wires with fanout `0` have disjoint
primary-input cones! -/
theorem B2Program.disjoint_support_of_fanout_le_one {n : ℕ} :
    ∀ {g : ℕ} (P : B2Program n g),
      (∀ w : B2Wire n g, P.wireFanout w ≤ 1) →
      ∀ (w₁ w₂ : B2Wire n g), w₁ ≠ w₂ → P.wireFanout w₁ = 0 → P.wireFanout w₂ = 0 →
        Disjoint (P.wireSupport w₁) (P.wireSupport w₂)
  | 0, .empty, _, w₁, w₂, hne, _, _ => by
      cases w₁ with
      | gate u => exact Fin.elim0 u
      | input i =>
          cases w₂ with
          | gate v => exact Fin.elim0 v
          | input j =>
              have hij : i ≠ j := fun h => hne (by rw [h])
              simp [B2Program.wireSupport, hij]
  | g + 1, .gate prev line, hfan, w₁, w₂, hne, hf1, hf2 => by
      have hfan_prev : ∀ w : B2Wire n g, prev.wireFanout w ≤ 1 := by
        intro w
        have h := hfan w.castSucc
        rw [prev.wireFanout_gate_castSucc line w] at h
        omega
      have hfL : prev.wireFanout line.left = 0 := by
        have h := hfan line.left.castSucc
        rw [prev.wireFanout_gate_castSucc line line.left] at h
        simp at h; exact h
      have hfR : prev.wireFanout line.right = 0 := by
        have h := hfan line.right.castSucc
        rw [prev.wireFanout_gate_castSucc line line.right] at h
        simp at h; exact h
      have hcast_wire : ∀ w : B2Wire n (g + 1),
          w = .gate (Fin.last g) ∨ ∃ u : B2Wire n g, w = u.castSucc := by
        intro w
        cases w with
        | input i => exact Or.inr ⟨.input i, rfl⟩
        | gate v =>
            cases v using Fin.lastCases with
            | last => exact Or.inl rfl
            | cast v' => exact Or.inr ⟨.gate v', rfl⟩
      have hzero_prev : ∀ u : B2Wire n g, (prev.gate line).wireFanout u.castSucc = 0 →
          prev.wireFanout u = 0 ∧ u ≠ line.left ∧ u ≠ line.right := by
        intro u hu
        rw [prev.wireFanout_gate_castSucc line u] at hu
        refine ⟨by omega, fun hl => ?_, fun hr => ?_⟩
        · simp [hl] at hu
        · simp [hr] at hu
      rcases hcast_wire w₁ with rfl | ⟨u₁, rfl⟩
      · rcases hcast_wire w₂ with rfl | ⟨u₂, rfl⟩
        · exact absurd rfl hne
        · obtain ⟨hfu₂, hneL, hneR⟩ := hzero_prev u₂ hf2
          rw [B2Program.wireSupport, B2Program.gateSupport_gate_last, B2Program.wireSupport_gate_castSucc]
          exact Finset.disjoint_union_left.mpr
            ⟨prev.disjoint_support_of_fanout_le_one hfan_prev line.left u₂ hneL.symm hfL hfu₂,
             prev.disjoint_support_of_fanout_le_one hfan_prev line.right u₂ hneR.symm hfR hfu₂⟩
      · rcases hcast_wire w₂ with rfl | ⟨u₂, rfl⟩
        · obtain ⟨hfu₁, hneL, hneR⟩ := hzero_prev u₁ hf1
          rw [B2Program.wireSupport_gate_castSucc, B2Program.wireSupport, B2Program.gateSupport_gate_last]
          exact Finset.disjoint_union_right.mpr
            ⟨prev.disjoint_support_of_fanout_le_one hfan_prev u₁ line.left hneL hfu₁ hfL,
             prev.disjoint_support_of_fanout_le_one hfan_prev u₁ line.right hneR hfu₁ hfR⟩
        · obtain ⟨hfu₁, _, _⟩ := hzero_prev u₁ hf1
          obtain ⟨hfu₂, _, _⟩ := hzero_prev u₂ hf2
          have hne' : u₁ ≠ u₂ := fun h => hne (by rw [h])
          rw [B2Program.wireSupport_gate_castSucc, B2Program.wireSupport_gate_castSucc]
          exact prev.disjoint_support_of_fanout_le_one hfan_prev u₁ u₂ hne' hfu₁ hfu₂

theorem b2_root_conflict_contradiction (op : B2Op)
    (aL0 aL1 aR0 aR1 bL0 bL1 bR0 bR1 : Bool)
    (hxor1 : op aL0 aR0 = op aL1 aR1)
    (hxor2 : op aL0 aR1 = op aL1 aR0)
    (hxor3 : op aL0 aR0 ≠ op aL0 aR1)
    (hodd : xor (xor (op bL0 bR0) (op bL0 bR1)) (xor (op bL1 bR0) (op bL1 bR1)) = true) :
    False := by
  have hlin : isLinearB2Op op = true := by
    have hL : aL0 ≠ aL1 := by intro h; subst h; exact hxor3 hxor1
    have hR : aR0 ≠ aR1 := by intro h; subst h; exact hxor3 rfl
    have hcases : op false false = op true true ∧ op false true = op true false ∧
        op false false ≠ op false true := by
      cases aL0 <;> cases aL1 <;> cases aR0 <;> cases aR1
      all_goals try exact absurd rfl hL
      all_goals try exact absurd rfl hR
      · exact ⟨hxor1, hxor2, hxor3⟩
      · exact ⟨hxor2, hxor1, hxor3.symm⟩
      · exact ⟨hxor2.symm, hxor1.symm, fun h => hxor3 (hxor1.trans (h.symm.trans hxor2.symm))⟩
      · exact ⟨hxor1.symm, hxor2.symm, fun h => hxor3 (hxor1.trans (h.trans hxor2.symm))⟩
    obtain ⟨h00_11, h01_10, h00_01⟩ := hcases
    unfold isLinearB2Op
    rw [← h00_11, ← h01_10]
    cases h00 : op false false <;> cases h01 : op false true <;> simp_all
  obtain ⟨c, hc⟩ := linear_eq_xor_const hlin
  simp only [hc] at hodd
  cases c <;> cases bL0 <;> cases bL1 <;> cases bR0 <;> cases bR1 <;> simp_all

/-- **Strict-Tree Refutation in Full `B_2` (`b2_strict_tree_size_ge_n_of_root_conflict`):**
For ANY `n ≥ 2` and ANY `f : (Fin n → Bool) → Bool` depending on all `n` bits:
if for EVERY `j : Fin n` (`j ≠ 0`) there exist:
- an XOR/XNOR 4-square `x_xor` for the pair `(0, j)`, AND
- an odd-parity 4-square `x_odd` for the pair `(0, j)`,
then EVERY full-16-gate `B2Circuit n 1` computing `xor b (f x)` satisfies **`n ≤ C.size`**
(strictly beating the `n - 1` spanning-tree floor even with unit-cost `XOR`/`XNOR`)! -/
theorem b2_strict_tree_size_ge_n_of_root_conflict {n : ℕ} (hn : 2 ≤ n)
    (f : (Fin n → Bool) → Bool) (hdep : DependsOnAll f)
    (hconflict : ∀ j : Fin n, j ≠ ⟨0, by omega⟩ →
      (∃ x : Fin n → Bool,
        let f00 := f (Function.update (Function.update x ⟨0, by omega⟩ false) j false)
        let f10 := f (Function.update (Function.update x ⟨0, by omega⟩ true) j false)
        let f01 := f (Function.update (Function.update x ⟨0, by omega⟩ false) j true)
        let f11 := f (Function.update (Function.update x ⟨0, by omega⟩ true) j true)
        f00 = f11 ∧ f01 = f10 ∧ f00 ≠ f01) ∧
      (∃ x : Fin n → Bool,
        let f00 := f (Function.update (Function.update x ⟨0, by omega⟩ false) j false)
        let f10 := f (Function.update (Function.update x ⟨0, by omega⟩ true) j false)
        let f01 := f (Function.update (Function.update x ⟨0, by omega⟩ false) j true)
        let f11 := f (Function.update (Function.update x ⟨0, by omega⟩ true) j true)
        xor (xor f00 f01) (xor f10 f11) = true))
    (b : Bool) (C : B2Circuit n 1) (hcomp : ∀ x, C.eval x 0 = xor b (f x)) :
    n ≤ C.size := by
  by_contra hlt
  have hle : C.size ≤ n - 1 := by omega
  -- Normalize `C` first so every gate has `left ≠ right` and `isEssentialB2Op = true`.
  let SN := b2SimplifyProgram (idSymInMap n) C.program
  have hsz_SN : SN.size ≤ n - 1 := by
    have h := b2SimplifyProgramOv_size_add_eliminated (idSymInMap n) (fun _ => none) C.program
    change SN.size + _ = C.size at h; omega
  have hnorm_SN := b2SimplifyProgramOv_normalized (idSymInMap n) (fun _ => none) C.program
  have hsound_SN : ∀ x, (SN.env (C.outputs 0)).eval SN.program x = xor b (f x) := by
    intro x
    have h := b2SimplifyProgramOv_sound (idSymInMap n) (fun _ => none) C.program x
      (fun _ _ h => by cases h) (C.outputs 0)
    have hmap : (fun i => (idSymInMap n i).eval .empty x) = x := by
      funext i; simp [idSymInMap, B2SymWire.eval]
    rw [hmap] at h; exact h.trans (hcomp x)
  cases hout : SN.env (C.outputs 0) with
  | const c =>
      obtain ⟨x, hx⟩ := hdep ⟨0, by omega⟩
      have h1 := hsound_SN x; rw [hout] at h1
      have h2 := hsound_SN (Function.update x ⟨0, by omega⟩ (!x ⟨0, by omega⟩)); rw [hout] at h2
      exact hx (bool_xor_inj (h1.symm.trans h2))
  | wire neg w_out =>
      let b' : Bool := xor b neg
      have hcomp' : ∀ x, SN.program.trace x w_out = xor b' (f x) := by
        intro x
        have h := hsound_SN x; rw [hout] at h
        simp only [B2SymWire.eval] at h
        have h2 := (bool_xor_eq_iff neg (SN.program.trace x w_out) _).mp h
        rw [h2]; dsimp only [b']; cases b <;> cases neg <;> cases f x <;> rfl
      -- Every primary input `i` must be in `SN.program.wireSupport w_out`.
      have hsupp_univ : SN.program.wireSupport w_out = Finset.univ := by
        ext i
        simp only [Finset.mem_univ, iff_true]
        by_contra hni
        obtain ⟨x, hx⟩ := hdep i
        have heq := SN.program.dependsOn_trace w_out (x := x)
          (y := Function.update x i (!x i)) (fun k hk => by
            have hki : k ≠ i := fun h => hni (h ▸ hk)
            simp [Function.update_of_ne hki])
        rw [hcomp', hcomp'] at heq
        exact hx (bool_xor_inj heq)
      have hcard_n : n ≤ SN.size + 1 := by
        have h := SN.program.wireSupport_card_le_size_add_one w_out
        rw [hsupp_univ, Finset.card_univ, Fintype.card_fin] at h
        exact h
      have hsz_eq : SN.size = n - 1 := by omega
      -- No gate in `SN.program` can be dead (else deleting it gives `size = n - 2`, contradicting `n ≤ size + 1`!).
      have hno_dead : ∀ u : Fin SN.size, w_out = .gate u ∨ 1 ≤ SN.program.wireFanout (.gate u) := by
        intro u
        by_contra hdead
        push Not at hdead
        have hdead' : ∀ v : Fin SN.size, (SN.program.lines v).left ≠ .gate u ∧
            (SN.program.lines v).right ≠ .gate u := by
          intro v
          have h0 : SN.program.wireFanout (.gate u) = 0 := by omega
          have hempty : SN.program.wireReaders (.gate u) = ∅ := Finset.card_eq_zero.mp h0
          have hv : v ∉ SN.program.wireReaders (.gate u) := by rw [hempty]; simp
          simp only [B2Program.wireReaders, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hv
          exact hv
        obtain ⟨k, hk, Q, ρ, hρ_ev, _, _, _⟩ :=
          b2_exists_deleteDeadGate SN.program u (by omega) hdead'
        have hsupp_Q : Q.wireSupport (ρ w_out) = Finset.univ := by
          ext i; simp only [Finset.mem_univ, iff_true]
          by_contra hni
          obtain ⟨x, hx⟩ := hdep i
          have heq := Q.dependsOn_trace (ρ w_out) (x := x)
            (y := Function.update x i (!x i)) (fun r hr => by
              have hri : r ≠ i := fun h => hni (h ▸ hr)
              simp [Function.update_of_ne hri])
          rw [hρ_ev x w_out hdead.1, hρ_ev _ w_out hdead.1, hcomp', hcomp'] at heq
          exact hx (bool_xor_inj heq)
        have hleQ := Q.wireSupport_card_le_size_add_one (ρ w_out)
        rw [hsupp_Q, Finset.card_univ, Fintype.card_fin] at hleQ
        omega
      -- `w_out` cannot be an input (since `n ≥ 2`).
      have hout_gate : ∃ u : Fin SN.size, w_out = .gate u := by
        cases hw : w_out with
        | gate u => exact ⟨u, rfl⟩
        | input i =>
            rw [hw, B2Program.wireSupport] at hsupp_univ
            have h1 : ({i} : Finset (Fin n)).card = (Finset.univ : Finset (Fin n)).card :=
              congrArg Finset.card hsupp_univ
            simp at h1; omega
      -- Every primary input `i` has `1 ≤ SN.program.wireFanout (.input i)`.
      have hfan_in_pos : ∀ i : Fin n, 1 ≤ SN.program.wireFanout (.input i) := by
        intro i
        by_contra h0
        have hzero : SN.program.wireFanout (.input i) = 0 := by omega
        have hempty : SN.program.wireReaders (.input i) = ∅ := Finset.card_eq_zero.mp hzero
        have hno_r : ∀ u : Fin SN.size, (SN.program.lines u).left ≠ .input i ∧
            (SN.program.lines u).right ≠ .input i := by
          intro u
          have hu : u ∉ SN.program.wireReaders (.input i) := by rw [hempty]; simp
          simp only [B2Program.wireReaders, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hu
          exact hu
        obtain ⟨x, hx⟩ := hdep i
        let x' := Function.update x i (!x i)
        have hall_eq : ∀ (j : ℕ) (hj : j < SN.size), SN.program.eval x ⟨j, hj⟩ = SN.program.eval x' ⟨j, hj⟩ := by
          intro j
          induction j using Nat.strong_induction_on with
          | ind j ih =>
              intro hj
              let u : Fin SN.size := ⟨j, hj⟩
              have htr : ∀ ww : B2Wire n SN.size, b2WireLt ww u → ww ≠ .input i →
                  SN.program.trace x ww = SN.program.trace x' ww := by
                intro ww hww hne
                cases ww with
                | input r =>
                    have hri : r ≠ i := fun h => hne (by rw [h])
                    simp [x', Function.update_of_ne hri]
                | gate v => exact ih v.val hww v.isLt
              rw [SN.program.eval_eq_lines x u, SN.program.eval_eq_lines x' u,
                htr _ (SN.program.lines_left_lt u) (hno_r u).1,
                htr _ (SN.program.lines_right_lt u) (hno_r u).2]
        obtain ⟨u, hu⟩ := hout_gate
        have heq : SN.program.trace x w_out = SN.program.trace x' w_out := by
          rw [hu, B2Program.trace_gate, B2Program.trace_gate]; exact hall_eq u.val u.isLt
        rw [hcomp', hcomp'] at heq
        exact hx (bool_xor_inj heq)
      -- Since `SN.size = n - 1 ≥ 1`, write `SN.size = (n - 2) + 1`, and prove `w_out = .gate (Fin.last (n - 2))`!
      have hlast_out : w_out = .gate ⟨SN.size - 1, by omega⟩ := by
        let ul : Fin SN.size := ⟨SN.size - 1, by omega⟩
        rcases hno_dead ul with h | hpos
        · exact h
        · exfalso
          obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
          simp only [B2Program.wireReaders, Finset.mem_filter, Finset.mem_univ, true_and] at hv
          rcases hv with hl | hr
          · have hlt := SN.program.lines_left_lt v; rw [hl] at hlt
            have := v.isLt; simp [ul, b2WireLt] at hlt; omega
          · have hlt := SN.program.lines_right_lt v; rw [hr] at hlt
            have := v.isLt; simp [ul, b2WireLt] at hlt; omega
      -- Port-degree identity forces EVERY wire in `SN.program` to have `wireFanout ≤ 1`!
      have hfan_le1 : ∀ w : B2Wire n SN.size, SN.program.wireFanout w ≤ 1 := by
        let ul : Fin SN.size := ⟨SN.size - 1, by omega⟩
        have hsum := SN.program.sum_wireFanout_eq_two_mul (fun u => (hnorm_SN u).1)
        have hsum_in : n ≤ ∑ i : Fin n, SN.program.wireFanout (.input i) := by
          calc n = ∑ _i : Fin n, 1 := by simp
            _ ≤ ∑ i : Fin n, SN.program.wireFanout (.input i) :=
                Finset.sum_le_sum fun i _ => hfan_in_pos i
        have hsum_g : SN.size - 1 ≤ ∑ v ∈ Finset.univ.erase ul, SN.program.wireFanout (.gate v) := by
          have hcard_er : (Finset.univ.erase ul).card = SN.size - 1 := by
            simp [Finset.card_erase_of_mem]
          calc SN.size - 1 = ∑ _v ∈ Finset.univ.erase ul, 1 := by simp [hcard_er]
            _ ≤ ∑ v ∈ Finset.univ.erase ul, SN.program.wireFanout (.gate v) := by
                refine Finset.sum_le_sum fun v hv => ?_
                have hne : v ≠ ul := Finset.ne_of_mem_erase hv
                rcases hno_dead v with hout_v | hpos
                · exfalso; rw [hlast_out] at hout_v; exact hne (by simpa using hout_v.symm)
                · exact hpos
        have hsum_g_split : ∑ v : Fin SN.size, SN.program.wireFanout (.gate v) =
            SN.program.wireFanout (.gate ul) +
              ∑ v ∈ Finset.univ.erase ul, SN.program.wireFanout (.gate v) :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ ul)).symm
        intro w
        cases w with
        | input i =>
            have h1 : SN.program.wireFanout (.input i) + (n - 1) ≤
                ∑ k : Fin n, SN.program.wireFanout (.input k) := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
              have hrest : n - 1 ≤ ∑ k ∈ Finset.univ.erase i, SN.program.wireFanout (.input k) := by
                have hc : (Finset.univ.erase i).card = n - 1 := by simp [Finset.card_erase_of_mem]
                calc n - 1 = ∑ _k ∈ Finset.univ.erase i, 1 := by simp [hc]
                  _ ≤ _ := Finset.sum_le_sum fun k _ => hfan_in_pos k
              omega
            omega
        | gate v =>
            by_cases hvul : v = ul
            · subst hvul; omega
            · have hv_mem : v ∈ Finset.univ.erase ul := Finset.mem_erase.mpr ⟨hvul, Finset.mem_univ v⟩
              have h1 : SN.program.wireFanout (.gate v) + (SN.size - 2) ≤
                  ∑ u ∈ Finset.univ.erase ul, SN.program.wireFanout (.gate u) := by
                rw [← Finset.add_sum_erase _ _ hv_mem]
                have hrest : SN.size - 2 ≤
                    ∑ u ∈ (Finset.univ.erase ul).erase v, SN.program.wireFanout (.gate u) := by
                  have hc : ((Finset.univ.erase ul).erase v).card = SN.size - 2 := by
                    rw [Finset.card_erase_of_mem hv_mem, Finset.card_erase_of_mem (Finset.mem_univ ul)]
                    simp; omega
                  calc SN.size - 2 = ∑ _u ∈ (Finset.univ.erase ul).erase v, 1 := by simp [hc]
                    _ ≤ _ := by
                        refine Finset.sum_le_sum fun u hu => ?_
                        have hu_ne : u ≠ ul := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hu)
                        rcases hno_dead u with hout_u | hpos
                        · exfalso; rw [hlast_out] at hout_u; exact hu_ne (by simpa using hout_u.symm)
                        · exact hpos
                omega
              omega
      -- Decompose `SN.program` at its last gate `Fin.last (n - 2)`!
      suffices hsplit : ∀ {m : ℕ} (P : B2Program n m) (w : B2Wire n m),
          (hm : 0 < m) →
          w = .gate ⟨m - 1, by omega⟩ →
          (∀ u : Fin m, (P.lines u).left ≠ (P.lines u).right) →
          (∀ ww : B2Wire n m, P.wireFanout ww ≤ 1) →
          P.wireSupport w = Finset.univ →
          (∀ x, P.trace x w = xor b' (f x)) → False by
        exact hsplit SN.program w_out (by omega) hlast_out
          (fun u => (hnorm_SN u).1) hfan_le1 hsupp_univ hcomp'
      intro m P w hm hw hneq hfanP hsuppP hcompP
      cases P with
      | empty => omega
      | gate prev line =>
          rename_i g
          have hw_last : w = .gate (Fin.last g) := by rw [hw]; rfl
          subst hw_last
          have hL_ne_R : line.left ≠ line.right := by
            have h := hneq (Fin.last g)
            simp only [B2Program.lines_gate_last, B2Gate.mapWires] at h
            intro heq; exact h (by rw [heq])
          have hfan_prev : ∀ ww : B2Wire n g, prev.wireFanout ww ≤ 1 := by
            intro ww; have h := hfanP ww.castSucc
            rw [prev.wireFanout_gate_castSucc line ww] at h; omega
          have hfL : prev.wireFanout line.left = 0 := by
            have h := hfanP line.left.castSucc
            rw [prev.wireFanout_gate_castSucc line line.left] at h; simp at h; exact h
          have hfR : prev.wireFanout line.right = 0 := by
            have h := hfanP line.right.castSucc
            rw [prev.wireFanout_gate_castSucc line line.right] at h; simp at h; exact h
          let L := prev.wireSupport line.left
          let R := prev.wireSupport line.right
          have hdisj : Disjoint L R :=
            prev.disjoint_support_of_fanout_le_one hfan_prev line.left line.right hL_ne_R hfL hfR
          have hunion : L ∪ R = Finset.univ := by
            simpa [B2Program.wireSupport, B2Program.gateSupport_gate_last, L, R] using hsuppP
          have hLne : L.Nonempty := prev.wireSupport_nonempty line.left
          have hRne : R.Nonempty := prev.wireSupport_nonempty line.right
          have heval_root : ∀ x : Fin n → Bool,
              f x = xor b' (line.op (prev.trace x line.left) (prev.trace x line.right)) := by
            intro x
            have h := hcompP x
            simp only [B2Program.trace_gate, B2Program.eval_gate_last] at h
            exact (bool_xor_eq_iff b' (f x) _).mp h.symm
          let op_f : B2Op := fun u v => xor b' (line.op u v)
          -- Orient `(0, j)` across the disjoint partition `(L, R)`.
          have h0_mem : ⟨0, by omega⟩ ∈ L ∪ R := by rw [hunion]; exact Finset.mem_univ _
          have hcore : ∀ (opR : B2Op) (fL fR : (Fin n → Bool) → Bool)
              (SL SR : Finset (Fin n)),
              Disjoint SL SR → ⟨0, by omega⟩ ∈ SL → SR.Nonempty →
              (∀ x y, (∀ k ∈ SL, x k = y k) → fL x = fL y) →
              (∀ x y, (∀ k ∈ SR, x k = y k) → fR x = fR y) →
              (∀ x, f x = opR (fL x) (fR x)) → False := by
            intro opR fL fR SL SR hdisj' h0S hSRne hdepL hdepR hfeq
            obtain ⟨j, hjSR⟩ := hSRne
            have hj0 : j ≠ ⟨0, by omega⟩ := fun h =>
              Finset.disjoint_left.mp hdisj' h0S (h ▸ hjSR)
            have hj_notL : j ∉ SL := fun h => Finset.disjoint_left.mp hdisj' h hjSR
            have h0_notR : ⟨0, by omega⟩ ∉ SR := fun h => Finset.disjoint_left.mp hdisj' h0S h
            obtain ⟨⟨x1, h1a, h1b, h1c⟩, ⟨x2, h2⟩⟩ := hconflict j hj0
            have hL_indep : ∀ (x : Fin n → Bool) (a b1 b2 : Bool),
                fL (Function.update (Function.update x ⟨0, by omega⟩ a) j b1) =
                fL (Function.update (Function.update x ⟨0, by omega⟩ a) j b2) := by
              intro x a b1 b2
              refine hdepL _ _ fun k hk => ?_
              have hkj : k ≠ j := fun h => hj_notL (h ▸ hk)
              simp [Function.update_of_ne hkj]
            have hR_indep : ∀ (x : Fin n → Bool) (a1 a2 b1 : Bool),
                fR (Function.update (Function.update x ⟨0, by omega⟩ a1) j b1) =
                fR (Function.update (Function.update x ⟨0, by omega⟩ a2) j b1) := by
              intro x a1 a2 b1
              refine hdepR _ _ fun k hk => ?_
              have hk0 : k ≠ ⟨0, by omega⟩ := fun h => h0_notR (h ▸ hk)
              by_cases hkj : k = j
              · subst hkj; simp
              · simp [Function.update_of_ne hkj, Function.update_of_ne hk0]
            let aL0 := fL (Function.update (Function.update x1 ⟨0, by omega⟩ false) j false)
            let aL1 := fL (Function.update (Function.update x1 ⟨0, by omega⟩ true) j false)
            let aR0 := fR (Function.update (Function.update x1 ⟨0, by omega⟩ false) j false)
            let aR1 := fR (Function.update (Function.update x1 ⟨0, by omega⟩ false) j true)
            let bL0 := fL (Function.update (Function.update x2 ⟨0, by omega⟩ false) j false)
            let bL1 := fL (Function.update (Function.update x2 ⟨0, by omega⟩ true) j false)
            let bR0 := fR (Function.update (Function.update x2 ⟨0, by omega⟩ false) j false)
            let bR1 := fR (Function.update (Function.update x2 ⟨0, by omega⟩ false) j true)
            have hx1_00 : f (Function.update (Function.update x1 ⟨0, by omega⟩ false) j false) = opR aL0 aR0 :=
              hfeq _
            have hx1_10 : f (Function.update (Function.update x1 ⟨0, by omega⟩ true) j false) = opR aL1 aR0 := by
              rw [hfeq, hR_indep x1 true false false]
            have hx1_01 : f (Function.update (Function.update x1 ⟨0, by omega⟩ false) j true) = opR aL0 aR1 := by
              rw [hfeq, hL_indep x1 false true false]
            have hx1_11 : f (Function.update (Function.update x1 ⟨0, by omega⟩ true) j true) = opR aL1 aR1 := by
              rw [hfeq, hL_indep x1 true true false, hR_indep x1 true false true]
            have hx2_00 : f (Function.update (Function.update x2 ⟨0, by omega⟩ false) j false) = opR bL0 bR0 :=
              hfeq _
            have hx2_10 : f (Function.update (Function.update x2 ⟨0, by omega⟩ true) j false) = opR bL1 bR0 := by
              rw [hfeq, hR_indep x2 true false false]
            have hx2_01 : f (Function.update (Function.update x2 ⟨0, by omega⟩ false) j true) = opR bL0 bR1 := by
              rw [hfeq, hL_indep x2 false true false]
            have hx2_11 : f (Function.update (Function.update x2 ⟨0, by omega⟩ true) j true) = opR bL1 bR1 := by
              rw [hfeq, hL_indep x2 true true false, hR_indep x2 true false true]
            dsimp only at h1a h1b h1c h2
            rw [hx1_00, hx1_11] at h1a
            rw [hx1_01, hx1_10] at h1b
            rw [hx1_00, hx1_01] at h1c
            rw [hx2_00, hx2_01, hx2_10, hx2_11] at h2
            exact b2_root_conflict_contradiction opR aL0 aL1 aR0 aR1 bL0 bL1 bR0 bR1 h1a h1b h1c h2
          rcases Finset.mem_union.mp h0_mem with h0L | h0R
          · exact hcore op_f (fun x => prev.trace x line.left) (fun x => prev.trace x line.right)
              L R hdisj h0L hRne
              (fun _ _ h => prev.dependsOn_trace line.left h)
              (fun _ _ h => prev.dependsOn_trace line.right h) heval_root
          · exact hcore (fun u v => op_f v u)
              (fun x => prev.trace x line.right) (fun x => prev.trace x line.left)
              R L hdisj.symm h0R hLne
              (fun _ _ h => prev.dependsOn_trace line.right h)
              (fun _ _ h => prev.dependsOn_trace line.left h) heval_root

/-- **Full-`B_2` Input-Support Theorem on `isValidSecpXBool` (`C.inputSupport = Finset.univ`):** -/
theorem secp256k1_isValidSecpX_b2_inputSupport_eq_univ (b : Bool) (C : B2Circuit 256 1)
    (hcomp : ∀ xb : Fin 256 → Bool, C.eval xb 0 = xor b (MAJ3SpectralPush.isValidSecpXBool xb)) :
    C.inputSupport = Finset.univ := by
  ext j
  simp only [Finset.mem_univ, iff_true]
  by_contra hnj
  obtain ⟨xb, _, _, _, _, hne⟩ := MAJ3SpectralPush.secp256k1_isValidSecpX_all_256_coords_sensitive j
  have heq := C.dependsOn_eval (x := xb) (y := Function.update xb j (!xb j)) fun k hk => by
    have hkj : k ≠ j := fun h => hnj (h ▸ hk)
    simp [Function.update_of_ne hkj]
  have h0 := congrFun heq 0
  rw [hcomp, hcomp] at h0
  exact hne (bool_xor_inj h0)

/-- **Concrete Full-`B_2` Depth Floor on `isValidSecpXBool` (`8 ≤ C.outputDepths 0 ∧ 8 ≤ C.depth`):** -/
theorem secp256k1_isValidSecpX_b2_depth_ge_8 (b : Bool) (C : B2Circuit 256 1)
    (hcomp : ∀ xb : Fin 256 → Bool, C.eval xb 0 = xor b (MAJ3SpectralPush.isValidSecpXBool xb)) :
    8 ≤ C.outputDepths 0 ∧ 8 ≤ C.depth := by
  have hsupp : C.program.wireSupport (C.outputs 0) = Finset.univ := by
    have h := secp256k1_isValidSecpX_b2_inputSupport_eq_univ b C hcomp
    simpa [B2Circuit.inputSupport] using h
  have hpow := C.program.wireSupport_card_le_pow_depth (C.outputs 0)
  rw [hsupp, Finset.card_univ, Fintype.card_fin] at hpow
  have hd8 : 8 ≤ C.outputDepths 0 := by
    by_contra hlt
    have hle7 : C.outputDepths 0 ≤ 7 := by omega
    have h2 : 2 ^ C.outputDepths 0 ≤ 2 ^ 7 := Nat.pow_le_pow_right (by omega) hle7
    change 256 ≤ 2 ^ C.outputDepths 0 at hpow
    omega
  exact ⟨hd8, le_trans hd8 (C.outputDepths_le_depth 0)⟩

theorem decodeNat_update_true {w : ℕ} (bits : Fin w → Bool) (i : Fin w) (hi : bits i = false) :
    decodeNat (Function.update bits i true) = decodeNat bits + 2 ^ i.val := by
  unfold decodeNat
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [Function.update_self, ↓reduceIte, hi, Bool.false_eq_true, zero_add]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- Fast `p ≡ 3 (mod 4)` kernel certificate checker for `isValidSecpXNat x = v` using a SINGLE
modular squaring: `r² ≡ x³ + 7 (mod p)` when `v = true`, and `r² ≡ -(x³ + 7) (mod p)` when `v = false`. -/
def checkSecpXCert (x : ℕ) (v : Bool) (r : ℕ) : Bool :=
  let p := Secp256k1.p
  if x < p then
    let rhs := (x * x % p * x + 7) % p
    if v then
      (r * r) % p == rhs
    else
      rhs != 0 && (r * r) % p == p - rhs
  else !v

theorem checkSecpXCert_sound (x : ℕ) (v : Bool) (r : ℕ) (h : checkSecpXCert x v r = true) :
    MAJ3SpectralPush.isValidSecpXNat x = v := by
  unfold checkSecpXCert at h
  dsimp only at h
  have : Fact (Nat.Prime Secp256k1.p) := ⟨Secp256k1.p_prime⟩
  by_cases hxp : x < Secp256k1.p
  · simp only [hxp, ↓reduceIte] at h
    set rhs : ℕ := (x * x % Secp256k1.p * x + 7) % Secp256k1.p
    have hrhs_cast : (rhs : ZMod Secp256k1.p) = (x : ZMod Secp256k1.p) ^ 3 + 7 := by
      simp only [rhs, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      ring
    cases v
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, ne_eq,
        beq_iff_eq] at h
      obtain ⟨hrhs_ne0, hsq⟩ := h
      rw [Bool.eq_false_iff]
      intro hvalid
      obtain ⟨_, y, hy⟩ := (MAJ3SpectralPush.isValidSecpXNat_eq_true_iff x).mp hvalid
      rw [WeierstrassCurve.Affine.equation_iff] at hy
      have hy2 : y ^ 2 = (rhs : ZMod Secp256k1.p) := by
        rw [hrhs_cast]
        change y ^ 2 + 0 * (x : ZMod Secp256k1.p) * y + 0 * y =
          (x : ZMod Secp256k1.p) ^ 3 + 0 * (x : ZMod Secp256k1.p) ^ 2 + 0 * (x : ZMod Secp256k1.p) + 7 at hy
        simpa using hy
      have hrhs_lt : rhs < Secp256k1.p := Nat.mod_lt _ Secp256k1.p_prime.pos
      have hrhs_zmod_ne : (rhs : ZMod Secp256k1.p) ≠ 0 := by
        intro h0
        have hdvd := (ZMod.natCast_eq_zero_iff rhs Secp256k1.p).mp h0
        have hle := Nat.le_of_dvd (by omega) hdvd
        omega
      have hy_ne : y ≠ 0 := by intro h0; subst h0; simp at hy2; exact hrhs_zmod_ne hy2.symm
      have hr2 : (r : ZMod Secp256k1.p) ^ 2 = -(rhs : ZMod Secp256k1.p) := by
        have hcast := congrArg (fun m : ℕ => (m : ZMod Secp256k1.p)) hsq
        simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_sub (le_of_lt hrhs_lt),
          ZMod.natCast_self, zero_sub] at hcast
        rw [sq]; exact hcast
      let t : ZMod Secp256k1.p := (r : ZMod Secp256k1.p) * y⁻¹
      have ht2 : t ^ 2 = -1 := by
        dsimp only [t]
        rw [mul_pow, hr2, ← hy2, inv_pow, neg_mul, mul_inv_cancel₀ (pow_ne_zero 2 hy_ne)]
      have ht_ne : t ≠ 0 := by
        intro h0; rw [h0, zero_pow (by decide)] at ht2
        have h10 : (1 : ZMod Secp256k1.p) = 0 := by linear_combination ht2
        exact one_ne_zero h10
      have hflt : t ^ (Secp256k1.p - 1) = 1 := ZMod.pow_card_sub_one_eq_one ht_ne
      have hexp : Secp256k1.p - 1 = 2 * ((Secp256k1.p - 1) / 2) := by decide
      have hodd : Odd ((Secp256k1.p - 1) / 2) := ⟨(Secp256k1.p - 3) / 4, by decide⟩
      rw [hexp, pow_mul, ht2, hodd.neg_one_pow] at hflt
      have h2eq : (2 : ZMod Secp256k1.p) = 0 := by linear_combination -hflt
      have h2dvd : Secp256k1.p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 Secp256k1.p).mp h2eq
      have hple2 : Secp256k1.p ≤ 2 := Nat.le_of_dvd (by decide) h2dvd
      have hpgt2 : 2 < Secp256k1.p := by decide
      omega
    · simp only [↓reduceIte, beq_iff_eq] at h
      rw [MAJ3SpectralPush.isValidSecpXNat_eq_true_iff]
      refine ⟨hxp, (r : ZMod Secp256k1.p), ?_⟩
      rw [WeierstrassCurve.Affine.equation_iff]
      have hr2 : (r : ZMod Secp256k1.p) ^ 2 = (rhs : ZMod Secp256k1.p) := by
        have hcast := congrArg (fun m : ℕ => (m : ZMod Secp256k1.p)) h
        simp only [ZMod.natCast_mod, Nat.cast_mul] at hcast
        rw [sq]; exact hcast
      change (r : ZMod Secp256k1.p) ^ 2 + 0 * (x : ZMod Secp256k1.p) * (r : ZMod Secp256k1.p) +
          0 * (r : ZMod Secp256k1.p) =
        (x : ZMod Secp256k1.p) ^ 3 + 0 * (x : ZMod Secp256k1.p) ^ 2 + 0 * (x : ZMod Secp256k1.p) + 7
      simp only [zero_mul, add_zero, hr2, hrhs_cast]
  · simp only [hxp, ↓reduceIte] at h
    cases v
    · unfold MAJ3SpectralPush.isValidSecpXNat; simp [hxp]
    · simp at h

private def secpBaseCerts : List (ℕ × Bool × ℕ × Bool × ℕ) := [
  (72, false, 0xca6bd486a6d191992797461a0c981bbef477327f0d41643a0f29947a1fb58507, true, 0x796487a1997263262f84a8a6f904629f2c3e1adda2e24f6d6a4711e86111e534),
  (0, false, 0x8f537eefdfc1606a0727cd69b4a7333d38ed44e3932a7179eecb4b6fba9360dc, true, 0x4218f20ae6c646b363db68605822fb14264ca8d2587fdd6fbc750d587e76a7ee),
  (2, true, 0x990418d84d45f61f60a56728f5a10317bdb3a05bda4425e3aee079f8a847a8d1, true, 0xd0dccc6a374f85c7cb5f1a6425bc6bb4a20c877ad1a9f143f0dd788060b640e4),
  (4, true, 0x598ec453728e0ffe0ae2f5e174243cf58f2a3f2c83d2457b43036db568b11093, false, 0x350ae3b48047adacdeea49fb8a0b289a94f726801078408aba79631fa7a1b6ba),
  (10, false, 0x1de79599a5a0136887ce8f39b6637591793c3b70baeebca975cad0e2d6333633, false, 0x1e39feb7df3a5f270848cf4665dedb501a90ef0060676c542675a1d18bd1f0fc),
  (14, true, 0x62b5993f464dd62c02cf9a6411d38bbef3e274c25b5924ee8a3f15f2a0172e9f, false, 0x1ce2a2a98bb1e76bff2ed74946aed7d0444099194aeaf3c0a6013f91677f1e44),
  (22, true, 0x266f324fcfa2f7c5d9e2a39ac11aa3f5e1e23502e1d0f24d346ab60ab57b2cd6, false, 0x16d65049c58ffa90896466bf0e5ffb2cfe6bdebaa7c1661ba0332de71d8f2b3a),
  (42, false, 0x97121166e4e441bcbf815586e5c3f1eb0fe9221be5bb8a875d03ce1ff3d30cb5, true, 0x7d12bd274d87bf99f53a58ae470dd3e0ed8c80230404864bb0cffda36c4c7aba),
  (26, false, 0xce92af8df92923542360c16bde4581044118d2fc17bffac9edbe69ef302fd06, true, 0x1adcea1cf831b0ad1653e769d1a229091d0cc68d4b0328691b9caacc76e37c90),
  (6, true, 0x2a410a830399bcccd3f8b867bbadb95cb5a17786b4e7a0250dff50b7873a9a40, false, 0x46ff56067db77014a475505e0cce5270031af120d71cb2815308d0a174712702),
  (20, true, 0xd249b7e9671c2c1fd531fe65cbda84682c529b8499f658ace130bf96fbfc0a8d, false, 0x4ef068789d794b3cd5bb5a516a705185d126df759ab865159a931e2e5eb8761),
  (8, true, 0xcad0d0112833c87bdb1ff9472f0f1eb5aed3118e35bacaa6465e79761176f3de, false, 0x57820b4c969cf838368ca38a830d8d26fcb83e816151a1f5611512499a8dfc74),
  (94, false, 0x866672fb2622b68341d7386bb76ff073948cb512dd47839f02d4a0655425d8e6, true, 0x185d74904587f9b1a1440a16895a490240cbc9e2e5879f70af0ff4e757a43f6),
  (24, false, 0x3ae83c5fea0324e603973989913c621143bcb52069d0b868a1ccd151f216c4e7, true, 0x27005a3de06a854b2bdddd5d9e606b68a77d4c8c7e1592cbf3a2494a8f2a87a),
  (16, true, 0xd74ec70ff4377777092fe3e7622fd0b12c9e23cf9f8268732822c9c7757f357, false, 0x75a5f22e4f58c64d1cf8563017fa7c61729523dc4d5b9283e46488820436da74),
  (60, false, 0xd1e6cb287c59fd222567eb35465bc62ec5b5c1e7cf10a47722443962d61eeafd, true, 0x37de8672e7e2cc09f90acf0f15cf001cb528972924ae5dec188feabc95a3cd63),
  (48, true, 0x30fd096690d9d745353dcc89d1d186001a3c80524d2bedafba73c974db613daa, false, 0xee386524c40e35b9bca9fe5b25d985858a742e0fa2855ac514b16c561201599d),
  (46, false, 0xb3051888e167002035bd181f7335266c4e05dbe2306957127ce086267c0afcd2, true, 0xacc61a1bb728af791fb0e2da69e2fb7e8e445c488d0ccbb5a26489628bb48941),
  (84, false, 0x440c154e470685aa40eb56b9a44804b31298072bcbeb0b0a799dd7328785e160, true, 0xed3c1248046c8f8a044ceee0926da38b137a6ef6a265dd410f3cfd953e33481b),
  (12, true, 0xbb4fa54ec3c90186ea2c368800021ae1a6385d31747a104e47b5505f76307b8b, true, 0x2ccef9496dc270f1a6308428a780587e97caa63c6109c3ed4d6b63373049c314),
  (52, true, 0xaea73884bd5b8f89da0983d95f3a6b047f51893bd23e76d26b5002d64f416258, false, 0x228126639762c552ed0e11b6c2adaeb911260e8af9d202d0f95ec8fd52976ded),
  (18, false, 0xea7bee0cb655084300989aa3ab9ccad76193e5110d222b5f5bcd77eff785a960, false, 0x7dfa6168fe2a9bb2c51f29c952657ad90741ef44bc8edb70ed4e98b8f9e9295e)
]

private def secpPairCerts : List (ℕ × ℕ × Bool × ℕ × Bool × ℕ × ℕ × Bool × ℕ × Bool × ℕ) := [
  (1, 0, true, 0xfce0f0fc1bb3dbb5e368ea15309c17eeaf451993e0434ae49fe4959039aeeb37, false, 0x3284dde71559655a7992575ca455ee8f0c6122beb504441e98b3844622204e36, 1, true, 0x990418d84d45f61f60a56728f5a10317bdb3a05bda4425e3aee079f8a847a8d1, true, 0xd0dccc6a374f85c7cb5f1a6425bc6bb4a20c877ad1a9f143f0dd788060b640e4),
  (2, 1, true, 0x598ec453728e0ffe0ae2f5e174243cf58f2a3f2c83d2457b43036db568b11093, false, 0x350ae3b48047adacdeea49fb8a0b289a94f726801078408aba79631fa7a1b6ba, 2, true, 0x2a410a830399bcccd3f8b867bbadb95cb5a17786b4e7a0250dff50b7873a9a40, false, 0x46ff56067db77014a475505e0cce5270031af120d71cb2815308d0a174712702),
  (3, 1, true, 0xcad0d0112833c87bdb1ff9472f0f1eb5aed3118e35bacaa6465e79761176f3de, false, 0x57820b4c969cf838368ca38a830d8d26fcb83e816151a1f5611512499a8dfc74, 3, true, 0xbb4fa54ec3c90186ea2c368800021ae1a6385d31747a104e47b5505f76307b8b, true, 0x2ccef9496dc270f1a6308428a780587e97caa63c6109c3ed4d6b63373049c314),
  (4, 1, true, 0xd74ec70ff4377777092fe3e7622fd0b12c9e23cf9f8268732822c9c7757f357, false, 0x75a5f22e4f58c64d1cf8563017fa7c61729523dc4d5b9283e46488820436da74, 4, false, 0xce92af8df92923542360c16bde4581044118d2fc17bffac9edbe69ef302fd06, true, 0x1adcea1cf831b0ad1653e769d1a229091d0cc68d4b0328691b9caacc76e37c90),
  (5, 5, false, 0xb3051888e167002035bd181f7335266c4e05dbe2306957127ce086267c0afcd2, true, 0xacc61a1bb728af791fb0e2da69e2fb7e8e445c488d0ccbb5a26489628bb48941, 1, true, 0x38375c2b8764ebab2cc8c3d86737d81ea7d15c0f682a0d5391bca3dc36b606dc, true, 0x8edd0ea5a0f1f6c1bb03e66fa01c46307518a79090c4b5c7120cb59268cb7e2d),
  (6, 1, true, 0xa4c62ce46abe5f938c3f09744b0fbd463f30fa864117645cba4055df671e20d1, false, 0x3c42c33f82c253734c41727a5ca36606729a22338dbbde435ad1aeb42d51993d, 2, true, 0x20acd7ed891b29528fb0aa9f8c9e6d3556bd08d76e2560288ed998a98828a71a, false, 0x90bd40f704860bd873af72afc74764e3d35fc6c13543b46afa91036057bba4b6),
  (7, 6, false, 0xd2a8e4c56f5a0bdebba5b02dd4fef2986cfebe4e9fca5067eb894d4b69a99ebf, true, 0x28404a2eb631e0e1da55ed114b1a8898deb5e1a5fff3b72b4ef06116c12794fa, 2, true, 0x142bc6bcf75707820481bb734d15e2891e8379fd53551ab7cab946107da38424, false, 0xee39d62be401afe1494b85ce5fbc2199390660741bb2bcfc0fc680e64549ed39),
  (8, 7, true, 0x2708b63d142f3ccf5bf00219aec94eede81a61fee50f4d78d97f47f246129f2b, false, 0x1dee54522a9c596c5a4f1951c7715a4e0522b782e44db700fa8340bc18f36db, 2, false, 0x26e3759633771180a4d34932ddbd430acbfd98e97a73488592042ac675569f96, true, 0x817ea245c77a282935cdfcfe16c2b1096f9c4050cbb72a21c865bcb383a3ef0b),
  (9, 3, false, 0xecd594899d41ddaca4bd8f769f6434cd36f2a4768d0228140ba865b14750ddd0, true, 0x61f150103edf651414cdcf45ca3ad9190c09e00dabdde6633a8e8227e8b81e47, 2, false, 0x9d9e576335c903bc4c9dcb762e94734a7fc179f8085edb8e4c4175dc3155ee9f, true, 0x552568585c44b661f89312995cbaac4d0e9d7ac756d8b95e8b438ab61d8fa7e6),
  (10, 5, false, 0x1a9237fc8f620db5df93a06c357966b8501592920960f9a8ca22f2add13c080d, true, 0x9c20620961643b07b709a4898389b1803b437a0e9c418a03f99f1731dca80c9, 1, true, 0x6fbba4721aa1bdd9b3f7451ccb98f9c7a4c303b8e35b081ddee8e44f3b59905b, true, 0x3b4be117699b21d991931a3bdd9a7fa0742db1e406338a72453d7344c8ac6fce),
  (11, 1, true, 0xa272359eaae279c49612104379997cd5ebf61418a1569e1f2cb39b837d86d870, false, 0x50c74891c8a42546ee040dcc0e8ea0897fd5e0947f056800e36a8dbc60f16e02, 3, false, 0xd0ee9a88ba3e66dc5231039e8429dd1ee8b5022a56e86367d577668ddaf17c2, false, 0x12ee0b621aa96ab41072a792321ff10fdcb2076ff2aab7dac39c67217e419434),
  (12, 3, false, 0x15232ac6a083582bca620cefa0759e78404f1ecda7f853faf3d30075a18e0120, true, 0x3de0b216139da2394a977ae19bbf0908b63f4789ed6eefd85a092eed48a5661c, 1, false, 0x1201e5daeeed09b76bccb8522bd7a09ddd684ee5392166dae4729c86edd4bfa7, false, 0xc6eda413b80d738b2f0139483be9d0cd1809b3e34ad60b9992da747622777947),
  (13, 1, true, 0xfdc562912b090cba702f263d86c2b565e2b7863623a3b9fe7d119b418ce92d52, false, 0xd4a234d4e6cdbf4c24234d0eb579d8455f12ecfea24464f6c26b2d5034b52c60, 2, true, 0x93ad8535b8d558306ecdaa22801229206cb0b6514914ec50ca67279c0d3ee188, false, 0xce944ec6d5d2a5a9fe8c3431a4ffb8339054b665f7b9ac367891e3e9da516109),
  (14, 8, true, 0x81422ccb66d93ee5b00005d2736d44d98b9f704a4f024a0c625eda590432de21, false, 0xd861fb8c1aa250cb1d67f1da3d9d1177828bfce158d881144106607fb62bf125, 2, true, 0xd50ba95408c604a4432d6bad00ea9e3c507e433c98a1ba19490674e32142fc6e, false, 0xef0c75bd8b28062566cdded69ff66b3e8301c1c91bddf52c96469f3b37defbbc),
  (15, 5, false, 0x5295335534581ea2478b0c209bf238a2a5167f1047a2ec29c186e533ecf5a594, true, 0x6e42b48d4cd8ba6450160b19ff2fce619a4bd56900e2d37d0cd9fcb8a0e2696c, 9, false, 0xe2977d4da8d80c6621586dce1a3b6324edc958cbcd01bc427cb863d87ebe62e0, false, 0xaed9fa909130dcb416d405d37e860277c01c24857319b11bac2f94bf11685bc5),
  (16, 10, false, 0xbcbbe991678170383373e2a710a7c7770dc72eff2ba768489f610e2c50165b12, true, 0x50888983d862bb12a60348302b543b5641b1a73d15be37b24cb0ed1d58cc9356, 1, true, 0x3c81e87241d9451d286ddbe65b14d47234307b80ce74b8921af7d4935707549d, true, 0x1ef2f1d53517ba506dcb201f6e88dd0b80debb7a98c79a5f28d25db022757bc4),
  (17, 10, false, 0x88007174fcf7d22a22820a5f2aad07341e048df59774548443095e6ff41b929d, true, 0x359614265cc93deb72c65cf1e7689bfacb06d2712f893274a84757afa20d92d4, 2, true, 0x4f0200fcaa9636acb8bd1cbdc80b81ee32baa9ca2bec4f01bb0d716d7899d92c, false, 0x710110f4255e1affb595d65c44aeb2204f55f97561803bb94fe09770dfeae5b0),
  (18, 11, false, 0xd2a48c575afb01f185c8b93d168306cf4c9089a296e1988198ff7b2abe6253c9, true, 0xabfcd001376039443ce566612725ea3cab4831c65e195051903509f2f91c74ff, 1, false, 0x15802ef221c92a3147eead2e78b9b898304860bfb70cf9f82d1ea67ad911f620, false, 0xc0929855f377de8bdda17b2bb8f46705df39373bd350a15483987e273a153a5f),
  (19, 3, false, 0xc02707cb5546c5689e54ee8015deb5f7a5884a41e792e9e1c2c9f2e45c3ded95, true, 0x594f4c8226766ca0a6228a352c90404ca8fd973ce1b70c3fc45025554a9f6354, 9, false, 0x82ad3e3812b3f7e441a80c833aeb2bed06d38024bfa328cd1be27d0475f1f2d9, false, 0x83f8c35b9c9aa78389a5dc746e43bcc692c26ee39461c031d8eb70183fbe3e11),
  (20, 5, false, 0x861c14145192014b6294f8d4777f87ae4763536e05d8e241e0ea390a89c90b22, true, 0xd0223eef909221fbf922b5a1e7a83ffc7762eb57bbd0b8a90949a9310530ca82, 2, false, 0x9334b31bb4005dfca9eb180e84bf4c5f312fbe6967fa4a5b8c00696383d94fc0, true, 0x33b37147e5e8438776ff188a7be979b24bedf57238fa23bad739184347399ba0),
  (21, 11, false, 0xc2d9bfa7b46b8ccf264a4c76759d9197cbc4b977a7a534733fd2a6b12b779a47, true, 0xaeaee61bb8b1d4ef5d8ad03314e53d1a2e1ce9db705735822753e694db20196e, 1, false, 0x7a1820a9c398d00f83eab4ce599ea20421cd554457d2beb7fad2dbb6f92f8fc2, false, 0x3114e7b1bcc9894c925dca60112394c41dde271570aebc2bc0cee76f25acb42b),
  (22, 5, false, 0x2aed5176d0d8a5668de9d7f31959641e6307ea124b11a49bc7292af3875786d4, true, 0x1f70f2341bfbb980a3309b546933487779a0f61ad26be5c50e53b34a9f6c8e7f, 1, true, 0x6a7e614cdbe67ea41dad2cf9547adb3e90ceee64a8bfb53594c55fa966814871, true, 0x8a54bc669ac75af4e425b97c02edb16604a056007f50641268732a3b6d89f4b7),
  (23, 12, true, 0xfd9ed80568fc728cdc13eafba0fbf77a256f63995eddc412fd4fedd66eb8cbb1, false, 0x30e370b43d67078e05d4cf62acaeceed6dfac0db6c9cb55e9ee6fd8974cd7455, 1, true, 0xc2a35969da91e49612d70e32a2028053eb4aa9778c22e52a0131e1aad60e16b1, true, 0x2579dcde20b116618023fdbe7cdd86863016f20e98f788aa0636f4cbfa5cbb0e),
  (24, 3, false, 0xa4cf3ad024d54708330cc044967037d7d3f4d0fb264edc1cc00d0d81c2d73ff4, true, 0x12b818788fdd75a4f915805797b653a7ae4d1d035c1ad816383a002657caf654, 1, false, 0xeeef7a1ca313d3512ab330952f0e9635f208905ca979ebc0ffc84dd42ad1f2b9, false, 0xd9ce6a23ec95e67778c8b0a06d4ec2342861f168af59fa51262f2ffafe550c9c),
  (25, 3, false, 0xed5e610aadfc5ba84d02b1112ab5a69025a6a246ae7718f58c6b40c9c40e1fcd, true, 0x979c4c497f9f9221615abfde6ed6dfff8194ba961f787fa395ab83c2c174687, 9, false, 0x90d3b80d36834ba33bb6eb8e49cc202e47528f482d12ae578406a4cab708b1ce, false, 0xdd7caf94af8826ff2ba0ad7941efbc79b9b32772f8b45c503194f983b12b6ff1),
  (26, 3, false, 0x2fe315c0bec38909dfc7c21d3d953c9a7c48c9ba479ba50ee7c6222a23f85975, true, 0x1e8f8e4c73fabbe827c887fb43e00649ba0270e0a8bad4b6f3f96e0b529b5080, 1, true, 0x8ae8ad47e9e2812d4655693db6e215f86af092db542120331c4e0b04d09df0e7, true, 0x7ac165519e27906146326ccb192978294f195c962cc6813f77b986aca91acd03),
  (27, 3, false, 0x9ba287a71edb6589ede17dd3fec42dbfadf793650cbad31a30a0dc2b99c9189a, true, 0xa8fe8fcaf69142ff681af1a68c42208fef6c6a3c9a80683cfd442ecdc2fa6c3e, 9, false, 0xc8bf1c4734c69b833cd3d5d51391a36f939239f8d8067d17068eeda65a5f48f1, false, 0x3c6b79ee35e1c68de8acc31f607222baac0bd8f3cf31122043c53e5158c563b6),
  (28, 1, true, 0x7a06d40443e815cbb9a81c0276e043e7f5183aa6181c1c7881f3f9fb6ea3cd78, false, 0xfa80416c3d89aac0ff4109985e10ddc9ae34acd9d053566addab633f638a36e1, 2, false, 0x60b0521fae0a624feb4dd164ecea5a6037cb6c58fe368db426d663416ddfd635, true, 0x1acb245cfc1db1bfa00866f3e075926ea8f6787654b5e62743888d5a1c7c7d93),
  (29, 5, false, 0x2fade58987aa90870ae7ffe392d1161cf871cd57a5003520cbde4a2ee40a1105, true, 0x86349f455eaec4833e027c3061aee51f1c48c10838abcbb312c3bbddb9df48ef, 3, false, 0xced3fb67d86705e0ba9253d7af099e33aaecfe5b5c8df556c0397305a19621e0, false, 0xa8dae2262ef58fb8ad1f7dd2626dbdfde6e2e713f33f362e5132ab316368c9e0),
  (30, 1, true, 0x7ca06182fe8daf4d4104ec5b6c0d090242b6b9d08b9adbe055c8bd71d392ea2c, false, 0x410e170e7f66d7480b7f5e7b86d6fba511766810a58056ce39cb154fcc01b5fb, 3, true, 0x43fc0e03629316f4cf7ef82bf93a7c6576563ecb8f9437d985b83dd99fc07090, true, 0x762aa8794ea0ae91f923b5b94c20bf8ac19d14e6d438cf91b8dbaf81e675abd0),
  (31, 1, true, 0x670355b776b659446d7afe1cce5261517c87b5871d7c43d3f8e7e8a5b8fc9b98, false, 0x7df677fda8690079df5f041d9f7f4336d46d1e77a4dd949aae93c92fa96d6140, 11, true, 0xee7ef8afc4b091bc3f3f772668c5f8828592ccf7c88a26051798f3e9c7e2e5e6, true, 0x991f1a0e23d132309a2e0feccff7fa02238a7e049f3045356dbbd8b2293fec87),
  (32, 9, false, 0xa23ea08a89abeef79995b4de59346f8f54271389f84692c36de92095e7d395d8, true, 0x15098598dc12cf294ea5ac1eb5eeae9139f5cfd3d0ffdcfa7297a01dce1ee9df, 1, false, 0x83bd645dc4f073a0a96b8ceacfb5d5c340db2d4e68adcfae14b0e786b7465e98, false, 0x67d27ed836178874c2149eb2cefdfdcbb06c630fcb1f2626d2d3a43c8e1315e6),
  (33, 3, false, 0xdda3d3466d4659ea3d33a04fcb10fee5b8c6593aa32ccd87386fcd2381b8ea58, true, 0x7496e4e6fb73600c995ab52714406e75445005a3139275658cf64b6569a48f29, 2, false, 0xf19032678af6751aeea47c12b41bc829c636a09b4bf1549f42f64014f1c9572b, true, 0x97c6c926b1e0eebb3037505caca780964b5350f3e14092e5075e40dca887b280),
  (34, 1, true, 0x5122b0cdd5272833ae436c892b04549632d1aeed377f54b0288bfe7bdfc595c2, false, 0x9e2220398cdbe5d4c0a46d6a9b0fe0c1f82d9715a718b14bc54230e2a87b4044, 2, true, 0xe8ff83f93662be5c05de7cec0d56c94c835ed5b8fa3b6996d03890b74af31a1b, false, 0x2b729505731138d75b39182e8a6a78a095a2560dc6201beaaf2d6566700e034f),
  (35, 1, true, 0x6941f27c6634ede920ffd33dd4b3e4bd2777dee36c262e533e4deb40c8ff7d93, false, 0xb2f9059a044949f12e55338b65248ce6373eaf31f3d38fc8af78f3e52f6ed655, 4, false, 0x1e01ecc51f0102056565eed9bb9b14f1945f2691f034135938d430860fee4e3a, true, 0x61c80475411707b984c349f7bfdb498bf866201b0a1d85157017aa09847ee62a),
  (36, 1, true, 0x2e43b9c9fc48dd8f1118d261d8da6788ecf1858d3e33d842aa0f8b0f81a76ce2, false, 0x8af2a1f0dcdbac6beb87b6d1c08866faf3e667b3198af2f2d19ad2cc9db6da57, 9, true, 0x5f3737696d4a56b4b06bcf94e03e845a80b3013f719f7c2f83afd999f4d15008, true, 0x2da9cd972bd0850c62dad3380f4004bff789b7b02b7cee61926e4aed447cfeb),
  (37, 1, true, 0x7463eec7893cc4dde7aea81c9062842d2cd318447aa863bb9b5765b5e91e2819, false, 0x70a5dfd826fc7d8cae6631326756949c136755e7b6555537f6666fc8bbd6da6f, 11, true, 0xe95765d74b92ec6c4be218a99dc984fe2b7789f672e29a9b96c33479d563acee, true, 0xef33d018b6f37fc2309650c97a4ba08f2b4901b9c78b28bc604088df82de6e67),
  (38, 3, false, 0x878c977e923330b400a8b909f7fc069b2f1aa2e3afc68e68800652108c532bb5, true, 0x5d8706bb83801645e7cea932f0e23519b2438531f168db0187512adfdae09978, 11, true, 0x3351055f4e246b169e3298294328426aceb39abd978edc9b75e109a19dc9c0e8, true, 0xefb28b1d0cfa918811acddfa23873971fc25ceba4446a38066611356bef4db88),
  (39, 1, true, 0xefe92d051f4fab92649aa1540f459427cb68ebb9914bf586ae95bfcb920ecc87, false, 0x3cd0fd281a1b3e71d51a51d103f991ea6c02268abcef5819fe9ac72c8c24e481, 2, false, 0x352ce0ddb1f22f47f88565b3e73c24fe7b01a013a2a207db0c7a1d6484f7c331, true, 0xc48dfd10dd779dbc4aa6585ae9e7d3882cba1647fea76c0ee41875d70228cd9a),
  (40, 8, true, 0xb2bc1be2c4283d5dde2b8e82339fb89c8562c1b1cc1c56cb48d4e8fae174dfbb, false, 0x243b2fe22319ea3b385d80e85f6d95b1808ecce295697cdf82038e8f44851dc0, 2, true, 0x876b530148859e68faa091a4b47817687d6e37257b4c9e502cbee2a4fd279bda, false, 0x296c7c3a859b8c540ef6b00ef48451a5d75a3b7efd4d92c1449cd926f328791b),
  (41, 1, true, 0x134ae4d1b78d340e1a895caf7f33b5aebd341ad01443128d38db22096888d936, false, 0x7bc1fd0f2e469101737a033cf31729b9ce8027de39330ea30e0badcf92c2722e, 2, true, 0x4a2b051f6eb49cb1efd1528b99aa553dcd8bbf65e1ceccd9868efbdac5ee46e4, false, 0xe2bfe6f39b9432e47a68a07268c1bec0f8ef3bf155c9df8492f1fb6524993d30),
  (42, 3, false, 0x9ecbd0b4842b31273b42f190d4808bcc26053e8788e5c57a9771b8c699844d9d, true, 0x55c5b8d60547d9b19c737a247effabed32659900971565e22804b4a441bc45c8, 1, false, 0xb56902367168ad444a6fd4c1502f8973c00a9b8b4ce6b796ce5992be2f17c95a, false, 0x5f660328e182e95b7c715f9468899be32a2c1fa36ae7ed0b7668cc7e713cb7e4),
  (43, 3, false, 0x2b60406c4623254c819b4d4be3cc1ea43304a6b64ff34c299c56a3a3906f87bb, true, 0xf6f67e8d916614f281a73b87f18eb846b2a8a246c941374cb803dde3ae27e191, 1, true, 0xd6efc0c4558bc2e994d62bae25035f76135a368174ac7bd79e51e6e6fa024e8d, true, 0xa0c68a6efc878799debac84a73fbc9e9d9a3492c1192272332692b4ac905bc8c),
  (44, 9, false, 0x93c60e5be0420926aef5da874508105b2fc1f6d90427b96e47bfa8745e67f75, true, 0x1bef906ff604f5ae353b718ebf722eed55f79f39a4f13a13394e00b4657a2da3, 2, true, 0x7bfcc1866619904517078f44092768734a2bf57efc9d7992216043d8688f20ab, false, 0x5ab625326c45a499a0e620987677263a36ed40bfa555d06d548f06bee314557e),
  (45, 1, true, 0x4ed3bf9c699cbc4831e718632c4f81538f40a9722547d96a802ecab697c973d5, false, 0x10bbd4d97e4749f66dd68761ae6215f4746d0f4e0ff540797431c2e18fa42648, 3, true, 0x78639e7daa908ab35730114ebc7fbe0497ff13ba38f71172160449133005e581, true, 0x50a04c91a0e404597011400eb47b342941bd3843371a74903b9d8a77d8afded4),
  (46, 1, true, 0x1e1f3a8d7d43997a640868a79b303aecd8095644a89f387d1992db08d5e7c109, false, 0x95b528b9d657a90d517e669f93c6f49e57a27399088063a7b0485f32b99cac8d, 9, false, 0x33593f7fa92c017c551127e0488cd8183d01e4f610062d1ac08ce3fcf77fb4c7, false, 0xd3c740828a247ddff5ee23841d5b145a999e8a7bf4e22b9ec4e4415f7c5e1e44),
  (47, 1, true, 0x18fe20ca7f8840ab4dd17506fbf31215a695882b9b6dc4a5c5ed1f44c66e83f7, false, 0xf9503b0fc57ee4ed7605fdcd63320b2fe44503f14ba1721ebfe9ff3a154f26f0, 3, false, 0xa02a72d0bb244bf5dcef36e53d1fe11324be27f000d1bdea2680a6c7d297565b, false, 0x44a688389f7b0aed8d4e693b4fb1f0e3dcd0ecaac5eb36371f2f287edfc7a58c),
  (48, 1, true, 0x5ee3979dc9cf329e9257aac73fca0d1812df52aae163b5f893259cd908ac18fc, false, 0x7d1b6ccae8762602487f40198555a63203ebeff6e69ccc3a3bc478c1e0462e77, 2, true, 0x75c7592ff87a87d3d44e0083b7810393a4e730a4a78cbfdd2c6c4ddd2e68bfdf, false, 0xfed74fa5fd428d322bcc46564f1a729120b8e409c964e175f5131979229c56d0),
  (49, 3, false, 0xa04824e1babc2c1c90e14c9bd9ca1ab9ec89b49ca3a61c7cbdf259d25fbb33e4, true, 0xbde352c720dd106879f75d7991b6e6228b926fc3ab72c3bf203291ba17c5753a, 1, true, 0x51c3aacba55eca73f87aa76d1875c95cc1e0253d5afd9d9cfdad8a54a5d0004b, true, 0x310cc40e03c0994f09ac2b0056ce412a17fa688a12bf12db2c81d4c502516999),
  (50, 9, false, 0x9c5a43af2a946f8284ad1318c0d1eef78f39d4d0ea429240f39c92610e487d9f, true, 0xc39cf27739cf7a3edd523024fcb80691443fd52f82e58e549f1774836e533718, 1, true, 0x351bdd3656f2bf0cd933dc56ae633d8664e9927a7b13e90e0fb2786d779faa81, true, 0xd1c315d16ca340fc455298d509b9f1246e87654ad73bcb77e40dea1840e26403),
  (51, 3, false, 0x5d5dd66113b00c4710aa26ddd2bc4867f5efcb671aea591ec0f12557d1f71006, true, 0x9916b1461b0b80fbcc880186a1a961aec57afe86ed84313b3e40023477ea4031, 1, false, 0xaee960338ac0e91eaafbb7bcff7f82d5d7517ac9cad3a4ba335b73d11c91edf9, false, 0xb0c7078765b662a6ce4941c68acd9caf216b1c8e9983378f183da84ccddbd7ce),
  (52, 3, false, 0x27301ab4a2bc6ac72e22a6c01b74570f5a54fdae7e2f230f7c3c6e5846c34d36, true, 0x3159df47dadf35d818aa28d0ebbd80e0044e2f08c12b3dba023d39dc12a8de0d, 1, false, 0xe171866ba102aa9e3e03b37aa862175f268a28117982be756af4374d3e834899, false, 0x947b2b2003b36ff3c9582912c3248da2558c13d4e5d82333ddb038ade02d9a62),
  (53, 1, true, 0x5b57a79fe04dad44d59d8d347c3cf2b9e1c6728807ff67f24d82ad0f84157d09, false, 0xc34c7f44f87ef9476d0f15f12eb1832274217e7a95392dd0858fdeeed0adde4, 11, false, 0xd6d7b46d2bd92182ec05ca486bddcac9f366231660766672364b67074bd26606, false, 0x63ff9a0c8ff701b95da2d5db51621492aa8692eca6a1ace62680dfcbede81d3c),
  (54, 5, false, 0x1c0b6888198d96eebf8c25a0cdeab27d6d63d59e3e6bb8a1d4ed3044cdc93e69, true, 0x271423ec2169dd259404e52525e149a7e12f3e0ce5ad3d2d512e9f193149cbef, 1, true, 0x9f67a93ff861913088763675d679b1a69a5da39b6ea52fc71cebfc7f711509d8, true, 0x4140200d5cf6ed63e00238a26a11ed16c5975757c5b69b553b10c2e9938eb43b),
  (55, 11, false, 0xc66dfafabecc76a8ee417b3e3e58a8db62eb6a9f36b0d7cd41b8564f44322768, true, 0x63d417afec9856226335c0f80b5d5bf9726d6b3e9f3a33f22a8627e31e1caea1, 1, true, 0x422d7284acdf160b4fe865931936fc9639f36cdf41e5caaa1d075ae6aa6c1934, true, 0x8742384225c3aa3adb00e6d7f151631bf0b5c9af7516794fb75951d29302897b),
  (56, 13, true, 0xf1713d2394406910ee78e22c4ccf3957e36a7b846ff4d5c0f894ee5c31ec4046, false, 0xd193b0d028780ee41c3f8ba5f50a89c310fc6307c994e606775f144b654408f8, 1, true, 0xa5ff6baaf61b5e800ca8c8a8df431dde0495e7ff10c71e0eb601774f9e57c747, true, 0xbdddce7de4cbe71d3aa542c491f362d3578925bab847b4cdbfc341ccf5e3e71e),
  (57, 11, false, 0x83a0d60569a53783bba5bc9382b60f406ac4d12e71d853efcb79c6886f44e935, true, 0xaecd3522e8591716cee93f5b8accf2d7bf18887a5aff116a6545c3ac0563c908, 1, false, 0x53ab5aed249c949de5b075647a948239bd221eaa2f51f3d5ceb15a80f5046dd, false, 0x511592165c2f04197353af57516ca381f2be2ffd7cb58027e1fdf6eb68d0c7c9),
  (58, 5, false, 0x6c1f6749e21f47bc2bc662be7e356f46870d03d80beb01c1a0f6988a28357c4, true, 0xe1553555665eb0e25148f91495de4c62c363e94263de4ede7384359af720bc5, 1, false, 0xa6f117a69d26dea862498fa0112ca0998aa80ffbb57674eb5e70b3e4b6b2f999, false, 0x1ff4248856058b639c84a78eb432f01fcc87d70aca0f81e384a6129f28173894),
  (59, 5, false, 0x4e7e5e61b77680bf5c386ad35f53944c33d4e1c7aa8c12b7fae27a552c5cccac, true, 0xac2c137a095f44d04f2511aee19935e8686c27b3f0c52a182a58810ea1754863, 1, false, 0x6444a26c740b6fbaf45a93f032e96c09aa876933d2e9730fbb8b173556c3530a, false, 0x2236d3d5254e5bd5088ee03555766a1b516f9eda23b1ce31514c8a0e5e6b4633),
  (60, 1, true, 0xfbf6b959fafcbe405fdd74e460eca38192f2dff1fe64ee62a525e5b3c90f4d47, false, 0x8160b7a0f3375de78d64928f9c2714971dcf09e9f63f1835812cd95441b201ba, 2, false, 0x50735b656fbd169fc0fdc68cf06d577fdf2e4001663eebb937a6524cdabb6a6b, true, 0x3247511d6881cd2db85e2e28a182b16fd9a0366588688fd17b1a93da31c0114b),
  (61, 11, false, 0xd3b0f55139508562291ee1a1403ba45513f683cab70e152afc662c48f82543c5, true, 0xd3bd8028c27b8aba152514a1edc602c945946769eaf1b13b45caaa9f24b19fd3, 2, true, 0x9150d88e199685badc724421013a07a58a8cb0c2213bec1fd56f67bc183334a7, false, 0x11a09770dad9a448feba140cf27aa25f2a078fdeb214812a7eaf60bc13a9ddf5),
  (62, 11, false, 0xf6b988b41ab5483517c1aea782575deffeb8e6ecb3da782e4d6d5fea86267177, true, 0x63a9cf4fca8e0a9ea8bedec4aa922b3879882103839f4dc434787daf578df870, 3, false, 0xeebdf7e7a5ef74b536aaa53a97a2ebaaca16aea10fe8d848cdde512cf7794e37, false, 0xc9f706eefa3f234174d3351431aea8681e0c2ec42707d7a2460f64abde458bee),
  (63, 9, false, 0x7cb5d72141e6f7b435ad3c1b6674afb80c709ec0948deebac26754673ea5494a, true, 0x7a72f92038329b84e885526773e2f10ee991b2cb87c3bf9826c4bb9a87b9d1f1, 3, false, 0x1bae6aef54ba0354b50c921555fdd634d65a28841feb3fbbff2820a655fdb9ef, false, 0xc3738b6d1d1f90a5c4644cd32ede881f7b1dcd5b0799813ae6c350b992f4a58),
  (64, 9, false, 0xb10659f83b1d52ce6912d4ee3ed594e25180cadbb7d0895fa9c998321cd5c3a9, true, 0xb95fad1254ffab9401fa136652b52251d40053bf1646f9e9af59ca460e5b11c2, 3, false, 0x70db78a004e0ef6d84941d7d5c04e98c7a304191540359fd75792f5b354d0031, false, 0x6ece090792707ef7eceb6629a8f3ac5d1f4a133511f479f0d3d0ea9884b6abd7),
  (65, 14, false, 0xd29f475d9e4b4aea13ea21a229ec4f1007ca55c95a148981f0e26165798bfc7, true, 0xc358416f98dcc4d8aa114aa91d76fe2f3990ca5d7b2bd5e3c64da0619dc98424, 1, true, 0x1b90b996b22e3824c3be2c45c8486b654cbf1c072eb02a389f2d57caf127960c, true, 0x559dc8a3b75a2cdcb8b40e1902c5b54569fa54efabe9bf9395d74f7f6da05f4d),
  (66, 9, false, 0xe8b4e1d2cbba46ff7c67283dcfdfc0c183ded5844995977886bae74b5b79c300, true, 0x3187f4f0f1c3c1f639ab12021b8ed162eddc287debcadb12d69c300fa01a9244, 2, false, 0x7eb09f8fc1f09c0f66c1ea4ce39f200b8efcbb1d734c15d749dfa0d6a065e8da, true, 0x9bd42ec5e213d85948eab0f4c9bbfc53df2ba62ac55430e98828b0b82578bdc6),
  (67, 1, true, 0xb01ac7e0d2a6f792e23d98f95a77c87aa70eed2b33b968d69dfbe6c6c7b61df1, false, 0xe8d4df31807e9652b8113fc90cb7fa1b8fc72d1e66822820b87790febe45c82d, 9, true, 0xd2d1654810708a09edb8008ba673038aff5555cb34797cf02d07a3c0a87b818e, true, 0x143a881bcf6b530be9f6806935dc2576c609052bc928c684b25fccfa1a644f1e),
  (68, 15, true, 0x11e9f0b78cfd2bad3dd4273ca5595dfbb1cb1a40a7bda790d0a0d3b311bbfb76, false, 0x402df0d524b74be2454692a4a1260c5920140359ecfbfad2ae4e41fc36c110bb, 2, false, 0xdec521c1e7be865353a3137d41608739f073237cac2c0a44a41210ac345dd3ab, true, 0x7832f75ec7b03395646f2f904a9676e365bf5bdef54504964bee72e94fe6f47),
  (69, 1, true, 0xb76d9abb1a8fec4d706fd6edb53d1c28bbe0b20d5865410d9cdfdf0a75c920cf, false, 0x368d66c7ec2d5abcde171d93be41e97ab485227c517f12dd7b0f33387e8de6ba, 2, false, 0xe71781a3384032f40e5b22c926323af400fcd651122c791d2be0aa32ba1fcc31, true, 0x696f102fc5a39b00144a2b9d94651829b7e5ee67d7ab06e1fc5066ffb9cc12a1),
  (70, 6, false, 0x1af205b46c773323fd933e592f4e091ed472b002dbd4b865fc23a6dc01969a1a, true, 0x2c9a50e86028088241d3a705da10e70477d5b6b659f50c89016952c2053b82b2, 1, false, 0x10de092043a63c23b6b99e1cb3d227ff4ca06e37c8ae7fc55559e6b591567d1e, false, 0xa6f710fe59b08314d1e7ac7784b07c0baf477fb6c4c4337ac8e90a24bdc69b17),
  (71, 9, false, 0xe69baffe87ef801288a0b823f6563fec326b8ac3c071c9652635a7d7ed3baf92, true, 0xdda925fcb69902f4c2fc94404714efefcf4d733d2e255836435866bb6d091a13, 11, false, 0xbc3f9aa6d6b8c88cafad5f0d81bf0bd7a4b815a86f3f99e4997d7da52f9346a8, false, 0xbae6da667e2e8f3cae9a8b048e281ff5c4fe6590ec3495a3277e42112d3a8852),
  (72, 11, false, 0x86dae759a27556f03c845a911635a50dc4c428ff1222bfad73c92c5176f5960e, true, 0x96d8942a7428aa4b1cb2c855e3dd00d0505d0b32567162ca22d265e96345d165, 3, false, 0x27af82e89c7a22c825c9d930dd1c0e0e4ecc822a45db88cc80c3872eb1109201, false, 0xbeccb01e3c08489a20e18d5a411189a707190841fd2ce40e9cae4f13c2b03f05),
  (73, 3, false, 0x7e19033cdeaf97062e789448c22dd55a7f925b31ad7d1bcb4a25bde7526c9865, true, 0xf41ea51138401df7183bc679127bb9cdb488ade35548645c7016150dce23d814, 1, false, 0x9692c33956b4f47ce96e6718d5619887c945179eb30eab189bb2237da26fe1a6, false, 0xbd5ba636816da4f2738fcf7bf8ccceccf1a56cbe8625b9fc14951013023c0dd),
  (74, 1, true, 0x19d0aa80c69441ccfcbf2651872457f8256a98e734b3aba4402056cd81371586, false, 0xc67a1faf7b76d42ded876c6fa82abee9565bf126e4c6fd67d301956005d92f3e, 2, true, 0xf0ee9f197de69ed76af8e7c581c64ba3c60422eb89ba866adaed4fdb02125ca8, false, 0x926a05b962e029ee27954639911ba3744bd64dae17063a2e9d078a29726f57c),
  (75, 6, false, 0xc163e897c6859a1cb0b7af67e5b15dd5486a7accd485b94944e7f7b84ffe085f, true, 0x1c8431527f92c802b9d5f94fa8699a188fcf14ed6f5d14cfaf51b77935de2991, 2, true, 0x75728e3614ffe3f495050632a8afc2016f1e982b63531e898be83f87129d18f5, false, 0xe30988f220bb075f97a17ab3765e4d0c2b381d856579d656d606316bc2eef0cb),
  (76, 1, true, 0xdcc44b5a7e7873fbf24afec505e4f5ad9f2ada36b244842c306a65b64b75dbbd, false, 0x2ed5b9a7ddf0ae84e2d08a5661e555fb56db5de7c9c1be34eb7976c54c29bf13, 2, false, 0x24443ebe8a25d30689aa9c0cb3ce75d51630a76575df95a834075367f4308293, true, 0xdea857e46a5b0c5a95a1ea3caf61fe0a65ace13c082dedc3c81f8093ea408cb0),
  (77, 1, true, 0x805d9639fdc7ff139b4e3cee56c20435410e8033a131df4904359d97284dd5f8, false, 0x19fe3e586b920a2079078398561c922aff72308993c4fbddd77b94df07d07d0a, 3, false, 0xbe8d865800b1fca0f42593ca8c21ef1b8b1df4e988d742f043aa54767b0c8dbd, false, 0xa7b381d99ddfc0abcb7a122f453afed30e727a6fa935a84f99116b21dbdbdea9),
  (78, 10, false, 0xbb75bc744e15aa313936be73aedb91d33386ec505d18b6f01c49d71aa221abf0, true, 0xec47dec67bc797c5cbea37dbd3613becce4131afcc448efdf0ce5109aff1cbe0, 2, true, 0xebe57a97752ab96da6e4058eca3e3dd796c0bbb09d9d82de9ee9ca24a4168192, false, 0x5f384c28ac09bf1c6ca953bffffae65fbed86a310d453dc41f28be4347fb5b68),
  (79, 9, false, 0xde35c63561d5876dfb4476a95c493d78f36c26c6c1d8641c58bbd1dc09c3398a, true, 0x7a7f0ad0010b69f220d0afc4b5ba8efc1a3a22a832228347b57135f11cb8a6dc, 3, true, 0xbf723fcf09edb22de73892aac408b01af9607952f2811ef6c6f10812ea207b5d, true, 0xd238ac3e26c1f37a6b8cb372b2d09b3f0bfca8005ef8fe6a57b1035263017677),
  (80, 14, false, 0xdb9115ee15b14a9e63a1dc224026c94e7b5416b77c69d4ab106bc5c38a4d2826, true, 0x9b93821f4617ded50b90176643dff337c0b72ee5591d330934a9ef6919f04b3c, 1, true, 0x9dd058b329719960402a43aad1fe04cefaf010d3aa4a4d76506b85510ad82d17, true, 0x8c5945f9adbe01cdaad372c73d37036cea5c49ef9bce8b3dd0948e13fe3e224),
  (81, 6, false, 0x1aaaef3b91538290f2711d00def82f21f00fd0abc96da2f797c17351cad6a9f8, true, 0xb98558d50552d61197d496a73aff36468ed459f44ae472b1d9e551a74d137cd3, 1, true, 0x6afd1e53e262ec4a177eef05b6c85d84040e8c30b2ef9710f88f83975d87b20b, true, 0xc4352d87e1ac42b952d670a8f48bb5e2cfefbb962fe6182505d6d2352ffbbd1f),
  (82, 9, false, 0xf10f0ba3f37a1dffcffd3ff64b6a7ca8bede10bb734371ad8c8e6386c6e45cd6, true, 0xb29280dd60fc3faa6691c533e1ddeea20d5fbe7d0960fcd1a1d4bf15ec0b8c06, 1, false, 0xedd31c49e573cebf8288063d4dcd5e19d9b2ae1d8c91bc2b90b6a68e26ed72d8, false, 0x1ffa4a6261d68652d138aeaa5dc31262fbaee941b311e341614812daec62b7a1),
  (83, 3, false, 0x52cd3778c41ce5c386cebfbb03889dd93f230a188a0eea03b3f8b9d6c35edbc8, true, 0x55fd48efe91ff11b61081255c59c2c2668953b3d2feaa28072d832b7b8207ca8, 1, false, 0xcd5a432ccdf9e1f8c35ba7a2288561850f932734bb9ba3623b99a404980bfcb, false, 0xeb87ae957e00ffebd0b244070ea36a52566a085488ef03f6229b852d9d57647c),
  (84, 6, false, 0x17c2f18ad1e3234e0804bd9edcf4439937fa1af5a7674f72179e447f50b9f028, true, 0x7fcf607501163a1c03391384ecff07339e0281b08187782815ab3aa9db7e78fc, 1, true, 0xd1b5261fe9decdf1c4c364ffa23e8aa3fa34cea78f572fe5dde72793c4613d1f, true, 0xa547be9c35668fb0d0495742633a3fb1badb0f6829bf2ed93203d838ac4d2017),
  (85, 9, false, 0xb970bae9e6bb998ae2128ce124b748ff297b4d0ccd7e91a085337172684bcf3e, true, 0x78463de2a84a2f57808099916abb6add27d9b7b66ec0c19b7c9b3a9a9ec2906a, 1, true, 0x590a42847e5ee446274ede0aff97d4bc444399858e4896a9dd5313fc39c39a6b, true, 0xba7097acafb218523325b9b0f59a820384192b8eafcc5610bd57d9c696651af1),
  (86, 9, false, 0x9b603cef81842e054fdd22db23931eaec152a887425b862a507303278cb7fb49, true, 0x85921c09a4873a33e7427cdd60abff401460065b0b1b3fd15ee953a94276bfbe, 1, false, 0x593788b5610bd3f0f8bafbc972b9606f343f6ac52382ed36feb28e74a26a38a0, false, 0xc00903cf566a842761999d8c3eefd4a65886462e1b331ff12499766939d40a7d),
  (87, 14, false, 0x3ac035f89dd8a8e8cc7aba9f154c4034ce0ae21bd2d0dcf11796c1b500d832ea, true, 0x65bd1f158e9395e8c2b9be24a2d7f72fd71358e24d94f2b49b495b2802bc854d, 1, true, 0x6de388b6dd2e2ff1fd795b7b543925464214e09d7cedb429abc57358b5e04a3c, true, 0x1ec0df26db8304d480cab8491a5c27840099aec48886357f063316fdc37da3f6),
  (88, 3, false, 0x8a63dffe649a915a84eff50b62545864f5669d40258204739a6253a043925d98, true, 0x2ecc09747b069533c8fe583157e2a1b91112867dbc3e6fedc1393ac8b254360e, 9, false, 0x5915b9f9620d484760222355d2a5fdc4718b2fedcf836d99d9c22e1999fa5e04, false, 0x750c5255ad699dfb4fc7d7cb2a2c5bfcf3d6feed748f6f4f4eb61a45cb367158),
  (89, 9, false, 0x4bc3b50ad03051497a7c39884dced2c44474b18ee0c7fc6b8ba7b76755692737, true, 0x39303548df4ac2d19f421b334fded2d394348fc0294a7d182b1ff3626a5e3979, 1, true, 0xa2ba7036514e0ad6d63ba79a33c3cf258c1a6669334b5b30b368f7b311ad0951, true, 0x17d9f90ea43106f70133608c494557d8baa0ba86594ce9d062f5407020d72c97),
  (90, 5, false, 0x36d6e80268a336a868e637df2b03b59587a902a06e6206feba870376e3aff44b, true, 0xaaef407182baa4578ce0215b2343ab9bf2040fc81192ba3155d53ad3698fe460, 2, true, 0x56a06fe86cb7f6cf1a778ab024f8039d295c9c9d5ffeafc6d2de2a0a24034305, false, 0x8ddc97db9f562b653b6a5cd411602c1ff8de2199ee5b9c847968e16adca4ea91),
  (91, 3, false, 0x63f95d6d57b521f99e4049698c9eb0b13da6ce571369ce2ddcb45df2a3dbf739, true, 0x25cfb9777bc633f0eb5847aefa879b7d4b9ffac65063d8f4deab182899fed38b, 1, false, 0x92783211d34e3c1ace8eae5175fb649129d43b9b0810c65138bac294cf7c68b3, false, 0x4e6fc38471a35f3b89d8eb2b7444469c270bcfc9bdff51043dc9b340ee602481),
  (92, 1, true, 0xcc9ffccd2c8cce7133d0ded5cf5a8af2d1537d8495cd4cc2cd9330c864ed4a71, false, 0xc90715d4aae2b7670da000b42f345bfbd6c14fb295f7c7f59a3e3bcab36c52d6, 2, true, 0x7f877c92f57ecfbcfe97dfb85236ec3907e2696c61790f1c295e5026ab3d4744, false, 0x850ca0cedbb06b8d49a4e7faef9ce63f71398fabd38b3131a289c49c830cfadf),
  (93, 1, true, 0xcacfaf401cc48db19f5f39ff045a9a5649dde84e42ca4067b70d547a83a670ff, false, 0x2fe94c5cf037ab5f48a49622fc71071477ecbeb0c37e378cc1a93efa4cf50ca9, 2, true, 0x5c17e71f0f5aaf5af5fa9557778d1116b7803561d4d258c3269f97ac13748461, false, 0x47f222ca96512aee88433c871d99f5fbb657c2aa6109534395a1d8eb4e1b6e26),
  (94, 9, false, 0xcd45f83b793d118234da80138907ee1c6a14f74143230c78448e5025f54c6dec, true, 0x6ffd6faa63823e591ba414a7f53d081fc91b952911a92a0ad62ddb766734edc8, 1, false, 0xadb40ff19f9c537af01b8c01482d10c1da62d54faff5c575b90f037c0fefb5d3, false, 0xc2eac1958be0c5cafc25849c84ed281f03ea6400c4fb864f58739da208ea338f),
  (95, 1, true, 0xa63073578ae67473b0dbb22076867b5be7941220a0e9fa2348152ae5218b3398, false, 0x2987c8dfa06d165ef8a3a13efde5c6be57c099a15cf8faa3b70cd0800051e495, 3, false, 0x2ce6e21ac10023222d91c862e2c910b5929a79345e1ec7fd79c44182d56bc81c, false, 0xe97ce6f0ab6bebfe8347443417b47722f25c5dd5001af6bf7cb860800268933),
  (96, 3, false, 0x16ec8d3c351cd977a6495094eedc8eb9d02a5b8c65309a71ef6a38f02a432cfe, true, 0xc5ca494d56ee771ba40a5f61ec8360efcbb351e02a491406ab7f3f1d0ba607d1, 2, true, 0xfa77d0ad9cf53c22a0be2dfd76b4d5f5b1182994a792aa68e3efcbd547078eef, false, 0x785b56cde88e39d2264311e951eb2868144657af7b9b198e0c6c54019cef9d24),
  (97, 11, false, 0x91d57ef1d892000d50be2de55ca734798ec6e26941b9c7a800af84512ab82db0, true, 0x139a1b577b071451f739257961d399478e548e2006380f7498fd0ac67fa54584, 1, true, 0xdf7555b73c65b5ea6d194ca62f09e3e2ca7f17fc29e2a34b061c24fa7a038cd8, true, 0x9ff441ca34ea4065c68c432bcc9e7c3e91a394a3a6e614304248a24fa72a3f),
  (98, 11, false, 0x34e3728401e642a5d7c36058738b67821eef1b8ba14e63b9460c1842f6e1a05d, true, 0xcbf6f41ab8afb3afef97892d134d1b6accfd869709af8fc87495cfb86835125b, 3, false, 0x2ee2b6f5a4c4181cd80d9753e20c82f7022f7e19ddde7c51f7586dbe5cb89275, false, 0x6c952aec420d28b4289720a0ec5031e34e002dabbb3fcda41fcfc694413058c2),
  (99, 11, false, 0x8880bc790cbb5af45329154152f6c76410c719895dedd9dc07e4f7d6a4e621ae, true, 0x2b73b55fcf91b7139f647aa72e29821df0ce34994c13379dad1d4bebb67856fd, 1, true, 0xa48bbc2e53171493f1fac740f0855d66c799a10394dabeaf556c609778acea53, true, 0xbab06ae32cd945b8bfa80bf184ed75ff90a00102d5a44a209b5a25812f18eed8),
  (100, 3, false, 0x4acccc2e38dee0b93fe92d43c192db44426a6344ee6ddd3c53ba4b026631c789, true, 0x74210bdcc925c734f1bdb74c3be1830995818e1f692e410fc3bbf3f5161ae9d5, 1, true, 0x608b2fcd5575e2bbf9fb1781f99e049e382f6b798af7232330e0a76806b9d30, true, 0x5885acede28da70f7b9b12ac61451181744cd0044ce07827610e764297506a21),
  (101, 11, false, 0x930142d7bc78e55a07329311dcb51fcedc8a0f61f858e95efd1c6119038c1b35, true, 0x527b0728f562efaaa48df7030fb27074bf76752e68c7e358ecd34a10e77d1c6c, 1, false, 0xe4add568c1fb99584f4c1551b97b5b701074cde20ed356abbcd31997be045933, false, 0x40809d27dc8ffd57e1a2ec47a0826be758ec7ec2de65c61b31352c55dbcccf07),
  (102, 6, false, 0x6e83fc7a49a8117915383b32b7e10fa6059293e2d366fd212eeadbadc314d318, true, 0x39a4138fdf5a6e5249f0f58bef796ef5c6d3b275ed357cc36365257850a068cd, 1, true, 0x93e8aac695b08c76773b73595d28bad92e2234cbf12a980d5658a18a4b483bf3, true, 0x1d7e0942bfd280f2958bc99403c3af14500199726e6460d54f75f06b2cad3d71),
  (103, 14, false, 0xa282e33943344656be1dadaa82b772839828e729f927bdbb94c88fe84751558f, true, 0x4ecb1d947307d700a9dd5f322347a95f8fecef71f002574526973ab01efe6b68, 1, false, 0x5c48e6594fd67b22a8ef2b710b91d872c06a0e4ee1b047e4b9b662628e3fac3e, false, 0x6ad7dfc82908cde9aed67482c51e9fa880208872f58600876721f0bed15381c5),
  (104, 1, true, 0x50833bf308118354bd75cc1166e49f0bdb97a23eab8799b9b0f1c204cc7a6a77, false, 0x5df48050d2cd547ff4c78231ffb60567c97d996d159adcdccbd66ecb5ba27aab, 2, true, 0x52f5be92c007b92ea7c5e7d3cbf78749835db6dbbec06b0517840fd0f9703b03, false, 0x1922f9f9676bfd414110acb5d07d20d933a0f77c8f5ce21c229d8492f69af5c8),
  (105, 5, false, 0xfd475a5d32f9ff83230cf7c4b4f91d27d41a4a1976963a77218c9b133ffa3388, true, 0x3b643409e58c0b9e5fbadf3141228eb7b742ebf3cf1765f9a85294a5071036ee, 1, false, 0x274146e4d99adcd3bdd16eb8b4b2bd74888c74faaa7cc0cc3f214fbc8f400cac, false, 0xe15b131fa461076bbbdfdf1b1a7dec43c28d25506f69268270a5ff152b59627a),
  (106, 11, false, 0xb6a9ce40af833c418681fb3f10e99dfc2756c7a690678440f8d8aa3de1c1740e, true, 0xc3ca527016d9253197b5406c986d73f9b543dc36cbb89ddd8532219a16589844, 3, false, 0xaa8ba8463a65f225d5e6e0aa6b54e0230d7e389cdb4208028143554ccf6f6393, false, 0x17930f8e0fea3d930684c8fbb07aee8f66bb25ca64c05e070ba165325e2199b0),
  (107, 11, false, 0x5de79e115a499ea12fd0965cd6eea72acc982e9b89862c8d194125878c3f324e, true, 0x4eb258d989226a8d4711ec557badb7c66f9e45e471a49926fb93bdb367056bba, 1, false, 0xf3dce37b7daeedd233c7a5a4e813db50dc4fd9fb79fa4b30af4a8d4f911df1c2, false, 0xd8a9d4d72a18813bab2badf691e3f758b8f9726afc254af6c9f55b146c7dbe2e),
  (108, 3, false, 0x5c8038fce91e687b733ffa67f16ddcb135f93ad703f67841757d2debe4dfb7eb, true, 0x50ce01f029dd537469a4f2d485ba31004c0fac8c89bff997425be0542b5e8e2e, 2, false, 0x570736bc539c9681a7151507f2f5b5425cdc71de35fc0d83fc81832a03418c06, true, 0x18cb9a840ad52ca3a669d527f8b669b174396d02c08824c56592fb9769d8814a),
  (109, 5, false, 0x413a620cc21ab3a17bd0222d6be759f26bd4d0b25d4d1ebf5b9de82936bad1a5, true, 0xe9658f8d8cb5cff5526c1c924738ed083ec9f91acf52f9c0e39fa3ee633d1b57, 1, false, 0x17d2601b31a983849ce3a2e313230ab247064cd1d7eefba04586fbd04e723e68, false, 0xfa06cb6fc0e52046fd88604f5dec4acfde66b279214ae6efbf07f0aece977f7d),
  (110, 6, false, 0xb8994d0a73c371c9214524c4c9155b07755947a7d1697adac600f9a896f81eae, true, 0x60e6cd26feef294ec2561aa88a757739a4ef85191fccfaad9f7a87f0e77454, 1, true, 0x32d54ce9cd185c93396570b9aa6eaf6b7857388d77419f855e2858d0cfa5305e, true, 0xeec268d6cc4af159b905e3a2beae6c373dff0f449b8fb3a3be4cba6e9dbbd7b4),
  (111, 9, false, 0x78def998859ede02a402b266b3d30cff3363b083f185c6c19a1239c1532f3ddb, true, 0x5f7d4bcd6840317dbfb6b76649a87ec1861b2caa117f1f6331251cbe7e6b0496, 1, true, 0x50cd5839171fd2400c270c4eb9d6863739d3bbc1fd06cdc67ef2c1ff9eb57fe9, true, 0x609943ede22cc547bfb20143eccc41da7280fc77147e776767108e6974e986e9),
  (112, 3, false, 0x2bcf1f7c6a4d7c2840412f92f2cf69dfa8bcafb02e4e0b76b6f33a15ed7c9f4a, true, 0x1620ac9c2aee2ed91db83f25464e2ef1da7a64743a15014afd825d7a851a0b5, 2, true, 0xccd70ebe588121d9b2fd2fa3e52351a80ff08dde548e1844095cea727807ee0b, false, 0xbb5333f3ba4798f5564b9a4f31ab1cde6c481835314142b3bf336c1d5a1abd54),
  (113, 9, false, 0x46f8890b786a965909ff33459d0dba97c8d3415a2cf8f5a8198e6c88386e76b7, true, 0x54ebdc1e74e30a48c0bd1c7bbf07664721b3cd8b547b7d87da2e90e94521fea8, 1, true, 0x6b483093ed6193d26e62f8e5c66bd7c3655f59d9294fd32ce6288798d8892039, true, 0xe9ef2a38f845da6cd26308245a6d71e12d13dffe46ae1a16c3418db7d86a5b5a),
  (114, 9, false, 0xae3b18e27901694ae1e96d19cc38aa22c0e5d5533032f792e9d37134aa357f19, true, 0xeb664a00aa41f40a9c5ea9336f6db2a89cd4b72c59cb716836c432842fcb0553, 1, true, 0x68492760c0365419d74cd3e8a7eb48f218dafd3baf3017a5e1ab015ebe183097, true, 0x17639aa62aa7896edd2c72848515e8387a2c0d1721115fd883a40e075c85c468),
  (115, 16, false, 0x5111fa7c31db4b533fd31619f994e113be548eb0b585a348e1e2371625ddd1e2, true, 0xb1af200dc23c0bc80368ffb3be319ef8bd85c43bb3643af0135dbd32bd074504, 1, false, 0xf746b2d0afb5e62c7e7379e42b4ce546001ea87ac35f6637edc30fea22728669, false, 0xf10e57b36f1e8c3f5851c77d67948218ad373db4a3e46734d117957d383df9ed),
  (116, 3, false, 0x9762b2d1f4da8ec9e12ae45792df2b2b74bc57053bdf322bca77c95b8113ae8d, true, 0x63ecf1741a08a751a05b3e49ea025c3a9866868b92bf41980919f6c82fdbc5a5, 1, false, 0x2ed1065ac58a44c8ee4c91ab443366ae2030e431a28f2dbbc257d56e6cb49c67, false, 0x18af33c7c414fc73202bd9fe6f6823e9439c7ab9181dc41a65724e5661654b13),
  (117, 6, false, 0xb0a292ce23cd03c703ef790147d4d20bb7814b99a9f26a032d56c25ecf2fbc65, true, 0xe3ca42ebad6b0f6572b48a48a02657eb940d8a244c9002049befa48fc0ce2de5, 1, true, 0xb211684df0a4c0535ca8a929a3485d5c290213e85b5610e3674a78c8e1062db, true, 0xf9003f9ab4a34d00dd17a67fa0d7aa8ed26d1184ecb06c760b90d504e9a4f663),
  (118, 1, true, 0x93df358040b2861f957cac9d3a803148d2a3c194dadf89ac1a087a81ed09afa5, false, 0x4796736d3d65a58a7b051ce512e50fba5d0365345a27de1a13c813b1bd3e7f88, 9, false, 0x62eb37e9b6a2aeafd683682bf05752aa34fa89c8ce994c22b6f193cdc38550e8, false, 0x3ecf8fb5e64ff4fae6abcfb66eb2cb7086fa3bcc22e8387835ea537af12280a5),
  (119, 11, false, 0x3ecae62ecdd51e0b877a97fd8287071f815b86dd9aecdaf4bb68a36271630d2, true, 0xc89de34cc1bdf6e7edc88561ebc810db5c08d5c78525dd3e7e26d6e0e48a3975, 1, false, 0x606fd6313bf0c587357b6ac71b8298b65c8e6539e4be310a89b7dbd4c37cef18, false, 0x46896f12329d012074fc6639fb1a888fc501106dd025add2b5afb2893555cec7),
  (120, 3, false, 0xa99dc9601569995bbcec42e382dd82325ac353052e3996a652dbfcbd571f2a2c, true, 0xfc8dd9c2c162e4bca8670405956d6b479bb3c4eb13f0164c789bdd3284efdd8a, 1, true, 0x1d6050e9e1a1f46954e37833f88c55940c45b16dff8ae3a6b185b43be49e48f4, true, 0x1548540d22cd5099b11128b44985a791237c3aea2cdffcef85b60e40d1c58502),
  (121, 1, true, 0xca27c6d9535a281efb99954958dbf68d10412a3313593dd580b7b5c41dda657, false, 0x39bf0aa2e4b76c423f315a6aeba906d4d727687860a2063ed4b63635837aaf5e, 2, true, 0xd43e41b7e218ec3cc6c4520e5270e328a0b42733fc714190212264d2f22f083f, false, 0xe4d0c204aedb417aa855297449f428b05ed8e10a0a922ba19fa031e6c6b03564),
  (122, 11, false, 0x3b67ce72decc06542d2dae391ab98f8aef4d42e16bfc4b5a06a72d6bef77d1a, true, 0xc2ea5c439686c5955f885ee577b2efcaa89ca939b7a90d44e289c73329c8c901, 1, false, 0x1362c546d04de354638f6af25b7252aa7a0e767defc147952196148bdcb8c10f, false, 0x6caa19a66258b55192dddde95798b292cd722d7794e073c35d1b5b2175f4a027),
  (123, 9, false, 0x1f035948cc1bd438f4878451f3168364a72e1277b221f497ab5fc99b3d216390, true, 0xc83eea30c6933923e458f82208d2d4209da2c49427d10e96f152744d1e085c7b, 1, true, 0xa17b367f94fa123b69d9e711526d2b293110de9da7ae317d5f03006735083eed, true, 0x81bc7b392f0134273cd260cd9dd784201f44383355781196de08e866bf8077c),
  (124, 3, false, 0xf36b858ec16831312328993f7a00750d315f8fbb7c401d515dfc6b05d6a4d0d8, true, 0xe7b9a51a6b46aab0146b8479d6008930c063d9bf292718d2ac2de12f6c44ce55, 2, true, 0x4118ae6f52dbe41022095d0ad8c06919aae8cee22f2c339d78dd47189dbcaa5b, false, 0xec12201fbe6c897290f2cdf6ce8038e51a8fa342139c8f7cacbc7006bd426214),
  (125, 14, false, 0x9d3d2d55800935e2c5a62d5ed490d06e2b84fb3e3b85f103e0bb75efbfb0cc02, true, 0x8988e8fea1c023aa950131821bab741e963635de3fb5ae544a6385d8f989c433, 1, false, 0xe6427bf8b41c9af07f3b0c2b6857e50cbed0e3eec7145558d0a773691ad7353a, false, 0x8c30995985888a2e76907925538a575be7abd5aad7bc47c06fd01cd4a75f9a66),
  (126, 14, false, 0x6d643ac75f88de89b7f1d8bbdda502e1faa7bc49d79e3b51fc2f87678116972c, true, 0x4c67a669ad4fe650426825208a43e856ee50773df0d5d80fafefa581fa33677e, 1, true, 0x27f4e2e5f9e58897adf9c12879099888495b22161dd36c2e49e9818ca13db714, true, 0xfca6ed77b2b345a80bcff9c7316619495cfd8d4a4a025ec930394543fd75bfde),
  (127, 3, false, 0x849cbd891f30868bb35d086d611e20284f08f078c9e4e304410efbd35da49501, true, 0xded4a49ca51318420cb4173b3ca923c50dd2195cca4f7627bae05eb0e5b6582f, 2, false, 0x3e266d6acdcd60bd36544e04e68ef81cc768d2d0b90151f777273258b745e46a, true, 0xc8a2189247b01f3c1d488846f564c23f203222f02ef4baced56b98905ff1859),
  (128, 9, false, 0xc2cf381eaea14b48892747ab04dfc6924c0b8a5f6e9e08246cdebef1245a680e, true, 0xd19fce2796fc20eb65ebbf0368e373c15b087937261178cb6f22592d9ccbfd33, 1, false, 0x4f5bd32778b4934cb751deea2f8fd33afd0a416d37a21bd7d6b7568feebb945e, false, 0xa6243646030254db2aa2293faa21ccb0997d6ebef0e7c8fbcaa0be9c047371c4),
  (129, 1, true, 0x75bf87a4add5839bf0cae4891714e6bdd496e8bc565d835204c8152bc9d8907a, false, 0xcc93395fcb2ec7405f668d1fb98faccc9c215e59be708287adef514e0f16403c, 9, false, 0xfd6f0859ceef95e02aa0169e5ee4e80a03475d953f3305051d2b9ab302674fd6, false, 0x2c46bf07f3b0fce62b7a651caea1423511ed7c529a33547d2581eafad9f4ceb7),
  (130, 11, false, 0x86da10d464d1790adb6d7019663113cea45a691f78bf2187bc7a4dd4d3d2da1b, true, 0x57e3c6f919a0b6af5d9c4aa0748b5736646947f9fa44a4004e00da4e73ad5f60, 1, true, 0x39dc1a8362e96e18ac6b25e54c8ad2d3c1f291cf58eca66de17fb413ec4e8d5f, true, 0x548583c4774d6dae3401ee486c42ad81da276f82a94501dc208bbb4199c55202),
  (131, 13, true, 0xdf79a644224c2113bbcc03627688ba0da89f50668575d11e38735b0e4bd49fb7, false, 0x375f672f5c2d0359ae82cc7bedd0d1130288ad67f7c6dffea0761f82501554f2, 11, false, 0xc15eb24c9413c0b00598a27e86f9fa405779c43f997fc77fd029ce6ae6659c95, false, 0xccd26160919e9f972c3dbbb04898022c9347508604cd64019714d604c746dca5),
  (132, 16, false, 0xca46422439aac9e2847db595d9cc3bfd67f4c29e25c09b88fbf78075d671fb25, true, 0xfe904b8ad7fb82373ce324a13540cc463f3992a1a6b46b34b8732dcf04c7be1a, 1, true, 0x2b98fc710e00dbba351bf73b7c2a7d54af26551e659e3408ca4ef54c4636caa1, true, 0xa351b2621f7125f1d641f54f9975e738ff0ace8ac4e73e7098910ae527b42499),
  (133, 5, false, 0x311d1a0979357c20ebc0ccfeeec92bd72980b2661d03417453335b638c5354a6, true, 0x641aa3f53a1769822d98797b28eb6e774d4d40568b7b77c8850b6fd3952a9ee1, 2, true, 0xc2e4095854342a2379636a3480303be054319c528ff97931d049c91ced0222ec, false, 0x181428127d8e5ad0eab14cc43990b02f17f72ce50d519fdee1bc47fec8cbfc44),
  (134, 3, false, 0x11dc3daa128806fa51f9282cd47193f8b146854d180addf9180f418446daf170, true, 0xea8ba775f82e64c5643de6a4b6e12e0833e5fbe2d9d3a7289dedcf42f91163e9, 1, false, 0x37ebb442cb440280cad9623bc26f6a83bcd275c151c79121af5e00f343320f5d, false, 0x5701e38dd81849e6e2f10df873151ac9b4bfbaa38d052e2ea4544ffb8fe0e6c7),
  (135, 9, false, 0xf8464812dfc36545f853dd2046bc638a34d838a8f123d32bc2d60103766cf565, true, 0x971d9e4b80e83ff5a2f4215c782a359bafafc69be958a076d85c172984285f2e, 2, false, 0x9f9fd2bbdb496f30d4257f156035f201edc2847207866e35cba09763ee3609cb, true, 0x5cf4f584fac5bd1935d8a78019ec80b49083352da719d01590d8170eec651812),
  (136, 5, false, 0xc4ed896679e5bfd22a5f903dd45bca5a6265d8112cb7120da15f9e003504aad5, true, 0x963a3c79f2c645b7464af63bcb3a7e6a8814ccc442046369a080f3f2a17a59c5, 1, true, 0x619551e9bdb81771a47bc7aea6e06e12c8d4a725c1bb643c80760b2d1413e3b4, true, 0x5af997bec88e99aeadf71772d5ec0c35d25fc3fad0086e42d2570f34b0ca836),
  (137, 5, false, 0x398500f48f71c494d2d813213ce04ecf3313144df1ca88c82cf4d99a5b61abbc, true, 0x832a2d95fe1c9a46297decac4ecf3c28ddac63afb63d1e46cf4000ceedfdbc7a, 1, true, 0x45aec69c2ecf00449f9fc122f2c16e02d4692b50a98a70ccd17a1fda60948cd, true, 0xf1dfc8d9218325cef53c663ea7005257a62c70e2d7dec01c3bb8adbde4467518),
  (138, 1, true, 0x932e7af4b602e19d5dca44d1f90d0eb791438854e8c6d523d38758e05cfc9f29, false, 0xed0db44a2dbe6f453743bb38feb3cb569212316db98c8c03cbc8f0a00fc979d0, 3, false, 0xbe6b451ad0ed47c087c11db26cc897495c3ce834dc881b2fc182c8a29b7fd744, false, 0x9f047d3e7b372de87f34199d4923b0da7d25b713608c277810f70342667028e2),
  (139, 9, false, 0xd7366a197cf883c42b9cbc32751ad4b15fbf956f8c07791153d1395277e89f00, true, 0xb032e1af9f5a7213e522b74ec8bbd70319c238395a608c0232f4df9d31342e7f, 1, false, 0x377713118e1449823ed83bb7c5d9aa51758e8bf7019486c01d74352c8b9bcf21, false, 0xae4741444045bb31c691eccc86287b6d2811d073f7342dc6da4e6001f128dc24),
  (140, 1, true, 0x90cd774a99dd5b833f094bff2f9e2cdb48a219cbf558b5dd1891b29ff045224d, false, 0xf890d00e46d5a8be2034187b524127b5b57e03b21789a76f8952095a0f64df69, 3, true, 0x972f1665830c9f83dfba9b304ca50947ca3fde8311c2563372a40668ab0b0656, true, 0xa78a959ab02e8b6f95c5943e860d0f204f929741291c0955364d2b38398de941),
  (141, 9, false, 0x76566f81edc8885508cfd7ba033ebe0245f7db72b423482b1ffe93a53fdb1461, true, 0x7700174734d1874d96106250998817ffd52a0d2e1f54acd691e8609dfaf72f20, 1, false, 0xa09ff7e87958555d16c1915d867812918cf5e089fbe0e6f1d537ca6825f3cb13, false, 0xe8248a9a13825750637f374dafded913f747acb2629461bf17fbc3c71ddc8322),
  (142, 17, true, 0x6ebc26090cbdc8a35961a3b81a00136adaf15eb0c4e65718a87b068a28bcc95b, false, 0xf0db561ae2ae9ce7440ee593b1e4b39152446990bc16496b98853b0535cc909e, 1, false, 0x7c435255b503b7088f2dd684723ffdafba7a4a1589bd6071d59db3e49e4d7e68, false, 0xba6b5678d6df240a4635f29968f41eaf3b58c8953ea91d14ad2cb7a94cb0deba),
  (143, 9, false, 0xc5072f6826c083d0152c91589a8089f794f71c32a8c1cbb033e45415e93f78f0, true, 0x8880445096cae3412806479d618b019f02262ff0d92178187fb497ce08d23c99, 1, false, 0x1a33a1a34332e7445fd2d77555b8c13323fe3be49f8923cb95c9f56be88c32a8, false, 0xe1c3b05876c0ba35be32296e4a15a7c6634562c3066b7370fa2e49da485bf4aa),
  (144, 14, false, 0x10e153a63c7a9f93e7de2f485971651cba385e70ce25d64fd158ad5530061b5d, true, 0x1bd1eb130275153958c79ac2782451b56f2de4dc36f4e3ad37c4737f96baeb48, 2, true, 0x5850c39c195d0208787608a59736b604e5eb9c25136b3d87e516294d4ed7f3ca, false, 0xcbe4e2b82c2c3bf12753c10f130c06c09962c85f754721cde48a6226d7246d96),
  (145, 9, false, 0x8f17a59b7b743bf66fa1869d9adbb7444d6a29b05974de2fe2a178f56586f3a4, true, 0x198e133821cec50f4ebc30dea766c240efab5618a1c5e67a5a393e80607ceb7e, 1, false, 0x298eea1fdd55096c4d8f8a2bf18debe3eab0d600cfec474713870ed9625ce7b4, false, 0xb7398256ceeba8bf17eaf5b4f532041ad175647eb991301a32fc470f4302c406),
  (146, 13, true, 0x2186cde3ee1898110f566a0ff7ad2b45eddf242a624f131c30990caaebfde3fd, false, 0xeede69c797bbacded8701b7c2f06f6d754e9863029cca6f3a9f0e86b29856f3a, 1, false, 0xda94bf0d69eeb383621dc5cfa36b94a84760519aecf594997b3ba1603082c98e, false, 0xfd32ba53cadaf66c9d20891cbd433ffc57f27e08267c35fb000744ae83478bac),
  (147, 1, true, 0x4b9fcd4724c3e0266a01ee557fde64dc09f4b5c1c002b3808790b205df256438, false, 0x5fb418b1511b9c0ef5c3be3c692af8e70c2f8993c7211d5b28a5488c292d52b9, 2, false, 0x1c6ae5dd7a48d914058fda20f72c7c2941cd308aa1eb57f1f2d1794d4c0d9a9e, true, 0x2fd64fc61ddff823723b7c9958640fb9cf0dcea9352c0ea669d33e1a57cbe9f5),
  (148, 6, false, 0x2a9242496d88e276527224ed127bd6917e99f22a00ed4440263c2c3292bcc886, true, 0x19e67e6de8b875d1ea269ab37176b20dcc1310e675e993b6add683c599e84f78, 1, true, 0xcb2b3f8a3aec764de10d7fca2eb47c65dcf3f66a4461b3c62fca8c6be60912ad, true, 0xbd4a1056584903a9e3c76f6063a2f63fb80853fab36ebb4fbb82ed5118f9f328),
  (149, 14, false, 0xdc75a59ccad28149a99522cd9e70469ab9db86f70442c45c781939fbf6e2723d, true, 0xc0e6e95369f306b64eab35ad314a0edae508484d8f854d1d66ff5c1162a438f0, 2, true, 0x66f7b052a7435c16aed6d05e833edc8595ba20899f0139fb5754646af4a10cc5, false, 0x743ab91be7b244152bbf23b814655350e274cf0021e3f8e860f4ae45fb830ab4),
  (150, 1, true, 0x3c9487e723adf364a05f67bee62581d1b52d46c89cf57c8bbfd82a9e9abde679, false, 0x9911163b855d70afc8978c2d3c95345c31161b7a6fddff275f277afb950f5676, 3, false, 0x60335fdad9ab3fb3617f299d465e00c08154a2803e255ce082082d05093f6470, false, 0x96ff057932f3b05cefa7fecfa774242dfad4e28fa7c57d0ca9c209ceca6534bf),
  (151, 3, false, 0x1dd2e1855262d42cc005729e24d6ceefc9957c5a11dc663dee8e8fbf8dcc78fe, true, 0x99b7b2ec04ddfab893f9b4f3b7ed6821afc31656f783919effc0a0537b933b8d, 9, true, 0x7274c2d848fe444b66c1c5be321e626c56de85a32dc7b0ee178f5c2fa72f4367, true, 0x5589a2f7bac48dffcf6cb62da6cc548cd6eedfa6d5363ea9bf33dca666516562),
  (152, 9, false, 0x6e7c7c8f81e953e02efff84bbfb10f9642f9c6efd8e11409d99844d3d78d063c, true, 0x7fb9393f7900bcbc7918901059758e8dc67dcdfed1eda7eaf108c447f2c25ca0, 3, false, 0x927fa95b3b35c9e639e450b0f254cca2571c0f8d6ff0bdccb8cac847ba095b97, false, 0xeee3759650c53aa7e482d0db5f4913cb3126cedff3a57a93ee8f182b869ab68),
  (153, 1, true, 0xa485b6ebf668cf9f705ff11daa3bc16bad357ca4b2f30e44d8a3449c35117ae5, false, 0x2bd188bf15aad7b2f66c54b50179de9bdd44d1ba036ee2727809a68c41787a1d, 2, false, 0x1b462f9979717ce58653d053cd6ee50159850c5c25fc035981d1d762598e272b, true, 0x978e41bc22e8adc033fa2249d8723bd5708729ccf05b7d109094400aa86d92f7),
  (154, 1, true, 0x68d7c04e54865e105e429a5f2ee264442998f5b2ff435143bf492157cb4cbb0c, false, 0xbff291ad343c011753c535ff434d7a1d9e59a15bc4cbd7ea8f519536502ed653, 11, true, 0x1d7324b68d55e3d7b9c1a91ab376dbad52f8bedca9cd7837d4bdde9136836b4f, true, 0x7b33c8f24a8be50abaf3450c473b4c191e9df48979f65da5abb1e21333b95e0c),
  (155, 5, false, 0x45551909b4876cf275f584e2063aab9e915ea04deeba8020c8d72c1882a01cb8, true, 0x4b89d79034a3e3480193931c20ae97ebab595ba2eeabe7e2bff6620eae2c7f7c, 1, true, 0xdae1ebea4af9c3f3f777e5ca2e168544b3ae65cebf46accf7379fe7f1dcb0944, true, 0xc9473bebe9d4aa9aa27dc82e664fb5de9c8dfc0c31aa316070a06c571c1c12af),
  (156, 9, false, 0x84132612ad939b584d5c2f4793a33e9120bb28fd64a73f0f66e96ff8d6ca9c6a, true, 0x479ba4281fe8bfc6d566c43066f8d9d5e37a9c9ee3ff52d5774282a28d95135d, 1, false, 0xb8d4028a153a5929da7fd639c581228ab4736816f8034dbf0ecbdcc9682347ba, false, 0x9197be893bd95dc5e5db600ae8fc68593a70cb919ba32bb77fb983574782970d),
  (157, 3, false, 0x5c0999c7804fc6a0b044f683ec14a7638f3abeef76d114361f5705827b4f472d, true, 0x9125336b15df1875486b4387f8eaab23f841c4ddfb9a53251c6a2a1541e44ca3, 1, false, 0xc93a2fd2009d121cd7280b59ab2854357a6e8bb07d057fa5c9944c804d76941f, false, 0x9891630a541634606b2a155354fe9ea23dedea4fa9c3a9ade46c425b5e15942c),
  (158, 1, true, 0xae7eca846b9a28dafd241a98a1caef5fa3798372127699853e30972b7aa1a544, false, 0x11f5dbdd30550417d5f8c3292b5e99e02d1a6ba8e771844143f4d63e55444bb1, 9, true, 0x57034e2712481cc300546972534d9629038f140394c2005f52c45cc50d33cb66, true, 0x82f85cdf0e2135921c2044d3be84457501ad374485b72ff3bd0247d1be9945b2),
  (159, 9, false, 0x4f0c03e37b9cbf4574ee1944a0dd3cd3c105b800fc07287d01fb12d7c625ea99, true, 0x88b03b3627f200b23a7bdc7f02956c6e0fa6e475606f50e284eebc968bc55a03, 1, true, 0xc8c2724483bbe6b550f1808aad79d93727e0ede9f04e97c2cefaf37e7a6402de, true, 0xcf4b20af0eca87d2607c7ecedabace7129fad7f0a1e2c30fdc3b580bd1f58f74),
  (160, 11, false, 0x3158e2861153d7d63942a4e1989fee7b2f20f8761e2ba2867243fe04ba81df78, true, 0xfa1fd3d946f9aa09e98c51e26e7bfa83a4e6e44a18cd96636bbeaf98a9334c32, 1, false, 0x6b9b235ed558c7dc1914e6f89d4897efb6f6bbb4bac0300dcb98e361efdc82de, false, 0x45019d33d4fbebb3ad7a291f00f28bff5d2c1ffed5ad3661683aa153b5157e12),
  (161, 5, false, 0x8e3a32d8b1809b49c33de70369261450af7a8f2ead1478aa2cb5045de5164f91, true, 0xc686e501e515bbe1f03792378a8f4db946cf0b16ff8d8146f15eada15186c95b, 1, true, 0xb58cf7bc73f465da42e355892078679c771d797ec6cc354662223cb4cae32b47, true, 0x8d4194e539af6b3129b07ea085e0979b3b4018247bfda6f4ec0f2cc5d94e1659),
  (162, 8, true, 0x24a8ac189a819c9e2d64e95e2a3b2508a7b58c1b30c3a2b9f345375660aa6195, false, 0xc018ffe581da0c4fb28be3261c08d21a7045a3564aff0b6cb4ac1800a5756af2, 1, false, 0x99c06da216f2e868a747402a6cf5aa5f9399abcc8190c9aaa158967afe27d298, false, 0x8c2bea6905b494e5522adc8f7bc815e826ba8827e5e91d460cb5cea09f008d60),
  (163, 14, false, 0x836be3bcea4a15fe2be03fdcfed501400f244d911f7544acaadafda4f55451a4, true, 0x9a88a9556551c55b1ade43fec51de5e7cd9d5d33294c66814427c4db06c9d5fd, 3, true, 0x7ed162e3f51c3785dafa14253b58d573545e42ea430f32cb5743a68321104d57, true, 0x311917cf5a24a02b7b971e24889a87201e41d3df3857959c918f2d10c8f42692),
  (164, 5, false, 0x9a954842d133cbb052be51f310f04565886f536edbd670fa1f619c0f2b6e38f3, true, 0xb011bc9fa7c7f43df05c64b9a0f1ff5ed7df34e911ed93c86278eb864f80433c, 1, false, 0x77b0590c723bd32bea9f7e809ad952c882d91d2aa5af132dec9ca0bed708fcd3, false, 0x2a8b06c382878e8e45664bb086cac7d1f3e15bf6c45eb1c76ff38383dfae0),
  (165, 9, false, 0x11837630acd6107d5212cb55a86a11638faf97d7a8ec4466d37f27a034acb4ef, true, 0x52b9b57d47ceac3b860aac89501a08568ae10b1c86fdc1ec8abd1da5bc89cb4a, 2, false, 0xf34786ea2c87d76a0bfbbcae41249f6e88d147e0faa00568cadbdc03b5f221f8, true, 0x8b326b3135b7d4f43fa464d3039ca933fcdd18cd473ea5338a4203663654e38a),
  (166, 11, false, 0x512ed7034c4ad2fd6f338b227a0840bcd4e8f96c4827410f3b1803ce20db5b72, true, 0x90de28529c8c213ba4bb8a008d8fd60944152ea9d1caec52b4a4c16e3b09c799, 1, false, 0x99aa64b2b3c0b4ccc6a9d123a1e260d096a2f8e39806090797658d4a2ed69cc5, false, 0xc47d441224adc09926b537e389c36049fad225e645b7d7bd962116fe03f3a601),
  (167, 3, false, 0x477343d390aa7420abb316dc51955bc2997c5ac61f732d661bdec1640b8d8, true, 0xcc9aab30556775b83fa91841d98ae979e526ef47d666657ff7114fc130910ca2, 1, true, 0xa1a7e42a0b078b7babd6d47dad9ed74ae404cdd819d88cb6d9b54eea75717d6e, true, 0xd2c007e8f9567456269cdd75b861d7ee3fb84a17dd3c5832cb4f5a893c3badc),
  (168, 1, true, 0x93a8c05b73b38aa7bea1b3c2b77033d854f9f4e5ab6713539c740976e29d550b, false, 0x154a126d6bdc37ad44c5114a24cfcdd08559e8def1fed3e3ffaf0c385f078f0c, 3, false, 0x4b5cb725f925d932acc345fc5817c6364c18ec05e1b841682d93aee0002e9aa6, false, 0xfb68d5a6e114e1fec9407e7b3dfcbc2f35707bf1ecdb52aba2278c179b9b96cf),
  (169, 1, true, 0x1433837543357a5de3a8e9144ec419095135473e37e038d97d91ebeddf093c15, false, 0x395b9484104939003406ef126b53f279fe1ad3219ad5a133728af82653245f07, 3, true, 0x7c7205dc868f79d9b6b08c7383d78d924ed06eb66ff13c84fd6128bd5a1315ee, true, 0x574d6b649027c3719a6ec5e2ee9923b01a71e0c3d817756c2ca449c23e1b763d),
  (170, 5, false, 0x887c7c2d3917fdc0de782b3fa1ccc073f1bb07e6f17b7c1aee2f0f8768f00cd2, true, 0x24f8aa0718071a5b18297d7a45886790950d7564cee81e4735ab9a94ff845e9, 1, true, 0x817226a7e1f6b7e0edae219c69955f4dc3b5d2e4372facb3419f2c589c13e4e9, true, 0x4cfa1e1b4ebc140adce48fbc66de9e3d386f42cc68ccfd062d09d6aa7c50bf82),
  (171, 9, false, 0x149a94f078dce5a6cbbba25c5993ae83cafe23c9aec19d15b75f45e2c7d2fb14, true, 0x2e77a1450b59429069e2698629ea0ab4af91e9d07cce71e3db0b50742beb8b43, 1, false, 0x99dcf5ed45a948d1fd457280f0e210b36056002e67ad60558602b007c6eaaa7d, false, 0x55b9dc054a8bb349423163f4331da1be66833aca5630332f9c06404b24e4880b),
  (172, 3, false, 0x51f37ef3772d4b4f946c7641ca41dd7f79454d44bfc64e834566979505cded99, true, 0x317b22306a7016eb5505910227e3cbf736fb5c00c7d5ab77828b022138ce49d8, 2, false, 0x26ec02668d5bf3cc8fe6137babc1abdae51ffdb96c62c72aba7346e12911c8f3, true, 0xaebcc10ca5eb4baf40c00b977198e1e3fbd7813d1f9f1b22cd20e3e3491f1c67),
  (173, 1, true, 0x838702193a63bf1bbe18abed84821cb9fe5194c0be7b6923a87547fbacb5cd82, false, 0xa774ca1d1955fbc0b14ebecdb12f3f46cac05a09543b3be74e35e8cb5626c95d, 2, false, 0x3b57d4f37b45c20cb10ab251db5a68003c9538d56badffee666514d39f74aa2f, true, 0x9a48c30b239dc2b0771ad56720b14839c13007c215b67dc1885d67cc81201247),
  (174, 9, false, 0xf0fd10fd4dffa9ca169e1015c671b1cc6562ebd638c60615cfd88ad0b780d527, true, 0x46cbaf211e3688674ea9733fb3f1ffe68e9b1513c77d9794bbe3510e5c8d61a1, 2, true, 0x50949819d546f6ae3323f96e35182ccc302db745d642bf568f6e59fbec725c8e, false, 0x51cfaf5c08d8cfa1ad7c308b611cd6ada7bdd673cdb405779b309fb0cb34f9e5),
  (175, 3, false, 0xb8a02a80cc2dec094fec416ebaa472fa217502e2e073c3a035abd6ea82662ba9, true, 0x4dce975606230e64bbcd835742336bd43fb272365996141a677eef8010875008, 1, true, 0x3bf5ed39a2e2a5d34b9412b5b25b7552a5589441f21f3a3c3e5ecda3bd9fef48, true, 0x5f20d73f32d7cfa86dafc8aefc70b74e6cd62a5fafcade0bde60eccb15814705),
  (176, 3, false, 0xb69b0ac574b773dfa390d14640cc6d6e064720026b9534cd3dec253c5bef7282, true, 0x9c62628dcfd6594615c41e2d2f3493bd1aab0e97027ba938ef3cd0ed462ea0b8, 9, false, 0x3492fe926442cbe65d177a8eca78f71b617978c7d6ccc40959d666c23e17965, false, 0x359386d6d163cc8291edf53dc76ae9d3651f0f35a05f5f6543b5a4c7513403fa),
  (177, 11, false, 0x7b94812cce6150a08ef32a0058044ebcaba86bad082e9e067e9508bbb8de0050, true, 0xa967730feff1994e217388f9d334ace36bbc043bd1ca768dd12dfdede28f37f, 1, true, 0x443f9e0c7c2cb9232169b7514f5b8bc12963ac581c6a60620999de2fe0aab313, true, 0x7e5cfbe4b827b2bbc65d7431cb1c9a47038dc4e2bc9c144a3650fb9749b49907),
  (178, 1, true, 0x37876528f69d225712b6a47a91b635a26aed1c171bc9b9a8f61b0e1471940597, false, 0x45b73948bc27a374722956a69708be2fa5cf0d42b8a96084175eb049c69db90d, 2, false, 0x816f382ade8edf30f416c9feff080739a71c2194a190b7fccc1e7de3c4f5fe28, true, 0x751ba01523f01e8875f500db19e3755b86874b9d5fe6eb44daa75ff6659032bc),
  (179, 7, true, 0xae805d419f944c51136940ded6e6b9d6b90cb03cdd533aee24d526fddc46fd6, false, 0x18cabf9d5f71f7eff9fdbfc957b3aa80c2570be46c54100cd57551df5f7800e6, 1, false, 0x209c6fc25af4214e095940bba816e07e14527412c253b375ae274c94c3cd778c, false, 0xb834e0d1060ab39f5a0693905cf63cd29ed90498d2abe6088cee16e8825bba2c),
  (180, 7, true, 0xe8407074c7d21da3ab9f928a005fb45acb7b051d5fb8b28053507cb5a1a32cd4, false, 0xd2b3fe5bc8dbcbbc41b28c2e548f3666e95492db4fa65d681efc4acb86b9e493, 2, true, 0xf84edfa103566bab37d1a366d5979e306db6c53798d389ec1b13c29311e1a4d, false, 0x226d364cd2c5a7e7df7fe2fb2d7dcd9d5d34a4ce637577a5b54b8ee2bf926386),
  (181, 14, false, 0xc0e28c55d9283fb6e0bcd9c9ed9d71f54bb65a5d9d5ec4c752bcfec27bbcc7b3, true, 0x22b5aa927a24f426d658fa5b2699e49892de34524234a2c8794a873f94f0bf87, 1, true, 0xdcb1f889f7c63451b3b9a2a14025a80ff7f49951a57bb3e4e65f058b203ecbab, true, 0x64a6c8684bd3e720a7e42f9ca2292ad4b25031aff8689de37d1a4c5aaaae2a83),
  (182, 9, false, 0xb6b4da1771f3a3782a1d70bb62b5014fb698d33b53576f1feaaa85e5d3a8fc72, true, 0x2dded9f3d4b37c113f8e8e23d4b99ce2453c04abb746df50eb3297929b059ad5, 2, false, 0x3c6dc501264d16bcc1693398ca932a4fd6fa2b8b0bde2de7ec6699abae0f064a, true, 0x1093299744bd7bf949ee6515525d743a382b151861e775e22d9ed4be8168b044),
  (183, 18, true, 0xb4ae9396efa20103d207d980723f184856894de4d235cf1c09d4e40177ac0b2b, false, 0xa93ca1154f3f4a4cfa941bc7a23b674f0078aff169a37bf3d715a4926f7cd296, 1, true, 0xfc98b2b8bd5f5296d0d1eeb5430865cfac50a203ea313b0a14437b257b691970, true, 0x61d38c185a5f5ef424b14797383fbaec263e7d3701c02fbe0b76b6a0a96ace01),
  (184, 13, true, 0x3b815c6e41ced8644649315e624784fa82daccf03812f165e827e357e14c7a8f, false, 0xf714334e1a843a33c379554a069cebb48af78a16b9ea3253ebddaebaeb3a3733, 1, false, 0xb42931068a4902d638509f254f40c7c77e8806938fbe272492da3d2df4180dee, false, 0x1182565e47c1eb93ce15127d4d047ec299dd773fbd1cb018ab7c16c819c1ab70),
  (185, 1, true, 0xb13e05583a9610c9357093f72ba0c8bdd3791655183b990de9d14859612593f3, false, 0xd7ceb0ca89319054ad0c0377970725801e4207c41cb106d51fe5123c3e6a66d6, 3, true, 0x60e3a7d2aeb02ad520d7a7b94ab844875bbc632885d5a8889641a7aef1558de2, true, 0x63d2ced9a132b48b610274a9b6b49b105674178c24ef1ab88b228a095c531a3a),
  (186, 1, true, 0x7cd1a886e87b9216ab3d0cbe0127e62f08dd2a5cc1f590e143948b3ba51f8208, false, 0xa9a2842f1290bca638e6de83a380fb881f35ffc6f6ac0b4910dc2765716a2e9, 2, false, 0xf0d86d227643df460b534f464caf33e542227a589fe6e617c1c0699fb033b40a, true, 0xee83dca0ee9d43dc33977e514ee58ba538a5544dc0e65412fe5d0657b70338e),
  (187, 9, false, 0x911eb2c6cecee3fca629635f7fea0ba6dceba242d2b300af7eca036f34da6810, true, 0xa0ecc879a04eb5a1e9c4710544f145255f7d9c8eae2faced772a892666d14765, 1, true, 0x9ec64c8dd3357957cad09a7012b72aa6c6cb8ebcabec514309b3147841f2057f, true, 0xc7048f8dc05c9cbf32828f9a51b23ab2ddc7c5b0c2810005b1dbdb8b220a8728),
  (188, 7, true, 0xf905c137b4d231706aae45262ee5eaaed8a1e4861850597f202b240f52f35e4e, false, 0xb5e7f05d823b32969d54f55c703b871aaa8e2c310253ddf1be46caa4a5dcc892, 3, true, 0xa7b6734e29687a9ab59560f46fbc5284dfdbc2bad23b4985f6a30d9ae4b87399, true, 0xfa810d3e0c17b8d6a3b30c12cedfd5c2395038970d2b9ea1f490fc411a68db5e),
  (189, 3, false, 0xab5102dfb279481dc24c7f158ada595a5b061b26d3e62943ace81fc4f89e46eb, true, 0x4ba32b581061bab3a9c4f1cc03c692fe6f8275cd07727e3803aa69bc78d4b510, 19, true, 0x354c7cb7bef61fe93cbba09478589cf5af56cdc5db473d60f79b9f4aed08e8bd, false, 0x3bb7e429ea0ae9f436aaacce864d1eb34e501c32b7c28a8d444d7d79858e0545),
  (190, 11, false, 0x75b70072abb2d9067e1dc9d98e5ca4156983d93ff3b41d57461787781265f41, true, 0xec9f8cb9d08d4d595887ca901b318cd9302319217769e037565915e2d276dbbd, 2, false, 0xae4b059dca3600ecc0527df63b2cf273c9e202d0903c3c969224176de0307e63, true, 0xee840231f31649f51d49d2142ac1233e7d8de14bfae8623a34a152e3dfcd5579),
  (191, 1, true, 0x44ebf2e76fe287651e3702e35ebd0aad6e557ecc7d32475b835df19490608fd8, false, 0x8a0678795e06eae25a04a23f8213f7da17c9388d273e5dc1cb9f270503e000e1, 11, false, 0x205979b4f29761f21f5c4cdf024f1fc931934f110af8f28df85825fbb7f74cf8, false, 0x70684f74c8f87e0ab8ed018a1de5e984f1308a58837c53fa3b054bfaef46557c),
  (192, 1, true, 0xe7a28508ef9552cbb235ac534f72d4b70c4d19b29f589d33c03c00ab367dd5a3, false, 0x938de3dca7adede5c417cc2e14600b0ded83b8b8b26f0e8ecb50175cba1b7392, 2, false, 0x3fe0a776dd77c697158db2facc4198b1c23932517995d0652fcfdc68b446da1a, true, 0x160fb2d963f10ca75f4d867838a9bcc55139992b43ba8e4af0013baa8f0a76ec),
  (193, 11, false, 0x63b5f2ae367603468bd3fc7d33a263d6a7ac999296dc54b75875ba2d2ad33236, true, 0x4b997748e3ffe89947847cec156bd18a95c56a86576b0de3f10fc0988528cae5, 1, true, 0x5128b6be02f81cb40a75e02a351f310c8e56bc9df394d4ce97e21d748eb6ad46, true, 0x9fa314a20f94be8cf2a449ea5e1b699200f5e53583eeb22d8c1588e3b6367e9),
  (194, 3, false, 0xad29b8a23878f2120b511d7fe00e7f8e268688b33516caf6e9aa35a8510636d, true, 0xcb4009e08d2adc613722894cc2287052fc96a895c4eec8a2276c939000ab62fb, 19, false, 0x1d220930bf2ef47b8b802a916c81ac89beed13b8cf791e29896c30a0458969e, true, 0x91c7d7c037f5da71a2adcfef5d4c9d75e38d6f6f764882cbe81fac9a3799ffd),
  (195, 3, false, 0x80485822cad890a069bdaf8864f7f86554cdbd304a367e98775bf76ade390973, true, 0x841ce8372b6a2826a66a70c2ba5540d803bb972794a4a239e0b3ac627ca0c8a0, 2, true, 0x9689005e60380884eebf95aa0a4a59a87f81f0602be9ec85e545d29b60e81b26, false, 0xd6be32ee7c84a37c78d9f78e3ed3696cc95fbe24a4fca9aa6ddcdd8131b1efef),
  (196, 20, false, 0xe782e58a9223486618d6eebbf054822530bd14ffffe393494312a5cfd2b01e49, true, 0x68bbff41a51da31fb3cf652851eda41db7c3160949c681aff9dbbf87dac8cc27, 2, true, 0x79ca61361ec5da241ca7f6e0ec7232f1246e95dc3b6c50afc5aca22e12dcee01, false, 0x71d69add52f666397b4351b3d379dc61dd446f3c8774810735a59d52fc4915c2),
  (197, 1, true, 0x26237c133ade08420d39ee155295cb0b9cd8169fb058d856b1b7b940f53aa967, false, 0x7ee765b9f0ef1747db8ea419623f95072a90cb740205088f511c53772b37e953, 2, false, 0x167df216ffbda3c56b4657de5cfac5128a6375d6fb5216c9eec7c2c6501e1650, true, 0x6f8607ce5f7f8739d1c912281ef3ad7a9d806d946fe02cacf554c6babd94a1c),
  (198, 3, false, 0xa4c0ddc0e494edfcec16a508cb070cb46aba34955cc6ee35d09e99efbbeca37c, true, 0x2c22e05421477bf847705bb5ddb589dcb333caf67cda23b371d4d6ab74703a86, 5, false, 0x558157daf7845b3176d4fe043de95a50ad92fb38f9c698a978054c66878c3cae, false, 0x20ce17d756c3d63009bf24a1bf15fea70b33e9f9c672cfdac4661aafbd259f14),
  (199, 1, true, 0x871376d30b6d73adbaa7199c7e605ecfb59bdad4349473e382cf4db1af1ec486, false, 0x60dee9e26c69e43a867ddd626687db2754a3aadda23a8f7f102d97f6b4f53b94, 2, false, 0xe0f345260ab04784384af70e93a10860957c22178e352af5ef42818e049ee706, true, 0x77ffa4bd2f3889cb3111f708dd8c40b53935505e16e187b27a175e8fff2dc20e),
  (200, 3, false, 0x970cb7fbe4662b226026868d95e151088f9b5453962191d160bc50c520c5f1bb, true, 0xf37009f53c8bbe79d5ea2f906132d34f069980b81d47b3d884bae35d65233420, 1, true, 0xfb4201469eb8de46071c312920ba8159d93ae6b0d08276a5741af5ef62094e8, true, 0xbba34e49a4a9fe4d710b8fcc33666cc91db3dc0de6b5ccd2bbeef5d45f822c5f),
  (201, 9, false, 0xf6779e5300fd29a4b21054f60937e4507775687b33ed5ccad6c31874af78569e, true, 0x7bcddb79dd1f8e1dfa1fea2b07159124825440228a746a3f4a77864845cd2fe1, 1, true, 0x5669ae7748ea839dac595696f4d488cd01307ad3d66e448639dfbaa074dfb058, true, 0x5496acb3769b228b5b7df521f334ab19e4feefff13cdb5b9c550a17846d95fc0),
  (202, 10, false, 0xec3710165193ce8ade5096ac63b4fc6d3de4aae05e1aab776678e72e3ea1eacf, true, 0xac688e3872fd0716d1cd6cf4f7e9de34db63af4e5ce51b83479c64737b0580fb, 1, false, 0xbb4bf5b086d3c0e2a92444761d28db97bb59010562e9b548831de0e149742061, false, 0xa77d269bea8d041f7b823ebb28e9925bd5c718f8138cbeff487d07d7eb3fed4),
  (203, 9, false, 0x780151eb0e1135c513087000d64af46164bfd08ca55115a73ce7afd661659368, true, 0x1ad48ee1ea75c9786c31e2b80f7cfda39dcf6f8a3456a9767002881992299212, 1, false, 0x443775b99f24ad695e4c9cb536ba48eadddfd350087edb10feb0d8f45620731c, false, 0x9ce4c8b5a5e4a809be40c60925fa8cff4299b3f34fe2d4aa1a4346f74d0e5ca8),
  (204, 10, false, 0x2282230d6e1f9e7ffc784a976af9c86c71689c5782fcdd2db634e6cfb1711ad8, true, 0x92d2c6cabf2054e89a1a07944c98b5e865343023711829dd3355b1b2b144048b, 2, false, 0x66dea43279f751b4f3b8d0308fe4a2ce4c6347cc88a23d5ece6852da36f118b1, true, 0xfde1575edb4dcc7fea8fbaf2b502b144ad4e4059cb7cb7895b193c13651cc226),
  (205, 1, true, 0x97cb50db0d1fe24db0a6f05e0837e2bed0b90d56bac431323c911be6a3b06077, false, 0x3081cdc04393a7be6e932e826b3949ec39f785c6adbb3b8a4e8d4d3a0d212f5c, 3, true, 0x1e9c8df6412a31e41f1ad5947c4038d9a63add207def0e9881a0d88e1dd83d86, true, 0x7638b7c9d0e350d8e3d0ae67697edcbb71245d335c8ca3e3baef006389538867),
  (206, 6, false, 0xa2cad59f437983e3bd17e8292d7bcaa39f0ffbe632cd4fa44462b26a9244678d, true, 0x74545af0e96b62cc0ba6ec2359558ab2146904d521750776da30d7ba11e7634e, 1, false, 0xc6c53b5493c4df86ee30527fa6c528cbc110f4c95934cc606265a984df0f6f14, false, 0xbff6f6a7aebd2b071e9990adcf3a9401c1cef8f4e4a4104454a0c3e0a1da9e96),
  (207, 7, true, 0xe7017d80927195848a638b8eea1049f367764bf07035dac220e9abee96547a57, false, 0x209ced005c61f0087e0bc1b3ac5e4afd15c8849c1f6851c1b61b37df098f3be4, 1, false, 0x86794a3025a6ac3c381193880310b23098fcf6059b68e0c6c56fbfc3fa24f351, false, 0xb1027f169bef1052cf3fa306458f3c110e97d432a7fd38956e2be45af949057b),
  (208, 14, false, 0xf2cc71b73969c95db821dcf9905fafe987727327befd5758f8392ef426f8f183, true, 0x55513a4c03f8fc394001d91a916c5f126c5da6565204db6fce62ccf2a21c0979, 1, true, 0xdd5887fb968266ad093d5160ff935a0bc03b37a815e528b65252049d13c72edc, true, 0x5e2612ea5b16d1991afd1967ecc79bf90d13fc6b8a96b1c08535a21663ded49f),
  (209, 1, true, 0xabbbf3bf3f9dfc85087ea860ab43c5b203fce1a1e73ca7251755ca058347eb3, false, 0x857e0efd10afcc190fe74a2a547213ed116dd5a2e5bb8004e74ee0e093c308fc, 3, false, 0x71ab07812f7c6718add8d16e36246c6267c5adecb4436a99b095227449b5ba3, false, 0x52a0efdb6f05c78a0dcb52ac940994cd4d1d16d2827ae53b66ecc3b62a4a6201),
  (210, 1, true, 0x70b220c07fb7bbacaab703c7f1957a0fa8116a74e2aba4ab6b7f7b2cbfd6af0d, false, 0x58f1a3d0151a55f65551db3810bf86aee3a141c7b852856ddc3e6609f6a5372e, 2, false, 0xb4e00858b4eace7bf7acda3a4036c91e20649020711a5d83436b9893db2176aa, true, 0x7f3c99f884da3e78ff1c0698725f051fe86a073cbe2863a6b0f7b21a4c5def3f),
  (211, 9, false, 0x32def51ad16963bfc8bcc92443d378cf67292a46277751eae79cc9580d402ab, true, 0x6c2a1e45baceafcdddee3c4c925c2beb76eb3c65c49abb4da0dac432c30e0166, 2, false, 0xc187679ac67e73aceaf83f20f82a81bcfaed6688c23359ce57d88ea75af23c9e, true, 0xdf7431cb3f5dbaec96a729079b737ca11dd8ec4b176ea818816558af42e17eda),
  (212, 11, false, 0x8241424f71b5b7c73983e0e2389854d51fbd78631e4658ccb6de4f402b45c819, true, 0xf81b36f6b6da216c78826091fee7ffe7c55110f37e5b0b43aa24dc082ec2e0f9, 3, true, 0x581144ad5f4aafb7fa994bd5c858e9f601475769cccce4e87e6dab1e4c7a706c, true, 0xdda34b47ce70ed14c949299591ec97e69da7402baabc9a05d1703c848c455d7e),
  (213, 6, false, 0xe3e31f8178e4b1050f1c5e64b58b3bc120fb343a2edae6a590f1b2b1972291e8, true, 0x1db9b818b224cee495cbb131b332fe406ff658ee66bdf14ca1507576e5ede6f5, 1, false, 0xdcd51cd1b359d7f504bb8f908dd61ddd42f3efc9af9c25752699e5bca656fbf4, false, 0xfb7cdafc8bc6a55312e91ede03a27de8fa2a42b09897dc08a8643a021df1364b),
  (214, 3, false, 0x7cc5b87dfd5de9ace6810ad4750c6b4705c02ffacb99f174c11aaeeb27bc8b82, true, 0x386954b752e778976e39768e1fcaca6e4b2953d371f4c8dabf68280ea72caa2b, 1, true, 0xd8e24d5fc34362447a369608079aa94412d014e99faee831c256454f5e3fe52d, true, 0x9bcd00e306cbdde19687785d21c19ed9aafa9b47049485a69793484fed870d36),
  (215, 9, false, 0xca8cee5f0ae8660255af414cbbd3140aac70dd84b07dfc8f6294c619a440a6e8, true, 0xf208f3ede5da95826bf667a0c9223ac733f04db255b8ed133c874c148319d05e, 1, true, 0xed9de36795ec8fde43723cd31b43286f6dd1b3810616312dc55694d060fa832d, true, 0x247723c9d5ca40e72f0926e88b89ce3cd62456412f5c2d363c046374c2ce4f61),
  (216, 1, true, 0x327721187e2c2c7cf1e87ab904e9dd0b652e5147120ee2a7797a7acb4d5ddf54, false, 0x95d57901eff9b13933df7c9cf867f645bbaaaa21e2387088c1d3cadd1b6bd689, 3, false, 0xb7987e37b8d3468a0358791a7a91ad0c378620b3850f1853f33ed4c8b4c7c2fc, false, 0x5982c66e4164584c3dad97486bb297fdf654d340068b9ad1ae2d42f7060bfd3f),
  (217, 13, true, 0xec4f5dbb88aea3e54673ed03c4f31a8299acb3a3d8eabf10619f7e98c6c2b623, false, 0x665c4567d8dab16576bf95197237b697555ad2377809a7ec0dadb3b9498505cb, 1, true, 0x60d4681da9f53adedc4339672c6e4a94120d0d14959b7d43a7903ec079ea2614, true, 0xd1590e4287174c2b191d834f0fe302fe70de0fb536cc8b1d74b8935afdb88771),
  (218, 11, false, 0x8c7ea40faeef01453312ec72f7ffa0614fe10cb7cf1d023d087db3110d1e1b6a, true, 0x529c034d3ce111aed2fb35a6fbc0e4b1600b9f1d950d890981e986d4053371c5, 1, true, 0xf3a4f6b8973793d2806bf42860d2e21604184b99be302e9855f9b871b51098e5, true, 0xc77eac7a37488e1d1579ca2eb392b9f7eed7f8385ddaf5c096237411e9923f54),
  (219, 1, true, 0xd01a2479ecaa38e3e385aacfbc91273f6f4f8adea7b5ecbdf7c49eb74c59ebf0, false, 0xdb67df680c81c3f1261f0c7c085aa8a58e2945be38ef987d1aa23312abe55949, 3, false, 0xa3d170fc1c78a24854ca43e1afd9f6a9aafd9b3d70d6bc59a6d3f9d7f5a97085, false, 0x26a3df0449c754c2d53f4739d7293697899e34ba3982b48ab4b50f276ace58ad),
  (220, 1, true, 0xe7479cbd915679c2f722dbf31c1d8d61cec48adec3fc69f3dda7a2c100550dbc, false, 0x1f0c8627eb9c009a773a7f2485db6393e9ee23c4f604acae0f247ca328fcac1, 2, false, 0x17e75d8e9046ab89cfcba8499fcc2a38010fd3570dc10c85f24d0304fdb2c9a6, true, 0x20f7519c0f14e10abb557daec9e8bc141b1c47129fc44b9e0d586df9ec8850e7),
  (221, 6, false, 0xc8916187ef7caddeec23faa6d0bf2899c620ccf007c91457c7b3f11e0f8f39a, true, 0x55e515afd4e2d72eb9caaee4f24b32d457814bbfe00fe0748a27c74517e4ef28, 3, true, 0x59da08eccf86fca534a436012354da949beefb7f4169c9666856dbf8f1048c0, true, 0xf8ce0ab9baa824215ee9e3097b8651dec904d2144cfff3c15fef8e18d8eaefe7),
  (222, 1, true, 0x4e8382f27cf6bf6e28b18359394ae8a98e74cdc8b1e825986ffaeb0342eec735, false, 0x18c31e6d6be8dd850d4dcd49c2ec8b9c72ae99b8121cec7462b4ac452d02b372, 2, false, 0xf17a4b3ef6d4b08a61db61f9cc0324ff876bf064900d3301666f952cf66f2f25, true, 0x6de4f88de385be1b528a8238f7d13a2ea8ffd8b714b6f6c66436db71c0fcf97b),
  (223, 1, true, 0x2a2599f6e8e7f9c53ba721e8e58cfe468555c5c30507612e2c7891f01a1893eb, false, 0xe01978633bda285cbc06af8620b1a47023d758e6c33b02f071bdc80bbb1f5025, 2, true, 0xddea0702f7778b2e121e2511ee81935e88cfc917efaf1e52d5e973f343d87b6a, false, 0x977ec12624f31e0791fd94371a7455bfa35d7159f2ea4dfa442cab930d7a2cdb),
  (224, 14, false, 0x2c8a679af3c126eb62db049865804c56a820ae9281230133f58db2819a76c5aa, true, 0x7981d08703cc5e72855e1ef118fe064ce24a7c88b5481240d1a32e297832a7f4, 1, true, 0x466479e1fa74c98685dc27622186509b67a490432386a8ae79d30dc2a37191f6, true, 0xa076326fb087cfc51fac01b5c73712eb989c1cc2d4545f2f435a8c7a468b622a),
  (225, 1, true, 0x45af9028b4a474479791892c74bce2244dbddfe4bf5b59921b34a1ebbd5d140c, false, 0x1b715245572eb9449e6546331756d2621548b82c1143b5623b8fe48e8dd78c3d, 3, false, 0xeee14708cf1fe3e8afe43c509d1f871cdf005405cf892ad1b19a0ed6da331503, false, 0xd06e4bb37ad7bf4a86262125f12e0f90538739559a46c18bfe5750f53bdac39),
  (226, 5, false, 0x2366b5d0e9c8f52388e9002d1e4326c5ba7a3a7aed7bad1b80649e48d8e44048, true, 0x4bc9a20e0077a2ba74327e70c5ec42650ea297c5c105e2737090638920b08659, 2, false, 0xae48cf360a03d651000371bda2d73661ead9a1dc4b7ebfd41459d93c0ef1ca7, true, 0x43b30baf6f5105781ebb9f07f1a3b02401994d07c045927e526cf7e074fd039f),
  (227, 3, false, 0xa74d0b7efa7fba03c0a3499b999ab7671ef915a0e3467e1f6711094fe8fd1c9d, true, 0x1ccb2b25633b34de9fe17fea4340cb3b9505411d56428552af80d2c6f564d538, 1, false, 0x7b20e050da263f5656a1c5d8df352c1496a934d2b7784bd956ecea4a0f85b718, false, 0x4e40c9579b198f534e419b060ccfd17adaef02db42d20c2035c77d74e1b4160d),
  (228, 7, true, 0xa33ba755d8947ee1509a45f4b1fbc8ddbbb99662126e29eeb47ec23649137eac, false, 0x20e79828816964766d417918526a75bbc2d5a1abc9fcf41d4f6eabdace1d5b8f, 1, true, 0x8884737d37b46dcb087fcf13b59ad051fabe757eb8a46a5bcc7548d6a98dc727, true, 0x322a90c5bc665fca7721db16d1c8fc3bcfebf7661613876654b6ba1ce747b7b8),
  (229, 3, false, 0x911f3a8ed16e66d1404eaf16d085849e5546dd66153a464f8c71387c4f53e830, true, 0x207e4689240bd2075254d0786f96e2d5f919f80f4b5e967979a09c7852fc12af, 1, false, 0xdbf49e95161ce0ad4e328188eb823977f05abda6150b2f3f88133927dac030e1, false, 0xa52962673469c564b366ee3036e85bc2d32266acdd2355eb0e4c96f89c2f9818),
  (230, 1, true, 0xaf7f5704543d149bad65ef0ca9885d8e83b6951518a40ce794eada051e6db2e5, false, 0x9762c7dc0578dac688324fa1edc95f4eeba05d043d94c7be4729400c691122e7, 9, false, 0xcdd817753c0a6a2ce1e14a9bc645f2b159e938d491b931f0deead4dc2a2d4c2a, false, 0x3b609fd3ef1ef8669dd92f5a0eb51a139c93097ac54cb28387baefb6cdad9659),
  (231, 11, false, 0xcf4e227812cc781e770b15caf07be80b307d33f68935df401d3585ec3c2653ae, true, 0x2a69b0f1134bf267b122dacb868f5dd239988aae70282643adcaf97cc20c6704, 1, false, 0x6f00be067e91ea4a9b1d71c9e214b7a37ca3ff165768ca9e9a784ec8494e711d, false, 0x2ae21f007fb1de66efeae1a21c2c47cf11bc5b3aada3ec239daa698090945df9),
  (232, 1, true, 0x1bc00d00c47b8e3dec2435a0ad6c3bb2a716b148a923b5a2ac0e16b32d3435e2, false, 0x48a071b12c3deec3b86fb15f6f76f456cce1240efd9f5d7879627b32734f2cb8, 2, false, 0xb140ac348a423c4dc0e8f65cbbacc570307aeeac29dd0ea10310c886f0bca544, true, 0xc2eabdd89cad7965ca5ae3cc00d796b7a32ba2ba46be9e68f4e75a7f55bdf2e5),
  (233, 1, true, 0x1b6f3dded7ca619167f3105d0c0b5d861b038d0d3ae2527ede200f53d29d4240, false, 0x45ab45b4eda613f30de24c13410e8adcbaf3b08397d2a288f7e204e63d0c6b9, 9, false, 0x68f24380cf4acaff242c4735d341bded77f398b486d75d413ff9f6bb69ea3b54, false, 0xe852ca51055c482bad2fc857c07a50e9fa0868f3eee5c0fee9bb0747e7d47750),
  (234, 9, false, 0xe95c5f29720178ac793888227d36b2f46f36d3b33bd647e0ae02e50c5e1d5137, true, 0xa4c566dfadb243ce0fa05c17ae42bd8d05c0adcb43ba9255e2bfaae6e76ea6b7, 1, false, 0x106f73c57fdde36ec7a2ed0d7c24a154b66d4b0d9093de43a9044a42b0182c2a, false, 0x1a22af99280ae2c73a8750ab7b388055c688c1d241b84bc1a6cf15361b4ffc01),
  (235, 1, true, 0x2ecbee8466ea060597310bf476c400b30a81357ddcd7536646cd0ca4797ea793, false, 0x8a50f853d7ae76234caf1fc873fe100ab9c3fdda5b26d0e8786cbf3c2b86d015, 11, false, 0xd2ae36e40794b1a9b551ea07137b53a59e0d610595f196bfe6ea5f5b3d7d4572, false, 0x78cb4aa02cef2f346526b06400078aa51e80f77f89d449799fc43a26741454fd),
  (236, 14, false, 0x380574db947d425de251954904b736f173d7e0a86329a691c30ea3b59ccdf72b, true, 0x2fa51392a9647c55a3fb41f227b7340d6adb1db88920d0bd87e17cd6c89c7857, 2, true, 0x1557635ecaddb3cde6462e35ba1afc2970259a5145184ccaabb6b948d1416312, false, 0x99bbfb31bf942db0c9d532229a4642d773741eebbfd6992e91d1431c9e748b15),
  (237, 14, false, 0x17aef49165b3cd61dceb1019323667adcecf63732bdb6f29773ce2c4935c29f1, true, 0x109a9c2a4621b55bc8cae8d4a1eaff7e0418224aa3732b5ef455fa634cb8b850, 2, false, 0x96e6d1d84780e98e75f34d366330544bf9337403816dbb6ae958c6d330246169, true, 0x2430b4d5747b6fab7ea53676e199a8498d4f68842fd99fff0b488b5d1100f7ca),
  (238, 9, false, 0x2e3d215aa222ff7e9c0ca0dfcda6b6b1f92ed093130e7002c8a6c3c89c2a58d5, true, 0xe91547fe111aff6867da73a6e3e22b3220b1306959148fbabae239fe4f4ba581, 1, false, 0x6c7ff88c6c4941ace98244cb7efb0b92a7597ccc4ffb0d8cac47a3cac231f15, false, 0x485ca5403ef5990170237604731f1013e35a95ce2903d706191d942c091d213a),
  (239, 3, false, 0xd35b0e1914147e26785dd9e780c10eef32a23c1a4e304af205cb8defc77582e5, true, 0x63dc8539e4f2d8a8358adb5122b16c8e483834b93645f63d45d674efbf6863bb, 1, true, 0xe4d1b5e3334b2a95e6997a81510f7dc68bacc89a471f63b935d62d22c65a127c, true, 0xc426bff5aca739f1a068a602ff5ee15fabe408d67df74795d7ddc131fbf4aa3b),
  (240, 1, true, 0x1e26f8c7e0154e25d273f1e50f291f4c999f1634866cd16cc00eb09ff6c2c7, false, 0x4af65b0e4528bd8b76cab674a6c186aa166932e03e6d5e9776f324eeda2de90d, 3, false, 0x5b1f7b411533f75c74fb2af44d1e5b60af5c0b83199237281c4ad9e4523f6fc6, false, 0x955fa5122d05575a92f7e3dbaa0e8c02d998d4734d17c93830cebaad77981c32),
  (241, 3, false, 0x1cf14de8d54cc688da66330d4fa52e50661810092d2fae2828da3bf5f6596482, true, 0x3a7b972d54929070487b1e4433dc6502763bb9a08865c58f200a3df0954fc628, 1, false, 0x91e46122bbeccfd7a1ebe70536cdb4f81567335a20fc1bea6b2e0a8477c40698, false, 0x199829358391c2f1c9f78169e9225c8025e2c1e97639fc69c89e5cebf2b29fc6),
  (242, 11, false, 0xb1c1fe64ea528945f4e075169f2a6f4add998adf46059fcd7574b9fd1847b619, true, 0xd1107059450af02227f5a9dd4b93a2a30592bbb26b2b92a2a11b4677d167ce25, 1, true, 0xc7a6a432c19562c747b1c85e8c0d9b52f463b0e12447be3de636dca66117e6c7, true, 0x5b32e712664a5cf1ad85d0d2d9a9fab3f8968af5a5d34ad484946cde62b1f754),
  (243, 3, false, 0x9266f39a5d4a77cdd22455826e0d6b29cef49453fa29b04aaeae3654a1ba0806, true, 0xc451f740efe320f4a41a1a0aeb58dc2f344eec4e1965b29fb8458e5356602ae0, 1, false, 0x50dec760d5800e8d64c45ed9d7446d83549c4dd9e7f2d36000fa9d2197c1067a, false, 0x5856a36cf575ff74fcbc3c6d8a4dc1e843442b072bf08b90eb14113421adca4c),
  (244, 17, true, 0x5c3a7e3e523c80977dcc4343a4620140375a485f721ece44190544484872d28f, false, 0xd6e992f1458f6380329c489d4dc2a4afdd40c979f77fb37664aa78aee6f375da, 3, false, 0xbae54d6cdb58a4711b1d36e75b35ceb49f26ea727723577d168edebec33918e3, false, 0xc9b323f7d4d5d6eed150cb4a94e80b84bdb14873d4e91232afd54c705a70396b),
  (245, 1, true, 0xa9a01c7d07c4143cc6b4f6354737074d7c9bb82290f8e1c8c8c16ecc5c2dfdc3, false, 0x756054a1bf91bc829a52c611f828821fac891ee32693fa422726513e7b47177c, 2, true, 0x9f0edc963bb6bf69f63b5a4bb2e01a00eace3eaeca2ac4ec95d3462659b5ef5c, false, 0x2ace980a29db4a5c5f4cb3f6f49d94f8af0951d100e7a454d98c0ac2fae338ab),
  (246, 9, false, 0x7af9d6311e649721f31a6ff2de40d588bb568db5a41e75370fe135c7cffe3774, true, 0x39465cb3ae0c8ef2061433b8f83250e001b988ab5b5699f353335b4b18c92bff, 2, false, 0x7664dc4b75f2a8dd8355c6e96128bb76fac96f2093e5635786f8ad547b62bb39, true, 0x59fcd4c3fed55900ed936b213b2154a2888d36c0a0a7037eef7c5b5742f395c9),
  (247, 1, true, 0xeb46f561412a61658178674620e2d7ebb53acfb96a2c8471bf7bcefdebd9e09f, false, 0x7b60684f003a547bea3946f26c26ab99b98b5ab08b158c3112ec90dc10d2a918, 19, true, 0xc4bde2532ecffac71f6c02564d5bd3fc0148df2704fb16e6047255b3be4e81ce, false, 0x1e6036402fa507ee8346f30fe83c4bb55b69e93e9f4197713fdc8d0a1c99e248),
  (248, 3, false, 0xe2deceb32d0701f5ea8fe50f50c94871ee4acdcd441a1351794c77dbe0233508, true, 0x6d3c5d007055df93014a8a5ea9b1cc9f1d4886437790a8a08b34d7727d744261, 21, false, 0xab4de3a2b46e481c4b8a2e42e8c3c3541d8fc4355f4aa4decc4767d3a12f8497, true, 0x46113b18905e791773c8dcce6785b2bb0ee8ab1aceaeb9f01f1aee4fbc827eb8),
  (249, 3, false, 0x795920d15a156ebf1b1f5040dcdf6c2be194e70d5cbf297e43a498588b92ffa6, true, 0x99f6cb1ff5b445296e30579ebd9cb698ed914e30082598577a27bd6df83f6625, 1, false, 0xc5c27e2bf8faca9fdc57cf77b60d0db2ebe8c3e7346490ba1018a9def306fd7b, false, 0x76094cc6dc7a86112af3a0aab506e16e73ab08e4080af1030dec114e7d00e5d5),
  (250, 17, true, 0xa03c2123c9d0bd3c5d902951de7d8ae851d760653c5daa9153f4b297d5e87b90, false, 0x31c4fab773e8520d6e1319d63e5ac6eeb760f14ee43d0caa0b5764e140893f81, 1, false, 0xdb2f993d3b30a624ef8b3dd747e68e9927bfbb9ebd047be57b071824b810c858, false, 0xe71b323195c3ffeb9fc0fab551b197ae887b4994889e3747b02f3df8c4910f50),
  (251, 14, false, 0xd9a2c871d8aff27955bb8fc6eb0d4f79973266b66768cf8c1fd6ddf3c5b1ea2c, true, 0x719f85a7eeac8ca10564e01b0b534b832b8b260582f239ab8145dac3db97eb36, 1, true, 0x83ce93b7d733ff57c22384b514618cef3a443822fbb093d1a1063434b3872712, true, 0xe83806ffbfa91c79c0029412a9e5644e843ed9aed71cd70454d804eb667d960b),
  (252, 10, false, 0x86b3be90b80483fab3cc2b513f10b2cc3eec067a133d63367fdcffbcde6bd5e1, true, 0x3db62866da37e616488688f897aaa8b87c5d014a121e1fdcab70a62519e6d3e6, 1, false, 0x64cf2c4c69f181963c75a7760a731dada28bf4261f81b82af674cc169a90a01, false, 0xb498c2c967a0a392d2c01cadcb5bf14a1937c6e6c5c3e7c1bb5387884494317e),
  (253, 5, false, 0x759df8df304525daa246c0da05b63445d6db1a567405881107d2ab5fb9d9c1a7, true, 0x616196ab823e75f4db0211a837b178b12199e8504bf687af4d2f4e7c8678e75e, 1, true, 0x8d4538590f1df34da709c8fc677fc83fa601a1f0d4e5b8cec47ac1b787e585e, true, 0x9c6409f5a8c13f46c5edea6fc8e662b69fc6f608b17fcca46c413e75d5921f9a),
  (254, 1, true, 0x66c51d0e39a90d06896aae38bd703d3882df9d56bbbd7e3b2f2c07e668644344, false, 0xa28c1dae34ac1abfa55b567db12f1cabd633577b4db49d3f3b3f6bf0ea02764c, 2, true, 0x21497fe6597352159a7e176c7d57cb8c66158366906c391d5b81634105a058a1, false, 0xb5278268758a561ee81472299fbb8414494ebdc6704340f12405fe61f07937a9),
  (255, 10, false, 0x113217df80c746d6eaa5444c63f7c5555f2b253a71def0281e0312d3e0a51cb8, true, 0x2a86bf9ca01f6c82e32a0a47b71ef9d86a5dd11c9909c683eb1bc02da8ea8449, 1, true, 0x962c32f38f0eb7b2b4c444297f98610b885dd5f820f7a9cb0ee83be2f740e9ff, true, 0xa92386d7440925e16d80ae2529413e6a851ea882cd30b568bc585bdb878f37ce)
]

private def checkSecpBaseList : List (ℕ × Bool × ℕ × Bool × ℕ) → Bool
  | [] => true
  | (b, v0, r0, v1, r1) :: rest =>
      (b % 2 == 0) && checkSecpXCert b v0 r0 && checkSecpXCert (b + 1) v1 r1 &&
      checkSecpBaseList rest

private theorem checkSecpBaseList_getD :
    ∀ (L : List (ℕ × Bool × ℕ × Bool × ℕ)) (idx : ℕ),
      checkSecpBaseList L = true → idx < L.length →
      let e := L.getD idx (0, false, 0, false, 0)
      e.1 % 2 = 0 ∧
      MAJ3SpectralPush.isValidSecpXNat e.1 = e.2.1 ∧
      MAJ3SpectralPush.isValidSecpXNat (e.1 + 1) = e.2.2.2.1
  | [], idx, _, hlt => by simp at hlt
  | (b, v0, r0, v1, r1) :: rest, 0, h, _ => by
      simp only [checkSecpBaseList, Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨h.1.1.1, checkSecpXCert_sound b v0 r0 h.1.1.2, checkSecpXCert_sound (b + 1) v1 r1 h.1.2⟩
  | _ :: rest, idx + 1, h, hlt => by
      simp only [checkSecpBaseList, Bool.and_eq_true] at h
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hlt
      exact checkSecpBaseList_getD rest idx h.2 hlt

private def checkSecpPairList :
    ℕ → ℕ → List (ℕ × ℕ × Bool × ℕ × Bool × ℕ × ℕ × Bool × ℕ × Bool × ℕ) → Bool
  | k, _, [] => k == 256
  | k, p2, (j, ix, v01x, r01x, v11x, r11x, io, v01o, r01o, v11o, r11o) :: rest =>
      let ex := secpBaseCerts.getD ix (0, false, 0, false, 0)
      let bx := ex.1; let v00x := ex.2.1; let v10x := ex.2.2.2.1
      let eo := secpBaseCerts.getD io (0, false, 0, false, 0)
      let bo := eo.1; let v00o := eo.2.1; let v10o := eo.2.2.2.1
      (j == k) &&
      (ix < secpBaseCerts.length) && (io < secpBaseCerts.length) &&
      (bx.testBit j == false) && (bx + 1 + p2 < Secp256k1.p) &&
      checkSecpXCert (bx + p2) v01x r01x && checkSecpXCert (bx + 1 + p2) v11x r11x &&
      (v00x == v11x) && (v01x == v10x) && (v00x != v01x) &&
      (bo.testBit j == false) && (bo + 1 + p2 < Secp256k1.p) &&
      checkSecpXCert (bo + p2) v01o r01o && checkSecpXCert (bo + 1 + p2) v11o r11o &&
      (xor (xor v00o v01o) (xor v10o v11o) == true) &&
      checkSecpPairList (k + 1) (2 * p2) rest

private theorem secpBaseCerts_ok : checkSecpBaseList secpBaseCerts = true := by decide

private theorem secpPairCerts_ok : checkSecpPairList 1 2 secpPairCerts = true := by decide

private theorem secp_pair_square_eval (b : ℕ) (j : Fin 256) (hj0 : 1 ≤ j.val)
    (hb_even : b % 2 = 0) (hb_j : b.testBit j.val = false) (hb_lt : b + 1 + 2 ^ j.val < Secp256k1.p) :
    let x := encodeNat 256 b
    decodeNat (Function.update (Function.update x ⟨0, by decide⟩ false) j false) = b ∧
    decodeNat (Function.update (Function.update x ⟨0, by decide⟩ true) j false) = b + 1 ∧
    decodeNat (Function.update (Function.update x ⟨0, by decide⟩ false) j true) = b + 2 ^ j.val ∧
    decodeNat (Function.update (Function.update x ⟨0, by decide⟩ true) j true) = b + 1 + 2 ^ j.val := by
  intro x
  have hlt256 : b < 2 ^ 256 :=
    lt_trans
      (lt_trans (Nat.lt_of_lt_of_le (Nat.lt_succ_self b) (Nat.le_add_right (b + 1) (2 ^ j.val))) hb_lt)
      Secp256k1.p_bit_bounds.2
  have hx0 : x ⟨0, by decide⟩ = false := by
    simp [x, encodeNat, Nat.testBit_zero, hb_even]
  have hxj : x j = false := by simpa [x, encodeNat] using hb_j
  have hjne : j ≠ ⟨0, by decide⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
  have hup_f0 : Function.update x ⟨0, by decide⟩ false = x := by
    funext k; by_cases hk : k = ⟨0, by decide⟩
    · subst hk; rw [Function.update_self]; exact hx0.symm
    · rw [Function.update_of_ne hk]
  have hup_fj : Function.update x j false = x := by
    funext k; by_cases hk : k = j
    · subst hk; rw [Function.update_self]; exact hxj.symm
    · rw [Function.update_of_ne hk]
  have hup_t0_fj : Function.update (Function.update x ⟨0, by decide⟩ true) j false =
      Function.update x ⟨0, by decide⟩ true := by
    funext k; by_cases hk : k = j
    · subst hk; rw [Function.update_self, Function.update_of_ne hjne]; exact hxj.symm
    · rw [Function.update_of_ne hk]
  have hd0 : decodeNat x = b := decodeNat_encodeNat 256 b hlt256
  have hdt0 : decodeNat (Function.update x ⟨0, by decide⟩ true) = b + 1 := by
    rw [decodeNat_update_true x ⟨0, by decide⟩ hx0, hd0]; simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hup_f0, hup_fj, hd0]
  · rw [hup_t0_fj, hdt0]
  · rw [hup_f0, decodeNat_update_true x j hxj, hd0]
  · have hxj' : Function.update x ⟨0, by decide⟩ true j = false := by
      rw [Function.update_of_ne hjne]; exact hxj
    rw [decodeNat_update_true _ j hxj', hdt0]

private theorem checkSecpPairList_sound :
    ∀ (L : List (ℕ × ℕ × Bool × ℕ × Bool × ℕ × ℕ × Bool × ℕ × Bool × ℕ)) (k p2 : ℕ),
      p2 = 2 ^ k → checkSecpPairList k p2 L = true →
      ∀ j : Fin 256, k ≤ j.val → 1 ≤ j.val →
        (∃ x : Fin 256 → Bool,
          let f00 := MAJ3SpectralPush.isValidSecpXBool (Function.update (Function.update x ⟨0, by decide⟩ false) j false)
          let f10 := MAJ3SpectralPush.isValidSecpXBool (Function.update (Function.update x ⟨0, by decide⟩ true) j false)
          let f01 := MAJ3SpectralPush.isValidSecpXBool (Function.update (Function.update x ⟨0, by decide⟩ false) j true)
          let f11 := MAJ3SpectralPush.isValidSecpXBool (Function.update (Function.update x ⟨0, by decide⟩ true) j true)
          f00 = f11 ∧ f01 = f10 ∧ f00 ≠ f01) ∧
        (∃ x : Fin 256 → Bool,
          let f00 := MAJ3SpectralPush.isValidSecpXBool (Function.update (Function.update x ⟨0, by decide⟩ false) j false)
          let f10 := MAJ3SpectralPush.isValidSecpXBool (Function.update (Function.update x ⟨0, by decide⟩ true) j false)
          let f01 := MAJ3SpectralPush.isValidSecpXBool (Function.update (Function.update x ⟨0, by decide⟩ false) j true)
          let f11 := MAJ3SpectralPush.isValidSecpXBool (Function.update (Function.update x ⟨0, by decide⟩ true) j true)
          xor (xor f00 f01) (xor f10 f11) = true)
  | [], k, _, _, hchk, j, hkj, _ => by
      simp only [checkSecpPairList, beq_iff_eq] at hchk
      have := j.isLt; omega
  | (jj, ix, v01x, r01x, v11x, r11x, io, v01o, r01o, v11o, r11o) :: rest, k, p2, hp2, hchk, j, hkj, hj1 => by
      simp only [checkSecpPairList, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
        decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hjk, hix⟩, hio⟩, hbxj⟩, hbxlt⟩, hcx01⟩, hcx11⟩, hvx1⟩, hvx2⟩, hvx3⟩,
        hboj⟩, hbolt⟩, hco01⟩, hco11⟩, hvo⟩, hrest⟩
      by_cases hj_eq : j.val = k
      · subst hp2
        have hjj : jj = j.val := hjk.trans hj_eq.symm
        rw [hjj] at hbxj hboj
        rw [← hj_eq] at hbxlt hcx01 hcx11 hbolt hco01 hco11
        obtain ⟨hbx_ev, hbx00, hbx10⟩ := checkSecpBaseList_getD secpBaseCerts ix secpBaseCerts_ok hix
        obtain ⟨hbo_ev, hbo00, hbo10⟩ := checkSecpBaseList_getD secpBaseCerts io secpBaseCerts_ok hio
        have hbx01 := checkSecpXCert_sound _ v01x r01x hcx01
        have hbx11 := checkSecpXCert_sound _ v11x r11x hcx11
        have hbo01 := checkSecpXCert_sound _ v01o r01o hco01
        have hbo11 := checkSecpXCert_sound _ v11o r11o hco11
        let bx := (secpBaseCerts.getD ix (0, false, 0, false, 0)).1
        let bo := (secpBaseCerts.getD io (0, false, 0, false, 0)).1
        obtain ⟨hx00, hx10, hx01, hx11⟩ := secp_pair_square_eval bx j hj1 hbx_ev hbxj hbxlt
        obtain ⟨ho00, ho10, ho01, ho11⟩ := secp_pair_square_eval bo j hj1 hbo_ev hboj hbolt
        constructor
        · refine ⟨encodeNat 256 bx, ?_⟩
          dsimp only
          simp only [MAJ3SpectralPush.isValidSecpXBool, hx00, hx10, hx01, hx11]
          dsimp only [bx]
          rw [hbx00, hbx10, hbx01, hbx11]
          exact ⟨hvx1, hvx2, hvx3⟩
        · refine ⟨encodeNat 256 bo, ?_⟩
          dsimp only
          simp only [MAJ3SpectralPush.isValidSecpXBool, ho00, ho10, ho01, ho11]
          dsimp only [bo]
          rw [hbo00, hbo10, hbo01, hbo11]
          revert hvo
          generalize (secpBaseCerts.getD io (0, false, 0, false, 0)).2.1 = v00
          generalize (secpBaseCerts.getD io (0, false, 0, false, 0)).2.2.2.1 = v10
          cases v00 <;> cases v10 <;> cases v01o <;> cases v11o <;> decide
      · have hp2' : 2 * p2 = 2 ^ (k + 1) := by rw [hp2, pow_succ']
        exact checkSecpPairList_sound rest (k + 1) (2 * p2) hp2' hrest j (by omega) hj1

/-- **Concrete Full-`B_2` Size Floor on Bitcoin `secp256k1` Curve-Membership (`256 ≤ C.size`):**
Strictly beats the `255`-gate spanning-tree barrier (`n - 1`) in the FULL 16-gate `B_2` basis
(with unit-cost `XOR`/`XNOR`) on `isValidSecpXBool` via strict-tree root-conflict refutation across
all `255` pairs `(0, j)` (`j = 1 .. 255`)! -/
theorem secp256k1_isValidSecpX_b2_size_ge_256 (b : Bool) (C : B2Circuit 256 1)
    (hcomp : ∀ xb : Fin 256 → Bool, C.eval xb 0 = xor b (MAJ3SpectralPush.isValidSecpXBool xb)) :
    256 ≤ C.size := by
  have hdep : DependsOnAll MAJ3SpectralPush.isValidSecpXBool := by
    intro j
    obtain ⟨xb, _, _, _, _, hne⟩ := MAJ3SpectralPush.secp256k1_isValidSecpX_all_256_coords_sensitive j
    exact ⟨xb, hne⟩
  exact b2_strict_tree_size_ge_n_of_root_conflict (by decide) MAJ3SpectralPush.isValidSecpXBool hdep
    (fun j hj => checkSecpPairList_sound secpPairCerts 1 2 rfl secpPairCerts_ok j
      (by have : j.val ≠ 0 := fun h => hj (Fin.ext h); omega)
      (by have : j.val ≠ 0 := fun h => hj (Fin.ext h); omega))
    b C hcomp

/-- **Combined Full-`B_2` Concrete Floor on Bitcoin `secp256k1` `isValidSecpXBool`:**
Every full-16-gate `B2Circuit 256 1` (with unit-cost `XOR`/`XNOR`) computing `isValidSecpXBool`
satisfies BOTH **`8 ≤ C.outputDepths 0 ∧ 8 ≤ C.depth`** AND **`256 ≤ C.size`**! -/
theorem secp256k1_isValidSecpX_b2_depth_and_size_floor (b : Bool) (C : B2Circuit 256 1)
    (hcomp : ∀ xb : Fin 256 → Bool, C.eval xb 0 = xor b (MAJ3SpectralPush.isValidSecpXBool xb)) :
    8 ≤ C.outputDepths 0 ∧ 8 ≤ C.depth ∧ 256 ≤ C.size :=
  let ⟨hd0, hd⟩ := secp256k1_isValidSecpX_b2_depth_ge_8 b C hcomp
  ⟨hd0, hd, secp256k1_isValidSecpX_b2_size_ge_256 b C hcomp⟩

end RhoFloor.FullBasisGateElimFloor
