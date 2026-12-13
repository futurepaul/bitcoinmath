import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Pi

/-!
# Core Public Definitions (`B2SuperlinearDistinctness.Defs`)

Mirrors the public definitions of `Challenge.lean` identically.
-/

namespace B2SuperlinearDistinctness

/-! ## Full 16-Gate Binary Basis `B_2` Boolean Circuits -/

/-- All 16 binary Boolean operations `Bool → Bool → Bool`, each at unit gate cost `1`. -/
abbrev B2Op : Type := Bool → Bool → Bool

/-- A wire in a `B_2` circuit with `n` primary inputs, free Boolean constants, and `g` earlier gates. -/
inductive B2Wire (n g : ℕ) : Type where
  | input (i : Fin n) : B2Wire n g
  | const (b : Bool) : B2Wire n g
  | gate (u : Fin g) : B2Wire n g
deriving DecidableEq

/-- A single unit-cost `B_2` gate reading two strictly earlier wires. -/
structure B2Gate (n g : ℕ) : Type where
  op : B2Op
  left : B2Wire n g
  right : B2Wire n g

/-- Straight-line acyclic `B_2` program of `g` unit-cost gates on `n` Boolean inputs
(arbitrary fan-out and arbitrary depth). -/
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
        match w with
        | .input i => x i
        | .const b => b
        | .gate u => prevEval u
      Fin.lastCases (line.op (tracePrev line.left) (tracePrev line.right)) prevEval

/-- Evaluate any wire (input, constant, or gate) in a `B2Program`. -/
def B2Program.trace {n g : ℕ} (P : B2Program n g) (x : Fin n → Bool) : B2Wire n g → Bool
  | .input i => x i
  | .const b => b
  | .gate u => P.eval x u

/-- Evaluate a `B2Circuit n m` on `x : Fin n → Bool`. -/
def B2Circuit.eval {n m : ℕ} (C : B2Circuit n m) (x : Fin n → Bool) : Fin m → Bool :=
  fun j => C.program.trace x (C.outputs j)

/-! ## Explicit Computable Element Distinctness Families -/

/-- Total input bit-length of a `2^w`-record Element Distinctness instance with `2w`-bit records. -/
def listBits (w : ℕ) : ℕ := 2 * w * 2 ^ w

/-- Extract the `j`-th `(2w)`-bit record from a flat bit-vector of length `listBits w`. -/
def record (w : ℕ) (x : Fin (listBits w) → Bool) (j : Fin (2 ^ w)) (k : Fin (2 * w)) : Bool :=
  x ⟨j.val * (2 * w) + k.val, by
    have h1 : j.val * (2 * w) + k.val < (j.val + 1) * (2 * w) := by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_lt_add_left k.isLt _
    have h2 : (j.val + 1) * (2 * w) ≤ 2 ^ w * (2 * w) :=
      Nat.mul_le_mul_right (2 * w) j.isLt
    calc
      j.val * (2 * w) + k.val < (j.val + 1) * (2 * w) := h1
      _ ≤ 2 ^ w * (2 * w) := h2
      _ = listBits w := by unfold listBits; rw [Nat.mul_comm]⟩

/-- Computable single-output Element Distinctness on `listBits w = 2 * w * 2^w` input bits:
returns `true` iff all `2^w` records of length `2w` are pairwise distinct. -/
def elementDistinctness (w : ℕ) (x : Fin (listBits w) → Bool) : Bool :=
  decide (Function.Injective (record w x))

/-- Bounded search for the largest `w ≤ k` satisfying `listBits w ≤ n`. -/
def maxDistinctnessWAux (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | w + 1 => if listBits (w + 1) ≤ n then w + 1 else maxDistinctnessWAux n w

/-- Largest `w : ℕ` with `listBits w ≤ n` (computable and total for all `n : ℕ`). -/
def maxDistinctnessW (n : ℕ) : ℕ := maxDistinctnessWAux n n

/-- Proof that `listBits (maxDistinctnessW n) ≤ n` for every `n : ℕ`. -/
theorem listBits_maxDistinctnessW_le (n : ℕ) : listBits (maxDistinctnessW n) ≤ n := by
  suffices ∀ k, listBits (maxDistinctnessWAux n k) ≤ n from this n
  intro k
  induction k with
  | zero => simp [maxDistinctnessWAux, listBits]
  | succ k ih =>
    unfold maxDistinctnessWAux
    split_ifs with h
    · exact h
    · exact ih

/-- All-input-lengths explicit computable single-output Element Distinctness on `n` bits:
reads the first `listBits (maxDistinctnessW n)` bits as `2^w` records of `2w` bits and checks
pairwise distinctness, ignoring the remaining padding bits. -/
def paddedDistinctness (n : ℕ) (x : Fin n → Bool) : Bool :=
  elementDistinctness (maxDistinctnessW n)
    (fun i => x ⟨i.val, lt_of_lt_of_le i.isLt (listBits_maxDistinctnessW_le n)⟩)

/-- Extract the `j`-th `listBits w`-bit block from `t * listBits w` input bits. -/
def batchSlice (w t : ℕ) (x : Fin (t * listBits w) → Bool) (j : Fin t) :
    Fin (listBits w) → Bool :=
  fun i => x ⟨j.val * listBits w + i.val, by
    have h1 : j.val * listBits w + i.val < (j.val + 1) * listBits w := by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_lt_add_left i.isLt _
    exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right (listBits w) j.isLt)⟩

/-- Multi-output batch Element Distinctness: `t` independent copies of `elementDistinctness w`. -/
def batchElementDistinctness (w t : ℕ) (x : Fin (t * listBits w) → Bool) : Fin t → Bool :=
  fun j => elementDistinctness w (batchSlice w t x j)

/-- Single-output conjunction of `t` independent Element Distinctness instances. -/
def batchElementDistinctnessAnd (w t : ℕ) (x : Fin (t * listBits w) → Bool) : Bool :=
  decide (∀ j : Fin t, batchElementDistinctness w t x j = true)

end B2SuperlinearDistinctness
