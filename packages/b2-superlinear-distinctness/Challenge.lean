import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Pi

/-!
# Challenge Interface: Unconditional Superlinear Full-`B_2` Circuit Lower Bounds for Explicit Element Distinctness

Pure-Mathlib4 statement interface (zero local imports) declaring:
- Unrestricted general Boolean circuits (`B2Circuit n m`) over the full 16-gate binary basis
  `B_2` (`B2Op := Bool → Bool → Bool`), with arbitrary fan-out, arbitrary depth, and free
  Boolean constants (`B2Wire.const`).
- Computable single-output Element Distinctness (`elementDistinctness w`) on
  `listBits w = 2 * w * 2 ^ w` input bits (`2^w` records of `2w` bits).
- All-input-lengths explicit computable padded Element Distinctness (`paddedDistinctness n`)
  on `n` input bits, plus multi-output and conjunction batch Element Distinctness
  (`batchElementDistinctness`, `batchElementDistinctnessAnd`).
- Eight `sorry`-stubbed headline theorems (unconditional `Ω(N (log N)^σ)` superlinear full-`B_2`
  circuit lower bounds for single-output, all-lengths padded, and batch Element Distinctness,
  explicit `≤ 4 n^2` `B_2` circuit upper bounds directly witnessing non-vacuity of Theorems 1–3
  and membership in `SIZE(4 n^2)` — batch circuit witnesses for Theorems 4–5 are not separately
  exported here — and non-constancy for all `n ≥ 4`), proved without `sorry` in `Solution.lean`.

Attribution: The underlying superlinear trivalent tensor-network lower bound for Element
Distinctness over finite fields (`OAI.LinearAlgebra.MatrixExponent.BatchDescent.manyList_full`)
is vendored unmodified from OpenAI's `openai/math` repository (Apache-2.0, commit
`0a7d702ba75db81ba09de7600adeefcd637588c1`). This package compiles unrestricted single-output
full-`B_2` Boolean circuits into trivalent `𝔽_2` tensor networks with exact vertex count
`4 * C.size + 2 * N + 6` (yielding `Realizes (ZMod 2) w t (4 * C.size + 3 * t * listBits w + 6)`
whenever `C` computes `batchElementDistinctnessAnd w t`, with `t`-output batch circuits reduced
to single-output conjunction via `B2Circuit.conjOutputs` adding `t` AND gates) and derives the
all-lengths explicit full-`B_2` Boolean circuit lower bounds and explicit quadratic `B_2` upper
bounds end-to-end.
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

/-! ## Headline Theorems (Proved Without `sorry` in `Solution.lean`) -/

/-- **Theorem 1 (Superlinear full-`B_2` lower bound for Element Distinctness).**
There exist `σ > 0` and `W₀` such that for every `w ≥ W₀`, every unrestricted full-16-gate `B_2`
Boolean circuit computing `elementDistinctness w` on `N = listBits w = 2 * w * 2^w` bits has
size at least `N * w ^ σ`. -/
theorem elementDistinctness_b2_size_superlinear :
    ∃ σ : ℝ, 0 < σ ∧ ∃ W₀ : ℕ, ∀ w ≥ W₀,
      ∀ C : B2Circuit (listBits w) 1,
        (∀ x, C.eval x 0 = elementDistinctness w x) →
        (listBits w : ℝ) * (w : ℝ) ^ σ ≤ (C.size : ℝ) := by
  sorry

/-- **Theorem 2 (All-input-lengths superlinear full-`B_2` lower bound).**
There exist `σ > 0` and `N₀` such that for **every** input length `n ≥ N₀`, every unrestricted
full-16-gate `B_2` Boolean circuit computing the explicit computable single-output function
`paddedDistinctness n` has size at least `n * (Real.log n) ^ σ`. -/
theorem paddedDistinctness_b2_size_superlinear_all_n :
    ∃ σ : ℝ, 0 < σ ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∀ C : B2Circuit n 1,
        (∀ x, C.eval x 0 = paddedDistinctness n x) →
        (n : ℝ) * (Real.log (n : ℝ)) ^ σ ≤ (C.size : ℝ) := by
  sorry

/-- **Theorem 3 (Beating every linear constant `c * n`).**
For every constant `c : ℝ`, there exists `N₀` such that for every `n ≥ N₀`, every unrestricted
full-16-gate `B_2` Boolean circuit computing `paddedDistinctness n` has size strictly greater
than `c * n`. -/
theorem paddedDistinctness_b2_size_beats_every_linear_constant :
    ∀ c : ℝ, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∀ C : B2Circuit n 1,
        (∀ x, C.eval x 0 = paddedDistinctness n x) →
        c * (n : ℝ) < (C.size : ℝ) := by
  sorry

/-- **Theorem 4 (Single-output batch conjunction superlinear full-`B_2` lower bound).**
There exist `σ > 0` and `W₀` such that for all `w ≥ W₀` and all batch sizes
`1 ≤ t ≤ 2 ^ (w ^ (1 + σ))`, every single-output full-`B_2` circuit computing the conjunction of
`t` independent instances of `elementDistinctness w` has size at least `t * listBits w * w ^ σ`. -/
theorem batchElementDistinctnessAnd_b2_size_superlinear :
    ∃ σ : ℝ, 0 < σ ∧ ∃ W₀ : ℕ, ∀ w ≥ W₀, ∀ t : ℕ,
      1 ≤ t → (t : ℝ) ≤ (2 : ℝ) ^ ((w : ℝ) ^ (1 + σ)) →
      ∀ C : B2Circuit (t * listBits w) 1,
        (∀ x, C.eval x 0 = batchElementDistinctnessAnd w t x) →
        (t : ℝ) * (listBits w : ℝ) * (w : ℝ) ^ σ ≤ (C.size : ℝ) := by
  sorry

/-- **Theorem 5 (Multi-output batch superlinear full-`B_2` lower bound).**
There exist `σ > 0` and `W₀` such that for all `w ≥ W₀` and all batch sizes
`1 ≤ t ≤ 2 ^ (w ^ (1 + σ))`, every `t`-output full-`B_2` circuit computing `t` independent
instances of `elementDistinctness w` simultaneously has size at least `t * listBits w * w ^ σ`. -/
theorem batchElementDistinctness_b2_size_superlinear :
    ∃ σ : ℝ, 0 < σ ∧ ∃ W₀ : ℕ, ∀ w ≥ W₀, ∀ t : ℕ,
      1 ≤ t → (t : ℝ) ≤ (2 : ℝ) ^ ((w : ℝ) ^ (1 + σ)) →
      ∀ C : B2Circuit (t * listBits w) t,
        (∀ x j, C.eval x j = batchElementDistinctness w t x j) →
        (t : ℝ) * (listBits w : ℝ) * (w : ℝ) ^ σ ≤ (C.size : ℝ) := by
  sorry

/-- **Theorem 6 (Explicit quadratic `B_2` circuit upper bound for `elementDistinctness w`).**
For every `w : ℕ`, there exists a `B2Circuit (listBits w) 1` of size at most
`4 * (listBits w) ^ 2` computing `elementDistinctness w` exactly. -/
theorem elementDistinctness_b2_size_upper_bound (w : ℕ) :
    ∃ C : B2Circuit (listBits w) 1,
      C.size ≤ 4 * (listBits w) ^ 2 ∧
      ∀ x, C.eval x 0 = elementDistinctness w x := by
  sorry

/-- **Theorem 7 (Explicit quadratic `B_2` circuit upper bound for `paddedDistinctness n`).**
For every `n : ℕ`, there exists a `B2Circuit n 1` of size at most `4 * n ^ 2` computing
`paddedDistinctness n` exactly (witnessing non-vacuity of Theorems 2–3 and membership in
`SIZE(4 n^2)`). -/
theorem paddedDistinctness_b2_size_upper_bound (n : ℕ) :
    ∃ C : B2Circuit n 1,
      C.size ≤ 4 * n ^ 2 ∧
      ∀ x, C.eval x 0 = paddedDistinctness n x := by
  sorry

/-- **Theorem 8 (Non-constancy for all `n ≥ 4`).**
For every `n ≥ 4`, `paddedDistinctness n` takes both values `true` and `false`. -/
theorem paddedDistinctness_nonconstant (n : ℕ) (hn : 4 ≤ n) :
    ∃ x y : Fin n → Bool, paddedDistinctness n x = true ∧ paddedDistinctness n y = false := by
  sorry

end B2SuperlinearDistinctness
