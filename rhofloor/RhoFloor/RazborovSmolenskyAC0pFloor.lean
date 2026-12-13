module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.Tactic

/-!
# Wave 44D (Sketch 76): Pure-Kernel Lean 4 Proof of Razborov–Smolensky (1987) Exponential `AC⁰[p]` Circuit Lower Bounds & Arithmetic Pullbacks

100% self-contained, Mathlib-only Lean 4 formalization (`0 sorry`, `0 native_decide`, `0` warnings,
ZERO `MeasureTheory`, ZERO floats, axioms strictly `⊆ [propext, Classical.choice, Quot.sound]`):

1. **Section 1 — Exact `AC⁰[q]` Unbounded Fan-In Circuit Models (`AC0pCircuit`, `AC0Circuit`, `AC0pDAG`):**
   * Inductive unbounded fan-in circuits `AC0pCircuit q n` (`var`, `const`, `not`, `or`, `and`, `modq`),
     where `modq cs` evaluates to `true` iff `(∑ c ∈ cs, (if c then 1 else 0)) % q ≠ 0` (so `MOD_2 = XOR`).
   * Explicit `size` (number of non-leaf gates) and `depth` (`depth (var i) = depth (const b) = 0`,
     `depth (not c) = depth c`, `depth (or/and/modq cs) = 1 + max_{c ∈ cs} depth c`), plus `AC⁰`
     (`AC0Circuit`) embedding into `AC0pCircuit q n` for every `q`, and full arbitrary-fan-out
     topological DAG circuits `AC0pDAG q n`.
2. **Section 2 — Explicit 4-Element Field `GF4` (`𝔽_4 = 𝔽_2[ω] / (ω² + ω + 1)`):**
   * Constructive `Field GF4`, `CharP GF4 2`, `Fintype GF4` (`card = 4`), `ω² + ω + 1 = 0`,
     `ω³ = 1`, ring homomorphism `zmod2ToGF4 : ZMod 2 →+* GF4`, and 1-line Lagrange indicator.
3. **Section 3 — Exact Finite-Seed Probabilistic Polynomial Approximation (Zero `MeasureTheory`):**
   * Exact degree-`(p - 1)` Fermat lift for `MOD_p` gates (zero error) and `ℓ`-seed randomized
     polynomials of degree `≤ (p - 1) * ℓ` for unbounded fan-in `OR`/`AND` gates with exact `ℕ`
     bijection error counting (`Bad.card * p ^ ℓ ≤ |Seed|`).
   * Recursive composition, finite-seed union bound, and exact finite double-counting pigeonhole
     (`exists_low_degree_poly_approx_on_subset`, `exists_low_degree_poly_approx`,
     `ac0pDAG_exists_low_degree_poly_approx_on_subset`) yielding deterministic degree-`≤ ((p - 1) * ℓ) ^ d`
     polynomials over `ZMod p` (and lifted to `GF4` for `p = 2`) with `E.card * p ^ ℓ ≤ C.size * |T|`.
4. **Section 4 — Pure-Integer Anti-Concentration (Zero Floats):**
   * 5-line induction `(2 * k + 1) * (Nat.choose (2 * k) k) ^ 2 ≤ 4 ^ (2 * k)` (`central_binom_sq_le`),
     universal `(n + 1) * (n.choose (n / 2)) ^ 2 ≤ 2 ^ (2 * n)`, and exact hypercube tail floor
     `2 ^ n ≤ 8 * ∑_{j > n/2 + D} C(n, j)` under `16 * (2 * D + 1) ^ 2 ≤ 9 * (n + 1)` (implied by
     `1 ≤ n ∧ 16 * D ^ 2 ≤ n`).
   * Exact 2nd & 4th moment Paley–Zygmund tail floor for `{0, 1, 2}^m` (`trinomial_paley_zygmund_tail`,
     `trinomial_tail_ge_sixteenth`: `3 ^ m ≤ 16 * #{e : ∑ e_i > m + D}` whenever `1 ≤ m ∧ 6 * D ^ 2 ≤ m`)
     and `{±1}^n` (`hypercube_paley_zygmund_tail`).
5. **Section 5 — Smolensky Linear-Algebraic Degree Reductions:**
   * Unified 2-point Smolensky rank bound `smolensky_two_point_card_le` over ANY field `K` and ANY
     distinct nonzero `{u₀, u₁}` (covering `ZMod p` `{1, -1}` AND `GF4` `{1, ω}`).
   * Exact 3-point `GF4` cyclic-shift rank bound `smolensky_gf4_three_point_card_le` on `{1, ω, ω²}^m`
     via the 1-line identity `d₀ + d₁ + d₂ = 3 * m ⟹ min(d₀, d₁, d₂) ≤ m`.
6. **Section 6 — Flagship Theorems (`Parity_n ∉ AC⁰[p]`, `MOD_3 ∉ AC⁰[2]`, `MAJ_n ∉ AC⁰[2]`):**
   * `ac0p_parity_exponential_lower_bound`, `parity_not_in_ac0p`, and concrete milestones (`p = 3, 5`).
   * `ac0_2_mod3_exponential_lower_bound` (`2 ^ ℓ ≤ 16 * C.size`), `ac0_2_mod3_three_point_lower_bound`,
     `mod3_not_in_ac0_2`, and concrete milestones (`d = 2, 3`).
   * `ac0_2_maj_exponential_lower_bound` and `maj_not_in_ac0_2` via exact depth-`+2` `AC⁰` reduction
     `MOD_3 ≤ MAJ`.
7. **Section 7 — Arithmetic Pullbacks & Class Separations (`Mul_n`, `IntAdd_n`, `PopCount_n`, `IntMul_N`):**
   * `mul_n_not_in_ac0p` (exponential floor for every odd prime `p`) vs `mul_n_in_ac0_2` (depth-2 witness).
   * `intAdd_in_ac0` (honest depth-3 carry-lookahead `AC⁰` witness for 2-operand binary addition).
   * `popCount_not_in_ac0p`, `popCount_not_in_ac0_2`, `intMul_not_in_ac0p`, and **`intMul_not_in_ac0_2`**
     (spaced-block no-carry extraction of BOTH `Parity_m` AND `MAJ_m` from integer multiplication).
-/

@[expose] public section

namespace RhoFloor.RazborovSmolenskyAC0pFloor

open scoped BigOperators

/-! ## Section 1: Exact `AC⁰[q]` Unbounded Fan-In Circuit Models -/

/-- Exact semantics of an unbounded fan-in `MOD_q` gate: outputs `true` iff the number of `true`
inputs is nonzero modulo `q`. For `q = 2`, this is exact unbounded fan-in `XOR` / Parity. -/
def modqBool (q : ℕ) (bs : List Bool) : Bool :=
  decide ((bs.count true) % q ≠ 0)

/-- Inductive unbounded fan-in `AC⁰[q]` Boolean circuit on `n` input bits.
- `var i`: input bit `i` (`size = 0`, `depth = 0`)
- `const b`: Boolean constant `b` (`size = 0`, `depth = 0`)
- `not c`: negation gate (`size = c.size + 1`, `depth = c.depth`)
- `or cs`, `and cs`, `modq cs`: unbounded fan-in gates (`size = 1 + ∑ c.size`, `depth = 1 + max c.depth`) -/
inductive AC0pCircuit (q n : ℕ) : Type
  | var : Fin n → AC0pCircuit q n
  | const : Bool → AC0pCircuit q n
  | not : AC0pCircuit q n → AC0pCircuit q n
  | or : List (AC0pCircuit q n) → AC0pCircuit q n
  | and : List (AC0pCircuit q n) → AC0pCircuit q n
  | modq : List (AC0pCircuit q n) → AC0pCircuit q n

namespace AC0pCircuit

mutual
/-- Evaluate an `AC0pCircuit q n` on Boolean input `x : Fin n → Bool`. -/
def eval {q n : ℕ} : AC0pCircuit q n → (Fin n → Bool) → Bool
  | .var i, x => x i
  | .const b, _ => b
  | .not c, x => !(eval c x)
  | .or cs, x => (evalList cs x).any id
  | .and cs, x => (evalList cs x).all id
  | .modq cs, x => modqBool q (evalList cs x)

def evalList {q n : ℕ} : List (AC0pCircuit q n) → (Fin n → Bool) → List Bool
  | [], _ => []
  | c :: cs, x => eval c x :: evalList cs x
end

theorem evalList_eq_map {q n : ℕ} (cs : List (AC0pCircuit q n)) (x : Fin n → Bool) :
    evalList cs x = cs.map (fun c => c.eval x) := by
  induction cs with
  | nil => rfl
  | cons c tl ih => simp [evalList, ih]

@[simp] theorem eval_var {q n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    (AC0pCircuit.var (q := q) i).eval x = x i := rfl

@[simp] theorem eval_const {q n : ℕ} (b : Bool) (x : Fin n → Bool) :
    (AC0pCircuit.const (q := q) (n := n) b).eval x = b := rfl

@[simp] theorem eval_not {q n : ℕ} (c : AC0pCircuit q n) (x : Fin n → Bool) :
    (AC0pCircuit.not c).eval x = !(c.eval x) := rfl

theorem eval_or {q n : ℕ} (cs : List (AC0pCircuit q n)) (x : Fin n → Bool) :
    (AC0pCircuit.or cs).eval x = cs.any (fun c => c.eval x) := by
  simp [eval, evalList_eq_map]

theorem eval_and {q n : ℕ} (cs : List (AC0pCircuit q n)) (x : Fin n → Bool) :
    (AC0pCircuit.and cs).eval x = cs.all (fun c => c.eval x) := by
  simp [eval, evalList_eq_map]

theorem eval_modq {q n : ℕ} (cs : List (AC0pCircuit q n)) (x : Fin n → Bool) :
    (AC0pCircuit.modq cs).eval x = modqBool q (cs.map (fun c => c.eval x)) := by
  simp [eval, evalList_eq_map]

mutual
/-- Number of non-leaf gates in an `AC0pCircuit`. -/
def size {q n : ℕ} : AC0pCircuit q n → ℕ
  | .var _ => 0
  | .const _ => 0
  | .not c => c.size + 1
  | .or cs => 1 + sizeList cs
  | .and cs => 1 + sizeList cs
  | .modq cs => 1 + sizeList cs

def sizeList {q n : ℕ} : List (AC0pCircuit q n) → ℕ
  | [] => 0
  | c :: cs => c.size + sizeList cs
end

theorem sizeList_eq_sum {q n : ℕ} (cs : List (AC0pCircuit q n)) :
    sizeList cs = (cs.map size).sum := by
  induction cs with
  | nil => rfl
  | cons c tl ih => simp [sizeList, ih]

@[simp] theorem size_var {q n : ℕ} (i : Fin n) : (AC0pCircuit.var (q := q) i).size = 0 := rfl
@[simp] theorem size_const {q n : ℕ} (b : Bool) : (AC0pCircuit.const (q := q) (n := n) b).size = 0 := rfl
@[simp] theorem size_not {q n : ℕ} (c : AC0pCircuit q n) : (AC0pCircuit.not c).size = c.size + 1 := rfl

theorem size_or {q n : ℕ} (cs : List (AC0pCircuit q n)) :
    (AC0pCircuit.or cs).size = 1 + (cs.map size).sum := by
  simp [size, sizeList_eq_sum]

theorem size_and {q n : ℕ} (cs : List (AC0pCircuit q n)) :
    (AC0pCircuit.and cs).size = 1 + (cs.map size).sum := by
  simp [size, sizeList_eq_sum]

theorem size_modq {q n : ℕ} (cs : List (AC0pCircuit q n)) :
    (AC0pCircuit.modq cs).size = 1 + (cs.map size).sum := by
  simp [size, sizeList_eq_sum]

mutual
/-- Unbounded fan-in gate depth (`depth (var i) = 0`, `depth (const b) = 0`,
`depth (not c) = depth c`, and `+1` for each `or`, `and`, or `modq` layer). -/
def depth {q n : ℕ} : AC0pCircuit q n → ℕ
  | .var _ => 0
  | .const _ => 0
  | .not c => c.depth
  | .or cs => 1 + depthList cs
  | .and cs => 1 + depthList cs
  | .modq cs => 1 + depthList cs

def depthList {q n : ℕ} : List (AC0pCircuit q n) → ℕ
  | [] => 0
  | c :: cs => max c.depth (depthList cs)
end

theorem depthList_eq_foldr {q n : ℕ} (cs : List (AC0pCircuit q n)) :
    depthList cs = (cs.map depth).foldr max 0 := by
  induction cs with
  | nil => rfl
  | cons c tl ih => simp [depthList, ih]

@[simp] theorem depth_var {q n : ℕ} (i : Fin n) : (AC0pCircuit.var (q := q) i).depth = 0 := rfl
@[simp] theorem depth_const {q n : ℕ} (b : Bool) : (AC0pCircuit.const (q := q) (n := n) b).depth = 0 := rfl
@[simp] theorem depth_not {q n : ℕ} (c : AC0pCircuit q n) : (AC0pCircuit.not c).depth = c.depth := rfl

theorem depth_or {q n : ℕ} (cs : List (AC0pCircuit q n)) :
    (AC0pCircuit.or cs).depth = 1 + (cs.map depth).foldr max 0 := by
  simp [depth, depthList_eq_foldr]

theorem depth_and {q n : ℕ} (cs : List (AC0pCircuit q n)) :
    (AC0pCircuit.and cs).depth = 1 + (cs.map depth).foldr max 0 := by
  simp [depth, depthList_eq_foldr]

theorem depth_modq {q n : ℕ} (cs : List (AC0pCircuit q n)) :
    (AC0pCircuit.modq cs).depth = 1 + (cs.map depth).foldr max 0 := by
  simp [depth, depthList_eq_foldr]

theorem le_depthList_of_mem {q n : ℕ} {cs : List (AC0pCircuit q n)} {c : AC0pCircuit q n}
    (hc : c ∈ cs) : c.depth ≤ depthList cs := by
  induction cs with
  | nil => simp at hc
  | cons a tl ih =>
    simp only [List.mem_cons] at hc
    simp only [depthList]
    rcases hc with rfl | htl
    · exact le_max_left _ _
    · exact (ih htl).trans (le_max_right _ _)

theorem depthList_le {q n : ℕ} {cs : List (AC0pCircuit q n)} {B : ℕ}
    (h : ∀ c ∈ cs, c.depth ≤ B) : depthList cs ≤ B := by
  induction cs with
  | nil => simp [depthList]
  | cons a tl ih =>
    simp only [depthList]
    exact max_le (h a (by simp)) (ih (fun c hc => h c (by simp [hc])))

/-- Predicate characterizing the `MOD_q`-free `AC⁰` fragment. -/
def isAC0 {q n : ℕ} : AC0pCircuit q n → Prop
  | .var _ => True
  | .const _ => True
  | .not c => c.isAC0
  | .or cs => ∀ c ∈ cs, c.isAC0
  | .and cs => ∀ c ∈ cs, c.isAC0
  | .modq _ => False

mutual
/-- Variable/constant restriction on an `AC0pCircuit`: maps each variable `i : Fin n` to either
a variable `Sum.inl j : Fin m` or a constant `Sum.inr b : Bool`. -/
def restrict {q n m : ℕ} (ρ : Fin n → Fin m ⊕ Bool) : AC0pCircuit q n → AC0pCircuit q m
  | .var i => match ρ i with | .inl j => .var j | .inr b => .const b
  | .const b => .const b
  | .not c => .not (restrict ρ c)
  | .or cs => .or (restrictList ρ cs)
  | .and cs => .and (restrictList ρ cs)
  | .modq cs => .modq (restrictList ρ cs)

def restrictList {q n m : ℕ} (ρ : Fin n → Fin m ⊕ Bool) :
    List (AC0pCircuit q n) → List (AC0pCircuit q m)
  | [] => []
  | c :: cs => restrict ρ c :: restrictList ρ cs
end

/-- Induced input assignment from a restriction `ρ : Fin n → Fin m ⊕ Bool` and `x : Fin m → Bool`. -/
def applyRestrict {n m : ℕ} (ρ : Fin n → Fin m ⊕ Bool) (x : Fin m → Bool) : Fin n → Bool :=
  fun i => match ρ i with | .inl j => x j | .inr b => b

mutual
theorem eval_restrict {q n m : ℕ} (ρ : Fin n → Fin m ⊕ Bool)
    (c : AC0pCircuit q n) (x : Fin m → Bool) :
    (c.restrict ρ).eval x = c.eval (applyRestrict ρ x) := by
  cases c with
  | var i =>
    simp only [restrict, applyRestrict, eval]
    cases ρ i <;> rfl
  | const b => rfl
  | not c =>
    simp only [restrict, eval_not, eval_restrict ρ c x]
  | or cs =>
    simp only [restrict, eval, evalList_restrict ρ cs x]
  | and cs =>
    simp only [restrict, eval, evalList_restrict ρ cs x]
  | modq cs =>
    simp only [restrict, eval, evalList_restrict ρ cs x]

theorem evalList_restrict {q n m : ℕ} (ρ : Fin n → Fin m ⊕ Bool)
    (cs : List (AC0pCircuit q n)) (x : Fin m → Bool) :
    evalList (restrictList ρ cs) x = evalList cs (applyRestrict ρ x) := by
  cases cs with
  | nil => rfl
  | cons c tl =>
    simp only [restrictList, evalList, eval_restrict ρ c x, evalList_restrict ρ tl x]
end

mutual
theorem size_restrict_le {q n m : ℕ} (ρ : Fin n → Fin m ⊕ Bool) (c : AC0pCircuit q n) :
    (c.restrict ρ).size ≤ c.size := by
  cases c with
  | var i =>
    simp only [restrict, size_var]
    cases ρ i <;> simp
  | const b => simp [restrict]
  | not c =>
    simp only [restrict, size_not]
    exact Nat.add_le_add_right (size_restrict_le ρ c) 1
  | or cs =>
    simp only [restrict, size]
    exact Nat.add_le_add_left (sizeList_restrict_le ρ cs) 1
  | and cs =>
    simp only [restrict, size]
    exact Nat.add_le_add_left (sizeList_restrict_le ρ cs) 1
  | modq cs =>
    simp only [restrict, size]
    exact Nat.add_le_add_left (sizeList_restrict_le ρ cs) 1

theorem sizeList_restrict_le {q n m : ℕ} (ρ : Fin n → Fin m ⊕ Bool)
    (cs : List (AC0pCircuit q n)) :
    sizeList (restrictList ρ cs) ≤ sizeList cs := by
  cases cs with
  | nil => exact le_refl 0
  | cons c tl =>
    simp only [restrictList, sizeList]
    exact Nat.add_le_add (size_restrict_le ρ c) (sizeList_restrict_le ρ tl)
end

mutual
theorem depth_restrict_le {q n m : ℕ} (ρ : Fin n → Fin m ⊕ Bool) (c : AC0pCircuit q n) :
    (c.restrict ρ).depth ≤ c.depth := by
  cases c with
  | var i =>
    simp only [restrict, depth_var]
    cases ρ i <;> simp
  | const b => simp [restrict]
  | not c =>
    simp only [restrict, depth_not]
    exact depth_restrict_le ρ c
  | or cs =>
    simp only [restrict, depth]
    exact Nat.add_le_add_left (depthList_restrict_le ρ cs) 1
  | and cs =>
    simp only [restrict, depth]
    exact Nat.add_le_add_left (depthList_restrict_le ρ cs) 1
  | modq cs =>
    simp only [restrict, depth]
    exact Nat.add_le_add_left (depthList_restrict_le ρ cs) 1

theorem depthList_restrict_le {q n m : ℕ} (ρ : Fin n → Fin m ⊕ Bool)
    (cs : List (AC0pCircuit q n)) :
    depthList (restrictList ρ cs) ≤ depthList cs := by
  cases cs with
  | nil => exact le_refl 0
  | cons c tl =>
    simp only [restrictList, depthList]
    exact max_le_max (depth_restrict_le ρ c) (depthList_restrict_le ρ tl)
end

end AC0pCircuit

/-- Standalone `AC⁰` unbounded fan-in circuit (the `MOD_q`-free fragment). -/
inductive AC0Circuit (n : ℕ) : Type
  | var : Fin n → AC0Circuit n
  | const : Bool → AC0Circuit n
  | not : AC0Circuit n → AC0Circuit n
  | or : List (AC0Circuit n) → AC0Circuit n
  | and : List (AC0Circuit n) → AC0Circuit n

namespace AC0Circuit

mutual
def eval {n : ℕ} : AC0Circuit n → (Fin n → Bool) → Bool
  | .var i, x => x i
  | .const b, _ => b
  | .not c, x => !(eval c x)
  | .or cs, x => (evalList cs x).any id
  | .and cs, x => (evalList cs x).all id

def evalList {n : ℕ} : List (AC0Circuit n) → (Fin n → Bool) → List Bool
  | [], _ => []
  | c :: cs, x => eval c x :: evalList cs x
end

theorem evalList_eq_map {n : ℕ} (cs : List (AC0Circuit n)) (x : Fin n → Bool) :
    evalList cs x = cs.map (fun c => c.eval x) := by
  induction cs with
  | nil => rfl
  | cons c tl ih => simp [evalList, ih]

mutual
def size {n : ℕ} : AC0Circuit n → ℕ
  | .var _ => 0
  | .const _ => 0
  | .not c => c.size + 1
  | .or cs => 1 + sizeList cs
  | .and cs => 1 + sizeList cs

def sizeList {n : ℕ} : List (AC0Circuit n) → ℕ
  | [] => 0
  | c :: cs => c.size + sizeList cs
end

mutual
def depth {n : ℕ} : AC0Circuit n → ℕ
  | .var _ => 0
  | .const _ => 0
  | .not c => c.depth
  | .or cs => 1 + depthList cs
  | .and cs => 1 + depthList cs

def depthList {n : ℕ} : List (AC0Circuit n) → ℕ
  | [] => 0
  | c :: cs => max c.depth (depthList cs)
end

mutual
/-- Canonical embedding `AC⁰ ↪ AC⁰[q]` for every modulus `q`. -/
def toAC0p (q : ℕ) {n : ℕ} : AC0Circuit n → AC0pCircuit q n
  | .var i => .var i
  | .const b => .const b
  | .not c => .not (toAC0p q c)
  | .or cs => .or (toAC0pList q cs)
  | .and cs => .and (toAC0pList q cs)

def toAC0pList (q : ℕ) {n : ℕ} : List (AC0Circuit n) → List (AC0pCircuit q n)
  | [] => []
  | c :: cs => toAC0p q c :: toAC0pList q cs
end

mutual
theorem eval_toAC0p (q : ℕ) {n : ℕ} (c : AC0Circuit n) (x : Fin n → Bool) :
    (c.toAC0p q).eval x = c.eval x := by
  cases c with
  | var _ => rfl
  | const _ => rfl
  | not c => simp only [toAC0p, AC0pCircuit.eval_not, eval, eval_toAC0p q c x]
  | or cs => simp only [toAC0p, AC0pCircuit.eval, eval, evalList_toAC0p q cs x]
  | and cs => simp only [toAC0p, AC0pCircuit.eval, eval, evalList_toAC0p q cs x]

theorem evalList_toAC0p (q : ℕ) {n : ℕ} (cs : List (AC0Circuit n)) (x : Fin n → Bool) :
    AC0pCircuit.evalList (toAC0pList q cs) x = evalList cs x := by
  cases cs with
  | nil => rfl
  | cons c tl =>
    simp only [toAC0pList, AC0pCircuit.evalList, evalList, eval_toAC0p q c x,
      evalList_toAC0p q tl x]
end

mutual
theorem size_toAC0p (q : ℕ) {n : ℕ} (c : AC0Circuit n) :
    (c.toAC0p q).size = c.size := by
  cases c with
  | var _ => rfl
  | const _ => rfl
  | not c => simp only [toAC0p, AC0pCircuit.size_not, size, size_toAC0p q c]
  | or cs => simp only [toAC0p, AC0pCircuit.size, size, sizeList_toAC0p q cs]
  | and cs => simp only [toAC0p, AC0pCircuit.size, size, sizeList_toAC0p q cs]

theorem sizeList_toAC0p (q : ℕ) {n : ℕ} (cs : List (AC0Circuit n)) :
    AC0pCircuit.sizeList (toAC0pList q cs) = sizeList cs := by
  cases cs with
  | nil => rfl
  | cons c tl =>
    simp only [toAC0pList, AC0pCircuit.sizeList, sizeList, size_toAC0p q c,
      sizeList_toAC0p q tl]
end

mutual
theorem depth_toAC0p (q : ℕ) {n : ℕ} (c : AC0Circuit n) :
    (c.toAC0p q).depth = c.depth := by
  cases c with
  | var _ => rfl
  | const _ => rfl
  | not c => simp only [toAC0p, AC0pCircuit.depth_not, depth, depth_toAC0p q c]
  | or cs => simp only [toAC0p, AC0pCircuit.depth, depth, depthList_toAC0p q cs]
  | and cs => simp only [toAC0p, AC0pCircuit.depth, depth, depthList_toAC0p q cs]

theorem depthList_toAC0p (q : ℕ) {n : ℕ} (cs : List (AC0Circuit n)) :
    AC0pCircuit.depthList (toAC0pList q cs) = depthList cs := by
  cases cs with
  | nil => rfl
  | cons c tl =>
    simp only [toAC0pList, AC0pCircuit.depthList, depthList, depth_toAC0p q c,
      depthList_toAC0p q tl]
end

mutual
theorem isAC0_toAC0p (q : ℕ) {n : ℕ} (c : AC0Circuit n) :
    (c.toAC0p q).isAC0 := by
  cases c with
  | var _ => simp [toAC0p, AC0pCircuit.isAC0]
  | const _ => simp [toAC0p, AC0pCircuit.isAC0]
  | not c =>
    simp only [toAC0p, AC0pCircuit.isAC0]
    exact isAC0_toAC0p q c
  | or cs =>
    simp only [toAC0p, AC0pCircuit.isAC0]
    exact isAC0_toAC0pList q cs
  | and cs =>
    simp only [toAC0p, AC0pCircuit.isAC0]
    exact isAC0_toAC0pList q cs

theorem isAC0_toAC0pList (q : ℕ) {n : ℕ} (cs : List (AC0Circuit n)) :
    ∀ a ∈ toAC0pList q cs, a.isAC0 := by
  cases cs with
  | nil => intro a ha; simp [toAC0pList] at ha
  | cons c tl =>
    intro a ha
    simp only [toAC0pList, List.mem_cons] at ha
    rcases ha with rfl | htl
    · exact isAC0_toAC0p q c
    · exact isAC0_toAC0pList q tl a htl
end

end AC0Circuit

/-! ### Standard Target Boolean Functions -/

/-- Hamming weight of `x : Fin n → Bool`. -/
def hammingWeight {n : ℕ} (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => x i = true)).card

/-- Unbounded-fan-in `MOD_q` Boolean function: `true` iff `hammingWeight x % q ≠ 0`. -/
def modqFn (q n : ℕ) (x : Fin n → Bool) : Bool :=
  decide (hammingWeight x % q ≠ 0)

/-- `Parity_n(x)`: `true` iff `hammingWeight x` is odd. -/
def parityFn (n : ℕ) (x : Fin n → Bool) : Bool :=
  modqFn 2 n x

/-- `MOD_3(x)`: `true` iff `hammingWeight x % 3 ≠ 0`. -/
def mod3Fn (n : ℕ) (x : Fin n → Bool) : Bool :=
  modqFn 3 n x

/-- Complementary `MOD_3 = 0` indicator: `true` iff `3 ∣ hammingWeight x`. -/
def mod3ZeroFn (n : ℕ) (x : Fin n → Bool) : Bool :=
  decide (hammingWeight x % 3 = 0)

/-- Exact threshold function `TH_t(x)`: `true` iff `t ≤ hammingWeight x`. -/
def threshFn (n t : ℕ) (x : Fin n → Bool) : Bool :=
  decide (t ≤ hammingWeight x)

/-- Majority function `MAJ_n(x)`: `true` iff strictly more than `n / 2` inputs are `true`. -/
def majFn (n : ℕ) (x : Fin n → Bool) : Bool :=
  decide (n / 2 < hammingWeight x)

/-! ### Arbitrary-Fan-Out Topological DAG `AC⁰[q]` Circuits (`AC0pDAG`) -/

/-- A wire entering gate `k` of a topological DAG: an input variable, a constant, or an earlier gate. -/
inductive DAGWire (n k : ℕ) : Type
  | var : Fin n → DAGWire n k
  | const : Bool → DAGWire n k
  | gate : Fin k → DAGWire n k

/-- One gate at index `k` of a topological `AC⁰[q]` DAG (arbitrary fan-out across gates). -/
inductive DAGGate (n k : ℕ) : Type
  | not : DAGWire n k → DAGGate n k
  | or : List (DAGWire n k) → DAGGate n k
  | and : List (DAGWire n k) → DAGGate n k
  | modq : List (DAGWire n k) → DAGGate n k

/-- Genuine arbitrary-fan-out acyclic `AC⁰[q]` circuit with `numGates` gates in topological order. -/
structure AC0pDAG (q n : ℕ) where
  numGates : ℕ
  gates : (g : Fin numGates) → DAGGate n g.val
  output : DAGWire n numGates

namespace AC0pDAG

def evalWire {n k : ℕ} (prev : Fin k → Bool) (x : Fin n → Bool) : DAGWire n k → Bool
  | .var i => x i
  | .const b => b
  | .gate h => prev h

def evalGate (q : ℕ) {n k : ℕ} (prev : Fin k → Bool) (x : Fin n → Bool) : DAGGate n k → Bool
  | .not w => !(evalWire prev x w)
  | .or ws => ws.any (evalWire prev x)
  | .and ws => ws.all (evalWire prev x)
  | .modq ws => modqBool q (ws.map (evalWire prev x))

/-- Evaluate gate `k` (`k < C.numGates`) of an `AC0pDAG` by strong recursion on `k`. -/
def evalGateIdx {q n : ℕ} (C : AC0pDAG q n) (x : Fin n → Bool) :
    (k : ℕ) → k < C.numGates → Bool
  | k, hk =>
    let prev : Fin k → Bool := fun h => evalGateIdx C x h.val (lt_trans h.isLt hk)
    evalGate q prev x (C.gates ⟨k, hk⟩)
termination_by k _ => k

/-- Evaluate an `AC0pDAG q n` on Boolean input `x`. -/
def eval {q n : ℕ} (C : AC0pDAG q n) (x : Fin n → Bool) : Bool :=
  evalWire (fun h => C.evalGateIdx x h.val h.isLt) x C.output

/-- Total gate count of an `AC0pDAG`. -/
def size {q n : ℕ} (C : AC0pDAG q n) : ℕ := C.numGates

def wireDepth {n k : ℕ} (prevD : Fin k → ℕ) : DAGWire n k → ℕ
  | .var _ => 0
  | .const _ => 0
  | .gate h => prevD h

def gateDepth {n k : ℕ} (prevD : Fin k → ℕ) : DAGGate n k → ℕ
  | .not w => wireDepth prevD w
  | .or ws => 1 + (ws.map (wireDepth prevD)).foldr max 0
  | .and ws => 1 + (ws.map (wireDepth prevD)).foldr max 0
  | .modq ws => 1 + (ws.map (wireDepth prevD)).foldr max 0

def depthGateIdx {q n : ℕ} (C : AC0pDAG q n) : (k : ℕ) → k < C.numGates → ℕ
  | k, hk =>
    let prevD : Fin k → ℕ := fun h => depthGateIdx C h.val (lt_trans h.isLt hk)
    gateDepth prevD (C.gates ⟨k, hk⟩)
termination_by k _ => k

/-- Depth of the output wire of an `AC0pDAG`. -/
def depth {q n : ℕ} (C : AC0pDAG q n) : ℕ :=
  wireDepth (fun h => C.depthGateIdx h.val h.isLt) C.output

end AC0pDAG

/-! ## Section 2: Explicit 4-Element Field `GF4` (`𝔽_4 = 𝔽_2[ω] / (ω² + ω + 1)`) -/

/-- Explicit 4-element finite field `𝔽_4 = {0, 1, ω, ω²}` of characteristic `2`. -/
inductive GF4 : Type
  | zero
  | one
  | omega
  | omega2
  deriving DecidableEq, Repr

namespace GF4

def add : GF4 → GF4 → GF4
  | zero, x => x
  | x, zero => x
  | one, one => zero
  | omega, omega => zero
  | omega2, omega2 => zero
  | one, omega => omega2
  | omega, one => omega2
  | one, omega2 => omega
  | omega2, one => omega
  | omega, omega2 => one
  | omega2, omega => one

def mul : GF4 → GF4 → GF4
  | zero, _ => zero
  | _, zero => zero
  | one, x => x
  | x, one => x
  | omega, omega => omega2
  | omega2, omega2 => omega
  | omega, omega2 => one
  | omega2, omega => one

def inv : GF4 → GF4
  | zero => zero
  | one => one
  | omega => omega2
  | omega2 => omega

instance : Zero GF4 := ⟨GF4.zero⟩
instance : One GF4 := ⟨GF4.one⟩
instance : Add GF4 := ⟨GF4.add⟩
instance : Neg GF4 := ⟨id⟩
instance : Sub GF4 := ⟨GF4.add⟩
instance : Mul GF4 := ⟨GF4.mul⟩
instance : Inv GF4 := ⟨GF4.inv⟩

instance : Fintype GF4 where
  elems := {zero, one, omega, omega2}
  complete := by intro x; cases x <;> simp

theorem card_eq_four : Fintype.card GF4 = 4 := by decide

instance : Field GF4 where
  add_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  zero_add := by intro a; cases a <;> rfl
  add_zero := by intro a; cases a <;> rfl
  nsmul := nsmulRec
  add_comm := by intro a b; cases a <;> cases b <;> rfl
  zsmul := zsmulRec
  neg_add_cancel := by intro a; cases a <;> rfl
  sub_eq_add_neg := by intro a b; cases a <;> cases b <;> rfl
  mul_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  one_mul := by intro a; cases a <;> rfl
  mul_one := by intro a; cases a <;> rfl
  zero_mul := by intro a; cases a <;> rfl
  mul_zero := by intro a; cases a <;> rfl
  left_distrib := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  right_distrib := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  mul_comm := by intro a b; cases a <;> cases b <;> rfl
  exists_pair_ne := ⟨zero, one, by decide⟩
  mul_inv_cancel := by intro a ha; cases a <;> first | exact absurd rfl ha | rfl
  inv_zero := rfl
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

theorem two_eq_zero : (2 : GF4) = 0 := by rfl

instance : CharP GF4 2 := by
  refine ⟨fun n => ?_⟩
  have hcast : ∀ k : ℕ, (k : GF4) = if k % 2 = 0 then 0 else 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, ih]
      by_cases h : k % 2 = 0
      · have h1 : (k + 1) % 2 ≠ 0 := by omega
        simp [h, h1]
      · have h1 : (k + 1) % 2 = 0 := by omega
        simp only [h, ↓reduceIte, h1]
        rfl
  rw [hcast n, Nat.dvd_iff_mod_eq_zero]
  by_cases h : n % 2 = 0
  · simp [h]
  · simp only [h, ↓reduceIte, iff_false]
    decide

theorem omega_sq : omega ^ 2 = omega2 := by
  rw [sq]; rfl

theorem omega_cube : omega ^ 3 = 1 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, omega_sq]; rfl

theorem omega_poly : omega ^ 2 + omega + 1 = 0 := by
  rw [omega_sq]; rfl

theorem omega_ne_one : omega ≠ (1 : GF4) := by decide
theorem omega_ne_zero : omega ≠ (0 : GF4) := by decide
theorem one_ne_zero' : (1 : GF4) ≠ 0 := by decide

theorem cube_eq_one {z : GF4} (hz : z ≠ 0) : z ^ 3 = 1 := by
  cases z with
  | zero => exact absurd rfl hz
  | one => rfl
  | omega => exact omega_cube
  | omega2 => rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, sq]; rfl

theorem indicator_eq {u : GF4} (hu : u ≠ 0) :
    1 + u + u ^ 2 = if u = 1 then 1 else 0 := by
  cases u with
  | zero => exact absurd rfl hu
  | one => rw [sq]; rfl
  | omega => rw [sq]; rfl
  | omega2 => rw [sq]; rfl

/-- Canonical ring embedding `ZMod 2 →+* GF4`. -/
def zmod2ToGF4 : ZMod 2 →+* GF4 where
  toFun := fun a => if a = 0 then 0 else 1
  map_one' := by
    have h : (1 : ZMod 2) ≠ 0 := by decide
    simp [h]
  map_mul' := by intro a b; fin_cases a <;> fin_cases b <;> decide
  map_zero' := by simp
  map_add' := by intro a b; fin_cases a <;> fin_cases b <;> decide

theorem zmod2ToGF4_injective : Function.Injective zmod2ToGF4 := by
  intro a b h
  fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; revert h; decide)

/-- Mapping `Fin 3 → GF4` onto the 3rd roots of unity `{1, ω, ω²}`. -/
def root3 : Fin 3 → GF4
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => omega
  | ⟨2, _⟩ => omega2

theorem root3_ne_zero (a : Fin 3) : root3 a ≠ 0 := by
  fin_cases a <;> decide

theorem root3_cube (a : Fin 3) : (root3 a) ^ 3 = 1 :=
  cube_eq_one (root3_ne_zero a)

theorem root3_eq_omega_pow (a : Fin 3) : root3 a = omega ^ a.val := by
  fin_cases a
  · rfl
  · simp [root3]
  · simp [root3, omega_sq]

theorem root3_injective : Function.Injective root3 := by
  intro a b h
  fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; revert h; decide)

end GF4

/-! ## Section 3: Exact Finite-Seed Probabilistic Polynomial Approximation (Zero `MeasureTheory`) -/

/-- Canonical embedding `Bool → ZMod p` (`false ↦ 0, true ↦ 1`). -/
def boolToZMod (p : ℕ) (b : Bool) : ZMod p :=
  if b then 1 else 0

@[simp] theorem boolToZMod_false (p : ℕ) : boolToZMod p false = 0 := rfl
@[simp] theorem boolToZMod_true (p : ℕ) : boolToZMod p true = 1 := rfl

theorem boolToZMod_not (p : ℕ) (b : Bool) :
    boolToZMod p (!b) = 1 - boolToZMod p b := by
  cases b <;> simp [boolToZMod]

theorem boolToZMod_injective (p : ℕ) [Fact p.Prime] : Function.Injective (boolToZMod p) := by
  intro a b h
  cases a <;> cases b <;> simp only [boolToZMod, ↓reduceIte, Bool.false_eq_true] at h ⊢
  · exact absurd h.symm one_ne_zero
  · exact absurd h one_ne_zero

theorem list_map_boolToZMod_sum (p : ℕ) (bs : List Bool) :
    (bs.map (boolToZMod p)).sum = ((bs.count true : ℕ) : ZMod p) := by
  induction bs with
  | nil => simp
  | cons b tl ih =>
    cases b <;> simp [ih, add_comm]

/-! ### `MvPolynomial` Degree Helpers -/

theorem totalDegree_sub_le {σ R : Type*} [CommRing R] (a b : MvPolynomial σ R) :
    (a - b).totalDegree ≤ max a.totalDegree b.totalDegree := by
  rw [sub_eq_add_neg]
  calc
    (a + -b).totalDegree ≤ max a.totalDegree (-b).totalDegree := MvPolynomial.totalDegree_add a (-b)
    _ = max a.totalDegree b.totalDegree := by simp

theorem totalDegree_one_sub_le {σ R : Type*} [CommRing R] (a : MvPolynomial σ R) :
    (1 - a).totalDegree ≤ a.totalDegree := by
  calc
    (1 - a).totalDegree ≤ max (1 : MvPolynomial σ R).totalDegree a.totalDegree :=
      totalDegree_sub_le 1 a
    _ = a.totalDegree := by simp [MvPolynomial.totalDegree_one]

theorem totalDegree_list_sum_le {σ R : Type*} [CommSemiring R]
    (ps : List (MvPolynomial σ R)) {D : ℕ} (h : ∀ q ∈ ps, q.totalDegree ≤ D) :
    ps.sum.totalDegree ≤ D := by
  induction ps with
  | nil => simp
  | cons q tl ih =>
    simp only [List.sum_cons]
    exact (MvPolynomial.totalDegree_add q tl.sum).trans
      (max_le (h q (by simp)) (ih (fun r hr => h r (by simp [hr]))))

theorem totalDegree_map_le {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (P : MvPolynomial σ R) :
    (MvPolynomial.map f P).totalDegree ≤ P.totalDegree := by
  simp only [MvPolynomial.totalDegree]
  refine Finset.sup_mono ?_
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map] at hm
  rw [MvPolynomial.mem_support_iff]
  intro h0
  exact hm (by rw [h0, map_zero])

theorem totalDegree_bind₁_le {σ τ R : Type*} [CommSemiring R]
    (f : σ → MvPolynomial τ R) (K : ℕ) (hf : ∀ i, (f i).totalDegree ≤ K)
    (P : MvPolynomial σ R) :
    (MvPolynomial.bind₁ f P).totalDegree ≤ K * P.totalDegree := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  rw [Finset.sup_le_iff]
  intro s hs
  rw [MvPolynomial.bind₁_monomial]
  have h1 : (MvPolynomial.C (P.coeff s) * s.prod (fun i k => (f i) ^ k)).totalDegree ≤
      (MvPolynomial.C (P.coeff s)).totalDegree +
        (s.prod (fun i k => (f i) ^ k)).totalDegree :=
    MvPolynomial.totalDegree_mul _ _
  have h2 : (s.prod (fun i k => (f i) ^ k)).totalDegree ≤
      ∑ i ∈ s.support, ((f i) ^ (s i)).totalDegree :=
    MvPolynomial.totalDegree_finsetProd s.support (fun i => (f i) ^ (s i))
  have h3 : ∑ i ∈ s.support, ((f i) ^ (s i)).totalDegree ≤ ∑ i ∈ s.support, K * s i := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    calc
      ((f i) ^ (s i)).totalDegree ≤ s i * (f i).totalDegree := MvPolynomial.totalDegree_pow _ _
      _ ≤ s i * K := Nat.mul_le_mul_left _ (hf i)
      _ = K * s i := Nat.mul_comm _ _
  have h4 : ∑ i ∈ s.support, K * s i = K * (s.sum (fun _ k => k)) := by
    rw [← Finset.mul_sum, Finsupp.sum]
  have h5 : s.sum (fun _ k => k) ≤ P.totalDegree := by
    rw [MvPolynomial.totalDegree]
    exact Finset.le_sup (f := fun m : σ →₀ ℕ => m.sum (fun _ e => e)) hs
  calc
    (MvPolynomial.C (P.coeff s) * s.prod (fun i k => (f i) ^ k)).totalDegree
      ≤ 0 + ∑ i ∈ s.support, K * s i := by
        rw [MvPolynomial.totalDegree_C] at h1
        exact h1.trans (Nat.add_le_add_left (h2.trans h3) 0)
    _ = K * (s.sum (fun _ k => k)) := by rw [zero_add, h4]
    _ ≤ K * P.totalDegree := Nat.mul_le_mul_left K h5

theorem eval_bind₁ {σ τ R : Type*} [CommSemiring R]
    (g : τ → R) (h : σ → MvPolynomial τ R) (φ : MvPolynomial σ R) :
    (MvPolynomial.bind₁ h φ).eval g = φ.eval (fun i => (h i).eval g) :=
  MvPolynomial.eval₂Hom_bind₁ (RingHom.id R) g h φ

/-! ### Exact Gate-by-Gate Probabilistic Polynomial Lemmas -/

/-- Exact degree-`(p - 1)` Fermat polynomial for an unbounded fan-in `MOD_p` gate over `ZMod p`. -/
noncomputable def modpGatePoly (p : ℕ) {n : ℕ} (ps : List (MvPolynomial (Fin n) (ZMod p))) :
    MvPolynomial (Fin n) (ZMod p) :=
  ps.sum ^ (p - 1)

theorem modpGatePoly_totalDegree_le (p : ℕ) {n : ℕ}
    (ps : List (MvPolynomial (Fin n) (ZMod p))) {D : ℕ}
    (h : ∀ q ∈ ps, q.totalDegree ≤ D) :
    (modpGatePoly p ps).totalDegree ≤ (p - 1) * D := by
  calc
    (ps.sum ^ (p - 1)).totalDegree ≤ (p - 1) * ps.sum.totalDegree :=
      MvPolynomial.totalDegree_pow _ _
    _ ≤ (p - 1) * D := Nat.mul_le_mul_left _ (totalDegree_list_sum_le ps h)

theorem modpGatePoly_eval_exact (p : ℕ) [Fact p.Prime] {n : ℕ}
    (ps : List (MvPolynomial (Fin n) (ZMod p))) (bs : List Bool) (v : Fin n → ZMod p)
    (heval : ps.map (MvPolynomial.eval v) = bs.map (boolToZMod p)) :
    (modpGatePoly p ps).eval v = boolToZMod p (modqBool p bs) := by
  have hp : p.Prime := Fact.out
  have hp1 : 1 ≤ p - 1 := by have := hp.two_le; omega
  have hsum : (ps.sum).eval v = ((bs.count true : ℕ) : ZMod p) := by
    rw [map_list_sum, heval, list_map_boolToZMod_sum]
  simp only [modpGatePoly, map_pow, hsum, modqBool]
  by_cases hdiv : bs.count true % p = 0
  · have hzero : ((bs.count true : ℕ) : ZMod p) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]
      exact Nat.dvd_of_mod_eq_zero hdiv
    simp only [hdiv, ne_eq, not_true_eq_false, decide_false, boolToZMod_false, hzero]
    exact zero_pow (by omega)
  · have hne : ((bs.count true : ℕ) : ZMod p) ≠ 0 := by
      intro hzero
      rw [ZMod.natCast_eq_zero_iff] at hzero
      exact hdiv (Nat.mod_eq_zero_of_dvd hzero)
    simp only [hdiv, ne_eq, not_false_eq_true, decide_true, boolToZMod_true]
    exact ZMod.pow_card_sub_one_eq_one hne

/-- `ℓ`-seed Razborov–Smolensky randomized polynomial for an unbounded fan-in `OR` gate over `ZMod p`. -/
noncomputable def orGatePoly (p ℓ m : ℕ) {n : ℕ} (ps : List (MvPolynomial (Fin n) (ZMod p)))
    (r : Fin ℓ → Fin m → ZMod p) : MvPolynomial (Fin n) (ZMod p) :=
  1 - ∏ j : Fin ℓ, (1 - (∑ i : Fin m, MvPolynomial.C (r j i) * ps.getD i.val 0) ^ (p - 1))

theorem orGatePoly_totalDegree_le (p ℓ m : ℕ) {n : ℕ}
    (ps : List (MvPolynomial (Fin n) (ZMod p)))
    (r : Fin ℓ → Fin m → ZMod p) {D : ℕ}
    (h : ∀ q ∈ ps, q.totalDegree ≤ D) :
    (orGatePoly p ℓ m ps r).totalDegree ≤ (p - 1) * ℓ * D := by
  unfold orGatePoly
  refine (totalDegree_one_sub_le _).trans ?_
  refine (MvPolynomial.totalDegree_finsetProd (Finset.univ : Finset (Fin ℓ))
    (fun j => 1 - (∑ i : Fin m, MvPolynomial.C (r j i) * ps.getD i.val 0) ^ (p - 1))).trans ?_
  have hterm : ∀ j : Fin ℓ,
      (1 - (∑ i : Fin m, MvPolynomial.C (r j i) * ps.getD i.val 0) ^ (p - 1)).totalDegree ≤
      (p - 1) * D := by
    intro j
    refine (totalDegree_one_sub_le _).trans ?_
    refine (MvPolynomial.totalDegree_pow _ _).trans ?_
    refine Nat.mul_le_mul_left _ ?_
    refine (MvPolynomial.totalDegree_finsetSum (Finset.univ : Finset (Fin m))
      (fun i => MvPolynomial.C (r j i) * ps.getD i.val 0)).trans ?_
    rw [Finset.sup_le_iff]
    intro i _
    have hget : (ps.getD i.val 0).totalDegree ≤ D := by
      by_cases hi : i.val < ps.length
      · have hgd : ps.getD i.val 0 = ps[i.val] := by simp [List.getD, hi]
        rw [hgd]
        exact h ps[i.val] (List.getElem_mem hi)
      · have hgd : ps.getD i.val 0 = 0 := by
          simp [List.getD, List.getElem?_eq_none (Nat.le_of_not_lt hi)]
        rw [hgd]
        simp
    calc
      (MvPolynomial.C (r j i) * ps.getD i.val 0).totalDegree
        ≤ (MvPolynomial.C (r j i)).totalDegree + (ps.getD i.val 0).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
      _ = (ps.getD i.val 0).totalDegree := by simp [MvPolynomial.totalDegree_C]
      _ ≤ D := hget
  refine (Finset.sum_le_sum (fun j _ => hterm j)).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  exact le_of_eq (by ring)

/-- Pure finite bijection counting lemma: for any nonzero vector `y : Fin m → ZMod p`,
exact cardinality of `{v | ∑ v_i y_i = 0}` times `p` equals `|Fin m → ZMod p|`. -/
theorem inner_prod_zero_card_mul_eq (p m : ℕ) [Fact p.Prime]
    (y : Fin m → ZMod p) (hy : ∃ i₀ : Fin m, y i₀ ≠ 0) :
    (Finset.univ.filter (fun v : Fin m → ZMod p => ∑ i : Fin m, v i * y i = 0)).card * p =
    Fintype.card (Fin m → ZMod p) := by
  rcases hy with ⟨i₀, hi₀⟩
  let Bad := Finset.univ.filter (fun v : Fin m → ZMod p => ∑ i : Fin m, v i * y i = 0)
  have hsum_upd : ∀ (w : Fin m → ZMod p) (a : ZMod p),
      ∑ i : Fin m, Function.update w i₀ a i * y i =
      (∑ i : Fin m, w i * y i) + (a - w i₀) * y i₀ := by
    intro w a
    have h1 := Finset.add_sum_erase (s := Finset.univ) (f := fun i => Function.update w i₀ a i * y i)
      (Finset.mem_univ i₀)
    have h2 := Finset.add_sum_erase (s := Finset.univ) (f := fun i => w i * y i)
      (Finset.mem_univ i₀)
    have herase : ∑ i ∈ Finset.univ.erase i₀, Function.update w i₀ a i * y i =
        ∑ i ∈ Finset.univ.erase i₀, w i * y i := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
      simp [Function.update_of_ne hne]
    rw [← h1, ← h2, herase, Function.update_self]
    ring
  let e : {v : Fin m → ZMod p // v ∈ Bad} × ZMod p ≃ (Fin m → ZMod p) :=
    { toFun := fun ⟨⟨v, _⟩, c⟩ => Function.update v i₀ (v i₀ + c)
      invFun := fun w =>
        let c := (y i₀)⁻¹ * (∑ i : Fin m, w i * y i)
        let v := Function.update w i₀ (w i₀ - c)
        have hv : v ∈ Bad := by
          simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, v, c]
          rw [hsum_upd]
          have hmul : (w i₀ - (y i₀)⁻¹ * ∑ i, w i * y i - w i₀) * y i₀ =
              -(∑ i, w i * y i) := by
            calc
              (w i₀ - (y i₀)⁻¹ * ∑ i, w i * y i - w i₀) * y i₀
                = -((∑ i, w i * y i) * ((y i₀)⁻¹ * y i₀)) := by ring
              _ = -(∑ i, w i * y i) := by rw [inv_mul_cancel₀ hi₀, mul_one]
          rw [hmul, add_neg_cancel]
        (⟨v, hv⟩, c)
      left_inv := by
        rintro ⟨⟨v, hv⟩, c⟩
        simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        have hc : (y i₀)⁻¹ * ∑ i, Function.update v i₀ (v i₀ + c) i * y i = c := by
          rw [hsum_upd, hv, zero_add]
          calc
            (y i₀)⁻¹ * ((v i₀ + c - v i₀) * y i₀) = c * ((y i₀)⁻¹ * y i₀) := by ring
            _ = c := by rw [inv_mul_cancel₀ hi₀, mul_one]
        apply Prod.ext
        · apply Subtype.ext
          funext i
          dsimp only
          rw [hc]
          by_cases h : i = i₀
          · subst h; simp
          · simp [Function.update_of_ne h]
        · exact hc
      right_inv := by
        intro w
        funext i
        dsimp only
        by_cases h : i = i₀
        · subst h; simp
        · simp [Function.update_of_ne h] }
  have hcard := Fintype.card_congr e
  simp only [Fintype.card_prod, Fintype.card_coe, ZMod.card] at hcard
  exact hcard

/-- Exact `OR`-gate finite-seed error bound: for EVERY Boolean vector `bs : List Bool` of length `m`,
the number of seeds `r : Fin ℓ → Fin m → ZMod p` where `orGatePoly` disagrees with
`bs.any id` satisfies `Bad.card * p ^ ℓ ≤ |Seed|`. -/
theorem orGatePoly_error_card_le (p ℓ m : ℕ) [Fact p.Prime] {n : ℕ}
    (ps : List (MvPolynomial (Fin n) (ZMod p))) (bs : List Bool) (v : Fin n → ZMod p)
    (hm : ps.length = m)
    (heval : ps.map (MvPolynomial.eval v) = bs.map (boolToZMod p)) :
    (Finset.univ.filter (fun r : Fin ℓ → Fin m → ZMod p =>
      (orGatePoly p ℓ m ps r).eval v ≠ boolToZMod p (bs.any id))).card * p ^ ℓ ≤
    Fintype.card (Fin ℓ → Fin m → ZMod p) := by
  have hp : p.Prime := Fact.out
  have hlen : ps.length = bs.length := by
    have := congrArg List.length heval
    simpa using this
  have hbm : bs.length = m := hlen.symm.trans hm
  have hget : ∀ i : Fin m, (ps.getD i.val 0).eval v = boolToZMod p (bs[i.val]'(hbm.symm ▸ i.isLt)) := by
    intro i
    have hi_ps : i.val < ps.length := hm.symm ▸ i.isLt
    have hi_bs : i.val < bs.length := hbm.symm ▸ i.isLt
    have hgd : ps.getD i.val 0 = ps[i.val] := by simp [List.getD, hi_ps]
    rw [hgd]
    have h := congrArg (fun l => l[i.val]?) heval
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hi_ps,
      List.getElem?_eq_getElem hi_bs] at h
    simpa using h
  have heval_or : ∀ r : Fin ℓ → Fin m → ZMod p,
      (orGatePoly p ℓ m ps r).eval v =
      1 - ∏ j : Fin ℓ, (1 - (∑ i : Fin m, r j i * (ps.getD i.val 0).eval v) ^ (p - 1)) := by
    intro r
    simp [orGatePoly, map_sub, map_one, map_prod, map_pow, map_sum, map_mul]
  by_cases hany : bs.any id = true
  · have hex : ∃ i₀ : Fin m, (ps.getD i₀.val 0).eval v ≠ 0 := by
      rw [List.any_eq_true] at hany
      rcases hany with ⟨b, hb, hbtrue⟩
      rw [id_eq] at hbtrue; subst hbtrue
      rcases List.mem_iff_getElem.mp hb with ⟨idx, hidx, hval⟩
      refine ⟨⟨idx, hbm ▸ hidx⟩, ?_⟩
      rw [hget ⟨idx, hbm ▸ hidx⟩]
      simp [hval]
    let y : Fin m → ZMod p := fun i => (ps.getD i.val 0).eval v
    let SingleBad : Finset (Fin m → ZMod p) :=
      Finset.univ.filter (fun w => ∑ i, w i * y i = 0)
    have hfilter_eq : Finset.univ.filter (fun r : Fin ℓ → Fin m → ZMod p =>
        (orGatePoly p ℓ m ps r).eval v ≠ boolToZMod p (bs.any id)) =
        Finset.univ.filter (fun r : Fin ℓ → Fin m → ZMod p => ∀ j : Fin ℓ, r j ∈ SingleBad) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hany, boolToZMod_true, heval_or,
        SingleBad]
      constructor
      · intro hne j
        by_contra hnz
        have hpow : (∑ i : Fin m, r j i * y i) ^ (p - 1) = 1 :=
          ZMod.pow_card_sub_one_eq_one hnz
        have hprod0 : ∏ k : Fin ℓ, (1 - (∑ i : Fin m, r k i * y i) ^ (p - 1)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hpow, sub_self])
        exact hne (by rw [hprod0, sub_zero])
      · intro hall heq
        have hprod1 : ∏ k : Fin ℓ, (1 - (∑ i : Fin m, r k i * y i) ^ (p - 1)) = 1 := by
          refine Finset.prod_eq_one (fun k _ => ?_)
          have hk := hall k
          have hp1 : p - 1 ≠ 0 := by have := hp.two_le; omega
          rw [hk, zero_pow hp1, sub_zero]
        rw [hprod1, sub_self] at heq
        exact one_ne_zero heq.symm
    rw [hfilter_eq]
    let eAll : {r : Fin ℓ → Fin m → ZMod p // ∀ j, r j ∈ SingleBad} ≃
        (Fin ℓ → {w : Fin m → ZMod p // w ∈ SingleBad}) :=
      { toFun := fun ⟨r, hr⟩ j => ⟨r j, hr j⟩
        invFun := fun f => ⟨fun j => (f j).1, fun j => (f j).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hcard_all : (Finset.univ.filter (fun r : Fin ℓ → Fin m → ZMod p =>
        ∀ j : Fin ℓ, r j ∈ SingleBad)).card = SingleBad.card ^ ℓ := by
      have h1 : (Finset.univ.filter (fun r : Fin ℓ → Fin m → ZMod p =>
          ∀ j : Fin ℓ, r j ∈ SingleBad)).card =
          Fintype.card {r : Fin ℓ → Fin m → ZMod p // ∀ j, r j ∈ SingleBad} := by
        rw [← Fintype.card_coe]
        refine Fintype.card_congr ?_
        exact { toFun := fun ⟨r, hr⟩ => ⟨r, (Finset.mem_filter.mp hr).2⟩
                invFun := fun ⟨r, hr⟩ => ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
      rw [h1, Fintype.card_congr eAll, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    rw [hcard_all, ← mul_pow, inner_prod_zero_card_mul_eq p m y hex]
    simp only [Fintype.card_fun, Fintype.card_fin, le_refl]
  · have hall_false : bs.any id = false := by cases h : bs.any id <;> simp_all
    have hzero : ∀ i : Fin m, (ps.getD i.val 0).eval v = 0 := by
      intro i
      rw [hget i]
      have hbi : bs[i.val]'(hbm.symm ▸ i.isLt) = false := by
        by_contra hne
        have htrue : bs[i.val]'(hbm.symm ▸ i.isLt) = true := by
          cases h : bs[i.val]'(hbm.symm ▸ i.isLt) <;> simp_all
        have : bs.any id = true := List.any_eq_true.mpr ⟨true, htrue ▸ List.getElem_mem _, rfl⟩
        rw [this] at hall_false
        exact Bool.noConfusion hall_false
      simp [hbi]
    have hempty : Finset.univ.filter (fun r : Fin ℓ → Fin m → ZMod p =>
        (orGatePoly p ℓ m ps r).eval v ≠ boolToZMod p (bs.any id)) = ∅ := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_not, hall_false, boolToZMod_false, heval_or]
      have hp1 : p - 1 ≠ 0 := by have := hp.two_le; omega
      have hprod1 : ∏ j : Fin ℓ, (1 - (∑ i : Fin m, r j i * (ps.getD i.val 0).eval v) ^ (p - 1)) = 1 := by
        refine Finset.prod_eq_one (fun j _ => ?_)
        have hs0 : ∑ i : Fin m, r j i * (ps.getD i.val 0).eval v = 0 :=
          Finset.sum_eq_zero (fun i _ => by rw [hzero i, mul_zero])
        rw [hs0, zero_pow hp1, sub_zero]
      rw [hprod1, sub_self]
    rw [hempty, Finset.card_empty, zero_mul]
    exact Nat.zero_le _

/-- Dual `ℓ`-seed Razborov–Smolensky randomized polynomial for an unbounded fan-in `AND` gate
via De Morgan (`1 - OR(1 - y)`). -/
noncomputable def andGatePoly (p ℓ m : ℕ) {n : ℕ} (ps : List (MvPolynomial (Fin n) (ZMod p)))
    (r : Fin ℓ → Fin m → ZMod p) : MvPolynomial (Fin n) (ZMod p) :=
  1 - orGatePoly p ℓ m (ps.map (fun q => 1 - q)) r

theorem andGatePoly_totalDegree_le (p ℓ m : ℕ) {n : ℕ}
    (ps : List (MvPolynomial (Fin n) (ZMod p)))
    (r : Fin ℓ → Fin m → ZMod p) {D : ℕ}
    (h : ∀ q ∈ ps, q.totalDegree ≤ D) :
    (andGatePoly p ℓ m ps r).totalDegree ≤ (p - 1) * ℓ * D := by
  refine (totalDegree_one_sub_le _).trans ?_
  refine orGatePoly_totalDegree_le p ℓ m (ps.map (fun q => 1 - q)) r (fun q hq => ?_)
  rcases List.mem_map.mp hq with ⟨q₀, hq₀, rfl⟩
  exact (totalDegree_one_sub_le q₀).trans (h q₀ hq₀)

theorem andGatePoly_error_card_le (p ℓ m : ℕ) [Fact p.Prime] {n : ℕ}
    (ps : List (MvPolynomial (Fin n) (ZMod p))) (bs : List Bool) (v : Fin n → ZMod p)
    (hm : ps.length = m)
    (heval : ps.map (MvPolynomial.eval v) = bs.map (boolToZMod p)) :
    (Finset.univ.filter (fun r : Fin ℓ → Fin m → ZMod p =>
      (andGatePoly p ℓ m ps r).eval v ≠ boolToZMod p (bs.all id))).card * p ^ ℓ ≤
    Fintype.card (Fin ℓ → Fin m → ZMod p) := by
  have heval_not : (ps.map (fun q => 1 - q)).map (MvPolynomial.eval v) =
      (bs.map (!·)).map (boolToZMod p) := by
    rw [List.map_map, List.map_map]
    have h1 : (ps.map (MvPolynomial.eval v)).map (fun z => 1 - z) =
        (bs.map (boolToZMod p)).map (fun z => 1 - z) := congrArg (List.map (fun z => 1 - z)) heval
    rw [List.map_map, List.map_map] at h1
    convert h1 using 1
    · congr 1; funext q; simp
    · congr 1; funext b; exact boolToZMod_not p b
  have hall_eq : bs.all id = !((bs.map (!·)).any id) := by
    have haux : ∀ l : List Bool, l.all id = !((l.map (!·)).any id) := by
      intro l
      induction l with
      | nil => rfl
      | cons b tl ih =>
        cases b
        · simp
        · simp [ih]
    exact haux bs
  have hfilter : Finset.univ.filter (fun r : Fin ℓ → Fin m → ZMod p =>
      (andGatePoly p ℓ m ps r).eval v ≠ boolToZMod p (bs.all id)) =
      Finset.univ.filter (fun r : Fin ℓ → Fin m → ZMod p =>
      (orGatePoly p ℓ m (ps.map (fun q => 1 - q)) r).eval v ≠
        boolToZMod p ((bs.map (!·)).any id)) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, andGatePoly, map_sub, map_one,
      hall_eq, boolToZMod_not, ne_eq, sub_right_inj]
  rw [hfilter]
  exact orGatePoly_error_card_le p ℓ m (ps.map (fun q => 1 - q)) (bs.map (!·)) v
    (by simp [hm]) heval_not

/-! ### Recursive Finite Seed Space, Composition, Union Bound & Pigeonhole Averaging -/

mutual
/-- Finite product seed space for an entire `AC0pCircuit p n`. -/
def SeedSpace (p ℓ : ℕ) {n : ℕ} : AC0pCircuit p n → Type
  | .var _ => Unit
  | .const _ => Unit
  | .not c => SeedSpace p ℓ c
  | .or cs => (Fin ℓ → Fin cs.length → ZMod p) × SeedSpaceList p ℓ cs
  | .and cs => (Fin ℓ → Fin cs.length → ZMod p) × SeedSpaceList p ℓ cs
  | .modq cs => SeedSpaceList p ℓ cs

def SeedSpaceList (p ℓ : ℕ) {n : ℕ} : List (AC0pCircuit p n) → Type
  | [] => Unit
  | c :: cs => SeedSpace p ℓ c × SeedSpaceList p ℓ cs
end

mutual
@[implicit_reducible]
def seedSpaceFintype (p ℓ : ℕ) [NeZero p] {n : ℕ} : (c : AC0pCircuit p n) → Fintype (SeedSpace p ℓ c)
  | .var _ => inferInstanceAs (Fintype Unit)
  | .const _ => inferInstanceAs (Fintype Unit)
  | .not c => seedSpaceFintype p ℓ c
  | .or cs =>
      letI := seedSpaceListFintype p ℓ cs
      inferInstanceAs (Fintype ((Fin ℓ → Fin cs.length → ZMod p) × SeedSpaceList p ℓ cs))
  | .and cs =>
      letI := seedSpaceListFintype p ℓ cs
      inferInstanceAs (Fintype ((Fin ℓ → Fin cs.length → ZMod p) × SeedSpaceList p ℓ cs))
  | .modq cs => seedSpaceListFintype p ℓ cs

@[implicit_reducible]
def seedSpaceListFintype (p ℓ : ℕ) [NeZero p] {n : ℕ} :
    (cs : List (AC0pCircuit p n)) → Fintype (SeedSpaceList p ℓ cs)
  | [] => inferInstanceAs (Fintype Unit)
  | c :: cs =>
      letI := seedSpaceFintype p ℓ c
      letI := seedSpaceListFintype p ℓ cs
      inferInstanceAs (Fintype (SeedSpace p ℓ c × SeedSpaceList p ℓ cs))
end

instance instFintypeSeedSpace (p ℓ : ℕ) [NeZero p] {n : ℕ} (c : AC0pCircuit p n) :
    Fintype (SeedSpace p ℓ c) := seedSpaceFintype p ℓ c

instance instFintypeSeedSpaceList (p ℓ : ℕ) [NeZero p] {n : ℕ} (cs : List (AC0pCircuit p n)) :
    Fintype (SeedSpaceList p ℓ cs) := seedSpaceListFintype p ℓ cs

mutual
theorem seedSpaceNonempty (p ℓ : ℕ) {n : ℕ} : (c : AC0pCircuit p n) → Nonempty (SeedSpace p ℓ c)
  | .var _ => ⟨()⟩
  | .const _ => ⟨()⟩
  | .not c => seedSpaceNonempty p ℓ c
  | .or cs =>
      let ⟨ω⟩ := seedSpaceListNonempty p ℓ cs
      ⟨(fun _ _ => 0, ω)⟩
  | .and cs =>
      let ⟨ω⟩ := seedSpaceListNonempty p ℓ cs
      ⟨(fun _ _ => 0, ω)⟩
  | .modq cs => seedSpaceListNonempty p ℓ cs

theorem seedSpaceListNonempty (p ℓ : ℕ) {n : ℕ} :
    (cs : List (AC0pCircuit p n)) → Nonempty (SeedSpaceList p ℓ cs)
  | [] => ⟨()⟩
  | c :: cs =>
      let ⟨ω₁⟩ := seedSpaceNonempty p ℓ c
      let ⟨ω₂⟩ := seedSpaceListNonempty p ℓ cs
      ⟨(ω₁, ω₂)⟩
end

instance instNonemptySeedSpace (p ℓ : ℕ) {n : ℕ} (c : AC0pCircuit p n) :
    Nonempty (SeedSpace p ℓ c) := seedSpaceNonempty p ℓ c

mutual
/-- Recursive probabilistic polynomial `circuitPoly p ℓ c ω` attached to seed `ω : SeedSpace p ℓ c`. -/
noncomputable def circuitPoly (p ℓ : ℕ) {n : ℕ} :
    (c : AC0pCircuit p n) → SeedSpace p ℓ c → MvPolynomial (Fin n) (ZMod p)
  | .var i, _ => MvPolynomial.X i
  | .const b, _ => MvPolynomial.C (boolToZMod p b)
  | .not c, ω => 1 - circuitPoly p ℓ c ω
  | .or cs, (r, ωs) => orGatePoly p ℓ cs.length (circuitPolyList p ℓ cs ωs) r
  | .and cs, (r, ωs) => andGatePoly p ℓ cs.length (circuitPolyList p ℓ cs ωs) r
  | .modq cs, ωs => modpGatePoly p (circuitPolyList p ℓ cs ωs)

noncomputable def circuitPolyList (p ℓ : ℕ) {n : ℕ} :
    (cs : List (AC0pCircuit p n)) → SeedSpaceList p ℓ cs → List (MvPolynomial (Fin n) (ZMod p))
  | [], _ => []
  | c :: cs, (ω, ωs) => circuitPoly p ℓ c ω :: circuitPolyList p ℓ cs ωs
end

theorem circuitPolyList_length (p ℓ : ℕ) {n : ℕ} :
    (cs : List (AC0pCircuit p n)) → (ωs : SeedSpaceList p ℓ cs) →
    (circuitPolyList p ℓ cs ωs).length = cs.length
  | [], _ => rfl
  | c :: cs, (_, ωs) => by
      simp only [circuitPolyList, List.length_cons, circuitPolyList_length p ℓ cs ωs]

mutual
/-- Exact degree bound: EVERY seed yields a polynomial of `totalDegree ≤ ((p - 1) * ℓ) ^ c.depth`. -/
theorem circuitPoly_totalDegree_le (p ℓ : ℕ) [Fact p.Prime] (hℓ : 1 ≤ ℓ) {n : ℕ} :
    (c : AC0pCircuit p n) → (ω : SeedSpace p ℓ c) →
    (circuitPoly p ℓ c ω).totalDegree ≤ ((p - 1) * ℓ) ^ c.depth
  | .var i, _ => by
      simp only [circuitPoly, AC0pCircuit.depth_var, pow_zero]
      exact le_of_eq (MvPolynomial.totalDegree_X i)
  | .const b, _ => by
      simp [circuitPoly]
  | .not c, ω => by
      simp only [circuitPoly, AC0pCircuit.depth_not]
      exact (totalDegree_one_sub_le _).trans (circuitPoly_totalDegree_le p ℓ hℓ c ω)
  | .or cs, (r, ωs) => by
      simp only [circuitPoly, AC0pCircuit.depth]
      have hsub := circuitPolyList_totalDegree_le p ℓ hℓ cs ωs
      have hdeg := orGatePoly_totalDegree_le p ℓ cs.length (circuitPolyList p ℓ cs ωs) r hsub
      calc
        _ ≤ (p - 1) * ℓ * ((p - 1) * ℓ) ^ AC0pCircuit.depthList cs := hdeg
        _ = ((p - 1) * ℓ) ^ (1 + AC0pCircuit.depthList cs) := by
          rw [add_comm, pow_succ, mul_comm]
  | .and cs, (r, ωs) => by
      simp only [circuitPoly, AC0pCircuit.depth]
      have hsub := circuitPolyList_totalDegree_le p ℓ hℓ cs ωs
      have hdeg := andGatePoly_totalDegree_le p ℓ cs.length (circuitPolyList p ℓ cs ωs) r hsub
      calc
        _ ≤ (p - 1) * ℓ * ((p - 1) * ℓ) ^ AC0pCircuit.depthList cs := hdeg
        _ = ((p - 1) * ℓ) ^ (1 + AC0pCircuit.depthList cs) := by
          rw [add_comm, pow_succ, mul_comm]
  | .modq cs, ωs => by
      simp only [circuitPoly, AC0pCircuit.depth]
      have hsub := circuitPolyList_totalDegree_le p ℓ hℓ cs ωs
      have hdeg := modpGatePoly_totalDegree_le p (circuitPolyList p ℓ cs ωs) hsub
      calc
        _ ≤ (p - 1) * ((p - 1) * ℓ) ^ AC0pCircuit.depthList cs := hdeg
        _ ≤ ((p - 1) * ℓ) * ((p - 1) * ℓ) ^ AC0pCircuit.depthList cs := by
          refine Nat.mul_le_mul_right _ ?_
          exact Nat.le_mul_of_pos_right _ (by omega)
        _ = ((p - 1) * ℓ) ^ (1 + AC0pCircuit.depthList cs) := by
          rw [add_comm, pow_succ, mul_comm]

theorem circuitPolyList_totalDegree_le (p ℓ : ℕ) [Fact p.Prime] (hℓ : 1 ≤ ℓ) {n : ℕ} :
    (cs : List (AC0pCircuit p n)) → (ωs : SeedSpaceList p ℓ cs) →
    ∀ q ∈ circuitPolyList p ℓ cs ωs, q.totalDegree ≤ ((p - 1) * ℓ) ^ AC0pCircuit.depthList cs
  | [], _, q, hq => by simp [circuitPolyList] at hq
  | c :: cs, (ω, ωs), q, hq => by
      have hp : p.Prime := Fact.out
      have hbase : 1 ≤ (p - 1) * ℓ := by
        have hp1 : 1 ≤ p - 1 := by have := hp.two_le; omega
        exact Nat.mul_pos hp1 (by omega)
      simp only [circuitPolyList, List.mem_cons] at hq
      simp only [AC0pCircuit.depthList]
      rcases hq with rfl | htl
      · exact (circuitPoly_totalDegree_le p ℓ hℓ c ω).trans
          (Nat.pow_le_pow_right hbase (le_max_left _ _))
      · exact (circuitPolyList_totalDegree_le p ℓ hℓ cs ωs q htl).trans
          (Nat.pow_le_pow_right hbase (le_max_right _ _))
end

/-- Product-space union-bound helper on finite types (pure `ℕ` cardinality). -/
private theorem card_filter_prod_or_le {α β : Type*} [Fintype α] [Fintype β]
    (P : α → Prop) (Q : β → Prop) [DecidablePred P] [DecidablePred Q] :
    (Finset.univ.filter (fun z : α × β => P z.1 ∨ Q z.2)).card ≤
    (Finset.univ.filter P).card * Fintype.card β + Fintype.card α * (Finset.univ.filter Q).card := by
  classical
  have hsub : Finset.univ.filter (fun z : α × β => P z.1 ∨ Q z.2) ⊆
      (Finset.univ.filter P ×ˢ (Finset.univ : Finset β)) ∪
      ((Finset.univ : Finset α) ×ˢ Finset.univ.filter Q) := by
    intro ⟨a, b⟩ hab
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab
    simp [hab]
  calc
    (Finset.univ.filter (fun z : α × β => P z.1 ∨ Q z.2)).card
      ≤ ((Finset.univ.filter P ×ˢ (Finset.univ : Finset β)) ∪
          ((Finset.univ : Finset α) ×ˢ Finset.univ.filter Q)).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ.filter P ×ˢ (Finset.univ : Finset β)).card +
          ((Finset.univ : Finset α) ×ˢ Finset.univ.filter Q).card := Finset.card_union_le _ _
    _ = (Finset.univ.filter P).card * Fintype.card β +
          Fintype.card α * (Finset.univ.filter Q).card := by
      simp [Finset.card_product]

mutual
/-- Exact finite-seed pointwise union bound: for EVERY fixed input `x : Fin n → Bool`,
`BadSeeds(x).card * p ^ ℓ ≤ c.size * |SeedSpace p ℓ c|`. -/
theorem circuitPoly_bad_seeds_le (p ℓ : ℕ) [Fact p.Prime] {n : ℕ}
    (x : Fin n → Bool) :
    (c : AC0pCircuit p n) →
    (Finset.univ.filter (fun ω : SeedSpace p ℓ c =>
      (circuitPoly p ℓ c ω).eval (boolToZMod p ∘ x) ≠ boolToZMod p (c.eval x))).card * p ^ ℓ ≤
    c.size * Fintype.card (SeedSpace p ℓ c)
  | .var i => by
      have hempty : Finset.univ.filter (fun ω : SeedSpace p ℓ (.var i) =>
          (circuitPoly p ℓ (.var i) ω).eval (boolToZMod p ∘ x) ≠
          boolToZMod p ((AC0pCircuit.var (q := p) i).eval x)) = ∅ := by
        ext ω; simp [circuitPoly]
      rw [hempty, Finset.card_empty, zero_mul]
      exact Nat.zero_le _
  | .const b => by
      have hempty : Finset.univ.filter (fun ω : SeedSpace p ℓ (.const b) =>
          (circuitPoly p ℓ (.const b) ω).eval (boolToZMod p ∘ x) ≠
          boolToZMod p ((AC0pCircuit.const (q := p) (n := n) b).eval x)) = ∅ := by
        ext ω; simp [circuitPoly]
      rw [hempty, Finset.card_empty, zero_mul]
      exact Nat.zero_le _
  | .not c => by
      change (Finset.univ.filter (fun ω : SeedSpace p ℓ c =>
          (1 - circuitPoly p ℓ c ω).eval (boolToZMod p ∘ x) ≠
          boolToZMod p (!(c.eval x)))).card * p ^ ℓ ≤
        (c.size + 1) * Fintype.card (SeedSpace p ℓ c)
      have hfilter : Finset.univ.filter (fun ω : SeedSpace p ℓ c =>
          (1 - circuitPoly p ℓ c ω).eval (boolToZMod p ∘ x) ≠ boolToZMod p (!(c.eval x))) =
          Finset.univ.filter (fun ω : SeedSpace p ℓ c =>
          (circuitPoly p ℓ c ω).eval (boolToZMod p ∘ x) ≠ boolToZMod p (c.eval x)) := by
        ext ω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_sub, map_one,
          boolToZMod_not, ne_eq, sub_right_inj]
      rw [hfilter]
      exact (circuitPoly_bad_seeds_le p ℓ x c).trans
        (Nat.mul_le_mul_right _ (Nat.le_succ _))
  | .modq cs => by
      change (Finset.univ.filter (fun ωs : SeedSpaceList p ℓ cs =>
          (modpGatePoly p (circuitPolyList p ℓ cs ωs)).eval (boolToZMod p ∘ x) ≠
          boolToZMod p (modqBool p (AC0pCircuit.evalList cs x)))).card * p ^ ℓ ≤
        (1 + AC0pCircuit.sizeList cs) * Fintype.card (SeedSpaceList p ℓ cs)
      have hsub : Finset.univ.filter (fun ωs : SeedSpaceList p ℓ cs =>
          (modpGatePoly p (circuitPolyList p ℓ cs ωs)).eval (boolToZMod p ∘ x) ≠
          boolToZMod p (modqBool p (AC0pCircuit.evalList cs x))) ⊆
          Finset.univ.filter (fun ωs : SeedSpaceList p ℓ cs =>
          (circuitPolyList p ℓ cs ωs).map (MvPolynomial.eval (boolToZMod p ∘ x)) ≠
          (AC0pCircuit.evalList cs x).map (boolToZMod p)) := by
        intro ωs hωs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hωs ⊢
        intro heval
        exact hωs (modpGatePoly_eval_exact p (circuitPolyList p ℓ cs ωs)
          (AC0pCircuit.evalList cs x) (boolToZMod p ∘ x) heval)
      calc
        _ ≤ (Finset.univ.filter (fun ωs : SeedSpaceList p ℓ cs =>
              (circuitPolyList p ℓ cs ωs).map (MvPolynomial.eval (boolToZMod p ∘ x)) ≠
              (AC0pCircuit.evalList cs x).map (boolToZMod p))).card * p ^ ℓ :=
            Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
        _ ≤ AC0pCircuit.sizeList cs * Fintype.card (SeedSpaceList p ℓ cs) :=
            circuitPolyList_bad_seeds_le p ℓ x cs
        _ ≤ (1 + AC0pCircuit.sizeList cs) * Fintype.card (SeedSpaceList p ℓ cs) :=
            Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  | .or cs => by
      let α := Fin ℓ → Fin cs.length → ZMod p
      let β := SeedSpaceList p ℓ cs
      let Bad : α × β → Prop := fun z =>
        (circuitPoly p ℓ (.or cs) z).eval (boolToZMod p ∘ x) ≠
        boolToZMod p ((AC0pCircuit.or cs).eval x)
      let Q : β → Prop := fun ωs =>
        (circuitPolyList p ℓ cs ωs).map (MvPolynomial.eval (boolToZMod p ∘ x)) ≠
        (AC0pCircuit.evalList cs x).map (boolToZMod p)
      have hcard_fiber : ∀ ωs : β, ¬Q ωs →
          (Finset.univ.filter (fun r : α => Bad (r, ωs))).card * p ^ ℓ ≤ Fintype.card α := by
        intro ωs hgood
        simp only [Q, not_not] at hgood
        exact orGatePoly_error_card_le p ℓ cs.length (circuitPolyList p ℓ cs ωs)
          (AC0pCircuit.evalList cs x) (boolToZMod p ∘ x)
          (circuitPolyList_length p ℓ cs ωs) hgood
      have hsum : (Finset.univ.filter Bad).card * p ^ ℓ =
          ∑ ωs : β, (Finset.univ.filter (fun r : α => Bad (r, ωs))).card * p ^ ℓ := by
        rw [← Finset.sum_mul]
        congr 1
        rw [Finset.card_eq_sum_ones]
        have hprod : (Finset.univ : Finset (α × β)) = Finset.univ ×ˢ Finset.univ := rfl
        rw [Finset.sum_filter, hprod, Finset.sum_product_right]
        refine Finset.sum_congr rfl (fun ωs _ => ?_)
        rw [Finset.card_filter]
      change (Finset.univ.filter Bad).card * p ^ ℓ ≤
        (1 + AC0pCircuit.sizeList cs) * Fintype.card (α × β)
      rw [hsum, Fintype.card_prod]
      have hbound : ∑ ωs : β, (Finset.univ.filter (fun r : α => Bad (r, ωs))).card * p ^ ℓ ≤
          ∑ ωs : β, (Fintype.card α + if Q ωs then Fintype.card α * p ^ ℓ else 0) := by
        refine Finset.sum_le_sum (fun ωs _ => ?_)
        by_cases hq : Q ωs
        · simp only [hq, ↓reduceIte]
          have h1 : (Finset.univ.filter (fun r : α => Bad (r, ωs))).card ≤ Fintype.card α :=
            (Finset.card_filter_le _ _).trans (by simp)
          exact (Nat.mul_le_mul_right _ h1).trans (Nat.le_add_left _ _)
        · simp only [hq, ↓reduceIte, add_zero]
          exact hcard_fiber ωs hq
      refine hbound.trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      have hchild := circuitPolyList_bad_seeds_le p ℓ x cs
      have h2 : (Finset.univ.filter Q).card * (Fintype.card α * p ^ ℓ) =
          Fintype.card α * ((Finset.univ.filter Q).card * p ^ ℓ) := by ring
      rw [h2]
      calc
        Fintype.card β * Fintype.card α + Fintype.card α * ((Finset.univ.filter Q).card * p ^ ℓ)
          ≤ Fintype.card β * Fintype.card α +
              Fintype.card α * (AC0pCircuit.sizeList cs * Fintype.card β) :=
            Nat.add_le_add_left (Nat.mul_le_mul_left _ hchild) _
        _ = (1 + AC0pCircuit.sizeList cs) * (Fintype.card α * Fintype.card β) := by ring
  | .and cs => by
      let α := Fin ℓ → Fin cs.length → ZMod p
      let β := SeedSpaceList p ℓ cs
      let Bad : α × β → Prop := fun z =>
        (circuitPoly p ℓ (.and cs) z).eval (boolToZMod p ∘ x) ≠
        boolToZMod p ((AC0pCircuit.and cs).eval x)
      let Q : β → Prop := fun ωs =>
        (circuitPolyList p ℓ cs ωs).map (MvPolynomial.eval (boolToZMod p ∘ x)) ≠
        (AC0pCircuit.evalList cs x).map (boolToZMod p)
      have hcard_fiber : ∀ ωs : β, ¬Q ωs →
          (Finset.univ.filter (fun r : α => Bad (r, ωs))).card * p ^ ℓ ≤ Fintype.card α := by
        intro ωs hgood
        simp only [Q, not_not] at hgood
        exact andGatePoly_error_card_le p ℓ cs.length (circuitPolyList p ℓ cs ωs)
          (AC0pCircuit.evalList cs x) (boolToZMod p ∘ x)
          (circuitPolyList_length p ℓ cs ωs) hgood
      have hsum : (Finset.univ.filter Bad).card * p ^ ℓ =
          ∑ ωs : β, (Finset.univ.filter (fun r : α => Bad (r, ωs))).card * p ^ ℓ := by
        rw [← Finset.sum_mul]
        congr 1
        rw [Finset.card_eq_sum_ones]
        have hprod : (Finset.univ : Finset (α × β)) = Finset.univ ×ˢ Finset.univ := rfl
        rw [Finset.sum_filter, hprod, Finset.sum_product_right]
        refine Finset.sum_congr rfl (fun ωs _ => ?_)
        rw [Finset.card_filter]
      change (Finset.univ.filter Bad).card * p ^ ℓ ≤
        (1 + AC0pCircuit.sizeList cs) * Fintype.card (α × β)
      rw [hsum, Fintype.card_prod]
      have hbound : ∑ ωs : β, (Finset.univ.filter (fun r : α => Bad (r, ωs))).card * p ^ ℓ ≤
          ∑ ωs : β, (Fintype.card α + if Q ωs then Fintype.card α * p ^ ℓ else 0) := by
        refine Finset.sum_le_sum (fun ωs _ => ?_)
        by_cases hq : Q ωs
        · simp only [hq, ↓reduceIte]
          have h1 : (Finset.univ.filter (fun r : α => Bad (r, ωs))).card ≤ Fintype.card α :=
            (Finset.card_filter_le _ _).trans (by simp)
          exact (Nat.mul_le_mul_right _ h1).trans (Nat.le_add_left _ _)
        · simp only [hq, ↓reduceIte, add_zero]
          exact hcard_fiber ωs hq
      refine hbound.trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      have hchild := circuitPolyList_bad_seeds_le p ℓ x cs
      have h2 : (Finset.univ.filter Q).card * (Fintype.card α * p ^ ℓ) =
          Fintype.card α * ((Finset.univ.filter Q).card * p ^ ℓ) := by ring
      rw [h2]
      calc
        Fintype.card β * Fintype.card α + Fintype.card α * ((Finset.univ.filter Q).card * p ^ ℓ)
          ≤ Fintype.card β * Fintype.card α +
              Fintype.card α * (AC0pCircuit.sizeList cs * Fintype.card β) :=
            Nat.add_le_add_left (Nat.mul_le_mul_left _ hchild) _
        _ = (1 + AC0pCircuit.sizeList cs) * (Fintype.card α * Fintype.card β) := by ring

theorem circuitPolyList_bad_seeds_le (p ℓ : ℕ) [Fact p.Prime] {n : ℕ}
    (x : Fin n → Bool) :
    (cs : List (AC0pCircuit p n)) →
    (Finset.univ.filter (fun ωs : SeedSpaceList p ℓ cs =>
      (circuitPolyList p ℓ cs ωs).map (MvPolynomial.eval (boolToZMod p ∘ x)) ≠
      (AC0pCircuit.evalList cs x).map (boolToZMod p))).card * p ^ ℓ ≤
    AC0pCircuit.sizeList cs * Fintype.card (SeedSpaceList p ℓ cs)
  | [] => by
      change (Finset.univ.filter (fun _ : Unit => ([] : List (ZMod p)) ≠ [])).card * p ^ ℓ ≤
        0 * Fintype.card Unit
      simp
  | c :: cs => by
      let P1 : SeedSpace p ℓ c → Prop := fun ω =>
        (circuitPoly p ℓ c ω).eval (boolToZMod p ∘ x) ≠ boolToZMod p (c.eval x)
      let P2 : SeedSpaceList p ℓ cs → Prop := fun ωs =>
        (circuitPolyList p ℓ cs ωs).map (MvPolynomial.eval (boolToZMod p ∘ x)) ≠
        (AC0pCircuit.evalList cs x).map (boolToZMod p)
      have hsub : Finset.univ.filter (fun z : SeedSpace p ℓ c × SeedSpaceList p ℓ cs =>
          (circuitPolyList p ℓ (c :: cs) z).map (MvPolynomial.eval (boolToZMod p ∘ x)) ≠
          (AC0pCircuit.evalList (c :: cs) x).map (boolToZMod p)) ⊆
          Finset.univ.filter (fun z : SeedSpace p ℓ c × SeedSpaceList p ℓ cs => P1 z.1 ∨ P2 z.2) := by
        intro ⟨ω, ωs⟩ hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, circuitPolyList,
          AC0pCircuit.evalList, List.map_cons, ne_eq, List.cons.injEq, not_and_or] at hz ⊢
        exact hz
      have hcard := (Finset.card_le_card hsub).trans (card_filter_prod_or_le P1 P2)
      have hc1 := circuitPoly_bad_seeds_le p ℓ x c
      have hc2 := circuitPolyList_bad_seeds_le p ℓ x cs
      change (Finset.univ.filter (fun z : SeedSpace p ℓ c × SeedSpaceList p ℓ cs =>
          (circuitPolyList p ℓ (c :: cs) z).map (MvPolynomial.eval (boolToZMod p ∘ x)) ≠
          (AC0pCircuit.evalList (c :: cs) x).map (boolToZMod p))).card * p ^ ℓ ≤
          (c.size + AC0pCircuit.sizeList cs) *
            Fintype.card (SeedSpace p ℓ c × SeedSpaceList p ℓ cs)
      rw [Fintype.card_prod]
      calc
        _ ≤ ((Finset.univ.filter P1).card * Fintype.card (SeedSpaceList p ℓ cs) +
              Fintype.card (SeedSpace p ℓ c) * (Finset.univ.filter P2).card) * p ^ ℓ :=
            Nat.mul_le_mul_right _ hcard
        _ = ((Finset.univ.filter P1).card * p ^ ℓ) * Fintype.card (SeedSpaceList p ℓ cs) +
              Fintype.card (SeedSpace p ℓ c) * ((Finset.univ.filter P2).card * p ^ ℓ) := by ring
        _ ≤ (c.size * Fintype.card (SeedSpace p ℓ c)) * Fintype.card (SeedSpaceList p ℓ cs) +
              Fintype.card (SeedSpace p ℓ c) *
                (AC0pCircuit.sizeList cs * Fintype.card (SeedSpaceList p ℓ cs)) :=
            Nat.add_le_add (Nat.mul_le_mul_right _ hc1) (Nat.mul_le_mul_left _ hc2)
        _ = (c.size + AC0pCircuit.sizeList cs) *
              (Fintype.card (SeedSpace p ℓ c) * Fintype.card (SeedSpaceList p ℓ cs)) := by ring
end

/-- Pure finite pigeonhole lemma on a nonempty `Finset`: if `∑ ω ∈ s, f ω ≤ s.card * B`,
there exists `ω ∈ s` with `f ω ≤ B`. -/
theorem exists_le_of_sum_le_card_mul {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (f : α → ℕ) (B : ℕ) (hsum : ∑ ω ∈ s, f ω ≤ s.card * B) :
    ∃ ω ∈ s, f ω ≤ B := by
  by_contra hall
  push Not at hall
  have hgt : s.card * B < ∑ ω ∈ s, f ω := by
    have h1 : s.card * (B + 1) ≤ ∑ ω ∈ s, f ω := by
      calc
        s.card * (B + 1) = ∑ _ω ∈ s, (B + 1) := by simp
        _ ≤ ∑ ω ∈ s, f ω := Finset.sum_le_sum (fun ω hω => hall ω hω)
    have hpos : 0 < s.card := Finset.card_pos.mpr hs
    nlinarith
  omega

/-- **Razborov–Smolensky Deterministic Low-Degree Polynomial Approximation on ANY Subset `T`:**
For any prime `p`, `ℓ ≥ 1`, `C : AC0pCircuit p n`, and ANY `T : Finset (Fin n → Bool)`,
there exists a deterministic polynomial `P : MvPolynomial (Fin n) (ZMod p)` with:
1. `P.totalDegree ≤ ((p - 1) * ℓ) ^ C.depth`, and
2. `|{x ∈ T | P(x) ≠ C(x)}| * p ^ ℓ ≤ C.size * T.card`. -/
theorem exists_low_degree_poly_approx_on_subset (p ℓ : ℕ) [Fact p.Prime] (hℓ : 1 ≤ ℓ) {n : ℕ}
    (C : AC0pCircuit p n) (T : Finset (Fin n → Bool)) :
    ∃ P : MvPolynomial (Fin n) (ZMod p),
      P.totalDegree ≤ ((p - 1) * ℓ) ^ C.depth ∧
      (T.filter (fun x => P.eval (boolToZMod p ∘ x) ≠ boolToZMod p (C.eval x))).card * p ^ ℓ ≤
        C.size * T.card := by
  let Ω := SeedSpace p ℓ C
  have hne : (Finset.univ : Finset Ω).Nonempty := Finset.univ_nonempty
  have hdouble :
      ∑ ω : Ω, (T.filter (fun x =>
        (circuitPoly p ℓ C ω).eval (boolToZMod p ∘ x) ≠ boolToZMod p (C.eval x))).card * p ^ ℓ ≤
      Fintype.card Ω * (C.size * T.card) := by
    have hswap :
        ∑ ω : Ω, (T.filter (fun x =>
          (circuitPoly p ℓ C ω).eval (boolToZMod p ∘ x) ≠ boolToZMod p (C.eval x))).card =
        ∑ x ∈ T, (Finset.univ.filter (fun ω : Ω =>
          (circuitPoly p ℓ C ω).eval (boolToZMod p ∘ x) ≠ boolToZMod p (C.eval x))).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    calc
      ∑ ω : Ω, (T.filter (fun x =>
          (circuitPoly p ℓ C ω).eval (boolToZMod p ∘ x) ≠ boolToZMod p (C.eval x))).card * p ^ ℓ
        = (∑ ω : Ω, (T.filter (fun x =>
            (circuitPoly p ℓ C ω).eval (boolToZMod p ∘ x) ≠ boolToZMod p (C.eval x))).card) * p ^ ℓ := by
          rw [← Finset.sum_mul]
      _ = ∑ x ∈ T, (Finset.univ.filter (fun ω : Ω =>
            (circuitPoly p ℓ C ω).eval (boolToZMod p ∘ x) ≠ boolToZMod p (C.eval x))).card * p ^ ℓ := by
          rw [hswap, Finset.sum_mul]
      _ ≤ ∑ _x ∈ T, C.size * Fintype.card Ω :=
          Finset.sum_le_sum (fun x _ => circuitPoly_bad_seeds_le p ℓ x C)
      _ = Fintype.card Ω * (C.size * T.card) := by
          rw [Finset.sum_const, smul_eq_mul]; ring
  rcases exists_le_of_sum_le_card_mul (Finset.univ : Finset Ω) hne
      (fun ω => (T.filter (fun x =>
        (circuitPoly p ℓ C ω).eval (boolToZMod p ∘ x) ≠ boolToZMod p (C.eval x))).card * p ^ ℓ)
      (C.size * T.card) (by simpa [Finset.card_univ] using hdouble) with ⟨ω₀, _, hω₀⟩
  exact ⟨circuitPoly p ℓ C ω₀, circuitPoly_totalDegree_le p ℓ hℓ C ω₀, hω₀⟩

/-- **Razborov–Smolensky Deterministic Low-Degree Polynomial Approximation on `{0, 1}^n`:**
`E.card * p ^ ℓ ≤ C.size * 2 ^ n` with `P.totalDegree ≤ ((p - 1) * ℓ) ^ C.depth`. -/
theorem exists_low_degree_poly_approx (p ℓ : ℕ) [Fact p.Prime] (hℓ : 1 ≤ ℓ) {n : ℕ}
    (C : AC0pCircuit p n) :
    ∃ P : MvPolynomial (Fin n) (ZMod p),
      P.totalDegree ≤ ((p - 1) * ℓ) ^ C.depth ∧
      (Finset.univ.filter (fun x : Fin n → Bool =>
        P.eval (boolToZMod p ∘ x) ≠ boolToZMod p (C.eval x))).card * p ^ ℓ ≤
        C.size * 2 ^ n := by
  have h := exists_low_degree_poly_approx_on_subset p ℓ hℓ C (Finset.univ : Finset (Fin n → Bool))
  simpa [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using h

/-- Lifting `AC⁰[2]` polynomial approximation from `ZMod 2` to `GF4` on ANY subset `T`
(preserving degree `≤ ℓ ^ C.depth` and exact disagreement count). -/
theorem exists_low_degree_gf4_poly_approx_on_subset (ℓ : ℕ) (hℓ : 1 ≤ ℓ) {n : ℕ}
    (C : AC0pCircuit 2 n) (T : Finset (Fin n → Bool)) :
    ∃ P : MvPolynomial (Fin n) GF4,
      P.totalDegree ≤ ℓ ^ C.depth ∧
      (T.filter (fun x =>
        P.eval (fun i => GF4.zmod2ToGF4 (boolToZMod 2 (x i))) ≠
        GF4.zmod2ToGF4 (boolToZMod 2 (C.eval x)))).card * 2 ^ ℓ ≤
        C.size * T.card := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rcases exists_low_degree_poly_approx_on_subset 2 ℓ hℓ C T with ⟨P0, hdeg0, herr0⟩
  refine ⟨MvPolynomial.map GF4.zmod2ToGF4 P0, ?_, ?_⟩
  · calc
      (MvPolynomial.map GF4.zmod2ToGF4 P0).totalDegree ≤ P0.totalDegree :=
        totalDegree_map_le _ _
      _ ≤ ((2 - 1) * ℓ) ^ C.depth := hdeg0
      _ = ℓ ^ C.depth := by simp
  · have hmap_eval : ∀ x : Fin n → Bool,
        (MvPolynomial.map GF4.zmod2ToGF4 P0).eval (fun i => GF4.zmod2ToGF4 (boolToZMod 2 (x i))) =
        GF4.zmod2ToGF4 (P0.eval (boolToZMod 2 ∘ x)) := by
      intro x
      have hcomp : (fun i => GF4.zmod2ToGF4 (boolToZMod 2 (x i))) =
          GF4.zmod2ToGF4 ∘ (boolToZMod 2 ∘ x) := rfl
      rw [hcomp, MvPolynomial.eval_map, ← MvPolynomial.eval₂_comp]
    have hfeq : T.filter (fun x =>
        (MvPolynomial.map GF4.zmod2ToGF4 P0).eval (fun i => GF4.zmod2ToGF4 (boolToZMod 2 (x i))) ≠
        GF4.zmod2ToGF4 (boolToZMod 2 (C.eval x))) =
        T.filter (fun x => P0.eval (boolToZMod 2 ∘ x) ≠ boolToZMod 2 (C.eval x)) := by
      ext x
      simp only [Finset.mem_filter, hmap_eval, ne_eq, GF4.zmod2ToGF4_injective.eq_iff]
    rw [hfeq]
    exact herr0

/-! ### Full Arbitrary-Fan-Out DAG Probabilistic Polynomial Approximation (`AC0pDAG`) -/

namespace AC0pDAG

/-- Finite seed type for a single gate `g` of an `AC0pDAG p n`. -/
def GateSeed (p ℓ : ℕ) {n k : ℕ} : DAGGate n k → Type
  | .not _ => Unit
  | .or ws => Fin ℓ → Fin ws.length → ZMod p
  | .and ws => Fin ℓ → Fin ws.length → ZMod p
  | .modq _ => Unit

instance instFintypeGateSeed (p ℓ : ℕ) [NeZero p] {n k : ℕ} (g : DAGGate n k) :
    Fintype (GateSeed p ℓ g) := by
  cases g <;> dsimp [GateSeed] <;> infer_instance

instance instNonemptyGateSeed (p ℓ : ℕ) {n k : ℕ} (g : DAGGate n k) :
    Nonempty (GateSeed p ℓ g) := by
  cases g with
  | not _ => exact ⟨()⟩
  | or _ => exact ⟨fun _ _ => 0⟩
  | and _ => exact ⟨fun _ _ => 0⟩
  | modq _ => exact ⟨()⟩

/-- Full product seed space across all `C.numGates` gates of an `AC0pDAG`. -/
abbrev DAGSeedSpace (p ℓ : ℕ) {n : ℕ} (C : AC0pDAG p n) : Type :=
  (g : Fin C.numGates) → GateSeed p ℓ (C.gates g)

noncomputable def polyWire (p : ℕ) {n k : ℕ} (prevP : Fin k → MvPolynomial (Fin n) (ZMod p)) :
    DAGWire n k → MvPolynomial (Fin n) (ZMod p)
  | .var i => MvPolynomial.X i
  | .const b => MvPolynomial.C (boolToZMod p b)
  | .gate h => prevP h

noncomputable def polyGate (p ℓ : ℕ) {n k : ℕ} (prevP : Fin k → MvPolynomial (Fin n) (ZMod p))
    (g : DAGGate n k) (s : GateSeed p ℓ g) : MvPolynomial (Fin n) (ZMod p) :=
  match g, s with
  | .not w, _ => 1 - polyWire p prevP w
  | .or ws, r => orGatePoly p ℓ ws.length (ws.map (polyWire p prevP)) r
  | .and ws, r => andGatePoly p ℓ ws.length (ws.map (polyWire p prevP)) r
  | .modq ws, _ => modpGatePoly p (ws.map (polyWire p prevP))

noncomputable def polyGateIdx (p ℓ : ℕ) {n : ℕ} (C : AC0pDAG p n) (ω : DAGSeedSpace p ℓ C) :
    (k : ℕ) → k < C.numGates → MvPolynomial (Fin n) (ZMod p)
  | k, hk =>
    let prevP : Fin k → MvPolynomial (Fin n) (ZMod p) :=
      fun h => polyGateIdx p ℓ C ω h.val (lt_trans h.isLt hk)
    polyGate p ℓ prevP (C.gates ⟨k, hk⟩) (ω ⟨k, hk⟩)
termination_by k _ => k

/-- Output polynomial of an `AC0pDAG` for seed `ω`. -/
noncomputable def dagPoly (p ℓ : ℕ) {n : ℕ} (C : AC0pDAG p n) (ω : DAGSeedSpace p ℓ C) :
    MvPolynomial (Fin n) (ZMod p) :=
  polyWire p (fun h => C.polyGateIdx p ℓ ω h.val h.isLt) C.output

private theorem le_foldr_max_nat {l : List ℕ} {a : ℕ} (ha : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at ha
  | cons b tl ih =>
    simp only [List.mem_cons] at ha
    simp only [List.foldr_cons]
    rcases ha with rfl | htl
    · exact le_max_left _ _
    · exact (ih htl).trans (le_max_right _ _)

private theorem polyGate_totalDegree_le (p ℓ : ℕ) [Fact p.Prime] (hℓ : 1 ≤ ℓ) {n k : ℕ}
    (prevP : Fin k → MvPolynomial (Fin n) (ZMod p)) (prevD : Fin k → ℕ)
    (hprev : ∀ h : Fin k, (prevP h).totalDegree ≤ ((p - 1) * ℓ) ^ (prevD h))
    (g : DAGGate n k) (s : GateSeed p ℓ g) :
    (polyGate p ℓ prevP g s).totalDegree ≤ ((p - 1) * ℓ) ^ (gateDepth prevD g) := by
  have hp : p.Prime := Fact.out
  have hbase : 1 ≤ (p - 1) * ℓ := by
    have hp1 : 1 ≤ p - 1 := by have := hp.two_le; omega
    exact Nat.mul_pos hp1 (by omega)
  have hwire : ∀ w : DAGWire n k,
      (polyWire p prevP w).totalDegree ≤ ((p - 1) * ℓ) ^ (wireDepth prevD w) := by
    intro w
    cases w with
    | var i =>
      simp only [polyWire, wireDepth, pow_zero]
      exact le_of_eq (MvPolynomial.totalDegree_X i)
    | const b => simp [polyWire, wireDepth]
    | gate h => exact hprev h
  cases g with
  | not w =>
    simp only [polyGate, gateDepth]
    exact (totalDegree_one_sub_le _).trans (hwire w)
  | or ws =>
    simp only [polyGate, gateDepth]
    have hsub : ∀ q ∈ ws.map (polyWire p prevP),
        q.totalDegree ≤ ((p - 1) * ℓ) ^ ((ws.map (wireDepth prevD)).foldr max 0) := by
      intro q hq
      rcases List.mem_map.mp hq with ⟨w, hw, rfl⟩
      exact (hwire w).trans (Nat.pow_le_pow_right hbase
        (le_foldr_max_nat (List.mem_map_of_mem hw)))
    calc
      _ ≤ (p - 1) * ℓ * ((p - 1) * ℓ) ^ ((ws.map (wireDepth prevD)).foldr max 0) :=
        orGatePoly_totalDegree_le p ℓ ws.length _ _ hsub
      _ = ((p - 1) * ℓ) ^ (1 + (ws.map (wireDepth prevD)).foldr max 0) := by
        rw [add_comm, pow_succ, mul_comm]
  | and ws =>
    simp only [polyGate, gateDepth]
    have hsub : ∀ q ∈ ws.map (polyWire p prevP),
        q.totalDegree ≤ ((p - 1) * ℓ) ^ ((ws.map (wireDepth prevD)).foldr max 0) := by
      intro q hq
      rcases List.mem_map.mp hq with ⟨w, hw, rfl⟩
      exact (hwire w).trans (Nat.pow_le_pow_right hbase
        (le_foldr_max_nat (List.mem_map_of_mem hw)))
    calc
      _ ≤ (p - 1) * ℓ * ((p - 1) * ℓ) ^ ((ws.map (wireDepth prevD)).foldr max 0) :=
        andGatePoly_totalDegree_le p ℓ ws.length _ _ hsub
      _ = ((p - 1) * ℓ) ^ (1 + (ws.map (wireDepth prevD)).foldr max 0) := by
        rw [add_comm, pow_succ, mul_comm]
  | modq ws =>
    simp only [polyGate, gateDepth]
    have hsub : ∀ q ∈ ws.map (polyWire p prevP),
        q.totalDegree ≤ ((p - 1) * ℓ) ^ ((ws.map (wireDepth prevD)).foldr max 0) := by
      intro q hq
      rcases List.mem_map.mp hq with ⟨w, hw, rfl⟩
      exact (hwire w).trans (Nat.pow_le_pow_right hbase
        (le_foldr_max_nat (List.mem_map_of_mem hw)))
    calc
      _ ≤ (p - 1) * ((p - 1) * ℓ) ^ ((ws.map (wireDepth prevD)).foldr max 0) :=
        modpGatePoly_totalDegree_le p _ hsub
      _ ≤ ((p - 1) * ℓ) * ((p - 1) * ℓ) ^ ((ws.map (wireDepth prevD)).foldr max 0) :=
        Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega))
      _ = ((p - 1) * ℓ) ^ (1 + (ws.map (wireDepth prevD)).foldr max 0) := by
        rw [add_comm, pow_succ, mul_comm]

theorem polyGateIdx_totalDegree_le (p ℓ : ℕ) [Fact p.Prime] (hℓ : 1 ≤ ℓ) {n : ℕ}
    (C : AC0pDAG p n) (ω : DAGSeedSpace p ℓ C) :
    ∀ (k : ℕ) (hk : k < C.numGates),
      (C.polyGateIdx p ℓ ω k hk).totalDegree ≤ ((p - 1) * ℓ) ^ (C.depthGateIdx k hk) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    rw [polyGateIdx, depthGateIdx]
    exact polyGate_totalDegree_le p ℓ hℓ
      (fun h : Fin k => C.polyGateIdx p ℓ ω h.val (lt_trans h.isLt hk))
      (fun h : Fin k => C.depthGateIdx h.val (lt_trans h.isLt hk))
      (fun h => ih h.val h.isLt (lt_trans h.isLt hk))
      (C.gates ⟨k, hk⟩) (ω ⟨k, hk⟩)

theorem dagPoly_totalDegree_le (p ℓ : ℕ) [Fact p.Prime] (hℓ : 1 ≤ ℓ) {n : ℕ}
    (C : AC0pDAG p n) (ω : DAGSeedSpace p ℓ C) :
    (C.dagPoly p ℓ ω).totalDegree ≤ ((p - 1) * ℓ) ^ C.depth := by
  cases h : C.output with
  | var i =>
    simp only [dagPoly, depth, h, polyWire, wireDepth, pow_zero]
    exact le_of_eq (MvPolynomial.totalDegree_X i)
  | const b => simp [dagPoly, depth, h, polyWire, wireDepth]
  | gate g =>
    simp only [dagPoly, depth, h, polyWire, wireDepth]
    exact polyGateIdx_totalDegree_le p ℓ hℓ C ω g.val g.isLt

/-- Prefix independence: `polyGateIdx` at index `k` depends only on seeds at indices `≤ k`. -/
theorem polyGateIdx_congr_le (p ℓ : ℕ) {n : ℕ} (C : AC0pDAG p n)
    (ω₁ ω₂ : DAGSeedSpace p ℓ C) :
    ∀ (k : ℕ) (hk : k < C.numGates),
      (∀ (j : Fin C.numGates), j.val ≤ k → ω₁ j = ω₂ j) →
      C.polyGateIdx p ℓ ω₁ k hk = C.polyGateIdx p ℓ ω₂ k hk := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk hEq
    rw [polyGateIdx, polyGateIdx]
    have hprev : (fun h : Fin k => C.polyGateIdx p ℓ ω₁ h.val (lt_trans h.isLt hk)) =
        (fun h : Fin k => C.polyGateIdx p ℓ ω₂ h.val (lt_trans h.isLt hk)) := by
      funext h
      exact ih h.val h.isLt (lt_trans h.isLt hk) (fun j hj => hEq j (by omega))
    rw [hprev, hEq ⟨k, hk⟩ (le_refl k)]

/-- Exact per-gate error bound in an arbitrary-fan-out `AC0pDAG`: for every fixed `x` and gate `g`,
the number of seeds `ω` where `g` is the FIRST failing gate is `≤ |Ω| / p ^ ℓ`. -/
theorem dag_first_fail_card_le (p ℓ : ℕ) [Fact p.Prime] {n : ℕ}
    (C : AC0pDAG p n) (x : Fin n → Bool) (g : Fin C.numGates) :
    (Finset.univ.filter (fun ω : DAGSeedSpace p ℓ C =>
      (∀ h : Fin C.numGates, h.val < g.val →
        (C.polyGateIdx p ℓ ω h.val h.isLt).eval (boolToZMod p ∘ x) =
        boolToZMod p (C.evalGateIdx x h.val h.isLt)) ∧
      (C.polyGateIdx p ℓ ω g.val g.isLt).eval (boolToZMod p ∘ x) ≠
        boolToZMod p (C.evalGateIdx x g.val g.isLt))).card * p ^ ℓ ≤
    Fintype.card (DAGSeedSpace p ℓ C) := by
  let Rest := (j : {j : Fin C.numGates // j ≠ g}) → GateSeed p ℓ (C.gates j.1)
  let eSplit : DAGSeedSpace p ℓ C ≃ GateSeed p ℓ (C.gates g) × Rest :=
    { toFun := fun ω => (ω g, fun j => ω j.1)
      invFun := fun ⟨sg, rest⟩ j =>
        if h : j = g then h ▸ sg else rest ⟨j, h⟩
      left_inv := by
        intro ω; funext j
        by_cases h : j = g
        · subst h; simp
        · simp [h]
      right_inv := by
        rintro ⟨sg, rest⟩
        apply Prod.ext
        · simp
        · funext ⟨j, hj⟩; simp [hj] }
  let Pred : DAGSeedSpace p ℓ C → Prop := fun ω =>
    (∀ h : Fin C.numGates, h.val < g.val →
      (C.polyGateIdx p ℓ ω h.val h.isLt).eval (boolToZMod p ∘ x) =
      boolToZMod p (C.evalGateIdx x h.val h.isLt)) ∧
    (C.polyGateIdx p ℓ ω g.val g.isLt).eval (boolToZMod p ∘ x) ≠
      boolToZMod p (C.evalGateIdx x g.val g.isLt)
  have hcard_eq : (Finset.univ.filter Pred).card =
      ∑ rest : Rest, (Finset.univ.filter (fun sg : GateSeed p ℓ (C.gates g) =>
        Pred (eSplit.symm (sg, rest)))).card := by
    have h1 : (Finset.univ.filter Pred).card =
        (Finset.univ.filter (fun z : GateSeed p ℓ (C.gates g) × Rest =>
          Pred (eSplit.symm z))).card := by
      refine Finset.card_bij (fun ω _ => eSplit ω) ?_ ?_ ?_
      · intro ω hω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
        simpa using hω
      · intro ω₁ _ ω₂ _ h; exact eSplit.injective h
      · intro z hz
        refine ⟨eSplit.symm z, ?_, eSplit.apply_symm_apply z⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        exact hz
    rw [h1, Finset.card_eq_sum_ones]
    have hprod : (Finset.univ : Finset (GateSeed p ℓ (C.gates g) × Rest)) =
        Finset.univ ×ˢ Finset.univ := rfl
    rw [Finset.sum_filter, hprod, Finset.sum_product_right]
    refine Finset.sum_congr rfl (fun rest _ => ?_)
    rw [Finset.card_filter]
  rw [hcard_eq, Fintype.card_congr eSplit, Fintype.card_prod, Finset.sum_mul]
  calc
    ∑ rest : Rest, (Finset.univ.filter (fun sg : GateSeed p ℓ (C.gates g) =>
        Pred (eSplit.symm (sg, rest)))).card * p ^ ℓ
      ≤ ∑ _rest : Rest, Fintype.card (GateSeed p ℓ (C.gates g)) := by
        refine Finset.sum_le_sum (fun rest _ => ?_)
        let ⟨sg₀⟩ := instNonemptyGateSeed p ℓ (C.gates g)
        let ω₀ := eSplit.symm (sg₀, rest)
        by_cases hprev_ok : ∀ h : Fin C.numGates, h.val < g.val →
            (C.polyGateIdx p ℓ ω₀ h.val h.isLt).eval (boolToZMod p ∘ x) =
            boolToZMod p (C.evalGateIdx x h.val h.isLt)
        · have hprev_eq : ∀ (sg : GateSeed p ℓ (C.gates g)) (h : Fin g.val),
              C.polyGateIdx p ℓ (eSplit.symm (sg, rest)) h.val (lt_trans h.isLt g.isLt) =
              C.polyGateIdx p ℓ ω₀ h.val (lt_trans h.isLt g.isLt) := by
            intro sg h
            refine polyGateIdx_congr_le p ℓ C _ _ h.val (lt_trans h.isLt g.isLt) (fun j hj => ?_)
            have hjne : j ≠ g := by intro heq; subst heq; omega
            simp [ω₀, eSplit, hjne]
          let prevP : Fin g.val → MvPolynomial (Fin n) (ZMod p) :=
            fun h => C.polyGateIdx p ℓ ω₀ h.val (lt_trans h.isLt g.isLt)
          let prevB : Fin g.val → Bool :=
            fun h => C.evalGateIdx x h.val (lt_trans h.isLt g.isLt)
          have hwire_eval : ∀ w : DAGWire n g.val,
              (polyWire p prevP w).eval (boolToZMod p ∘ x) =
              boolToZMod p (evalWire prevB x w) := by
            intro w
            cases w with
            | var i => simp [polyWire, evalWire]
            | const b => simp [polyWire, evalWire]
            | gate h =>
              simp only [polyWire, evalWire, prevP, prevB]
              exact hprev_ok ⟨h.val, lt_trans h.isLt g.isLt⟩ h.isLt
          have hstep : ∀ sg : GateSeed p ℓ (C.gates g),
              C.polyGateIdx p ℓ (eSplit.symm (sg, rest)) g.val g.isLt =
              polyGate p ℓ prevP (C.gates g) sg := by
            intro sg
            rw [polyGateIdx]
            have hfun : (fun h : Fin g.val =>
                C.polyGateIdx p ℓ (eSplit.symm (sg, rest)) h.val (lt_trans h.isLt g.isLt)) = prevP := by
              funext h; exact hprev_eq sg h
            have hsg : (eSplit.symm (sg, rest)) g = sg := by simp [eSplit]
            rw [hfun]
            convert congrArg (polyGate p ℓ prevP (C.gates g)) hsg
          have heval_g : C.evalGateIdx x g.val g.isLt = evalGate p prevB x (C.gates g) := by
            rw [evalGateIdx]
          have hsub_sg : Finset.univ.filter (fun sg : GateSeed p ℓ (C.gates g) =>
              Pred (eSplit.symm (sg, rest))) ⊆
              Finset.univ.filter (fun sg : GateSeed p ℓ (C.gates g) =>
                (polyGate p ℓ prevP (C.gates g) sg).eval (boolToZMod p ∘ x) ≠
                boolToZMod p (evalGate p prevB x (C.gates g))) := by
            intro sg hsg
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hsg ⊢
            rw [← hstep sg, ← heval_g]
            exact hsg.2
          refine (Nat.mul_le_mul_right _ (Finset.card_le_card hsub_sg)).trans ?_
          generalize hg : C.gates g = gate
          cases gate with
          | not w =>
            have hempty : Finset.univ.filter (fun sg : GateSeed p ℓ (.not w) =>
                (polyGate p ℓ prevP (.not w) sg).eval (boolToZMod p ∘ x) ≠
                boolToZMod p (evalGate p prevB x (.not w))) = ∅ := by
              ext sg
              simp [polyGate, evalGate, map_sub, map_one, boolToZMod_not, hwire_eval w]
            rw [hempty, Finset.card_empty, zero_mul]
            exact Nat.zero_le _
          | modq ws =>
            have hmap : (ws.map (polyWire p prevP)).map (MvPolynomial.eval (boolToZMod p ∘ x)) =
                (ws.map (evalWire prevB x)).map (boolToZMod p) := by
              rw [List.map_map, List.map_map]
              exact List.map_congr_left (fun w _ => hwire_eval w)
            have hempty : Finset.univ.filter (fun sg : GateSeed p ℓ (.modq ws) =>
                (polyGate p ℓ prevP (.modq ws) sg).eval (boolToZMod p ∘ x) ≠
                boolToZMod p (evalGate p prevB x (.modq ws))) = ∅ := by
              ext sg
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                iff_false, not_not]
              exact modpGatePoly_eval_exact p (ws.map (polyWire p prevP))
                (ws.map (evalWire prevB x)) (boolToZMod p ∘ x) hmap
            rw [hempty, Finset.card_empty, zero_mul]
            exact Nat.zero_le _
          | or ws =>
            have hmap : (ws.map (polyWire p prevP)).map (MvPolynomial.eval (boolToZMod p ∘ x)) =
                (ws.map (evalWire prevB x)).map (boolToZMod p) := by
              rw [List.map_map, List.map_map]
              exact List.map_congr_left (fun w _ => hwire_eval w)
            have hany : ws.any (evalWire prevB x) = (ws.map (evalWire prevB x)).any id := by
              simp [List.any_map]
            simpa only [GateSeed, polyGate, evalGate, hany] using
              orGatePoly_error_card_le p ℓ ws.length (ws.map (polyWire p prevP))
                (ws.map (evalWire prevB x)) (boolToZMod p ∘ x) (by simp) hmap
          | and ws =>
            have hmap : (ws.map (polyWire p prevP)).map (MvPolynomial.eval (boolToZMod p ∘ x)) =
                (ws.map (evalWire prevB x)).map (boolToZMod p) := by
              rw [List.map_map, List.map_map]
              exact List.map_congr_left (fun w _ => hwire_eval w)
            have hall : ws.all (evalWire prevB x) = (ws.map (evalWire prevB x)).all id := by
              simp [List.all_map]
            simpa only [GateSeed, polyGate, evalGate, hall] using
              andGatePoly_error_card_le p ℓ ws.length (ws.map (polyWire p prevP))
                (ws.map (evalWire prevB x)) (boolToZMod p ∘ x) (by simp) hmap
        · have hempty : Finset.univ.filter (fun sg : GateSeed p ℓ (C.gates g) =>
              Pred (eSplit.symm (sg, rest))) = ∅ := by
            ext sg
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
            intro hP
            apply hprev_ok
            intro h hh
            have heq : C.polyGateIdx p ℓ ω₀ h.val h.isLt =
                C.polyGateIdx p ℓ (eSplit.symm (sg, rest)) h.val h.isLt := by
              refine polyGateIdx_congr_le p ℓ C _ _ h.val h.isLt (fun j hj => ?_)
              have hjne : j ≠ g := by intro heq; subst heq; omega
              simp [ω₀, eSplit, hjne]
            rw [heq]
            exact hP.1 h hh
          rw [hempty, Finset.card_empty, zero_mul]
          exact Nat.zero_le _
    _ = Fintype.card (GateSeed p ℓ (C.gates g)) * Fintype.card Rest := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

/-- **Razborov–Smolensky Deterministic Low-Degree Polynomial Approximation for Arbitrary-Fan-Out DAGs:**
For ANY `C : AC0pDAG p n` and ANY `T : Finset (Fin n → Bool)`, there exists deterministic `P` with
`P.totalDegree ≤ ((p - 1) * ℓ) ^ C.depth` and `E.card * p ^ ℓ ≤ C.size * T.card`. -/
theorem exists_low_degree_poly_approx_on_subset (p ℓ : ℕ) [Fact p.Prime] (hℓ : 1 ≤ ℓ) {n : ℕ}
    (C : AC0pDAG p n) (T : Finset (Fin n → Bool)) :
    ∃ P : MvPolynomial (Fin n) (ZMod p),
      P.totalDegree ≤ ((p - 1) * ℓ) ^ C.depth ∧
      (T.filter (fun x => P.eval (boolToZMod p ∘ x) ≠ boolToZMod p (C.eval x))).card * p ^ ℓ ≤
        C.size * T.card := by
  classical
  let Ω := DAGSeedSpace p ℓ C
  have hpoint : ∀ x : Fin n → Bool,
      (Finset.univ.filter (fun ω : Ω =>
        (C.dagPoly p ℓ ω).eval (boolToZMod p ∘ x) ≠ boolToZMod p (C.eval x))).card * p ^ ℓ ≤
      C.size * Fintype.card Ω := by
    intro x
    have hsub : Finset.univ.filter (fun ω : Ω =>
        (C.dagPoly p ℓ ω).eval (boolToZMod p ∘ x) ≠ boolToZMod p (C.eval x)) ⊆
        Finset.univ.biUnion (fun g : Fin C.numGates =>
          Finset.univ.filter (fun ω : Ω =>
            (∀ h : Fin C.numGates, h.val < g.val →
              (C.polyGateIdx p ℓ ω h.val h.isLt).eval (boolToZMod p ∘ x) =
              boolToZMod p (C.evalGateIdx x h.val h.isLt)) ∧
            (C.polyGateIdx p ℓ ω g.val g.isLt).eval (boolToZMod p ∘ x) ≠
              boolToZMod p (C.evalGateIdx x g.val g.isLt))) := by
      intro ω hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
      have hexFail : ∃ k : ℕ, ∃ hk : k < C.numGates,
          (C.polyGateIdx p ℓ ω k hk).eval (boolToZMod p ∘ x) ≠
          boolToZMod p (C.evalGateIdx x k hk) := by
        cases hout : C.output with
        | var i => simp [dagPoly, eval, hout, polyWire, evalWire] at hω
        | const b => simp [dagPoly, eval, hout, polyWire, evalWire] at hω
        | gate g =>
          refine ⟨g.val, g.isLt, ?_⟩
          simpa [dagPoly, eval, hout, polyWire, evalWire] using hω
      let k₀ := Nat.find hexFail
      have hk₀_spec := Nat.find_spec hexFail
      rcases hk₀_spec with ⟨hk₀_lt, hk₀_neq⟩
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      refine ⟨⟨k₀, hk₀_lt⟩, ?_, hk₀_neq⟩
      intro h hh
      by_contra hne
      exact Nat.find_min hexFail hh ⟨h.isLt, hne⟩
    calc
      (Finset.univ.filter (fun ω : Ω =>
          (C.dagPoly p ℓ ω).eval (boolToZMod p ∘ x) ≠ boolToZMod p (C.eval x))).card * p ^ ℓ
        ≤ (Finset.univ.biUnion (fun g : Fin C.numGates =>
            Finset.univ.filter (fun ω : Ω =>
              (∀ h : Fin C.numGates, h.val < g.val →
                (C.polyGateIdx p ℓ ω h.val h.isLt).eval (boolToZMod p ∘ x) =
                boolToZMod p (C.evalGateIdx x h.val h.isLt)) ∧
              (C.polyGateIdx p ℓ ω g.val g.isLt).eval (boolToZMod p ∘ x) ≠
                boolToZMod p (C.evalGateIdx x g.val g.isLt)))).card * p ^ ℓ :=
          Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
      _ ≤ (∑ g : Fin C.numGates, (Finset.univ.filter (fun ω : Ω =>
            (∀ h : Fin C.numGates, h.val < g.val →
              (C.polyGateIdx p ℓ ω h.val h.isLt).eval (boolToZMod p ∘ x) =
              boolToZMod p (C.evalGateIdx x h.val h.isLt)) ∧
            (C.polyGateIdx p ℓ ω g.val g.isLt).eval (boolToZMod p ∘ x) ≠
              boolToZMod p (C.evalGateIdx x g.val g.isLt))).card) * p ^ ℓ :=
          Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ g : Fin C.numGates, (Finset.univ.filter (fun ω : Ω =>
            (∀ h : Fin C.numGates, h.val < g.val →
              (C.polyGateIdx p ℓ ω h.val h.isLt).eval (boolToZMod p ∘ x) =
              boolToZMod p (C.evalGateIdx x h.val h.isLt)) ∧
            (C.polyGateIdx p ℓ ω g.val g.isLt).eval (boolToZMod p ∘ x) ≠
              boolToZMod p (C.evalGateIdx x g.val g.isLt))).card * p ^ ℓ :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ _g : Fin C.numGates, Fintype.card Ω :=
          Finset.sum_le_sum (fun g _ => C.dag_first_fail_card_le p ℓ x g)
      _ = C.size * Fintype.card Ω := by simp [AC0pDAG.size]
  have hne : (Finset.univ : Finset Ω).Nonempty := Finset.univ_nonempty
  have hdouble :
      ∑ ω : Ω, (T.filter (fun x =>
        (C.dagPoly p ℓ ω).eval (boolToZMod p ∘ x) ≠ boolToZMod p (C.eval x))).card * p ^ ℓ ≤
      Fintype.card Ω * (C.size * T.card) := by
    have hswap :
        ∑ ω : Ω, (T.filter (fun x =>
          (C.dagPoly p ℓ ω).eval (boolToZMod p ∘ x) ≠ boolToZMod p (C.eval x))).card =
        ∑ x ∈ T, (Finset.univ.filter (fun ω : Ω =>
          (C.dagPoly p ℓ ω).eval (boolToZMod p ∘ x) ≠ boolToZMod p (C.eval x))).card := by
      simp only [Finset.card_filter]; exact Finset.sum_comm
    calc
      ∑ ω : Ω, (T.filter (fun x =>
          (C.dagPoly p ℓ ω).eval (boolToZMod p ∘ x) ≠ boolToZMod p (C.eval x))).card * p ^ ℓ
        = (∑ ω : Ω, (T.filter (fun x =>
            (C.dagPoly p ℓ ω).eval (boolToZMod p ∘ x) ≠ boolToZMod p (C.eval x))).card) * p ^ ℓ := by
          rw [← Finset.sum_mul]
      _ = ∑ x ∈ T, (Finset.univ.filter (fun ω : Ω =>
            (C.dagPoly p ℓ ω).eval (boolToZMod p ∘ x) ≠ boolToZMod p (C.eval x))).card * p ^ ℓ := by
          rw [hswap, Finset.sum_mul]
      _ ≤ ∑ _x ∈ T, C.size * Fintype.card Ω := Finset.sum_le_sum (fun x _ => hpoint x)
      _ = Fintype.card Ω * (C.size * T.card) := by
          rw [Finset.sum_const, smul_eq_mul]; ring
  rcases exists_le_of_sum_le_card_mul (Finset.univ : Finset Ω) hne
      (fun ω => (T.filter (fun x =>
        (C.dagPoly p ℓ ω).eval (boolToZMod p ∘ x) ≠ boolToZMod p (C.eval x))).card * p ^ ℓ)
      (C.size * T.card) (by simpa [Finset.card_univ] using hdouble) with ⟨ω₀, _, hω₀⟩
  exact ⟨C.dagPoly p ℓ ω₀, C.dagPoly_totalDegree_le p ℓ hℓ ω₀, hω₀⟩

end AC0pDAG

/-! ## Section 4: Pure-Integer Anti-Concentration (Zero Floats!) -/

/-! ### Part 4A: 5-Line Central Binomial Bound & Hypercube Tail Floor -/

/-- Exact integer central-binomial recurrence: `(k + 1) * C(2k + 2, k + 1) = 2 * (2k + 1) * C(2k, k)`. -/
theorem central_binom_step (k : ℕ) :
    (k + 1) * Nat.choose (2 * k + 2) (k + 1) = 2 * (2 * k + 1) * Nat.choose (2 * k) k := by
  have h2 := Nat.choose_succ_succ (2 * k + 1) k
  have hsym : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k + 1) k := by
    have := Nat.choose_symm (show k ≤ 2 * k + 1 by omega)
    simpa [show 2 * k + 1 - k = k + 1 by omega] using this
  have h3 := Nat.add_one_mul_choose_eq (2 * k) k
  have h5 : Nat.choose (2 * k + 2) (k + 1) = 2 * Nat.choose (2 * k + 1) (k + 1) := by
    have : Nat.choose (2 * k + 2) (k + 1) =
        Nat.choose (2 * k + 1) k + Nat.choose (2 * k + 1) (k + 1) := h2
    rw [this, hsym]; ring
  rw [h5]
  nlinarith

/-- **5-Line Exact Integer Central-Binomial Bound (Zero Stirling Floats!):**
For ALL `k : ℕ`, `(2 * k + 1) * (Nat.choose (2 * k) k) ^ 2 ≤ 4 ^ (2 * k)`. -/
theorem central_binom_sq_le (k : ℕ) :
    (2 * k + 1) * (Nat.choose (2 * k) k) ^ 2 ≤ 4 ^ (2 * k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := central_binom_step k
    have hpos : 0 < (k + 1) ^ 2 := by positivity
    suffices hmul :
        (k + 1) ^ 2 * ((2 * (k + 1) + 1) * (Nat.choose (2 * (k + 1)) (k + 1)) ^ 2) ≤
        (k + 1) ^ 2 * 4 ^ (2 * (k + 1)) from Nat.le_of_mul_le_mul_left hmul hpos
    have hlhs : (k + 1) ^ 2 * ((2 * (k + 1) + 1) * (Nat.choose (2 * (k + 1)) (k + 1)) ^ 2) =
        4 * (2 * k + 3) * (2 * k + 1) * ((2 * k + 1) * (Nat.choose (2 * k) k) ^ 2) := by
      have hsq : ((k + 1) * Nat.choose (2 * k + 2) (k + 1)) ^ 2 =
          (2 * (2 * k + 1) * Nat.choose (2 * k) k) ^ 2 := congrArg (· ^ 2) hstep
      have h2k : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [h2k]
      calc
        (k + 1) ^ 2 * ((2 * k + 2 + 1) * (Nat.choose (2 * k + 2) (k + 1)) ^ 2)
          = (2 * k + 3) * ((k + 1) * Nat.choose (2 * k + 2) (k + 1)) ^ 2 := by ring
        _ = (2 * k + 3) * (2 * (2 * k + 1) * Nat.choose (2 * k) k) ^ 2 := by rw [hsq]
        _ = 4 * (2 * k + 3) * (2 * k + 1) * ((2 * k + 1) * (Nat.choose (2 * k) k) ^ 2) := by ring
    have hquad : (2 * k + 3) * (2 * k + 1) ≤ 4 * (k + 1) ^ 2 := by nlinarith
    have hpow : 4 ^ (2 * (k + 1)) = 16 * 4 ^ (2 * k) := by
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]; norm_num; ring
    rw [hlhs, hpow]
    calc
      4 * (2 * k + 3) * (2 * k + 1) * ((2 * k + 1) * (Nat.choose (2 * k) k) ^ 2)
        ≤ 4 * (2 * k + 3) * (2 * k + 1) * 4 ^ (2 * k) := Nat.mul_le_mul_left _ ih
      _ = 4 * ((2 * k + 3) * (2 * k + 1)) * 4 ^ (2 * k) := by ring
      _ ≤ 4 * (4 * (k + 1) ^ 2) * 4 ^ (2 * k) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hquad)
      _ = (k + 1) ^ 2 * (16 * 4 ^ (2 * k)) := by ring

/-- Universal central-binomial bound for ALL `n : ℕ` (both even and odd):
`(n + 1) * (Nat.choose n (n / 2)) ^ 2 ≤ 2 ^ (2 * n)`. -/
theorem choose_middle_sq_le (n : ℕ) :
    (n + 1) * (Nat.choose n (n / 2)) ^ 2 ≤ 2 ^ (2 * n) := by
  have hpow4 : ∀ m : ℕ, 4 ^ m = 2 ^ (2 * m) := by
    intro m
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hdiv : (k + k) / 2 = k := by omega
    rw [hdiv, show k + k = 2 * k by omega, ← hpow4 (2 * k)]
    exact central_binom_sq_le k
  · have hdiv : (2 * k + 1) / 2 = k := by omega
    rw [hdiv]
    have hdbl : 2 * Nat.choose (2 * k + 1) k = Nat.choose (2 * k + 2) (k + 1) := by
      have h2 := Nat.choose_succ_succ (2 * k + 1) k
      have hsym : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k + 1) k := by
        have := Nat.choose_symm (show k ≤ 2 * k + 1 by omega)
        simpa [show 2 * k + 1 - k = k + 1 by omega] using this
      rw [h2, hsym]; ring
    suffices h4 : 4 * ((2 * k + 1 + 1) * (Nat.choose (2 * k + 1) k) ^ 2) ≤
        4 * 2 ^ (2 * (2 * k + 1)) from Nat.le_of_mul_le_mul_left h4 (by norm_num)
    calc
      4 * ((2 * k + 1 + 1) * (Nat.choose (2 * k + 1) k) ^ 2)
        = (2 * k + 2) * (2 * Nat.choose (2 * k + 1) k) ^ 2 := by ring
      _ = (2 * k + 2) * (Nat.choose (2 * k + 2) (k + 1)) ^ 2 := by rw [hdbl]
      _ ≤ (2 * (k + 1) + 1) * (Nat.choose (2 * (k + 1)) (k + 1)) ^ 2 := by
          rw [show 2 * (k + 1) = 2 * k + 2 by omega]
          exact Nat.mul_le_mul_right _ (by omega)
      _ ≤ 4 ^ (2 * (k + 1)) := central_binom_sq_le (k + 1)
      _ = 4 * 2 ^ (2 * (2 * k + 1)) := by
          rw [hpow4 (2 * (k + 1)), show 2 * (2 * (k + 1)) = 2 * (2 * k + 1) + 2 by omega,
            pow_add]; ring

/-- Hypercube upper tail sum `∑_{j > n / 2 + D} C(n, j)`. -/
def binomTail (n D : ℕ) : ℕ :=
  ∑ j ∈ (Finset.range (n + 1)).filter (fun j => n / 2 + D < j), Nat.choose n j

/-- Exact integer hypercube tail floor: whenever `16 * (2 * D + 1) ^ 2 ≤ 9 * (n + 1)`,
at least `1 / 8` of `{0, 1}^n` has Hamming weight strictly above `n / 2 + D`. -/
theorem binom_tail_ge_eighth_sharp (n D : ℕ) (hcond : 16 * (2 * D + 1) ^ 2 ≤ 9 * (n + 1)) :
    2 ^ n ≤ 8 * binomTail n D := by
  let S := Finset.range (n + 1)
  let R := S.filter (fun j => n / 2 + D < j)
  let L' := S.filter (fun j => j + (n / 2 + D) < n)
  let M := S.filter (fun j => n ≤ j + (n / 2 + D) ∧ j ≤ n / 2 + D)
  have hsum_all : ∑ j ∈ S, Nat.choose n j = 2 ^ n := Nat.sum_range_choose n
  have hRL_eq : ∑ j ∈ L', Nat.choose n j = ∑ j ∈ R, Nat.choose n j := by
    refine Finset.sum_bij (fun j _ => n - j) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [L', R, S, Finset.mem_filter, Finset.mem_range] at hj ⊢
      omega
    · intro j₁ hj₁ j₂ hj₂ heq
      simp only [L', S, Finset.mem_filter, Finset.mem_range] at hj₁ hj₂
      omega
    · intro k hk
      simp only [R, S, Finset.mem_filter, Finset.mem_range] at hk
      refine ⟨n - k, ?_, by omega⟩
      simp only [L', S, Finset.mem_filter, Finset.mem_range]
      omega
    · intro j hj
      simp only [L', S, Finset.mem_filter, Finset.mem_range] at hj
      exact (Nat.choose_symm (by omega)).symm
  have hdisj_LR : Disjoint L' R := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    simp only [L', R, Finset.mem_filter] at h1 h2
    omega
  have hdisj_LRM : Disjoint (L' ∪ R) M := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    simp only [Finset.mem_union, L', R, M, Finset.mem_filter] at h1 h2
    omega
  have hunion : (L' ∪ R) ∪ M = S := by
    ext j
    simp only [Finset.mem_union, L', R, M, Finset.mem_filter]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro h
      by_cases h1 : j + (n / 2 + D) < n
      · exact Or.inl (Or.inl ⟨h, h1⟩)
      · by_cases h2 : n / 2 + D < j
        · exact Or.inl (Or.inr ⟨h, h2⟩)
        · exact Or.inr ⟨h, by omega, by omega⟩
  have hpart : 2 ^ n = 2 * binomTail n D + ∑ j ∈ M, Nat.choose n j := by
    rw [← hsum_all, ← hunion, Finset.sum_union hdisj_LRM, Finset.sum_union hdisj_LR, hRL_eq]
    dsimp only [binomTail, R, S]
    ring
  have hM_card : M.card ≤ 2 * D + 1 := by
    have hsub : M ⊆ Finset.Icc (n - (n / 2 + D)) (n / 2 + D) := by
      intro j hj
      simp only [M, S, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hj ⊢
      omega
    calc
      M.card ≤ (Finset.Icc (n - (n / 2 + D)) (n / 2 + D)).card := Finset.card_le_card hsub
      _ = n / 2 + D + 1 - (n - (n / 2 + D)) := Nat.card_Icc _ _
      _ ≤ 2 * D + 1 := by omega
  have hM_sum : ∑ j ∈ M, Nat.choose n j ≤ (2 * D + 1) * Nat.choose n (n / 2) := by
    calc
      ∑ j ∈ M, Nat.choose n j ≤ ∑ _j ∈ M, Nat.choose n (n / 2) :=
        Finset.sum_le_sum (fun j _ => Nat.choose_le_middle j n)
      _ = M.card * Nat.choose n (n / 2) := by simp
      _ ≤ (2 * D + 1) * Nat.choose n (n / 2) := Nat.mul_le_mul_right _ hM_card
  have hM_le : 4 * (∑ j ∈ M, Nat.choose n j) ≤ 3 * 2 ^ n := by
    suffices hsq : (4 * ∑ j ∈ M, Nat.choose n j) ^ 2 ≤ (3 * 2 ^ n) ^ 2 from by
      nlinarith
    have hpos : 0 < n + 1 := Nat.succ_pos n
    suffices hmul : (n + 1) * (4 * ∑ j ∈ M, Nat.choose n j) ^ 2 ≤ (n + 1) * (3 * 2 ^ n) ^ 2 from
      Nat.le_of_mul_le_mul_left hmul hpos
    have hmid := choose_middle_sq_le n
    calc
      (n + 1) * (4 * ∑ j ∈ M, Nat.choose n j) ^ 2
        ≤ (n + 1) * (4 * ((2 * D + 1) * Nat.choose n (n / 2))) ^ 2 := by
          refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left 4 hM_sum) 2)
      _ = 16 * (2 * D + 1) ^ 2 * ((n + 1) * (Nat.choose n (n / 2)) ^ 2) := by ring
      _ ≤ (9 * (n + 1)) * 2 ^ (2 * n) := Nat.mul_le_mul hcond hmid
      _ = (n + 1) * (3 * 2 ^ n) ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm n 2]; ring
  omega

/-- Clean hypercube tail floor: for all `n ≥ 1` and `16 * D ^ 2 ≤ n`, `2 ^ n ≤ 8 * binomTail n D`. -/
theorem binom_tail_ge_eighth (n D : ℕ) (hn : 1 ≤ n) (hD : 16 * D ^ 2 ≤ n) :
    2 ^ n ≤ 8 * binomTail n D := by
  refine binom_tail_ge_eighth_sharp n D ?_
  rcases D with _ | D
  · omega
  · have h3 : 2 * (D + 1) + 1 ≤ 3 * (D + 1) := by omega
    have hsq : (2 * (D + 1) + 1) ^ 2 ≤ (3 * (D + 1)) ^ 2 := Nat.pow_le_pow_left h3 2
    nlinarith

/-! ### Part 4B: Exact 2nd & 4th Moment Paley–Zygmund Tail Floors (`{0, 1, 2}^m` and `{±1}^n`) -/

/-- Centered trinomial coordinate sum `∑_{i=1}^m (e_i - 1) ∈ ℤ` for `e : Fin m → Fin 3`. -/
def triCenteredSum (m : ℕ) (e : Fin m → Fin 3) : ℤ :=
  ∑ i : Fin m, (((e i).val : ℤ) - 1)

private theorem tri_single_moments :
    (∑ a : Fin 3, ((a.val : ℤ) - 1)) = 0 ∧
    (∑ a : Fin 3, ((a.val : ℤ) - 1) ^ 2) = 2 ∧
    (∑ a : Fin 3, ((a.val : ℤ) - 1) ^ 3) = 0 ∧
    (∑ a : Fin 3, ((a.val : ℤ) - 1) ^ 4) = 2 := by
  decide

private theorem sum_fin_succ_fin3 {α : Type*} [AddCommMonoid α] (m : ℕ)
    (f : (Fin (m + 1) → Fin 3) → α) :
    ∑ e : Fin (m + 1) → Fin 3, f e =
    ∑ a : Fin 3, ∑ e : Fin m → Fin 3, f (Fin.cons a e) := by
  let eEquiv : Fin 3 × (Fin m → Fin 3) ≃ (Fin (m + 1) → Fin 3) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun g => (g 0, Fin.tail g)
      left_inv := fun ⟨a, e⟩ => by simp
      right_inv := fun g => Fin.cons_self_tail g }
  rw [← Fintype.sum_equiv eEquiv (fun p => f (eEquiv p)) f (fun _ => rfl)]
  exact Fintype.sum_prod_type (fun p : Fin 3 × (Fin m → Fin 3) => f (Fin.cons p.1 p.2))

/-- Exact 1st, 2nd, 3rd, and 4th integer moments of `∑_{i=1}^m (e_i - 1)` on `{0, 1, 2}^m`. -/
theorem trinomial_exact_moments (m : ℕ) :
    (∑ e : Fin m → Fin 3, triCenteredSum m e) = 0 ∧
    3 * (∑ e : Fin m → Fin 3, (triCenteredSum m e) ^ 2) = (2 * (m : ℤ)) * 3 ^ m ∧
    (∑ e : Fin m → Fin 3, (triCenteredSum m e) ^ 3) = 0 ∧
    3 * (∑ e : Fin m → Fin 3, (triCenteredSum m e) ^ 4) =
      (4 * (m : ℤ) ^ 2 - 2 * (m : ℤ)) * 3 ^ m := by
  rcases tri_single_moments with ⟨h1, h2, h3, h4⟩
  induction m with
  | zero =>
    simp [triCenteredSum]
  | succ m ih =>
    rcases ih with ⟨ih1, ih2, ih3, ih4⟩
    have hcard : (∑ _e : Fin m → Fin 3, (1 : ℤ)) = 3 ^ m := by
      simp [Fintype.card_fin]
    have hstep_sum : ∀ (a : Fin 3) (e : Fin m → Fin 3),
        triCenteredSum (m + 1) (Fin.cons a e) = ((a.val : ℤ) - 1) + triCenteredSum m e := by
      intro a e
      simp [triCenteredSum, Fin.sum_univ_succ]; ring
    have hM1 : (∑ e : Fin (m + 1) → Fin 3, triCenteredSum (m + 1) e) = 0 := by
      rw [sum_fin_succ_fin3]
      have hinner : ∀ a : Fin 3,
          ∑ e : Fin m → Fin 3, triCenteredSum (m + 1) (Fin.cons a e) =
          ((a.val : ℤ) - 1) * (3 : ℤ) ^ m := by
        intro a
        simp_rw [hstep_sum]
        rw [Finset.sum_add_distrib, ih1, add_zero, Finset.sum_const, Finset.card_univ,
          Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, mul_comm]
        push_cast; rfl
      simp_rw [hinner]
      rw [← Finset.sum_mul, h1, zero_mul]
    have hM2 : 3 * (∑ e : Fin (m + 1) → Fin 3, (triCenteredSum (m + 1) e) ^ 2) =
        (2 * ((m + 1 : ℕ) : ℤ)) * 3 ^ (m + 1) := by
      have hexp : ∑ e : Fin (m + 1) → Fin 3, (triCenteredSum (m + 1) e) ^ 2 =
          2 * (3 : ℤ) ^ m + 3 * (∑ e : Fin m → Fin 3, (triCenteredSum m e) ^ 2) := by
        rw [sum_fin_succ_fin3]
        have hpoly : ∀ (a : Fin 3) (e : Fin m → Fin 3),
            (triCenteredSum (m + 1) (Fin.cons a e)) ^ 2 =
            ((a.val : ℤ) - 1) ^ 2 * 1 + 2 * ((a.val : ℤ) - 1) * triCenteredSum m e +
            (triCenteredSum m e) ^ 2 := by
          intro a e; rw [hstep_sum]; ring
        have hinner : ∀ a : Fin 3,
            ∑ e : Fin m → Fin 3, (triCenteredSum (m + 1) (Fin.cons a e)) ^ 2 =
            ((a.val : ℤ) - 1) ^ 2 * 3 ^ m + ∑ e : Fin m → Fin 3, (triCenteredSum m e) ^ 2 := by
          intro a
          simp_rw [hpoly]
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            hcard, ih1, mul_zero, add_zero]
        simp_rw [hinner]
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, h2, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin]
        ring
      rw [hexp, mul_add, ih2]
      push_cast
      rw [pow_succ]
      ring
    have hM3 : (∑ e : Fin (m + 1) → Fin 3, (triCenteredSum (m + 1) e) ^ 3) = 0 := by
      rw [sum_fin_succ_fin3]
      have hpoly : ∀ (a : Fin 3) (e : Fin m → Fin 3),
          (triCenteredSum (m + 1) (Fin.cons a e)) ^ 3 =
          ((a.val : ℤ) - 1) ^ 3 * 1 +
          3 * ((a.val : ℤ) - 1) ^ 2 * triCenteredSum m e +
          3 * ((a.val : ℤ) - 1) * (triCenteredSum m e) ^ 2 +
          (triCenteredSum m e) ^ 3 := by
        intro a e; rw [hstep_sum]; ring
      have hinner : ∀ a : Fin 3,
          ∑ e : Fin m → Fin 3, (triCenteredSum (m + 1) (Fin.cons a e)) ^ 3 =
          ((a.val : ℤ) - 1) ^ 3 * 3 ^ m +
          3 * ((a.val : ℤ) - 1) * ∑ e : Fin m → Fin 3, (triCenteredSum m e) ^ 2 := by
        intro a
        simp_rw [hpoly]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hcard, ih1, ih3, mul_zero,
          add_zero, add_zero]
      simp_rw [hinner]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, h3, zero_mul, zero_add,
        ← Finset.sum_mul, ← Finset.mul_sum, h1, mul_zero, zero_mul]
    have hM4 : 3 * (∑ e : Fin (m + 1) → Fin 3, (triCenteredSum (m + 1) e) ^ 4) =
        (4 * ((m + 1 : ℕ) : ℤ) ^ 2 - 2 * ((m + 1 : ℕ) : ℤ)) * 3 ^ (m + 1) := by
      have hexp : ∑ e : Fin (m + 1) → Fin 3, (triCenteredSum (m + 1) e) ^ 4 =
          2 * (3 : ℤ) ^ m +
          12 * (∑ e : Fin m → Fin 3, (triCenteredSum m e) ^ 2) +
          3 * (∑ e : Fin m → Fin 3, (triCenteredSum m e) ^ 4) := by
        rw [sum_fin_succ_fin3]
        have hpoly : ∀ (a : Fin 3) (e : Fin m → Fin 3),
            (triCenteredSum (m + 1) (Fin.cons a e)) ^ 4 =
            ((a.val : ℤ) - 1) ^ 4 * 1 +
            4 * ((a.val : ℤ) - 1) ^ 3 * triCenteredSum m e +
            6 * ((a.val : ℤ) - 1) ^ 2 * (triCenteredSum m e) ^ 2 +
            4 * ((a.val : ℤ) - 1) * (triCenteredSum m e) ^ 3 +
            (triCenteredSum m e) ^ 4 := by
          intro a e; rw [hstep_sum]; ring
        have hinner : ∀ a : Fin 3,
            ∑ e : Fin m → Fin 3, (triCenteredSum (m + 1) (Fin.cons a e)) ^ 4 =
            ((a.val : ℤ) - 1) ^ 4 * 3 ^ m +
            6 * ((a.val : ℤ) - 1) ^ 2 * (∑ e : Fin m → Fin 3, (triCenteredSum m e) ^ 2) +
            ∑ e : Fin m → Fin 3, (triCenteredSum m e) ^ 4 := by
          intro a
          simp_rw [hpoly]
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
            Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
            ← Finset.mul_sum, hcard, ih1, ih3, mul_zero, mul_zero, add_zero, add_zero]
        simp_rw [hinner]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        have hA : (∑ a : Fin 3, ((a.val : ℤ) - 1) ^ 4 * 3 ^ m) = 2 * 3 ^ m := by
          rw [← Finset.sum_mul, h4]
        have hB : (∑ a : Fin 3, 6 * ((a.val : ℤ) - 1) ^ 2 *
            ∑ e : Fin m → Fin 3, (triCenteredSum m e) ^ 2) =
            12 * ∑ e : Fin m → Fin 3, (triCenteredSum m e) ^ 2 := by
          rw [← Finset.sum_mul, ← Finset.mul_sum, h2]; ring
        have hC : (∑ _a : Fin 3, ∑ e : Fin m → Fin 3, (triCenteredSum m e) ^ 4) =
            3 * ∑ e : Fin m → Fin 3, (triCenteredSum m e) ^ 4 := by
          simp
        rw [hA, hB, hC]
      have hcalc : 3 * (∑ e : Fin (m + 1) → Fin 3, (triCenteredSum (m + 1) e) ^ 4) =
          6 * (3 : ℤ) ^ m +
          12 * (3 * ∑ e : Fin m → Fin 3, (triCenteredSum m e) ^ 2) +
          3 * (3 * ∑ e : Fin m → Fin 3, (triCenteredSum m e) ^ 4) := by
        rw [hexp]; ring
      rw [hcalc, ih2, ih4]
      push_cast
      rw [pow_succ]
      ring
    exact ⟨hM1, hM2, hM3, hM4⟩

/-- **Exact Integer Paley–Zygmund Tail Floor on `{0, 1, 2}^m`:**
Whenever `1 ≤ m` and `6 * D ^ 2 ≤ m`, at least `3 / 32` (hence `≥ 1 / 16`) of all `e ∈ {0, 1, 2}^m`
satisfy `∑ i, (e i).val > m + D`. Zero floats, zero unimodality, zero Stirling! -/
theorem trinomial_paley_zygmund_tail (m D : ℕ) (hm : 1 ≤ m) (hD : 6 * D ^ 2 ≤ m) :
    3 * 3 ^ m ≤ 32 * (Finset.univ.filter (fun e : Fin m → Fin 3 => m + D < ∑ i, (e i).val)).card := by
  rcases trinomial_exact_moments m with ⟨_, hM2, _, hM4⟩
  let Z : (Fin m → Fin 3) → ℤ := fun e => (triCenteredSum m e) ^ 2
  let S1 : ℤ := ∑ e : Fin m → Fin 3, Z e
  let S2 : ℤ := ∑ e : Fin m → Fin 3, (Z e) ^ 2
  let A : Finset (Fin m → Fin 3) := Finset.univ.filter (fun e => (D : ℤ) ^ 2 < Z e)
  let Ac : Finset (Fin m → Fin 3) := Finset.univ.filter (fun e => ¬ ((D : ℤ) ^ 2 < Z e))
  have hS1_eq : 3 * S1 = 2 * (m : ℤ) * 3 ^ m := hM2
  have hS2_eq : 3 * S2 = (4 * (m : ℤ) ^ 2 - 2 * (m : ℤ)) * 3 ^ m := by
    have h4 : S2 = ∑ e : Fin m → Fin 3, (triCenteredSum m e) ^ 4 := by
      refine Finset.sum_congr rfl (fun e _ => by simp [Z]; ring)
    rw [h4]; exact hM4
  have hS1_pos : (0 : ℤ) < S1 := by
    have h3pos : (0 : ℤ) < 3 ^ m := by positivity
    have hmpos : (0 : ℤ) < m := by exact_mod_cast hm
    nlinarith
  have hS2_bound : S2 * (3 : ℤ) ^ m ≤ 3 * S1 ^ 2 := by
    have h3m_nonneg : (0 : ℤ) ≤ 3 ^ m := by positivity
    have hm_nonneg : (0 : ℤ) ≤ m := by positivity
    have h1 : 3 * S2 ≤ 4 * (m : ℤ) ^ 2 * 3 ^ m := by nlinarith
    have h2 : 9 * (S2 * (3 : ℤ) ^ m) ≤ 9 * (3 * S1 ^ 2) := by
      calc
        9 * (S2 * (3 : ℤ) ^ m) = 3 * (3 * S2) * 3 ^ m := by ring
        _ ≤ 3 * (4 * (m : ℤ) ^ 2 * 3 ^ m) * 3 ^ m := by nlinarith
        _ = 3 * (2 * (m : ℤ) * 3 ^ m) ^ 2 := by ring
        _ = 3 * (3 * S1) ^ 2 := by rw [hS1_eq]
        _ = 9 * (3 * S1 ^ 2) := by ring
    linarith
  have hsplit : S1 = (∑ e ∈ A, Z e) + (∑ e ∈ Ac, Z e) := by
    simpa [S1, A, Ac] using (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun e : Fin m → Fin 3 => (D : ℤ) ^ 2 < Z e) Z).symm
  have hAc_le : ∑ e ∈ Ac, Z e ≤ (D : ℤ) ^ 2 * 3 ^ m := by
    calc
      ∑ e ∈ Ac, Z e ≤ ∑ _e ∈ Ac, (D : ℤ) ^ 2 := by
        refine Finset.sum_le_sum (fun e he => ?_)
        simp only [Ac, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at he
        exact he
      _ = (Ac.card : ℤ) * (D : ℤ) ^ 2 := by simp
      _ ≤ (3 ^ m : ℤ) * (D : ℤ) ^ 2 := by
        have hcard : Ac.card ≤ 3 ^ m := by
          calc
            Ac.card ≤ Fintype.card (Fin m → Fin 3) := Finset.card_le_univ _
            _ = 3 ^ m := by simp
        have hD2 : (0 : ℤ) ≤ (D : ℤ) ^ 2 := by positivity
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hD2
      _ = (D : ℤ) ^ 2 * 3 ^ m := by ring
  have hAc_quarter : 4 * (∑ e ∈ Ac, Z e) ≤ S1 := by
    have hDz : 6 * (D : ℤ) ^ 2 ≤ (m : ℤ) := by exact_mod_cast hD
    have h3m_nonneg : (0 : ℤ) ≤ 3 ^ m := by positivity
    nlinarith
  have hA_ge : 3 * S1 ≤ 4 * (∑ e ∈ A, Z e) := by linarith
  have hCS : (∑ e ∈ A, Z e) ^ 2 ≤ (A.card : ℤ) * (∑ e ∈ A, (Z e) ^ 2) :=
    sq_sum_le_card_mul_sum_sq
  have hAS2 : ∑ e ∈ A, (Z e) ^ 2 ≤ S2 := by
    refine Finset.sum_le_univ_sum_of_nonneg (fun e => by positivity)
  have hA_sq : 9 * S1 ^ 2 ≤ 16 * (A.card : ℤ) * S2 := by
    have hA_nonneg : (0 : ℤ) ≤ ∑ e ∈ A, Z e := Finset.sum_nonneg (fun e _ => by positivity)
    have hcard_nonneg : (0 : ℤ) ≤ (A.card : ℤ) := by positivity
    have h1 : (3 * S1) ^ 2 ≤ (4 * ∑ e ∈ A, Z e) ^ 2 := by nlinarith
    have h2 : (A.card : ℤ) * (∑ e ∈ A, (Z e) ^ 2) ≤ (A.card : ℤ) * S2 :=
      mul_le_mul_of_nonneg_left hAS2 hcard_nonneg
    nlinarith
  have hA_card : 3 * (3 : ℤ) ^ m ≤ 16 * (A.card : ℤ) := by
    have h3m_nonneg : (0 : ℤ) ≤ 3 ^ m := by positivity
    have hcard_nonneg : (0 : ℤ) ≤ (A.card : ℤ) := by positivity
    have hmul : 9 * S1 ^ 2 * (3 : ℤ) ^ m ≤ 48 * (A.card : ℤ) * S1 ^ 2 := by
      calc
        9 * S1 ^ 2 * (3 : ℤ) ^ m ≤ (16 * (A.card : ℤ) * S2) * (3 : ℤ) ^ m :=
          mul_le_mul_of_nonneg_right hA_sq h3m_nonneg
        _ = 16 * (A.card : ℤ) * (S2 * (3 : ℤ) ^ m) := by ring
        _ ≤ 16 * (A.card : ℤ) * (3 * S1 ^ 2) :=
          mul_le_mul_of_nonneg_left hS2_bound (by positivity)
        _ = 48 * (A.card : ℤ) * S1 ^ 2 := by ring
    have hS1sq_pos : (0 : ℤ) < S1 ^ 2 := by positivity
    nlinarith
  -- Symmetry `e ↦ 2 - e` partitions `A` into equal upper and lower tails!
  let TailHi : Finset (Fin m → Fin 3) :=
    Finset.univ.filter (fun e => m + D < ∑ i, (e i).val)
  let TailLo : Finset (Fin m → Fin 3) :=
    Finset.univ.filter (fun e => (∑ i, (e i).val) + D < m)
  have hcent_eq : ∀ e : Fin m → Fin 3,
      triCenteredSum m e = ((∑ i : Fin m, (e i).val : ℕ) : ℤ) - (m : ℤ) := by
    intro e
    simp only [triCenteredSum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sum]
  have hA_eq_union : A = TailHi ∪ TailLo := by
    ext e
    simp only [A, TailHi, TailLo, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Z, hcent_eq]
    constructor
    · intro hgt
      by_cases h1 : m + D < ∑ i, (e i).val
      · exact Or.inl h1
      · right
        by_contra h2
        have hlo : -((D : ℤ)) ≤ ((∑ i : Fin m, (e i).val : ℕ) : ℤ) - (m : ℤ) := by omega
        have hhi : ((∑ i : Fin m, (e i).val : ℕ) : ℤ) - (m : ℤ) ≤ (D : ℤ) := by omega
        nlinarith
    · rintro (h1 | h2)
      · have : (D : ℤ) < ((∑ i : Fin m, (e i).val : ℕ) : ℤ) - (m : ℤ) := by omega
        nlinarith
      · have : ((∑ i : Fin m, (e i).val : ℕ) : ℤ) - (m : ℤ) < -(D : ℤ) := by omega
        nlinarith
  have hdisj : Disjoint TailHi TailLo := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [TailHi, TailLo, Finset.mem_filter] at h1 h2
    omega
  have hsym : TailLo.card = TailHi.card := by
    let flip : (Fin m → Fin 3) → (Fin m → Fin 3) :=
      fun e i => ⟨2 - (e i).val, by omega⟩
    have hflip_sum : ∀ e : Fin m → Fin 3,
        (∑ i : Fin m, (flip e i).val) + (∑ i : Fin m, (e i).val) = 2 * m := by
      intro e
      rw [← Finset.sum_add_distrib]
      have h2 : ∀ i : Fin m, (flip e i).val + (e i).val = 2 := by
        intro i; dsimp [flip]; omega
      simp [h2, mul_comm]
    refine Finset.card_bij (fun e _ => flip e) ?_ ?_ ?_
    · intro e he
      simp only [TailLo, TailHi, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      have := hflip_sum e; omega
    · intro e₁ _ e₂ _ heq
      funext i
      have hi := congrArg (fun f => (f i).val) heq
      dsimp [flip] at hi
      exact Fin.ext (by omega)
    · intro e he
      simp only [TailHi, Finset.mem_filter, Finset.mem_univ, true_and] at he
      refine ⟨flip e, ?_, ?_⟩
      · simp only [TailLo, Finset.mem_filter, Finset.mem_univ, true_and]
        have := hflip_sum e; omega
      · funext i; exact Fin.ext (by dsimp [flip]; omega)
  have hA_two : A.card = 2 * TailHi.card := by
    rw [hA_eq_union, Finset.card_union_of_disjoint hdisj, hsym, two_mul]
  have hZ : (3 * 3 ^ m : ℤ) ≤ 32 * (TailHi.card : ℤ) := by
    have : (A.card : ℤ) = 2 * (TailHi.card : ℤ) := by exact_mod_cast hA_two
    linarith
  exact_mod_cast hZ

/-- Corollary: `3 ^ m ≤ 16 * #{e ∈ {0, 1, 2}^m | ∑ e_i > m + D}` whenever `1 ≤ m` and `6 * D ^ 2 ≤ m`. -/
theorem trinomial_tail_ge_sixteenth (m D : ℕ) (hm : 1 ≤ m) (hD : 6 * D ^ 2 ≤ m) :
    3 ^ m ≤ 16 * (Finset.univ.filter (fun e : Fin m → Fin 3 => m + D < ∑ i, (e i).val)).card := by
  have h := trinomial_paley_zygmund_tail m D hm hD
  omega

/-- Exact 2nd & 4th moment Paley–Zygmund tail floor on `{±1}^n` (`∑ X^2 = n * 2^n`,
`∑ X^4 = (3 n^2 - 2 n) * 2^n`), giving a second completely independent zero-float proof of
`3 * 2^n ≤ 32 * binomTail n D` under `16 * D ^ 2 ≤ n`. -/
def hyperCenteredSum (n : ℕ) (x : Fin n → Bool) : ℤ :=
  ∑ i : Fin n, if x i then (1 : ℤ) else -1

private theorem sum_fin_succ_bool {α : Type*} [AddCommMonoid α] (n : ℕ)
    (f : (Fin (n + 1) → Bool) → α) :
    ∑ x : Fin (n + 1) → Bool, f x =
    ∑ b : Bool, ∑ x : Fin n → Bool, f (Fin.cons b x) := by
  let eEquiv : Bool × (Fin n → Bool) ≃ (Fin (n + 1) → Bool) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun g => (g 0, Fin.tail g)
      left_inv := fun ⟨b, x⟩ => by simp
      right_inv := fun g => Fin.cons_self_tail g }
  rw [← Fintype.sum_equiv eEquiv (fun p => f (eEquiv p)) f (fun _ => rfl)]
  exact Fintype.sum_prod_type (fun p : Bool × (Fin n → Bool) => f (Fin.cons p.1 p.2))

theorem hypercube_exact_moments (n : ℕ) :
    (∑ x : Fin n → Bool, hyperCenteredSum n x) = 0 ∧
    (∑ x : Fin n → Bool, (hyperCenteredSum n x) ^ 2) = (n : ℤ) * 2 ^ n ∧
    (∑ x : Fin n → Bool, (hyperCenteredSum n x) ^ 3) = 0 ∧
    (∑ x : Fin n → Bool, (hyperCenteredSum n x) ^ 4) =
      (3 * (n : ℤ) ^ 2 - 2 * (n : ℤ)) * 2 ^ n := by
  induction n with
  | zero => simp [hyperCenteredSum]
  | succ n ih =>
    rcases ih with ⟨ih1, ih2, ih3, ih4⟩
    have hcard : (∑ _x : Fin n → Bool, (1 : ℤ)) = 2 ^ n := by
      simp [Fintype.card_bool, Fintype.card_fin]
    have hstep : ∀ (b : Bool) (x : Fin n → Bool),
        hyperCenteredSum (n + 1) (Fin.cons b x) =
        (if b then (1 : ℤ) else -1) + hyperCenteredSum n x := by
      intro b x; simp [hyperCenteredSum, Fin.sum_univ_succ]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [sum_fin_succ_bool]
      have hinner : ∀ b : Bool,
          ∑ x : Fin n → Bool, hyperCenteredSum (n + 1) (Fin.cons b x) =
          (if b then (1 : ℤ) else -1) * (2 : ℤ) ^ n := by
        intro b
        simp_rw [hstep]
        rw [Finset.sum_add_distrib, ih1, add_zero, Finset.sum_const, Finset.card_univ,
          Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_comm]
        push_cast; rfl
      simp_rw [hinner]
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true]
      ring
    · rw [sum_fin_succ_bool]
      simp_rw [hstep]
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true]
      have hcomb : ∀ x : Fin n → Bool,
          ((1 : ℤ) + hyperCenteredSum n x) ^ 2 + ((-1 : ℤ) + hyperCenteredSum n x) ^ 2 =
          2 * 1 + 2 * (hyperCenteredSum n x) ^ 2 := fun x => by ring
      rw [← Finset.sum_add_distrib]
      simp_rw [hcomb, Finset.sum_add_distrib, ← Finset.mul_sum, hcard, ih2]
      push_cast; rw [pow_succ]; ring
    · rw [sum_fin_succ_bool]
      simp_rw [hstep]
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true]
      have hcomb : ∀ x : Fin n → Bool,
          ((1 : ℤ) + hyperCenteredSum n x) ^ 3 + ((-1 : ℤ) + hyperCenteredSum n x) ^ 3 =
          6 * hyperCenteredSum n x + 2 * (hyperCenteredSum n x) ^ 3 := fun x => by ring
      rw [← Finset.sum_add_distrib]
      simp_rw [hcomb, Finset.sum_add_distrib, ← Finset.mul_sum, ih1, ih3]
      ring
    · rw [sum_fin_succ_bool]
      simp_rw [hstep]
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true]
      have hcomb : ∀ x : Fin n → Bool,
          ((1 : ℤ) + hyperCenteredSum n x) ^ 4 + ((-1 : ℤ) + hyperCenteredSum n x) ^ 4 =
          2 * 1 + 12 * (hyperCenteredSum n x) ^ 2 + 2 * (hyperCenteredSum n x) ^ 4 := fun x => by ring
      rw [← Finset.sum_add_distrib]
      simp_rw [hcomb, Finset.sum_add_distrib, ← Finset.mul_sum, hcard, ih2, ih4]
      push_cast; rw [pow_succ]; ring

/-! ## Section 5: Smolensky Linear-Algebraic Degree Reductions -/

/-! ### Part 5A: Unified Two-Point Smolensky Rank Bound over ANY Field `K` -/

/-- Exact count of subsets of `Fin n` of size `≤ B` equals `∑_{j ≤ B} C(n, j)`. -/
theorem card_subsets_le_eq_sum_choose (n B : ℕ) :
    (Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ B)).card =
    ∑ j ∈ Finset.range (B + 1), Nat.choose n j := by
  have hpart : (Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ B)).card =
      ∑ j ∈ Finset.range (B + 1),
        ((Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ B)).filter
          (fun S => S.card = j)).card := by
    refine Finset.card_eq_sum_card_fiberwise ?_
    intro S hS
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hS
    simp only [Finset.mem_coe, Finset.mem_range]
    omega
  rw [hpart]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  simp only [Finset.mem_range] at hj
  have hfeq : (Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ B)).filter
      (fun S => S.card = j) =
      Finset.powersetCard j (Finset.univ : Finset (Fin n)) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ]
    constructor
    · rintro ⟨_, h⟩; exact h
    · intro h; exact ⟨by omega, h⟩
  rw [hfeq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Complement of `∑_{j ≤ n/2 + D} C(n, j)` inside `2^n` equals `binomTail n D`. -/
theorem sum_choose_le_add_binomTail (n D : ℕ) :
    (∑ j ∈ Finset.range (n / 2 + D + 1), Nat.choose n j) + binomTail n D = 2 ^ n := by
  have hsum := Nat.sum_range_choose n
  have hsplit : ∑ j ∈ Finset.range (n + 1), Nat.choose n j =
      (∑ j ∈ (Finset.range (n + 1)).filter (fun j => j ≤ n / 2 + D), Nat.choose n j) +
      (∑ j ∈ (Finset.range (n + 1)).filter (fun j => ¬ (j ≤ n / 2 + D)), Nat.choose n j) :=
    (Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) (fun j => j ≤ n / 2 + D)
      (fun j => Nat.choose n j)).symm
  have htail : (Finset.range (n + 1)).filter (fun j => ¬ (j ≤ n / 2 + D)) =
      (Finset.range (n + 1)).filter (fun j => n / 2 + D < j) := by
    ext j; simp only [Finset.mem_filter, not_le]
  have hlow : ∑ j ∈ (Finset.range (n + 1)).filter (fun j => j ≤ n / 2 + D), Nat.choose n j =
      ∑ j ∈ Finset.range (n / 2 + D + 1), Nat.choose n j := by
    by_cases hle : n / 2 + D ≤ n
    · congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
    · have hsub : (Finset.range (n + 1)).filter (fun j => j ≤ n / 2 + D) = Finset.range (n + 1) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_range, and_iff_left_iff_imp]; omega
      rw [hsub]
      refine Finset.sum_subset (by intro j hj; simp only [Finset.mem_range] at hj ⊢; omega) ?_
      intro j hj hnot
      simp only [Finset.mem_range] at hj hnot
      exact Nat.choose_eq_zero_of_lt (by omega)
  rw [← hsum, hsplit, hlow, htail, binomTail]

/-- **Unified Two-Point Smolensky Linear-Algebra Rank Bound:**
Over ANY field `K` and ANY two distinct nonzero points `u₀, u₁ ∈ K`, if `Q : MvPolynomial (Fin n) K`
has `totalDegree ≤ D` and agrees with `∏_{i=1}^n φ(x)_i` (`φ(x)_i ∈ {u₀, u₁}`) on `U ⊆ {0, 1}^n`,
then EVERY function `U → K` is a linear combination of multilinear monomials of degree `≤ n / 2 + D`,
hence `U.card ≤ ∑_{j ≤ n / 2 + D} C(n, j)`. -/
theorem smolensky_two_point_card_le {K : Type*} [Field K] {n D : ℕ}
    (u₀ u₁ : K) (hne : u₀ ≠ u₁) (hu₀ : u₀ ≠ 0) (hu₁ : u₁ ≠ 0)
    (U : Finset (Fin n → Bool)) (Q : MvPolynomial (Fin n) K)
    (hdeg : Q.totalDegree ≤ D)
    (hagree : ∀ x ∈ U, Q.eval (fun i => if x i then u₁ else u₀) =
      ∏ i : Fin n, (if x i then u₁ else u₀)) :
    U.card ≤ ∑ j ∈ Finset.range (n / 2 + D + 1), Nat.choose n j := by
  classical
  let φ : (Fin n → Bool) → (Fin n → K) := fun x i => if x i then u₁ else u₀
  let ev : MvPolynomial (Fin n) K →ₗ[K] ({x // x ∈ U} → K) :=
    { toFun := fun P x => P.eval (φ x.1)
      map_add' := fun P₁ P₂ => by funext x; simp
      map_smul' := fun c P => by funext x; simp }
  have hdiff : u₁ - u₀ ≠ 0 := sub_ne_zero.mpr hne.symm
  have hdiff' : u₀ - u₁ ≠ 0 := sub_ne_zero.mpr hne
  -- Step 1: Surjectivity of `ev` via Lagrange indicator polynomials
  have hev_surj : Function.Surjective ev := by
    intro f
    let L : (Fin n → Bool) → MvPolynomial (Fin n) K := fun a =>
      ∏ i : Fin n, if a i then
        MvPolynomial.C (u₁ - u₀)⁻¹ * (MvPolynomial.X i - MvPolynomial.C u₀)
      else
        MvPolynomial.C (u₀ - u₁)⁻¹ * (MvPolynomial.X i - MvPolynomial.C u₁)
    have hL_eval : ∀ a b : Fin n → Bool, (L a).eval (φ b) = if b = a then 1 else 0 := by
      intro a b
      simp only [L, map_prod]
      by_cases hab : b = a
      · subst hab
        simp only [↓reduceIte]
        refine Finset.prod_eq_one (fun i _ => ?_)
        cases hb : b i <;> simp [φ, hb, inv_mul_cancel₀ hdiff, inv_mul_cancel₀ hdiff']
      · simp only [hab, ↓reduceIte]
        have hex : ∃ i : Fin n, b i ≠ a i := by
          by_contra hall; push Not at hall; exact hab (funext hall)
        rcases hex with ⟨i, hi⟩
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        cases ha : a i <;> cases hb : b i <;> simp_all [φ]
    refine ⟨∑ a : {x // x ∈ U}, MvPolynomial.C (f a) * L a.1, ?_⟩
    funext x
    simp only [ev, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [map_sum, map_mul, MvPolynomial.eval_C]
    simp_rw [hL_eval]
    rw [Finset.sum_eq_single x]
    · simp
    · intro a _ hne_a
      have hne_val : (x : Fin n → Bool) ≠ (a : Fin n → Bool) := Subtype.coe_ne_coe.mpr hne_a.symm
      rw [ite_eq_right_iff.mpr (fun hc => absurd hc hne_val), mul_zero]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  -- Step 2: Two-point power linearization `y ^ k = a_k * y + b_k` on `{u₀, u₁}`
  let coeffA : ℕ → K := fun k => (u₁ ^ k - u₀ ^ k) * (u₁ - u₀)⁻¹
  let coeffB : ℕ → K := fun k => u₀ ^ k - coeffA k * u₀
  have hpow_lin : ∀ (k : ℕ) (b : Bool),
      (if b then u₁ else u₀) ^ k = coeffA k * (if b then u₁ else u₀) + coeffB k := by
    intro k b
    cases b
    · simp [coeffB]
    · simp only [↓reduceIte, coeffA, coeffB]
      have hcalc : (u₁ ^ k - u₀ ^ k) * (u₁ - u₀)⁻¹ * u₁ +
          (u₀ ^ k - (u₁ ^ k - u₀ ^ k) * (u₁ - u₀)⁻¹ * u₀) =
          u₀ ^ k + (u₁ ^ k - u₀ ^ k) * ((u₁ - u₀)⁻¹ * (u₁ - u₀)) := by ring
      rw [hcalc, inv_mul_cancel₀ hdiff, mul_one]; ring
  -- Step 3: Multilinearization of any polynomial of degree `≤ B` into span of multilinear monomials `|T| ≤ B`
  let spanMultilin : ℕ → Submodule K ({x // x ∈ U} → K) := fun B =>
    Submodule.span K (Set.range (fun S : {S : Finset (Fin n) // S.card ≤ B} =>
      ev (∏ i ∈ S.1, MvPolynomial.X i)))
  have hmultilin : ∀ (B : ℕ) (g : MvPolynomial (Fin n) K),
      g.totalDegree ≤ B → ev g ∈ spanMultilin B := by
    intro B g hg
    rw [g.as_sum, map_sum]
    refine Submodule.sum_mem _ (fun m hm => ?_)
    have hm_deg : m.sum (fun _ k => k) ≤ B := by
      refine le_trans ?_ hg
      rw [MvPolynomial.totalDegree]
      exact Finset.le_sup (f := fun s : Fin n →₀ ℕ => s.sum (fun _ e => e)) hm
    have hm_card : m.support.card ≤ B := by
      refine le_trans ?_ hm_deg
      rw [Finsupp.sum]
      calc
        m.support.card = ∑ _i ∈ m.support, 1 := by simp
        _ ≤ ∑ i ∈ m.support, m i := Finset.sum_le_sum (fun i hi => by
            have hne0 : m i ≠ 0 := Finsupp.mem_support_iff.mp hi
            omega)
    have hmon_eq : ev (MvPolynomial.monomial m (g.coeff m)) =
        ∑ T ∈ m.support.powerset,
          (g.coeff m * (∏ i ∈ T, coeffA (m i)) * (∏ i ∈ m.support \ T, coeffB (m i))) •
            ev (∏ i ∈ T, MvPolynomial.X i) := by
      funext x
      simp only [ev, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        MvPolynomial.eval_monomial, map_prod, MvPolynomial.eval_X, Finsupp.prod]
      have hprod : ∏ i ∈ m.support, (φ x.1 i) ^ (m i) =
          ∏ i ∈ m.support, (coeffA (m i) * φ x.1 i + coeffB (m i)) :=
        Finset.prod_congr rfl (fun i _ => hpow_lin (m i) (x.1 i))
      rw [hprod, Finset.prod_add, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun T _ => ?_)
      rw [Finset.prod_mul_distrib]
      ring
    rw [hmon_eq]
    refine Submodule.sum_mem _ (fun T hT => ?_)
    refine Submodule.smul_mem _ _ ?_
    have hT_card : T.card ≤ B :=
      (Finset.card_le_card (Finset.mem_powerset.mp hT)).trans hm_card
    exact Submodule.subset_span ⟨⟨T, hT_card⟩, rfl⟩
  -- Step 4: Two-point inverse linearization `y⁻¹ = α * y + β` on `{u₀, u₁}` & Monomial Flip
  let W := spanMultilin (n / 2 + D)
  let α : K := (u₁⁻¹ - u₀⁻¹) * (u₁ - u₀)⁻¹
  let β : K := u₀⁻¹ - α * u₀
  have hinv_lin : ∀ b : Bool,
      (if b then u₁ else u₀)⁻¹ = α * (if b then u₁ else u₀) + β := by
    intro b
    cases b
    · simp [β]
    · simp only [↓reduceIte, α, β]
      have hcalc : (u₁⁻¹ - u₀⁻¹) * (u₁ - u₀)⁻¹ * u₁ +
          (u₀⁻¹ - (u₁⁻¹ - u₀⁻¹) * (u₁ - u₀)⁻¹ * u₀) =
          u₀⁻¹ + (u₁⁻¹ - u₀⁻¹) * ((u₁ - u₀)⁻¹ * (u₁ - u₀)) := by ring
      rw [hcalc, inv_mul_cancel₀ hdiff, mul_one]; ring
  have hmon_in_W : ∀ S : Finset (Fin n), ev (∏ i ∈ S, MvPolynomial.X i) ∈ W := by
    intro S
    by_cases hle : S.card ≤ n / 2
    · exact Submodule.subset_span ⟨⟨S, by omega⟩, rfl⟩
    · have hcompl_card : Sᶜ.card ≤ n / 2 := by
        have hsum := Finset.card_add_card_compl S
        rw [Fintype.card_fin] at hsum
        omega
      let g : MvPolynomial (Fin n) K :=
        Q * ∏ i ∈ Sᶜ, (MvPolynomial.C α * MvPolynomial.X i + MvPolynomial.C β)
      have hev_eq : ev (∏ i ∈ S, MvPolynomial.X i) = ev g := by
        funext x
        simp only [ev, LinearMap.coe_mk, AddHom.coe_mk, g, map_mul, map_prod, map_add,
          MvPolynomial.eval_C, MvPolynomial.eval_X]
        rw [hagree x.1 x.2]
        have hprod_inv : ∏ i ∈ Sᶜ, (α * φ x.1 i + β) = ∏ i ∈ Sᶜ, (φ x.1 i)⁻¹ :=
          Finset.prod_congr rfl (fun i _ => (hinv_lin (x.1 i)).symm)
        rw [hprod_inv]
        have hsplit := Finset.prod_mul_prod_compl S (fun i => φ x.1 i)
        rw [← hsplit, mul_assoc, ← Finset.prod_mul_distrib]
        have hones : ∏ i ∈ Sᶜ, (φ x.1 i * (φ x.1 i)⁻¹) = 1 := by
          refine Finset.prod_eq_one (fun i _ => ?_)
          have hnz : φ x.1 i ≠ 0 := by cases hx : x.1 i <;> simp [φ, hx, hu₀, hu₁]
          exact mul_inv_cancel₀ hnz
        rw [hones, mul_one]
      have hg_deg : g.totalDegree ≤ n / 2 + D := by
        have hlin_deg : ∀ i : Fin n,
            (MvPolynomial.C α * MvPolynomial.X i + MvPolynomial.C β).totalDegree ≤ 1 := by
          intro i
          refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by simp))
          refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          simp [MvPolynomial.totalDegree_X]
        calc
          g.totalDegree ≤ Q.totalDegree +
              (∏ i ∈ Sᶜ, (MvPolynomial.C α * MvPolynomial.X i + MvPolynomial.C β)).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
          _ ≤ D + ∑ i ∈ Sᶜ, (MvPolynomial.C α * MvPolynomial.X i + MvPolynomial.C β).totalDegree :=
            Nat.add_le_add hdeg (MvPolynomial.totalDegree_finsetProd _ _)
          _ ≤ D + ∑ _i ∈ Sᶜ, 1 := Nat.add_le_add_left (Finset.sum_le_sum (fun i _ => hlin_deg i)) D
          _ = D + Sᶜ.card := by simp
          _ ≤ n / 2 + D := by omega
      rw [hev_eq]
      exact hmultilin (n / 2 + D) g hg_deg
  -- Step 5: `W = ⊤` and dimension count!
  have hW_top : W = ⊤ := by
    rw [eq_top_iff]
    intro f _
    rcases hev_surj f with ⟨P, rfl⟩
    have hP_in : ev P ∈ spanMultilin P.totalDegree := hmultilin P.totalDegree P le_rfl
    have hsub : spanMultilin P.totalDegree ≤ W := by
      rw [Submodule.span_le]
      rintro _ ⟨⟨S, _⟩, rfl⟩
      exact hmon_in_W S
    exact hsub hP_in
  have hrank : U.card = Module.finrank K W := by
    rw [hW_top, finrank_top, Module.finrank_pi, Fintype.card_coe]
  rw [hrank]
  have hle_card : Module.finrank K W ≤
      Fintype.card {S : Finset (Fin n) // S.card ≤ n / 2 + D} := by
    refine (finrank_span_le_card _).trans ?_
    rw [Set.toFinset_card]
    exact Fintype.card_range_le _
  refine hle_card.trans ?_
  have hcard_sub : Fintype.card {S : Finset (Fin n) // S.card ≤ n / 2 + D} =
      (Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ n / 2 + D)).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr ?_
    exact { toFun := fun ⟨S, hS⟩ => ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩⟩
            invFun := fun ⟨S, hS⟩ => ⟨S, (Finset.mem_filter.mp hS).2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
  rw [hcard_sub, card_subsets_le_eq_sum_choose]

/-- Error-set lower bound corollary of `smolensky_two_point_card_le`. -/
theorem smolensky_two_point_error_ge {K : Type*} [Field K] {n D : ℕ}
    (u₀ u₁ : K) (hne : u₀ ≠ u₁) (hu₀ : u₀ ≠ 0) (hu₁ : u₁ ≠ 0)
    (U : Finset (Fin n → Bool)) (Q : MvPolynomial (Fin n) K)
    (hdeg : Q.totalDegree ≤ D)
    (hagree : ∀ x ∈ U, Q.eval (fun i => if x i then u₁ else u₀) =
      ∏ i : Fin n, (if x i then u₁ else u₀)) :
    binomTail n D ≤ (Finset.univ \ U).card := by
  have hU := smolensky_two_point_card_le u₀ u₁ hne hu₀ hu₁ U Q hdeg hagree
  have hcompl : U.card + (Finset.univ \ U).card = 2 ^ n := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
    have hle : U.card ≤ 2 ^ n := by
      calc
        U.card ≤ Fintype.card (Fin n → Bool) := Finset.card_le_univ _
        _ = 2 ^ n := by simp
    omega
  have hsum := sum_choose_le_add_binomTail n D
  omega

/-! ### Part 5B: Exact Three-Point `GF4` Cyclic-Shift Smolensky Rank Bound (`{1, ω, ω²}^m`) -/

/-- Cyclic shift `-1 mod 3` on `Fin 3` (`0 ↦ 2, 1 ↦ 0, 2 ↦ 1`). -/
def fin3Shift1 (a : Fin 3) : Fin 3 := ⟨(a.val + 2) % 3, Nat.mod_lt _ (by omega)⟩

/-- Cyclic shift `-2 mod 3` on `Fin 3` (`0 ↦ 1, 1 ↦ 2, 2 ↦ 0`). -/
def fin3Shift2 (a : Fin 3) : Fin 3 := ⟨(a.val + 1) % 3, Nat.mod_lt _ (by omega)⟩

theorem fin3_three_shift_sum (a : Fin 3) :
    a.val + (fin3Shift1 a).val + (fin3Shift2 a).val = 3 := by
  fin_cases a <;> decide

theorem gf4_pow_shift1 {z : GF4} (hz : z ≠ 0) (a : Fin 3) :
    z ^ a.val = z * z ^ (fin3Shift1 a).val := by
  have h3 := GF4.cube_eq_one hz
  fin_cases a
  · simp [fin3Shift1]; rw [← pow_succ', h3]
  · simp [fin3Shift1]
  · simp [fin3Shift1, sq]

theorem gf4_pow_shift2 {z : GF4} (hz : z ≠ 0) (a : Fin 3) :
    z ^ a.val = z ^ 2 * z ^ (fin3Shift2 a).val := by
  have h3 := GF4.cube_eq_one hz
  fin_cases a
  · simp [fin3Shift2]; rw [← pow_succ, h3]
  · simp [fin3Shift2]
    calc
      z = z * 1 := (mul_one z).symm
      _ = z * z ^ 3 := by rw [h3]
      _ = z ^ 2 * z ^ 2 := by ring
  · simp [fin3Shift2]

/-- **One-Line Cyclic-Shift Degree Lemma:** For EVERY `e : Fin m → Fin 3`, the three cyclic shifts
have degree sum `3 * m`, hence at least one has total degree `≤ m`! -/
theorem three_shift_min_le (m : ℕ) (e : Fin m → Fin 3) :
    (∑ i : Fin m, (e i).val) ≤ m ∨
    (∑ i : Fin m, (fin3Shift1 (e i)).val) ≤ m ∨
    (∑ i : Fin m, (fin3Shift2 (e i)).val) ≤ m := by
  have hsum : (∑ i : Fin m, (e i).val) +
      (∑ i : Fin m, (fin3Shift1 (e i)).val) +
      (∑ i : Fin m, (fin3Shift2 (e i)).val) = 3 * m := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hpt : ∀ i : Fin m, (e i).val + (fin3Shift1 (e i)).val + (fin3Shift2 (e i)).val = 3 :=
      fun i => fin3_three_shift_sum (e i)
    simp [hpt, mul_comm]
  omega

/-- **Exact Three-Point `GF4` Smolensky Rank Bound on `{1, ω, ω²}^m`:**
If `P₁, P₂ : MvPolynomial (Fin m) GF4` of degree `≤ D` match `∏ z_i` and `(∏ z_i)^2` on
`U ⊆ {1, ω, ω²}^m`, then EVERY function `U → GF4` is spanned by degree-`≤ m + D` monomials
`∏ z_i^{e_i}` (`e_i ∈ {0, 1, 2}`), hence `U.card ≤ #{e ∈ {0, 1, 2}^m | ∑ e_i ≤ m + D}`. -/
theorem smolensky_gf4_three_point_card_le {m D : ℕ}
    (U : Finset (Fin m → Fin 3)) (P₁ P₂ : MvPolynomial (Fin m) GF4)
    (hdeg₁ : P₁.totalDegree ≤ D) (hdeg₂ : P₂.totalDegree ≤ D)
    (hagree₁ : ∀ a ∈ U, P₁.eval (GF4.root3 ∘ a) = ∏ i : Fin m, GF4.root3 (a i))
    (hagree₂ : ∀ a ∈ U, P₂.eval (GF4.root3 ∘ a) = (∏ i : Fin m, GF4.root3 (a i)) ^ 2) :
    U.card ≤ (Finset.univ.filter (fun e : Fin m → Fin 3 => ∑ i, (e i).val ≤ m + D)).card := by
  classical
  let ev : MvPolynomial (Fin m) GF4 →ₗ[GF4] ({a // a ∈ U} → GF4) :=
    { toFun := fun P a => P.eval (GF4.root3 ∘ a.1)
      map_add' := fun P₁ P₂ => by funext a; simp
      map_smul' := fun c P => by funext a; simp }
  -- Step 1: Surjectivity via the 1-line `GF4` indicator `1 + (c⁻¹ z) + (c⁻¹ z)²`
  have hev_surj : Function.Surjective ev := by
    intro f
    let L : (Fin m → Fin 3) → MvPolynomial (Fin m) GF4 := fun a =>
      ∏ i : Fin m, (1 + MvPolynomial.C (GF4.root3 (a i))⁻¹ * MvPolynomial.X i +
        (MvPolynomial.C (GF4.root3 (a i))⁻¹ * MvPolynomial.X i) ^ 2)
    have hL_eval : ∀ a b : Fin m → Fin 3, (L a).eval (GF4.root3 ∘ b) = if b = a then 1 else 0 := by
      intro a b
      simp only [L, map_prod, map_add, map_one, map_mul, map_pow, MvPolynomial.eval_C,
        MvPolynomial.eval_X, Function.comp_apply]
      have hfac : ∀ i : Fin m,
          1 + (GF4.root3 (a i))⁻¹ * GF4.root3 (b i) +
            ((GF4.root3 (a i))⁻¹ * GF4.root3 (b i)) ^ 2 =
          if b i = a i then 1 else 0 := by
        intro i
        have hu : (GF4.root3 (a i))⁻¹ * GF4.root3 (b i) ≠ 0 :=
          mul_ne_zero (inv_ne_zero (GF4.root3_ne_zero _)) (GF4.root3_ne_zero _)
        rw [GF4.indicator_eq hu]
        have hiff : (GF4.root3 (a i))⁻¹ * GF4.root3 (b i) = 1 ↔ b i = a i := by
          constructor
          · intro h
            have : GF4.root3 (b i) = GF4.root3 (a i) := by
              calc
                GF4.root3 (b i) = GF4.root3 (a i) * ((GF4.root3 (a i))⁻¹ * GF4.root3 (b i)) := by
                  rw [← mul_assoc, mul_inv_cancel₀ (GF4.root3_ne_zero _), one_mul]
                _ = GF4.root3 (a i) := by rw [h, mul_one]
            exact GF4.root3_injective this
          · intro h; rw [h, inv_mul_cancel₀ (GF4.root3_ne_zero _)]
        by_cases h : b i = a i
        · rw [ite_eq_left_iff.mpr (fun hc => absurd (hiff.mpr h) hc),
            ite_eq_left_iff.mpr (fun hc => absurd h hc)]
        · have hne : (GF4.root3 (a i))⁻¹ * GF4.root3 (b i) ≠ 1 := fun h1 => h (hiff.mp h1)
          rw [ite_eq_right_iff.mpr (fun hc => absurd hc hne),
            ite_eq_right_iff.mpr (fun hc => absurd hc h)]
      simp_rw [hfac]
      by_cases hab : b = a
      · subst hab; simp
      · simp only [hab, ↓reduceIte]
        have hex : ∃ i, b i ≠ a i := by
          by_contra hall; push Not at hall; exact hab (funext hall)
        rcases hex with ⟨i, hi⟩
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    refine ⟨∑ a : {a // a ∈ U}, MvPolynomial.C (f a) * L a.1, ?_⟩
    funext x
    simp only [ev, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [map_sum, map_mul, MvPolynomial.eval_C]
    simp_rw [hL_eval]
    rw [Finset.sum_eq_single x]
    · simp
    · intro a _ hne
      have hne_val : (x : Fin m → Fin 3) ≠ (a : Fin m → Fin 3) := Subtype.coe_ne_coe.mpr hne.symm
      rw [ite_eq_right_iff.mpr (fun hc => absurd hc hne_val), mul_zero]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  -- Step 2: Mod `z_i^3 = 1` exponent reduction (preserves/decreases total degree!)
  let spanRed : ℕ → Submodule GF4 ({a // a ∈ U} → GF4) := fun B =>
    Submodule.span GF4 (Set.range (fun e : {e : Fin m → Fin 3 // ∑ i, (e i).val ≤ B} =>
      ev (∏ i : Fin m, MvPolynomial.X i ^ (e.1 i).val)))
  have hreduce : ∀ (B : ℕ) (g : MvPolynomial (Fin m) GF4),
      g.totalDegree ≤ B → ev g ∈ spanRed B := by
    intro B g hg
    rw [g.as_sum, map_sum]
    refine Submodule.sum_mem _ (fun s hs => ?_)
    let e : Fin m → Fin 3 := fun i => ⟨s i % 3, Nat.mod_lt _ (by omega)⟩
    have he_deg : ∑ i : Fin m, (e i).val ≤ B := by
      have h1 : ∑ i : Fin m, (e i).val ≤ ∑ i : Fin m, s i :=
        Finset.sum_le_sum (fun i _ => Nat.mod_le (s i) 3)
      have h2 : ∑ i : Fin m, s i = s.sum (fun _ k => k) := by
        rw [Finsupp.sum]
        exact (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by
          simpa [Finsupp.mem_support_iff] using hi)).symm
      have h3 : s.sum (fun _ k => k) ≤ g.totalDegree := by
        rw [MvPolynomial.totalDegree]
        exact Finset.le_sup (f := fun t : Fin m →₀ ℕ => t.sum (fun _ k => k)) hs
      omega
    have hmon_eq : ev (MvPolynomial.monomial s (g.coeff s)) =
        (g.coeff s) • ev (∏ i : Fin m, MvPolynomial.X i ^ (e i).val) := by
      funext a
      simp only [ev, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
        MvPolynomial.eval_monomial, map_prod, map_pow, MvPolynomial.eval_X, Function.comp_apply,
        Finsupp.prod]
      congr 1
      have hfull : ∏ i ∈ s.support, GF4.root3 (a.1 i) ^ s i =
          ∏ i : Fin m, GF4.root3 (a.1 i) ^ s i := by
        refine Finset.prod_subset (Finset.subset_univ _) (fun i _ hi => ?_)
        have h0 : s i = 0 := by simpa [Finsupp.mem_support_iff] using hi
        simp [h0]
      rw [hfull]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      have h3 := GF4.root3_cube (a.1 i)
      have hdiv := Nat.div_add_mod (s i) 3
      conv_lhs => rw [← hdiv, pow_add, pow_mul, h3, one_pow, one_mul]
    rw [hmon_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨e, he_deg⟩, rfl⟩)
  -- Step 3: 3-way cyclic shift maps EVERY `e : Fin m → Fin 3` into `W = spanRed (m + D)`!
  let W := spanRed (m + D)
  have he_in_W : ∀ e : Fin m → Fin 3, ev (∏ i : Fin m, MvPolynomial.X i ^ (e i).val) ∈ W := by
    intro e
    rcases three_shift_min_le m e with h0 | h1 | h2
    · exact Submodule.subset_span ⟨⟨e, by omega⟩, rfl⟩
    · let g := P₁ * ∏ i : Fin m, MvPolynomial.X i ^ (fin3Shift1 (e i)).val
      have hev_eq : ev (∏ i : Fin m, MvPolynomial.X i ^ (e i).val) = ev g := by
        funext a
        simp only [ev, LinearMap.coe_mk, AddHom.coe_mk, g, map_mul, map_prod, map_pow,
          MvPolynomial.eval_X, Function.comp_apply]
        rw [hagree₁ a.1 a.2, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl (fun i _ => gf4_pow_shift1 (GF4.root3_ne_zero _) (e i))
      have hg_deg : g.totalDegree ≤ m + D := by
        calc
          g.totalDegree ≤ P₁.totalDegree +
              (∏ i : Fin m, MvPolynomial.X i ^ (fin3Shift1 (e i)).val).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
          _ ≤ D + ∑ i : Fin m, (MvPolynomial.X i ^ (fin3Shift1 (e i)).val).totalDegree :=
            Nat.add_le_add hdeg₁ (MvPolynomial.totalDegree_finsetProd _ _)
          _ ≤ D + ∑ i : Fin m, (fin3Shift1 (e i)).val := by
            refine Nat.add_le_add_left (Finset.sum_le_sum (fun i _ => ?_)) D
            calc
              (MvPolynomial.X i ^ (fin3Shift1 (e i)).val).totalDegree
                ≤ (fin3Shift1 (e i)).val * (MvPolynomial.X i : MvPolynomial (Fin m) GF4).totalDegree :=
                  MvPolynomial.totalDegree_pow _ _
              _ = (fin3Shift1 (e i)).val := by simp [MvPolynomial.totalDegree_X]
          _ ≤ m + D := by omega
      rw [hev_eq]
      exact hreduce (m + D) g hg_deg
    · let g := P₂ * ∏ i : Fin m, MvPolynomial.X i ^ (fin3Shift2 (e i)).val
      have hev_eq : ev (∏ i : Fin m, MvPolynomial.X i ^ (e i).val) = ev g := by
        funext a
        simp only [ev, LinearMap.coe_mk, AddHom.coe_mk, g, map_mul, map_prod, map_pow,
          MvPolynomial.eval_X, Function.comp_apply]
        rw [hagree₂ a.1 a.2, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl (fun i _ => gf4_pow_shift2 (GF4.root3_ne_zero _) (e i))
      have hg_deg : g.totalDegree ≤ m + D := by
        calc
          g.totalDegree ≤ P₂.totalDegree +
              (∏ i : Fin m, MvPolynomial.X i ^ (fin3Shift2 (e i)).val).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
          _ ≤ D + ∑ i : Fin m, (MvPolynomial.X i ^ (fin3Shift2 (e i)).val).totalDegree :=
            Nat.add_le_add hdeg₂ (MvPolynomial.totalDegree_finsetProd _ _)
          _ ≤ D + ∑ i : Fin m, (fin3Shift2 (e i)).val := by
            refine Nat.add_le_add_left (Finset.sum_le_sum (fun i _ => ?_)) D
            calc
              (MvPolynomial.X i ^ (fin3Shift2 (e i)).val).totalDegree
                ≤ (fin3Shift2 (e i)).val * (MvPolynomial.X i : MvPolynomial (Fin m) GF4).totalDegree :=
                  MvPolynomial.totalDegree_pow _ _
              _ = (fin3Shift2 (e i)).val := by simp [MvPolynomial.totalDegree_X]
          _ ≤ m + D := by omega
      rw [hev_eq]
      exact hreduce (m + D) g hg_deg
  -- Step 4: `W = ⊤` and dimension count!
  have hW_top : W = ⊤ := by
    rw [eq_top_iff]
    intro f _
    rcases hev_surj f with ⟨P, rfl⟩
    have hP_in : ev P ∈ spanRed P.totalDegree := hreduce P.totalDegree P le_rfl
    have hsub : spanRed P.totalDegree ≤ W := by
      rw [Submodule.span_le]
      rintro _ ⟨⟨e, _⟩, rfl⟩
      exact he_in_W e
    exact hsub hP_in
  have hrank : U.card = Module.finrank GF4 W := by
    rw [hW_top, finrank_top, Module.finrank_pi, Fintype.card_coe]
  rw [hrank]
  have hle_card : Module.finrank GF4 W ≤
      Fintype.card {e : Fin m → Fin 3 // ∑ i, (e i).val ≤ m + D} := by
    refine (finrank_span_le_card _).trans ?_
    rw [Set.toFinset_card]
    exact Fintype.card_range_le _
  refine hle_card.trans ?_
  have hcard_sub : Fintype.card {e : Fin m → Fin 3 // ∑ i, (e i).val ≤ m + D} =
      (Finset.univ.filter (fun e : Fin m → Fin 3 => ∑ i, (e i).val ≤ m + D)).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr ?_
    exact { toFun := fun ⟨e, he⟩ => ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩⟩
            invFun := fun ⟨e, he⟩ => ⟨e, (Finset.mem_filter.mp he).2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
  rw [hcard_sub]

/-- Error-set lower bound corollary of `smolensky_gf4_three_point_card_le`. -/
theorem smolensky_gf4_three_point_error_ge {m D : ℕ}
    (U : Finset (Fin m → Fin 3)) (P₁ P₂ : MvPolynomial (Fin m) GF4)
    (hdeg₁ : P₁.totalDegree ≤ D) (hdeg₂ : P₂.totalDegree ≤ D)
    (hagree₁ : ∀ a ∈ U, P₁.eval (GF4.root3 ∘ a) = ∏ i : Fin m, GF4.root3 (a i))
    (hagree₂ : ∀ a ∈ U, P₂.eval (GF4.root3 ∘ a) = (∏ i : Fin m, GF4.root3 (a i)) ^ 2) :
    (Finset.univ.filter (fun e : Fin m → Fin 3 => m + D < ∑ i, (e i).val)).card ≤
    (Finset.univ \ U).card := by
  have hU := smolensky_gf4_three_point_card_le U P₁ P₂ hdeg₁ hdeg₂ hagree₁ hagree₂
  have hcompl : U.card + (Finset.univ \ U).card = 3 ^ m := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
    have hle : U.card ≤ 3 ^ m := by
      calc
        U.card ≤ Fintype.card (Fin m → Fin 3) := Finset.card_le_univ _
        _ = 3 ^ m := by simp
    omega
  have hpart : (Finset.univ.filter (fun e : Fin m → Fin 3 => ∑ i, (e i).val ≤ m + D)).card +
      (Finset.univ.filter (fun e : Fin m → Fin 3 => m + D < ∑ i, (e i).val)).card = 3 ^ m := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m → Fin 3)))
      (p := fun e : Fin m → Fin 3 => ∑ i, (e i).val ≤ m + D)
    simp only [not_le, Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at h
    exact h
  omega

/-! ## Section 6: Flagship Theorems A & B (`Parity_n ∉ AC⁰[p]`, `MOD_3 ∉ AC⁰[2]`, `MAJ_n ∉ AC⁰[2]`) -/

/-! ### Pure-`ℕ` Exponential-vs-Polynomial Dominance Helper (Zero Floats, Zero Real Logs!) -/

/-- Pure integer proof that `2 ^ t` eventually dominates ANY polynomial `A * t ^ E`. -/
theorem exists_two_pow_gt_mul_pow (A E : ℕ) :
    ∃ t₀ : ℕ, 1 ≤ t₀ ∧ ∀ t ≥ t₀, A * t ^ E < 2 ^ t := by
  induction E generalizing A with
  | zero =>
    refine ⟨A + 1, by omega, fun t ht => ?_⟩
    simp only [pow_zero, mul_one]
    exact lt_of_lt_of_le (by omega) (Nat.lt_two_pow_self (n := t)).le
  | succ E ih =>
    rcases ih (A * 3 ^ (E + 1)) with ⟨q₀, hq₀_pos, hq₀⟩
    refine ⟨2 * max q₀ 1, by omega, fun t ht => ?_⟩
    let q := t / 2
    have hq_ge : q₀ ≤ q := by omega
    have hq_pos : 1 ≤ q := by omega
    have ht_le : t ≤ 3 * q := by omega
    have hpow_le : t ^ (E + 1) ≤ (3 * q) ^ (E + 1) := Nat.pow_le_pow_left ht_le (E + 1)
    have h1 : A * 3 ^ (E + 1) * q ^ E < 2 ^ q := hq₀ q hq_ge
    have h2 : q < 2 ^ q := Nat.lt_two_pow_self
    have hmul : (A * 3 ^ (E + 1) * q ^ E) * q < 2 ^ q * 2 ^ q :=
      Nat.mul_lt_mul_of_lt_of_lt h1 h2
    calc
      A * t ^ (E + 1) ≤ A * (3 * q) ^ (E + 1) := Nat.mul_le_mul_left A hpow_le
      _ = (A * 3 ^ (E + 1) * q ^ E) * q := by rw [mul_pow, pow_succ]; ring
      _ < 2 ^ q * 2 ^ q := hmul
      _ = 2 ^ (2 * q) := by rw [← pow_add, two_mul]
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- Given any monotone unbounded polynomial ceiling `B(t) = c * (t + 1) ^ e` (`c ≥ 1, e ≥ 1`),
for all sufficiently large `n`, there exists `ℓ ≥ 1` with `B(ℓ - 1) ≤ n` and `M * n ^ k < p ^ ℓ`. -/
private theorem exists_large_param_for_poly_bound (p c e M k : ℕ)
    (hp : 2 ≤ p) (hc : 1 ≤ c) (he : 1 ≤ e) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n ≥ N₀, ∃ ℓ : ℕ, 1 ≤ ℓ ∧ c * ℓ ^ e ≤ n ∧ M * n ^ k < p ^ ℓ := by
  have hA : ∃ t₀ : ℕ, 1 ≤ t₀ ∧ ∀ t ≥ t₀, (M * (2 ^ e * c) ^ k) * t ^ (e * k) < 2 ^ t :=
    exists_two_pow_gt_mul_pow (M * (2 ^ e * c) ^ k) (e * k)
  rcases hA with ⟨t₀, ht₀_pos, ht₀⟩
  refine ⟨max 1 (c * t₀ ^ e), le_max_left _ _, fun n hn => ?_⟩
  have hn_ge : c * t₀ ^ e ≤ n := le_trans (le_max_right _ _) hn
  -- Choose the largest `ℓ` in `{1, ..., n}` with `c * ℓ ^ e ≤ n`
  have hS_ne : ((Finset.range (n + 1)).filter (fun ℓ => c * ℓ ^ e ≤ n)).Nonempty := by
    refine ⟨t₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hn_ge⟩⟩
    have ht_le_pow : t₀ ≤ t₀ ^ e := Nat.le_self_pow (by omega) t₀
    have : t₀ ≤ c * t₀ ^ e := le_trans ht_le_pow (Nat.le_mul_of_pos_left _ hc)
    omega
  let S := (Finset.range (n + 1)).filter (fun ℓ => c * ℓ ^ e ≤ n)
  let ℓ := S.max' hS_ne
  have hℓ_mem : ℓ ∈ S := Finset.max'_mem S hS_ne
  have hℓ_le_n : c * ℓ ^ e ≤ n := (Finset.mem_filter.mp hℓ_mem).2
  have hℓ_ge_t₀ : t₀ ≤ ℓ := by
    refine Finset.le_max' S t₀ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hn_ge⟩)
    have ht_le_pow : t₀ ≤ t₀ ^ e := Nat.le_self_pow (by omega) t₀
    have : t₀ ≤ c * t₀ ^ e := le_trans ht_le_pow (Nat.le_mul_of_pos_left _ hc)
    omega
  have hℓ_pos : 1 ≤ ℓ := le_trans ht₀_pos hℓ_ge_t₀
  have hn_lt_succ : n < c * (ℓ + 1) ^ e := by
    by_contra hle
    push Not at hle
    have hmem : ℓ + 1 ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hle⟩
      have h1 : ℓ + 1 ≤ (ℓ + 1) ^ e := Nat.le_self_pow (by omega) (ℓ + 1)
      have h2 : ℓ + 1 ≤ c * (ℓ + 1) ^ e := le_trans h1 (Nat.le_mul_of_pos_left _ hc)
      omega
    have := Finset.le_max' S (ℓ + 1) hmem
    omega
  have hsucc_le : ℓ + 1 ≤ 2 * ℓ := by omega
  have hn_le_2 : n ≤ (2 ^ e * c) * ℓ ^ e := by
    calc
      n ≤ c * (ℓ + 1) ^ e := le_of_lt hn_lt_succ
      _ ≤ c * (2 * ℓ) ^ e := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hsucc_le e)
      _ = (2 ^ e * c) * ℓ ^ e := by rw [mul_pow]; ring
  have hdom : M * n ^ k < p ^ ℓ := by
    calc
      M * n ^ k ≤ M * ((2 ^ e * c) * ℓ ^ e) ^ k :=
        Nat.mul_le_mul_left M (Nat.pow_le_pow_left hn_le_2 k)
      _ = (M * (2 ^ e * c) ^ k) * ℓ ^ (e * k) := by rw [mul_pow, ← pow_mul]; ring
      _ < 2 ^ ℓ := ht₀ ℓ hℓ_ge_t₀
      _ ≤ p ^ ℓ := Nat.pow_le_pow_left hp ℓ
  exact ⟨ℓ, hℓ_pos, hℓ_le_n, hdom⟩

/-! ### Flagship Theorem A: `Parity_n ∉ AC⁰[p]` for EVERY Odd Prime `p` -/

/-- Exact sign-product identity for `parityFn n` over `ZMod p` (odd prime `p`):
`∏ i, (if x i then -1 else 1) = 1 - 2 * boolToZMod p (parityFn n x)`. -/
theorem zmod_sign_prod_eq_parity (p : ℕ) [Fact p.Prime] {n : ℕ} (x : Fin n → Bool) :
    (∏ i : Fin n, if x i then (-1 : ZMod p) else 1) =
    1 - 2 * boolToZMod p (parityFn n x) := by
  have hprod : (∏ i : Fin n, if x i then (-1 : ZMod p) else 1) =
      (-1 : ZMod p) ^ (hammingWeight x) := by
    rw [hammingWeight, ← Finset.prod_filter (p := fun i : Fin n => x i = true)
      (f := fun _ => (-1 : ZMod p))]
    simp only [Finset.prod_const]
  rw [hprod, parityFn, modqFn]
  have hmod := Nat.div_add_mod (hammingWeight x) 2
  conv_lhs => rw [← hmod, pow_add, pow_mul]
  have hsq : ((-1 : ZMod p) ^ 2) = 1 := by ring
  rw [hsq, one_pow, one_mul]
  have hlt : hammingWeight x % 2 < 2 := Nat.mod_lt _ (by omega)
  interval_cases h : hammingWeight x % 2
  · simp
  · simp; ring

/-- Core bridge: ANY degree-`≤ D` `ZMod p` polynomial approximating `parityFn n` on `U`
has disagreement set of size `≥ binomTail n D` (for every odd prime `p`). -/
theorem parity_poly_error_ge_binomTail (p : ℕ) [Fact p.Prime] (hp_odd : p ≠ 2) {n D : ℕ}
    (P : MvPolynomial (Fin n) (ZMod p)) (hdeg : P.totalDegree ≤ D) :
    binomTail n D ≤
    (Finset.univ.filter (fun x : Fin n → Bool =>
      P.eval (boolToZMod p ∘ x) ≠ boolToZMod p (parityFn n x))).card := by
  have hp : p.Prime := Fact.out
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    have hge := hp.two_le
    omega
  have h1ne : (1 : ZMod p) ≠ -1 := by
    intro h
    apply h2ne
    calc
      (2 : ZMod p) = 1 + 1 := by norm_num
      _ = 1 + (-1) := by nth_rw 2 [h]
      _ = 0 := by ring
  have hinv2 : (2 : ZMod p)⁻¹ * 2 = 1 := inv_mul_cancel₀ h2ne
  -- Coordinate change `x_i = 2⁻¹ * (1 - y_i)` (`y_i ∈ {1, -1}`), `Q(y) = 1 - 2 * P(2⁻¹ * (1 - y))`
  let subLin : Fin n → MvPolynomial (Fin n) (ZMod p) :=
    fun i => MvPolynomial.C (2 : ZMod p)⁻¹ * (1 - MvPolynomial.X i)
  let Q : MvPolynomial (Fin n) (ZMod p) := 1 - MvPolynomial.C 2 * MvPolynomial.bind₁ subLin P
  have hsub_deg : ∀ i : Fin n, (subLin i).totalDegree ≤ 1 := by
    intro i
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    simp only [MvPolynomial.totalDegree_C, zero_add]
    exact (totalDegree_one_sub_le _).trans (le_of_eq (MvPolynomial.totalDegree_X i))
  have hQ_deg : Q.totalDegree ≤ D := by
    refine (totalDegree_one_sub_le _).trans ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    simp only [MvPolynomial.totalDegree_C, zero_add]
    calc
      (MvPolynomial.bind₁ subLin P).totalDegree ≤ 1 * P.totalDegree :=
        totalDegree_bind₁_le subLin 1 hsub_deg P
      _ = P.totalDegree := one_mul _
      _ ≤ D := hdeg
  let U : Finset (Fin n → Bool) :=
    Finset.univ.filter (fun x => P.eval (boolToZMod p ∘ x) = boolToZMod p (parityFn n x))
  have hagree : ∀ x ∈ U, Q.eval (fun i => if x i then (-1 : ZMod p) else 1) =
      ∏ i : Fin n, (if x i then (-1 : ZMod p) else 1) := by
    intro x hx
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hcomp : (fun i => (subLin i).eval (fun j => if x j then (-1 : ZMod p) else 1)) =
        boolToZMod p ∘ x := by
      funext i
      cases hxi : x i
      · simp [subLin, hxi]
      · simp only [subLin, hxi, ↓reduceIte, map_mul, map_sub, map_one, MvPolynomial.eval_C,
          MvPolynomial.eval_X, Function.comp_apply, boolToZMod_true]
        have : (1 : ZMod p) - (-1) = 2 := by ring
        rw [this, hinv2]
    simp only [Q, map_sub, map_one, map_mul, MvPolynomial.eval_C]
    rw [eval_bind₁, hcomp, hx, zmod_sign_prod_eq_parity]
  have herr := smolensky_two_point_error_ge (1 : ZMod p) (-1 : ZMod p) h1ne one_ne_zero
    (neg_ne_zero.mpr one_ne_zero) U Q hQ_deg hagree
  have hdiff : Finset.univ \ U =
      Finset.univ.filter (fun x : Fin n → Bool =>
        P.eval (boolToZMod p ∘ x) ≠ boolToZMod p (parityFn n x)) := by
    ext x; simp [U]
  rwa [hdiff] at herr

/-- **FLAGSHIP THEOREM A (Sharp Form — Razborov–Smolensky 1987 for `Parity_n`):**
For EVERY odd prime `p`, every `ℓ ≥ 1`, and every `C : AC0pCircuit p n` computing `parityFn n`:
whenever `16 * (2 * ((p - 1) * ℓ) ^ C.depth + 1) ^ 2 ≤ 9 * (n + 1)`, **`p ^ ℓ ≤ 8 * C.size`**. -/
theorem ac0p_parity_exponential_lower_bound_sharp (p ℓ : ℕ) [Fact p.Prime] (hp_odd : p ≠ 2)
    (hℓ : 1 ≤ ℓ) {n : ℕ} (C : AC0pCircuit p n)
    (hcomp : ∀ x : Fin n → Bool, C.eval x = parityFn n x)
    (hcond : 16 * (2 * ((p - 1) * ℓ) ^ C.depth + 1) ^ 2 ≤ 9 * (n + 1)) :
    p ^ ℓ ≤ 8 * C.size := by
  rcases exists_low_degree_poly_approx p ℓ hℓ C with ⟨P, hdeg, herr⟩
  have heq_filter : Finset.univ.filter (fun x : Fin n → Bool =>
      P.eval (boolToZMod p ∘ x) ≠ boolToZMod p (C.eval x)) =
      Finset.univ.filter (fun x : Fin n → Bool =>
      P.eval (boolToZMod p ∘ x) ≠ boolToZMod p (parityFn n x)) := by
    ext x; simp [hcomp x]
  rw [heq_filter] at herr
  have hE_ge := parity_poly_error_ge_binomTail p hp_odd P hdeg
  have htail := binom_tail_ge_eighth_sharp n (((p - 1) * ℓ) ^ C.depth) hcond
  have hmul : 2 ^ n * p ^ ℓ ≤ (8 * C.size) * 2 ^ n := by
    calc
      2 ^ n * p ^ ℓ ≤ (8 * binomTail n (((p - 1) * ℓ) ^ C.depth)) * p ^ ℓ :=
        Nat.mul_le_mul_right _ htail
      _ = 8 * (binomTail n (((p - 1) * ℓ) ^ C.depth) * p ^ ℓ) := by ring
      _ ≤ 8 * ((Finset.univ.filter (fun x : Fin n → Bool =>
            P.eval (boolToZMod p ∘ x) ≠ boolToZMod p (parityFn n x))).card * p ^ ℓ) :=
        Nat.mul_le_mul_left 8 (Nat.mul_le_mul_right _ hE_ge)
      _ ≤ 8 * (C.size * 2 ^ n) := Nat.mul_le_mul_left 8 herr
      _ = (8 * C.size) * 2 ^ n := by ring
  have h2pos : 0 < 2 ^ n := by positivity
  rw [mul_comm (2 ^ n)] at hmul
  exact Nat.le_of_mul_le_mul_right hmul h2pos

/-- **FLAGSHIP THEOREM A (Clean Form):**
For EVERY odd prime `p`, `1 ≤ n`, `1 ≤ ℓ`, and `C : AC0pCircuit p n` computing `parityFn n`:
whenever `16 * (((p - 1) * ℓ) ^ C.depth) ^ 2 ≤ n`, **`p ^ ℓ ≤ 8 * C.size`**
(giving exponential size `C.size ≥ p ^ Ω(n ^ (1 / (2 * d)))`). -/
theorem ac0p_parity_exponential_lower_bound (p ℓ : ℕ) [Fact p.Prime] (hp_odd : p ≠ 2)
    (hℓ : 1 ≤ ℓ) {n : ℕ} (hn : 1 ≤ n) (C : AC0pCircuit p n)
    (hcomp : ∀ x : Fin n → Bool, C.eval x = parityFn n x)
    (hcond : 16 * (((p - 1) * ℓ) ^ C.depth) ^ 2 ≤ n) :
    p ^ ℓ ≤ 8 * C.size := by
  refine ac0p_parity_exponential_lower_bound_sharp p ℓ hp_odd hℓ C hcomp ?_
  let D := ((p - 1) * ℓ) ^ C.depth
  change 16 * (2 * D + 1) ^ 2 ≤ 9 * (n + 1)
  change 16 * D ^ 2 ≤ n at hcond
  rcases D with _ | D'
  · omega
  · have h3 : 2 * (D' + 1) + 1 ≤ 3 * (D' + 1) := by omega
    have hsq : (2 * (D' + 1) + 1) ^ 2 ≤ (3 * (D' + 1)) ^ 2 := Nat.pow_le_pow_left h3 2
    nlinarith

/-- **FLAGSHIP THEOREM A (Arbitrary-Fan-Out DAG Version):**
Exact same exponential floor `p ^ ℓ ≤ 8 * C.size` for genuine arbitrary-fan-out `AC0pDAG p n`. -/
theorem ac0pDAG_parity_exponential_lower_bound (p ℓ : ℕ) [Fact p.Prime] (hp_odd : p ≠ 2)
    (hℓ : 1 ≤ ℓ) {n : ℕ} (hn : 1 ≤ n) (C : AC0pDAG p n)
    (hcomp : ∀ x : Fin n → Bool, C.eval x = parityFn n x)
    (hcond : 16 * (((p - 1) * ℓ) ^ C.depth) ^ 2 ≤ n) :
    p ^ ℓ ≤ 8 * C.size := by
  rcases C.exists_low_degree_poly_approx_on_subset p ℓ hℓ Finset.univ with ⟨P, hdeg, herr⟩
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at herr
  have heq_filter : Finset.univ.filter (fun x : Fin n → Bool =>
      P.eval (boolToZMod p ∘ x) ≠ boolToZMod p (C.eval x)) =
      Finset.univ.filter (fun x : Fin n → Bool =>
      P.eval (boolToZMod p ∘ x) ≠ boolToZMod p (parityFn n x)) := by
    ext x; simp [hcomp x]
  rw [heq_filter] at herr
  have hE_ge := parity_poly_error_ge_binomTail p hp_odd P hdeg
  have htail := binom_tail_ge_eighth n (((p - 1) * ℓ) ^ C.depth) hn hcond
  have hmul : p ^ ℓ * 2 ^ n ≤ (8 * C.size) * 2 ^ n := by
    calc
      p ^ ℓ * 2 ^ n = 2 ^ n * p ^ ℓ := mul_comm _ _
      _ ≤ (8 * binomTail n (((p - 1) * ℓ) ^ C.depth)) * p ^ ℓ := Nat.mul_le_mul_right _ htail
      _ = 8 * (binomTail n (((p - 1) * ℓ) ^ C.depth) * p ^ ℓ) := by ring
      _ ≤ 8 * ((Finset.univ.filter (fun x : Fin n → Bool =>
            P.eval (boolToZMod p ∘ x) ≠ boolToZMod p (parityFn n x))).card * p ^ ℓ) :=
        Nat.mul_le_mul_left 8 (Nat.mul_le_mul_right _ hE_ge)
      _ ≤ 8 * (C.size * 2 ^ n) := Nat.mul_le_mul_left 8 herr
      _ = (8 * C.size) * 2 ^ n := by ring
  exact Nat.le_of_mul_le_mul_right hmul (by positivity)

/-- **`Parity_n ∉ AC⁰[p]` (Complexity-Class Separation for EVERY Odd Prime `p`):**
For EVERY odd prime `p`, constant depth `d`, and polynomial degree `k`, there exists `N₀` such that
for ALL `n ≥ N₀`, every depth-`≤ d` `AC0pCircuit p n` computing `Parity_n` has size `> n ^ k`. -/
theorem parity_not_in_ac0p (p : ℕ) [Fact p.Prime] (hp_odd : p ≠ 2) (d k : ℕ) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ C : AC0pCircuit p n, C.depth ≤ d →
      (∀ x : Fin n → Bool, C.eval x = parityFn n x) → n ^ k < C.size := by
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  have hp1_pos : 1 ≤ p - 1 := by omega
  rcases d with _ | d'
  · -- Depth 0: degree `≤ 1`, so `16 * 1 ≤ n` works for EVERY `ℓ`!
    refine ⟨16, fun n hn C hdepth hcomp => ?_⟩
    have hd0 : C.depth = 0 := Nat.eq_zero_of_le_zero hdepth
    let ℓ := 8 * n ^ k + 1
    have hbound := ac0p_parity_exponential_lower_bound p ℓ hp_odd (by omega) (by omega) C hcomp
      (by simp [hd0]; omega)
    have hlt : 8 * n ^ k < p ^ ℓ :=
      lt_of_lt_of_le (by omega) ((Nat.lt_two_pow_self (n := ℓ)).le.trans
        (Nat.pow_le_pow_left hp2 ℓ))
    omega
  · let d := d' + 1
    let c := 16 * (p - 1) ^ (2 * d)
    have hc : 1 ≤ c := Nat.mul_pos (by norm_num) (Nat.pow_pos hp1_pos)
    rcases exists_large_param_for_poly_bound p c (2 * d) 8 k hp2 hc (by omega) with
      ⟨N₀, hN₀_pos, hN₀⟩
    refine ⟨N₀, fun n hn C hdepth hcomp => ?_⟩
    rcases hN₀ n hn with ⟨ℓ, hℓ_pos, hℓ_cond, hℓ_gt⟩
    have hbase : 1 ≤ (p - 1) * ℓ := Nat.mul_pos hp1_pos hℓ_pos
    have hcond_C : 16 * (((p - 1) * ℓ) ^ C.depth) ^ 2 ≤ n := by
      calc
        16 * (((p - 1) * ℓ) ^ C.depth) ^ 2
          ≤ 16 * (((p - 1) * ℓ) ^ d) ^ 2 :=
            Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (Nat.pow_le_pow_right hbase hdepth) 2)
        _ = c * ℓ ^ (2 * d) := by
            dsimp only [c]
            rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm d 2]; ring
        _ ≤ n := hℓ_cond
    have hbound := ac0p_parity_exponential_lower_bound p ℓ hp_odd hℓ_pos (by omega) C hcomp hcond_C
    omega

/-! ### Concrete Machine-Checked Milestones for `Parity_n ∉ AC⁰[p]` -/

theorem parity_ac0_3_depth2_milestone (C : AC0pCircuit 3 2560000)
    (hd : C.depth ≤ 2) (hcomp : ∀ x, C.eval x = parityFn 2560000 x) :
    7382 ≤ C.size := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hbase : 1 ≤ (3 - 1) * 10 := by norm_num
  have hcond : 16 * (((3 - 1) * 10) ^ C.depth) ^ 2 ≤ 2560000 := by
    calc
      16 * (((3 - 1) * 10) ^ C.depth) ^ 2
        ≤ 16 * (((3 - 1) * 10) ^ 2) ^ 2 :=
          Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (Nat.pow_le_pow_right hbase hd) 2)
      _ = 2560000 := by norm_num
  have h := ac0p_parity_exponential_lower_bound 3 10 (by norm_num) (by norm_num) (by norm_num)
    C hcomp hcond
  norm_num at h
  omega

theorem parity_ac0_3_depth2_large_milestone (C : AC0pCircuit 3 40960000)
    (hd : C.depth ≤ 2) (hcomp : ∀ x, C.eval x = parityFn 40960000 x) :
    435848051 ≤ C.size := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hbase : 1 ≤ (3 - 1) * 20 := by norm_num
  have hcond : 16 * (((3 - 1) * 20) ^ C.depth) ^ 2 ≤ 40960000 := by
    calc
      16 * (((3 - 1) * 20) ^ C.depth) ^ 2
        ≤ 16 * (((3 - 1) * 20) ^ 2) ^ 2 :=
          Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (Nat.pow_le_pow_right hbase hd) 2)
      _ = 40960000 := by norm_num
  have h := ac0p_parity_exponential_lower_bound 3 20 (by norm_num) (by norm_num) (by norm_num)
    C hcomp hcond
  norm_num at h
  omega

theorem parity_ac0_3_depth3_milestone (C : AC0pCircuit 3 1024000000)
    (hd : C.depth ≤ 3) (hcomp : ∀ x, C.eval x = parityFn 1024000000 x) :
    7382 ≤ C.size := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hbase : 1 ≤ (3 - 1) * 10 := by norm_num
  have hcond : 16 * (((3 - 1) * 10) ^ C.depth) ^ 2 ≤ 1024000000 := by
    calc
      16 * (((3 - 1) * 10) ^ C.depth) ^ 2
        ≤ 16 * (((3 - 1) * 10) ^ 3) ^ 2 :=
          Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (Nat.pow_le_pow_right hbase hd) 2)
      _ = 1024000000 := by norm_num
  have h := ac0p_parity_exponential_lower_bound 3 10 (by norm_num) (by norm_num) (by norm_num)
    C hcomp hcond
  norm_num at h
  omega

theorem parity_ac0_5_depth2_milestone (C : AC0pCircuit 5 16777216)
    (hd : C.depth ≤ 2) (hcomp : ∀ x, C.eval x = parityFn 16777216 x) :
    48829 ≤ C.size := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hbase : 1 ≤ (5 - 1) * 8 := by norm_num
  have hcond : 16 * (((5 - 1) * 8) ^ C.depth) ^ 2 ≤ 16777216 := by
    calc
      16 * (((5 - 1) * 8) ^ C.depth) ^ 2
        ≤ 16 * (((5 - 1) * 8) ^ 2) ^ 2 :=
          Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (Nat.pow_le_pow_right hbase hd) 2)
      _ = 16777216 := by norm_num
  have h := ac0p_parity_exponential_lower_bound 5 8 (by norm_num) (by norm_num) (by norm_num)
    C hcomp hcond
  norm_num at h
  omega

/-! ### Flagship Theorem B1: `MOD_3 ∉ AC⁰[2]` (Breaking `AC⁰[2]` WITH Unbounded `XOR` Gates!) -/

theorem hammingWeight_snoc {n : ℕ} (x : Fin n → Bool) (b : Bool) :
    hammingWeight (Fin.snoc x b) = hammingWeight x + if b then 1 else 0 := by
  have hsum : ∀ {m : ℕ} (v : Fin m → Bool),
      hammingWeight v = ∑ i : Fin m, if v i then 1 else 0 := by
    intro m v
    rw [hammingWeight, Finset.card_filter]
  rw [hsum, hsum, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

/-- Exact `GF4` product recovery from the two `b = 0, 1` slices of `mod3Fn (n + 1)`:
`∏ i, (if x i then ω else 1) = ω + ω² * (1 + mod3(x, false)) + (1 + mod3(x, true))`. -/
theorem gf4_prod_eq_of_mod3_slices {n : ℕ} (x : Fin n → Bool) :
    (∏ i : Fin n, if x i then GF4.omega else 1) =
    GF4.omega +
      GF4.omega2 * (1 + GF4.zmod2ToGF4 (boolToZMod 2 (mod3Fn (n + 1) (Fin.snoc x false)))) +
      (1 + GF4.zmod2ToGF4 (boolToZMod 2 (mod3Fn (n + 1) (Fin.snoc x true)))) := by
  have hprod : (∏ i : Fin n, if x i then GF4.omega else 1) = GF4.omega ^ (hammingWeight x) := by
    rw [hammingWeight, ← Finset.prod_filter (p := fun i : Fin n => x i = true)
      (f := fun _ => GF4.omega)]
    simp only [Finset.prod_const]
  rw [hprod]
  simp_rw [mod3Fn, modqFn, hammingWeight_snoc]
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
  have hdiv := Nat.div_add_mod (hammingWeight x) 3
  conv_lhs => rw [← hdiv, pow_add, pow_mul, GF4.omega_cube, one_pow, one_mul]
  have hlt : hammingWeight x % 3 < 3 := Nat.mod_lt _ (by omega)
  interval_cases h : hammingWeight x % 3
  · have h1 : (hammingWeight x + 1) % 3 = 1 := by omega
    rw [h1, pow_zero]
    decide
  · have h1 : (hammingWeight x + 1) % 3 = 2 := by omega
    rw [h1, pow_one]
    decide
  · have h1 : (hammingWeight x + 1) % 3 = 0 := by omega
    rw [h1, GF4.omega_sq]
    decide

/-- Core `GF4` degree-inapproximability lemma for `mod3Fn (n + 1)`: ANY `ZMod 2` polynomial
`P` of `totalDegree ≤ D` on `n + 1` bits disagrees with `mod3Fn (n + 1)` on at least `binomTail n D`
inputs! -/
theorem mod3_poly_error_ge_binomTail {n D : ℕ}
    (P : MvPolynomial (Fin (n + 1)) (ZMod 2)) (hdeg : P.totalDegree ≤ D) :
    binomTail n D ≤
    (Finset.univ.filter (fun x : Fin (n + 1) → Bool =>
      P.eval (boolToZMod 2 ∘ x) ≠ boolToZMod 2 (mod3Fn (n + 1) x))).card := by
  let PG : MvPolynomial (Fin (n + 1)) GF4 := MvPolynomial.map GF4.zmod2ToGF4 P
  have hPG_deg : PG.totalDegree ≤ D := (totalDegree_map_le _ _).trans hdeg
  let mkSub : MvPolynomial (Fin n) GF4 → Fin (n + 1) → MvPolynomial (Fin n) GF4 :=
    fun c i => Fin.lastCases (motive := fun _ => MvPolynomial (Fin n) GF4) c
      (fun j => MvPolynomial.C GF4.omega * (MvPolynomial.X j + 1)) i
  let sub0 : Fin (n + 1) → MvPolynomial (Fin n) GF4 := mkSub 0
  let sub1 : Fin (n + 1) → MvPolynomial (Fin n) GF4 := mkSub 1
  have hsub_deg : ∀ (c : MvPolynomial (Fin n) GF4), c.totalDegree ≤ 1 →
      ∀ i : Fin (n + 1), (mkSub c i).totalDegree ≤ 1 := by
    intro c hc i
    refine Fin.lastCases ?_ ?_ i
    · simpa [mkSub] using hc
    · intro j
      simp only [mkSub, Fin.lastCases_castSucc]
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      simp only [MvPolynomial.totalDegree_C, zero_add]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by simp))
      exact le_of_eq (MvPolynomial.totalDegree_X j)
  let Q0 : MvPolynomial (Fin n) GF4 := 1 + MvPolynomial.bind₁ sub0 PG
  let Q2 : MvPolynomial (Fin n) GF4 := 1 + MvPolynomial.bind₁ sub1 PG
  let R : MvPolynomial (Fin n) GF4 :=
    MvPolynomial.C GF4.omega + MvPolynomial.C GF4.omega2 * Q0 + Q2
  have hQ0_deg : Q0.totalDegree ≤ D := by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
    calc
      (MvPolynomial.bind₁ sub0 PG).totalDegree ≤ 1 * PG.totalDegree :=
        totalDegree_bind₁_le sub0 1 (hsub_deg 0 (by simp)) PG
      _ = PG.totalDegree := one_mul _
      _ ≤ D := hPG_deg
  have hQ2_deg : Q2.totalDegree ≤ D := by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
    calc
      (MvPolynomial.bind₁ sub1 PG).totalDegree ≤ 1 * PG.totalDegree :=
        totalDegree_bind₁_le sub1 1 (hsub_deg 1 (by simp)) PG
      _ = PG.totalDegree := one_mul _
      _ ≤ D := hPG_deg
  have hR_deg : R.totalDegree ≤ D := by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ hQ2_deg)
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    simp only [MvPolynomial.totalDegree_C, zero_add]
    exact hQ0_deg
  let E : Finset (Fin (n + 1) → Bool) :=
    Finset.univ.filter (fun x => P.eval (boolToZMod 2 ∘ x) ≠ boolToZMod 2 (mod3Fn (n + 1) x))
  let U : Finset (Fin n → Bool) :=
    Finset.univ.filter (fun x => Fin.snoc x false ∉ E ∧ Fin.snoc x true ∉ E)
  have hPG_eval : ∀ z : Fin (n + 1) → Bool,
      PG.eval (fun i => GF4.zmod2ToGF4 (boolToZMod 2 (z i))) =
      GF4.zmod2ToGF4 (P.eval (boolToZMod 2 ∘ z)) := by
    intro z
    have hcomp : (fun i => GF4.zmod2ToGF4 (boolToZMod 2 (z i))) =
        GF4.zmod2ToGF4 ∘ (boolToZMod 2 ∘ z) := rfl
    rw [hcomp, MvPolynomial.eval_map, ← MvPolynomial.eval₂_comp]
  have hlin_val : ∀ b : Bool,
      GF4.omega * ((if b then GF4.omega else (1 : GF4)) + 1) =
      GF4.zmod2ToGF4 (boolToZMod 2 b) := by
    intro b; cases b <;> decide
  have hagree : ∀ x ∈ U, R.eval (fun i => if x i then GF4.omega else 1) =
      ∏ i : Fin n, (if x i then GF4.omega else 1) := by
    intro x hx
    simp only [U, E, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hx
    rcases hx with ⟨h0, h1⟩
    have hcomp0 : (fun i => (sub0 i).eval (fun j => if x j then GF4.omega else 1)) =
        (fun i => GF4.zmod2ToGF4 (boolToZMod 2 ((Fin.snoc x false : Fin (n + 1) → Bool) i))) := by
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp [sub0, mkSub]
      · intro j
        simp only [sub0, mkSub, Fin.lastCases_castSucc, map_mul, map_add,
          map_one, MvPolynomial.eval_C, MvPolynomial.eval_X]
        rw [Fin.snoc_castSucc (α := fun _ => Bool)]
        exact hlin_val (x j)
    have hcomp1 : (fun i => (sub1 i).eval (fun j => if x j then GF4.omega else 1)) =
        (fun i => GF4.zmod2ToGF4 (boolToZMod 2 ((Fin.snoc x true : Fin (n + 1) → Bool) i))) := by
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp [sub1, mkSub]
      · intro j
        simp only [sub1, mkSub, Fin.lastCases_castSucc, map_mul, map_add,
          map_one, MvPolynomial.eval_C, MvPolynomial.eval_X]
        rw [Fin.snoc_castSucc (α := fun _ => Bool)]
        exact hlin_val (x j)
    simp only [R, Q0, Q2, map_add, map_mul, map_one, MvPolynomial.eval_C, eval_bind₁,
      hcomp0, hcomp1, hPG_eval, h0, h1]
    exact (gf4_prod_eq_of_mod3_slices x).symm
  have herr_U := smolensky_two_point_error_ge (1 : GF4) GF4.omega GF4.omega_ne_one.symm
    GF4.one_ne_zero' GF4.omega_ne_zero U R hR_deg hagree
  -- Every `x ∈ Finset.univ \ U` maps injectively into `E` via `snoc x false` (if in `E`) else `snoc x true`!
  have hcard_le : (Finset.univ \ U).card ≤ E.card := by
    let f : (Fin n → Bool) → (Fin (n + 1) → Bool) :=
      fun x => if Fin.snoc x false ∈ E then Fin.snoc x false else Fin.snoc x true
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ, true_and, U,
        Finset.mem_filter, not_and_or, not_not] at hx
      dsimp only [f]
      by_cases h0 : Fin.snoc x false ∈ E
      · simp [h0]
      · simp [h0]
        exact hx.resolve_left h0
    · intro x₁ _ x₂ _ heq
      funext i
      have hi := congrArg (fun g => g i.castSucc) heq
      dsimp only [f] at hi
      split_ifs at hi <;> simpa only [Fin.snoc_castSucc] using hi
  exact herr_U.trans hcard_le

/-- **FLAGSHIP THEOREM B1 (`MOD_3 ∉ AC⁰[2]` — Sharp Exponential Bound on `n + 1` Unweighted Bits):**
For every `ℓ ≥ 1`, `n ≥ 1`, and `C : AC0pCircuit 2 (n + 1)` computing `mod3Fn (n + 1)`:
whenever `16 * (ℓ ^ C.depth) ^ 2 ≤ n`, **`2 ^ ℓ ≤ 16 * C.size`** (`size ≥ 2 ^ Ω(n ^ (1 / (2d)))`). -/
theorem ac0_2_mod3_exponential_lower_bound (ℓ : ℕ) (hℓ : 1 ≤ ℓ) {n : ℕ} (hn : 1 ≤ n)
    (C : AC0pCircuit 2 (n + 1)) (hcomp : ∀ x : Fin (n + 1) → Bool, C.eval x = mod3Fn (n + 1) x)
    (hcond : 16 * (ℓ ^ C.depth) ^ 2 ≤ n) :
    2 ^ ℓ ≤ 16 * C.size := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rcases exists_low_degree_poly_approx 2 ℓ hℓ C with ⟨P, hdeg, herr⟩
  simp only [show 2 - 1 = 1 from rfl, one_mul] at hdeg
  have hfeq : Finset.univ.filter (fun x : Fin (n + 1) → Bool =>
      P.eval (boolToZMod 2 ∘ x) ≠ boolToZMod 2 (C.eval x)) =
      Finset.univ.filter (fun x : Fin (n + 1) → Bool =>
      P.eval (boolToZMod 2 ∘ x) ≠ boolToZMod 2 (mod3Fn (n + 1) x)) := by
    ext x; simp [hcomp x]
  rw [hfeq] at herr
  have hE_ge := mod3_poly_error_ge_binomTail P hdeg
  have htail := binom_tail_ge_eighth n (ℓ ^ C.depth) hn hcond
  have hmul : 2 ^ ℓ * 2 ^ n ≤ (16 * C.size) * 2 ^ n := by
    calc
      2 ^ ℓ * 2 ^ n = 2 ^ n * 2 ^ ℓ := mul_comm _ _
      _ ≤ (8 * binomTail n (ℓ ^ C.depth)) * 2 ^ ℓ := Nat.mul_le_mul_right _ htail
      _ = 8 * (binomTail n (ℓ ^ C.depth) * 2 ^ ℓ) := by ring
      _ ≤ 8 * ((Finset.univ.filter (fun x : Fin (n + 1) → Bool =>
            P.eval (boolToZMod 2 ∘ x) ≠ boolToZMod 2 (mod3Fn (n + 1) x))).card * 2 ^ ℓ) :=
        Nat.mul_le_mul_left 8 (Nat.mul_le_mul_right _ hE_ge)
      _ ≤ 8 * (C.size * 2 ^ (n + 1)) := Nat.mul_le_mul_left 8 herr
      _ = (16 * C.size) * 2 ^ n := by rw [pow_succ]; ring
  exact Nat.le_of_mul_le_mul_right hmul (by positivity)

/-- Complementary `mod3ZeroFn` (`3 ∣ weight x`) version of `ac0_2_mod3_exponential_lower_bound`. -/
theorem ac0_2_mod3Zero_exponential_lower_bound (ℓ : ℕ) (hℓ : 1 ≤ ℓ) {n : ℕ} (hn : 1 ≤ n)
    (C : AC0pCircuit 2 (n + 1)) (hcomp : ∀ x : Fin (n + 1) → Bool, C.eval x = mod3ZeroFn (n + 1) x)
    (hcond : 16 * (ℓ ^ C.depth) ^ 2 ≤ n) :
    2 ^ ℓ ≤ 16 * (C.size + 1) := by
  have hnot : ∀ x : Fin (n + 1) → Bool, (AC0pCircuit.not C).eval x = mod3Fn (n + 1) x := by
    intro x
    simp only [AC0pCircuit.eval_not, hcomp x, mod3ZeroFn, mod3Fn, modqFn]
    cases h : decide (hammingWeight x % 3 = 0) <;> simp_all
  exact ac0_2_mod3_exponential_lower_bound ℓ hℓ hn (AC0pCircuit.not C) hnot hcond

/-- **Arbitrary-Fan-Out DAG Version of `MOD_3 ∉ AC⁰[2]`:**
`2 ^ ℓ ≤ 16 * C.size` for every genuine arbitrary-fan-out `AC0pDAG 2 (n + 1)` computing `mod3Fn`. -/
theorem ac0_2_DAG_mod3_exponential_lower_bound (ℓ : ℕ) (hℓ : 1 ≤ ℓ) {n : ℕ} (hn : 1 ≤ n)
    (C : AC0pDAG 2 (n + 1)) (hcomp : ∀ x : Fin (n + 1) → Bool, C.eval x = mod3Fn (n + 1) x)
    (hcond : 16 * (ℓ ^ C.depth) ^ 2 ≤ n) :
    2 ^ ℓ ≤ 16 * C.size := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rcases C.exists_low_degree_poly_approx_on_subset 2 ℓ hℓ Finset.univ with ⟨P, hdeg, herr⟩
  simp only [show 2 - 1 = 1 from rfl, one_mul, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin] at hdeg herr
  have hfeq : Finset.univ.filter (fun x : Fin (n + 1) → Bool =>
      P.eval (boolToZMod 2 ∘ x) ≠ boolToZMod 2 (C.eval x)) =
      Finset.univ.filter (fun x : Fin (n + 1) → Bool =>
      P.eval (boolToZMod 2 ∘ x) ≠ boolToZMod 2 (mod3Fn (n + 1) x)) := by
    ext x; simp [hcomp x]
  rw [hfeq] at herr
  have hE_ge := mod3_poly_error_ge_binomTail P hdeg
  have htail := binom_tail_ge_eighth n (ℓ ^ C.depth) hn hcond
  have hmul : 2 ^ ℓ * 2 ^ n ≤ (16 * C.size) * 2 ^ n := by
    calc
      2 ^ ℓ * 2 ^ n = 2 ^ n * 2 ^ ℓ := mul_comm _ _
      _ ≤ (8 * binomTail n (ℓ ^ C.depth)) * 2 ^ ℓ := Nat.mul_le_mul_right _ htail
      _ = 8 * (binomTail n (ℓ ^ C.depth) * 2 ^ ℓ) := by ring
      _ ≤ 8 * ((Finset.univ.filter (fun x : Fin (n + 1) → Bool =>
            P.eval (boolToZMod 2 ∘ x) ≠ boolToZMod 2 (mod3Fn (n + 1) x))).card * 2 ^ ℓ) :=
        Nat.mul_le_mul_left 8 (Nat.mul_le_mul_right _ hE_ge)
      _ ≤ 8 * (C.size * 2 ^ (n + 1)) := Nat.mul_le_mul_left 8 herr
      _ = (16 * C.size) * 2 ^ n := by rw [pow_succ]; ring
  exact Nat.le_of_mul_le_mul_right hmul (by positivity)

/-! ### Flagship Theorem B1 (Three-Point `{1, ω, ω²}^m` GF4 + Paley–Zygmund Form) -/

/-- Weighted `MOD_3` on `2m` bits `(a_i, b_i)`: `true` iff `(∑ (a_i + 2 b_i)) % 3 ≠ 0`. -/
def mod3WeightedFn (m : ℕ) (x : Fin (2 * m) → Bool) : Bool :=
  decide ((∑ i : Fin m,
    ((if x ⟨2 * i.val, by omega⟩ then 1 else 0) +
      2 * (if x ⟨2 * i.val + 1, by omega⟩ then 1 else 0))) % 3 ≠ 0)

/-- Injects `{1, ω, ω²}^m` (indexed by `Fin m → Fin 3`) into `{0, 1}^{2m}`:
`0 ↦ (0, 0)`, `1 ↦ (1, 0)`, `2 ↦ (0, 1)`. -/
def encodeRoot3 (m : ℕ) (a : Fin m → Fin 3) : Fin (2 * m) → Bool :=
  fun k =>
    let i : Fin m := ⟨k.val / 2, by omega⟩
    if k.val % 2 = 0 then decide ((a i).val = 1) else decide ((a i).val = 2)

theorem encodeRoot3_injective (m : ℕ) : Function.Injective (encodeRoot3 m) := by
  intro a₁ a₂ h
  funext i
  have h0 := congrArg (fun f => f ⟨2 * i.val, by omega⟩) h
  have h1 := congrArg (fun f => f ⟨2 * i.val + 1, by omega⟩) h
  simp only [encodeRoot3, show (2 * i.val) / 2 = i.val by omega,
    show (2 * i.val) % 2 = 0 by omega, ↓reduceIte,
    show (2 * i.val + 1) / 2 = i.val by omega,
    show (2 * i.val + 1) % 2 = 1 by omega, one_ne_zero] at h0 h1
  have ha₁ : (a₁ i).val < 3 := (a₁ i).isLt
  have ha₂ : (a₂ i).val < 3 := (a₂ i).isLt
  apply Fin.ext
  interval_cases h₁ : (a₁ i).val <;> interval_cases h₂ : (a₂ i).val <;> simp_all

theorem mod3WeightedFn_encodeRoot3 (m : ℕ) (a : Fin m → Fin 3) :
    mod3WeightedFn m (encodeRoot3 m a) =
    decide (∏ i : Fin m, GF4.root3 (a i) ≠ 1) := by
  have hsum : (∑ i : Fin m,
      ((if encodeRoot3 m a ⟨2 * i.val, by omega⟩ then 1 else 0) +
        2 * (if encodeRoot3 m a ⟨2 * i.val + 1, by omega⟩ then 1 else 0))) =
      ∑ i : Fin m, (a i).val := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [encodeRoot3, show (2 * i.val) / 2 = i.val by omega,
      show (2 * i.val) % 2 = 0 by omega, ↓reduceIte,
      show (2 * i.val + 1) / 2 = i.val by omega,
      show (2 * i.val + 1) % 2 = 1 by omega, one_ne_zero]
    have hlt := (a i).isLt
    interval_cases h : (a i).val <;> simp
  have hprod : (∏ i : Fin m, GF4.root3 (a i)) = GF4.omega ^ (∑ i : Fin m, (a i).val) := by
    simp_rw [GF4.root3_eq_omega_pow, Finset.prod_pow_eq_pow_sum]
  rw [mod3WeightedFn, hsum, hprod]
  have hdiv := Nat.div_add_mod (∑ i : Fin m, (a i).val) 3
  conv_rhs => rw [← hdiv, pow_add, pow_mul, GF4.omega_cube, one_pow, one_mul]
  have hlt : (∑ i : Fin m, (a i).val) % 3 < 3 := Nat.mod_lt _ (by omega)
  interval_cases h : (∑ i : Fin m, (a i).val) % 3
  · simp
  · simp [GF4.omega_ne_one]
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, decide_true, GF4.omega_sq]
    decide

/-- **FLAGSHIP THEOREM B1 (Three-Point `{1, ω, ω²}^m` GF4 Cyclic-Shift + Paley–Zygmund Bound):**
Directly approximates `C : AC0pCircuit 2 (2 * m)` on the `3^m`-point encoded torus `{1, ω, ω²}^m`
(`E.card * 2^ℓ ≤ C.size * 3^m`), applies `smolensky_gf4_three_point_error_ge` (`d₀ + d₁ + d₂ = 3m`)
and `trinomial_tail_ge_sixteenth` (exact 2nd & 4th moment Paley–Zygmund), yielding
**`2 ^ ℓ ≤ 48 * C.size`** whenever `1 ≤ m`, `1 ≤ ℓ`, and `24 * (ℓ ^ C.depth) ^ 2 ≤ m`! -/
theorem ac0_2_mod3_three_point_lower_bound (ℓ : ℕ) (hℓ : 1 ≤ ℓ) {m : ℕ} (hm : 1 ≤ m)
    (C : AC0pCircuit 2 (2 * m))
    (hcomp : ∀ x : Fin (2 * m) → Bool, C.eval x = mod3WeightedFn m x)
    (hcond : 24 * (ℓ ^ C.depth) ^ 2 ≤ m) :
    2 ^ ℓ ≤ 48 * C.size := by
  let T : Finset (Fin (2 * m) → Bool) := Finset.univ.image (encodeRoot3 m)
  have hT_card : T.card = 3 ^ m := by
    rw [Finset.card_image_of_injective _ (encodeRoot3_injective m), Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  rcases exists_low_degree_gf4_poly_approx_on_subset ℓ hℓ C T with ⟨P, hP_deg, hP_err⟩
  rw [hT_card] at hP_err
  -- Pull `P` back to `z ∈ {1, ω, ω²}^m` via degree-2 Lagrange indicators `bitA(z), bitB(z)`
  let subBits : Fin (2 * m) → MvPolynomial (Fin m) GF4 := fun k =>
    let i : Fin m := ⟨k.val / 2, by omega⟩
    if k.val % 2 = 0 then
      1 + MvPolynomial.C GF4.omega2 * MvPolynomial.X i +
        MvPolynomial.C GF4.omega * MvPolynomial.X i ^ 2
    else
      1 + MvPolynomial.C GF4.omega * MvPolynomial.X i +
        MvPolynomial.C GF4.omega2 * MvPolynomial.X i ^ 2
  have hsub_deg : ∀ k : Fin (2 * m), (subBits k).totalDegree ≤ 2 := by
    intro k
    dsimp only [subBits]
    split_ifs <;>
    · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        simp [MvPolynomial.totalDegree_X]
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        simp only [MvPolynomial.totalDegree_C, zero_add]
        calc
          ((MvPolynomial.X _ : MvPolynomial (Fin m) GF4) ^ 2).totalDegree
            ≤ 2 * (MvPolynomial.X _ : MvPolynomial (Fin m) GF4).totalDegree :=
              MvPolynomial.totalDegree_pow _ _
          _ = 2 := by simp [MvPolynomial.totalDegree_X]
  let Q : MvPolynomial (Fin m) GF4 := 1 + MvPolynomial.bind₁ subBits P
  let D := 2 * ℓ ^ C.depth
  have hQ_deg : Q.totalDegree ≤ D := by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
    exact (totalDegree_bind₁_le subBits 2 hsub_deg P).trans (Nat.mul_le_mul_left 2 hP_deg)
  -- Coordinate-0 linear shifts `shift1 (z) = (ω * z_0, z_1, ...)` and `shift2 (z) = (ω² * z_0, z_1, ...)`
  let i0 : Fin m := ⟨0, hm⟩
  let sh1 : Fin m → MvPolynomial (Fin m) GF4 :=
    fun i => if i = i0 then MvPolynomial.C GF4.omega * MvPolynomial.X i else MvPolynomial.X i
  let sh2 : Fin m → MvPolynomial (Fin m) GF4 :=
    fun i => if i = i0 then MvPolynomial.C GF4.omega2 * MvPolynomial.X i else MvPolynomial.X i
  have hsh_deg : ∀ (c : GF4) (i : Fin m),
      (if i = i0 then MvPolynomial.C c * MvPolynomial.X i else MvPolynomial.X i).totalDegree ≤ 1 := by
    intro c i
    split_ifs
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      simp [MvPolynomial.totalDegree_X]
    · exact le_of_eq (MvPolynomial.totalDegree_X i)
  let Q1 : MvPolynomial (Fin m) GF4 := MvPolynomial.bind₁ sh1 Q
  let Q2 : MvPolynomial (Fin m) GF4 := MvPolynomial.bind₁ sh2 Q
  have hQ1_deg : Q1.totalDegree ≤ D := by
    calc
      Q1.totalDegree ≤ 1 * Q.totalDegree := totalDegree_bind₁_le sh1 1 (hsh_deg GF4.omega) Q
      _ = Q.totalDegree := one_mul _
      _ ≤ D := hQ_deg
  have hQ2_deg : Q2.totalDegree ≤ D := by
    calc
      Q2.totalDegree ≤ 1 * Q.totalDegree := totalDegree_bind₁_le sh2 1 (hsh_deg GF4.omega2) Q
      _ = Q.totalDegree := one_mul _
      _ ≤ D := hQ_deg
  let P₁ : MvPolynomial (Fin m) GF4 :=
    Q + MvPolynomial.C GF4.omega * Q2 + MvPolynomial.C GF4.omega2 * Q1
  let P₂ : MvPolynomial (Fin m) GF4 :=
    Q + MvPolynomial.C GF4.omega2 * Q2 + MvPolynomial.C GF4.omega * Q1
  have hP₁_deg : P₁.totalDegree ≤ D := by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.totalDegree_add _ _).trans (max_le hQ_deg ?_)
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      simp only [MvPolynomial.totalDegree_C, zero_add]; exact hQ2_deg
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      simp only [MvPolynomial.totalDegree_C, zero_add]; exact hQ1_deg
  have hP₂_deg : P₂.totalDegree ≤ D := by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.totalDegree_add _ _).trans (max_le hQ_deg ?_)
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      simp only [MvPolynomial.totalDegree_C, zero_add]; exact hQ2_deg
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      simp only [MvPolynomial.totalDegree_C, zero_add]; exact hQ1_deg
  -- Coordinate-0 bijections on `Fin m → Fin 3`
  let rot1 : (Fin m → Fin 3) → (Fin m → Fin 3) :=
    fun a i => if i = i0 then ⟨((a i).val + 1) % 3, Nat.mod_lt _ (by omega)⟩ else a i
  let rot2 : (Fin m → Fin 3) → (Fin m → Fin 3) :=
    fun a i => if i = i0 then ⟨((a i).val + 2) % 3, Nat.mod_lt _ (by omega)⟩ else a i
  have hrot1_eval : ∀ a : Fin m → Fin 3,
      (fun i => (sh1 i).eval (GF4.root3 ∘ a)) = GF4.root3 ∘ rot1 a := by
    intro a; funext i
    dsimp only [sh1, rot1, Function.comp_apply]
    split_ifs
    · simp only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Function.comp_apply]
      have h3 : ∀ v : Fin 3, GF4.omega * GF4.root3 v =
          GF4.root3 ⟨(v.val + 1) % 3, Nat.mod_lt _ (by omega)⟩ := by
        intro v; fin_cases v <;> rfl
      exact h3 (a i)
    · simp
  have hrot2_eval : ∀ a : Fin m → Fin 3,
      (fun i => (sh2 i).eval (GF4.root3 ∘ a)) = GF4.root3 ∘ rot2 a := by
    intro a; funext i
    dsimp only [sh2, rot2, Function.comp_apply]
    split_ifs
    · simp only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Function.comp_apply]
      have h3 : ∀ v : Fin 3, GF4.omega2 * GF4.root3 v =
          GF4.root3 ⟨(v.val + 2) % 3, Nat.mod_lt _ (by omega)⟩ := by
        intro v; fin_cases v <;> rfl
      exact h3 (a i)
    · simp
  have hrot1_prod : ∀ a : Fin m → Fin 3,
      (∏ i : Fin m, GF4.root3 (rot1 a i)) = GF4.omega * ∏ i : Fin m, GF4.root3 (a i) := by
    intro a
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0),
      ← Finset.mul_prod_erase _ (fun i => GF4.root3 (a i)) (Finset.mem_univ i0)]
    have herase : ∏ i ∈ Finset.univ.erase i0, GF4.root3 (rot1 a i) =
        ∏ i ∈ Finset.univ.erase i0, GF4.root3 (a i) := by
      refine Finset.prod_congr rfl (fun i hi => ?_)
      simp [rot1, Finset.ne_of_mem_erase hi]
    rw [herase, ← mul_assoc]
    congr 1
    simp only [rot1, ↓reduceIte]
    have h3 : ∀ v : Fin 3, GF4.root3 ⟨(v.val + 1) % 3, Nat.mod_lt _ (by omega)⟩ =
        GF4.omega * GF4.root3 v := by
      intro v; fin_cases v <;> rfl
    exact h3 (a i0)
  have hrot2_prod : ∀ a : Fin m → Fin 3,
      (∏ i : Fin m, GF4.root3 (rot2 a i)) = GF4.omega2 * ∏ i : Fin m, GF4.root3 (a i) := by
    intro a
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0),
      ← Finset.mul_prod_erase _ (fun i => GF4.root3 (a i)) (Finset.mem_univ i0)]
    have herase : ∏ i ∈ Finset.univ.erase i0, GF4.root3 (rot2 a i) =
        ∏ i ∈ Finset.univ.erase i0, GF4.root3 (a i) := by
      refine Finset.prod_congr rfl (fun i hi => ?_)
      simp [rot2, Finset.ne_of_mem_erase hi]
    rw [herase, ← mul_assoc]
    congr 1
    simp only [rot2, ↓reduceIte]
    have h3 : ∀ v : Fin 3, GF4.root3 ⟨(v.val + 2) % 3, Nat.mod_lt _ (by omega)⟩ =
        GF4.omega2 * GF4.root3 v := by
      intro v; fin_cases v <;> rfl
    exact h3 (a i0)
  have hsub_eval : ∀ a : Fin m → Fin 3,
      (fun k => (subBits k).eval (GF4.root3 ∘ a)) =
      (fun k => GF4.zmod2ToGF4 (boolToZMod 2 (encodeRoot3 m a k))) := by
    intro a; funext k
    dsimp only [subBits, encodeRoot3]
    split_ifs
    · simp only [map_add, map_one, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
        Function.comp_apply]
      have h3 : ∀ v : Fin 3,
          1 + GF4.omega2 * GF4.root3 v + GF4.omega * (GF4.root3 v) ^ 2 =
          GF4.zmod2ToGF4 (boolToZMod 2 (decide (v.val = 1))) := by
        intro v; fin_cases v <;> rw [sq] <;> decide
      exact h3 (a ⟨k.val / 2, by omega⟩)
    · simp only [map_add, map_one, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
        Function.comp_apply]
      have h3 : ∀ v : Fin 3,
          1 + GF4.omega * GF4.root3 v + GF4.omega2 * (GF4.root3 v) ^ 2 =
          GF4.zmod2ToGF4 (boolToZMod 2 (decide (v.val = 2))) := by
        intro v; fin_cases v <;> rw [sq] <;> decide
      exact h3 (a ⟨k.val / 2, by omega⟩)
  let E : Finset (Fin m → Fin 3) :=
    Finset.univ.filter (fun a => Q.eval (GF4.root3 ∘ a) ≠
      if ∏ i : Fin m, GF4.root3 (a i) = 1 then 1 else 0)
  have hQ_ok : ∀ a : Fin m → Fin 3, a ∉ E →
      Q.eval (GF4.root3 ∘ a) = if ∏ i : Fin m, GF4.root3 (a i) = 1 then 1 else 0 := by
    intro a ha
    simpa [E] using ha
  have hE_card_eq : E.card =
      (T.filter (fun x =>
        P.eval (fun i => GF4.zmod2ToGF4 (boolToZMod 2 (x i))) ≠
        GF4.zmod2ToGF4 (boolToZMod 2 (C.eval x)))).card := by
    refine Finset.card_bij (fun a _ => encodeRoot3 m a) ?_ ?_ ?_
    · intro a ha
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      simp only [Finset.mem_filter, T, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨⟨a, rfl⟩, ?_⟩
      intro heq
      apply ha
      simp only [Q, map_add, map_one, eval_bind₁, hsub_eval, heq, hcomp,
        mod3WeightedFn_encodeRoot3]
      by_cases h1 : ∏ i : Fin m, GF4.root3 (a i) = 1
      · simp only [h1, ne_eq, not_true_eq_false, decide_false, boolToZMod_false, map_zero,
          ↓reduceIte, add_zero]
      · simp only [h1, ne_eq, not_false_eq_true, decide_true, boolToZMod_true, map_one, ↓reduceIte]
        rfl
    · intro a₁ _ a₂ _ h; exact encodeRoot3_injective m h
    · intro x hx
      simp only [Finset.mem_filter, T, Finset.mem_image, Finset.mem_univ, true_and] at hx
      rcases hx with ⟨⟨a, rfl⟩, hne⟩
      refine ⟨a, ?_, rfl⟩
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and]
      intro heq
      apply hne
      simp only [Q, map_add, map_one, eval_bind₁, hsub_eval] at heq
      rw [hcomp, mod3WeightedFn_encodeRoot3]
      have hadd1 : ∀ u v : GF4, 1 + u = v → u = 1 + v := by
        intro u v h; cases u <;> cases v <;> first | rfl | (exfalso; revert h; decide)
      have hu := hadd1 _ _ heq
      rw [hu]
      by_cases h1 : ∏ i : Fin m, GF4.root3 (a i) = 1
      · simp only [h1, ne_eq, not_true_eq_false, decide_false, boolToZMod_false, map_zero,
          ↓reduceIte]
        rfl
      · simp only [h1, ne_eq, not_false_eq_true, decide_true, boolToZMod_true, map_one, ↓reduceIte,
          add_zero]
  let U : Finset (Fin m → Fin 3) :=
    Finset.univ.filter (fun a => a ∉ E ∧ rot1 a ∉ E ∧ rot2 a ∉ E)
  have hagree₁ : ∀ a ∈ U, P₁.eval (GF4.root3 ∘ a) = ∏ i : Fin m, GF4.root3 (a i) := by
    intro a ha
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    rcases ha with ⟨h0, h1, h2⟩
    simp only [P₁, Q1, Q2, map_add, map_mul, MvPolynomial.eval_C, eval_bind₁,
      hrot1_eval, hrot2_eval, hQ_ok a h0, hQ_ok (rot1 a) h1, hQ_ok (rot2 a) h2,
      hrot1_prod, hrot2_prod]
    have hnz : ∏ i : Fin m, GF4.root3 (a i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i _ => GF4.root3_ne_zero _)
    have hkey : ∀ z : GF4, z ≠ 0 →
        (if z = 1 then (1 : GF4) else 0) +
        GF4.omega * (if GF4.omega2 * z = 1 then 1 else 0) +
        GF4.omega2 * (if GF4.omega * z = 1 then 1 else 0) = z := by decide
    exact hkey _ hnz
  have hagree₂ : ∀ a ∈ U, P₂.eval (GF4.root3 ∘ a) = (∏ i : Fin m, GF4.root3 (a i)) ^ 2 := by
    intro a ha
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    rcases ha with ⟨h0, h1, h2⟩
    simp only [P₂, Q1, Q2, map_add, map_mul, MvPolynomial.eval_C, eval_bind₁,
      hrot1_eval, hrot2_eval, hQ_ok a h0, hQ_ok (rot1 a) h1, hQ_ok (rot2 a) h2,
      hrot1_prod, hrot2_prod]
    have hnz : ∏ i : Fin m, GF4.root3 (a i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i _ => GF4.root3_ne_zero _)
    have hkey : ∀ z : GF4, z ≠ 0 →
        (if z = 1 then (1 : GF4) else 0) +
        GF4.omega2 * (if GF4.omega2 * z = 1 then 1 else 0) +
        GF4.omega * (if GF4.omega * z = 1 then 1 else 0) = z ^ 2 := by
      intro z hz; cases z with
      | zero => exact absurd rfl hz
      | one => rw [sq]; decide
      | omega => rw [sq]; decide
      | omega2 => rw [sq]; decide
    exact hkey _ hnz
  have hrot1_inj : Function.Injective rot1 := by
    intro a₁ a₂ h; funext i
    have hi := congrArg (fun f => f i) h
    dsimp only [rot1] at hi
    split_ifs at hi
    · have h1 := congrArg Fin.val hi; dsimp only at h1
      have := (a₁ i).isLt; have := (a₂ i).isLt; exact Fin.ext (by omega)
    · exact hi
  have hrot2_inj : Function.Injective rot2 := by
    intro a₁ a₂ h; funext i
    have hi := congrArg (fun f => f i) h
    dsimp only [rot2] at hi
    split_ifs at hi
    · have h1 := congrArg Fin.val hi; dsimp only at h1
      have := (a₁ i).isLt; have := (a₂ i).isLt; exact Fin.ext (by omega)
    · exact hi
  have hcompl_le : (Finset.univ \ U).card ≤ 3 * E.card := by
    let E1 := Finset.univ.filter (fun a => rot1 a ∈ E)
    let E2 := Finset.univ.filter (fun a => rot2 a ∈ E)
    have hsub : Finset.univ \ U ⊆ E ∪ (E1 ∪ E2) := by
      intro a ha
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, U, Finset.mem_filter, not_and_or,
        not_not] at ha
      simp only [Finset.mem_union, E1, E2, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ha
    have hE1 : E1.card ≤ E.card := by
      refine Finset.card_le_card_of_injOn rot1 ?_ (fun _ _ _ _ h => hrot1_inj h)
      intro a ha; simp only [E1, Finset.mem_coe, Finset.mem_filter] at ha ⊢; exact ha.2
    have hE2 : E2.card ≤ E.card := by
      refine Finset.card_le_card_of_injOn rot2 ?_ (fun _ _ _ _ h => hrot2_inj h)
      intro a ha; simp only [E2, Finset.mem_coe, Finset.mem_filter] at ha ⊢; exact ha.2
    calc
      (Finset.univ \ U).card ≤ (E ∪ (E1 ∪ E2)).card := Finset.card_le_card hsub
      _ ≤ E.card + (E1 ∪ E2).card := Finset.card_union_le _ _
      _ ≤ E.card + (E1.card + E2.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ ≤ E.card + (E.card + E.card) := Nat.add_le_add_left (Nat.add_le_add hE1 hE2) _
      _ = 3 * E.card := by ring
  have hsmol := smolensky_gf4_three_point_error_ge U P₁ P₂ hP₁_deg hP₂_deg hagree₁ hagree₂
  have h6D : 6 * D ^ 2 ≤ m := by
    dsimp only [D]; nlinarith
  have htail := trinomial_tail_ge_sixteenth m D hm h6D
  have hmul : 2 ^ ℓ * 3 ^ m ≤ (48 * C.size) * 3 ^ m := by
    calc
      2 ^ ℓ * 3 ^ m = 3 ^ m * 2 ^ ℓ := mul_comm _ _
      _ ≤ (16 * (Finset.univ.filter (fun e : Fin m → Fin 3 => m + D < ∑ i, (e i).val)).card) * 2 ^ ℓ :=
        Nat.mul_le_mul_right _ htail
      _ ≤ (16 * (Finset.univ \ U).card) * 2 ^ ℓ :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 hsmol)
      _ ≤ (16 * (3 * E.card)) * 2 ^ ℓ :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 hcompl_le)
      _ = 48 * (E.card * 2 ^ ℓ) := by ring
      _ ≤ 48 * (C.size * 3 ^ m) := by rw [hE_card_eq]; exact Nat.mul_le_mul_left 48 hP_err
      _ = (48 * C.size) * 3 ^ m := by ring
  exact Nat.le_of_mul_le_mul_right hmul (by positivity)

/-- **`MOD_3 ∉ AC⁰[2]` (Complexity-Class Separation):**
For every constant depth `d` and polynomial degree `k`, there exists `N₀` such that for all
`n ≥ N₀`, every depth-`≤ d` `AC0pCircuit 2 n` computing `MOD_3` has size `> n ^ k`. -/
theorem mod3_not_in_ac0_2 (d k : ℕ) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ C : AC0pCircuit 2 n, C.depth ≤ d →
      (∀ x : Fin n → Bool, C.eval x = mod3Fn n x) → n ^ k < C.size := by
  rcases d with _ | d'
  · refine ⟨17, fun n hn C hdepth hcomp => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hd0 : C.depth = 0 := Nat.eq_zero_of_le_zero hdepth
    let ℓ := 16 * (m + 1) ^ k + 1
    have hbound := ac0_2_mod3_exponential_lower_bound ℓ (by omega) (by omega) C hcomp
      (by simp [hd0]; omega)
    have hlt : 16 * (m + 1) ^ k < 2 ^ ℓ :=
      lt_of_lt_of_le (by omega) (Nat.lt_two_pow_self (n := ℓ)).le
    omega
  · let d := d' + 1
    rcases exists_large_param_for_poly_bound 2 16 (2 * d) (16 * 2 ^ k) k (by norm_num)
        (by norm_num) (by omega) with ⟨N₀, hN₀_pos, hN₀⟩
    refine ⟨N₀ + 1, fun n hn C hdepth hcomp => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hm_ge : N₀ ≤ m := by omega
    have hm_pos : 1 ≤ m := le_trans hN₀_pos hm_ge
    rcases hN₀ m hm_ge with ⟨ℓ, hℓ_pos, hℓ_cond, hℓ_gt⟩
    have hcond_C : 16 * (ℓ ^ C.depth) ^ 2 ≤ m := by
      calc
        16 * (ℓ ^ C.depth) ^ 2 ≤ 16 * (ℓ ^ d) ^ 2 :=
          Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (Nat.pow_le_pow_right hℓ_pos hdepth) 2)
        _ = 16 * ℓ ^ (2 * d) := by rw [← pow_mul, mul_comm d 2]
        _ ≤ m := hℓ_cond
    have hbound := ac0_2_mod3_exponential_lower_bound ℓ hℓ_pos hm_pos C hcomp hcond_C
    have hm1_le : (m + 1) ^ k ≤ 2 ^ k * m ^ k := by
      calc
        (m + 1) ^ k ≤ (2 * m) ^ k := Nat.pow_le_pow_left (by omega) k
        _ = 2 ^ k * m ^ k := mul_pow 2 m k
    have hlt : 16 * (m + 1) ^ k < 2 ^ ℓ := by
      calc
        16 * (m + 1) ^ k ≤ 16 * (2 ^ k * m ^ k) := Nat.mul_le_mul_left 16 hm1_le
        _ = (16 * 2 ^ k) * m ^ k := by ring
        _ < 2 ^ ℓ := hℓ_gt
    omega

/-! ### Concrete Machine-Checked Milestones for `MOD_3 ∉ AC⁰[2]` -/

theorem mod3_ac0_2_depth2_milestone (C : AC0pCircuit 2 2560001)
    (hd : C.depth ≤ 2) (hcomp : ∀ x, C.eval x = mod3Fn 2560001 x) :
    65536 ≤ C.size := by
  have hcond : 16 * (20 ^ C.depth) ^ 2 ≤ 2560000 := by
    calc
      16 * (20 ^ C.depth) ^ 2 ≤ 16 * (20 ^ 2) ^ 2 :=
        Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by norm_num) hd) 2)
      _ = 2560000 := by norm_num
  have h := ac0_2_mod3_exponential_lower_bound 20 (by norm_num) (by norm_num) C hcomp hcond
  norm_num at h
  omega

theorem mod3_ac0_2_depth3_milestone (C : AC0pCircuit 2 268435457)
    (hd : C.depth ≤ 3) (hcomp : ∀ x, C.eval x = mod3Fn 268435457 x) :
    4096 ≤ C.size := by
  have hcond : 16 * (16 ^ C.depth) ^ 2 ≤ 268435456 := by
    calc
      16 * (16 ^ C.depth) ^ 2 ≤ 16 * (16 ^ 3) ^ 2 :=
        Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by norm_num) hd) 2)
      _ = 268435456 := by norm_num
  have h := ac0_2_mod3_exponential_lower_bound 16 (by norm_num) (by norm_num) C hcomp hcond
  norm_num at h
  omega

/-! ### Flagship Theorem B2: `MAJ_n ∉ AC⁰[2]` via Constant-Depth `MOD_3 ≤ MAJ` Reduction -/

/-- Exact constant-restriction reduction `TH_t ≤ MAJ_m`: for `2 * N ≤ m` and `1 ≤ t ≤ N + 1`,
padding `x : Fin N → Bool` with `m / 2 + 1 - t` constants `true` and remaining `false`
realizes `threshFn N t x` as a restriction of `majFn m` (preserving depth `≤` and size `≤`). -/
def threshFromMajRestrict (m N t : ℕ) : Fin m → Fin N ⊕ Bool :=
  fun i =>
    if h : i.val < N then Sum.inl ⟨i.val, h⟩
    else Sum.inr (decide (i.val < N + (m / 2 + 1 - t)))

theorem applyRestrict_threshFromMaj_weight (m N t : ℕ) (hm : 2 * N ≤ m)
    (ht1 : 1 ≤ t) (_ht2 : t ≤ N + 1) (x : Fin N → Bool) :
    hammingWeight (AC0pCircuit.applyRestrict (threshFromMajRestrict m N t) x) =
    hammingWeight x + (m / 2 + 1 - t) := by
  let y := AC0pCircuit.applyRestrict (threshFromMajRestrict m N t) x
  have hpart : (Finset.univ.filter (fun i : Fin m => y i = true)).card =
      ((Finset.univ.filter (fun i : Fin m => y i = true)).filter (fun i => i.val < N)).card +
      ((Finset.univ.filter (fun i : Fin m => y i = true)).filter (fun i => ¬ (i.val < N))).card :=
    (Finset.card_filter_add_card_filter_not (fun i : Fin m => i.val < N)).symm
  have hleft : ((Finset.univ.filter (fun i : Fin m => y i = true)).filter (fun i => i.val < N)).card =
      hammingWeight x := by
    refine Finset.card_bij (fun i hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin N)) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      simpa [y, AC0pCircuit.applyRestrict, threshFromMajRestrict, hi.2] using hi.1
    · intro i₁ _ i₂ _ heq
      exact Fin.ext (by simpa using congrArg Fin.val heq)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨⟨j.val, by omega⟩, ?_, Fin.ext rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, j.isLt, and_true]
      simpa [y, AC0pCircuit.applyRestrict, threshFromMajRestrict, j.isLt] using hj
  have hright : ((Finset.univ.filter (fun i : Fin m => y i = true)).filter (fun i => ¬ (i.val < N))).card =
      m / 2 + 1 - t := by
    rw [← Fintype.card_fin (m / 2 + 1 - t), ← Finset.card_univ]
    refine Finset.card_bij (fun i hi => (⟨i.val - N, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
        have hlt : i.val < N + (m / 2 + 1 - t) := by
          have := hi.1
          simp only [y, AC0pCircuit.applyRestrict, threshFromMajRestrict,
            not_lt.mpr hi.2, ↓reduceDIte, decide_eq_true_eq] at this
          exact this
        omega⟩ : Fin (m / 2 + 1 - t))) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i₁ hi₁ i₂ hi₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi₁ hi₂
      have hv := congrArg Fin.val heq
      dsimp only at hv
      exact Fin.ext (by omega)
    · intro j _
      refine ⟨⟨N + j.val, by omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
      refine ⟨?_, by omega⟩
      have hge : ¬ (N + j.val < N) := by omega
      simp only [y, AC0pCircuit.applyRestrict, threshFromMajRestrict, hge, ↓reduceDIte,
        decide_eq_true_eq]
      exact Nat.add_lt_add_left j.isLt N
  rw [hammingWeight, hpart, hleft, hright]

theorem eval_restrict_threshFromMaj {q m N t : ℕ} (hm : 2 * N ≤ m)
    (ht1 : 1 ≤ t) (ht2 : t ≤ N + 1) (C : AC0pCircuit q m)
    (hcomp : ∀ y : Fin m → Bool, C.eval y = majFn m y) (x : Fin N → Bool) :
    (C.restrict (threshFromMajRestrict m N t)).eval x = threshFn N t x := by
  rw [AC0pCircuit.eval_restrict, hcomp, majFn, threshFn,
    applyRestrict_threshFromMaj_weight m N t hm ht1 ht2 x]
  have hiff : m / 2 < hammingWeight x + (m / 2 + 1 - t) ↔ t ≤ hammingWeight x := by omega
  simp [hiff]

/-- Exact depth-`+2` `AC⁰` reduction `MOD_3 ≤ MAJ`:
builds `mod3Fn N` from `C : AC0pCircuit 2 m` (`m ≥ 2 * N`) computing `majFn m`, with
`depth ≤ C.depth + 2` and `size ≤ 2 + (N / 3 + 1) * (2 * C.size + 2)`. -/
def mod3FromMajCircuit (m N : ℕ) (C : AC0pCircuit 2 m) : AC0pCircuit 2 N :=
  let term : ℕ → AC0pCircuit 2 N := fun k =>
    let thLo := if k = 0 then AC0pCircuit.const true
                else C.restrict (threshFromMajRestrict m N (3 * k))
    let thHi := C.restrict (threshFromMajRestrict m N (3 * k + 1))
    AC0pCircuit.and [thLo, AC0pCircuit.not thHi]
  AC0pCircuit.not (AC0pCircuit.or ((List.range (N / 3 + 1)).map term))

theorem eval_mod3FromMajCircuit (m N : ℕ) (hm : 2 * N ≤ m) (C : AC0pCircuit 2 m)
    (hcomp : ∀ y : Fin m → Bool, C.eval y = majFn m y) (x : Fin N → Bool) :
    (mod3FromMajCircuit m N C).eval x = mod3Fn N x := by
  simp only [mod3FromMajCircuit, AC0pCircuit.eval_not, AC0pCircuit.eval_or, List.any_map,
    Function.comp_def]
  have hiff : ((List.range (N / 3 + 1)).any (fun k =>
      (AC0pCircuit.and [if k = 0 then AC0pCircuit.const true
          else C.restrict (threshFromMajRestrict m N (3 * k)),
        AC0pCircuit.not (C.restrict (threshFromMajRestrict m N (3 * k + 1)))]).eval x) = true) ↔
      hammingWeight x % 3 = 0 := by
    rw [List.any_eq_true]
    constructor
    · rintro ⟨k, hk, hterm⟩
      simp only [List.mem_range] at hk
      simp only [AC0pCircuit.eval_and, List.all_cons, List.all_nil, Bool.and_true,
        AC0pCircuit.eval_not, Bool.and_eq_true, Bool.not_eq_true'] at hterm
      have hhi : threshFn N (3 * k + 1) x = false := by
        rw [← eval_restrict_threshFromMaj hm (by omega) (by omega) C hcomp x]
        exact hterm.2
      simp only [threshFn, decide_eq_false_iff_not, not_le] at hhi
      by_cases hk0 : k = 0
      · subst hk0; omega
      · have hlo : threshFn N (3 * k) x = true := by
          rw [← eval_restrict_threshFromMaj hm (by omega) (by omega) C hcomp x]
          simpa [hk0] using hterm.1
        simp only [threshFn, decide_eq_true_eq] at hlo
        omega
    · intro hdiv
      have hw_le : hammingWeight x ≤ N := by
        calc
          hammingWeight x ≤ Fintype.card (Fin N) := Finset.card_le_univ _
          _ = N := Fintype.card_fin N
      let k := hammingWeight x / 3
      have hk_range : k ∈ List.range (N / 3 + 1) := by
        simp only [List.mem_range]; omega
      have hw_eq : hammingWeight x = 3 * k := by omega
      refine ⟨k, hk_range, ?_⟩
      simp only [AC0pCircuit.eval_and, List.all_cons, List.all_nil, Bool.and_true,
        AC0pCircuit.eval_not, Bool.and_eq_true, Bool.not_eq_true']
      constructor
      · by_cases hk0 : k = 0
        · simp [hk0]
        · simp only [hk0, ↓reduceIte]
          rw [eval_restrict_threshFromMaj hm (by omega) (by omega) C hcomp x]
          simp [threshFn, hw_eq]
      · rw [eval_restrict_threshFromMaj hm (by omega) (by omega) C hcomp x]
        simp only [threshFn, decide_eq_false_iff_not, not_le]
        omega
  simp only [mod3Fn, modqFn]
  by_cases h : hammingWeight x % 3 = 0
  · have htrue : ((List.range (N / 3 + 1)).any (fun k =>
        (AC0pCircuit.and [if k = 0 then AC0pCircuit.const true
            else C.restrict (threshFromMajRestrict m N (3 * k)),
          AC0pCircuit.not (C.restrict (threshFromMajRestrict m N (3 * k + 1)))]).eval x)) = true :=
      hiff.mpr h
    rw [htrue]
    simp [h]
  · have hfalse : ((List.range (N / 3 + 1)).any (fun k =>
        (AC0pCircuit.and [if k = 0 then AC0pCircuit.const true
            else C.restrict (threshFromMajRestrict m N (3 * k)),
          AC0pCircuit.not (C.restrict (threshFromMajRestrict m N (3 * k + 1)))]).eval x)) = false := by
      cases hv : (List.range (N / 3 + 1)).any (fun k =>
          (AC0pCircuit.and [if k = 0 then AC0pCircuit.const true
              else C.restrict (threshFromMajRestrict m N (3 * k)),
            AC0pCircuit.not (C.restrict (threshFromMajRestrict m N (3 * k + 1)))]).eval x) with
      | false => rfl
      | true => exact absurd (hiff.mp hv) h
    rw [hfalse]
    simp [h]

theorem depth_mod3FromMajCircuit_le (m N : ℕ) (C : AC0pCircuit 2 m) :
    (mod3FromMajCircuit m N C).depth ≤ C.depth + 2 := by
  simp only [mod3FromMajCircuit, AC0pCircuit.depth_not, AC0pCircuit.depth]
  have hlist : AC0pCircuit.depthList ((List.range (N / 3 + 1)).map (fun k =>
      AC0pCircuit.and [if k = 0 then AC0pCircuit.const true
          else C.restrict (threshFromMajRestrict m N (3 * k)),
        AC0pCircuit.not (C.restrict (threshFromMajRestrict m N (3 * k + 1)))])) ≤ C.depth + 1 := by
    refine AC0pCircuit.depthList_le ?_
    intro c hc
    rcases List.mem_map.mp hc with ⟨k, _, rfl⟩
    simp only [AC0pCircuit.depth, AC0pCircuit.depthList]
    have h1 : (if k = 0 then (AC0pCircuit.const (q := 2) (n := N) true)
        else C.restrict (threshFromMajRestrict m N (3 * k))).depth ≤ C.depth := by
      split_ifs
      · simp
      · exact AC0pCircuit.depth_restrict_le _ C
    have h2 : (C.restrict (threshFromMajRestrict m N (3 * k + 1))).depth ≤ C.depth :=
      AC0pCircuit.depth_restrict_le _ C
    omega
  omega

theorem size_mod3FromMajCircuit_le (m N : ℕ) (C : AC0pCircuit 2 m) :
    (mod3FromMajCircuit m N C).size ≤ 2 + (N / 3 + 1) * (2 * C.size + 2) := by
  simp only [mod3FromMajCircuit, AC0pCircuit.size_not, AC0pCircuit.size_or, List.map_map,
    Function.comp_def]
  have hsum : ((List.range (N / 3 + 1)).map (fun k =>
      (AC0pCircuit.and [if k = 0 then AC0pCircuit.const true
          else C.restrict (threshFromMajRestrict m N (3 * k)),
        AC0pCircuit.not (C.restrict (threshFromMajRestrict m N (3 * k + 1)))]).size)).sum ≤
      (N / 3 + 1) * (2 * C.size + 2) := by
    have hterm : ∀ k ∈ List.range (N / 3 + 1),
        (AC0pCircuit.and [if k = 0 then AC0pCircuit.const true
            else C.restrict (threshFromMajRestrict m N (3 * k)),
          AC0pCircuit.not (C.restrict (threshFromMajRestrict m N (3 * k + 1)))]).size ≤
        2 * C.size + 2 := by
      intro k _
      simp only [AC0pCircuit.size_and, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, AC0pCircuit.size_not]
      have h1 : (if k = 0 then (AC0pCircuit.const (q := 2) (n := N) true)
          else C.restrict (threshFromMajRestrict m N (3 * k))).size ≤ C.size := by
        split_ifs
        · simp
        · exact AC0pCircuit.size_restrict_le _ C
      have h2 : (C.restrict (threshFromMajRestrict m N (3 * k + 1))).size ≤ C.size :=
        AC0pCircuit.size_restrict_le _ C
      omega
    calc
      _ ≤ ((List.range (N / 3 + 1)).map (fun _ => 2 * C.size + 2)).sum :=
        List.sum_le_sum (fun k hk => hterm k hk)
      _ = (N / 3 + 1) * (2 * C.size + 2) := by simp
  omega

/-- **FLAGSHIP THEOREM B2 (`MAJ_m ∉ AC⁰[2]` — Quantitative Exponential Bound):**
For every `m ≥ 2 * (n + 1)`, `1 ≤ n`, `1 ≤ ℓ`, and `C : AC0pCircuit 2 m` computing `majFn m`:
whenever `16 * (ℓ ^ (C.depth + 2)) ^ 2 ≤ n`,
**`2 ^ ℓ ≤ 16 * (2 + ((n + 1) / 3 + 1) * (2 * C.size + 2))`** (exponential size `2 ^ Ω(m ^ (1 / (2(d+2))))`). -/
theorem ac0_2_maj_exponential_lower_bound (ℓ : ℕ) (hℓ : 1 ≤ ℓ) {m n : ℕ}
    (hn : 1 ≤ n) (hm : 2 * (n + 1) ≤ m) (C : AC0pCircuit 2 m)
    (hcomp : ∀ y : Fin m → Bool, C.eval y = majFn m y)
    (hcond : 16 * (ℓ ^ (C.depth + 2)) ^ 2 ≤ n) :
    2 ^ ℓ ≤ 16 * (2 + ((n + 1) / 3 + 1) * (2 * C.size + 2)) := by
  let Cmod := mod3FromMajCircuit m (n + 1) C
  have hcomp_mod := eval_mod3FromMajCircuit m (n + 1) hm C hcomp
  have hdepth_mod := depth_mod3FromMajCircuit_le m (n + 1) C
  have hsize_mod := size_mod3FromMajCircuit_le m (n + 1) C
  have hcond_mod : 16 * (ℓ ^ Cmod.depth) ^ 2 ≤ n := by
    calc
      16 * (ℓ ^ Cmod.depth) ^ 2 ≤ 16 * (ℓ ^ (C.depth + 2)) ^ 2 :=
        Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (Nat.pow_le_pow_right hℓ hdepth_mod) 2)
      _ ≤ n := hcond
  have hbound := ac0_2_mod3_exponential_lower_bound ℓ hℓ hn Cmod hcomp_mod hcond_mod
  exact hbound.trans (Nat.mul_le_mul_left 16 hsize_mod)

/-- **`MAJ ∉ AC⁰[2]` (Complexity-Class Separation):**
For every constant depth `d` and polynomial degree `k`, there exists `M₀` such that for ALL
`m ≥ M₀`, every depth-`≤ d` `AC0pCircuit 2 m` computing `majFn m` has size `> m ^ k`. -/
theorem maj_not_in_ac0_2 (d k : ℕ) :
    ∃ M₀ : ℕ, ∀ m ≥ M₀, ∀ C : AC0pCircuit 2 m, C.depth ≤ d →
      (∀ y : Fin m → Bool, C.eval y = majFn m y) → m ^ k < C.size := by
  let d' := d + 2
  rcases exists_large_param_for_poly_bound 2 16 (2 * d') (256 * 5 ^ k) (k + 1) (by norm_num)
      (by norm_num) (by omega) with ⟨N₀, hN₀_pos, hN₀⟩
  refine ⟨max 4 (2 * (N₀ + 1)), fun m hm C hdepth hcomp => ?_⟩
  let n := m / 2 - 1
  have hm4 : 4 ≤ m := le_trans (le_max_left _ _) hm
  have hn_ge : N₀ ≤ n := by
    have : 2 * (N₀ + 1) ≤ m := le_trans (le_max_right _ _) hm
    omega
  have hn_pos : 1 ≤ n := le_trans hN₀_pos hn_ge
  have hm_ge : 2 * (n + 1) ≤ m := by omega
  have hm_le : m ≤ 5 * n := by omega
  rcases hN₀ n hn_ge with ⟨ℓ, hℓ_pos, hℓ_cond, hℓ_gt⟩
  have hcond_C : 16 * (ℓ ^ (C.depth + 2)) ^ 2 ≤ n := by
    calc
      16 * (ℓ ^ (C.depth + 2)) ^ 2 ≤ 16 * (ℓ ^ d') ^ 2 :=
        Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left
          (Nat.pow_le_pow_right hℓ_pos (by omega)) 2)
      _ = 16 * ℓ ^ (2 * d') := by rw [← pow_mul, mul_comm d' 2]
      _ ≤ n := hℓ_cond
  have hbound := ac0_2_maj_exponential_lower_bound ℓ hℓ_pos hn_pos hm_ge C hcomp hcond_C
  have hlin : 16 * (2 + ((n + 1) / 3 + 1) * (2 * C.size + 2)) ≤ 128 * n * (C.size + 1) := by
    have hdiv : (n + 1) / 3 + 1 ≤ 2 * n := by omega
    have h1 : ((n + 1) / 3 + 1) * (2 * C.size + 2) ≤ (2 * n) * (2 * C.size + 2) :=
      Nat.mul_le_mul_right _ hdiv
    nlinarith
  have hm_pow : m ^ k ≤ 5 ^ k * n ^ k := by
    calc
      m ^ k ≤ (5 * n) ^ k := Nat.pow_le_pow_left hm_le k
      _ = 5 ^ k * n ^ k := mul_pow 5 n k
  by_contra hle
  push Not at hle
  have hbad : 2 ^ ℓ ≤ 128 * n * (m ^ k + 1) :=
    hbound.trans (hlin.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hle 1)))
  have hle_two : m ^ k + 1 ≤ 2 * (5 ^ k * n ^ k) := by
    have hpos : 1 ≤ 5 ^ k * n ^ k := Nat.mul_pos (by positivity) (Nat.pow_pos hn_pos)
    omega
  have hupper : 128 * n * (m ^ k + 1) ≤ (256 * 5 ^ k) * n ^ (k + 1) := by
    calc
      128 * n * (m ^ k + 1) ≤ 128 * n * (2 * (5 ^ k * n ^ k)) := Nat.mul_le_mul_left _ hle_two
      _ = (256 * 5 ^ k) * n ^ (k + 1) := by rw [pow_succ]; ring
  omega

/-! ## Section 7: Pullbacks to `Mul_n`, `IntAdd_n`, `PopCount_n`, and `IntMul_N`

This section connects the pure-kernel Razborov–Smolensky exponential bounds directly to
`RhoFloor`'s arithmetic and multiplication benchmark suite, certifying the COMPLETE
constant-depth arithmetic classification:
- **7A (`Mul_n` — carryless `𝔽₂` polynomial multiplication):**
  - `Mul_n ∉ AC⁰[p]` for EVERY odd prime `p` (exponential lower bound `p ^ ℓ ≤ 8 * C.size`
    via middle bit `n - 1` at `y = all-1s`), while
  - `Mul_n ∈ AC⁰[2]` (explicit depth-`2`, linear-size `≤ n + 1` `AC0pCircuit 2 (n + n)` per bit).
- **7B (`IntAdd_n` — 2-operand binary integer addition):**
  - `IntAdd_n ∈ AC⁰` (honest carry-lookahead upper bound: explicit `MOD_q`-free `AC0Circuit`
    of constant depth `≤ 5` and quadratic size `≤ 16 * (n + 1) ^ 2` for every bit `k ≤ n`).
- **7C (`PopCount_n` — iterated addition / Hamming weight):**
  - `PopCount_n ∉ AC⁰[p]` for every odd prime `p` (via LSB bit `0` = `Parity_n`), AND
  - `PopCount_n ∉ AC⁰[2]` (via MSB bit `t - 1` at `m = 2 ^ t - 1` = `MAJ_m`).
- **7D (`IntMul_N` — binary integer multiplication):**
  - Spaced-block zero-carry gadget `A(x) = ∑ x_i 2^{i t}`, `B = ∑ 2^{j t}` extracts
    `PopCount_m(x)` into block `m - 1`, giving:
    - `IntMul_N ∉ AC⁰[p]` for every odd prime `p` (bit `(m - 1) * t` = `Parity_m`), AND
    - `IntMul_N ∉ AC⁰[2]` (bit `m * t - 1` = `MAJ_m` at `m = 2 ^ t - 1`, breaking `AC⁰[2]`
      EVEN WITH unbounded fan-in `XOR` gates!).
-/

/-! ### 7A. Carryless `𝔽₂` Polynomial Multiplication `Mul_n` -/

/-- Output bit `k` of carryless `𝔽₂` polynomial multiplication `(∑ x_i t^i)(∑ y_j t^j)`. -/
def polyMulBit (n k : ℕ) (x y : Fin n → Bool) : Bool :=
  decide ((Finset.univ.filter (fun p : Fin n × Fin n =>
    p.1.val + p.2.val = k ∧ x p.1 = true ∧ y p.2 = true)).card % 2 ≠ 0)

/-- Flat `2n`-input version of `polyMulBit n k` matching `AC0pCircuit q (n + n)`. -/
def mulFnBit (n k : ℕ) (z : Fin (n + n) → Bool) : Bool :=
  polyMulBit n k (fun i => z ⟨i.val, by omega⟩) (fun j => z ⟨n + j.val, by omega⟩)

/-- Middle bit `n - 1` of `Mul_n` at `y = all-1s` equals `Parity_n(x)`. -/
theorem polyMulBit_middle_all_ones {n : ℕ} (hn : 1 ≤ n) (x : Fin n → Bool) :
    polyMulBit n (n - 1) x (fun _ => true) = parityFn n x := by
  have hcard :
      (Finset.univ.filter (fun p : Fin n × Fin n =>
        p.1.val + p.2.val = n - 1 ∧ x p.1 = true ∧ (true : Bool) = true)).card =
      hammingWeight x := by
    rw [hammingWeight]
    symm
    refine Finset.card_bij (fun i _ => (i, ⟨n - 1 - i.val, by omega⟩)) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact ⟨by omega, hi, trivial⟩
    · intro i₁ _ i₂ _ h
      exact (Prod.mk.inj h).1
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨p.1, by simp [hp.2.1], ?_⟩
      ext
      · rfl
      · simp; omega
  simp only [polyMulBit, parityFn, modqFn]
  exact congrArg (fun k => decide (k % 2 ≠ 0)) hcard

/-- Restriction fixing the second operand `y` of `Mul_n` to `all-1s` while leaving `x` free. -/
def mulMiddleRestrict (n : ℕ) : Fin (n + n) → Fin n ⊕ Bool :=
  fun idx => if h : idx.val < n then Sum.inl ⟨idx.val, h⟩ else Sum.inr true

theorem mulFnBit_applyRestrict_middle {n : ℕ} (hn : 1 ≤ n) (x : Fin n → Bool) :
    mulFnBit n (n - 1) (AC0pCircuit.applyRestrict (mulMiddleRestrict n) x) = parityFn n x := by
  have h1 : (fun i : Fin n =>
      AC0pCircuit.applyRestrict (mulMiddleRestrict n) x ⟨i.val, by omega⟩) = x := by
    funext i
    simp [AC0pCircuit.applyRestrict, mulMiddleRestrict, i.isLt]
  have h2 : (fun j : Fin n =>
      AC0pCircuit.applyRestrict (mulMiddleRestrict n) x ⟨n + j.val, by omega⟩) =
      (fun _ => true) := by
    funext j
    have hge : ¬ (n + j.val < n) := by omega
    simp [AC0pCircuit.applyRestrict, mulMiddleRestrict, hge]
  simp only [mulFnBit, h1, h2]
  exact polyMulBit_middle_all_ones hn x

/-- **FLAGSHIP PULLBACK C1 (`Mul_n ∉ AC⁰[p]` — Quantitative Exponential Bound):**
For every odd prime `p`, `1 ≤ n`, `1 ≤ ℓ`, and `C : AC0pCircuit p (n + n)` computing the
middle bit `n - 1` of carryless `𝔽₂` polynomial multiplication `Mul_n`:
whenever `16 * (((p - 1) * ℓ) ^ C.depth) ^ 2 ≤ n`, we have **`p ^ ℓ ≤ 8 * C.size`**. -/
theorem ac0p_mul_middle_exponential_lower_bound (p ℓ : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (hℓ : 1 ≤ ℓ) {n : ℕ} (hn : 1 ≤ n) (C : AC0pCircuit p (n + n))
    (hcomp : ∀ z : Fin (n + n) → Bool, C.eval z = mulFnBit n (n - 1) z)
    (hcond : 16 * (((p - 1) * ℓ) ^ C.depth) ^ 2 ≤ n) :
    p ^ ℓ ≤ 8 * C.size := by
  let C' := C.restrict (mulMiddleRestrict n)
  have hcomp' : ∀ x : Fin n → Bool, C'.eval x = parityFn n x := by
    intro x
    rw [AC0pCircuit.eval_restrict, hcomp, mulFnBit_applyRestrict_middle hn x]
  have hdepth' : C'.depth ≤ C.depth := AC0pCircuit.depth_restrict_le _ C
  have hsize' : C'.size ≤ C.size := AC0pCircuit.size_restrict_le _ C
  have hp_ge2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hbase_pos : 1 ≤ (p - 1) * ℓ := Nat.mul_pos (by omega) hℓ
  have hcond' : 16 * (((p - 1) * ℓ) ^ C'.depth) ^ 2 ≤ n := by
    calc
      16 * (((p - 1) * ℓ) ^ C'.depth) ^ 2
          ≤ 16 * (((p - 1) * ℓ) ^ C.depth) ^ 2 :=
        Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (Nat.pow_le_pow_right hbase_pos hdepth') 2)
      _ ≤ n := hcond
  exact (ac0p_parity_exponential_lower_bound p ℓ hp hℓ hn C' hcomp' hcond').trans
    (Nat.mul_le_mul_left 8 hsize')

/-- **`Mul_n ∉ AC⁰[p]` (Complexity-Class Separation for Every Odd Prime `p`):**
For every odd prime `p`, constant depth `d`, and polynomial degree `k`, there exists `N₀` such
that for ALL `n ≥ N₀`, every depth-`≤ d` `AC0pCircuit p (n + n)` computing bit `n - 1` of
`Mul_n` has size `> n ^ k`. -/
theorem mul_n_not_in_ac0p (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (d k : ℕ) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ C : AC0pCircuit p (n + n), C.depth ≤ d →
      (∀ z : Fin (n + n) → Bool, C.eval z = mulFnBit n (n - 1) z) → n ^ k < C.size := by
  rcases parity_not_in_ac0p p hp d k with ⟨N₀, hN₀⟩
  refine ⟨max 1 N₀, fun n hn C hdepth hcomp => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hn0 : N₀ ≤ n := le_trans (le_max_right _ _) hn
  let C' := C.restrict (mulMiddleRestrict n)
  have hlt : n ^ k < C'.size := hN₀ n hn0 C'
    ((AC0pCircuit.depth_restrict_le _ C).trans hdepth)
    (fun x => by rw [AC0pCircuit.eval_restrict, hcomp, mulFnBit_applyRestrict_middle hn1 x])
  exact lt_of_lt_of_le hlt (AC0pCircuit.size_restrict_le _ C)

/-- Exact helper for counting `true` outputs after `filterMap` + `map`. -/
private theorem count_true_map_filterMap {α β : Type*} (l : List α) (f : α → Option β)
    (g : β → Bool) :
    ((l.filterMap f).map g).count true =
      (l.filter (fun a => match f a with | some b => g b | none => false)).length := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    cases hf : f a with
    | none =>
      simp only [List.filterMap_cons, hf, List.filter_cons, Bool.false_eq_true, ↓reduceIte]
      exact ih
    | some b =>
      simp only [List.filterMap_cons, hf, List.map_cons, List.filter_cons]
      cases hg : g b with
      | false =>
        simp [ih]
      | true =>
        simp only [List.count_cons, beq_self_eq_true, ↓reduceIte, List.length_cons]
        omega

/-- Term generator for the explicit depth-2 `AC⁰[2]` circuit computing `mulFnBit n k`. -/
def mulBitAC02Term (n k : ℕ) (i : Fin n) : Option (AC0pCircuit 2 (n + n)) :=
  if h : i.val ≤ k ∧ k - i.val < n then
    some (AC0pCircuit.and [AC0pCircuit.var ⟨i.val, by omega⟩,
      AC0pCircuit.var ⟨n + (k - i.val), by omega⟩])
  else
    none

/-- Explicit depth-`≤ 2`, size-`≤ n + 1` `AC⁰[2]` circuit computing bit `k` of `Mul_n`
(`MOD_2` of `AND`s), witnessing the sharp contrast `Mul_n ∈ AC⁰[2]` vs `Mul_n ∉ AC⁰[p]` (`p ≠ 2`). -/
def mulBitAC02Circuit (n k : ℕ) : AC0pCircuit 2 (n + n) :=
  AC0pCircuit.modq ((List.finRange n).filterMap (mulBitAC02Term n k))

/-- **SHARP CONTRAST (`Mul_n ∈ AC⁰[2]`):**
Every output bit `k` of `Mul_n` is computed EXACTLY by `mulBitAC02Circuit n k` in depth `≤ 2`
and linear size `≤ n + 1`. -/
theorem mul_n_in_ac0_2 (n k : ℕ) :
    (∀ z : Fin (n + n) → Bool, (mulBitAC02Circuit n k).eval z = mulFnBit n k z) ∧
    (mulBitAC02Circuit n k).depth ≤ 2 ∧
    (mulBitAC02Circuit n k).size ≤ n + 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro z
    simp only [mulBitAC02Circuit, AC0pCircuit.eval_modq, modqBool, mulFnBit, polyMulBit]
    congr 1
    rw [count_true_map_filterMap]
    have hnodup : ((List.finRange n).filter (fun a =>
        match mulBitAC02Term n k a with | some b => b.eval z | none => false)).Nodup :=
      (List.nodup_finRange n).filter _
    have hlen_card : ((List.finRange n).filter (fun a =>
        match mulBitAC02Term n k a with | some b => b.eval z | none => false)).length =
        (Finset.univ.filter (fun i : Fin n =>
          ∃ h : i.val ≤ k ∧ k - i.val < n,
            z ⟨i.val, by omega⟩ = true ∧ z ⟨n + (k - i.val), by omega⟩ = true)).card := by
      rw [← List.toFinset_card_of_nodup hnodup]
      congr 1
      ext i
      simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
        Finset.mem_filter, Finset.mem_univ]
      unfold mulBitAC02Term
      split_ifs with h
      · simp only [AC0pCircuit.eval_and, List.all_cons, List.all_nil, Bool.and_true,
          AC0pCircuit.eval_var, Bool.and_eq_true]
        exact ⟨fun hz => ⟨h, hz.1, hz.2⟩, fun ⟨_, hz1, hz2⟩ => ⟨hz1, hz2⟩⟩
      · simp only [false_iff]
        rintro ⟨h', _, _⟩
        exact h h'
    have hcard_eq :
        ((List.finRange n).filter (fun a =>
          match mulBitAC02Term n k a with | some b => b.eval z | none => false)).length =
        (Finset.univ.filter (fun p : Fin n × Fin n =>
          p.1.val + p.2.val = k ∧ z ⟨p.1.val, by omega⟩ = true ∧
            z ⟨n + p.2.val, by omega⟩ = true)).card := by
      rw [hlen_card]
      refine Finset.card_bij (fun i hi =>
          (i, ⟨k - i.val, (Finset.mem_filter.mp hi).2.choose.2⟩)) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        rcases hi with ⟨h, hz1, hz2⟩
        exact ⟨by omega, hz1, hz2⟩
      · intro i₁ _ i₂ _ h
        exact (Prod.mk.inj h).1
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have h1 : p.1.val ≤ k := by omega
        have h2 : k - p.1.val < n := by omega
        have hp2 : p.2 = ⟨k - p.1.val, h2⟩ := Fin.ext (by simp; omega)
        refine ⟨p.1, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨⟨h1, h2⟩, hp.2.1, ?_⟩
          simpa [hp2] using hp.2.2
        · ext
          · rfl
          · simp; omega
    convert congrArg (fun c => c % 2 ≠ 0) hcard_eq
    rename_i a
    cases mulBitAC02Term n k a <;> rfl
  · simp only [mulBitAC02Circuit, AC0pCircuit.depth]
    have hdl : AC0pCircuit.depthList ((List.finRange n).filterMap (mulBitAC02Term n k)) ≤ 1 := by
      refine AC0pCircuit.depthList_le ?_
      intro c hc
      rcases List.mem_filterMap.mp hc with ⟨i, _, hi⟩
      unfold mulBitAC02Term at hi
      split_ifs at hi with h
      cases hi
      simp [AC0pCircuit.depth, AC0pCircuit.depthList]
    omega
  · simp only [mulBitAC02Circuit, AC0pCircuit.size_modq]
    have hterm : ∀ c ∈ (List.finRange n).filterMap (mulBitAC02Term n k), c.size ≤ 1 := by
      intro c hc
      rcases List.mem_filterMap.mp hc with ⟨i, _, hi⟩
      unfold mulBitAC02Term at hi
      split_ifs at hi with h
      cases hi
      simp [AC0pCircuit.size, AC0pCircuit.sizeList]
    have hsum : (((List.finRange n).filterMap (mulBitAC02Term n k)).map AC0pCircuit.size).sum ≤
        ((List.finRange n).filterMap (mulBitAC02Term n k)).length := by
      calc
        _ ≤ (((List.finRange n).filterMap (mulBitAC02Term n k)).map (fun _ => 1)).sum :=
          List.sum_le_sum (fun c hc => hterm c hc)
        _ = ((List.finRange n).filterMap (mulBitAC02Term n k)).length := by simp
    have hlen : ((List.finRange n).filterMap (mulBitAC02Term n k)).length ≤ n := by
      calc
        _ ≤ (List.finRange n).length := List.length_filterMap_le _ _
        _ = n := List.length_finRange
    omega

/-! ### 7B. Binary Integer Addition `IntAdd_n ∈ AC⁰` (Explicit Carry-Lookahead Adder) -/

/-- Natural number encoded by a little-endian `n`-bit Boolean vector `∑ x_i 2^i`. -/
def bitsToNat {n : ℕ} (x : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, if x i then 2 ^ i.val else 0

/-- Bit `i` of `x : Fin n → Bool`, zero-padded for `i ≥ n`. -/
def bitAt {n : ℕ} (x : Fin n → Bool) (i : ℕ) : Bool :=
  if h : i < n then x ⟨i, h⟩ else false

/-- Low-`k`-bit prefix integer value `∑_{i < k} bitAt x i * 2^i`. -/
def prefixVal {n : ℕ} (x : Fin n → Bool) (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, if bitAt x i then 2 ^ i else 0

theorem prefixVal_zero {n : ℕ} (x : Fin n → Bool) : prefixVal x 0 = 0 := rfl

theorem prefixVal_succ {n : ℕ} (x : Fin n → Bool) (k : ℕ) :
    prefixVal x (k + 1) = prefixVal x k + if bitAt x k then 2 ^ k else 0 := by
  simp [prefixVal, Finset.sum_range_succ]

theorem prefixVal_lt_pow {n : ℕ} (x : Fin n → Bool) (k : ℕ) : prefixVal x k < 2 ^ k := by
  induction k with
  | zero => simp [prefixVal]
  | succ k ih =>
    rw [prefixVal_succ, pow_succ]
    cases bitAt x k <;> simp <;> omega

theorem prefixVal_full {n : ℕ} (x : Fin n → Bool) : prefixVal x n = bitsToNat x := by
  rw [prefixVal, bitsToNat]
  symm
  refine Finset.sum_nbij (fun i : Fin n => i.val) ?_ ?_ ?_ ?_
  · intro i _; exact Finset.mem_range.mpr i.isLt
  · intro i₁ _ i₂ _ h; exact Fin.ext h
  · intro j hj
    have hj' : j < n := Finset.mem_range.mp hj
    exact ⟨⟨j, hj'⟩, Finset.mem_univ _, rfl⟩
  · intro i _
    simp [bitAt, i.isLt]

theorem prefixVal_split {n : ℕ} (x : Fin n → Bool) {k m : ℕ} (hkm : k ≤ m) :
    prefixVal x m = prefixVal x k +
      2 ^ k * (∑ j ∈ Finset.range (m - k), if bitAt x (k + j) then 2 ^ j else 0) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hkm
  clear hkm
  rw [Nat.add_sub_cancel_left]
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← Nat.add_assoc, prefixVal_succ, ih, Finset.sum_range_succ, mul_add]
    have hterm : 2 ^ k * (if bitAt x (k + r) then 2 ^ r else 0) =
        if bitAt x (k + r) then 2 ^ (k + r) else 0 := by
      cases bitAt x (k + r) <;> simp [pow_add]
    omega

/-- Bit `k` of binary integer sum `bitsToNat a + bitsToNat b`. -/
def intAddBit (n k : ℕ) (a b : Fin n → Bool) : Bool :=
  decide (((bitsToNat a + bitsToNat b) / 2 ^ k) % 2 ≠ 0)

/-- Flat `2n`-input version of `intAddBit n k`. -/
def intAddFnBit (n k : ℕ) (z : Fin (n + n) → Bool) : Bool :=
  intAddBit n k (fun i => z ⟨i.val, by omega⟩) (fun j => z ⟨n + j.val, by omega⟩)

/-- Carry-lookahead Boolean predicate: carry into bit `k` of `a + b`. -/
def carryLookaheadBool {n : ℕ} (a b : Fin n → Bool) (k : ℕ) : Bool :=
  (List.range k).any (fun i =>
    (bitAt a i && bitAt b i) &&
    ((List.range (k - i - 1)).all (fun t => bitAt a (i + 1 + t) || bitAt b (i + 1 + t))))

theorem carryLookaheadBool_succ {n : ℕ} (a b : Fin n → Bool) (k : ℕ) :
    carryLookaheadBool a b (k + 1) =
      ((bitAt a k && bitAt b k) ||
        ((bitAt a k || bitAt b k) && carryLookaheadBool a b k)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [carryLookaheadBool, List.any_eq_true, List.mem_range, List.all_eq_true,
    Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨i, hi, ⟨ha, hb⟩, hprop⟩
    by_cases hik : i = k
    · subst hik; exact Or.inl ⟨ha, hb⟩
    · have hik_lt : i < k := by omega
      refine Or.inr ⟨?_, ⟨i, hik_lt, ⟨ha, hb⟩, fun t ht => ?_⟩⟩
      · have hlast := hprop (k - i - 1) (by omega)
        have heq : i + 1 + (k - i - 1) = k := by omega
        simpa [heq] using hlast
      · exact hprop t (by omega)
  · rintro (⟨ha, hb⟩ | ⟨hpk, ⟨i, hi, ⟨ha, hb⟩, hprop⟩⟩)
    · refine ⟨k, by omega, ⟨ha, hb⟩, fun t ht => by omega⟩
    · refine ⟨i, by omega, ⟨ha, hb⟩, fun t ht => ?_⟩
      by_cases hlast : t = k - i - 1
      · subst hlast
        have heq : i + 1 + (k - i - 1) = k := by omega
        simpa [heq] using hpk
      · exact hprop t (by omega)

theorem prefixVal_add_div_pow {n : ℕ} (a b : Fin n → Bool) (k : ℕ) :
    (prefixVal a k + prefixVal b k) / 2 ^ k = if carryLookaheadBool a b k then 1 else 0 := by
  induction k with
  | zero => simp [prefixVal, carryLookaheadBool]
  | succ k ih =>
    rw [prefixVal_succ, prefixVal_succ, carryLookaheadBool_succ]
    have hlt_a := prefixVal_lt_pow a k
    have hlt_b := prefixVal_lt_pow b k
    have hpow_pos : 0 < 2 ^ k := by positivity
    have hsplit : (prefixVal a k + (if bitAt a k then 2 ^ k else 0)) +
        (prefixVal b k + (if bitAt b k then 2 ^ k else 0)) =
        (prefixVal a k + prefixVal b k) +
          ((if bitAt a k then 1 else 0) + (if bitAt b k then 1 else 0)) * 2 ^ k := by
      cases bitAt a k <;> cases bitAt b k <;> simp <;> ring
    rw [hsplit, pow_succ, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ hpow_pos, ih]
    cases bitAt a k <;> cases bitAt b k <;> cases carryLookaheadBool a b k <;> decide

theorem intAddBit_eq_xor3 {n k : ℕ} (hk : k ≤ n) (a b : Fin n → Bool) :
    intAddBit n k a b =
      xor (xor (bitAt a k) (bitAt b k)) (carryLookaheadBool a b k) := by
  simp only [intAddBit]
  rw [← prefixVal_full a, ← prefixVal_full b, prefixVal_split a hk, prefixVal_split b hk]
  have hpow_pos : 0 < 2 ^ k := by positivity
  set ha := ∑ j ∈ Finset.range (n - k), if bitAt a (k + j) then 2 ^ j else 0
  set hb := ∑ j ∈ Finset.range (n - k), if bitAt b (k + j) then 2 ^ j else 0
  have hrearr : (prefixVal a k + 2 ^ k * ha) + (prefixVal b k + 2 ^ k * hb) =
      (prefixVal a k + prefixVal b k) + (ha + hb) * 2 ^ k := by ring
  rw [hrearr, Nat.add_mul_div_right _ _ hpow_pos, prefixVal_add_div_pow]
  have ha_mod : ha % 2 = if bitAt a k then 1 else 0 := by
    by_cases hkn : k < n
    · have hsub : n - k = (n - k - 1) + 1 := by omega
      have hha : ha = (if bitAt a k then 1 else 0) +
          2 * (∑ j ∈ Finset.range (n - k - 1), if bitAt a (k + 1 + j) then 2 ^ j else 0) := by
        change (∑ j ∈ Finset.range (n - k), if bitAt a (k + j) then 2 ^ j else 0) = _
        conv_lhs => rw [hsub, Finset.sum_range_succ']
        simp only [add_zero, pow_zero]
        have hstep : ∀ j ∈ Finset.range (n - k - 1),
            (if bitAt a (k + (j + 1)) then 2 ^ (j + 1) else 0) =
            2 * (if bitAt a (k + 1 + j) then 2 ^ j else 0) := by
          intro j _
          have heq : k + (j + 1) = k + 1 + j := by omega
          rw [heq]
          cases bitAt a (k + 1 + j) <;> simp [pow_succ, mul_comm]
        rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum]
        omega
      rw [hha]
      cases bitAt a k <;> simp
    · have hsub : n - k = 0 := by omega
      have hba : bitAt a k = false := by simp [bitAt, hkn]
      have hha0 : ha = 0 := by
        change (∑ j ∈ Finset.range (n - k), if bitAt a (k + j) then 2 ^ j else 0) = 0
        rw [hsub]; simp
      rw [hha0, hba]; rfl
  have hb_mod : hb % 2 = if bitAt b k then 1 else 0 := by
    by_cases hkn : k < n
    · have hsub : n - k = (n - k - 1) + 1 := by omega
      have hhb : hb = (if bitAt b k then 1 else 0) +
          2 * (∑ j ∈ Finset.range (n - k - 1), if bitAt b (k + 1 + j) then 2 ^ j else 0) := by
        change (∑ j ∈ Finset.range (n - k), if bitAt b (k + j) then 2 ^ j else 0) = _
        conv_lhs => rw [hsub, Finset.sum_range_succ']
        simp only [add_zero, pow_zero]
        have hstep : ∀ j ∈ Finset.range (n - k - 1),
            (if bitAt b (k + (j + 1)) then 2 ^ (j + 1) else 0) =
            2 * (if bitAt b (k + 1 + j) then 2 ^ j else 0) := by
          intro j _
          have heq : k + (j + 1) = k + 1 + j := by omega
          rw [heq]
          cases bitAt b (k + 1 + j) <;> simp [pow_succ, mul_comm]
        rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum]
        omega
      rw [hhb]
      cases bitAt b k <;> simp
    · have hsub : n - k = 0 := by omega
      have hbb : bitAt b k = false := by simp [bitAt, hkn]
      have hhb0 : hb = 0 := by
        change (∑ j ∈ Finset.range (n - k), if bitAt b (k + j) then 2 ^ j else 0) = 0
        rw [hsub]; simp
      rw [hhb0, hbb]; rfl
  have hmod_sum : ((if carryLookaheadBool a b k then 1 else 0) + (ha + hb)) % 2 =
      ((if carryLookaheadBool a b k then 1 else 0) + (ha % 2 + hb % 2)) % 2 := by omega
  rw [hmod_sum, ha_mod, hb_mod]
  cases bitAt a k <;> cases bitAt b k <;> cases carryLookaheadBool a b k <;> decide

/-- Helper leaf widgets for `AC0Circuit (n + n)`. -/
def varA (n i : ℕ) : AC0Circuit (n + n) :=
  if h : i < n then AC0Circuit.var ⟨i, by omega⟩ else AC0Circuit.const false

def varB (n i : ℕ) : AC0Circuit (n + n) :=
  if h : i < n then AC0Circuit.var ⟨n + i, by omega⟩ else AC0Circuit.const false

theorem eval_varA (n i : ℕ) (z : Fin (n + n) → Bool) :
    (varA n i).eval z = bitAt (fun idx : Fin n => z ⟨idx.val, by omega⟩) i := by
  unfold varA bitAt
  split_ifs <;> rfl

theorem eval_varB (n i : ℕ) (z : Fin (n + n) → Bool) :
    (varB n i).eval z = bitAt (fun idx : Fin n => z ⟨n + idx.val, by omega⟩) i := by
  unfold varB bitAt
  split_ifs <;> rfl

theorem depth_varA (n i : ℕ) : (varA n i).depth = 0 := by
  unfold varA; split_ifs <;> rfl

theorem depth_varB (n i : ℕ) : (varB n i).depth = 0 := by
  unfold varB; split_ifs <;> rfl

theorem size_varA (n i : ℕ) : (varA n i).size = 0 := by
  unfold varA; split_ifs <;> rfl

theorem size_varB (n i : ℕ) : (varB n i).size = 0 := by
  unfold varB; split_ifs <;> rfl

/-- Depth-`≤ 3`, quadratic-size `AC⁰` carry-lookahead circuit for carry into bit `k`. -/
def carryAC0Circuit (n k : ℕ) : AC0Circuit (n + n) :=
  AC0Circuit.or ((List.range k).map (fun i =>
    AC0Circuit.and (varA n i :: varB n i ::
      ((List.range (k - i - 1)).map (fun t =>
        AC0Circuit.or [varA n (i + 1 + t), varB n (i + 1 + t)])))))

/-- Constant-depth 3-input XOR gadget in `AC⁰` (4-term DNF, depth `+2`). -/
def xor3AC0Circuit {m : ℕ} (c₁ c₂ c₃ : AC0Circuit m) : AC0Circuit m :=
  AC0Circuit.or [
    AC0Circuit.and [c₁, .not c₂, .not c₃],
    AC0Circuit.and [.not c₁, c₂, .not c₃],
    AC0Circuit.and [.not c₁, .not c₂, c₃],
    AC0Circuit.and [c₁, c₂, c₃]
  ]

/-- Explicit constant-depth (`≤ 5`), quadratic-size (`≤ 16 * (n + 1)^2`) `AC⁰` carry-lookahead
circuit computing output bit `k` of `n`-bit binary integer addition `IntAdd_n`. -/
def intAddAC0Circuit (n k : ℕ) : AC0Circuit (n + n) :=
  xor3AC0Circuit (varA n k) (varB n k) (carryAC0Circuit n k)

private theorem ac0_eval_or {m : ℕ} (cs : List (AC0Circuit m)) (x : Fin m → Bool) :
    (AC0Circuit.or cs).eval x = cs.any (fun c => c.eval x) := by
  simp [AC0Circuit.eval, AC0Circuit.evalList_eq_map, List.any_map]

private theorem ac0_eval_and {m : ℕ} (cs : List (AC0Circuit m)) (x : Fin m → Bool) :
    (AC0Circuit.and cs).eval x = cs.all (fun c => c.eval x) := by
  simp [AC0Circuit.eval, AC0Circuit.evalList_eq_map, List.all_map]

private theorem ac0_sizeList_eq_sum {m : ℕ} (cs : List (AC0Circuit m)) :
    AC0Circuit.sizeList cs = (cs.map AC0Circuit.size).sum := by
  induction cs with
  | nil => rfl
  | cons c tl ih => simp [AC0Circuit.sizeList, ih]

private theorem ac0_depthList_le {m : ℕ} {cs : List (AC0Circuit m)} {B : ℕ}
    (h : ∀ c ∈ cs, c.depth ≤ B) : AC0Circuit.depthList cs ≤ B := by
  induction cs with
  | nil => simp [AC0Circuit.depthList]
  | cons c tl ih =>
    simp only [AC0Circuit.depthList]
    exact max_le (h c (by simp)) (ih (fun a ha => h a (by simp [ha])))

theorem eval_carryAC0Circuit (n k : ℕ) (z : Fin (n + n) → Bool) :
    (carryAC0Circuit n k).eval z =
      carryLookaheadBool
        (fun idx : Fin n => z ⟨idx.val, by omega⟩)
        (fun idx : Fin n => z ⟨n + idx.val, by omega⟩) k := by
  simp only [carryAC0Circuit, carryLookaheadBool, ac0_eval_or, List.any_map, Function.comp_def]
  congr 1
  funext i
  simp only [ac0_eval_and, List.all_cons, eval_varA, eval_varB, List.all_map, Function.comp_def,
    Bool.and_assoc]
  congr 2
  congr 1
  funext t
  simp [ac0_eval_or, eval_varA, eval_varB]

theorem depth_carryAC0Circuit_le (n k : ℕ) : (carryAC0Circuit n k).depth ≤ 3 := by
  simp only [carryAC0Circuit, AC0Circuit.depth]
  have h1 : AC0Circuit.depthList ((List.range k).map (fun i =>
      AC0Circuit.and (varA n i :: varB n i ::
        ((List.range (k - i - 1)).map (fun t =>
          AC0Circuit.or [varA n (i + 1 + t), varB n (i + 1 + t)]))))) ≤ 2 := by
    refine ac0_depthList_le ?_
    intro c hc
    rcases List.mem_map.mp hc with ⟨i, _, rfl⟩
    simp only [AC0Circuit.depth, AC0Circuit.depthList, depth_varA, depth_varB, Nat.zero_max]
    have h2 : AC0Circuit.depthList ((List.range (k - i - 1)).map (fun t =>
        AC0Circuit.or [varA n (i + 1 + t), varB n (i + 1 + t)])) ≤ 1 := by
      refine ac0_depthList_le ?_
      intro c' hc'
      rcases List.mem_map.mp hc' with ⟨t, _, rfl⟩
      simp [AC0Circuit.depth, AC0Circuit.depthList, depth_varA, depth_varB]
    omega
  omega

theorem size_carryAC0Circuit_le (n k : ℕ) : (carryAC0Circuit n k).size ≤ 1 + k * (k + 1) := by
  let f : ℕ → AC0Circuit (n + n) := fun i =>
    AC0Circuit.and (varA n i :: varB n i ::
      ((List.range (k - i - 1)).map (fun t =>
        AC0Circuit.or [varA n (i + 1 + t), varB n (i + 1 + t)])))
  have hterm : ∀ i ∈ List.range k, (f i).size ≤ k + 1 := by
    intro i hi
    simp only [List.mem_range] at hi
    let g : ℕ → AC0Circuit (n + n) := fun t =>
      AC0Circuit.or [varA n (i + 1 + t), varB n (i + 1 + t)]
    have hg : ∀ t ∈ List.range (k - i - 1), (g t).size = 1 := by
      intro t _
      simp [g, AC0Circuit.size, AC0Circuit.sizeList, size_varA, size_varB]
    have hsum_inner : ((List.range (k - i - 1)).map (fun t => (g t).size)).sum = k - i - 1 := by
      rw [List.map_congr_left hg]
      simp
    have hfi : (f i).size = 1 + ((List.range (k - i - 1)).map (fun t => (g t).size)).sum := by
      simp [f, g, AC0Circuit.size, ac0_sizeList_eq_sum, size_varA, size_varB, List.map_map,
        Function.comp_def]
    omega
  have hsum : ((List.range k).map (fun i => (f i).size)).sum ≤ k * (k + 1) := by
    calc
      _ ≤ ((List.range k).map (fun _ => k + 1)).sum := List.sum_le_sum hterm
      _ = k * (k + 1) := by simp
  have hcarry : (carryAC0Circuit n k).size = 1 + ((List.range k).map (fun i => (f i).size)).sum := by
    simp [carryAC0Circuit, f, AC0Circuit.size, ac0_sizeList_eq_sum, List.map_map, Function.comp_def]
  omega

theorem eval_xor3AC0Circuit {m : ℕ} (c₁ c₂ c₃ : AC0Circuit m) (x : Fin m → Bool) :
    (xor3AC0Circuit c₁ c₂ c₃).eval x = xor (xor (c₁.eval x) (c₂.eval x)) (c₃.eval x) := by
  simp only [xor3AC0Circuit, AC0Circuit.eval, AC0Circuit.evalList, List.any_cons, List.any_nil,
    List.all_cons, List.all_nil, id_eq, Bool.or_false, Bool.and_true]
  cases c₁.eval x <;> cases c₂.eval x <;> cases c₃.eval x <;> decide

/-- **HONEST CLASSIFICATION THEOREM (`IntAdd_n ∈ AC⁰`):**
2-operand `n`-bit binary integer addition IS in `AC⁰` (via carry-lookahead): for every `n` and
every output bit `k ≤ n`, `intAddAC0Circuit n k` is a `MOD_q`-free `AC⁰` circuit of constant
depth `≤ 5` and quadratic size `≤ 16 * (n + 1) ^ 2` computing `intAddFnBit n k` exactly. -/
theorem intAdd_in_ac0 (n k : ℕ) (hk : k ≤ n) :
    (∀ z : Fin (n + n) → Bool, (intAddAC0Circuit n k).eval z = intAddFnBit n k z) ∧
    (intAddAC0Circuit n k).depth ≤ 5 ∧
    (intAddAC0Circuit n k).size ≤ 16 * (n + 1) ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro z
    simp only [intAddAC0Circuit, eval_xor3AC0Circuit, eval_varA, eval_varB,
      eval_carryAC0Circuit, intAddFnBit]
    exact (intAddBit_eq_xor3 hk _ _).symm
  · have hc := depth_carryAC0Circuit_le n k
    simp only [intAddAC0Circuit, xor3AC0Circuit, AC0Circuit.depth, AC0Circuit.depthList,
      depth_varA, depth_varB]
    omega
  · have hc := size_carryAC0Circuit_le n k
    have hk_le : k * (k + 1) ≤ n * (n + 1) :=
      Nat.mul_le_mul hk (Nat.add_le_add_right hk 1)
    simp only [intAddAC0Circuit, xor3AC0Circuit, AC0Circuit.size, AC0Circuit.sizeList,
      size_varA, size_varB]
    nlinarith

/-! ### 7C. Iterated Addition / `PopCount_n` (`PopCount_n ∉ AC⁰[p]` & `PopCount_n ∉ AC⁰[2]`) -/

/-- Bit `j` of the binary representation of `hammingWeight x` (`PopCount_n`). -/
def popCountBit (n j : ℕ) (x : Fin n → Bool) : Bool :=
  decide (((hammingWeight x) / 2 ^ j) % 2 ≠ 0)

theorem popCountBit_zero (n : ℕ) (x : Fin n → Bool) :
    popCountBit n 0 x = parityFn n x := by
  simp [popCountBit, parityFn, modqFn]

theorem popCountBit_msb_eq_maj {t : ℕ} (ht : 1 ≤ t) (x : Fin (2 ^ t - 1) → Bool) :
    popCountBit (2 ^ t - 1) (t - 1) x = majFn (2 ^ t - 1) x := by
  simp only [popCountBit, majFn]
  have hw_le : hammingWeight x ≤ 2 ^ t - 1 := by
    calc
      hammingWeight x ≤ Fintype.card (Fin (2 ^ t - 1)) := Finset.card_le_univ _
      _ = 2 ^ t - 1 := Fintype.card_fin _
  have hpow : 2 ^ t = 2 * 2 ^ (t - 1) := by
    have ht1 : t = (t - 1) + 1 := by omega
    conv_lhs => rw [ht1, pow_succ, mul_comm]
  have hpos : 0 < 2 ^ (t - 1) := by positivity
  by_cases hge : 2 ^ (t - 1) ≤ hammingWeight x
  · have hdiv : hammingWeight x / 2 ^ (t - 1) = 1 := by
      have h1 : 1 ≤ hammingWeight x / 2 ^ (t - 1) :=
        (Nat.le_div_iff_mul_le hpos).mpr (by omega)
      have h2 : hammingWeight x / 2 ^ (t - 1) < 2 :=
        (Nat.div_lt_iff_lt_mul hpos).mpr (by omega)
      omega
    have hmaj : (2 ^ t - 1) / 2 < hammingWeight x := by omega
    simp [hdiv, hmaj]
  · have hdiv : hammingWeight x / 2 ^ (t - 1) = 0 := Nat.div_eq_of_lt (by omega)
    have hmaj : ¬ ((2 ^ t - 1) / 2 < hammingWeight x) := by omega
    simp [hdiv, hmaj]

/-- **`PopCount_n ∉ AC⁰[p]` (Odd Primes `p`, Quantitative Exponential Bound):**
For every odd prime `p`, `1 ≤ n`, `1 ≤ ℓ`, and `C : AC0pCircuit p n` computing bit `0` of
`PopCount_n`: whenever `16 * (((p - 1) * ℓ) ^ C.depth) ^ 2 ≤ n`, **`p ^ ℓ ≤ 8 * C.size`**. -/
theorem ac0p_popCount_lsb_exponential_lower_bound (p ℓ : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (hℓ : 1 ≤ ℓ) {n : ℕ} (hn : 1 ≤ n) (C : AC0pCircuit p n)
    (hcomp : ∀ x : Fin n → Bool, C.eval x = popCountBit n 0 x)
    (hcond : 16 * (((p - 1) * ℓ) ^ C.depth) ^ 2 ≤ n) :
    p ^ ℓ ≤ 8 * C.size :=
  ac0p_parity_exponential_lower_bound p ℓ hp hℓ hn C
    (fun x => by rw [hcomp, popCountBit_zero]) hcond

/-- **`PopCount_m ∉ AC⁰[2]` (Breaking `AC⁰[2]` WITH `XOR` Gates — Quantitative Exponential Bound):**
For `t ≥ 1`, `m = 2 ^ t - 1`, `2 * (n + 1) ≤ m`, `1 ≤ n`, `1 ≤ ℓ`, and `C : AC0pCircuit 2 m`
computing MSB bit `t - 1` of `PopCount_m`: whenever `16 * (ℓ ^ (C.depth + 2)) ^ 2 ≤ n`,
**`2 ^ ℓ ≤ 16 * (2 + ((n + 1) / 3 + 1) * (2 * C.size + 2))`**. -/
theorem ac0_2_popCount_msb_exponential_lower_bound (ℓ : ℕ) (hℓ : 1 ≤ ℓ) {t n : ℕ}
    (ht : 1 ≤ t) (hn : 1 ≤ n) (hm : 2 * (n + 1) ≤ 2 ^ t - 1) (C : AC0pCircuit 2 (2 ^ t - 1))
    (hcomp : ∀ x : Fin (2 ^ t - 1) → Bool, C.eval x = popCountBit (2 ^ t - 1) (t - 1) x)
    (hcond : 16 * (ℓ ^ (C.depth + 2)) ^ 2 ≤ n) :
    2 ^ ℓ ≤ 16 * (2 + ((n + 1) / 3 + 1) * (2 * C.size + 2)) :=
  ac0_2_maj_exponential_lower_bound ℓ hℓ hn hm C
    (fun x => by rw [hcomp, popCountBit_msb_eq_maj ht]) hcond

/-! ### 7D. Binary Integer Multiplication `IntMul_N` (`IntMul_N ∉ AC⁰[p]` AND `IntMul_N ∉ AC⁰[2]`) -/

/-- Output bit `k` of `N`-bit binary integer multiplication `bitsToNat a * bitsToNat b`. -/
def intMulBit (N k : ℕ) (a b : Fin N → Bool) : Bool :=
  decide (((bitsToNat a * bitsToNat b) / 2 ^ k) % 2 ≠ 0)

/-- Flat `2N`-input version of `intMulBit N k` matching `AC0pCircuit q (N + N)`. -/
def intMulFnBit (N k : ℕ) (z : Fin (N + N) → Bool) : Bool :=
  intMulBit N k (fun i => z ⟨i.val, by omega⟩) (fun j => z ⟨N + j.val, by omega⟩)

/-- Base-`B` digit uniqueness: if every digit `c k < B`, then dividing `∑_{k < K} c_k B^k`
by `B^r` and taking `% B` recovers `c r` EXACTLY. -/
theorem base_digit_extract {B K r : ℕ} (hB : 2 ≤ B) (hr : r < K)
    (c : ℕ → ℕ) (hc : ∀ k < K, c k < B) :
    ((∑ k ∈ Finset.range K, c k * B ^ k) / B ^ r) % B = c r := by
  have hlo_lt : ∀ m ≤ K, ∑ k ∈ Finset.range m, c k * B ^ k < B ^ m := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, pow_succ]
      have h1 := ih (by omega)
      have hcm : c m ≤ B - 1 := by have := hc m (by omega); omega
      have h2 : c m * B ^ m ≤ (B - 1) * B ^ m := Nat.mul_le_mul_right _ hcm
      have h3 : (B - 1) * B ^ m + B ^ m = B ^ m * B := by
        cases B with
        | zero => omega
        | succ B' => simp [Nat.add_mul, mul_comm]
      omega
  have hlo : ∑ k ∈ Finset.range r, c k * B ^ k < B ^ r := hlo_lt r (by omega)
  have hsplit_all : ∀ m, r + 1 ≤ m →
      ∑ k ∈ Finset.range m, c k * B ^ k =
        (∑ k ∈ Finset.range r, c k * B ^ k) +
        (c r + B * (∑ j ∈ Finset.range (m - (r + 1)), c (r + 1 + j) * B ^ j)) * B ^ r := by
    intro m hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    clear hm
    rw [Nat.add_sub_cancel_left]
    induction d with
    | zero =>
      simp only [add_zero, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        mul_zero, add_zero]
    | succ d ih =>
      rw [← Nat.add_assoc, Finset.sum_range_succ, ih, Finset.sum_range_succ]
      have hpow : B ^ (r + 1 + d) = B * B ^ d * B ^ r := by
        rw [show r + 1 + d = (1 + d) + r by omega, pow_add, pow_add, pow_one]
      rw [hpow]
      ring
  rw [hsplit_all K (by omega)]
  have hBr_pos : 0 < B ^ r := by positivity
  rw [Nat.add_mul_div_right _ _ hBr_pos, Nat.div_eq_of_lt hlo, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hc r hr)]

/-- Spaced-block restriction embedding `x : Fin m → Bool` into `2N` bits of `IntMul_N`
(with `m * t ≤ N`): `A(x) = ∑_{i < m} x_i 2^{i t}` and `B = ∑_{j < m} 2^{j t}`. -/
def spacedMulRestrict (N m t : ℕ) : Fin (N + N) → Fin m ⊕ Bool :=
  fun idx =>
    if idx.val < N then
      if h : idx.val % t = 0 ∧ idx.val / t < m then
        Sum.inl ⟨idx.val / t, h.2⟩
      else
        Sum.inr false
    else
      let j := idx.val - N
      if j % t = 0 ∧ j / t < m then Sum.inr true else Sum.inr false

theorem bitsToNat_spacedA {N m t : ℕ} (ht : 1 ≤ t) (hmt : m * t ≤ N) (x : Fin m → Bool) :
    bitsToNat (fun idx : Fin N =>
      AC0pCircuit.applyRestrict (spacedMulRestrict N m t) x ⟨idx.val, by omega⟩) =
    ∑ i : Fin m, (if x i then 1 else 0) * (2 ^ t) ^ i.val := by
  rw [bitsToNat]
  let S : Finset (Fin N) := Finset.univ.filter (fun idx : Fin N => idx.val % t = 0 ∧ idx.val / t < m)
  have hsub : ∑ idx : Fin N,
        (if AC0pCircuit.applyRestrict (spacedMulRestrict N m t) x ⟨idx.val, by omega⟩
          then 2 ^ idx.val else 0) =
      ∑ idx ∈ S,
        (if AC0pCircuit.applyRestrict (spacedMulRestrict N m t) x ⟨idx.val, by omega⟩
          then 2 ^ idx.val else 0) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S) (fun idx _ hnot => ?_)
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
    simp [AC0pCircuit.applyRestrict, spacedMulRestrict, idx.isLt, hnot]
  rw [hsub]
  symm
  refine Finset.sum_nbij (fun i : Fin m => ⟨i.val * t, by nlinarith [i.isLt]⟩) ?_ ?_ ?_ ?_
  · intro i _
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨Nat.mul_mod_left i.val t, by rw [Nat.mul_div_left i.val (by omega)]; exact i.isLt⟩
  · intro i₁ _ i₂ _ h
    have hval : i₁.val * t = i₂.val * t := congrArg Fin.val h
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega) hval)
  · intro idx hidx
    simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and] at hidx
    refine ⟨⟨idx.val / t, hidx.2⟩, Finset.mem_univ _, ?_⟩
    exact Fin.ext (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hidx.1))
  · intro i _
    have hlt : i.val * t < N := by nlinarith [i.isLt]
    have hcond : (i.val * t) % t = 0 ∧ (i.val * t) / t < m :=
      ⟨Nat.mul_mod_left i.val t, by rw [Nat.mul_div_left i.val (by omega)]; exact i.isLt⟩
    have hdiv : (⟨(i.val * t) / t, hcond.2⟩ : Fin m) = i :=
      Fin.ext (Nat.mul_div_left i.val (by omega))
    have happly : AC0pCircuit.applyRestrict (spacedMulRestrict N m t) x ⟨i.val * t, by omega⟩ = x i := by
      simp [AC0pCircuit.applyRestrict, spacedMulRestrict, hlt, hcond, hdiv]
    simp only [happly]
    rw [mul_comm i.val t, pow_mul]
    cases x i <;> simp

theorem bitsToNat_spacedB {N m t : ℕ} (ht : 1 ≤ t) (hmt : m * t ≤ N) (x : Fin m → Bool) :
    bitsToNat (fun idx : Fin N =>
      AC0pCircuit.applyRestrict (spacedMulRestrict N m t) x ⟨N + idx.val, by omega⟩) =
    ∑ j : Fin m, (2 ^ t) ^ j.val := by
  have heq : (fun idx : Fin N =>
        AC0pCircuit.applyRestrict (spacedMulRestrict N m t) x ⟨N + idx.val, by omega⟩) =
      (fun idx : Fin N =>
        AC0pCircuit.applyRestrict (spacedMulRestrict N m t) (fun _ => true) ⟨idx.val, by omega⟩) := by
    funext idx
    have hge : ¬ (N + idx.val < N) := by omega
    have hsub : N + idx.val - N = idx.val := by omega
    simp only [AC0pCircuit.applyRestrict, spacedMulRestrict, hge, ↓reduceIte, hsub, idx.isLt]
    split_ifs <;> rfl
  rw [heq, bitsToNat_spacedA ht hmt (fun _ => true)]
  simp

/-- Exact base-`B` polynomial-product convolution identity for `bitsToNat_spacedA * bitsToNat_spacedB`. -/
theorem spaced_mul_conv_eq (m B : ℕ) (x : Fin m → Bool) :
    (∑ i : Fin m, (if x i then 1 else 0) * B ^ i.val) * (∑ j : Fin m, B ^ j.val) =
    ∑ k ∈ Finset.range (2 * m),
      (∑ i : Fin m, if i.val ≤ k ∧ k - i.val < m ∧ x i = true then 1 else 0) * B ^ k := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  cases hxi : x i with
  | false => simp
  | true =>
    simp only [↓reduceIte, one_mul, Finset.mul_sum, and_true]
    symm
    let S : Finset ℕ := (Finset.range (2 * m)).filter (fun k => i.val ≤ k ∧ k - i.val < m)
    have hsub : ∑ k ∈ Finset.range (2 * m), (if i.val ≤ k ∧ k - i.val < m then 1 else 0) * B ^ k =
        ∑ k ∈ S, B ^ k := by
      have h1 : ∀ k ∈ Finset.range (2 * m),
          (if i.val ≤ k ∧ k - i.val < m then 1 else 0) * B ^ k =
          if i.val ≤ k ∧ k - i.val < m then B ^ k else 0 := by
        intro k _; split_ifs <;> simp
      rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
    rw [hsub]
    symm
    refine Finset.sum_nbij (fun j : Fin m => i.val + j.val) ?_ ?_ ?_ ?_
    · intro j _
      simp only [S, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, by omega, by omega⟩
    · intro j₁ _ j₂ _ h
      dsimp only at h
      exact Fin.ext (by omega)
    · intro k hk
      simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_range] at hk
      refine ⟨⟨k - i.val, hk.2.2⟩, Finset.mem_univ _, by simp; omega⟩
    · intro j _
      rw [pow_add]

/-- **MASTER SPACED-BLOCK EXTRACTION LEMMA:**
For `1 ≤ t`, `1 ≤ m`, `m < 2 ^ t`, `m * t ≤ N`, and ANY `j < t`:
restricting `IntMul_N` via `spacedMulRestrict N m t` extracts **`popCountBit m j x`**
EXACTLY at output bit `(m - 1) * t + j`! -/
theorem intMulFnBit_spacedRestrict {N m t j : ℕ} (ht : 1 ≤ t) (hm1 : 1 ≤ m)
    (hmB : m < 2 ^ t) (hmt : m * t ≤ N) (hj : j < t) (x : Fin m → Bool) :
    intMulFnBit N ((m - 1) * t + j) (AC0pCircuit.applyRestrict (spacedMulRestrict N m t) x) =
      popCountBit m j x := by
  simp only [intMulFnBit, intMulBit, popCountBit]
  rw [bitsToNat_spacedA ht hmt x, bitsToNat_spacedB ht hmt x, spaced_mul_conv_eq]
  set B := 2 ^ t
  set c : ℕ → ℕ := fun k => ∑ i : Fin m, if i.val ≤ k ∧ k - i.val < m ∧ x i = true then 1 else 0
  have hc_lt : ∀ k < 2 * m, c k < B := by
    intro k _
    have hle : c k ≤ m := by
      calc
        c k ≤ ∑ _i : Fin m, 1 := Finset.sum_le_sum (fun i _ => by split_ifs <;> omega)
        _ = m := by simp
    omega
  have hc_mid : c (m - 1) = hammingWeight x := by
    simp only [c, hammingWeight, Finset.card_filter]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have h1 : i.val ≤ m - 1 := by omega
    have h2 : m - 1 - i.val < m := by omega
    simp [h1, h2]
  have hB2 : 2 ≤ B := by
    have : 2 ^ 1 ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht
    simpa [B] using this
  have hblock : ((∑ k ∈ Finset.range (2 * m), c k * B ^ k) / B ^ (m - 1)) % B = hammingWeight x := by
    rw [base_digit_extract hB2 (by omega) c hc_lt, hc_mid]
  set P := ∑ k ∈ Finset.range (2 * m), c k * B ^ k
  set Q := P / B ^ (m - 1)
  set R := Q / B
  have hpow_split : 2 ^ ((m - 1) * t + j) = B ^ (m - 1) * 2 ^ j := by
    simp only [B, pow_add, ← pow_mul, mul_comm t (m - 1)]
  have hQ_decomp : Q = hammingWeight x + B * R := by
    have h := Nat.mod_add_div Q B
    rw [hblock] at h
    change hammingWeight x + B * R = Q at h
    exact h.symm
  have hB_factor : B = 2 ^ j * (2 * 2 ^ (t - j - 1)) := by
    have h1 : t = j + (1 + (t - j - 1)) := by omega
    calc
      B = 2 ^ (j + (1 + (t - j - 1))) := by simp only [B, ← h1]
      _ = 2 ^ j * (2 ^ 1 * 2 ^ (t - j - 1)) := by rw [pow_add, pow_add]
      _ = 2 ^ j * (2 * 2 ^ (t - j - 1)) := by rw [pow_one]
  have hdiv_eq : P / 2 ^ ((m - 1) * t + j) =
      hammingWeight x / 2 ^ j + 2 * (2 ^ (t - j - 1) * R) := by
    rw [hpow_split, ← Nat.div_div_eq_div_mul]
    change Q / 2 ^ j = _
    rw [hQ_decomp, hB_factor]
    have hrearr : hammingWeight x + 2 ^ j * (2 * 2 ^ (t - j - 1)) * R =
        hammingWeight x + (2 * (2 ^ (t - j - 1) * R)) * 2 ^ j := by ring
    rw [hrearr, Nat.add_mul_div_right _ _ (by positivity)]
  rw [hdiv_eq]
  have hmod : (hammingWeight x / 2 ^ j + 2 * (2 ^ (t - j - 1) * R)) % 2 =
      (hammingWeight x / 2 ^ j) % 2 := by omega
  rw [hmod]

/-- **FLAGSHIP PULLBACK C2 (`IntMul_N ∉ AC⁰[p]` — Quantitative Exponential Bound for Odd Primes):**
For every odd prime `p`, `1 ≤ t`, `1 ≤ m < 2 ^ t`, `m * t ≤ N`, `1 ≤ ℓ`, and
`C : AC0pCircuit p (N + N)` computing bit `(m - 1) * t` of `IntMul_N`:
whenever `16 * (((p - 1) * ℓ) ^ C.depth) ^ 2 ≤ m`, **`p ^ ℓ ≤ 8 * C.size`**. -/
theorem ac0p_intMul_exponential_lower_bound (p ℓ : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (hℓ : 1 ≤ ℓ) {N m t : ℕ} (ht : 1 ≤ t) (hm1 : 1 ≤ m) (hmB : m < 2 ^ t) (hmt : m * t ≤ N)
    (C : AC0pCircuit p (N + N))
    (hcomp : ∀ z : Fin (N + N) → Bool, C.eval z = intMulFnBit N ((m - 1) * t) z)
    (hcond : 16 * (((p - 1) * ℓ) ^ C.depth) ^ 2 ≤ m) :
    p ^ ℓ ≤ 8 * C.size := by
  let C' := C.restrict (spacedMulRestrict N m t)
  have hcomp' : ∀ x : Fin m → Bool, C'.eval x = popCountBit m 0 x := by
    intro x
    rw [AC0pCircuit.eval_restrict, hcomp]
    simpa only [add_zero] using intMulFnBit_spacedRestrict ht hm1 hmB hmt (by omega : 0 < t) x
  have hdepth' : C'.depth ≤ C.depth := AC0pCircuit.depth_restrict_le _ C
  have hsize' : C'.size ≤ C.size := AC0pCircuit.size_restrict_le _ C
  have hp_ge2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hbase_pos : 1 ≤ (p - 1) * ℓ := Nat.mul_pos (by omega) hℓ
  have hcond' : 16 * (((p - 1) * ℓ) ^ C'.depth) ^ 2 ≤ m := by
    calc
      16 * (((p - 1) * ℓ) ^ C'.depth) ^ 2
          ≤ 16 * (((p - 1) * ℓ) ^ C.depth) ^ 2 :=
        Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (Nat.pow_le_pow_right hbase_pos hdepth') 2)
      _ ≤ m := hcond
  exact (ac0p_popCount_lsb_exponential_lower_bound p ℓ hp hℓ hm1 C' hcomp' hcond').trans
    (Nat.mul_le_mul_left 8 hsize')

/-- **FLAGSHIP PULLBACK C3 (`IntMul_N ∉ AC⁰[2]` — Quantitative Exponential Bound Breaking `XOR`!):**
Unlike carryless `Mul_n ∈ AC⁰[2]` and `IntAdd_n ∈ AC⁰`, binary integer multiplication
`IntMul_N` requires **EXPONENTIAL** size even in `AC⁰[2]` (with unbounded fan-in `XOR` gates!):
for `1 ≤ t`, `m = 2 ^ t - 1`, `m * t ≤ N`, `1 ≤ n`, `2 * (n + 1) ≤ m`, `1 ≤ ℓ`, and
`C : AC0pCircuit 2 (N + N)` computing bit `m * t - 1` of `IntMul_N`:
whenever `16 * (ℓ ^ (C.depth + 2)) ^ 2 ≤ n`,
**`2 ^ ℓ ≤ 16 * (2 + ((n + 1) / 3 + 1) * (2 * C.size + 2))`**. -/
theorem ac0_2_intMul_exponential_lower_bound (ℓ : ℕ) (hℓ : 1 ≤ ℓ) {N t n : ℕ}
    (ht : 1 ≤ t) (hn : 1 ≤ n) (hm : 2 * (n + 1) ≤ 2 ^ t - 1)
    (hmt : (2 ^ t - 1) * t ≤ N) (C : AC0pCircuit 2 (N + N))
    (hcomp : ∀ z : Fin (N + N) → Bool, C.eval z = intMulFnBit N ((2 ^ t - 1) * t - 1) z)
    (hcond : 16 * (ℓ ^ (C.depth + 2)) ^ 2 ≤ n) :
    2 ^ ℓ ≤ 16 * (2 + ((n + 1) / 3 + 1) * (2 * C.size + 2)) := by
  set m := 2 ^ t - 1
  have hm1 : 1 ≤ m := by omega
  have hmB : m < 2 ^ t := by
    have : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by norm_num)
    omega
  have hbit_eq : (m - 1) * t + (t - 1) = m * t - 1 := by
    have hmul : (m - 1) * t + t = m * t := by
      calc (m - 1) * t + t = (m - 1 + 1) * t := by ring
      _ = m * t := by rw [Nat.sub_add_cancel hm1]
    omega
  let C' := C.restrict (spacedMulRestrict N m t)
  have hcomp' : ∀ x : Fin m → Bool, C'.eval x = popCountBit m (t - 1) x := by
    intro x
    rw [AC0pCircuit.eval_restrict, hcomp, ← hbit_eq]
    exact intMulFnBit_spacedRestrict ht hm1 hmB hmt (by omega) x
  have hdepth' : C'.depth ≤ C.depth := AC0pCircuit.depth_restrict_le _ C
  have hsize' : C'.size ≤ C.size := AC0pCircuit.size_restrict_le _ C
  have hcond' : 16 * (ℓ ^ (C'.depth + 2)) ^ 2 ≤ n := by
    calc
      16 * (ℓ ^ (C'.depth + 2)) ^ 2
          ≤ 16 * (ℓ ^ (C.depth + 2)) ^ 2 :=
        Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left
          (Nat.pow_le_pow_right hℓ (by omega)) 2)
      _ ≤ n := hcond
  have hbound := ac0_2_popCount_msb_exponential_lower_bound ℓ hℓ ht hn hm C' hcomp' hcond'
  have hmono : 16 * (2 + ((n + 1) / 3 + 1) * (2 * C'.size + 2)) ≤
      16 * (2 + ((n + 1) / 3 + 1) * (2 * C.size + 2)) := by
    refine Nat.mul_le_mul_left 16 (Nat.add_le_add_left (Nat.mul_le_mul_left _ ?_) 2)
    omega
  exact hbound.trans hmono

/-- Helper picking a spaced-block parameter `t` for ANY sufficiently large `N`:
`(2 ^ t - 1) * t ≤ N`, `2 ^ t - 1 ≥ M`, and `N ≤ (2 ^ t - 1) ^ 3`. -/
private theorem exists_spaced_block_param (M : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ t : ℕ,
      2 ≤ t ∧ (2 ^ t - 1) * t ≤ N ∧ M ≤ 2 ^ t - 1 ∧ N ≤ (2 ^ t - 1) ^ 3 := by
  let t₀ := max 5 (M + 1)
  refine ⟨2 ^ (2 * t₀), fun N hN => ?_⟩
  let s := Nat.log 2 N
  let t := s / 2
  have hs_ge : 2 * t₀ ≤ s := Nat.le_log_of_pow_le (by norm_num) hN
  have ht_ge : t₀ ≤ t := by omega
  have ht2 : 2 ≤ t := by omega
  have ht5 : 5 ≤ t := by omega
  have hN_ne : N ≠ 0 := by
    have hpos : 0 < 2 ^ (2 * t₀) := by positivity
    omega
  have hpow_le_N : 2 ^ s ≤ N := Nat.pow_log_le_self 2 hN_ne
  have hN_lt : N < 2 ^ (s + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  have ht_le_pow : t ≤ 2 ^ t := le_of_lt (Nat.lt_two_pow_self)
  have hmt : (2 ^ t - 1) * t ≤ N := by
    calc
      (2 ^ t - 1) * t ≤ 2 ^ t * 2 ^ t := Nat.mul_le_mul (Nat.sub_le _ _) ht_le_pow
      _ = 2 ^ (2 * t) := by rw [← pow_add, two_mul]
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ N := hpow_le_N
  have hm_ge : M ≤ 2 ^ t - 1 := by
    have h1 : t < 2 ^ t := Nat.lt_two_pow_self
    omega
  have hm_ge16 : 16 ≤ 2 ^ t - 1 := by
    have : 2 ^ 5 ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht5
    omega
  have hN_le_cube : N ≤ (2 ^ t - 1) ^ 3 := by
    have h1 : N ≤ 2 ^ (2 * t + 2) := by
      have : s + 1 ≤ 2 * t + 2 := by omega
      exact (le_of_lt hN_lt).trans (Nat.pow_le_pow_right (by norm_num) this)
    have h2 : 2 ^ (2 * t + 2) = 4 * (2 ^ t) ^ 2 := by
      rw [pow_add, mul_comm 2 t, pow_mul, pow_two]; ring
    have h3 : 2 ^ t ≤ 2 * (2 ^ t - 1) := by omega
    have h4 : 4 * (2 ^ t) ^ 2 ≤ 16 * (2 ^ t - 1) ^ 2 := by nlinarith
    have h5 : 16 * (2 ^ t - 1) ^ 2 ≤ (2 ^ t - 1) ^ 3 := by
      have : (2 ^ t - 1) ^ 3 = (2 ^ t - 1) * (2 ^ t - 1) ^ 2 := by ring
      rw [this]
      exact Nat.mul_le_mul_right _ hm_ge16
    omega
  exact ⟨t, ht2, hmt, hm_ge, hN_le_cube⟩

/-- **`IntMul_N ∉ AC⁰[p]` (Universal Complexity-Class Separation for Every Odd Prime `p`):**
For every odd prime `p`, constant depth `d`, and polynomial degree `k`, there exists `N₀` such
that for ALL `N ≥ N₀`, there is an output bit `bit < 2 * N` of `IntMul_N` whose every depth-`≤ d`
`AC0pCircuit p (N + N)` has size `> N ^ k`. -/
theorem intMul_not_in_ac0p (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (d k : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ bit < 2 * N, ∀ C : AC0pCircuit p (N + N), C.depth ≤ d →
      (∀ z : Fin (N + N) → Bool, C.eval z = intMulFnBit N bit z) → N ^ k < C.size := by
  rcases parity_not_in_ac0p p hp d (3 * k) with ⟨M₀, hM₀⟩
  rcases exists_spaced_block_param (max 1 M₀) with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun N hN => ?_⟩
  rcases hN₀ N hN with ⟨t, ht2, hmt, hm_ge, hN_cube⟩
  set m := 2 ^ t - 1
  have hm1 : 1 ≤ m := le_trans (le_max_left _ _) hm_ge
  have hm0 : M₀ ≤ m := le_trans (le_max_right _ _) hm_ge
  have hmB : m < 2 ^ t := by
    have : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by norm_num)
    omega
  have hbit_lt : (m - 1) * t < 2 * N := by
    have : (m - 1) * t ≤ m * t := Nat.mul_le_mul_right t (Nat.sub_le m 1)
    have hpos : 1 ≤ m * t := Nat.mul_pos hm1 (by omega)
    omega
  refine ⟨(m - 1) * t, hbit_lt, fun C hdepth hcomp => ?_⟩
  let C' := C.restrict (spacedMulRestrict N m t)
  have hcomp' : ∀ x : Fin m → Bool, C'.eval x = parityFn m x := by
    intro x
    rw [AC0pCircuit.eval_restrict, hcomp, ← popCountBit_zero]
    simpa only [add_zero] using intMulFnBit_spacedRestrict (by omega) hm1 hmB hmt (by omega : 0 < t) x
  have hlt : m ^ (3 * k) < C'.size :=
    hM₀ m hm0 C' ((AC0pCircuit.depth_restrict_le _ C).trans hdepth) hcomp'
  have hpow : N ^ k ≤ m ^ (3 * k) := by
    calc
      N ^ k ≤ (m ^ 3) ^ k := Nat.pow_le_pow_left hN_cube k
      _ = m ^ (3 * k) := by rw [← pow_mul]
  exact lt_of_le_of_lt hpow (lt_of_lt_of_le hlt (AC0pCircuit.size_restrict_le _ C))

/-- **`IntMul_N ∉ AC⁰[2]` (Universal Complexity-Class Separation Breaking `XOR` Gates!):**
For every constant depth `d` and polynomial degree `k`, there exists `N₀` such that for ALL
`N ≥ N₀`, there is an output bit `bit < 2 * N` of `IntMul_N` whose every depth-`≤ d`
`AC0pCircuit 2 (N + N)` has size `> N ^ k`. -/
theorem intMul_not_in_ac0_2 (d k : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ bit < 2 * N, ∀ C : AC0pCircuit 2 (N + N), C.depth ≤ d →
      (∀ z : Fin (N + N) → Bool, C.eval z = intMulFnBit N bit z) → N ^ k < C.size := by
  rcases maj_not_in_ac0_2 d (3 * k) with ⟨M₀, hM₀⟩
  rcases exists_spaced_block_param (max 1 M₀) with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun N hN => ?_⟩
  rcases hN₀ N hN with ⟨t, ht2, hmt, hm_ge, hN_cube⟩
  set m := 2 ^ t - 1
  have hm1 : 1 ≤ m := le_trans (le_max_left _ _) hm_ge
  have hm0 : M₀ ≤ m := le_trans (le_max_right _ _) hm_ge
  have hmB : m < 2 ^ t := by
    have : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by norm_num)
    omega
  have hbit_eq : (m - 1) * t + (t - 1) = m * t - 1 := by
    have hmul : (m - 1) * t + t = m * t := by
      calc (m - 1) * t + t = (m - 1 + 1) * t := by ring
      _ = m * t := by rw [Nat.sub_add_cancel hm1]
    omega
  have hbit_lt : m * t - 1 < 2 * N := by
    have hpos : 1 ≤ m * t := Nat.mul_pos hm1 (by omega)
    omega
  refine ⟨m * t - 1, hbit_lt, fun C hdepth hcomp => ?_⟩
  let C' := C.restrict (spacedMulRestrict N m t)
  have hcomp' : ∀ x : Fin m → Bool, C'.eval x = majFn m x := by
    intro x
    rw [AC0pCircuit.eval_restrict, hcomp, ← hbit_eq, ← popCountBit_msb_eq_maj (by omega : 1 ≤ t)]
    exact intMulFnBit_spacedRestrict (by omega) hm1 hmB hmt (by omega) x
  have hlt : m ^ (3 * k) < C'.size :=
    hM₀ m hm0 C' ((AC0pCircuit.depth_restrict_le _ C).trans hdepth) hcomp'
  have hpow : N ^ k ≤ m ^ (3 * k) := by
    calc
      N ^ k ≤ (m ^ 3) ^ k := Nat.pow_le_pow_left hN_cube k
      _ = m ^ (3 * k) := by rw [← pow_mul]
  exact lt_of_le_of_lt hpow (lt_of_lt_of_le hlt (AC0pCircuit.size_restrict_le _ C))

end RhoFloor.RazborovSmolenskyAC0pFloor
