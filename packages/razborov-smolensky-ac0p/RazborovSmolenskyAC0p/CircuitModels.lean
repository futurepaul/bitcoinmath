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

@[expose] public section

namespace RazborovSmolenskyAC0p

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

end RazborovSmolenskyAC0p
