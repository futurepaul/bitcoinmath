module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Prime.Basic

/-! Statement interface for the headline theorems in `Solution`. -/

@[expose] public section

set_option warn.sorry false

namespace RazborovSmolenskyAC0p

open scoped BigOperators
def modqBool (q : ℕ) (bs : List Bool) : Bool := decide ((bs.count true) % q ≠ 0)

/-! ## Formula circuits with modular gates -/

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
end AC0pCircuit

/-! ## Formula circuits with AND, OR, and NOT -/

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
end AC0Circuit

/-! ## Target Boolean functions -/

def hammingWeight {n : ℕ} (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => x i = true)).card
def modqFn (q n : ℕ) (x : Fin n → Bool) : Bool := decide (hammingWeight x % q ≠ 0)
def parityFn (n : ℕ) (x : Fin n → Bool) : Bool := modqFn 2 n x
def mod3Fn (n : ℕ) (x : Fin n → Bool) : Bool := modqFn 3 n x
def majFn (n : ℕ) (x : Fin n → Bool) : Bool := decide (n / 2 < hammingWeight x)

/-! ## Circuits with shared gates -/

inductive DAGWire (n k : ℕ) : Type
  | var : Fin n → DAGWire n k
  | const : Bool → DAGWire n k
  | gate : Fin k → DAGWire n k
inductive DAGGate (n k : ℕ) : Type
  | not : DAGWire n k → DAGGate n k
  | or : List (DAGWire n k) → DAGGate n k
  | and : List (DAGWire n k) → DAGGate n k
  | modq : List (DAGWire n k) → DAGGate n k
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
def evalGateIdx {q n : ℕ} (C : AC0pDAG q n) (x : Fin n → Bool) :
    (k : ℕ) → k < C.numGates → Bool
  | k, hk =>
    let prev : Fin k → Bool := fun h => evalGateIdx C x h.val (lt_trans h.isLt hk)
    evalGate q prev x (C.gates ⟨k, hk⟩)
termination_by k _ => k
def eval {q n : ℕ} (C : AC0pDAG q n) (x : Fin n → Bool) : Bool :=
  evalWire (fun h => C.evalGateIdx x h.val h.isLt) x C.output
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
def depth {q n : ℕ} (C : AC0pDAG q n) : ℕ := wireDepth (fun h => C.depthGateIdx h.val h.isLt) C.output
end AC0pDAG

/-! ## Parity, modular counting, and majority -/

theorem ac0p_parity_exponential_lower_bound (p ℓ : ℕ) [Fact p.Prime] (hp_odd : p ≠ 2)
    (hℓ : 1 ≤ ℓ) {n : ℕ} (hn : 1 ≤ n) (C : AC0pCircuit p n)
    (hcomp : ∀ x : Fin n → Bool, C.eval x = parityFn n x)
    (hcond : 16 * (((p - 1) * ℓ) ^ C.depth) ^ 2 ≤ n) :
    p ^ ℓ ≤ 8 * C.size := by sorry
theorem ac0pDAG_parity_exponential_lower_bound (p ℓ : ℕ) [Fact p.Prime] (hp_odd : p ≠ 2)
    (hℓ : 1 ≤ ℓ) {n : ℕ} (hn : 1 ≤ n) (C : AC0pDAG p n)
    (hcomp : ∀ x : Fin n → Bool, C.eval x = parityFn n x)
    (hcond : 16 * (((p - 1) * ℓ) ^ C.depth) ^ 2 ≤ n) :
    p ^ ℓ ≤ 8 * C.size := by sorry
theorem parity_not_in_ac0p (p : ℕ) [Fact p.Prime] (hp_odd : p ≠ 2) (d k : ℕ) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ C : AC0pCircuit p n, C.depth ≤ d →
      (∀ x : Fin n → Bool, C.eval x = parityFn n x) → n ^ k < C.size := by sorry
theorem ac0_2_mod3_exponential_lower_bound (ℓ : ℕ) (hℓ : 1 ≤ ℓ) {n : ℕ} (hn : 1 ≤ n)
    (C : AC0pCircuit 2 (n + 1)) (hcomp : ∀ x : Fin (n + 1) → Bool, C.eval x = mod3Fn (n + 1) x)
    (hcond : 16 * (ℓ ^ C.depth) ^ 2 ≤ n) :
    2 ^ ℓ ≤ 16 * C.size := by sorry
theorem mod3_not_in_ac0_2 (d k : ℕ) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ C : AC0pCircuit 2 n, C.depth ≤ d →
      (∀ x : Fin n → Bool, C.eval x = mod3Fn n x) → n ^ k < C.size := by sorry
theorem ac0_2_maj_exponential_lower_bound (ℓ : ℕ) (hℓ : 1 ≤ ℓ) {m n : ℕ}
    (hn : 1 ≤ n) (hm : 2 * (n + 1) ≤ m) (C : AC0pCircuit 2 m)
    (hcomp : ∀ y : Fin m → Bool, C.eval y = majFn m y)
    (hcond : 16 * (ℓ ^ (C.depth + 2)) ^ 2 ≤ n) :
    2 ^ ℓ ≤ 16 * (2 + ((n + 1) / 3 + 1) * (2 * C.size + 2)) := by sorry
theorem maj_not_in_ac0_2 (d k : ℕ) :
    ∃ M₀ : ℕ, ∀ m ≥ M₀, ∀ C : AC0pCircuit 2 m, C.depth ≤ d →
      (∀ y : Fin m → Bool, C.eval y = majFn m y) → m ^ k < C.size := by sorry

/-! ## Arithmetic functions and circuit bounds -/

def polyMulBit (n k : ℕ) (x y : Fin n → Bool) : Bool :=
  decide ((Finset.univ.filter (fun p : Fin n × Fin n =>
    p.1.val + p.2.val = k ∧ x p.1 = true ∧ y p.2 = true)).card % 2 ≠ 0)
def mulFnBit (n k : ℕ) (z : Fin (n + n) → Bool) : Bool :=
  polyMulBit n k (fun i => z (Fin.castAdd n i)) (fun j => z (Fin.natAdd n j))
theorem mul_n_not_in_ac0p (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (d k : ℕ) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ C : AC0pCircuit p (n + n), C.depth ≤ d →
      (∀ z : Fin (n + n) → Bool, C.eval z = mulFnBit n (n - 1) z) → n ^ k < C.size := by sorry
def mulBitAC02Term (n k : ℕ) (i : Fin n) : Option (AC0pCircuit 2 (n + n)) :=
  if h : i.val ≤ k ∧ k - i.val < n then
    some (AC0pCircuit.and [AC0pCircuit.var (Fin.castAdd n i),
      AC0pCircuit.var (Fin.natAdd n ⟨k - i.val, h.2⟩)])
  else
    none
def mulBitAC02Circuit (n k : ℕ) : AC0pCircuit 2 (n + n) :=
  AC0pCircuit.modq ((List.finRange n).filterMap (mulBitAC02Term n k))
theorem mul_n_in_ac0_2 (n k : ℕ) :
    (∀ z : Fin (n + n) → Bool, (mulBitAC02Circuit n k).eval z = mulFnBit n k z) ∧
    (mulBitAC02Circuit n k).depth ≤ 2 ∧
    (mulBitAC02Circuit n k).size ≤ n + 1 := by sorry
def bitsToNat {n : ℕ} (x : Fin n → Bool) : ℕ := ∑ i : Fin n, if x i then 2 ^ i.val else 0
def intAddBit (n k : ℕ) (a b : Fin n → Bool) : Bool :=
  decide (((bitsToNat a + bitsToNat b) / 2 ^ k) % 2 ≠ 0)
def intAddFnBit (n k : ℕ) (z : Fin (n + n) → Bool) : Bool :=
  intAddBit n k (fun i => z (Fin.castAdd n i)) (fun j => z (Fin.natAdd n j))
def varA (n i : ℕ) : AC0Circuit (n + n) :=
  if h : i < n then AC0Circuit.var (Fin.castAdd n ⟨i, h⟩) else AC0Circuit.const false
def varB (n i : ℕ) : AC0Circuit (n + n) :=
  if h : i < n then AC0Circuit.var (Fin.natAdd n ⟨i, h⟩) else AC0Circuit.const false
def carryAC0Circuit (n k : ℕ) : AC0Circuit (n + n) := AC0Circuit.or ((List.range k).map (fun i =>
    AC0Circuit.and (varA n i :: varB n i ::
      ((List.range (k - i - 1)).map (fun t =>
        AC0Circuit.or [varA n (i + 1 + t), varB n (i + 1 + t)])))))
def xor3AC0Circuit {m : ℕ} (c₁ c₂ c₃ : AC0Circuit m) : AC0Circuit m := AC0Circuit.or [
    AC0Circuit.and [c₁, .not c₂, .not c₃],
    AC0Circuit.and [.not c₁, c₂, .not c₃],
    AC0Circuit.and [.not c₁, .not c₂, c₃],
    AC0Circuit.and [c₁, c₂, c₃]
  ]
def intAddAC0Circuit (n k : ℕ) : AC0Circuit (n + n) :=
  xor3AC0Circuit (varA n k) (varB n k) (carryAC0Circuit n k)
theorem intAdd_in_ac0 (n k : ℕ) (hk : k ≤ n) :
    (∀ z : Fin (n + n) → Bool, (intAddAC0Circuit n k).eval z = intAddFnBit n k z) ∧
    (intAddAC0Circuit n k).depth ≤ 5 ∧
    (intAddAC0Circuit n k).size ≤ 16 * (n + 1) ^ 2 := by sorry
def intMulBit (N k : ℕ) (a b : Fin N → Bool) : Bool :=
  decide (((bitsToNat a * bitsToNat b) / 2 ^ k) % 2 ≠ 0)
def intMulFnBit (N k : ℕ) (z : Fin (N + N) → Bool) : Bool :=
  intMulBit N k (fun i => z (Fin.castAdd N i)) (fun j => z (Fin.natAdd N j))
theorem intMul_not_in_ac0p (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (d k : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ bit < 2 * N, ∀ C : AC0pCircuit p (N + N), C.depth ≤ d →
      (∀ z : Fin (N + N) → Bool, C.eval z = intMulFnBit N bit z) → N ^ k < C.size := by sorry
theorem intMul_not_in_ac0_2 (d k : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ bit < 2 * N, ∀ C : AC0pCircuit 2 (N + N), C.depth ≤ d →
      (∀ z : Fin (N + N) → Bool, C.eval z = intMulFnBit N bit z) → N ^ k < C.size := by sorry
end RazborovSmolenskyAC0p
