"""Lean 4.36 source templates. Invoke through cert emit-lean after exact replay."""


def array(xs, render=str):
    return "[" + ", ".join(map(render, xs)) + "]"


def vector(xs, render=str):
    return "!" + array(xs, render)


def rat(q):
    a, b = q
    return str(a) if b == 1 else f"({a} / {b})"


def emit_lean(doc):
    # The function is also usable directly. Validate before rendering any field.
    from cert import replay
    replay(doc)
    d, p, w = (doc[k] for k in ("domain", "problem", "witness"))
    if doc["family"] == "lp_rational":
        m, n = d["rows"], d["cols"]
        y = dict(w["y"])
        body = LP + f"""
def problem : Problem {m} {n} :=
  ⟨{vector(p['A'], lambda row: vector(row, rat))},
   {vector(p['b'], rat)}, {vector(p['c'], rat)}, {rat(p['bound'])}, {str(p['strict']).lower()}⟩

def witness : Fin {m} → ℚ := {vector((y.get(i, (0,1)) for i in range(m)), rat)}
"""
    elif doc["family"] == "stall_proof":
        flags = array(p["flags"], lambda pair: f"({array(pair[0])}, {array(pair[1])})")
        lines = array(w["lines"], lambda line: f"({array(line[0])}, {array(line[1])})")
        body = STALL + f"""
def problem : Problem :=
  ⟨{d['bits']}, {d['live']}, {d['width']}, {d['input_width']}, {d['oracle']}, {d['seed_cap']},
   {p['line_count']}, {flags},
   {array(p['joints'], array)}, {array(p['bans'], array)}⟩

def witness : List Step := {lines}
"""
    elif p["identity"] == "paired_puncture":
        body = PUNCTURE + f"""
def problem : ℕ := {d['bits']}
def witness : List ℤ := {array(w["weights"])}
"""
    elif p["identity"] == "rank_one":
        m, n = d["rows"], d["cols"]
        body = RANK + f"""
def problem : Problem {m} {n} := ⟨{d["prime"]}, {vector(p["matrix"], vector)}⟩
def witness : (Fin {m} → ℕ) × (Fin {n} → ℕ) :=
  ({vector(w["left"])}, {vector(w["right"])})
"""
    else:
        raise ValueError("unknown finite identity")
    end = END
    if doc["family"] == "stall_proof" and d["live"] >= 7:
        end = batch_proof()
    return ("-- cert v1 SHA-256 " + doc["binding"] + "\n" + body.lstrip() + end)


def batch_proof():
    # Divide the large saturation check into independent kernel reductions.
    # Lean computes the group list and checks complete coverage at the join.
    count = 81  # all signed words on the first four names (cap >= 4)
    blocks = []
    for i in range(count):
        blocks.append(f"""private theorem group{i} :
    batch problem ((heads problem)[{i}]?.getD []) = true := by decide +kernel
""")
    return "\n".join(blocks) + """
private theorem batches : (heads problem).all (batch problem) = true := by
  """ + "".join(f"refine allStep group{i} ?_\n  " for i in range(count)) + """rfl

private theorem derivation : proofOK problem witness = true := by decide +kernel
private theorem infeasible : (flagMasks problem).foldl Nat.land (full problem.bits) = 0 := by
  decide +kernel
private theorem covered : survivors problem = 0 := by decide +kernel
private theorem minimal : minimalOK problem = true := by decide +kernel
private theorem trialsOK : (signed problem.live problem.seedCap).all (trial problem) = true := by
  decide +kernel

theorem checked : check_cert problem witness = true := by
  simp only [check_cert, derivation, infeasible, covered, minimal, batches, trialsOK, beq_self_eq_true,
    Bool.and_self]
""" + END[END.index("theorem certified"):]


END = """
theorem checked : check_cert problem witness = true := by decide +kernel
theorem certified : MathematicalClaim problem := sound problem witness checked
#print axioms sound
#print axioms checked
#print axioms certified
"""


LP = r"""
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.VecNotation
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
open Finset
structure Problem (m n : ℕ) where
  A : Fin m → Fin n → ℚ
  b : Fin m → ℚ
  c : Fin n → ℚ
  bound : ℚ
  strict : Bool

variable {m n : ℕ}
def meets (strict : Bool) (x z : ℚ) := if strict then x < z else x ≤ z
instance (s : Bool) (x z : ℚ) : Decidable (meets s x z) := by unfold meets; split <;> infer_instance
def check_cert (p : Problem m n) (y : Fin m → ℚ) : Bool :=
  decide ((∀ i, 0 ≤ y i) ∧ (∀ j, p.c j ≤ ∑ i, y i * p.A i j) ∧
    meets p.strict (∑ i, y i * p.b i) p.bound)

def MathematicalClaim (p : Problem m n) : Prop :=
  ∀ x : Fin n → ℚ, (∀ j, 0 ≤ x j) → (∀ i, ∑ j, p.A i j * x j ≤ p.b i) →
    meets p.strict (∑ j, p.c j * x j) p.bound

theorem sound (p : Problem m n) (y : Fin m → ℚ)
    (h : check_cert p y = true) : MathematicalClaim p := by
  unfold check_cert at h
  obtain ⟨hy, hc, hb⟩ := of_decide_eq_true h
  intro x hx hA
  have le : (∑ j, p.c j * x j) ≤ ∑ i, y i * p.b i := calc
    _ ≤ ∑ j, (∑ i, y i * p.A i j) * x j :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hc j) (hx j)
    _ = ∑ i, y i * ∑ j, p.A i j * x j := by
      simp only [sum_mul, mul_sum, mul_assoc]
      rw [sum_comm]
    _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hA i) (hy i)
  unfold meets at hb ⊢
  by_cases hs : p.strict = true <;> simp only [hs, ↓reduceIte] at hb ⊢
  · exact lt_of_le_of_lt le hb
  · exact le_trans le hb
"""


RANK = r"""
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
structure Problem (m n : ℕ) where
  q : ℕ
  A : Fin m → Fin n → ℕ
variable {m n : ℕ}

def check_cert (p : Problem m n) (w : (Fin m → ℕ) × (Fin n → ℕ)) : Bool :=
  decide ((p.q = 2 ∨ p.q = 3) ∧ (∃ i j, p.A i j ≠ 0) ∧
    (∀ i j, p.A i j = (w.1 i * w.2 j) % p.q))

-- Nonzero and a single outer product over the indicated prime.
def MathematicalClaim (p : Problem m n) : Prop :=
  (p.q = 2 ∨ p.q = 3) ∧ (∃ i j, p.A i j ≠ 0) ∧
  ∃ u : Fin m → ℕ, ∃ v : Fin n → ℕ, ∀ i j, p.A i j = (u i * v j) % p.q

theorem sound (p : Problem m n) (w : (Fin m → ℕ) × (Fin n → ℕ))
    (h : check_cert p w = true) : MathematicalClaim p := by
  unfold check_cert at h
  obtain ⟨hq, hn, he⟩ := of_decide_eq_true h
  exact ⟨hq, hn, w.1, w.2, he⟩
"""


PUNCTURE = r"""
import Mathlib.Data.Int.Basic
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

-- The last bit is stored at the low end. Compute ν from all b bits.
def nu : ℕ → ℕ → ℤ
  | 0, _ => 1
  | b+1, x => (if x % 2 = 0 then 1 else -1) * nu b (x / 2)

def scale (b : ℕ) : ℤ := (2:ℤ)^b - 1
def mu (y : ℕ) : ℤ := if y = 0 then 0 else 1
def diagonal (x y : ℕ) : ℤ := if y = 2 * (x / 2) + 1 then 1 else 0
def G (b x y : ℕ) (a : ℤ) := a * (scale b * diagonal x y)
def E (b x y : ℕ) (a : ℤ) := a * (mu y - scale b * diagonal x y)
def liftWeight (w : List ℤ) (x : ℕ) :=
  (if x % 2 = 0 then 1 else -1) * w[x / 2]?.getD 0

def check_cert (b : ℕ) (w : List ℤ) : Bool :=
  w.length == 2^(b-1) && (List.range (2^b)).all fun x =>
    liftWeight w x == nu b x &&
    liftWeight w x == (if x % 2 = 0 then 1 else -1) * nu (b-1) (x / 2)

-- Pointwise equality after clearing |U_b|, with no witness in the conclusion.
def MathematicalClaim (b : ℕ) : Prop :=
  ∀ x < 2^b, ∀ y < 2^b,
    let a := (if x % 2 = 0 then 1 else -1) * nu (b-1) (x / 2)
    nu b x * mu y = G b x y a + E b x y a

theorem sound (b : ℕ) (w : List ℤ) (h : check_cert b w = true) : MathematicalClaim b := by
  intro x hx y _
  simp only [check_cert, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  obtain ⟨h₁, h₂⟩ := h.2 x hx
  dsimp [G, E]
  rw [← h₁, ← h₂, Int.mul_sub, Int.add_comm, Int.sub_add_cancel]
"""


STALL = r"""
import Mathlib.Data.Int.Basic
set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option maxHeartbeats 16000000

abbrev Word := List Int
abbrev Step := Word × List Nat

structure Problem where
  bits : Nat
  live : Nat
  width : Nat
  inputWidth : Nat
  oracle : Nat
  seedCap : Nat
  lineCount : Nat
  flags : List (Word × Word)
  joints : List (List Nat)
  bans : List Word

def full (n : Nat) := (1 <<< (1 <<< n) : Nat) - 1
def cube (n : Nat) : List Nat :=
  (List.range n).map fun i => full n ^^^ (full n / ((1 <<< (1 <<< i)) + 1))

def intersection (f : Nat) (m : List Nat) (w : Word) : Nat :=
  w.foldl (fun a t =>
    let v := m[t.natAbs - 1]?.getD 0
    a &&& (if t < 0 then f ^^^ v else v)) f

def negate (w : Word) : Word := w.map (· * (-1))
def containsAll (v w : Word) := w.all (v.contains ·)
def hit (bs : List Word) (v : Word) := bs.any (containsAll v ·)
def consistent (w : Word) := w.all fun t => !(w.contains (-t))

def well (n : Nat) (w : Word) : Bool :=
  w.all (fun t => t != 0 && t.natAbs <= n) &&
    (w.map Int.natAbs).eraseDups.length == w.length

-- A flag (A,B) encodes A ∨ z and B ∨ ¬z for its own fresh z.
-- Existential projection is A ∨ B. Input names are private to this triple.
def initial (p : Problem) : List Step :=
  (List.range p.flags.length).flatMap fun i =>
    let j := 3*i
    let a := Int.ofNat (p.live+j)
    [([a+1], []), ([a+2], []), ([a+3], [j,j+1])]

def flagMasks (p : Problem) : List Nat :=
  let f := full p.bits
  let xs := cube p.bits
  p.flags.map fun (a,b) => f ^^^ intersection f xs (negate (a ++ b))

def jointMasks (p : Problem) (fs : List Nat) : List Nat :=
  p.joints.map fun js => js.foldl (fun a i => a &&& fs[i]?.getD 0) (full p.bits)

def dictionary (p : Problem) (fs : List Nat) : List Nat :=
  (cube p.bits).take p.live ++ fs.flatMap (fun a => [0,0,a]) ++ jointMasks p fs

def validShape (p : Problem) (fs : List Nat) : Bool :=
  let f := full p.bits
  let rows := p.flags.map fun (a,b) => (a ++ b).eraseDups
  let vals := (cube p.bits).take p.live ++ fs ++ jointMasks p fs
  let signedVals := vals ++ vals.map (fun a => f ^^^ a)
  p.live > 0 && p.live <= p.bits && (p.width == 2 || p.width == 3) &&
  (p.oracle == 2 || p.oracle == 3) && p.seedCap < p.width &&
  p.inputWidth >= 2 && p.inputWidth <= 4 &&
  !signedVals.contains 0 && signedVals.eraseDups.length == signedVals.length &&
  p.flags.all (fun (a,b) =>
    a.length < p.inputWidth && b.length < p.inputWidth && well p.bits a &&
    well p.bits b && consistent (a ++ b) && !(a ++ b).isEmpty) &&
  p.joints.all (fun js =>
    let cs := js.map fun j => rows[j]?.getD []
    let tail := (cs.headD []).drop 1
    js.length >= 2 && js.length <= 3 && js.all (· < fs.length) &&
      cs.all (fun row => row.drop 1 == tail) &&
      well p.bits ((cs.map fun row => row.headD 0) ++ tail)) &&
  p.bans.all (fun w => well p.live w && w.length >= 2 && w.length <= p.width + 2) &&
  p.bans.all (fun w => (p.bans.filter (containsAll w ·)).length == 1)

def accessible (p : Problem) (t : Int) : Bool :=
  t.natAbs <= p.live || t.natAbs > p.live + 3*p.flags.length ||
    (t.natAbs - p.live) % 3 == 0

def legal (p : Problem) (ms : List Nat) (ls : List Step) : Bool :=
  let f := full p.bits
  let start := initial p
  let used := ls.flatMap Prod.snd
  let names := (ls.flatMap Prod.fst).map Int.natAbs
  ls.length == p.lineCount && ls.length > start.length && ls.take start.length == start &&
  names.eraseDups.length == ms.length && used.eraseDups.length + 1 == ls.length &&
  (List.range ls.length).all fun i =>
    if i < start.length then true else
    let (c, js) := ls[i]?.getD ([], [])
    let parents := js.map fun j => (ls[j]?.getD ([], [])).1
    well ms.length c && c.length <= p.width && c.all (accessible p) &&
    (c.isEmpty == (i+1 == ls.length)) && js.length > 0 && js.length <= 2 &&
    js.eraseDups.length == js.length && js.all (· < i) &&
    parents.all (fun a => a.all (accessible p)) &&
    parents.foldl (fun a row => a &&& (f ^^^ intersection f ms (negate row)))
      (intersection f ms (negate c)) == 0

def choices : List Word → List Word
  | [] => [[]]
  | v :: vs => v.flatMap fun t => (choices vs).map (t :: ·)

def extract (ls : List Step) : List Word :=
  ls.flatMap fun (c, js) =>
    let parents := js.map fun j => (ls[j]?.getD ([], [])).1
    ((choices parents).map fun w => (negate c ++ w).eraseDups).filter consistent

def simplify (bs : List Word) (pins : Word) : List Word :=
  (bs.filter (fun w => w.all (fun t => !(pins.contains (-t))))).map
    (fun w => w.filter (fun t => !(pins.contains t)))

def peeled (p : Problem) (paid : Nat) : Nat → List Word → Word → Bool
  | 0, _, _ => false
  | fuel+1, bs, pins =>
    let gain := (bs.filterMap fun w => match w with
      | [t] => some (-t)
      | _ => none).eraseDups
    if gain.isEmpty then
      pins.length == paid && bs.all (hit p.bans) && p.bans.all (hit bs)
    else consistent gain && gain.all (fun t => t > Int.ofNat p.live) &&
      peeled p paid fuel (simplify bs gain) (gain ++ pins)

def proofOK (p : Problem) (ls : List Step) : Bool :=
  let fs := flagMasks p
  let ms := dictionary p fs
  let paid := ms.length - p.live
  validShape p fs && legal p ms ls && peeled p paid (paid+1) (extract ls) []

def signed : Nat → Nat → List Word
  | 0, _ => [[]]
  | _+1, 0 => [[]]
  | n+1, k+1 =>
    let t := Int.ofNat (n+1)
    signed n (k+1) ++ (signed n k).flatMap (fun w => [t::w, -t::w])

-- Only minimal masks matter. Each is a paid sign, hence costs one.
def resources (p : Problem) : List Nat :=
  let fs := flagMasks p
  let as := fs ++ jointMasks p fs
  as.filter fun a => !(as.any fun b => a != b && (a &&& b) == b)

def blocked : List Nat → Nat → Nat → Bool
  | [], _, a => a == 0
  | _::_, 0, a => a == 0
  | b::bs, k+1, a => blocked bs k (a &&& b) || blocked bs (k+1) a

def exactAt (p : Problem) (rs : List Nat) (ms : List Nat) (v : Word) : Bool :=
  let bad := blocked rs (p.width + 2 - v.length) (intersection (full p.bits) ms v)
  !bad || hit p.bans v

def minimalOK (p : Problem) :=
  let rs := resources p
  let ms := cube p.bits
  p.bans.all fun b => blocked rs (p.width+2-b.length) (intersection (full p.bits) ms b)

-- Enumerate all signed prewords of arity ≤ width+2 in two independent parts.
def cut (p : Problem) := min 4 p.live
def heads (p : Problem) := signed (cut p) (p.width+2)
def tails (p : Problem) (h : Word) :=
  (signed (p.live-cut p) (p.width+2-h.length)).map fun w =>
    h ++ w.map (fun t => if t > 0 then t + Int.ofNat (cut p) else t - Int.ofNat (cut p))

def batch (p : Problem) (h : Word) :=
  (tails p h).all (exactAt p (resources p) (cube p.bits))

theorem allStep {xs : List Word} {f : Word → Bool} (a : f (xs.headD []) = true)
    (b : xs.tail.all f = true) : xs.all f = true := by
  cases xs with
  | nil => rfl
  | cons x xs => exact Bool.and_eq_true_iff.mpr ⟨a,b⟩

def survivors (p : Problem) :=
  let f := full p.live
  let ms := cube p.live
  p.bans.foldl (fun a w => a &&& (f ^^^ intersection f ms w)) f

def visible (p : Problem) (pins : Word) :=
  let f := full p.live
  let ms := cube p.live
  (simplify p.bans pins).foldl (fun a w =>
    if w.length <= p.oracle then a &&& (f ^^^ intersection f ms w) else a)
    (intersection f ms pins)

def stable (p : Problem) : Nat → Word → Bool
  | 0, _ => false
  | fuel+1, pins =>
    let a := visible p pins
    let gain := ((cube p.live).zipIdx).filterMap fun (v,i) =>
      let x := Int.ofNat (i+1)
      if pins.contains x || pins.contains (-x) then none
      else if a &&& v == 0 then some (-x)
      else if a &&& v == a then some x else none
    a != 0 && (gain.isEmpty || (!pins.isEmpty && stable p fuel (pins ++ gain)))

def trial (p : Problem) (s : Word) := hit p.bans s || stable p (p.live+1) s
def check_cert (p : Problem) (ls : List Step) : Bool :=
  proofOK p ls && (flagMasks p).foldl Nat.land (full p.bits) == 0 &&
  survivors p == 0 && minimalOK p && (heads p).all (batch p) && (signed p.live p.seedCap).all (trial p)

-- A closed projected proof exists, the base cube has no input model,
-- every short projection is accounted for, and each admissible seed stalls.
def MathematicalClaim (p : Problem) : Prop :=
  (∃ steps, proofOK p steps = true) ∧ (flagMasks p).foldl Nat.land (full p.bits) = 0 ∧
  survivors p = 0 ∧ minimalOK p = true ∧
  (∀ h ∈ heads p, ∀ v ∈ tails p h, exactAt p (resources p) (cube p.bits) v = true) ∧
  ∀ s ∈ signed p.live p.seedCap, hit p.bans s = false → stable p (p.live+1) s = true

theorem sound (p : Problem) (ls : List Step) (h : check_cert p ls = true) :
    MathematicalClaim p := by
  simp only [check_cert, batch, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hp, he⟩, hc⟩, hm⟩, ha⟩, ht⟩ := h
  refine ⟨⟨ls, hp⟩, he, hc, hm, ha, ?_⟩
  intro s hs hadm
  simpa [trial, hadm] using ht s hs
"""
