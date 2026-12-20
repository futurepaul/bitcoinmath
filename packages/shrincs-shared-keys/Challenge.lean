module

public import Std

/-!
# Two keys with shared stateful slots

At scale k, keys A and B have (2k, 4k) jobs and (3k, 5k) slots.
Each saved job uses a slot on its own key or one fallback.
Only saved fallbacks count. A crash can waste slots but saves no jobs.
-/

@[expose] public section

namespace Shrincs.SharedKeys

/-! ## Use available slots before fallback -/

/-- Both rules allow new members on retry. Only resize permits a new total -/
inductive Rule where
  | fixed
  | resize

/-- The two counts name a nonempty batch of pending jobs before the first save -/
def Batch (k x y : Nat) := x ≤ 2 * k ∧ y ≤ 4 * k ∧ 0 < x + y

/-- Both bounds apply to each outcome, so they constrain the same schedule -/
structure Budget where
  count : Nat
  price : Nat

/-- Each saved fallback costs two abstract units on A and one on B -/
def Fits (q : Budget) (a b : Nat) := a + b ≤ q.count ∧ 2 * a + b ≤ q.price

/-- Fallbacks for n jobs and c slots after saving i jobs and losing min(r, c − i) slots -/
def cost (n c i r : Nat) := (i - c) + ((n - i) - (c - i - r))

/-- Two full crashes after the first save -/
def late (n c x : Nat) := cost n c x (2 * (n - x))

/-- One full crash before each save -/
def splitCost (n c x u : Nat) := cost n (c - x) u (n - u)

/-- Two full crashes before either save -/
def early (n c x u : Nat) := n - (c - x - u)

/-- All possible losses while the remaining jobs wait for the last save.
An aggregate loss through f crashes is any count up to f times the remaining
jobs, capped at the slots left after saving the first batch -/
def Tail (k a b x y f : Nat) (h : Budget) : Prop :=
  ∀ r s, r ≤ f * (2 * k - x) → r ≤ a - x → s ≤ f * (4 * k - y) → s ≤ b - y →
    Fits h (cost (2 * k) a x r) (cost (4 * k) b y s)

/-- A winning policy with at most two saves and two crashes. Each key offers as
many slots as possible, so the first attempt offers x and y. After a save,
all remaining jobs must fit in one save. After two crashes only the balances matter.
The retry choice follows the first loss and precedes both possible outcomes -/
def Play (rule : Rule) (k : Nat) (h : Budget) : Prop :=
  ∃ x y, Batch k x y ∧ Tail k (3 * k) (5 * k) x y 2 h ∧
  ∀ i j, i ≤ x → j ≤ y →
    ∃ u v, Batch k u v ∧ (rule = .fixed → x + y = u + v) ∧
      Tail k (3 * k - i) (5 * k - j) u v 1 h ∧
      ∀ r s, r ≤ u → r ≤ 3 * k - i → s ≤ v → s ≤ 5 * k - j →
        Fits h (2 * k - (3 * k - i - r)) (4 * k - (5 * k - j - s))

/-- Full loss at the three possible placements of the two crashes -/
def Certificate (rule : Rule) (k : Nat) (h : Budget) (x y u v : Nat) : Prop :=
  Batch k x y ∧ Batch k u v ∧ (rule = .fixed → x + y = u + v) ∧
  Fits h (late (2 * k) (3 * k) x) (late (4 * k) (5 * k) y) ∧
  Fits h (splitCost (2 * k) (3 * k) x u) (splitCost (4 * k) (5 * k) y v) ∧
  Fits h (early (2 * k) (3 * k) x u) (early (4 * k) (5 * k) y v)

/-- Twice the count covers even an all-A outcome -/
def Budget.ofCount (h : Nat) : Budget := ⟨h, 2 * h⟩

/-- A single schedule must meet the count limit for every allowed outcome -/
def Win (rule : Rule) (k h : Nat) := Play rule k (.ofCount h)

/-- The ceiling of 16k divided by five -/
def fixedBudget (k : Nat) := (16 * k + 4) / 5

/-- Feasible count h and price w for 96r jobs with resizing and exhaustion, r positive -/
def Region (r h w : Nat) : Prop :=
  48 * r ≤ h ∧ 58 * r ≤ w ∧
    ((272 * r ≤ w + 4 * h ∧ 168 * r ≤ w + 2 * h) ∨ (50 * r ≤ h ∧ 120 * r ≤ w + h))

/-! ## Allow fallback even when a slot is available -/

/-- A strategy for jobs (a, b), slots (c, d), at most l saves, at most f crashes
and h saved fallbacks. A specified width applies to every attempt.

In a step, (p, q) jobs use slots and (i, j) choose fallback before the outcome.
On success, (a, b) jobs and (c, d) slots remain. On a crash, all jobs stay
pending and (r, s) of the offered slots remain available in addition to (c, d) -/
inductive Can (width : Option Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Prop
  | done {c d l f h} : Can width 0 0 c d l f h
  | step {a b c d l f h p q i j}
      (nonempty : 0 < p + i + q + j)
      (size : ∀ w, width = some w → p + i + q + j = w)
      (save : Can width a b c d l f h)
      (crash : ∀ g, f = g + 1 → ∀ r s, r ≤ p → s ≤ q →
        Can width (p + i + a) (q + j + b) (c + r) (d + s) (l + 1) g (i + j + h)) :
      Can width (p + i + a) (q + j + b) (c + p) (d + q) (l + 1) f (i + j + h)

end Shrincs.SharedKeys
