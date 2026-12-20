module

public import Std

/-!
# Independent jobs with a fixed list of batch sizes

Each list entry is the remaining attempt count of one unfinished job.
Equal entries represent separate resources. Only an exhausted job uses fallback.
-/

@[expose] public section
namespace SaveCapacity
open List

/-- A crash can consume zero or one attempt per selected job -/
inductive Loss : List Nat → List Nat → Prop
  | nil : Loss [] []
  | cons {a b xs ys} : b ≤ a → a ≤ b + 1 → Loss xs ys → Loss (a :: xs) (b :: ys)

/-- A sum over jobs, with multiplicity -/
def mass (w : Nat → Nat) (xs : List Nat) : Nat := (xs.map w).sum

/-- Indicator for a job that needs fallback on a successful save -/
def emptyCost (a : Nat) : Nat := if a = 0 then 1 else 0

/-- `Win plan f d xs` guarantees completion from balances `xs` with at most `f` interruptions
and `d` saved fallback results. Each step selects members before the outcome.
A save removes the entire batch. An interruption keeps the size and permits fresh membership -/
inductive Win : List Nat → Nat → Nat → List Nat → Prop
  | done {f d} : Win [] f d []
  | step {plan f d xs k batch rest credit}
      (split : xs.Perm (batch ++ rest))
      (size : batch.length = k)
      (bill : mass emptyCost batch + credit = d)
      (save : Win plan f credit rest)
      (crash : ∀ g, f = g + 1 → ∀ ys, Loss batch ys → Win (k :: plan) g d (ys ++ rest)) :
      Win (k :: plan) f d xs

/-- Legal fixed plan. Unused saves need no padding -/
def Legal (B : Nat) (plan : List Nat) : Prop := ∀ k ∈ plan, 1 ≤ k ∧ k ≤ B

/-- A fixed plan for `n` jobs with `t` attempts each, at most `L` atomic saves, cap `B`,
at most `F` interruptions and at most one saved fallback result -/
def Feasible (t L B F n : Nat) : Prop :=
  ∃ plan, plan.length ≤ L ∧ Legal B plan ∧ Win plan F 1 (replicate n t)

/-- Size of the batch with l saves to go at the quadratic threshold -/
def width (t B l : Nat) :=
  min B (if t = 2 then l else if l = 2 then 1 else if l = 3 then 2 else l)

/-- Sum of the capped entries, with the largest batch used first -/
def total (t B : Nat) : Nat → Nat
  | 0 => 0
  | l + 1 => total t B l + width t B (l + 1)

/-- The reverse order of the capped entries -/
def batches (t B : Nat) : Nat → List Nat
  | 0 => []
  | l + 1 => width t B (l + 1) :: batches t B l

/-- A concrete guarantee and the adjacent impossibility -/
def Boundary (t L B f n : Nat) : Prop :=
  Feasible t L B f n ∧ ¬Feasible t L B f (n + 1)

end SaveCapacity
