module

public import Solution
meta import Lean

/-!
# Exact small instances and foundations
-/

open Shrincs.SharedKeys

-- the same six jobs under both fallback rules, for every count cap
example (h : Nat) : Win .fixed 1 h ↔ 4 ≤ h :=
  exact_fixed (by decide)

example (h : Nat) : Win .resize 1 h ↔ 3 ≤ h :=
  exact_resize (by decide)

example (h : Nat) : Can (some 3) 2 4 3 5 2 2 h ↔ 2 ≤ h :=
  two_saves (k := 1) (by decide) (by simp)

example (h : Nat) : Can none 2 4 3 5 2 2 h ↔ 2 ≤ h :=
  two_saves (k := 1) (by decide) (by simp)

-- full losses after, around and before the first save, in that order
example : ((late 2 3 1, late 4 5 2), (splitCost 2 3 1 1, splitCost 4 5 2 2),
    (early 2 3 1 1, early 4 5 2 2)) = ((1, 2), (1, 2), (1, 3)) := by decide

example : ((late 2 3 0, late 4 5 3), (splitCost 2 3 0 1, splitCost 4 5 3 1),
    (early 2 3 0 1, early 4 5 3 1)) = ((2, 1), (0, 3), (0, 3)) := by decide

example (h : Nat) : Win .fixed 5 h ↔ 16 ≤ h :=
  exact_fixed (by decide)

-- a width of 13 permits a change of membership on retry
example : Certificate .fixed 5 (.ofCount 16) 9 4 0 13 := by
  simp [Certificate, Batch, Budget.ofCount, Fits, late, splitCost, early, cost]

-- both witnesses and the sharp lower bounds at the price jump
example : Certificate .resize 16 ⟨49, 76⟩ 0 50 16 15 := by
  simp [Certificate, Batch, Fits, late, splitCost, early, cost]

example : Certificate .resize 16 ⟨50, 70⟩ 24 14 12 32 := by
  simp [Certificate, Batch, Fits, late, splitCost, early, cost]

example (w : Nat) :
    (Play .resize 16 ⟨49, w⟩ ↔ 76 ≤ w) ∧ (Play .resize 16 ⟨50, w⟩ ↔ 70 ≤ w) :=
  jump (r := 1) (by decide)

#print axioms no_crashes
#print axioms three_paths
#print axioms resize_policy
#print axioms fixed_policy
#print axioms exact_resize
#print axioms exact_fixed
#print axioms gap
#print axioms price_lower
#print axioms count_first
#print axioms fixed_price
#print axioms optimal_price
#print axioms frontier
#print axioms discontinuity
#print axioms jump
#print axioms Can.pool
#print axioms rotate
#print axioms exact_rotation
#print axioms two_saves

-- check the imported declarations directly so that new proofs are covered too
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let some idx := env.getModuleIdx? `Solution
    | throwError "Missing Solution module"
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for decl in env.header.moduleData[idx.toNat]!.constants do
    if let .thmInfo thm := decl then
      for ax in ← Lean.collectAxioms thm.name do
        unless allowed.contains ax do
          throwError "Unexpected foundation {ax} in {thm.name}"
