import B2SuperlinearDistinctness.Defs
import B2SuperlinearDistinctness.CircuitOps
import B2SuperlinearDistinctness.UpperBound
import B2SuperlinearDistinctness.B2ToNet
import B2SuperlinearDistinctness.SuperlinearBound

/-!
# B2SuperlinearDistinctness — Library Root

Exports the full unrestricted `B_2` circuit model, explicit computable Element Distinctness
families, linear-size `B2Circuit → Net` compiler, explicit `≤ 4 n^2` upper bounds, non-constancy,
and unconditional `Ω(n (log n)^σ)` superlinear full-`B_2` circuit lower bounds.
-/
