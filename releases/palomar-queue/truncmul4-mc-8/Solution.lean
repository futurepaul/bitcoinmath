module

public import TruncMul4MC8

/-!
# Solution Module for `truncmul4-mc-8`

Exports complete, pure-kernel proofs of all 6 headline theorems stated in
`Challenge.lean` under the exact same declaration names and syntactically
identical types in namespace `TruncMul4MC8`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruncMul4MC8

/-- Unrestricted lower bound `MC(TruncMul₄) ≥ 8`. -/
theorem mc_truncMul4_ge_8 (C : MCCircuit 8 4) (hC : C.computes truncMul4) :
    8 ≤ C.mcSize :=
  Internal.mc_truncMul4_ge_8 C hC

/-- Matching depth-1 upper bound `qMC(TruncMul₄) ≤ 8` (and hence `MC(TruncMul₄) ≤ 8`). -/
theorem mc_truncMul4_le_8 : HasDepth1QMC truncMul4 8 :=
  Internal.mc_truncMul4_le_8

/-- Depth-1 lower bound `qMC(TruncMul₄) ≥ 8` (no 7-gate depth-1 circuit). -/
theorem not_qmc_truncMul4_7 : ¬ HasDepth1QMC truncMul4 7 :=
  Internal.not_qmc_truncMul4_7

/-- Unrestricted lower bound `MC(CycMul₄) ≥ 8`. -/
theorem mc_cycMul4_ge_8 (C : MCCircuit 8 4) (hC : C.computes cycMul4) :
    8 ≤ C.mcSize :=
  Internal.mc_cycMul4_ge_8 C hC

/-- Matching depth-1 upper bound `qMC(CycMul₄) ≤ 8` (and hence `MC(CycMul₄) ≤ 8`). -/
theorem mc_cycMul4_le_8 : HasDepth1QMC cycMul4 8 :=
  Internal.mc_cycMul4_le_8

/-- Depth-1 lower bound `qMC(CycMul₄) ≥ 8` (no 7-gate depth-1 circuit). -/
theorem not_qmc_cycMul4_7 : ¬ HasDepth1QMC cycMul4 7 :=
  Internal.not_qmc_cycMul4_7

end TruncMul4MC8
