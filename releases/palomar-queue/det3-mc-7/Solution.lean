module

public import Det3MC7

/-!
# Solution Module for `det3-mc-7`

Exports complete, pure-kernel proofs of all 18 headline theorems stated in
`Challenge.lean` under the exact same declaration names and syntactically
identical types in namespace `Det3MC7`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Det3MC7

/-! ## Target A: `det₃` and Hyperplane Slices -/

/-- Upper bound `MC(det₃) ≤ 8`. -/
theorem mc_det3_le_8 :
    ∃ C : MCCircuit 9 1, C.mcSize = 8 ∧ C.computes (fun _ => det3) :=
  Internal.mc_det3_le_8

/-- Unrestricted lower bound `MC(det₃) ≥ 7`. -/
theorem mc_det3_ge_7 (C : MCCircuit 9 1) (hC : C.computes (fun _ => det3)) :
    7 ≤ C.mcSize :=
  Internal.mc_det3_ge_7 C hC

/-- Upper bound `MC(det₃|_{a=0}) ≤ 6`. -/
theorem mc_det3_rk1_a0_le_6 :
    ∃ C : MCCircuit 8 1, C.mcSize = 6 ∧ C.computes (fun _ => det3_rk1_a0) :=
  Internal.mc_det3_rk1_a0_le_6

/-- Unrestricted lower bound `MC(det₃|_{a=0}) ≥ 6`. -/
theorem mc_det3_rk1_a0_ge_6 (C : MCCircuit 8 1) (hC : C.computes (fun _ => det3_rk1_a0)) :
    6 ≤ C.mcSize :=
  Internal.mc_det3_rk1_a0_ge_6 C hC

/-- Upper bound `MC(det₃|_{a=1}) ≤ 6`. -/
theorem mc_det3_rk1_a1_le_6 :
    ∃ C : MCCircuit 8 1, C.mcSize = 6 ∧ C.computes (fun _ => det3_rk1_a1) :=
  Internal.mc_det3_rk1_a1_le_6

/-- Upper bound `MC(det₃|_{a+e=0}) ≤ 7`. -/
theorem mc_det3_rk2_a0_le_7 :
    ∃ C : MCCircuit 8 1, C.mcSize = 7 ∧ C.computes (fun _ => det3_rk2_a0) :=
  Internal.mc_det3_rk2_a0_le_7

/-- Upper bound `MC(det₃|_{a+e=1}) ≤ 7`. -/
theorem mc_det3_rk2_a1_le_7 :
    ∃ C : MCCircuit 8 1, C.mcSize = 7 ∧ C.computes (fun _ => det3_rk2_a1) :=
  Internal.mc_det3_rk2_a1_le_7

/-- Unrestricted lower bound `MC(det₃|_{a+e=1}) ≥ 6`. -/
theorem mc_det3_rk2_a1_ge_6 (C : MCCircuit 8 1)
    (hC : C.computes (fun _ => det3_rk2_a1)) : 6 ≤ C.mcSize :=
  Internal.mc_det3_rk2_a1_ge_6 C hC

/-- Upper bound `MC(det₃|_{tr=0}) ≤ 7`. -/
theorem mc_det3_rk3_tr0_le_7 :
    ∃ C : MCCircuit 8 1, C.mcSize = 7 ∧ C.computes (fun _ => det3_rk3_tr0) :=
  Internal.mc_det3_rk3_tr0_le_7

/-- Unrestricted lower bound `MC(det₃|_{tr=0}) ≥ 6`. -/
theorem mc_det3_rk3_tr0_ge_6 (C : MCCircuit 8 1)
    (hC : C.computes (fun _ => det3_rk3_tr0)) : 6 ≤ C.mcSize :=
  Internal.mc_det3_rk3_tr0_ge_6 C hC

/-! ## Target B: `TruncMul₅` and Infinite Family `TruncMulₙ` -/

/-- Depth-1 upper bound `qMC(TruncMul₅) ≤ 11` (and hence `MC(TruncMul₅) ≤ 11`). -/
theorem mc_truncMul5_le_11 : HasDepth1QMC (truncMul 5) 11 :=
  Internal.mc_truncMul5_le_11

/-- Inductive lower-bound step `MC(TruncMul_{n+1}) ≥ MC(TruncMul_n) + 2` for all `n ≥ 1`. -/
theorem mc_truncMul_step (n : ℕ) (hn : 1 ≤ n) (B : ℕ)
    (hB : ∀ C : MCCircuit (2 * n) n, C.computes (truncMul n) → B ≤ C.mcSize) :
    ∀ C : MCCircuit (2 * (n + 1)) (n + 1), C.computes (truncMul (n + 1)) → B + 2 ≤ C.mcSize :=
  Internal.mc_truncMul_step n hn B hB

/-- Multi-step lift `MC(TruncMul_{k+d}) ≥ B + 2d` from a base lower bound `MC(TruncMul_k) ≥ B` (`k ≥ 1`). -/
theorem mc_truncMul_ge_of_base (k B : ℕ) (hk : 1 ≤ k)
    (hB : ∀ C : MCCircuit (2 * k) k, C.computes (truncMul k) → B ≤ C.mcSize) :
    ∀ (d : ℕ) (C : MCCircuit (2 * (k + d)) (k + d)),
      C.computes (truncMul (k + d)) → B + 2 * d ≤ C.mcSize :=
  Internal.mc_truncMul_ge_of_base k B hk hB

/-- Conditional lower bound `MC(TruncMul₅) ≥ 10` given `MC(TruncMul₄) ≥ 8`. -/
theorem mc_truncMul5_ge_10_of_truncMul4
    (h4 : ∀ C : MCCircuit 8 4, C.computes (truncMul 4) → 8 ≤ C.mcSize)
    (C : MCCircuit 10 5) (hC : C.computes (truncMul 5)) : 10 ≤ C.mcSize :=
  Internal.mc_truncMul5_ge_10_of_truncMul4 h4 C hC

/-- Conditional infinite-family lower bound `MC(TruncMul_n) ≥ 2n` (`n ≥ 4`) given `MC(TruncMul₄) ≥ 8`. -/
theorem mc_truncMul_ge_two_mul_of_truncMul4
    (h4 : ∀ C : MCCircuit 8 4, C.computes (truncMul 4) → 8 ≤ C.mcSize)
    (n : ℕ) (hn : 4 ≤ n) (C : MCCircuit (2 * n) n) (hC : C.computes (truncMul n)) :
    2 * n ≤ C.mcSize :=
  Internal.mc_truncMul_ge_two_mul_of_truncMul4 h4 n hn C hC

/-- Unrestricted lower bound `MC(TruncMul₃) ≥ 5`. -/
theorem mc_truncMul3_ge_5 (C : MCCircuit 6 3) (hC : C.computes (truncMul 3)) :
    5 ≤ C.mcSize :=
  Internal.mc_truncMul3_ge_5 C hC

/-- Unrestricted infinite-family lower bound `MC(TruncMul_n) ≥ 2n - 1` for all `n ≥ 3`. -/
theorem mc_truncMul_ge_two_mul_sub_one (n : ℕ) (hn : 3 ≤ n)
    (C : MCCircuit (2 * n) n) (hC : C.computes (truncMul n)) : 2 * n - 1 ≤ C.mcSize :=
  Internal.mc_truncMul_ge_two_mul_sub_one n hn C hC

/-- Unrestricted lower bound `MC(TruncMul₅) ≥ 9`. -/
theorem mc_truncMul5_ge_9 (C : MCCircuit 10 5) (hC : C.computes (truncMul 5)) :
    9 ≤ C.mcSize :=
  Internal.mc_truncMul5_ge_9 C hC

end Det3MC7
