module

public import ChallengeModel

/-!
# Challenge statements

The shared models are in `ChallengeModel`. The theorem declarations below are the
statement interface. Build `Solution` for the proofs and `Audit` to compare the
independently elaborated declarations.
-/

@[expose] public section

set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

open scoped BigOperators Matrix ComplexConjugate Polynomial

/-! ## Finite-field multiplication -/

namespace RhoFloor.FiniteFieldMulMCFloor

open Polynomial RhoFloor.MulMCSuperLogStarFloor RhoFloor.MulMCBoundedDepthLinearFloor

theorem fieldMulQuad_quadRank_eq_two_n {K : Type} [Field K] [Algebra (ZMod 2) K]
    [FiniteDimensional (ZMod 2) K] {n : ℕ} (hn : Module.finrank (ZMod 2) K = n)
    {lam : K →ₗ[ZMod 2] ZMod 2} (hlam : lam ≠ 0) :
    quadRank (fieldMulQuad_isQuad lam) = 2 * n := by sorry

theorem mc_gf2nMul_ge_two_n_sub_1 {P : Polynomial (ZMod 2)} {n : ℕ}
    (hn : 1 ≤ n) (hP : Irreducible P) (hdeg : P.natDegree = n)
    (C : MCCircuit (n + n) n) (hC : C.computes (gf2nMul P n)) :
    2 * n - 1 ≤ C.mcSize := by sorry

theorem b2_nl_gf2nMul_ge_two_n_sub_1 {P : Polynomial (ZMod 2)} {n : ℕ}
    (hn : 1 ≤ n) (hP : Irreducible P) (hdeg : P.natDegree = n)
    (C : B2Circuit (n + n) n) (hC : C.computes (gf2nMul P n)) :
    2 * n - 1 ≤ C.nonlinearGateCount := by sorry

theorem mc_gf2nMul_ge_two_n_of_le_nine {P : Polynomial (ZMod 2)} {n : ℕ}
    (hn3 : 3 ≤ n) (hn9 : n ≤ 9) (hP : Irreducible P) (hdeg : P.natDegree = n)
    (C : MCCircuit (n + n) n) (hC : C.computes (gf2nMul P n)) :
    2 * n ≤ C.mcSize := by sorry

theorem polyAES_irreducible : Irreducible polyAES ∧ polyAES.natDegree = 8 := by sorry

theorem mc_gf2_2_eq_3 :
    (∀ C : MCCircuit (2 + 2) 2, C.computes (gf2nMul polyGF4 2) → 3 ≤ C.mcSize) ∧
    (∃ C : MCCircuit (2 + 2) 2, C.mcSize = 3 ∧ C.computes (gf2nMul polyGF4 2)) := by sorry

theorem mc_gf2_3_eq_6 :
    (∀ C : MCCircuit (3 + 3) 3, C.computes (gf2nMul polyGF8 3) → 6 ≤ C.mcSize) ∧
    (∃ C : MCCircuit (3 + 3) 3, C.mcSize = 6 ∧ C.computes (gf2nMul polyGF8 3)) := by sorry

theorem mc_gf2_4_le_9 :
    ∃ C : MCCircuit (4 + 4) 4, C.mcSize = 9 ∧ C.computes (gf2nMul polyGF16 4) := by sorry

theorem mc_aes_gf2_8_ge_16 (C : MCCircuit (8 + 8) 8) (hC : C.computes (gf2nMul polyAES 8)) :
    16 ≤ C.mcSize := by sorry

theorem mc_aes_gf2_8_le_24 :
    ∃ C : MCCircuit (8 + 8) 8, C.mcSize = 24 ∧ C.computes (gf2nMul polyAES 8) := by sorry

theorem mc_gcm_gf2_128_ge_255
    (C : MCCircuit (128 + 128) 128) (hC : C.computes (gf2nGaloisMul 128 (by omega))) :
    255 ≤ C.mcSize := by sorry

theorem mc_nist_b233_ge_465
    (C : MCCircuit (233 + 233) 233) (hC : C.computes (gf2nGaloisMul 233 (by omega))) :
    465 ≤ C.mcSize := by sorry

theorem mc_nist_b283_ge_565
    (C : MCCircuit (283 + 283) 283) (hC : C.computes (gf2nGaloisMul 283 (by omega))) :
    565 ≤ C.mcSize := by sorry

theorem gf2nMul_deg2_griesmer_linear {P : Polynomial (ZMod 2)} {n : ℕ}
    (hn : 1 ≤ n) (hP : Irreducible P) (hdeg : P.natDegree = n)
    (C : MCCircuit (n + n) n) (hC : C.computes (gf2nMul P n)) (hdeg2 : IsDeg2Program C.prog) :
    3 * n ≤ C.mcSize + Nat.clog 2 n + 2 := by sorry

theorem gf2nMul_deg2_elias_bassalygo_linear {P : Polynomial (ZMod 2)} {n : ℕ}
    (hn : 1 ≤ n) (hP : Irreducible P) (hdeg : P.natDegree = n)
    (C : MCCircuit (n + n) n) (hC : C.computes (gf2nMul P n)) (hdeg2 : IsDeg2Program C.prog) :
    82 * n ≤ 25 * C.mcSize + 246 * Nat.clog 2 (C.mcSize + 1) + 257 := by sorry

theorem gf2nMul_deg2_mrrw1_floor :
    ∃ N0 : ℕ, ∀ n ≥ N0, ∀ {P : Polynomial (ZMod 2)},
      Irreducible P → P.natDegree = n →
      ∀ (C : MCCircuit (n + n) n), C.computes (gf2nMul P n) → IsDeg2Program C.prog →
      1761 * n ≤ 500 * C.mcSize := by sorry

theorem aes_poly_deg2_mc_ge_20
    (C : MCCircuit (8 + 8) 8) (hC : C.computes (gf2nMul polyAES 8)) (hdeg2 : IsDeg2Program C.prog) :
    20 ≤ C.mcSize := by sorry

theorem gcm_gf2_128_deg2_mc_ge_425 {K : Type} [Field K] [Algebra (ZMod 2) K]
    (b : Module.Basis (Fin 128) (ZMod 2) K)
    (C : MCCircuit (128 + 128) 128) (hC : C.computes (fieldMulBool b)) (hdeg2 : IsDeg2Program C.prog) :
    425 ≤ C.mcSize := by sorry

theorem nist_b233_deg2_mc_ge_790 {K : Type} [Field K] [Algebra (ZMod 2) K]
    (b : Module.Basis (Fin 233) (ZMod 2) K)
    (C : MCCircuit (233 + 233) 233) (hC : C.computes (fieldMulBool b)) (hdeg2 : IsDeg2Program C.prog) :
    790 ≤ C.mcSize := by sorry

theorem nist_b283_deg2_mc_ge_964 {K : Type} [Field K] [Algebra (ZMod 2) K]
    (b : Module.Basis (Fin 283) (ZMod 2) K)
    (C : MCCircuit (283 + 283) 283) (hC : C.computes (fieldMulBool b)) (hdeg2 : IsDeg2Program C.prog) :
    964 ≤ C.mcSize := by sorry

theorem gf2nMul_depth2_layer_bottleneck {P : Polynomial (ZMod 2)} {n : ℕ}
    (hn : 1 ≤ n) (hP : Irreducible P) (hdeg : P.natDegree = n)
    (C : MCCircuit (n + n) n) (hC : C.computes (gf2nMul P n))
    (hd2 : mcCircuit_multDepth C ≤ 2) :
    (progLayerCount C.prog 1 + progLayerCount C.prog 2 = C.mcSize) ∧
    (2 * C.mcSize + 4 < 5 * n → n - 1 ≤ progLayerCount C.prog 2) ∧
    (3 * n ≤ C.mcSize + progLayerCount C.prog 1 + Nat.clog 2 n + 2) := by sorry

end RhoFloor.FiniteFieldMulMCFloor
