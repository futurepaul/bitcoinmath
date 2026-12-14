module

public import BiasSharingGF2n

/-!
# Solution Module for `bias-sharing-gf2n-mc`

Exports complete, kernel-checked proofs of all 30 headline theorems stated in `Challenge.lean`
under the exact same declaration names and syntactically identical types in namespace
`BiasSharingGF2n`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace BiasSharingGF2n

open scoped BigOperators Polynomial
open Polynomial Finset

/-! ### Part I: Unrestricted Non-Quadratic Bias-Sharing Lower Bounds -/

/-- Baseline abstract product-program bias-sharing lower bound: `d + m - 1 ≤ G` for `d ≥ 2`. -/
theorem sharing_program_ge_d_add_m_sub_1 {X : Type*} [Fintype X] [Nonempty X]
    {V S : Submodule (ZMod 2) (X → ZMod 2)} (hVS : V ≤ S)
    {G d m : ℕ} (hd : 2 ≤ d) (hbias : HasBiasBound V S m)
    {p : Fin G → (X → ZMod 2)} (hp : IsProductProgram V p)
    {F : Fin d → (X → ZMod 2)} (hFS : ∀ i, F i ∈ S)
    (hFindep : ∀ c : Fin d → ZMod 2, linComb c F ∈ V → c = 0)
    (hS : S ≤ prefixSpan V p G) :
    d + m - 1 ≤ G :=
  Proofs.sharing_program_ge_d_add_m_sub_1 hVS hd hbias hp hFS hFindep hS

/-- Equality-slack abstract product-program bias-sharing lower bound: `d + m ≤ G` for all
`d ≥ 2` and `m ≥ 3`. -/
theorem sharing_program_ge_d_add_m {X : Type*} [Fintype X] [Nonempty X]
    {V S : Submodule (ZMod 2) (X → ZMod 2)} (hVS : V ≤ S)
    {G d m : ℕ} (hd : 2 ≤ d) (hm : 3 ≤ m) (hbias : HasBiasBound V S m)
    {p : Fin G → (X → ZMod 2)} (hp : IsProductProgram V p)
    {F : Fin d → (X → ZMod 2)} (hFS : ∀ i, F i ∈ S)
    (hFindep : ∀ c : Fin d → ZMod 2, linComb c F ∈ V → c = 0)
    (hS : S ≤ prefixSpan V p G) :
    d + m ≤ G :=
  Proofs.sharing_program_ge_d_add_m hVS hd hm hbias hp hFS hFindep hS

/-- Main abstract product-program bias-sharing lower bound: `d + m + 1 ≤ G` for all
`d ≥ 2` and `m ≥ 5`. -/
theorem sharing_program_ge_d_add_m_add_1 {X : Type*} [Fintype X] [Nonempty X]
    {V S : Submodule (ZMod 2) (X → ZMod 2)} (hVS : V ≤ S)
    {G d m : ℕ} (hd : 2 ≤ d) (hm : 5 ≤ m) (hbias : HasBiasBound V S m)
    {p : Fin G → (X → ZMod 2)} (hp : IsProductProgram V p)
    {F : Fin d → (X → ZMod 2)} (hFS : ∀ i, F i ∈ S)
    (hFindep : ∀ c : Fin d → ZMod 2, linComb c F ∈ V → c = 0)
    (hS : S ≤ prefixSpan V p G) :
    d + m + 1 ≤ G :=
  Proofs.sharing_program_ge_d_add_m_add_1 hVS hd hm hbias hp hFS hFindep hS

/-- Unrestricted arbitrary-depth `MCCircuit` bias-sharing lower bound: `d + m ≤ C.mcSize`
for all `d ≥ 2` and `m ≥ 3`. -/
theorem sharing_mcCircuit_ge_d_add_m {N d m : ℕ} (hd : 2 ≤ d) (hm : 3 ≤ m)
    {F : (Fin N → Bool) → Fin d → Bool}
    (hFindep : ∀ c : Fin d → ZMod 2, linComb c (fun i x => boolToZ2 (F x i)) ∈ affSubspace N → c = 0)
    (hbias : HasBiasBound (affSubspace N)
      (affSubspace N ⊔ Submodule.span (ZMod 2) (Set.range fun i : Fin d => fun x => boolToZ2 (F x i))) m)
    (C : MCCircuit N d) (hC : C.computes F) :
    d + m ≤ C.mcSize :=
  Proofs.sharing_mcCircuit_ge_d_add_m hd hm hFindep hbias C hC

/-- Main unrestricted arbitrary-depth `MCCircuit` bias-sharing lower bound: `d + m + 1 ≤ C.mcSize`
for all `d ≥ 2` and `m ≥ 5`. -/
theorem sharing_mcCircuit_ge_d_add_m_add_1 {N d m : ℕ} (hd : 2 ≤ d) (hm : 5 ≤ m)
    {F : (Fin N → Bool) → Fin d → Bool}
    (hFindep : ∀ c : Fin d → ZMod 2, linComb c (fun i x => boolToZ2 (F x i)) ∈ affSubspace N → c = 0)
    (hbias : HasBiasBound (affSubspace N)
      (affSubspace N ⊔ Submodule.span (ZMod 2) (Set.range fun i : Fin d => fun x => boolToZ2 (F x i))) m)
    (C : MCCircuit N d) (hC : C.computes F) :
    d + m + 1 ≤ C.mcSize :=
  Proofs.sharing_mcCircuit_ge_d_add_m_add_1 hd hm hFindep hbias C hC

/-- Unrestricted arbitrary-depth full-`B₂` nonlinear-gate bias-sharing lower bound:
`d + m ≤ C.nonlinearGateCount` for all `d ≥ 2` and `m ≥ 3`. -/
theorem sharing_b2Circuit_nl_ge_d_add_m {N d m : ℕ} (hd : 2 ≤ d) (hm : 3 ≤ m)
    {F : (Fin N → Bool) → Fin d → Bool}
    (hFindep : ∀ c : Fin d → ZMod 2, linComb c (fun i x => boolToZ2 (F x i)) ∈ affSubspace N → c = 0)
    (hbias : HasBiasBound (affSubspace N)
      (affSubspace N ⊔ Submodule.span (ZMod 2) (Set.range fun i : Fin d => fun x => boolToZ2 (F x i))) m)
    (C : B2Circuit N d) (hC : C.computes F) :
    d + m ≤ C.nonlinearGateCount :=
  Proofs.sharing_b2Circuit_nl_ge_d_add_m hd hm hFindep hbias C hC

/-- Main unrestricted arbitrary-depth full-`B₂` nonlinear-gate bias-sharing lower bound:
`d + m + 1 ≤ C.nonlinearGateCount` for all `d ≥ 2` and `m ≥ 5`. -/
theorem sharing_b2Circuit_nl_ge_d_add_m_add_1 {N d m : ℕ} (hd : 2 ≤ d) (hm : 5 ≤ m)
    {F : (Fin N → Bool) → Fin d → Bool}
    (hFindep : ∀ c : Fin d → ZMod 2, linComb c (fun i x => boolToZ2 (F x i)) ∈ affSubspace N → c = 0)
    (hbias : HasBiasBound (affSubspace N)
      (affSubspace N ⊔ Submodule.span (ZMod 2) (Set.range fun i : Fin d => fun x => boolToZ2 (F x i))) m)
    (C : B2Circuit N d) (hC : C.computes F) :
    d + m + 1 ≤ C.nonlinearGateCount :=
  Proofs.sharing_b2Circuit_nl_ge_d_add_m_add_1 hd hm hFindep hbias C hC

/-! ### Part II: Formal Threshold Sharpness Witnesses -/

/-- Exactness of the `m ≥ 3` threshold for `d + m`: at `d = 2, m = 2`, there exist a map `F`
and an `MCCircuit (3 + 3) 2` of size `3 = d + m - 1` computing `F` whose outputs are linearly
independent modulo affine functions and satisfy `HasBiasBound` with parameter `m = 2`. -/
theorem sharpness_m2_d2_three_ands :
    ∃ (F : (Fin (3 + 3) → Bool) → Fin 2 → Bool) (C : MCCircuit (3 + 3) 2),
      C.mcSize = 3 ∧ C.computes F ∧
      (∀ c : Fin 2 → ZMod 2, linComb c (fun i x => boolToZ2 (F x i)) ∈ affSubspace (3 + 3) → c = 0) ∧
      HasBiasBound (affSubspace (3 + 3))
        (affSubspace (3 + 3) ⊔ Submodule.span (ZMod 2)
          (Set.range fun i : Fin 2 => fun x => boolToZ2 (F x i))) 2 :=
  Proofs.sharpness_m2_d2_three_ands

/-- Exactness of the `m ≥ 5` threshold for `d + m + 1`: at `d = 2, m = 4`, there exist a map `F`
and an `MCCircuit (6 + 6) 2` of size `6 = d + m` computing `F` whose outputs are linearly
independent modulo affine functions and satisfy `HasBiasBound` with parameter `m = 4`. -/
theorem sharpness_m4_d2_six_ands :
    ∃ (F : (Fin (6 + 6) → Bool) → Fin 2 → Bool) (C : MCCircuit (6 + 6) 2),
      C.mcSize = 6 ∧ C.computes F ∧
      (∀ c : Fin 2 → ZMod 2, linComb c (fun i x => boolToZ2 (F x i)) ∈ affSubspace (6 + 6) → c = 0) ∧
      HasBiasBound (affSubspace (6 + 6))
        (affSubspace (6 + 6) ⊔ Submodule.span (ZMod 2)
          (Set.range fun i : Fin 2 => fun x => boolToZ2 (F x i))) 4 :=
  Proofs.sharpness_m4_d2_six_ands

/-! ### Part III: Universal Quadratic-Map Polar-Rank Sharing Bounds -/

/-- Universal quadratic-map sharing bound (`d + m` for `d ≥ 2, m ≥ 3`): any quadratic map whose
nonzero output combinations all have polar rank `≥ 2m` requires at least `d + m` AND gates. -/
theorem quadMap_mcCircuit_ge_d_add_m {N d m : ℕ} (hd : 2 ≤ d) (hm : 3 ≤ m)
    (F : (Fin N → Bool) → Fin d → Bool)
    (Q : Fin d → F2Fun (Fin N → ZMod 2))
    (hFQ : ∀ x i, boolToZ2 (F x i) = Q i (boolVecToZ2 N x))
    (hrk : ∀ c : Fin d → ZMod 2, c ≠ 0 →
      ∃ hq : IsQuad (fun v => ∑ i : Fin d, c i * Q i v), 2 * m ≤ quadRank hq)
    (C : MCCircuit N d) (hC : C.computes F) :
    d + m ≤ C.mcSize :=
  Proofs.quadMap_mcCircuit_ge_d_add_m hd hm F Q hFQ hrk C hC

/-- Universal quadratic-map sharing bound (`d + m + 1` for `d ≥ 2, m ≥ 5`): any quadratic map whose
nonzero output combinations all have polar rank `≥ 2m` requires at least `d + m + 1` AND gates. -/
theorem quadMap_mcCircuit_ge_d_add_m_add_1 {N d m : ℕ} (hd : 2 ≤ d) (hm : 5 ≤ m)
    (F : (Fin N → Bool) → Fin d → Bool)
    (Q : Fin d → F2Fun (Fin N → ZMod 2))
    (hFQ : ∀ x i, boolToZ2 (F x i) = Q i (boolVecToZ2 N x))
    (hrk : ∀ c : Fin d → ZMod 2, c ≠ 0 →
      ∃ hq : IsQuad (fun v => ∑ i : Fin d, c i * Q i v), 2 * m ≤ quadRank hq)
    (C : MCCircuit N d) (hC : C.computes F) :
    d + m + 1 ≤ C.mcSize :=
  Proofs.quadMap_mcCircuit_ge_d_add_m_add_1 hd hm F Q hFQ hrk C hC

/-! ### Part IV: General Unrestricted `GF(2^n)` Multiplication Corollaries -/

/-- Basis-independent unrestricted `GF(2^n)` multiplication lower bound: `2n ≤ C.mcSize`
for all `n ≥ 3`. -/
theorem mc_fieldMulBool_ge_two_n {K : Type} [Field K] [Algebra (ZMod 2) K]
    {n : ℕ} (hn : 3 ≤ n) (b : Module.Basis (Fin n) (ZMod 2) K)
    (C : MCCircuit (n + n) n) (hC : C.computes (fieldMulBool b)) :
    2 * n ≤ C.mcSize :=
  Proofs.mc_fieldMulBool_ge_two_n hn b C hC

/-- Basis-independent unrestricted `GF(2^n)` multiplication lower bound: `2n + 1 ≤ C.mcSize`
for all `n ≥ 5`. -/
theorem mc_fieldMulBool_ge_two_n_add_1 {K : Type} [Field K] [Algebra (ZMod 2) K]
    {n : ℕ} (hn : 5 ≤ n) (b : Module.Basis (Fin n) (ZMod 2) K)
    (C : MCCircuit (n + n) n) (hC : C.computes (fieldMulBool b)) :
    2 * n + 1 ≤ C.mcSize :=
  Proofs.mc_fieldMulBool_ge_two_n_add_1 hn b C hC

/-- Polynomial-modulus unrestricted `GF(2^n)` multiplication lower bound: `2n ≤ C.mcSize`
for all `n ≥ 3` and every irreducible degree-`n` modulus `P`. -/
theorem mc_gf2nMul_ge_two_n {P : Polynomial (ZMod 2)} {n : ℕ} (hn : 3 ≤ n)
    (hP : Irreducible P) (hdeg : P.natDegree = n)
    (C : MCCircuit (n + n) n) (hC : C.computes (gf2nMul P n)) :
    2 * n ≤ C.mcSize :=
  Proofs.mc_gf2nMul_ge_two_n hn hP hdeg C hC

/-- Polynomial-modulus unrestricted `GF(2^n)` multiplication lower bound: `2n + 1 ≤ C.mcSize`
for all `n ≥ 5` and every irreducible degree-`n` modulus `P`. -/
theorem mc_gf2nMul_ge_two_n_add_1 {P : Polynomial (ZMod 2)} {n : ℕ} (hn : 5 ≤ n)
    (hP : Irreducible P) (hdeg : P.natDegree = n)
    (C : MCCircuit (n + n) n) (hC : C.computes (gf2nMul P n)) :
    2 * n + 1 ≤ C.mcSize :=
  Proofs.mc_gf2nMul_ge_two_n_add_1 hn hP hdeg C hC

/-- Unrestricted `GaloisField 2 n` multiplication lower bound: `2n ≤ C.mcSize` for all `n ≥ 3`. -/
theorem mc_gf2nGaloisMul_ge_two_n {n : ℕ} (hn : 3 ≤ n)
    (C : MCCircuit (n + n) n) (hC : C.computes (gf2nGaloisMul n (by omega))) :
    2 * n ≤ C.mcSize :=
  Proofs.mc_gf2nGaloisMul_ge_two_n hn C hC

/-- Unrestricted `GaloisField 2 n` multiplication lower bound: `2n + 1 ≤ C.mcSize` for all `n ≥ 5`. -/
theorem mc_gf2nGaloisMul_ge_two_n_add_1 {n : ℕ} (hn : 5 ≤ n)
    (C : MCCircuit (n + n) n) (hC : C.computes (gf2nGaloisMul n (by omega))) :
    2 * n + 1 ≤ C.mcSize :=
  Proofs.mc_gf2nGaloisMul_ge_two_n_add_1 hn C hC

/-- Basis-independent full-`B₂` nonlinear-gate lower bound for `GF(2^n)`:
`2n ≤ C.nonlinearGateCount` for all `n ≥ 3`. -/
theorem b2_nl_fieldMulBool_ge_two_n {K : Type} [Field K] [Algebra (ZMod 2) K]
    {n : ℕ} (hn : 3 ≤ n) (b : Module.Basis (Fin n) (ZMod 2) K)
    (C : B2Circuit (n + n) n) (hC : C.computes (fieldMulBool b)) :
    2 * n ≤ C.nonlinearGateCount :=
  Proofs.b2_nl_fieldMulBool_ge_two_n hn b C hC

/-- Basis-independent full-`B₂` nonlinear-gate lower bound for `GF(2^n)`:
`2n + 1 ≤ C.nonlinearGateCount` for all `n ≥ 5`. -/
theorem b2_nl_fieldMulBool_ge_two_n_add_1 {K : Type} [Field K] [Algebra (ZMod 2) K]
    {n : ℕ} (hn : 5 ≤ n) (b : Module.Basis (Fin n) (ZMod 2) K)
    (C : B2Circuit (n + n) n) (hC : C.computes (fieldMulBool b)) :
    2 * n + 1 ≤ C.nonlinearGateCount :=
  Proofs.b2_nl_fieldMulBool_ge_two_n_add_1 hn b C hC

/-- Polynomial-modulus full-`B₂` nonlinear-gate lower bound for `GF(2^n)`:
`2n + 1 ≤ C.nonlinearGateCount` for all `n ≥ 5` and every irreducible degree-`n` modulus `P`. -/
theorem b2_nl_gf2nMul_ge_two_n_add_1 {P : Polynomial (ZMod 2)} {n : ℕ} (hn : 5 ≤ n)
    (hP : Irreducible P) (hdeg : P.natDegree = n)
    (C : B2Circuit (n + n) n) (hC : C.computes (gf2nMul P n)) :
    2 * n + 1 ≤ C.nonlinearGateCount :=
  Proofs.b2_nl_gf2nMul_ge_two_n_add_1 hn hP hdeg C hC

/-- Canonical `GaloisField 2 n` full-`B₂` nonlinear-gate lower bound:
`2n + 1 ≤ C.nonlinearGateCount` for all `n ≥ 5`. -/
theorem b2_nl_gf2nGaloisMul_ge_two_n_add_1 {n : ℕ} (hn : 5 ≤ n)
    (C : B2Circuit (n + n) n) (hC : C.computes (gf2nGaloisMul n (by omega))) :
    2 * n + 1 ≤ C.nonlinearGateCount :=
  Proofs.b2_nl_gf2nGaloisMul_ge_two_n_add_1 hn C hC

/-! ### Part V: Concrete Cryptographic Unrestricted Multiplication Floors -/

/-- `GF(2^5)` (`X^5 + X^2 + 1`): unrestricted `MCCircuit` lower bound `11 ≤ C.mcSize`. -/
theorem mc_gf2_5_ge_11 (C : MCCircuit (5 + 5) 5) (hC : C.computes (gf2nMul polyGF32 5)) :
    11 ≤ C.mcSize :=
  Proofs.mc_gf2_5_ge_11 C hC

/-- AES `GF(2^8)` (`X^8 + X^4 + X^3 + X + 1`): unrestricted `MCCircuit` lower bound `17 ≤ C.mcSize`. -/
theorem mc_aes_gf2_8_ge_17 (C : MCCircuit (8 + 8) 8) (hC : C.computes (gf2nMul polyAES 8)) :
    17 ≤ C.mcSize :=
  Proofs.mc_aes_gf2_8_ge_17 C hC

/-- AES `GF(2^8)` (`X^8 + X^4 + X^3 + X + 1`): unrestricted full-`B₂` nonlinear-gate lower bound
`17 ≤ C.nonlinearGateCount`. -/
theorem b2_nl_aes_gf2_8_ge_17 (C : B2Circuit (8 + 8) 8) (hC : C.computes (gf2nMul polyAES 8)) :
    17 ≤ C.nonlinearGateCount :=
  Proofs.b2_nl_aes_gf2_8_ge_17 C hC

/-- GCM `GF(2^{128})`: unrestricted `MCCircuit` lower bound `257 ≤ C.mcSize`. -/
theorem mc_gcm_gf2_128_ge_257
    (C : MCCircuit (128 + 128) 128) (hC : C.computes (gf2nGaloisMul 128 (by omega))) :
    257 ≤ C.mcSize :=
  Proofs.mc_gcm_gf2_128_ge_257 C hC

/-- GCM `GF(2^{128})`: unrestricted full-`B₂` nonlinear-gate lower bound
`257 ≤ C.nonlinearGateCount`. -/
theorem b2_nl_gcm_gf2_128_ge_257
    (C : B2Circuit (128 + 128) 128) (hC : C.computes (gf2nGaloisMul 128 (by omega))) :
    257 ≤ C.nonlinearGateCount :=
  Proofs.b2_nl_gcm_gf2_128_ge_257 C hC

/-- NIST B-233 `GF(2^{233})`: unrestricted `MCCircuit` lower bound `467 ≤ C.mcSize`. -/
theorem mc_nist_b233_ge_467
    (C : MCCircuit (233 + 233) 233) (hC : C.computes (gf2nGaloisMul 233 (by omega))) :
    467 ≤ C.mcSize :=
  Proofs.mc_nist_b233_ge_467 C hC

/-- NIST B-233 `GF(2^{233})`: unrestricted full-`B₂` nonlinear-gate lower bound
`467 ≤ C.nonlinearGateCount`. -/
theorem b2_nl_nist_b233_ge_467
    (C : B2Circuit (233 + 233) 233) (hC : C.computes (gf2nGaloisMul 233 (by omega))) :
    467 ≤ C.nonlinearGateCount :=
  Proofs.b2_nl_nist_b233_ge_467 C hC

/-- NIST B-283 `GF(2^{283})`: unrestricted `MCCircuit` lower bound `567 ≤ C.mcSize`. -/
theorem mc_nist_b283_ge_567
    (C : MCCircuit (283 + 283) 283) (hC : C.computes (gf2nGaloisMul 283 (by omega))) :
    567 ≤ C.mcSize :=
  Proofs.mc_nist_b283_ge_567 C hC

/-- NIST B-283 `GF(2^{283})`: unrestricted full-`B₂` nonlinear-gate lower bound
`567 ≤ C.nonlinearGateCount`. -/
theorem b2_nl_nist_b283_ge_567
    (C : B2Circuit (283 + 283) 283) (hC : C.computes (gf2nGaloisMul 283 (by omega))) :
    567 ≤ C.nonlinearGateCount :=
  Proofs.b2_nl_nist_b283_ge_567 C hC

end BiasSharingGF2n
