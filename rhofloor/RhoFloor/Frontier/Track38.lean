/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import RhoFloor.Frontier.Track38.ExteriorCert
public import RhoFloor.Frontier.Track38.P521Cert15A
public import RhoFloor.Frontier.Track38.P521Cert15B
public import RhoFloor.Frontier.Track38.SecpCert12A
public import RhoFloor.Frontier.Track38.SecpCert12B
public import RhoFloor.Frontier.Track38.BeyondDegreeCore
public import RhoFloor.Frontier.Track38.StripEngine
public import RhoFloor.Frontier.Track38.P521Record1053
public import RhoFloor.Frontier.Track38.SecpRecord518
public import RhoFloor.Frontier.Track38.UnaryFieldMC

/-!
# Track 38 — Beyond Boyar–Find Degree Filtration & Unconditional Unary Prime-Field / Elliptic `MC`, `B₂`, and `MAJ ∘ XOR` Floors

Blueprint **B3.1** (`Army 1 × Army 2`): pure-kernel Lean 4 formalization across two independent fronts
with zero heavy Era-2 shards and zero custom kernel option overrides.

## Front A — Beyond the Boyar–Find `D + r - 2` Barrier & New Literal Prime-Field Multiplication Records
1. **Universal Top-Degree `D`-Blade Decomposability, 3-Term Plücker & Hodge-Dual `rank ≤ 2` Cross-Matrix Obstructions** (`Track38/BeyondDegreeCore.lean`):
   - `mcProgram_affine_topDegree_blade`, `mcCircuit_topDegree_blade_det`
   - `plucker_three_term_zero`, `hodge_dual_cross_rank_le_two`
   - `mc_ge_add_sub_one_of_plucker_obstruction`, `b2_nl_ge_add_sub_one_of_plucker_obstruction`
   - `mc_ge_add_sub_one_of_crossDet3_obstruction`, `b2_nl_ge_add_sub_one_of_crossDet3_obstruction`
   - Infinite sharp separation family `beyondSharpTarget_mc_ge_add_sub_one` (`∀ D ≥ 2, r ≥ 2`, degree `≤ D`, `MC, B₂ NL ≥ D + r - 1`).
   - Literal modular multiplication strictly past Boyar–Find `D + r - 2` on canonical valid pairs:
     - `modMul_253_mc_ge_21_on_valid`, `modMul_253_b2_nl_ge_21_on_valid` (`p = 253`: `20 → 21`).
     - `modMul_509_mc_ge_24_on_valid`, `modMul_509_b2_nl_ge_24_on_valid` (`p = 509`: `23 → 24`).
2. **New Literal `NIST P-521` Modular Multiplication Record `≥ 1,053`** (`Track38/P521Record1053.lean`):
   - `p521_modMul_mc_ge_1053_on_valid`, `p521_modMul_b2_nl_ge_1053_on_valid` (`k = 15, D = 534, r = 521`, surpassing Track 28's `1,052`).
3. **New Literal Bitcoin `secp256k1` Modular Multiplication Record `≥ 518`** (`Track38/SecpRecord518.lean`):
   - `secp256k1_modMul_mc_ge_518_on_valid`, `secp256k1_modMul_b2_nl_ge_518_on_valid` (`k = 12, D = 264, r = 256`, surpassing Track 28's `515` by `+3`).

## Front B — Unconditional Arbitrary-Depth `MC`, Full-`B₂`, and `MAJ ∘ XOR` Floors for Unary Bitcoin `secp256k1` & `NIST P-521` Operations (`Track38/UnaryFieldMC.lean`)
Using our exact quadratic Gauss sum modulus (`= √p`), Track 18's unconditional sharp elliptic Weil bounds,
a tightened 2-term Lyapunov Riesz–Weil constant (`λ₂ = 1323/1000`, `Cw₂ = 263/200`), and twin-invariant
paired-sine minorants:
1. **Unary Modular Squaring Single-Bit LSB (`bit 0`) & Literal MSB (`bit 255` / `bit 520`):**
   - `secp256k1_quad_lsb_floors`, `secp256k1_quad_msb_floors`: `MC, B₂ NL ≥ 22`, `MAJ ∘ XOR ≥ 3,900,000`.
   - `p521_quad_lsb_floors`, `p521_quad_msb_floors`: `MC, B₂ NL ≥ 47`, `MAJ ∘ XOR ≥ 180,000,000,000,000`.
2. **Multi-Output & Canonical Full-Width Unary Modular Squaring (`x ↦ x² mod p`, `0 ≤ x < p`):**
   - `secp256k1_quad_low32_and_full_mc_ge_32`: `MC, B₂ NL ≥ 32` (32 low bits & full-width canonical).
   - `secp256k1_quad_low27_track25_sharing_ge_30`: `MC, B₂ NL ≥ 30` via Track 25 bias-sharing (`d = 27, m_bias = 3`).
   - `p521_quad_low95_and_full_mc_ge_95`: `MC, B₂ NL ≥ 95` (95 low bits & full-width canonical).
   - `p521_quad_low88_track25_sharing_ge_91`: `MC, B₂ NL ≥ 91` via Track 25 bias-sharing (`d = 88, m_bias = 3`).
3. **Unary `QR_p` Modular Square Root (`y ↦ bit_{255/520}(even-√y)` & `y ↦ LSB(small-√y)`, promise-only on `MC`, `B₂`, and `MAJ ∘ XOR`):**
   - `secp256k1_qr_sqrt_floors`: `MC, B₂ NL ≥ 21`, promise-only `MAJ ∘ XOR ≥ 1,900,000`.
   - `p521_qr_sqrt_floors`: `MC, B₂ NL ≥ 46`, promise-only `MAJ ∘ XOR ≥ 90,000,000,000,000`.
4. **Forward Elliptic Point Decompression (`y² = x³ + 7` BIP-340 `lift_x` & `y² = x³ - 3x + b₅₂₁` `NIST P-521`, promise-only on `MC`, `B₂`, and `MAJ ∘ XOR`):**
   - `secp256k1_forward_lift_x_floors`: `MC, B₂ NL ≥ 19`, promise-only `MAJ ∘ XOR ≥ 480,000`.
   - `p521_forward_decompress_floors`: `MC, B₂ NL ≥ 44`, promise-only `MAJ ∘ XOR ≥ 22,000,000,000,000`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 1024

namespace RhoFloor.Frontier.Track38

open scoped Classical
open RhoFloor.BitcoinPQShrincsVsP521Floor (p521_p p521_b)

/-- **Track 38 Master Capstone Theorem (`Army 1 × Army 2`, Blueprint B3.1):**
Single zero-hypothesis conjunction bundling every Front A and Front B flagship lower bound proved
across the `Track38/*` submodules. -/
theorem track38_master_capstone :
    -- Front A1: Infinite sharp separation strictly past Boyar–Find `D + r - 2`
    (∀ (D r : ℕ) (_hD : 2 ≤ D) (hr : 2 ≤ r),
      (∀ k : Fin r, (fun z => boolToZ2 (beyondSharpTarget D r (by omega) z k)) ∈ PolyLe ((D - 2) + (r + r)) D) ∧
      (∀ C : MCCircuit ((D - 2) + (r + r)) r, C.computes (beyondSharpTarget D r (by omega)) → D + r - 1 ≤ C.mcSize) ∧
      (∀ B : B2Circuit ((D - 2) + (r + r)) r, B.computes (beyondSharpTarget D r (by omega)) → D + r - 1 ≤ B.nonlinearGateCount)) ∧
    -- Front A2: Literal modular multiplication strictly past Boyar–Find (`p = 253`: 20 → 21, `p = 509`: 23 → 24)
    ((∀ C : MCCircuit (8 + 8) 8, C.computesOn (ValidModMulPair 8 253) (modMulBits 8 253) → 21 ≤ C.mcSize) ∧
     (∀ B : B2Circuit (8 + 8) 8, B.computesOn (ValidModMulPair 8 253) (modMulBits 8 253) → 21 ≤ B.nonlinearGateCount) ∧
     (∀ C : MCCircuit (9 + 9) 9, C.computesOn (ValidModMulPair 9 509) (modMulBits 9 509) → 24 ≤ C.mcSize) ∧
     (∀ B : B2Circuit (9 + 9) 9, B.computesOn (ValidModMulPair 9 509) (modMulBits 9 509) → 24 ≤ B.nonlinearGateCount)) ∧
    -- Front A3: New literal `NIST P-521` modular multiplication record (`≥ 1,053` on valid pairs)
    ((∀ C : MCCircuit (521 + 521) 521, C.computesOn ValidP521Pair p521MulBits → 1053 ≤ C.mcSize) ∧
     (∀ B : B2Circuit (521 + 521) 521, B.computesOn ValidP521Pair p521MulBits → 1053 ≤ B.nonlinearGateCount)) ∧
    -- Front A4: New literal Bitcoin `secp256k1` modular multiplication record (`≥ 518` on valid pairs)
    ((∀ C : MCCircuit (256 + 256) 256, C.computesOn ValidSecp256k1Pair secp256k1MulBits → 518 ≤ C.mcSize) ∧
     (∀ B : B2Circuit (256 + 256) 256, B.computesOn ValidSecp256k1Pair secp256k1MulBits → 518 ≤ B.nonlinearGateCount)) ∧
    -- Front B1: Unary modular squaring single-bit LSB & literal MSB (`secp256k1` 22 / 3.9e6; `P-521` 47 / 1.8e14)
    ((∀ C : MCCircuit 255 1, (∀ x, C.eval x ⟨0, Nat.zero_lt_one⟩ = secpQuadLSB x) → 22 ≤ C.mcSize) ∧
     (∀ B : B2Circuit 255 1, (∀ x, B.eval x ⟨0, Nat.zero_lt_one⟩ = secpQuadLSB x) → 22 ≤ B.nonlinearGateCount) ∧
     (∀ s : ℕ, Track33.ComputedByMajOfPolyDeg 1 s (fun x => Track33.z2SignR (Track25.boolToZ2 (secpQuadLSB x))) → 3_900_000 ≤ s) ∧
     (∀ C : MCCircuit 255 1, (∀ x, C.eval x ⟨0, Nat.zero_lt_one⟩ = secpQuadMSB x) → 22 ≤ C.mcSize) ∧
     (∀ B : B2Circuit 255 1, (∀ x, B.eval x ⟨0, Nat.zero_lt_one⟩ = secpQuadMSB x) → 22 ≤ B.nonlinearGateCount) ∧
     (∀ s : ℕ, Track33.ComputedByMajOfPolyDeg 1 s (fun x => Track33.z2SignR (Track25.boolToZ2 (secpQuadMSB x))) → 3_900_000 ≤ s) ∧
     (∀ C : MCCircuit 520 1, (∀ x, C.eval x ⟨0, Nat.zero_lt_one⟩ = p521QuadLSB x) → 47 ≤ C.mcSize) ∧
     (∀ B : B2Circuit 520 1, (∀ x, B.eval x ⟨0, Nat.zero_lt_one⟩ = p521QuadLSB x) → 47 ≤ B.nonlinearGateCount) ∧
     (∀ s : ℕ, Track33.ComputedByMajOfPolyDeg 1 s (fun x => Track33.z2SignR (Track25.boolToZ2 (p521QuadLSB x))) → 180_000_000_000_000 ≤ s) ∧
     (∀ C : MCCircuit 520 1, (∀ x, C.eval x ⟨0, Nat.zero_lt_one⟩ = p521QuadMSB x) → 47 ≤ C.mcSize) ∧
     (∀ B : B2Circuit 520 1, (∀ x, B.eval x ⟨0, Nat.zero_lt_one⟩ = p521QuadMSB x) → 47 ≤ B.nonlinearGateCount) ∧
     (∀ s : ℕ, Track33.ComputedByMajOfPolyDeg 1 s (fun x => Track33.z2SignR (Track25.boolToZ2 (p521QuadMSB x))) → 180_000_000_000_000 ≤ s)) ∧
    -- Front B2: Multi-output & full-width canonical unary squaring (`secp256k1` ≥ 32 & Track 25 ≥ 30; `P-521` ≥ 95 & Track 25 ≥ 91)
    ((∀ C : MCCircuit 255 32, C.computes (secpQuadLow 32) → 32 ≤ C.mcSize) ∧
     (∀ B : B2Circuit 255 32, B.computes (secpQuadLow 32) → 32 ≤ B.nonlinearGateCount) ∧
     (∀ C : MCCircuit 256 256, (∀ x : Fin 256 → Bool, Track33.bitDecode x < Secp256k1.p → C.eval x = secpQuadFull x) → 32 ≤ C.mcSize) ∧
     (∀ B : B2Circuit 256 256, (∀ x : Fin 256 → Bool, Track33.bitDecode x < Secp256k1.p → B.eval x = secpQuadFull x) → 32 ≤ B.nonlinearGateCount) ∧
     (∀ C : MCCircuit 255 27, C.computes (secpQuadLow 27) → 30 ≤ C.mcSize) ∧
     (∀ B : B2Circuit 255 27, B.computes (secpQuadLow 27) → 30 ≤ B.nonlinearGateCount) ∧
     (∀ C : MCCircuit 520 95, C.computes (p521QuadLow 95) → 95 ≤ C.mcSize) ∧
     (∀ B : B2Circuit 520 95, B.computes (p521QuadLow 95) → 95 ≤ B.nonlinearGateCount) ∧
     (∀ C : MCCircuit 521 521, (∀ x : Fin 521 → Bool, Track33.bitDecode x < p521_p → C.eval x = p521QuadFull x) → 95 ≤ C.mcSize) ∧
     (∀ B : B2Circuit 521 521, (∀ x : Fin 521 → Bool, Track33.bitDecode x < p521_p → B.eval x = p521QuadFull x) → 95 ≤ B.nonlinearGateCount) ∧
     (∀ C : MCCircuit 520 88, C.computes (p521QuadLow 88) → 91 ≤ C.mcSize) ∧
     (∀ B : B2Circuit 520 88, B.computes (p521QuadLow 88) → 91 ≤ B.nonlinearGateCount)) ∧
    -- Front B3: Unary `QR_p` modular square root (`secp256k1` ≥ 21 / promise-only 1.9e6; `P-521` ≥ 46 / promise-only 9e13)
    (((∀ C : MCCircuit 255 1,
        (∀ y : Fin 255 → Bool, (∃ t : ZMod Secp256k1.p, t ≠ 0 ∧ t ^ 2 = (Track33.bitDecode y : ZMod Secp256k1.p)) →
          C.eval y ⟨0, Nat.zero_lt_one⟩ = secpSqrtEvenMSB y) → 21 ≤ C.mcSize) ∧
      (∀ B : B2Circuit 255 1,
        (∀ y : Fin 255 → Bool, (∃ t : ZMod Secp256k1.p, t ≠ 0 ∧ t ^ 2 = (Track33.bitDecode y : ZMod Secp256k1.p)) →
          B.eval y ⟨0, Nat.zero_lt_one⟩ = secpSqrtEvenMSB y) → 21 ≤ B.nonlinearGateCount) ∧
      (∀ s : ℕ, Track33.ComputedByMajOfPolyDeg 1 s
        (fun y => if ∃ t : ZMod Secp256k1.p, t ≠ 0 ∧ t ^ 2 = (Track33.bitDecode y : ZMod Secp256k1.p)
          then Track33.z2SignR (Track25.boolToZ2 (secpSqrtEvenMSB y)) else 0) → 1_900_000 ≤ s) ∧
      (∀ C : MCCircuit 255 1,
        (∀ y : Fin 255 → Bool, (∃ t : ZMod Secp256k1.p, t ≠ 0 ∧ t ^ 2 = (Track33.bitDecode y : ZMod Secp256k1.p)) →
          C.eval y ⟨0, Nat.zero_lt_one⟩ = secpSqrtSmallLSB y) → 21 ≤ C.mcSize) ∧
      (∀ B : B2Circuit 255 1,
        (∀ y : Fin 255 → Bool, (∃ t : ZMod Secp256k1.p, t ≠ 0 ∧ t ^ 2 = (Track33.bitDecode y : ZMod Secp256k1.p)) →
          B.eval y ⟨0, Nat.zero_lt_one⟩ = secpSqrtSmallLSB y) → 21 ≤ B.nonlinearGateCount) ∧
      (∀ s : ℕ, Track33.ComputedByMajOfPolyDeg 1 s
        (fun y => if ∃ t : ZMod Secp256k1.p, t ≠ 0 ∧ t ^ 2 = (Track33.bitDecode y : ZMod Secp256k1.p)
          then Track33.z2SignR (Track25.boolToZ2 (secpSqrtSmallLSB y)) else 0) → 1_900_000 ≤ s)) ∧
     ((∀ C : MCCircuit 520 1,
        (∀ y : Fin 520 → Bool, (∃ t : ZMod p521_p, t ≠ 0 ∧ t ^ 2 = (Track33.bitDecode y : ZMod p521_p)) →
          C.eval y ⟨0, Nat.zero_lt_one⟩ = p521SqrtEvenMSB y) → 46 ≤ C.mcSize) ∧
      (∀ B : B2Circuit 520 1,
        (∀ y : Fin 520 → Bool, (∃ t : ZMod p521_p, t ≠ 0 ∧ t ^ 2 = (Track33.bitDecode y : ZMod p521_p)) →
          B.eval y ⟨0, Nat.zero_lt_one⟩ = p521SqrtEvenMSB y) → 46 ≤ B.nonlinearGateCount) ∧
      (∀ s : ℕ, Track33.ComputedByMajOfPolyDeg 1 s
        (fun y => if ∃ t : ZMod p521_p, t ≠ 0 ∧ t ^ 2 = (Track33.bitDecode y : ZMod p521_p)
          then Track33.z2SignR (Track25.boolToZ2 (p521SqrtEvenMSB y)) else 0) → 90_000_000_000_000 ≤ s) ∧
      (∀ C : MCCircuit 520 1,
        (∀ y : Fin 520 → Bool, (∃ t : ZMod p521_p, t ≠ 0 ∧ t ^ 2 = (Track33.bitDecode y : ZMod p521_p)) →
          C.eval y ⟨0, Nat.zero_lt_one⟩ = p521SqrtSmallLSB y) → 46 ≤ C.mcSize) ∧
      (∀ B : B2Circuit 520 1,
        (∀ y : Fin 520 → Bool, (∃ t : ZMod p521_p, t ≠ 0 ∧ t ^ 2 = (Track33.bitDecode y : ZMod p521_p)) →
          B.eval y ⟨0, Nat.zero_lt_one⟩ = p521SqrtSmallLSB y) → 46 ≤ B.nonlinearGateCount) ∧
      (∀ s : ℕ, Track33.ComputedByMajOfPolyDeg 1 s
        (fun y => if ∃ t : ZMod p521_p, t ≠ 0 ∧ t ^ 2 = (Track33.bitDecode y : ZMod p521_p)
          then Track33.z2SignR (Track25.boolToZ2 (p521SqrtSmallLSB y)) else 0) → 90_000_000_000_000 ≤ s))) ∧
    -- Front B4: Forward Bitcoin BIP-340 `lift_x` (`≥ 19` / promise-only `480k`) & `NIST P-521` decompression (`≥ 44` / promise-only `2.2e13`)
    (((∀ C : MCCircuit 255 1,
        (∀ x : Fin 255 → Bool, (∃ y : ZMod Secp256k1.p, y ≠ 0 ∧ y ^ 2 = (Track33.bitDecode x : ZMod Secp256k1.p) ^ 3 + 7) →
          C.eval x ⟨0, Nat.zero_lt_one⟩ = secpLiftXEvenMSB x) → 19 ≤ C.mcSize) ∧
      (∀ B : B2Circuit 255 1,
        (∀ x : Fin 255 → Bool, (∃ y : ZMod Secp256k1.p, y ≠ 0 ∧ y ^ 2 = (Track33.bitDecode x : ZMod Secp256k1.p) ^ 3 + 7) →
          B.eval x ⟨0, Nat.zero_lt_one⟩ = secpLiftXEvenMSB x) → 19 ≤ B.nonlinearGateCount) ∧
      (∀ s : ℕ, Track33.ComputedByMajOfPolyDeg 1 s
        (fun x => if ∃ y : ZMod Secp256k1.p, y ≠ 0 ∧ y ^ 2 = (Track33.bitDecode x : ZMod Secp256k1.p) ^ 3 + 7
          then Track33.z2SignR (Track25.boolToZ2 (secpLiftXEvenMSB x)) else 0) → 480_000 ≤ s) ∧
      (∀ C : MCCircuit 255 1,
        (∀ x : Fin 255 → Bool, (∃ y : ZMod Secp256k1.p, y ≠ 0 ∧ y ^ 2 = (Track33.bitDecode x : ZMod Secp256k1.p) ^ 3 + 7) →
          C.eval x ⟨0, Nat.zero_lt_one⟩ = secpLiftXSmallLSB x) → 19 ≤ C.mcSize) ∧
      (∀ B : B2Circuit 255 1,
        (∀ x : Fin 255 → Bool, (∃ y : ZMod Secp256k1.p, y ≠ 0 ∧ y ^ 2 = (Track33.bitDecode x : ZMod Secp256k1.p) ^ 3 + 7) →
          B.eval x ⟨0, Nat.zero_lt_one⟩ = secpLiftXSmallLSB x) → 19 ≤ B.nonlinearGateCount) ∧
      (∀ s : ℕ, Track33.ComputedByMajOfPolyDeg 1 s
        (fun x => if ∃ y : ZMod Secp256k1.p, y ≠ 0 ∧ y ^ 2 = (Track33.bitDecode x : ZMod Secp256k1.p) ^ 3 + 7
          then Track33.z2SignR (Track25.boolToZ2 (secpLiftXSmallLSB x)) else 0) → 480_000 ≤ s)) ∧
     ((∀ C : MCCircuit 520 1,
        (∀ x : Fin 520 → Bool, (∃ y : ZMod p521_p, y ≠ 0 ∧
          y ^ 2 = (Track33.bitDecode x : ZMod p521_p) ^ 3 + (-3 : ZMod p521_p) * (Track33.bitDecode x : ZMod p521_p) + (p521_b : ZMod p521_p)) →
          C.eval x ⟨0, Nat.zero_lt_one⟩ = p521DecompressEvenMSB x) → 44 ≤ C.mcSize) ∧
      (∀ B : B2Circuit 520 1,
        (∀ x : Fin 520 → Bool, (∃ y : ZMod p521_p, y ≠ 0 ∧
          y ^ 2 = (Track33.bitDecode x : ZMod p521_p) ^ 3 + (-3 : ZMod p521_p) * (Track33.bitDecode x : ZMod p521_p) + (p521_b : ZMod p521_p)) →
          B.eval x ⟨0, Nat.zero_lt_one⟩ = p521DecompressEvenMSB x) → 44 ≤ B.nonlinearGateCount) ∧
      (∀ s : ℕ, Track33.ComputedByMajOfPolyDeg 1 s
        (fun x => if ∃ y : ZMod p521_p, y ≠ 0 ∧
          y ^ 2 = (Track33.bitDecode x : ZMod p521_p) ^ 3 + (-3 : ZMod p521_p) * (Track33.bitDecode x : ZMod p521_p) + (p521_b : ZMod p521_p)
          then Track33.z2SignR (Track25.boolToZ2 (p521DecompressEvenMSB x)) else 0) → 22_000_000_000_000 ≤ s) ∧
      (∀ C : MCCircuit 520 1,
        (∀ x : Fin 520 → Bool, (∃ y : ZMod p521_p, y ≠ 0 ∧
          y ^ 2 = (Track33.bitDecode x : ZMod p521_p) ^ 3 + (-3 : ZMod p521_p) * (Track33.bitDecode x : ZMod p521_p) + (p521_b : ZMod p521_p)) →
          C.eval x ⟨0, Nat.zero_lt_one⟩ = p521DecompressSmallLSB x) → 44 ≤ C.mcSize) ∧
      (∀ B : B2Circuit 520 1,
        (∀ x : Fin 520 → Bool, (∃ y : ZMod p521_p, y ≠ 0 ∧
          y ^ 2 = (Track33.bitDecode x : ZMod p521_p) ^ 3 + (-3 : ZMod p521_p) * (Track33.bitDecode x : ZMod p521_p) + (p521_b : ZMod p521_p)) →
          B.eval x ⟨0, Nat.zero_lt_one⟩ = p521DecompressSmallLSB x) → 44 ≤ B.nonlinearGateCount) ∧
      (∀ s : ℕ, Track33.ComputedByMajOfPolyDeg 1 s
        (fun x => if ∃ y : ZMod p521_p, y ≠ 0 ∧
          y ^ 2 = (Track33.bitDecode x : ZMod p521_p) ^ 3 + (-3 : ZMod p521_p) * (Track33.bitDecode x : ZMod p521_p) + (p521_b : ZMod p521_p)
          then Track33.z2SignR (Track25.boolToZ2 (p521DecompressSmallLSB x)) else 0) → 22_000_000_000_000 ≤ s))) :=
  ⟨fun D r hD hr => beyondSharpTarget_mc_ge_add_sub_one D r hD hr,
   ⟨modMul_253_mc_ge_21_on_valid, modMul_253_b2_nl_ge_21_on_valid,
    modMul_509_mc_ge_24_on_valid, modMul_509_b2_nl_ge_24_on_valid⟩,
   ⟨p521_modMul_mc_ge_1053_on_valid, p521_modMul_b2_nl_ge_1053_on_valid⟩,
   ⟨secp256k1_modMul_mc_ge_518_on_valid, secp256k1_modMul_b2_nl_ge_518_on_valid⟩,
   ⟨secp256k1_quad_lsb_floors.1, secp256k1_quad_lsb_floors.2.1, secp256k1_quad_lsb_floors.2.2,
    secp256k1_quad_msb_floors.1, secp256k1_quad_msb_floors.2.1, secp256k1_quad_msb_floors.2.2,
    p521_quad_lsb_floors.1, p521_quad_lsb_floors.2.1, p521_quad_lsb_floors.2.2,
    p521_quad_msb_floors.1, p521_quad_msb_floors.2.1, p521_quad_msb_floors.2.2⟩,
   ⟨secp256k1_quad_low32_and_full_mc_ge_32.1, secp256k1_quad_low32_and_full_mc_ge_32.2.1,
    secp256k1_quad_low32_and_full_mc_ge_32.2.2.1, secp256k1_quad_low32_and_full_mc_ge_32.2.2.2,
    secp256k1_quad_low27_track25_sharing_ge_30.1, secp256k1_quad_low27_track25_sharing_ge_30.2,
    p521_quad_low95_and_full_mc_ge_95.1, p521_quad_low95_and_full_mc_ge_95.2.1,
    p521_quad_low95_and_full_mc_ge_95.2.2.1, p521_quad_low95_and_full_mc_ge_95.2.2.2,
    p521_quad_low88_track25_sharing_ge_91.1, p521_quad_low88_track25_sharing_ge_91.2⟩,
   ⟨secp256k1_qr_sqrt_floors, p521_qr_sqrt_floors⟩,
   ⟨secp256k1_forward_lift_x_floors, p521_forward_decompress_floors⟩⟩

end RhoFloor.Frontier.Track38
