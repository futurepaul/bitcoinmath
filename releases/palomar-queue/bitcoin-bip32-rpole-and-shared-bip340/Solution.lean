module

public import BitcoinBIP32RPole.Model
import BitcoinBIP32RPole

/-!
# Solution Module for `bitcoin-bip32-rpole-and-shared-bip340`

Exports complete, kernel-checked proofs of all 31 headline theorems stated in `Challenge.lean`
under the exact same declaration names and syntactically identical types in namespace
`BitcoinBIP32RPole`, strictly within `[propext, Classical.choice, Quot.sound]` and with zero
placeholders.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 2048

namespace BitcoinBIP32RPole

open scoped BigOperators Matrix Classical

/-- Universal genus-0 3-Jacobi-sum bound `≤ 3√p` for all `p - 1` multiplicative characters on `y² = x³ + b` (`p ≡ 1 (mod 3)`). -/
theorem norm_mulChar_cubic_quadChar_sum_le
    {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p) (hdvd3 : 3 ∣ p - 1)
    {b : ZMod p} (hb : b ≠ 0) (χ : MulChar (ZMod p) ℂ) :
    ‖∑ x : ZMod p, χ x * (quadraticChar (ZMod p) (x ^ 3 + b) : ℂ)‖ ≤ 3 * Real.sqrt (p : ℝ) :=
  Proofs.norm_mulChar_cubic_quadChar_sum_le hp3 hdvd3 hb χ

/-- Polymorphic projective (`≤ 3√p`) and Jacobian (`≤ 3√2 √p`) spectral operator-norm bounds for `x ↦ -χ₂(x³ + b)`. -/
theorem cubic_quadChar_proj_and_jac_hasOpNormLe {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    (hdvd3 : 3 ∣ p - 1) {b : ZMod p} (hb : b ≠ 0) :
    let f : (ZMod p)ˣ → ℝ :=
      fun x => -(quadraticChar (ZMod p) (((x : ZMod p)) ^ 3 + b) : ℝ)
    HasOpNormLe (mulDivMatrix f) (3 * Real.sqrt (p : ℝ)) ∧
    HasOpNormLe (mulDivSqMatrix f) (3 * Real.sqrt 2 * Real.sqrt (p : ℝ)) :=
  Proofs.cubic_quadChar_proj_and_jac_hasOpNormLe hp3 hdvd3 hb

/-- Kernel-verified cubic non-residuacity of `7` mod `secp256k1_p` (`∀ x, x³ + 7 ≠ 0`), `3 ∣ p - 1`, and primitive cube root of unity `secp256k1_beta`. -/
theorem secp256k1_seven_not_cube :
    (∀ x : ZMod secp256k1_p, x ^ 3 + 7 ≠ 0) ∧
    (3 ∣ secp256k1_p - 1) ∧
    ((secp256k1_beta : ZMod secp256k1_p) ^ 3 = 1 ∧ (secp256k1_beta : ZMod secp256k1_p) ≠ 1) :=
  Proofs.secp256k1_seven_not_cube

/-- Literal `secp256k1` vanishing implication (`χ(β) ≠ 1 ⟹ sum = 0`) and uniform `≤ 3√p` genus-0 Jacobi bound. -/
theorem secp256k1_mulChar_jacobi_vanishing_and_bound :
    (∀ χ : MulChar (ZMod secp256k1_p) ℂ,
      χ (secp256k1_beta : ZMod secp256k1_p) ≠ 1 →
      (∑ x : ZMod secp256k1_p, χ x * (quadraticChar (ZMod secp256k1_p) (x ^ 3 + 7) : ℂ)) = 0) ∧
    (∀ χ : MulChar (ZMod secp256k1_p) ℂ,
      ‖∑ x : ZMod secp256k1_p, χ x * (quadraticChar (ZMod secp256k1_p) (x ^ 3 + 7) : ℂ)‖ ≤
        3 * Real.sqrt (secp256k1_p : ℝ)) :=
  Proofs.secp256k1_mulChar_jacobi_vanishing_and_bound

/-- Unconditional literal `secp256k1` projective `(X : Z)` validity floors (`≤ 3√p`, `2^126`/`127`, `2^125`/`126`, `2^118`, `57 ≤ THR_s ∘ THR`). -/
theorem secp256k1_projective_valid_floors :
    (HasOpNormLe (boolSignMatrix secpProjectiveValid) (3 * Real.sqrt (secp256k1_p : ℝ))) ∧
    (2 ^ 126 < signRank (boolSignMatrix secpProjectiveValid)) ∧
    (∀ P : UPPProtocol (ZMod secp256k1_p)ˣ (ZMod secp256k1_p)ˣ,
      P.Computes secpProjectiveValid → 127 ≤ P.depth) ∧
    (2 ^ 125 < signRank (boolSignMatrix secpProjectiveValidBits)) ∧
    (∀ P : UPPProtocol (Cube 255) (Cube 255),
      P.Computes secpProjectiveValidBits → 126 ≤ P.depth) ∧
    (∀ {s : ℕ} (C : ThrOfLTF s (Cube 255) (Cube 255)),
      (∀ u v, C.eval u v = secpProjectiveValidBits u v) → 2 ^ 118 < C.weightSum) ∧
    (∀ {s : ℕ} (C : MajOfLTF s (Cube 255) (Cube 255)),
      (∀ u v, C.eval u v = secpProjectiveValidBits u v) → 2 ^ 118 < s) ∧
    (∀ {s : ℕ} (w : Fin s → Fin (255 + 255) → ℤ) (θ : Fin s → ℤ) (topThr : ℤ),
      (∀ u v : Cube 255,
        decide (topThr ≤ ∑ i : Fin s, if evalLTF (w i) (θ i) (Fin.append u v) then (1 : ℤ) else 0) =
          secpProjectiveValidBits u v) →
      2 ^ 118 < s) ∧
    (∀ {s : ℕ} (C : RealThrOfLTF s (Cube 255) (Cube 255)),
      (∀ u v, C.eval u v = secpProjectiveValidBits u v) → 57 ≤ s) :=
  Proofs.secp256k1_projective_valid_floors

/-- Unconditional literal `secp256k1` Jacobian `(X : Z)` validity floors (`≤ 3√2 √p`, `2^125`/`126`, `2^124`/`125`, `2^118`, `57 ≤ THR_s ∘ THR`). -/
theorem secp256k1_jacobian_valid_floors :
    (HasOpNormLe (boolSignMatrix secpJacobianValid) (3 * Real.sqrt 2 * Real.sqrt (secp256k1_p : ℝ))) ∧
    (2 ^ 125 < signRank (boolSignMatrix secpJacobianValid)) ∧
    (∀ P : UPPProtocol (ZMod secp256k1_p)ˣ (ZMod secp256k1_p)ˣ,
      P.Computes secpJacobianValid → 126 ≤ P.depth) ∧
    (2 ^ 124 < signRank (boolSignMatrix secpJacobianValidBits)) ∧
    (∀ P : UPPProtocol (Cube 255) (Cube 255),
      P.Computes secpJacobianValidBits → 125 ≤ P.depth) ∧
    (∀ {s : ℕ} (C : ThrOfLTF s (Cube 255) (Cube 255)),
      (∀ u v, C.eval u v = secpJacobianValidBits u v) → 2 ^ 118 < C.weightSum) ∧
    (∀ {s : ℕ} (C : MajOfLTF s (Cube 255) (Cube 255)),
      (∀ u v, C.eval u v = secpJacobianValidBits u v) → 2 ^ 118 < s) ∧
    (∀ {s : ℕ} (w : Fin s → Fin (255 + 255) → ℤ) (θ : Fin s → ℤ) (topThr : ℤ),
      (∀ u v : Cube 255,
        decide (topThr ≤ ∑ i : Fin s, if evalLTF (w i) (θ i) (Fin.append u v) then (1 : ℤ) else 0) =
          secpJacobianValidBits u v) →
      2 ^ 118 < s) ∧
    (∀ {s : ℕ} (C : RealThrOfLTF s (Cube 255) (Cube 255)),
      (∀ u v, C.eval u v = secpJacobianValidBits u v) → 57 ≤ s) :=
  Proofs.secp256k1_jacobian_valid_floors

/-- Unconditional literal `secp256k1` 2-party additively shared BIP-340 ECDLP `lsb(k)` floors across every total Boolean completion (`2^123`/`124`, `2^122`/`123`, `3·2^115`, `57 ≤ THR_s ∘ THR`). -/
theorem secp256k1_shared_bip340_lsb_floors :
    (∀ F : ZMod secp256k1_p → ZMod secp256k1_p → Bool,
      ComputesSharedBIP340Bit (0 : ZMod secp256k1_p) 7 secp256k1_G F
        (fun k : ZMod secp256k1_n => decide (k.val % 2 = 1)) →
      (2 ^ 123 < signRank (boolSignMatrix F)) ∧
      (∀ P : UPPProtocol (ZMod secp256k1_p) (ZMod secp256k1_p), P.Computes F → 124 ≤ P.depth)) ∧
    (∀ F : Cube 255 → Cube 255 → Bool,
      ComputesSharedBIP340BitBits (0 : ZMod secp256k1_p) 7 secp256k1_G 255 F
        (fun k : ZMod secp256k1_n => decide (k.val % 2 = 1)) →
      (2 ^ 122 < signRank (boolSignMatrix F)) ∧
      (∀ P : UPPProtocol (Cube 255) (Cube 255), P.Computes F → 123 ≤ P.depth) ∧
      (∀ {s : ℕ} (C : ThrOfLTF s (Cube 255) (Cube 255)), (∀ u v, C.eval u v = F u v) → 3 * 2 ^ 115 < C.weightSum) ∧
      (∀ {s : ℕ} (C : MajOfLTF s (Cube 255) (Cube 255)), (∀ u v, C.eval u v = F u v) → 3 * 2 ^ 115 < s) ∧
      (∀ {s : ℕ} (wt : Fin s → Fin (255 + 255) → ℤ) (θ : Fin s → ℤ) (topThr : ℤ),
        (∀ u v : Cube 255,
          decide (topThr ≤ ∑ i : Fin s, if evalLTF (wt i) (θ i) (Fin.append u v) then (1 : ℤ) else 0) =
            F u v) →
        3 * 2 ^ 115 < s) ∧
      (∀ {s : ℕ} (C : RealThrOfLTF s (Cube 255) (Cube 255)), (∀ u v, C.eval u v = F u v) → 57 ≤ s)) :=
  Proofs.secp256k1_shared_bip340_lsb_floors

/-- Unconditional literal `secp256k1` 2-party additively shared BIP-340 ECDLP upper-half `2k > n` floors across every total Boolean completion (`2^123`/`124`, `2^122`/`123`, `3·2^115`, `57 ≤ THR_s ∘ THR`). -/
theorem secp256k1_shared_bip340_msb_floors :
    (∀ F : ZMod secp256k1_p → ZMod secp256k1_p → Bool,
      ComputesSharedBIP340Bit (0 : ZMod secp256k1_p) 7 secp256k1_G F
        (fun k : ZMod secp256k1_n => decide (secp256k1_n < 2 * k.val)) →
      (2 ^ 123 < signRank (boolSignMatrix F)) ∧
      (∀ P : UPPProtocol (ZMod secp256k1_p) (ZMod secp256k1_p), P.Computes F → 124 ≤ P.depth)) ∧
    (∀ F : Cube 255 → Cube 255 → Bool,
      ComputesSharedBIP340BitBits (0 : ZMod secp256k1_p) 7 secp256k1_G 255 F
        (fun k : ZMod secp256k1_n => decide (secp256k1_n < 2 * k.val)) →
      (2 ^ 122 < signRank (boolSignMatrix F)) ∧
      (∀ P : UPPProtocol (Cube 255) (Cube 255), P.Computes F → 123 ≤ P.depth) ∧
      (∀ {s : ℕ} (C : ThrOfLTF s (Cube 255) (Cube 255)), (∀ u v, C.eval u v = F u v) → 3 * 2 ^ 115 < C.weightSum) ∧
      (∀ {s : ℕ} (C : MajOfLTF s (Cube 255) (Cube 255)), (∀ u v, C.eval u v = F u v) → 3 * 2 ^ 115 < s) ∧
      (∀ {s : ℕ} (wt : Fin s → Fin (255 + 255) → ℤ) (θ : Fin s → ℤ) (topThr : ℤ),
        (∀ u v : Cube 255,
          decide (topThr ≤ ∑ i : Fin s, if evalLTF (wt i) (θ i) (Fin.append u v) then (1 : ℤ) else 0) =
            F u v) →
        3 * 2 ^ 115 < s) ∧
      (∀ {s : ℕ} (C : RealThrOfLTF s (Cube 255) (Cube 255)), (∀ u v, C.eval u v = F u v) → 57 ≤ s)) :=
  Proofs.secp256k1_shared_bip340_msb_floors

/-- Unconditional literal `NIST P-521` 2-party additively shared BIP-340 ECDLP `lsb(k)` floors across every total Boolean completion (`2^255`/`256`, `2^254`/`255`, `2^248`, `102 ≤ THR_s ∘ THR`). -/
theorem p521_shared_bip340_lsb_floors :
    (∀ F : ZMod p521_p →
        ZMod p521_p → Bool,
      ComputesSharedBIP340Bit (-3 : ZMod p521_p)
        (p521_b : ZMod p521_p)
        p521_G F
        (fun k : ZMod p521_n => decide (k.val % 2 = 1)) →
      (2 ^ 255 < signRank (boolSignMatrix F)) ∧
      (∀ P : UPPProtocol (ZMod p521_p)
          (ZMod p521_p), P.Computes F → 256 ≤ P.depth)) ∧
    (∀ F : Cube 520 → Cube 520 → Bool,
      ComputesSharedBIP340BitBits (-3 : ZMod p521_p)
        (p521_b : ZMod p521_p)
        p521_G 520 F
        (fun k : ZMod p521_n => decide (k.val % 2 = 1)) →
      (2 ^ 254 < signRank (boolSignMatrix F)) ∧
      (∀ P : UPPProtocol (Cube 520) (Cube 520), P.Computes F → 255 ≤ P.depth) ∧
      (∀ {s : ℕ} (C : ThrOfLTF s (Cube 520) (Cube 520)), (∀ u v, C.eval u v = F u v) → 2 ^ 248 < C.weightSum) ∧
      (∀ {s : ℕ} (C : MajOfLTF s (Cube 520) (Cube 520)), (∀ u v, C.eval u v = F u v) → 2 ^ 248 < s) ∧
      (∀ {s : ℕ} (wt : Fin s → Fin (520 + 520) → ℤ) (θ : Fin s → ℤ) (topThr : ℤ),
        (∀ u v : Cube 520,
          decide (topThr ≤ ∑ i : Fin s, if evalLTF (wt i) (θ i) (Fin.append u v) then (1 : ℤ) else 0) =
            F u v) →
        2 ^ 248 < s) ∧
      (∀ {s : ℕ} (C : RealThrOfLTF s (Cube 520) (Cube 520)), (∀ u v, C.eval u v = F u v) → 102 ≤ s)) :=
  Proofs.p521_shared_bip340_lsb_floors

/-- Unconditional literal `NIST P-521` 2-party additively shared BIP-340 ECDLP upper-half `2k > n` floors across every total Boolean completion (`2^255`/`256`, `2^254`/`255`, `2^248`, `102 ≤ THR_s ∘ THR`). -/
theorem p521_shared_bip340_msb_floors :
    (∀ F : ZMod p521_p →
        ZMod p521_p → Bool,
      ComputesSharedBIP340Bit (-3 : ZMod p521_p)
        (p521_b : ZMod p521_p)
        p521_G F
        (fun k : ZMod p521_n =>
          decide (p521_n < 2 * k.val)) →
      (2 ^ 255 < signRank (boolSignMatrix F)) ∧
      (∀ P : UPPProtocol (ZMod p521_p)
          (ZMod p521_p), P.Computes F → 256 ≤ P.depth)) ∧
    (∀ F : Cube 520 → Cube 520 → Bool,
      ComputesSharedBIP340BitBits (-3 : ZMod p521_p)
        (p521_b : ZMod p521_p)
        p521_G 520 F
        (fun k : ZMod p521_n =>
          decide (p521_n < 2 * k.val)) →
      (2 ^ 254 < signRank (boolSignMatrix F)) ∧
      (∀ P : UPPProtocol (Cube 520) (Cube 520), P.Computes F → 255 ≤ P.depth) ∧
      (∀ {s : ℕ} (C : ThrOfLTF s (Cube 520) (Cube 520)), (∀ u v, C.eval u v = F u v) → 2 ^ 248 < C.weightSum) ∧
      (∀ {s : ℕ} (C : MajOfLTF s (Cube 520) (Cube 520)), (∀ u v, C.eval u v = F u v) → 2 ^ 248 < s) ∧
      (∀ {s : ℕ} (wt : Fin s → Fin (520 + 520) → ℤ) (θ : Fin s → ℤ) (topThr : ℤ),
        (∀ u v : Cube 520,
          decide (topThr ≤ ∑ i : Fin s, if evalLTF (wt i) (θ i) (Fin.append u v) then (1 : ℤ) else 0) =
            F u v) →
        2 ^ 248 < s) ∧
      (∀ {s : ℕ} (C : RealThrOfLTF s (Cube 520) (Cube 520)), (∀ u v, C.eval u v = F u v) → 102 ≤ s)) :=
  Proofs.p521_shared_bip340_msb_floors

/-- Exact invariance of `HasOpNormLe` under arbitrary input bijections `eX : X' ≃ X`, `eY : Y' ≃ Y`. -/
theorem bijection_transport_opNorm
    {X Y X' Y' : Type*} [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y']
    (F : X → Y → Bool) (eX : X' ≃ X) (eY : Y' ≃ Y) (B : ℝ) :
    HasOpNormLe (boolSignMatrix F) B ↔ HasOpNormLe (boolSignMatrix (fun x' y' => F (eX x') (eY y'))) B :=
  Proofs.bijection_transport_opNorm F eX eY B

/-- Exact invariance of `signRank`, `UPPProtocol.depth`, `ThrOfLTF.weightSum`, `MajOfLTF`, and `RealThrOfLTF` under arbitrary bijections. -/
theorem bijection_transport_floors
    {X Y X' Y' : Type*}
    (F : X → Y → Bool) (eX : X' ≃ X) (eY : Y' ≃ Y) :
    let F' : X' → Y' → Bool := fun x' y' => F (eX x') (eY y')
    (signRank (boolSignMatrix F') = signRank (boolSignMatrix F)) ∧
    (∀ d : ℕ, (∀ P : UPPProtocol X Y, P.Computes F → d ≤ P.depth) →
      ∀ P' : UPPProtocol X' Y', P'.Computes F' → d ≤ P'.depth) ∧
    (∀ W : ℕ, (∀ {s : ℕ} (C : ThrOfLTF s X Y), (∀ x y, C.eval x y = F x y) → W < C.weightSum) →
      ∀ {s : ℕ} (C' : ThrOfLTF s X' Y'), (∀ x' y', C'.eval x' y' = F' x' y') → W < C'.weightSum) ∧
    (∀ W : ℕ, (∀ {s : ℕ} (C : MajOfLTF s X Y), (∀ x y, C.eval x y = F x y) → W < s) →
      ∀ {s : ℕ} (C' : MajOfLTF s X' Y'), (∀ x' y', C'.eval x' y' = F' x' y') → W < s) ∧
    (∀ s₀ : ℕ, (∀ {s : ℕ} (C : RealThrOfLTF s X Y), (∀ x y, C.eval x y = F x y) → s₀ ≤ s) →
      ∀ {s : ℕ} (C' : RealThrOfLTF s X' Y'), (∀ x' y', C'.eval x' y' = F' x' y') → s₀ ≤ s) :=
  Proofs.bijection_transport_floors F eX eY

/-- Unconditional literal `secp256k1` public-key BIP-32 `xpub` derivation floors (`y_parity` & `LSB(x)`). -/
theorem secp256k1_bip32_xpub_unconditional_floors :
    -- BIP-340 `y_parity(P₀ + t • G)`
    ((2 ^ 124 < signRank (boolSignMatrix secpBip32XpubYParity)) ∧
     (∀ P : UPPProtocol secp256k1_affCurve.Point (ZMod secp256k1_n),
       P.Computes secpBip32XpubYParity → 125 ≤ P.depth) ∧
     (2 ^ 123 < signRank (boolSignMatrix
       (fun (P₀ : SecpPubKey255) (v : Cube 255) =>
         secpBip32XpubYParity P₀.1 (cubeToZMod secp256k1_n 255 v)))) ∧
     (∀ P : UPPProtocol SecpPubKey255 (Cube 255),
       P.Computes (fun P₀ v => secpBip32XpubYParity P₀.1 (cubeToZMod secp256k1_n 255 v)) →
       124 ≤ P.depth) ∧
     (∀ {s : ℕ} (C : ThrOfLTF s SecpPubKey255 (Cube 255)),
       (∀ P₀ v, C.eval P₀ v = secpBip32XpubYParity P₀.1 (cubeToZMod secp256k1_n 255 v)) →
       2 ^ 117 < C.weightSum) ∧
     (∀ {s : ℕ} (C : MajOfLTF s SecpPubKey255 (Cube 255)),
       (∀ P₀ v, C.eval P₀ v = secpBip32XpubYParity P₀.1 (cubeToZMod secp256k1_n 255 v)) →
       2 ^ 117 < s) ∧
     (∀ {s : ℕ} (C : RealThrOfLTF s SecpPubKey255 (Cube 255)),
       (∀ P₀ v, C.eval P₀ v = secpBip32XpubYParity P₀.1 (cubeToZMod secp256k1_n 255 v)) →
       57 ≤ s)) ∧
    -- `LSB(x(P₀ + t • G))`
    ((2 ^ 125 < signRank (boolSignMatrix secpBip32XpubXLsb)) ∧
     (∀ P : UPPProtocol secp256k1_affCurve.Point (ZMod secp256k1_n),
       P.Computes secpBip32XpubXLsb → 126 ≤ P.depth) ∧
     (2 ^ 124 < signRank (boolSignMatrix
       (fun (P₀ : SecpPubKey255) (v : Cube 255) =>
         secpBip32XpubXLsb P₀.1 (cubeToZMod secp256k1_n 255 v)))) ∧
     (∀ P : UPPProtocol SecpPubKey255 (Cube 255),
       P.Computes (fun P₀ v => secpBip32XpubXLsb P₀.1 (cubeToZMod secp256k1_n 255 v)) →
       125 ≤ P.depth) ∧
     (∀ {s : ℕ} (C : ThrOfLTF s SecpPubKey255 (Cube 255)),
       (∀ P₀ v, C.eval P₀ v = secpBip32XpubXLsb P₀.1 (cubeToZMod secp256k1_n 255 v)) →
       2 ^ 117 < C.weightSum) ∧
     (∀ {s : ℕ} (C : MajOfLTF s SecpPubKey255 (Cube 255)),
       (∀ P₀ v, C.eval P₀ v = secpBip32XpubXLsb P₀.1 (cubeToZMod secp256k1_n 255 v)) →
       2 ^ 117 < s) ∧
     (∀ {s : ℕ} (C : RealThrOfLTF s SecpPubKey255 (Cube 255)),
       (∀ P₀ v, C.eval P₀ v = secpBip32XpubXLsb P₀.1 (cubeToZMod secp256k1_n 255 v)) →
       57 ≤ s)) :=
  Proofs.secp256k1_bip32_xpub_unconditional_floors

/-- Unconditional literal `secp256k1` fixed-coefficient MuSig2 / FROST / adaptor public-key aggregation floors (`∀ c₁ ≠ 0, c₂ ≠ 0, Q₀`). -/
theorem secp256k1_musig2_frost_adaptor_floors
    {c₁ c₂ : ZMod secp256k1_n} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (Q₀ : secp256k1_affCurve.Point) :
    let S₁ := {P₁ : secp256k1_affCurve.Point //
      ∃ u : Cube 255, c₁.val • P₁ + Q₀ = (cubeToZMod secp256k1_n 255 u).val • secp256k1_G}
    let S₂ := {P₂ : secp256k1_affCurve.Point //
      ∃ v : Cube 255, c₂.val • P₂ = (cubeToZMod secp256k1_n 255 v).val • secp256k1_G}
    -- BIP-340 `y_parity(c₁ • P₁ + c₂ • P₂ + Q₀)`
    ((2 ^ 124 < signRank (boolSignMatrix (secpMuSig2YParity c₁ c₂ Q₀))) ∧
     (∀ P : UPPProtocol secp256k1_affCurve.Point secp256k1_affCurve.Point,
       P.Computes (secpMuSig2YParity c₁ c₂ Q₀) → 125 ≤ P.depth) ∧
     (2 ^ 123 < signRank (boolSignMatrix (fun (P₁ : S₁) (P₂ : S₂) => secpMuSig2YParity c₁ c₂ Q₀ P₁.1 P₂.1))) ∧
     (∀ P : UPPProtocol S₁ S₂,
       P.Computes (fun P₁ P₂ => secpMuSig2YParity c₁ c₂ Q₀ P₁.1 P₂.1) → 124 ≤ P.depth) ∧
     (∀ {s : ℕ} (C : ThrOfLTF s S₁ S₂),
       (∀ P₁ P₂, C.eval P₁ P₂ = secpMuSig2YParity c₁ c₂ Q₀ P₁.1 P₂.1) → 2 ^ 117 < C.weightSum) ∧
     (∀ {s : ℕ} (C : MajOfLTF s S₁ S₂),
       (∀ P₁ P₂, C.eval P₁ P₂ = secpMuSig2YParity c₁ c₂ Q₀ P₁.1 P₂.1) → 2 ^ 117 < s) ∧
     (∀ {s : ℕ} (C : RealThrOfLTF s S₁ S₂),
       (∀ P₁ P₂, C.eval P₁ P₂ = secpMuSig2YParity c₁ c₂ Q₀ P₁.1 P₂.1) → 57 ≤ s)) ∧
    -- `LSB(x(c₁ • P₁ + c₂ • P₂ + Q₀))`
    ((2 ^ 125 < signRank (boolSignMatrix (secpMuSig2XLsb c₁ c₂ Q₀))) ∧
     (∀ P : UPPProtocol secp256k1_affCurve.Point secp256k1_affCurve.Point,
       P.Computes (secpMuSig2XLsb c₁ c₂ Q₀) → 126 ≤ P.depth) ∧
     (2 ^ 124 < signRank (boolSignMatrix (fun (P₁ : S₁) (P₂ : S₂) => secpMuSig2XLsb c₁ c₂ Q₀ P₁.1 P₂.1))) ∧
     (∀ P : UPPProtocol S₁ S₂,
       P.Computes (fun P₁ P₂ => secpMuSig2XLsb c₁ c₂ Q₀ P₁.1 P₂.1) → 125 ≤ P.depth) ∧
     (∀ {s : ℕ} (C : ThrOfLTF s S₁ S₂),
       (∀ P₁ P₂, C.eval P₁ P₂ = secpMuSig2XLsb c₁ c₂ Q₀ P₁.1 P₂.1) → 2 ^ 117 < C.weightSum) ∧
     (∀ {s : ℕ} (C : MajOfLTF s S₁ S₂),
       (∀ P₁ P₂, C.eval P₁ P₂ = secpMuSig2XLsb c₁ c₂ Q₀ P₁.1 P₂.1) → 2 ^ 117 < s) ∧
     (∀ {s : ℕ} (C : RealThrOfLTF s S₁ S₂),
       (∀ P₁ P₂, C.eval P₁ P₂ = secpMuSig2XLsb c₁ c₂ Q₀ P₁.1 P₂.1) → 57 ≤ s)) :=
  Proofs.secp256k1_musig2_frost_adaptor_floors hc₁ hc₂ Q₀

/-- Unconditional literal `secp256k1` Schnorr adaptor / Lightning PTLC `R' = R + T` full-domain floors. -/
theorem secp256k1_schnorr_adaptor_floors :
    let fY : secp256k1_affCurve.Point → secp256k1_affCurve.Point → Bool :=
      fun R T => decide ((affPointY (R + T)).val % 2 = 1)
    let fX : secp256k1_affCurve.Point → secp256k1_affCurve.Point → Bool :=
      fun R T => decide ((affPointX (R + T)).val % 2 = 1)
    (2 ^ 124 < signRank (boolSignMatrix fY)) ∧
    (∀ P : UPPProtocol secp256k1_affCurve.Point secp256k1_affCurve.Point, P.Computes fY → 125 ≤ P.depth) ∧
    (2 ^ 125 < signRank (boolSignMatrix fX)) ∧
    (∀ P : UPPProtocol secp256k1_affCurve.Point secp256k1_affCurve.Point, P.Computes fX → 126 ≤ P.depth) :=
  Proofs.secp256k1_schnorr_adaptor_floors

/-- Unconditional literal `NIST P-521` public-key BIP-32 `xpub` (full + restricted `102`/`103` gates) and fixed-coefficient MuSig2/FROST/adaptor (full-domain `2^257`/`258`) floors. -/
theorem p521_bip32_xpub_and_musig2_unconditional_floors :
    -- 1. Public-Key BIP-32 `xpub` `y_parity`
    ((2 ^ 257 < signRank (boolSignMatrix p521Bip32XpubYParity)) ∧
     (∀ P : UPPProtocol p521_affCurve.Point
         (ZMod p521_n),
       P.Computes p521Bip32XpubYParity → 258 ≤ P.depth) ∧
     (2 ^ 256 < signRank (boolSignMatrix
       (fun (P₀ : P521PubKey520) (v : Cube 520) =>
         p521Bip32XpubYParity P₀.1
           (cubeToZMod p521_n 520 v)))) ∧
     (∀ {s : ℕ} (C : ThrOfLTF s P521PubKey520 (Cube 520)),
       (∀ P₀ v, C.eval P₀ v = p521Bip32XpubYParity P₀.1
           (cubeToZMod p521_n 520 v)) →
       2 ^ 248 < C.weightSum) ∧
     (∀ {s : ℕ} (C : RealThrOfLTF s P521PubKey520 (Cube 520)),
       (∀ P₀ v, C.eval P₀ v = p521Bip32XpubYParity P₀.1
           (cubeToZMod p521_n 520 v)) →
       102 ≤ s)) ∧
    -- 2. Public-Key BIP-32 `xpub` `LSB(x)`
    ((2 ^ 257 < signRank (boolSignMatrix p521Bip32XpubXLsb)) ∧
     (∀ P : UPPProtocol p521_affCurve.Point
         (ZMod p521_n),
       P.Computes p521Bip32XpubXLsb → 258 ≤ P.depth) ∧
     (2 ^ 256 < signRank (boolSignMatrix
       (fun (P₀ : P521PubKey520) (v : Cube 520) =>
         p521Bip32XpubXLsb P₀.1
           (cubeToZMod p521_n 520 v)))) ∧
     (∀ {s : ℕ} (C : ThrOfLTF s P521PubKey520 (Cube 520)),
       (∀ P₀ v, C.eval P₀ v = p521Bip32XpubXLsb P₀.1
           (cubeToZMod p521_n 520 v)) →
       9 * 2 ^ 246 < C.weightSum) ∧
     (∀ {s : ℕ} (C : RealThrOfLTF s P521PubKey520 (Cube 520)),
       (∀ P₀ v, C.eval P₀ v = p521Bip32XpubXLsb P₀.1
           (cubeToZMod p521_n 520 v)) →
       103 ≤ s)) ∧
    -- 3. Fixed-Coefficient MuSig2 / FROST / Adaptor Public-Key Aggregation (ALL `c₁ ≠ 0, c₂ ≠ 0, Q₀`)
    (∀ (c₁ c₂ : ZMod p521_n), c₁ ≠ 0 → c₂ ≠ 0 →
      ∀ (Q₀ : p521_affCurve.Point),
        (2 ^ 257 < signRank (boolSignMatrix (p521MuSig2YParity c₁ c₂ Q₀))) ∧
        (∀ P : UPPProtocol p521_affCurve.Point
            p521_affCurve.Point,
          P.Computes (p521MuSig2YParity c₁ c₂ Q₀) → 258 ≤ P.depth) ∧
        (2 ^ 257 < signRank (boolSignMatrix (p521MuSig2XLsb c₁ c₂ Q₀))) ∧
        (∀ P : UPPProtocol p521_affCurve.Point
            p521_affCurve.Point,
          P.Computes (p521MuSig2XLsb c₁ c₂ Q₀) → 258 ≤ P.depth)) :=
  Proofs.p521_bip32_xpub_and_musig2_unconditional_floors

/-- Unconditional all-`m ≥ 1` `r`-pole genus-1 Lang-twisted sharp Weil bound `‖S_m‖ ≤ (4 m_y + 3 m_x) p^{m/2}` on every smooth short Weierstrass curve (`p ≥ 5`). -/
theorem elliptic_rPole_lang_expSum_sharp_weil_normalized
    {p t : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (χ : AddChar (shortWeierstrass a b).toAffine.Point ℂ)
    (ht : 0 < t) (S : Fin t → (shortWeierstrass a b).toAffine.Point)
    (hS_inj : Function.Injective S) (hS0 : S ⟨0, ht⟩ = 0)
    (ξ η : Fin t → ZMod p) (hact : ∀ j : Fin t, ξ j ≠ 0 ∨ η j ≠ 0) :
    (∀ m ≥ 1, ‖multiPoleLangSumSeq a b χ S ξ η m‖ ≤ (rPoleDeg η : ℝ) * (Real.sqrt (p : ℝ)) ^ m) ∧
    ‖∑ P ∈ Finset.univ.filter (fun P : (shortWeierstrass a b).toAffine.Point => ∀ j : Fin t, P + S j ≠ 0), χ P * (ZMod.stdAddChar (∑ j : Fin t,
          (ξ j * affPointX (P + S j) + η j * affPointY (P + S j))) : ℂ)‖ ≤
      (rPoleDeg η : ℝ) * Real.sqrt (p : ℝ) :=
  Proofs.elliptic_rPole_lang_expSum_sharp_weil_normalized hp5 hΔ χ ht S hS_inj hS0 ξ η hact

/-- Unconditional general smooth-curve `r`-pole sharp Weil bounds: `≤ (4 m_y + 3 m_x) √p` (active-pole), `≤ (4 m_y + 3 m_x) √p + (r - m_y - m_x)`, `≤ 4r √p`, and `≤ 3r √p` (`x`-only). -/
theorem elliptic_rPole_lang_expSum_sharp_weil
    {p r : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (χ : AddChar (shortWeierstrass a b).toAffine.Point ℂ)
    (S : Fin r → (shortWeierstrass a b).toAffine.Point) (hS_inj : Function.Injective S)
    (ξ η : Fin r → ZMod p) (hex : ∃ j : Fin r, ξ j ≠ 0 ∨ η j ≠ 0) :
    let m_y : ℕ := (Finset.univ.filter fun j : Fin r => η j ≠ 0).card
    let m_x : ℕ := (Finset.univ.filter fun j : Fin r => η j = 0 ∧ ξ j ≠ 0).card
    ‖∑ P ∈ Finset.univ.filter (fun P : (shortWeierstrass a b).toAffine.Point => ∀ j : Fin r, (ξ j ≠ 0 ∨ η j ≠ 0) → P + S j ≠ 0), χ P * (ZMod.stdAddChar (∑ j : Fin r,
          (ξ j * affPointX (P + S j) + η j * affPointY (P + S j))) : ℂ)‖ ≤
      ((4 * m_y + 3 * m_x : ℕ) : ℝ) * Real.sqrt (p : ℝ) ∧
    ‖∑ P ∈ Finset.univ.filter (fun P : (shortWeierstrass a b).toAffine.Point => ∀ j : Fin r, P + S j ≠ 0), χ P * (ZMod.stdAddChar (∑ j : Fin r,
          (ξ j * affPointX (P + S j) + η j * affPointY (P + S j))) : ℂ)‖ ≤
      ((4 * m_y + 3 * m_x : ℕ) : ℝ) * Real.sqrt (p : ℝ) + ((r - (m_y + m_x) : ℕ) : ℝ) ∧
    ‖∑ P ∈ Finset.univ.filter (fun P : (shortWeierstrass a b).toAffine.Point => ∀ j : Fin r, P + S j ≠ 0), χ P * (ZMod.stdAddChar (∑ j : Fin r,
          (ξ j * affPointX (P + S j) + η j * affPointY (P + S j))) : ℂ)‖ ≤
      ((4 * r : ℕ) : ℝ) * Real.sqrt (p : ℝ) ∧
    ((∀ j : Fin r, η j = 0) → ‖∑ P ∈ Finset.univ.filter (fun P : (shortWeierstrass a b).toAffine.Point => ∀ j : Fin r, P + S j ≠ 0), χ P * (ZMod.stdAddChar (∑ j : Fin r,
            (ξ j * affPointX (P + S j) + η j * affPointY (P + S j))) : ℂ)‖ ≤
        ((3 * r : ℕ) : ℝ) * Real.sqrt (p : ℝ)) :=
  Proofs.elliptic_rPole_lang_expSum_sharp_weil hp5 hΔ χ S hS_inj ξ η hex

/-- Unconditional cofactor-1 prime-order curve `r`-pole `E1` sharp Weil bounds under explicit Hasse margins. -/
theorem cofactor_one_rPole_E1_sharp_weil
    {p n r : ℕ} [Fact p.Prime] [hn : Fact n.Prime] (hp5 : 5 ≤ p)
    (a b : ZMod p) (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (G : (shortWeierstrass a b).toAffine.Point) (hG_ne : G ≠ 0) (hnG : n • G = 0)
    (hle : p + 1 ≤ 2 * n) (hsq : 4 * p < (2 * n - (p + 1)) ^ 2)
    (s : Fin r → ZMod n) (hs_inj : Function.Injective s)
    (α : ZMod n) (ξ η : Fin r → ZMod p) (hex : ∃ j : Fin r, ξ j ≠ 0 ∨ η j ≠ 0) :
    let m_y : ℕ := (Finset.univ.filter fun j : Fin r => η j ≠ 0).card
    let m_x : ℕ := (Finset.univ.filter fun j : Fin r => η j = 0 ∧ ξ j ≠ 0).card
    ‖∑ k ∈ Finset.univ.filter (fun k : ZMod n => ∀ j : Fin r, (ξ j ≠ 0 ∨ η j ≠ 0) → k + s j ≠ 0), Complex.exp (2 * Real.pi * Complex.I * ((α * k).val : ℂ) / (n : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((∑ j : Fin r, (ξ j * affPointX ((k + s j).val • G) + η j * affPointY ((k + s j).val • G))).val : ℂ) / (p : ℂ))‖ ≤
      ((4 * m_y + 3 * m_x : ℕ) : ℝ) * Real.sqrt (p : ℝ) ∧
    ‖∑ k ∈ Finset.univ.filter (fun k : ZMod n => ∀ j : Fin r, k + s j ≠ 0), Complex.exp (2 * Real.pi * Complex.I * ((α * k).val : ℂ) / (n : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((∑ j : Fin r, (ξ j * affPointX ((k + s j).val • G) + η j * affPointY ((k + s j).val • G))).val : ℂ) / (p : ℂ))‖ ≤
      ((4 * m_y + 3 * m_x : ℕ) : ℝ) * Real.sqrt (p : ℝ) + ((r - (m_y + m_x) : ℕ) : ℝ) ∧
    ‖∑ k ∈ Finset.univ.filter (fun k : ZMod n => ∀ j : Fin r, k + s j ≠ 0), Complex.exp (2 * Real.pi * Complex.I * ((α * k).val : ℂ) / (n : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((∑ j : Fin r, (ξ j * affPointX ((k + s j).val • G) + η j * affPointY ((k + s j).val • G))).val : ℂ) / (p : ℂ))‖ ≤
      ((4 * r : ℕ) : ℝ) * Real.sqrt (p : ℝ) ∧
    ((∀ j : Fin r, η j = 0) → ‖∑ k ∈ Finset.univ.filter (fun k : ZMod n => ∀ j : Fin r, k + s j ≠ 0), Complex.exp (2 * Real.pi * Complex.I * ((α * k).val : ℂ) / (n : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((∑ j : Fin r, (ξ j * affPointX ((k + s j).val • G) + η j * affPointY ((k + s j).val • G))).val : ℂ) / (p : ℂ))‖ ≤
        ((3 * r : ℕ) : ℝ) * Real.sqrt (p : ℝ)) :=
  Proofs.cofactor_one_rPole_E1_sharp_weil hp5 a b hΔ G hG_ne hnG hle hsq s hs_inj α ξ η hex

/-- Zero-hypothesis `r`-pole `E1` sharp Weil bounds on Bitcoin's literal `secp256k1`. -/
theorem secp256k1_rPole_E1_sharp_weil {r : ℕ}
    (s : Fin r → ZMod secp256k1_n) (hs_inj : Function.Injective s)
    (α : ZMod secp256k1_n) (ξ η : Fin r → ZMod secp256k1_p) (hex : ∃ j : Fin r, ξ j ≠ 0 ∨ η j ≠ 0) :
    let m_y : ℕ := (Finset.univ.filter fun j : Fin r => η j ≠ 0).card
    let m_x : ℕ := (Finset.univ.filter fun j : Fin r => η j = 0 ∧ ξ j ≠ 0).card
    ‖∑ k ∈ Finset.univ.filter (fun k : ZMod secp256k1_n => ∀ j : Fin r, (ξ j ≠ 0 ∨ η j ≠ 0) → k + s j ≠ 0),
        Complex.exp (2 * Real.pi * Complex.I * ((α * k).val : ℂ) / (secp256k1_n : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((∑ j : Fin r, (ξ j * affPointX ((k + s j).val • secp256k1_G) +
            η j * affPointY ((k + s j).val • secp256k1_G))).val : ℂ) / (secp256k1_p : ℂ))‖ ≤
      ((4 * m_y + 3 * m_x : ℕ) : ℝ) * Real.sqrt (secp256k1_p : ℝ) ∧
    ‖∑ k ∈ Finset.univ.filter (fun k : ZMod secp256k1_n => ∀ j : Fin r, k + s j ≠ 0), Complex.exp (2 * Real.pi * Complex.I * ((α * k).val : ℂ) / (secp256k1_n : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((∑ j : Fin r, (ξ j * affPointX ((k + s j).val • secp256k1_G) +
            η j * affPointY ((k + s j).val • secp256k1_G))).val : ℂ) / (secp256k1_p : ℂ))‖ ≤
      ((4 * m_y + 3 * m_x : ℕ) : ℝ) * Real.sqrt (secp256k1_p : ℝ) + ((r - (m_y + m_x) : ℕ) : ℝ) ∧
    ‖∑ k ∈ Finset.univ.filter (fun k : ZMod secp256k1_n => ∀ j : Fin r, k + s j ≠ 0), Complex.exp (2 * Real.pi * Complex.I * ((α * k).val : ℂ) / (secp256k1_n : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((∑ j : Fin r, (ξ j * affPointX ((k + s j).val • secp256k1_G) +
            η j * affPointY ((k + s j).val • secp256k1_G))).val : ℂ) / (secp256k1_p : ℂ))‖ ≤
      ((4 * r : ℕ) : ℝ) * Real.sqrt (secp256k1_p : ℝ) ∧
    ((∀ j : Fin r, η j = 0) → ‖∑ k ∈ Finset.univ.filter (fun k : ZMod secp256k1_n => ∀ j : Fin r, k + s j ≠ 0),
          Complex.exp (2 * Real.pi * Complex.I * ((α * k).val : ℂ) / (secp256k1_n : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((∑ j : Fin r, (ξ j * affPointX ((k + s j).val • secp256k1_G) +
              η j * affPointY ((k + s j).val • secp256k1_G))).val : ℂ) / (secp256k1_p : ℂ))‖ ≤
        ((3 * r : ℕ) : ℝ) * Real.sqrt (secp256k1_p : ℝ)) :=
  Proofs.secp256k1_rPole_E1_sharp_weil s hs_inj α ξ η hex

/-- Zero-hypothesis `r`-pole `E1` sharp Weil bounds on literal `NIST P-521` (wired to Ben Carman's ECPP proof of `Nat.Prime p521_n`). -/
theorem p521_rPole_E1_sharp_weil {r : ℕ}
    (s : Fin r → ZMod p521_n) (hs_inj : Function.Injective s)
    (α : ZMod p521_n)
    (ξ η : Fin r → ZMod p521_p) (hex : ∃ j : Fin r, ξ j ≠ 0 ∨ η j ≠ 0) :
    let m_y : ℕ := (Finset.univ.filter fun j : Fin r => η j ≠ 0).card
    let m_x : ℕ := (Finset.univ.filter fun j : Fin r => η j = 0 ∧ ξ j ≠ 0).card
    ‖∑ k ∈ Finset.univ.filter (fun k : ZMod p521_n => ∀ j : Fin r, (ξ j ≠ 0 ∨ η j ≠ 0) → k + s j ≠ 0),
        Complex.exp (2 * Real.pi * Complex.I * ((α * k).val : ℂ) / (p521_n : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((∑ j : Fin r, (ξ j * affPointX ((k + s j).val • p521_G) +
            η j * affPointY ((k + s j).val • p521_G))).val : ℂ) /
          (p521_p : ℂ))‖ ≤
      ((4 * m_y + 3 * m_x : ℕ) : ℝ) * Real.sqrt (p521_p : ℝ) ∧
    ‖∑ k ∈ Finset.univ.filter (fun k : ZMod p521_n => ∀ j : Fin r, k + s j ≠ 0),
        Complex.exp (2 * Real.pi * Complex.I * ((α * k).val : ℂ) / (p521_n : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((∑ j : Fin r, (ξ j * affPointX ((k + s j).val • p521_G) +
            η j * affPointY ((k + s j).val • p521_G))).val : ℂ) /
          (p521_p : ℂ))‖ ≤
      ((4 * m_y + 3 * m_x : ℕ) : ℝ) * Real.sqrt (p521_p : ℝ) + ((r - (m_y + m_x) : ℕ) : ℝ) ∧
    ‖∑ k ∈ Finset.univ.filter (fun k : ZMod p521_n => ∀ j : Fin r, k + s j ≠ 0),
        Complex.exp (2 * Real.pi * Complex.I * ((α * k).val : ℂ) / (p521_n : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((∑ j : Fin r, (ξ j * affPointX ((k + s j).val • p521_G) +
            η j * affPointY ((k + s j).val • p521_G))).val : ℂ) /
          (p521_p : ℂ))‖ ≤
      ((4 * r : ℕ) : ℝ) * Real.sqrt (p521_p : ℝ) ∧
    ((∀ j : Fin r, η j = 0) → ‖∑ k ∈ Finset.univ.filter (fun k : ZMod p521_n => ∀ j : Fin r, k + s j ≠ 0),
          Complex.exp (2 * Real.pi * Complex.I * ((α * k).val : ℂ) / (p521_n : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((∑ j : Fin r, (ξ j * affPointX ((k + s j).val • p521_G) +
              η j * affPointY ((k + s j).val • p521_G))).val : ℂ) /
            (p521_p : ℂ))‖ ≤
        ((3 * r : ℕ) : ℝ) * Real.sqrt (p521_p : ℝ)) :=
  Proofs.p521_rPole_E1_sharp_weil s hs_inj α ξ η hex

/-- Unconditional discharge of `HasRPoleCoordBound` for both `y` (`C_pole = 4`) and `x` (`C_pole = 3`) on every cofactor-1 prime-order curve. -/
theorem cofactor_one_hasRPoleCoordBound
    {p n : ℕ} [Fact p.Prime] [hn : Fact n.Prime] (hp5 : 5 ≤ p)
    (a b : ZMod p) (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (G : (shortWeierstrass a b).toAffine.Point) (hG_ne : G ≠ 0) (hnG : n • G = 0)
    (hle : p + 1 ≤ 2 * n) (hsq : 4 * p < (2 * n - (p + 1)) ^ 2) :
    HasRPoleCoordBound (fun k : ZMod n => affPointY (k.val • G)) 4 ∧
    HasRPoleCoordBound (fun k : ZMod n => affPointX (k.val • G)) 3 :=
  Proofs.cofactor_one_hasRPoleCoordBound hp5 a b hΔ G hG_ne hnG hle hsq

/-- Universal `r`-child product-sine spectrum bound `‖zmodFourier (∏_j sineMask_p(f(k + s_j))) α‖ ≤ C_pole · r · √p` for all `α`. -/
theorem multichild_sineProd_fourier_le
    {p n r : ℕ} [hp : Fact p.Prime] [hn : Fact n.Prime] (hp3 : 3 ≤ p) (hr : 1 ≤ r)
    {f : ZMod n → ZMod p} (hf0 : f 0 = 0) {C_pole : ℝ} (_hC_nn : 0 ≤ C_pole)
    (hRP : HasRPoleCoordBound f C_pole)
    (s : Fin r → ZMod n) (hs_inj : Function.Injective s) (α : ZMod n) :
    ‖zmodFourier (fun k : ZMod n => ((∏ j : Fin r, sineMask p (f (k + s j)) : ℝ) : ℂ)) α‖ ≤
      C_pole * (r : ℝ) * Real.sqrt (p : ℝ) :=
  Proofs.multichild_sineProd_fourier_le hp3 hr hf0 _hC_nn hRP s hs_inj α

/-- Direct unweighted `±1` `r`-child XOR-parity Fourier and `HasOpNormLe` ceiling `≤ r(1 + z_cnt) + C_pole · r · √p · ((2/π) ln p + 1)^r`. -/
theorem multichild_raw_xor_fourier_and_opNorm
    {p n r z_cnt : ℕ} [hp : Fact p.Prime] [hn : Fact n.Prime] (hp3 : 3 ≤ p) (hr : 1 ≤ r)
    {f : ZMod n → ZMod p}
    (hz : (((Finset.univ : Finset (ZMod n)).erase 0).filter fun k => f k = 0).card ≤ z_cnt)
    {C_pole : ℝ} (hC_nn : 0 ≤ C_pole) (hRP : HasRPoleCoordBound f C_pole)
    (s : Fin r → ZMod n) (hs_inj : Function.Injective s) :
    let B_raw : ℝ := (r : ℝ) * (1 + (z_cnt : ℝ)) +
      C_pole * (r : ℝ) * Real.sqrt (p : ℝ) * ((2 / Real.pi) * Real.log (p : ℝ) + 1) ^ r
    (∀ α : ZMod n, ‖zmodFourier (fun k : ZMod n => ((boolSign (bip32XorParity s f k) : ℝ) : ℂ)) α‖ ≤ B_raw) ∧
    HasOpNormLe (boolSignMatrix (bip32XorMatrix s f)) B_raw :=
  Proofs.multichild_raw_xor_fourier_and_opNorm hp3 hr hz hC_nn hRP s hs_inj

/-- Literal `secp256k1` & `NIST P-521` all-`r` smooth `y`-product-sine & raw `±1` `HasOpNormLe` bounds plus explicit pairwise (`r = 2`) smooth `y`-correlation `< 2^{-124}` (`secp256k1`) and `< 2^{-257}` (`NIST P-521`). -/
theorem secp256k1_and_p521_multichild_independence :
    (∀ {r : ℕ} (_ : 1 ≤ r) (s : Fin r → ZMod secp256k1_n), Function.Injective s →
      (∀ α, ‖zmodFourier (fun k => ((∏ j : Fin r, sineMask secp256k1_p (secpYCoord (k + s j)) : ℝ) : ℂ)) α‖ ≤ 4 * (r : ℝ) * Real.sqrt (secp256k1_p : ℝ)) ∧
      HasOpNormLe (boolSignMatrix (secpMultiChildYParity s))
        ((r : ℝ) + 4 * (r : ℝ) * Real.sqrt (secp256k1_p : ℝ) * ((2 / Real.pi) * Real.log (secp256k1_p : ℝ) + 1) ^ r) ∧
      HasOpNormLe (boolSignMatrix (secpMultiChildXLsb s))
        (3 * (r : ℝ) + 3 * (r : ℝ) * Real.sqrt (secp256k1_p : ℝ) * ((2 / Real.pi) * Real.log (secp256k1_p : ℝ) + 1) ^ r)) ∧
    (∀ (s : Fin 2 → ZMod secp256k1_n), Function.Injective s →
      |(1 / (secp256k1_n : ℝ)) * ∑ k : ZMod secp256k1_n,
          ∏ j : Fin 2, sineMask secp256k1_p (secpYCoord (k + s j))| < (1 / (2 : ℝ) ^ 124)) ∧
    (∀ {r : ℕ} (_ : 1 ≤ r) (s : Fin r → ZMod p521_n), Function.Injective s →
      (∀ α, ‖zmodFourier (fun k => ((∏ j : Fin r, sineMask p521_p (p521YCoord (k + s j)) : ℝ) : ℂ)) α‖ ≤
        4 * (r : ℝ) * Real.sqrt (p521_p : ℝ)) ∧
      HasOpNormLe (boolSignMatrix (p521MultiChildYParity s))
        ((r : ℝ) + 4 * (r : ℝ) * Real.sqrt (p521_p : ℝ) *
          ((2 / Real.pi) * Real.log (p521_p : ℝ) + 1) ^ r) ∧
      HasOpNormLe (boolSignMatrix (p521MultiChildXLsb s))
        (3 * (r : ℝ) + 3 * (r : ℝ) * Real.sqrt (p521_p : ℝ) *
          ((2 / Real.pi) * Real.log (p521_p : ℝ) + 1) ^ r)) ∧
    (∀ (s : Fin 2 → ZMod p521_n), Function.Injective s →
      |(1 / (p521_n : ℝ)) *
          ∑ k : ZMod p521_n, ∏ j : Fin 2, sineMask p521_p (p521YCoord (k + s j))| <
        (1 / (2 : ℝ) ^ 257)) :=
  Proofs.secp256k1_and_p521_multichild_independence

/-- All 6 zero-hypothesis concrete `secp256k1` `y_parity` multi-child BIP-32 floor tuples (`r ∈ {2, 3, 4, 8, 16, 32}`). -/
theorem secp256k1_multichild_bip32_yParity_floors :
    (∀ s : Fin 2 → ZMod secp256k1_n, Function.Injective s → MultiChildConcreteFloors 122 121 115 56 (secpMultiChildYParity s) (secpMultiChildYParityBits s)) ∧
    (∀ s : Fin 3 → ZMod secp256k1_n, Function.Injective s → MultiChildConcreteFloors 121 120 114 56 (secpMultiChildYParity s) (secpMultiChildYParityBits s)) ∧
    (∀ s : Fin 4 → ZMod secp256k1_n, Function.Injective s → MultiChildConcreteFloors 120 119 113 56 (secpMultiChildYParity s) (secpMultiChildYParityBits s)) ∧
    (∀ s : Fin 8 → ZMod secp256k1_n, Function.Injective s → MultiChildConcreteFloors 115 114 109 54 (secpMultiChildYParity s) (secpMultiChildYParityBits s)) ∧
    (∀ s : Fin 16 → ZMod secp256k1_n, Function.Injective s → MultiChildConcreteFloors 106 105 103 52 (secpMultiChildYParity s) (secpMultiChildYParityBits s)) ∧
    (∀ s : Fin 32 → ZMod secp256k1_n, Function.Injective s →
      MultiChildConcreteFloors 89 88 92 47 (secpMultiChildYParity s) (secpMultiChildYParityBits s)) :=
  Proofs.secp256k1_multichild_bip32_yParity_floors

/-- All 6 zero-hypothesis concrete `secp256k1` `LSB(x)` multi-child BIP-32 floor tuples (`r ∈ {2, 3, 4, 8, 16, 32}`). -/
theorem secp256k1_multichild_bip32_xLsb_floors :
    (∀ s : Fin 2 → ZMod secp256k1_n, Function.Injective s → MultiChildConcreteFloors 123 122 116 57 (secpMultiChildXLsb s) (secpMultiChildXLsbBits s)) ∧
    (∀ s : Fin 3 → ZMod secp256k1_n, Function.Injective s → MultiChildConcreteFloors 121 120 115 56 (secpMultiChildXLsb s) (secpMultiChildXLsbBits s)) ∧
    (∀ s : Fin 4 → ZMod secp256k1_n, Function.Injective s → MultiChildConcreteFloors 120 119 113 56 (secpMultiChildXLsb s) (secpMultiChildXLsbBits s)) ∧
    (∀ s : Fin 8 → ZMod secp256k1_n, Function.Injective s → MultiChildConcreteFloors 116 115 110 54 (secpMultiChildXLsb s) (secpMultiChildXLsbBits s)) ∧
    (∀ s : Fin 16 → ZMod secp256k1_n, Function.Injective s → MultiChildConcreteFloors 107 106 104 52 (secpMultiChildXLsb s) (secpMultiChildXLsbBits s)) ∧
    (∀ s : Fin 32 → ZMod secp256k1_n, Function.Injective s →
      MultiChildConcreteFloors 90 89 92 47 (secpMultiChildXLsb s) (secpMultiChildXLsbBits s)) :=
  Proofs.secp256k1_multichild_bip32_xLsb_floors

/-- All 6 zero-hypothesis concrete `NIST P-521` `y_parity` multi-child BIP-32 floor tuples (`r ∈ {2, 3, 4, 8, 16, 32}`). -/
theorem p521_multichild_bip32_yParity_floors :
    (∀ s : Fin 2 → ZMod p521_n, Function.Injective s →
      MultiChildConcreteFloors 255 254 247 102 (p521MultiChildYParity s) (p521MultiChildYParityBits s)) ∧
    (∀ s : Fin 3 → ZMod p521_n, Function.Injective s →
      MultiChildConcreteFloors 253 252 246 102 (p521MultiChildYParity s) (p521MultiChildYParityBits s)) ∧
    (∀ s : Fin 4 → ZMod p521_n, Function.Injective s →
      MultiChildConcreteFloors 252 251 245 101 (p521MultiChildYParity s) (p521MultiChildYParityBits s)) ∧
    (∀ s : Fin 8 → ZMod p521_n, Function.Injective s →
      MultiChildConcreteFloors 248 247 241 100 (p521MultiChildYParity s) (p521MultiChildYParityBits s)) ∧
    (∀ s : Fin 16 → ZMod p521_n, Function.Injective s →
      MultiChildConcreteFloors 239 238 235 98 (p521MultiChildYParity s) (p521MultiChildYParityBits s)) ∧
    (∀ s : Fin 32 → ZMod p521_n, Function.Injective s →
      MultiChildConcreteFloors 222 221 223 94 (p521MultiChildYParity s) (p521MultiChildYParityBits s)) :=
  Proofs.p521_multichild_bip32_yParity_floors

/-- All 6 zero-hypothesis concrete `NIST P-521` `LSB(x)` multi-child BIP-32 floor tuples (`r ∈ {2, 3, 4, 8, 16, 32}`). -/
theorem p521_multichild_bip32_xLsb_floors :
    (∀ s : Fin 2 → ZMod p521_n, Function.Injective s →
      MultiChildConcreteFloors 255 254 247 102 (p521MultiChildXLsb s) (p521MultiChildXLsbBits s)) ∧
    (∀ s : Fin 3 → ZMod p521_n, Function.Injective s →
      MultiChildConcreteFloors 254 253 246 102 (p521MultiChildXLsb s) (p521MultiChildXLsbBits s)) ∧
    (∀ s : Fin 4 → ZMod p521_n, Function.Injective s →
      MultiChildConcreteFloors 253 252 245 101 (p521MultiChildXLsb s) (p521MultiChildXLsbBits s)) ∧
    (∀ s : Fin 8 → ZMod p521_n, Function.Injective s →
      MultiChildConcreteFloors 248 247 241 100 (p521MultiChildXLsb s) (p521MultiChildXLsbBits s)) ∧
    (∀ s : Fin 16 → ZMod p521_n, Function.Injective s →
      MultiChildConcreteFloors 239 238 235 98 (p521MultiChildXLsb s) (p521MultiChildXLsbBits s)) ∧
    (∀ s : Fin 32 → ZMod p521_n, Function.Injective s →
      MultiChildConcreteFloors 222 221 223 94 (p521MultiChildXLsb s) (p521MultiChildXLsbBits s)) :=
  Proofs.p521_multichild_bip32_xLsb_floors

/-- Generic 7-component public-key `xpub` BIP-32 and fixed-coefficient MuSig2/FROST multi-nonce bijection transport for arbitrary `r`. -/
theorem cofactor_one_multichild_xpub_and_musig2_transport
    {p n r w sr_full sr_cube w_exp s_thr : ℕ} [Fact p.Prime] [Fact n.Prime]
    (hp5 : 5 ≤ p) (hwn : 2 ^ w ≤ n)
    {a b : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (G : (shortWeierstrass a b).toAffine.Point) (hG_ne : G ≠ 0) (hnG : n • G = 0)
    (hle : p + 1 ≤ 2 * n) (hsq : 4 * p < (2 * n - (p + 1)) ^ 2)
    (coord : (shortWeierstrass a b).toAffine.Point → ZMod p)
    (hBase : ∀ s : Fin r → ZMod n, Function.Injective s →
      MultiChildConcreteFloors (b := w) sr_full sr_cube w_exp s_thr
        (bip32XorMatrix s (fun k => coord (k.val • G)))
        (bip32XorMatrixBits s (fun k => coord (k.val • G)))) :
    let PubSub := {P : (shortWeierstrass a b).toAffine.Point // ∃ u : Cube w, P = (cubeToZMod n w u).val • G}
    (∀ s : Fin r → ZMod n, Function.Injective s →
      let fXpub : (shortWeierstrass a b).toAffine.Point → ZMod n → Bool :=
        fun P₀ t => finXor fun j : Fin r => decide ((coord (P₀ + (t + s j).val • G)).val % 2 = 1)
      let fXpubSub : PubSub → Cube w → Bool := fun P₀ v => fXpub P₀.1 (cubeToZMod n w v)
      (2 ^ sr_full < signRank (boolSignMatrix fXpub)) ∧
      (∀ P : UPPProtocol (shortWeierstrass a b).toAffine.Point (ZMod n), P.Computes fXpub → sr_full + 1 ≤ P.depth) ∧
      (2 ^ sr_cube < signRank (boolSignMatrix fXpubSub)) ∧
      (∀ P : UPPProtocol PubSub (Cube w), P.Computes fXpubSub → sr_cube + 1 ≤ P.depth) ∧
      (∀ {s_g : ℕ} (C : ThrOfLTF s_g PubSub (Cube w)), (∀ P₀ v, C.eval P₀ v = fXpubSub P₀ v) → 2 ^ w_exp < C.weightSum) ∧
      (∀ {s_g : ℕ} (C : MajOfLTF s_g PubSub (Cube w)), (∀ P₀ v, C.eval P₀ v = fXpubSub P₀ v) → 2 ^ w_exp < s_g) ∧
      (∀ {s_g : ℕ} (C : RealThrOfLTF s_g PubSub (Cube w)), (∀ P₀ v, C.eval P₀ v = fXpubSub P₀ v) → s_thr ≤ s_g)) ∧
    (∀ {c₁ c₂ : ZMod n}, c₁ ≠ 0 → c₂ ≠ 0 →
      ∀ (Q : Fin r → (shortWeierstrass a b).toAffine.Point), Function.Injective Q →
      let fMu : (shortWeierstrass a b).toAffine.Point → (shortWeierstrass a b).toAffine.Point → Bool :=
        fun P₁ P₂ => finXor fun j : Fin r => decide ((coord (c₁.val • P₁ + c₂.val • P₂ + Q j)).val % 2 = 1)
      let MuSub (c : ZMod n) := {P : (shortWeierstrass a b).toAffine.Point //
        ∃ u : Cube w, c.val • P = (cubeToZMod n w u).val • G}
      let fMuSub : MuSub c₁ → MuSub c₂ → Bool := fun P₁ P₂ => fMu P₁.1 P₂.1
      (2 ^ sr_full < signRank (boolSignMatrix fMu)) ∧
      (∀ P : UPPProtocol (shortWeierstrass a b).toAffine.Point (shortWeierstrass a b).toAffine.Point, P.Computes fMu → sr_full + 1 ≤ P.depth) ∧
      (2 ^ sr_cube < signRank (boolSignMatrix fMuSub)) ∧
      (∀ P : UPPProtocol (MuSub c₁) (MuSub c₂), P.Computes fMuSub → sr_cube + 1 ≤ P.depth) ∧
      (∀ {s_g : ℕ} (C : ThrOfLTF s_g (MuSub c₁) (MuSub c₂)), (∀ P₁ P₂, C.eval P₁ P₂ = fMuSub P₁ P₂) → 2 ^ w_exp < C.weightSum) ∧
      (∀ {s_g : ℕ} (C : MajOfLTF s_g (MuSub c₁) (MuSub c₂)), (∀ P₁ P₂, C.eval P₁ P₂ = fMuSub P₁ P₂) → 2 ^ w_exp < s_g) ∧
      (∀ {s_g : ℕ} (C : RealThrOfLTF s_g (MuSub c₁) (MuSub c₂)), (∀ P₁ P₂, C.eval P₁ P₂ = fMuSub P₁ P₂) → s_thr ≤ s_g)) :=
  Proofs.cofactor_one_multichild_xpub_and_musig2_transport hp5 hwn hΔ G hG_ne hnG hle hsq coord hBase

/-- Named literal `r = 2` zero-hypothesis public-key `xpub` and MuSig2/FROST multi-nonce floors on `secp256k1` and `NIST P-521`. -/
theorem secp256k1_and_p521_multichild_xpub_and_musig2_floors :
    -- 1. `secp256k1` 2-child public-key `xpub` & MuSig2/FROST `y_parity`
    ((∀ s : Fin 2 → ZMod secp256k1_n, Function.Injective s → (2 ^ 122 < signRank (boolSignMatrix (secpMultiChildXpubYParity s))) ∧
        (∀ P : UPPProtocol secp256k1_affCurve.Point (ZMod secp256k1_n), P.Computes (secpMultiChildXpubYParity s) → 123 ≤ P.depth) ∧
        (∀ {s_g : ℕ} (C : RealThrOfLTF s_g SecpPubKey255 (Cube 255)),
          (∀ P₀ v, C.eval P₀ v = secpMultiChildXpubYParity s P₀.1 (cubeToZMod secp256k1_n 255 v)) → 56 ≤ s_g)) ∧
     (∀ {c₁ c₂ : ZMod secp256k1_n}, c₁ ≠ 0 → c₂ ≠ 0 →
        ∀ Q : Fin 2 → secp256k1_affCurve.Point, Function.Injective Q →
        (2 ^ 122 < signRank (boolSignMatrix (secpMultiChildMuSig2YParity c₁ c₂ Q))) ∧
        (∀ P : UPPProtocol secp256k1_affCurve.Point secp256k1_affCurve.Point, P.Computes (secpMultiChildMuSig2YParity c₁ c₂ Q) → 123 ≤ P.depth))) ∧
    -- 2. `secp256k1` 2-child public-key `xpub` & MuSig2/FROST `LSB(x)` (`THR_s ∘ THR ≥ 57`!)
    ((∀ s : Fin 2 → ZMod secp256k1_n, Function.Injective s → (2 ^ 123 < signRank (boolSignMatrix (secpMultiChildXpubXLsb s))) ∧
        (∀ P : UPPProtocol secp256k1_affCurve.Point (ZMod secp256k1_n), P.Computes (secpMultiChildXpubXLsb s) → 124 ≤ P.depth) ∧
        (∀ {s_g : ℕ} (C : RealThrOfLTF s_g SecpPubKey255 (Cube 255)),
          (∀ P₀ v, C.eval P₀ v = secpMultiChildXpubXLsb s P₀.1 (cubeToZMod secp256k1_n 255 v)) → 57 ≤ s_g)) ∧
     (∀ {c₁ c₂ : ZMod secp256k1_n}, c₁ ≠ 0 → c₂ ≠ 0 →
        ∀ Q : Fin 2 → secp256k1_affCurve.Point, Function.Injective Q →
        (2 ^ 123 < signRank (boolSignMatrix (secpMultiChildMuSig2XLsb c₁ c₂ Q))) ∧
        (∀ P : UPPProtocol secp256k1_affCurve.Point secp256k1_affCurve.Point, P.Computes (secpMultiChildMuSig2XLsb c₁ c₂ Q) → 124 ≤ P.depth))) ∧
    -- 3. `NIST P-521` 2-child public-key `xpub` & MuSig2/FROST `y_parity` (`THR_s ∘ THR ≥ 102`!)
    ((∀ s : Fin 2 → ZMod p521_n, Function.Injective s → (2 ^ 255 < signRank (boolSignMatrix (p521MultiChildXpubYParity s))) ∧
        (∀ P : UPPProtocol p521_affCurve.Point (ZMod p521_n),
          P.Computes (p521MultiChildXpubYParity s) → 256 ≤ P.depth) ∧
        (∀ {s_g : ℕ} (C : RealThrOfLTF s_g P521PubKey520 (Cube 520)),
          (∀ P₀ v, C.eval P₀ v = p521MultiChildXpubYParity s P₀.1 (cubeToZMod p521_n 520 v)) → 102 ≤ s_g)) ∧
     (∀ {c₁ c₂ : ZMod p521_n}, c₁ ≠ 0 → c₂ ≠ 0 →
        ∀ Q : Fin 2 → p521_affCurve.Point, Function.Injective Q →
        (2 ^ 255 < signRank (boolSignMatrix (p521MultiChildMuSig2YParity c₁ c₂ Q))) ∧
        (∀ P : UPPProtocol p521_affCurve.Point p521_affCurve.Point,
          P.Computes (p521MultiChildMuSig2YParity c₁ c₂ Q) → 256 ≤ P.depth))) ∧
    -- 4. `NIST P-521` 2-child public-key `xpub` & MuSig2/FROST `LSB(x)` (`THR_s ∘ THR ≥ 102`!)
    ((∀ s : Fin 2 → ZMod p521_n, Function.Injective s → (2 ^ 255 < signRank (boolSignMatrix (p521MultiChildXpubXLsb s))) ∧
        (∀ P : UPPProtocol p521_affCurve.Point (ZMod p521_n),
          P.Computes (p521MultiChildXpubXLsb s) → 256 ≤ P.depth) ∧
        (∀ {s_g : ℕ} (C : RealThrOfLTF s_g P521PubKey520 (Cube 520)),
          (∀ P₀ v, C.eval P₀ v = p521MultiChildXpubXLsb s P₀.1 (cubeToZMod p521_n 520 v)) → 102 ≤ s_g)) ∧
     (∀ {c₁ c₂ : ZMod p521_n}, c₁ ≠ 0 → c₂ ≠ 0 →
        ∀ Q : Fin 2 → p521_affCurve.Point, Function.Injective Q →
        (2 ^ 255 < signRank (boolSignMatrix (p521MultiChildMuSig2XLsb c₁ c₂ Q))) ∧
        (∀ P : UPPProtocol p521_affCurve.Point p521_affCurve.Point,
          P.Computes (p521MultiChildMuSig2XLsb c₁ c₂ Q) → 256 ≤ P.depth))) :=
  Proofs.secp256k1_and_p521_multichild_xpub_and_musig2_floors

end BitcoinBIP32RPole
