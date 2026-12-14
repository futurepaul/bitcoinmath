module

public import Secp384k1Fortress.Model
public import Secp384k1Fortress.ECPP
public import Secp384k1Fortress.Primality
public import Secp384k1Fortress.Secp384k1Base
public import Secp384k1Fortress.Secp384k1ECPP
public import Secp384k1Fortress.SharpWeil

/-!
# Verified `j = 0` Jacobian Engine, Cofactor-1 `n < p` Hasse Closure, Exact MOV/Cheon, & Sharp Weil Bounds

Exhibits concrete nonzero generators `G` (`x = 2, 4, 1, 1, 1`) with kernel-verified `c.n • G = 0`
across all five 384-bit `secp384k1` curves, proves cofactor `h = 1`, `#E(𝔽_p) = c.n`, `⟨G⟩ = ⊤`,
and `ZMod c.n ≃ E(𝔽_p)` (including all four `n < p` curves), proves unconditional Cheon immunity and
exact 383-bit MOV / doubling orders, and instantiates the sharp Weil exponential-sum bound
(`≤ 4√p` / `≤ 3√p`) on all five literal 384-bit curves.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

namespace Secp384k1Fortress.Proofs

open scoped BigOperators Classical
open Secp384k1Fortress.ECPP
open Secp384k1Fortress.Primality
open Secp384k1Fortress.Secp384k1Base

/-! ## Section 3: Generic `j = 0` Jacobian Engine, Concrete Cofactor-1 Generators, Hasse `n < p` Closure, Exact 383-Bit MOV Orders, & Unconditional Sharp Weil Bounds -/

/-- Pure-`ℕ` Jacobian point doubling for any `j = 0` curve `y² = x³ + b (mod p)` (`a = 0`, `M = 3 X²`). -/
def j0JacDbl (p : ℕ) (P : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let (X, Y, Z) := P
  if Z % p = 0 ∨ Y % p = 0 then (1, 1, 0)
  else
    let Y2 := (Y * Y) % p
    let S := (4 * X * Y2) % p
    let M := (3 * ((X * X) % p)) % p
    let X3 := ECPP.msub p (M * M) (2 * S)
    let Y3 := ECPP.msub p (M * ECPP.msub p S X3) (8 * Y2 * Y2)
    let Z3 := (2 * Y * Z) % p
    (X3, Y3, Z3)

/-- Pure-`ℕ` Jacobian point addition for any `j = 0` curve `y² = x³ + b (mod p)`. -/
def j0JacAdd (p : ℕ) (P1 P2 : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let (X1, Y1, Z1) := P1
  let (X2, Y2, Z2) := P2
  if Z1 % p = 0 then P2
  else if Z2 % p = 0 then P1
  else
    let Z1_2 := (Z1 * Z1) % p
    let Z2_2 := (Z2 * Z2) % p
    let U1 := (X1 * Z2_2) % p
    let U2 := (X2 * Z1_2) % p
    let S1 := (((Y1 * Z2_2) % p) * Z2) % p
    let S2 := (((Y2 * Z1_2) % p) * Z1) % p
    if U1 = U2 then
      if S1 = S2 then j0JacDbl p P1 else (1, 1, 0)
    else
      let H := ECPP.msub p U2 U1
      let R := ECPP.msub p S2 S1
      let H2 := (H * H) % p
      let H3 := (H2 * H) % p
      let U1H2 := (U1 * H2) % p
      let X3 := ECPP.msub p (ECPP.msub p (R * R) H3) (2 * U1H2)
      let Y3 := ECPP.msub p (R * ECPP.msub p U1H2 X3) (S1 * H3)
      let Z3 := (((H * Z1) % p) * Z2) % p
      (X3, Y3, Z3)

/-- Structurally recursive binary double-and-add Jacobian scalar multiplication for `y² = x³ + b (mod p)`. -/
def j0JacSMulFuel (p : ℕ) : ℕ → ℕ → (ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ)
  | 0, _, acc, _ => acc
  | fuel + 1, k, acc, cur =>
    if k = 0 then acc
    else
      let acc' := if k % 2 = 1 then j0JacAdd p acc cur else acc
      let cur' := j0JacDbl p cur
      j0JacSMulFuel p fuel (k / 2) acc' cur'

/-- Compute `k • P` in Jacobian coordinates for `y² = x³ + b (mod p)`. -/
def j0JacSMul (p fuel k : ℕ) (P : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  j0JacSMulFuel p fuel k (1, 1, 0) P

private lemma msub_cast_zmod_prime {p : ℕ} [Fact p.Prime] (x y : ℕ) :
    ((ECPP.msub p x y : ℕ) : ZMod p) = (x : ZMod p) - (y : ZMod p) := by
  unfold ECPP.msub
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hyp : y % p ≤ p := le_of_lt (Nat.mod_lt y hp)
  have hle : y % p ≤ x % p + p := le_trans hyp (Nat.le_add_left p (x % p))
  rw [ZMod.natCast_mod, Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_mod, ZMod.natCast_mod,
    ZMod.natCast_self, add_zero]

private lemma j0_two_ne_zero {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h0
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
  have hle := Nat.le_of_dvd (by decide) hdvd
  omega

private lemma j0_negY {p : ℕ} (b x y : ZMod p) :
    (⟨0, 0, 0, 0, b⟩ : WeierstrassCurve (ZMod p)).toAffine.negY x y = -y := by
  change -y - 0 * x - 0 = -y; ring

private lemma j0_addX {p : ℕ} (b x₁ x₂ ℓ : ZMod p) :
    (⟨0, 0, 0, 0, b⟩ : WeierstrassCurve (ZMod p)).toAffine.addX x₁ x₂ ℓ = ℓ ^ 2 - x₁ - x₂ := by
  change ℓ ^ 2 + 0 * ℓ - 0 - x₁ - x₂ = ℓ ^ 2 - x₁ - x₂; ring

private lemma j0_addY {p : ℕ} (b x₁ x₂ y₁ ℓ : ZMod p) :
    (⟨0, 0, 0, 0, b⟩ : WeierstrassCurve (ZMod p)).toAffine.addY x₁ x₂ y₁ ℓ =
      -(ℓ * (ℓ ^ 2 - x₁ - x₂ - x₁) + y₁) := by
  rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, j0_negY, j0_addX]

private lemma jacRep_j0Dbl {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (b : ZMod p)
    {J : ℕ × ℕ × ℕ} {P : (⟨0, 0, 0, 0, b⟩ : WeierstrassCurve (ZMod p)).toAffine.Point}
    (h : JacRep (⟨0, 0, 0, 0, b⟩ : WeierstrassCurve (ZMod p)) J P) :
    JacRep (⟨0, 0, 0, 0, b⟩ : WeierstrassCurve (ZMod p)) (j0JacDbl p J) (P + P) := by
  set W : WeierstrassCurve (ZMod p) := ⟨0, 0, 0, 0, b⟩
  have h2ne : (2 : ZMod p) ≠ 0 := j0_two_ne_zero hp5
  rcases J with ⟨X, Y, Z⟩
  rcases h with ⟨hZ0, rfl⟩ | ⟨x, y, hns, hZne, rfl, hX, hY⟩
  · have hZm : Z % p = 0 := Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff Z p).mp hZ0)
    simp only [j0JacDbl, hZm, true_or, ↓reduceIte, add_zero]
    left; exact ⟨by simp, rfl⟩
  · have hZmn : Z % p ≠ 0 := fun h0 =>
      hZne ((ZMod.natCast_eq_zero_iff Z p).mpr (Nat.dvd_of_mod_eq_zero h0))
    by_cases hYm : Y % p = 0
    · have hY0 : (Y : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff Y p).mpr (Nat.dvd_of_mod_eq_zero hYm)
      have hy0 : y = 0 := by
        rw [hY0] at hY
        exact (mul_eq_zero.mp hY.symm).resolve_right (pow_ne_zero 3 hZne)
      simp only [j0JacDbl, hYm, or_true, ↓reduceIte]
      left
      refine ⟨by simp, ?_⟩
      apply WeierstrassCurve.Affine.Point.add_of_Y_eq rfl
      rw [j0_negY, hy0, neg_zero]
    · have hYne : (Y : ZMod p) ≠ 0 := fun h0 =>
        hYm (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff Y p).mp h0))
      have hyne : y ≠ 0 := fun hy0 => hYne (by rw [hy0, zero_mul] at hY; exact hY)
      have hyneg : y ≠ W.toAffine.negY x y := by
        rw [j0_negY]
        intro heq
        have h2y : (2 : ZMod p) * y = 0 := by linear_combination heq
        exact (mul_eq_zero.mp h2y).elim h2ne hyne
      have hadd := WeierstrassCurve.Affine.Point.add_of_Y_ne hyneg (h₁ := hns) (h₂ := hns)
      rw [hadd]
      have hsl : W.toAffine.slope x x y y = (3 * x ^ 2) / (2 * y) := by
        rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hyneg, j0_negY]
        change (3 * x ^ 2 + 2 * 0 * x + 0 - 0 * y) / (y - -y) = _
        ring
      simp only [j0JacDbl, hZmn, hYm, or_self, ↓reduceIte]
      set Y2 := (Y * Y) % p
      set S := (4 * X * Y2) % p
      set M := (3 * ((X * X) % p)) % p
      set X3 := ECPP.msub p (M * M) (2 * S)
      have hY2c : (Y2 : ZMod p) = y ^ 2 * (Z : ZMod p) ^ 6 := by
        simp only [Y2, ZMod.natCast_mod, Nat.cast_mul, hY]; ring
      have hSc : (S : ZMod p) = 4 * x * y ^ 2 * (Z : ZMod p) ^ 8 := by
        simp only [S, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat, hX, hY2c]; ring
      have hMc : (M : ZMod p) = 3 * x ^ 2 * (Z : ZMod p) ^ 4 := by
        simp only [M, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat, hX]; ring
      have hX3c : (X3 : ZMod p) = ((3 * x ^ 2) ^ 2 - 8 * x * y ^ 2) * (Z : ZMod p) ^ 8 := by
        simp only [X3, msub_cast_zmod_prime, Nat.cast_mul, Nat.cast_ofNat, hMc, hSc]; ring
      right
      refine ⟨_, _, _, ?_, rfl, ?_, ?_⟩
      · simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat]
        exact mul_ne_zero (mul_ne_zero h2ne hYne) hZne
      · rw [j0_addX, hsl]
        simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat, hX3c, hY]
        field_simp [h2ne, hyne, hZne]
        ring
      · rw [j0_addY, hsl]
        simp only [msub_cast_zmod_prime, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat,
          hMc, hSc, hX3c, hY2c, hY]
        field_simp [h2ne, hyne, hZne]
        ring

private lemma jacRep_j0Add {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (b : ZMod p)
    {J1 J2 : ℕ × ℕ × ℕ} {P1 P2 : (⟨0, 0, 0, 0, b⟩ : WeierstrassCurve (ZMod p)).toAffine.Point}
    (h1 : JacRep (⟨0, 0, 0, 0, b⟩ : WeierstrassCurve (ZMod p)) J1 P1)
    (h2 : JacRep (⟨0, 0, 0, 0, b⟩ : WeierstrassCurve (ZMod p)) J2 P2) :
    JacRep (⟨0, 0, 0, 0, b⟩ : WeierstrassCurve (ZMod p)) (j0JacAdd p J1 J2) (P1 + P2) := by
  set W : WeierstrassCurve (ZMod p) := ⟨0, 0, 0, 0, b⟩
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  rcases J1 with ⟨X1, Y1, Z1⟩
  rcases J2 with ⟨X2, Y2, Z2⟩
  rcases h1 with ⟨hZ1_0, rfl⟩ | ⟨x1, y1, hns1, hZ1ne, rfl, hX1, hY1⟩
  · have hZ1m : Z1 % p = 0 := Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff Z1 p).mp hZ1_0)
    simp only [j0JacAdd, hZ1m, ↓reduceIte, zero_add]
    exact h2
  · have hZ1mn : Z1 % p ≠ 0 := fun h0 =>
      hZ1ne ((ZMod.natCast_eq_zero_iff Z1 p).mpr (Nat.dvd_of_mod_eq_zero h0))
    rcases h2 with ⟨hZ2_0, rfl⟩ | ⟨x2, y2, hns2, hZ2ne, rfl, hX2, hY2⟩
    · have hZ2m : Z2 % p = 0 := Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff Z2 p).mp hZ2_0)
      simp only [j0JacAdd, hZ1mn, hZ2m, ↓reduceIte, add_zero]
      right; exact ⟨x1, y1, hns1, hZ1ne, rfl, hX1, hY1⟩
    · have hZ2mn : Z2 % p ≠ 0 := fun h0 =>
        hZ2ne ((ZMod.natCast_eq_zero_iff Z2 p).mpr (Nat.dvd_of_mod_eq_zero h0))
      simp only [j0JacAdd, hZ1mn, hZ2mn, ↓reduceIte]
      set Z1_2 := (Z1 * Z1) % p
      set Z2_2 := (Z2 * Z2) % p
      set U1 := (X1 * Z2_2) % p
      set U2 := (X2 * Z1_2) % p
      set S1 := (((Y1 * Z2_2) % p) * Z2) % p
      set S2 := (((Y2 * Z1_2) % p) * Z1) % p
      have hU1c : (U1 : ZMod p) = x1 * (Z1 : ZMod p) ^ 2 * (Z2 : ZMod p) ^ 2 := by
        simp only [U1, Z2_2, ZMod.natCast_mod, Nat.cast_mul, hX1]; ring
      have hU2c : (U2 : ZMod p) = x2 * (Z1 : ZMod p) ^ 2 * (Z2 : ZMod p) ^ 2 := by
        simp only [U2, Z1_2, ZMod.natCast_mod, Nat.cast_mul, hX2]; ring
      have hS1c : (S1 : ZMod p) = y1 * (Z1 : ZMod p) ^ 3 * (Z2 : ZMod p) ^ 3 := by
        simp only [S1, Z2_2, ZMod.natCast_mod, Nat.cast_mul, hY1]; ring
      have hS2c : (S2 : ZMod p) = y2 * (Z1 : ZMod p) ^ 3 * (Z2 : ZMod p) ^ 3 := by
        simp only [S2, Z1_2, ZMod.natCast_mod, Nat.cast_mul, hY2]; ring
      have hZ12_sq : (Z1 : ZMod p) ^ 2 * (Z2 : ZMod p) ^ 2 ≠ 0 :=
        mul_ne_zero (pow_ne_zero 2 hZ1ne) (pow_ne_zero 2 hZ2ne)
      have hZ12_cb : (Z1 : ZMod p) ^ 3 * (Z2 : ZMod p) ^ 3 ≠ 0 :=
        mul_ne_zero (pow_ne_zero 3 hZ1ne) (pow_ne_zero 3 hZ2ne)
      by_cases hU : U1 = U2
      · simp only [hU, ↓reduceIte]
        have hx : x1 = x2 := by
          have hc : (U1 : ZMod p) = (U2 : ZMod p) := by rw [hU]
          rw [hU1c, hU2c, mul_assoc, mul_assoc] at hc
          exact mul_right_cancel₀ hZ12_sq hc
        subst hx
        by_cases hS : S1 = S2
        · simp only [hS, ↓reduceIte]
          have hy : y1 = y2 := by
            have hc : (S1 : ZMod p) = (S2 : ZMod p) := by rw [hS]
            rw [hS1c, hS2c, mul_assoc, mul_assoc] at hc
            exact mul_right_cancel₀ hZ12_cb hc
          subst hy
          exact jacRep_j0Dbl hp5 b (Or.inr ⟨x1, y1, hns1, hZ1ne, rfl, hX1, hY1⟩)
        · simp only [hS, ↓reduceIte]
          have hy_ne : y1 ≠ y2 := by
            intro hy; subst hy
            have hc : (S1 : ZMod p) = (S2 : ZMod p) := by rw [hS1c, hS2c]
            have hval := congrArg ZMod.val hc
            rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ hp_pos),
                ZMod.val_natCast_of_lt (Nat.mod_lt _ hp_pos)] at hval
            exact hS hval
          have heq1 := hns1.left
          have heq2 := hns2.left
          rw [WeierstrassCurve.Affine.equation_iff] at heq1 heq2
          change y1 ^ 2 + 0 * x1 * y1 + 0 * y1 = x1 ^ 3 + 0 * x1 ^ 2 + 0 * x1 + b at heq1
          change y2 ^ 2 + 0 * x1 * y2 + 0 * y2 = x1 ^ 3 + 0 * x1 ^ 2 + 0 * x1 + b at heq2
          have hsq : y1 ^ 2 = y2 ^ 2 := by linear_combination heq1 - heq2
          have hsum : y1 + y2 = 0 :=
            (mul_eq_zero.mp (by linear_combination hsq : (y1 - y2) * (y1 + y2) = 0)).resolve_left
              (sub_ne_zero.mpr hy_ne)
          have hy_neg : y1 = W.toAffine.negY x1 y2 := by rw [j0_negY]; linear_combination hsum
          left
          refine ⟨by simp, ?_⟩
          exact WeierstrassCurve.Affine.Point.add_of_Y_eq rfl hy_neg
      · simp only [hU, ↓reduceIte]
        have hx_ne : x1 ≠ x2 := by
          intro hx; subst hx
          have hc : (U1 : ZMod p) = (U2 : ZMod p) := by rw [hU1c, hU2c]
          have hval := congrArg ZMod.val hc
          rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ hp_pos),
              ZMod.val_natCast_of_lt (Nat.mod_lt _ hp_pos)] at hval
          exact hU hval
        have hadd := WeierstrassCurve.Affine.Point.add_of_X_ne hx_ne (h₁ := hns1) (h₂ := hns2)
        rw [hadd]
        have hsl : W.toAffine.slope x1 x2 y1 y2 = (y1 - y2) / (x1 - x2) :=
          WeierstrassCurve.Affine.slope_of_X_ne hx_ne
        set H := ECPP.msub p U2 U1
        set R := ECPP.msub p S2 S1
        have hH_cast : (H : ZMod p) = (x2 - x1) * (Z1 : ZMod p) ^ 2 * (Z2 : ZMod p) ^ 2 := by
          rw [msub_cast_zmod_prime, hU2c, hU1c]; ring
        have hR_cast : (R : ZMod p) = (y2 - y1) * (Z1 : ZMod p) ^ 3 * (Z2 : ZMod p) ^ 3 := by
          rw [msub_cast_zmod_prime, hS2c, hS1c]; ring
        have hxsub_ne : x1 - x2 ≠ 0 := sub_ne_zero.mpr hx_ne
        have hxsub_ne' : x2 - x1 ≠ 0 := sub_ne_zero.mpr hx_ne.symm
        have hH_ne : (H : ZMod p) ≠ 0 := by
          rw [hH_cast, mul_assoc]; exact mul_ne_zero hxsub_ne' hZ12_sq
        right
        refine ⟨_, _, _, ?_, rfl, ?_, ?_⟩
        · simp only [ZMod.natCast_mod, Nat.cast_mul]
          exact mul_ne_zero (mul_ne_zero hH_ne hZ1ne) hZ2ne
        · rw [j0_addX, hsl]
          simp only [msub_cast_zmod_prime, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat,
            hH_cast, hR_cast, hU1c]
          field_simp [hxsub_ne, hZ1ne, hZ2ne]
          ring
        · rw [j0_addY, hsl]
          simp only [msub_cast_zmod_prime, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat,
            hH_cast, hR_cast, hU1c, hS1c]
          field_simp [hxsub_ne, hZ1ne, hZ2ne]
          ring

private lemma jacRep_j0SMulFuel {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (b : ZMod p) :
    ∀ (fuel k : ℕ), k < 2 ^ fuel →
      ∀ (Jacc Jcur : ℕ × ℕ × ℕ) (A C : (⟨0, 0, 0, 0, b⟩ : WeierstrassCurve (ZMod p)).toAffine.Point),
        JacRep (⟨0, 0, 0, 0, b⟩ : WeierstrassCurve (ZMod p)) Jacc A →
        JacRep (⟨0, 0, 0, 0, b⟩ : WeierstrassCurve (ZMod p)) Jcur C →
        JacRep (⟨0, 0, 0, 0, b⟩ : WeierstrassCurve (ZMod p)) (j0JacSMulFuel p fuel k Jacc Jcur) (A + k • C) := by
  intro fuel
  induction fuel with
  | zero =>
    intro k hk Jacc _ A _ hA _
    have hk0 : k = 0 := by simpa using hk
    subst hk0; simpa [j0JacSMulFuel] using hA
  | succ fuel ih =>
    intro k hk Jacc Jcur A C hA hC
    unfold j0JacSMulFuel
    split_ifs with hk0 hodd
    · subst hk0; simpa using hA
    · have hlt : k / 2 < 2 ^ fuel := by rw [pow_succ] at hk; omega
      have hres := ih (k / 2) hlt (j0JacAdd p Jacc Jcur) (j0JacDbl p Jcur) (A + C) (C + C)
        (jacRep_j0Add hp5 b hA hC) (jacRep_j0Dbl hp5 b hC)
      have heq : (A + C) + (k / 2) • (C + C) = A + k • C := by
        rw [← two_nsmul, smul_smul, add_assoc, ← succ_nsmul']; congr 2; omega
      rwa [heq] at hres
    · have hlt : k / 2 < 2 ^ fuel := by rw [pow_succ] at hk; omega
      have hres := ih (k / 2) hlt Jacc (j0JacDbl p Jcur) A (C + C) hA (jacRep_j0Dbl hp5 b hC)
      have heq : A + (k / 2) • (C + C) = A + k • C := by
        rw [← two_nsmul, smul_smul]; congr 2; omega
      rwa [heq] at hres

theorem j0_curve_Δ_ne_zero {p b : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (hb : b % p ≠ 0) :
    (⟨0, 0, 0, 0, (b : ZMod p)⟩ : WeierstrassCurve (ZMod p)).Δ ≠ 0 := by
  have hΔ : (⟨0, 0, 0, 0, (b : ZMod p)⟩ : WeierstrassCurve (ZMod p)).Δ =
      -((432 : ZMod p) * (b : ZMod p) ^ 2) := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  rw [hΔ]
  have h2ne : (2 : ZMod p) ≠ 0 := j0_two_ne_zero hp5
  have h3ne : (3 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h0
    have := Nat.le_of_dvd (by decide) hdvd; omega
  have h432 : (432 : ZMod p) ≠ 0 := by
    have : (432 : ZMod p) = (2 : ZMod p) ^ 4 * (3 : ZMod p) ^ 3 := by norm_num
    rw [this]; exact mul_ne_zero (pow_ne_zero 4 h2ne) (pow_ne_zero 3 h3ne)
  have hbne : (b : ZMod p) ≠ 0 := fun h0 =>
    hb (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff b p).mp h0))
  exact neg_ne_zero.mpr (mul_ne_zero h432 (pow_ne_zero 2 hbne))

theorem j0_point_nonsingular {p b px py : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (hb : b % p ≠ 0)
    (heq : (py * py) % p = (px ^ 3 + b) % p) :
    (⟨0, 0, 0, 0, (b : ZMod p)⟩ : WeierstrassCurve (ZMod p)).toAffine.Nonsingular
      (px : ZMod p) (py : ZMod p) := by
  refine (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero
    (j0_curve_Δ_ne_zero hp5 hb)).mp ?_
  rw [WeierstrassCurve.Affine.equation_iff]
  change (py : ZMod p) ^ 2 + 0 * (px : ZMod p) * (py : ZMod p) + 0 * (py : ZMod p) =
    (px : ZMod p) ^ 3 + 0 * (px : ZMod p) ^ 2 + 0 * (px : ZMod p) + (b : ZMod p)
  have hcast := zmod_natCast_eq_of_mod_eq heq
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow] at hcast
  linear_combination hcast

/-- Universal `j = 0` scalar-order certification theorem: if `(j0JacSMul p fuel n (px, py, 1)).2.2 % p = 0`,
then `n • G = 0` for the nonsingular affine point `G = .some px py hns` on `y² = x³ + b (mod p)`. -/
theorem j0_nsmul_eq_zero_of_check {p b px py fuel n : ℕ} [Fact p.Prime]
    (hp5 : 5 ≤ p) (hfuel : n < 2 ^ fuel)
    (hns : (⟨0, 0, 0, 0, (b : ZMod p)⟩ : WeierstrassCurve (ZMod p)).toAffine.Nonsingular
      (px : ZMod p) (py : ZMod p))
    (hZ : (j0JacSMul p fuel n (px, py, 1)).2.2 % p = 0) :
    n • (WeierstrassCurve.Affine.Point.some (px : ZMod p) (py : ZMod p) hns) = 0 := by
  let G : (⟨0, 0, 0, 0, (b : ZMod p)⟩ : WeierstrassCurve (ZMod p)).toAffine.Point :=
    .some (px : ZMod p) (py : ZMod p) hns
  have h0 : JacRep (⟨0, 0, 0, 0, (b : ZMod p)⟩ : WeierstrassCurve (ZMod p)) (1, 1, 0) 0 :=
    Or.inl ⟨by simp, rfl⟩
  have hG : JacRep (⟨0, 0, 0, 0, (b : ZMod p)⟩ : WeierstrassCurve (ZMod p)) (px, py, 1) G :=
    Or.inr ⟨(px : ZMod p), (py : ZMod p), hns, by simp, rfl, by simp, by simp⟩
  have hrep : JacRep (⟨0, 0, 0, 0, (b : ZMod p)⟩ : WeierstrassCurve (ZMod p))
      (j0JacSMul p fuel n (px, py, 1)) (n • G) := by
    simpa [j0JacSMul] using jacRep_j0SMulFuel hp5 (b : ZMod p) fuel n hfuel (1, 1, 0) (px, py, 1) 0 G h0 hG
  have hZ0 : ((j0JacSMul p fuel n (px, py, 1)).2.2 : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ p).mpr (Nat.dvd_of_mod_eq_zero hZ)
  rcases hrep with ⟨_, hzero⟩ | ⟨_, _, _, hne, _⟩
  · exact hzero
  · exact absurd hZ0 hne

/-! ### 3A. Concrete Kernel-Verified Base Points `G` & Cofactor-1 `n < p` Hasse Closure on ALL FIVE `secp384k1` Curves -/

/-- Concrete nonzero generator `G` on `Roasbeef Twist-Optimal b=11` (`x = 2`). -/
def G_roasbeefTwistOptB11 : roasbeefTwistOptB11.curve.toAffine.Point :=
  .some (2 : ZMod roasbeefTwistOptB11.p)
    (37397767809809652435105539740328135431233953391504884757485441989259737835337178682533918210135092104262620844329686 : ZMod roasbeefTwistOptB11.p)
    (j0_point_nonsingular (by decide) (by decide) (by decide))

/-- Concrete nonzero generator `G` on `callebtc/secp384k1` (`x = 4`). -/
def G_callebtc384k1 : callebtc384k1.curve.toAffine.Point :=
  .some (4 : ZMod callebtc384k1.p)
    (28932986600017644490200587387526711123108215001712462470246128541483392391400910083434324393245392184325488523663774 : ZMod callebtc384k1.p)
    (j0_point_nonsingular (by decide) (by decide) (by decide))

/-- Concrete nonzero generator `G` on `Roasbeef Main` (`x = 1`). -/
def G_roasbeefMain384k1 : roasbeefMain384k1.curve.toAffine.Point :=
  .some (1 : ZMod roasbeefMain384k1.p)
    (17975744290029213815715105434958535767101911572365327988921988694619131859710015433378175485883633793802613942059109 : ZMod roasbeefMain384k1.p)
    (j0_point_nonsingular (by decide) (by decide) (by decide))

/-- Concrete nonzero generator `G` on `Roasbeef Smallest-c` (`x = 1`). -/
def G_roasbeefSmallC384k1 : roasbeefSmallC384k1.curve.toAffine.Point :=
  .some (1 : ZMod roasbeefSmallC384k1.p)
    (20924534958079118229131144727685246713555654155708200500522120923988119801041094985296381470855521303356327350358634 : ZMod roasbeefSmallC384k1.p)
    (j0_point_nonsingular (by decide) (by decide) (by decide))

/-- Concrete nonzero generator `G` on `Roasbeef Lean-Certified` (`x = 1`). -/
def G_roasbeefLeanCert384k1 : roasbeefLeanCert384k1.curve.toAffine.Point :=
  .some (1 : ZMod roasbeefLeanCert384k1.p)
    (27037821426199888100854561441390860832971296556430328211659819838715460219727018472406154129671943173703436054020994 : ZMod roasbeefLeanCert384k1.p)
    (j0_point_nonsingular (by decide) (by decide) (by decide))

theorem roasbeefTwistOptB11_n_nsmul_G : roasbeefTwistOptB11.n • G_roasbeefTwistOptB11 = 0 :=
  j0_nsmul_eq_zero_of_check (fuel := 384) (by decide) (by decide) _ (by decide)

theorem callebtc384k1_n_nsmul_G : callebtc384k1.n • G_callebtc384k1 = 0 :=
  j0_nsmul_eq_zero_of_check (fuel := 384) (by decide) (by decide) _ (by decide)

theorem roasbeefMain384k1_n_nsmul_G : roasbeefMain384k1.n • G_roasbeefMain384k1 = 0 :=
  j0_nsmul_eq_zero_of_check (fuel := 384) (by decide) (by decide) _ (by decide)

theorem roasbeefSmallC384k1_n_nsmul_G : roasbeefSmallC384k1.n • G_roasbeefSmallC384k1 = 0 :=
  j0_nsmul_eq_zero_of_check (fuel := 384) (by decide) (by decide) _ (by decide)

theorem roasbeefLeanCert384k1_n_nsmul_G : roasbeefLeanCert384k1.n • G_roasbeefLeanCert384k1 = 0 :=
  j0_nsmul_eq_zero_of_check (fuel := 384) (by decide) (by decide) _ (by decide)

/-- **HEADLINE — Unconditional Hasse `n < p` Cofactor-1 Closure & Exact `ZMod n ≃ E(𝔽_p)` Bijection
Across ALL FIVE 384-Bit `secp384k1` Curves (Zero Primality Hypotheses!):**
Closes the `n < p` group-order bottleneck unconditionally on all four `n < p` curves AND on
`roasbeefLeanCert384k1`: for every one of the 5 curves, the explicit generator `G` has exact order
`c.n`, cofactor `h = 1`, `#E(𝔽_p) = c.n`, `⟨G⟩ = ⊤`, and bijection `x ↦ x.val • G : ZMod c.n ≃ E(𝔽_p)`. -/
theorem all_five_secp384k1_cofactor_one_and_bijective :
    (addOrderOf G_roasbeefTwistOptB11 = roasbeefTwistOptB11.n ∧
     (AddSubgroup.zmultiples G_roasbeefTwistOptB11).index = 1 ∧
     Fintype.card roasbeefTwistOptB11.curve.toAffine.Point = roasbeefTwistOptB11.n ∧
     AddSubgroup.zmultiples G_roasbeefTwistOptB11 = ⊤ ∧
     Function.Bijective (fun x : ZMod roasbeefTwistOptB11.n => x.val • G_roasbeefTwistOptB11)) ∧
    (addOrderOf G_callebtc384k1 = callebtc384k1.n ∧
     (AddSubgroup.zmultiples G_callebtc384k1).index = 1 ∧
     Fintype.card callebtc384k1.curve.toAffine.Point = callebtc384k1.n ∧
     AddSubgroup.zmultiples G_callebtc384k1 = ⊤ ∧
     Function.Bijective (fun x : ZMod callebtc384k1.n => x.val • G_callebtc384k1)) ∧
    (addOrderOf G_roasbeefMain384k1 = roasbeefMain384k1.n ∧
     (AddSubgroup.zmultiples G_roasbeefMain384k1).index = 1 ∧
     Fintype.card roasbeefMain384k1.curve.toAffine.Point = roasbeefMain384k1.n ∧
     AddSubgroup.zmultiples G_roasbeefMain384k1 = ⊤ ∧
     Function.Bijective (fun x : ZMod roasbeefMain384k1.n => x.val • G_roasbeefMain384k1)) ∧
    (addOrderOf G_roasbeefSmallC384k1 = roasbeefSmallC384k1.n ∧
     (AddSubgroup.zmultiples G_roasbeefSmallC384k1).index = 1 ∧
     Fintype.card roasbeefSmallC384k1.curve.toAffine.Point = roasbeefSmallC384k1.n ∧
     AddSubgroup.zmultiples G_roasbeefSmallC384k1 = ⊤ ∧
     Function.Bijective (fun x : ZMod roasbeefSmallC384k1.n => x.val • G_roasbeefSmallC384k1)) ∧
    (addOrderOf G_roasbeefLeanCert384k1 = roasbeefLeanCert384k1.n ∧
     (AddSubgroup.zmultiples G_roasbeefLeanCert384k1).index = 1 ∧
     Fintype.card roasbeefLeanCert384k1.curve.toAffine.Point = roasbeefLeanCert384k1.n ∧
     AddSubgroup.zmultiples G_roasbeefLeanCert384k1 = ⊤ ∧
     Function.Bijective (fun x : ZMod roasbeefLeanCert384k1.n => x.val • G_roasbeefLeanCert384k1)) := by
  have h1 := @PrimeOrderJ0Curve.cofactor_one_of_point roasbeefTwistOptB11Unconditional
    ⟨roasbeefTwistOptB11_p_prime⟩ (inferInstance : Fintype roasbeefTwistOptB11.curve.toAffine.Point)
    G_roasbeefTwistOptB11 (WeierstrassCurve.Affine.Point.some_ne_zero _) roasbeefTwistOptB11_n_nsmul_G
  have hb1 := @PrimeOrderJ0Curve.curve_bijective_zmod roasbeefTwistOptB11Unconditional
    ⟨roasbeefTwistOptB11_p_prime⟩ (inferInstance : Fintype roasbeefTwistOptB11.curve.toAffine.Point)
    G_roasbeefTwistOptB11 (WeierstrassCurve.Affine.Point.some_ne_zero _) roasbeefTwistOptB11_n_nsmul_G
  have h2 := @PrimeOrderJ0Curve.cofactor_one_of_point callebtc384k1Unconditional
    ⟨callebtc384k1_p_prime⟩ (inferInstance : Fintype callebtc384k1.curve.toAffine.Point)
    G_callebtc384k1 (WeierstrassCurve.Affine.Point.some_ne_zero _) callebtc384k1_n_nsmul_G
  have hb2 := @PrimeOrderJ0Curve.curve_bijective_zmod callebtc384k1Unconditional
    ⟨callebtc384k1_p_prime⟩ (inferInstance : Fintype callebtc384k1.curve.toAffine.Point)
    G_callebtc384k1 (WeierstrassCurve.Affine.Point.some_ne_zero _) callebtc384k1_n_nsmul_G
  have h3 := @PrimeOrderJ0Curve.cofactor_one_of_point roasbeefMain384k1Unconditional
    ⟨roasbeefMain384k1_p_prime⟩ (inferInstance : Fintype roasbeefMain384k1.curve.toAffine.Point)
    G_roasbeefMain384k1 (WeierstrassCurve.Affine.Point.some_ne_zero _) roasbeefMain384k1_n_nsmul_G
  have hb3 := @PrimeOrderJ0Curve.curve_bijective_zmod roasbeefMain384k1Unconditional
    ⟨roasbeefMain384k1_p_prime⟩ (inferInstance : Fintype roasbeefMain384k1.curve.toAffine.Point)
    G_roasbeefMain384k1 (WeierstrassCurve.Affine.Point.some_ne_zero _) roasbeefMain384k1_n_nsmul_G
  have h4 := @PrimeOrderJ0Curve.cofactor_one_of_point roasbeefSmallC384k1Unconditional
    ⟨roasbeefSmallC384k1_p_prime⟩ (inferInstance : Fintype roasbeefSmallC384k1.curve.toAffine.Point)
    G_roasbeefSmallC384k1 (WeierstrassCurve.Affine.Point.some_ne_zero _) roasbeefSmallC384k1_n_nsmul_G
  have hb4 := @PrimeOrderJ0Curve.curve_bijective_zmod roasbeefSmallC384k1Unconditional
    ⟨roasbeefSmallC384k1_p_prime⟩ (inferInstance : Fintype roasbeefSmallC384k1.curve.toAffine.Point)
    G_roasbeefSmallC384k1 (WeierstrassCurve.Affine.Point.some_ne_zero _) roasbeefSmallC384k1_n_nsmul_G
  have h5 := @PrimeOrderJ0Curve.cofactor_one_of_point roasbeefLeanCert384k1Unconditional
    ⟨roasbeefLeanCert384k1_p_prime⟩ (inferInstance : Fintype roasbeefLeanCert384k1.curve.toAffine.Point)
    G_roasbeefLeanCert384k1 (WeierstrassCurve.Affine.Point.some_ne_zero _) roasbeefLeanCert384k1_n_nsmul_G
  have hb5 := @PrimeOrderJ0Curve.curve_bijective_zmod roasbeefLeanCert384k1Unconditional
    ⟨roasbeefLeanCert384k1_p_prime⟩ (inferInstance : Fintype roasbeefLeanCert384k1.curve.toAffine.Point)
    G_roasbeefLeanCert384k1 (WeierstrassCurve.Affine.Point.some_ne_zero _) roasbeefLeanCert384k1_n_nsmul_G
  exact ⟨⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, hb1⟩,
         ⟨h2.1, h2.2.1, h2.2.2.1, h2.2.2.2, hb2⟩,
         ⟨h3.1, h3.2.1, h3.2.2.1, h3.2.2.2, hb3⟩,
         ⟨h4.1, h4.2.1, h4.2.2.1, h4.2.2.2, hb4⟩,
         ⟨h5.1, h5.2.1, h5.2.2.1, h5.2.2.2, hb5⟩⟩

/-! ### 3B. Unconditional Cheon Immunity Discharges & Exact 383-Bit MOV / Doubling Orders -/

/-- **Unconditional Cheon `n - 1` Immunity Floor for `Roasbeef Twist-Optimal b=11`:**
Eliminates `(hq : Nat.Prime q373_twistOpt)` from `roasbeefTwistOptB11_cheon_nm1_floor`!
EVERY divisor `d ∣ roasbeefTwistOptB11.n - 1` unconditionally satisfies `2^186 < cheonCost n d`
and `2^186 < cheonSDHCost n d`. -/
theorem roasbeefTwistOptB11_cheon_nm1_floor_unconditional
    {d : ℕ} (hdvd : d ∣ roasbeefTwistOptB11.n - 1) :
    2 ^ 186 < cheonCost roasbeefTwistOptB11.n d ∧
    2 ^ 186 < cheonSDHCost roasbeefTwistOptB11.n d :=
  roasbeefTwistOptB11_cheon_nm1_floor q373_twistOpt_prime hdvd

/-- **Unconditional `> 2^56×` Cheon Separation (`Roasbeef Twist-Optimal b=11` vs `callebtc/secp384k1`):**
Eliminates `(hq : Nat.Prime q373_twistOpt)` from `callebtc_vs_roasbeefTwistOptB11_cheon_separation`! -/
theorem callebtc_vs_roasbeefTwistOptB11_cheon_separation_unconditional
    {d : ℕ} (hdvd : d ∣ roasbeefTwistOptB11.n - 1) :
    2 ^ 56 * cheonCost callebtc384k1.n d_calle_nm1 < cheonCost roasbeefTwistOptB11.n d :=
  callebtc_vs_roasbeefTwistOptB11_cheon_separation q373_twistOpt_prime hdvd

/-- **Exact 383-Bit MOV Embedding Degree on `Roasbeef Twist-Optimal b=11` (Unconditional):**
Certifies `orderOf (roasbeefTwistOptB11.p : ZMod roasbeefTwistOptB11.n) = (n - 1) / 2 > 2^382`! -/
theorem roasbeefTwistOptB11_embedding_degree_exact :
    orderOf (roasbeefTwistOptB11.p : ZMod roasbeefTwistOptB11.n) =
      (roasbeefTwistOptB11.n - 1) / 2 ∧
    2 ^ 382 < orderOf (roasbeefTwistOptB11.p : ZMod roasbeefTwistOptB11.n) := by
  have hord : orderOf (roasbeefTwistOptB11.p : ZMod roasbeefTwistOptB11.n) =
      (roasbeefTwistOptB11.n - 1) / 2 := by
    apply orderOf_eq_of_factorProd (fuel := 384) (by decide) (by decide) (by decide)
      [(2, 3), (3, 1), (7, 2), (q373_twistOpt, 1)]
      (by decide)
    · intro x hx; simp at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · exact q373_twistOpt_prime
    · decide
    · intro x hx; simp at hx
      rcases hx with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
  exact ⟨hord, by rw [hord]; decide⟩

/-- **Exact 382-Bit Doubling-Orbit Period on `Roasbeef Twist-Optimal b=11` (Unconditional):**
Certifies `orderOf (2 : ZMod roasbeefTwistOptB11.n) = (n - 1) / 4 > 2^381`! -/
theorem roasbeefTwistOptB11_doubling_order_exact :
    orderOf (2 : ZMod roasbeefTwistOptB11.n) = (roasbeefTwistOptB11.n - 1) / 4 ∧
    2 ^ 381 < orderOf (2 : ZMod roasbeefTwistOptB11.n) := by
  have hord : orderOf (2 : ZMod roasbeefTwistOptB11.n) = (roasbeefTwistOptB11.n - 1) / 4 := by
    apply orderOf_eq_of_factorProd (fuel := 384) (by decide) (by decide) (by decide)
      [(2, 2), (3, 1), (7, 2), (q373_twistOpt, 1)]
      (by decide)
    · intro x hx; simp at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · exact q373_twistOpt_prime
    · decide
    · intro x hx; simp at hx
      rcases hx with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
  exact ⟨hord, by rw [hord]; decide⟩

/-- **Exact 383-Bit MOV Embedding Degree on `Roasbeef Lean-Certified` (Unconditional):**
Certifies `orderOf (roasbeefLeanCert384k1.p : ZMod roasbeefLeanCert384k1.n) = (n - 1) / 2 > 2^382`! -/
theorem roasbeefLeanCert384k1_embedding_degree_exact :
    orderOf (roasbeefLeanCert384k1.p : ZMod roasbeefLeanCert384k1.n) =
      (roasbeefLeanCert384k1.n - 1) / 2 ∧
    2 ^ 382 < orderOf (roasbeefLeanCert384k1.p : ZMod roasbeefLeanCert384k1.n) := by
  have hord : orderOf (roasbeefLeanCert384k1.p : ZMod roasbeefLeanCert384k1.n) =
      (roasbeefLeanCert384k1.n - 1) / 2 := by
    apply orderOf_eq_of_factorProd (fuel := 384) (by decide) (by decide) (by decide)
      [(2, 1), (3, 1), (7, 1), (1571, 1), (15937, 1), (1948091, 1), (q333_leanCert, 1)]
      (by decide)
    · intro x hx; simp at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · exact pock_prime_1948091
      · exact q333_leanCert_prime
    · decide
    · intro x hx; simp at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
  exact ⟨hord, by rw [hord]; decide⟩

/-- **Exact 383-Bit Doubling-Orbit Period on `Roasbeef Lean-Certified` (Unconditional):**
Certifies `orderOf (2 : ZMod roasbeefLeanCert384k1.n) = (n - 1) / 3 > 2^382`! -/
theorem roasbeefLeanCert384k1_doubling_order_exact :
    orderOf (2 : ZMod roasbeefLeanCert384k1.n) = (roasbeefLeanCert384k1.n - 1) / 3 ∧
    2 ^ 382 < orderOf (2 : ZMod roasbeefLeanCert384k1.n) := by
  have hord : orderOf (2 : ZMod roasbeefLeanCert384k1.n) = (roasbeefLeanCert384k1.n - 1) / 3 := by
    apply orderOf_eq_of_factorProd (fuel := 384) (by decide) (by decide) (by decide)
      [(2, 2), (7, 1), (1571, 1), (15937, 1), (1948091, 1), (q333_leanCert, 1)]
      (by decide)
    · intro x hx; simp at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · exact pock_prime_1948091
      · exact q333_leanCert_prime
    · decide
    · intro x hx; simp at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
  exact ⟨hord, by rw [hord]; decide⟩

/-! ### 3C. 100% Unconditional Sharp Weil Additive Exponential-Sum Bounds on ALL FIVE 384-Bit `secp384k1` Curves -/

/-- **100% Unconditional Sharp Weil Bound on Literal `Roasbeef Twist-Optimal b=11` (`≤ 4√p` / `≤ 3√p`):**
Exact 384-bit `secp384k1` peer to `secp256k1_expSum_sharp_weil` and
`P521UnconditionalWeil.p521_expSum_sharp_weil` — zero primality, cofactor, or Hasse hypotheses! -/
theorem roasbeefTwistOptB11_expSum_sharp_weil
    {ξ η : ZMod roasbeefTwistOptB11.p} (hξη : ξ ≠ 0 ∨ η ≠ 0) :
    ‖∑ k ∈ (Finset.univ : Finset (ZMod roasbeefTwistOptB11.n)).erase 0,
        Complex.exp (2 * Real.pi * Complex.I *
          ((ξ * affPointX (k.val • G_roasbeefTwistOptB11) +
            η * affPointY (k.val • G_roasbeefTwistOptB11)).val : ℂ) /
          (roasbeefTwistOptB11.p : ℂ))‖ ≤
      if η ≠ 0 then 4 * Real.sqrt (roasbeefTwistOptB11.p : ℝ)
      else 3 * Real.sqrt (roasbeefTwistOptB11.p : ℝ) :=
  cofactor_one_expSum_sharp_weil (p := roasbeefTwistOptB11.p) (n := roasbeefTwistOptB11.n)
    (by decide) (0 : ZMod roasbeefTwistOptB11.p) (roasbeefTwistOptB11.b : ZMod roasbeefTwistOptB11.p)
    (j0_curve_Δ_ne_zero (by decide) (by decide))
    G_roasbeefTwistOptB11 (WeierstrassCurve.Affine.Point.some_ne_zero _)
    roasbeefTwistOptB11_n_nsmul_G (by decide) (by decide) ξ η hξη

/-- **100% Unconditional Sharp Weil Bound on Literal `callebtc/secp384k1` (`≤ 4√p` / `≤ 3√p`).** -/
theorem callebtc384k1_expSum_sharp_weil
    {ξ η : ZMod callebtc384k1.p} (hξη : ξ ≠ 0 ∨ η ≠ 0) :
    ‖∑ k ∈ (Finset.univ : Finset (ZMod callebtc384k1.n)).erase 0,
        Complex.exp (2 * Real.pi * Complex.I *
          ((ξ * affPointX (k.val • G_callebtc384k1) +
            η * affPointY (k.val • G_callebtc384k1)).val : ℂ) /
          (callebtc384k1.p : ℂ))‖ ≤
      if η ≠ 0 then 4 * Real.sqrt (callebtc384k1.p : ℝ)
      else 3 * Real.sqrt (callebtc384k1.p : ℝ) :=
  cofactor_one_expSum_sharp_weil (p := callebtc384k1.p) (n := callebtc384k1.n)
    (by decide) (0 : ZMod callebtc384k1.p) (callebtc384k1.b : ZMod callebtc384k1.p)
    (j0_curve_Δ_ne_zero (by decide) (by decide))
    G_callebtc384k1 (WeierstrassCurve.Affine.Point.some_ne_zero _)
    callebtc384k1_n_nsmul_G (by decide) (by decide) ξ η hξη

/-- **100% Unconditional Sharp Weil Bound on Literal `Roasbeef Main` (`≤ 4√p` / `≤ 3√p`).** -/
theorem roasbeefMain384k1_expSum_sharp_weil
    {ξ η : ZMod roasbeefMain384k1.p} (hξη : ξ ≠ 0 ∨ η ≠ 0) :
    ‖∑ k ∈ (Finset.univ : Finset (ZMod roasbeefMain384k1.n)).erase 0,
        Complex.exp (2 * Real.pi * Complex.I *
          ((ξ * affPointX (k.val • G_roasbeefMain384k1) +
            η * affPointY (k.val • G_roasbeefMain384k1)).val : ℂ) /
          (roasbeefMain384k1.p : ℂ))‖ ≤
      if η ≠ 0 then 4 * Real.sqrt (roasbeefMain384k1.p : ℝ)
      else 3 * Real.sqrt (roasbeefMain384k1.p : ℝ) :=
  cofactor_one_expSum_sharp_weil (p := roasbeefMain384k1.p) (n := roasbeefMain384k1.n)
    (by decide) (0 : ZMod roasbeefMain384k1.p) (roasbeefMain384k1.b : ZMod roasbeefMain384k1.p)
    (j0_curve_Δ_ne_zero (by decide) (by decide))
    G_roasbeefMain384k1 (WeierstrassCurve.Affine.Point.some_ne_zero _)
    roasbeefMain384k1_n_nsmul_G (by decide) (by decide) ξ η hξη

/-- **100% Unconditional Sharp Weil Bound on Literal `Roasbeef Smallest-c` (`≤ 4√p` / `≤ 3√p`).** -/
theorem roasbeefSmallC384k1_expSum_sharp_weil
    {ξ η : ZMod roasbeefSmallC384k1.p} (hξη : ξ ≠ 0 ∨ η ≠ 0) :
    ‖∑ k ∈ (Finset.univ : Finset (ZMod roasbeefSmallC384k1.n)).erase 0,
        Complex.exp (2 * Real.pi * Complex.I *
          ((ξ * affPointX (k.val • G_roasbeefSmallC384k1) +
            η * affPointY (k.val • G_roasbeefSmallC384k1)).val : ℂ) /
          (roasbeefSmallC384k1.p : ℂ))‖ ≤
      if η ≠ 0 then 4 * Real.sqrt (roasbeefSmallC384k1.p : ℝ)
      else 3 * Real.sqrt (roasbeefSmallC384k1.p : ℝ) :=
  cofactor_one_expSum_sharp_weil (p := roasbeefSmallC384k1.p) (n := roasbeefSmallC384k1.n)
    (by decide) (0 : ZMod roasbeefSmallC384k1.p) (roasbeefSmallC384k1.b : ZMod roasbeefSmallC384k1.p)
    (j0_curve_Δ_ne_zero (by decide) (by decide))
    G_roasbeefSmallC384k1 (WeierstrassCurve.Affine.Point.some_ne_zero _)
    roasbeefSmallC384k1_n_nsmul_G (by decide) (by decide) ξ η hξη

/-- **100% Unconditional Sharp Weil Bound on Literal `Roasbeef Lean-Certified` (`≤ 4√p` / `≤ 3√p`).** -/
theorem roasbeefLeanCert384k1_expSum_sharp_weil
    {ξ η : ZMod roasbeefLeanCert384k1.p} (hξη : ξ ≠ 0 ∨ η ≠ 0) :
    ‖∑ k ∈ (Finset.univ : Finset (ZMod roasbeefLeanCert384k1.n)).erase 0,
        Complex.exp (2 * Real.pi * Complex.I *
          ((ξ * affPointX (k.val • G_roasbeefLeanCert384k1) +
            η * affPointY (k.val • G_roasbeefLeanCert384k1)).val : ℂ) /
          (roasbeefLeanCert384k1.p : ℂ))‖ ≤
      if η ≠ 0 then 4 * Real.sqrt (roasbeefLeanCert384k1.p : ℝ)
      else 3 * Real.sqrt (roasbeefLeanCert384k1.p : ℝ) :=
  cofactor_one_expSum_sharp_weil (p := roasbeefLeanCert384k1.p) (n := roasbeefLeanCert384k1.n)
    (by decide) (0 : ZMod roasbeefLeanCert384k1.p)
    (roasbeefLeanCert384k1.b : ZMod roasbeefLeanCert384k1.p)
    (j0_curve_Δ_ne_zero (by decide) (by decide))
    G_roasbeefLeanCert384k1 (WeierstrassCurve.Affine.Point.some_ne_zero _)
    roasbeefLeanCert384k1_n_nsmul_G (by decide) (by decide) ξ η hξη


/-! ### 3D. Model-Interface Exports Matching `Challenge.lean` -/

private lemma G_roasbeefTwistOptB11_eq_cast
    (hns : roasbeefTwistOptB11.curve.toAffine.Nonsingular
      (G_roasbeefTwistOptB11_x : ZMod roasbeefTwistOptB11.p)
      (G_roasbeefTwistOptB11_y : ZMod roasbeefTwistOptB11.p)) :
    (WeierstrassCurve.Affine.Point.some
      (G_roasbeefTwistOptB11_x : ZMod roasbeefTwistOptB11.p)
      (G_roasbeefTwistOptB11_y : ZMod roasbeefTwistOptB11.p) hns :
        roasbeefTwistOptB11.curve.toAffine.Point) = G_roasbeefTwistOptB11 := by
  unfold G_roasbeefTwistOptB11 G_roasbeefTwistOptB11_x G_roasbeefTwistOptB11_y
  simp only [Nat.cast_ofNat]

private lemma G_callebtc384k1_eq_cast
    (hns : callebtc384k1.curve.toAffine.Nonsingular
      (G_callebtc384k1_x : ZMod callebtc384k1.p)
      (G_callebtc384k1_y : ZMod callebtc384k1.p)) :
    (WeierstrassCurve.Affine.Point.some
      (G_callebtc384k1_x : ZMod callebtc384k1.p)
      (G_callebtc384k1_y : ZMod callebtc384k1.p) hns :
        callebtc384k1.curve.toAffine.Point) = G_callebtc384k1 := by
  unfold G_callebtc384k1 G_callebtc384k1_x G_callebtc384k1_y
  simp only [Nat.cast_ofNat]

private lemma G_roasbeefMain384k1_eq_cast
    (hns : roasbeefMain384k1.curve.toAffine.Nonsingular
      (G_roasbeefMain384k1_x : ZMod roasbeefMain384k1.p)
      (G_roasbeefMain384k1_y : ZMod roasbeefMain384k1.p)) :
    (WeierstrassCurve.Affine.Point.some
      (G_roasbeefMain384k1_x : ZMod roasbeefMain384k1.p)
      (G_roasbeefMain384k1_y : ZMod roasbeefMain384k1.p) hns :
        roasbeefMain384k1.curve.toAffine.Point) = G_roasbeefMain384k1 := by
  unfold G_roasbeefMain384k1 G_roasbeefMain384k1_x G_roasbeefMain384k1_y
  simp only [Nat.cast_one, Nat.cast_ofNat]

private lemma G_roasbeefSmallC384k1_eq_cast
    (hns : roasbeefSmallC384k1.curve.toAffine.Nonsingular
      (G_roasbeefSmallC384k1_x : ZMod roasbeefSmallC384k1.p)
      (G_roasbeefSmallC384k1_y : ZMod roasbeefSmallC384k1.p)) :
    (WeierstrassCurve.Affine.Point.some
      (G_roasbeefSmallC384k1_x : ZMod roasbeefSmallC384k1.p)
      (G_roasbeefSmallC384k1_y : ZMod roasbeefSmallC384k1.p) hns :
        roasbeefSmallC384k1.curve.toAffine.Point) = G_roasbeefSmallC384k1 := by
  unfold G_roasbeefSmallC384k1 G_roasbeefSmallC384k1_x G_roasbeefSmallC384k1_y
  simp only [Nat.cast_one, Nat.cast_ofNat]

private lemma G_roasbeefLeanCert384k1_eq_cast
    (hns : roasbeefLeanCert384k1.curve.toAffine.Nonsingular
      (G_roasbeefLeanCert384k1_x : ZMod roasbeefLeanCert384k1.p)
      (G_roasbeefLeanCert384k1_y : ZMod roasbeefLeanCert384k1.p)) :
    (WeierstrassCurve.Affine.Point.some
      (G_roasbeefLeanCert384k1_x : ZMod roasbeefLeanCert384k1.p)
      (G_roasbeefLeanCert384k1_y : ZMod roasbeefLeanCert384k1.p) hns :
        roasbeefLeanCert384k1.curve.toAffine.Point) = G_roasbeefLeanCert384k1 := by
  unfold G_roasbeefLeanCert384k1 G_roasbeefLeanCert384k1_x G_roasbeefLeanCert384k1_y
  simp only [Nat.cast_one, Nat.cast_ofNat]

theorem roasbeefTwistOptB11_n_nsmul_G_export :
    HasOrderMultiplePoint roasbeefTwistOptB11 G_roasbeefTwistOptB11_x G_roasbeefTwistOptB11_y := by
  have hns : roasbeefTwistOptB11.curve.toAffine.Nonsingular
      (G_roasbeefTwistOptB11_x : ZMod roasbeefTwistOptB11.p)
      (G_roasbeefTwistOptB11_y : ZMod roasbeefTwistOptB11.p) :=
    j0_point_nonsingular (by decide) (by decide) (by decide)
  refine ⟨inferInstance, hns, ?_⟩
  rw [G_roasbeefTwistOptB11_eq_cast hns]; exact roasbeefTwistOptB11_n_nsmul_G

theorem callebtc384k1_n_nsmul_G_export :
    HasOrderMultiplePoint callebtc384k1 G_callebtc384k1_x G_callebtc384k1_y := by
  have hns : callebtc384k1.curve.toAffine.Nonsingular
      (G_callebtc384k1_x : ZMod callebtc384k1.p)
      (G_callebtc384k1_y : ZMod callebtc384k1.p) :=
    j0_point_nonsingular (by decide) (by decide) (by decide)
  refine ⟨inferInstance, hns, ?_⟩
  rw [G_callebtc384k1_eq_cast hns]; exact callebtc384k1_n_nsmul_G

theorem roasbeefMain384k1_n_nsmul_G_export :
    HasOrderMultiplePoint roasbeefMain384k1 G_roasbeefMain384k1_x G_roasbeefMain384k1_y := by
  have hns : roasbeefMain384k1.curve.toAffine.Nonsingular
      (G_roasbeefMain384k1_x : ZMod roasbeefMain384k1.p)
      (G_roasbeefMain384k1_y : ZMod roasbeefMain384k1.p) :=
    j0_point_nonsingular (by decide) (by decide) (by decide)
  refine ⟨inferInstance, hns, ?_⟩
  rw [G_roasbeefMain384k1_eq_cast hns]; exact roasbeefMain384k1_n_nsmul_G

theorem roasbeefSmallC384k1_n_nsmul_G_export :
    HasOrderMultiplePoint roasbeefSmallC384k1 G_roasbeefSmallC384k1_x G_roasbeefSmallC384k1_y := by
  have hns : roasbeefSmallC384k1.curve.toAffine.Nonsingular
      (G_roasbeefSmallC384k1_x : ZMod roasbeefSmallC384k1.p)
      (G_roasbeefSmallC384k1_y : ZMod roasbeefSmallC384k1.p) :=
    j0_point_nonsingular (by decide) (by decide) (by decide)
  refine ⟨inferInstance, hns, ?_⟩
  rw [G_roasbeefSmallC384k1_eq_cast hns]; exact roasbeefSmallC384k1_n_nsmul_G

theorem roasbeefLeanCert384k1_n_nsmul_G_export :
    HasOrderMultiplePoint roasbeefLeanCert384k1 G_roasbeefLeanCert384k1_x G_roasbeefLeanCert384k1_y := by
  have hns : roasbeefLeanCert384k1.curve.toAffine.Nonsingular
      (G_roasbeefLeanCert384k1_x : ZMod roasbeefLeanCert384k1.p)
      (G_roasbeefLeanCert384k1_y : ZMod roasbeefLeanCert384k1.p) :=
    j0_point_nonsingular (by decide) (by decide) (by decide)
  refine ⟨inferInstance, hns, ?_⟩
  rw [G_roasbeefLeanCert384k1_eq_cast hns]; exact roasbeefLeanCert384k1_n_nsmul_G

theorem all_five_secp384k1_cofactor_one_and_bijective_export :
    HasCofactorOneGenerator roasbeefTwistOptB11 G_roasbeefTwistOptB11_x G_roasbeefTwistOptB11_y ∧
    HasCofactorOneGenerator callebtc384k1 G_callebtc384k1_x G_callebtc384k1_y ∧
    HasCofactorOneGenerator roasbeefMain384k1 G_roasbeefMain384k1_x G_roasbeefMain384k1_y ∧
    HasCofactorOneGenerator roasbeefSmallC384k1 G_roasbeefSmallC384k1_x G_roasbeefSmallC384k1_y ∧
    HasCofactorOneGenerator roasbeefLeanCert384k1 G_roasbeefLeanCert384k1_x G_roasbeefLeanCert384k1_y := by
  have h := all_five_secp384k1_cofactor_one_and_bijective
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hns : roasbeefTwistOptB11.curve.toAffine.Nonsingular
        (G_roasbeefTwistOptB11_x : ZMod roasbeefTwistOptB11.p)
        (G_roasbeefTwistOptB11_y : ZMod roasbeefTwistOptB11.p) :=
      j0_point_nonsingular (by decide) (by decide) (by decide)
    refine ⟨inferInstance, hns, ?_⟩
    dsimp only; rw [G_roasbeefTwistOptB11_eq_cast hns]
    exact ⟨roasbeefTwistOptB11_n_nsmul_G, h.1.1, h.1.2.1,
      (congrArg (@Fintype.card _) (Subsingleton.elim _ _)).trans h.1.2.2.1,
      h.1.2.2.2.1, h.1.2.2.2.2⟩
  · have hns : callebtc384k1.curve.toAffine.Nonsingular
        (G_callebtc384k1_x : ZMod callebtc384k1.p)
        (G_callebtc384k1_y : ZMod callebtc384k1.p) :=
      j0_point_nonsingular (by decide) (by decide) (by decide)
    refine ⟨inferInstance, hns, ?_⟩
    dsimp only; rw [G_callebtc384k1_eq_cast hns]
    exact ⟨callebtc384k1_n_nsmul_G, h.2.1.1, h.2.1.2.1,
      (congrArg (@Fintype.card _) (Subsingleton.elim _ _)).trans h.2.1.2.2.1,
      h.2.1.2.2.2.1, h.2.1.2.2.2.2⟩
  · have hns : roasbeefMain384k1.curve.toAffine.Nonsingular
        (G_roasbeefMain384k1_x : ZMod roasbeefMain384k1.p)
        (G_roasbeefMain384k1_y : ZMod roasbeefMain384k1.p) :=
      j0_point_nonsingular (by decide) (by decide) (by decide)
    refine ⟨inferInstance, hns, ?_⟩
    dsimp only; rw [G_roasbeefMain384k1_eq_cast hns]
    exact ⟨roasbeefMain384k1_n_nsmul_G, h.2.2.1.1, h.2.2.1.2.1,
      (congrArg (@Fintype.card _) (Subsingleton.elim _ _)).trans h.2.2.1.2.2.1,
      h.2.2.1.2.2.2.1, h.2.2.1.2.2.2.2⟩
  · have hns : roasbeefSmallC384k1.curve.toAffine.Nonsingular
        (G_roasbeefSmallC384k1_x : ZMod roasbeefSmallC384k1.p)
        (G_roasbeefSmallC384k1_y : ZMod roasbeefSmallC384k1.p) :=
      j0_point_nonsingular (by decide) (by decide) (by decide)
    refine ⟨inferInstance, hns, ?_⟩
    dsimp only; rw [G_roasbeefSmallC384k1_eq_cast hns]
    exact ⟨roasbeefSmallC384k1_n_nsmul_G, h.2.2.2.1.1, h.2.2.2.1.2.1,
      (congrArg (@Fintype.card _) (Subsingleton.elim _ _)).trans h.2.2.2.1.2.2.1,
      h.2.2.2.1.2.2.2.1, h.2.2.2.1.2.2.2.2⟩
  · have hns : roasbeefLeanCert384k1.curve.toAffine.Nonsingular
        (G_roasbeefLeanCert384k1_x : ZMod roasbeefLeanCert384k1.p)
        (G_roasbeefLeanCert384k1_y : ZMod roasbeefLeanCert384k1.p) :=
      j0_point_nonsingular (by decide) (by decide) (by decide)
    refine ⟨inferInstance, hns, ?_⟩
    dsimp only; rw [G_roasbeefLeanCert384k1_eq_cast hns]
    exact ⟨roasbeefLeanCert384k1_n_nsmul_G, h.2.2.2.2.1, h.2.2.2.2.2.1,
      (congrArg (@Fintype.card _) (Subsingleton.elim _ _)).trans h.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩

theorem roasbeefTwistOptB11_expSum_sharp_weil_export :
    SatisfiesSharpWeil roasbeefTwistOptB11.p roasbeefTwistOptB11.n 0
      (roasbeefTwistOptB11.b : ZMod roasbeefTwistOptB11.p)
      G_roasbeefTwistOptB11_x G_roasbeefTwistOptB11_y := by
  have hns : (shortWeierstrass (0 : ZMod roasbeefTwistOptB11.p)
      (roasbeefTwistOptB11.b : ZMod roasbeefTwistOptB11.p)).toAffine.Nonsingular
      (G_roasbeefTwistOptB11_x : ZMod roasbeefTwistOptB11.p)
      (G_roasbeefTwistOptB11_y : ZMod roasbeefTwistOptB11.p) :=
    j0_point_nonsingular (by decide) (by decide) (by decide)
  refine ⟨inferInstance, hns, fun ξ η hξη =>
    cofactor_one_expSum_sharp_weil (p := roasbeefTwistOptB11.p) (n := roasbeefTwistOptB11.n)
      (by decide) 0 (roasbeefTwistOptB11.b : ZMod roasbeefTwistOptB11.p)
      (j0_curve_Δ_ne_zero (by decide) (by decide))
      (.some _ _ hns) (WeierstrassCurve.Affine.Point.some_ne_zero _)
      (by
        change roasbeefTwistOptB11.n •
          (WeierstrassCurve.Affine.Point.some _ _ hns : roasbeefTwistOptB11.curve.toAffine.Point) = 0
        rw [G_roasbeefTwistOptB11_eq_cast hns]
        exact roasbeefTwistOptB11_n_nsmul_G)
      (by decide) (by decide) ξ η hξη⟩

theorem callebtc384k1_expSum_sharp_weil_export :
    SatisfiesSharpWeil callebtc384k1.p callebtc384k1.n 0
      (callebtc384k1.b : ZMod callebtc384k1.p)
      G_callebtc384k1_x G_callebtc384k1_y := by
  have hns : (shortWeierstrass (0 : ZMod callebtc384k1.p)
      (callebtc384k1.b : ZMod callebtc384k1.p)).toAffine.Nonsingular
      (G_callebtc384k1_x : ZMod callebtc384k1.p)
      (G_callebtc384k1_y : ZMod callebtc384k1.p) :=
    j0_point_nonsingular (by decide) (by decide) (by decide)
  refine ⟨inferInstance, hns, fun ξ η hξη =>
    cofactor_one_expSum_sharp_weil (p := callebtc384k1.p) (n := callebtc384k1.n)
      (by decide) 0 (callebtc384k1.b : ZMod callebtc384k1.p)
      (j0_curve_Δ_ne_zero (by decide) (by decide))
      (.some _ _ hns) (WeierstrassCurve.Affine.Point.some_ne_zero _)
      (by
        change callebtc384k1.n •
          (WeierstrassCurve.Affine.Point.some _ _ hns : callebtc384k1.curve.toAffine.Point) = 0
        rw [G_callebtc384k1_eq_cast hns]
        exact callebtc384k1_n_nsmul_G)
      (by decide) (by decide) ξ η hξη⟩

theorem roasbeefMain384k1_expSum_sharp_weil_export :
    SatisfiesSharpWeil roasbeefMain384k1.p roasbeefMain384k1.n 0
      (roasbeefMain384k1.b : ZMod roasbeefMain384k1.p)
      G_roasbeefMain384k1_x G_roasbeefMain384k1_y := by
  have hns : (shortWeierstrass (0 : ZMod roasbeefMain384k1.p)
      (roasbeefMain384k1.b : ZMod roasbeefMain384k1.p)).toAffine.Nonsingular
      (G_roasbeefMain384k1_x : ZMod roasbeefMain384k1.p)
      (G_roasbeefMain384k1_y : ZMod roasbeefMain384k1.p) :=
    j0_point_nonsingular (by decide) (by decide) (by decide)
  refine ⟨inferInstance, hns, fun ξ η hξη =>
    cofactor_one_expSum_sharp_weil (p := roasbeefMain384k1.p) (n := roasbeefMain384k1.n)
      (by decide) 0 (roasbeefMain384k1.b : ZMod roasbeefMain384k1.p)
      (j0_curve_Δ_ne_zero (by decide) (by decide))
      (.some _ _ hns) (WeierstrassCurve.Affine.Point.some_ne_zero _)
      (by
        change roasbeefMain384k1.n •
          (WeierstrassCurve.Affine.Point.some _ _ hns : roasbeefMain384k1.curve.toAffine.Point) = 0
        rw [G_roasbeefMain384k1_eq_cast hns]
        exact roasbeefMain384k1_n_nsmul_G)
      (by decide) (by decide) ξ η hξη⟩

theorem roasbeefSmallC384k1_expSum_sharp_weil_export :
    SatisfiesSharpWeil roasbeefSmallC384k1.p roasbeefSmallC384k1.n 0
      (roasbeefSmallC384k1.b : ZMod roasbeefSmallC384k1.p)
      G_roasbeefSmallC384k1_x G_roasbeefSmallC384k1_y := by
  have hns : (shortWeierstrass (0 : ZMod roasbeefSmallC384k1.p)
      (roasbeefSmallC384k1.b : ZMod roasbeefSmallC384k1.p)).toAffine.Nonsingular
      (G_roasbeefSmallC384k1_x : ZMod roasbeefSmallC384k1.p)
      (G_roasbeefSmallC384k1_y : ZMod roasbeefSmallC384k1.p) :=
    j0_point_nonsingular (by decide) (by decide) (by decide)
  refine ⟨inferInstance, hns, fun ξ η hξη =>
    cofactor_one_expSum_sharp_weil (p := roasbeefSmallC384k1.p) (n := roasbeefSmallC384k1.n)
      (by decide) 0 (roasbeefSmallC384k1.b : ZMod roasbeefSmallC384k1.p)
      (j0_curve_Δ_ne_zero (by decide) (by decide))
      (.some _ _ hns) (WeierstrassCurve.Affine.Point.some_ne_zero _)
      (by
        change roasbeefSmallC384k1.n •
          (WeierstrassCurve.Affine.Point.some _ _ hns : roasbeefSmallC384k1.curve.toAffine.Point) = 0
        rw [G_roasbeefSmallC384k1_eq_cast hns]
        exact roasbeefSmallC384k1_n_nsmul_G)
      (by decide) (by decide) ξ η hξη⟩

theorem roasbeefLeanCert384k1_expSum_sharp_weil_export :
    SatisfiesSharpWeil roasbeefLeanCert384k1.p roasbeefLeanCert384k1.n 0
      (roasbeefLeanCert384k1.b : ZMod roasbeefLeanCert384k1.p)
      G_roasbeefLeanCert384k1_x G_roasbeefLeanCert384k1_y := by
  have hns : (shortWeierstrass (0 : ZMod roasbeefLeanCert384k1.p)
      (roasbeefLeanCert384k1.b : ZMod roasbeefLeanCert384k1.p)).toAffine.Nonsingular
      (G_roasbeefLeanCert384k1_x : ZMod roasbeefLeanCert384k1.p)
      (G_roasbeefLeanCert384k1_y : ZMod roasbeefLeanCert384k1.p) :=
    j0_point_nonsingular (by decide) (by decide) (by decide)
  refine ⟨inferInstance, hns, fun ξ η hξη =>
    cofactor_one_expSum_sharp_weil (p := roasbeefLeanCert384k1.p) (n := roasbeefLeanCert384k1.n)
      (by decide) 0 (roasbeefLeanCert384k1.b : ZMod roasbeefLeanCert384k1.p)
      (j0_curve_Δ_ne_zero (by decide) (by decide))
      (.some _ _ hns) (WeierstrassCurve.Affine.Point.some_ne_zero _)
      (by
        change roasbeefLeanCert384k1.n •
          (WeierstrassCurve.Affine.Point.some _ _ hns : roasbeefLeanCert384k1.curve.toAffine.Point) = 0
        rw [G_roasbeefLeanCert384k1_eq_cast hns]
        exact roasbeefLeanCert384k1_n_nsmul_G)
      (by decide) (by decide) ξ η hξη⟩

end Secp384k1Fortress.Proofs
