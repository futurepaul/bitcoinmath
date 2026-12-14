module

public import BitcoinBIP32RPole.Model
public import Mathlib.Tactic.FieldSimp

/-!
# Kernel-Verified Primality of `secp256k1_n` and Order Relation `secp256k1_n • secp256k1_G = 0`

Builds directly on `BitcoinBIP32RPole.Model` with complete, kernel-only proofs:
* `secp256k1_n_prime : Nat.Prime secp256k1_n` via Pocklington certificates,
* `secp256k1_n_nsmul_G : secp256k1_n • secp256k1_G = 0` via verified zero-inversion Jacobian
  scalar multiplication in Mathlib's `WeierstrassCurve.Affine.Point`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384

namespace BitcoinBIP32RPole

theorem secp256k1_p_bit_bounds : 2 ^ 255 ≤ secp256k1_p ∧ secp256k1_p < 2 ^ 256 := by decide

theorem secp256k1_n_bit_bounds : 2 ^ 255 ≤ secp256k1_n ∧ secp256k1_n < 2 ^ 256 := by decide

private theorem prime_16699 : Nat.Prime 16699 := by
  apply pocklington_prime 16 16699 3 [(2, 1), (3, 1), (11, 2)]
    (by decide) (by decide) (by decide) (by decide)
  · intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> norm_num
  · decide
  · intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> decide


private theorem prime_85831 : Nat.Prime 85831 := by
  apply pocklington_single 18 85831 2 2861 1 (by decide) (by decide) (by norm_num)
    (by decide) (by decide) (by decide) (by decide) (by decide)


private theorem prime_120233 : Nat.Prime 120233 := by
  apply pocklington_prime 18 120233 3 [(2, 3), (7, 1), (19, 1)]
    (by decide) (by decide) (by decide) (by decide)
  · intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> norm_num
  · decide
  · intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> decide


private theorem prime_r1 : Nat.Prime 107361793816595537 := by
  apply pocklington_prime 60 107361793816595537 3 [(2, 4), (16699, 1), (85831, 1)]
    (by decide) (by decide) (by decide) (by decide)
  · intro x hx; simp at hx
    rcases hx with rfl | rfl | rfl
    · norm_num
    · exact prime_16699
    · exact prime_85831
  · decide
  · intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> decide

private theorem prime_r2 : Nat.Prime 174723607534414371449 := by
  apply pocklington_prime 72 174723607534414371449 3
    [(2, 3), (17, 1), (59, 1), (4051, 1), (120233, 1)]
    (by decide) (by decide) (by decide) (by decide)
  · intro x hx; simp at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_120233
  · decide
  · intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide


/-- Bitcoin's `secp256k1` group order `n` is prime. -/
theorem secp256k1_n_prime : Nat.Prime secp256k1_n := by
  apply pocklington_prime 256 secp256k1_n 7
    [(2, 6), (3, 1), (149, 1), (631, 1),
     (107361793816595537, 1), (174723607534414371449, 1)]
    (by decide) (by decide) (by decide) (by decide)
  · intro x hx; simp at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_r1
    · exact prime_r2
  · decide
  · intro x hx; simp at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide


instance instFactSecp256k1NPrime : Fact secp256k1_n.Prime := ⟨secp256k1_n_prime⟩

namespace Secp256k1Jac

abbrev p := secp256k1_p
abbrev n := secp256k1_n
abbrev Gx := secp256k1_Gx
abbrev Gy := secp256k1_Gy
abbrev affCurve := secp256k1_affCurve
abbrev G := secp256k1_G
theorem p_prime : Nat.Prime p := secp256k1_p_prime
theorem G_nonsingular : affCurve.Nonsingular (Gx : ZMod p) (Gy : ZMod p) :=
  secp256k1_G_nonsingular

private theorem affCurve_a₁ : affCurve.a₁ = 0 := rfl
private theorem affCurve_a₂ : affCurve.a₂ = 0 := rfl
private theorem affCurve_a₃ : affCurve.a₃ = 0 := rfl
private theorem affCurve_a₄ : affCurve.a₄ = 0 := rfl

private theorem zmod_ne_zero_of_mod_ne_zero {a : ℕ} (h : a % p ≠ 0) :
    (a : ZMod p) ≠ 0 := by
  intro h0
  exact h (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff a p).mp h0))

/-! ## 5. Verified zero-inversion Jacobian scalar multiplication (`n • G = 0` and `lam • G = φ(G)`) -/

/-- Modular subtraction in `ℕ` modulo `p`. -/
def msub (a b : ℕ) : ℕ := (a % p + p - b % p) % p

private theorem msub_cast (a b : ℕ) :
    ((msub a b : ℕ) : ZMod p) = (a : ZMod p) - (b : ZMod p) := by
  unfold msub
  have hbp : b % p ≤ p := le_of_lt (Nat.mod_lt b p_prime.pos)
  have hle : b % p ≤ a % p + p := le_trans hbp (Nat.le_add_left p (a % p))
  rw [ZMod.natCast_mod, Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_mod, ZMod.natCast_mod,
    ZMod.natCast_self, add_zero]

/-- Pure-`ℕ` Jacobian point doubling for `y² = x³ + 7 (mod p)`. -/
def jacDbl (P : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let (X, Y, Z) := P
  if Z % p = 0 ∨ Y % p = 0 then (1, 1, 0)
  else
    let Y2 := (Y * Y) % p
    let S := (4 * X * Y2) % p
    let M := (3 * X * X) % p
    let X3 := msub (M * M) (2 * S)
    let Y3 := msub (M * msub S X3) (8 * Y2 * Y2)
    let Z3 := (2 * Y * Z) % p
    (X3, Y3, Z3)

/-- Pure-`ℕ` Jacobian point addition for `y² = x³ + 7 (mod p)`. -/
def jacAdd (P1 P2 : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let (X1, Y1, Z1) := P1
  let (X2, Y2, Z2) := P2
  if Z1 % p = 0 then P2
  else if Z2 % p = 0 then P1
  else
    let Z1_2 := (Z1 * Z1) % p
    let Z2_2 := (Z2 * Z2) % p
    let U1 := (X1 * Z2_2) % p
    let U2 := (X2 * Z1_2) % p
    let S1 := ((Y1 * Z2_2) % p * Z2) % p
    let S2 := ((Y2 * Z1_2) % p * Z1) % p
    if U1 = U2 then
      if S1 = S2 then jacDbl P1 else (1, 1, 0)
    else
      let H := msub U2 U1
      let R := msub S2 S1
      let H2 := (H * H) % p
      let H3 := (H2 * H) % p
      let U1H2 := (U1 * H2) % p
      let X3 := msub (msub (R * R) H3) (2 * U1H2)
      let Y3 := msub (R * msub U1H2 X3) (S1 * H3)
      let Z3 := ((H * Z1) % p * Z2) % p
      (X3, Y3, Z3)

/-- Structurally recursive binary double-and-add scalar multiplication in pure-`ℕ` Jacobian
coordinates (exact whenever `k < 2 ^ fuel`). -/
def jacSMulFuel : ℕ → ℕ → (ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ)
  | 0, _, acc, _ => acc
  | fuel + 1, k, acc, cur =>
    if k = 0 then acc
    else
      let acc' := if k % 2 = 1 then jacAdd acc cur else acc
      let cur' := jacDbl cur
      jacSMulFuel fuel (k / 2) acc' cur'

def jacSMul (fuel k : ℕ) (P : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  jacSMulFuel fuel k (1, 1, 0) P

/-- Representation relation between a `ℕ × ℕ × ℕ` Jacobian triple and an `affCurve.Point`. -/
def JacRep (J : ℕ × ℕ × ℕ) (P : affCurve.Point) : Prop :=
  ((J.2.2 : ZMod p) = 0 ∧ P = 0) ∨
  ∃ (x y : ZMod p) (h : affCurve.Nonsingular x y),
    (J.2.2 : ZMod p) ≠ 0 ∧ P = .some x y h ∧
    (J.1 : ZMod p) = x * (J.2.2 : ZMod p) ^ 2 ∧
    (J.2.1 : ZMod p) = y * (J.2.2 : ZMod p) ^ 3

private theorem two_ne_zero_zmod_p : (2 : ZMod p) ≠ 0 :=
  zmod_ne_zero_of_mod_ne_zero (by decide)

private theorem affCurve_negY (x y : ZMod p) : affCurve.negY x y = -y := by
  rw [WeierstrassCurve.Affine.negY, affCurve_a₁, affCurve_a₃]
  ring

private theorem affCurve_addX (x₁ x₂ ℓ : ZMod p) : affCurve.addX x₁ x₂ ℓ = ℓ ^ 2 - x₁ - x₂ := by
  rw [WeierstrassCurve.Affine.addX, affCurve_a₁, affCurve_a₂]
  ring

private theorem affCurve_addY (x₁ x₂ y₁ ℓ : ZMod p) :
    affCurve.addY x₁ x₂ y₁ ℓ = -(ℓ * (ℓ ^ 2 - x₁ - x₂ - x₁) + y₁) := by
  rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, affCurve_negY, affCurve_addX]

private theorem jacRep_dbl {J : ℕ × ℕ × ℕ} {P : affCurve.Point} (h : JacRep J P) :
    JacRep (jacDbl J) (P + P) := by
  rcases J with ⟨X, Y, Z⟩
  rcases h with ⟨hZ0, rfl⟩ | ⟨x, y, hns, hZne, rfl, hX, hY⟩
  · have hZm : Z % p = 0 := Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff Z p).mp hZ0)
    simp only [jacDbl, hZm, true_or, ↓reduceIte, add_zero]
    left; exact ⟨by simp, rfl⟩
  · have hZmn : Z % p ≠ 0 := by
      intro h0
      exact hZne ((ZMod.natCast_eq_zero_iff Z p).mpr (Nat.dvd_of_mod_eq_zero h0))
    by_cases hYm : Y % p = 0
    · have hY0 : (Y : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff Y p).mpr (Nat.dvd_of_mod_eq_zero hYm)
      have hy0 : y = 0 := by
        rw [hY0] at hY
        rcases mul_eq_zero.mp hY.symm with hy | hz
        · exact hy
        · exact absurd hz (pow_ne_zero 3 hZne)
      simp only [jacDbl, hYm, or_true, ↓reduceIte]
      left
      refine ⟨by simp, ?_⟩
      apply WeierstrassCurve.Affine.Point.add_of_Y_eq rfl
      rw [affCurve_negY, hy0, neg_zero]
    · have hYne : (Y : ZMod p) ≠ 0 := zmod_ne_zero_of_mod_ne_zero hYm
      have hyne : y ≠ 0 := by
        intro hy0; rw [hy0, zero_mul] at hY; exact hYne hY
      have hyneg : y ≠ affCurve.negY x y := by
        rw [affCurve_negY]
        intro heq
        have h2y : (2 : ZMod p) * y = 0 := by linear_combination heq
        rcases mul_eq_zero.mp h2y with h2 | hy
        · exact two_ne_zero_zmod_p h2
        · exact hyne hy
      have hadd := WeierstrassCurve.Affine.Point.add_of_Y_ne hyneg (h₁ := hns) (h₂ := hns)
      rw [hadd]
      have hsl : affCurve.slope x x y y = 3 * x ^ 2 / (2 * y) := by
        rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hyneg, affCurve_negY,
          affCurve_a₁, affCurve_a₂, affCurve_a₄]
        congr 1 <;> ring
      simp only [jacDbl, hZmn, hYm, or_self, ↓reduceIte]
      right
      refine ⟨_, _, _, ?_, rfl, ?_, ?_⟩
      · simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat]
        exact mul_ne_zero (mul_ne_zero two_ne_zero_zmod_p hYne) hZne
      · rw [affCurve_addX, hsl]
        simp only [msub_cast, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat, hX, hY]
        field_simp [two_ne_zero_zmod_p, hyne, hZne]
        ring
      · rw [affCurve_addY, hsl]
        simp only [msub_cast, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat, hX, hY]
        field_simp [two_ne_zero_zmod_p, hyne, hZne]
        ring

private theorem jacRep_add {J1 J2 : ℕ × ℕ × ℕ} {P1 P2 : affCurve.Point}
    (h1 : JacRep J1 P1) (h2 : JacRep J2 P2) :
    JacRep (jacAdd J1 J2) (P1 + P2) := by
  rcases J1 with ⟨X1, Y1, Z1⟩
  rcases J2 with ⟨X2, Y2, Z2⟩
  rcases h1 with ⟨hZ1_0, rfl⟩ | ⟨x1, y1, hns1, hZ1ne, rfl, hX1, hY1⟩
  · have hZ1m : Z1 % p = 0 := Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff Z1 p).mp hZ1_0)
    simp only [jacAdd, hZ1m, ↓reduceIte, zero_add]
    exact h2
  · have hZ1mn : Z1 % p ≠ 0 := by
      intro h0
      exact hZ1ne ((ZMod.natCast_eq_zero_iff Z1 p).mpr (Nat.dvd_of_mod_eq_zero h0))
    rcases h2 with ⟨hZ2_0, rfl⟩ | ⟨x2, y2, hns2, hZ2ne, rfl, hX2, hY2⟩
    · have hZ2m : Z2 % p = 0 := Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff Z2 p).mp hZ2_0)
      simp only [jacAdd, hZ1mn, hZ2m, ↓reduceIte, add_zero]
      right; exact ⟨x1, y1, hns1, hZ1ne, rfl, hX1, hY1⟩
    · have hZ2mn : Z2 % p ≠ 0 := by
        intro h0
        exact hZ2ne ((ZMod.natCast_eq_zero_iff Z2 p).mpr (Nat.dvd_of_mod_eq_zero h0))
      simp only [jacAdd, hZ1mn, hZ2mn, ↓reduceIte]
      set Z1_2 := (Z1 * Z1) % p
      set Z2_2 := (Z2 * Z2) % p
      set U1 := (X1 * Z2_2) % p
      set U2 := (X2 * Z1_2) % p
      set S1 := ((Y1 * Z2_2) % p * Z2) % p
      set S2 := ((Y2 * Z1_2) % p * Z1) % p
      have hU1c : (U1 : ZMod p) = x1 * (Z1 : ZMod p) ^ 2 * (Z2 : ZMod p) ^ 2 := by
        simp only [U1, Z2_2, ZMod.natCast_mod, Nat.cast_mul, hX1]; ring
      have hU2c : (U2 : ZMod p) = x2 * (Z1 : ZMod p) ^ 2 * (Z2 : ZMod p) ^ 2 := by
        simp only [U2, Z1_2, ZMod.natCast_mod, Nat.cast_mul, hX2]; ring
      have hS1c : (S1 : ZMod p) = y1 * (Z1 : ZMod p) ^ 3 * (Z2 : ZMod p) ^ 3 := by
        simp only [S1, Z2_2, ZMod.natCast_mod, Nat.cast_mul, hY1]; ring
      have hS2c : (S2 : ZMod p) = y2 * (Z1 : ZMod p) ^ 3 * (Z2 : ZMod p) ^ 3 := by
        simp only [S2, Z1_2, ZMod.natCast_mod, Nat.cast_mul, hY2]; ring
      have hZ12_sq_ne : (Z1 : ZMod p) ^ 2 * (Z2 : ZMod p) ^ 2 ≠ 0 :=
        mul_ne_zero (pow_ne_zero 2 hZ1ne) (pow_ne_zero 2 hZ2ne)
      have hZ12_cu_ne : (Z1 : ZMod p) ^ 3 * (Z2 : ZMod p) ^ 3 ≠ 0 :=
        mul_ne_zero (pow_ne_zero 3 hZ1ne) (pow_ne_zero 3 hZ2ne)
      by_cases hU : U1 = U2
      · simp only [hU, ↓reduceIte]
        have hx_eq : x1 = x2 := by
          have hUc : (U1 : ZMod p) = (U2 : ZMod p) := congrArg Nat.cast hU
          rw [hU1c, hU2c] at hUc
          exact mul_right_cancel₀ hZ12_sq_ne (by linear_combination hUc)
        by_cases hS : S1 = S2
        · simp only [hS, ↓reduceIte]
          have hy_eq : y1 = y2 := by
            have hSc : (S1 : ZMod p) = (S2 : ZMod p) := congrArg Nat.cast hS
            rw [hS1c, hS2c] at hSc
            exact mul_right_cancel₀ hZ12_cu_ne (by linear_combination hSc)
          have hpt : WeierstrassCurve.Affine.Point.some x2 y2 hns2 =
              WeierstrassCurve.Affine.Point.some x1 y1 hns1 := by
            subst hx_eq; subst hy_eq; rfl
          rw [hpt]
          exact jacRep_dbl (Or.inr ⟨x1, y1, hns1, hZ1ne, rfl, hX1, hY1⟩)
        · simp only [hS, ↓reduceIte]
          have hy_ne : y1 ≠ y2 := by
            intro hy_eq
            have hSc : (S1 : ZMod p) = (S2 : ZMod p) := by rw [hS1c, hS2c, hy_eq]
            have hval := congrArg ZMod.val hSc
            rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ p_prime.pos),
                ZMod.val_natCast_of_lt (Nat.mod_lt _ p_prime.pos)] at hval
            exact hS hval
          have hy_neg : y1 = affCurve.negY x2 y2 := by
            rcases WeierstrassCurve.Affine.Y_eq_of_X_eq hns1.1 hns2.1 hx_eq with heq | hneg
            · exact absurd heq hy_ne
            · exact hneg
          left
          exact ⟨by simp, WeierstrassCurve.Affine.Point.add_of_Y_eq hx_eq hy_neg⟩
      · simp only [hU, ↓reduceIte]
        have hx_ne : x1 ≠ x2 := by
          intro hx_eq
          have hUc : (U1 : ZMod p) = (U2 : ZMod p) := by rw [hU1c, hU2c, hx_eq]
          have hval := congrArg ZMod.val hUc
          rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ p_prime.pos),
              ZMod.val_natCast_of_lt (Nat.mod_lt _ p_prime.pos)] at hval
          exact hU hval
        have hadd := WeierstrassCurve.Affine.Point.add_some (fun hxy => hx_ne hxy.1)
          (h₁ := hns1) (h₂ := hns2)
        rw [hadd]
        have hxsub_ne : x1 - x2 ≠ 0 := sub_ne_zero.mpr hx_ne
        have hH_cast : ((msub U2 U1 : ℕ) : ZMod p) =
            (x2 - x1) * (Z1 : ZMod p) ^ 2 * (Z2 : ZMod p) ^ 2 := by
          rw [msub_cast, hU2c, hU1c]; ring
        have hR_cast : ((msub S2 S1 : ℕ) : ZMod p) =
            (y2 - y1) * (Z1 : ZMod p) ^ 3 * (Z2 : ZMod p) ^ 3 := by
          rw [msub_cast, hS2c, hS1c]; ring
        have hsl : affCurve.slope x1 x2 y1 y2 = (y1 - y2) / (x1 - x2) :=
          WeierstrassCurve.Affine.slope_of_X_ne hx_ne
        right
        refine ⟨_, _, _, ?_, rfl, ?_, ?_⟩
        · simp only [ZMod.natCast_mod, Nat.cast_mul, hH_cast]
          have hx21_ne : x2 - x1 ≠ 0 := sub_ne_zero.mpr hx_ne.symm
          exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hx21_ne (pow_ne_zero 2 hZ1ne))
            (pow_ne_zero 2 hZ2ne)) hZ1ne) hZ2ne
        · rw [affCurve_addX, hsl]
          simp only [msub_cast, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat, hH_cast, hR_cast,
            hU1c]
          field_simp [hxsub_ne, hZ1ne, hZ2ne]
          ring
        · rw [affCurve_addY, hsl]
          simp only [msub_cast, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat, hH_cast, hR_cast,
            hU1c, hS1c]
          field_simp [hxsub_ne, hZ1ne, hZ2ne]
          ring

private theorem jacRep_smulFuel (fuel k : ℕ) (hk : k < 2 ^ fuel)
    (Jacc Jcur : ℕ × ℕ × ℕ) (A C : affCurve.Point)
    (hA : JacRep Jacc A) (hC : JacRep Jcur C) :
    JacRep (jacSMulFuel fuel k Jacc Jcur) (A + k • C) := by
  induction fuel generalizing k Jacc Jcur A C with
  | zero =>
    have hk0 : k = 0 := by simpa using hk
    subst hk0; simpa [jacSMulFuel] using hA
  | succ fuel ih =>
    unfold jacSMulFuel
    by_cases hk0 : k = 0
    · subst hk0; simpa using hA
    · simp only [hk0, ↓reduceIte]
      have hlt : k / 2 < 2 ^ fuel := by rw [pow_succ] at hk; omega
      have hC2 : JacRep (jacDbl Jcur) (C + C) := jacRep_dbl hC
      by_cases hodd : k % 2 = 1
      · simp only [hodd, ↓reduceIte]
        have hA' : JacRep (jacAdd Jacc Jcur) (A + C) := jacRep_add hA hC
        have hrec := ih (k / 2) hlt (jacAdd Jacc Jcur) (jacDbl Jcur) (A + C) (C + C) hA' hC2
        have heq : (A + C) + (k / 2) • (C + C) = A + k • C := by
          rw [← two_nsmul, smul_smul, add_assoc, ← succ_nsmul']
          congr 2
          omega
        rwa [heq] at hrec
      · simp only [hodd, ↓reduceIte]
        have hrec := ih (k / 2) hlt Jacc (jacDbl Jcur) A (C + C) hA hC2
        have heq : A + (k / 2) • (C + C) = A + k • C := by
          rw [← two_nsmul, smul_smul]
          congr 2
          omega
        rwa [heq] at hrec

theorem jacRep_smul_G (fuel k : ℕ) (hk : k < 2 ^ fuel) :
    JacRep (jacSMul fuel k (Gx, Gy, 1)) (k • G) := by
  have h0 : JacRep (1, 1, 0) (0 : affCurve.Point) := Or.inl ⟨by simp, rfl⟩
  have hG : JacRep (Gx, Gy, 1) G := Or.inr ⟨(Gx : ZMod p), (Gy : ZMod p), G_nonsingular,
    by simp, rfl, by simp, by simp⟩
  simpa [jacSMul] using jacRep_smulFuel fuel k hk (1, 1, 0) (Gx, Gy, 1) 0 G h0 hG

/-- Exact order relation on Bitcoin's `secp256k1`: `n • G = 0`. -/
theorem n_nsmul_G : n • G = 0 := by
  have hrep := jacRep_smul_G 256 n (by decide)
  have hZ : (jacSMul 256 n (Gx, Gy, 1)).2.2 % p = 0 := by decide
  have hZ0 : ((jacSMul 256 n (Gx, Gy, 1)).2.2 : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ p).mpr (Nat.dvd_of_mod_eq_zero hZ)
  rcases hrep with ⟨_, h0⟩ | ⟨_, _, _, hne, _⟩
  · exact h0
  · exact absurd hZ0 hne


end Secp256k1Jac

/-- Exact order relation on Bitcoin's `secp256k1`: `secp256k1_n • secp256k1_G = 0`. -/
theorem secp256k1_n_nsmul_G : secp256k1_n • secp256k1_G = 0 :=
  Secp256k1Jac.n_nsmul_G

end BitcoinBIP32RPole
