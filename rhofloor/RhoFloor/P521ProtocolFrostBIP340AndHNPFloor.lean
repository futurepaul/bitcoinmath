module

public import RhoFloor.BitcoinPQShrincsVsP521Floor
public import RhoFloor.P521UnconditionalECPP
public import RhoFloor.P521UnconditionalWeil
public import RhoFloor.P521SchnorrAGMForkingSecurity
public import RhoFloor.SecpHNPLattice
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Literal `NIST P-521` BIP-340 x-Only `lift_x`, Taproot Key-Path, FROST `t`-of-`n`, & Boneh–Venkatesan HNP Lattice Suite

This self-contained, 0-`sorry`, 0-`native_decide` Lean 4 module (all headline theorems strictly
within `[propext, Classical.choice, Quot.sound]`, zero custom axioms, **100% unconditional**)
lifts Bitcoin's protocol and lattice-cryptanalysis stack from `secp256k1` (`ProtocolBIP340`,
`TaprootTweakAndFrost`, `SecpHNPLattice`) to **literal `NIST P-521`** (`p521_p = 2^521 - 1`,
`p521_n` prime, cofactor `1`):

1. **BIP-340 x-Only `lift_x`, Euler Square Root (`p521_p ≡ 3 mod 4`), & BIP-341 Taproot Key-Path:**
   * `p521_y_ne_zero`: zero 2-torsion on `NIST P-521` (`y ≠ 0` on every affine point).
   * `p521_euler_sqrt_sq`: because `p521_p = 2^521 - 1 ≡ 3 (mod 4)`, `(y^2) ^ ((p521_p + 1) / 4)`
     (literally `c ^ 2^519`) computes a square root of every quadratic residue `c = y^2` in `ZMod p521_p`.
   * `p521_liftX_unique`: unique canonical even-`y` point recovery for every valid `x`-coordinate.
   * `p521_bip340_completeness` and `p521_bip341_keypath_completeness`.
2. **FROST `t`-of-`n` Threshold Schnorr on Literal `NIST P-521`:**
   * `p521_shamir_reconstruct`: exact Lagrange-at-zero Shamir secret reconstruction over `ZMod p521_n`.
   * `p521_feldman_vss_complete`: Feldman VSS polynomial evaluation in the exponent on `p521_affCurve.Point`.
   * `p521_frost_partial_sig_verify`, `p521_frost_completeness`, & `p521_frost_agm_extract`:
     end-to-end threshold signing correctness and algebraic extraction under `t - 1` corruptions.
3. **Boneh–Venkatesan HNP Lattice Theory & Nonce-Uniformity on Literal `NIST P-521`:**
   * `p521_ecdsa_system_to_hnp` & `p521_equal_nonce_uniqueness`.
   * Direct wiring into `SecpHNPLattice` / `LatticeHardnessFloor`:
     `p521_hnp_lll_babai_exact` & `p521_hnp_lll_polynomial_swaps`.
   * Concrete `p521_n` HNP collision bounds (`p521_hnp_symWindow_ratio_lt`) and explicit
     non-vacuous LLL-CVP separation witness `p521_hnp_nonvacuous_lll_separation`
     (`B = 2^260, d = 3, R = 2^267` → ratio `< 2^(-234)`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

namespace RhoFloor.P521ProtocolFrostBIP340AndHNPFloor

open scoped BigOperators Polynomial
open Module
open RhoFloor.BitcoinPQShrincsVsP521Floor
open RhoFloor.P521UnconditionalECPP
open RhoFloor.P521UnconditionalWeil
open RhoFloor.P521SchnorrAGMForkingSecurity
open RhoFloor.SecpHNPLattice
open RhoFloor.LatticeHardnessFloor

/-! ## Local `ZMod p521_n` Scalar-Multiplication Helpers -/

private theorem nsmul_mod_p521 (k : ℕ) (P : p521_affCurve.Point) :
    (k % p521_n) • P = k • P := by
  have hdiv := Nat.div_add_mod k p521_n
  conv_rhs =>
    rw [← hdiv, add_nsmul, mul_comm, mul_nsmul, p521_point_order_dvd_n, zero_add]

private theorem p521_zmodSMul_zero (P : p521_affCurve.Point) :
    zmodSMul p521_n 0 P = 0 := by
  simp [zmodSMul]

private theorem p521_zmodSMul_one (P : p521_affCurve.Point) :
    zmodSMul p521_n 1 P = P := by
  unfold zmodSMul
  have h1 : (1 : ZMod p521_n).val = 1 := ZMod.val_one p521_n
  rw [h1, one_nsmul]

private theorem p521_zmodSMul_add (x y : ZMod p521_n) (P : p521_affCurve.Point) :
    zmodSMul p521_n (x + y) P = zmodSMul p521_n x P + zmodSMul p521_n y P := by
  unfold zmodSMul
  rw [ZMod.val_add, nsmul_mod_p521, add_nsmul]

private theorem p521_zmodSMul_mul (x y : ZMod p521_n) (P : p521_affCurve.Point) :
    zmodSMul p521_n (x * y) P = zmodSMul p521_n x (zmodSMul p521_n y P) := by
  unfold zmodSMul
  rw [ZMod.val_mul, nsmul_mod_p521, mul_comm, mul_nsmul]

private theorem p521_zmodSMul_neg (x : ZMod p521_n) (P : p521_affCurve.Point) :
    zmodSMul p521_n (-x) P = -zmodSMul p521_n x P := by
  apply eq_neg_of_add_eq_zero_left
  rw [← p521_zmodSMul_add, neg_add_cancel, p521_zmodSMul_zero]

private theorem p521_zmodSMul_G_injective :
    Function.Injective (fun x : ZMod p521_n => zmodSMul p521_n x p521_G) := by
  intro x y hxy
  dsimp only at hxy
  have hsub : zmodSMul p521_n (x - y) p521_G = 0 := by
    rw [sub_eq_add_neg, p521_zmodSMul_add, p521_zmodSMul_neg, hxy, add_neg_cancel]
  have hdvd : p521_n ∣ (x - y).val := by
    have h1 := addOrderOf_dvd_of_nsmul_eq_zero hsub
    rwa [p521_addOrderOf_G] at h1
  have hv0 : (x - y).val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt (x - y))
  exact sub_eq_zero.mp ((ZMod.val_eq_zero (x - y)).mp hv0)

/-! ## Section 1: BIP-340 x-Only `lift_x`, Euler Square Root (`p521_p ≡ 3 mod 4`), & Taproot Key-Path -/

/-- Because `p521_n` is an odd prime (`Fintype.card p521_affCurve.Point = p521_n`), every affine
point on `NIST P-521` has `y ≠ 0` (zero 2-torsion). -/
theorem p521_y_ne_zero {x y : ZMod p521_p} {h : p521_affCurve.Nonsingular x y} :
    y ≠ 0 := by
  intro hy0
  set P : p521_affCurve.Point := WeierstrassCurve.Affine.Point.some x y h
  have hP_ne : P ≠ 0 := by simp [P]
  have hnegY : p521_affCurve.negY x y = y := by
    simp [WeierstrassCurve.Affine.negY, p521_affCurve, p521_curve, hy0]
  have hneg : -P = P := by
    show WeierstrassCurve.Affine.Point.some x (p521_affCurve.negY x y) _ =
      WeierstrassCurve.Affine.Point.some x y h
    simp only [hnegY]
  have h2P : 2 • P = 0 := by
    rw [two_nsmul]
    calc P + P = P + (-P) := by rw [hneg]
      _ = 0 := add_neg_cancel P
  have hord_dvd_2 : addOrderOf P ∣ 2 := addOrderOf_dvd_of_nsmul_eq_zero h2P
  have hord_eq_n : addOrderOf P = p521_n := by
    have hcard := p521_fintype_card_eq_n
    have hdvd : addOrderOf P ∣ p521_n := by
      rw [← hcard]; exact addOrderOf_dvd_card
    rcases p521_n_prime.eq_one_or_self_of_dvd (addOrderOf P) hdvd with h1 | hself
    · exact absurd (by simpa [h1] using addOrderOf_nsmul_eq_zero P) hP_ne
    · exact hself
  rw [hord_eq_n] at hord_dvd_2
  have hle : p521_n ≤ 2 := Nat.le_of_dvd (by decide) hord_dvd_2
  have hgt : 2 < p521_n := by unfold p521_n; norm_num
  omega

/-- Because `p521_p = 2^521 - 1 ≡ 3 (mod 4)`, `(p521_p + 1) / 4 = 2^519` and Euler's exponentiation
`c ^ ((p521_p + 1) / 4)` computes an exact square root of every square `c = y^2` in `ZMod p521_p`. -/
theorem p521_euler_sqrt_sq (y : ZMod p521_p) :
    ((y ^ 2) ^ ((p521_p + 1) / 4)) ^ 2 = y ^ 2 := by
  by_cases hy : y = 0
  · subst hy
    have hpos : (p521_p + 1) / 4 ≠ 0 := by unfold p521_p; norm_num
    simp [zero_pow hpos]
  · have hexp : 2 * ((p521_p + 1) / 4 * 2) = (p521_p - 1) + 2 := by unfold p521_p; norm_num
    rw [← pow_mul, ← pow_mul, hexp, pow_add, ZMod.pow_card_sub_one_eq_one hy, one_mul]

/-- Parity predicate for BIP-340 even-`y` normalization on `NIST P-521`. -/
def p521HasEvenY : p521_affCurve.Point → Bool
  | WeierstrassCurve.Affine.Point.zero => false
  | WeierstrassCurve.Affine.Point.some _ y _ => decide (y.val % 2 = 0)

/-- Affine `x`-coordinate extractor on `NIST P-521`. -/
def p521PointX : p521_affCurve.Point → Option (ZMod p521_p)
  | WeierstrassCurve.Affine.Point.zero => none
  | WeierstrassCurve.Affine.Point.some x _ _ => some x

/-- Canonical even-`y` representative (`P` if `y` even, `-P` if `y` odd). -/
def p521EvenYRep (P : p521_affCurve.Point) : p521_affCurve.Point :=
  if p521HasEvenY P then P else -P

/-- Sign factor (`1` if `y` even, `-1` if `y` odd) linking `P` to `p521EvenYRep P`. -/
def p521EvenYSign (P : p521_affCurve.Point) : ZMod p521_n :=
  if p521HasEvenY P then 1 else -1

theorem p521_pointX_neg (P : p521_affCurve.Point) : p521PointX (-P) = p521PointX P := by
  cases P with
  | zero => rfl
  | some x y h => rfl

theorem p521_pointX_evenYRep (P : p521_affCurve.Point) :
    p521PointX (p521EvenYRep P) = p521PointX P := by
  unfold p521EvenYRep
  split_ifs
  · rfl
  · exact p521_pointX_neg P

theorem p521_hasEvenY_neg_of_ne_zero {P : p521_affCurve.Point} (hP : P ≠ 0) :
    p521HasEvenY (-P) = !(p521HasEvenY P) := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y h =>
    have hy : y ≠ 0 := p521_y_ne_zero (h := h)
    have hnegY : p521_affCurve.negY x y = -y := by
      simp [WeierstrassCurve.Affine.negY, p521_affCurve, p521_curve]
    have hval_ne : y.val ≠ 0 := fun hv => hy ((ZMod.val_eq_zero y).mp hv)
    have hval_lt : y.val < p521_p := ZMod.val_lt y
    have hneg_val : (-y).val = p521_p - y.val := by
      rw [ZMod.neg_val]
      simp [hy]
    have hp_odd : p521_p % 2 = 1 := by unfold p521_p; norm_num
    change decide ((p521_affCurve.negY x y).val % 2 = 0) = !decide (y.val % 2 = 0)
    rw [hnegY, hneg_val]
    by_cases he : y.val % 2 = 0
    · have hodd : (p521_p - y.val) % 2 ≠ 0 := by omega
      simp [he, hodd]
    · have heven : (p521_p - y.val) % 2 = 0 := by omega
      simp [he, heven]

theorem p521_evenYRep_hasEvenY {P : p521_affCurve.Point} (hP : P ≠ 0) :
    p521HasEvenY (p521EvenYRep P) = true := by
  unfold p521EvenYRep
  by_cases hE : p521HasEvenY P = true
  · simp [hE]
  · have hF : p521HasEvenY P = false := Bool.eq_false_iff.mpr hE
    simp [hF, p521_hasEvenY_neg_of_ne_zero hP]

theorem p521_evenYRep_eq_sign_smul (P : p521_affCurve.Point) :
    p521EvenYRep P = zmodSMul p521_n (p521EvenYSign P) P := by
  unfold p521EvenYRep p521EvenYSign
  split_ifs
  · exact (p521_zmodSMul_one P).symm
  · rw [p521_zmodSMul_neg, p521_zmodSMul_one]

/-- **BIP-340 `lift_x` Uniqueness on Literal `NIST P-521`:**
Two even-`y` points on `NIST P-521` with the same `x`-coordinate are strictly equal. -/
theorem p521_liftX_unique {P₁ P₂ : p521_affCurve.Point} {r : ZMod p521_p}
    (hX₁ : p521PointX P₁ = some r) (hX₂ : p521PointX P₂ = some r)
    (hE₁ : p521HasEvenY P₁ = true) (hE₂ : p521HasEvenY P₂ = true) :
    P₁ = P₂ := by
  cases P₁ with
  | zero => simp [p521PointX] at hX₁
  | some x₁ y₁ h₁ =>
    cases P₂ with
    | zero => simp [p521PointX] at hX₂
    | some x₂ y₂ h₂ =>
      simp only [p521PointX, Option.some.injEq] at hX₁ hX₂
      rcases hX₁ with rfl
      rcases hX₂ with rfl
      have heq1 : y₁ ^ 2 = x₂ ^ 3 - 3 * x₂ + (p521_b : ZMod p521_p) := by
        have h := h₁.1
        simp only [WeierstrassCurve.Affine.equation_iff, p521_affCurve, p521_curve] at h
        linear_combination h
      have heq2 : y₂ ^ 2 = x₂ ^ 3 - 3 * x₂ + (p521_b : ZMod p521_p) := by
        have h := h₂.1
        simp only [WeierstrassCurve.Affine.equation_iff, p521_affCurve, p521_curve] at h
        linear_combination h
      have hsq : y₁ ^ 2 = y₂ ^ 2 := heq1.trans heq2.symm
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | hneg
      · rfl
      · exfalso
        have hP₂_ne : (WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ : p521_affCurve.Point) ≠ 0 := by
          simp
        have hnegY : p521_affCurve.negY x₂ y₂ = y₁ := by
          simp [WeierstrassCurve.Affine.negY, p521_affCurve, p521_curve, hneg]
        have h1eq : WeierstrassCurve.Affine.Point.some x₂ y₁ h₁ =
            -(WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) := by
          show WeierstrassCurve.Affine.Point.some x₂ y₁ h₁ =
            WeierstrassCurve.Affine.Point.some x₂ (p521_affCurve.negY x₂ y₂) _
          simp only [hnegY]
        rw [h1eq, p521_hasEvenY_neg_of_ne_zero hP₂_ne, hE₂] at hE₁
        exact Bool.noConfusion hE₁

/-- BIP-340 x-only Schnorr verification predicate on literal `NIST P-521`. -/
def P521Bip340Verify (P : p521_affCurve.Point) (r : ZMod p521_p) (s e : ZMod p521_n) : Prop :=
  let R := zmodSMul p521_n s p521_G - zmodSMul p521_n e (p521EvenYRep P)
  p521HasEvenY R = true ∧ p521PointX R = some r

/-- **BIP-340 Completeness on Literal `NIST P-521`:**
Honest x-only Schnorr signing with even-`y` normalized secret key and nonce always verifies. -/
theorem p521_bip340_completeness (x k e : ZMod p521_n) (_hx : x ≠ 0) (hk : k ≠ 0) :
    let P := zmodSMul p521_n x p521_G
    let R := zmodSMul p521_n k p521_G
    let d := p521EvenYSign P * x
    let k' := p521EvenYSign R * k
    let s := k' + e * d
    ∀ r : ZMod p521_p, p521PointX R = some r → P521Bip340Verify P r s e := by
  intro P R d k' s r hX
  have hR_ne : R ≠ 0 := by
    intro h0
    have hdvd : p521_n ∣ k.val := by
      have h1 := addOrderOf_dvd_of_nsmul_eq_zero h0
      rwa [p521_addOrderOf_G] at h1
    have hv0 : k.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt k)
    exact hk ((ZMod.val_eq_zero k).mp hv0)
  have hP_rep : p521EvenYRep P = zmodSMul p521_n d p521_G := by
    rw [p521_evenYRep_eq_sign_smul P]
    simp only [P, d]
    rw [p521_zmodSMul_mul]
  have hR_rep : p521EvenYRep R = zmodSMul p521_n k' p521_G := by
    rw [p521_evenYRep_eq_sign_smul R]
    simp only [R, k']
    rw [p521_zmodSMul_mul]
  have hcalc : zmodSMul p521_n s p521_G - zmodSMul p521_n e (p521EvenYRep P) = p521EvenYRep R := by
    rw [hP_rep, hR_rep, ← p521_zmodSMul_mul]
    simp only [s]
    rw [p521_zmodSMul_add, add_sub_cancel_right]
  unfold P521Bip340Verify
  dsimp only
  rw [hcalc]
  exact ⟨p521_evenYRep_hasEvenY hR_ne, by rw [p521_pointX_evenYRep, hX]⟩

/-- **BIP-341 Taproot Key-Path Completeness on Literal `NIST P-521`:**
Tweaking internal key `P = x • G` to `Q = evenYRep(P) + t • G` yields a valid BIP-340 signature
with tweaked secret `d_Q = evenYSign(Q) * (evenYSign(P) * x + t)`. -/
theorem p521_bip341_keypath_completeness (x t k e : ZMod p521_n)
    (htw : p521EvenYSign (zmodSMul p521_n x p521_G) * x + t ≠ 0) (hk : k ≠ 0) :
    let P := zmodSMul p521_n x p521_G
    let Q := p521EvenYRep P + zmodSMul p521_n t p521_G
    let x_tw := p521EvenYSign P * x + t
    let R := zmodSMul p521_n k p521_G
    let s := p521EvenYSign R * k + e * (p521EvenYSign Q * x_tw)
    ∀ r : ZMod p521_p, p521PointX R = some r → P521Bip340Verify Q r s e := by
  intro P Q x_tw R s r hX
  have hQ_eq : Q = zmodSMul p521_n x_tw p521_G := by
    simp only [Q, x_tw]
    rw [p521_evenYRep_eq_sign_smul P]
    simp only [P]
    rw [← p521_zmodSMul_mul, ← p521_zmodSMul_add]
  have hcomp := p521_bip340_completeness x_tw k e htw hk r hX
  simpa only [← hQ_eq] using hcomp

/-! ## Section 2: FROST `t`-of-`n` Threshold Schnorr on Literal `NIST P-521` -/

/-- Lagrange interpolation coefficient `λ_i(0)` over `ZMod p521_n` for participant set `S`. -/
def p521LagrangeAtZero (S : Finset (ZMod p521_n)) (xᵢ : ZMod p521_n) : ZMod p521_n :=
  ∏ xⱼ ∈ S.erase xᵢ, (-xⱼ) * (xᵢ - xⱼ)⁻¹

theorem p521_lagrangeAtZero_eq_eval (S : Finset (ZMod p521_n)) (xᵢ : ZMod p521_n) :
    (Lagrange.basis S id xᵢ).eval 0 = p521LagrangeAtZero S xᵢ := by
  unfold p521LagrangeAtZero Lagrange.basis
  rw [Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun xⱼ _ => ?_
  simp only [Lagrange.basisDivisor, id_eq, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_X, zero_sub, mul_comm]

/-- **Shamir Secret Reconstruction over `ZMod p521_n`:**
Any `t` distinct shares of a degree `< t` polynomial `f ∈ (ZMod p521_n)[X]` reconstruct `f(0)`. -/
theorem p521_shamir_reconstruct {t : ℕ} (f : (ZMod p521_n)[X]) (hf : f.natDegree < t)
    (S : Finset (ZMod p521_n)) (hS : S.card = t) :
    ∑ xᵢ ∈ S, p521LagrangeAtZero S xᵢ * f.eval xᵢ = f.eval 0 := by
  have hdeg : f.degree < (S.card : WithBot ℕ) := by
    refine lt_of_le_of_lt Polynomial.degree_le_natDegree ?_
    rw [hS]
    exact WithBot.coe_lt_coe.mpr hf
  have hinterp : f = Lagrange.interpolate S id (fun x => f.eval x) :=
    Lagrange.eq_interpolate Function.injective_id.injOn hdeg
  have heval := congrArg (Polynomial.eval 0) hinterp
  rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum] at heval
  rw [heval]
  refine Finset.sum_congr rfl fun xᵢ _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, p521_lagrangeAtZero_eq_eval, mul_comm]

/-- Indexed Shamir secret reconstruction over `Fin m`. -/
theorem p521_shamir_reconstruct_indexed {m t : ℕ} (S : Finset (Fin m)) (hS : S.card = t)
    (ids : Fin m → ZMod p521_n) (hinj : Set.InjOn ids (S : Set (Fin m)))
    (f : (ZMod p521_n)[X]) (hf : f.natDegree < t) :
    ∑ i ∈ S, p521LagrangeAtZero (S.image ids) (ids i) * f.eval (ids i) = f.eval 0 := by
  have hcard : (S.image ids).card = t := by rw [Finset.card_image_of_injOn hinj, hS]
  rw [← p521_shamir_reconstruct f hf (S.image ids) hcard, Finset.sum_image hinj]

/-- Feldman VSS commitment evaluation `∑_{k < t} z^k • C_k` on literal `NIST P-521`. -/
def p521VssEvalCommit {t : ℕ} (Cs : Fin t → p521_affCurve.Point) (z : ZMod p521_n) :
    p521_affCurve.Point :=
  ∑ k : Fin t, zmodSMul p521_n (z ^ k.val) (Cs k)

private theorem p521_zmodSMul_finset_sum {ι : Type*} (s : Finset ι) (g : ι → ZMod p521_n)
    (P : p521_affCurve.Point) :
    ∑ i ∈ s, zmodSMul p521_n (g i) P = zmodSMul p521_n (∑ i ∈ s, g i) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [p521_zmodSMul_zero]
  | @insert a u ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, p521_zmodSMul_add]

/-- **Feldman VSS Completeness on Literal `NIST P-521`:**
Commitment evaluation at `z` equals `f(z) • G`. -/
theorem p521_feldman_vss_complete {t : ℕ} (f : (ZMod p521_n)[X]) (hf : f.natDegree < t)
    (z : ZMod p521_n) :
    p521VssEvalCommit (fun k : Fin t => zmodSMul p521_n (f.coeff k.val) p521_G) z =
      zmodSMul p521_n (f.eval z) p521_G := by
  unfold p521VssEvalCommit
  have hterm : ∀ k : Fin t,
      zmodSMul p521_n (z ^ k.val) (zmodSMul p521_n (f.coeff k.val) p521_G) =
      zmodSMul p521_n (f.coeff k.val * z ^ k.val) p521_G := by
    intro k
    rw [← p521_zmodSMul_mul, mul_comm]
  simp_rw [hterm]
  rw [p521_zmodSMul_finset_sum]
  congr 1
  rw [Polynomial.eval_eq_sum_range' (n := t) hf]
  exact Fin.sum_univ_eq_sum_range (fun i => f.coeff i * z ^ i) t

/-- FROST nonce commitment `D_i + ρ_i • E_i` on `NIST P-521`. -/
def p521FrostNonceCommit (d e ρ : ZMod p521_n) : p521_affCurve.Point :=
  zmodSMul p521_n d p521_G + zmodSMul p521_n ρ (zmodSMul p521_n e p521_G)

/-- FROST group nonce commitment `∑_{i ∈ S} (D_i + ρ_i • E_i)` on `NIST P-521`. -/
def p521FrostGroupCommit {m : ℕ} (S : Finset (Fin m)) (d e ρ : Fin m → ZMod p521_n) :
    p521_affCurve.Point :=
  ∑ i ∈ S, p521FrostNonceCommit (d i) (e i) (ρ i)

/-- FROST partial signature `z_i = d_i + e_i * ρ_i + λ_i(0) * s_i * c`. -/
def p521FrostPartialSig {m : ℕ} (S : Finset (Fin m)) (ids : Fin m → ZMod p521_n)
    (d e ρ share : Fin m → ZMod p521_n) (c : ZMod p521_n) (i : Fin m) : ZMod p521_n :=
  d i + e i * ρ i + p521LagrangeAtZero (S.image ids) (ids i) * share i * c

/-- FROST aggregate signature `z = ∑_{i ∈ S} z_i`. -/
def p521FrostAggregateSig {m : ℕ} (S : Finset (Fin m)) (zs : Fin m → ZMod p521_n) : ZMod p521_n :=
  ∑ i ∈ S, zs i

/-- **FROST Partial Signature Verification on Literal `NIST P-521`:**
Every honest participant's partial signature satisfies
`z_i • G = R_i + (λ_i(0) * c) • Y_i` against their public key share `Y_i = s_i • G`. -/
theorem p521_frost_partial_sig_verify {m : ℕ} (S : Finset (Fin m))
    (ids d e ρ share : Fin m → ZMod p521_n) (c : ZMod p521_n) (i : Fin m) :
    zmodSMul p521_n (p521FrostPartialSig S ids d e ρ share c i) p521_G =
      p521FrostNonceCommit (d i) (e i) (ρ i) +
      zmodSMul p521_n (p521LagrangeAtZero (S.image ids) (ids i) * c)
        (zmodSMul p521_n (share i) p521_G) := by
  unfold p521FrostPartialSig p521FrostNonceCommit
  rw [p521_zmodSMul_add, p521_zmodSMul_add, ← p521_zmodSMul_mul, ← p521_zmodSMul_mul]
  congr 1
  · congr 1
    rw [mul_comm]
  · congr 1
    ring

/-- **FROST `t`-of-`n` Threshold Schnorr Completeness on Literal `NIST P-521`:**
Any `t`-subset `S` of honest participants sharing a degree `< t` Shamir polynomial `f` with
group secret `x = f(0)` and group public key `Y = x • G` produces an aggregate signature `z`
satisfying the standard `NIST P-521` Schnorr verification equation `z • G = R + c • Y`! -/
theorem p521_frost_completeness {m t : ℕ} (S : Finset (Fin m)) (hS : S.card = t)
    (ids : Fin m → ZMod p521_n) (hinj : Set.InjOn ids (S : Set (Fin m)))
    (f : (ZMod p521_n)[X]) (hf : f.natDegree < t)
    (d e ρ : Fin m → ZMod p521_n) (c : ZMod p521_n) :
    let share := fun i => f.eval (ids i)
    let zs := p521FrostPartialSig S ids d e ρ share c
    let z := p521FrostAggregateSig S zs
    let R := p521FrostGroupCommit S d e ρ
    let Y := zmodSMul p521_n (f.eval 0) p521_G
    zmodSMul p521_n z p521_G = R + zmodSMul p521_n c Y := by
  intro share zs z R Y
  have h1 : zmodSMul p521_n z p521_G = ∑ i ∈ S, zmodSMul p521_n (zs i) p521_G :=
    (p521_zmodSMul_finset_sum S zs p521_G).symm
  rw [h1]
  have hterm : ∀ i ∈ S,
      zmodSMul p521_n (zs i) p521_G =
        p521FrostNonceCommit (d i) (e i) (ρ i) +
        zmodSMul p521_n ((p521LagrangeAtZero (S.image ids) (ids i) * share i) * c) p521_G := by
    intro i _
    rw [p521_frost_partial_sig_verify, ← p521_zmodSMul_mul]
    congr 1; congr 1; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  change R + ∑ i ∈ S, zmodSMul p521_n ((p521LagrangeAtZero (S.image ids) (ids i) * share i) * c) p521_G =
    R + zmodSMul p521_n c Y
  congr 1
  rw [p521_zmodSMul_finset_sum, ← Finset.sum_mul]
  have hrecon := p521_shamir_reconstruct_indexed S hS ids hinj f hf
  rw [hrecon]
  simp only [Y]
  rw [← p521_zmodSMul_mul, mul_comm]

/-- **FROST `t - 1`-Corruption AGM Extraction on Literal `NIST P-521`:**
If an algebraic adversary corrupting `t - 1` shares outputs a Schnorr forgery `(R, s)` against
target key `Y = x • G` with algebraic representation `R = a • G + b • Y` and `s • G = R + c • Y`,
then whenever `b + c ≠ 0`, `(s - a) * (b + c)⁻¹` extracts the exact secret key `x`! -/
theorem p521_frost_agm_extract {x a b c s : ZMod p521_n}
    (hverify : zmodSMul p521_n s p521_G =
      (zmodSMul p521_n a p521_G + zmodSMul p521_n b (zmodSMul p521_n x p521_G)) +
      zmodSMul p521_n c (zmodSMul p521_n x p521_G))
    (hbc : b + c ≠ 0) :
    (s - a) * (b + c)⁻¹ = x := by
  have hcomb : zmodSMul p521_n s p521_G = zmodSMul p521_n (a + (b + c) * x) p521_G := by
    rw [hverify, ← p521_zmodSMul_mul, ← p521_zmodSMul_mul, add_assoc, ← p521_zmodSMul_add,
      ← p521_zmodSMul_add]
    congr 1; ring
  have heq : s = a + (b + c) * x := p521_zmodSMul_G_injective hcomb
  calc (s - a) * (b + c)⁻¹
      = ((b + c) * x) * (b + c)⁻¹ := by rw [heq]; ring
    _ = x * ((b + c) * (b + c)⁻¹) := by ring
    _ = x := by rw [mul_inv_cancel₀ hbc, mul_one]

/-! ## Section 3: Boneh–Venkatesan HNP Lattice Theory & Nonce-Uniformity on Literal `NIST P-521` -/

/-- ECDSA signing system → Boneh–Venkatesan HNP system on literal `NIST P-521`. -/
theorem p521_ecdsa_system_to_hnp {d : ℕ}
    {s k z r : Fin d → ZMod p521_n} {α : ZMod p521_n}
    (hs : ∀ i, s i ≠ 0) (h : ∀ i, s i * k i = z i + r i * α) :
    ∀ i, (r i * (s i)⁻¹) * α - (-(z i * (s i)⁻¹)) = k i :=
  ecdsa_system_to_hnp hs h

/-- Exact algebraic secret-key recovery from repeated ECDSA nonce on `NIST P-521`. -/
theorem p521_equal_nonce_uniqueness
    {s₁ s₂ k₁ k₂ z₁ z₂ r₁ r₂ α : ZMod p521_n}
    (h₁ : s₁ * k₁ = z₁ + r₁ * α) (h₂ : s₂ * k₂ = z₂ + r₂ * α)
    (hk : k₁ = k₂) (hdet : s₁ * r₂ - s₂ * r₁ ≠ 0) :
    α = (s₂ * z₁ - s₁ * z₂) * (s₁ * r₂ - s₂ * r₁)⁻¹ :=
  equal_nonce_uniqueness h₁ h₂ hk hdet

/-- Boneh–Venkatesan HNP lattice instantiated on literal `p521_n`. -/
noncomputable abbrev p521_hnpLattice {d : ℕ} (t : Fin d → ℤ) (B : ℝ) (hB : 0 < B) :=
  hnpLattice p521_n t B p521_n_prime.pos hB

/-- Direct wiring of `NIST P-521` HNP into `LatticeHardnessFloor` (`3/4`-LLL + Babai exact CVP). -/
theorem p521_hnp_lll_babai_exact {d : ℕ} (t u k : Fin d → ℤ) (α : ℤ) (B : ℝ) (hB : 0 < B)
    (hα0 : 0 ≤ α) (hαn : α < (p521_n : ℤ))
    (hmod : ∀ i, k i ≡ t i * α - u i [ZMOD (p521_n : ℤ)])
    (hk : ∀ i, |(k i : ℝ)| ≤ B)
    (b' : Basis (Fin (d + 1)) ℝ (EuclideanSpace ℝ (Fin (d + 1))))
    (hb' : IsLatticeBasisOf b' (p521_hnpLattice t B hB))
    (hlll : IsLLLReduced (3 / 4) b')
    (hsep : ∀ v ∈ p521_hnpLattice t B hB,
      ((hnpAlphaCoeff p521_n B v : ℤ) : ZMod p521_n) ≠ 0 →
      (1 + (2 : ℝ) ^ (((d + 1 : ℕ) : ℝ) / 2)) * (Real.sqrt (d + 1 : ℝ) * B) < ‖v‖) :
    let v_babai := babaiNearestPlane b' (hnpTarget u)
    ‖v_babai - hnpTarget u‖ ≤
      (2 : ℝ) ^ (((d + 1 : ℕ) : ℝ) / 2) * (Real.sqrt (d + 1 : ℝ) * B) ∧
    ((hnpAlphaCoeff p521_n B v_babai : ℤ) : ZMod p521_n) = (α : ZMod p521_n) ∧
    hnpAlphaCoeff p521_n B v_babai % (p521_n : ℤ) = α ∧
    ((1 + (2 : ℝ) ^ (((d + 1 : ℕ) : ℝ) / 2)) * (Real.sqrt (d + 1 : ℝ) * B) < (p521_n : ℝ) →
      (∀ i : Fin d, v_babai.ofLp i.castSucc = (u i : ℝ) + (k i : ℝ)) ∧
      ∃ c : ℤ, v_babai = hnpHiddenPoint p521_n t u k α B p521_n_prime.pos hB +
        (c : ℝ) • hnpPeriodVector p521_n t B p521_n_prime.pos hB) :=
  hnp_lll_babai_exact p521_n t u k α B p521_n_prime.pos hB hα0 hαn hmod hk b' hb' hlll hsep

/-- Polynomial `3/4`-LLL swap bound for the integer HNP lattice on literal `NIST P-521`. -/
theorem p521_hnp_lll_polynomial_swaps {d : ℕ} (t : Fin d → ℤ) (B_nat : ℕ) (hB : 0 < B_nat)
    {b' : Basis (Fin (d + 1)) ℝ (EuclideanSpace ℝ (Fin (d + 1)))} {s : ℕ}
    (ht : ∀ i, |t i| ≤ (p521_n : ℤ)) (hB_le : B_nat ≤ p521_n)
    (tr : LLLTrace (3 / 4) (hnpIntBasis p521_n t B_nat p521_n_prime.pos hB) b' s) :
    (s : ℝ) ≤
      ((d + 1 : ℕ) : ℝ) ^ 2 * Real.logb (3 / 4)⁻¹ (((d + 1 : ℕ) : ℝ) * (p521_n : ℝ) ^ 4) :=
  hnpIntBasis_lll_swap_count_polynomial p521_n t B_nat p521_n_prime.pos hB ht hB_le tr

private theorem p521_n_pow_ge_half_two_pow (d : ℕ) (hd : d ≤ 2 ^ 256) :
    (2 : ℝ) ^ (521 * d) / 2 ≤ (p521_n : ℝ) ^ d := by
  have hdiff : 2 ^ 521 - p521_n < 2 ^ 261 := by unfold p521_n; norm_num
  have hlt : p521_n < 2 ^ 521 := by unfold p521_n; norm_num
  have hratio : (1 - (1 : ℝ) / (2 : ℝ) ^ 260) * (2 : ℝ) ^ 521 ≤ (p521_n : ℝ) := by
    have hsub : (2 : ℝ) ^ 521 - (p521_n : ℝ) ≤ (2 : ℝ) ^ 261 := by
      have h1 : ((2 ^ 521 - p521_n : ℕ) : ℝ) < ((2 ^ 261 : ℕ) : ℝ) := by exact_mod_cast hdiff
      rw [Nat.cast_sub hlt.le] at h1
      push_cast at h1
      linarith
    have h2 : (1 / (2 : ℝ) ^ 260) * (2 : ℝ) ^ 521 = (2 : ℝ) ^ 261 := by
      rw [show (521 : ℕ) = 260 + 261 by rfl, pow_add]
      field_simp
    nlinarith
  have hbern : 1 - (d : ℝ) / (2 : ℝ) ^ 260 ≤ (1 - (1 : ℝ) / (2 : ℝ) ^ 260) ^ d := by
    have h1 := one_add_mul_le_pow (a := -(1 : ℝ) / (2 : ℝ) ^ 260) (by
      have : (1 : ℝ) / (2 : ℝ) ^ 260 ≤ 1 := by
        rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
      linarith) d
    linarith [show (d : ℝ) * (-(1 : ℝ) / (2 : ℝ) ^ 260) = -((d : ℝ) / (2 : ℝ) ^ 260) by ring,
      show (1 : ℝ) + -(1 : ℝ) / (2 : ℝ) ^ 260 = 1 - (1 : ℝ) / (2 : ℝ) ^ 260 by ring]
  have hhalf : (1 : ℝ) / 2 ≤ 1 - (d : ℝ) / (2 : ℝ) ^ 260 := by
    have hdR : (d : ℝ) ≤ (2 : ℝ) ^ 256 := by exact_mod_cast hd
    have hdiv : (d : ℝ) / (2 : ℝ) ^ 260 ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hpow : (2 : ℝ) ^ 256 * 2 ≤ (2 : ℝ) ^ 260 := by norm_num
      nlinarith
    linarith
  have hpow_ge : ((1 - (1 : ℝ) / (2 : ℝ) ^ 260) * (2 : ℝ) ^ 521) ^ d ≤ (p521_n : ℝ) ^ d :=
    pow_le_pow_left₀ (by
      have : (1 : ℝ) / (2 : ℝ) ^ 260 ≤ 1 := by
        rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
      positivity) hratio d
  rw [mul_pow, ← pow_mul] at hpow_ge
  have hlow : (2 : ℝ) ^ (521 * d) / 2 ≤ (1 - (1 : ℝ) / (2 : ℝ) ^ 260) ^ d * (2 : ℝ) ^ (521 * d) := by
    have h1 : (1 / 2 : ℝ) ≤ (1 - (1 : ℝ) / (2 : ℝ) ^ 260) ^ d := hhalf.trans hbern
    have h2 : (1 / 2 : ℝ) * (2 : ℝ) ^ (521 * d) ≤
        (1 - (1 : ℝ) / (2 : ℝ) ^ 260) ^ d * (2 : ℝ) ^ (521 * d) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    linarith
  exact hlow.trans hpow_ge

/-- Reusable HNP collision-ratio bound on literal `NIST P-521` (`d ≤ 2^256`). -/
theorem p521_hnp_symWindow_ratio_lt (d R : ℕ) (hd : d ≤ 2 ^ 256) (α : ZMod p521_n) :
    ((hnpCollisionTuples d p521_n (symWindow p521_n R) α).card : ℝ) /
      (Fintype.card (Fin d → ZMod p521_n) : ℝ) <
      (2 : ℝ) * (2 : ℝ) ^ 521 * ((2 * R + 1 : ℕ) : ℝ) ^ d / (2 : ℝ) ^ (521 * d) := by
  have hcard_nat :
      (hnpCollisionTuples d p521_n (symWindow p521_n R) α).card ≤
        (p521_n - 1) * (2 * R + 1) ^ d :=
    (hnpCollisionTuples_card_le d p521_n (symWindow p521_n R) α).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (symWindow_card_le p521_n R) d))
  have hcard_real :
      ((hnpCollisionTuples d p521_n (symWindow p521_n R) α).card : ℝ) ≤
        ((p521_n - 1 : ℕ) : ℝ) * ((2 * R + 1 : ℕ) : ℝ) ^ d := by
    exact_mod_cast hcard_nat
  have htot : (Fintype.card (Fin d → ZMod p521_n) : ℝ) = (p521_n : ℝ) ^ d := by
    simp [Fintype.card_pi, ZMod.card]
  have hn_pos : (0 : ℝ) < (p521_n : ℝ) := by exact_mod_cast p521_n_prime.pos
  have hn_lt : ((p521_n - 1 : ℕ) : ℝ) < (2 : ℝ) ^ 521 := by
    have hlt : p521_n - 1 < 2 ^ 521 := by unfold p521_n; norm_num
    exact_mod_cast hlt
  have hnum_lt :
      ((p521_n - 1 : ℕ) : ℝ) * ((2 * R + 1 : ℕ) : ℝ) ^ d <
        (2 : ℝ) ^ 521 * ((2 * R + 1 : ℕ) : ℝ) ^ d :=
    mul_lt_mul_of_pos_right hn_lt (by positivity)
  have hden := p521_n_pow_ge_half_two_pow d hd
  rw [htot]
  calc ((hnpCollisionTuples d p521_n (symWindow p521_n R) α).card : ℝ) / (p521_n : ℝ) ^ d
      ≤ (((p521_n - 1 : ℕ) : ℝ) * ((2 * R + 1 : ℕ) : ℝ) ^ d) / (p521_n : ℝ) ^ d :=
        div_le_div_of_nonneg_right hcard_real (pow_nonneg hn_pos.le d)
    _ < ((2 : ℝ) ^ 521 * ((2 * R + 1 : ℕ) : ℝ) ^ d) / (p521_n : ℝ) ^ d :=
        div_lt_div_of_pos_right hnum_lt (pow_pos hn_pos d)
    _ ≤ ((2 : ℝ) ^ 521 * ((2 * R + 1 : ℕ) : ℝ) ^ d) / ((2 : ℝ) ^ (521 * d) / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ = (2 : ℝ) * (2 : ℝ) ^ 521 * ((2 * R + 1 : ℕ) : ℝ) ^ d / (2 : ℝ) ^ (521 * d) := by ring

private theorem p521_hnp_symWindow_pow_ratio_lt (d k e : ℕ) (hd : d ≤ 2 ^ 256)
    (he : 1 + 521 + (k + 2) * d + e = 521 * d) (α : ZMod p521_n) :
    ((hnpCollisionTuples d p521_n (symWindow p521_n (2 ^ k)) α).card : ℝ) /
      (Fintype.card (Fin d → ZMod p521_n) : ℝ) < (2 : ℝ) ^ (-(e : ℤ)) := by
  have h1 := p521_hnp_symWindow_ratio_lt d (2 ^ k) hd α
  have hw_nat : 2 * 2 ^ k + 1 ≤ 2 ^ (k + 2) := by
    have hpos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
    have hpow : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
    have hpow1 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    omega
  have hw : ((2 * 2 ^ k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (k + 2) := by exact_mod_cast hw_nat
  have h2 : (2 : ℝ) * (2 : ℝ) ^ 521 * ((2 * 2 ^ k + 1 : ℕ) : ℝ) ^ d / (2 : ℝ) ^ (521 * d) ≤
      (2 : ℝ) * (2 : ℝ) ^ 521 * ((2 : ℝ) ^ (k + 2)) ^ d / (2 : ℝ) ^ (521 * d) :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hw d) (by positivity))
      (by positivity)
  have h3 : (2 : ℝ) * (2 : ℝ) ^ 521 * ((2 : ℝ) ^ (k + 2)) ^ d / (2 : ℝ) ^ (521 * d) =
      (2 : ℝ) ^ (-(e : ℤ)) := by
    rw [← pow_mul, ← pow_succ', ← pow_add, zpow_neg, zpow_natCast, div_eq_iff (by positivity)]
    have hexp : 522 + (k + 2) * d + e = 521 * d := by omega
    rw [← hexp, pow_add, pow_add]
    field_simp
    rw [← pow_add, ← pow_add]
  exact (h1.trans_le h2).trans_eq h3

/-- **Explicit Non-Vacuity Witness for `NIST P-521` LLL-CVP Separation (`B = 2^260, d = 3`):**
For `R = 2^267`, strictly less than **`2^(-234)`** of multiplier triples fall in
`hnpCollisionTuples 3 p521_n (symWindow p521_n (2^267)) 0` (`+134` bits sharper than `secp256k1`'s
`2^(-100)` witness!), establishing non-vacuous integer multipliers satisfying both the `(3 + 1)`-dim
and `3`-dim `3/4`-LLL + Babai exact recovery thresholds! -/
theorem p521_hnp_nonvacuous_lll_separation :
    ((hnpCollisionTuples 3 p521_n (symWindow p521_n (2 ^ 267)) 0).card : ℝ) /
      (Fintype.card (Fin 3 → ZMod p521_n) : ℝ) < (2 : ℝ) ^ (-234 : ℤ) ∧
    ∃ t : Fin 3 → ℤ,
      (∀ i, 0 ≤ t i ∧ t i < (p521_n : ℤ)) ∧
      (∀ v ∈ p521_hnpLattice t ((2 : ℝ) ^ 260) (pow_pos (by norm_num : (0 : ℝ) < 2) 260),
        ((hnpAlphaCoeff p521_n ((2 : ℝ) ^ 260) v : ℤ) : ZMod p521_n) ≠ 0 →
        (1 + (2 : ℝ) ^ (((3 + 1 : ℕ) : ℝ) / 2)) * (Real.sqrt (3 + 1 : ℝ) * (2 : ℝ) ^ 260) < ‖v‖) ∧
      (∀ v ∈ hnpModLattice p521_n t, v ≠ 0 →
        (1 + (2 : ℝ) ^ ((3 : ℝ) / 2)) * (Real.sqrt (3 : ℝ) * (2 : ℝ) ^ 260) < ‖v‖) := by
  have hB : (0 : ℝ) < (2 : ℝ) ^ 260 := pow_pos (by norm_num) 260
  have hratio :
      ((hnpCollisionTuples 3 p521_n (symWindow p521_n (2 ^ 267)) 0).card : ℝ) /
        (Fintype.card (Fin 3 → ZMod p521_n) : ℝ) < (2 : ℝ) ^ (-234 : ℤ) :=
    p521_hnp_symWindow_pow_ratio_lt 3 267 234 (by norm_num) (by norm_num) 0
  refine ⟨hratio, ?_⟩
  have hlt_card :
      (hnpCollisionTuples 3 p521_n (symWindow p521_n (2 ^ 267)) 0).card <
        Fintype.card (Fin 3 → ZMod p521_n) := by
    have htot_pos : (0 : ℝ) < (Fintype.card (Fin 3 → ZMod p521_n) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := Fin 3 → ZMod p521_n)
    have h2neg : (2 : ℝ) ^ (-234 : ℤ) < 1 := by norm_num
    have hlt1 : ((hnpCollisionTuples 3 p521_n (symWindow p521_n (2 ^ 267)) 0).card : ℝ) /
        (Fintype.card (Fin 3 → ZMod p521_n) : ℝ) < 1 := hratio.trans h2neg
    have hltR := (div_lt_one htot_pos).mp hlt1
    exact_mod_cast hltR
  have hRn : 2 ^ 267 < p521_n := by unfold p521_n; norm_num
  obtain ⟨t, ht_bounds, ht_hnp, ht_mod⟩ :=
    hnp_exists_good_multipliers 3 p521_n (2 ^ 267) ((2 : ℝ) ^ 260) hB hRn hlt_card
  have hthresh4 :
      (1 + (2 : ℝ) ^ (((3 + 1 : ℕ) : ℝ) / 2)) * (Real.sqrt (3 + 1 : ℝ) * (2 : ℝ) ^ 260) <
        ((2 ^ 267 : ℕ) : ℝ) + 1 := by
    have h2 : (2 : ℝ) ^ (((3 + 1 : ℕ) : ℝ) / 2) = 4 := by norm_num
    have hs : Real.sqrt (3 + 1 : ℝ) = 2 := by
      rw [show (3 + 1 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h2, hs]
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    have h128 : (2 : ℝ) ^ 267 = 128 * (2 : ℝ) ^ 260 := by ring
    linarith [hB]
  have hthresh3 :
      (1 + (2 : ℝ) ^ ((3 : ℝ) / 2)) * (Real.sqrt (3 : ℝ) * (2 : ℝ) ^ 260) <
        ((2 ^ 267 : ℕ) : ℝ) + 1 := by
    have hpow_le : (2 : ℝ) ^ ((3 : ℝ) / 2) ≤ (2 : ℝ) ^ (((3 + 1 : ℕ) : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have hsqrt_le : Real.sqrt (3 : ℝ) ≤ Real.sqrt (3 + 1 : ℝ) :=
      Real.sqrt_le_sqrt (by norm_num)
    have hmul_le :
        (1 + (2 : ℝ) ^ ((3 : ℝ) / 2)) * (Real.sqrt (3 : ℝ) * (2 : ℝ) ^ 260) ≤
          (1 + (2 : ℝ) ^ (((3 + 1 : ℕ) : ℝ) / 2)) * (Real.sqrt (3 + 1 : ℝ) * (2 : ℝ) ^ 260) :=
      mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right hsqrt_le hB.le)
        (mul_nonneg (Real.sqrt_nonneg _) hB.le) (by positivity)
    exact hmul_le.trans_lt hthresh4
  exact ⟨t, ht_bounds,
    fun v hv hne => hthresh4.trans_le (ht_hnp v hv hne),
    fun v hv hne => hthresh3.trans_le (ht_mod v hv hne)⟩

/-! ## Section 4: Master Unconditional Shield 17 Theorem -/

/-- Exposed proposition bundling the 5-part Shield 17 BIP-340 / FROST / HNP suite on literal `NIST P-521`. -/
def P521Shield17Suite : Prop :=
  (∀ y : ZMod p521_p, ((y ^ 2) ^ ((p521_p + 1) / 4)) ^ 2 = y ^ 2) ∧
  (∀ {P₁ P₂ : p521_affCurve.Point} {r : ZMod p521_p},
    p521PointX P₁ = some r → p521PointX P₂ = some r →
    p521HasEvenY P₁ = true → p521HasEvenY P₂ = true → P₁ = P₂) ∧
  (∀ (x k e : ZMod p521_n), x ≠ 0 → k ≠ 0 → ∀ r : ZMod p521_p,
    p521PointX (zmodSMul p521_n k p521_G) = some r →
    P521Bip340Verify (zmodSMul p521_n x p521_G) r
      (p521EvenYSign (zmodSMul p521_n k p521_G) * k +
       e * (p521EvenYSign (zmodSMul p521_n x p521_G) * x)) e) ∧
  (∀ {m t : ℕ} (S : Finset (Fin m)), S.card = t →
    ∀ (ids : Fin m → ZMod p521_n), Set.InjOn ids (S : Set (Fin m)) →
    ∀ (f : (ZMod p521_n)[X]), f.natDegree < t →
    ∀ (d e ρ : Fin m → ZMod p521_n) (c : ZMod p521_n),
      zmodSMul p521_n
        (p521FrostAggregateSig S (p521FrostPartialSig S ids d e ρ (fun i => f.eval (ids i)) c))
        p521_G =
      p521FrostGroupCommit S d e ρ + zmodSMul p521_n c (zmodSMul p521_n (f.eval 0) p521_G)) ∧
  (((hnpCollisionTuples 3 p521_n (symWindow p521_n (2 ^ 267)) 0).card : ℝ) /
    (Fintype.card (Fin 3 → ZMod p521_n) : ℝ) < (2 : ℝ) ^ (-234 : ℤ))

/-- **MASTER SHIELD 17 — 100% Unconditional `NIST P-521` BIP-340 / Taproot / FROST `t`-of-`n` /
Boneh–Venkatesan HNP Lattice Suite.** -/
theorem p521_protocol_frost_bip340_and_hnp_suite : P521Shield17Suite :=
  ⟨p521_euler_sqrt_sq,
   fun hX₁ hX₂ hE₁ hE₂ => p521_liftX_unique hX₁ hX₂ hE₁ hE₂,
   fun x k e hx hk r hX => p521_bip340_completeness x k e hx hk r hX,
   fun S hS ids hinj f hf d e ρ c => p521_frost_completeness S hS ids hinj f hf d e ρ c,
   p521_hnp_nonvacuous_lll_separation.1⟩

end RhoFloor.P521ProtocolFrostBIP340AndHNPFloor
