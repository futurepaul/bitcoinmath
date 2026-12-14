module

public import Mathlib
public import RhoFloor.FixedGenWeilTransferFloor

/-!
# Track 22 Frontier Formalization: Forward Bitcoin Taproot / BIP-32 Key-Tweak Circuit Floors
from `E1` Alone (Zero `G4`!), Unconditional `secp256k1` Coordinate Equidistribution,
& Genus-4 2-Shift (`G4`) Klein-Four Splitting, Global Smoothness, & `E1 → G4` Parseval Bridge

This module formalizes in Lean 4 (zero `sorry`, zero `admit`, zero custom `axiom`,
zero `native_decide`, zero `unsafe`, zero `maxHeartbeats` overrides; axioms strictly
`[propext, Classical.choice, Quot.sound]`, importing ONLY `Mathlib` and prebuilt
`RhoFloor.FixedGenWeilTransferFloor`):

1. **Section 1 — Circulant / Hankel Spectral Operator Norm Engine, Anti-Aliased Sine Witness,
   Symbolic `L_{M₀}` Minorant, Sharp `oddParitySign` `L¹` Bound, & Master Taproot Transfer:**
   * Exact Parseval operator-norm ceiling `hankelMatrix_hasOpNormLe_of_fourier_le` for any
     additive-convolution matrix `M(a, b) = w(a + b)` on `ZMod n × ZMod n`, plus submatrix
     norm inheritance `hasOpNormLe_submatrix_inj` onto arbitrary binary cubes `Cube b × Cube b`.
   * Anti-aliased sine witness `sineMask p` (`‖s_p‖_A = 1`, zero DC mode), symbolic Fourier
     minorant `absSinMinorant M₀`, exact `oddParitySign` DFT (`-i tan(π ξ/p)`) and sharp `L¹`
     norm `≤ (2 / π) ln p + 1`, sharp `stairConst (2^b)`, Muroga certificates `M(56) < 2^117`,
     `M(101) < 2^248`, `M(102) < 9 * 2^246`, and the universal master key-tweak floor theorem
     `taproot_keyTweak_master_floors`.

2. **Section 2 — Concrete Bitcoin `secp256k1` (`Secp256k1.G`) Cofactor-1 Wiring & 100%
   Unconditional `α = 0` Balance / Equidistribution (ZERO Analytic Hypotheses!):**
   * Unconditional cofactor-1 group enumeration on Satoshi's literal generator `Secp256k1.G`.
   * Exact 50/50 balance of BIP-340 `y_parity(k • G)` (`∑ (-1)^{y_parity} = 0` identically!).
   * 100% unconditional equidistribution of `sineMask (x(k • G))` (`≤ 3 √p`) and literal
     `LSB(x(k • G))` (`≤ 3 √p ((2/π) ln p + 1) < 345 √p`, relative bias `< 2^{-119}`).

3. **Section 3 — Front A Flagships: Exponential Circuit & Communication Lower Bounds on
   Forward Bitcoin Taproot / BIP-32 / MuSig2 Key-Tweak Parity (`E1` ONLY, ZERO `G4`!):**
   * Concrete Bitcoin `secp256k1` (`Secp256k1.G`, zero abstract record!) for BOTH
     `(a, b) ↦ y_parity((a + b) • G)` (`signRank > 2^{124}` on `ZMod n`, `> 2^{123}` on
     `Cube 255`, `UPP ≥ 125 / 124`, `THR_W ∘ RealLTF > 2^{117}`, `MAJ_s ∘ evalLTF > 2^{117}`,
     **`THR_s ∘ THR ≥ 57` gates**) AND `(a, b) ↦ LSB(x((a + b) • G))` (`signRank > 2^{125} / 2^{124}`,
     `UPP ≥ 126 / 125`, `THR_W ∘ RealLTF > 2^{117}`, **`THR_s ∘ THR ≥ 57` gates**).
   * Abstract `PrimeWeierstrassFixedGen` instantiation (exact `Track6.HasLangSheafEllipticBound`
     signature!) for BOTH Bitcoin `secp256k1` AND **NIST `P-521`** (`signRank > 2^{257} / 2^{256}`,
     `UPP ≥ 258 / 257`, `THR_W ∘ RealLTF > 2^{248} / 9 · 2^{246}`, **`THR_s ∘ THR ≥ 102 / 103` gates**).
   * Direct unweighted `±1` sign-matrix spectral-norm bounds (enabling Lindsey discrepancy & margin).

4. **Section 4 — Front B: Attacking `G4` (`HasLangSheafGenus4Bound`) — Universal Klein-Four
   Splitting, Unconditional `12 √p` on All Smooth Curves & Concrete `Secp256k1.G`, Global
   Genus-4 Smoothness of `C_c` on `secp256k1`, `K_η` / `HasCcCosYWeilBound (7 / 2)` Reduction,
   & Exact `E1 → G4` Fourier-Parseval Second-Moment Bridge.**
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 1024
set_option maxRecDepth 65536
set_option linter.concreteInstances false

namespace RhoFloor.Frontier.Track22

open scoped BigOperators Matrix Polynomial
open Finset Polynomial
open RhoFloor.Primality
open RhoFloor.CircuitDefs
open RhoFloor.FormulaHittingFloor
open RhoFloor.GoldreichLevin
open RhoFloor.PTFFloor
open RhoFloor.ForsterSignRankFloor
open RhoFloor.WeilCharSumEngine
open RhoFloor.FixedGenWeilTransferFloor
open RhoFloor.Secp256k1

/-! ## Section 1: Circulant / Hankel Spectral Operator Norm Engine, Anti-Aliased Sine Witness,
    Symbolic `L_{M₀}` Minorant, & Master Key-Tweak Transfer -/

section Section1SpectralAndMinorantEngine

/-! ### 1A. Elementary Character Helpers, Hankel Operator Norm & Submatrix Inheritance -/

private lemma local_stdAddChar_natCast_eq_exp {m : ℕ} [NeZero m] (a : ℕ) :
    (ZMod.stdAddChar (a : ZMod m) : ℂ) =
      Complex.exp (Complex.I * ((2 * Real.pi * (a : ℝ) / (m : ℝ) : ℝ) : ℂ)) := by
  rw [← Int.cast_natCast a, ZMod.stdAddChar_coe]
  congr 1; push_cast; ring

private lemma local_star_stdAddChar {m : ℕ} [NeZero m] (a : ZMod m) :
    starRingEnd ℂ (ZMod.stdAddChar a : ℂ) = (ZMod.stdAddChar (-a) : ℂ) := by
  have hunit : (ZMod.stdAddChar a : ℂ) * starRingEnd ℂ (ZMod.stdAddChar a : ℂ) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ZMod.stdAddChar_apply, Circle.norm_coe]
    norm_num
  have hneg : (ZMod.stdAddChar a : ℂ) * (ZMod.stdAddChar (-a) : ℂ) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  have hne : (ZMod.stdAddChar a : ℂ) ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hneg; exact zero_ne_one hneg
  exact mul_left_cancel₀ hne (hunit.trans hneg.symm)

/-- Additive-convolution (Hankel / reverse-circulant) matrix `M(a, b) = w(a + b)` on `ZMod n`. -/
def hankelMatrix {n : ℕ} (w : ZMod n → ℝ) : Matrix (ZMod n) (ZMod n) ℝ :=
  Matrix.of fun a b => w (a + b)

/-- **Exact Parseval Spectral Operator-Norm Bound for Additive-Convolution Matrices:**
If `∀ α : ZMod n, ‖∑ k : ZMod n, w k * e_n(α k)‖ ≤ B` (`0 ≤ B`), then
`HasOpNormLe (hankelMatrix w) B`! -/
theorem hankelMatrix_hasOpNormLe_of_fourier_le {n : ℕ} [NeZero n]
    (w : ZMod n → ℝ) {B : ℝ} (hB_nn : 0 ≤ B)
    (hFour : ∀ α : ZMod n, ‖zmodFourier (fun k : ZMod n => (w k : ℂ)) α‖ ≤ B) :
    HasOpNormLe (hankelMatrix w) B := by
  refine ⟨hB_nn, fun v => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  let u : ZMod n → ℝ := fun a => ∑ b : ZMod n, w (a + b) * v b
  have hconv_four : ∀ α : ZMod n,
      zmodFourier (fun a : ZMod n => (u a : ℂ)) α =
        zmodFourier (fun b : ZMod n => (v b : ℂ)) (-α) *
        zmodFourier (fun k : ZMod n => (w k : ℂ)) α := fun α => by
    unfold zmodFourier
    have hu_exp : ∑ a : ZMod n, (u a : ℂ) * (ZMod.stdAddChar (α * a) : ℂ) =
        ∑ b : ZMod n, (v b : ℂ) *
          ∑ a : ZMod n, (w (a + b) : ℂ) * (ZMod.stdAddChar (α * a) : ℂ) := by
      have h1 : ∀ a : ZMod n, (u a : ℂ) * (ZMod.stdAddChar (α * a) : ℂ) =
          ∑ b : ZMod n, (v b : ℂ) * ((w (a + b) : ℂ) * (ZMod.stdAddChar (α * a) : ℂ)) := fun a => by
        simp only [u, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => by ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => (Finset.mul_sum _ _ _).symm
    rw [hu_exp]
    have hshift : ∀ b : ZMod n,
        ∑ a : ZMod n, (w (a + b) : ℂ) * (ZMod.stdAddChar (α * a) : ℂ) =
          (ZMod.stdAddChar (-α * b) : ℂ) *
            ∑ k : ZMod n, (w k : ℂ) * (ZMod.stdAddChar (α * k) : ℂ) := fun b => by
      rw [Finset.mul_sum]
      refine Finset.sum_equiv (Equiv.addRight b) (fun _ => by simp) fun a _ => ?_
      simp only [Equiv.coe_addRight]
      have hch : (ZMod.stdAddChar (-α * b) : ℂ) * (ZMod.stdAddChar (α * (a + b)) : ℂ) =
          (ZMod.stdAddChar (α * a) : ℂ) := by
        rw [← AddChar.map_add_eq_mul]; congr 1; ring
      calc (w (a + b) : ℂ) * (ZMod.stdAddChar (α * a) : ℂ)
          = (w (a + b) : ℂ) * ((ZMod.stdAddChar (-α * b) : ℂ) * (ZMod.stdAddChar (α * (a + b)) : ℂ)) := by
              rw [hch]
        _ = (ZMod.stdAddChar (-α * b) : ℂ) * ((w (a + b) : ℂ) * (ZMod.stdAddChar (α * (a + b)) : ℂ)) := by
              ring
    simp_rw [hshift, ← mul_assoc, ← Finset.sum_mul]
  have hPu := zmod_parseval_L2 (fun a : ZMod n => (u a : ℂ))
  have hPv := zmod_parseval_L2 (fun b : ZMod n => (v b : ℂ))
  have hnorm_sq : ∀ (f : ZMod n → ℝ),
      ∑ x : ZMod n, ‖(f x : ℂ)‖ ^ 2 = ∑ x : ZMod n, f x ^ 2 := fun f =>
    Finset.sum_congr rfl fun x _ => by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hnorm_sq u] at hPu
  rw [hnorm_sq v] at hPv
  have hneg_sum : ∑ α : ZMod n, ‖zmodFourier (fun b : ZMod n => (v b : ℂ)) (-α)‖ ^ 2 =
      ∑ α : ZMod n, ‖zmodFourier (fun b : ZMod n => (v b : ℂ)) α‖ ^ 2 :=
    Equiv.sum_comp (Equiv.neg (ZMod n)) (fun α => ‖zmodFourier (fun b : ZMod n => (v b : ℂ)) α‖ ^ 2)
  have hineq : (n : ℝ) * ∑ a : ZMod n, u a ^ 2 ≤ B ^ 2 * ((n : ℝ) * ∑ b : ZMod n, v b ^ 2) := by
    calc (n : ℝ) * ∑ a : ZMod n, u a ^ 2
        = ∑ α : ZMod n, ‖zmodFourier (fun a : ZMod n => (u a : ℂ)) α‖ ^ 2 := hPu.symm
      _ = ∑ α : ZMod n,
            ‖zmodFourier (fun b : ZMod n => (v b : ℂ)) (-α)‖ ^ 2 *
            ‖zmodFourier (fun k : ZMod n => (w k : ℂ)) α‖ ^ 2 :=
          Finset.sum_congr rfl fun α _ => by rw [hconv_four α, norm_mul, mul_pow]
      _ ≤ ∑ α : ZMod n,
            ‖zmodFourier (fun b : ZMod n => (v b : ℂ)) (-α)‖ ^ 2 * B ^ 2 :=
          Finset.sum_le_sum fun α _ =>
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hFour α) 2) (sq_nonneg _)
      _ = B ^ 2 * ∑ α : ZMod n, ‖zmodFourier (fun b : ZMod n => (v b : ℂ)) (-α)‖ ^ 2 := by
          rw [← Finset.sum_mul, mul_comm]
      _ = B ^ 2 * ((n : ℝ) * ∑ b : ZMod n, v b ^ 2) := by rw [hneg_sum, hPv]
  have hmul : (n : ℝ) * ∑ a : ZMod n, (∑ b : ZMod n, hankelMatrix w a b * v b) ^ 2 ≤
      (n : ℝ) * (B ^ 2 * ∑ b : ZMod n, v b ^ 2) := by
    change (n : ℝ) * ∑ a : ZMod n, u a ^ 2 ≤ _
    linarith
  exact le_of_mul_le_mul_left hmul hn_pos

/-- **Submatrix Operator-Norm Inheritance under Arbitrary Injective Embeddings:**
Restricting rows and columns of `M` via injective maps `ιX : X → X₀`, `ιY : Y → Y₀`
never increases the spectral operator norm! -/
theorem hasOpNormLe_submatrix_inj {X Y X₀ Y₀ : Type*}
    [Fintype X] [Fintype Y] [Fintype X₀] [Fintype Y₀]
    {M : Matrix X₀ Y₀ ℝ} {B : ℝ} (hB : HasOpNormLe M B)
    {ιX : X → X₀} {ιY : Y → Y₀}
    (hX : Function.Injective ιX) (hY : Function.Injective ιY) :
    HasOpNormLe (M.submatrix ιX ιY) B := by
  classical
  refine ⟨hB.1, fun v => ?_⟩
  let v₀ : Y₀ → ℝ := fun y₀ => if h : ∃ y : Y, ιY y = y₀ then v (Classical.choose h) else 0
  have hv₀_apply : ∀ y : Y, v₀ (ιY y) = v y := fun y => by
    have hex : ∃ y' : Y, ιY y' = ιY y := ⟨y, rfl⟩
    simp only [v₀, hex, ↓reduceDIte]
    exact congrArg v (hY (Classical.choose_spec hex))
  have hv₀_zero : ∀ y₀ : Y₀, y₀ ∉ Finset.univ.image ιY → v₀ y₀ = 0 := fun y₀ hnot => by
    have hno : ¬ ∃ y : Y, ιY y = y₀ := fun ⟨y, hy⟩ =>
      hnot (Finset.mem_image.mpr ⟨y, Finset.mem_univ _, hy⟩)
    simp [v₀, hno]
  have hv₀_sq : ∑ y₀ : Y₀, v₀ y₀ ^ 2 = ∑ y : Y, v y ^ 2 := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image ιY))
      (fun y₀ _ hnot => by rw [hv₀_zero y₀ hnot]; norm_num)]
    rw [Finset.sum_image (fun a _ b _ h => hY h)]
    exact Finset.sum_congr rfl fun y _ => by rw [hv₀_apply y]
  have hrow : ∀ x₀ : X₀, ∑ y₀ : Y₀, M x₀ y₀ * v₀ y₀ = ∑ y : Y, M x₀ (ιY y) * v y := fun x₀ => by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image ιY))
      (fun y₀ _ hnot => by rw [hv₀_zero y₀ hnot, mul_zero])]
    rw [Finset.sum_image (fun a _ b _ h => hY h)]
    exact Finset.sum_congr rfl fun y _ => by rw [hv₀_apply y]
  have hX_sub : ∑ x : X, (∑ y : Y, M (ιX x) (ιY y) * v y) ^ 2 ≤
      ∑ x₀ : X₀, (∑ y₀ : Y₀, M x₀ y₀ * v₀ y₀) ^ 2 := by
    have h1 : ∑ x : X, (∑ y : Y, M (ιX x) (ιY y) * v y) ^ 2 =
        ∑ x₀ ∈ Finset.univ.image ιX, (∑ y₀ : Y₀, M x₀ y₀ * v₀ y₀) ^ 2 := by
      rw [Finset.sum_image (fun a _ b _ h => hX h)]
      exact Finset.sum_congr rfl fun x _ => by rw [hrow (ιX x)]
    rw [h1]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  calc ∑ x : X, (∑ y : Y, (M.submatrix ιX ιY) x y * v y) ^ 2
      ≤ ∑ x₀ : X₀, (∑ y₀ : Y₀, M x₀ y₀ * v₀ y₀) ^ 2 := hX_sub
    _ ≤ B ^ 2 * ∑ y₀ : Y₀, v₀ y₀ ^ 2 := hB.2 v₀
    _ = B ^ 2 * ∑ y : Y, v y ^ 2 := by rw [hv₀_sq]

/-- Binary decoding `decodeNat : Cube w → ℕ` is strictly below `2 ^ w`. -/
lemma decodeNat_lt_two_pow {w : ℕ} (x : Cube w) : decodeNat x < 2 ^ w := by
  induction w with
  | zero => simp [decodeNat]
  | succ w ih =>
    unfold decodeNat
    rw [Fin.sum_univ_castSucc]
    have hlt : (∑ i : Fin w, if x (Fin.castSucc i) then 2 ^ (Fin.castSucc i).val else 0) < 2 ^ w :=
      ih (fun i => x (Fin.castSucc i))
    have hlast : (if x (Fin.last w) then 2 ^ (Fin.last w).val else 0) ≤ 2 ^ w := by
      simp only [Fin.val_last]; split_ifs <;> omega
    rw [pow_succ']
    omega

/-- Binary decoding `decodeNat : Cube w → ℕ` is injective. -/
lemma decodeNat_injective (w : ℕ) : Function.Injective (decodeNat (w := w)) := by
  intro x y hxy
  have h1 : encodeNat w (decodeNat x) = x := by
    have hbij : Function.Bijective (fun z : Fin (2 ^ w) => encodeNat w z.val) := by
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by simp⟩
      intro a b hab
      exact Fin.ext (encodeNat_injective_on a.isLt b.isLt hab)
    obtain ⟨z, hz⟩ := hbij.2 x
    rw [← hz, decodeNat_encodeNat w z.val z.isLt]
  have h2 : encodeNat w (decodeNat y) = y := by
    have hbij : Function.Bijective (fun z : Fin (2 ^ w) => encodeNat w z.val) := by
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by simp⟩
      intro a b hab
      exact Fin.ext (encodeNat_injective_on a.isLt b.isLt hab)
    obtain ⟨z, hz⟩ := hbij.2 y
    rw [← hz, decodeNat_encodeNat w z.val z.isLt]
  rw [← h1, ← h2, hxy]

/-- Embedding `Cube w ↪ ZMod n` via `decodeNat` whenever `2 ^ w ≤ n`. -/
def cubeToZMod (n w : ℕ) (x : Cube w) : ZMod n := (decodeNat x : ZMod n)

lemma cubeToZMod_injective {n w : ℕ} (hwn : 2 ^ w ≤ n) :
    Function.Injective (cubeToZMod n w) := by
  intro x y hxy
  have hx : decodeNat x < n := lt_of_lt_of_le (decodeNat_lt_two_pow x) hwn
  have hy : decodeNat y < n := lt_of_lt_of_le (decodeNat_lt_two_pow y) hwn
  have hval := congrArg ZMod.val hxy
  unfold cubeToZMod at hval
  rw [ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt hy] at hval
  exact decodeNat_injective w hval

/-! ### 1B. Anti-Aliased Sine Witness `sineMask` & Symbolic `L_{M₀}` Minorant -/

/-- Anti-aliased sine parity mask `s_q(t) = -sin(2π ((q - 1)/2) t / q)` on `ZMod q`.
For odd `q ≥ 3` and `1 ≤ t < q`, equals `(-1)^t sin(π t / q)` with exact Fourier `L¹` norm `= 1`. -/
noncomputable def sineMask (q : ℕ) (t : ZMod q) : ℝ :=
  -Real.sin (2 * Real.pi * (((q - 1) / 2 : ℕ) : ℝ) * (t.val : ℝ) / (q : ℝ))

/-- Half-frequency `α_* = (q - 1) / 2` in `ZMod q`. -/
def halfFreq (q : ℕ) : ZMod q := (((q - 1) / 2 : ℕ) : ZMod q)

lemma halfFreq_ne_zero {q : ℕ} (hq3 : 3 ≤ q) : halfFreq q ≠ 0 := by
  unfold halfFreq
  intro h0
  have hdvd : q ∣ (q - 1) / 2 := (ZMod.natCast_eq_zero_iff ((q - 1) / 2) q).mp h0
  have hpos : 0 < (q - 1) / 2 := by omega
  have hle : q ≤ (q - 1) / 2 := Nat.le_of_dvd hpos hdvd
  omega

theorem sineMask_zero {q : ℕ} [NeZero q] : sineMask q 0 = 0 := by
  unfold sineMask; simp

/-- Exact 2-exponential decomposition of `sineMask q`: `‖s_q‖_A = 1`, zero DC mode! -/
theorem sineMask_eq_exp {q : ℕ} [NeZero q] (t : ZMod q) :
    ((sineMask q t : ℝ) : ℂ) =
      (Complex.I / 2) * (ZMod.stdAddChar (halfFreq q * t) : ℂ) +
      (-(Complex.I / 2)) * (ZMod.stdAddChar (-(halfFreq q) * t) : ℂ) := by
  set θ : ℝ := 2 * Real.pi * (((q - 1) / 2 : ℕ) : ℝ) * (t.val : ℝ) / (q : ℝ)
  have hpos_ch : (ZMod.stdAddChar (halfFreq q * t) : ℂ) = Complex.exp ((θ : ℂ) * Complex.I) := by
    have hnat : halfFreq q * t = ((((q - 1) / 2) * t.val : ℕ) : ZMod q) := by
      unfold halfFreq; rw [Nat.cast_mul, ZMod.natCast_zmod_val]
    rw [hnat, local_stdAddChar_natCast_eq_exp]
    congr 1; dsimp only [θ]; push_cast; ring
  have hneg_ch : (ZMod.stdAddChar (-(halfFreq q) * t) : ℂ) = Complex.exp ((-(θ : ℝ) : ℂ) * Complex.I) := by
    have hstar : (ZMod.stdAddChar (-(halfFreq q) * t) : ℂ) =
        starRingEnd ℂ (ZMod.stdAddChar (halfFreq q * t) : ℂ) := by
      rw [local_star_stdAddChar]; congr 1; ring
    rw [hstar, hpos_ch, ← Complex.exp_conj]
    congr 1; simp
  rw [hpos_ch, hneg_ch, Complex.exp_mul_I, Complex.exp_mul_I]
  simp only [Complex.cos_neg, Complex.sin_neg]
  unfold sineMask; dsimp only [θ]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hcos : Complex.cos (θ : ℂ) = ((Real.cos θ : ℝ) : ℂ) := (Complex.ofReal_cos θ).symm
  have hsin : Complex.sin (θ : ℂ) = ((Real.sin θ : ℝ) : ℂ) := (Complex.ofReal_sin θ).symm
  rw [Complex.ofReal_neg, hcos, hsin]
  linear_combination (-(Real.sin θ : ℂ)) * hI2

theorem sineMask_neg {q : ℕ} [NeZero q] (t : ZMod q) : sineMask q (-t) = -sineMask q t := by
  have hC : ((sineMask q (-t) : ℝ) : ℂ) = ((-sineMask q t : ℝ) : ℂ) := by
    rw [Complex.ofReal_neg, sineMask_eq_exp (-t), sineMask_eq_exp t]
    have h1 : halfFreq q * -t = -(halfFreq q) * t := by ring
    have h2 : -(halfFreq q) * -t = halfFreq q * t := by ring
    rw [h1, h2]; ring
  exact Complex.ofReal_injective hC

/-- Exact sign agreement and absolute value of `sineMask q t` with `boolSign (decide (t.val % 2 = 1))`
for EVERY odd `q ≥ 3` and EVERY `t : ZMod q` (including `t = 0`)! -/
theorem sineMask_sign_and_abs {q : ℕ} [NeZero q] (hq_odd : Odd q) (t : ZMod q) :
    0 ≤ sineMask q t * (boolSign (decide (t.val % 2 = 1)) : ℝ) ∧
    sineMask q t * (boolSign (decide (t.val % 2 = 1)) : ℝ) =
      |Real.sin (Real.pi * (t.val : ℝ) / (q : ℝ))| ∧
    |sineMask q t| = |Real.sin (Real.pi * (t.val : ℝ) / (q : ℝ))| := by
  by_cases ht0 : t = 0
  · subst ht0; simp [sineMask_zero]
  · have hpos : 1 ≤ t.val := ZMod.val_pos.mpr ht0
    have hlt : t.val < q := t.val_lt
    obtain ⟨hs, hsin_pos⟩ := fixed_gen_sin_sign_eq_lsb hq_odd hpos hlt
    have hbs : (boolSign (decide (t.val % 2 = 1)) : ℝ) = (-1 : ℝ) ^ t.val := by
      unfold boolSign
      rcases Nat.even_or_odd t.val with ⟨m, hm⟩ | ⟨m, hm⟩
      · have hmod : t.val % 2 = 0 := by omega
        simp only [hmod, zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte, Int.cast_one]
        rw [hm, ← two_mul, pow_mul]; norm_num
      · have hmod : t.val % 2 = 1 := by omega
        simp only [hmod, decide_true, ↓reduceIte, Int.cast_neg, Int.cast_one]
        rw [hm, pow_succ, pow_mul]; norm_num
    have hsq : ((-1 : ℝ) ^ t.val) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hprod : sineMask q t * (boolSign (decide (t.val % 2 = 1)) : ℝ) =
        Real.sin (Real.pi * (t.val : ℝ) / (q : ℝ)) := by
      unfold sineMask
      rw [hs, hbs]
      linear_combination Real.sin (Real.pi * (t.val : ℝ) / (q : ℝ)) * hsq
    have habs_sin : |Real.sin (Real.pi * (t.val : ℝ) / (q : ℝ))| =
        Real.sin (Real.pi * (t.val : ℝ) / (q : ℝ)) := abs_of_pos hsin_pos
    have habs_sm : |sineMask q t| = Real.sin (Real.pi * (t.val : ℝ) / (q : ℝ)) := by
      unfold sineMask; rw [hs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, habs_sin]
    rw [hprod, habs_sin, habs_sm]
    exact ⟨hsin_pos.le, rfl, rfl⟩

/-- Symbolic mean `μ(M₀) = (2/π) (1 - 1/(2 M₀ + 1))` of the truncated `|sin|` Fourier minorant. -/
noncomputable def absSinMean (M₀ : ℕ) : ℝ :=
  (2 / Real.pi) * (1 - 1 / (2 * (M₀ : ℝ) + 1))

/-- Symbolic oscillatory part `A_{M₀}(θ) = (4/π) ∑_{m=1}^{M₀} cos(2 m θ) / (4 m² - 1)`. -/
noncomputable def absSinOsc (M₀ : ℕ) (θ : ℝ) : ℝ :=
  (4 / Real.pi) * ∑ m ∈ Finset.Icc 1 M₀, Real.cos (2 * (m : ℝ) * θ) / (4 * (m : ℝ) ^ 2 - 1)

/-- Truncated symbolic minorant `L_{M₀}(θ) = μ(M₀) - A_{M₀}(θ)`. -/
noncomputable def absSinMinorant (M₀ : ℕ) (θ : ℝ) : ℝ :=
  absSinMean M₀ - absSinOsc M₀ θ

private lemma sum_four_div_four_sq_sub_one_Icc (M₀ : ℕ) :
    ∑ m ∈ Finset.Icc 1 M₀, (4 : ℝ) / (4 * (m : ℝ) ^ 2 - 1) =
      2 - 2 / (2 * (M₀ : ℝ) + 1) := by
  induction M₀ with
  | zero => simp
  | succ k ih =>
    have hsp : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsp, Finset.sum_insert (by simp), ih]
    have h1 : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
    have h2 : 2 * ((k : ℝ) + 1) + 1 ≠ 0 := by positivity
    have h3 : 4 * ((k : ℝ) + 1) ^ 2 - 1 ≠ 0 := by
      have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith
    push_cast
    field_simp [h1, h2, h3]
    ring

lemma absSinMean_pos {M₀ : ℕ} (hM : 1 ≤ M₀) : 0 < absSinMean M₀ := by
  unfold absSinMean
  have h1 : 1 < 2 * (M₀ : ℝ) + 1 := by
    have : (1 : ℝ) ≤ (M₀ : ℝ) := Nat.one_le_cast.mpr hM
    linarith
  have hlt : 1 / (2 * (M₀ : ℝ) + 1) < 1 := (div_lt_one (by linarith)).mpr h1
  exact mul_pos (div_pos two_pos Real.pi_pos) (sub_pos.mpr hlt)

lemma absSinOsc_zero (M₀ : ℕ) : absSinOsc M₀ 0 = absSinMean M₀ := by
  unfold absSinOsc absSinMean
  have hrew : (4 / Real.pi) * ∑ m ∈ Finset.Icc 1 M₀,
        Real.cos (2 * (m : ℝ) * 0) / (4 * (m : ℝ) ^ 2 - 1) =
      (1 / Real.pi) * ∑ m ∈ Finset.Icc 1 M₀, (4 : ℝ) / (4 * (m : ℝ) ^ 2 - 1) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => by simp only [mul_zero, Real.cos_zero]; ring
  rw [hrew, sum_four_div_four_sq_sub_one_Icc]
  ring

lemma absSinMinorant_bounds (M₀ : ℕ) (θ : ℝ) :
    0 ≤ absSinMinorant M₀ θ ∧ absSinMinorant M₀ θ ≤ |Real.sin θ| := by
  constructor
  · unfold absSinMinorant
    rw [← absSinOsc_zero M₀]
    unfold absSinOsc
    have hle : ∑ m ∈ Finset.Icc 1 M₀, Real.cos (2 * (m : ℝ) * θ) / (4 * (m : ℝ) ^ 2 - 1) ≤
        ∑ m ∈ Finset.Icc 1 M₀, Real.cos (2 * (m : ℝ) * 0) / (4 * (m : ℝ) ^ 2 - 1) := by
      refine Finset.sum_le_sum fun m hm => ?_
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hm).1
      have hden : 0 < 4 * (m : ℝ) ^ 2 - 1 := by nlinarith
      simp only [mul_zero, Real.cos_zero]
      exact div_le_div_of_nonneg_right (Real.cos_le_one _) hden.le
    have h4pi : 0 ≤ 4 / Real.pi := by positivity
    nlinarith
  · have htr := (abs_le.mp (abs_sin_fourier_trunc_le θ M₀)).1
    unfold absSinMinorant absSinMean absSinOsc
    have heq : (2 / Real.pi) * (1 - 1 / (2 * (M₀ : ℝ) + 1)) =
        2 / Real.pi - (2 / Real.pi) / (2 * (M₀ : ℝ) + 1) := by ring
    linarith

/-! ### 1C. Exact `oddParitySign` DFT & Sharp `L¹` Bound (`≤ (2/π) ln p + 1`) -/

/-- Odd parity sign function on `ZMod q`: `0` at `t = 0`, `(-1)^(t.val)` on `1 ≤ t < q`. -/
def oddParitySign (q : ℕ) (t : ZMod q) : ℝ :=
  if t = 0 then 0 else (-1 : ℝ) ^ t.val

/-- Exact DFT of `oddParitySign q` for ANY odd `q ≥ 3`:
`∑ t : ZMod q, oddParitySign q t * e_q(α t) = (-I) * tan(π * α.val / q)`. -/
theorem oddParitySign_dft_exact {q : ℕ} [NeZero q] (hq_odd : Odd q) (hq3 : 3 ≤ q) (α : ZMod q) :
    ∑ t : ZMod q, (oddParitySign q t : ℂ) * (ZMod.stdAddChar (α * t) : ℂ) =
      (-Complex.I) * ((Real.sin (Real.pi * (α.val : ℝ) / (q : ℝ)) /
        Real.cos (Real.pi * (α.val : ℝ) / (q : ℝ)) : ℝ) : ℂ) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  set θ : ℝ := Real.pi * (α.val : ℝ) / (q : ℝ)
  set z : ℂ := (-1 : ℂ) * (ZMod.stdAddChar α : ℂ)
  have hsum_range : ∑ t : ZMod q, (oddParitySign q t : ℂ) * (ZMod.stdAddChar (α * t) : ℂ) =
      (∑ m ∈ Finset.range q, z ^ m) - 1 := by
    have hbij : ∑ t : ZMod q, (oddParitySign q t : ℂ) * (ZMod.stdAddChar (α * t) : ℂ) =
        ∑ m ∈ Finset.range q, (oddParitySign q (m : ZMod q) : ℂ) * (ZMod.stdAddChar (α * (m : ZMod q)) : ℂ) :=
      Finset.sum_nbij (fun t : ZMod q => t.val)
        (fun t _ => Finset.mem_range.mpr t.val_lt)
        (fun _ _ _ _ h => ZMod.val_injective q h)
        (fun m hm => ⟨(m : ZMod q), Finset.mem_coe.mpr (Finset.mem_univ _),
          ZMod.val_natCast_of_lt (Finset.mem_range.mp hm)⟩)
        (fun t _ => by simp)
    rw [hbij]
    have hsp : Finset.range q = insert 0 (Finset.Ico 1 q) := by
      ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsp, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have h0 : (oddParitySign q (0 : ZMod q) : ℂ) = 0 := by simp [oddParitySign]
    rw [Nat.cast_zero, h0, zero_mul, zero_add, pow_zero]
    have hmatch : ∑ m ∈ Finset.Ico 1 q, (oddParitySign q (m : ZMod q) : ℂ) * (ZMod.stdAddChar (α * (m : ZMod q)) : ℂ) =
        ∑ m ∈ Finset.Ico 1 q, z ^ m := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm' := Finset.mem_Ico.mp hm
      have hne0 : (m : ZMod q) ≠ 0 := fun h0 => by
        have hv := ZMod.val_natCast_of_lt hm'.2; rw [h0, ZMod.val_zero] at hv; omega
      have hv : ((m : ZMod q)).val = m := ZMod.val_natCast_of_lt hm'.2
      have hch : (ZMod.stdAddChar (α * (m : ZMod q)) : ℂ) = (ZMod.stdAddChar α : ℂ) ^ m := by
        rw [mul_comm, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
      dsimp only [oddParitySign, z]
      rw [ite_eq_right hne0, hv, hch, mul_pow]; push_cast; rfl
    rw [hmatch]; ring
  have hz_pow : z ^ q = -1 := by
    dsimp only [z]; rw [mul_pow, Odd.neg_one_pow hq_odd]
    have hchq : (ZMod.stdAddChar α : ℂ) ^ q = 1 := by
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul, AddChar.map_zero_eq_one]
    rw [hchq, mul_one]
  have hz_exp : z = -Complex.exp ((2 * (θ : ℂ)) * Complex.I) := by
    dsimp only [z]
    have hα : α = ((α.val : ℕ) : ZMod q) := (ZMod.natCast_zmod_val α).symm
    rw [hα, local_stdAddChar_natCast_eq_exp, neg_one_mul]
    congr 2; dsimp only [θ]; push_cast; ring
  have hcos_ne : Real.cos θ ≠ 0 := by
    intro h0
    rw [Real.cos_eq_zero_iff] at h0
    rcases h0 with ⟨k, hk⟩
    have hmul : (α.val : ℝ) = (k : ℝ) * (q : ℝ) + (q : ℝ) / 2 := by
      dsimp only [θ] at hk
      have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
      have h1 : (α.val : ℝ) / (q : ℝ) = (k : ℝ) + 1 / 2 :=
        mul_left_cancel₀ hpi_ne (show Real.pi * ((α.val : ℝ) / (q : ℝ)) = Real.pi * ((k : ℝ) + 1 / 2) by
          calc Real.pi * ((α.val : ℝ) / (q : ℝ)) = Real.pi * (α.val : ℝ) / (q : ℝ) := by ring
            _ = (2 * (k : ℝ) + 1) * Real.pi / 2 := hk
            _ = Real.pi * ((k : ℝ) + 1 / 2) := by ring)
      field_simp [hq_pos.ne'] at h1 ⊢; linarith
    have hint : (2 * (α.val : ℤ)) = (2 * k + 1) * (q : ℤ) := by
      have hR : ((2 * (α.val : ℤ) : ℤ) : ℝ) = (((2 * k + 1) * (q : ℤ) : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast hR
    have hodd_q : Odd (q : ℤ) := by rcases hq_odd with ⟨m, rfl⟩; exact ⟨m, by push_cast; ring⟩
    rcases (odd_two_mul_add_one k).mul hodd_q with ⟨r, hr⟩
    omega
  have h1mz_eq : (1 : ℂ) - z = Complex.exp ((θ : ℂ) * Complex.I) * ((2 * Real.cos θ : ℝ) : ℂ) := by
    rw [hz_exp]
    have hexp2 : Complex.exp ((2 * (θ : ℂ)) * Complex.I) =
        Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; ring
    have hexp0 : Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-(θ : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add]; simp
    have hcosC : ((2 * Real.cos θ : ℝ) : ℂ) =
        Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-(θ : ℂ) * Complex.I) := by
      rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos]; ring
    rw [hcosC, mul_add, hexp0, hexp2]; ring
  have h1pz_eq : (1 : ℂ) + z = Complex.exp ((θ : ℂ) * Complex.I) * ((-2 * Real.sin θ : ℝ) : ℂ) * Complex.I := by
    rw [hz_exp]
    have hexp2 : Complex.exp ((2 * (θ : ℂ)) * Complex.I) =
        Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; ring
    have hexp0 : Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-(θ : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add]; simp
    have hsinC : ((-2 * Real.sin θ : ℝ) : ℂ) * Complex.I =
        Complex.exp (-(θ : ℂ) * Complex.I) - Complex.exp ((θ : ℂ) * Complex.I) := by
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      rw [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.ofReal_sin, Complex.sin]
      linear_combination -(Complex.exp (-(θ : ℂ) * Complex.I) - Complex.exp ((θ : ℂ) * Complex.I)) * hI2
    rw [mul_assoc (Complex.exp ((θ : ℂ) * Complex.I)), hsinC, mul_sub, hexp0, hexp2]; ring
  have h1mz_ne : (1 : ℂ) - z ≠ 0 := by
    rw [h1mz_eq]; apply mul_ne_zero (Complex.exp_ne_zero _)
    exact_mod_cast (mul_ne_zero two_ne_zero hcos_ne)
  have hgeom : (∑ m ∈ Finset.range q, z ^ m) - 1 = ((1 : ℂ) + z) / ((1 : ℂ) - z) := by
    have hg := geom_sum_mul_neg z q
    rw [hz_pow] at hg
    have hsum_val : ∑ m ∈ Finset.range q, z ^ m = 2 / ((1 : ℂ) - z) := by
      rw [eq_div_iff h1mz_ne]; linear_combination hg
    rw [hsum_val]; field_simp [h1mz_ne]; ring
  rw [hsum_range, hgeom, h1pz_eq, h1mz_eq]
  have hexp_ne : Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have hcos_neC : (Real.cos θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos_ne
  push_cast; field_simp [hexp_ne, hcos_neC]

private lemma two_div_odd_le_log_ratio (r : ℕ) (hr : 1 ≤ r) :
    2 / (2 * (r : ℝ) + 1) ≤ Real.log ((r : ℝ) + 1) - Real.log (r : ℝ) := by
  have hmono : MonotoneOn (fun t : ℝ => Real.log (1 + t) - Real.log (1 - t) - 2 * t) (Set.Ico 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
    · intro t ht
      have h1 : ContinuousAt (fun s : ℝ => Real.log (1 + s)) t :=
        ContinuousAt.log (continuousAt_const.add continuousAt_id) (by linarith [ht.1])
      have h2 : ContinuousAt (fun s : ℝ => Real.log (1 - s)) t :=
        ContinuousAt.log (continuousAt_const.sub continuousAt_id) (by linarith [ht.2])
      exact ((h1.sub h2).sub (continuousAt_const.mul continuousAt_id)).continuousWithinAt
    · intro t ht
      rw [interior_Ico] at ht
      have h1 : DifferentiableAt ℝ (fun s => Real.log (1 + s)) t :=
        ((differentiableAt_const (1 : ℝ)).add differentiableAt_id).log (by change 1 + t ≠ 0; linarith [ht.1])
      have h2 : DifferentiableAt ℝ (fun s => Real.log (1 - s)) t :=
        ((differentiableAt_const (1 : ℝ)).sub differentiableAt_id).log (by change 1 - t ≠ 0; linarith [ht.2])
      exact ((h1.sub h2).sub ((differentiableAt_const (2 : ℝ)).mul differentiableAt_id)).differentiableWithinAt
    · intro t ht
      rw [interior_Ico] at ht
      have ht1 : 0 < 1 + t := by linarith [ht.1]
      have ht2 : 0 < 1 - t := by linarith [ht.2]
      have hd1 : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + t)) t := by
        simpa using ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).log ht1.ne'
      have hd2 : HasDerivAt (fun s : ℝ => Real.log (1 - s)) (-1 / (1 - t)) t := by
        simpa [neg_div] using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).log ht2.ne'
      have hd3 : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
        simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
      have htot : HasDerivAt (fun s : ℝ => Real.log (1 + s) - Real.log (1 - s) - 2 * s)
          (1 / (1 + t) - -1 / (1 - t) - 2) t := (hd1.sub hd2).sub hd3
      rw [htot.deriv]
      have hval : 1 / (1 + t) - -1 / (1 - t) - 2 = 2 * t ^ 2 / ((1 + t) * (1 - t)) := by
        field_simp [ht1.ne', ht2.ne']; ring
      rw [hval]; positivity
  set t : ℝ := 1 / (2 * (r : ℝ) + 1)
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have ht_mem : t ∈ Set.Ico (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    dsimp [t]; rw [div_lt_one (by linarith)]; linarith
  have hge := hmono ⟨le_rfl, zero_lt_one⟩ ht_mem ht_mem.1
  simp only [add_zero, sub_zero, Real.log_one, mul_zero] at hge
  have hrat : (1 + t) / (1 - t) = ((r : ℝ) + 1) / (r : ℝ) := by
    dsimp [t]; field_simp [show (2 * (r : ℝ) + 1) ≠ 0 by linarith, hr_pos.ne']; ring
  have h1pt : 0 < 1 + t := by linarith [ht_mem.1]
  have h1mt : 0 < 1 - t := by linarith [ht_mem.2]
  have hlog_eq : Real.log (1 + t) - Real.log (1 - t) = Real.log ((r : ℝ) + 1) - Real.log (r : ℝ) := by
    rw [← Real.log_div h1pt.ne' h1mt.ne', hrat, Real.log_div (by linarith) hr_pos.ne']
  rw [hlog_eq] at hge
  have h2t : 2 * t = 2 / (2 * (r : ℝ) + 1) := by dsimp [t]; ring
  linarith

private lemma sum_inv_odd_range_le (M : ℕ) (hM : 1 ≤ M) :
    ∑ r ∈ Finset.range M, 1 / (2 * (r : ℝ) + 1) ≤ 1 + (1 / 2 : ℝ) * Real.log (M : ℝ) := by
  have hsplit : Finset.range M = Finset.range 1 ∪ Finset.Ico 1 M := by
    ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range 1) (Finset.Ico 1 M) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have h0 : ∑ r ∈ Finset.range 1, 1 / (2 * (r : ℝ) + 1) = 1 := by simp
  have h1 : 2 * ∑ r ∈ Finset.Ico 1 M, 1 / (2 * (r : ℝ) + 1) ≤
      ∑ r ∈ Finset.Ico 1 M, (Real.log (((r + 1 : ℕ) : ℝ)) - Real.log (r : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r hr => ?_
    have h := two_div_odd_le_log_ratio r (Finset.mem_Ico.mp hr).1
    have hrew : 2 * (1 / (2 * (r : ℝ) + 1)) = 2 / (2 * (r : ℝ) + 1) := by ring
    push_cast; linarith
  have htel : ∑ r ∈ Finset.Ico 1 M, (Real.log (((r + 1 : ℕ) : ℝ)) - Real.log (r : ℝ)) =
      Real.log (M : ℝ) - Real.log ((1 : ℕ) : ℝ) := by
    simpa using Finset.sum_Ico_sub (fun r : ℕ => Real.log (r : ℝ)) hM
  rw [h0]; simp only [Nat.cast_one, Real.log_one, sub_zero] at htel; linarith

private lemma cot_le_inv {x : ℝ} (hx0 : 0 < x) (hxpi : x < Real.pi / 2) :
    Real.cos x / Real.sin x ≤ 1 / x := by
  have hsin_pos : 0 < Real.sin x :=
    Real.sin_pos_of_pos_of_lt_pi hx0 (lt_trans hxpi (by linarith [Real.pi_pos]))
  have hcos_pos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith, hxpi⟩
  have hmono : MonotoneOn (fun t : ℝ => Real.sin t - t * Real.cos t) (Set.Icc 0 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
    · exact (Real.continuous_sin.sub (continuous_id.mul Real.continuous_cos)).continuousOn
    · exact (Real.differentiable_sin.sub (differentiable_id.mul Real.differentiable_cos)).differentiableOn
    · intro t ht
      rw [interior_Icc] at ht
      have hd : HasDerivAt (fun s : ℝ => Real.sin s - s * Real.cos s) (t * Real.sin t) t := by
        have h1 := Real.hasDerivAt_sin t
        have h2 := (hasDerivAt_id' t).mul (Real.hasDerivAt_cos t)
        have hsub : HasDerivAt (fun s : ℝ => Real.sin s - s * Real.cos s)
            (Real.cos t - (1 * Real.cos t + t * -Real.sin t)) t := h1.sub h2
        exact hsub.congr_deriv (by ring)
      rw [hd.deriv]
      have ht_sin : 0 ≤ Real.sin t :=
        Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le (by linarith [ht.2, Real.pi_pos])
      exact mul_nonneg ht.1.le ht_sin
  have hge := hmono ⟨le_rfl, hx0.le⟩ ⟨hx0.le, le_rfl⟩ hx0.le
  simp only [Real.sin_zero, zero_mul, sub_zero] at hge
  rw [div_le_div_iff₀ hsin_pos hx0]
  linarith

/-- **Sharp Fourier `L¹` Norm of `oddParitySign q` (`≤ (2/π) ln q + 1`, 100% Unconditional):**
For EVERY odd `q ≥ 3`:
`∑ ξ : ZMod q, ‖zmodNormFourier (oddParitySign q) ξ‖ ≤ (2 / π) ln q + 1`! -/
theorem oddParitySign_fourier_L1_le {q : ℕ} [NeZero q] (hq_odd : Odd q) (hq3 : 3 ≤ q) :
    ∑ ξ : ZMod q, ‖zmodNormFourier (fun t : ZMod q => (oddParitySign q t : ℂ)) ξ‖ ≤
      (2 / Real.pi) * Real.log (q : ℝ) + 1 := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  set h : ℕ := (q - 1) / 2
  have hh1 : 1 ≤ h := by omega
  have h2h : 2 * h + 1 = q := by rcases hq_odd with ⟨m, rfl⟩; omega
  have hterm : ∀ ξ : ZMod q,
      ‖zmodNormFourier (fun t : ZMod q => (oddParitySign q t : ℂ)) ξ‖ =
        (q : ℝ)⁻¹ * |Real.sin (Real.pi * (ξ.val : ℝ) / (q : ℝ)) /
          Real.cos (Real.pi * (ξ.val : ℝ) / (q : ℝ))| := fun ξ => by
    unfold zmodNormFourier zmodFourier
    rw [oddParitySign_dft_exact hq_odd hq3 ξ, norm_mul, norm_inv, Complex.norm_natCast,
      norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  simp_rw [hterm, ← Finset.mul_sum]
  have hbij : ∑ ξ : ZMod q, |Real.sin (Real.pi * (ξ.val : ℝ) / (q : ℝ)) /
        Real.cos (Real.pi * (ξ.val : ℝ) / (q : ℝ))| =
      ∑ m ∈ Finset.Icc 1 (q - 1), |Real.sin (Real.pi * (m : ℝ) / (q : ℝ)) /
        Real.cos (Real.pi * (m : ℝ) / (q : ℝ))| := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod q))]
    have h0 : |Real.sin (Real.pi * ((0 : ZMod q).val : ℝ) / (q : ℝ)) /
        Real.cos (Real.pi * ((0 : ZMod q).val : ℝ) / (q : ℝ))| = 0 := by simp
    rw [h0, zero_add]
    refine Finset.sum_nbij (fun ξ : ZMod q => ξ.val)
      (fun ξ hξ => Finset.mem_Icc.mpr
        ⟨ZMod.val_pos.mpr (Finset.ne_of_mem_erase hξ), by have := ξ.val_lt; omega⟩)
      (fun _ _ _ _ heq => ZMod.val_injective q heq)
      (fun m hm => by
        have hm' := Finset.mem_Icc.mp hm
        refine ⟨(m : ZMod q), Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun h0 => ?_, Finset.mem_univ _⟩),
          ZMod.val_natCast_of_lt (by omega)⟩
        have hv := ZMod.val_natCast_of_lt (by omega : m < q)
        rw [h0, ZMod.val_zero] at hv; omega)
      (fun _ _ => rfl)
  rw [hbij]
  have hfold : ∑ m ∈ Finset.Icc 1 (q - 1), |Real.sin (Real.pi * (m : ℝ) / (q : ℝ)) /
        Real.cos (Real.pi * (m : ℝ) / (q : ℝ))| =
      2 * ∑ r ∈ Finset.range h,
        Real.cos (Real.pi * (2 * (r : ℝ) + 1) / (2 * (q : ℝ))) /
        Real.sin (Real.pi * (2 * (r : ℝ) + 1) / (2 * (q : ℝ))) := by
    have hsplit : Finset.Icc 1 (q - 1) = Finset.Icc 1 h ∪ (Finset.Icc 1 h).image (fun m => q - m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
      constructor
      · intro ⟨h1, h2⟩; by_cases hx : x ≤ h
        · left; exact ⟨h1, hx⟩
        · right; exact ⟨q - x, ⟨by omega, by omega⟩, by omega⟩
      · rintro (⟨h1, h2⟩ | ⟨m, ⟨hm1, hm2⟩, rfl⟩) <;> omega
    have hdisj : Disjoint (Finset.Icc 1 h) ((Finset.Icc 1 h).image (fun m => q - m)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_image.mp hx2 with ⟨m, hm, rfl⟩
      have := Finset.mem_Icc.mp hx1; have := Finset.mem_Icc.mp hm; omega
    have hinj : Set.InjOn (fun m : ℕ => q - m) (Finset.Icc 1 h : Set ℕ) := by
      intro a ha b hb hab; dsimp only at hab
      have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega
    rw [hsplit, Finset.sum_union hdisj, Finset.sum_image hinj]
    have hsym : ∑ m ∈ Finset.Icc 1 h, |Real.sin (Real.pi * ((q - m : ℕ) : ℝ) / (q : ℝ)) /
          Real.cos (Real.pi * ((q - m : ℕ) : ℝ) / (q : ℝ))| =
        ∑ m ∈ Finset.Icc 1 h, |Real.sin (Real.pi * (m : ℝ) / (q : ℝ)) /
          Real.cos (Real.pi * (m : ℝ) / (q : ℝ))| := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm' := Finset.mem_Icc.mp hm
      have hang : Real.pi * ((q - m : ℕ) : ℝ) / (q : ℝ) = Real.pi - Real.pi * (m : ℝ) / (q : ℝ) := by
        rw [Nat.cast_sub (by omega : m ≤ q)]; field_simp [hq_pos.ne']
      rw [hang, Real.sin_pi_sub, Real.cos_pi_sub, div_neg, abs_neg]
    rw [hsym, ← two_mul]
    congr 1
    refine Finset.sum_nbij (fun m => h - m)
      (fun m hm => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hm; omega))
      (fun a ha b hb hab => by
        simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; dsimp only at hab; omega)
      (fun r hr => by
        have hrh : r < h := Finset.mem_range.mp hr
        exact ⟨h - r, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by dsimp; omega⟩)
      (fun m hm => by
        have hm' := Finset.mem_Icc.mp hm
        have hx0 : 0 < Real.pi * (2 * ((h - m : ℕ) : ℝ) + 1) / (2 * (q : ℝ)) := by positivity
        have hxlt : Real.pi * (2 * ((h - m : ℕ) : ℝ) + 1) / (2 * (q : ℝ)) < Real.pi / 2 := by
          rw [div_lt_div_iff₀ (by positivity) two_pos]
          have hlt : 2 * ((h - m : ℕ) : ℝ) + 1 < (q : ℝ) := by exact_mod_cast (show 2 * (h - m) + 1 < q by omega)
          nlinarith [Real.pi_pos]
        have hang : Real.pi * (m : ℝ) / (q : ℝ) =
            Real.pi / 2 - Real.pi * (2 * ((h - m : ℕ) : ℝ) + 1) / (2 * (q : ℝ)) := by
          have hsub : ((h - m : ℕ) : ℝ) = (h : ℝ) - (m : ℝ) := Nat.cast_sub hm'.2
          have h2hR : 2 * (h : ℝ) + 1 = (q : ℝ) := by exact_mod_cast h2h
          rw [hsub]; field_simp [hq_pos.ne']; linarith
        rw [hang, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
        have hsin_pos : 0 < Real.sin (Real.pi * (2 * ((h - m : ℕ) : ℝ) + 1) / (2 * (q : ℝ))) :=
          Real.sin_pos_of_pos_of_lt_pi hx0 (lt_trans hxlt (by linarith [Real.pi_pos]))
        have hcos_pos : 0 < Real.cos (Real.pi * (2 * ((h - m : ℕ) : ℝ) + 1) / (2 * (q : ℝ))) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith, hxlt⟩
        exact abs_of_pos (div_pos hcos_pos hsin_pos))
  rw [hfold]
  have hpoint : ∑ r ∈ Finset.range h,
      Real.cos (Real.pi * (2 * (r : ℝ) + 1) / (2 * (q : ℝ))) /
      Real.sin (Real.pi * (2 * (r : ℝ) + 1) / (2 * (q : ℝ))) ≤
      (2 * (q : ℝ) / Real.pi) * ∑ r ∈ Finset.range h, 1 / (2 * (r : ℝ) + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r hr => ?_
    have hrh : r < h := Finset.mem_range.mp hr
    have hx0 : 0 < Real.pi * (2 * (r : ℝ) + 1) / (2 * (q : ℝ)) := by positivity
    have hxlt : Real.pi * (2 * (r : ℝ) + 1) / (2 * (q : ℝ)) < Real.pi / 2 := by
      rw [div_lt_div_iff₀ (by positivity) two_pos]
      have hlt : 2 * (r : ℝ) + 1 < (q : ℝ) := by exact_mod_cast (show 2 * r + 1 < q by omega)
      nlinarith [Real.pi_pos]
    have hcot := cot_le_inv hx0 hxlt
    have hrew : 1 / (Real.pi * (2 * (r : ℝ) + 1) / (2 * (q : ℝ))) =
        (2 * (q : ℝ) / Real.pi) * (1 / (2 * (r : ℝ) + 1)) := by
      field_simp [hq_pos.ne', Real.pi_pos.ne', show (2 * (r : ℝ) + 1) ≠ 0 by positivity]
    rwa [hrew] at hcot
  have hodd := sum_inv_odd_range_le h hh1
  have hlog_h : Real.log (h : ℝ) ≤ Real.log (q : ℝ) - Real.log 2 := by
    rw [← Real.log_div hq_pos.ne' (by norm_num : (2 : ℝ) ≠ 0)]
    apply Real.log_le_log (Nat.cast_pos.mpr hh1)
    have : (2 : ℝ) * (h : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 2 * h ≤ q by omega)
    linarith
  have hconst : (4 / Real.pi) * (1 - (1 / 2 : ℝ) * Real.log 2) ≤ 1 := by
    have hpi_gt : (3.14 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
    have hlog2_gt : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hnn : 0 ≤ 1 - (1 / 2 : ℝ) * Real.log 2 := by linarith [Real.log_two_lt_d9]
    have hdiv : 4 / Real.pi ≤ 4 / 3.14 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi_gt.le
    nlinarith
  have h4pi_nn : 0 ≤ 4 / Real.pi := by positivity
  calc (q : ℝ)⁻¹ * (2 * ∑ r ∈ Finset.range h,
          Real.cos (Real.pi * (2 * (r : ℝ) + 1) / (2 * (q : ℝ))) /
          Real.sin (Real.pi * (2 * (r : ℝ) + 1) / (2 * (q : ℝ))))
      ≤ (q : ℝ)⁻¹ * (2 * ((2 * (q : ℝ) / Real.pi) * ∑ r ∈ Finset.range h, 1 / (2 * (r : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpoint (by norm_num)) (inv_nonneg.mpr hq_pos.le)
    _ = (4 / Real.pi) * ∑ r ∈ Finset.range h, 1 / (2 * (r : ℝ) + 1) := by field_simp [hq_pos.ne']; ring
    _ ≤ (4 / Real.pi) * (1 + (1 / 2 : ℝ) * Real.log (h : ℝ)) := mul_le_mul_of_nonneg_left hodd h4pi_nn
    _ ≤ (4 / Real.pi) * (1 + (1 / 2 : ℝ) * (Real.log (q : ℝ) - Real.log 2)) :=
        mul_le_mul_of_nonneg_left (by linarith) h4pi_nn
    _ = (2 / Real.pi) * Real.log (q : ℝ) + (4 / Real.pi) * (1 - (1 / 2 : ℝ) * Real.log 2) := by ring
    _ ≤ (2 / Real.pi) * Real.log (q : ℝ) + 1 := by linarith

/-! ### 1D. Sharp Dyadic `stairConst (2^b)` & Exact Muroga Certificates (`56`, `101`, `102`) -/

private lemma inv_sin_le_inv_add_two_sevenths {x : ℝ} (hx0 : 0 < x) (hxpi : x ≤ Real.pi / 2) :
    1 / Real.sin x ≤ 1 / x + (2 / 7 : ℝ) * x := by
  have hsin_pos : 0 < Real.sin x :=
    Real.sin_pos_of_pos_of_lt_pi hx0 (lt_of_le_of_lt hxpi (by linarith [Real.pi_pos]))
  have hsin_ge : x - x ^ 3 / 6 ≤ Real.sin x := by
    have h := Real.abs_sub_sin_le x
    rw [abs_of_nonneg hx0.le, abs_le] at h; linarith
  have hpi_lt : Real.pi < 3.15 := by linarith [Real.pi_lt_d4]
  have hx_le : x ≤ 1.575 := by linarith
  have h2x2 : 2 * x ^ 2 ≤ 5 := by nlinarith
  have hfac_ge : x ≤ (1 + (2 / 7 : ℝ) * x ^ 2) * (x - x ^ 3 / 6) := by
    have hdiff : (1 + (2 / 7 : ℝ) * x ^ 2) * (x - x ^ 3 / 6) - x =
        (1 / 42 : ℝ) * x ^ 3 * (5 - 2 * x ^ 2) := by ring
    have hnn : 0 ≤ (1 / 42 : ℝ) * x ^ 3 * (5 - 2 * x ^ 2) := by
      have : 0 ≤ x ^ 3 := by positivity
      nlinarith
    linarith
  have hprod : x ≤ (1 + (2 / 7 : ℝ) * x ^ 2) * Real.sin x :=
    hfac_ge.trans (mul_le_mul_of_nonneg_left hsin_ge (by positivity))
  rw [div_le_iff₀ hsin_pos]
  have hrew : (1 / x + (2 / 7 : ℝ) * x) * Real.sin x = ((1 + (2 / 7 : ℝ) * x ^ 2) * Real.sin x) / x := by
    field_simp [hx0.ne']
  rw [hrew, one_le_div hx0]
  exact hprod

private lemma sum_odd_range_eq_sq (k : ℕ) :
    ∑ r ∈ Finset.range k, (2 * (r : ℝ) + 1) = (k : ℝ) ^ 2 := by
  induction k with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- Sharp dyadic staircase bound `stairConst (2^b) ≤ (4 / π) * (1 + ((b - 1) / 2) * ln 2) + π / 14`. -/
theorem stairConst_two_pow_sharp {b : ℕ} (hb : 1 ≤ b) :
    stairConst (2 ^ b) ≤
      (4 / Real.pi) * (1 + (1 / 2 : ℝ) * ((b - 1 : ℕ) : ℝ) * Real.log 2) + Real.pi / 14 := by
  set k : ℕ := 2 ^ (b - 1)
  have hk1 : 1 ≤ k := Nat.one_le_two_pow
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have h2k : 2 ^ b = 2 * k := by
    dsimp only [k]; conv_lhs => rw [show b = (b - 1) + 1 by omega, pow_succ']
  rw [h2k]
  have hsym : ∑ r ∈ Finset.range (2 * k),
        1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * ((2 * k : ℕ) : ℝ))) =
      2 * ∑ r ∈ Finset.range k,
        1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (4 * (k : ℝ))) := by
    have h2kR : 2 * ((2 * k : ℕ) : ℝ) = 4 * (k : ℝ) := by push_cast; ring
    simp_rw [h2kR]
    rw [show 2 * k = k + k by omega, Finset.sum_range_add,
        two_mul (∑ r ∈ Finset.range k, 1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (4 * (k : ℝ))))]
    congr 1
    rw [← Finset.sum_range_reflect (fun r : ℕ => 1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (4 * (k : ℝ)))) k]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrk : r < k := Finset.mem_range.mp hr
    congr 1
    have hsub : ((k - 1 - r : ℕ) : ℝ) = (k : ℝ) - 1 - (r : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    have hang : (2 * ((k + r : ℕ) : ℝ) + 1) * Real.pi / (4 * (k : ℝ)) =
        Real.pi - (2 * ((k - 1 - r : ℕ) : ℝ) + 1) * Real.pi / (4 * (k : ℝ)) := by
      rw [hsub]; push_cast; field_simp [hk_pos.ne']; ring
    rw [hang, Real.sin_pi_sub]
  unfold stairConst
  rw [hsym]
  have hpref : (1 / ((2 * k : ℕ) : ℝ)) * (2 * ∑ r ∈ Finset.range k,
      1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (4 * (k : ℝ)))) =
      (1 / (k : ℝ)) * ∑ r ∈ Finset.range k,
        1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (4 * (k : ℝ))) := by
    set S := ∑ r ∈ Finset.range k, 1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (4 * (k : ℝ)))
    push_cast; field_simp [hk_pos.ne']
  rw [hpref]
  have hpoint : ∑ r ∈ Finset.range k,
      1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (4 * (k : ℝ))) ≤
      ∑ r ∈ Finset.range k,
        (4 * (k : ℝ) / ((2 * (r : ℝ) + 1) * Real.pi) +
          (2 / 7 : ℝ) * ((2 * (r : ℝ) + 1) * Real.pi / (4 * (k : ℝ)))) := by
    refine Finset.sum_le_sum fun r hr => ?_
    have hrk : r < k := Finset.mem_range.mp hr
    have hx0 : 0 < (2 * (r : ℝ) + 1) * Real.pi / (4 * (k : ℝ)) := by positivity
    have hxpi : (2 * (r : ℝ) + 1) * Real.pi / (4 * (k : ℝ)) ≤ Real.pi / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h2r : (2 * (r : ℝ) + 1) ≤ 2 * (k : ℝ) := by exact_mod_cast (show 2 * r + 1 ≤ 2 * k by omega)
      nlinarith [Real.pi_pos]
    have h := inv_sin_le_inv_add_two_sevenths hx0 hxpi
    have hinv : 1 / ((2 * (r : ℝ) + 1) * Real.pi / (4 * (k : ℝ))) =
        4 * (k : ℝ) / ((2 * (r : ℝ) + 1) * Real.pi) := by
      field_simp [hk_pos.ne', Real.pi_pos.ne']
    rwa [hinv] at h
  have hcalc : (1 / (k : ℝ)) * ∑ r ∈ Finset.range k,
        (4 * (k : ℝ) / ((2 * (r : ℝ) + 1) * Real.pi) +
          (2 / 7 : ℝ) * ((2 * (r : ℝ) + 1) * Real.pi / (4 * (k : ℝ)))) =
      (4 / Real.pi) * (∑ r ∈ Finset.range k, 1 / (2 * (r : ℝ) + 1)) + Real.pi / 14 := by
    rw [Finset.sum_add_distrib, mul_add]
    congr 1
    · rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by field_simp [hk_pos.ne', Real.pi_pos.ne']
    · have h2 : (∑ r ∈ Finset.range k,
          (2 / 7 : ℝ) * ((2 * (r : ℝ) + 1) * Real.pi / (4 * (k : ℝ)))) =
          ((2 / 7 : ℝ) * (Real.pi / (4 * (k : ℝ)))) * ∑ r ∈ Finset.range k, (2 * (r : ℝ) + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by ring
      rw [h2, sum_odd_range_eq_sq k]; field_simp [hk_pos.ne']; ring
  have hlog : Real.log (k : ℝ) = ((b - 1 : ℕ) : ℝ) * Real.log 2 := by
    dsimp only [k]; push_cast; rw [Real.log_pow]
  have hodd := sum_inv_odd_range_le k hk1
  rw [hlog] at hodd
  have h4pi : 0 ≤ 4 / Real.pi := by positivity
  calc (1 / (k : ℝ)) * ∑ r ∈ Finset.range k,
          1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (4 * (k : ℝ)))
      ≤ (1 / (k : ℝ)) * ∑ r ∈ Finset.range k,
          (4 * (k : ℝ) / ((2 * (r : ℝ) + 1) * Real.pi) +
            (2 / 7 : ℝ) * ((2 * (r : ℝ) + 1) * Real.pi / (4 * (k : ℝ)))) :=
        mul_le_mul_of_nonneg_left hpoint (by positivity)
    _ = (4 / Real.pi) * (∑ r ∈ Finset.range k, 1 / (2 * (r : ℝ) + 1)) + Real.pi / 14 := hcalc
    _ ≤ (4 / Real.pi) * (1 + (1 / 2 : ℝ) * ((b - 1 : ℕ) : ℝ) * Real.log 2) + Real.pi / 14 := by
        nlinarith

/-- Kernel-certified Muroga weight-bound thresholds for Track 22 (zero `Nat.sqrt` reduction!):
- `murogaWeightBound 56 < 2 ^ 117` (certifies **`THR_s ∘ THR ≥ 57`** on Bitcoin `secp256k1`!),
- `murogaWeightBound 101 < 2 ^ 248` (certifies **`THR_s ∘ THR ≥ 102`** on `NIST P-521` `y_parity`!),
- `murogaWeightBound 102 < 9 * 2 ^ 246` (certifies **`THR_s ∘ THR ≥ 103`** on `NIST P-521` `x_lsb`!). -/
theorem murogaWeightBound_track22_certs :
    murogaWeightBound 56 < 2 ^ 117 ∧
    murogaWeightBound 101 < 2 ^ 248 ∧
    murogaWeightBound 102 < 9 * 2 ^ 246 := by
  refine ⟨?_, ?_, ?_⟩
  · exact lt_of_le_of_lt
      (murogaWeightBound_le_of_pow_lt (K := 1530219138803337497677950289376964)
        (B := 85692271772986899869965216205109984) (by norm_num) (by norm_num)) (by norm_num)
  · exact lt_of_le_of_lt
      (murogaWeightBound_le_of_pow_lt
        (K := 1082877170239492130108865703406564615345410545005374129691676033079871947)
        (B := 109370594194188705140995436044063026149886465045542787098859279341067066647)
        (by norm_num) (by norm_num)) (by norm_num)
  · exact lt_of_le_of_lt
      (murogaWeightBound_le_of_pow_lt
        (K := 9037691539692627577631195694524374481192759416627443734612139839682659587)
        (B := 921844537048648012918381960841486197081661460495999260930438263647631277874)
        (by norm_num) (by norm_num)) (by norm_num)

/-! ### 1E. Universal `E1`-Only Master Taproot / Key-Tweak Circuit & Sign-Rank Transfer Theorem -/

/-- **Master `E1`-Only Key-Tweak Spectral, Sign-Rank, `UPP`, `THR_W ∘ RealLTF`, & `THR_s ∘ THR`
Transfer Theorem (100% Unconditional Reduction from Any 1D Exponential-Sum Ceiling `C_E1 √p`!):**
Given ANY odd prime `p`, odd prime `n`, coordinate map `f : ZMod n → ZMod p` with `f 0 = 0`,
and uniform exponential-sum bound `∀ α : ZMod n, ∀ m : ZMod p, m ≠ 0 →
‖∑_{k ∈ Icc 1 (n-1)} e_p(m * f k) * e_n(α * k)‖ ≤ C_E1 * √p`:
for EVERY minorant truncation `1 ≤ M₀ < p` and EVERY bit-width `1 ≤ b` with `2 ^ b ≤ n`,
writing `μ := absSinMean M₀`, `B_M := C_E1 * √p`, `B_E := μ * (C_E1 * √p + 1)`,
`F_full (a c : ZMod n) := decide ((f (a + c)).val % 2 = 1)`, and
`F_cube (u v : Cube b) := F_full (cubeToZMod n b u) (cubeToZMod n b v)`:
1. Full-group `signRank`: `μ * n ≤ signRank (boolSignMatrix F_full) * (B_M + B_E)`;
2. Full-group `UPP`: `∀ P, P.Computes F_full → Nat.clog 2 (signRank (boolSignMatrix F_full)) ≤ P.depth`;
3. `Cube b` `signRank`: `μ * 2^b ≤ signRank (boolSignMatrix F_cube) * (B_M + B_E)`;
4. `Cube b` `UPP`: `∀ P, P.Computes F_cube → Nat.clog 2 (signRank (boolSignMatrix F_cube)) ≤ P.depth`;
5. `Cube b` `THR_W ∘ RealLTF`: whenever `B_M + B_E < μ * 2^b`,
   `μ * 2^b - B_E ≤ C.weightSum * (stairConst (2^b) + 1) * B_M`!
(For the direct unweighted `±1` sign-matrix spectral norm with explicit zero-count `z_cnt`,
see `taproot_direct_signMatrix_hasOpNormLe` below.) -/
theorem taproot_keyTweak_master_floors
    {p n : ℕ} [hp : Fact p.Prime] [hn : Fact n.Prime]
    (hp3 : 3 ≤ p) (_hn3 : 3 ≤ n)
    (f : ZMod n → ZMod p) (hf0 : f 0 = 0)
    {C_E1 : ℝ} (hC_nn : 0 ≤ C_E1)
    (hE1 : ∀ (α : ZMod n) (m : ZMod p), m ≠ 0 →
      ‖∑ k ∈ Finset.Icc 1 (n - 1),
          (ZMod.stdAddChar (m * f (k : ZMod n)) : ℂ) *
          (ZMod.stdAddChar (α * (k : ZMod n)) : ℂ)‖ ≤ C_E1 * Real.sqrt (p : ℝ))
    {M₀ b : ℕ} (hM₀1 : 1 ≤ M₀) (hM₀p : M₀ < p) (_hb1 : 1 ≤ b) (hbn : 2 ^ b ≤ n) :
    let μ : ℝ := absSinMean M₀
    let B_M : ℝ := C_E1 * Real.sqrt (p : ℝ)
    let B_E : ℝ := μ * (C_E1 * Real.sqrt (p : ℝ) + 1)
    let F_full : ZMod n → ZMod n → Bool := fun a c => decide ((f (a + c)).val % 2 = 1)
    let F_cube : Cube b → Cube b → Bool := fun u v => F_full (cubeToZMod n b u) (cubeToZMod n b v)
    (μ * (n : ℝ) ≤ (signRank (boolSignMatrix F_full) : ℝ) * (B_M + B_E)) ∧
    (∀ P : UPPProtocol (ZMod n) (ZMod n), P.Computes F_full →
      Nat.clog 2 (signRank (boolSignMatrix F_full)) ≤ P.depth) ∧
    (μ * ((2 : ℝ) ^ b) ≤ (signRank (boolSignMatrix F_cube) : ℝ) * (B_M + B_E)) ∧
    (∀ P : UPPProtocol (Cube b) (Cube b), P.Computes F_cube →
      Nat.clog 2 (signRank (boolSignMatrix F_cube)) ≤ P.depth) ∧
    (B_M + B_E < μ * ((2 : ℝ) ^ b) →
      ∀ {s : ℕ} (C : ThrOfLTF s (Cube b) (Cube b)),
        (∀ u v, C.eval u v = F_cube u v) →
        μ * ((2 : ℝ) ^ b) - B_E ≤
          (C.weightSum : ℝ) * (stairConst (2 ^ b) + 1) * B_M) := by
  intro μ B_M B_E F_full F_cube
  have hp_odd : Odd p := hp.out.odd_of_ne_two (by omega)
  have hμ_pos : 0 < μ := absSinMean_pos hM₀1
  have hBM_nn : 0 ≤ B_M := mul_nonneg hC_nn (Real.sqrt_nonneg _)
  have hBE_nn : 0 ≤ B_E := mul_nonneg hμ_pos.le (by positivity)
  -- Reindex `∑_{k ∈ univ.erase 0}` ↔ `∑_{k ∈ Icc 1 (n - 1)}` for `E1`.
  have hE1_erase : ∀ (α : ZMod n) (m : ZMod p), m ≠ 0 →
      ‖∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
          (ZMod.stdAddChar (m * f k) : ℂ) * (ZMod.stdAddChar (α * k) : ℂ)‖ ≤ B_M := fun α m hm => by
    have hbij : ∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
          (ZMod.stdAddChar (m * f k) : ℂ) * (ZMod.stdAddChar (α * k) : ℂ) =
        ∑ k ∈ Finset.Icc 1 (n - 1),
          (ZMod.stdAddChar (m * f (k : ZMod n)) : ℂ) * (ZMod.stdAddChar (α * (k : ZMod n)) : ℂ) :=
      Finset.sum_nbij (fun k : ZMod n => k.val)
        (fun k hk => Finset.mem_Icc.mpr ⟨ZMod.val_pos.mpr (Finset.ne_of_mem_erase hk), by have := k.val_lt; omega⟩)
        (fun _ _ _ _ heq => ZMod.val_injective n heq)
        (fun j hj => by
          have hj' := Finset.mem_Icc.mp hj
          refine ⟨(j : ZMod n), Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun h0 => ?_, Finset.mem_univ _⟩),
            ZMod.val_natCast_of_lt (by omega)⟩
          have hv := ZMod.val_natCast_of_lt (by omega : j < n)
          rw [h0, ZMod.val_zero] at hv; omega)
        (fun k _ => by simp)
    rw [hbij]; exact hE1 α m hm
  -- 1. Build weighted sine witness `M_full(a, c) = sineMask p (f (a + c))` with `‖M_full‖_op ≤ B_M`.
  let w_sin : ZMod n → ℝ := fun k => sineMask p (f k)
  let M_full : Matrix (ZMod n) (ZMod n) ℝ := hankelMatrix w_sin
  have hM_op : HasOpNormLe M_full B_M := by
    refine hankelMatrix_hasOpNormLe_of_fourier_le w_sin hBM_nn fun α => ?_
    unfold zmodFourier
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod n))]
    have hw0 : (w_sin 0 : ℂ) = 0 := by simp [w_sin, hf0, sineMask_zero]
    simp only [hw0, zero_mul, zero_add]
    have hexp : ∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
          (w_sin k : ℂ) * (ZMod.stdAddChar (α * k) : ℂ) =
        (Complex.I / 2) * (∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
          (ZMod.stdAddChar (halfFreq p * f k) : ℂ) * (ZMod.stdAddChar (α * k) : ℂ)) +
        (-(Complex.I / 2)) * (∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
          (ZMod.stdAddChar (-(halfFreq p) * f k) : ℂ) * (ZMod.stdAddChar (α * k) : ℂ)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [w_sin]; rw [sineMask_eq_exp]; ring
    rw [hexp]
    have hh_ne : halfFreq p ≠ 0 := halfFreq_ne_zero hp3
    have hnh_ne : -(halfFreq p) ≠ 0 := neg_ne_zero.mpr hh_ne
    have hI2 : ‖Complex.I / 2‖ = 1 / 2 := by rw [norm_div, Complex.norm_I]; norm_num
    calc ‖_‖ ≤ ‖Complex.I / 2‖ * ‖∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
              (ZMod.stdAddChar (halfFreq p * f k) : ℂ) * (ZMod.stdAddChar (α * k) : ℂ)‖ +
            ‖-(Complex.I / 2)‖ * ‖∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
              (ZMod.stdAddChar (-(halfFreq p) * f k) : ℂ) * (ZMod.stdAddChar (α * k) : ℂ)‖ :=
          (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
      _ ≤ (1 / 2) * B_M + (1 / 2) * B_M := by
          rw [norm_neg, hI2]
          exact add_le_add (mul_le_mul_of_nonneg_left (hE1_erase α _ hh_ne) (by norm_num))
            (mul_le_mul_of_nonneg_left (hE1_erase α _ hnh_ne) (by norm_num))
      _ = B_M := by ring
  -- 2. Build oscillatory error `E_full(a, c) = -absSinOsc M₀ (π * (f (a + c)).val / p)` with `‖E_full‖_op ≤ B_E`.
  let w_osc : ZMod n → ℝ := fun k => -absSinOsc M₀ (Real.pi * ((f k).val : ℝ) / (p : ℝ))
  let E_full : Matrix (ZMod n) (ZMod n) ℝ := hankelMatrix w_osc
  have hE_op : HasOpNormLe E_full B_E := by
    refine hankelMatrix_hasOpNormLe_of_fourier_le w_osc hBE_nn fun α => ?_
    unfold zmodFourier
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod n))]
    have hw0_norm : ‖(w_osc 0 : ℂ) * (ZMod.stdAddChar (α * 0) : ℂ)‖ = μ := by
      simp only [w_osc, hf0, ZMod.val_zero, Nat.cast_zero, mul_zero, zero_div, absSinOsc_zero,
        AddChar.map_zero_eq_one, mul_one, Complex.ofReal_neg, norm_neg, Complex.norm_real,
        Real.norm_eq_abs]
      exact abs_of_pos hμ_pos
    have hcos_exp : ∀ (m : ℕ) (t : ZMod p),
        ((Real.cos (2 * (m : ℝ) * (Real.pi * (t.val : ℝ) / (p : ℝ))) : ℝ) : ℂ) =
          (1 / 2 : ℂ) * (ZMod.stdAddChar ((m : ZMod p) * t) : ℂ) +
          (1 / 2 : ℂ) * (ZMod.stdAddChar (-(m : ZMod p) * t) : ℂ) := fun m t => by
      set φ : ℝ := 2 * (m : ℝ) * (Real.pi * (t.val : ℝ) / (p : ℝ))
      have hpos : (ZMod.stdAddChar ((m : ZMod p) * t) : ℂ) = Complex.exp ((φ : ℂ) * Complex.I) := by
        have hnat : (m : ZMod p) * t = ((m * t.val : ℕ) : ZMod p) := by
          rw [Nat.cast_mul, ZMod.natCast_zmod_val]
        rw [hnat, local_stdAddChar_natCast_eq_exp]
        congr 1; dsimp only [φ]; push_cast; ring
      have hneg : (ZMod.stdAddChar (-(m : ZMod p) * t) : ℂ) = Complex.exp ((-(φ : ℝ) : ℂ) * Complex.I) := by
        have hstar : (ZMod.stdAddChar (-(m : ZMod p) * t) : ℂ) =
            starRingEnd ℂ (ZMod.stdAddChar ((m : ZMod p) * t) : ℂ) := by
          rw [local_star_stdAddChar]; congr 1; ring
        rw [hstar, hpos, ← Complex.exp_conj]; congr 1; simp
      rw [hpos, hneg, Complex.exp_mul_I, Complex.exp_mul_I]
      simp only [Complex.cos_neg, Complex.sin_neg]
      rw [← Complex.ofReal_cos]; ring
    have htail_eq : ∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
          (w_osc k : ℂ) * (ZMod.stdAddChar (α * k) : ℂ) =
        -((4 / Real.pi : ℂ) * ∑ m ∈ Finset.Icc 1 M₀,
          (((4 * (m : ℝ) ^ 2 - 1 : ℝ)⁻¹ : ℝ) : ℂ) *
            ∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
              ((Real.cos (2 * (m : ℝ) * (Real.pi * ((f k).val : ℝ) / (p : ℝ))) : ℝ) : ℂ) *
                (ZMod.stdAddChar (α * k) : ℂ)) := by
      have h1 : ∀ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
          (w_osc k : ℂ) * (ZMod.stdAddChar (α * k) : ℂ) =
          -(∑ m ∈ Finset.Icc 1 M₀,
            (4 / Real.pi : ℂ) * (((4 * (m : ℝ) ^ 2 - 1 : ℝ)⁻¹ : ℝ) : ℂ) *
              (((Real.cos (2 * (m : ℝ) * (Real.pi * ((f k).val : ℝ) / (p : ℝ))) : ℝ) : ℂ) *
                (ZMod.stdAddChar (α * k) : ℂ))) := fun k _ => by
        dsimp only [w_osc, absSinOsc]
        rw [Complex.ofReal_neg, neg_mul, Complex.ofReal_mul, Complex.ofReal_div,
          Complex.ofReal_ofNat, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun m _ => by
          rw [Complex.ofReal_div, div_eq_mul_inv, Complex.ofReal_inv]; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_neg_distrib, Finset.sum_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun m _ => by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
    have htail_le : ‖∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
          (w_osc k : ℂ) * (ZMod.stdAddChar (α * k) : ℂ)‖ ≤ μ * B_M := by
      rw [htail_eq, norm_neg, norm_mul]
      have h4pi : ‖(4 / Real.pi : ℂ)‖ = 4 / Real.pi := by
        rw [show (4 / Real.pi : ℂ) = ((4 / Real.pi : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      rw [h4pi]
      have hm_bound : ∀ m ∈ Finset.Icc 1 M₀,
          ‖(((4 * (m : ℝ) ^ 2 - 1 : ℝ)⁻¹ : ℝ) : ℂ) *
            ∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
              ((Real.cos (2 * (m : ℝ) * (Real.pi * ((f k).val : ℝ) / (p : ℝ))) : ℝ) : ℂ) *
                (ZMod.stdAddChar (α * k) : ℂ)‖ ≤
          (4 * (m : ℝ) ^ 2 - 1)⁻¹ * B_M := fun m hm => by
        have hm' := Finset.mem_Icc.mp hm
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm'.1
        have hden_pos : 0 < 4 * (m : ℝ) ^ 2 - 1 := by nlinarith
        have hm_ne : (m : ZMod p) ≠ 0 := by
          intro h0
          have hdvd : p ∣ m := (ZMod.natCast_eq_zero_iff m p).mp h0
          have := Nat.le_of_dvd (by omega) hdvd; omega
        have hnm_ne : -(m : ZMod p) ≠ 0 := neg_ne_zero.mpr hm_ne
        have hcsum : ∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
              ((Real.cos (2 * (m : ℝ) * (Real.pi * ((f k).val : ℝ) / (p : ℝ))) : ℝ) : ℂ) *
                (ZMod.stdAddChar (α * k) : ℂ) =
            (1 / 2 : ℂ) * (∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
              (ZMod.stdAddChar ((m : ZMod p) * f k) : ℂ) * (ZMod.stdAddChar (α * k) : ℂ)) +
            (1 / 2 : ℂ) * (∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
              (ZMod.stdAddChar (-(m : ZMod p) * f k) : ℂ) * (ZMod.stdAddChar (α * k) : ℂ)) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => by rw [hcos_exp m (f k)]; ring
        have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by
          rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_real]; norm_num
        have hinner : ‖∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
              ((Real.cos (2 * (m : ℝ) * (Real.pi * ((f k).val : ℝ) / (p : ℝ))) : ℝ) : ℂ) *
                (ZMod.stdAddChar (α * k) : ℂ)‖ ≤ B_M := by
          rw [hcsum]
          calc ‖_‖ ≤ ‖(1 / 2 : ℂ)‖ * ‖∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
                  (ZMod.stdAddChar ((m : ZMod p) * f k) : ℂ) * (ZMod.stdAddChar (α * k) : ℂ)‖ +
                ‖(1 / 2 : ℂ)‖ * ‖∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
                  (ZMod.stdAddChar (-(m : ZMod p) * f k) : ℂ) * (ZMod.stdAddChar (α * k) : ℂ)‖ :=
                (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
            _ ≤ (1 / 2) * B_M + (1 / 2) * B_M := by
                rw [hhalf]
                exact add_le_add (mul_le_mul_of_nonneg_left (hE1_erase α _ hm_ne) (by norm_num))
                  (mul_le_mul_of_nonneg_left (hE1_erase α _ hnm_ne) (by norm_num))
            _ = B_M := by ring
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hden_pos)]
        exact mul_le_mul_of_nonneg_left hinner (inv_nonneg.mpr hden_pos.le)
      have hsum_coeff : (4 / Real.pi) * ∑ m ∈ Finset.Icc 1 M₀, (4 * (m : ℝ) ^ 2 - 1)⁻¹ = μ := by
        have h1 : (4 / Real.pi) * ∑ m ∈ Finset.Icc 1 M₀, (4 * (m : ℝ) ^ 2 - 1)⁻¹ =
            (1 / Real.pi) * ∑ m ∈ Finset.Icc 1 M₀, (4 : ℝ) / (4 * (m : ℝ) ^ 2 - 1) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => by ring
        rw [h1, sum_four_div_four_sq_sub_one_Icc]; dsimp only [μ, absSinMean]; ring
      calc (4 / Real.pi) * ‖∑ m ∈ Finset.Icc 1 M₀, _‖
          ≤ (4 / Real.pi) * ∑ m ∈ Finset.Icc 1 M₀, ((4 * (m : ℝ) ^ 2 - 1)⁻¹ * B_M) :=
            mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum hm_bound)) (by positivity)
        _ = ((4 / Real.pi) * ∑ m ∈ Finset.Icc 1 M₀, (4 * (m : ℝ) ^ 2 - 1)⁻¹) * B_M := by
            rw [← Finset.sum_mul, mul_assoc]
        _ = μ * B_M := by rw [hsum_coeff]
    calc ‖_‖ ≤ ‖(w_osc 0 : ℂ) * (ZMod.stdAddChar (α * 0) : ℂ)‖ +
            ‖∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0, (w_osc k : ℂ) * (ZMod.stdAddChar (α * k) : ℂ)‖ :=
          norm_add_le _ _
      _ ≤ μ + μ * B_M := add_le_add hw0_norm.le htail_le
      _ = B_E := by dsimp only [B_E, B_M]; ring
  -- 3. Pointwise sign agreement & minorant decomposition on `ZMod n × ZMod n` (and inherited on `Cube b`)!
  have hnn_full : ∀ a c : ZMod n, 0 ≤ M_full a c * boolSignMatrix F_full a c := fun a c =>
    (sineMask_sign_and_abs hp_odd (f (a + c))).1
  have hdec_full : ∀ a c : ZMod n, μ + E_full a c ≤ M_full a c * boolSignMatrix F_full a c := fun a c => by
    change μ + (-absSinOsc M₀ (Real.pi * ((f (a + c)).val : ℝ) / (p : ℝ))) ≤ _
    have h1 := (sineMask_sign_and_abs hp_odd (f (a + c))).2.1
    have h2 := (absSinMinorant_bounds M₀ (Real.pi * ((f (a + c)).val : ℝ) / (p : ℝ))).2
    unfold absSinMinorant at h2
    change M_full a c * boolSignMatrix F_full a c = |Real.sin (Real.pi * ((f (a + c)).val : ℝ) / (p : ℝ))| at h1
    linarith
  -- 4. Submatrix restrictions onto `Cube b × Cube b`!
  let ι : Cube b → ZMod n := cubeToZMod n b
  have hι : Function.Injective ι := cubeToZMod_injective hbn
  let M_cube : Matrix (Cube b) (Cube b) ℝ := M_full.submatrix ι ι
  let E_cube : Matrix (Cube b) (Cube b) ℝ := E_full.submatrix ι ι
  have hM_cube_op : HasOpNormLe M_cube B_M := hasOpNormLe_submatrix_inj hM_op hι hι
  have hE_cube_op : HasOpNormLe E_cube B_E := hasOpNormLe_submatrix_inj hE_op hι hι
  -- 5. Assemble all 5 weighted parts!
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hF := weighted_partial_to_total_signRank_lower (isSignMatrix_boolSignMatrix F_full)
      hμ_pos hM_op hE_op hnn_full hdec_full
    have hcard : Real.sqrt ((Fintype.card (ZMod n) : ℝ) * (Fintype.card (ZMod n) : ℝ)) = (n : ℝ) := by
      rw [ZMod.card, Real.sqrt_mul_self (Nat.cast_nonneg n)]
    rwa [hcard] at hF
  · intro P hP
    exact upp_ge_log_signRank P F_full hP
  · have hF := weighted_partial_to_total_signRank_lower (isSignMatrix_boolSignMatrix F_cube)
      hμ_pos hM_cube_op hE_cube_op (fun u v => hnn_full (ι u) (ι v)) (fun u v => hdec_full (ι u) (ι v))
    have hcard : Real.sqrt ((Fintype.card (Cube b) : ℝ) * (Fintype.card (Cube b) : ℝ)) = (2 : ℝ) ^ b := by
      simp [Cube, Real.sqrt_mul_self (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ b)]
    rwa [hcard] at hF
  · intro P hP
    exact upp_ge_log_signRank P F_cube hP
  · intro hgap s C hC
    have hagree : ∀ u v : Cube b, 0 ≤ M_cube u v * (boolSign (C.eval u v) : ℝ) := fun u v => by
      rw [hC u v]; exact hnn_full (ι u) (ι v)
    have hmass_low : μ * ((2 : ℝ) ^ b) ^ 2 - B_E * ((2 : ℝ) ^ b) ≤
        ∑ u : Cube b, ∑ v : Cube b, |M_cube u v| := by
      have hcard_cube : (Fintype.card (Cube b) : ℝ) = (2 : ℝ) ^ b := by simp [Cube]
      have hE_sum : |∑ u : Cube b, ∑ v : Cube b, E_cube u v| ≤ B_E * ((2 : ℝ) ^ b) := by
        have hb := bilinear_abs_le_of_hasOpNormLe hE_cube_op (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ))
        simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          hcard_cube, mul_assoc, ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ b),
          Real.sqrt_mul_self (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ b)] at hb
        exact hb
      have hpt : ∀ u v : Cube b, μ + E_cube u v ≤ |M_cube u v| := fun u v => by
        have h1 := (sineMask_sign_and_abs hp_odd (f (ι u + ι v))).2.2
        have h2 := (absSinMinorant_bounds M₀ (Real.pi * ((f (ι u + ι v)).val : ℝ) / (p : ℝ))).2
        unfold absSinMinorant at h2
        change μ + (-absSinOsc M₀ (Real.pi * ((f (ι u + ι v)).val : ℝ) / (p : ℝ))) ≤ |M_cube u v|
        change |M_cube u v| = |Real.sin (Real.pi * ((f (ι u + ι v)).val : ℝ) / (p : ℝ))| at h1
        linarith
      have hsum_pt : μ * ((2 : ℝ) ^ b) ^ 2 + ∑ u : Cube b, ∑ v : Cube b, E_cube u v ≤
          ∑ u : Cube b, ∑ v : Cube b, |M_cube u v| := by
        calc μ * ((2 : ℝ) ^ b) ^ 2 + ∑ u : Cube b, ∑ v : Cube b, E_cube u v
            = ∑ _u : Cube b, ∑ _v : Cube b, μ + ∑ u : Cube b, ∑ v : Cube b, E_cube u v := by
              simp [Finset.sum_const, Cube]; ring
          _ = ∑ u : Cube b, ∑ v : Cube b, (μ + E_cube u v) := by
              simp only [← Finset.sum_add_distrib]
          _ ≤ ∑ u : Cube b, ∑ v : Cube b, |M_cube u v| :=
              Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hpt u v
      linarith [(abs_le.mp hE_sum).1]
    have hM_sum : |∑ u : Cube b, ∑ v : Cube b, M_cube u v| ≤ B_M * ((2 : ℝ) ^ b) := by
      have hcard_cube : (Fintype.card (Cube b) : ℝ) = (2 : ℝ) ^ b := by simp [Cube]
      have hb := bilinear_abs_le_of_hasOpNormLe hM_cube_op (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ))
      simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        hcard_cube, mul_assoc, ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ b),
        Real.sqrt_mul_self (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ b)] at hb
      exact hb
    have h2b_pos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
    have hbias_lt : |∑ u : Cube b, ∑ v : Cube b, M_cube u v| <
        ∑ u : Cube b, ∑ v : Cube b, |M_cube u v| := by
      have h1 : (B_M + B_E) * ((2 : ℝ) ^ b) < μ * ((2 : ℝ) ^ b) * ((2 : ℝ) ^ b) :=
        mul_lt_mul_of_pos_right hgap h2b_pos
      nlinarith
    have htrue : ∃ u₁ v₁ : Cube b, C.eval u₁ v₁ = true := by
      by_contra hno; push Not at hno
      have hall : ∑ u : Cube b, ∑ v : Cube b, |M_cube u v| = ∑ u : Cube b, ∑ v : Cube b, M_cube u v :=
        Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
          have h1 := hagree u v
          rw [Bool.eq_false_iff.mpr (hno u v)] at h1
          simp only [boolSign, Bool.false_eq_true, ↓reduceIte, Int.cast_one, mul_one] at h1
          exact abs_of_nonneg h1
      linarith [le_abs_self (∑ u : Cube b, ∑ v : Cube b, M_cube u v)]
    have hfalse : ∃ u₀ v₀ : Cube b, C.eval u₀ v₀ = false := by
      by_contra hno; push Not at hno
      have hall : ∑ u : Cube b, ∑ v : Cube b, |M_cube u v| = -(∑ u : Cube b, ∑ v : Cube b, M_cube u v) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        cases h : C.eval u v
        · exact absurd h (hno u v)
        · have h1 := hagree u v; rw [h] at h1
          simp only [boolSign, ↓reduceIte, Int.cast_neg, Int.cast_one, mul_neg, mul_one] at h1
          exact abs_of_nonpos (by linarith)
      linarith [neg_le_abs (∑ u : Cube b, ∑ v : Cube b, M_cube u v)]
    have hfl := weighted_partial_thrOfLTF_weightSum_floor C hM_cube_op hagree htrue hfalse
    have hcard_eq : Fintype.card (Cube b) = 2 ^ b := by simp [Cube]
    rw [hcard_eq] at hfl
    have hsqrt : Real.sqrt (((2 ^ b : ℕ) : ℝ) * ((2 ^ b : ℕ) : ℝ)) = (2 : ℝ) ^ b := by
      push_cast; exact Real.sqrt_mul_self (by positivity)
    rw [hsqrt] at hfl
    have hcomb : (μ * ((2 : ℝ) ^ b) - B_E) * ((2 : ℝ) ^ b) ≤
        ((C.weightSum : ℝ) * (stairConst (2 ^ b) + 1) * B_M) * ((2 : ℝ) ^ b) := by
      linarith [hmass_low, hfl]
    exact le_of_mul_le_mul_right hcomb h2b_pos

/-- **Direct Unweighted `±1` Sign-Matrix Spectral Operator-Norm Bound (for Lindsey Discrepancy & Margin):**
If `f : ZMod n → ZMod p` vanishes at `0` and has at most `z_cnt` zeros on `k ∈ Icc 1 (n - 1)`,
then the literal `±1` Boolean sign matrix `S(a, c) = (-1)^{LSB(f(a + c))}` obeys
`HasOpNormLe S (1 + z_cnt + C_E1 * √p * ((2/π) ln p + 1))`! -/
theorem taproot_direct_signMatrix_hasOpNormLe
    {p n : ℕ} [hp : Fact p.Prime] [hn : Fact n.Prime]
    (hp3 : 3 ≤ p)
    (f : ZMod n → ZMod p) (hf0 : f 0 = 0)
    {z_cnt : ℕ} (hz : ((Finset.Icc 1 (n - 1)).filter fun k : ℕ => f (k : ZMod n) = 0).card ≤ z_cnt)
    {C_E1 : ℝ} (hC_nn : 0 ≤ C_E1)
    (hE1 : ∀ (α : ZMod n) (m : ZMod p), m ≠ 0 →
      ‖∑ k ∈ Finset.Icc 1 (n - 1),
          (ZMod.stdAddChar (m * f (k : ZMod n)) : ℂ) *
          (ZMod.stdAddChar (α * (k : ZMod n)) : ℂ)‖ ≤ C_E1 * Real.sqrt (p : ℝ)) :
    HasOpNormLe (boolSignMatrix (fun a c : ZMod n => decide ((f (a + c)).val % 2 = 1)))
      (1 + (z_cnt : ℝ) + C_E1 * Real.sqrt (p : ℝ) * ((2 / Real.pi) * Real.log (p : ℝ) + 1)) := by
  classical
  have hp_odd : Odd p := hp.out.odd_of_ne_two (by omega)
  have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
  have hB_nn : 0 ≤ 1 + (z_cnt : ℝ) + C_E1 * Real.sqrt (p : ℝ) * ((2 / Real.pi) * Real.log (p : ℝ) + 1) := by
    positivity
  let w : ZMod n → ℝ := fun k => (boolSign (decide ((f k).val % 2 = 1)) : ℝ)
  have hmat : boolSignMatrix (fun a c : ZMod n => decide ((f (a + c)).val % 2 = 1)) = hankelMatrix w := by
    ext a c; rfl
  rw [hmat]
  refine hankelMatrix_hasOpNormLe_of_fourier_le w hB_nn fun α => ?_
  unfold zmodFourier
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod n))]
  have hw0 : ‖(w 0 : ℂ) * (ZMod.stdAddChar (α * 0) : ℂ)‖ = 1 := by
    simp [w, hf0, boolSign]
  have hbij : ∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0, (w k : ℂ) * (ZMod.stdAddChar (α * k) : ℂ) =
      ∑ k ∈ Finset.Icc 1 (n - 1), (w (k : ZMod n) : ℂ) * (ZMod.stdAddChar (α * (k : ZMod n)) : ℂ) :=
    Finset.sum_nbij (fun k : ZMod n => k.val)
      (fun k hk => Finset.mem_Icc.mpr ⟨ZMod.val_pos.mpr (Finset.ne_of_mem_erase hk), by have := k.val_lt; omega⟩)
      (fun _ _ _ _ heq => ZMod.val_injective n heq)
      (fun j hj => by
        have hj' := Finset.mem_Icc.mp hj
        refine ⟨(j : ZMod n), Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun h0 => ?_, Finset.mem_univ _⟩),
          ZMod.val_natCast_of_lt (by omega)⟩
        have hv := ZMod.val_natCast_of_lt (by omega : j < n)
        rw [h0, ZMod.val_zero] at hv; omega)
      (fun k _ => by simp)
  have hw_split : ∀ t : ZMod p, (boolSign (decide (t.val % 2 = 1)) : ℂ) =
      (oddParitySign p t : ℂ) + (if t = 0 then 1 else 0) := fun t => by
    by_cases ht0 : t = 0
    · subst ht0; simp [oddParitySign, boolSign]
    · simp only [oddParitySign, ht0, ↓reduceIte, add_zero]
      unfold boolSign
      rcases Nat.even_or_odd t.val with ⟨m, hm⟩ | ⟨m, hm⟩
      · have hmod : t.val % 2 = 0 := by omega
        simp only [hmod, zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte, Int.cast_one]
        rw [hm, ← two_mul, pow_mul]; norm_num
      · have hmod : t.val % 2 = 1 := by omega
        simp only [hmod, decide_true, ↓reduceIte, Int.cast_neg, Int.cast_one]
        rw [hm, pow_succ, pow_mul]; norm_num
  have hsum_split : ∑ k ∈ Finset.Icc 1 (n - 1), (w (k : ZMod n) : ℂ) * (ZMod.stdAddChar (α * (k : ZMod n)) : ℂ) =
      (∑ k ∈ Finset.Icc 1 (n - 1), (if f (k : ZMod n) = 0 then (1 : ℂ) else 0) *
          (ZMod.stdAddChar (α * (k : ZMod n)) : ℂ)) +
      (∑ k ∈ Finset.Icc 1 (n - 1), (oddParitySign p (f (k : ZMod n)) : ℂ) *
          (ZMod.stdAddChar (α * (k : ZMod n)) : ℂ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [w]
    have h1 := hw_split (f (k : ZMod n))
    have hcast : ((boolSign (decide ((f (k : ZMod n)).val % 2 = 1)) : ℝ) : ℂ) =
        (boolSign (decide ((f (k : ZMod n)).val % 2 = 1)) : ℂ) := by norm_cast
    rw [hcast, h1]; ring
  have hz_bound : ‖∑ k ∈ Finset.Icc 1 (n - 1), (if f (k : ZMod n) = 0 then (1 : ℂ) else 0) *
      (ZMod.stdAddChar (α * (k : ZMod n)) : ℂ)‖ ≤ (z_cnt : ℝ) := by
    calc ‖_‖ ≤ ∑ k ∈ Finset.Icc 1 (n - 1),
            ‖(if f (k : ZMod n) = 0 then (1 : ℂ) else 0) * (ZMod.stdAddChar (α * (k : ZMod n)) : ℂ)‖ :=
          norm_sum_le _ _
      _ = ∑ k ∈ Finset.Icc 1 (n - 1), if f (k : ZMod n) = 0 then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun k _ => by
            split_ifs <;> simp [ZMod.stdAddChar_apply, Circle.norm_coe]
      _ = (((Finset.Icc 1 (n - 1)).filter fun k : ℕ => f (k : ZMod n) = 0).card : ℝ) := by
          simp [Finset.sum_boole]
      _ ≤ (z_cnt : ℝ) := Nat.cast_le.mpr hz
  have hodd_bound : ‖∑ k ∈ Finset.Icc 1 (n - 1), (oddParitySign p (f (k : ZMod n)) : ℂ) *
      (ZMod.stdAddChar (α * (k : ZMod n)) : ℂ)‖ ≤
      C_E1 * Real.sqrt (p : ℝ) * ((2 / Real.pi) * Real.log (p : ℝ) + 1) := by
    have hfour_inv : ∑ k ∈ Finset.Icc 1 (n - 1), (oddParitySign p (f (k : ZMod n)) : ℂ) *
          (ZMod.stdAddChar (α * (k : ZMod n)) : ℂ) =
        ∑ ξ ∈ (Finset.univ : Finset (ZMod p)).erase 0,
          zmodNormFourier (fun t : ZMod p => (oddParitySign p t : ℂ)) ξ *
          (∑ k ∈ Finset.Icc 1 (n - 1),
            (ZMod.stdAddChar ((-ξ) * f (k : ZMod n)) : ℂ) * (ZMod.stdAddChar (α * (k : ZMod n)) : ℂ)) := by
      have hstep : ∀ k ∈ Finset.Icc 1 (n - 1),
          (oddParitySign p (f (k : ZMod n)) : ℂ) * (ZMod.stdAddChar (α * (k : ZMod n)) : ℂ) =
          ∑ ξ : ZMod p,
            zmodNormFourier (fun t : ZMod p => (oddParitySign p t : ℂ)) ξ *
              ((ZMod.stdAddChar ((-ξ) * f (k : ZMod n)) : ℂ) * (ZMod.stdAddChar (α * (k : ZMod n)) : ℂ)) := fun k _ => by
        rw [zmod_fourier_inversion (fun t : ZMod p => (oddParitySign p t : ℂ)) (f (k : ZMod n)),
          Finset.sum_mul]
        exact Finset.sum_congr rfl fun ξ _ => by ring
      rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
      have h0 : zmodNormFourier (fun t : ZMod p => (oddParitySign p t : ℂ)) 0 = 0 := by
        unfold zmodNormFourier zmodFourier
        rw [oddParitySign_dft_exact hp_odd hp3 0]; simp
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p))]
      have hzero_term : ∑ k ∈ Finset.Icc 1 (n - 1),
          zmodNormFourier (fun t : ZMod p => (oddParitySign p t : ℂ)) 0 *
            ((ZMod.stdAddChar ((-0) * f (k : ZMod n)) : ℂ) * (ZMod.stdAddChar (α * (k : ZMod n)) : ℂ)) = 0 := by
        simp [h0]
      rw [hzero_term, zero_add]
      exact Finset.sum_congr rfl fun ξ _ => (Finset.mul_sum _ _ _).symm
    rw [hfour_inv]
    have hL1 := oddParitySign_fourier_L1_le hp_odd hp3
    have h0 : zmodNormFourier (fun t : ZMod p => (oddParitySign p t : ℂ)) 0 = 0 := by
      unfold zmodNormFourier zmodFourier; rw [oddParitySign_dft_exact hp_odd hp3 0]; simp
    have hL1_erase : ∑ ξ ∈ (Finset.univ : Finset (ZMod p)).erase 0,
          ‖zmodNormFourier (fun t : ZMod p => (oddParitySign p t : ℂ)) ξ‖ ≤
        (2 / Real.pi) * Real.log (p : ℝ) + 1 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p)), h0, norm_zero, zero_add] at hL1
      exact hL1
    calc ‖_‖ ≤ ∑ ξ ∈ (Finset.univ : Finset (ZMod p)).erase 0,
            ‖zmodNormFourier (fun t : ZMod p => (oddParitySign p t : ℂ)) ξ‖ *
            ‖∑ k ∈ Finset.Icc 1 (n - 1),
              (ZMod.stdAddChar ((-ξ) * f (k : ZMod n)) : ℂ) * (ZMod.stdAddChar (α * (k : ZMod n)) : ℂ)‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun ξ _ => (norm_mul _ _).le)
      _ ≤ ∑ ξ ∈ (Finset.univ : Finset (ZMod p)).erase 0,
            ‖zmodNormFourier (fun t : ZMod p => (oddParitySign p t : ℂ)) ξ‖ * (C_E1 * Real.sqrt (p : ℝ)) :=
          Finset.sum_le_sum fun ξ hξ =>
            mul_le_mul_of_nonneg_left (hE1 α (-ξ) (neg_ne_zero.mpr (Finset.ne_of_mem_erase hξ))) (norm_nonneg _)
      _ = (C_E1 * Real.sqrt (p : ℝ)) * ∑ ξ ∈ (Finset.univ : Finset (ZMod p)).erase 0,
            ‖zmodNormFourier (fun t : ZMod p => (oddParitySign p t : ℂ)) ξ‖ := by
          rw [← Finset.sum_mul, mul_comm]
      _ ≤ C_E1 * Real.sqrt (p : ℝ) * ((2 / Real.pi) * Real.log (p : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hL1_erase (mul_nonneg hC_nn (Real.sqrt_nonneg _))
  calc ‖(w 0 : ℂ) * (ZMod.stdAddChar (α * 0) : ℂ) +
          ∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0, (w k : ℂ) * (ZMod.stdAddChar (α * k) : ℂ)‖
      ≤ ‖(w 0 : ℂ) * (ZMod.stdAddChar (α * 0) : ℂ)‖ +
        ‖∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0, (w k : ℂ) * (ZMod.stdAddChar (α * k) : ℂ)‖ :=
        norm_add_le _ _
    _ = 1 + ‖∑ k ∈ Finset.Icc 1 (n - 1), (w (k : ZMod n) : ℂ) * (ZMod.stdAddChar (α * (k : ZMod n)) : ℂ)‖ := by
        rw [hw0, hbij]
    _ ≤ 1 + ((z_cnt : ℝ) + C_E1 * Real.sqrt (p : ℝ) * ((2 / Real.pi) * Real.log (p : ℝ) + 1)) := by
        rw [hsum_split]
        exact add_le_add le_rfl ((norm_add_le _ _).trans (add_le_add hz_bound hodd_bound))
    _ = 1 + (z_cnt : ℝ) + C_E1 * Real.sqrt (p : ℝ) * ((2 / Real.pi) * Real.log (p : ℝ) + 1) := by ring

end Section1SpectralAndMinorantEngine

/-! ## Section 2: Concrete Bitcoin `secp256k1` (`Secp256k1.G`) Cofactor-1 Wiring &
    100% Unconditional `α = 0` Equidistribution (ZERO Analytic Hypotheses!) -/

section Section2ConcreteSecp256k1AndUnconditionalBalance

open scoped Classical

/-- Short Weierstrass curve `y² = x³ + a x + b` over any commutative ring `R`. -/
def shortWeierstrass {R : Type*} [CommRing R] (a b : R) : WeierstrassCurve R :=
  ⟨0, 0, 0, a, b⟩

/-- Affine `x`-coordinate of a point on `W.Point` (`0` at the point at infinity). -/
def affPointX {R : Type*} [CommRing R] {W : WeierstrassCurve.Affine R} : W.Point → R
  | .zero => 0
  | .some x _ _ => x

/-- Affine `y`-coordinate of a point on `W.Point` (`0` at the point at infinity). -/
def affPointY {R : Type*} [CommRing R] {W : WeierstrassCurve.Affine R} : W.Point → R
  | .zero => 0
  | .some _ y _ => y

/-- Explicit equivalence between `W.Point` and `Option { xy : R × R // W.Nonsingular xy.1 xy.2 }`. -/
def affPointEquivOption {R : Type*} [CommRing R] (W : WeierstrassCurve.Affine R) :
    W.Point ≃ Option { xy : R × R // W.Nonsingular xy.1 xy.2 } where
  toFun
    | .zero => none
    | .some x y h => some ⟨(x, y), h⟩
  invFun
    | none => .zero
    | some ⟨xy, h⟩ => .some xy.1 xy.2 h
  left_inv P := by cases P <;> rfl
  right_inv o := by rcases o with _ | ⟨⟨x, y⟩, h⟩ <;> rfl

noncomputable scoped instance affPointFintype {R : Type*} [CommRing R] [Fintype R]
    (W : WeierstrassCurve.Affine R) : Fintype W.Point :=
  Fintype.ofEquiv (Option { xy : R × R // W.Nonsingular xy.1 xy.2 }) (affPointEquivOption W).symm

lemma shortWeierstrass_equation_iff {R : Type*} [CommRing R] (a b x y : R) :
    (shortWeierstrass a b).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + a * x + b := by
  rw [WeierstrassCurve.Affine.equation_iff]
  change y ^ 2 + 0 * x * y + 0 * y = x ^ 3 + 0 * x ^ 2 + a * x + b ↔ _
  constructor <;> intro h <;> linear_combination h

lemma card_sq_eq_one_add_quadraticChar {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) (u : F) :
    ((Finset.univ.filter fun y : F => y ^ 2 = u).card : ℤ) = 1 + (quadraticChar F u : ℤ) := by
  by_cases hu : u = 0
  · subst hu
    have hset : (Finset.univ.filter fun y : F => y ^ 2 = 0) = {0} := by ext y; simp
    rw [hset, Finset.card_singleton, MulChar.map_zero]; simp
  · by_cases hsq : IsSquare u
    · rcases hsq with ⟨r, hr⟩
      have hr2 : r ^ 2 = u := by rw [sq, ← hr]
      have hr0 : r ≠ 0 := fun h0 => hu (by rw [← hr2, h0, zero_pow two_ne_zero])
      have hne : r ≠ -r := fun heq => by
        have : (2 : F) * r = 0 := by linear_combination heq
        rcases mul_eq_zero.mp this with h20 | hr0'
        · exact h2 h20
        · exact hr0 hr0'
      have hset : (Finset.univ.filter fun y : F => y ^ 2 = u) = {r, -r} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, ← hr2, sq_eq_sq_iff_eq_or_eq_neg]
      rw [hset, Finset.card_pair hne, (quadraticChar_one_iff_isSquare hu).mpr ⟨r, hr⟩]; norm_num
    · have hset : (Finset.univ.filter fun y : F => y ^ 2 = u) = ∅ := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hy; exact hsq ⟨y, by rw [← hy, sq]⟩
      rw [hset, Finset.card_empty, quadraticChar_neg_one_iff_not_isSquare.mpr hsq]; norm_num

/-- General cofactor-1 group enumeration on any smooth short Weierstrass curve over `ZMod p`
(`p ≥ 5` prime) with prime-order generator `G` satisfying the Hasse margin `p + 1 + 2 √p < 2 n`:
`Fintype.card W.Point = n` and summing over `k ∈ Icc 1 (n - 1)` of `k • G` equals summing over
all affine points `(x, y)` of `y² = x³ + a x + b`! -/
theorem shortWeierstrass_cofactor_one_card_and_sum
    {p n : ℕ} [hp : Fact p.Prime] [hn : Fact n.Prime] (hp5 : 5 ≤ p)
    (a b : ZMod p) (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (G : (shortWeierstrass a b).toAffine.Point) (hG_ne : G ≠ 0) (hnG : n • G = 0)
    (hle : p + 1 ≤ 2 * n) (hsq : 4 * p < (2 * n - (p + 1)) ^ 2) :
    Fintype.card (shortWeierstrass a b).toAffine.Point = n ∧
    (∀ f : ZMod p → ZMod p → ℂ,
      ∑ k ∈ Finset.Icc 1 (n - 1), f (affPointX (k • G)) (affPointY (k • G)) =
        ∑ xy ∈ Finset.univ.filter (fun xy : ZMod p × ZMod p =>
            xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b), f xy.1 xy.2) := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h0; have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h0); omega
  let W := (shortWeierstrass a b).toAffine
  have hcard_z : (Fintype.card W.Point : ℤ) =
      (p : ℤ) + 1 + ∑ x : ZMod p, (quadraticChar (ZMod p) (x ^ 3 + a * x + b) : ℤ) := by
    have hcard_opt : Fintype.card W.Point =
        1 + Fintype.card { xy : ZMod p × ZMod p // W.Nonsingular xy.1 xy.2 } := by
      rw [Fintype.card_congr (affPointEquivOption W), Fintype.card_option, add_comm]
    have hns_iff : ∀ x y : ZMod p, W.Nonsingular x y ↔ y ^ 2 = x ^ 3 + a * x + b := fun x y => by
      rw [← WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ, shortWeierstrass_equation_iff]
    have hsub_card : Fintype.card { xy : ZMod p × ZMod p // W.Nonsingular xy.1 xy.2 } =
        ∑ x : ZMod p, (Finset.univ.filter fun y : ZMod p => y ^ 2 = x ^ 3 + a * x + b).card := by
      rw [Fintype.card_subtype]
      have hfilt : (Finset.univ.filter fun xy : ZMod p × ZMod p => W.Nonsingular xy.1 xy.2) =
          (Finset.univ.sigma (fun x : ZMod p => Finset.univ.filter fun y : ZMod p => y ^ 2 = x ^ 3 + a * x + b)).map
            ⟨fun q => (q.1, q.2), fun q₁ q₂ h => by cases q₁; cases q₂; cases h; rfl⟩ := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_sigma, hns_iff]
        exact ⟨fun h => ⟨⟨x, y⟩, h, rfl⟩, fun ⟨⟨x', y'⟩, h, heq⟩ => by rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact h⟩
      rw [hfilt, Finset.card_map, Finset.card_sigma]
    rw [hcard_opt, hsub_card]; push_cast
    have hsum : ∑ x : ZMod p, ((Finset.univ.filter fun y : ZMod p => y ^ 2 = x ^ 3 + a * x + b).card : ℤ) =
        (p : ℤ) + ∑ x : ZMod p, (quadraticChar (ZMod p) (x ^ 3 + a * x + b) : ℤ) := by
      calc _ = ∑ x : ZMod p, (1 + (quadraticChar (ZMod p) (x ^ 3 + a * x + b) : ℤ)) :=
            Finset.sum_congr rfl fun x _ => card_sq_eq_one_add_quadraticChar h2 _
        _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card]; simp
    linarith
  obtain ⟨hf_mon, hf_deg, hf_nsq⟩ := weierstrass_cubic_not_isSquare a b
  have hweil := norm_sum_quadraticChar_eval_le (p := p) (by omega : 3 ≤ p) hf_mon hf_nsq
  rw [hf_deg] at hweil
  have heval : ∀ x : ZMod p, (X ^ 3 + C a * X + C b).eval x = x ^ 3 + a * x + b := fun x => by simp
  simp_rw [heval] at hweil
  have hhasse : (Fintype.card W.Point : ℝ) ≤ (p : ℝ) + 1 + 2 * Real.sqrt (p : ℝ) := by
    have hnorm : |∑ x : ZMod p, (quadraticChar (ZMod p) (x ^ 3 + a * x + b) : ℝ)| ≤
        2 * Real.sqrt (p : ℝ) := by
      have h1 : ‖∑ x : ZMod p, (quadraticChar (ZMod p) (x ^ 3 + a * x + b) : ℂ)‖ =
          |∑ x : ZMod p, (quadraticChar (ZMod p) (x ^ 3 + a * x + b) : ℝ)| := by
        rw [show (∑ x : ZMod p, (quadraticChar (ZMod p) (x ^ 3 + a * x + b) : ℂ)) =
            ((∑ x : ZMod p, (quadraticChar (ZMod p) (x ^ 3 + a * x + b) : ℝ) : ℝ) : ℂ) by
              push_cast; rfl, Complex.norm_real, Real.norm_eq_abs]
      rw [← h1]; simpa using hweil
    have hcast : ((Fintype.card W.Point : ℤ) : ℝ) =
        (((p : ℤ) + 1 + ∑ x : ZMod p, (quadraticChar (ZMod p) (x ^ 3 + a * x + b) : ℤ) : ℤ) : ℝ) :=
      congrArg Int.cast hcard_z
    push_cast at hcast; linarith [(abs_le.mp hnorm).2]
  have hord : addOrderOf G = n := by
    have hdvd : addOrderOf G ∣ n := addOrderOf_dvd_of_nsmul_eq_zero hnG
    rcases hn.out.eq_one_or_self_of_dvd _ hdvd with h1 | hself
    · exfalso
      have : 1 • G = 0 := by rw [← h1]; exact addOrderOf_nsmul_eq_zero (x := G)
      exact hG_ne (by simpa using this)
    · exact hself
  have hdvd_card : n ∣ Fintype.card W.Point := by rw [← hord]; exact addOrderOf_dvd_card (x := G)
  rcases hdvd_card with ⟨h, hcard_nh⟩
  have hlt2n : Fintype.card W.Point < 2 * n := by
    have h2sqrt_lt : 2 * Real.sqrt (p : ℝ) < 2 * (n : ℝ) - ((p : ℝ) + 1) := by
      have hdiff_nn : 0 ≤ 2 * (n : ℝ) - ((p : ℝ) + 1) := by
        have : ((p + 1 : ℕ) : ℝ) ≤ ((2 * n : ℕ) : ℝ) := Nat.cast_le.mpr hle
        push_cast at this; linarith
      have hsq_r : (2 * Real.sqrt (p : ℝ)) ^ 2 < (2 * (n : ℝ) - ((p : ℝ) + 1)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        have hcast : ((4 * p : ℕ) : ℝ) < (((2 * n - (p + 1)) ^ 2 : ℕ) : ℝ) := Nat.cast_lt.mpr hsq
        rw [Nat.cast_pow, Nat.cast_sub hle] at hcast; push_cast at hcast ⊢; linarith
      nlinarith [Real.sqrt_nonneg (p : ℝ)]
    exact Nat.cast_lt.mp (by push_cast; linarith : (Fintype.card W.Point : ℝ) < ((2 * n : ℕ) : ℝ))
  have hh1 : h = 1 := by
    have hpos : 0 < Fintype.card W.Point := Fintype.card_pos_iff.mpr ⟨0⟩
    have hh_pos : 1 ≤ h := by
      rcases Nat.eq_zero_or_pos h with rfl | hp'
      · rw [mul_zero] at hcard_nh; omega
      · exact hp'
    by_contra hne
    have hh2 : 2 ≤ h := by omega
    have hge : 2 * n ≤ n * h := by nlinarith
    omega
  have hcard_n : Fintype.card W.Point = n := by rw [hcard_nh, hh1, mul_one]
  refine ⟨hcard_n, fun f => ?_⟩
  let E_aff : Finset (ZMod p × ZMod p) :=
    Finset.univ.filter fun xy => xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b
  have hE_aff_card : E_aff.card = n - 1 := by
    have hopt : Fintype.card W.Point =
        1 + Fintype.card { xy : ZMod p × ZMod p // W.Nonsingular xy.1 xy.2 } := by
      rw [Fintype.card_congr (affPointEquivOption W), Fintype.card_option, add_comm]
    have hsub : E_aff.card = Fintype.card { xy : ZMod p × ZMod p // W.Nonsingular xy.1 xy.2 } := by
      rw [Fintype.card_subtype]; congr 1; ext ⟨x, y⟩
      simp only [E_aff, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp
          ((shortWeierstrass_equation_iff a b x y).mpr h),
        fun h => (shortWeierstrass_equation_iff a b x y).mp h.1⟩
    omega
  have hIcc_card : (Finset.Icc 1 (n - 1)).card = E_aff.card := by
    rw [Nat.card_Icc, hE_aff_card]; have := hn.out.two_le; omega
  have hkG_ne0 : ∀ k ∈ Finset.Icc 1 (n - 1), k • G ≠ 0 := fun k hk h0 => by
    have hd := addOrderOf_dvd_of_nsmul_eq_zero h0; rw [hord] at hd
    have hle' := Nat.le_of_dvd (by have := (Finset.mem_Icc.mp hk).1; omega) hd
    have := (Finset.mem_Icc.mp hk).2; omega
  have hmem_E : ∀ k ∈ Finset.Icc 1 (n - 1), (affPointX (k • G), affPointY (k • G)) ∈ E_aff := fun k hk => by
    cases hP : (k • G : W.Point) with
    | zero => exact absurd hP (hkG_ne0 k hk)
    | some x y hns =>
      simp only [E_aff, Finset.mem_filter, Finset.mem_univ, true_and, affPointX, affPointY]
      exact (shortWeierstrass_equation_iff a b x y).mp hns.1
  have hinj : Set.InjOn (fun k => (affPointX (k • G), affPointY (k • G)))
      (Finset.Icc 1 (n - 1) : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ heq
    dsimp only at heq
    have hpt_eq : (k₁ • G : W.Point) = k₂ • G := by
      cases h1 : (k₁ • G : W.Point) with
      | zero => exact absurd h1 (hkG_ne0 k₁ hk₁)
      | some x₁ y₁ hns₁ =>
        cases h2 : (k₂ • G : W.Point) with
        | zero => exact absurd h2 (hkG_ne0 k₂ hk₂)
        | some x₂ y₂ hns₂ =>
          rw [h1, h2] at heq
          rcases Prod.mk.inj heq with ⟨hx, hy⟩
          change x₁ = x₂ at hx; change y₁ = y₂ at hy
          subst hx; subst hy; rfl
    have h12 := Finset.mem_Icc.mp hk₁; have h22 := Finset.mem_Icc.mp hk₂
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · have hsub : (k₂ - k₁) • G = 0 := by
        have h : (k₂ - k₁) • G + k₁ • G = k₁ • G := by
          rw [← add_nsmul, Nat.sub_add_cancel hlt.le, hpt_eq]
        exact add_right_cancel (h.trans (zero_add _).symm)
      have hd := addOrderOf_dvd_of_nsmul_eq_zero hsub; rw [hord] at hd
      have := Nat.le_of_dvd (by omega) hd; omega
    · rfl
    · have hsub : (k₁ - k₂) • G = 0 := by
        have h : (k₁ - k₂) • G + k₂ • G = k₂ • G := by
          rw [← add_nsmul, Nat.sub_add_cancel hgt.le, ← hpt_eq]
        exact add_right_cancel (h.trans (zero_add _).symm)
      have hd := addOrderOf_dvd_of_nsmul_eq_zero hsub; rw [hord] at hd
      have := Nat.le_of_dvd (by omega) hd; omega
  have himg_eq : (Finset.Icc 1 (n - 1)).image (fun k => (affPointX (k • G), affPointY (k • G))) = E_aff :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hmem_E)
      (by rw [Finset.card_image_of_injOn hinj, hIcc_card])
  change _ = ∑ xy ∈ E_aff, f xy.1 xy.2
  rw [← himg_eq, Finset.sum_image hinj]

/-- Unconditional Bitcoin `secp256k1` cofactor-1 enumeration directly on Satoshi's `Secp256k1.G`. -/
theorem secp256k1_card_and_sum_eq_aff :
    Fintype.card Secp256k1.affCurve.Point = Secp256k1.n ∧
    (∀ f : ZMod Secp256k1.p → ZMod Secp256k1.p → ℂ,
      ∑ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
          f (affPointX (k • Secp256k1.G)) (affPointY (k • Secp256k1.G)) =
        ∑ xy ∈ Finset.univ.filter (fun xy : ZMod Secp256k1.p × ZMod Secp256k1.p =>
            xy.2 ^ 2 = xy.1 ^ 3 + 7), f xy.1 xy.2) := by
  have h := shortWeierstrass_cofactor_one_card_and_sum
    (by norm_num [Secp256k1.p] : 5 ≤ Secp256k1.p)
    (0 : ZMod Secp256k1.p) 7
    Secp256k1.curve_Δ_ne_zero Secp256k1.G Secp256k1.G_ne_zero Secp256k1.n_nsmul_G
    (by norm_num [Secp256k1.p, Secp256k1.n]) (by norm_num [Secp256k1.p, Secp256k1.n])
  refine ⟨by convert h.1; rfl, fun f => ?_⟩
  have h2 := h.2 f
  simp only [zero_mul, add_zero] at h2
  exact h2

/-- Exact negation symmetry of coordinates on Bitcoin's literal `Secp256k1.G`:
`x((n - k) • G) = x(k • G)` and `y((n - k) • G) = -y(k • G)`, plus `y(k • G) ≠ 0` and `x(k • G) ≠ 0`
for EVERY `k ∈ Icc 1 (n - 1)`! -/
theorem secp256k1_coords_neg_and_ne_zero :
    (∀ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
      affPointX ((Secp256k1.n - k) • Secp256k1.G) = affPointX (k • Secp256k1.G) ∧
      affPointY ((Secp256k1.n - k) • Secp256k1.G) = -affPointY (k • Secp256k1.G) ∧
      affPointY (k • Secp256k1.G) ≠ 0 ∧
      affPointX (k • Secp256k1.G) ≠ 0) := by
  have hord : addOrderOf Secp256k1.G = Secp256k1.n := by
    have hdvd := addOrderOf_dvd_of_nsmul_eq_zero Secp256k1.n_nsmul_G
    rcases Secp256k1.n_prime.eq_one_or_self_of_dvd _ hdvd with h1 | hself
    · exfalso
      have : 1 • Secp256k1.G = 0 := by rw [← h1]; exact addOrderOf_nsmul_eq_zero (x := Secp256k1.G)
      exact Secp256k1.G_ne_zero (by simpa using this)
    · exact hself
  -- Kernel-verified proof that `7` is NOT a square mod `Secp256k1.p` (`7^((p-1)/2) ≡ -1 mod p`)!
  have h7_nonsq : ∀ y : ZMod Secp256k1.p, y ^ 2 ≠ 7 := by
    intro y hy
    have hpow := powModFuel_cast_zmod (fuel := 256) (a := 7) (e := (Secp256k1.p - 1) / 2)
      (m := Secp256k1.p) (r := Secp256k1.p) (by decide) (dvd_refl _)
    have hval : powModFuel 256 7 ((Secp256k1.p - 1) / 2) Secp256k1.p = Secp256k1.p - 1 := by decide
    rw [hval] at hpow
    have hcast_m1 : ((Secp256k1.p - 1 : ℕ) : ZMod Secp256k1.p) = -1 := by
      have hp1 : 1 ≤ Secp256k1.p := Secp256k1.p_prime.pos
      rw [Nat.cast_sub hp1, ZMod.natCast_self, Nat.cast_one, zero_sub]
    have h7_eul : (7 : ZMod Secp256k1.p) ^ ((Secp256k1.p - 1) / 2) = -1 := by
      simpa [Nat.cast_ofNat] using hpow.symm.trans hcast_m1
    have hy0 : y ≠ 0 := fun h0 => by
      rw [h0, zero_pow two_ne_zero] at hy
      have h70 : (7 : ZMod Secp256k1.p) = 0 := hy.symm
      have hdvd : Secp256k1.p ∣ 7 := (ZMod.natCast_eq_zero_iff 7 Secp256k1.p).mp h70
      have hle := Nat.le_of_dvd (by decide) hdvd
      have hgt : 7 < Secp256k1.p := by decide
      omega
    have h2half : 2 * ((Secp256k1.p - 1) / 2) = Secp256k1.p - 1 := by decide
    have h1 : (7 : ZMod Secp256k1.p) ^ ((Secp256k1.p - 1) / 2) = 1 := by
      rw [← hy, ← pow_mul, h2half]
      exact ZMod.pow_card_sub_one_eq_one hy0
    rw [h1] at h7_eul
    have h2_0 : (2 : ZMod Secp256k1.p) = 0 := by linear_combination h7_eul
    have hdvd : Secp256k1.p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 Secp256k1.p).mp h2_0
    have hle := Nat.le_of_dvd (by decide) hdvd
    have hgt : 2 < Secp256k1.p := by decide
    omega
  intro k hk
  have hk' := Finset.mem_Icc.mp hk
  have hkG_ne0 : k • Secp256k1.G ≠ 0 := fun h0 => by
    have hd := addOrderOf_dvd_of_nsmul_eq_zero h0; rw [hord] at hd
    have := Nat.le_of_dvd (by omega) hd; omega
  have hneg_pt : (Secp256k1.n - k) • Secp256k1.G = -(k • Secp256k1.G) := by
    apply eq_neg_of_add_eq_zero_left
    rw [← add_nsmul, Nat.sub_add_cancel (by omega : k ≤ Secp256k1.n), Secp256k1.n_nsmul_G]
  cases hP : (k • Secp256k1.G : Secp256k1.affCurve.Point) with
  | zero => exact absurd hP hkG_ne0
  | some x y hns =>
    have hneg_some : -(WeierstrassCurve.Affine.Point.some x y hns) =
        WeierstrassCurve.Affine.Point.some x (-y) (by
          have heq : (Secp256k1.affCurve).negY x y = -y := by
            change -y - 0 * x - 0 = -y; ring
          rw [← heq]; exact (WeierstrassCurve.Affine.nonsingular_neg x y).mpr hns) := by
      change WeierstrassCurve.Affine.Point.some x (Secp256k1.affCurve.negY x y) _ = _
      congr 1; change -y - 0 * x - 0 = -y; ring
    have heq_xy : y ^ 2 = x ^ 3 + 7 := by
      have h1 := (shortWeierstrass_equation_iff (0 : ZMod Secp256k1.p) 7 x y).mp hns.1
      simpa using h1
    have hy_ne : y ≠ 0 := by
      intro hy0
      subst hy0
      have hneg_eq : (k • Secp256k1.G) = -(k • Secp256k1.G) := by
        rw [hP, hneg_some]; simp
      have h2k : (2 * k) • Secp256k1.G = 0 := by
        rw [two_mul, add_nsmul]
        calc k • Secp256k1.G + k • Secp256k1.G
            = k • Secp256k1.G + -(k • Secp256k1.G) := by nth_rw 2 [hneg_eq]
          _ = 0 := add_neg_cancel _
      have hd := addOrderOf_dvd_of_nsmul_eq_zero h2k; rw [hord] at hd
      rcases Secp256k1.n_prime.dvd_mul.mp hd with hd2 | hdk
      · have hle := Nat.le_of_dvd (by decide) hd2
        have hgt : 2 < Secp256k1.n := by decide
        omega
      · have hle := Nat.le_of_dvd (by omega) hdk; omega
    have hx_ne : x ≠ 0 := by
      intro hx0; subst hx0
      simp only [zero_pow (by decide : 3 ≠ 0), zero_add] at heq_xy
      exact h7_nonsq y heq_xy
    rw [hneg_pt, hP, hneg_some]
    exact ⟨rfl, rfl, hy_ne, hx_ne⟩

/-- Abstract exact 50/50 parity balance for any odd-involution coordinate map
`y : ℕ → ZMod p` on `Icc 1 (n - 1)` (keeps `p` and `n` symbolic so Lean never
evaluates 256-bit `Finset.Icc`!). -/
private theorem odd_involution_exact_balance {p n : ℕ}
    (hp_odd : p % 2 = 1) (hn_odd : n % 2 = 1) (hn2 : 2 ≤ n)
    (y : ℕ → ZMod p)
    (hy_neg : ∀ k ∈ Finset.Icc 1 (n - 1), y (n - k) = -y k)
    (hy_ne : ∀ k ∈ Finset.Icc 1 (n - 1), y k ≠ 0) :
    (∑ k ∈ Finset.Icc 1 (n - 1),
        (boolSign (decide ((y k).val % 2 = 1)) : ℤ) = 0) ∧
    (((Finset.Icc 1 (n - 1)).filter fun k => (y k).val % 2 = 0).card = (n - 1) / 2) ∧
    (((Finset.Icc 1 (n - 1)).filter fun k => (y k).val % 2 = 1).card = (n - 1) / 2) ∧
    (∑ k ∈ Finset.Icc 1 (n - 1), sineMask p (y k) = 0) := by
  have hp_pos : 0 < p := by omega
  have : NeZero p := ⟨by omega⟩
  have hflip_bool : ∀ k ∈ Finset.Icc 1 (n - 1),
      (boolSign (decide ((y (n - k)).val % 2 = 1)) : ℤ) =
        -(boolSign (decide ((y k).val % 2 = 1)) : ℤ) := fun k hk => by
    have hyn := hy_neg k hk
    have hyne := hy_ne k hk
    have hy_pos : 0 < (y k).val := ZMod.val_pos.mpr hyne
    have hy_lt : (y k).val < p := (y k).val_lt
    have hval_neg : (-y k).val = p - (y k).val := by
      rw [ZMod.neg_val', Nat.mod_eq_of_lt (by omega)]
    rw [hyn, hval_neg]
    unfold boolSign
    by_cases hpar : (y k).val % 2 = 1
    · have hpar' : (p - (y k).val) % 2 = 0 := by omega
      simp [hpar, hpar']
    · have hpar' : (p - (y k).val) % 2 = 1 := by omega
      simp [hpar, hpar']
  have hinv_sum : ∀ {G : Type} [AddCommGroup G] (g : ℕ → G),
      (∀ k ∈ Finset.Icc 1 (n - 1), g (n - k) = -g k) →
      (∑ k ∈ Finset.Icc 1 (n - 1), g k) + (∑ k ∈ Finset.Icc 1 (n - 1), g k) = 0 := by
    intro G _ g hg
    have hbij : ∑ k ∈ Finset.Icc 1 (n - 1), g k =
        ∑ k ∈ Finset.Icc 1 (n - 1), g (n - k) :=
      Finset.sum_nbij (fun k => n - k)
        (fun k hk => by simp only [Finset.mem_Icc] at hk ⊢; omega)
        (fun a ha b hb hab => by simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; dsimp at hab; omega)
        (fun j hj => by
          simp only [Finset.mem_coe, Finset.mem_Icc] at hj
          exact ⟨n - j, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by dsimp; omega⟩)
        (fun k hk => by simp only [Finset.mem_Icc] at hk; congr 1; omega)
    calc (∑ k ∈ Finset.Icc 1 (n - 1), g k) + (∑ k ∈ Finset.Icc 1 (n - 1), g k)
        = (∑ k ∈ Finset.Icc 1 (n - 1), g k) + (∑ k ∈ Finset.Icc 1 (n - 1), g (n - k)) := by rw [← hbij]
      _ = ∑ k ∈ Finset.Icc 1 (n - 1), (g k + g (n - k)) := (Finset.sum_add_distrib).symm
      _ = ∑ k ∈ Finset.Icc 1 (n - 1), 0 := Finset.sum_congr rfl fun k hk => by rw [hg k hk, add_neg_cancel]
      _ = 0 := Finset.sum_const_zero
  have hsum_z : ∑ k ∈ Finset.Icc 1 (n - 1), (boolSign (decide ((y k).val % 2 = 1)) : ℤ) = 0 := by
    have h2 := hinv_sum (fun k => (boolSign (decide ((y k).val % 2 = 1)) : ℤ)) hflip_bool
    omega
  have hsum_sin : ∑ k ∈ Finset.Icc 1 (n - 1), sineMask p (y k) = 0 := by
    have h2 := hinv_sum (fun k => sineMask p (y k)) fun k hk => by
      rw [hy_neg k hk, sineMask_neg]
    linarith
  have htot : ((Finset.Icc 1 (n - 1)).filter fun k => (y k).val % 2 = 0).card +
      ((Finset.Icc 1 (n - 1)).filter fun k => (y k).val % 2 = 1).card = n - 1 := by
    have hcompl : ((Finset.Icc 1 (n - 1)).filter fun k => (y k).val % 2 = 0) =
        ((Finset.Icc 1 (n - 1)).filter fun k => ¬ ((y k).val % 2 = 1)) := by
      ext k; simp only [Finset.mem_filter]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by omega⟩, fun ⟨h1, h2⟩ => ⟨h1, by omega⟩⟩
    rw [hcompl, add_comm, Finset.card_filter_add_card_filter_not, Nat.card_Icc]; omega
  have hdiff : (((Finset.Icc 1 (n - 1)).filter fun k => (y k).val % 2 = 0).card : ℤ) -
      (((Finset.Icc 1 (n - 1)).filter fun k => (y k).val % 2 = 1).card : ℤ) = 0 := by
    rw [← hsum_z]
    have hpt : ∀ k ∈ Finset.Icc 1 (n - 1),
        (boolSign (decide ((y k).val % 2 = 1)) : ℤ) =
          (if (y k).val % 2 = 0 then (1 : ℤ) else 0) -
          (if (y k).val % 2 = 1 then (1 : ℤ) else 0) := fun k _ => by
      unfold boolSign
      by_cases h1 : (y k).val % 2 = 1
      · simp [h1]
      · have h0 : (y k).val % 2 = 0 := by omega
        simp [h0]
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
  refine ⟨hsum_z, ?_, ?_, hsum_sin⟩ <;> omega

/-- `[ADVANCE]` **100% UNCONDITIONAL Exact 50/50 Balance of BIP-340 `y_parity(k • G)` on Literal Bitcoin `secp256k1`:**
Zero analytic hypotheses! Because `y((n - k) • G) = -y(k • G) ≠ 0` flips parity mod odd `p`:
1. `∑ k ∈ Icc 1 (n - 1), boolSign (y_parity (k • G)) = 0` identically;
2. `#{even y} = #{odd y} = (n - 1) / 2` identically;
3. `∑ k ∈ Icc 1 (n - 1), sineMask p (y(k • G)) = 0` identically! -/
theorem secp256k1_yParity_exact_balance :
    (∑ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
        (boolSign (decide ((affPointY (k • Secp256k1.G)).val % 2 = 1)) : ℤ) = 0) ∧
    (((Finset.Icc 1 (Secp256k1.n - 1)).filter fun k =>
        (affPointY (k • Secp256k1.G)).val % 2 = 0).card = (Secp256k1.n - 1) / 2) ∧
    (((Finset.Icc 1 (Secp256k1.n - 1)).filter fun k =>
        (affPointY (k • Secp256k1.G)).val % 2 = 1).card = (Secp256k1.n - 1) / 2) ∧
    (∑ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
        sineMask Secp256k1.p (affPointY (k • Secp256k1.G)) = 0) :=
  odd_involution_exact_balance (by decide) (by decide) Secp256k1.n_prime.two_le
    (fun k => affPointY (k • Secp256k1.G))
    (fun k hk => (secp256k1_coords_neg_and_ne_zero k hk).2.1)
    (fun k hk => (secp256k1_coords_neg_and_ne_zero k hk).2.2.1)

/-- General unconditional `α = 0` pure-abscissa Weil bound `≤ 3 √p` for ANY short Weierstrass
curve `y² = x³ + a x + b` over `𝔽_p` (`p ≥ 3` prime). -/
theorem shortWeierstrass_x_expSum_alpha0_unconditional {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    (a b : ZMod p) {ξ : ZMod p} (hξ : ξ ≠ 0) :
    ‖∑ xy ∈ Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b),
        (ZMod.stdAddChar (ξ * xy.1) : ℂ)‖ ≤ 3 * Real.sqrt (p : ℝ) := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h0)
    omega
  have hfib : (∑ xy ∈ Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b),
        (ZMod.stdAddChar (ξ * xy.1) : ℂ)) =
      ∑ x : ZMod p,
        (1 + (quadraticChar (ZMod p) (x ^ 3 + a * x + b) : ℂ)) * (ZMod.stdAddChar (ξ * x) : ℂ) := by
    have hfilt : (Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b) =
        (Finset.univ.sigma (fun x : ZMod p =>
          Finset.univ.filter fun y : ZMod p => y ^ 2 = x ^ 3 + a * x + b)).map
          ⟨fun q => (q.1, q.2), fun q₁ q₂ h => by cases q₁; cases q₂; cases h; rfl⟩ := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_sigma]
      exact ⟨fun h => ⟨⟨x, y⟩, h, rfl⟩, fun ⟨⟨x', y'⟩, h, heq⟩ => by rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact h⟩
    rw [hfilt, Finset.sum_map, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun x _ => ?_
    change ∑ _s ∈ Finset.univ.filter (fun y : ZMod p => y ^ 2 = x ^ 3 + a * x + b),
        (ZMod.stdAddChar (ξ * x) : ℂ) = _
    rw [Finset.sum_const, nsmul_eq_mul]
    have hc := congrArg (Int.cast : ℤ → ℂ) (card_sq_eq_one_add_quadraticChar h2 (x ^ 3 + a * x + b))
    push_cast at hc
    rw [hc]
  rw [hfib]
  have hsplit : ∑ x : ZMod p,
        (1 + (quadraticChar (ZMod p) (x ^ 3 + a * x + b) : ℂ)) * (ZMod.stdAddChar (ξ * x) : ℂ) =
      (∑ x : ZMod p, (ZMod.stdAddChar (ξ * x) : ℂ)) +
      ∑ x : ZMod p,
        (quadraticChar (ZMod p) (x ^ 3 + a * x + b) : ℂ) * (ZMod.stdAddChar (ξ * x) : ℂ) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [hsplit, sum_stdAddChar_mul ξ, ite_eq_right (fun h => absurd h hξ), zero_add]
  obtain ⟨hf_mon, hf_deg, hf_nsq⟩ := weierstrass_cubic_not_isSquare a b
  have hweil := norm_sum_quadraticChar_eval_mul_stdAddChar_le (p := p) hp3 hf_mon hf_nsq ξ
  simp only [hξ, ↓reduceIte, hf_deg] at hweil
  have hev : ∀ x : ZMod p, (X ^ 3 + C a * X + C b).eval x = x ^ 3 + a * x + b := fun x => by simp
  simp_rw [hev] at hweil
  simpa using hweil

/-- `[ADVANCE]` **100% UNCONDITIONAL `α = 0` Pure-Abscissa Exponential-Sum Weil Bound on Concrete `Secp256k1.G`:**
For EVERY `ξ : ZMod Secp256k1.p`, `ξ ≠ 0`:
`‖∑ k ∈ Icc 1 (n - 1), e_p(ξ * x(k • G))‖ ≤ 3 * √p` (ZERO analytic hypotheses, directly via `WeilCharSumEngine`!). -/
theorem secp256k1_x_expSum_alpha0_unconditional {ξ : ZMod Secp256k1.p} (hξ : ξ ≠ 0) :
    ‖∑ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
        (ZMod.stdAddChar (ξ * affPointX (k • Secp256k1.G)) : ℂ)‖ ≤
      3 * Real.sqrt (Secp256k1.p : ℝ) := by
  rw [secp256k1_card_and_sum_eq_aff.2 (fun x _ => (ZMod.stdAddChar (ξ * x) : ℂ))]
  have h := shortWeierstrass_x_expSum_alpha0_unconditional (p := Secp256k1.p) (by decide)
    (0 : ZMod Secp256k1.p) 7 hξ
  simp only [zero_mul, add_zero] at h
  exact h

/-- Abstract `sineMask` + `(-1)^LSB` equidistribution bound from any uniform `α = 0` exponential-sum bound
(keeps `p` and `n` symbolic so Lean never reduces 256-bit `Finset`s). -/
private theorem coord_lsb_equidistribution_of_expSum_bound {p n : ℕ} [Fact p.Prime]
    (hp_odd : Odd p) (hp3 : 3 ≤ p) (x : ℕ → ZMod p) (C : ℝ) (hC_nn : 0 ≤ C)
    (hx_ne : ∀ k ∈ Finset.Icc 1 (n - 1), x k ≠ 0)
    (hexp : ∀ ξ : ZMod p, ξ ≠ 0 →
      ‖∑ k ∈ Finset.Icc 1 (n - 1), (ZMod.stdAddChar (ξ * x k) : ℂ)‖ ≤ C) :
    (|∑ k ∈ Finset.Icc 1 (n - 1), sineMask p (x k)| ≤ C) ∧
    (|∑ k ∈ Finset.Icc 1 (n - 1), (boolSign (decide ((x k).val % 2 = 1)) : ℝ)| ≤
      C * ((2 / Real.pi) * Real.log (p : ℝ) + 1)) := by
  have hsin : |∑ k ∈ Finset.Icc 1 (n - 1), sineMask p (x k)| ≤ C := by
    have hC' : ‖∑ k ∈ Finset.Icc 1 (n - 1), (sineMask p (x k) : ℂ)‖ ≤ C := by
      have hdecomp : ∑ k ∈ Finset.Icc 1 (n - 1), (sineMask p (x k) : ℂ) =
          (Complex.I / 2) * (∑ k ∈ Finset.Icc 1 (n - 1), (ZMod.stdAddChar (halfFreq p * x k) : ℂ)) +
          (-(Complex.I / 2)) * (∑ k ∈ Finset.Icc 1 (n - 1), (ZMod.stdAddChar (-(halfFreq p) * x k) : ℂ)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => sineMask_eq_exp _
      rw [hdecomp]
      have hh_ne : halfFreq p ≠ 0 := halfFreq_ne_zero hp3
      have hI2 : ‖Complex.I / 2‖ = 1 / 2 := by rw [norm_div, Complex.norm_I]; norm_num
      calc ‖_‖ ≤ ‖Complex.I / 2‖ * ‖∑ k ∈ Finset.Icc 1 (n - 1), (ZMod.stdAddChar (halfFreq p * x k) : ℂ)‖ +
              ‖-(Complex.I / 2)‖ * ‖∑ k ∈ Finset.Icc 1 (n - 1), (ZMod.stdAddChar (-(halfFreq p) * x k) : ℂ)‖ :=
            (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
        _ ≤ (1 / 2) * C + (1 / 2) * C := by
            rw [norm_neg, hI2]
            exact add_le_add
              (mul_le_mul_of_nonneg_left (hexp _ hh_ne) (by norm_num))
              (mul_le_mul_of_nonneg_left (hexp _ (neg_ne_zero.mpr hh_ne)) (by norm_num))
        _ = C := by ring
    rwa [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs] at hC'
  have hlsb : |∑ k ∈ Finset.Icc 1 (n - 1), (boolSign (decide ((x k).val % 2 = 1)) : ℝ)| ≤
      C * ((2 / Real.pi) * Real.log (p : ℝ) + 1) := by
    have hmatch : ∑ k ∈ Finset.Icc 1 (n - 1), ((boolSign (decide ((x k).val % 2 = 1)) : ℝ) : ℂ) =
        ∑ k ∈ Finset.Icc 1 (n - 1), (oddParitySign p (x k) : ℂ) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hxne := hx_ne k hk
      simp only [oddParitySign, hxne, ↓reduceIte]
      unfold boolSign
      rcases Nat.even_or_odd (x k).val with ⟨m, hm⟩ | ⟨m, hm⟩
      · have hmod : (x k).val % 2 = 0 := by omega
        simp only [hmod, zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte, Int.cast_one]
        rw [hm, ← two_mul, pow_mul]; norm_num
      · have hmod : (x k).val % 2 = 1 := by omega
        simp only [hmod, decide_true, ↓reduceIte, Int.cast_neg, Int.cast_one]
        rw [hm, pow_succ, pow_mul]; norm_num
    have hC' : ‖∑ k ∈ Finset.Icc 1 (n - 1), ((boolSign (decide ((x k).val % 2 = 1)) : ℝ) : ℂ)‖ ≤
        C * ((2 / Real.pi) * Real.log (p : ℝ) + 1) := by
      rw [hmatch]
      have h0 : zmodNormFourier (fun t : ZMod p => (oddParitySign p t : ℂ)) 0 = 0 := by
        unfold zmodNormFourier zmodFourier; rw [oddParitySign_dft_exact hp_odd hp3 0]; simp
      have hfour : ∑ k ∈ Finset.Icc 1 (n - 1), (oddParitySign p (x k) : ℂ) =
          ∑ ξ ∈ (Finset.univ : Finset (ZMod p)).erase 0,
            zmodNormFourier (fun t : ZMod p => (oddParitySign p t : ℂ)) ξ *
            ∑ k ∈ Finset.Icc 1 (n - 1), (ZMod.stdAddChar ((-ξ) * x k) : ℂ) := by
        have hstep : ∀ k ∈ Finset.Icc 1 (n - 1), (oddParitySign p (x k) : ℂ) =
            ∑ ξ : ZMod p,
              zmodNormFourier (fun t : ZMod p => (oddParitySign p t : ℂ)) ξ *
              (ZMod.stdAddChar ((-ξ) * x k) : ℂ) := fun k _ =>
          zmod_fourier_inversion (fun t : ZMod p => (oddParitySign p t : ℂ)) (x k)
        rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p))]
        have hz0 : ∑ k ∈ Finset.Icc 1 (n - 1),
            zmodNormFourier (fun t : ZMod p => (oddParitySign p t : ℂ)) 0 *
            (ZMod.stdAddChar ((-0) * x k) : ℂ) = 0 := by simp [h0]
        rw [hz0, zero_add]
        exact Finset.sum_congr rfl fun ξ _ => (Finset.mul_sum _ _ _).symm
      rw [hfour]
      have hL1 := oddParitySign_fourier_L1_le hp_odd hp3
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p)),
        h0, norm_zero, zero_add] at hL1
      calc ‖_‖ ≤ ∑ ξ ∈ (Finset.univ : Finset (ZMod p)).erase 0,
              ‖zmodNormFourier (fun t : ZMod p => (oddParitySign p t : ℂ)) ξ‖ *
              ‖∑ k ∈ Finset.Icc 1 (n - 1), (ZMod.stdAddChar ((-ξ) * x k) : ℂ)‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun ξ _ => (norm_mul _ _).le)
        _ ≤ ∑ ξ ∈ (Finset.univ : Finset (ZMod p)).erase 0,
              ‖zmodNormFourier (fun t : ZMod p => (oddParitySign p t : ℂ)) ξ‖ * C :=
            Finset.sum_le_sum fun ξ hξ =>
              mul_le_mul_of_nonneg_left (hexp _ (neg_ne_zero.mpr (Finset.ne_of_mem_erase hξ))) (norm_nonneg _)
        _ = C * ∑ ξ ∈ (Finset.univ : Finset (ZMod p)).erase 0,
              ‖zmodNormFourier (fun t : ZMod p => (oddParitySign p t : ℂ)) ξ‖ := by
            rw [← Finset.sum_mul, mul_comm]
        _ ≤ C * ((2 / Real.pi) * Real.log (p : ℝ) + 1) := mul_le_mul_of_nonneg_left hL1 hC_nn
    rwa [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs] at hC'
  exact ⟨hsin, hlsb⟩

/-- `[BREAKTHROUGH — 100% UNCONDITIONAL]` **Equidistribution of `sineMask(x(k • G))` and Literal
`LSB(x(k • G))` on Satoshi's Bitcoin Curve `secp256k1` (ZERO Analytic Hypotheses!):**
1. `|∑_{k=1}^{n-1} sineMask p (x(k • G))| ≤ 3 √p`;
2. `|∑_{k=1}^{n-1} (-1)^{LSB(x(k • G))}| ≤ 3 √p * ((2 / π) ln p + 1) < 345 √p`;
3. Relative parity bias `|#{even x} - #{odd x}| / (n - 1) < 2^{-119}`! -/
theorem secp256k1_xLsb_unconditional_equidistribution :
    (|∑ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
        sineMask Secp256k1.p (affPointX (k • Secp256k1.G))| ≤
      3 * Real.sqrt (Secp256k1.p : ℝ)) ∧
    (|∑ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
        (boolSign (decide ((affPointX (k • Secp256k1.G)).val % 2 = 1)) : ℝ)| ≤
      3 * Real.sqrt (Secp256k1.p : ℝ) *
        ((2 / Real.pi) * Real.log (Secp256k1.p : ℝ) + 1)) ∧
    (|∑ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
        (boolSign (decide ((affPointX (k • Secp256k1.G)).val % 2 = 1)) : ℝ)| <
      345 * Real.sqrt (Secp256k1.p : ℝ)) ∧
    (|∑ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
        (boolSign (decide ((affPointX (k • Secp256k1.G)).val % 2 = 1)) : ℝ)| <
      ((Secp256k1.n - 1 : ℕ) : ℝ) / (2 : ℝ) ^ 119) := by
  have hp3 : 3 ≤ Secp256k1.p := by decide
  have hp_odd : Odd Secp256k1.p := Secp256k1.p_prime.odd_of_ne_two (by decide)
  obtain ⟨hsin, hlsb⟩ := coord_lsb_equidistribution_of_expSum_bound
    (p := Secp256k1.p) (n := Secp256k1.n) hp_odd hp3
    (fun k => affPointX (k • Secp256k1.G)) (3 * Real.sqrt (Secp256k1.p : ℝ)) (by positivity)
    (fun k hk => (secp256k1_coords_neg_and_ne_zero k hk).2.2.2)
    (fun _ hξ => secp256k1_x_expSum_alpha0_unconditional hξ)
  -- Numerical certificates `< 345 √p` and `< (n - 1) / 2^119`!
  have hlogp_lt : Real.log (Secp256k1.p : ℝ) < 256 * Real.log 2 := by
    have hp_lt : (Secp256k1.p : ℝ) < (2 : ℝ) ^ 256 := by exact_mod_cast Secp256k1.p_bit_bounds.2
    have hlog := Real.log_lt_log (Nat.cast_pos.mpr Secp256k1.p_prime.pos) hp_lt
    rwa [Real.log_pow] at hlog
  have hfac_lt : 3 * ((2 / Real.pi) * Real.log (Secp256k1.p : ℝ) + 1) < 345 := by
    have hpi_gt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
    have hlog2_lt : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    have h2pi : 2 / Real.pi < 2 / 3.1415 := div_lt_div_of_pos_left two_pos (by norm_num) hpi_gt
    have hlogp_nn : 0 ≤ Real.log (Secp256k1.p : ℝ) := Real.log_nonneg (by exact_mod_cast Secp256k1.p_prime.pos)
    have hlogp_num : Real.log (Secp256k1.p : ℝ) < 256 * 0.6931471808 := by linarith
    nlinarith
  have hsqrt_pos : 0 < Real.sqrt (Secp256k1.p : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr Secp256k1.p_prime.pos)
  have h345 : |∑ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
      (boolSign (decide ((affPointX (k • Secp256k1.G)).val % 2 = 1)) : ℝ)| <
      345 * Real.sqrt (Secp256k1.p : ℝ) := by
    calc _ ≤ 3 * Real.sqrt (Secp256k1.p : ℝ) * ((2 / Real.pi) * Real.log (Secp256k1.p : ℝ) + 1) := hlsb
      _ = (3 * ((2 / Real.pi) * Real.log (Secp256k1.p : ℝ) + 1)) * Real.sqrt (Secp256k1.p : ℝ) := by ring
      _ < 345 * Real.sqrt (Secp256k1.p : ℝ) := mul_lt_mul_of_pos_right hfac_lt hsqrt_pos
  have hsqrt_lt : Real.sqrt (Secp256k1.p : ℝ) < (2 : ℝ) ^ 128 := by
    rw [Real.sqrt_lt' (by positivity)]
    have hp_lt : (Secp256k1.p : ℝ) < (2 : ℝ) ^ 256 := by exact_mod_cast Secp256k1.p_bit_bounds.2
    have hpow : ((2 : ℝ) ^ 128) ^ 2 = (2 : ℝ) ^ 256 := by norm_num
    linarith
  have hrel : 345 * Real.sqrt (Secp256k1.p : ℝ) < ((Secp256k1.n - 1 : ℕ) : ℝ) / (2 : ℝ) ^ 119 := by
    rw [lt_div_iff₀ (by positivity)]
    have hn_ge : 345 * (2 : ℝ) ^ 128 * (2 : ℝ) ^ 119 < ((Secp256k1.n - 1 : ℕ) : ℝ) := by
      have hnat : 345 * 2 ^ 128 * 2 ^ 119 < Secp256k1.n - 1 := by norm_num [Secp256k1.n]
      exact_mod_cast hnat
    nlinarith
  exact ⟨hsin, hlsb, h345, h345.trans hrel⟩

end Section2ConcreteSecp256k1AndUnconditionalBalance

/-! ## Section 3: Front A — Exponential `E1`-Only Circuit & Communication Floors on Taproot / BIP-32 Key-Tweak Parity -/

section Section3FrontATaprootE1Flagships

/-- Explicit genus-1 Lang-sheaf + Artin–Schreier exponential-sum hypothesis `E1` on any
`PrimeWeierstrassFixedGen p n` (identical signature to `Track6.HasLangSheafEllipticBound`;
taken as an explicit theorem hypothesis, ZERO custom axioms, ZERO `G4`!). -/
def HasLangSheafEllipticBound {p n : ℕ} [Fact p.Prime] [Fact n.Prime]
    (E : PrimeWeierstrassFixedGen p n) : Prop :=
  ∀ (α : ZMod n) (ξ η : ZMod p), (ξ ≠ 0 ∨ η ≠ 0) →
    ‖∑ k ∈ Finset.Icc 1 (n - 1),
        (ZMod.stdAddChar (ξ * E.ptX k + η * E.ptY k) : ℂ) *
        (ZMod.stdAddChar (α * (k : ZMod n)) : ℂ)‖ ≤
      (if η ≠ 0 then 4 else 3) * Real.sqrt (p : ℝ)

/-- Concrete genus-1 `E1` exponential-sum hypothesis directly on Satoshi's Bitcoin generator
`Secp256k1.G` (ZERO `G4`, ZERO custom axioms!). -/
def HasSecp256k1LangSheafE1 : Prop :=
  ∀ (α : ZMod Secp256k1.n) (ξ η : ZMod Secp256k1.p), (ξ ≠ 0 ∨ η ≠ 0) →
    ‖∑ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
        (ZMod.stdAddChar (ξ * affPointX (k • Secp256k1.G) + η * affPointY (k • Secp256k1.G)) : ℂ) *
        (ZMod.stdAddChar (α * (k : ZMod Secp256k1.n)) : ℂ)‖ ≤
      (if η ≠ 0 then 4 else 3) * Real.sqrt (Secp256k1.p : ℝ)

/-- Concrete Bitcoin Taproot / BIP-32 / MuSig2 additive key-tweak BIP-340 `y_parity((a + b) • G)`
on `ZMod Secp256k1.n × ZMod Secp256k1.n` (with `y_parity(0) = false`). -/
def secpTaprootYParity (a b : ZMod Secp256k1.n) : Bool :=
  decide ((affPointY ((a + b).val • Secp256k1.G)).val % 2 = 1)

/-- Concrete Bitcoin Taproot / BIP-32 additive key-tweak abscissa parity `LSB(x((a + b) • G))`
on `ZMod Secp256k1.n × ZMod Secp256k1.n` (with `LSB(0) = false`). -/
def secpTaprootXLsb (a b : ZMod Secp256k1.n) : Bool :=
  decide ((affPointX ((a + b).val • Secp256k1.G)).val % 2 = 1)

/-- Concrete 255-bit share Taproot / BIP-32 key-tweak BIP-340 `y_parity((a + b) • G)`
on `Cube 255 × Cube 255` (510 Boolean input bits). -/
def secpTaprootYParityBits (u v : Cube 255) : Bool :=
  secpTaprootYParity (cubeToZMod Secp256k1.n 255 u) (cubeToZMod Secp256k1.n 255 v)

/-- Concrete 255-bit share Taproot / BIP-32 key-tweak `LSB(x((a + b) • G))`
on `Cube 255 × Cube 255` (510 Boolean input bits). -/
def secpTaprootXLsbBits (u v : Cube 255) : Bool :=
  secpTaprootXLsb (cubeToZMod Secp256k1.n 255 u) (cubeToZMod Secp256k1.n 255 v)

/-- Coordinate lifts `ZMod n → ZMod p` for any `PrimeWeierstrassFixedGen p n` (vanishing at `0`). -/
def fixedGenYCoord {p n : ℕ} [Fact p.Prime] [Fact n.Prime]
    (E : PrimeWeierstrassFixedGen p n) (k : ZMod n) : ZMod p :=
  if k = 0 then 0 else E.ptY k.val

def fixedGenXCoord {p n : ℕ} [Fact p.Prime] [Fact n.Prime]
    (E : PrimeWeierstrassFixedGen p n) (k : ZMod n) : ZMod p :=
  if k = 0 then 0 else E.ptX k.val

/-- Forward key-tweak `y_parity((a + b)G)` on any `PrimeWeierstrassFixedGen p n`. -/
def fixedGenTaprootYParity {p n : ℕ} [Fact p.Prime] [Fact n.Prime]
    (E : PrimeWeierstrassFixedGen p n) (a b : ZMod n) : Bool :=
  decide ((fixedGenYCoord E (a + b)).val % 2 = 1)

/-- Forward key-tweak `LSB(x((a + b)G))` on any `PrimeWeierstrassFixedGen p n`. -/
def fixedGenTaprootXLsb {p n : ℕ} [Fact p.Prime] [Fact n.Prime]
    (E : PrimeWeierstrassFixedGen p n) (a b : ZMod n) : Bool :=
  decide ((fixedGenXCoord E (a + b)).val % 2 = 1)

/-- Forward `b`-bit key-tweak `y_parity((a + b)G)` on `Cube b × Cube b`. -/
def fixedGenTaprootYParityBits {p n : ℕ} [Fact p.Prime] [Fact n.Prime]
    (E : PrimeWeierstrassFixedGen p n) (b : ℕ) (u v : Cube b) : Bool :=
  fixedGenTaprootYParity E (cubeToZMod n b u) (cubeToZMod n b v)

/-- Forward `b`-bit key-tweak `LSB(x((a + b)G))` on `Cube b × Cube b`. -/
def fixedGenTaprootXLsbBits {p n : ℕ} [Fact p.Prime] [Fact n.Prime]
    (E : PrimeWeierstrassFixedGen p n) (b : ℕ) (u v : Cube b) : Bool :=
  fixedGenTaprootXLsb E (cubeToZMod n b u) (cubeToZMod n b v)

private lemma clog_ge_succ_of_pow_lt {k d : ℕ} (h : 2 ^ k < d) : k + 1 ≤ Nat.clog 2 d := by
  by_contra hlt
  have hle : Nat.clog 2 d ≤ k := by omega
  have h1 : d ≤ 2 ^ Nat.clog 2 d := Nat.le_pow_clog (by decide) d
  have h2 : 2 ^ Nat.clog 2 d ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hle
  omega

private lemma absSinMean_100_bounds :
    (0.6334 : ℝ) < absSinMean 100 ∧ absSinMean 100 < (0.6335 : ℝ) := by
  have hpi_gt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_lt : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have heq : absSinMean 100 = (400 / 201 : ℝ) / Real.pi := by
    unfold absSinMean; push_cast; ring
  rw [heq]
  constructor
  · rw [lt_div_iff₀ hpi_pos]; nlinarith
  · rw [div_lt_iff₀ hpi_pos]; nlinarith

/-- Reusable numeric transfer helper turning `taproot_keyTweak_master_floors` into ALL EIGHT
concrete lower bounds (`ZMod n` `signRank`/`UPP`, `Cube b` `signRank`/`UPP`, `THR_W ∘ RealLTF`,
`MAJ_s ∘ RealLTF`, concrete `PTFFloor.evalLTF`, and unrestricted `THR_s ∘ THR` via Muroga!). -/
private theorem taproot_numeric_transfer
    {p n b M₀ sr_full_pow sr_cube_pow W_tgt s_thr_tgt : ℕ}
    [hp : Fact p.Prime] [hn : Fact n.Prime]
    (hp3 : 3 ≤ p) (hn3 : 3 ≤ n) (hb1 : 1 ≤ b) (hbn : 2 ^ b ≤ n)
    (hM₀1 : 1 ≤ M₀) (hM₀p : M₀ < p) (hs_thr1 : 1 ≤ s_thr_tgt)
    (f : ZMod n → ZMod p) (hf0 : f 0 = 0)
    {C_E1 : ℝ} (hC_pos : 0 < C_E1)
    (hE1 : ∀ (α : ZMod n) (m : ZMod p), m ≠ 0 →
      ‖∑ k ∈ Finset.Icc 1 (n - 1),
          (ZMod.stdAddChar (m * f (k : ZMod n)) : ℂ) *
          (ZMod.stdAddChar (α * (k : ZMod n)) : ℂ)‖ ≤ C_E1 * Real.sqrt (p : ℝ))
    (hsr_full : ((2 : ℝ) ^ sr_full_pow) *
        (C_E1 * Real.sqrt (p : ℝ) + absSinMean M₀ * (C_E1 * Real.sqrt (p : ℝ) + 1)) <
      absSinMean M₀ * (n : ℝ))
    (hsr_cube : ((2 : ℝ) ^ sr_cube_pow) *
        (C_E1 * Real.sqrt (p : ℝ) + absSinMean M₀ * (C_E1 * Real.sqrt (p : ℝ) + 1)) <
      absSinMean M₀ * ((2 : ℝ) ^ b))
    (hW_ineq : (W_tgt : ℝ) * (stairConst (2 ^ b) + 1) * (C_E1 * Real.sqrt (p : ℝ)) +
        absSinMean M₀ * (C_E1 * Real.sqrt (p : ℝ) + 1) <
      absSinMean M₀ * ((2 : ℝ) ^ b))
    (hmuroga : murogaWeightBound (s_thr_tgt - 1) ≤ W_tgt) :
    let F_full : ZMod n → ZMod n → Bool := fun a c => decide ((f (a + c)).val % 2 = 1)
    let F_cube : Cube b → Cube b → Bool := fun u v => F_full (cubeToZMod n b u) (cubeToZMod n b v)
    (2 ^ sr_full_pow < signRank (boolSignMatrix F_full)) ∧
    (∀ P : UPPProtocol (ZMod n) (ZMod n), P.Computes F_full → sr_full_pow + 1 ≤ P.depth) ∧
    (2 ^ sr_cube_pow < signRank (boolSignMatrix F_cube)) ∧
    (∀ P : UPPProtocol (Cube b) (Cube b), P.Computes F_cube → sr_cube_pow + 1 ≤ P.depth) ∧
    (∀ {s : ℕ} (C : ThrOfLTF s (Cube b) (Cube b)), (∀ u v, C.eval u v = F_cube u v) → W_tgt < C.weightSum) ∧
    (∀ {s : ℕ} (C : MajOfLTF s (Cube b) (Cube b)), (∀ u v, C.eval u v = F_cube u v) → W_tgt < s) ∧
    (∀ {s : ℕ} (w : Fin s → Fin (b + b) → ℤ) (θ : Fin s → ℤ) (topThr : ℤ),
      (∀ u v : Cube b,
        decide (topThr ≤ ∑ i : Fin s, if evalLTF (w i) (θ i) (Fin.append u v) then (1 : ℤ) else 0) =
          F_cube u v) →
      W_tgt < s) ∧
    (∀ {s : ℕ} (C : RealThrOfLTF s (Cube b) (Cube b)), (∀ u v, C.eval u v = F_cube u v) → s_thr_tgt ≤ s) := by
  intro F_full F_cube
  obtain ⟨h1, h2, h3, h4, h5⟩ := taproot_keyTweak_master_floors hp3 hn3 f hf0 hC_pos.le hE1 hM₀1 hM₀p hb1 hbn
  set μ : ℝ := absSinMean M₀
  set B_M : ℝ := C_E1 * Real.sqrt (p : ℝ)
  set B_E : ℝ := μ * (C_E1 * Real.sqrt (p : ℝ) + 1)
  have hμ_pos : 0 < μ := absSinMean_pos hM₀1
  have hBM_pos : 0 < B_M := mul_pos hC_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp.out.pos))
  have hBE_pos : 0 < B_E := mul_pos hμ_pos (by linarith)
  have hsr_full_nat : 2 ^ sr_full_pow < signRank (boolSignMatrix F_full) := by
    have hlt_r : ((2 ^ sr_full_pow : ℕ) : ℝ) < (signRank (boolSignMatrix F_full) : ℝ) := by
      push_cast
      have hprod : ((2 : ℝ) ^ sr_full_pow) * (B_M + B_E) < (signRank (boolSignMatrix F_full) : ℝ) * (B_M + B_E) :=
        lt_of_lt_of_le hsr_full h1
      exact lt_of_mul_lt_mul_right hprod (by linarith)
    exact Nat.cast_lt.mp hlt_r
  have hsr_cube_nat : 2 ^ sr_cube_pow < signRank (boolSignMatrix F_cube) := by
    have hlt_r : ((2 ^ sr_cube_pow : ℕ) : ℝ) < (signRank (boolSignMatrix F_cube) : ℝ) := by
      push_cast
      have hprod : ((2 : ℝ) ^ sr_cube_pow) * (B_M + B_E) < (signRank (boolSignMatrix F_cube) : ℝ) * (B_M + B_E) :=
        lt_of_lt_of_le hsr_cube h3
      exact lt_of_mul_lt_mul_right hprod (by linarith)
    exact Nat.cast_lt.mp hlt_r
  have hgap : B_M + B_E < μ * ((2 : ℝ) ^ b) := by
    have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ sr_cube_pow := by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ sr_cube_pow)
    nlinarith
  have hthr_floor : ∀ {s : ℕ} (C : ThrOfLTF s (Cube b) (Cube b)),
      (∀ u v, C.eval u v = F_cube u v) → W_tgt < C.weightSum := by
    intro s C hC
    have hfl := h5 hgap C hC
    have hst_pos : 0 < (stairConst (2 ^ b) + 1) * B_M := by
      have hst_nn : 0 ≤ stairConst (2 ^ b) := by
        unfold stairConst
        refine mul_nonneg (by positivity) (Finset.sum_nonneg fun r hr => ?_)
        have hr' : r < 2 ^ b := Finset.mem_range.mp hr
        have hm_pos : (0 : ℝ) < ((2 ^ b : ℕ) : ℝ) := by positivity
        have hsin : 0 < Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * ((2 ^ b : ℕ) : ℝ))) := by
          apply Real.sin_pos_of_pos_of_lt_pi
          · positivity
          · have hr2 : (2 * (r : ℝ) + 1) < 2 * ((2 ^ b : ℕ) : ℝ) := by
              exact_mod_cast (show 2 * r + 1 < 2 * 2 ^ b by omega)
            rw [div_lt_iff₀ (by positivity)]
            nlinarith [Real.pi_pos]
        exact div_nonneg zero_le_one hsin.le
      nlinarith
    have hlt_r : (W_tgt : ℝ) < (C.weightSum : ℝ) := by
      have hprod : (W_tgt : ℝ) * ((stairConst (2 ^ b) + 1) * B_M) <
          (C.weightSum : ℝ) * ((stairConst (2 ^ b) + 1) * B_M) := by linarith
      exact lt_of_mul_lt_mul_right hprod hst_pos.le
    exact Nat.cast_lt.mp hlt_r
  have hmaj_floor : ∀ {s : ℕ} (C : MajOfLTF s (Cube b) (Cube b)),
      (∀ u v, C.eval u v = F_cube u v) → W_tgt < s := by
    intro s C hC
    have h := hthr_floor C.toThrOfLTF (fun u v => by
      unfold ThrOfLTF.eval MajOfLTF.toThrOfLTF; exact hC u v)
    simpa [MajOfLTF.weightSum_toThrOfLTF] using h
  refine ⟨hsr_full_nat,
    fun P hP => le_trans (clog_ge_succ_of_pow_lt hsr_full_nat) (h2 P hP),
    hsr_cube_nat,
    fun P hP => le_trans (clog_ge_succ_of_pow_lt hsr_cube_nat) (h4 P hP),
    hthr_floor,
    hmaj_floor,
    ?_,
    ?_⟩
  · intro s w θ topThr hC
    let C : MajOfLTF s (Cube b) (Cube b) :=
      { gates := fun i => SeparableLTF.ofEvalLTF (w i) (θ i)
        threshold := topThr }
    refine hmaj_floor C fun u v => ?_
    unfold MajOfLTF.eval
    simp only [C, SeparableLTF.eval_ofEvalLTF]
    exact hC u v
  · intro s C hC
    have hlt := realThrOfLTF_gates_lower_of_weightSum_lower
      (W_min := W_tgt) (P := fun _ _ => True) (f := F_cube)
      (fun T hT => hthr_floor T fun u v => hT u v trivial)
      C (fun u v _ => hC u v)
    have hsucc := succ_le_of_murogaWeightBound_gt (s₀ := s_thr_tgt - 1) (B := W_tgt) hlt hmuroga
    omega

/-- Helper: zero-count bound for `taproot_direct_signMatrix_hasOpNormLe` without reducing concrete `Finset.Icc`. -/
private lemma card_filter_le_zero_of_forall_ne {s : Finset ℕ} {p : ℕ → Prop} [DecidablePred p]
    (h : ∀ k ∈ s, ¬ p k) : (s.filter p).card ≤ 0 := by
  rw [Finset.filter_eq_empty_iff.mpr h]; simp

/-- Helper: extract 1D `E1` bound for `f(k) = affPointY (k.val • G)` or `affPointX (k.val • G)`
from `HasSecp256k1LangSheafE1`. -/
private lemma secp256k1_E1_to_coord (hE1 : HasSecp256k1LangSheafE1) :
    (∀ (α : ZMod Secp256k1.n) (m : ZMod Secp256k1.p), m ≠ 0 →
      ‖∑ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
          (ZMod.stdAddChar (m * affPointY (((k : ZMod Secp256k1.n)).val • Secp256k1.G)) : ℂ) *
          (ZMod.stdAddChar (α * (k : ZMod Secp256k1.n)) : ℂ)‖ ≤
        4 * Real.sqrt (Secp256k1.p : ℝ)) ∧
    (∀ (α : ZMod Secp256k1.n) (m : ZMod Secp256k1.p), m ≠ 0 →
      ‖∑ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
          (ZMod.stdAddChar (m * affPointX (((k : ZMod Secp256k1.n)).val • Secp256k1.G)) : ℂ) *
          (ZMod.stdAddChar (α * (k : ZMod Secp256k1.n)) : ℂ)‖ ≤
        3 * Real.sqrt (Secp256k1.p : ℝ)) := by
  have hval_k : ∀ k ∈ Finset.Icc 1 (Secp256k1.n - 1), ((k : ZMod Secp256k1.n)).val = k := fun k hk => by
    have := (Finset.mem_Icc.mp hk).2
    have hpos : 0 < Secp256k1.n := Secp256k1.n_prime.pos
    exact ZMod.val_natCast_of_lt (by omega)
  constructor
  · intro α m hm
    have h := hE1 α 0 m (Or.inr hm)
    simp only [zero_mul, zero_add] at h
    rw [ite_eq_left_iff.mpr (fun h' => absurd hm h')] at h
    convert h using 2
    exact Finset.sum_congr rfl fun k hk => by rw [hval_k k hk]
  · intro α m hm
    have h := hE1 α m 0 (Or.inl hm)
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_mul, add_zero] at h
    convert h using 2
    exact Finset.sum_congr rfl fun k hk => by rw [hval_k k hk]

/-- Helper: extract 1D `E1` bound for `fixedGenYCoord E` and `fixedGenXCoord E`
from `HasLangSheafEllipticBound E`. -/
private lemma fixedGen_E1_to_coord {p n : ℕ} [Fact p.Prime] [hn : Fact n.Prime]
    (E : PrimeWeierstrassFixedGen p n) (hE1 : HasLangSheafEllipticBound E) :
    (∀ (α : ZMod n) (m : ZMod p), m ≠ 0 →
      ‖∑ k ∈ Finset.Icc 1 (n - 1),
          (ZMod.stdAddChar (m * fixedGenYCoord E (k : ZMod n)) : ℂ) *
          (ZMod.stdAddChar (α * (k : ZMod n)) : ℂ)‖ ≤ 4 * Real.sqrt (p : ℝ)) ∧
    (∀ (α : ZMod n) (m : ZMod p), m ≠ 0 →
      ‖∑ k ∈ Finset.Icc 1 (n - 1),
          (ZMod.stdAddChar (m * fixedGenXCoord E (k : ZMod n)) : ℂ) *
          (ZMod.stdAddChar (α * (k : ZMod n)) : ℂ)‖ ≤ 3 * Real.sqrt (p : ℝ)) := by
  have hk_ne : ∀ k ∈ Finset.Icc 1 (n - 1), (k : ZMod n) ≠ 0 := fun k hk h0 => by
    have hk' := Finset.mem_Icc.mp hk
    have hpos : 0 < n := hn.out.pos
    have hv := ZMod.val_natCast_of_lt (by omega : k < n)
    rw [h0, ZMod.val_zero] at hv; omega
  have hval_k : ∀ k ∈ Finset.Icc 1 (n - 1), ((k : ZMod n)).val = k := fun k hk => by
    have := (Finset.mem_Icc.mp hk).2
    have hpos : 0 < n := hn.out.pos
    exact ZMod.val_natCast_of_lt (by omega)
  constructor
  · intro α m hm
    have h := hE1 α 0 m (Or.inr hm)
    simp only [zero_mul, zero_add] at h
    rw [ite_eq_left_iff.mpr (fun h' => absurd hm h')] at h
    convert h using 2
    exact Finset.sum_congr rfl fun k hk => by simp only [fixedGenYCoord, hk_ne k hk, ↓reduceIte, hval_k k hk]
  · intro α m hm
    have h := hE1 α m 0 (Or.inl hm)
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_mul, add_zero] at h
    convert h using 2
    exact Finset.sum_congr rfl fun k hk => by simp only [fixedGenXCoord, hk_ne k hk, ↓reduceIte, hval_k k hk]

/-- Numeric inequality certificates for `secp256k1` (`M₀ = 100`, `b = 255`) at `C_E1 = 4` (`y_parity`)
and `C_E1 = 3` (`x_lsb`). -/
private lemma secp256k1_taproot_numeric_certs :
    let μ : ℝ := absSinMean 100
    let sp : ℝ := Real.sqrt (Secp256k1.p : ℝ)
    (((2 : ℝ) ^ 124) * (4 * sp + μ * (4 * sp + 1)) < μ * (Secp256k1.n : ℝ)) ∧
    (((2 : ℝ) ^ 123) * (4 * sp + μ * (4 * sp + 1)) < μ * ((2 : ℝ) ^ 255)) ∧
    (((2 ^ 117 : ℕ) : ℝ) * (stairConst (2 ^ 255) + 1) * (4 * sp) + μ * (4 * sp + 1) < μ * ((2 : ℝ) ^ 255)) ∧
    (((2 : ℝ) ^ 125) * (3 * sp + μ * (3 * sp + 1)) < μ * (Secp256k1.n : ℝ)) ∧
    (((2 : ℝ) ^ 124) * (3 * sp + μ * (3 * sp + 1)) < μ * ((2 : ℝ) ^ 255)) ∧
    (((2 ^ 117 : ℕ) : ℝ) * (stairConst (2 ^ 255) + 1) * (3 * sp) + μ * (3 * sp + 1) < μ * ((2 : ℝ) ^ 255)) := by
  intro μ sp
  obtain ⟨hμ_lo, hμ_hi⟩ := absSinMean_100_bounds
  change (0.6334 : ℝ) < μ at hμ_lo
  change μ < (0.6335 : ℝ) at hμ_hi
  have hsp_lt : sp < (2 : ℝ) ^ 128 := by
    rw [Real.sqrt_lt' (by positivity)]
    have hp_lt : (Secp256k1.p : ℝ) < (2 : ℝ) ^ 256 := by exact_mod_cast Secp256k1.p_bit_bounds.2
    have hpow : ((2 : ℝ) ^ 128) ^ 2 = (2 : ℝ) ^ 256 := by norm_num
    linarith
  have hsp_pos : 0 < sp := Real.sqrt_pos.mpr (Nat.cast_pos.mpr Secp256k1.p_prime.pos)
  have hn_gt : (1999 / 1000 : ℝ) * (2 : ℝ) ^ 255 < (Secp256k1.n : ℝ) := by
    have hnat : 1999 * 2 ^ 255 < 1000 * Secp256k1.n := by norm_num [Secp256k1.n]
    have hreal : (1999 : ℝ) * (2 : ℝ) ^ 255 < (1000 : ℝ) * (Secp256k1.n : ℝ) := by exact_mod_cast hnat
    linarith
  have hst : stairConst (2 ^ 255) + 1 ≤ (116 : ℝ) := by
    have h1 := stairConst_two_pow_sharp (by decide : 1 ≤ 255)
    have hpi_gt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
    have hpi_lt : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
    have hlog2_lt : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    have h4pi : 4 / Real.pi < 4 / 3.1415 := div_lt_div_of_pos_left (by norm_num) (by norm_num) hpi_gt
    have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h254 : (((255 - 1 : ℕ) : ℝ)) = 254 := by norm_num
    have h2 : 1 + (1 / 2 : ℝ) * 254 * Real.log 2 ≤ 1 + (1 / 2 : ℝ) * 254 * 0.6931471808 := by linarith
    have h3 : (4 / Real.pi) * (1 + (1 / 2 : ℝ) * 254 * Real.log 2) ≤
        (4 / 3.1415) * (1 + (1 / 2 : ℝ) * 254 * 0.6931471808) :=
      mul_le_mul h4pi.le h2 (by positivity) (by positivity)
    rw [h254] at h1
    calc stairConst (2 ^ 255) + 1
        ≤ (4 / Real.pi) * (1 + (1 / 2 : ℝ) * 254 * Real.log 2) + Real.pi / 14 + 1 := by linarith [h1]
      _ ≤ (4 / 3.1415) * (1 + (1 / 2 : ℝ) * 254 * 0.6931471808) + 3.1416 / 14 + 1 := by linarith [h3, hpi_lt]
      _ ≤ 116 := by norm_num
  have h2_128 : (1 : ℝ) ≤ (2 : ℝ) ^ 128 := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have h2_117 : (1 : ℝ) ≤ (2 : ℝ) ^ 117 := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have h2_255_pos : (0 : ℝ) < (2 : ℝ) ^ 255 := by positivity
  have h2_255_eq1 : (2 : ℝ) ^ 255 = (2 : ℝ) ^ 124 * (2 : ℝ) ^ 128 * 8 := by norm_num
  have h2_255_eq2 : (2 : ℝ) ^ 255 = (2 : ℝ) ^ 123 * (2 : ℝ) ^ 128 * 16 := by norm_num
  have h2_255_eq3 : (2 : ℝ) ^ 255 = (2 : ℝ) ^ 117 * (2 : ℝ) ^ 128 * 1024 := by norm_num
  have h2_255_eq4 : (2 : ℝ) ^ 255 = (2 : ℝ) ^ 125 * (2 : ℝ) ^ 128 * 4 := by norm_num
  have hpow117 : ((2 ^ 117 : ℕ) : ℝ) = (2 : ℝ) ^ 117 := by rw [Nat.cast_pow, Nat.cast_ofNat]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `2^124 * (4 sp + μ (4 sp + 1)) < μ * n`
    have h1 : 4 * sp + μ * (4 * sp + 1) < (4 * 1.6335 + 1) * (2 : ℝ) ^ 128 := by nlinarith
    have h2 : (2 : ℝ) ^ 124 * (4 * sp + μ * (4 * sp + 1)) <
        (4 * 1.6335 + 1) * ((2 : ℝ) ^ 124 * (2 : ℝ) ^ 128) := by nlinarith
    have h3 : (4 * 1.6335 + 1) * ((2 : ℝ) ^ 124 * (2 : ℝ) ^ 128) <
        0.6334 * (1999 / 1000) * (2 : ℝ) ^ 255 := by rw [h2_255_eq1]; nlinarith
    have h4 : 0.6334 * (1999 / 1000) * (2 : ℝ) ^ 255 < μ * (Secp256k1.n : ℝ) := by nlinarith
    linarith
  · -- `2^123 * (4 sp + μ (4 sp + 1)) < μ * 2^255`
    have h1 : 4 * sp + μ * (4 * sp + 1) < (4 * 1.6335 + 1) * (2 : ℝ) ^ 128 := by nlinarith
    have h2 : (2 : ℝ) ^ 123 * (4 * sp + μ * (4 * sp + 1)) <
        (4 * 1.6335 + 1) * ((2 : ℝ) ^ 123 * (2 : ℝ) ^ 128) := by nlinarith
    have h3 : (4 * 1.6335 + 1) * ((2 : ℝ) ^ 123 * (2 : ℝ) ^ 128) < 0.6334 * (2 : ℝ) ^ 255 := by
      rw [h2_255_eq2]; nlinarith
    nlinarith
  · -- `2^117 * (stairConst(2^255)+1) * 4 sp + μ (4 sp + 1) < μ * 2^255`
    rw [hpow117]
    have h1 : (2 : ℝ) ^ 117 * (stairConst (2 ^ 255) + 1) * (4 * sp) ≤
        (2 : ℝ) ^ 117 * 116 * (4 * sp) := by nlinarith
    have h2 : (2 : ℝ) ^ 117 * 116 * (4 * sp) + μ * (4 * sp + 1) <
        470 * ((2 : ℝ) ^ 117 * (2 : ℝ) ^ 128) := by nlinarith
    have h3 : 470 * ((2 : ℝ) ^ 117 * (2 : ℝ) ^ 128) < 0.6334 * (2 : ℝ) ^ 255 := by
      rw [h2_255_eq3]; nlinarith
    nlinarith
  · -- `2^125 * (3 sp + μ (3 sp + 1)) < μ * n` (sharp: `3 * 1.6335 = 4.9005 < 5.0646 = 0.6334 * 1.999 * 4`!)
    have h1 : 3 * sp + μ * (3 * sp + 1) < (4.901 : ℝ) * (2 : ℝ) ^ 128 := by
      have hbig : (10000 : ℝ) < (2 : ℝ) ^ 128 := by norm_num
      nlinarith
    have h2 : (2 : ℝ) ^ 125 * (3 * sp + μ * (3 * sp + 1)) <
        4.901 * ((2 : ℝ) ^ 125 * (2 : ℝ) ^ 128) := by nlinarith
    have h3 : 4.901 * ((2 : ℝ) ^ 125 * (2 : ℝ) ^ 128) <
        0.6334 * (1999 / 1000) * (2 : ℝ) ^ 255 := by rw [h2_255_eq4]; nlinarith
    have h4 : 0.6334 * (1999 / 1000) * (2 : ℝ) ^ 255 < μ * (Secp256k1.n : ℝ) := by nlinarith
    linarith
  · -- `2^124 * (3 sp + μ (3 sp + 1)) < μ * 2^255` (`4.901 < 5.0672 = 0.6334 * 8`)
    have h1 : 3 * sp + μ * (3 * sp + 1) < (4.901 : ℝ) * (2 : ℝ) ^ 128 := by
      have hbig : (10000 : ℝ) < (2 : ℝ) ^ 128 := by norm_num
      nlinarith
    have h2 : (2 : ℝ) ^ 124 * (3 * sp + μ * (3 * sp + 1)) <
        4.901 * ((2 : ℝ) ^ 124 * (2 : ℝ) ^ 128) := by nlinarith
    have h3 : 4.901 * ((2 : ℝ) ^ 124 * (2 : ℝ) ^ 128) < 0.6334 * (2 : ℝ) ^ 255 := by
      rw [h2_255_eq1]; nlinarith
    nlinarith
  · -- `2^117 * (stairConst(2^255)+1) * 3 sp + μ (3 sp + 1) < μ * 2^255`
    rw [hpow117]
    have h1 : (2 : ℝ) ^ 117 * (stairConst (2 ^ 255) + 1) * (3 * sp) ≤
        (2 : ℝ) ^ 117 * 116 * (3 * sp) := by nlinarith
    have h2 : (2 : ℝ) ^ 117 * 116 * (3 * sp) + μ * (3 * sp + 1) <
        360 * ((2 : ℝ) ^ 117 * (2 : ℝ) ^ 128) := by nlinarith
    have h3 : 360 * ((2 : ℝ) ^ 117 * (2 : ℝ) ^ 128) < 0.6334 * (2 : ℝ) ^ 255 := by
      rw [h2_255_eq3]; nlinarith
    nlinarith

/-- Numeric inequality certificates for NIST `P-521` (`M₀ = 100`, `b = 520`) at `C_E1 = 4` (`y_parity`)
and `C_E1 = 3` (`x_lsb`). -/
private lemma p521_taproot_numeric_certs :
    let μ : ℝ := absSinMean 100
    let sp : ℝ := Real.sqrt (p521_p : ℝ)
    (((2 : ℝ) ^ 257) * (4 * sp + μ * (4 * sp + 1)) < μ * (p521_n : ℝ)) ∧
    (((2 : ℝ) ^ 256) * (4 * sp + μ * (4 * sp + 1)) < μ * ((2 : ℝ) ^ 520)) ∧
    (((2 ^ 248 : ℕ) : ℝ) * (stairConst (2 ^ 520) + 1) * (4 * sp) + μ * (4 * sp + 1) < μ * ((2 : ℝ) ^ 520)) ∧
    (((2 : ℝ) ^ 257) * (3 * sp + μ * (3 * sp + 1)) < μ * (p521_n : ℝ)) ∧
    (((2 : ℝ) ^ 256) * (3 * sp + μ * (3 * sp + 1)) < μ * ((2 : ℝ) ^ 520)) ∧
    (((9 * 2 ^ 246 : ℕ) : ℝ) * (stairConst (2 ^ 520) + 1) * (3 * sp) + μ * (3 * sp + 1) < μ * ((2 : ℝ) ^ 520)) := by
  intro μ sp
  obtain ⟨hμ_lo, hμ_hi⟩ := absSinMean_100_bounds
  change (0.6334 : ℝ) < μ at hμ_lo
  change μ < (0.6335 : ℝ) at hμ_hi
  have hsp_lt : sp < (141422 / 100000 : ℝ) * (2 : ℝ) ^ 260 := by
    rw [Real.sqrt_lt' (by positivity)]
    have hp_lt : (p521_p : ℝ) < (2 : ℝ) ^ 521 := by
      have : p521_p < 2 ^ 521 := by rw [p521_params_and_q4_disc_cert.1]; omega
      exact_mod_cast this
    have hpow : ((141422 / 100000 : ℝ) * (2 : ℝ) ^ 260) ^ 2 =
        (141422 / 100000 : ℝ) ^ 2 / 2 * (2 : ℝ) ^ 521 := by
      rw [mul_pow, ← pow_mul]
      have h521 : (2 : ℝ) ^ (260 * 2) = (2 : ℝ) ^ 521 / 2 := by
        rw [show (521 : ℕ) = 520 + 1 by rfl, pow_succ]; ring
      rw [h521]; ring
    have hcoef : (1 : ℝ) < (141422 / 100000 : ℝ) ^ 2 / 2 := by norm_num
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ 521 := by positivity
    nlinarith
  have hsp_pos : 0 < sp := Real.sqrt_pos.mpr (by
    have : 0 < p521_p := by rw [p521_params_and_q4_disc_cert.1]; positivity
    exact_mod_cast this)
  have hn_gt : (1999 / 1000 : ℝ) * (2 : ℝ) ^ 520 < (p521_n : ℝ) := by
    have hnat : 1999 * 2 ^ 520 < 1000 * p521_n := by norm_num [p521_n]
    have hreal : (1999 : ℝ) * (2 : ℝ) ^ 520 < (1000 : ℝ) * (p521_n : ℝ) := by exact_mod_cast hnat
    linarith
  have hst : stairConst (2 ^ 520) + 1 ≤ (233 : ℝ) := by
    have h1 := stairConst_two_pow_sharp (by decide : 1 ≤ 520)
    have hpi_gt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
    have hpi_lt : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
    have hlog2_lt : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    have h4pi : 4 / Real.pi < 4 / 3.1415 := div_lt_div_of_pos_left (by norm_num) (by norm_num) hpi_gt
    have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h519 : (((520 - 1 : ℕ) : ℝ)) = 519 := by norm_num
    have h2 : 1 + (1 / 2 : ℝ) * 519 * Real.log 2 ≤ 1 + (1 / 2 : ℝ) * 519 * 0.6931471808 := by linarith
    have h3 : (4 / Real.pi) * (1 + (1 / 2 : ℝ) * 519 * Real.log 2) ≤
        (4 / 3.1415) * (1 + (1 / 2 : ℝ) * 519 * 0.6931471808) :=
      mul_le_mul h4pi.le h2 (by positivity) (by positivity)
    rw [h519] at h1
    calc stairConst (2 ^ 520) + 1
        ≤ (4 / Real.pi) * (1 + (1 / 2 : ℝ) * 519 * Real.log 2) + Real.pi / 14 + 1 := by linarith [h1]
      _ ≤ (4 / 3.1415) * (1 + (1 / 2 : ℝ) * 519 * 0.6931471808) + 3.1416 / 14 + 1 := by linarith [h3, hpi_lt]
      _ ≤ 233 := by norm_num
  have hbig260 : (100000 : ℝ) < (2 : ℝ) ^ 260 := by norm_num
  have h2_248 : (1 : ℝ) ≤ (2 : ℝ) ^ 248 := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have h2_246 : (1 : ℝ) ≤ (2 : ℝ) ^ 246 := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have h2_520_pos : (0 : ℝ) < (2 : ℝ) ^ 520 := by positivity
  have h2_520_eq1 : (2 : ℝ) ^ 520 = (2 : ℝ) ^ 257 * (2 : ℝ) ^ 260 * 8 := by
    rw [show (520 : ℕ) = 257 + 260 + 3 by rfl, pow_add, pow_add]; norm_num
  have h2_520_eq2 : (2 : ℝ) ^ 520 = (2 : ℝ) ^ 256 * (2 : ℝ) ^ 260 * 16 := by
    rw [show (520 : ℕ) = 256 + 260 + 4 by rfl, pow_add, pow_add]; norm_num
  have h2_520_eq3 : (2 : ℝ) ^ 520 = (2 : ℝ) ^ 248 * (2 : ℝ) ^ 260 * 4096 := by
    rw [show (520 : ℕ) = 248 + 260 + 12 by rfl, pow_add, pow_add]; norm_num
  have h2_520_eq4 : (2 : ℝ) ^ 520 = (2 : ℝ) ^ 246 * (2 : ℝ) ^ 260 * 16384 := by
    rw [show (520 : ℕ) = 246 + 260 + 14 by rfl, pow_add, pow_add]; norm_num
  have hpow248 : ((2 ^ 248 : ℕ) : ℝ) = (2 : ℝ) ^ 248 := by rw [Nat.cast_pow, Nat.cast_ofNat]
  have hpow246 : ((9 * 2 ^ 246 : ℕ) : ℝ) = 9 * (2 : ℝ) ^ 246 := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `2^257 * (4 sp + μ (4 sp + 1)) < μ * n` (`9.2405 < 10.129 = 0.6334 * 1.999 * 8`)
    have h1 : 4 * sp + μ * (4 * sp + 1) < (9.25 : ℝ) * (2 : ℝ) ^ 260 := by nlinarith
    have h2 : (2 : ℝ) ^ 257 * (4 * sp + μ * (4 * sp + 1)) < 9.25 * ((2 : ℝ) ^ 257 * (2 : ℝ) ^ 260) := by nlinarith
    have h3 : 9.25 * ((2 : ℝ) ^ 257 * (2 : ℝ) ^ 260) < 0.6334 * (1999 / 1000) * (2 : ℝ) ^ 520 := by
      rw [h2_520_eq1]; nlinarith
    have h4 : 0.6334 * (1999 / 1000) * (2 : ℝ) ^ 520 < μ * (p521_n : ℝ) := by nlinarith
    linarith
  · -- `2^256 * (4 sp + μ (4 sp + 1)) < μ * 2^520` (`9.25 < 10.1344 = 0.6334 * 16`)
    have h1 : 4 * sp + μ * (4 * sp + 1) < (9.25 : ℝ) * (2 : ℝ) ^ 260 := by nlinarith
    have h2 : (2 : ℝ) ^ 256 * (4 * sp + μ * (4 * sp + 1)) < 9.25 * ((2 : ℝ) ^ 256 * (2 : ℝ) ^ 260) := by nlinarith
    have h3 : 9.25 * ((2 : ℝ) ^ 256 * (2 : ℝ) ^ 260) < 0.6334 * (2 : ℝ) ^ 520 := by
      rw [h2_520_eq2]; nlinarith
    nlinarith
  · -- `2^248 * 233 * 4 * sp + B_E < μ * 2^520` (`1320 < 2594.4 = 0.6334 * 4096`)
    rw [hpow248]
    have h1 : (2 : ℝ) ^ 248 * (stairConst (2 ^ 520) + 1) * (4 * sp) ≤
        (2 : ℝ) ^ 248 * 233 * (4 * sp) := by nlinarith
    have h2 : (2 : ℝ) ^ 248 * 233 * (4 * sp) + μ * (4 * sp + 1) <
        1350 * ((2 : ℝ) ^ 248 * (2 : ℝ) ^ 260) := by nlinarith
    have h3 : 1350 * ((2 : ℝ) ^ 248 * (2 : ℝ) ^ 260) < 0.6334 * (2 : ℝ) ^ 520 := by
      rw [h2_520_eq3]; nlinarith
    nlinarith
  · -- `2^257 * (3 sp + μ (3 sp + 1)) < μ * n`
    have h1 : 3 * sp + μ * (3 * sp + 1) < (7.0 : ℝ) * (2 : ℝ) ^ 260 := by nlinarith
    have h2 : (2 : ℝ) ^ 257 * (3 * sp + μ * (3 * sp + 1)) < 7.0 * ((2 : ℝ) ^ 257 * (2 : ℝ) ^ 260) := by nlinarith
    have h3 : 7.0 * ((2 : ℝ) ^ 257 * (2 : ℝ) ^ 260) < 0.6334 * (1999 / 1000) * (2 : ℝ) ^ 520 := by
      rw [h2_520_eq1]; nlinarith
    have h4 : 0.6334 * (1999 / 1000) * (2 : ℝ) ^ 520 < μ * (p521_n : ℝ) := by nlinarith
    linarith
  · -- `2^256 * (3 sp + μ (3 sp + 1)) < μ * 2^520`
    have h1 : 3 * sp + μ * (3 * sp + 1) < (7.0 : ℝ) * (2 : ℝ) ^ 260 := by nlinarith
    have h2 : (2 : ℝ) ^ 256 * (3 * sp + μ * (3 * sp + 1)) < 7.0 * ((2 : ℝ) ^ 256 * (2 : ℝ) ^ 260) := by nlinarith
    have h3 : 7.0 * ((2 : ℝ) ^ 256 * (2 : ℝ) ^ 260) < 0.6334 * (2 : ℝ) ^ 520 := by
      rw [h2_520_eq2]; nlinarith
    nlinarith
  · -- `9 * 2^246 * 233 * 3 * sp + B_E < μ * 2^520` (`8900 < 10377.6 = 0.6334 * 16384`)
    rw [hpow246]
    have h1 : 9 * (2 : ℝ) ^ 246 * (stairConst (2 ^ 520) + 1) * (3 * sp) ≤
        9 * (2 : ℝ) ^ 246 * 233 * (3 * sp) := by nlinarith
    have h2 : 9 * (2 : ℝ) ^ 246 * 233 * (3 * sp) + μ * (3 * sp + 1) <
        9000 * ((2 : ℝ) ^ 246 * (2 : ℝ) ^ 260) := by nlinarith
    have h3 : 9000 * ((2 : ℝ) ^ 246 * (2 : ℝ) ^ 260) < 0.6334 * (2 : ℝ) ^ 520 := by
      rw [h2_520_eq4]; nlinarith
    nlinarith

/-- `[BREAKTHROUGH — FRONT A1]` **Exponential Non-Generic Circuit & Communication Lower Bounds on
Literal Bitcoin Taproot / BIP-32 Key-Tweak BIP-340 `y_parity((a + b) • G)` (ONLY `E1`, ZERO `G4`!):**
Wired directly to Satoshi's concrete `Secp256k1.G`! Under `HasSecp256k1LangSheafE1` ALONE:
1. Full-group `ZMod n` sign-rank: **`2 ^ 124 < signRank`** (`> 2.12 × 10^37`);
2. Full-group `UPP` unbounded-error communication: **`125 ≤ P.depth`** bits;
3. 255-bit share (`Cube 255`) sign-rank: **`2 ^ 123 < signRank`**;
4. 255-bit share `UPP` communication: **`124 ≤ P.depth`** bits;
5. Depth-2 `THR_W ∘ RealLTF` weight-sum: **`2 ^ 117 < C.weightSum`** (`> 1.66 × 10^35`);
6. Depth-2 `MAJ_s ∘ RealLTF` gate count: **`2 ^ 117 < s`**;
7. Concrete 510-bit `PTFFloor.evalLTF` majority gate count: **`2 ^ 117 < s`**;
8. Unrestricted real-weight depth-2 `THR_s ∘ THR` (`RealThrOfLTF`): **`57 ≤ s`** gates!
*(Honest scope: forward key-tweak parity `(a, b) ↦ y_parity((a + b) • G)`, conditional ONLY on `E1`.)* -/
theorem secp256k1_taproot_yParity_E1_floors (hE1 : HasSecp256k1LangSheafE1) :
    (2 ^ 124 < signRank (boolSignMatrix secpTaprootYParity)) ∧
    (∀ P : UPPProtocol (ZMod Secp256k1.n) (ZMod Secp256k1.n),
      P.Computes secpTaprootYParity → 125 ≤ P.depth) ∧
    (2 ^ 123 < signRank (boolSignMatrix secpTaprootYParityBits)) ∧
    (∀ P : UPPProtocol (Cube 255) (Cube 255),
      P.Computes secpTaprootYParityBits → 124 ≤ P.depth) ∧
    (∀ {s : ℕ} (C : ThrOfLTF s (Cube 255) (Cube 255)),
      (∀ u v, C.eval u v = secpTaprootYParityBits u v) → 2 ^ 117 < C.weightSum) ∧
    (∀ {s : ℕ} (C : MajOfLTF s (Cube 255) (Cube 255)),
      (∀ u v, C.eval u v = secpTaprootYParityBits u v) → 2 ^ 117 < s) ∧
    (∀ {s : ℕ} (w : Fin s → Fin (255 + 255) → ℤ) (θ : Fin s → ℤ) (topThr : ℤ),
      (∀ u v : Cube 255,
        decide (topThr ≤ ∑ i : Fin s, if evalLTF (w i) (θ i) (Fin.append u v) then (1 : ℤ) else 0) =
          secpTaprootYParityBits u v) →
      2 ^ 117 < s) ∧
    (∀ {s : ℕ} (C : RealThrOfLTF s (Cube 255) (Cube 255)),
      (∀ u v, C.eval u v = secpTaprootYParityBits u v) → 57 ≤ s) := by
  obtain ⟨hc1, hc2, hc3, _, _, _⟩ := secp256k1_taproot_numeric_certs
  exact taproot_numeric_transfer
    (p := Secp256k1.p) (n := Secp256k1.n) (b := 255) (M₀ := 100)
    (sr_full_pow := 124) (sr_cube_pow := 123) (W_tgt := 2 ^ 117) (s_thr_tgt := 57)
    (by decide) (by decide) (by decide) Secp256k1.n_bit_bounds.1
    (by decide) (by decide) (by decide)
    (fun k => affPointY (k.val • Secp256k1.G))
    (by simp [affPointY])
    (C_E1 := 4) (by norm_num) (secp256k1_E1_to_coord hE1).1
    hc1 hc2 hc3 murogaWeightBound_track22_certs.1.le

/-- `[BREAKTHROUGH — FRONT A2]` **Exponential Non-Generic Circuit & Communication Lower Bounds on
Literal Bitcoin Taproot / BIP-32 Key-Tweak `LSB(x((a + b) • G))` (ONLY `E1`, ZERO `G4`!):**
Wired directly to Satoshi's concrete `Secp256k1.G`! Using the sharper `3 √p` pure-abscissa `E1` bound:
1. Full-group `ZMod n` sign-rank: **`2 ^ 125 < signRank`** (`> 4.25 × 10^37`);
2. Full-group `UPP` unbounded-error communication: **`126 ≤ P.depth`** bits;
3. 255-bit share (`Cube 255`) sign-rank: **`2 ^ 124 < signRank`**;
4. 255-bit share `UPP` communication: **`125 ≤ P.depth`** bits;
5. Depth-2 `THR_W ∘ RealLTF` weight-sum: **`2 ^ 117 < C.weightSum`**;
6. Depth-2 `MAJ_s ∘ RealLTF` gate count: **`2 ^ 117 < s`**;
7. Concrete 510-bit `PTFFloor.evalLTF` majority gate count: **`2 ^ 117 < s`**;
8. Unrestricted real-weight depth-2 `THR_s ∘ THR` (`RealThrOfLTF`): **`57 ≤ s`** gates! -/
theorem secp256k1_taproot_xLsb_E1_floors (hE1 : HasSecp256k1LangSheafE1) :
    (2 ^ 125 < signRank (boolSignMatrix secpTaprootXLsb)) ∧
    (∀ P : UPPProtocol (ZMod Secp256k1.n) (ZMod Secp256k1.n),
      P.Computes secpTaprootXLsb → 126 ≤ P.depth) ∧
    (2 ^ 124 < signRank (boolSignMatrix secpTaprootXLsbBits)) ∧
    (∀ P : UPPProtocol (Cube 255) (Cube 255),
      P.Computes secpTaprootXLsbBits → 125 ≤ P.depth) ∧
    (∀ {s : ℕ} (C : ThrOfLTF s (Cube 255) (Cube 255)),
      (∀ u v, C.eval u v = secpTaprootXLsbBits u v) → 2 ^ 117 < C.weightSum) ∧
    (∀ {s : ℕ} (C : MajOfLTF s (Cube 255) (Cube 255)),
      (∀ u v, C.eval u v = secpTaprootXLsbBits u v) → 2 ^ 117 < s) ∧
    (∀ {s : ℕ} (w : Fin s → Fin (255 + 255) → ℤ) (θ : Fin s → ℤ) (topThr : ℤ),
      (∀ u v : Cube 255,
        decide (topThr ≤ ∑ i : Fin s, if evalLTF (w i) (θ i) (Fin.append u v) then (1 : ℤ) else 0) =
          secpTaprootXLsbBits u v) →
      2 ^ 117 < s) ∧
    (∀ {s : ℕ} (C : RealThrOfLTF s (Cube 255) (Cube 255)),
      (∀ u v, C.eval u v = secpTaprootXLsbBits u v) → 57 ≤ s) := by
  obtain ⟨_, _, _, hc4, hc5, hc6⟩ := secp256k1_taproot_numeric_certs
  exact taproot_numeric_transfer
    (p := Secp256k1.p) (n := Secp256k1.n) (b := 255) (M₀ := 100)
    (sr_full_pow := 125) (sr_cube_pow := 124) (W_tgt := 2 ^ 117) (s_thr_tgt := 57)
    (by decide) (by decide) (by decide) Secp256k1.n_bit_bounds.1
    (by decide) (by decide) (by decide)
    (fun k => affPointX (k.val • Secp256k1.G))
    (by simp [affPointX])
    (C_E1 := 3) (by norm_num) (secp256k1_E1_to_coord hE1).2
    hc4 hc5 hc6 murogaWeightBound_track22_certs.1.le

/-- `[ADVANCE — FRONT A3a]` **Abstract `PrimeWeierstrassFixedGen` `secp256k1` Taproot `E1`-Only Floors**
(matches Track 6's `HasLangSheafEllipticBound E` interface directly for BOTH `y_parity` and `x_lsb`). -/
theorem secp256k1_fixedGen_taproot_E1_floors
    (E : PrimeWeierstrassFixedGen Secp256k1.p Secp256k1.n)
    (hE1 : HasLangSheafEllipticBound E) :
    -- BIP-340 `y_parity` (`C_E1 = 4`)
    ((2 ^ 124 < signRank (boolSignMatrix (fixedGenTaprootYParity E))) ∧
     (∀ P : UPPProtocol (ZMod Secp256k1.n) (ZMod Secp256k1.n),
       P.Computes (fixedGenTaprootYParity E) → 125 ≤ P.depth) ∧
     (2 ^ 123 < signRank (boolSignMatrix (fixedGenTaprootYParityBits E 255))) ∧
     (∀ P : UPPProtocol (Cube 255) (Cube 255),
       P.Computes (fixedGenTaprootYParityBits E 255) → 124 ≤ P.depth) ∧
     (∀ {s : ℕ} (C : ThrOfLTF s (Cube 255) (Cube 255)),
       (∀ u v, C.eval u v = fixedGenTaprootYParityBits E 255 u v) → 2 ^ 117 < C.weightSum) ∧
     (∀ {s : ℕ} (C : RealThrOfLTF s (Cube 255) (Cube 255)),
       (∀ u v, C.eval u v = fixedGenTaprootYParityBits E 255 u v) → 57 ≤ s)) ∧
    -- `LSB(x)` (`C_E1 = 3`)
    ((2 ^ 125 < signRank (boolSignMatrix (fixedGenTaprootXLsb E))) ∧
     (∀ P : UPPProtocol (ZMod Secp256k1.n) (ZMod Secp256k1.n),
       P.Computes (fixedGenTaprootXLsb E) → 126 ≤ P.depth) ∧
     (2 ^ 124 < signRank (boolSignMatrix (fixedGenTaprootXLsbBits E 255))) ∧
     (∀ P : UPPProtocol (Cube 255) (Cube 255),
       P.Computes (fixedGenTaprootXLsbBits E 255) → 125 ≤ P.depth) ∧
     (∀ {s : ℕ} (C : ThrOfLTF s (Cube 255) (Cube 255)),
       (∀ u v, C.eval u v = fixedGenTaprootXLsbBits E 255 u v) → 2 ^ 117 < C.weightSum) ∧
     (∀ {s : ℕ} (C : RealThrOfLTF s (Cube 255) (Cube 255)),
       (∀ u v, C.eval u v = fixedGenTaprootXLsbBits E 255 u v) → 57 ≤ s)) := by
  obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6⟩ := secp256k1_taproot_numeric_certs
  obtain ⟨hE1_y, hE1_x⟩ := fixedGen_E1_to_coord E hE1
  obtain ⟨y1, y2, y3, y4, y5, _, _, y8⟩ := taproot_numeric_transfer
    (p := Secp256k1.p) (n := Secp256k1.n) (b := 255) (M₀ := 100)
    (sr_full_pow := 124) (sr_cube_pow := 123) (W_tgt := 2 ^ 117) (s_thr_tgt := 57)
    (by decide) (by decide) (by decide) Secp256k1.n_bit_bounds.1
    (by decide) (by decide) (by decide)
    (fixedGenYCoord E) (by simp [fixedGenYCoord])
    (C_E1 := 4) (by norm_num) hE1_y hc1 hc2 hc3 murogaWeightBound_track22_certs.1.le
  obtain ⟨x1, x2, x3, x4, x5, _, _, x8⟩ := taproot_numeric_transfer
    (p := Secp256k1.p) (n := Secp256k1.n) (b := 255) (M₀ := 100)
    (sr_full_pow := 125) (sr_cube_pow := 124) (W_tgt := 2 ^ 117) (s_thr_tgt := 57)
    (by decide) (by decide) (by decide) Secp256k1.n_bit_bounds.1
    (by decide) (by decide) (by decide)
    (fixedGenXCoord E) (by simp [fixedGenXCoord])
    (C_E1 := 3) (by norm_num) hE1_x hc4 hc5 hc6 murogaWeightBound_track22_certs.1.le
  exact ⟨⟨y1, y2, y3, y4, y5, y8⟩, ⟨x1, x2, x3, x4, x5, x8⟩⟩

/-- `[BREAKTHROUGH — FRONT A3b]` **Literal NIST `P-521` (`secp521r1`) Key-Tweak Parity Exponential
Circuit & Communication Floors (ONLY `E1`, ZERO `G4`!):**
Under `HasLangSheafEllipticBound E` ALONE:
- **`y_parity` (`C_E1 = 4`):** `2 ^ 257 < signRank` (`ZMod n`), `258 ≤ UPP`, `2 ^ 256 < signRank` (`Cube 520`),
  `257 ≤ UPP`, **`2 ^ 248 < THR_W ∘ RealLTF`**, and **`102 ≤ s` unrestricted `THR_s ∘ THR` gates**!
- **`LSB(x)` (`C_E1 = 3`):** `2 ^ 257 < signRank` (`ZMod n`), `258 ≤ UPP`, `2 ^ 256 < signRank` (`Cube 520`),
  `257 ≤ UPP`, **`9 * 2 ^ 246 < THR_W ∘ RealLTF`**, and **`103 ≤ s` unrestricted `THR_s ∘ THR` gates**! -/
theorem p521_fixedGen_taproot_E1_floors
    [Fact p521_p.Prime] [Fact p521_n.Prime]
    (E : PrimeWeierstrassFixedGen p521_p p521_n)
    (hE1 : HasLangSheafEllipticBound E) :
    -- `y_parity` (`C_E1 = 4`)
    ((2 ^ 257 < signRank (boolSignMatrix (fixedGenTaprootYParity E))) ∧
     (∀ P : UPPProtocol (ZMod p521_n) (ZMod p521_n),
       P.Computes (fixedGenTaprootYParity E) → 258 ≤ P.depth) ∧
     (2 ^ 256 < signRank (boolSignMatrix (fixedGenTaprootYParityBits E 520))) ∧
     (∀ P : UPPProtocol (Cube 520) (Cube 520),
       P.Computes (fixedGenTaprootYParityBits E 520) → 257 ≤ P.depth) ∧
     (∀ {s : ℕ} (C : ThrOfLTF s (Cube 520) (Cube 520)),
       (∀ u v, C.eval u v = fixedGenTaprootYParityBits E 520 u v) → 2 ^ 248 < C.weightSum) ∧
     (∀ {s : ℕ} (C : RealThrOfLTF s (Cube 520) (Cube 520)),
       (∀ u v, C.eval u v = fixedGenTaprootYParityBits E 520 u v) → 102 ≤ s)) ∧
    -- `LSB(x)` (`C_E1 = 3`)
    ((2 ^ 257 < signRank (boolSignMatrix (fixedGenTaprootXLsb E))) ∧
     (∀ P : UPPProtocol (ZMod p521_n) (ZMod p521_n),
       P.Computes (fixedGenTaprootXLsb E) → 258 ≤ P.depth) ∧
     (2 ^ 256 < signRank (boolSignMatrix (fixedGenTaprootXLsbBits E 520))) ∧
     (∀ P : UPPProtocol (Cube 520) (Cube 520),
       P.Computes (fixedGenTaprootXLsbBits E 520) → 257 ≤ P.depth) ∧
     (∀ {s : ℕ} (C : ThrOfLTF s (Cube 520) (Cube 520)),
       (∀ u v, C.eval u v = fixedGenTaprootXLsbBits E 520 u v) → 9 * 2 ^ 246 < C.weightSum) ∧
     (∀ {s : ℕ} (C : RealThrOfLTF s (Cube 520) (Cube 520)),
       (∀ u v, C.eval u v = fixedGenTaprootXLsbBits E 520 u v) → 103 ≤ s)) := by
  obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6⟩ := p521_taproot_numeric_certs
  obtain ⟨hE1_y, hE1_x⟩ := fixedGen_E1_to_coord E hE1
  have hp3 : 3 ≤ p521_p := by norm_num [p521_p]
  have hn3 : 3 ≤ p521_n := by norm_num [p521_n]
  have h100p : 100 < p521_p := by norm_num [p521_p]
  have h520n : 2 ^ 520 ≤ p521_n := p521_params_and_q4_disc_cert.2.2.2.2.1.le
  obtain ⟨y1, y2, y3, y4, y5, _, _, y8⟩ := taproot_numeric_transfer
    (p := p521_p) (n := p521_n) (b := 520) (M₀ := 100)
    (sr_full_pow := 257) (sr_cube_pow := 256) (W_tgt := 2 ^ 248) (s_thr_tgt := 102)
    hp3 hn3 (by decide) h520n (by decide) h100p (by decide)
    (fixedGenYCoord E) (by simp [fixedGenYCoord])
    (C_E1 := 4) (by norm_num) hE1_y hc1 hc2 hc3 murogaWeightBound_track22_certs.2.1.le
  obtain ⟨x1, x2, x3, x4, x5, _, _, x8⟩ := taproot_numeric_transfer
    (p := p521_p) (n := p521_n) (b := 520) (M₀ := 100)
    (sr_full_pow := 257) (sr_cube_pow := 256) (W_tgt := 9 * 2 ^ 246) (s_thr_tgt := 103)
    hp3 hn3 (by decide) h520n (by decide) h100p (by decide)
    (fixedGenXCoord E) (by simp [fixedGenXCoord])
    (C_E1 := 3) (by norm_num) hE1_x hc4 hc5 hc6 murogaWeightBound_track22_certs.2.2.le
  exact ⟨⟨y1, y2, y3, y4, y5, y8⟩, ⟨x1, x2, x3, x4, x5, x8⟩⟩

/-- `[ADVANCE — FRONT A4]` **Direct Unweighted `±1` Sign-Matrix Operator-Norm Bounds on Concrete
Bitcoin `secp256k1` Taproot Key-Tweak Parity (`z_cnt = 0` via `secp256k1_coords_neg_and_ne_zero`!):**
Under `HasSecp256k1LangSheafE1` ALONE (giving immediate Lindsey rectangle discrepancy and unweighted
Forster margin bounds):
1. `HasOpNormLe (boolSignMatrix secpTaprootYParity) (1 + 4 √p ((2/π) ln p + 1))` (and `< 460 √p`);
2. `HasOpNormLe (boolSignMatrix secpTaprootXLsb) (1 + 3 √p ((2/π) ln p + 1))` (and `< 346 √p`). -/
theorem secp256k1_taproot_direct_signMatrix_opNorm (hE1 : HasSecp256k1LangSheafE1) :
    HasOpNormLe (boolSignMatrix secpTaprootYParity)
      (1 + 4 * Real.sqrt (Secp256k1.p : ℝ) * ((2 / Real.pi) * Real.log (Secp256k1.p : ℝ) + 1)) ∧
    HasOpNormLe (boolSignMatrix secpTaprootXLsb)
      (1 + 3 * Real.sqrt (Secp256k1.p : ℝ) * ((2 / Real.pi) * Real.log (Secp256k1.p : ℝ) + 1)) ∧
    HasOpNormLe (boolSignMatrix secpTaprootYParity) (460 * Real.sqrt (Secp256k1.p : ℝ)) ∧
    HasOpNormLe (boolSignMatrix secpTaprootXLsb) (346 * Real.sqrt (Secp256k1.p : ℝ)) := by
  have hval_k : ∀ k ∈ Finset.Icc 1 (Secp256k1.n - 1), ((k : ZMod Secp256k1.n)).val = k := fun k hk => by
    have := (Finset.mem_Icc.mp hk).2
    have hpos : 0 < Secp256k1.n := Secp256k1.n_prime.pos
    exact ZMod.val_natCast_of_lt (by omega)
  have hzy : ((Finset.Icc 1 (Secp256k1.n - 1)).filter
      fun k : ℕ => affPointY (((k : ZMod Secp256k1.n)).val • Secp256k1.G) = 0).card ≤ 0 :=
    card_filter_le_zero_of_forall_ne fun k hk => by
      rw [hval_k k hk]; exact (secp256k1_coords_neg_and_ne_zero k hk).2.2.1
  have hzx : ((Finset.Icc 1 (Secp256k1.n - 1)).filter
      fun k : ℕ => affPointX (((k : ZMod Secp256k1.n)).val • Secp256k1.G) = 0).card ≤ 0 :=
    card_filter_le_zero_of_forall_ne fun k hk => by
      rw [hval_k k hk]; exact (secp256k1_coords_neg_and_ne_zero k hk).2.2.2
  have hOy := taproot_direct_signMatrix_hasOpNormLe (p := Secp256k1.p) (n := Secp256k1.n)
    (by decide) (fun k => affPointY (k.val • Secp256k1.G)) (by simp [affPointY])
    hzy (C_E1 := 4) (by norm_num) (secp256k1_E1_to_coord hE1).1
  have hOx := taproot_direct_signMatrix_hasOpNormLe (p := Secp256k1.p) (n := Secp256k1.n)
    (by decide) (fun k => affPointX (k.val • Secp256k1.G)) (by simp [affPointX])
    hzx (C_E1 := 3) (by norm_num) (secp256k1_E1_to_coord hE1).2
  simp only [Nat.cast_zero, add_zero] at hOy hOx
  have hlogp_lt : Real.log (Secp256k1.p : ℝ) < 256 * Real.log 2 := by
    have hp_lt : (Secp256k1.p : ℝ) < (2 : ℝ) ^ 256 := by exact_mod_cast Secp256k1.p_bit_bounds.2
    have hlog := Real.log_lt_log (Nat.cast_pos.mpr Secp256k1.p_prime.pos) hp_lt
    rwa [Real.log_pow] at hlog
  have hfac_lt : (2 / Real.pi) * Real.log (Secp256k1.p : ℝ) + 1 < 114.5 := by
    have hpi_gt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
    have hlog2_lt : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    have h2pi : 2 / Real.pi < 2 / 3.1415 := div_lt_div_of_pos_left two_pos (by norm_num) hpi_gt
    have hlogp_nn : 0 ≤ Real.log (Secp256k1.p : ℝ) := Real.log_nonneg (by exact_mod_cast Secp256k1.p_prime.pos)
    have hlogp_num : Real.log (Secp256k1.p : ℝ) < 256 * 0.6931471808 := by linarith
    nlinarith
  have hsp_ge1 : (1 : ℝ) ≤ Real.sqrt (Secp256k1.p : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
    have : 1 ≤ Secp256k1.p := Secp256k1.p_prime.pos
    exact_mod_cast this
  have hB_y_le : 1 + 4 * Real.sqrt (Secp256k1.p : ℝ) * ((2 / Real.pi) * Real.log (Secp256k1.p : ℝ) + 1) ≤
      460 * Real.sqrt (Secp256k1.p : ℝ) := by nlinarith only [hfac_lt, hsp_ge1]
  have hB_x_le : 1 + 3 * Real.sqrt (Secp256k1.p : ℝ) * ((2 / Real.pi) * Real.log (Secp256k1.p : ℝ) + 1) ≤
      346 * Real.sqrt (Secp256k1.p : ℝ) := by nlinarith only [hfac_lt, hsp_ge1]
  exact ⟨hOy, hOx, hasOpNormLe_mono hOy hB_y_le, hasOpNormLe_mono hOx hB_x_le⟩

end Section3FrontATaprootE1Flagships

/-! ## Section 4: Front B — Attacking `G4` (`HasLangSheafGenus4Bound` on `C_c`) -/

section Section4FrontBGenus4Breakthroughs

/-- Explicit genus-4 Lang-sheaf + Artin–Schreier GOS hypothesis `G4` on `C_c`
(identical signature to `Track6.HasLangSheafGenus4Bound`; taken as an explicit hypothesis
only in bridge theorems — ZERO custom axioms!). -/
def HasLangSheafGenus4Bound {p n : ℕ} [Fact p.Prime] [Fact n.Prime]
    (E : PrimeWeierstrassFixedGen p n) : Prop :=
  ∀ (c : ZMod p), c ≠ 0 → ∀ (α β : ZMod n) (ξ η₁ η₂ : ZMod p),
    (α ≠ 0 ∨ β ≠ 0 ∨ ξ ≠ 0 ∨ η₁ ≠ 0 ∨ η₂ ≠ 0) →
    ‖∑ k₁ ∈ Finset.Icc 1 (n - 1), ∑ k₂ ∈ Finset.Icc 1 (n - 1),
        if E.ptX k₂ = E.ptX k₁ + c then
          (ZMod.stdAddChar (ξ * E.ptX k₁ + η₁ * E.ptY k₁ + η₂ * E.ptY k₂) : ℂ) *
          (ZMod.stdAddChar (α * (k₁ : ZMod n) + β * (k₂ : ZMod n)) : ℂ)
        else 0‖ ≤
      if η₁ ≠ 0 ∨ η₂ ≠ 0 then 14 * Real.sqrt (p : ℝ)
      else if ξ ≠ 0 then 12 * Real.sqrt (p : ℝ)
      else 6 * Real.sqrt (p : ℝ) + 2

/-- Affine `𝔽_p`-points of the 2-shift genus-4 curve
`C_c : y₁² = x³ + a x + b, y₂² = (x + c)³ + a (x + c) + b`. -/
def twoShiftCurvePts (p : ℕ) [Fact p.Prime] (a b c : ZMod p) :
    Finset (ZMod p × ZMod p × ZMod p) :=
  Finset.univ.filter fun xyz =>
    xyz.2.1 ^ 2 = xyz.1 ^ 3 + a * xyz.1 + b ∧
    xyz.2.2 ^ 2 = (xyz.1 + c) ^ 3 + a * (xyz.1 + c) + b

/-- Fiber additive-character weight `K_η(u) = ∑_{y² = u} ψ_p(η y)` on `ZMod p`. -/
noncomputable def kEtaSum (p : ℕ) [Fact p.Prime] (η u : ZMod p) : ℂ :=
  ∑ y ∈ Finset.univ.filter (fun y : ZMod p => y ^ 2 = u), (ZMod.stdAddChar (η * y) : ℂ)

/-- At `η = 0`, `K_0(u) = 1 + χ₂(u)` for every odd prime `p ≥ 3` and every `u ∈ ZMod p`. -/
theorem kEtaSum_zero {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (u : ZMod p) :
    kEtaSum p 0 u = 1 + (quadraticChar (ZMod p) u : ℂ) := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h0)
    omega
  unfold kEtaSum
  simp only [zero_mul, AddChar.map_zero_eq_one, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hc := congrArg (Int.cast : ℤ → ℂ) (card_sq_eq_one_add_quadraticChar h2 u)
  push_cast at hc
  exact hc

/-- `[ADVANCE]` **Exact Fiber `K_η` Factorization on `C_c` (ALL `(ξ, η₁, η₂)`, ALL Short Weierstrass Curves):**
For every prime `p` and all `a, b, c, ξ, η₁, η₂ : ZMod p`:
`∑_{(x, y₁, y₂) ∈ C_c(𝔽_p)} ψ_p(ξ x + η₁ y₁ + η₂ y₂) = ∑_x ψ_p(ξ x) K_{η₁}(H(x)) K_{η₂}(H(x + c))`. -/
theorem shortWeierstrass_2shift_Keta_factorization {p : ℕ} [Fact p.Prime]
    (a b c ξ η₁ η₂ : ZMod p) :
    ∑ xyz ∈ twoShiftCurvePts p a b c,
        (ZMod.stdAddChar (ξ * xyz.1 + η₁ * xyz.2.1 + η₂ * xyz.2.2) : ℂ) =
      ∑ x : ZMod p,
        (ZMod.stdAddChar (ξ * x) : ℂ) *
          kEtaSum p η₁ (x ^ 3 + a * x + b) *
          kEtaSum p η₂ ((x + c) ^ 3 + a * (x + c) + b) := by
  have hfilt : twoShiftCurvePts p a b c =
      (Finset.univ.sigma fun x : ZMod p =>
        (Finset.univ.filter fun y₁ : ZMod p => y₁ ^ 2 = x ^ 3 + a * x + b) ×ˢ
        (Finset.univ.filter fun y₂ : ZMod p => y₂ ^ 2 = (x + c) ^ 3 + a * (x + c) + b)).map
        ⟨fun q => (q.1, q.2.1, q.2.2), fun q₁ q₂ h => by
          rcases q₁ with ⟨x₁, y₁, z₁⟩; rcases q₂ with ⟨x₂, y₂, z₂⟩
          cases h; rfl⟩ := by
    ext ⟨x, y₁, y₂⟩
    simp only [twoShiftCurvePts, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_map, Finset.mem_sigma, Finset.mem_product]
    constructor
    · intro h; exact ⟨⟨x, (y₁, y₂)⟩, h, rfl⟩
    · rintro ⟨⟨x', y₁', y₂'⟩, h, heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, heq2⟩
      rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
      exact h
  rw [hfilt, Finset.sum_map, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun x _ => ?_
  change ∑ yy ∈ (Finset.univ.filter fun y₁ : ZMod p => y₁ ^ 2 = x ^ 3 + a * x + b) ×ˢ
      (Finset.univ.filter fun y₂ : ZMod p => y₂ ^ 2 = (x + c) ^ 3 + a * (x + c) + b),
      (ZMod.stdAddChar (ξ * x + η₁ * yy.1 + η₂ * yy.2) : ℂ) = _
  rw [Finset.sum_product]
  unfold kEtaSum
  rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y₁ _ => ?_
  rw [← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y₂ _ => ?_
  have hadd : (ZMod.stdAddChar (ξ * x + η₁ * y₁ + η₂ * y₂) : ℂ) =
      (ZMod.stdAddChar (ξ * x) : ℂ) * (ZMod.stdAddChar (η₁ * y₁) : ℂ) * (ZMod.stdAddChar (η₂ * y₂) : ℂ) := by
    rw [AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
  exact hadd

/-- `[ADVANCE]` **Universal Klein-Four (`V₄`) Splitting on `C_c` (ALL `a, b, c`, ALL `p ≥ 3`, Even With Shared Roots!):**
For every odd prime `p ≥ 3`, every `a, b, c : ZMod p`, and every `F : ZMod p → ℂ`:
`∑_{(x, y₁, y₂) ∈ C_c(𝔽_p)} F(x) = ∑_x F(x) + ∑_x χ₂(H(x)) F(x) + ∑_x χ₂(H(x+c)) F(x) + ∑_x χ₂(H(x) H(x+c)) F(x)`. -/
theorem shortWeierstrass_2shift_klein4_splitting {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    (a b c : ZMod p) (F : ZMod p → ℂ) :
    ∑ xyz ∈ twoShiftCurvePts p a b c, F xyz.1 =
      (∑ x : ZMod p, F x) +
      (∑ x : ZMod p, (quadraticChar (ZMod p) (x ^ 3 + a * x + b) : ℂ) * F x) +
      (∑ x : ZMod p, (quadraticChar (ZMod p) ((x + c) ^ 3 + a * (x + c) + b) : ℂ) * F x) +
      (∑ x : ZMod p,
        (quadraticChar (ZMod p) ((x ^ 3 + a * x + b) * ((x + c) ^ 3 + a * (x + c) + b)) : ℂ) * F x) := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h0)
    omega
  have hfilt : twoShiftCurvePts p a b c =
      (Finset.univ.sigma fun x : ZMod p =>
        (Finset.univ.filter fun y₁ : ZMod p => y₁ ^ 2 = x ^ 3 + a * x + b) ×ˢ
        (Finset.univ.filter fun y₂ : ZMod p => y₂ ^ 2 = (x + c) ^ 3 + a * (x + c) + b)).map
        ⟨fun q => (q.1, q.2.1, q.2.2), fun q₁ q₂ h => by
          rcases q₁ with ⟨x₁, y₁, z₁⟩; rcases q₂ with ⟨x₂, y₂, z₂⟩
          cases h; rfl⟩ := by
    ext ⟨x, y₁, y₂⟩
    simp only [twoShiftCurvePts, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_map, Finset.mem_sigma, Finset.mem_product]
    constructor
    · intro h; exact ⟨⟨x, (y₁, y₂)⟩, h, rfl⟩
    · rintro ⟨⟨x', y₁', y₂'⟩, h, heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, heq2⟩
      rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
      exact h
  rw [hfilt, Finset.sum_map, Finset.sum_sigma]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  change ∑ _yy ∈ (Finset.univ.filter fun y₁ : ZMod p => y₁ ^ 2 = x ^ 3 + a * x + b) ×ˢ
      (Finset.univ.filter fun y₂ : ZMod p => y₂ ^ 2 = (x + c) ^ 3 + a * (x + c) + b), F x = _
  rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul, Nat.cast_mul]
  have hc1 := congrArg (Int.cast : ℤ → ℂ) (card_sq_eq_one_add_quadraticChar h2 (x ^ 3 + a * x + b))
  have hc2 := congrArg (Int.cast : ℤ → ℂ) (card_sq_eq_one_add_quadraticChar h2 ((x + c) ^ 3 + a * (x + c) + b))
  push_cast at hc1 hc2
  rw [hc1, hc2, map_mul (quadraticChar (ZMod p))]
  push_cast; ring

/-- `[BREAKTHROUGH — 100% UNCONDITIONAL]` **Exact `12 √p` `G4` Bound on the Additive Slice
`α = β = 0, η₁ = η₂ = 0, ξ ≠ 0` Across ALL Short Weierstrass Curves & ALL Shifts `c ≠ 0`!**
Zero analytic hypotheses! Works even when `H(x)` has roots in `𝔽_p` or shares roots with `H(x + c)`!
Decomposes via Klein-4 splitting as `0 + (≤ 3 √p) + (≤ 3 √p) + (≤ 6 √p) = 12 √p`, matching
`HasLangSheafGenus4Bound`'s exact `12 √p` constant! -/
theorem shortWeierstrass_2shift_G4_alpha0_beta0_eta0_unconditional
    {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (a b : ZMod p)
    {c ξ : ZMod p} (hc : c ≠ 0) (hξ : ξ ≠ 0) :
    ‖∑ xyz ∈ twoShiftCurvePts p a b c, (ZMod.stdAddChar (ξ * xyz.1) : ℂ)‖ ≤
      12 * Real.sqrt (p : ℝ) := by
  have hp3 : 3 ≤ p := by omega
  rw [shortWeierstrass_2shift_klein4_splitting hp3 a b c (fun x => (ZMod.stdAddChar (ξ * x) : ℂ))]
  -- Term 0 = 0
  have h0 : ∑ x : ZMod p, (ZMod.stdAddChar (ξ * x) : ℂ) = 0 := by
    rw [sum_stdAddChar_mul ξ, ite_eq_right (fun h => absurd h hξ)]
  -- Term 1 ≤ 3 √p
  have h1 : ‖∑ x : ZMod p, (quadraticChar (ZMod p) (x ^ 3 + a * x + b) : ℂ) * (ZMod.stdAddChar (ξ * x) : ℂ)‖ ≤
      3 * Real.sqrt (p : ℝ) := by
    obtain ⟨hf_mon, hf_deg, hf_nsq⟩ := weierstrass_cubic_not_isSquare a b
    have hweil := norm_sum_quadraticChar_eval_mul_stdAddChar_le (p := p) hp3 hf_mon hf_nsq ξ
    simp only [hξ, ↓reduceIte, hf_deg] at hweil
    have hev : ∀ x : ZMod p, (X ^ 3 + C a * X + C b).eval x = x ^ 3 + a * x + b := fun x => by simp
    simp_rw [hev] at hweil
    simpa using hweil
  -- Term 2 ≤ 3 √p (by shift `u = x + c`, pulling out `ψ_p(-ξ c)` of norm `1`)
  have h2 : ‖∑ x : ZMod p,
        (quadraticChar (ZMod p) ((x + c) ^ 3 + a * (x + c) + b) : ℂ) * (ZMod.stdAddChar (ξ * x) : ℂ)‖ ≤
      3 * Real.sqrt (p : ℝ) := by
    have hshift : ∑ x : ZMod p,
          (quadraticChar (ZMod p) ((x + c) ^ 3 + a * (x + c) + b) : ℂ) * (ZMod.stdAddChar (ξ * x) : ℂ) =
        (ZMod.stdAddChar (-(ξ * c)) : ℂ) *
          ∑ u : ZMod p, (quadraticChar (ZMod p) (u ^ 3 + a * u + b) : ℂ) * (ZMod.stdAddChar (ξ * u) : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_equiv (Equiv.addRight c) (fun _ => by simp) fun x _ => ?_
      simp only [Equiv.coe_addRight]
      have hch : (ZMod.stdAddChar (ξ * x) : ℂ) =
          (ZMod.stdAddChar (-(ξ * c)) : ℂ) * (ZMod.stdAddChar (ξ * (x + c)) : ℂ) := by
        rw [← AddChar.map_add_eq_mul]; congr 1; ring
      rw [hch]; ring
    rw [hshift, norm_mul]
    have hunit : ‖(ZMod.stdAddChar (-(ξ * c)) : ℂ)‖ = 1 := by
      simp [ZMod.stdAddChar_apply, Circle.norm_coe]
    rw [hunit, one_mul]; exact h1
  -- Term 3 ≤ 6 √p (degree-6 hyperelliptic character sum `H(x) * H(x + c)` via `WeilCharSumEngine`!)
  have h3 : ‖∑ x : ZMod p,
        (quadraticChar (ZMod p) ((x ^ 3 + a * x + b) * ((x + c) ^ 3 + a * (x + c) + b)) : ℂ) *
          (ZMod.stdAddChar (ξ * x) : ℂ)‖ ≤
      6 * Real.sqrt (p : ℝ) := by
    obtain ⟨hf_mon, hf_deg, hf_nsq⟩ := weierstrass_cubic_shift_not_isSquare hp5 a b hc
    have hweil := norm_sum_quadraticChar_eval_mul_stdAddChar_le (p := p) hp3 hf_mon hf_nsq ξ
    simp only [hξ, ↓reduceIte, hf_deg] at hweil
    have hev : ∀ x : ZMod p,
        ((X ^ 3 + C a * X + C b) * ((X + C c) ^ 3 + C a * (X + C c) + C b)).eval x =
          (x ^ 3 + a * x + b) * ((x + c) ^ 3 + a * (x + c) + b) := fun x => by simp
    simp_rw [hev] at hweil
    simpa using hweil
  rw [h0, zero_add]
  have htri1 := norm_add_le
    ((∑ x : ZMod p, (quadraticChar (ZMod p) (x ^ 3 + a * x + b) : ℂ) * (ZMod.stdAddChar (ξ * x) : ℂ)) +
      (∑ x : ZMod p, (quadraticChar (ZMod p) ((x + c) ^ 3 + a * (x + c) + b) : ℂ) * (ZMod.stdAddChar (ξ * x) : ℂ)))
    (∑ x : ZMod p, (quadraticChar (ZMod p) ((x ^ 3 + a * x + b) * ((x + c) ^ 3 + a * (x + c) + b)) : ℂ) *
      (ZMod.stdAddChar (ξ * x) : ℂ))
  have htri2 := norm_add_le
    (∑ x : ZMod p, (quadraticChar (ZMod p) (x ^ 3 + a * x + b) : ℂ) * (ZMod.stdAddChar (ξ * x) : ℂ))
    (∑ x : ZMod p, (quadraticChar (ZMod p) ((x + c) ^ 3 + a * (x + c) + b) : ℂ) * (ZMod.stdAddChar (ξ * x) : ℂ))
  linarith

/-- `[ADVANCE — 100% UNCONDITIONAL]` **Genus-4 2-Shift Curve Point-Count Bound `|#C_c(𝔽_p) - p| ≤ 9 √p`:**
Zero analytic hypotheses! Holds for ALL primes `p ≥ 5`, ALL `a, b : ZMod p`, and ALL `c ≠ 0`
via Klein-4 splitting `p + (≤ 2 √p) + (≤ 2 √p) + (≤ 5 √p)`. -/
theorem shortWeierstrass_2shift_pointCount_unconditional
    {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (a b : ZMod p) {c : ZMod p} (hc : c ≠ 0) :
    |((twoShiftCurvePts p a b c).card : ℝ) - (p : ℝ)| ≤ 9 * Real.sqrt (p : ℝ) := by
  have hp3 : 3 ≤ p := by omega
  have hsplit := shortWeierstrass_2shift_klein4_splitting hp3 a b c (fun _ => (1 : ℂ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, ZMod.card] at hsplit
  have hsub : (((twoShiftCurvePts p a b c).card : ℝ) - (p : ℝ) : ℂ) =
      (∑ x : ZMod p, (quadraticChar (ZMod p) (x ^ 3 + a * x + b) : ℂ)) +
      (∑ x : ZMod p, (quadraticChar (ZMod p) ((x + c) ^ 3 + a * (x + c) + b) : ℂ)) +
      (∑ x : ZMod p, (quadraticChar (ZMod p) ((x ^ 3 + a * x + b) * ((x + c) ^ 3 + a * (x + c) + b)) : ℂ)) := by
    have hcast : (((twoShiftCurvePts p a b c).card : ℝ) - (p : ℝ) : ℂ) =
        ((twoShiftCurvePts p a b c).card : ℂ) - (p : ℂ) := by push_cast; rfl
    rw [hcast, hsplit]; ring
  have h1 : ‖∑ x : ZMod p, (quadraticChar (ZMod p) (x ^ 3 + a * x + b) : ℂ)‖ ≤ 2 * Real.sqrt (p : ℝ) := by
    obtain ⟨hf_mon, hf_deg, hf_nsq⟩ := weierstrass_cubic_not_isSquare a b
    have hweil := norm_sum_quadraticChar_eval_le (p := p) hp3 hf_mon hf_nsq
    rw [hf_deg] at hweil
    have hev : ∀ x : ZMod p, (X ^ 3 + C a * X + C b).eval x = x ^ 3 + a * x + b := fun x => by simp
    simp_rw [hev] at hweil
    simpa using hweil
  have h2 : ‖∑ x : ZMod p, (quadraticChar (ZMod p) ((x + c) ^ 3 + a * (x + c) + b) : ℂ)‖ ≤
      2 * Real.sqrt (p : ℝ) := by
    have heq : ∑ x : ZMod p, (quadraticChar (ZMod p) ((x + c) ^ 3 + a * (x + c) + b) : ℂ) =
        ∑ u : ZMod p, (quadraticChar (ZMod p) (u ^ 3 + a * u + b) : ℂ) :=
      Finset.sum_equiv (Equiv.addRight c) (fun _ => by simp) (fun _ _ => rfl)
    rw [heq]; exact h1
  have h3 : ‖∑ x : ZMod p,
        (quadraticChar (ZMod p) ((x ^ 3 + a * x + b) * ((x + c) ^ 3 + a * (x + c) + b)) : ℂ)‖ ≤
      5 * Real.sqrt (p : ℝ) := by
    obtain ⟨hf_mon, hf_deg, hf_nsq⟩ := weierstrass_cubic_shift_not_isSquare hp5 a b hc
    have hweil := norm_sum_quadraticChar_eval_le (p := p) hp3 hf_mon hf_nsq
    rw [hf_deg] at hweil
    have hev : ∀ x : ZMod p,
        ((X ^ 3 + C a * X + C b) * ((X + C c) ^ 3 + C a * (X + C c) + C b)).eval x =
          (x ^ 3 + a * x + b) * ((x + c) ^ 3 + a * (x + c) + b) := fun x => by simp
    simp_rw [hev] at hweil
    simpa using hweil
  have hnorm : ‖(((twoShiftCurvePts p a b c).card : ℝ) - (p : ℝ) : ℂ)‖ ≤ 9 * Real.sqrt (p : ℝ) := by
    rw [hsub]
    have ht1 := norm_add_le
      ((∑ x : ZMod p, (quadraticChar (ZMod p) (x ^ 3 + a * x + b) : ℂ)) +
        (∑ x : ZMod p, (quadraticChar (ZMod p) ((x + c) ^ 3 + a * (x + c) + b) : ℂ)))
      (∑ x : ZMod p, (quadraticChar (ZMod p) ((x ^ 3 + a * x + b) * ((x + c) ^ 3 + a * (x + c) + b)) : ℂ))
    have ht2 := norm_add_le
      (∑ x : ZMod p, (quadraticChar (ZMod p) (x ^ 3 + a * x + b) : ℂ))
      (∑ x : ZMod p, (quadraticChar (ZMod p) ((x + c) ^ 3 + a * (x + c) + b) : ℂ))
    linarith
  rwa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hnorm

/-- Abstract double-sum ↔ `twoShiftCurvePts` bridge (keeps `p` symbolic so Lean never reduces 256-bit `Finset`s). -/
private lemma double_aff_sum_eq_twoShiftCurvePts {p : ℕ} [Fact p.Prime]
    (a b c : ZMod p) (g : ZMod p → ZMod p → ZMod p → ℂ) :
    (∑ xy₁ ∈ Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b),
      ∑ xy₂ ∈ Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b),
        if xy₂.1 = xy₁.1 + c then g xy₁.1 xy₁.2 xy₂.2 else 0) =
      ∑ xyz ∈ twoShiftCurvePts p a b c, g xyz.1 xyz.2.1 xyz.2.2 := by
  let E_aff := Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b)
  rw [← Finset.sum_product']
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij (fun q : (ZMod p × ZMod p) × (ZMod p × ZMod p) => (q.1.1, q.1.2, q.2.2))
    ?_ ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hq
    simp only [twoShiftCurvePts, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hq.1.1, by rw [← hq.2]; exact hq.1.2⟩
  · intro q₁ hq₁ q₂ hq₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hq₁ hq₂
    rcases q₁ with ⟨⟨x₁, y₁⟩, ⟨x₁', y₁'⟩⟩
    rcases q₂ with ⟨⟨x₂, y₂⟩, ⟨x₂', y₂'⟩⟩
    dsimp only at heq hq₁ hq₂
    rcases Prod.mk.inj heq with ⟨rfl, heq2⟩
    rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
    have hx' : x₁' = x₂' := by rw [hq₁.2, hq₂.2]
    subst hx'; rfl
  · intro xyz hxyz
    simp only [Finset.mem_coe, twoShiftCurvePts, Finset.mem_filter, Finset.mem_univ, true_and] at hxyz
    refine ⟨((xyz.1, xyz.2.1), (xyz.1 + c, xyz.2.2)), ?_, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    exact ⟨⟨hxyz.1, hxyz.2⟩, trivial⟩
  · intro _ _; rfl

/-- `[BREAKTHROUGH — 100% UNCONDITIONAL ON BITCOIN secp256k1]` **Direct Concrete `Secp256k1.G`
`G4` Bound (`≤ 12 √p`) on the Additive `α = β = 0, η₁ = η₂ = 0, ξ ≠ 0` Slice!**
Zero analytic hypotheses! Wired directly to Satoshi's concrete base point `Secp256k1.G`! -/
theorem secp256k1_2shift_G4_alpha0_beta0_eta0_unconditional
    {c ξ : ZMod Secp256k1.p} (hc : c ≠ 0) (hξ : ξ ≠ 0) :
    ‖∑ k₁ ∈ Finset.Icc 1 (Secp256k1.n - 1), ∑ k₂ ∈ Finset.Icc 1 (Secp256k1.n - 1),
        if affPointX (k₂ • Secp256k1.G) = affPointX (k₁ • Secp256k1.G) + c then
          (ZMod.stdAddChar (ξ * affPointX (k₁ • Secp256k1.G)) : ℂ)
        else 0‖ ≤
      12 * Real.sqrt (Secp256k1.p : ℝ) := by
  have hrew : (∑ k₁ ∈ Finset.Icc 1 (Secp256k1.n - 1), ∑ k₂ ∈ Finset.Icc 1 (Secp256k1.n - 1),
        if affPointX (k₂ • Secp256k1.G) = affPointX (k₁ • Secp256k1.G) + c then
          (ZMod.stdAddChar (ξ * affPointX (k₁ • Secp256k1.G)) : ℂ)
        else 0) =
      ∑ xyz ∈ twoShiftCurvePts Secp256k1.p 0 7 c, (ZMod.stdAddChar (ξ * xyz.1) : ℂ) := by
    rw [secp256k1_card_and_sum_eq_aff.2 (fun x₁ _ =>
      ∑ k₂ ∈ Finset.Icc 1 (Secp256k1.n - 1),
        if affPointX (k₂ • Secp256k1.G) = x₁ + c then (ZMod.stdAddChar (ξ * x₁) : ℂ) else 0)]
    have hinner : ∀ xy₁ : ZMod Secp256k1.p × ZMod Secp256k1.p,
        (∑ k₂ ∈ Finset.Icc 1 (Secp256k1.n - 1),
          if affPointX (k₂ • Secp256k1.G) = xy₁.1 + c then (ZMod.stdAddChar (ξ * xy₁.1) : ℂ) else 0) =
        ∑ xy₂ ∈ Finset.univ.filter (fun xy : ZMod Secp256k1.p × ZMod Secp256k1.p => xy.2 ^ 2 = xy.1 ^ 3 + 7),
          if xy₂.1 = xy₁.1 + c then (ZMod.stdAddChar (ξ * xy₁.1) : ℂ) else 0 := fun xy₁ =>
      secp256k1_card_and_sum_eq_aff.2 (fun x₂ _ =>
        if x₂ = xy₁.1 + c then (ZMod.stdAddChar (ξ * xy₁.1) : ℂ) else 0)
    rw [Finset.sum_congr rfl fun xy₁ _ => hinner xy₁]
    have hbridge := double_aff_sum_eq_twoShiftCurvePts (p := Secp256k1.p) (0 : ZMod Secp256k1.p) 7 c
      (fun x _ _ => (ZMod.stdAddChar (ξ * x) : ℂ))
    simp only [zero_mul, add_zero] at hbridge
    exact hbridge
  rw [hrew]
  exact shortWeierstrass_2shift_G4_alpha0_beta0_eta0_unconditional (by decide) 0 7 hc hξ

/-- `[ADVANCE]` **Universal `j = 0` Resultant / Bézout Identity for `H(x) = x³ + b` and `H(x + c)`:**
`Res_x(x³ + b, (x + c)³ + b) = c³ (c⁶ + 27 b²)`! In any commutative ring `R`,
`c (c⁶ + 27 b²)` lies in the ideal `(x³ + b, (x + c)³ + b)`. -/
theorem weierstrass_j0_shift_bezout_universal {R : Type*} [CommRing R] (x c b : R) :
    c * (c ^ 6 + 27 * b ^ 2) =
      (4 * c ^ 4 + (3 * x - 3 * c) * (2 * c ^ 2 * x + c ^ 3 - 3 * b)) * (((x + c) ^ 3 + b) - (x ^ 3 + b))
      - 9 * c * (2 * c ^ 2 * x + c ^ 3 - 3 * b) * (x ^ 3 + b) := by
  ring

/-- `[ADVANCE — 100% UNCONDITIONAL]` **Kernel-Verified Cubic Non-Residuosity of `-1323` on Bitcoin `secp256k1`:**
Since `(-1323)^((p - 1) / 3) ≢ 1 (mod p)`, `-1323` is NOT a cube in `𝔽_p`, hence `c⁶ + 27 · 7² ≠ 0`
for EVERY `c : ZMod Secp256k1.p`! -/
theorem secp256k1_neg1323_not_cube :
    (∀ u : ZMod Secp256k1.p, u ^ 3 ≠ -(1323 : ZMod Secp256k1.p)) ∧
    (∀ c : ZMod Secp256k1.p, c ^ 6 + 27 * 7 ^ 2 ≠ 0) := by
  have hnot_cube : ∀ u : ZMod Secp256k1.p, u ^ 3 ≠ -(1323 : ZMod Secp256k1.p) := by
    intro u hu
    have hu0 : u ≠ 0 := by
      intro h0; subst h0
      simp only [zero_pow (by decide : 3 ≠ 0)] at hu
      have h1323 : (1323 : ZMod Secp256k1.p) = 0 := by linear_combination hu
      have hd := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 1323 Secp256k1.p).mp h1323)
      have hgt : 1323 < Secp256k1.p := by decide
      omega
    have h3div : 3 * ((Secp256k1.p - 1) / 3) = Secp256k1.p - 1 := by decide
    have h1 : (-(1323 : ZMod Secp256k1.p)) ^ ((Secp256k1.p - 1) / 3) = 1 := by
      rw [← hu, ← pow_mul, h3div]
      exact ZMod.pow_card_sub_one_eq_one hu0
    have hcast_neg : ((Secp256k1.p - 1323 : ℕ) : ZMod Secp256k1.p) = -(1323 : ZMod Secp256k1.p) := by
      have hle : 1323 ≤ Secp256k1.p := by decide
      rw [Nat.cast_sub hle, ZMod.natCast_self, Nat.cast_ofNat, zero_sub]
    have hpow := powModFuel_cast_zmod (fuel := 256) (a := Secp256k1.p - 1323)
      (e := (Secp256k1.p - 1) / 3) (m := Secp256k1.p) (r := Secp256k1.p) (by decide) (dvd_refl _)
    rw [hcast_neg, h1] at hpow
    have hlt : powModFuel 256 (Secp256k1.p - 1323) ((Secp256k1.p - 1) / 3) Secp256k1.p < Secp256k1.p := by decide
    have hne1 : powModFuel 256 (Secp256k1.p - 1323) ((Secp256k1.p - 1) / 3) Secp256k1.p ≠ 1 := by decide
    have hval := congrArg ZMod.val hpow
    rw [ZMod.val_natCast_of_lt hlt, ZMod.val_one] at hval
    exact hne1 hval
  refine ⟨hnot_cube, fun c hc => ?_⟩
  apply hnot_cube (c ^ 2)
  have h1 : (c ^ 2) ^ 3 = c ^ 6 := by ring
  have h2 : (27 * 7 ^ 2 : ZMod Secp256k1.p) = 1323 := by norm_num
  linear_combination h1 + hc - h2

/-- `[BREAKTHROUGH — 100% UNCONDITIONAL]` **Global Genus-4 Smoothness of `C_c` Across ALL Nonzero
Shifts `c ∈ 𝔽_p^\times` Over EVERY Field `K` of Characteristic `Secp256k1.p` (Including `𝔽̄_p`!):**
For EVERY `c : ZMod Secp256k1.p` with `c ≠ 0`, EVERY field `K` with `[CharP K Secp256k1.p]`,
and EVERY `x : K` (letting `cK := ZMod.castHom (dvd_refl _) K c`):
1. `x³ + 7` and `(x + cK)³ + 7` NEVER share a root (`¬ (x³ + 7 = 0 ∧ (x + cK)³ + 7 = 0)`);
2. Neither `x³ + 7` nor `(x + cK)³ + 7` has a repeated root (`¬ (x³ + 7 = 0 ∧ 3 x² = 0)`).
Hence `H(X) H(X + c)` is ALWAYS squarefree of degree `6` over `𝔽̄_p` on Bitcoin `secp256k1`,
and the projective 2-shift curve `C_c` NEVER degenerates below genus `4`! -/
theorem secp256k1_2shift_globally_smooth
    {K : Type*} [Field K] [CharP K Secp256k1.p]
    {c : ZMod Secp256k1.p} (hc : c ≠ 0) :
    let cK : K := ZMod.castHom (dvd_refl Secp256k1.p) K c
    (∀ x : K, ¬ (x ^ 3 + 7 = 0 ∧ (x + cK) ^ 3 + 7 = 0)) ∧
    (∀ x : K, ¬ (x ^ 3 + 7 = 0 ∧ 3 * x ^ 2 = 0)) := by
  intro cK
  let φ : ZMod Secp256k1.p →+* K := ZMod.castHom (dvd_refl Secp256k1.p) K
  have hφ_inj : Function.Injective φ := φ.injective
  have hφ_ne : ∀ z : ZMod Secp256k1.p, z ≠ 0 → φ z ≠ 0 := fun z hz h0 =>
    hz (hφ_inj (h0.trans (map_zero φ).symm))
  constructor
  · intro x ⟨hx1, hx2⟩
    have hprod_ne : c * (c ^ 6 + 27 * 7 ^ 2) ≠ 0 :=
      mul_ne_zero hc (secp256k1_neg1323_not_cube.2 c)
    have hK_ne : cK * (cK ^ 6 + 27 * 7 ^ 2) ≠ 0 := by
      have hmap : φ (c * (c ^ 6 + 27 * 7 ^ 2)) = cK * (cK ^ 6 + 27 * 7 ^ 2) := by
        simp only [cK, φ, map_mul, map_add, map_pow, map_ofNat]
      rw [← hmap]; exact hφ_ne _ hprod_ne
    have hbez := weierstrass_j0_shift_bezout_universal x cK (7 : K)
    rw [hx1, hx2] at hbez
    simp only [sub_zero, mul_zero] at hbez
    exact hK_ne hbez
  · intro x ⟨hx1, hx2⟩
    have h21_ne : (21 : ZMod Secp256k1.p) ≠ 0 := by
      intro h0
      have hd := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 21 Secp256k1.p).mp h0)
      have hgt : 21 < Secp256k1.p := by decide
      omega
    have h21K_ne : (21 : K) ≠ 0 := by
      have hmap : φ 21 = (21 : K) := map_ofNat φ 21
      rw [← hmap]; exact hφ_ne _ h21_ne
    have h21_eq : (21 : K) = 3 * (x ^ 3 + 7) - x * (3 * x ^ 2) := by ring
    rw [hx1, hx2] at h21_eq
    simp only [mul_zero, sub_zero] at h21_eq
    exact h21K_ne h21_eq

/-- `[ADVANCE]` **Exact `η₂ = 0` Splitting on `C_c`:**
When `η₂ = 0` (`α = β = 0`), the genus-4 sum splits into the elliptic `E₁` Artin–Schreier sum
(bounded by `4 √p`!) PLUS a single quadratic-character twist `∑_{(x,y) ∈ E} χ₂(H(x + c)) ψ_p(ξ x + η₁ y)`
(whose sheaf `ℒ_{ψ(ξx + η₁y)} ⊗ ℒ_{χ₂(H(x+c))}` has Euler characteristic `-10`, explaining `4 + 10 = 14 √p`!). -/
theorem shortWeierstrass_2shift_eta1_only_splitting {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    (a b c ξ η₁ : ZMod p) :
    ∑ xyz ∈ twoShiftCurvePts p a b c, (ZMod.stdAddChar (ξ * xyz.1 + η₁ * xyz.2.1) : ℂ) =
      (∑ xy ∈ Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b),
          (ZMod.stdAddChar (ξ * xy.1 + η₁ * xy.2) : ℂ)) +
      (∑ xy ∈ Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b),
          (quadraticChar (ZMod p) ((xy.1 + c) ^ 3 + a * (xy.1 + c) + b) : ℂ) *
          (ZMod.stdAddChar (ξ * xy.1 + η₁ * xy.2) : ℂ)) := by
  have h1 := shortWeierstrass_2shift_Keta_factorization a b c ξ η₁ 0
  simp only [zero_mul, add_zero] at h1
  rw [h1]
  have hfib : ∀ w : ZMod p → ℂ,
      (∑ xy ∈ Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b),
          w xy.1 * (ZMod.stdAddChar (ξ * xy.1 + η₁ * xy.2) : ℂ)) =
        ∑ x : ZMod p, w x * (ZMod.stdAddChar (ξ * x) : ℂ) * kEtaSum p η₁ (x ^ 3 + a * x + b) := by
    intro w
    have hfilt : (Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b) =
        (Finset.univ.sigma fun x : ZMod p =>
          Finset.univ.filter fun y : ZMod p => y ^ 2 = x ^ 3 + a * x + b).map
          ⟨fun q => (q.1, q.2), fun q₁ q₂ h => by cases q₁; cases q₂; cases h; rfl⟩ := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_sigma]
      exact ⟨fun h => ⟨⟨x, y⟩, h, rfl⟩, fun ⟨⟨x', y'⟩, h, heq⟩ => by rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact h⟩
    rw [hfilt, Finset.sum_map, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun x _ => ?_
    change ∑ y ∈ Finset.univ.filter (fun y : ZMod p => y ^ 2 = x ^ 3 + a * x + b),
        w x * (ZMod.stdAddChar (ξ * x + η₁ * y) : ℂ) = _
    unfold kEtaSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [AddChar.map_add_eq_mul]; ring
  have ha := hfib (fun _ => (1 : ℂ))
  simp only [one_mul] at ha
  have hb := hfib (fun x => (quadraticChar (ZMod p) ((x + c) ^ 3 + a * (x + c) + b) : ℂ))
  rw [ha, hb, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [kEtaSum_zero hp3]; ring

/-- `[ADVANCE]` **Sharp `G4 → HasCcCosYWeilBound (7 / 2)` Bridge:**
`HasLangSheafGenus4Bound E` implies `FixedGenWeilTransferFloor.HasCcCosYWeilBound (7 / 2)`
(sharpening `FixedGenWeilTransferFloor`'s constant `12` by a factor of `24 / 7 ≈ 3.43×`!). -/
theorem g4_implies_hasCcCosYWeilBound {p n : ℕ} [Fact p.Prime] [hn : Fact n.Prime]
    (E : PrimeWeierstrassFixedGen p n) (hG4 : HasLangSheafGenus4Bound E) :
    E.HasCcCosYWeilBound (7 / 2) := by
  have hn_odd : n % 2 = 1 := by
    rcases hn.out.odd_of_ne_two (by have := E.hn3; omega) with ⟨m, hm⟩; omega
  have hcos_exp : ∀ (η : ZMod p) (k : ℕ),
      ((E.cosYSign η k : ℝ) : ℂ) =
        (1 / 2 : ℂ) * (ZMod.stdAddChar (η * E.ptY k) : ℂ) +
        (1 / 2 : ℂ) * (ZMod.stdAddChar ((-η) * E.ptY k) : ℂ) := fun η k => by
    set φ : ℝ := 2 * Real.pi * (η.val : ℝ) * ((E.ptY k).val : ℝ) / (p : ℝ)
    have hpos : (ZMod.stdAddChar (η * E.ptY k) : ℂ) = Complex.exp ((φ : ℂ) * Complex.I) := by
      have hnat : η * E.ptY k = ((η.val * (E.ptY k).val : ℕ) : ZMod p) := by
        rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      rw [hnat, local_stdAddChar_natCast_eq_exp]
      congr 1; dsimp only [φ]; push_cast; ring
    have hneg : (ZMod.stdAddChar ((-η) * E.ptY k) : ℂ) = Complex.exp ((-(φ : ℝ) : ℂ) * Complex.I) := by
      have hstar : (ZMod.stdAddChar ((-η) * E.ptY k) : ℂ) =
          starRingEnd ℂ (ZMod.stdAddChar (η * E.ptY k) : ℂ) := by
        rw [local_star_stdAddChar]; congr 1; ring
      rw [hstar, hpos, ← Complex.exp_conj]; congr 1; simp
    rw [hpos, hneg, Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [Complex.cos_neg, Complex.sin_neg]
    rw [← Complex.ofReal_cos]; unfold PrimeWeierstrassFixedGen.cosYSign; ring
  have hsum_half_double : ∀ (g : ℕ → ℂ),
      (∀ k ∈ Finset.Icc 1 (n - 1), g (n - k) = g k) →
      ∑ k ∈ Finset.Icc 1 (n - 1), g k = 2 * ∑ k ∈ Finset.Icc 1 ((n - 1) / 2), g k := by
    intro g hg
    have hpart : Finset.Icc 1 (n - 1) =
        Finset.Icc 1 ((n - 1) / 2) ∪ Finset.Icc ((n - 1) / 2 + 1) (n - 1) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 ((n - 1) / 2)) (Finset.Icc ((n - 1) / 2 + 1) (n - 1)) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      simp only [Finset.mem_Icc] at hk1 hk2; omega
    have hbij : ∑ k ∈ Finset.Icc ((n - 1) / 2 + 1) (n - 1), g k =
        ∑ k ∈ Finset.Icc 1 ((n - 1) / 2), g k :=
      Finset.sum_nbij (fun k => n - k)
        (fun k hk => by simp only [Finset.mem_Icc] at hk ⊢; omega)
        (fun a ha b hb hab => by simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; dsimp at hab; omega)
        (fun j hj => by
          simp only [Finset.mem_coe, Finset.mem_Icc] at hj
          exact ⟨n - j, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by dsimp; omega⟩)
        (fun k hk => by
          have hk' : k ∈ Finset.Icc 1 (n - 1) := by simp only [Finset.mem_Icc] at hk ⊢; omega
          exact (hg k hk').symm)
    rw [hpart, Finset.sum_union hdisj, hbij]; ring
  refine ⟨by norm_num, fun c hc ξ η hη => ?_⟩
  let f : ℕ → ℕ → ℂ := fun k₁ k₂ =>
    if E.ptX k₂ = E.ptX k₁ + c then
      (ZMod.stdAddChar (ξ * E.ptX k₁) : ℂ) * ((E.cosYSign η k₁ * E.cosYSign η k₂ : ℝ) : ℂ)
    else 0
  have hf_sym2 : ∀ k₁ ∈ Finset.Icc 1 (n - 1), ∀ k₂ ∈ Finset.Icc 1 (n - 1), f k₁ (n - k₂) = f k₁ k₂ :=
    fun k₁ _ k₂ hk₂ => by
      dsimp only [f]; rw [E.neg_sym_x k₂ hk₂, E.cosYSign_even η hk₂]
  have hf_sym1 : ∀ k₁ ∈ Finset.Icc 1 (n - 1),
      (∑ k₂ ∈ Finset.Icc 1 (n - 1), f (n - k₁) k₂) = ∑ k₂ ∈ Finset.Icc 1 (n - 1), f k₁ k₂ :=
    fun k₁ hk₁ => Finset.sum_congr rfl fun k₂ _ => by
      dsimp only [f]; rw [E.neg_sym_x k₁ hk₁, E.cosYSign_even η hk₁]
  have hfull_eq : ∑ k₁ ∈ Finset.Icc 1 (n - 1), ∑ k₂ ∈ Finset.Icc 1 (n - 1), f k₁ k₂ =
      4 * ∑ k₁ ∈ Finset.Icc 1 ((n - 1) / 2), ∑ k₂ ∈ Finset.Icc 1 ((n - 1) / 2), f k₁ k₂ := by
    rw [hsum_half_double (fun k₁ => ∑ k₂ ∈ Finset.Icc 1 (n - 1), f k₁ k₂) hf_sym1]
    have hinner : ∀ k₁ ∈ Finset.Icc 1 ((n - 1) / 2),
        ∑ k₂ ∈ Finset.Icc 1 (n - 1), f k₁ k₂ = 2 * ∑ k₂ ∈ Finset.Icc 1 ((n - 1) / 2), f k₁ k₂ :=
      fun k₁ hk₁ => hsum_half_double (f k₁) (hf_sym2 k₁ (by simp only [Finset.mem_Icc] at hk₁ ⊢; omega))
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]; ring
  let T : ZMod p → ZMod p → ℂ := fun η₁ η₂ =>
    ∑ k₁ ∈ Finset.Icc 1 (n - 1), ∑ k₂ ∈ Finset.Icc 1 (n - 1),
      if E.ptX k₂ = E.ptX k₁ + c then
        (ZMod.stdAddChar (ξ * E.ptX k₁ + η₁ * E.ptY k₁ + η₂ * E.ptY k₂) : ℂ)
      else 0
  have hT_bound : ∀ η₁ η₂ : ZMod p, (η₁ ≠ 0 ∨ η₂ ≠ 0) → ‖T η₁ η₂‖ ≤ 14 * Real.sqrt (p : ℝ) := by
    intro η₁ η₂ hne
    have h := hG4 c hc 0 0 ξ η₁ η₂ (by rcases hne with h1 | h2; exact Or.inr (Or.inr (Or.inr (Or.inl h1))); exact Or.inr (Or.inr (Or.inr (Or.inr h2))))
    simp only [zero_mul, add_zero, AddChar.map_zero_eq_one, mul_one] at h
    rw [ite_eq_left_iff.mpr (fun h' => absurd hne h')] at h
    exact h
  have hfour_decomp : ∑ k₁ ∈ Finset.Icc 1 (n - 1), ∑ k₂ ∈ Finset.Icc 1 (n - 1), f k₁ k₂ =
      (1 / 4 : ℂ) * (T η η + T η (-η) + T (-η) η + T (-η) (-η)) := by
    dsimp only [T]
    simp only [← Finset.sum_add_distrib]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₂ _ => ?_
    dsimp only [f]
    split_ifs
    · rw [Complex.ofReal_mul, hcos_exp η k₁, hcos_exp η k₂]
      have ha1 : (ZMod.stdAddChar (ξ * E.ptX k₁ + η * E.ptY k₁ + η * E.ptY k₂) : ℂ) =
          (ZMod.stdAddChar (ξ * E.ptX k₁) : ℂ) * (ZMod.stdAddChar (η * E.ptY k₁) : ℂ) * (ZMod.stdAddChar (η * E.ptY k₂) : ℂ) := by
        rw [AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
      have ha2 : (ZMod.stdAddChar (ξ * E.ptX k₁ + η * E.ptY k₁ + (-η) * E.ptY k₂) : ℂ) =
          (ZMod.stdAddChar (ξ * E.ptX k₁) : ℂ) * (ZMod.stdAddChar (η * E.ptY k₁) : ℂ) * (ZMod.stdAddChar ((-η) * E.ptY k₂) : ℂ) := by
        rw [AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
      have ha3 : (ZMod.stdAddChar (ξ * E.ptX k₁ + (-η) * E.ptY k₁ + η * E.ptY k₂) : ℂ) =
          (ZMod.stdAddChar (ξ * E.ptX k₁) : ℂ) * (ZMod.stdAddChar ((-η) * E.ptY k₁) : ℂ) * (ZMod.stdAddChar (η * E.ptY k₂) : ℂ) := by
        rw [AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
      have ha4 : (ZMod.stdAddChar (ξ * E.ptX k₁ + (-η) * E.ptY k₁ + (-η) * E.ptY k₂) : ℂ) =
          (ZMod.stdAddChar (ξ * E.ptX k₁) : ℂ) * (ZMod.stdAddChar ((-η) * E.ptY k₁) : ℂ) * (ZMod.stdAddChar ((-η) * E.ptY k₂) : ℂ) := by
        rw [AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
      rw [ha1, ha2, ha3, ha4]; ring
    · ring
  have h16 : 4 * ‖∑ k₁ ∈ Finset.Icc 1 ((n - 1) / 2), ∑ k₂ ∈ Finset.Icc 1 ((n - 1) / 2), f k₁ k₂‖ ≤
      14 * Real.sqrt (p : ℝ) := by
    have hnorm4 : ‖(4 : ℂ) * ∑ k₁ ∈ Finset.Icc 1 ((n - 1) / 2), ∑ k₂ ∈ Finset.Icc 1 ((n - 1) / 2), f k₁ k₂‖ =
        4 * ‖∑ k₁ ∈ Finset.Icc 1 ((n - 1) / 2), ∑ k₂ ∈ Finset.Icc 1 ((n - 1) / 2), f k₁ k₂‖ := by
      rw [norm_mul]; norm_num
    rw [← hnorm4, ← hfull_eq, hfour_decomp, norm_mul]
    have h14 : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
    rw [h14]
    have htri1 := norm_add_le (T η η + T η (-η) + T (-η) η) (T (-η) (-η))
    have htri2 := norm_add_le (T η η + T η (-η)) (T (-η) η)
    have htri3 := norm_add_le (T η η) (T η (-η))
    have hb1 := hT_bound η η (Or.inl hη)
    have hb2 := hT_bound η (-η) (Or.inl hη)
    have hb3 := hT_bound (-η) η (Or.inr hη)
    have hb4 := hT_bound (-η) (-η) (Or.inl (neg_ne_zero.mpr hη))
    linarith
  change ‖∑ k₁ ∈ Finset.Icc 1 ((n - 1) / 2), ∑ k₂ ∈ Finset.Icc 1 ((n - 1) / 2), f k₁ k₂‖ ≤ (7 / 2) * Real.sqrt (p : ℝ)
  linarith

/-! ### 4E. Exact `E1 → G4` Fourier-in-Shift Convolution & Parseval Second-Moment Bridge -/

/-- General `G4` 2-shift sum for any coordinate maps `ptX, ptY : ℕ → ZMod p`. -/
noncomputable def g4ShiftSum {p n : ℕ} [Fact p.Prime] [Fact n.Prime]
    (ptX ptY : ℕ → ZMod p) (c : ZMod p) (α β : ZMod n) (ξ η₁ η₂ : ZMod p) : ℂ :=
  ∑ k₁ ∈ Finset.Icc 1 (n - 1), ∑ k₂ ∈ Finset.Icc 1 (n - 1),
    if ptX k₂ = ptX k₁ + c then
      (ZMod.stdAddChar (ξ * ptX k₁ + η₁ * ptY k₁ + η₂ * ptY k₂) : ℂ) *
      (ZMod.stdAddChar (α * (k₁ : ZMod n) + β * (k₂ : ZMod n)) : ℂ)
    else 0

/-- General `E1` elliptic exponential sum for any coordinate maps `ptX, ptY : ℕ → ZMod p`. -/
noncomputable def e1EllipticSum {p n : ℕ} [Fact p.Prime] [Fact n.Prime]
    (ptX ptY : ℕ → ZMod p) (α : ZMod n) (ξ η : ZMod p) : ℂ :=
  ∑ k ∈ Finset.Icc 1 (n - 1),
    (ZMod.stdAddChar (ξ * ptX k + η * ptY k) : ℂ) *
    (ZMod.stdAddChar (α * (k : ZMod n)) : ℂ)

/-- `[BREAKTHROUGH]` **Exact Fourier-in-Shift `G4 ↔ E1 × E1` Factorization (100% Unconditional!):**
For ANY `ptX, ptY : ℕ → ZMod p`, ANY `(α, β, ξ, η₁, η₂)`, and ANY dual shift frequency `lam : ZMod p`:
`zmodFourier (fun c => g4ShiftSum ptX ptY c α β ξ η₁ η₂) lam =
  e1EllipticSum ptX ptY α (ξ - lam) η₁ * e1EllipticSum ptX ptY β lam η₂`! -/
theorem g4_fourier_in_shift_eq_prod_E1 {p n : ℕ} [Fact p.Prime] [Fact n.Prime]
    (ptX ptY : ℕ → ZMod p) (α β : ZMod n) (ξ η₁ η₂ lam : ZMod p) :
    zmodFourier (fun c : ZMod p => g4ShiftSum ptX ptY c α β ξ η₁ η₂) lam =
      e1EllipticSum ptX ptY α (ξ - lam) η₁ * e1EllipticSum ptX ptY β lam η₂ := by
  unfold zmodFourier g4ShiftSum e1EllipticSum
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hswap : ∀ k₁ ∈ Finset.Icc 1 (n - 1),
      ∑ c : ZMod p, ∑ k₂ ∈ Finset.Icc 1 (n - 1),
        (if ptX k₂ = ptX k₁ + c then
          (ZMod.stdAddChar (ξ * ptX k₁ + η₁ * ptY k₁ + η₂ * ptY k₂) : ℂ) *
          (ZMod.stdAddChar (α * (k₁ : ZMod n) + β * (k₂ : ZMod n)) : ℂ)
        else 0) * (ZMod.stdAddChar (lam * c) : ℂ) =
      ∑ k₂ ∈ Finset.Icc 1 (n - 1),
        ((ZMod.stdAddChar ((ξ - lam) * ptX k₁ + η₁ * ptY k₁) : ℂ) * (ZMod.stdAddChar (α * (k₁ : ZMod n)) : ℂ)) *
        ((ZMod.stdAddChar (lam * ptX k₂ + η₂ * ptY k₂) : ℂ) * (ZMod.stdAddChar (β * (k₂ : ZMod n)) : ℂ)) := by
    intro k₁ _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₂ _ => ?_
    have huniq : ∀ c : ZMod p, (ptX k₂ = ptX k₁ + c) ↔ c = ptX k₂ - ptX k₁ := fun c => by
      constructor <;> intro h <;> linear_combination -h
    simp_rw [huniq, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq' Finset.univ (ptX k₂ - ptX k₁)]
    simp only [Finset.mem_univ, ↓reduceIte]
    have h1 : (ZMod.stdAddChar (ξ * ptX k₁ + η₁ * ptY k₁ + η₂ * ptY k₂) : ℂ) *
        (ZMod.stdAddChar (lam * (ptX k₂ - ptX k₁)) : ℂ) =
        (ZMod.stdAddChar ((ξ - lam) * ptX k₁ + η₁ * ptY k₁) : ℂ) *
        (ZMod.stdAddChar (lam * ptX k₂ + η₂ * ptY k₂) : ℂ) := by
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 1; ring
    have h2 : (ZMod.stdAddChar (α * (k₁ : ZMod n) + β * (k₂ : ZMod n)) : ℂ) =
        (ZMod.stdAddChar (α * (k₁ : ZMod n)) : ℂ) * (ZMod.stdAddChar (β * (k₂ : ZMod n)) : ℂ) :=
      AddChar.map_add_eq_mul _ _ _
    rw [h2]; linear_combination h1 * ((ZMod.stdAddChar (α * (k₁ : ZMod n)) : ℂ) * (ZMod.stdAddChar (β * (k₂ : ZMod n)) : ℂ))
  rw [Finset.sum_congr rfl hswap]
  simp_rw [← Finset.mul_sum]

/-- `[BREAKTHROUGH — FRONT B]` **Exact `E1 → G4` Parseval Second-Moment / RMS Bridge Over ALL Shifts `c ∈ 𝔽_p`!**
Assuming ONLY `E1` (ZERO `G4`!), the `L²`-mean-square of the genus-4 shift sum `B_c = g4ShiftSum ptX ptY c α β ξ η₁ η₂`
across all `c ∈ ZMod p` obeys square-root cancellation:
1. For ALL `α, β, ξ` and ALL `η₁ ≠ 0, η₂ ≠ 0`:
   `∑ c : ZMod p, ‖B_c‖² ≤ 256 * p²` (RMS over `c` is `≤ 16 √p` — matching `G4`'s `14 √p` up to `8/7`!);
2. For ALL `α ≠ 0, β ≠ 0` and ALL `ξ, η₁, η₂` (including `η₁ = η₂ = 0`!):
   `∑ c : ZMod p, ‖B_c‖² ≤ ((if η₁ ≠ 0 then 4 else 3) * (if η₂ ≠ 0 then 4 else 3))² * p²`
   — in particular, at `η₁ = η₂ = 0`, **`∑ c, ‖B_c‖² ≤ 81 p²` (RMS `≤ 9 √p < 12 √p`, STRICTLY SHARPER than `G4`'s `12 √p` on average over `c`!)**! -/
theorem g4_rms_over_shift_le_of_E1 {p n : ℕ} [hp : Fact p.Prime] [hn : Fact n.Prime]
    (ptX ptY : ℕ → ZMod p)
    (hE1 : ∀ (α : ZMod n) (ξ η : ZMod p), (ξ ≠ 0 ∨ η ≠ 0) →
      ‖e1EllipticSum ptX ptY α ξ η‖ ≤ (if η ≠ 0 then 4 else 3) * Real.sqrt (p : ℝ)) :
    (∀ (α β : ZMod n) (ξ η₁ η₂ : ZMod p), η₁ ≠ 0 → η₂ ≠ 0 →
      ∑ c : ZMod p, ‖g4ShiftSum ptX ptY c α β ξ η₁ η₂‖ ^ 2 ≤ 256 * (p : ℝ) ^ 2) ∧
    (∀ (α β : ZMod n) (ξ η₁ η₂ : ZMod p), α ≠ 0 → β ≠ 0 →
      ∑ c : ZMod p, ‖g4ShiftSum ptX ptY c α β ξ η₁ η₂‖ ^ 2 ≤
        ((if η₁ ≠ 0 then (4 : ℝ) else 3) * (if η₂ ≠ 0 then (4 : ℝ) else 3)) ^ 2 * (p : ℝ) ^ 2) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
  have hsp_sq : Real.sqrt (p : ℝ) ^ 2 = (p : ℝ) := Real.sq_sqrt hp_pos.le
  have h1_le_3sp : (1 : ℝ) ≤ 3 * Real.sqrt (p : ℝ) := by
    have hsp1 : (1 : ℝ) ≤ Real.sqrt (p : ℝ) := by
      rw [Real.le_sqrt (by norm_num) hp_pos.le]
      exact_mod_cast hp.out.pos
    linarith
  have he1_zero_freq : ∀ {α : ZMod n}, α ≠ 0 → ‖e1EllipticSum ptX ptY α 0 0‖ = 1 := by
    intro α hα
    unfold e1EllipticSum
    simp only [zero_mul, add_zero, AddChar.map_zero_eq_one, one_mul]
    have hbij : ∑ k ∈ Finset.Icc 1 (n - 1), (ZMod.stdAddChar (α * (k : ZMod n)) : ℂ) =
        ∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0, (ZMod.stdAddChar (α * k) : ℂ) :=
      (Finset.sum_nbij (fun k : ZMod n => k.val)
        (fun k hk => Finset.mem_Icc.mpr ⟨ZMod.val_pos.mpr (Finset.ne_of_mem_erase hk), by have := k.val_lt; omega⟩)
        (fun _ _ _ _ heq => ZMod.val_injective n heq)
        (fun j hj => by
          have hj' := Finset.mem_Icc.mp hj
          refine ⟨(j : ZMod n), Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun h0 => ?_, Finset.mem_univ _⟩),
            ZMod.val_natCast_of_lt (by omega)⟩
          have hv := ZMod.val_natCast_of_lt (by omega : j < n)
          rw [h0, ZMod.val_zero] at hv; omega)
        (fun k _ => by simp)).symm
    rw [hbij]
    have htot : (ZMod.stdAddChar (α * 0) : ℂ) +
        ∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0, (ZMod.stdAddChar (α * k) : ℂ) = 0 := by
      rw [Finset.add_sum_erase Finset.univ (fun k : ZMod n => (ZMod.stdAddChar (α * k) : ℂ))
        (Finset.mem_univ (0 : ZMod n)),
        sum_stdAddChar_mul α, ite_eq_right (fun h => absurd h hα)]
    simp only [mul_zero, AddChar.map_zero_eq_one] at htot
    have hneg1 : ∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0, (ZMod.stdAddChar (α * k) : ℂ) = -1 := by
      linear_combination htot
    rw [hneg1, norm_neg, norm_one]
  have hparseval_step : ∀ (α β : ZMod n) (ξ η₁ η₂ : ZMod p) (C₁ C₂ : ℝ),
      0 ≤ C₁ → 0 ≤ C₂ →
      (∀ lam : ZMod p, ‖e1EllipticSum ptX ptY α (ξ - lam) η₁‖ ≤ C₁ * Real.sqrt (p : ℝ)) →
      (∀ lam : ZMod p, ‖e1EllipticSum ptX ptY β lam η₂‖ ≤ C₂ * Real.sqrt (p : ℝ)) →
      ∑ c : ZMod p, ‖g4ShiftSum ptX ptY c α β ξ η₁ η₂‖ ^ 2 ≤ (C₁ * C₂) ^ 2 * (p : ℝ) ^ 2 := by
    intro α β ξ η₁ η₂ C₁ C₂ hC₁ hC₂ hb1 hb2
    have hP := zmod_parseval_L2 (fun c : ZMod p => g4ShiftSum ptX ptY c α β ξ η₁ η₂)
    have hbound : ∑ lam : ZMod p,
          ‖zmodFourier (fun c : ZMod p => g4ShiftSum ptX ptY c α β ξ η₁ η₂) lam‖ ^ 2 ≤
        (C₁ * C₂) ^ 2 * (p : ℝ) ^ 3 := by
      calc ∑ lam : ZMod p, ‖zmodFourier (fun c : ZMod p => g4ShiftSum ptX ptY c α β ξ η₁ η₂) lam‖ ^ 2
          = ∑ lam : ZMod p, (‖e1EllipticSum ptX ptY α (ξ - lam) η₁‖ * ‖e1EllipticSum ptX ptY β lam η₂‖) ^ 2 := by
              refine Finset.sum_congr rfl fun lam _ => ?_
              rw [g4_fourier_in_shift_eq_prod_E1, norm_mul]
        _ ≤ ∑ _lam : ZMod p, ((C₁ * Real.sqrt (p : ℝ)) * (C₂ * Real.sqrt (p : ℝ))) ^ 2 := by
              refine Finset.sum_le_sum fun lam _ => ?_
              exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
                (mul_le_mul (hb1 lam) (hb2 lam) (norm_nonneg _) (by positivity)) 2
        _ = (p : ℝ) * ((C₁ * Real.sqrt (p : ℝ)) * (C₂ * Real.sqrt (p : ℝ))) ^ 2 := by
              simp [Finset.sum_const, ZMod.card]
        _ = (C₁ * C₂) ^ 2 * (p : ℝ) ^ 3 := by
              have hsq : ((C₁ * Real.sqrt (p : ℝ)) * (C₂ * Real.sqrt (p : ℝ))) ^ 2 =
                  (C₁ * C₂) ^ 2 * (Real.sqrt (p : ℝ) ^ 2) ^ 2 := by ring
              rw [hsq, hsp_sq]; ring
    rw [hP] at hbound
    have hmul : (p : ℝ) * ∑ c : ZMod p, ‖g4ShiftSum ptX ptY c α β ξ η₁ η₂‖ ^ 2 ≤
        (p : ℝ) * ((C₁ * C₂) ^ 2 * (p : ℝ) ^ 2) := by linarith
    exact le_of_mul_le_mul_left hmul hp_pos
  constructor
  · intro α β ξ η₁ η₂ hη₁ hη₂
    have h := hparseval_step α β ξ η₁ η₂ 4 4 (by norm_num) (by norm_num)
      (fun lam => by
        have hb := hE1 α (ξ - lam) η₁ (Or.inr hη₁)
        rw [ite_eq_left_iff.mpr (fun h' => absurd hη₁ h')] at hb; exact hb)
      (fun lam => by
        have hb := hE1 β lam η₂ (Or.inr hη₂)
        rw [ite_eq_left_iff.mpr (fun h' => absurd hη₂ h')] at hb; exact hb)
    linarith
  · intro α β ξ η₁ η₂ hα hβ
    refine hparseval_step α β ξ η₁ η₂
      (if η₁ ≠ 0 then 4 else 3) (if η₂ ≠ 0 then 4 else 3)
      (by split_ifs <;> norm_num) (by split_ifs <;> norm_num) ?_ ?_
    · intro lam
      by_cases hne : ξ - lam ≠ 0 ∨ η₁ ≠ 0
      · exact hE1 α (ξ - lam) η₁ hne
      · push Not at hne
        rw [hne.1, hne.2, he1_zero_freq hα]
        simp only [ne_eq, not_true_eq_false, ↓reduceIte]
        exact h1_le_3sp
    · intro lam
      by_cases hne : lam ≠ 0 ∨ η₂ ≠ 0
      · exact hE1 β lam η₂ hne
      · push Not at hne
        rw [hne.1, hne.2, he1_zero_freq hβ]
        simp only [ne_eq, not_true_eq_false, ↓reduceIte]
        exact h1_le_3sp

/-- Direct `Secp256k1.G` instantiation of the `E1 → G4` Parseval RMS bridge:
under `HasSecp256k1LangSheafE1` ALONE, `∑ c, ‖B_c‖² ≤ 256 p²` (for `η₁ ≠ 0 ∧ η₂ ≠ 0`) and
`∑ c, ‖B_c‖² ≤ 81 p²` (for `α ≠ 0 ∧ β ≠ 0, η₁ = η₂ = 0`, RMS `≤ 9 √p < 12 √p`)! -/
theorem secp256k1_g4_rms_over_shift_of_E1 (hE1 : HasSecp256k1LangSheafE1) :
    (∀ (α β : ZMod Secp256k1.n) (ξ η₁ η₂ : ZMod Secp256k1.p), η₁ ≠ 0 → η₂ ≠ 0 →
      ∑ c : ZMod Secp256k1.p,
        ‖g4ShiftSum (fun k => affPointX (k • Secp256k1.G)) (fun k => affPointY (k • Secp256k1.G))
          c α β ξ η₁ η₂‖ ^ 2 ≤ 256 * (Secp256k1.p : ℝ) ^ 2) ∧
    (∀ (α β : ZMod Secp256k1.n) (ξ : ZMod Secp256k1.p), α ≠ 0 → β ≠ 0 →
      ∑ c : ZMod Secp256k1.p,
        ‖g4ShiftSum (fun k => affPointX (k • Secp256k1.G)) (fun k => affPointY (k • Secp256k1.G))
          c α β ξ 0 0‖ ^ 2 ≤ 81 * (Secp256k1.p : ℝ) ^ 2) := by
  obtain ⟨h1, h2⟩ := g4_rms_over_shift_le_of_E1
    (fun k => affPointX (k • Secp256k1.G)) (fun k => affPointY (k • Secp256k1.G)) hE1
  refine ⟨h1, fun α β ξ hα hβ => ?_⟩
  have h := h2 α β ξ 0 0 hα hβ
  simp only [ne_eq, not_true_eq_false, ↓reduceIte] at h
  linarith

end Section4FrontBGenus4Breakthroughs

end RhoFloor.Frontier.Track22
