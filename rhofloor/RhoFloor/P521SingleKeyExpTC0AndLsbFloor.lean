module

public import RhoFloor.BitcoinPQShrincsVsP521Floor
public import RhoFloor.P521UnconditionalECPP
public import RhoFloor.P521UnconditionalWeil
public import RhoFloor.P521CircuitAC0TC0PTFAndGateElimFloor
public import RhoFloor.WeilCharSumEngine
public import RhoFloor.ForsterSignRankFloor
public import RhoFloor.FixedGenWeilTransferFloor

/-!
# Shield 23: Unconditional Single-Key Exponential `signRank`, `UPP`, `MAJ/THR ∘ LTF`, Completely Unrestricted `THR ∘ THR` (Both Layers!), & 2D `LSB`-Box Equidistribution on Literal `NIST P-521`

This self-contained, 0-`sorry`, 0-`native_decide` Lean 4 module (strictly within
`[propext, Classical.choice, Quot.sound]`, zero custom axioms, **100% unconditional**)
establishes exponential single-key and split-key threshold-circuit, sign-rank, `UPP`,
unrestricted `THR ∘ THR` (arbitrary real weights on BOTH layers via Hadamard–Muroga), and
2D `LSB`-box `ProgressionFourier` equidistribution floors directly on **literal `NIST P-521`**
(`y² = x³ - 3x + p521_b` over `𝔽_{2^521 - 1}`):

1. **Section 1 — Zero-Free Cubic & Non-Square Shifted-Cubic Product for `a = -3` NIST Curves:**
   * `p521_cubic_ne_zero`: `x³ - 3x + p521_b ≠ 0` for EVERY `x : ZMod p521_p`
     (via cofactor-1 odd prime order `p521_n`, zero 2-torsion!).
   * `nist_a_neg3_shifted_cubic_prod_not_isSquare`: for ANY prime `p ≥ 5`, ANY `b_c : ZMod p`
     with `b_c - 2 ≠ 0` and `b_c + 2 ≠ 0`, and ANY distinct shifts `c₁ ≠ c₂ : ZMod p`, the product
     `((X + c₁)³ - 3(X + c₁) + b_c) * ((X + c₂)³ - 3(X + c₂) + b_c)` is monic of degree `6` and
     **not a square**.
   * `p521_hyperelliptic_pair_sum_le_2pow272`: unconditional incomplete degree-6 hyperelliptic
     character-sum bound `≤ 2^272` for EVERY split `a + b ≤ 520` on literal `NIST P-521`.

2. **Section 2 — Unconditional Single-Key Exponential `signRank`, `UPP`, `THR_W ∘ RealLTF`, &
   `MAJ_s ∘ RealLTF` on Literal `NIST P-521` (`isValidP521XBool`, `(124, 396)` / `(396, 124)` Split):**
   * **`2 ^ 61 < signRank (p521SplitSignMatrix 124 396)`** (`> 2.3 × 10¹⁸`, **6 billion×**
     `secp256k1`'s `3.79 × 10⁸` and **131,072×** `secp384k1`'s `2⁴⁴`!).
   * **`62 ≤ P.depth`** for EVERY `UPP` communication protocol (**+33 bits** above `secp256k1`!).
   * **`2 ^ 54 < ∑ j, (wTop j).natAbs`** (`> 1.8 × 10¹⁶`) for EVERY unbounded-weight
     `THR_W ∘ RealLTF` computing `isValidP521XBool` on `x < p521_p`.
   * **`2 ^ 54 < s`** (`> 1.8 × 10¹⁶` arbitrary-real-weight voters!) for EVERY
     `MAJ_s ∘ RealLTF` (`s`-gate majority of arbitrary-real-weight `RealLTF 521` gates) computing
     `isValidP521XBool` on ONE single `NIST P-521` key!

3. **Section 3 — Unconditional Completely Unrestricted `THR_s ∘ THR` (Arbitrary Real Weights on
   BOTH Layers!) on Literal `NIST P-521`:**
   * **Single-Key (`isValidP521XBool`):** via `murogaWeightBound 31 ≤ 2^54`, EVERY completely
     unrestricted depth-2 `THR_s ∘ THR` circuit (arbitrary real weights on BOTH layers!) computing
     `isValidP521XBool` on `x < p521_p` requires **`32 ≤ s`** bottom gates (vs `17` on `secp256k1`
     and `25` on `secp384k1`!).
   * **Split-Key (`p521SplitInnerProd`):** via `p521_split_innerProd_thr_ltf_gt_2pow250` and
     `murogaWeightBound 102 ≤ 2^250`, EVERY completely unrestricted `RealThrOfLTF s ShortKeys521
     ShortKeys521` computing `p521SplitInnerProd` requires **`103 ≤ s`** gates (vs `58` on
     `secp256k1` and `81` on `secp384k1`!).

4. **Section 4 — Unconditional 2D `LSB`-Box `ProgressionFourier` Discrepancy on Literal `NIST P-521`:**
   * Wires `P521UnconditionalWeil.p521_expSum_sharp_weil_eta_ne_zero` / `…_eta_eq_zero` directly
     into `WeilCharSumEngine.abs_card_mem_prod_sub_le_nine_mul_sq_log` (`B = 4 √p521_p`), proving
     exact 2D `(x mod 2^{k_x}, y mod 2^{k_y})` equidistribution on the full literal `NIST P-521`
     affine curve with discrepancy `≤ 36 · √p521_p · (log p521_p)²`!
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

namespace RhoFloor.P521SingleKeyExpTC0AndLsbFloor

open scoped Matrix BigOperators Polynomial
open RhoFloor.BitcoinPQShrincsVsP521Floor
open RhoFloor.P521UnconditionalECPP
open RhoFloor.P521UnconditionalWeil
open RhoFloor.P521CircuitAC0TC0PTFAndGateElimFloor
open RhoFloor.WeilCharSumEngine
open RhoFloor.ForsterSignRankFloor
open RhoFloor.CommunicationFloor
open RhoFloor.CircuitDefs
open RhoFloor.AC0Floor
open RhoFloor.PTFFloor
open RhoFloor.GoldreichLevin
open RhoFloor.FormulaHittingFloor
open RhoFloor.RangeAvoidance

/-! ## Section 0: Self-Contained Bit-Split Separability & Gram-Gershgorin Spectral Norm Helpers -/

/-- Split low `a + b` bits of an `n`-bit string as `u + 2^a * v` (with high bits `0`),
indexed by `(v : Fin (2^b), u : Fin (2^a))` so the smaller side `Fin (2^b)` is on the left for
`ForsterSignRankFloor.thrOfLTF_weightSum_lower_opNorm`. -/
def p521SplitBits (a b n : ℕ) (v : Fin (2 ^ b)) (u : Fin (2 ^ a)) : Cube n :=
  encodeNat n (u.val + 2 ^ a * v.val)

private theorem testBit_add_mul_two_pow_p521 {x y k i : ℕ} (hx : x < 2 ^ k) :
    (x + 2 ^ k * y).testBit i = if i < k then x.testBit i else y.testBit (i - k) := by
  by_cases hi : i < k
  · rw [ite_eq_left hi, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by rw [← pow_add, Nat.add_sub_of_le hi.le]
    have hdiv : (x + 2 ^ k * y) / 2 ^ i = x / 2 ^ i + 2 ^ (k - i) * y := by
      rw [hpow, mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)]
    have heven : 2 ∣ 2 ^ (k - i) := dvd_pow_self 2 (by omega)
    rcases heven with ⟨q, hq⟩
    rw [hdiv, hq, mul_assoc, Nat.add_mul_mod_self_left]
  · rw [ite_eq_right hi, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hki : k ≤ i := Nat.le_of_not_lt hi
    have hpow : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by rw [← pow_add, Nat.add_sub_of_le hki]
    have hdiv1 : (x + 2 ^ k * y) / 2 ^ k = y := by
      rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hx, zero_add]
    rw [hpow, ← Nat.div_div_eq_div_mul, hdiv1]

private theorem p521SplitBits_apply (a b n : ℕ) (v : Fin (2 ^ b)) (u : Fin (2 ^ a)) (i : Fin n) :
    p521SplitBits a b n v u i =
      if i.val < a then u.val.testBit i.val
      else if i.val < a + b then v.val.testBit (i.val - a)
      else false := by
  unfold p521SplitBits encodeNat
  rw [testBit_add_mul_two_pow_p521 u.isLt]
  by_cases ha : i.val < a
  · simp [ha]
  · rw [ite_eq_right ha]
    by_cases hab : i.val < a + b
    · simp [ha, hab]
    · simp only [ha, hab, ↓reduceIte]
      exact Nat.testBit_eq_false_of_lt
        (v.isLt.trans_le (Nat.pow_le_pow_right (by decide) (show b ≤ i.val - a by omega)))

/-- Every single-key `RealLTF n` is automatically a `SeparableLTF (Fin (2^b)) (Fin (2^a))`
across the bit-split `x = u + 2^a * v`. -/
def realLTFToSepSplit {n : ℕ} (a b : ℕ) (g : FixedGenWeilTransferFloor.RealLTF n) :
    SeparableLTF (Fin (2 ^ b)) (Fin (2 ^ a)) where
  a v := ∑ i : Fin n, if ¬ i.val < a ∧ i.val < a + b then
            (if v.val.testBit (i.val - a) then g.w i else 0) else 0
  b u := ∑ i : Fin n, if i.val < a then (if u.val.testBit i.val then g.w i else 0) else 0
  θ := g.θ

theorem realLTFToSepSplit_eval {n : ℕ} (a b : ℕ) (g : FixedGenWeilTransferFloor.RealLTF n)
    (v : Fin (2 ^ b)) (u : Fin (2 ^ a)) :
    (realLTFToSepSplit a b g).eval v u = g.eval (p521SplitBits a b n v u) := by
  classical
  unfold SeparableLTF.eval realLTFToSepSplit FixedGenWeilTransferFloor.RealLTF.eval
    FixedGenWeilTransferFloor.linSum
  refine decide_eq_decide.mpr (iff_of_eq (congrArg (g.θ ≤ ·) ?_))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [p521SplitBits_apply]
  by_cases ha : i.val < a
  · simp [ha]
  · by_cases hab : i.val < a + b
    · simp [ha, hab]
    · simp [ha, hab]

/-- Lift an integer-top `THR_W ∘ RealLTF` on `Cube n` to a `ThrOfLTF` on `(Fin (2^b), Fin (2^a))`. -/
def intTopThrToSepSplit {n s : ℕ} (a b : ℕ)
    (g : Fin s → FixedGenWeilTransferFloor.RealLTF n) (wTop : Fin s → ℤ) (θTop : ℤ) :
    ThrOfLTF s (Fin (2 ^ b)) (Fin (2 ^ a)) where
  gates j := realLTFToSepSplit a b (g j)
  weights := wTop
  threshold := θTop

theorem intTopThrToSepSplit_eval {n s : ℕ} (a b : ℕ)
    (g : Fin s → FixedGenWeilTransferFloor.RealLTF n) (wTop : Fin s → ℤ) (θTop : ℤ)
    (v : Fin (2 ^ b)) (u : Fin (2 ^ a)) :
    (intTopThrToSepSplit a b g wTop θTop).eval v u =
      evalLTF wTop θTop (fun j => (g j).eval (p521SplitBits a b n v u)) := by
  classical
  unfold ThrOfLTF.eval intTopThrToSepSplit evalLTF
  refine decide_eq_decide.mpr (iff_of_eq (congrArg (θTop ≤ ·) ?_))
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [realLTFToSepSplit_eval]

@[simp] theorem intTopThrToSepSplit_weightSum {n s : ℕ} (a b : ℕ)
    (g : Fin s → FixedGenWeilTransferFloor.RealLTF n) (wTop : Fin s → ℤ) (θTop : ℤ) :
    (intTopThrToSepSplit a b g wTop θTop).weightSum = ∑ j : Fin s, (wTop j).natAbs :=
  rfl

/-- Transpose invariance of `HasOpNormLe` (self-contained, 30 lines). -/
private theorem hasOpNormLe_transpose_p521 {X Y : Type*} [Fintype X] [Fintype Y]
    {M : Matrix X Y ℝ} {B : ℝ} (hB : HasOpNormLe M B) :
    HasOpNormLe Mᵀ B := by
  refine ⟨hB.1, fun u => ?_⟩
  let w : Y → ℝ := fun y => ∑ x : X, Mᵀ y x * u x
  change ∑ y : Y, w y ^ 2 ≤ B ^ 2 * ∑ x : X, u x ^ 2
  have hsum : (∑ y : Y, w y ^ 2) = ∑ x : X, ∑ y : Y, M x y * u x * w y := by
    calc (∑ y : Y, w y ^ 2)
        = ∑ y : Y, w y * (∑ x : X, M x y * u x) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            simp [w, sq, Matrix.transpose_apply]
      _ = ∑ y : Y, ∑ x : X, M x y * u x * w y := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => by ring
      _ = ∑ x : X, ∑ y : Y, M x y * u x * w y := Finset.sum_comm
  have hbil := bilinear_abs_le_of_hasOpNormLe hB u w
  have hw_nn : 0 ≤ ∑ y : Y, w y ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hu_nn : 0 ≤ ∑ x : X, u x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hle : ∑ y : Y, w y ^ 2 ≤
      B * Real.sqrt (∑ x : X, u x ^ 2) * Real.sqrt (∑ y : Y, w y ^ 2) :=
    calc ∑ y : Y, w y ^ 2
        = ∑ x : X, ∑ y : Y, M x y * u x * w y := hsum
      _ ≤ |∑ x : X, ∑ y : Y, M x y * u x * w y| := le_abs_self _
      _ ≤ B * Real.sqrt (∑ x : X, u x ^ 2) * Real.sqrt (∑ y : Y, w y ^ 2) := hbil
  by_cases hw0 : ∑ y : Y, w y ^ 2 = 0
  · rw [hw0]; positivity
  · have hw_pos : 0 < ∑ y : Y, w y ^ 2 := lt_of_le_of_ne hw_nn (Ne.symm hw0)
    have hsqrt_pos : 0 < Real.sqrt (∑ y : Y, w y ^ 2) := Real.sqrt_pos.mpr hw_pos
    have h1 : Real.sqrt (∑ y : Y, w y ^ 2) * Real.sqrt (∑ y : Y, w y ^ 2) ≤
        (B * Real.sqrt (∑ x : X, u x ^ 2)) * Real.sqrt (∑ y : Y, w y ^ 2) := by
      rwa [Real.mul_self_sqrt hw_nn]
    have h2 : Real.sqrt (∑ y : Y, w y ^ 2) ≤ B * Real.sqrt (∑ x : X, u x ^ 2) :=
      le_of_mul_le_mul_right h1 hsqrt_pos
    have hsq : (Real.sqrt (∑ y : Y, w y ^ 2)) ^ 2 ≤ (B * Real.sqrt (∑ x : X, u x ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
    rw [Real.sq_sqrt hw_nn, mul_pow, Real.sq_sqrt hu_nn] at hsq
    exact hsq

/-- Gram-Gershgorin spectral operator norm bound for `M : Matrix X Y ℝ` (bounds `‖M‖₂` via
row Gram matrix `M * Mᵀ`!). -/
private theorem hasOpNormLe_of_row_gram_gershgorin {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] (M : Matrix X Y ℝ) (D R : ℝ) (hDR : 0 ≤ D + R)
    (hdiag : ∀ v : X, ∑ u : Y, M v u * M v u ≤ D)
    (hoff : ∀ v₁ : X, ∑ v₂ ∈ Finset.univ.erase v₁, |∑ u : Y, M v₁ u * M v₂ u| ≤ R) :
    HasOpNormLe M (Real.sqrt (D + R)) := by
  have hT : HasOpNormLe Mᵀ (Real.sqrt (D + R)) := by
    refine ⟨Real.sqrt_nonneg _, fun w => ?_⟩
    rw [Real.sq_sqrt hDR]
    let G : X → X → ℝ := fun v₁ v₂ => ∑ u : Y, M v₁ u * M v₂ u
    have hsym : ∀ v₁ v₂, G v₁ v₂ = G v₂ v₁ := fun v₁ v₂ =>
      Finset.sum_congr rfl fun u _ => mul_comm _ _
    have hexpand : (∑ u : Y, (∑ v : X, Mᵀ u v * w v) ^ 2) =
        ∑ v₁ : X, ∑ v₂ : X, G v₁ v₂ * (w v₁ * w v₂) := by
      calc (∑ u : Y, (∑ v : X, Mᵀ u v * w v) ^ 2)
          = ∑ u : Y, (∑ v₁ : X, M v₁ u * w v₁) * (∑ v₂ : X, M v₂ u * w v₂) := by
              simp_rw [sq, Matrix.transpose_apply]
        _ = ∑ u : Y, ∑ v₁ : X, ∑ v₂ : X, (M v₁ u * M v₂ u) * (w v₁ * w v₂) := by
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun v₁ _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun v₂ _ => by ring
        _ = ∑ v₁ : X, ∑ v₂ : X, G v₁ v₂ * (w v₁ * w v₂) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun v₁ _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun v₂ _ => by rw [← Finset.sum_mul]
    rw [hexpand]
    have hsplit : ∀ v₁ : X,
        (∑ v₂ : X, G v₁ v₂ * (w v₁ * w v₂)) =
          G v₁ v₁ * w v₁ ^ 2 + ∑ v₂ ∈ Finset.univ.erase v₁, G v₁ v₂ * (w v₁ * w v₂) := fun v₁ => by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v₁), sq]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have h1 : (∑ v₁ : X, G v₁ v₁ * w v₁ ^ 2) ≤ D * ∑ v₁ : X, w v₁ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun v₁ _ => mul_le_mul_of_nonneg_right (hdiag v₁) (sq_nonneg _)
    have h2 : (∑ v₁ : X, ∑ v₂ ∈ Finset.univ.erase v₁, G v₁ v₂ * (w v₁ * w v₂)) ≤
        R * ∑ v₁ : X, w v₁ ^ 2 := by
      have hpt : ∀ v₁ v₂ : X, G v₁ v₂ * (w v₁ * w v₂) ≤
          |G v₁ v₂| * (w v₁ ^ 2 + w v₂ ^ 2) / 2 := fun v₁ v₂ => by
        have hab : |w v₁ * w v₂| ≤ (w v₁ ^ 2 + w v₂ ^ 2) / 2 := by
          rw [abs_le]; constructor <;> nlinarith [sq_nonneg (w v₁ - w v₂), sq_nonneg (w v₁ + w v₂)]
        calc G v₁ v₂ * (w v₁ * w v₂)
            ≤ |G v₁ v₂ * (w v₁ * w v₂)| := le_abs_self _
          _ = |G v₁ v₂| * |w v₁ * w v₂| := abs_mul _ _
          _ ≤ |G v₁ v₂| * ((w v₁ ^ 2 + w v₂ ^ 2) / 2) := mul_le_mul_of_nonneg_left hab (abs_nonneg _)
          _ = |G v₁ v₂| * (w v₁ ^ 2 + w v₂ ^ 2) / 2 := by ring
      have hsym_sum :
          (∑ v₁ : X, ∑ v₂ ∈ Finset.univ.erase v₁, |G v₁ v₂| * (w v₁ ^ 2 + w v₂ ^ 2) / 2) =
          ∑ v₁ : X, (∑ v₂ ∈ Finset.univ.erase v₁, |G v₁ v₂|) * w v₁ ^ 2 := by
        have hhalf : ∀ v₁ v₂ : X, |G v₁ v₂| * (w v₁ ^ 2 + w v₂ ^ 2) / 2 =
            |G v₁ v₂| * w v₁ ^ 2 / 2 + |G v₁ v₂| * w v₂ ^ 2 / 2 := fun _ _ => by ring
        simp_rw [hhalf, Finset.sum_add_distrib]
        have hsecond : (∑ v₁ : X, ∑ v₂ ∈ Finset.univ.erase v₁, |G v₁ v₂| * w v₂ ^ 2 / 2) =
            ∑ v₁ : X, ∑ v₂ ∈ Finset.univ.erase v₁, |G v₁ v₂| * w v₁ ^ 2 / 2 := by
          have hfilt : ∀ (f : X → X → ℝ),
              (∑ v₁ : X, ∑ v₂ ∈ Finset.univ.erase v₁, f v₁ v₂) =
              ∑ v₁ : X, ∑ v₂ : X, if v₂ ≠ v₁ then f v₁ v₂ else 0 := fun f => by
            refine Finset.sum_congr rfl fun v₁ _ => ?_
            rw [← Finset.sum_filter]
            congr 1; ext v₂; simp [Finset.mem_erase]
          rw [hfilt, hfilt, Finset.sum_comm]
          refine Finset.sum_congr rfl fun v₁ _ => Finset.sum_congr rfl fun v₂ _ => ?_
          by_cases h : v₁ = v₂
          · subst h; simp
          · simp [h, Ne.symm h, hsym v₂ v₁]
        rw [hsecond, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v₁ _ => ?_
        rw [← Finset.sum_add_distrib, Finset.sum_mul]
        refine Finset.sum_congr rfl fun v₂ _ => by ring
      calc (∑ v₁ : X, ∑ v₂ ∈ Finset.univ.erase v₁, G v₁ v₂ * (w v₁ * w v₂))
          ≤ ∑ v₁ : X, ∑ v₂ ∈ Finset.univ.erase v₁, |G v₁ v₂| * (w v₁ ^ 2 + w v₂ ^ 2) / 2 :=
            Finset.sum_le_sum fun v₁ _ => Finset.sum_le_sum fun v₂ _ => hpt v₁ v₂
        _ = ∑ v₁ : X, (∑ v₂ ∈ Finset.univ.erase v₁, |G v₁ v₂|) * w v₁ ^ 2 := hsym_sum
        _ ≤ ∑ v₁ : X, R * w v₁ ^ 2 :=
            Finset.sum_le_sum fun v₁ _ => mul_le_mul_of_nonneg_right (hoff v₁) (sq_nonneg _)
        _ = R * ∑ v₁ : X, w v₁ ^ 2 := (Finset.mul_sum _ _ _).symm
    linarith
  simpa using hasOpNormLe_transpose_p521 hT

/-! ## Section 1: Zero-Free `NIST P-521` Cubic & Non-Square Shifted-Cubic Product (`a = -3`) -/

/-- Exact validity predicate for a candidate natural number `x` to be the `x`-coordinate of an
affine point on literal `NIST P-521`: `x < p521_p` and `x³ - 3x + p521_b` is a square in
`ZMod p521_p`. -/
noncomputable def isValidP521XNat (x : ℕ) : Bool :=
  by
    classical
    exact decide (x < p521_p ∧ ∃ y : ZMod p521_p,
      y ^ 2 = (x : ZMod p521_p) ^ 3 - 3 * (x : ZMod p521_p) + (p521_b : ZMod p521_p))

/-- Single-key 521-bit Boolean function `isValidP521XBool : Cube 521 → Bool` testing whether
a 521-bit string decodes to a valid `NIST P-521` affine `x`-coordinate. -/
noncomputable def isValidP521XBool (x : Cube 521) : Bool :=
  isValidP521XNat (decodeNat x)

/-- Single-key `±1` sign matrix `2^b × 2^a` obtained by splitting a 521-bit `NIST P-521`
`x`-coordinate `x = u + 2^a · v` across `v : Fin (2^b)` (rows) and `u : Fin (2^a)` (cols). -/
noncomputable def p521SplitSignMatrix (a b : ℕ) : Matrix (Fin (2 ^ b)) (Fin (2 ^ a)) ℝ :=
  boolSignMatrix (fun v u => isValidP521XBool (p521SplitBits a b 521 v u))

theorem isValidP521XNat_eq_true_iff (x : ℕ) :
    isValidP521XNat x = true ↔
      x < p521_p ∧ ∃ y : ZMod p521_p,
        y ^ 2 = (x : ZMod p521_p) ^ 3 - 3 * (x : ZMod p521_p) + (p521_b : ZMod p521_p) := by
  classical
  unfold isValidP521XNat
  exact decide_eq_true_iff

private theorem weierstrass_y_zero_two_torsion {K : Type*} [Field K] [DecidableEq K]
    (W : WeierstrassCurve.Affine K) (ha₁ : W.a₁ = 0) (ha₃ : W.a₃ = 0)
    {x : K} (hns : W.Nonsingular x 0) :
    let P : W.Point := WeierstrassCurve.Affine.Point.some x 0 hns
    2 • P = 0 ∧ P ≠ 0 := by
  intro P
  constructor
  · have hneg : -P = P := by
      dsimp only [P]
      rw [WeierstrassCurve.Affine.Point.neg_some]
      congr 1
      rw [WeierstrassCurve.Affine.negY, ha₁, ha₃]
      ring
    rw [two_nsmul]
    calc P + P = P + (-P) := by rw [hneg]
      _ = 0 := add_neg_cancel P
  · intro h0
    change WeierstrassCurve.Affine.Point.some x 0 hns = WeierstrassCurve.Affine.Point.zero at h0
    cases h0

/-- **Zero-Free Cubic on Literal `NIST P-521`:**
Because `#E_{P-521}(𝔽_p) = p521_n` is an odd prime, `E_{P-521}(𝔽_p)` has NO 2-torsion points
(`y = 0`), so `x³ - 3x + p521_b ≠ 0` for EVERY `x : ZMod p521_p`! -/
theorem p521_cubic_ne_zero (x : ZMod p521_p) :
    x ^ 3 - 3 * x + (p521_b : ZMod p521_p) ≠ 0 := by
  intro h0
  have heq : p521_affCurve.Equation x 0 := by
    rw [WeierstrassCurve.Affine.equation_iff]
    change (0 : ZMod p521_p) ^ 2 + 0 * x * 0 + 0 * 0 =
      x ^ 3 + 0 * x ^ 2 + (-3 : ZMod p521_p) * x + (p521_b : ZMod p521_p)
    ring_nf
    linear_combination -h0
  have hns : p521_affCurve.Nonsingular x 0 :=
    (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero p521_curve_Δ_ne_zero).mp heq
  obtain ⟨h2nsmul, hP_ne⟩ := weierstrass_y_zero_two_torsion p521_affCurve rfl rfl hns
  let P : p521_affCurve.Point := WeierstrassCurve.Affine.Point.some x 0 hns
  have hdvd2 : addOrderOf P ∣ 2 := addOrderOf_dvd_of_nsmul_eq_zero h2nsmul
  have hdvdn : addOrderOf P ∣ p521_n := by
    rw [← p521_fintype_card_eq_n]
    exact addOrderOf_dvd_card
  have hcop : Nat.Coprime 2 p521_n := by
    have hodd : p521_n % 2 = 1 := by decide
    exact Nat.Coprime.symm (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hodd))
  have hord1 : addOrderOf P = 1 := Nat.eq_one_of_dvd_coprimes hcop hdvd2 hdvdn
  have hP0 : P = 0 := by
    have h1P : 1 • P = 0 := hord1 ▸ addOrderOf_nsmul_eq_zero P
    simpa only [one_nsmul] using h1P
  exact hP_ne hP0

/-- Exact zero-free Legendre sign identity for literal `NIST P-521`:
for EVERY `x < p521_p`, `boolSign (isValidP521XNat x) = -legendreSym p521_p (x³ - 3x + p521_b)`. -/
theorem p521_boolSign_isValidP521X_eq_neg_legendreSym {x : ℕ} (hx : x < p521_p) :
    (boolSign (isValidP521XNat x) : ℝ) =
      -(legendreSym p521_p ((x : ℤ) ^ 3 - 3 * (x : ℤ) + (p521_b : ℤ)) : ℝ) := by
  have hne : (((x : ℤ) ^ 3 - 3 * (x : ℤ) + (p521_b : ℤ) : ℤ) : ZMod p521_p) ≠ 0 := by
    push_cast
    exact p521_cubic_ne_zero (x : ZMod p521_p)
  by_cases hval : isValidP521XNat x = true
  · rw [hval]
    obtain ⟨_, y, hy⟩ := (isValidP521XNat_eq_true_iff x).mp hval
    have hsq : IsSquare ((((x : ℤ) ^ 3 - 3 * (x : ℤ) + (p521_b : ℤ) : ℤ) : ZMod p521_p)) := by
      refine ⟨y, ?_⟩
      push_cast
      rw [← sq, hy]
    have hleg : legendreSym p521_p ((x : ℤ) ^ 3 - 3 * (x : ℤ) + (p521_b : ℤ)) = 1 :=
      (legendreSym.eq_one_iff p521_p hne).mpr hsq
    simp [boolSign, hleg]
  · have hf : isValidP521XNat x = false := Bool.eq_false_iff.mpr hval
    rw [hf]
    have hnot : ¬ IsSquare ((((x : ℤ) ^ 3 - 3 * (x : ℤ) + (p521_b : ℤ) : ℤ) : ZMod p521_p)) := by
      rintro ⟨y, hy⟩
      have ht : isValidP521XNat x = true := (isValidP521XNat_eq_true_iff x).mpr
        ⟨hx, y, by rw [sq]; push_cast at hy; exact hy.symm⟩
      exact hval ht
    have hleg : legendreSym p521_p ((x : ℤ) ^ 3 - 3 * (x : ℤ) + (p521_b : ℤ)) = -1 :=
      (legendreSym.eq_neg_one_iff p521_p).mpr hnot
    simp [boolSign, hleg]

/-- **Universal Non-Squareness of Shifted-Cubic Products for `a = -3` NIST Curves:**
For EVERY prime `p ≥ 5`, EVERY `b_c : ZMod p` with `b_c - 2 ≠ 0` and `b_c + 2 ≠ 0`, and
EVERY pair of distinct shifts `c₁ ≠ c₂ : ZMod p`, the product
`((X + c₁)³ - 3(X + c₁) + b_c) * ((X + c₂)³ - 3(X + c₂) + b_c)` is monic of degree `6` and
NOT a square in `(ZMod p)[X]`! -/
theorem nist_a_neg3_shifted_cubic_prod_not_isSquare {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {b_c c₁ c₂ : ZMod p} (hb_m2 : b_c - 2 ≠ 0) (hb_p2 : b_c + 2 ≠ 0) (hc : c₁ ≠ c₂) :
    let g₁ : (ZMod p)[X] := (Polynomial.X + Polynomial.C c₁) ^ 3 -
      Polynomial.C 3 * (Polynomial.X + Polynomial.C c₁) + Polynomial.C b_c
    let g₂ : (ZMod p)[X] := (Polynomial.X + Polynomial.C c₂) ^ 3 -
      Polynomial.C 3 * (Polynomial.X + Polynomial.C c₂) + Polynomial.C b_c
    (g₁ * g₂).Monic ∧ (g₁ * g₂).natDegree = 6 ∧ ¬ IsSquare (g₁ * g₂) := by
  intro g₁ g₂
  have h3_ne : (3 : ZMod p) ≠ 0 := by
    intro h0
    have h3p : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) h3p; omega
  have hcubic_props : ∀ c : ZMod p,
      let g : (ZMod p)[X] := (Polynomial.X + Polynomial.C c) ^ 3 -
        Polynomial.C 3 * (Polynomial.X + Polynomial.C c) + Polynomial.C b_c
      g.Monic ∧ g.natDegree = 3 ∧ Squarefree g := fun c => by
    intro g
    have hlin_mon : (Polynomial.X + Polynomial.C c : (ZMod p)[X]).Monic := Polynomial.monic_X_add_C c
    have hlin_deg : (Polynomial.X + Polynomial.C c : (ZMod p)[X]).natDegree = 1 :=
      Polynomial.natDegree_X_add_C c
    have hpow_mon : ((Polynomial.X + Polynomial.C c) ^ 3 : (ZMod p)[X]).Monic := hlin_mon.pow 3
    have hpow_deg : ((Polynomial.X + Polynomial.C c) ^ 3 : (ZMod p)[X]).natDegree = 3 := by
      rw [hlin_mon.natDegree_pow, hlin_deg, mul_one]
    have hlow_deg : (-Polynomial.C 3 * (Polynomial.X + Polynomial.C c) + Polynomial.C b_c :
        (ZMod p)[X]).natDegree < 3 := by
      have h1 : (-Polynomial.C (3 : ZMod p) * (Polynomial.X + Polynomial.C c) :
          (ZMod p)[X]).natDegree ≤ 1 := by
        calc (-Polynomial.C (3 : ZMod p) * (Polynomial.X + Polynomial.C c)).natDegree
            ≤ (-Polynomial.C (3 : ZMod p)).natDegree + (Polynomial.X + Polynomial.C c).natDegree :=
              Polynomial.natDegree_mul_le
          _ ≤ 0 + 1 := by rw [Polynomial.natDegree_neg, Polynomial.natDegree_C, hlin_deg]
          _ = 1 := by omega
      have h2 : (Polynomial.C b_c : (ZMod p)[X]).natDegree ≤ 0 := by rw [Polynomial.natDegree_C]
      have h3 := Polynomial.natDegree_add_le
        (-Polynomial.C (3 : ZMod p) * (Polynomial.X + Polynomial.C c)) (Polynomial.C b_c)
      omega
    have hg_eq_add : g = (Polynomial.X + Polynomial.C c) ^ 3 +
        (-Polynomial.C 3 * (Polynomial.X + Polynomial.C c) + Polynomial.C b_c) := by
      dsimp only [g]; ring
    have hlt_deg : (-Polynomial.C 3 * (Polynomial.X + Polynomial.C c) + Polynomial.C b_c :
        (ZMod p)[X]).natDegree < ((Polynomial.X + Polynomial.C c) ^ 3 : (ZMod p)[X]).natDegree := by
      rw [hpow_deg]; exact hlow_deg
    have hg_deg : g.natDegree = 3 := by
      rw [hg_eq_add, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt_deg, hpow_deg]
    have hg_mon : g.Monic := by
      rw [hg_eq_add, Polynomial.Monic,
        Polynomial.leadingCoeff_add_of_degree_lt' (Polynomial.degree_lt_degree hlt_deg),
        hpow_mon.leadingCoeff]
    have hsep : g.Separable := by
      rw [Polynomial.Separable]
      have hderiv : Polynomial.derivative g =
          Polynomial.C (3 : ZMod p) *
            ((Polynomial.X - Polynomial.C (1 - c)) * (Polynomial.X - Polynomial.C (-1 - c))) := by
        have hstep : Polynomial.derivative g =
            Polynomial.C (3 : ZMod p) * (Polynomial.X + Polynomial.C c) ^ 2 -
              Polynomial.C (3 : ZMod p) := by
          dsimp only [g]
          rw [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_pow,
            Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
            Polynomial.derivative_add, Polynomial.derivative_X, Polynomial.derivative_C, add_zero,
            mul_one, mul_one, Polynomial.derivative_C, add_zero]
          simp [Polynomial.C_ofNat]
        rw [hstep]
        have hC1 : Polynomial.C (1 - c) = Polynomial.C (1 : ZMod p) - Polynomial.C c := by
          rw [map_sub]
        have hC2 : Polynomial.C (-1 - c) = -Polynomial.C (1 : ZMod p) - Polynomial.C c := by
          rw [map_sub, map_neg]
        rw [hC1, hC2, map_one]
        ring
      rw [hderiv]
      refine IsCoprime.mul_right ?_ (IsCoprime.mul_right ?_ ?_)
      · exact ⟨0, Polynomial.C (3 : ZMod p)⁻¹, by
          rw [zero_mul, zero_add, ← Polynomial.C_mul, inv_mul_cancel₀ h3_ne, map_one]⟩
      · refine ((Polynomial.irreducible_X_sub_C (1 - c)).coprime_iff_not_dvd.mpr fun hdvd =>
          hb_m2 ?_).symm
        have hroot : g.eval (1 - c) = 0 := Polynomial.dvd_iff_isRoot.mp hdvd
        have hev : g.eval (1 - c) = b_c - 2 := by
          dsimp only [g]
          simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
            Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
          ring
        rwa [hev] at hroot
      · refine ((Polynomial.irreducible_X_sub_C (-1 - c)).coprime_iff_not_dvd.mpr fun hdvd =>
          hb_p2 ?_).symm
        have hroot : g.eval (-1 - c) = 0 := Polynomial.dvd_iff_isRoot.mp hdvd
        have hev : g.eval (-1 - c) = b_c + 2 := by
          dsimp only [g]
          simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
            Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
          ring
        rwa [hev] at hroot
    exact ⟨hg_mon, hg_deg, hsep.squarefree⟩
  obtain ⟨hg₁_mon, hg₁_deg, hg₁_sqf⟩ := hcubic_props c₁
  obtain ⟨hg₂_mon, hg₂_deg, _⟩ := hcubic_props c₂
  refine ⟨hg₁_mon.mul hg₂_mon, by rw [hg₁_mon.natDegree_mul hg₂_mon, hg₁_deg, hg₂_deg], ?_⟩
  rintro ⟨h, hh⟩
  have hh_ne : h ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hh; exact (hg₁_mon.mul hg₂_mon).ne_zero hh
  have hg₁_dvd_g₂ : g₁ ∣ g₂ := by
    have hfac_dvd : ∀ q ∈ UniqueFactorizationMonoid.normalizedFactors g₁, q ∣ g₂ := fun q hq => by
      have hqi := UniqueFactorizationMonoid.irreducible_of_normalized_factor q hq
      have hqd1 : q ∣ g₁ := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hq
      have hnq2 : ¬ q ^ 2 ∣ g₁ := fun h2 => hqi.not_isUnit (hg₁_sqf q (by simpa [sq] using h2))
      have hfin1 := FiniteMultiplicity.of_not_isUnit hqi.not_isUnit hg₁_mon.ne_zero
      have hfin2 := FiniteMultiplicity.of_not_isUnit hqi.not_isUnit hg₂_mon.ne_zero
      have hfinh := FiniteMultiplicity.of_not_isUnit hqi.not_isUnit hh_ne
      have hm1 : multiplicity q g₁ = 1 := le_antisymm (by
        by_contra hge
        exact hnq2 (dvd_trans (pow_dvd_pow q (by omega : 2 ≤ _)) (pow_multiplicity_dvd q g₁)))
        (hfin1.le_multiplicity_of_pow_dvd (by simpa using hqd1))
      have hmeq := congrArg (emultiplicity q) hh
      rw [emultiplicity_mul hqi.prime, emultiplicity_mul hqi.prime,
        hfin1.emultiplicity_eq_multiplicity, hfin2.emultiplicity_eq_multiplicity,
        hfinh.emultiplicity_eq_multiplicity, hm1] at hmeq
      have hmeq_nat : 1 + multiplicity q g₂ = multiplicity q h + multiplicity q h := by
        exact_mod_cast hmeq
      have hm2_pos : 1 ≤ multiplicity q g₂ := by omega
      exact dvd_trans (by simpa [pow_one] using pow_dvd_pow q hm2_pos) (pow_multiplicity_dvd q g₂)
    have hnodup : (UniqueFactorizationMonoid.normalizedFactors g₁).Nodup :=
      (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hg₁_mon.ne_zero).mp hg₁_sqf
    have hprod_assoc := UniqueFactorizationMonoid.prod_normalizedFactors hg₁_mon.ne_zero
    have hprod_dvd : (UniqueFactorizationMonoid.normalizedFactors g₁).prod ∣ g₂ := by
      rw [show (UniqueFactorizationMonoid.normalizedFactors g₁).prod =
          ∏ q ∈ (UniqueFactorizationMonoid.normalizedFactors g₁).toFinset, q by
        rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup,
          Multiset.map_id']]
      refine Finset.prod_dvd_of_coprime ?_ fun q hq => hfac_dvd q (Multiset.mem_toFinset.mp hq)
      intro q₁ hq₁ q₂ hq₂ hne
      have hq₁_i := UniqueFactorizationMonoid.irreducible_of_normalized_factor q₁ (Multiset.mem_toFinset.mp hq₁)
      have hq₂_i := UniqueFactorizationMonoid.irreducible_of_normalized_factor q₂ (Multiset.mem_toFinset.mp hq₂)
      have hq₁_m := ((Polynomial.mem_normalizedFactors_iff hg₁_mon.ne_zero).mp (Multiset.mem_toFinset.mp hq₁)).2.1
      have hq₂_m := ((Polynomial.mem_normalizedFactors_iff hg₁_mon.ne_zero).mp (Multiset.mem_toFinset.mp hq₂)).2.1
      exact hq₁_i.coprime_iff_not_dvd.mpr fun hd =>
        hne (Polynomial.eq_of_monic_of_associated hq₁_m hq₂_m (hq₁_i.associated_of_dvd hq₂_i hd))
    exact hprod_assoc.dvd_iff_dvd_left.mp hprod_dvd
  obtain ⟨Q, hQ⟩ := hg₁_dvd_g₂
  have hQ_mon : Q.Monic := by
    have hlc := congrArg Polynomial.leadingCoeff hQ
    rw [hg₂_mon.leadingCoeff, Polynomial.leadingCoeff_mul, hg₁_mon.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hQ_deg : Q.natDegree = 0 := by
    have hd := congrArg Polynomial.natDegree hQ
    rw [hg₂_deg, hg₁_mon.natDegree_mul hQ_mon, hg₁_deg] at hd; omega
  have hg_eq : g₁ = g₂ := by
    rw [hQ, Polynomial.eq_one_of_monic_natDegree_zero hQ_mon hQ_deg, mul_one]
  have hcoeff2 := congrArg (fun P : (ZMod p)[X] => P.coeff 2) hg_eq
  have hcalc : ∀ c : ZMod p,
      (((Polynomial.X + Polynomial.C c) ^ 3 -
        Polynomial.C 3 * (Polynomial.X + Polynomial.C c) + Polynomial.C b_c :
        (ZMod p)[X]).coeff 2) = 3 * c := fun c => by
    have hexp : ((Polynomial.X + Polynomial.C c) ^ 3 -
        Polynomial.C 3 * (Polynomial.X + Polynomial.C c) + Polynomial.C b_c : (ZMod p)[X]) =
        Polynomial.X ^ 3 + Polynomial.C (3 * c) * Polynomial.X ^ 2 +
          Polynomial.C (3 * c ^ 2 - 3) * Polynomial.X + Polynomial.C (c ^ 3 - 3 * c + b_c) := by
      simp only [map_add, map_sub, map_mul, map_pow, Polynomial.C_ofNat]
      ring
    rw [hexp, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
      Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_C]
    simp
  rw [hcalc c₁, hcalc c₂] at hcoeff2
  exact hc (mul_left_cancel₀ h3_ne hcoeff2)

private theorem p521_b_sub_two_ne_zero : ((p521_b : ZMod p521_p) - 2) ≠ 0 := by
  intro h0
  have heq : (p521_b : ZMod p521_p) = ((2 : ℕ) : ZMod p521_p) := by
    simpa only [Nat.cast_ofNat] using sub_eq_zero.mp h0
  have hval := congrArg ZMod.val heq
  have hb_lt : p521_b < p521_p := by decide
  have h2_lt : 2 < p521_p := by decide
  rw [ZMod.val_natCast_of_lt hb_lt, ZMod.val_natCast_of_lt h2_lt] at hval
  exact (by decide : p521_b ≠ 2) hval

private theorem p521_b_add_two_ne_zero : ((p521_b : ZMod p521_p) + 2) ≠ 0 := by
  intro h0
  have hsum : ((p521_b + 2 : ℕ) : ZMod p521_p) = 0 := by push_cast; exact h0
  have hlt : p521_b + 2 < p521_p := by decide
  have hval := congrArg ZMod.val hsum
  rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hval
  exact (by decide : p521_b + 2 ≠ 0) hval

private theorem zmod_natCast_ne_of_lt_p521 {a b : ℕ} (ha : a < p521_p) (hb : b < p521_p)
    (hne : a ≠ b) : (a : ZMod p521_p) ≠ (b : ZMod p521_p) := by
  intro heq
  have hval := congrArg ZMod.val heq
  rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hval
  exact hne hval

private theorem real_log_p521_p_lt : Real.log (p521_p : ℝ) < 362 := by
  have hp_pos : (0 : ℝ) < (p521_p : ℝ) := Nat.cast_pos.mpr (by decide)
  have hlt_nat : p521_p < 2 ^ 521 := by decide
  have hltR : (p521_p : ℝ) < (2 : ℝ) ^ 521 := by
    have h := (Nat.cast_lt (α := ℝ)).mpr hlt_nat
    rwa [Nat.cast_pow, Nat.cast_ofNat] at h
  calc Real.log (p521_p : ℝ)
      < Real.log ((2 : ℝ) ^ 521) := Real.log_lt_log hp_pos hltR
    _ = (521 : ℝ) * Real.log 2 := Real.log_pow 2 521
    _ ≤ (521 : ℝ) * 0.6931471808 := by
        have hlog2 := Real.log_two_lt_d9
        linarith
    _ < 362 := by norm_num

private theorem real_sqrt_p521_p_lt : Real.sqrt (p521_p : ℝ) ≤ (3 / 2 : ℝ) * (2 : ℝ) ^ 260 := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hlt_nat : p521_p ≤ 2 ^ 521 := by decide
  have hcast : (p521_p : ℝ) ≤ (2 : ℝ) ^ 521 := by
    have h := (Nat.cast_le (α := ℝ)).mpr hlt_nat
    rwa [Nat.cast_pow, Nat.cast_ofNat] at h
  have hpow : (2 : ℝ) ^ 521 = 2 * ((2 : ℝ) ^ 260) ^ 2 := by
    rw [← pow_mul, ← pow_succ']
  have hpos : (0 : ℝ) ≤ ((2 : ℝ) ^ 260) ^ 2 := by positivity
  rw [hpow] at hcast
  rw [mul_pow]
  have h2le : (2 : ℝ) ≤ (3 / 2 : ℝ) ^ 2 := by norm_num
  exact hcast.trans (mul_le_mul_of_nonneg_right h2le hpos)

/-- **Unconditional Hyperelliptic Legendre Pair-Correlation Bound on Literal `NIST P-521`:**
For ANY split `(a, b)` with `a + b ≤ 520` and ANY distinct `v₁ ≠ v₂ : Fin (2^b)`, the incomplete
degree-6 hyperelliptic Legendre sum satisfies `≤ (2 : ℝ) ^ 272`, proved directly from the 0-axiom
Stepanov–Weil + Bombieri–Perel'muter + Pólya–Vinogradov engine (`WeilCharSumEngine`)! -/
theorem p521_hyperelliptic_pair_sum_le_2pow272 (a b : ℕ) (hab : a + b ≤ 520)
    (v₁ v₂ : Fin (2 ^ b)) (hne : v₁ ≠ v₂) :
    |∑ u : Fin (2 ^ a),
      p521SplitSignMatrix a b v₁ u * p521SplitSignMatrix a b v₂ u| ≤ (2 : ℝ) ^ 272 := by
  have hp5 : 5 ≤ p521_p := by decide
  have hp3 : 3 ≤ p521_p := by omega
  have hpow_lt_p : 2 ^ (a + b) < p521_p :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hab) (by decide : 2 ^ 520 < p521_p)
  have hHa : 2 ^ a ≤ p521_p :=
    (Nat.pow_le_pow_right (by decide) (by omega : a ≤ a + b)).trans hpow_lt_p.le
  have hlt_p : ∀ (u : Fin (2 ^ a)) (v : Fin (2 ^ b)), u.val + 2 ^ a * v.val < p521_p := fun u v => by
    have h1 : u.val + 2 ^ a * v.val < 2 ^ (a + b) := by
      rw [pow_add]; have hu := u.isLt; have hv := v.isLt; have hp := Nat.two_pow_pos a; nlinarith
    exact h1.trans hpow_lt_p
  have hlt_521 : ∀ (u : Fin (2 ^ a)) (v : Fin (2 ^ b)), u.val + 2 ^ a * v.val < 2 ^ 521 := fun u v =>
    (hlt_p u v).trans (by decide : p521_p < 2 ^ 521)
  have hs_lt : ∀ v : Fin (2 ^ b), 2 ^ a * v.val < p521_p := fun v => by
    have h1 : 2 ^ a * v.val < 2 ^ a * 2 ^ b := Nat.mul_lt_mul_of_pos_left v.isLt (Nat.two_pow_pos a)
    rw [← pow_add] at h1
    exact h1.trans hpow_lt_p
  let c₁ : ZMod p521_p := ((2 ^ a * v₁.val : ℕ) : ZMod p521_p)
  let c₂ : ZMod p521_p := ((2 ^ a * v₂.val : ℕ) : ZMod p521_p)
  have hc_ne : c₁ ≠ c₂ := zmod_natCast_ne_of_lt_p521 (hs_lt v₁) (hs_lt v₂) fun heq =>
    hne (Fin.ext (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos a) heq))
  let g₁ : (ZMod p521_p)[X] := (Polynomial.X + Polynomial.C c₁) ^ 3 -
    Polynomial.C 3 * (Polynomial.X + Polynomial.C c₁) + Polynomial.C (p521_b : ZMod p521_p)
  let g₂ : (ZMod p521_p)[X] := (Polynomial.X + Polynomial.C c₂) ^ 3 -
    Polynomial.C 3 * (Polynomial.X + Polynomial.C c₂) + Polynomial.C (p521_b : ZMod p521_p)
  obtain ⟨hf_mon, hf_deg, hf_nsq⟩ :=
    nist_a_neg3_shifted_cubic_prod_not_isSquare hp5 p521_b_sub_two_ne_zero p521_b_add_two_ne_zero hc_ne
  have hweil := WeilCharSumEngine.abs_sum_fin_quadraticChar_eval_le hp3 hf_mon hf_nsq hHa
  rw [hf_deg] at hweil
  have hsum_eq :
      (∑ u : Fin (2 ^ a), p521SplitSignMatrix a b v₁ u * p521SplitSignMatrix a b v₂ u) =
      ∑ u : Fin (2 ^ a), (quadraticChar (ZMod p521_p) ((g₁ * g₂).eval (u.val : ZMod p521_p)) : ℝ) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    have hdec : ∀ v : Fin (2 ^ b),
        p521SplitSignMatrix a b v u =
          -(legendreSym p521_p
            (((u.val + 2 ^ a * v.val : ℕ) : ℤ) ^ 3 - 3 * ((u.val + 2 ^ a * v.val : ℕ) : ℤ) +
              (p521_b : ℤ)) : ℝ) := fun v => by
      unfold p521SplitSignMatrix boolSignMatrix isValidP521XBool p521SplitBits
      simp only [Matrix.of_apply]
      rw [decodeNat_encodeNat 521 _ (hlt_521 u v)]
      exact p521_boolSign_isValidP521X_eq_neg_legendreSym (hlt_p u v)
    rw [hdec v₁, hdec v₂, neg_mul_neg, ← Int.cast_mul, ← legendreSym.mul]
    change (quadraticChar (ZMod p521_p) _ : ℝ) = _
    congr 2
    simp only [g₁, g₂, c₁, c₂, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    push_cast
    rfl
  rw [hsum_eq]
  have hrew : ((6 - 1 : ℕ) : ℝ) * Real.sqrt (p521_p : ℝ) +
      ((6 : ℕ) : ℝ) * Real.sqrt (p521_p : ℝ) * Real.log (p521_p : ℝ) =
      (5 + 6 * Real.log (p521_p : ℝ)) * Real.sqrt (p521_p : ℝ) := by
    norm_num; ring
  rw [hrew] at hweil
  have hlog := real_log_p521_p_lt
  have hsqrt := real_sqrt_p521_p_lt
  have hsqrt_nn : 0 ≤ Real.sqrt (p521_p : ℝ) := Real.sqrt_nonneg _
  have hstep : (5 + 6 * Real.log (p521_p : ℝ)) * Real.sqrt (p521_p : ℝ) ≤
      (5 + 6 * 362) * ((3 / 2 : ℝ) * (2 : ℝ) ^ 260) :=
    mul_le_mul (by linarith) hsqrt hsqrt_nn (by norm_num)
  have h272 : (5 + 6 * 362 : ℝ) * ((3 / 2 : ℝ) * (2 : ℝ) ^ 260) ≤ (2 : ℝ) ^ 272 := by
    have hsplit : (2 : ℝ) ^ 272 = 4096 * (2 : ℝ) ^ 260 := by
      have h4096 : (4096 : ℝ) = (2 : ℝ) ^ 12 := by norm_num
      rw [h4096, ← pow_add]
    rw [hsplit]
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ 260 := by positivity
    have hnum : (5 + 6 * 362 : ℝ) * (3 / 2 : ℝ) ≤ 4096 := by norm_num
    nlinarith
  exact hweil.trans (hstep.trans h272)

/-! ## Section 2: Unconditional Single-Key Exponential `signRank`, `UPP`, `THR_W ∘ RealLTF`, & `MAJ_s ∘ RealLTF` on Literal `NIST P-521` -/

private theorem p521_split_nonconstant :
    (∃ (v : Fin (2 ^ 124)) (u : Fin (2 ^ 396)),
      isValidP521XBool (p521SplitBits 396 124 521 v u) = true) ∧
    (∃ (v : Fin (2 ^ 124)) (u : Fin (2 ^ 396)),
      isValidP521XBool (p521SplitBits 396 124 521 v u) = false) := by
  have hp3 : 3 ≤ p521_p := by decide
  have hH : 2 ^ 396 ≤ p521_p := by decide
  let f : (ZMod p521_p)[X] := Polynomial.X ^ 3 - Polynomial.C 3 * Polynomial.X +
    Polynomial.C (p521_b : ZMod p521_p)
  have hlow_deg : (-Polynomial.C (3 : ZMod p521_p) * Polynomial.X +
      Polynomial.C (p521_b : ZMod p521_p)).natDegree < 3 := by
    have h1 : (-Polynomial.C (3 : ZMod p521_p) * Polynomial.X).natDegree ≤ 1 := by
      calc (-Polynomial.C (3 : ZMod p521_p) * Polynomial.X).natDegree
          ≤ (-Polynomial.C (3 : ZMod p521_p)).natDegree + Polynomial.X.natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ 0 + 1 := by rw [Polynomial.natDegree_neg, Polynomial.natDegree_C, Polynomial.natDegree_X]
        _ = 1 := by omega
    have h2 : (Polynomial.C (p521_b : ZMod p521_p)).natDegree ≤ 0 := by rw [Polynomial.natDegree_C]
    have h3 := Polynomial.natDegree_add_le (-Polynomial.C (3 : ZMod p521_p) * Polynomial.X)
      (Polynomial.C (p521_b : ZMod p521_p))
    omega
  have hf_add : f = Polynomial.X ^ 3 +
      (-Polynomial.C (3 : ZMod p521_p) * Polynomial.X + Polynomial.C (p521_b : ZMod p521_p)) := by
    dsimp only [f]; ring
  have hf_deg : f.natDegree = 3 := by
    rw [hf_add, Polynomial.natDegree_add_eq_left_of_natDegree_lt
      (by rw [Polynomial.natDegree_X_pow]; exact hlow_deg), Polynomial.natDegree_X_pow]
  have hf_mon : f.Monic := by
    rw [hf_add, Polynomial.Monic, Polynomial.leadingCoeff_add_of_degree_lt'
      (Polynomial.degree_lt_degree (by rw [Polynomial.natDegree_X_pow]; exact hlow_deg)),
      (Polynomial.monic_X_pow 3).leadingCoeff]
  have hf_nsq : ¬ IsSquare f := by
    rintro ⟨h, hh⟩
    have hh_ne : h ≠ 0 := fun h0 => by rw [h0, mul_zero] at hh; exact hf_mon.ne_zero hh
    have hd := congrArg Polynomial.natDegree hh
    rw [hf_deg, Polynomial.natDegree_mul hh_ne hh_ne] at hd
    omega
  have hsum_le : |∑ u : Fin (2 ^ 396),
      (quadraticChar (ZMod p521_p)
        ((u.val : ZMod p521_p) ^ 3 - 3 * (u.val : ZMod p521_p) + (p521_b : ZMod p521_p)) : ℝ)| ≤
      (2 : ℝ) ^ 272 := by
    have hbnd := WeilCharSumEngine.abs_sum_fin_quadraticChar_eval_le hp3 hf_mon hf_nsq hH
    rw [hf_deg] at hbnd
    have heq : (∑ u : Fin (2 ^ 396), (quadraticChar (ZMod p521_p) (f.eval (u.val : ZMod p521_p)) : ℝ)) =
        ∑ u : Fin (2 ^ 396),
          (quadraticChar (ZMod p521_p)
            ((u.val : ZMod p521_p) ^ 3 - 3 * (u.val : ZMod p521_p) + (p521_b : ZMod p521_p)) : ℝ) := by
      refine Finset.sum_congr rfl fun u _ => ?_; simp [f]
    change |∑ u : Fin (2 ^ 396), (quadraticChar (ZMod p521_p) (f.eval (u.val : ZMod p521_p)) : ℝ)| ≤ _ at hbnd
    rw [heq] at hbnd
    have hrew : ((3 - 1 : ℕ) : ℝ) * Real.sqrt (p521_p : ℝ) +
        ((3 : ℕ) : ℝ) * Real.sqrt (p521_p : ℝ) * Real.log (p521_p : ℝ) =
        (2 + 3 * Real.log (p521_p : ℝ)) * Real.sqrt (p521_p : ℝ) := by norm_num; ring
    rw [hrew] at hbnd
    have hlog := real_log_p521_p_lt
    have hsqrt := real_sqrt_p521_p_lt
    have hsqrt_nn : 0 ≤ Real.sqrt (p521_p : ℝ) := Real.sqrt_nonneg _
    have hstep : (2 + 3 * Real.log (p521_p : ℝ)) * Real.sqrt (p521_p : ℝ) ≤
        (2 + 3 * 362) * ((3 / 2 : ℝ) * (2 : ℝ) ^ 260) :=
      mul_le_mul (by linarith) hsqrt hsqrt_nn (by norm_num)
    have h272 : (2 + 3 * 362 : ℝ) * ((3 / 2 : ℝ) * (2 : ℝ) ^ 260) ≤ (2 : ℝ) ^ 272 := by
      have hsplit : (2 : ℝ) ^ 272 = 4096 * (2 : ℝ) ^ 260 := by
        have h4096 : (4096 : ℝ) = (2 : ℝ) ^ 12 := by norm_num
        rw [h4096, ← pow_add]
      rw [hsplit]
      have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ 260 := by positivity
      have hnum : (2 + 3 * 362 : ℝ) * (3 / 2 : ℝ) ≤ 4096 := by norm_num
      nlinarith
    exact hbnd.trans (hstep.trans h272)
  have hdecode0 : ∀ u : Fin (2 ^ 396),
      isValidP521XBool (p521SplitBits 396 124 521 ⟨0, Nat.two_pow_pos 124⟩ u) =
        isValidP521XNat u.val := fun u => by
    unfold isValidP521XBool p521SplitBits
    simp only [mul_zero, add_zero]
    rw [decodeNat_encodeNat 521 u.val (u.isLt.trans (by decide : 2 ^ 396 < 2 ^ 521))]
  have hlt272 : (2 : ℝ) ^ 272 < (2 : ℝ) ^ 396 := by
    have hsplit : (2 : ℝ) ^ 396 = (2 : ℝ) ^ 124 * (2 : ℝ) ^ 272 := by rw [← pow_add]
    rw [hsplit]
    have h1 : (1 : ℝ) < (2 : ℝ) ^ 124 := one_lt_pow₀ (by norm_num) (by decide)
    have hpos : (0 : ℝ) < (2 : ℝ) ^ 272 := by positivity
    nlinarith
  constructor
  · by_contra hno
    push Not at hno
    have hall : ∀ u : Fin (2 ^ 396),
        (quadraticChar (ZMod p521_p)
          ((u.val : ZMod p521_p) ^ 3 - 3 * (u.val : ZMod p521_p) + (p521_b : ZMod p521_p)) : ℝ) =
        -1 := fun u => by
      have hf : isValidP521XNat u.val = false := by
        have h1 := hno ⟨0, Nat.two_pow_pos 124⟩ u
        rw [hdecode0 u] at h1
        exact Bool.eq_false_iff.mpr h1
      have hnot : ¬ IsSquare ((u.val : ZMod p521_p) ^ 3 - 3 * (u.val : ZMod p521_p) +
          (p521_b : ZMod p521_p)) := by
        rintro ⟨y, hy⟩
        have ht := (isValidP521XNat_eq_true_iff u.val).mpr
          ⟨u.isLt.trans_le hH, y, by rw [sq, ← hy]⟩
        rw [hf] at ht; exact Bool.noConfusion ht
      have hq : quadraticChar (ZMod p521_p)
          ((u.val : ZMod p521_p) ^ 3 - 3 * (u.val : ZMod p521_p) + (p521_b : ZMod p521_p)) = -1 :=
        quadraticChar_neg_one_iff_not_isSquare.mpr hnot
      simp [hq]
    have hval : ∑ u : Fin (2 ^ 396),
        (quadraticChar (ZMod p521_p)
          ((u.val : ZMod p521_p) ^ 3 - 3 * (u.val : ZMod p521_p) + (p521_b : ZMod p521_p)) : ℝ) =
        -((2 : ℝ) ^ 396) := by
      rw [Finset.sum_congr rfl fun u _ => hall u, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat]
      ring
    rw [hval, abs_neg, abs_of_nonneg (by positivity)] at hsum_le
    linarith
  · by_contra hno
    push Not at hno
    have hall : ∀ u : Fin (2 ^ 396),
        (quadraticChar (ZMod p521_p)
          ((u.val : ZMod p521_p) ^ 3 - 3 * (u.val : ZMod p521_p) + (p521_b : ZMod p521_p)) : ℝ) =
        1 := fun u => by
      have ht : isValidP521XNat u.val = true := by
        have h1 := hno ⟨0, Nat.two_pow_pos 124⟩ u
        rw [hdecode0 u] at h1
        cases hx : isValidP521XNat u.val <;> simp_all
      obtain ⟨_, y, hy⟩ := (isValidP521XNat_eq_true_iff u.val).mp ht
      have hsq : IsSquare ((u.val : ZMod p521_p) ^ 3 - 3 * (u.val : ZMod p521_p) +
          (p521_b : ZMod p521_p)) := ⟨y, by rw [← sq, hy]⟩
      have hne := p521_cubic_ne_zero (u.val : ZMod p521_p)
      have hq : quadraticChar (ZMod p521_p)
          ((u.val : ZMod p521_p) ^ 3 - 3 * (u.val : ZMod p521_p) + (p521_b : ZMod p521_p)) = 1 := by
        rw [quadraticChar_apply, quadraticCharFun, ite_eq_right hne, ite_eq_left hsq]
      simp [hq]
    have hval : ∑ u : Fin (2 ^ 396),
        (quadraticChar (ZMod p521_p)
          ((u.val : ZMod p521_p) ^ 3 - 3 * (u.val : ZMod p521_p) + (p521_b : ZMod p521_p)) : ℝ) =
        (2 : ℝ) ^ 396 := by
      rw [Finset.sum_congr rfl fun u _ => hall u, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        mul_one, Nat.cast_pow, Nat.cast_ofNat]
    rw [hval, abs_of_nonneg (by positivity)] at hsum_le
    linarith

/-- **HEADLINE — Unconditional Single-Key Exponential `signRank`, `UPP`, `THR_W ∘ RealLTF`, &
`MAJ_s ∘ RealLTF` Floors on Literal `NIST P-521` (ZERO Weight Restriction on Bottom `RealLTF`!):**
On the unbalanced `(2^124, 2^396)` single-key bit-split of `isValidP521XBool`:
1. **`2 ^ 61 < signRank (p521SplitSignMatrix 396 124)`** (`> 2.3 × 10¹⁸`, **6 billion×** `secp256k1`!),
2. **`62 ≤ P.depth`** for EVERY `UPP` communication protocol (**+33 bits** above `secp256k1`!),
3. **`2 ^ 54 < ∑ j, (wTop j).natAbs`** (`> 1.8 × 10¹⁶`) for EVERY unbounded-weight
   `THR_W ∘ RealLTF` computing `isValidP521XBool` on `x < p521_p`,
4. **`2 ^ 54 < s`** (`> 1.8 × 10¹⁶` arbitrary-real-weight voters!) for EVERY `MAJ_s ∘ RealLTF`
   (unit top weights, arbitrary threshold `θTop`, arbitrary real bottom `RealLTF 521` gates!)
   computing `isValidP521XBool` on `x < p521_p`! -/
theorem p521_unconditional_singleKey_exp_floors_396_124 :
    2 ^ 61 < signRank (p521SplitSignMatrix 396 124) ∧
    (∀ P : UPPProtocol (Fin (2 ^ 124)) (Fin (2 ^ 396)),
      P.Computes (fun v u => isValidP521XBool (p521SplitBits 396 124 521 v u)) → 62 ≤ P.depth) ∧
    (∀ (s : ℕ) (g : Fin s → FixedGenWeilTransferFloor.RealLTF 521) (wTop : Fin s → ℤ) (θTop : ℤ),
      (∀ x < p521_p, evalLTF wTop θTop (fun j => (g j).eval (encodeNat 521 x)) =
        isValidP521XBool (encodeNat 521 x)) →
      2 ^ 54 < ∑ j : Fin s, (wTop j).natAbs) ∧
    (∀ (s : ℕ) (g : Fin s → FixedGenWeilTransferFloor.RealLTF 521) (θTop : ℤ),
      (∀ x < p521_p, evalLTF (fun _ => 1) θTop (fun j => (g j).eval (encodeNat 521 x)) =
        isValidP521XBool (encodeNat 521 x)) →
      2 ^ 54 < s) := by
  have hlt_p : ∀ (v : Fin (2 ^ 124)) (u : Fin (2 ^ 396)), u.val + 2 ^ 396 * v.val < p521_p :=
    fun v u => by
      have h1 : u.val + 2 ^ 396 * v.val < 2 ^ (396 + 124) := by
        rw [pow_add]; have hu := u.isLt; have hv := v.isLt; have hp := Nat.two_pow_pos 396; nlinarith
      exact h1.trans (by decide : 2 ^ 520 < p521_p)
  let B : ℝ := Real.sqrt ((2 : ℝ) ^ 396 + (2 : ℝ) ^ 396)
  have hB_nn : 0 ≤ B := Real.sqrt_nonneg _
  have hdiag : ∀ v : Fin (2 ^ 124),
      ∑ u : Fin (2 ^ 396),
        p521SplitSignMatrix 396 124 v u * p521SplitSignMatrix 396 124 v u ≤ (2 : ℝ) ^ 396 :=
    fun v => by
      have hsq : ∀ u : Fin (2 ^ 396),
          p521SplitSignMatrix 396 124 v u * p521SplitSignMatrix 396 124 v u = 1 := fun u => by
        have h := (isSignMatrix_boolSignMatrix
          (fun v' u' => isValidP521XBool (p521SplitBits 396 124 521 v' u'))).sq_eq_one v u
        simpa [p521SplitSignMatrix, sq] using h
      simp_rw [hsq]
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  have hoff : ∀ v₁ : Fin (2 ^ 124),
      ∑ v₂ ∈ Finset.univ.erase v₁,
        |∑ u : Fin (2 ^ 396),
          p521SplitSignMatrix 396 124 v₁ u * p521SplitSignMatrix 396 124 v₂ u| ≤
        (2 : ℝ) ^ 396 := fun v₁ => by
    calc ∑ v₂ ∈ Finset.univ.erase v₁,
          |∑ u : Fin (2 ^ 396),
            p521SplitSignMatrix 396 124 v₁ u * p521SplitSignMatrix 396 124 v₂ u|
        ≤ ∑ _v₂ ∈ Finset.univ.erase v₁, (2 : ℝ) ^ 272 :=
          Finset.sum_le_sum fun v₂ hv₂ =>
            p521_hyperelliptic_pair_sum_le_2pow272 396 124 (by decide) v₁ v₂
              (Finset.ne_of_mem_erase hv₂).symm
      _ = ((Finset.univ.erase v₁).card : ℝ) * (2 : ℝ) ^ 272 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ 124 * (2 : ℝ) ^ 272 := by
          have hcard : (Finset.univ.erase v₁).card ≤ 2 ^ 124 := by
            have h1 := Finset.card_erase_le (s := (Finset.univ : Finset (Fin (2 ^ 124)))) (a := v₁)
            rwa [Finset.card_univ, Fintype.card_fin] at h1
          have hcast : ((Finset.univ.erase v₁).card : ℝ) ≤ (2 : ℝ) ^ 124 := by
            have h := (Nat.cast_le (α := ℝ)).mpr hcard
            rwa [Nat.cast_pow, Nat.cast_ofNat] at h
          exact mul_le_mul_of_nonneg_right hcast (by positivity)
      _ = (2 : ℝ) ^ 396 := by rw [← pow_add]
  have hOp : HasOpNormLe (p521SplitSignMatrix 396 124) B :=
    hasOpNormLe_of_row_gram_gershgorin _ ((2 : ℝ) ^ 396) ((2 : ℝ) ^ 396) (by positivity) hdiag hoff
  have hB_sq : B ^ 2 = 2 * (2 : ℝ) ^ 396 := by
    dsimp only [B]
    rw [Real.sq_sqrt (by positivity)]; ring
  have hcard_prod : (Fintype.card (Fin (2 ^ 124)) : ℝ) * (Fintype.card (Fin (2 ^ 396)) : ℝ) =
      (2 : ℝ) ^ 520 := by
    rw [Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_add]
  have hsqrt520 : Real.sqrt ((2 : ℝ) ^ 520) = (2 : ℝ) ^ 260 := by
    rw [show (2 : ℝ) ^ 520 = ((2 : ℝ) ^ 260) ^ 2 by rw [← pow_mul]]
    exact Real.sqrt_sq (by positivity)
  have hSR_gt : 2 ^ 61 < signRank (p521SplitSignMatrix 396 124) := by
    obtain ⟨uR, vR, hR⟩ := signRank_exists_realization (isSignMatrix_boolSignMatrix
      (fun v u => isValidP521XBool (p521SplitBits 396 124 521 v u)))
    have hforster := forster_signRank_lower_bound (isSignMatrix_boolSignMatrix _) hOp hR
    rw [hcard_prod, hsqrt520] at hforster
    by_contra hle
    have hsr : (signRank (p521SplitSignMatrix 396 124) : ℝ) ≤ (2 : ℝ) ^ 61 := by
      have h := (Nat.cast_le (α := ℝ)).mpr (not_lt.mp hle)
      rwa [Nat.cast_pow, Nat.cast_ofNat] at h
    have h1 : (2 : ℝ) ^ 260 ≤ (2 : ℝ) ^ 61 * B :=
      hforster.trans (mul_le_mul_of_nonneg_right hsr hB_nn)
    have hsq := pow_le_pow_left₀ (by positivity) h1 2
    rw [mul_pow, hB_sq] at hsq
    have hLHS : ((2 : ℝ) ^ 260) ^ 2 = (2 : ℝ) ^ 520 := by rw [← pow_mul]
    have hRHS : ((2 : ℝ) ^ 61) ^ 2 * (2 * (2 : ℝ) ^ 396) = (2 : ℝ) ^ 519 := by
      rw [← pow_mul]
      calc (2 : ℝ) ^ 122 * (2 * (2 : ℝ) ^ 396)
          = (2 : ℝ) ^ 122 * (2 : ℝ) ^ 1 * (2 : ℝ) ^ 396 := by ring
        _ = (2 : ℝ) ^ 519 := by rw [← pow_add, ← pow_add]
    rw [hLHS, hRHS] at hsq
    have hlt : (2 : ℝ) ^ 519 < (2 : ℝ) ^ 520 := by
      rw [pow_succ]; linarith [show (0 : ℝ) < (2 : ℝ) ^ 519 by positivity]
    linarith
  have hUPP : ∀ P : UPPProtocol (Fin (2 ^ 124)) (Fin (2 ^ 396)),
      P.Computes (fun v u => isValidP521XBool (p521SplitBits 396 124 521 v u)) → 62 ≤ P.depth := by
    intro P hP
    have hle := (upp_signRank_le P _ hP).1.trans (upp_signRank_le P _ hP).2
    have hgt : 2 ^ 61 < 2 ^ P.depth := lt_of_lt_of_le hSR_gt hle
    have hlt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hgt
    omega
  have hW_gt : ∀ W : ℕ,
      (2 : ℝ) ^ 260 ≤ (W : ℝ) * ((124 : ℝ) + 2) * B → 2 ^ 54 < W := by
    intro W hW
    by_contra hle
    have hWR : (W : ℝ) ≤ (2 : ℝ) ^ 54 := by
      have h := (Nat.cast_le (α := ℝ)).mpr (not_lt.mp hle)
      rwa [Nat.cast_pow, Nat.cast_ofNat] at h
    have h1 : (2 : ℝ) ^ 260 ≤ ((2 : ℝ) ^ 54 * 126) * B := by
      have h126 : ((124 : ℝ) + 2) = 126 := by norm_num
      rw [h126] at hW
      exact hW.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hWR (by norm_num)) hB_nn)
    have hsq := pow_le_pow_left₀ (by positivity) h1 2
    rw [mul_pow, mul_pow, hB_sq] at hsq
    have hLHS : ((2 : ℝ) ^ 260) ^ 2 = 65536 * (2 : ℝ) ^ 504 := by
      rw [← pow_mul]
      have h16 : (65536 : ℝ) = (2 : ℝ) ^ 16 := by norm_num
      rw [h16, ← pow_add]
    have hRHS : ((2 : ℝ) ^ 54) ^ 2 * (126 : ℝ) ^ 2 * (2 * (2 : ℝ) ^ 396) =
        (126 ^ 2 * 2 : ℝ) * (2 : ℝ) ^ 504 := by
      rw [← pow_mul]
      have hpow : (2 : ℝ) ^ 108 * (2 : ℝ) ^ 396 = (2 : ℝ) ^ 504 := by rw [← pow_add]
      calc (2 : ℝ) ^ 108 * (126 : ℝ) ^ 2 * (2 * (2 : ℝ) ^ 396)
          = (126 ^ 2 * 2 : ℝ) * ((2 : ℝ) ^ 108 * (2 : ℝ) ^ 396) := by ring
        _ = (126 ^ 2 * 2 : ℝ) * (2 : ℝ) ^ 504 := by rw [hpow]
    rw [hLHS, hRHS] at hsq
    have hpos : (0 : ℝ) < (2 : ℝ) ^ 504 := by positivity
    have hnum : (126 ^ 2 * 2 : ℝ) < 65536 := by norm_num
    nlinarith
  have hThr : ∀ (s : ℕ) (g : Fin s → FixedGenWeilTransferFloor.RealLTF 521) (wTop : Fin s → ℤ) (θTop : ℤ),
      (∀ x < p521_p, evalLTF wTop θTop (fun j => (g j).eval (encodeNat 521 x)) =
        isValidP521XBool (encodeNat 521 x)) →
      2 ^ 54 < ∑ j : Fin s, (wTop j).natAbs := by
    intro s g wTop θTop hC
    let T := intTopThrToSepSplit 396 124 g wTop θTop
    have hTev : ∀ v u, T.eval v u = isValidP521XBool (p521SplitBits 396 124 521 v u) := fun v u => by
      rw [intTopThrToSepSplit_eval]
      unfold p521SplitBits
      exact hC (u.val + 2 ^ 396 * v.val) (hlt_p v u)
    have hcard_le : Fintype.card (Fin (2 ^ 124)) ≤ 2 ^ 124 := by simp
    have hfor := thrOfLTF_weightSum_lower_opNorm T
      (fun v u => isValidP521XBool (p521SplitBits 396 124 521 v u))
      B hOp hcard_le hTev p521_split_nonconstant.1 p521_split_nonconstant.2
    rw [hcard_prod, hsqrt520, intTopThrToSepSplit_weightSum] at hfor
    exact hW_gt _ hfor
  have hMaj : ∀ (s : ℕ) (g : Fin s → FixedGenWeilTransferFloor.RealLTF 521) (θTop : ℤ),
      (∀ x < p521_p, evalLTF (fun _ => 1) θTop (fun j => (g j).eval (encodeNat 521 x)) =
        isValidP521XBool (encodeNat 521 x)) →
      2 ^ 54 < s := by
    intro s g θTop hC
    have h := hThr s g (fun _ => 1) θTop hC
    simpa using h
  exact ⟨hSR_gt, hUPP, hThr, hMaj⟩

/-! ## Section 3: Unconditional Completely Unrestricted `THR_s ∘ THR` (Both Layers Arbitrary Real!) on Literal `NIST P-521` -/

/-- Completely unrestricted depth-2 `THR_s ∘ THR` circuit on `Cube n`: arbitrary real weights on
BOTH the `s` bottom `RealLTF n` gates AND the top `RealLTF s` gate! -/
structure SingleKeyDepth2Thr (n s : ℕ) where
  bottom : Fin s → FixedGenWeilTransferFloor.RealLTF n
  top : FixedGenWeilTransferFloor.RealLTF s

noncomputable def SingleKeyDepth2Thr.eval {n s : ℕ} (C : SingleKeyDepth2Thr n s) (x : Cube n) : Bool :=
  C.top.eval (fun j => (C.bottom j).eval x)

/-- Machine-checked sharp Muroga ceiling at `s = 31`: `murogaWeightBound 31 ≤ 2 ^ 54`
(exact value `17,451,448,556,060,672 ≤ 18,014,398,509,481,984`). -/
theorem murogaWeightBound_31_le_2pow54 : FixedGenWeilTransferFloor.murogaWeightBound 31 ≤ 2 ^ 54 :=
  FixedGenWeilTransferFloor.murogaWeightBound_le_of_pow_lt (K := 581109629338128) (by decide) (by decide)

/-- Machine-checked sharp Muroga ceiling at `s = 102`: `murogaWeightBound 102 ≤ 2 ^ 250`. -/
theorem murogaWeightBound_102_le_2pow250 : FixedGenWeilTransferFloor.murogaWeightBound 102 ≤ 2 ^ 250 :=
  FixedGenWeilTransferFloor.murogaWeightBound_le_of_pow_lt
    (K := 17737758767971230916600947458438711374581799121574841305063968138467084810)
    (by decide) (by decide)

/-- **HEADLINE — Unconditional Single-Key Completely Unrestricted `THR_s ∘ THR` Floor on Literal
`NIST P-521` (`32 ≤ s`, ZERO Weight Restrictions on EITHER Layer!):**
Wires `p521_unconditional_singleKey_exp_floors_396_124` (`2^54 < ∑ |wTop_j|`) straight into
Hadamard–Muroga integer-weight rounding (`realLTF_exists_intLTF_muroga` + `murogaWeightBound 31 ≤ 2^54`),
proving **`32 ≤ s`** for EVERY completely unrestricted `SingleKeyDepth2Thr 521 s` computing
`isValidP521XBool` on `x < p521_p` (vs `17` on `secp256k1` and `25` on `secp384k1`!)! -/
theorem p521_isValidP521X_unconditional_unrestricted_thrOfThr_ge_32 :
    ∀ (s : ℕ) (C : SingleKeyDepth2Thr 521 s),
      (∀ x < p521_p, C.eval (encodeNat 521 x) = isValidP521XBool (encodeNat 521 x)) →
      32 ≤ s := by
  intro s C hC
  obtain ⟨wTop, θTop, hev, _, hsum⟩ := FixedGenWeilTransferFloor.realLTF_exists_intLTF_muroga C.top
  have hgt : 2 ^ 54 < FixedGenWeilTransferFloor.murogaWeightBound s :=
    lt_of_lt_of_le
      (p521_unconditional_singleKey_exp_floors_396_124.2.2.1 s C.bottom wTop θTop
        fun x hx => (hev (fun j => (C.bottom j).eval (encodeNat 521 x))).trans (hC x hx))
      hsum
  exact FixedGenWeilTransferFloor.succ_le_of_murogaWeightBound_gt hgt murogaWeightBound_31_le_2pow54

/-- **HEADLINE — Unconditional Split-Key Completely Unrestricted `THR_s ∘ THR` Floor on Literal
`NIST P-521` (`103 ≤ s`, ZERO Weight Restrictions on EITHER Layer!):**
Wires `p521_split_innerProd_thr_ltf_gt_2pow250` directly into `realThrOfLTF_gates_lower_of_weightSum_lower`
and `murogaWeightBound 102 ≤ 2^250`: EVERY completely unrestricted `RealThrOfLTF s ShortKeys521
ShortKeys521` computing `p521SplitInnerProd` requires **`103 ≤ s`** gates (vs `58` on `secp256k1`
and `81` on `secp384k1`!)! -/
theorem p521_split_innerProd_unrestricted_thrOfThr_ge_103 :
    ∀ (s : ℕ) (C : FixedGenWeilTransferFloor.RealThrOfLTF s ShortKeys521 ShortKeys521),
      (∀ P Q, C.eval P Q = p521SplitInnerProd P Q) → 103 ≤ s := by
  intro s C hC
  have hgt : 2 ^ 250 < FixedGenWeilTransferFloor.murogaWeightBound s :=
    FixedGenWeilTransferFloor.realThrOfLTF_gates_lower_of_weightSum_lower (fun _ _ => True) p521SplitInnerProd
      (fun T hT => p521_split_innerProd_thr_ltf_gt_2pow250 T fun P Q => hT P Q trivial)
      C fun P Q _ => hC P Q
  exact FixedGenWeilTransferFloor.succ_le_of_murogaWeightBound_gt hgt murogaWeightBound_102_le_2pow250

/-! ## Section 4: Unconditional 2D `LSB`-Box `ProgressionFourier` Discrepancy on Literal `NIST P-521` -/

/-- The `mod 2^k` `LSB` strip `{x ∈ ZMod p521_p | x.val % 2^k = r}` as a `Finset (ZMod p521_p)`. -/
def p521LsbStripXSet (k r : ℕ) : Finset (ZMod p521_p) :=
  Finset.univ.filter fun x : ZMod p521_p => x.val % 2 ^ k = r

private theorem p521LsbStripXSet_isArithProgression {k r : ℕ}
    (hr_mod : r < 2 ^ k) (hr_p : r < p521_p) :
    WeilCharSumEngine.IsArithProgression (p521LsbStripXSet k r) := by
  have h2_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  let M : ℕ := (p521_p - 1 - r) / 2 ^ k + 1
  refine ⟨(r : ZMod p521_p), ((2 ^ k : ℕ) : ZMod p521_p), M, fun x => ?_⟩
  simp only [p521LsbStripXSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hmod
    have hx_lt : x.val < p521_p := ZMod.val_lt x
    let t : ℕ := x.val / 2 ^ k
    have hx_eq : x.val = r + t * 2 ^ k := by
      have hdiv := Nat.div_add_mod x.val (2 ^ k)
      rw [hmod] at hdiv
      dsimp only [t]; linarith
    have ht_lt : t < M := by
      have hmul : t * 2 ^ k ≤ p521_p - 1 - r := by omega
      have hdiv : t ≤ (p521_p - 1 - r) / 2 ^ k := (Nat.le_div_iff_mul_le h2_pos).mpr hmul
      omega
    refine ⟨t, ht_lt, ?_⟩
    have hnat : ((r + t * 2 ^ k : ℕ) : ZMod p521_p) = x := by
      rw [← hx_eq, ZMod.natCast_zmod_val]
    rw [← hnat, nsmul_eq_mul]
    push_cast; rfl
  · rintro ⟨t, ht, rfl⟩
    have ht_le : t ≤ (p521_p - 1 - r) / 2 ^ k := by omega
    have hmul : t * 2 ^ k ≤ p521_p - 1 - r := (Nat.le_div_iff_mul_le h2_pos).mp ht_le
    have hlt : r + t * 2 ^ k < p521_p := by omega
    have hval : ((r : ZMod p521_p) + t • ((2 ^ k : ℕ) : ZMod p521_p)).val =
        r + t * 2 ^ k := by
      have heq : ((r + t * 2 ^ k : ℕ) : ZMod p521_p) =
          (r : ZMod p521_p) + t • ((2 ^ k : ℕ) : ZMod p521_p) := by
        rw [nsmul_eq_mul]; push_cast; ring
      rw [← heq, ZMod.val_natCast_of_lt hlt]
    rw [hval, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_mod]

/-- The full affine point set of literal `NIST P-521` in `ZMod p521_p × ZMod p521_p`. -/
noncomputable def p521AffinePointSet : Finset (ZMod p521_p × ZMod p521_p) :=
  Finset.univ.filter fun xy : ZMod p521_p × ZMod p521_p =>
    xy.2 ^ 2 = xy.1 ^ 3 + (-3 : ZMod p521_p) * xy.1 + (p521_b : ZMod p521_p)

/-- **HEADLINE — Unconditional 2D `LSB`-Box `ProgressionFourier` Equidistribution on Literal
`NIST P-521`:**
Wires `P521UnconditionalWeil.p521_expSum_sharp_weil_eta_ne_zero` (`≤ 4√p`) and
`p521_expSum_sharp_weil_eta_eq_zero` (`≤ 3√p`) directly into
`WeilCharSumEngine.abs_card_mem_prod_sub_le_nine_mul_sq_log`: for EVERY 2D `LSB` box
`x.val % 2^{k_x} = r_x ∧ y.val % 2^{k_y} = r_y` on literal `NIST P-521`, the affine point count
deviates from the uniform expectation by at most `36 · √p521_p · (log p521_p)²`! -/
theorem p521_lsb_2d_box_fourier_discrepancy
    {k_x k_y r_x r_y : ℕ}
    (hrx_mod : r_x < 2 ^ k_x) (hrx_p : r_x < p521_p)
    (hry_mod : r_y < 2 ^ k_y) (hry_p : r_y < p521_p) :
    |((p521AffinePointSet.filter fun z =>
          z.1.val % 2 ^ k_x = r_x ∧ z.2.val % 2 ^ k_y = r_y).card : ℝ) -
      (((p521LsbStripXSet k_x r_x).card : ℝ) *
        ((p521LsbStripXSet k_y r_y).card : ℝ) / (p521_p : ℝ) ^ 2) *
        (p521AffinePointSet.card : ℝ)| ≤
      36 * Real.sqrt (p521_p : ℝ) * (Real.log (p521_p : ℝ)) ^ 2 := by
  have hB : ∀ r : ZMod p521_p × ZMod p521_p, r ≠ (0, 0) →
      ‖∑ z ∈ p521AffinePointSet, ZMod.stdAddChar (r.1 * z.1 + r.2 * z.2)‖ ≤
        4 * Real.sqrt (p521_p : ℝ) := by
    intro r hr
    have hbij := p521_cofactor_one_card_and_sum.2.1
      (fun x y => (ZMod.stdAddChar (r.1 * x + r.2 * y) : ℂ))
    dsimp only [p521AffinePointSet]
    rw [← hbij]
    by_cases hr2 : r.2 = 0
    · have hr1 : r.1 ≠ 0 := fun h1 => hr (Prod.ext h1 hr2)
      simp only [hr2, zero_mul, add_zero]
      exact (p521_expSum_sharp_weil_eta_eq_zero hr1).trans (by
        have : (0 : ℝ) ≤ Real.sqrt (p521_p : ℝ) := Real.sqrt_nonneg _
        linarith)
    · exact p521_expSum_sharp_weil_eta_ne_zero hr2
  have hfilt : (p521AffinePointSet.filter fun z =>
        z.1.val % 2 ^ k_x = r_x ∧ z.2.val % 2 ^ k_y = r_y) =
      p521AffinePointSet.filter (fun z =>
        z.1 ∈ p521LsbStripXSet k_x r_x ∧ z.2 ∈ p521LsbStripXSet k_y r_y) := by
    ext z; simp [p521LsbStripXSet]
  rw [hfilt]
  have hdisc := WeilCharSumEngine.abs_card_mem_prod_sub_le_nine_mul_sq_log p521AffinePointSet
    (p521LsbStripXSet_isArithProgression hrx_mod hrx_p)
    (p521LsbStripXSet_isArithProgression hry_mod hry_p) hB
  calc |((p521AffinePointSet.filter fun z =>
            z.1 ∈ p521LsbStripXSet k_x r_x ∧ z.2 ∈ p521LsbStripXSet k_y r_y).card : ℝ) -
        (((p521LsbStripXSet k_x r_x).card : ℝ) *
          ((p521LsbStripXSet k_y r_y).card : ℝ) / (p521_p : ℝ) ^ 2) *
          (p521AffinePointSet.card : ℝ)|
      ≤ 9 * (4 * Real.sqrt (p521_p : ℝ)) * (Real.log (p521_p : ℝ)) ^ 2 := hdisc
    _ = 36 * Real.sqrt (p521_p : ℝ) * (Real.log (p521_p : ℝ)) ^ 2 := by ring

/-! ## Section 5: Master Shield 23 Suite Bundle -/

/-- Unified `Prop` bundle for **Shield 23** (Single-Key Exponential `signRank > 2^61`, `UPP ≥ 62`,
`THR_W/MAJ_s ∘ RealLTF > 2^54`, Completely Unrestricted `THR ∘ THR ≥ 32` single-key & `≥ 103`
split-key, and 2D `LSB`-box `ProgressionFourier` equidistribution on literal `NIST P-521`). -/
def P521Shield23Suite : Prop :=
  (∀ x : ZMod p521_p, x ^ 3 - 3 * x + (p521_b : ZMod p521_p) ≠ 0) ∧
  2 ^ 61 < signRank (p521SplitSignMatrix 396 124) ∧
  (∀ P : UPPProtocol (Fin (2 ^ 124)) (Fin (2 ^ 396)),
    P.Computes (fun v u => isValidP521XBool (p521SplitBits 396 124 521 v u)) → 62 ≤ P.depth) ∧
  (∀ (s : ℕ) (g : Fin s → FixedGenWeilTransferFloor.RealLTF 521) (wTop : Fin s → ℤ) (θTop : ℤ),
    (∀ x < p521_p, evalLTF wTop θTop (fun j => (g j).eval (encodeNat 521 x)) =
      isValidP521XBool (encodeNat 521 x)) →
    2 ^ 54 < ∑ j : Fin s, (wTop j).natAbs) ∧
  (∀ (s : ℕ) (g : Fin s → FixedGenWeilTransferFloor.RealLTF 521) (θTop : ℤ),
    (∀ x < p521_p, evalLTF (fun _ => 1) θTop (fun j => (g j).eval (encodeNat 521 x)) =
      isValidP521XBool (encodeNat 521 x)) →
    2 ^ 54 < s) ∧
  (∀ (s : ℕ) (C : SingleKeyDepth2Thr 521 s),
    (∀ x < p521_p, C.eval (encodeNat 521 x) = isValidP521XBool (encodeNat 521 x)) →
    32 ≤ s) ∧
  (∀ (s : ℕ) (C : FixedGenWeilTransferFloor.RealThrOfLTF s ShortKeys521 ShortKeys521),
    (∀ P Q, C.eval P Q = p521SplitInnerProd P Q) → 103 ≤ s) ∧
  (∀ {k_x k_y r_x r_y : ℕ},
    r_x < 2 ^ k_x → r_x < p521_p → r_y < 2 ^ k_y → r_y < p521_p →
    |((p521AffinePointSet.filter fun z =>
          z.1.val % 2 ^ k_x = r_x ∧ z.2.val % 2 ^ k_y = r_y).card : ℝ) -
      (((p521LsbStripXSet k_x r_x).card : ℝ) *
        ((p521LsbStripXSet k_y r_y).card : ℝ) / (p521_p : ℝ) ^ 2) *
        (p521AffinePointSet.card : ℝ)| ≤
      36 * Real.sqrt (p521_p : ℝ) * (Real.log (p521_p : ℝ)) ^ 2)

/-- **Master Theorem for Shield 23 (`0 sorry`, `0 native_decide`, standard 3 axioms):** -/
theorem p521_shield23_suite : P521Shield23Suite :=
  ⟨p521_cubic_ne_zero,
   p521_unconditional_singleKey_exp_floors_396_124.1,
   p521_unconditional_singleKey_exp_floors_396_124.2.1,
   p521_unconditional_singleKey_exp_floors_396_124.2.2.1,
   p521_unconditional_singleKey_exp_floors_396_124.2.2.2,
   p521_isValidP521X_unconditional_unrestricted_thrOfThr_ge_32,
   p521_split_innerProd_unrestricted_thrOfThr_ge_103,
   fun hrx1 hrx2 hry1 hry2 => p521_lsb_2d_box_fourier_discrepancy hrx1 hrx2 hry1 hry2⟩

end RhoFloor.P521SingleKeyExpTC0AndLsbFloor
