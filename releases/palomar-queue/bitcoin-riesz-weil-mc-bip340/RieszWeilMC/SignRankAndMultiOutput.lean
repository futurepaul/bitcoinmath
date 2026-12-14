module

public import Mathlib
public import RieszWeilMC.SingleOutputFloors
public import RieszWeilMC.ForsterSignRank
public import RieszWeilMC.BiasSharingTheorem

/-!
# Arbitrary Bit-Partition `signRank`/`UPP`, Direct Multi-Output `k ↦ x_{0..d-1}(kG)`, & Master Capstone

Pure-Mathlib4 Section 5 module (compiled under default recursion depth and default heartbeats):
1. Arbitrary bit-partition Gram off-diagonal bound (`arbitrary_bit_partition_gram_offdiag_le`),
   `signRank ≥ 54` & `UPP ≥ 6` on literal `secp256k1` (`(242, 13)` split), and `signRank ≥ 11760`
   & `UPP ≥ 14` on literal `NIST P-521` (`(491, 29)` split).
2. Factorized low-`d` block `L¹` (`low_d_block_factorized_L1_le`) & universal cofactor-1 multi-output
   Walsh bound (`cofactor_one_low_d_block_walsh_le`) feeding unrestricted non-quadratic bias-sharing:
   `MC, C_{B₂}^{nl} ≥ 25` on `secp256k1` (`d = 22`) and `MC, C_{B₂}^{nl} ≥ 84` on `NIST P-521` (`d = 81`).
3. Unified Master Capstone (`track33_unconditional_bitcoin_p521_master_capstone`, 20 top-level
   conjuncts bundling all 22 concrete zero-hypothesis unconditional lower-bound theorems).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 1024

namespace RieszWeilMC.Proofs

open RieszWeilMC

open scoped BigOperators Classical
open RieszWeilMC.WeilCharSumEngine

section Section5TierA2AndCapstone

/-! ### 5.1 `A2.1` — Arbitrary Bit-Partition `signRank(isValidX)` & Unbounded-Error `UPP` Floors -/



lemma card_partitionLeft {m : ℕ} (S : Finset (Fin m)) :
    Fintype.card (PartitionLeft S) = 2 ^ S.card := by
  let e : PartitionLeft S ≃ (S → Bool) :=
    { toFun := fun u j => u.1 j.1
      invFun := fun f => ⟨fun j => if hj : j ∈ S then f ⟨j, hj⟩ else false,
        fun j hj => dite_eq_right hj⟩
      left_inv := fun u => Subtype.ext <| funext fun j => by
        by_cases hj : j ∈ S
        · simp [hj]
        · simp [hj, u.2 j hj]
      right_inv := fun f => funext fun j => by simp [j.2] }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]

lemma card_partitionRight {m : ℕ} (S : Finset (Fin m)) :
    Fintype.card (PartitionRight S) = 2 ^ (m - S.card) := by
  set Sc : Finset (Fin m) := Sᶜ
  let e : PartitionRight S ≃ (Sc → Bool) :=
    { toFun := fun v j => v.1 j.1
      invFun := fun f => ⟨fun j => if hj : j ∈ Sc then f ⟨j, hj⟩ else false,
        fun j hj => dite_eq_right (by simpa [Sc] using hj)⟩
      left_inv := fun v => Subtype.ext <| funext fun j => by
        by_cases hj : j ∈ S
        · have hnot : j ∉ Sc := by simpa [Sc] using hj
          simp [hnot, v.2 j hj]
        · have hmem : j ∈ Sc := by simpa [Sc] using hj
          simp [hmem]
      right_inv := fun f => funext fun j => by simp [j.2] }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  simp [Sc, Finset.card_compl, Fintype.card_fin]

lemma bitDecode_mergePartitionBits {m : ℕ} (S : Finset (Fin m))
    (u : PartitionLeft S) (v : PartitionRight S) :
    bitDecode (mergePartitionBits S u v) = bitDecode u.1 + bitDecode v.1 := by
  unfold bitDecode mergePartitionBits
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ S
  · simp [hj, v.2 j hj]
  · simp [hj, u.2 j hj]

/-- Elementary Gershgorin `HasOpNormLe` bound from Gram row-sum ceiling:
if `∑_{y₂} |∑_x M x y₁ * M x y₂| ≤ R` for every `y₁`, then `HasOpNormLe M √R`. -/
lemma hasOpNormLe_of_gram_rowSum_le {X Y : Type*} [Fintype X] [Fintype Y]
    (M : Matrix X Y ℝ) (R : ℝ) (hR : 0 ≤ R)
    (hrow : ∀ y₁ : Y, ∑ y₂ : Y, |∑ x : X, M x y₁ * M x y₂| ≤ R) :
    HasOpNormLe M (Real.sqrt R) := by
  refine ⟨Real.sqrt_nonneg R, fun v => ?_⟩
  rw [Real.sq_sqrt hR]
  set G : Y → Y → ℝ := fun y₁ y₂ => ∑ x : X, M x y₁ * M x y₂
  have hsymm : ∀ y₁ y₂ : Y, G y₁ y₂ = G y₂ y₁ := fun y₁ y₂ =>
    Finset.sum_congr rfl fun x _ => mul_comm _ _
  have hexpand : (∑ x : X, (∑ y : Y, M x y * v y) ^ 2) =
      ∑ y₁ : Y, ∑ y₂ : Y, G y₁ y₂ * (v y₁ * v y₂) := by
    calc (∑ x : X, (∑ y : Y, M x y * v y) ^ 2)
        = ∑ x : X, (∑ y₁ : Y, M x y₁ * v y₁) * (∑ y₂ : Y, M x y₂ * v y₂) := by
            simp_rw [sq]
      _ = ∑ x : X, ∑ y₁ : Y, ∑ y₂ : Y, (M x y₁ * M x y₂) * (v y₁ * v y₂) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun y₁ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y₂ _ => by ring
      _ = ∑ y₁ : Y, ∑ y₂ : Y, G y₁ y₂ * (v y₁ * v y₂) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y₁ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y₂ _ => ?_
            rw [← Finset.sum_mul]
  have hpt : ∀ y₁ y₂ : Y,
      G y₁ y₂ * (v y₁ * v y₂) ≤ |G y₁ y₂| * ((v y₁ ^ 2 + v y₂ ^ 2) / 2) := by
    intro y₁ y₂
    have habs_mul : |v y₁ * v y₂| ≤ (v y₁ ^ 2 + v y₂ ^ 2) / 2 := by
      rcases le_or_gt 0 (v y₁ * v y₂) with h | h
      · rw [abs_of_nonneg h]; nlinarith [sq_nonneg (v y₁ - v y₂)]
      · rw [abs_of_neg h]; nlinarith [sq_nonneg (v y₁ + v y₂)]
    calc G y₁ y₂ * (v y₁ * v y₂)
        ≤ |G y₁ y₂ * (v y₁ * v y₂)| := le_abs_self _
      _ = |G y₁ y₂| * |v y₁ * v y₂| := abs_mul _ _
      _ ≤ |G y₁ y₂| * ((v y₁ ^ 2 + v y₂ ^ 2) / 2) :=
          mul_le_mul_of_nonneg_left habs_mul (abs_nonneg _)
  have h1 : (∑ y₁ : Y, ∑ y₂ : Y, |G y₁ y₂| * (v y₁ ^ 2 / 2)) ≤ (R / 2) * ∑ y : Y, v y ^ 2 := by
    calc (∑ y₁ : Y, ∑ y₂ : Y, |G y₁ y₂| * (v y₁ ^ 2 / 2))
        = ∑ y₁ : Y, (∑ y₂ : Y, |G y₁ y₂|) * (v y₁ ^ 2 / 2) := by
            refine Finset.sum_congr rfl fun y₁ _ => (Finset.sum_mul _ _ _).symm
      _ ≤ ∑ y₁ : Y, R * (v y₁ ^ 2 / 2) :=
            Finset.sum_le_sum fun y₁ _ => mul_le_mul_of_nonneg_right (hrow y₁) (by positivity)
      _ = (R / 2) * ∑ y : Y, v y ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
  have h2 : (∑ y₁ : Y, ∑ y₂ : Y, |G y₁ y₂| * (v y₂ ^ 2 / 2)) ≤ (R / 2) * ∑ y : Y, v y ^ 2 := by
    rw [Finset.sum_comm]
    calc (∑ y₂ : Y, ∑ y₁ : Y, |G y₁ y₂| * (v y₂ ^ 2 / 2))
        = ∑ y₂ : Y, (∑ y₁ : Y, |G y₂ y₁|) * (v y₂ ^ 2 / 2) := by
            refine Finset.sum_congr rfl fun y₂ _ => ?_
            rw [← Finset.sum_mul]
            congr 1
            refine Finset.sum_congr rfl fun y₁ _ => by rw [hsymm]
      _ ≤ ∑ y₂ : Y, R * (v y₂ ^ 2 / 2) :=
            Finset.sum_le_sum fun y₂ _ => mul_le_mul_of_nonneg_right (hrow y₂) (by positivity)
      _ = (R / 2) * ∑ y : Y, v y ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
  rw [hexpand]
  calc (∑ y₁ : Y, ∑ y₂ : Y, G y₁ y₂ * (v y₁ * v y₂))
      ≤ ∑ y₁ : Y, ∑ y₂ : Y, |G y₁ y₂| * ((v y₁ ^ 2 + v y₂ ^ 2) / 2) :=
        Finset.sum_le_sum fun y₁ _ => Finset.sum_le_sum fun y₂ _ => hpt y₁ y₂
    _ = (∑ y₁ : Y, ∑ y₂ : Y, |G y₁ y₂| * (v y₁ ^ 2 / 2)) +
        (∑ y₁ : Y, ∑ y₂ : Y, |G y₁ y₂| * (v y₂ ^ 2 / 2)) := by
          simp_rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => by ring
    _ ≤ (R / 2) * (∑ y : Y, v y ^ 2) + (R / 2) * (∑ y : Y, v y ^ 2) := add_le_add h1 h2
    _ = R * ∑ y : Y, v y ^ 2 := by ring

/-- Polymorphic Gershgorin operator-norm bound for any sign matrix with uniform off-diagonal Gram bound `B_off`. -/
lemma hasOpNormLe_of_signMatrix_offdiag_le {X Y : Type*} [Fintype X] [Fintype Y]
    {M : Matrix X Y ℝ} (hM : IsSignMatrix M) {B_off R : ℝ} (hB_nn : 0 ≤ B_off)
    (hoff : ∀ y₁ y₂ : Y, y₁ ≠ y₂ → |∑ x : X, M x y₁ * M x y₂| ≤ B_off)
    (hR_eq : (Fintype.card X : ℝ) + (Fintype.card Y : ℝ) * B_off ≤ R) :
    HasOpNormLe M (Real.sqrt R) := by
  have hR_nn : 0 ≤ R := by
    have : 0 ≤ (Fintype.card X : ℝ) + (Fintype.card Y : ℝ) * B_off := by positivity
    linarith
  refine hasOpNormLe_of_gram_rowSum_le M R hR_nn fun y₁ => ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y₁)]
  have hdiag : |∑ x : X, M x y₁ * M x y₁| = (Fintype.card X : ℝ) := by
    have hsq : ∀ x : X, M x y₁ * M x y₁ = 1 := fun x => by rw [← sq]; exact hM.sq_eq_one x y₁
    simp_rw [hsq]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, abs_of_nonneg (Nat.cast_nonneg _)]
  have hrest : ∑ y₂ ∈ Finset.univ.erase y₁, |∑ x : X, M x y₁ * M x y₂| ≤ (Fintype.card Y : ℝ) * B_off := by
    calc ∑ y₂ ∈ Finset.univ.erase y₁, |∑ x : X, M x y₁ * M x y₂|
        ≤ ∑ _y₂ ∈ Finset.univ.erase y₁, B_off :=
          Finset.sum_le_sum fun y₂ hy₂ => hoff y₁ y₂ (Finset.mem_erase.mp hy₂).1.symm
      _ = ((Finset.univ.erase y₁).card : ℝ) * B_off := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Fintype.card Y : ℝ) * B_off :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ _) hB_nn
  linarith

/-- Finite character orthogonality on `ZMod p` summed over `Fin p`. -/
lemma sum_stdAddChar_fin_mul_eq_ite {p : ℕ} [NeZero p] (d : ZMod p) :
    (∑ ξ : Fin p, (ZMod.stdAddChar ((ξ.val : ZMod p) * d) : ℂ)) =
      if d = 0 then (p : ℂ) else 0 := by
  have hterm : ∀ ξ : Fin p,
      (ZMod.stdAddChar ((ξ.val : ZMod p) * d) : ℂ) =
      eCircle (((d.val : ℤ) : ℝ) * (ξ.val : ℝ) / (p : ℝ)) := by
    intro ξ
    have hmul : (ξ.val : ZMod p) * d = ((((d.val : ℤ) * (ξ.val : ℤ)) : ℤ) : ZMod p) := by
      push_cast; simp only [ZMod.natCast_zmod_val]; ring
    rw [hmul, ← eCircle_div_eq_stdAddChar]
    congr 1; push_cast; ring
  simp_rw [hterm]
  rw [sum_eCircle_fin_eq p (NeZero.pos p) (d.val : ℤ)]
  have hiff : ((p : ℤ) ∣ (d.val : ℤ)) ↔ d = 0 := by
    constructor
    · intro hdvd
      have hdN : p ∣ d.val := Int.ofNat_dvd.mp hdvd
      have h0 : d.val = 0 := Nat.eq_zero_of_dvd_of_lt hdN d.val_lt
      exact (ZMod.val_eq_zero d).mp h0
    · rintro rfl; simp
  by_cases hd : d = 0
  · rw [ite_eq_left (hiff.mpr hd), ite_eq_left hd]
  · rw [ite_eq_right (fun h => hd (hiff.mp h)), ite_eq_right hd]

/-- **Universal Smooth-Cubic Arbitrary Bit-Partition Gram Off-Diagonal Bound:**
for EVERY smooth short Weierstrass cubic `H(X) = X³ + aX + b` over `𝔽_p` (`p ≥ 5`, `4a³ + 27b² ≠ 0`,
no `𝔽_p`-roots) with `2^m < p < 2^{m+1}`, EVERY bit-subset `S ⊆ Fin m`, and EVERY distinct pair
`v₁ ≠ v₂` supported on `Sᶜ`, the Gram off-diagonal entry is bounded via `smooth_cubic_shift_prod_not_isSquare`
+ `WeilCharSumEngine` (`6 √p`) + `modulus_subset_riesz_L1_le` (`(9/7)(53/40)^{|S|}`)! -/
theorem arbitrary_bit_partition_gram_offdiag_le
    {p m : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p) (hm : 1 ≤ m)
    (hlo : 2 ^ m < p) (hhi : p < 2 ^ (m + 1))
    (a b : ZMod p) (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (hno_zero : ∀ x : ZMod p, x ^ 3 + a * x + b ≠ 0)
    (S : Finset (Fin m)) (v₁ v₂ : PartitionRight S) (hv : v₁ ≠ v₂) :
    let pred : (Fin m → Bool) → Bool := fun x =>
      isSquareBool ((bitDecode x : ZMod p) ^ 3 + a * (bitDecode x : ZMod p) + b)
    let M := boolSignMatrix (fun (u : PartitionLeft S) (v : PartitionRight S) =>
      pred (mergePartitionBits S u v))
    |∑ u : PartitionLeft S, M u v₁ * M u v₂| ≤
      6 * Real.sqrt (p : ℝ) *
        ((5 / 3 : ℝ) + (8 / 3 : ℝ) * (1 - (p : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ))) *
        (9 / 7 : ℝ) * (53 / 40 : ℝ) ^ S.card := by
  intro pred M
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have hsign_eq : ∀ x : Fin m → Bool,
      (boolSign (pred x) : ℝ) =
        -(quadraticChar (ZMod p) ((bitDecode x : ZMod p) ^ 3 + a * (bitDecode x : ZMod p) + b) : ℝ) := by
    intro x
    unfold pred boolSign
    rw [quadraticChar_apply]
    unfold quadraticCharFun
    rw [ite_eq_right (hno_zero (bitDecode x : ZMod p))]
    by_cases hsq : IsSquare ((bitDecode x : ZMod p) ^ 3 + a * (bitDecode x : ZMod p) + b)
    · rw [ite_eq_left hsq, isSquareBool_eq_true hsq]; norm_num
    · rw [ite_eq_right hsq, isSquareBool_eq_false hsq]; norm_num
  set c₁ : ZMod p := (bitDecode v₁.1 : ZMod p)
  set c₂ : ZMod p := (bitDecode v₂.1 : ZMod p)
  have hc_ne : c₁ ≠ c₂ := by
    intro heq
    have hlt1 : bitDecode v₁.1 < p := lt_trans (bitDecode_lt_two_pow v₁.1) hlo
    have hlt2 : bitDecode v₂.1 < p := lt_trans (bitDecode_lt_two_pow v₂.1) hlo
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hval
    exact hv (Subtype.ext (bitDecode_injective hval))
  set g₁ : Polynomial (ZMod p) :=
    (Polynomial.X + Polynomial.C c₁) ^ 3 + Polynomial.C a * (Polynomial.X + Polynomial.C c₁) + Polynomial.C b
  set g₂ : Polynomial (ZMod p) :=
    (Polynomial.X + Polynomial.C c₂) ^ 3 + Polynomial.C a * (Polynomial.X + Polynomial.C c₂) + Polynomial.C b
  set g : Polynomial (ZMod p) := g₁ * g₂
  have hg_prop := smooth_cubic_shift_prod_not_isSquare hp5 hΔ hc_ne
  have hg_monic : g.Monic := hg_prop.1
  have hg_deg : g.natDegree = 6 := hg_prop.2.1
  have hg_nsq : ¬ IsSquare g := hg_prop.2.2
  have hM_prod : ∀ u : PartitionLeft S,
      M u v₁ * M u v₂ = (quadraticChar (ZMod p) (g.eval (bitDecode u.1 : ZMod p)) : ℝ) := by
    intro u
    change (boolSign (pred (mergePartitionBits S u v₁)) : ℝ) *
        (boolSign (pred (mergePartitionBits S u v₂)) : ℝ) = _
    rw [hsign_eq, hsign_eq, neg_mul_neg]
    have hev1 : g₁.eval (bitDecode u.1 : ZMod p) =
        (bitDecode (mergePartitionBits S u v₁) : ZMod p) ^ 3 +
        a * (bitDecode (mergePartitionBits S u v₁) : ZMod p) + b := by
      rw [bitDecode_mergePartitionBits, Nat.cast_add]
      simp [g₁, c₁]
    have hev2 : g₂.eval (bitDecode u.1 : ZMod p) =
        (bitDecode (mergePartitionBits S u v₂) : ZMod p) ^ 3 +
        a * (bitDecode (mergePartitionBits S u v₂) : ZMod p) + b := by
      rw [bitDecode_mergePartitionBits, Nat.cast_add]
      simp [g₂, c₂]
    rw [show g.eval (bitDecode u.1 : ZMod p) =
        g₁.eval (bitDecode u.1 : ZMod p) * g₂.eval (bitDecode u.1 : ZMod p) by
        simp [g, Polynomial.eval_mul],
      map_mul (quadraticChar (ZMod p)), Int.cast_mul, hev1, hev2]
  have hcast :
      ((∑ u : PartitionLeft S, M u v₁ * M u v₂ : ℝ) : ℂ) =
      ((p : ℝ) : ℂ)⁻¹ * ∑ ξ : Fin p,
        (∑ x : ZMod p, (quadraticChar (ZMod p) (g.eval x) : ℂ) *
          (ZMod.stdAddChar (-(ξ.val : ZMod p) * x) : ℂ)) *
        subsetRieszProd S (fun _ => false) ((ξ.val : ℝ) / (p : ℝ)) := by
    have hriesz_eq : ∀ ξ : Fin p,
        subsetRieszProd S (fun _ => false) ((ξ.val : ℝ) / (p : ℝ)) =
        ∑ u : PartitionLeft S, (ZMod.stdAddChar ((ξ.val : ZMod p) * (bitDecode u.1 : ZMod p)) : ℂ) := by
      intro ξ
      rw [subsetRieszProd_eq_trigPoly]
      have hfilt : (∑ x : Fin m → Bool,
          (if ∀ j : Fin m, j ∉ S → x j = false then (z2SignR (bitInner (fun _ => false) x) : ℂ) else 0) *
            eCircle ((bitDecode x : ℝ) * ((ξ.val : ℝ) / (p : ℝ)))) =
          ∑ x ∈ Finset.univ.filter (fun x : Fin m → Bool => ∀ j : Fin m, j ∉ S → x j = false),
            eCircle ((bitDecode x : ℝ) * ((ξ.val : ℝ) / (p : ℝ))) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hbi : bitInner (fun _ => false) x = 0 := by simp [bitInner, boolToZ2]
        split_ifs
        · simp [hbi, z2SignR_zero]
        · simp
      rw [hfilt]
      symm
      refine Finset.sum_bij (fun (u : PartitionLeft S) _ => u.1)
        (fun u _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩)
        (fun u₁ _ u₂ _ h => Subtype.ext h)
        (fun x hx => ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
        (fun u _ => ?_)
      rw [show (bitDecode u.1 : ℝ) * ((ξ.val : ℝ) / (p : ℝ)) =
          ((((ξ.val * bitDecode u.1 : ℕ) : ℤ) : ℝ) / (p : ℝ)) by push_cast; ring,
        eCircle_div_eq_stdAddChar]
      push_cast; rfl
    simp_rw [hriesz_eq, hM_prod]
    rw [Complex.ofReal_sum]
    have hpt_orth : ∀ u : PartitionLeft S,
        ((quadraticChar (ZMod p) (g.eval (bitDecode u.1 : ZMod p)) : ℝ) : ℂ) =
        ((p : ℝ) : ℂ)⁻¹ * ∑ ξ : Fin p,
          (∑ x : ZMod p, (quadraticChar (ZMod p) (g.eval x) : ℂ) *
            (ZMod.stdAddChar (-(ξ.val : ZMod p) * x) : ℂ)) *
          (ZMod.stdAddChar ((ξ.val : ZMod p) * (bitDecode u.1 : ZMod p)) : ℂ) := by
      intro u
      have hswap : (∑ ξ : Fin p,
          (∑ x : ZMod p, (quadraticChar (ZMod p) (g.eval x) : ℂ) *
            (ZMod.stdAddChar (-(ξ.val : ZMod p) * x) : ℂ)) *
          (ZMod.stdAddChar ((ξ.val : ZMod p) * (bitDecode u.1 : ZMod p)) : ℂ)) =
          ∑ x : ZMod p, (quadraticChar (ZMod p) (g.eval x) : ℂ) *
            ∑ ξ : Fin p, (ZMod.stdAddChar ((ξ.val : ZMod p) * ((bitDecode u.1 : ZMod p) - x)) : ℂ) := by
        calc _ = ∑ ξ : Fin p, ∑ x : ZMod p, (quadraticChar (ZMod p) (g.eval x) : ℂ) *
                ((ZMod.stdAddChar (-(ξ.val : ZMod p) * x) : ℂ) *
                 (ZMod.stdAddChar ((ξ.val : ZMod p) * (bitDecode u.1 : ZMod p)) : ℂ)) := by
              refine Finset.sum_congr rfl fun ξ _ => ?_
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => by ring
          _ = ∑ x : ZMod p, ∑ ξ : Fin p, (quadraticChar (ZMod p) (g.eval x) : ℂ) *
                (ZMod.stdAddChar ((ξ.val : ZMod p) * ((bitDecode u.1 : ZMod p) - x)) : ℂ) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun ξ _ => ?_
              rw [← AddChar.map_add_eq_mul]
              congr 2; ring
          _ = ∑ x : ZMod p, (quadraticChar (ZMod p) (g.eval x) : ℂ) *
                ∑ ξ : Fin p, (ZMod.stdAddChar ((ξ.val : ZMod p) * ((bitDecode u.1 : ZMod p) - x)) : ℂ) := by
              refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
      rw [hswap]
      have horth : ∀ x : ZMod p,
          (∑ ξ : Fin p, (ZMod.stdAddChar ((ξ.val : ZMod p) * ((bitDecode u.1 : ZMod p) - x)) : ℂ)) =
          if x = (bitDecode u.1 : ZMod p) then (p : ℂ) else 0 := by
        intro x
        rw [sum_stdAddChar_fin_mul_eq_ite]
        by_cases hx : x = (bitDecode u.1 : ZMod p)
        · subst hx; simp
        · rw [ite_eq_right (sub_ne_zero.mpr (Ne.symm hx)), ite_eq_right hx]
      simp_rw [horth]
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hpC : ((p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp_pos.ne'
      simp only [Complex.ofReal_intCast]
      rw [show (p : ℂ) = ((p : ℝ) : ℂ) by simp, ← mul_assoc, mul_comm (((p : ℝ) : ℂ)⁻¹),
        mul_assoc, inv_mul_cancel₀ hpC, mul_one]
    simp_rw [hpt_orth]
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ξ _ => (Finset.mul_sum _ _ _).symm
  have hnorm : |∑ u : PartitionLeft S, M u v₁ * M u v₂| =
      ‖((∑ u : PartitionLeft S, M u v₁ * M u v₂ : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm, hcast, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp_pos]
  have hWeil : ∀ ξ : Fin p,
      ‖∑ x : ZMod p, (quadraticChar (ZMod p) (g.eval x) : ℂ) *
        (ZMod.stdAddChar (-(ξ.val : ZMod p) * x) : ℂ)‖ ≤ 6 * Real.sqrt (p : ℝ) := by
    intro ξ
    have hw := norm_sum_quadraticChar_eval_mul_stdAddChar_le (p := p) (by omega)
      hg_monic hg_nsq (-(ξ.val : ZMod p))
    rw [hg_deg] at hw
    have hcoeff : ((if -(ξ.val : ZMod p) = 0 then 6 - 1 else 6 : ℕ) : ℝ) ≤ 6 := by
      split_ifs <;> norm_num
    exact hw.trans (mul_le_mul_of_nonneg_right hcoeff (Real.sqrt_nonneg _))
  have hRiesz := modulus_subset_riesz_L1_le hm hlo hhi S (fun _ => false)
  calc (p : ℝ)⁻¹ * ‖∑ ξ : Fin p, _‖
      ≤ (p : ℝ)⁻¹ * ∑ ξ : Fin p,
          ‖(∑ x : ZMod p, (quadraticChar (ZMod p) (g.eval x) : ℂ) *
            (ZMod.stdAddChar (-(ξ.val : ZMod p) * x) : ℂ)) *
           subsetRieszProd S (fun _ => false) ((ξ.val : ℝ) / (p : ℝ))‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (p : ℝ)⁻¹ * ∑ ξ : Fin p,
          (6 * Real.sqrt (p : ℝ)) * ‖subsetRieszProd S (fun _ => false) ((ξ.val : ℝ) / (p : ℝ))‖ := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ξ _ => ?_) (by positivity)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hWeil ξ) (norm_nonneg _)
    _ = (6 * Real.sqrt (p : ℝ)) *
          ((p : ℝ)⁻¹ * ∑ ξ : Fin p, ‖subsetRieszProd S (fun _ => false) ((ξ.val : ℝ) / (p : ℝ))‖) := by
        rw [← Finset.mul_sum]; ring
    _ ≤ (6 * Real.sqrt (p : ℝ)) *
          (((5 / 3 : ℝ) + (8 / 3 : ℝ) * (1 - (p : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ))) *
            (9 / 7 : ℝ) * (53 / 40 : ℝ) ^ S.card) :=
        mul_le_mul_of_nonneg_left hRiesz (by positivity)
    _ = _ := by ring

/-- Fast small-exponent power bound `(53/40)^242 ≤ (5577/1000)^3 * (53/40)^2 * 2^90`. -/
lemma pow_53_40_242_le :
    (53 / 40 : ℝ) ^ 242 ≤ ((5577 / 1000 : ℝ) ^ 3 * (53 / 40 : ℝ) ^ 2 / 2 ^ 8) * (2 : ℝ) ^ 98 := by
  have h5 : (141018 / 100000 : ℝ) ^ 5 ≤ 5577 / 1000 := by norm_num
  have h15 : (141018 / 100000 : ℝ) ^ 15 ≤ (5577 / 1000 : ℝ) ^ 3 := by
    rw [show (15 : ℕ) = 5 * 3 by rfl, pow_mul]
    exact pow_le_pow_left₀ (by positivity) h5 3
  have h1 : (53 / 40 : ℝ) ^ 242 = ((53 / 40 : ℝ) ^ 16) ^ 15 * (53 / 40 : ℝ) ^ 2 := by
    rw [← pow_mul, ← pow_add]
  rw [h1]
  calc ((53 / 40 : ℝ) ^ 16) ^ 15 * (53 / 40 : ℝ) ^ 2
      ≤ ((141018 / 100000 : ℝ) * 2 ^ 6) ^ 15 * (53 / 40 : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) pow_53_40_16_le 15) (by positivity)
    _ = (141018 / 100000 : ℝ) ^ 15 * (53 / 40 : ℝ) ^ 2 * (2 : ℝ) ^ 90 := by
        rw [mul_pow, ← pow_mul]; ring
    _ ≤ (5577 / 1000 : ℝ) ^ 3 * (53 / 40 : ℝ) ^ 2 * (2 : ℝ) ^ 90 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h15 (by positivity)) (by positivity)
    _ = ((5577 / 1000 : ℝ) ^ 3 * (53 / 40 : ℝ) ^ 2 / 2 ^ 8) * (2 : ℝ) ^ 98 := by
        rw [show (2 : ℝ) ^ 98 = (2 : ℝ) ^ 8 * (2 : ℝ) ^ 90 by rw [← pow_add]]; ring

/-- Fast small-exponent power bound `(53/40)^491 ≤ c491 * 2^199`. -/
lemma pow_53_40_491_le :
    (53 / 40 : ℝ) ^ 491 ≤
      ((39101 / 40000 : ℝ) ^ 3 * (786407 / 100000 : ℝ) * (2209911 / 100000 : ℝ) / 2 ^ 7) *
        (2 : ℝ) ^ 199 := by
  have h6 : (141018 / 100000 : ℝ) ^ 6 ≤ 786407 / 100000 := by norm_num
  have h11 : (53 / 40 : ℝ) ^ 11 ≤ 2209911 / 100000 := by norm_num
  have h1 : (53 / 40 : ℝ) ^ 491 =
      ((53 / 40 : ℝ) ^ 128) ^ 3 * ((53 / 40 : ℝ) ^ 16) ^ 6 * (53 / 40 : ℝ) ^ 11 := by
    simp only [← pow_mul, ← pow_add]
  rw [h1]
  have hA : ((53 / 40 : ℝ) ^ 128) ^ 3 ≤ ((39101 / 40000 : ℝ) * 2 ^ 52) ^ 3 :=
    pow_le_pow_left₀ (by positivity) pow_53_40_128_le 3
  have hB : ((53 / 40 : ℝ) ^ 16) ^ 6 ≤ ((141018 / 100000 : ℝ) * 2 ^ 6) ^ 6 :=
    pow_le_pow_left₀ (by positivity) pow_53_40_16_le 6
  calc ((53 / 40 : ℝ) ^ 128) ^ 3 * ((53 / 40 : ℝ) ^ 16) ^ 6 * (53 / 40 : ℝ) ^ 11
      ≤ ((39101 / 40000 : ℝ) * 2 ^ 52) ^ 3 * ((141018 / 100000 : ℝ) * 2 ^ 6) ^ 6 * (2209911 / 100000 : ℝ) := by
        gcongr
    _ = (39101 / 40000 : ℝ) ^ 3 * (141018 / 100000 : ℝ) ^ 6 * (2209911 / 100000 : ℝ) * (2 : ℝ) ^ 192 := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
        rw [show (39101 / 40000 : ℝ) ^ 3 * (2 : ℝ) ^ (52 * 3) *
            ((141018 / 100000 : ℝ) ^ 6 * (2 : ℝ) ^ (6 * 6)) * (2209911 / 100000 : ℝ) =
            (39101 / 40000 : ℝ) ^ 3 * (141018 / 100000 : ℝ) ^ 6 * (2209911 / 100000 : ℝ) *
            ((2 : ℝ) ^ (52 * 3) * (2 : ℝ) ^ (6 * 6)) by ring, ← pow_add]
    _ ≤ (39101 / 40000 : ℝ) ^ 3 * (786407 / 100000 : ℝ) * (2209911 / 100000 : ℝ) * (2 : ℝ) ^ 192 := by
        gcongr
    _ = ((39101 / 40000 : ℝ) ^ 3 * (786407 / 100000 : ℝ) * (2209911 / 100000 : ℝ) / 2 ^ 7) *
        (2 : ℝ) ^ 199 := by
        rw [show (2 : ℝ) ^ 199 = (2 : ℝ) ^ 7 * (2 : ℝ) ^ 192 by rw [← pow_add]]; ring

lemma shortWeierstrass_disc_ne_zero {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    (hΔ : (shortWeierstrass a b).Δ ≠ 0) :
    4 * a ^ 3 + 27 * b ^ 2 ≠ 0 := by
  intro h0
  apply hΔ
  simp only [shortWeierstrass, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  linear_combination -16 * h0

lemma secp256k1_disc_short_ne_zero :
    4 * (0 : ZMod secp256k1_p) ^ 3 + 27 * (7 : ZMod secp256k1_p) ^ 2 ≠ 0 :=
  shortWeierstrass_disc_ne_zero secp256k1_curve_Δ_ne_zero

lemma p521_disc_short_ne_zero :
    4 * (-3 : ZMod p521_p) ^ 3 + 27 * (p521_b : ZMod p521_p) ^ 2 ≠ 0 :=
  shortWeierstrass_disc_ne_zero p521_curve_Δ_ne_zero

/-- **[FLAGSHIP A2.1a — Bitcoin `secp256k1` Arbitrary `(242, 13)` Bit-Partition `signRank ≥ 54` (`> 2^{5.73}`)]:**
For EVERY subset `S ⊆ Fin 255` of size `|S| = 242` (NO contiguity / bit-ordering assumption!),
the `2^{242} × 2^{13}` sign matrix of `isValidSecpX` has `signRank ≥ 54`. -/
theorem secp256k1_isValidX_arbitrary_partition_signRank_ge_54
    (S : Finset (Fin 255)) (hS : S.card = 242) :
    54 ≤ signRank (boolSignMatrix (fun (u : PartitionLeft S) (v : PartitionRight S) =>
      isValidSecpX (mergePartitionBits S u v))) := by
  set M := boolSignMatrix (fun (u : PartitionLeft S) (v : PartitionRight S) =>
    isValidSecpX (mergePartitionBits S u v))
  have hno_zero : ∀ x : ZMod secp256k1_p, x ^ 3 + (0 : ZMod secp256k1_p) * x + 7 ≠ 0 :=
    (cofactor_one_geometry secp_p_nat_bounds.1 (by have := secp_n_nat_bounds.1; omega)
      (0 : ZMod secp256k1_p) 7 secp256k1_curve_Δ_ne_zero secp256k1_G secp256k1_G_ne_zero
      secp256k1_n_nsmul_G secp_n_nat_bounds.2.2.2.2.1 secp_n_nat_bounds.2.2.2.2.2).1
  set c242 : ℝ := (5577 / 1000 : ℝ) ^ 3 * (53 / 40 : ℝ) ^ 2 / 2 ^ 8
  set Rcoeff : ℝ := 8 + 6 * (500001 / 300000 : ℝ) * (9 / 7 : ℝ) * c242
  set R : ℝ := Rcoeff * (2 : ℝ) ^ 239
  have hR_nn : 0 ≤ R := by dsimp [R, Rcoeff, c242]; positivity
  have hoff : ∀ v₁ v₂ : PartitionRight S, v₁ ≠ v₂ →
      |∑ u : PartitionLeft S, M u v₁ * M u v₂| ≤
        (6 * (500001 / 300000 : ℝ) * (9 / 7 : ℝ) * c242) * (2 : ℝ) ^ 226 := by
    intro v₁ v₂ hv
    have h1 := arbitrary_bit_partition_gram_offdiag_le (p := secp256k1_p) (m := 255)
      secp_p_nat_bounds.1 (by omega) secp_p_nat_bounds.2.1 secp_p_nat_bounds.2.2.1
      (0 : ZMod secp256k1_p) 7 secp256k1_disc_short_ne_zero hno_zero S v₁ v₂ hv
    have hM_eq : (boolSignMatrix (fun (u : PartitionLeft S) (v : PartitionRight S) =>
        isSquareBool ((bitDecode (mergePartitionBits S u v) : ZMod secp256k1_p) ^ 3 +
          (0 : ZMod secp256k1_p) * (bitDecode (mergePartitionBits S u v) : ZMod secp256k1_p) + 7))) = M := by
      ext u v; simp only [M, boolSignMatrix, isValidSecpX, Matrix.of_apply, zero_mul, add_zero, Nat.cast_ofNat]
    dsimp only at h1
    rw [hM_eq, hS] at h1
    have hsqrt := sqrt_secp_p_le
    have hK := K_half_le_of_gap secp_p_nat_bounds.2.2.1 secp_p_nat_bounds.2.2.2.1
    have hKnn : 0 ≤ (5 / 3 : ℝ) + (8 / 3 : ℝ) * (1 - (secp256k1_p : ℝ) / ((2 ^ 256 : ℕ) : ℝ)) := by
      have : (secp256k1_p : ℝ) / ((2 ^ 256 : ℕ) : ℝ) ≤ 1 :=
        (div_le_one (Nat.cast_pos.mpr (by positivity))).mpr (by exact_mod_cast secp_p_nat_bounds.2.2.1.le)
      linarith
    have hpow := pow_53_40_242_le
    calc |∑ u : PartitionLeft S, M u v₁ * M u v₂|
        ≤ 6 * Real.sqrt (secp256k1_p : ℝ) *
            ((5 / 3 : ℝ) + (8 / 3 : ℝ) * (1 - (secp256k1_p : ℝ) / ((2 ^ 256 : ℕ) : ℝ))) *
            (9 / 7 : ℝ) * (53 / 40 : ℝ) ^ 242 := h1
      _ ≤ 6 * (2 : ℝ) ^ 128 * (500001 / 300000 : ℝ) * (9 / 7 : ℝ) * (c242 * (2 : ℝ) ^ 98) := by
          gcongr
      _ = (6 * (500001 / 300000 : ℝ) * (9 / 7 : ℝ) * c242) * ((2 : ℝ) ^ 128 * (2 : ℝ) ^ 98) := by
          set P1 := (2 : ℝ) ^ 128; set P2 := (2 : ℝ) ^ 98; ring
      _ = (6 * (500001 / 300000 : ℝ) * (9 / 7 : ℝ) * c242) * (2 : ℝ) ^ 226 := by rw [← pow_add]
  have hop : HasOpNormLe M (Real.sqrt R) := by
    refine hasOpNormLe_of_signMatrix_offdiag_le (isSignMatrix_boolSignMatrix _) (by dsimp [c242]; positivity) hoff ?_
    rw [card_partitionLeft, card_partitionRight, hS]
    rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
    dsimp only [R, Rcoeff]
    rw [show (2 : ℝ) ^ 242 = 8 * (2 : ℝ) ^ 239 by
          rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_add],
        show (2 : ℝ) ^ (255 - 242) * ((6 * (500001 / 300000 : ℝ) * (9 / 7 : ℝ) * c242) * (2 : ℝ) ^ 226) =
          (6 * (500001 / 300000 : ℝ) * (9 / 7 : ℝ) * c242) * ((2 : ℝ) ^ 13 * (2 : ℝ) ^ 226) by
          rw [show (255 - 242 : ℕ) = 13 by rfl]; set P1 := (2 : ℝ) ^ 13; set P2 := (2 : ℝ) ^ 226; ring,
        ← pow_add]
    exact le_of_eq (by set P := (2 : ℝ) ^ 239; ring)
  have hforster := forster_signRank_lower_bound_signRank (isSignMatrix_boolSignMatrix _) hop
  have hcardXY : (Fintype.card (PartitionLeft S) : ℝ) * (Fintype.card (PartitionRight S) : ℝ) =
      (2 : ℝ) ^ 255 := by
    rw [card_partitionLeft, card_partitionRight, hS, ← Nat.cast_mul, ← pow_add]
    norm_cast
  rw [hcardXY] at hforster
  have hsq_le : (2 : ℝ) ^ 255 ≤ (signRank M : ℝ) ^ 2 * R := by
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hforster 2
    rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt hR_nn] at h1
    exact h1
  by_contra hlt
  have hsr_le : (signRank M : ℝ) ≤ 53 := by exact_mod_cast (show signRank M ≤ 53 by omega)
  have hnum : (53 : ℝ) ^ 2 * Rcoeff < (2 : ℝ) ^ 16 := by
    dsimp [Rcoeff, c242]; norm_num
  have hstrict : (signRank M : ℝ) ^ 2 * R < (2 : ℝ) ^ 255 := by
    calc (signRank M : ℝ) ^ 2 * R
        ≤ (53 : ℝ) ^ 2 * (Rcoeff * (2 : ℝ) ^ 239) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hsr_le 2) hR_nn
      _ = ((53 : ℝ) ^ 2 * Rcoeff) * (2 : ℝ) ^ 239 := by rw [mul_assoc]
      _ < (2 : ℝ) ^ 16 * (2 : ℝ) ^ 239 := mul_lt_mul_of_pos_right hnum (by positivity)
      _ = (2 : ℝ) ^ 255 := by rw [← pow_add]
  linarith

/-- **[FLAGSHIP A2.1b — Bitcoin `secp256k1` Arbitrary `(242, 13)` Bit-Partition `UPP ≥ 6`]:**
Every unbounded-error `UPPProtocol` computing `isValidSecpX` across ANY `(242, 13)` bit-partition
requires depth `≥ 6` (`= ⌈log₂ 54⌉`, Paturi–Simon `upp_ge_log_signRank`). -/
theorem secp256k1_isValidX_arbitrary_partition_upp_ge_6
    (S : Finset (Fin 255)) (hS : S.card = 242)
    (P : UPPProtocol (PartitionLeft S) (PartitionRight S))
    (hP : P.Computes (fun u v => isValidSecpX (mergePartitionBits S u v))) :
    6 ≤ P.depth := by
  have hsr := secp256k1_isValidX_arbitrary_partition_signRank_ge_54 S hS
  have hlog := upp_ge_log_signRank P _ hP
  have h6 : 6 ≤ Nat.clog 2 54 := by decide
  exact h6.trans ((Nat.clog_mono_right 2 hsr).trans hlog)

/-- **[FLAGSHIP A2.1c — `NIST P-521` Arbitrary `(491, 29)` Bit-Partition `signRank ≥ 11760` (`> 2^{13.52}`)]:**
For EVERY subset `S ⊆ Fin 520` of size `|S| = 491`, the `2^{491} × 2^{29}` sign matrix of
`isValidP521X` has `signRank ≥ 11760`. -/
theorem p521_isValidX_arbitrary_partition_signRank_ge_11760
    (S : Finset (Fin 520)) (hS : S.card = 491) :
    11760 ≤ signRank (boolSignMatrix (fun (u : PartitionLeft S) (v : PartitionRight S) =>
      isValidP521X (mergePartitionBits S u v))) := by
  set M := boolSignMatrix (fun (u : PartitionLeft S) (v : PartitionRight S) =>
    isValidP521X (mergePartitionBits S u v))
  have hno_zero : ∀ x : ZMod p521_p, x ^ 3 + (-3 : ZMod p521_p) * x + (p521_b : ZMod p521_p) ≠ 0 :=
    (cofactor_one_geometry p521_p_nat_bounds.1 (by have := p521_n_nat_bounds.1; omega)
      (-3 : ZMod p521_p) (p521_b : ZMod p521_p) p521_curve_Δ_ne_zero p521_G p521_G_ne_zero
      p521_n_nsmul_G p521_n_nat_bounds.2.2.2.2.1 p521_n_nat_bounds.2.2.2.2.2).1
  set c491 : ℝ :=
    (39101 / 40000 : ℝ) ^ 3 * (786407 / 100000 : ℝ) * (2209911 / 100000 : ℝ) / 2 ^ 7
  set Rcoeff : ℝ := 8 + 6 * (14143 / 10000 : ℝ) * (500001 / 300000 : ℝ) * (9 / 7 : ℝ) * c491
  set R : ℝ := Rcoeff * (2 : ℝ) ^ 488
  have hR_nn : 0 ≤ R := by dsimp [R, Rcoeff, c491]; positivity
  have hoff : ∀ v₁ v₂ : PartitionRight S, v₁ ≠ v₂ →
      |∑ u : PartitionLeft S, M u v₁ * M u v₂| ≤
        (6 * (14143 / 10000 : ℝ) * (500001 / 300000 : ℝ) * (9 / 7 : ℝ) * c491) * (2 : ℝ) ^ 459 := by
    intro v₁ v₂ hv
    have h1 := arbitrary_bit_partition_gram_offdiag_le (p := p521_p) (m := 520)
      p521_p_nat_bounds.1 (by omega) p521_p_nat_bounds.2.1 p521_p_nat_bounds.2.2.1
      (-3 : ZMod p521_p) (p521_b : ZMod p521_p) p521_disc_short_ne_zero hno_zero S v₁ v₂ hv
    have hM_eq : (boolSignMatrix (fun (u : PartitionLeft S) (v : PartitionRight S) =>
        isSquareBool ((bitDecode (mergePartitionBits S u v) : ZMod p521_p) ^ 3 +
          (-3 : ZMod p521_p) * (bitDecode (mergePartitionBits S u v) : ZMod p521_p) +
          (p521_b : ZMod p521_p)))) = M := by
      ext u v; simp only [M, boolSignMatrix, isValidP521X, Matrix.of_apply, Nat.cast_ofNat]
    dsimp only at h1
    rw [hM_eq, hS] at h1
    have hsqrt := sqrt_p521_p_le
    have hK := K_half_le_of_gap p521_p_nat_bounds.2.2.1 p521_p_nat_bounds.2.2.2.1
    have hKnn : 0 ≤ (5 / 3 : ℝ) + (8 / 3 : ℝ) * (1 - (p521_p : ℝ) / ((2 ^ 521 : ℕ) : ℝ)) := by
      have : (p521_p : ℝ) / ((2 ^ 521 : ℕ) : ℝ) ≤ 1 :=
        (div_le_one (Nat.cast_pos.mpr (by positivity))).mpr (by exact_mod_cast p521_p_nat_bounds.2.2.1.le)
      linarith
    have hpow := pow_53_40_491_le
    calc |∑ u : PartitionLeft S, M u v₁ * M u v₂|
        ≤ 6 * Real.sqrt (p521_p : ℝ) *
            ((5 / 3 : ℝ) + (8 / 3 : ℝ) * (1 - (p521_p : ℝ) / ((2 ^ 521 : ℕ) : ℝ))) *
            (9 / 7 : ℝ) * (53 / 40 : ℝ) ^ 491 := h1
      _ ≤ 6 * ((14143 / 10000 : ℝ) * (2 : ℝ) ^ 260) * (500001 / 300000 : ℝ) *
            (9 / 7 : ℝ) * (c491 * (2 : ℝ) ^ 199) := by
          gcongr
      _ = (6 * (14143 / 10000 : ℝ) * (500001 / 300000 : ℝ) * (9 / 7 : ℝ) * c491) *
            ((2 : ℝ) ^ 260 * (2 : ℝ) ^ 199) := by
          set P1 := (2 : ℝ) ^ 260; set P2 := (2 : ℝ) ^ 199; ring
      _ = (6 * (14143 / 10000 : ℝ) * (500001 / 300000 : ℝ) * (9 / 7 : ℝ) * c491) * (2 : ℝ) ^ 459 := by
          rw [← pow_add]
  have hop : HasOpNormLe M (Real.sqrt R) := by
    refine hasOpNormLe_of_signMatrix_offdiag_le (isSignMatrix_boolSignMatrix _) (by dsimp [c491]; positivity) hoff ?_
    rw [card_partitionLeft, card_partitionRight, hS]
    rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
    dsimp only [R, Rcoeff]
    rw [show (2 : ℝ) ^ 491 = 8 * (2 : ℝ) ^ 488 by
          rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_add],
        show (2 : ℝ) ^ (520 - 491) * ((6 * (14143 / 10000 : ℝ) * (500001 / 300000 : ℝ) * (9 / 7 : ℝ) * c491) * (2 : ℝ) ^ 459) =
          (6 * (14143 / 10000 : ℝ) * (500001 / 300000 : ℝ) * (9 / 7 : ℝ) * c491) * ((2 : ℝ) ^ 29 * (2 : ℝ) ^ 459) by
          rw [show (520 - 491 : ℕ) = 29 by rfl]; set P1 := (2 : ℝ) ^ 29; set P2 := (2 : ℝ) ^ 459; ring,
        ← pow_add]
    exact le_of_eq (by set P := (2 : ℝ) ^ 488; ring)
  have hforster := forster_signRank_lower_bound_signRank (isSignMatrix_boolSignMatrix _) hop
  have hcardXY : (Fintype.card (PartitionLeft S) : ℝ) * (Fintype.card (PartitionRight S) : ℝ) =
      (2 : ℝ) ^ 520 := by
    rw [card_partitionLeft, card_partitionRight, hS, ← Nat.cast_mul, ← pow_add]
    norm_cast
  rw [hcardXY] at hforster
  have hsq_le : (2 : ℝ) ^ 520 ≤ (signRank M : ℝ) ^ 2 * R := by
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hforster 2
    rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt hR_nn] at h1
    exact h1
  by_contra hlt
  have hsr_le : (signRank M : ℝ) ≤ 11759 := by exact_mod_cast (show signRank M ≤ 11759 by omega)
  have hnum : (11759 : ℝ) ^ 2 * Rcoeff < (2 : ℝ) ^ 32 := by
    dsimp [Rcoeff, c491]; norm_num
  have hstrict : (signRank M : ℝ) ^ 2 * R < (2 : ℝ) ^ 520 := by
    calc (signRank M : ℝ) ^ 2 * R
        ≤ (11759 : ℝ) ^ 2 * (Rcoeff * (2 : ℝ) ^ 488) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hsr_le 2) hR_nn
      _ = ((11759 : ℝ) ^ 2 * Rcoeff) * (2 : ℝ) ^ 488 := by rw [mul_assoc]
      _ < (2 : ℝ) ^ 32 * (2 : ℝ) ^ 488 := mul_lt_mul_of_pos_right hnum (by positivity)
      _ = (2 : ℝ) ^ 520 := by rw [← pow_add]
  linarith

/-- **[FLAGSHIP A2.1d — `NIST P-521` Arbitrary `(491, 29)` Bit-Partition `UPP ≥ 14`]:**
Every unbounded-error `UPPProtocol` computing `isValidP521X` across ANY `(491, 29)` bit-partition
requires depth `≥ 14` (`= ⌈log₂ 11760⌉`). -/
theorem p521_isValidX_arbitrary_partition_upp_ge_14
    (S : Finset (Fin 520)) (hS : S.card = 491)
    (P : UPPProtocol (PartitionLeft S) (PartitionRight S))
    (hP : P.Computes (fun u v => isValidP521X (mergePartitionBits S u v))) :
    14 ≤ P.depth := by
  have hsr := p521_isValidX_arbitrary_partition_signRank_ge_11760 S hS
  have hlog := upp_ge_log_signRank P _ hP
  have h14 : 14 ≤ Nat.clog 2 11760 := by decide
  exact h14.trans ((Nat.clog_mono_right 2 hsr).trans hlog)

/-! ### 5.2 `A2.2` — Truncated Multi-Output `k ↦ x_{0..d-1}(kG)` via the unrestricted non-quadratic bias-sharing theorem Bias-Sharing -/

lemma bitDecode_div_two_pow_mod_two {d : ℕ} (y : Fin d → Bool) (i : Fin d) :
    (bitDecode y / 2 ^ i.val) % 2 = if y i then 1 else 0 := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    have hdecomp : bitDecode y = bitDecode (fun j : Fin d => y j.castSucc) +
        if y (Fin.last d) then 2 ^ d else 0 := by
      unfold bitDecode; rw [Fin.sum_univ_castSucc]; rfl
    rw [hdecomp]
    refine Fin.lastCases ?_ ?_ i
    · have hlt : bitDecode (fun j : Fin d => y j.castSucc) < 2 ^ d := bitDecode_lt_two_pow _
      simp only [Fin.val_last]
      cases hlast : y (Fin.last d)
      · simp [Nat.div_eq_of_lt hlt]
      · simp only [↓reduceIte]
        have hpos : 0 < 2 ^ d := by positivity
        rw [Nat.add_div_right _ hpos, Nat.div_eq_of_lt hlt]
    · intro j
      simp only [Fin.val_castSucc]
      have hdiv_eq : (bitDecode (fun k : Fin d => y k.castSucc) +
            if y (Fin.last d) then 2 ^ d else 0) / 2 ^ j.val % 2 =
          (bitDecode (fun k : Fin d => y k.castSucc) / 2 ^ j.val) % 2 := by
        cases hlast : y (Fin.last d)
        · simp
        · simp only [↓reduceIte]
          have hpow : 2 ^ d = (2 ^ (d - j.val)) * 2 ^ j.val := by
            rw [← pow_add, Nat.sub_add_cancel j.isLt.le]
          have heven : 2 ∣ 2 ^ (d - j.val) := by
            obtain ⟨k, hk⟩ : ∃ k, d - j.val = k + 1 := ⟨d - j.val - 1, by omega⟩
            rw [hk, pow_succ]; exact dvd_mul_left 2 _
          rw [hpow, Nat.add_mul_div_right _ _ (by positivity)]
          rcases heven with ⟨q, hq⟩
          rw [hq, Nat.add_mul_mod_self_left]
      rw [hdiv_eq]
      exact ih (fun k => y k.castSucc) j

/-- Factorized `L¹` bound for the low-`d`-bit Walsh character `x ↦ (-1)^{⟨c, x_{0..d-1}⟩}` on
`[0, Q * 2^d)` evaluated at `ξ / p` (`2^m < p < 2^{m+1}`, `Q * 2^d ≤ 2^{m+1}`).
Uses `trigPoly_modulus_L1_le_grid_L1` (`A = 2^{m+1}, B = 2^m, M = 2^{m+2}`),
2D grid split `t = t₀ + r * L` (`L = 2^{m+2-d}`), `subset_riesz_shifted_dyadic_L1_le`,
and `discrete_dirichlet_even_grid_L1_le`! -/
theorem low_d_block_factorized_L1_le
    {m d p Q : ℕ} (hdm : d ≤ m)
    (hlo : 2 ^ m < p) (hhi : p < 2 ^ (m + 1)) (hQ_le : Q * 2 ^ d ≤ 2 ^ (m + 1))
    (c : Fin d → Bool) :
    let g_nat : ℕ → ℝ := fun x =>
      z2SignR (∑ i : Fin d, boolToZ2 (c i) * boolToZ2 (decide ((x / 2 ^ i.val) % 2 = 1)))
    (p : ℝ)⁻¹ * ∑ ξ : Fin p,
        ‖∑ x ∈ Finset.range (Q * 2 ^ d), (g_nat x : ℂ) * eCircle ((x : ℝ) * ((ξ.val : ℝ) / (p : ℝ)))‖ ≤
      (3 + 4 * (1 - (p : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ))) *
        ((9 / 7 : ℝ) * (53 / 40 : ℝ) ^ d *
          ((2 / Real.pi) * Real.log ((2 ^ (m + 2 - d) : ℕ) : ℝ) + 2)) := by
  intro g_nat
  have hfactor : ∀ φ : ℝ,
      (∑ x ∈ Finset.range (Q * 2 ^ d), (g_nat x : ℂ) * eCircle ((x : ℝ) * φ)) =
      walshRieszSum c φ * ∑ q ∈ Finset.range Q, eCircle ((q : ℝ) * (((2 ^ d : ℕ) : ℝ) * φ)) := by
    intro φ
    have hsplit : (∑ x ∈ Finset.range (Q * 2 ^ d), (g_nat x : ℂ) * eCircle ((x : ℝ) * φ)) =
        ∑ q ∈ Finset.range Q, ∑ r ∈ Finset.range (2 ^ d),
          (g_nat (q * 2 ^ d + r) : ℂ) * eCircle (((q * 2 ^ d + r : ℕ) : ℝ) * φ) := by
      rw [← Finset.sum_product']
      symm
      refine Finset.sum_bij (fun qr _ => qr.1 * 2 ^ d + qr.2)
        (fun qr hqr => by
          rcases Finset.mem_product.mp hqr with ⟨hq, hr⟩
          rw [Finset.mem_range] at hq hr ⊢
          have h1 : (qr.1 + 1) * 2 ^ d ≤ Q * 2 ^ d := Nat.mul_le_mul_right _ hq
          linarith)
        (fun qr₁ h₁ qr₂ h₂ heq => by
          rcases Finset.mem_product.mp h₁ with ⟨_, hr₁⟩
          rcases Finset.mem_product.mp h₂ with ⟨_, hr₂⟩
          rw [Finset.mem_range] at hr₁ hr₂
          have hq : qr₁.1 = qr₂.1 := by
            have := congrArg (· / 2 ^ d) heq
            rw [mul_comm qr₁.1 (2 ^ d), mul_comm qr₂.1 (2 ^ d),
                Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hr₁, add_zero,
                Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hr₂, add_zero] at this
            exact this
          have hr : qr₁.2 = qr₂.2 := by
            have := congrArg (· % 2 ^ d) heq
            rwa [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr₁,
                 Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr₂] at this
          exact Prod.ext hq hr)
        (fun x hx => by
          rw [Finset.mem_range] at hx
          refine ⟨(x / 2 ^ d, x % 2 ^ d), Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_,
            Finset.mem_range.mpr (Nat.mod_lt x (by positivity))⟩, ?_⟩
          · exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr hx
          · rw [mul_comm]; exact Nat.div_add_mod x (2 ^ d))
        (fun _ _ => rfl)
    rw [hsplit]
    have hgnat_per : ∀ q r : ℕ, g_nat (q * 2 ^ d + r) = g_nat r := by
      intro q r
      dsimp only [g_nat]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have hmod : ((q * 2 ^ d + r) / 2 ^ i.val) % 2 = (r / 2 ^ i.val) % 2 := by
        have hpow : 2 ^ d = 2 ^ (d - i.val) * 2 ^ i.val := by
          rw [← pow_add, Nat.sub_add_cancel i.isLt.le]
        have heven : 2 ∣ 2 ^ (d - i.val) := by
          obtain ⟨k, hk⟩ : ∃ k, d - i.val = k + 1 := ⟨d - i.val - 1, by omega⟩
          rw [hk, pow_succ]; exact dvd_mul_left 2 _
        rcases heven with ⟨s, hs⟩
        rw [hpow, ← mul_assoc, mul_comm (q * 2 ^ (d - i.val)), Nat.mul_add_div (by positivity), hs,
          show q * (2 * s) = 2 * (q * s) by ring, Nat.mul_add_mod]
      rw [hmod]
    have hinner : ∀ q : ℕ,
        (∑ r ∈ Finset.range (2 ^ d), (g_nat (q * 2 ^ d + r) : ℂ) * eCircle (((q * 2 ^ d + r : ℕ) : ℝ) * φ)) =
        walshRieszSum c φ * eCircle ((q : ℝ) * (((2 ^ d : ℕ) : ℝ) * φ)) := by
      intro q
      simp_rw [hgnat_per]
      have hterm : ∀ r : ℕ,
          (g_nat r : ℂ) * eCircle (((q * 2 ^ d + r : ℕ) : ℝ) * φ) =
          ((g_nat r : ℂ) * eCircle ((r : ℝ) * φ)) * eCircle ((q : ℝ) * (((2 ^ d : ℕ) : ℝ) * φ)) := by
        intro r
        rw [show (((q * 2 ^ d + r : ℕ) : ℝ) * φ) = (r : ℝ) * φ + (q : ℝ) * (((2 ^ d : ℕ) : ℝ) * φ) by
          push_cast; ring, eCircle_add, mul_assoc]
      simp_rw [hterm, ← Finset.sum_mul]
      congr 1
      let e := Equiv.ofBijective _ (@bitDecode_bijective_fin d)
      rw [← Fin.sum_univ_eq_sum_range (fun r => (g_nat r : ℂ) * eCircle ((r : ℝ) * φ)) (2 ^ d)]
      symm
      unfold walshRieszSum
      refine Fintype.sum_equiv e _ _ fun y => ?_
      have hev : (e y).val = bitDecode y := rfl
      rw [hev]
      congr 2
      dsimp only [g_nat]
      congr 1
      unfold bitInner
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [bitDecode_div_two_pow_mod_two y i]
      cases y i <;> simp
    simp_rw [hinner, ← Finset.mul_sum]
  set N : ℕ := Q * 2 ^ d
  set B : ℕ := 2 ^ m
  set A : ℕ := 2 ^ (m + 1)
  set M : ℕ := 2 ^ (m + 2)
  have hA_eq : A = 2 * B := by dsimp [A, B]; rw [pow_succ]; ring
  have hM_eq : M = 4 * B := by dsimp [M, B]; rw [pow_succ, pow_succ]; ring
  have htr := trigPoly_modulus_L1_le_grid_L1 (N := N) (p := p) (A := A) (B := B) (c := B) (M := M)
    (by omega) (by dsimp [B]; positivity) hlo.le (by omega) (by omega)
    (by dsimp [M]; positivity) (le_refl B) (by omega) (by omega) (by omega)
    (fun x : Fin N => (g_nat x.val : ℂ))
  dsimp only at htr
  have hP_eq : ∀ φ : ℝ,
      (∑ x : Fin N, (g_nat x.val : ℂ) * eCircle ((x.val : ℝ) * φ)) =
      ∑ x ∈ Finset.range N, (g_nat x : ℂ) * eCircle ((x : ℝ) * φ) := fun φ =>
    Fin.sum_univ_eq_sum_range (fun x => (g_nat x : ℂ) * eCircle ((x : ℝ) * φ)) N
  simp_rw [hP_eq] at htr
  have hK_eq :
      ((A : ℝ) / ((A - B : ℕ) : ℝ)) * (1 + 2 * max 0 (1 - (p : ℝ) / (A : ℝ))) +
        ((B : ℝ) / ((A - B : ℕ) : ℝ)) =
      3 + 4 * (1 - (p : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ)) := by
    have hmax : max (0 : ℝ) (1 - (p : ℝ) / (A : ℝ)) = 1 - (p : ℝ) / (A : ℝ) := by
      apply max_eq_right
      have : (p : ℝ) / (A : ℝ) ≤ 1 := (div_le_one (Nat.cast_pos.mpr (by omega))).mpr (by exact_mod_cast hhi.le)
      linarith
    have hAB : (A - B : ℕ) = B := by omega
    have hBne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by dsimp [B]; positivity)
    have hA_div_B : (A : ℝ) / (B : ℝ) = 2 := by
      rw [hA_eq, Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_right₀ _ hBne]
    rw [hmax, hAB, hA_div_B, div_self hBne]
    have hA_cast : (A : ℝ) = ((2 ^ (m + 1) : ℕ) : ℝ) := rfl
    rw [hA_cast]; ring
  rw [hK_eq] at htr
  -- Bound the grid L¹ norm on M = 2^{m+2} by 2D split t = t₀ + r * L (L = 2^{m+2-d})
  set L : ℕ := 2 ^ (m + 2 - d)
  set H : ℕ := 2 ^ (m + 1 - d)
  have hL_eq : L = 2 * H := by
    dsimp [L, H]
    rw [show m + 2 - d = (m + 1 - d) + 1 by omega, pow_succ]; ring
  have hML : M = L * 2 ^ d := by
    dsimp [M, L]; rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (by dsimp [L]; positivity)
  have h2dpos : (0 : ℝ) < ((2 ^ d : ℕ) : ℝ) := Nat.cast_pos.mpr (by positivity)
  have hgrid_le :
      (M : ℝ)⁻¹ * ∑ t : Fin M, ‖∑ x ∈ Finset.range N, (g_nat x : ℂ) * eCircle ((x : ℝ) * ((t.val : ℝ) / (M : ℝ)))‖ ≤
      (9 / 7 : ℝ) * (53 / 40 : ℝ) ^ d * ((2 / Real.pi) * Real.log (L : ℝ) + 2) := by
    simp_rw [hfactor, norm_mul]
    have hbij :
        (∑ t : Fin M, ‖walshRieszSum c ((t.val : ℝ) / (M : ℝ))‖ *
          ‖∑ q ∈ Finset.range Q, eCircle ((q : ℝ) * (((2 ^ d : ℕ) : ℝ) * ((t.val : ℝ) / (M : ℝ))))‖) =
        ∑ t₀ : Fin L,
          ‖∑ q ∈ Finset.range Q, eCircle ((q : ℝ) * ((t₀.val : ℝ) / (L : ℝ)))‖ *
          ∑ r : Fin (2 ^ d), ‖walshRieszSum c (((t₀.val : ℝ) / (L : ℝ) + (r.val : ℝ)) / ((2 ^ d : ℕ) : ℝ))‖ := by
      have hprod :
          (∑ t : Fin M, ‖walshRieszSum c ((t.val : ℝ) / (M : ℝ))‖ *
            ‖∑ q ∈ Finset.range Q, eCircle ((q : ℝ) * (((2 ^ d : ℕ) : ℝ) * ((t.val : ℝ) / (M : ℝ))))‖) =
          ∑ p_tr : Fin L × Fin (2 ^ d),
            ‖walshRieszSum c ((((p_tr.1.val + p_tr.2.val * L : ℕ) : ℝ) / (M : ℝ)))‖ *
            ‖∑ q ∈ Finset.range Q, eCircle ((q : ℝ) * (((2 ^ d : ℕ) : ℝ) *
              (((p_tr.1.val + p_tr.2.val * L : ℕ) : ℝ) / (M : ℝ))))‖ := by
        symm
        refine Finset.sum_bij (fun p_tr _ => ⟨p_tr.1.val + p_tr.2.val * L, by
            have h1 : p_tr.1.val < L := p_tr.1.isLt
            have h2 : p_tr.2.val + 1 ≤ 2 ^ d := p_tr.2.isLt
            have h3 : (p_tr.2.val + 1) * L ≤ 2 ^ d * L := Nat.mul_le_mul_right L h2
            rw [hML]; linarith⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ heq => by
            have hval := congrArg Fin.val heq
            dsimp only at hval
            have hmod : a.1.val = b.1.val := by
              have := congrArg (· % L) hval
              rwa [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.1.isLt,
                   Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt b.1.isLt] at this
            have hdiv : a.2.val = b.2.val := by
              have := congrArg (· / L) hval
              rwa [Nat.add_mul_div_right _ _ (by dsimp [L]; positivity), Nat.div_eq_of_lt a.1.isLt, zero_add,
                   Nat.add_mul_div_right _ _ (by dsimp [L]; positivity), Nat.div_eq_of_lt b.1.isLt, zero_add] at this
            exact Prod.ext (Fin.ext hmod) (Fin.ext hdiv))
          (fun t _ => by
            have hdiv_lt : t.val / L < 2 ^ d := (Nat.div_lt_iff_lt_mul (by dsimp [L]; positivity)).mpr (by
              rw [mul_comm, ← hML]; exact t.isLt)
            refine ⟨(⟨t.val % L, Nat.mod_lt t.val (by dsimp [L]; positivity)⟩, ⟨t.val / L, hdiv_lt⟩),
              Finset.mem_univ _, Fin.ext ?_⟩
            dsimp only
            rw [mul_comm, add_comm]; exact Nat.div_add_mod t.val L)
          (fun _ _ => rfl)
      rw [hprod, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun t₀ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hM_cast : (M : ℝ) = (L : ℝ) * ((2 ^ d : ℕ) : ℝ) := by exact_mod_cast hML
      have harg1 : (((t₀.val + r.val * L : ℕ) : ℝ) / (M : ℝ)) =
          ((t₀.val : ℝ) / (L : ℝ) + (r.val : ℝ)) / ((2 ^ d : ℕ) : ℝ) := by
        rw [hM_cast]; push_cast; field_simp
      have hdir : (∑ q ∈ Finset.range Q, eCircle ((q : ℝ) * (((2 ^ d : ℕ) : ℝ) *
            (((t₀.val + r.val * L : ℕ) : ℝ) / (M : ℝ))))) =
          ∑ q ∈ Finset.range Q, eCircle ((q : ℝ) * ((t₀.val : ℝ) / (L : ℝ))) := by
        refine Finset.sum_congr rfl fun q _ => ?_
        have harg2 : (q : ℝ) * (((2 ^ d : ℕ) : ℝ) * (((t₀.val + r.val * L : ℕ) : ℝ) / (M : ℝ))) =
            (q : ℝ) * ((t₀.val : ℝ) / (L : ℝ)) + ((q * r.val : ℤ) : ℝ) := by
          rw [hM_cast]; push_cast; field_simp
        rw [harg2, eCircle_add_int]
      rw [hdir, harg1, mul_comm]
    rw [hbij]
    have hM_inv : (M : ℝ)⁻¹ = (L : ℝ)⁻¹ * (((2 ^ d : ℕ) : ℝ))⁻¹ := by
      have hM_cast : (M : ℝ) = (L : ℝ) * ((2 ^ d : ℕ) : ℝ) := by exact_mod_cast hML
      rw [hM_cast, mul_inv]
    have hinner_le : ∀ t₀ : Fin L,
        (((2 ^ d : ℕ) : ℝ))⁻¹ *
          ∑ r : Fin (2 ^ d), ‖walshRieszSum c (((t₀.val : ℝ) / (L : ℝ) + (r.val : ℝ)) / ((2 ^ d : ℕ) : ℝ))‖ ≤
        (9 / 7 : ℝ) * (53 / 40 : ℝ) ^ d := by
      intro t₀
      have hsub := subset_riesz_shifted_dyadic_L1_le (m := d) (q := 1) (le_refl 1)
        Finset.univ c ((t₀.val : ℝ) / (L : ℝ))
      simp only [Finset.card_univ, Fintype.card_fin] at hsub
      have hsum_eq :
          (((2 ^ d : ℕ) : ℝ))⁻¹ *
            ∑ r : Fin (2 ^ d), ‖walshRieszSum c (((t₀.val : ℝ) / (L : ℝ) + (r.val : ℝ)) / ((2 ^ d : ℕ) : ℝ))‖ =
          ((1 * 2 ^ d : ℕ) : ℝ)⁻¹ *
            ∑ r : Fin (1 * 2 ^ d), ‖subsetRieszProd Finset.univ c (((t₀.val : ℝ) / (L : ℝ) + (r.val : ℝ)) / ((1 * 2 ^ d : ℕ) : ℝ))‖ := by
        simp only [one_mul]
        congr 1
        refine Fintype.sum_equiv (finCongr (one_mul (2 ^ d)).symm) _ _ fun r => ?_
        rw [walshRieszSum_eq_subsetRieszProd_univ]; rfl
      rw [hsum_eq]
      exact hsub
    have hQ_le_L : Q ≤ 2 * H := by
      have hQ_le_H : Q ≤ H := by
        have h1 : Q * 2 ^ d ≤ H * 2 ^ d := by
          dsimp [H]; rwa [← pow_add, Nat.sub_add_cancel (by omega)]
        exact Nat.le_of_mul_le_mul_right h1 (by positivity)
      omega
    have hdir_le := discrete_dirichlet_even_grid_L1_le (H := H) (Q := Q)
      (Nat.one_le_pow _ _ (by omega)) hQ_le_L
    rw [← hL_eq] at hdir_le
    calc (M : ℝ)⁻¹ * ∑ t₀ : Fin L,
            ‖∑ q ∈ Finset.range Q, eCircle ((q : ℝ) * ((t₀.val : ℝ) / (L : ℝ)))‖ *
            ∑ r : Fin (2 ^ d), ‖walshRieszSum c (((t₀.val : ℝ) / (L : ℝ) + (r.val : ℝ)) / ((2 ^ d : ℕ) : ℝ))‖
        = (L : ℝ)⁻¹ * ∑ t₀ : Fin L,
            ‖∑ q ∈ Finset.range Q, eCircle ((q : ℝ) * ((t₀.val : ℝ) / (L : ℝ)))‖ *
            ((((2 ^ d : ℕ) : ℝ))⁻¹ *
              ∑ r : Fin (2 ^ d), ‖walshRieszSum c (((t₀.val : ℝ) / (L : ℝ) + (r.val : ℝ)) / ((2 ^ d : ℕ) : ℝ))‖) := by
          rw [hM_inv, mul_assoc, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun t₀ _ => by ring
      _ ≤ (L : ℝ)⁻¹ * ∑ t₀ : Fin L,
            ‖∑ q ∈ Finset.range Q, eCircle ((q : ℝ) * ((t₀.val : ℝ) / (L : ℝ)))‖ *
            ((9 / 7 : ℝ) * (53 / 40 : ℝ) ^ d) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t₀ _ => ?_) (by positivity)
          exact mul_le_mul_of_nonneg_left (hinner_le t₀) (norm_nonneg _)
      _ = ((9 / 7 : ℝ) * (53 / 40 : ℝ) ^ d) *
            ((L : ℝ)⁻¹ * ∑ t₀ : Fin L, ‖∑ q ∈ Finset.range Q, eCircle ((q : ℝ) * ((t₀.val : ℝ) / (L : ℝ)))‖) := by
          rw [← Finset.sum_mul]; ring
      _ ≤ ((9 / 7 : ℝ) * (53 / 40 : ℝ) ^ d) * ((2 / Real.pi) * Real.log (L : ℝ) + 2) :=
          mul_le_mul_of_nonneg_left hdir_le (by positivity)
  have hKnn : 0 ≤ 3 + 4 * (1 - (p : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ)) := by
    have : (p : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ) ≤ 1 :=
      (div_le_one (Nat.cast_pos.mpr (by positivity))).mpr (by exact_mod_cast hhi.le)
    linarith
  exact htr.trans (mul_le_mul_of_nonneg_left hgrid_le hKnn)

/-- Every function in `affSubspace N` is of the form `x ↦ c + ℓ (boolVecToZ2 N x)`. -/
lemma mem_affSubspace_iff_affine {N : ℕ} {w : (Fin N → Bool) → ZMod 2} (hw : w ∈ affSubspace N) :
    ∃ (c : ZMod 2) (ℓ : (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2),
      ∀ x : Fin N → Bool, w x = c + ℓ (boolVecToZ2 N x) := by
  let Aff : Submodule (ZMod 2) ((Fin N → Bool) → ZMod 2) :=
    { carrier := {f | ∃ (c : ZMod 2) (ℓ : (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2),
        ∀ x, f x = c + ℓ (boolVecToZ2 N x)}
      zero_mem' := ⟨0, 0, fun _ => by simp⟩
      add_mem' := by
        rintro _ _ ⟨c₁, ℓ₁, h₁⟩ ⟨c₂, ℓ₂, h₂⟩
        refine ⟨c₁ + c₂, ℓ₁ + ℓ₂, fun x => ?_⟩
        simp only [Pi.add_apply, LinearMap.add_apply, h₁ x, h₂ x]; ring
      smul_mem' := by
        rintro r _ ⟨c, ℓ, h⟩
        refine ⟨r * c, r • ℓ, fun x => ?_⟩
        simp only [Pi.smul_apply, smul_eq_mul, LinearMap.smul_apply, h x]; ring }
  have hle : affSubspace N ≤ Aff := by
    unfold affSubspace
    rw [Submodule.span_le]
    rintro f (rfl | ⟨i, rfl⟩)
    · exact ⟨1, 0, fun _ => by simp⟩
    · exact ⟨0, LinearMap.proj i, fun x => by simp [boolVecToZ2]⟩
  exact hle hw

/-- **Universal Cofactor-1 Multi-Output `k ↦ x_{0..d-1}(kG)` Uniform Walsh-Bias & Bias-Sharing Bridge:**
for EVERY nonzero `c : Fin d → ZMod 2` and EVERY affine function `w_aff ∈ affSubspace m`,
bounds `|∑_k chi((linComb c F + w_aff) k)| ≤ 1 + (Q*2^d - p) + 3 √p L1n * (gL1 + (Q*2^d - p))`,
simultaneously yielding BOTH `hFindep` AND `HasBiasBound` for `sharing_mcCircuit_ge_d_add_m`! -/
theorem cofactor_one_low_d_block_walsh_le
    {p n m d Q : ℕ} [hp : Fact p.Prime] [hn : Fact n.Prime] (hp5 : 5 ≤ p)
    (a b : ZMod p) (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (G : (shortWeierstrass a b).toAffine.Point) (hG_ne : G ≠ 0) (hnG : n • G = 0)
    (hle : p + 1 ≤ 2 * n) (hsq : 4 * p < (2 * n - (p + 1)) ^ 2)
    (hdm : d ≤ m)
    (hlo : 2 ^ m < p) (hhi : p < 2 ^ (m + 1)) (h2mn : 2 ^ m < n)
    (hpQ : p ≤ Q * 2 ^ d) (hQ_le : Q * 2 ^ d ≤ 2 ^ (m + 1))
    {L1n gL1 : ℝ} (hL1n_nn : 0 ≤ L1n)
    (hL1n : ∀ u : Fin m → Bool, (n : ℝ)⁻¹ * ∑ α : Fin n, ‖walshRieszSum u ((α.val : ℝ) / (n : ℝ))‖ ≤ L1n)
    (hgL1 : (3 + 4 * (1 - (p : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ))) *
      ((9 / 7 : ℝ) * (53 / 40 : ℝ) ^ d *
        ((2 / Real.pi) * Real.log ((2 ^ (m + 2 - d) : ℕ) : ℝ) + 2)) ≤ gL1)
    (c : Fin d → ZMod 2) (hc : c ≠ 0)
    (w_aff : (Fin m → Bool) → ZMod 2) (hw_aff : w_aff ∈ affSubspace m) :
    let F : (Fin m → Bool) → Fin d → Bool := fun k i =>
      decide (((affPointX (bitDecode k • G)).val / 2 ^ i.val) % 2 = 1)
    |∑ k : Fin m → Bool,
        (chi ((linComb c (fun i x => boolToZ2 (F x i)) + w_aff) k) : ℝ)| ≤
      1 + ((Q * 2 ^ d - p : ℕ) : ℝ) +
        3 * Real.sqrt (p : ℝ) * L1n * (gL1 + ((Q * 2 ^ d - p : ℕ) : ℝ)) := by
  intro F
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : NeZero n := ⟨hn.out.ne_zero⟩
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  -- Extract affine form `w_aff k = b₀ + bitInner u k`
  obtain ⟨b₀, ℓ, hℓ⟩ := mem_affSubspace_iff_affine hw_aff
  let u : Fin m → Bool := fun j => z2ToBool (ℓ (Pi.single j 1))
  have hℓ_eq : ∀ k : Fin m → Bool, ℓ (boolVecToZ2 m k) = bitInner u k := by
    intro k
    have hdecomp : boolVecToZ2 m k = ∑ j : Fin m, boolToZ2 (k j) • Pi.single j (1 : ZMod 2) := by
      funext j
      simp [boolVecToZ2, Pi.single_apply]
    rw [hdecomp, map_sum]
    unfold bitInner
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
    simp [u]
  let c_bool : Fin d → Bool := fun i => z2ToBool (c i)
  have hc_bool : c_bool ≠ fun _ => false := by
    intro h0; apply hc; funext i
    have hi := congrFun h0 i
    dsimp [c_bool] at hi
    have h1 := congrArg boolToZ2 hi
    rw [boolToZ2_z2ToBool] at h1
    exact h1
  let g_nat : ℕ → ℝ := fun x =>
    z2SignR (∑ i : Fin d, boolToZ2 (c_bool i) * boolToZ2 (decide ((x / 2 ^ i.val) % 2 = 1)))
  have hchi_eq : ∀ b : ZMod 2, (chi b : ℝ) = z2SignR b := fun b => by
    unfold chi z2SignR; split_ifs <;> norm_num
  have hsum_abs :
      |∑ k : Fin m → Bool,
          (chi ((linComb c (fun i x => boolToZ2 (F x i)) + w_aff) k) : ℝ)| =
      |∑ k : Fin m → Bool, z2SignR (bitInner u k) * g_nat (affPointX (bitDecode k • G)).val| := by
    have hfac : ∀ k : Fin m → Bool,
        (chi ((linComb c (fun i x => boolToZ2 (F x i)) + w_aff) k) : ℝ) =
        z2SignR b₀ * (z2SignR (bitInner u k) * g_nat (affPointX (bitDecode k • G)).val) := by
      intro k
      rw [hchi_eq, Pi.add_apply, hℓ k, hℓ_eq k, linComb_apply]
      have hlin : (∑ i : Fin d, c i * boolToZ2 (F k i)) =
          ∑ i : Fin d, boolToZ2 (c_bool i) *
            boolToZ2 (decide (((affPointX (bitDecode k • G)).val / 2 ^ i.val) % 2 = 1)) :=
        Finset.sum_congr rfl fun i _ => by simp [c_bool, F]
      rw [hlin, z2SignR_add, z2SignR_add]
      dsimp only [g_nat]; ring
    simp_rw [hfac, ← Finset.mul_sum, abs_mul, abs_z2SignR, one_mul]
  rw [hsum_abs]
  set k0 : Fin m → Bool := fun _ => false
  set S_idx : Finset (Fin m → Bool) := Finset.univ.erase k0
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k0)]
  have hk0_le : |z2SignR (bitInner u k0) * g_nat (affPointX (bitDecode k0 • G)).val| ≤ 1 := by
    dsimp only [g_nat]; rw [abs_mul, abs_z2SignR, abs_z2SignR, one_mul]
  -- Discrete Fourier expansion of `f_mod(x) = g_nat x.val` on `ZMod p`
  let coeff : Fin p → ℂ := fun ξ =>
    ((p : ℝ) : ℂ)⁻¹ * ∑ x : ZMod p, (g_nat x.val : ℂ) * (ZMod.stdAddChar ((ξ.val : ZMod p) * x) : ℂ)
  have hinv : ∀ x : ZMod p,
      (g_nat x.val : ℂ) = ∑ ξ : Fin p, coeff ξ * (ZMod.stdAddChar (-(ξ.val : ZMod p) * x) : ℂ) := by
    intro x
    have h1 : (∑ ξ : Fin p, coeff ξ * (ZMod.stdAddChar (-(ξ.val : ZMod p) * x) : ℂ)) =
        ((p : ℝ) : ℂ)⁻¹ * ∑ y : ZMod p, (g_nat y.val : ℂ) *
          ∑ ξ : Fin p, (ZMod.stdAddChar ((ξ.val : ZMod p) * (y - x)) : ℂ) := by
      dsimp only [coeff]
      simp_rw [mul_assoc, ← Finset.mul_sum]
      congr 1
      calc (∑ ξ : Fin p, (∑ y : ZMod p, (g_nat y.val : ℂ) * (ZMod.stdAddChar ((ξ.val : ZMod p) * y) : ℂ)) *
              (ZMod.stdAddChar (-(ξ.val : ZMod p) * x) : ℂ))
          = ∑ ξ : Fin p, ∑ y : ZMod p, (g_nat y.val : ℂ) *
              (ZMod.stdAddChar ((ξ.val : ZMod p) * (y - x)) : ℂ) := by
            refine Finset.sum_congr rfl fun ξ _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [mul_assoc, ← AddChar.map_add_eq_mul]; congr 2; ring
        _ = ∑ y : ZMod p, (g_nat y.val : ℂ) * ∑ ξ : Fin p, (ZMod.stdAddChar ((ξ.val : ZMod p) * (y - x)) : ℂ) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
    rw [h1]
    have horth : ∀ y : ZMod p, (∑ ξ : Fin p, (ZMod.stdAddChar ((ξ.val : ZMod p) * (y - x)) : ℂ)) =
        if y = x then (p : ℂ) else 0 := by
      intro y
      rw [sum_stdAddChar_fin_mul_eq_ite]
      by_cases hy : y = x
      · subst hy; simp
      · rw [ite_eq_right (sub_ne_zero.mpr hy), ite_eq_right hy]
    simp_rw [horth]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hpC : ((p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp_pos.ne'
    rw [show (p : ℂ) = ((p : ℝ) : ℂ) by simp, ← mul_assoc, mul_comm (((p : ℝ) : ℂ)⁻¹),
      mul_assoc, inv_mul_cancel₀ hpC, mul_one]
  -- Split `∑_{x < p} = ∑_{x < Q*2^d} - ∑_{x ∈ [p, Q*2^d)}`
  have hcoeff_split : ∀ ξ : Fin p,
      coeff ξ = ((p : ℝ) : ℂ)⁻¹ *
        ((∑ x ∈ Finset.range (Q * 2 ^ d), (g_nat x : ℂ) * eCircle ((x : ℝ) * ((ξ.val : ℝ) / (p : ℝ)))) -
         (∑ x ∈ Finset.Ico p (Q * 2 ^ d), (g_nat x : ℂ) * eCircle ((x : ℝ) * ((ξ.val : ℝ) / (p : ℝ))))) := by
    intro ξ
    dsimp only [coeff]
    congr 1
    have hrange : (∑ x : ZMod p, (g_nat x.val : ℂ) * (ZMod.stdAddChar ((ξ.val : ZMod p) * x) : ℂ)) =
        ∑ x ∈ Finset.range p, (g_nat x : ℂ) * eCircle ((x : ℝ) * ((ξ.val : ℝ) / (p : ℝ))) := by
      refine Finset.sum_bij (fun (x : ZMod p) _ => x.val)
        (fun x _ => Finset.mem_range.mpr x.val_lt)
        (fun x₁ _ x₂ _ h => ZMod.val_injective p h)
        (fun x hx => ⟨(x : ZMod p), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hx)⟩)
        (fun x _ => ?_)
      congr 1
      rw [show (x.val : ℝ) * ((ξ.val : ℝ) / (p : ℝ)) = ((((ξ.val * x.val : ℕ) : ℤ) : ℝ) / (p : ℝ)) by
        push_cast; ring, eCircle_div_eq_stdAddChar]
      simp
    rw [hrange]
    have hadd := Finset.sum_range_add_sum_Ico
      (fun x => (g_nat x : ℂ) * eCircle ((x : ℝ) * ((ξ.val : ℝ) / (p : ℝ)))) hpQ
    linear_combination hadd
  -- DC mode bound: `‖coeff 0‖ ≤ (Q * 2^d - p) / p`
  have hc0 : ‖coeff ⟨0, hp.out.pos⟩‖ ≤ ((Q * 2 ^ d - p : ℕ) : ℝ) / (p : ℝ) := by
    rw [hcoeff_split ⟨0, hp.out.pos⟩]
    have hzero_block : (∑ x ∈ Finset.range (Q * 2 ^ d),
        (g_nat x : ℂ) * eCircle ((x : ℝ) * (((⟨0, hp.out.pos⟩ : Fin p).val : ℝ) / (p : ℝ)))) = 0 := by
      simp only [Nat.cast_zero, zero_div, mul_zero, eCircle_zero, mul_one]
      have hsplit : (∑ x ∈ Finset.range (Q * 2 ^ d), (g_nat x : ℂ)) =
          ∑ q ∈ Finset.range Q, ∑ r ∈ Finset.range (2 ^ d), (g_nat (q * 2 ^ d + r) : ℂ) := by
        rw [← Finset.sum_product']
        symm
        refine Finset.sum_bij (fun qr _ => qr.1 * 2 ^ d + qr.2)
          (fun qr hqr => by
            rcases Finset.mem_product.mp hqr with ⟨hq, hr⟩
            rw [Finset.mem_range] at hq hr ⊢
            have h1 : (qr.1 + 1) * 2 ^ d ≤ Q * 2 ^ d := Nat.mul_le_mul_right _ hq
            linarith)
          (fun qr₁ h₁ qr₂ h₂ heq => by
            rcases Finset.mem_product.mp h₁ with ⟨_, hr₁⟩
            rcases Finset.mem_product.mp h₂ with ⟨_, hr₂⟩
            rw [Finset.mem_range] at hr₁ hr₂
            have hq : qr₁.1 = qr₂.1 := by
              have := congrArg (· / 2 ^ d) heq
              rw [mul_comm qr₁.1 (2 ^ d), mul_comm qr₂.1 (2 ^ d),
                  Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hr₁, add_zero,
                  Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hr₂, add_zero] at this
              exact this
            have hr : qr₁.2 = qr₂.2 := by
              have := congrArg (· % 2 ^ d) heq
              rwa [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr₁,
                   Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr₂] at this
            exact Prod.ext hq hr)
          (fun x hx => by
            rw [Finset.mem_range] at hx
            refine ⟨(x / 2 ^ d, x % 2 ^ d), Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_,
              Finset.mem_range.mpr (Nat.mod_lt x (by positivity))⟩, ?_⟩
            · exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr hx
            · rw [mul_comm]; exact Nat.div_add_mod x (2 ^ d))
          (fun _ _ => rfl)
      rw [hsplit]
      refine Finset.sum_eq_zero fun q _ => ?_
      have hper : ∀ r : ℕ, g_nat (q * 2 ^ d + r) = g_nat r := by
        intro r; dsimp only [g_nat]; congr 1; refine Finset.sum_congr rfl fun i _ => ?_
        have hmod : ((q * 2 ^ d + r) / 2 ^ i.val) % 2 = (r / 2 ^ i.val) % 2 := by
          have hpow : 2 ^ d = 2 ^ (d - i.val) * 2 ^ i.val := by
            rw [← pow_add, Nat.sub_add_cancel i.isLt.le]
          have heven : 2 ∣ 2 ^ (d - i.val) := by
            obtain ⟨k, hk⟩ : ∃ k, d - i.val = k + 1 := ⟨d - i.val - 1, by omega⟩
            rw [hk, pow_succ]; exact dvd_mul_left 2 _
          rcases heven with ⟨s, hs⟩
          rw [hpow, ← mul_assoc, mul_comm (q * 2 ^ (d - i.val)), Nat.mul_add_div (by positivity), hs,
            show q * (2 * s) = 2 * (q * s) by ring, Nat.mul_add_mod]
        rw [hmod]
      simp_rw [hper]
      let e := Equiv.ofBijective _ (@bitDecode_bijective_fin d)
      rw [← Fin.sum_univ_eq_sum_range (fun r => (g_nat r : ℂ)) (2 ^ d)]
      have hsum_y : (∑ r : Fin (2 ^ d), (g_nat r.val : ℂ)) =
          ((∑ y : Fin d → Bool, z2SignR (bitInner c_bool y) : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        symm
        refine Fintype.sum_equiv e _ _ fun y => ?_
        have hev : (e y).val = bitDecode y := rfl
        rw [hev]; dsimp only [g_nat]; congr 2; unfold bitInner
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [bitDecode_div_two_pow_mod_two y i]; cases y i <;> simp
      rw [hsum_y, sum_z2SignR_bitInner_eq, ite_eq_right hc_bool, Complex.ofReal_zero]
    rw [hzero_block, zero_sub, norm_mul, norm_inv, norm_neg, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hp_pos, inv_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ hp_pos.le
    calc ‖∑ x ∈ Finset.Ico p (Q * 2 ^ d), (g_nat x : ℂ) * eCircle _‖
        ≤ ∑ x ∈ Finset.Ico p (Q * 2 ^ d), ‖(g_nat x : ℂ) * eCircle _‖ := norm_sum_le _ _
      _ = ((Q * 2 ^ d - p : ℕ) : ℝ) := by
          have h1 : ∀ x ∈ Finset.Ico p (Q * 2 ^ d),
              ‖(g_nat x : ℂ) * eCircle ((x : ℝ) * (((⟨0, hp.out.pos⟩ : Fin p).val : ℝ) / (p : ℝ)))‖ = 1 :=
            fun x _ => by dsimp only [g_nat]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_z2SignR, norm_eCircle, one_mul]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
  -- Total `L¹` norm of `coeff`: `∑ ξ : Fin p, ‖coeff ξ‖ ≤ gL1 + (Q * 2^d - p)`
  have hL1_coeff : ∑ ξ : Fin p, ‖coeff ξ‖ ≤ gL1 + ((Q * 2 ^ d - p : ℕ) : ℝ) := by
    have hterm : ∀ ξ : Fin p,
        ‖coeff ξ‖ ≤ (p : ℝ)⁻¹ * ‖∑ x ∈ Finset.range (Q * 2 ^ d), (g_nat x : ℂ) *
            eCircle ((x : ℝ) * ((ξ.val : ℝ) / (p : ℝ)))‖ +
          (p : ℝ)⁻¹ * ((Q * 2 ^ d - p : ℕ) : ℝ) := by
      intro ξ
      rw [hcoeff_split ξ, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp_pos]
      have htail : ‖∑ x ∈ Finset.Ico p (Q * 2 ^ d),
            (g_nat x : ℂ) * eCircle ((x : ℝ) * ((ξ.val : ℝ) / (p : ℝ)))‖ ≤ ((Q * 2 ^ d - p : ℕ) : ℝ) := by
        calc _ ≤ ∑ x ∈ Finset.Ico p (Q * 2 ^ d), ‖(g_nat x : ℂ) * eCircle ((x : ℝ) * ((ξ.val : ℝ) / (p : ℝ)))‖ :=
              norm_sum_le _ _
          _ = ((Q * 2 ^ d - p : ℕ) : ℝ) := by
              have h1 : ∀ x, ‖(g_nat x : ℂ) * eCircle ((x : ℝ) * ((ξ.val : ℝ) / (p : ℝ)))‖ = 1 :=
                fun x => by dsimp only [g_nat]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_z2SignR, norm_eCircle, one_mul]
              simp_rw [h1]; rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
      have hsub := norm_sub_le
        (∑ x ∈ Finset.range (Q * 2 ^ d), (g_nat x : ℂ) * eCircle ((x : ℝ) * ((ξ.val : ℝ) / (p : ℝ))))
        (∑ x ∈ Finset.Ico p (Q * 2 ^ d), (g_nat x : ℂ) * eCircle ((x : ℝ) * ((ξ.val : ℝ) / (p : ℝ))))
      nlinarith [inv_nonneg.mpr hp_pos.le]
    have hfacL1 := (low_d_block_factorized_L1_le hdm hlo hhi hQ_le c_bool).trans hgL1
    calc ∑ ξ : Fin p, ‖coeff ξ‖
        ≤ ∑ ξ : Fin p, ((p : ℝ)⁻¹ * ‖∑ x ∈ Finset.range (Q * 2 ^ d), (g_nat x : ℂ) *
            eCircle ((x : ℝ) * ((ξ.val : ℝ) / (p : ℝ)))‖ +
          (p : ℝ)⁻¹ * ((Q * 2 ^ d - p : ℕ) : ℝ)) := Finset.sum_le_sum fun ξ _ => hterm ξ
      _ = ((p : ℝ)⁻¹ * ∑ ξ : Fin p, ‖∑ x ∈ Finset.range (Q * 2 ^ d), (g_nat x : ℂ) *
            eCircle ((x : ℝ) * ((ξ.val : ℝ) / (p : ℝ)))‖) +
          ((p : ℝ) * ((p : ℝ)⁻¹ * ((Q * 2 ^ d - p : ℕ) : ℝ))) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      _ ≤ gL1 + ((Q * 2 ^ d - p : ℕ) : ℝ) := by
          rw [← mul_assoc, mul_inv_cancel₀ hp_pos.ne', one_mul]
          linarith
  -- Bound the non-zero scalar sum via Fourier swap + `cofactor_one_elliptic_walsh_k_twist_le`
  have hS_bound : |∑ k ∈ S_idx, z2SignR (bitInner u k) * g_nat (affPointX (bitDecode k • G)).val| ≤
      ((Q * 2 ^ d - p : ℕ) : ℝ) + 3 * Real.sqrt (p : ℝ) * L1n * (gL1 + ((Q * 2 ^ d - p : ℕ) : ℝ)) := by
    have hnorm : |∑ k ∈ S_idx, z2SignR (bitInner u k) * g_nat (affPointX (bitDecode k • G)).val| =
        ‖((∑ k ∈ S_idx, z2SignR (bitInner u k) * g_nat (affPointX (bitDecode k • G)).val : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm]
    have hswap : ((∑ k ∈ S_idx, z2SignR (bitInner u k) * g_nat (affPointX (bitDecode k • G)).val : ℝ) : ℂ) =
        ∑ ξ : Fin p, coeff ξ * ∑ k ∈ S_idx, (z2SignR (bitInner u k) : ℂ) *
          (ZMod.stdAddChar (-(ξ.val : ZMod p) * affPointX (bitDecode k • G)) : ℂ) := by
      rw [Complex.ofReal_sum]
      calc (∑ k ∈ S_idx, ((z2SignR (bitInner u k) * g_nat (affPointX (bitDecode k • G)).val : ℝ) : ℂ))
          = ∑ k ∈ S_idx, ∑ ξ : Fin p, coeff ξ * ((z2SignR (bitInner u k) : ℂ) *
              (ZMod.stdAddChar (-(ξ.val : ZMod p) * affPointX (bitDecode k • G)) : ℂ)) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Complex.ofReal_mul, hinv (affPointX (bitDecode k • G)), Finset.mul_sum]
            refine Finset.sum_congr rfl fun ξ _ => by ring
        _ = ∑ ξ : Fin p, coeff ξ * ∑ k ∈ S_idx, (z2SignR (bitInner u k) : ℂ) *
              (ZMod.stdAddChar (-(ξ.val : ZMod p) * affPointX (bitDecode k • G)) : ℂ) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ξ _ => (Finset.mul_sum _ _ _).symm
    rw [hswap, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hp.out.pos⟩ : Fin p))]
    have h0_term : ‖coeff ⟨0, hp.out.pos⟩ * ∑ k ∈ S_idx, (z2SignR (bitInner u k) : ℂ) *
          (ZMod.stdAddChar (-((⟨0, hp.out.pos⟩ : Fin p).val : ZMod p) * affPointX (bitDecode k • G)) : ℂ)‖ ≤
        ((Q * 2 ^ d - p : ℕ) : ℝ) := by
      rw [norm_mul]
      have hcard_le : ‖∑ k ∈ S_idx, (z2SignR (bitInner u k) : ℂ) *
            (ZMod.stdAddChar (-((⟨0, hp.out.pos⟩ : Fin p).val : ZMod p) * affPointX (bitDecode k • G)) : ℂ)‖ ≤
          (p : ℝ) := by
        calc _ ≤ ∑ k ∈ S_idx, ‖(z2SignR (bitInner u k) : ℂ) *
                (ZMod.stdAddChar (-((⟨0, hp.out.pos⟩ : Fin p).val : ZMod p) * affPointX (bitDecode k • G)) : ℂ)‖ :=
              norm_sum_le _ _
          _ = (S_idx.card : ℝ) := by simp [Complex.norm_real, Real.norm_eq_abs, abs_z2SignR]
          _ ≤ ((2 ^ m : ℕ) : ℝ) := by
              have : S_idx.card ≤ Fintype.card (Fin m → Bool) := Finset.card_le_univ _
              rw [Fintype.card_pi] at this; simp at this; exact_mod_cast this
          _ ≤ (p : ℝ) := by exact_mod_cast hlo.le
      calc ‖coeff ⟨0, hp.out.pos⟩‖ * ‖_‖
          ≤ (((Q * 2 ^ d - p : ℕ) : ℝ) / (p : ℝ)) * (p : ℝ) :=
            mul_le_mul hc0 hcard_le (norm_nonneg _) (by positivity)
        _ = ((Q * 2 ^ d - p : ℕ) : ℝ) := div_mul_cancel₀ _ hp_pos.ne'
    have hrest_term : ‖∑ ξ ∈ Finset.univ.erase (⟨0, hp.out.pos⟩ : Fin p),
          coeff ξ * ∑ k ∈ S_idx, (z2SignR (bitInner u k) : ℂ) *
            (ZMod.stdAddChar (-(ξ.val : ZMod p) * affPointX (bitDecode k • G)) : ℂ)‖ ≤
        3 * Real.sqrt (p : ℝ) * L1n * (gL1 + ((Q * 2 ^ d - p : ℕ) : ℝ)) := by
      calc _ ≤ ∑ ξ ∈ Finset.univ.erase (⟨0, hp.out.pos⟩ : Fin p),
              ‖coeff ξ * ∑ k ∈ S_idx, (z2SignR (bitInner u k) : ℂ) *
                (ZMod.stdAddChar (-(ξ.val : ZMod p) * affPointX (bitDecode k • G)) : ℂ)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ ξ ∈ Finset.univ.erase (⟨0, hp.out.pos⟩ : Fin p),
              ‖coeff ξ‖ * (3 * Real.sqrt (p : ℝ) * L1n) := by
            refine Finset.sum_le_sum fun ξ hξ => ?_
            rw [norm_mul]
            have hξne : -(ξ.val : ZMod p) ≠ 0 := by
              intro h0
              have h0' : (ξ.val : ZMod p) = 0 := neg_eq_zero.mp h0
              have hval0 : ξ.val = 0 := by
                have := (ZMod.natCast_eq_zero_iff ξ.val p).mp h0'
                exact Nat.eq_zero_of_dvd_of_lt this ξ.isLt
              exact (Finset.mem_erase.mp hξ).1 (Fin.ext hval0)
            have htw := cofactor_one_elliptic_walsh_k_twist_le hp5 a b hΔ G hG_ne hnG hle hsq
              h2mn hL1n hξne u
            exact mul_le_mul_of_nonneg_left htw (norm_nonneg _)
        _ = (3 * Real.sqrt (p : ℝ) * L1n) *
              ∑ ξ ∈ Finset.univ.erase (⟨0, hp.out.pos⟩ : Fin p), ‖coeff ξ‖ := by
            rw [← Finset.sum_mul, mul_comm]
        _ ≤ (3 * Real.sqrt (p : ℝ) * L1n) * (∑ ξ : Fin p, ‖coeff ξ‖) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => norm_nonneg _)
        _ ≤ (3 * Real.sqrt (p : ℝ) * L1n) * (gL1 + ((Q * 2 ^ d - p : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hL1_coeff (by positivity)
    exact (norm_add_le _ _).trans (add_le_add h0_term hrest_term)
  have htri := abs_add_le (z2SignR (bitInner u k0) * g_nat (affPointX (bitDecode k0 • G)).val)
    (∑ k ∈ S_idx, z2SignR (bitInner u k) * g_nat (affPointX (bitDecode k • G)).val)
  linarith

/-- Clean bridge from uniform Walsh bound `E ≤ 2^m / 2^{m_bias}` (`m_bias ≥ 1`) to BOTH
`hFindep` AND `HasBiasBound`, directly feeding `sharing_mcCircuit_ge_d_add_m`
and `sharing_b2Circuit_nl_ge_d_add_m`! -/
lemma track25_indep_and_bias_of_walsh_le {m d m_bias : ℕ} (hmb : 1 ≤ m_bias)
    (F : (Fin m → Bool) → Fin d → Bool)
    (hW : ∀ (c : Fin d → ZMod 2), c ≠ 0 →
      ∀ (w_aff : (Fin m → Bool) → ZMod 2), w_aff ∈ affSubspace m →
        |∑ k : Fin m → Bool,
            (chi ((linComb c (fun i x => boolToZ2 (F x i)) + w_aff) k) : ℝ)| ≤
          ((2 ^ m : ℕ) : ℝ) * (((2 : ℝ) ^ m_bias)⁻¹)) :
    (∀ c : Fin d → ZMod 2, linComb c (fun i x => boolToZ2 (F x i)) ∈ affSubspace m → c = 0) ∧
    HasBiasBound (affSubspace m)
      (affSubspace m ⊔
        Submodule.span (ZMod 2) (Set.range fun i : Fin d => fun x => boolToZ2 (F x i))) m_bias := by
  constructor
  · intro c hc_aff
    by_contra hc_ne
    have hbound := hW c hc_ne (linComb c (fun i x => boolToZ2 (F x i))) hc_aff
    have hzero : ∀ k : Fin m → Bool,
        (linComb c (fun i x => boolToZ2 (F x i)) +
          linComb c (fun i x => boolToZ2 (F x i))) k = 0 := fun k => by
      simp only [Pi.add_apply, z2_add_self]
    simp_rw [hzero, chi_zero, Rat.cast_one] at hbound
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi] at hbound
    simp only [Fintype.card_bool, Finset.prod_const, Finset.card_fin, nsmul_eq_mul, mul_one,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 ^ m : ℕ))] at hbound
    have h2pos : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := Nat.cast_pos.mpr (by positivity)
    have hinv_lt : ((2 : ℝ) ^ m_bias)⁻¹ < 1 := by
      have hge2 : (2 : ℝ) ≤ (2 : ℝ) ^ m_bias := by
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
          _ ≤ (2 : ℝ) ^ m_bias := pow_le_pow_right₀ (by norm_num) hmb
      exact inv_lt_one_of_one_lt₀ (by linarith)
    nlinarith
  · intro w hw_sup hw_not
    rcases Submodule.mem_sup.mp hw_sup with ⟨w_aff, hw_aff, w_sp, hw_sp, rfl⟩
    rcases Finsupp.mem_span_range_iff_exists_finsupp.mp hw_sp with ⟨c_fs, hc_fs⟩
    let c : Fin d → ZMod 2 := fun i => c_fs i
    have hw_sp_eq : w_sp = linComb c (fun i x => boolToZ2 (F x i)) := by
      rw [← hc_fs, Finsupp.sum_fintype _ _ (fun _ => by simp)]
      rfl
    have hc_ne : c ≠ 0 := by
      intro hc0
      apply hw_not
      have hw0 : w_sp = 0 := by rw [hw_sp_eq, hc0, linComb_zero]
      rwa [hw0, add_zero]
    have hbound := hW c hc_ne w_aff hw_aff
    have hw_eq : w_aff + w_sp = linComb c (fun i x => boolToZ2 (F x i)) + w_aff := by
      rw [hw_sp_eq, add_comm]
    rw [hw_eq]
    have hcard : Fintype.card (Fin m → Bool) = 2 ^ m := by
      rw [Fintype.card_pi]; simp
    rw [hcard]
    have hR : ((|∑ x : Fin m → Bool, chi ((linComb c (fun i x => boolToZ2 (F x i)) + w_aff) x)| : ℚ) : ℝ) ≤
        ((((2 ^ m : ℕ) : ℚ) * ((2 : ℚ) ^ m_bias)⁻¹ : ℚ) : ℝ) := by
      push_cast
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using hbound
    exact_mod_cast hR

lemma K_full_le_of_gap {m q : ℕ} (hq : q < 2 ^ (m + 1))
    (hgap : 800000 * (2 ^ (m + 1) - q) ≤ 2 ^ (m + 1)) :
    3 + 4 * (1 - (q : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ)) ≤ 3000005 / 1000000 := by
  have h2pos : (0 : ℝ) < ((2 ^ (m + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (by positivity)
  have hgapR : 800000 * (((2 ^ (m + 1) : ℕ) : ℝ) - (q : ℝ)) ≤ ((2 ^ (m + 1) : ℕ) : ℝ) := by
    have hcast : ((800000 * (2 ^ (m + 1) - q) : ℕ) : ℝ) ≤ ((2 ^ (m + 1) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hgap
    rw [Nat.cast_mul, Nat.cast_sub hq.le] at hcast
    simpa using hcast
  have h1 : 1 - (q : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ) ≤ 1 / 800000 := by
    rw [show 1 - (q : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ) =
        (((2 ^ (m + 1) : ℕ) : ℝ) - (q : ℝ)) / ((2 ^ (m + 1) : ℕ) : ℝ) by field_simp]
    rw [div_le_div_iff₀ h2pos (by norm_num)]
    linarith
  linarith

lemma pow_53_40_22_le :
    (53 / 40 : ℝ) ^ 22 ≤ (141018 / 100000 : ℝ) * (53 / 40 : ℝ) ^ 6 * (2 : ℝ) ^ 6 := by
  rw [show (53 / 40 : ℝ) ^ 22 = (53 / 40 : ℝ) ^ 16 * (53 / 40 : ℝ) ^ 6 by rw [← pow_add]]
  calc (53 / 40 : ℝ) ^ 16 * (53 / 40 : ℝ) ^ 6
      ≤ ((141018 / 100000 : ℝ) * 2 ^ 6) * (53 / 40 : ℝ) ^ 6 :=
        mul_le_mul_of_nonneg_right pow_53_40_16_le (by positivity)
    _ = (141018 / 100000 : ℝ) * (53 / 40 : ℝ) ^ 6 * (2 : ℝ) ^ 6 := by ring

lemma pow_53_40_81_le :
    (53 / 40 : ℝ) ^ 81 ≤ (5577 / 1000 : ℝ) * (53 / 40 : ℝ) * (2 : ℝ) ^ 30 := by
  have h5 : (141018 / 100000 : ℝ) ^ 5 ≤ 5577 / 1000 := by norm_num
  rw [show (53 / 40 : ℝ) ^ 81 = ((53 / 40 : ℝ) ^ 16) ^ 5 * (53 / 40 : ℝ) by
    rw [← pow_mul, ← pow_succ]]
  calc ((53 / 40 : ℝ) ^ 16) ^ 5 * (53 / 40 : ℝ)
      ≤ ((141018 / 100000 : ℝ) * 2 ^ 6) ^ 5 * (53 / 40 : ℝ) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) pow_53_40_16_le 5) (by positivity)
    _ = (141018 / 100000 : ℝ) ^ 5 * (53 / 40 : ℝ) * (2 : ℝ) ^ 30 := by
        rw [mul_pow, ← pow_mul]; ring
    _ ≤ (5577 / 1000 : ℝ) * (53 / 40 : ℝ) * (2 : ℝ) ^ 30 := by gcongr



lemma secp256k1_smul_low22_indep_and_bias :
    (∀ c : Fin 22 → ZMod 2,
      linComb c (fun i x => boolToZ2 (secp256k1SmulLow22 x i)) ∈ affSubspace 255 → c = 0) ∧
    HasBiasBound (affSubspace 255)
      (affSubspace 255 ⊔
        Submodule.span (ZMod 2) (Set.range fun i : Fin 22 => fun x => boolToZ2 (secp256k1SmulLow22 x i))) 3 := by
  refine track25_indep_and_bias_of_walsh_le (by omega) secp256k1SmulLow22 fun c hc w_aff hw_aff => ?_
  set Q : ℕ := 2 ^ 234 - 2 ^ 10
  have hQ_eq : Q * 2 ^ 22 = secp256k1_p + 977 := by decide
  have hQ_le : Q * 2 ^ 22 ≤ 2 ^ 256 := by decide
  have hlog : (2 / Real.pi) * Real.log ((2 ^ (255 + 2 - 22) : ℕ) : ℝ) + 2 ≤ 106 := by
    have hlog2 : Real.log ((2 ^ 235 : ℕ) : ℝ) = 235 * Real.log 2 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]; norm_num
    have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
    have hinv : 2 / Real.pi ≤ 2 / 3.14 := by
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi.le
    rw [show 255 + 2 - 22 = 235 by rfl, hlog2]
    have hl2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    have hl2_nn : 0 ≤ 235 * Real.log 2 := by positivity
    calc (2 / Real.pi) * (235 * Real.log 2) + 2
        ≤ (2 / 3.14) * (235 * Real.log 2) + 2 := by
          linarith [mul_le_mul_of_nonneg_right hinv hl2_nn]
      _ ≤ (2 / 3.14) * (235 * 0.6931471808) + 2 := by linarith
      _ ≤ 106 := by norm_num
  have hgL1 : (3 + 4 * (1 - (secp256k1_p : ℝ) / ((2 ^ 256 : ℕ) : ℝ))) *
      ((9 / 7 : ℝ) * (53 / 40 : ℝ) ^ 22 *
        ((2 / Real.pi) * Real.log ((2 ^ (255 + 2 - 22) : ℕ) : ℝ) + 2)) ≤ 200000 := by
    have hK := K_full_le_of_gap secp_p_nat_bounds.2.2.1 secp_p_nat_bounds.2.2.2.1
    have hp22 := pow_53_40_22_le
    calc _ ≤ (3000005 / 1000000 : ℝ) *
            ((9 / 7 : ℝ) * ((141018 / 100000 : ℝ) * (53 / 40 : ℝ) ^ 6 * (2 : ℝ) ^ 6) * 106) := by
          gcongr
      _ ≤ 200000 := by norm_num
  have hw := cofactor_one_low_d_block_walsh_le (p := secp256k1_p) (n := secp256k1_n) (m := 255)
    (d := 22) (Q := Q) secp_p_nat_bounds.1 (0 : ZMod secp256k1_p) 7 secp256k1_curve_Δ_ne_zero
    secp256k1_G secp256k1_G_ne_zero secp256k1_n_nsmul_G
    secp_n_nat_bounds.2.2.2.2.1 secp_n_nat_bounds.2.2.2.2.2
    (by omega) secp_p_nat_bounds.2.1 secp_p_nat_bounds.2.2.1 secp_n_nat_bounds.2.1
    (by omega) hQ_le (by unfold secpL1Bound; positivity) secp_n_walsh_L1_le hgL1 c hc w_aff hw_aff
  have hsub : Q * 2 ^ 22 - secp256k1_p = 977 := by omega
  dsimp only at hw
  rw [hsub] at hw
  have hmul := sqrt_secp_mul_L1_le
  have htail : (1 : ℝ) + ((977 : ℕ) : ℝ) ≤ (2 : ℝ) ^ 232 := by
    have h10 : (2 : ℝ) ^ 10 ≤ (2 : ℝ) ^ 232 := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith [show (1 : ℝ) + ((977 : ℕ) : ℝ) ≤ (2 : ℝ) ^ 10 by norm_num]
  have hnum : 3 * secpC * (200000 + 977) + 1 ≤ (2 : ℝ) ^ 20 := by unfold secpC; norm_num
  calc _ ≤ 1 + ((977 : ℕ) : ℝ) + 3 * Real.sqrt (secp256k1_p : ℝ) * secpL1Bound * (200000 + ((977 : ℕ) : ℝ)) := hw
    _ ≤ (2 : ℝ) ^ 232 + 3 * (secpC * (2 : ℝ) ^ 232) * (200000 + 977) := by
        have hmul2 : 3 * Real.sqrt (secp256k1_p : ℝ) * secpL1Bound * (200000 + ((977 : ℕ) : ℝ)) ≤
            3 * (secpC * (2 : ℝ) ^ 232) * (200000 + 977) := by
          have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmul (by norm_num : (0 : ℝ) ≤ 3))
            (by norm_num : (0 : ℝ) ≤ 200000 + 977)
          simpa only [mul_assoc, Nat.cast_ofNat] using h1
        exact add_le_add htail hmul2
    _ = (3 * secpC * (200000 + 977) + 1) * (2 : ℝ) ^ 232 := by set P := (2 : ℝ) ^ 232; ring
    _ ≤ (2 : ℝ) ^ 20 * (2 : ℝ) ^ 232 := mul_le_mul_of_nonneg_right hnum (by positivity)
    _ = ((2 ^ 255 : ℕ) : ℝ) * (((2 : ℝ) ^ 3)⁻¹) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_add,
          show (2 : ℝ) ^ 255 = (2 : ℝ) ^ 252 * (2 : ℝ) ^ 3 by rw [← pow_add],
          mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]

/-- **[FLAGSHIP A2.2a — Bitcoin `secp256k1` Truncated Multi-Output `k ↦ x_{0..21}(kG)` `MC ≥ 25`]:**
Wired directly into `sharing_mcCircuit_ge_d_add_m` (`d = 22, m_bias = 3`). -/
theorem secp256k1_smul_low22_mc_ge_25 (C : MCCircuit 255 22)
    (hC : C.computes secp256k1SmulLow22) :
    25 ≤ C.mcSize :=
  sharing_mcCircuit_ge_d_add_m (by omega) (by omega)
    secp256k1_smul_low22_indep_and_bias.1 secp256k1_smul_low22_indep_and_bias.2 C hC

/-- **[FLAGSHIP A2.2b — Bitcoin `secp256k1` Truncated Multi-Output `k ↦ x_{0..21}(kG)` Full-`B₂` `C_{B₂}^{nl} ≥ 25`]:** -/
theorem secp256k1_smul_low22_b2_nl_ge_25 (C : B2Circuit 255 22)
    (hC : C.computes secp256k1SmulLow22) :
    25 ≤ C.nonlinearGateCount :=
  sharing_b2Circuit_nl_ge_d_add_m (by omega) (by omega)
    secp256k1_smul_low22_indep_and_bias.1 secp256k1_smul_low22_indep_and_bias.2 C hC

lemma p521_smul_low81_indep_and_bias :
    (∀ c : Fin 81 → ZMod 2,
      linComb c (fun i x => boolToZ2 (p521SmulLow81 x i)) ∈ affSubspace 520 → c = 0) ∧
    HasBiasBound (affSubspace 520)
      (affSubspace 520 ⊔
        Submodule.span (ZMod 2) (Set.range fun i : Fin 81 => fun x => boolToZ2 (p521SmulLow81 x i))) 3 := by
  refine track25_indep_and_bias_of_walsh_le (by omega) p521SmulLow81 fun c hc w_aff hw_aff => ?_
  set Q : ℕ := 2 ^ 440
  have hQ_eq : Q * 2 ^ 81 = p521_p + 1 := by decide
  have hQ_le : Q * 2 ^ 81 ≤ 2 ^ 521 := by decide
  have hlog : (2 / Real.pi) * Real.log ((2 ^ (520 + 2 - 81) : ℕ) : ℝ) + 2 ≤ 197 := by
    have hlog2 : Real.log ((2 ^ 441 : ℕ) : ℝ) = 441 * Real.log 2 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]; norm_num
    have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
    have hinv : 2 / Real.pi ≤ 2 / 3.14 := by
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi.le
    rw [show 520 + 2 - 81 = 441 by rfl, hlog2]
    have hl2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    have hl2_nn : 0 ≤ 441 * Real.log 2 := by positivity
    calc (2 / Real.pi) * (441 * Real.log 2) + 2
        ≤ (2 / 3.14) * (441 * Real.log 2) + 2 := by
          linarith [mul_le_mul_of_nonneg_right hinv hl2_nn]
      _ ≤ (2 / 3.14) * (441 * 0.6931471808) + 2 := by linarith
      _ ≤ 197 := by norm_num
  set gL1_val : ℝ := (3000005 / 1000000 : ℝ) * ((9 / 7 : ℝ) * ((5577 / 1000 : ℝ) * (53 / 40 : ℝ) * (2 : ℝ) ^ 30) * 197)
  have hgL1 : (3 + 4 * (1 - (p521_p : ℝ) / ((2 ^ 521 : ℕ) : ℝ))) *
      ((9 / 7 : ℝ) * (53 / 40 : ℝ) ^ 81 *
        ((2 / Real.pi) * Real.log ((2 ^ (520 + 2 - 81) : ℕ) : ℝ) + 2)) ≤ gL1_val := by
    have hK := K_full_le_of_gap p521_p_nat_bounds.2.2.1 p521_p_nat_bounds.2.2.2.1
    have hp81 := pow_53_40_81_le
    dsimp only [gL1_val]
    gcongr
  have hw := cofactor_one_low_d_block_walsh_le (p := p521_p) (n := p521_n) (m := 520)
    (d := 81) (Q := Q) p521_p_nat_bounds.1 (-3 : ZMod p521_p) (p521_b : ZMod p521_p)
    p521_curve_Δ_ne_zero p521_G p521_G_ne_zero p521_n_nsmul_G
    p521_n_nat_bounds.2.2.2.2.1 p521_n_nat_bounds.2.2.2.2.2
    (by omega) p521_p_nat_bounds.2.1 p521_p_nat_bounds.2.2.1 p521_n_nat_bounds.2.1
    (by omega) hQ_le (by unfold p521L1Bound; positivity) p521_n_walsh_L1_le hgL1 c hc w_aff hw_aff
  have hsub : Q * 2 ^ 81 - p521_p = 1 := by omega
  dsimp only at hw
  rw [hsub] at hw
  have hmul := sqrt_p521_mul_L1_le
  have htail : (1 : ℝ) + ((1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ 468 := by
    have h2 : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ 468 := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith [show (1 : ℝ) + ((1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ 2 by norm_num]
  have hnum : 3 * p521C * (gL1_val + 1) + 1 ≤ (2 : ℝ) ^ 49 := by
    dsimp only [gL1_val]; unfold p521C; norm_num
  calc _ ≤ 1 + ((1 : ℕ) : ℝ) + 3 * Real.sqrt (p521_p : ℝ) * p521L1Bound * (gL1_val + ((1 : ℕ) : ℝ)) := hw
    _ ≤ (2 : ℝ) ^ 468 + 3 * (p521C * (2 : ℝ) ^ 468) * (gL1_val + 1) := by
        have hg_nn : 0 ≤ gL1_val + 1 := by dsimp [gL1_val]; positivity
        have hmul2 : 3 * Real.sqrt (p521_p : ℝ) * p521L1Bound * (gL1_val + ((1 : ℕ) : ℝ)) ≤
            3 * (p521C * (2 : ℝ) ^ 468) * (gL1_val + 1) := by
          have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmul (by norm_num : (0 : ℝ) ≤ 3)) hg_nn
          simpa only [mul_assoc, Nat.cast_one] using h1
        exact add_le_add htail hmul2
    _ = (3 * p521C * (gL1_val + 1) + 1) * (2 : ℝ) ^ 468 := by set P := (2 : ℝ) ^ 468; ring
    _ ≤ (2 : ℝ) ^ 49 * (2 : ℝ) ^ 468 := mul_le_mul_of_nonneg_right hnum (by positivity)
    _ = ((2 ^ 520 : ℕ) : ℝ) * (((2 : ℝ) ^ 3)⁻¹) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_add,
          show (2 : ℝ) ^ 520 = (2 : ℝ) ^ 517 * (2 : ℝ) ^ 3 by rw [← pow_add],
          mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]

/-- **[FLAGSHIP A2.2c — `NIST P-521` Truncated Multi-Output `k ↦ x_{0..80}(kG)` `MC ≥ 84`]:**
Wired directly into `sharing_mcCircuit_ge_d_add_m` (`d = 81, m_bias = 3`). -/
theorem p521_smul_low81_mc_ge_84 (C : MCCircuit 520 81)
    (hC : C.computes p521SmulLow81) :
    84 ≤ C.mcSize :=
  sharing_mcCircuit_ge_d_add_m (by omega) (by omega)
    p521_smul_low81_indep_and_bias.1 p521_smul_low81_indep_and_bias.2 C hC

/-- **[FLAGSHIP A2.2d — `NIST P-521` Truncated Multi-Output `k ↦ x_{0..80}(kG)` Full-`B₂` `C_{B₂}^{nl} ≥ 84`]:** -/
theorem p521_smul_low81_b2_nl_ge_84 (C : B2Circuit 520 81)
    (hC : C.computes p521SmulLow81) :
    84 ≤ C.nonlinearGateCount :=
  sharing_b2Circuit_nl_ge_d_add_m (by omega) (by omega)
    p521_smul_low81_indep_and_bias.1 p521_smul_low81_indep_and_bias.2 C hC

/-! ### 5.3 Unified Master Capstone Theorem (All Zero-Hypothesis `secp256k1` + `NIST P-521` Floors) -/

/-- **[UNIFIED TRACK 33 MASTER CAPSTONE — Zero-Hypothesis Unconditional Arbitrary-Depth Bitcoin
`secp256k1` & `NIST P-521` Lower Bounds (Blueprint A Tier A-I + A-II)]:**
Bundles all 22 concrete zero-hypothesis unconditional lower-bound theorems (20 top-level conjuncts)
proved purely from the 1-term rational Lyapunov Riesz–Weil engine (transfer upper bound `λ = 53/40`)
with zero unproved primality, order, cofactor, Weil, or `G4` hypotheses:
1. Curve membership `isValidX` (255/520-bit domain): `MC ≥ 21` / `MAJ ∘ XOR > 2^{20.92}` (`secp256k1`),
   `MC ≥ 46` / `MAJ ∘ XOR > 2^{45.83}` (`NIST P-521`);
2. Taproot symmetric ECDLP (`1_{n/4 < k < 3n/4}` from `x(kG) < 2^255 / 2^520`): `MC ≥ 19` (`secp256k1`),
   `MC ≥ 44` (`NIST P-521`);
3. BIP-340 / even-`y` `lift_x(x) ↦ lsb(k)` (`x < 2^255 / 2^520`, zero `G4`): `MC ≥ 18` (`secp256k1`),
   `MC ≥ 43` (`NIST P-521`);
4. Scalar multiplication single output bits `k ↦ x_j(kG)` (`k ∈ [1, 2^255 / 2^520)`):
   LSB `MC ≥ 20`, MSB `MC ≥ 20`, EVERY bit `MC ≥ 12` (`secp256k1`);
   LSB `MC ≥ 45`, MSB `MC ≥ 45`, EVERY bit `MC ≥ 36` (`NIST P-521`);
5. Arbitrary `(242, 13)` / `(491, 29)` bit-partition `signRank(isValidX)` & `UPP`:
   `signRank ≥ 54`, `UPP ≥ 6` (`secp256k1`); `signRank ≥ 11760`, `UPP ≥ 14` (`NIST P-521`);
6. Truncated multi-output `k ↦ x_{0..d-1}(kG)` (`MCCircuit` & `B2Circuit`):
   `MC, C_{B₂}^{nl} ≥ 25` at `d = 22` (`secp256k1`); `MC, C_{B₂}^{nl} ≥ 84` at `d = 81` (`NIST P-521`). -/
theorem track33_unconditional_bitcoin_p521_master_capstone :
    -- 1. Curve membership `isValidX` (`MC` & `MAJ ∘ XOR`)
    (∀ C : MCCircuit 255 1, (∀ x, C.eval x ⟨0, Nat.zero_lt_one⟩ = isValidSecpX x) → 21 ≤ C.mcSize) ∧
    (∀ s : ℕ, ComputedByMajOfPolyDeg 1 s secpValidSign → 1984197 < s ∧ 2 ^ 2092 < s ^ 100) ∧
    (∀ C : MCCircuit 520 1, (∀ x, C.eval x ⟨0, Nat.zero_lt_one⟩ = isValidP521X x) → 46 ≤ C.mcSize) ∧
    (∀ s : ℕ, ComputedByMajOfPolyDeg 1 s p521ValidSign → 2 ^ 45 < s ∧ 2 ^ 4583 < s ^ 100) ∧
    -- 2. Taproot symmetric ECDLP (`1_{n/4 < k < 3n/4}` from `x(kG)`)
    (∀ C : MCCircuit 255 1,
      (∀ k : ZMod secp256k1_n, k ≠ 0 →
        ∀ hlt : (affPointX (k.val • secp256k1_G)).val < 2 ^ 255,
          C.eval (decodeFinBits (affPointX (k.val • secp256k1_G)).val hlt) ⟨0, Nat.zero_lt_one⟩ =
            taprootMidScalarBit secp256k1_n k) → 19 ≤ C.mcSize) ∧
    (∀ C : MCCircuit 520 1,
      (∀ k : ZMod p521_n, k ≠ 0 →
        ∀ hlt : (affPointX (k.val • p521_G)).val < 2 ^ 520,
          C.eval (decodeFinBits (affPointX (k.val • p521_G)).val hlt) ⟨0, Nat.zero_lt_one⟩ =
            taprootMidScalarBit p521_n k) → 44 ≤ C.mcSize) ∧
    -- 3. BIP-340 / even-`y` `lift_x(x) ↦ lsb(k)` (`y` even, zero `G4`!)
    (∀ C : MCCircuit 255 1,
      (∀ k : ZMod secp256k1_n, k ≠ 0 → (affPointY (k.val • secp256k1_G)).val % 2 = 0 →
        ∀ hlt : (affPointX (k.val • secp256k1_G)).val < 2 ^ 255,
          C.eval (decodeFinBits (affPointX (k.val • secp256k1_G)).val hlt) ⟨0, Nat.zero_lt_one⟩ =
            decide (k.val % 2 = 1)) → 18 ≤ C.mcSize) ∧
    (∀ C : MCCircuit 520 1,
      (∀ k : ZMod p521_n, k ≠ 0 → (affPointY (k.val • p521_G)).val % 2 = 0 →
        ∀ hlt : (affPointX (k.val • p521_G)).val < 2 ^ 520,
          C.eval (decodeFinBits (affPointX (k.val • p521_G)).val hlt) ⟨0, Nat.zero_lt_one⟩ =
            decide (k.val % 2 = 1)) → 43 ≤ C.mcSize) ∧
    -- 4. Scalar multiplication single output bits `k ↦ x_j(kG)` (LSB, MSB, & EVERY bit `j`)
    (∀ C : MCCircuit 255 1,
      (∀ k, k ≠ (fun _ => false) →
        C.eval k ⟨0, Nat.zero_lt_one⟩ = decide ((affPointX (bitDecode k • secp256k1_G)).val % 2 = 1)) →
      20 ≤ C.mcSize) ∧
    (∀ C : MCCircuit 255 1,
      (∀ k, k ≠ (fun _ => false) →
        C.eval k ⟨0, Nat.zero_lt_one⟩ = decide (((affPointX (bitDecode k • secp256k1_G)).val / 2 ^ 255) % 2 = 1)) →
      20 ≤ C.mcSize) ∧
    (∀ j < 256, ∀ C : MCCircuit 255 1,
      (∀ k, k ≠ (fun _ => false) →
        C.eval k ⟨0, Nat.zero_lt_one⟩ = decide (((affPointX (bitDecode k • secp256k1_G)).val / 2 ^ j) % 2 = 1)) →
      12 ≤ C.mcSize) ∧
    (∀ C : MCCircuit 520 1,
      (∀ k, k ≠ (fun _ => false) →
        C.eval k ⟨0, Nat.zero_lt_one⟩ = decide ((affPointX (bitDecode k • p521_G)).val % 2 = 1)) →
      45 ≤ C.mcSize) ∧
    (∀ C : MCCircuit 520 1,
      (∀ k, k ≠ (fun _ => false) →
        C.eval k ⟨0, Nat.zero_lt_one⟩ = decide (((affPointX (bitDecode k • p521_G)).val / 2 ^ 520) % 2 = 1)) →
      45 ≤ C.mcSize) ∧
    (∀ j < 521, ∀ C : MCCircuit 520 1,
      (∀ k, k ≠ (fun _ => false) →
        C.eval k ⟨0, Nat.zero_lt_one⟩ = decide (((affPointX (bitDecode k • p521_G)).val / 2 ^ j) % 2 = 1)) →
      36 ≤ C.mcSize) ∧
    -- 5. Arbitrary bit-partition `signRank` & `UPP`
    (∀ S : Finset (Fin 255), S.card = 242 →
      54 ≤ signRank (boolSignMatrix (fun u v => isValidSecpX (mergePartitionBits S u v))) ∧
      ∀ P : UPPProtocol (PartitionLeft S) (PartitionRight S),
        P.Computes (fun u v => isValidSecpX (mergePartitionBits S u v)) → 6 ≤ P.depth) ∧
    (∀ S : Finset (Fin 520), S.card = 491 →
      11760 ≤ signRank (boolSignMatrix (fun u v => isValidP521X (mergePartitionBits S u v))) ∧
      ∀ P : UPPProtocol (PartitionLeft S) (PartitionRight S),
        P.Computes (fun u v => isValidP521X (mergePartitionBits S u v)) → 14 ≤ P.depth) ∧
    -- 6. Truncated multi-output `k ↦ x_{0..d-1}(kG)` (`MCCircuit` & `B2Circuit`)
    (∀ C : MCCircuit 255 22, C.computes secp256k1SmulLow22 → 25 ≤ C.mcSize) ∧
    (∀ C : B2Circuit 255 22, C.computes secp256k1SmulLow22 → 25 ≤ C.nonlinearGateCount) ∧
    (∀ C : MCCircuit 520 81, C.computes p521SmulLow81 → 84 ≤ C.mcSize) ∧
    (∀ C : B2Circuit 520 81, C.computes p521SmulLow81 → 84 ≤ C.nonlinearGateCount) :=
  ⟨secp256k1_isValidX_mc_ge_21,
   fun _ h => ⟨(secp256k1_isValidX_maj_xor_gt h).1, (secp256k1_isValidX_maj_xor_gt h).2.2⟩,
   p521_isValidX_mc_ge_46,
   fun _ h => ⟨(p521_isValidX_maj_xor_gt h).2.1, (p521_isValidX_maj_xor_gt h).2.2⟩,
   secp256k1_taproot_sym_ecdlp_mc_ge_19,
   p521_taproot_sym_ecdlp_mc_ge_44,
   secp256k1_bip340_lift_x_mc_ge_18,
   p521_bip340_lift_x_mc_ge_43,
   secp256k1_smul_x_lsb_mc_ge_20,
   secp256k1_smul_x_msb_mc_ge_20,
   fun j hj C hC => secp256k1_smul_x_any_bit_mc_ge_12 j hj C hC,
   p521_smul_x_lsb_mc_ge_45,
   p521_smul_x_msb_mc_ge_45,
   fun j hj C hC => p521_smul_x_any_bit_mc_ge_36 j hj C hC,
   fun S hS => ⟨secp256k1_isValidX_arbitrary_partition_signRank_ge_54 S hS,
     fun P hP => secp256k1_isValidX_arbitrary_partition_upp_ge_6 S hS P hP⟩,
   fun S hS => ⟨p521_isValidX_arbitrary_partition_signRank_ge_11760 S hS,
     fun P hP => p521_isValidX_arbitrary_partition_upp_ge_14 S hS P hP⟩,
   secp256k1_smul_low22_mc_ge_25,
   secp256k1_smul_low22_b2_nl_ge_25,
   p521_smul_low81_mc_ge_84,
   p521_smul_low81_b2_nl_ge_84⟩

end Section5TierA2AndCapstone

end RieszWeilMC.Proofs
