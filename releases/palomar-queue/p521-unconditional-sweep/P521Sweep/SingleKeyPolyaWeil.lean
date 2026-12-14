module

public import P521Sweep.GenAvgFloors

/-!
# Track 26 Section 2 (Upgrade B9a): Truncated Pólya–Vinogradov + Stepanov–Weil & Unconditional Single-Key `isValidP521X` Exponential Circuit Floors

Establishes the sharp truncated Pólya–Vinogradov + Stepanov–Weil character-sum engine and
unconditional single-key `isValidP521X` floors on literal `NIST P-521`:
- `sum_norm_indicatorFourierSum_fin_truncated_le`
- `abs_sum_fin_shift_quadraticChar_eval_truncated_le`
- `murogaWeightBound_32_le_86600T`
- `p521_unconditional_singleKey_exp_floors_396_124` (`signRank > 2^61`, `UPP ≥ 62`)
- `p521_unconditional_singleKey_exp_floors_396_125` (`signRank > 2^62`, `UPP ≥ 63`, `THR_W/MAJ > 2^56`)
- `p521_isValidP521X_unbounded_majOfLTF_gt_2pow56`
- `p521_isValidP521X_unconditional_unrestricted_thrOfThr_ge_33` (`THR_s ∘ THR ≥ 33`, `TC0 ≥ 34`)
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 1024

namespace P521Sweep.Proofs

open scoped BigOperators Matrix Polynomial
open Finset Polynomial P521Sweep
open P521Sweep.WeilCharSumEngine

/-! ## Section 2 (Upgrade B9a): Truncated Pólya–Vinogradov + Stepanov–Weil & 100% Unconditional Single-Key `isValidP521X` Exponential Circuit Floors -/

section UpgradeB9aSingleKeyP521

/-! ### 2.1 Sharp Truncated Pólya–Vinogradov + Stepanov–Weil Character-Sum Engine -/

private lemma inv_sin_le_inv_add_two_sevenths {x : ℝ} (hx0 : 0 < x) (hxpi : x ≤ Real.pi / 2) :
    1 / Real.sin x ≤ 1 / x + (2 / 7 : ℝ) * x := by
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hx_lt : x < 1.58 := by linarith
  have hx2 : x ^ 2 < 2.5 := by nlinarith
  have hsub_pos : 0 < x - x ^ 3 / 6 := by
    have : x - x ^ 3 / 6 = x * (1 - x ^ 2 / 6) := by ring
    rw [this]; nlinarith
  have hsin_gt : x - x ^ 3 / 6 < Real.sin x := Real.sin_gt_sub_cube hx0
  have h1 : 1 / Real.sin x ≤ 1 / (x - x ^ 3 / 6) :=
    one_div_le_one_div_of_le hsub_pos hsin_gt.le
  refine h1.trans ?_
  have h6x : (7 / 2 : ℝ) ≤ 6 - x ^ 2 := by linarith
  have h6x_pos : 0 < 6 - x ^ 2 := by linarith
  have hrew : 1 / (x - x ^ 3 / 6) = 1 / x + x / (6 - x ^ 2) := by
    field_simp [hx0.ne', hsub_pos.ne', h6x_pos.ne']; ring
  rw [hrew]
  have h2 : x / (6 - x ^ 2) ≤ (2 / 7 : ℝ) * x := by
    rw [div_le_iff₀ h6x_pos]; nlinarith
  linarith

private lemma inv_nat_le_log_sub {m : ℕ} (hm : 2 ≤ m) :
    (m : ℝ)⁻¹ ≤ Real.log (m : ℝ) - Real.log ((m - 1 : ℕ) : ℝ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog := Real.log_le_sub_one_of_pos (div_pos hm1_pos hm_pos)
  rw [Real.log_div hm1_pos.ne' hm_pos.ne'] at hlog
  have hsub : ((m - 1 : ℕ) : ℝ) / (m : ℝ) - 1 = -(m : ℝ)⁻¹ := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    field_simp [hm_pos.ne']; ring
  rw [hsub] at hlog
  linarith

private lemma sum_Icc_inv_nat_le_log_sub {K N : ℕ} (hK : 1 ≤ K) (hKN : K ≤ N) :
    ∑ m ∈ Finset.Icc (K + 1) N, (m : ℝ)⁻¹ ≤ Real.log (N : ℝ) - Real.log (K : ℝ) := by
  induction N, hKN using Nat.le_induction with
  | base =>
    have hemp : Finset.Icc (K + 1) K = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty, sub_self]
  | succ N hKN ih =>
    have hsplit : Finset.Icc (K + 1) (N + 1) = insert (N + 1) (Finset.Icc (K + 1) N) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : N + 1 ∉ Finset.Icc (K + 1) N := by simp
    rw [hsplit, Finset.sum_insert hnotmem]
    have hstep := inv_nat_le_log_sub (m := N + 1) (by omega)
    have hsub1 : (N + 1 - 1 : ℕ) = N := by omega
    rw [hsub1] at hstep
    linarith

private lemma norm_sum_range_stdAddChar_le_inv_sin_local {p a : ℕ} [NeZero p] (ha1 : 1 ≤ a)
    (ha2 : a ≤ p - 1) (L : ℕ) :
    ‖∑ k ∈ Finset.range L, ZMod.stdAddChar ((k : ZMod p) * (a : ZMod p))‖ ≤
      (Real.sin (Real.pi * a / p))⁻¹ := by
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha1
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hap : (a : ℝ) < p := by exact_mod_cast (by omega : a < p)
  have hsin_pos : 0 < Real.sin (Real.pi * a / p) := Real.sin_pos_of_pos_of_lt_pi (by positivity)
    ((div_lt_iff₀ hp_pos).mpr (by nlinarith [Real.pi_pos]))
  have hpow : ∑ k ∈ Finset.range L, ZMod.stdAddChar ((k : ZMod p) * (a : ZMod p)) =
      ∑ k ∈ Finset.range L, (ZMod.stdAddChar (a : ZMod p)) ^ k :=
    Finset.sum_congr rfl fun k _ => by rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
  have hea_ne : ZMod.stdAddChar (a : ZMod p) ≠ 1 := fun h1 => by
    rw [← (ZMod.stdAddChar (N := p)).map_zero_eq_one] at h1
    have := Nat.le_of_dvd ha1 ((ZMod.natCast_eq_zero_iff a p).mp (ZMod.injective_stdAddChar h1))
    omega
  have hdenom : ‖ZMod.stdAddChar (a : ZMod p) - 1‖ = 2 * Real.sin (Real.pi * a / p) := by
    have hexp : ZMod.stdAddChar (a : ZMod p) =
        Complex.exp (Complex.I * ((2 * (Real.pi * a / p) : ℝ) : ℂ)) := by
      rw [← Int.cast_natCast a, ZMod.stdAddChar_coe]; congr 1; push_cast; ring
    rw [hexp, Complex.norm_exp_I_mul_ofReal_sub_one,
      show 2 * (Real.pi * ↑a / ↑p) / 2 = Real.pi * ↑a / ↑p by ring,
      Real.norm_of_nonneg (mul_pos zero_lt_two hsin_pos).le]
  have hnorm1 : ‖ZMod.stdAddChar (a : ZMod p)‖ = 1 := by rw [ZMod.stdAddChar_apply, Circle.norm_coe]
  rw [hpow, geom_sum_eq hea_ne, norm_div, hdenom]
  have hnum : ‖(ZMod.stdAddChar (a : ZMod p)) ^ L - 1‖ ≤ 2 :=
    (norm_sub_le _ _).trans_eq (by rw [norm_pow, hnorm1, one_pow, norm_one]; norm_num)
  exact (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq (by field_simp [hsin_pos.ne'])

/-- **Sharp Truncated Pólya–Vinogradov Nonzero-Frequency `L¹` Bound:**
For any odd prime `p ≥ 3`, interval `I = {0, ..., H - 1} ⊆ ZMod p` (`H ≤ p`), and ANY frequency
cutoff `1 ≤ K ≤ p / 2`:
`∑_{ξ ≠ 0} ‖indicatorFourierSum I ξ‖ ≤ 2 K H + (2/π) p (log(p/2) - log K) + p (π/7)`.
Choosing `K ≈ p / (π H)` replaces `p log p` by `(2/π) p log H + O(p)` (`> 2×` sharper on `P-521`!). -/
theorem sum_norm_indicatorFourierSum_fin_truncated_le {p H K : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    (hHp : H ≤ p) (hK1 : 1 ≤ K) (hKp : K ≤ p / 2) :
    ∑ ξ ∈ Finset.univ.erase (0 : ZMod p),
        ‖indicatorFourierSum ((Finset.range H).image (Nat.cast : ℕ → ZMod p)) ξ‖ ≤
      2 * (K : ℝ) * (H : ℝ) +
        (2 / Real.pi) * (p : ℝ) * (Real.log ((p / 2 : ℕ) : ℝ) - Real.log (K : ℝ)) +
        (p : ℝ) * (Real.pi / 7) := by
  classical
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  set I : Finset (ZMod p) := (Finset.range H).image (Nat.cast : ℕ → ZMod p)
  have hinj : Set.InjOn (Nat.cast : ℕ → ZMod p) (Finset.range H) := fun a ha b hb heq => by
    have ha' : a < p := lt_of_lt_of_le (Finset.mem_range.mp ha) hHp
    have hb' : b < p := lt_of_lt_of_le (Finset.mem_range.mp hb) hHp
    have hval := congrArg ZMod.val heq
    rwa [ZMod.val_natCast_of_lt ha', ZMod.val_natCast_of_lt hb'] at hval
  have hnorm_le_H : ∀ ξ : ZMod p, ‖indicatorFourierSum I ξ‖ ≤ (H : ℝ) := fun ξ => by
    rw [indicatorFourierSum, Finset.sum_image hinj]
    calc ‖∑ k ∈ Finset.range H, ZMod.stdAddChar (ξ * (k : ZMod p))‖
        ≤ ∑ k ∈ Finset.range H, ‖ZMod.stdAddChar (ξ * (k : ZMod p))‖ := norm_sum_le _ _
      _ = ∑ _k ∈ Finset.range H, (1 : ℝ) :=
          Finset.sum_congr rfl fun k _ => by rw [ZMod.stdAddChar_apply, Circle.norm_coe]
      _ = (H : ℝ) := by simp
  have hnorm_le_sin : ∀ m : ℕ, 1 ≤ m → m ≤ p - 1 →
      ‖indicatorFourierSum I (m : ZMod p)‖ ≤ (Real.sin (Real.pi * m / p))⁻¹ := fun m hm1 hm2 => by
    rw [indicatorFourierSum, Finset.sum_image hinj]
    have hcomm : ∑ k ∈ Finset.range H, ZMod.stdAddChar ((m : ZMod p) * (k : ZMod p)) =
        ∑ k ∈ Finset.range H, ZMod.stdAddChar ((k : ZMod p) * (m : ZMod p)) :=
      Finset.sum_congr rfl fun k _ => by rw [mul_comm]
    rw [hcomm]
    exact norm_sum_range_stdAddChar_le_inv_sin_local hm1 hm2 H
  have hsum_eq : ∑ ξ ∈ Finset.univ.erase (0 : ZMod p), ‖indicatorFourierSum I ξ‖ =
      ∑ m ∈ Finset.Icc 1 (p - 1), ‖indicatorFourierSum I (m : ZMod p)‖ := by
    refine Finset.sum_nbij (fun ξ : ZMod p => ξ.val) ?_ ?_ ?_ ?_
    · intro ξ hξ
      have hne : ξ ≠ 0 := Finset.ne_of_mem_erase hξ
      exact Finset.mem_Icc.mpr ⟨ZMod.val_pos.mpr hne, by have := ξ.val_lt; omega⟩
    · intro ξ₁ _ ξ₂ _ heq
      exact ZMod.val_injective p heq
    · intro m hm
      simp only [Finset.mem_coe, Finset.mem_Icc] at hm
      refine ⟨(m : ZMod p), Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun h0 => ?_, Finset.mem_univ _⟩), ?_⟩
      · have hval := ZMod.val_natCast_of_lt (by omega : m < p)
        rw [h0, ZMod.val_zero] at hval; omega
      · exact ZMod.val_natCast_of_lt (by omega : m < p)
    · intro ξ _
      rw [ZMod.natCast_zmod_val]
  rw [hsum_eq]
  let g : ℕ → ℝ := fun m => min (H : ℝ) (Real.sin (Real.pi * m / p))⁻¹
  have hle_g : ∑ m ∈ Finset.Icc 1 (p - 1), ‖indicatorFourierSum I (m : ZMod p)‖ ≤
      ∑ m ∈ Finset.Icc 1 (p - 1), g m :=
    Finset.sum_le_sum fun m hm => by
      have hm' := Finset.mem_Icc.mp hm
      exact le_min (hnorm_le_H (m : ZMod p)) (hnorm_le_sin m hm'.1 hm'.2)
  have hsp : Finset.Icc 1 (p - 1) = Finset.Icc 1 (p / 2) ∪ Finset.Icc (p / 2 + 1) (p - 1) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 (p / 2)) (Finset.Icc (p / 2 + 1) (p - 1)) :=
    Finset.disjoint_left.mpr fun m h1 h2 => by simp only [Finset.mem_Icc] at h1 h2; omega
  have hup : ∑ m ∈ Finset.Icc (p / 2 + 1) (p - 1), g m ≤ ∑ m ∈ Finset.Icc 1 (p / 2), g m := by
    have hbij : ∑ m ∈ Finset.Icc (p / 2 + 1) (p - 1), g m =
        ∑ b ∈ Finset.Icc 1 (p - 1 - p / 2), g b := by
      refine Finset.sum_nbij (p - ·) (fun m hm => by simp only [Finset.mem_Icc] at hm ⊢; omega)
        (fun m₁ h₁ m₂ h₂ heq => by simp only [Finset.mem_coe, Finset.mem_Icc] at h₁ h₂; dsimp at heq; omega)
        (fun b hb => ⟨p - b, by simp only [Finset.mem_coe, Finset.mem_Icc] at hb ⊢; omega, by
          simp only [Finset.mem_coe, Finset.mem_Icc] at hb; dsimp; omega⟩)
        (fun m hm => by
          simp only [Finset.mem_Icc] at hm
          dsimp only [g]
          rw [show Real.pi * ((p - m : ℕ) : ℝ) / p = Real.pi - Real.pi * m / p by
            rw [Nat.cast_sub (by omega)]; field_simp, Real.sin_pi_sub])
    rw [hbij]
    refine Finset.sum_le_sum_of_subset_of_nonneg
      (fun b hb => by simp only [Finset.mem_Icc] at hb ⊢; omega) fun b hb _ => ?_
    simp only [Finset.mem_Icc] at hb
    have hbp : (b : ℝ) ≤ p := Nat.cast_le.mpr (by omega)
    exact le_min (Nat.cast_nonneg H) (inv_nonneg.mpr (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      ((div_le_iff₀ hp_pos).mpr (by nlinarith [Real.pi_pos]))))
  have hspK : Finset.Icc 1 (p / 2) = Finset.Icc 1 K ∪ Finset.Icc (K + 1) (p / 2) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisjK : Disjoint (Finset.Icc 1 K) (Finset.Icc (K + 1) (p / 2)) :=
    Finset.disjoint_left.mpr fun m h1 h2 => by simp only [Finset.mem_Icc] at h1 h2; omega
  have hlow1 : ∑ m ∈ Finset.Icc 1 K, g m ≤ (K : ℝ) * (H : ℝ) := by
    calc ∑ m ∈ Finset.Icc 1 K, g m
        ≤ ∑ _m ∈ Finset.Icc 1 K, (H : ℝ) := Finset.sum_le_sum fun m _ => min_le_left _ _
      _ = (K : ℝ) * (H : ℝ) := by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
  have hlow2 : ∑ m ∈ Finset.Icc (K + 1) (p / 2), g m ≤
      ((p : ℝ) / Real.pi) * (Real.log ((p / 2 : ℕ) : ℝ) - Real.log (K : ℝ)) +
        ((p / 2 : ℕ) : ℝ) * (Real.pi / 7) := by
    have hpt : ∀ m ∈ Finset.Icc (K + 1) (p / 2),
        g m ≤ ((p : ℝ) / Real.pi) * (m : ℝ)⁻¹ + Real.pi / 7 := fun m hm => by
      have hm' := Finset.mem_Icc.mp hm
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      have hx0 : 0 < Real.pi * m / p := by positivity
      have h2mp : 2 * (m : ℝ) ≤ p := by exact_mod_cast (by omega : 2 * m ≤ p)
      have hxpi : Real.pi * m / p ≤ Real.pi / 2 :=
        (div_le_div_iff₀ hp_pos two_pos).mpr (by nlinarith [Real.pi_pos])
      have hinv := inv_sin_le_inv_add_two_sevenths hx0 hxpi
      have h1 : (Real.sin (Real.pi * m / p))⁻¹ = 1 / Real.sin (Real.pi * m / p) := by rw [one_div]
      have h2 : 1 / (Real.pi * m / p) = ((p : ℝ) / Real.pi) * (m : ℝ)⁻¹ := by
        field_simp [Real.pi_ne_zero, hp_pos.ne', hm_pos.ne']
      have h3 : (2 / 7 : ℝ) * (Real.pi * m / p) ≤ Real.pi / 7 := by nlinarith
      exact (min_le_right _ _).trans (by rw [h1]; linarith)
    calc ∑ m ∈ Finset.Icc (K + 1) (p / 2), g m
        ≤ ∑ m ∈ Finset.Icc (K + 1) (p / 2), (((p : ℝ) / Real.pi) * (m : ℝ)⁻¹ + Real.pi / 7) :=
          Finset.sum_le_sum hpt
      _ = ((p : ℝ) / Real.pi) * (∑ m ∈ Finset.Icc (K + 1) (p / 2), (m : ℝ)⁻¹) +
            ((Finset.Icc (K + 1) (p / 2)).card : ℝ) * (Real.pi / 7) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((p : ℝ) / Real.pi) * (Real.log ((p / 2 : ℕ) : ℝ) - Real.log (K : ℝ)) +
            ((p / 2 : ℕ) : ℝ) * (Real.pi / 7) := by
          have hlog := sum_Icc_inv_nat_le_log_sub hK1 hKp
          have hcard : ((Finset.Icc (K + 1) (p / 2)).card : ℝ) ≤ ((p / 2 : ℕ) : ℝ) := by
            have : (Finset.Icc (K + 1) (p / 2)).card ≤ p / 2 := by rw [Nat.card_Icc]; omega
            exact_mod_cast this
          have h1 := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ (p : ℝ) / Real.pi)
          have h2 := mul_le_mul_of_nonneg_right hcard (by positivity : (0 : ℝ) ≤ Real.pi / 7)
          linarith
  have h2half : 2 * ((p / 2 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.mul_div_le p 2
  have hpi7_nn : 0 ≤ Real.pi / 7 := by positivity
  have hhalf_all : ∑ m ∈ Finset.Icc 1 (p / 2), g m ≤
      (K : ℝ) * (H : ℝ) + ((p : ℝ) / Real.pi) * (Real.log ((p / 2 : ℕ) : ℝ) - Real.log (K : ℝ)) +
        ((p / 2 : ℕ) : ℝ) * (Real.pi / 7) := by
    rw [hspK, Finset.sum_union hdisjK]; linarith
  have htotal : ∑ m ∈ Finset.Icc 1 (p - 1), g m ≤ 2 * ∑ m ∈ Finset.Icc 1 (p / 2), g m := by
    rw [hsp, Finset.sum_union hdisj]; linarith
  calc ∑ m ∈ Finset.Icc 1 (p - 1), ‖indicatorFourierSum I (m : ZMod p)‖
      ≤ ∑ m ∈ Finset.Icc 1 (p - 1), g m := hle_g
    _ ≤ 2 * ∑ m ∈ Finset.Icc 1 (p / 2), g m := htotal
    _ ≤ 2 * ((K : ℝ) * (H : ℝ) +
          ((p : ℝ) / Real.pi) * (Real.log ((p / 2 : ℕ) : ℝ) - Real.log (K : ℝ)) +
          ((p / 2 : ℕ) : ℝ) * (Real.pi / 7)) := by linarith
    _ = 2 * (K : ℝ) * (H : ℝ) +
          (2 / Real.pi) * (p : ℝ) * (Real.log ((p / 2 : ℕ) : ℝ) - Real.log (K : ℝ)) +
          (2 * ((p / 2 : ℕ) : ℝ)) * (Real.pi / 7) := by ring
    _ ≤ 2 * (K : ℝ) * (H : ℝ) +
          (2 / Real.pi) * (p : ℝ) * (Real.log ((p / 2 : ℕ) : ℝ) - Real.log (K : ℝ)) +
          (p : ℝ) * (Real.pi / 7) := by
          have := mul_le_mul_of_nonneg_right h2half hpi7_nn; linarith

/-- **Unconditional Sharp Truncated Weil–Pólya–Vinogradov Character-Sum Bound on Any Shifted Interval
`s₀ + {0, ..., H - 1} ⊆ ZMod p`:**
Combines `WeilCharSumEngine.fourier_sum_subset_eq`, `WeilCharSumEngine.norm_sum_quadraticChar_eval_mul_stdAddChar_le`,
and `sum_norm_indicatorFourierSum_fin_truncated_le` for ANY odd prime `p ≥ 3`, monic non-square
polynomial `f : (ZMod p)[X]`, arbitrary shift `s₀ : ZMod p`, interval length `H ≤ p`, and
frequency cutoff `1 ≤ K ≤ p / 2`. -/
theorem abs_sum_fin_shift_quadraticChar_eval_truncated_le {p H K : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    {f : (ZMod p)[X]} (hf : f.Monic) (hnsq : ¬ IsSquare f)
    (s₀ : ZMod p) (hHp : H ≤ p) (hK1 : 1 ≤ K) (hKp : K ≤ p / 2) :
    |∑ u : Fin H, (quadraticChar (ZMod p) (f.eval ((u.val : ZMod p) + s₀)) : ℝ)| ≤
      ((H : ℝ) / (p : ℝ)) * ((f.natDegree - 1 : ℕ) : ℝ) * Real.sqrt p +
      ((2 * (K : ℝ) * (H : ℝ) / (p : ℝ) +
        (2 / Real.pi) * (Real.log ((p / 2 : ℕ) : ℝ) - Real.log (K : ℝ)) +
        Real.pi / 7) * (f.natDegree : ℝ)) * Real.sqrt p := by
  classical
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  set I₀ : Finset (ZMod p) := (Finset.range H).image (Nat.cast : ℕ → ZMod p)
  set I : Finset (ZMod p) := (Finset.range H).image (fun k : ℕ => (k : ZMod p) + s₀)
  have hinj₀ : Set.InjOn (Nat.cast : ℕ → ZMod p) (Finset.range H) := fun a ha b hb heq => by
    have ha' : a < p := lt_of_lt_of_le (Finset.mem_range.mp ha) hHp
    have hb' : b < p := lt_of_lt_of_le (Finset.mem_range.mp hb) hHp
    have hval := congrArg ZMod.val heq
    rwa [ZMod.val_natCast_of_lt ha', ZMod.val_natCast_of_lt hb'] at hval
  have hinj : Set.InjOn (fun k : ℕ => (k : ZMod p) + s₀) (Finset.range H) :=
    fun a ha b hb heq => hinj₀ ha hb (add_right_cancel heq)
  have hI_card : I.card = H := by rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hnorm_shift : ∀ ξ : ZMod p, ‖indicatorFourierSum I ξ‖ = ‖indicatorFourierSum I₀ ξ‖ := fun ξ => by
    unfold indicatorFourierSum
    rw [Finset.sum_image hinj, Finset.sum_image hinj₀]
    have hmul : ∑ k ∈ Finset.range H, (ZMod.stdAddChar (ξ * ((k : ZMod p) + s₀)) : ℂ) =
        (ZMod.stdAddChar (ξ * s₀) : ℂ) * ∑ k ∈ Finset.range H, (ZMod.stdAddChar (ξ * (k : ZMod p)) : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_add, AddChar.map_add_eq_mul, mul_comm]
    rw [hmul, norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, one_mul]
  have hsum_eq : (∑ u : Fin H, (quadraticChar (ZMod p) (f.eval ((u.val : ZMod p) + s₀)) : ℝ)) =
      ∑ x ∈ I, (quadraticChar (ZMod p) (f.eval x) : ℝ) := by
    rw [Fin.sum_univ_eq_sum_range (fun u => (quadraticChar (ZMod p) (f.eval ((u : ZMod p) + s₀)) : ℝ)) H,
      Finset.sum_image hinj]
  rw [hsum_eq]
  let g : ZMod p → ℂ := fun x => (quadraticChar (ZMod p) (f.eval x) : ℂ)
  have hreal : |∑ x ∈ I, (quadraticChar (ZMod p) (f.eval x) : ℝ)| = ‖∑ x ∈ I, g x‖ := by
    rw [show (∑ x ∈ I, g x) = ((∑ x ∈ I, (quadraticChar (ZMod p) (f.eval x) : ℝ) : ℝ) : ℂ) by
          push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs]
  rw [hreal]
  have hinv := WeilCharSumEngine.fourier_sum_subset_eq (f := g) I
  have h0_bound : ‖indicatorFourierSum I (-0) * ∑ x : ZMod p, g x * (ZMod.stdAddChar (0 * x) : ℂ)‖ ≤
      (H : ℝ) * (((f.natDegree - 1 : ℕ) : ℝ) * Real.sqrt p) := by
    rw [neg_zero, indicatorFourierSum_zero, hI_card, norm_mul, Complex.norm_natCast]
    have hsum0 : ∑ x : ZMod p, g x * (ZMod.stdAddChar (0 * x) : ℂ) = ∑ x : ZMod p, g x :=
      Finset.sum_congr rfl fun x _ => by simp
    rw [hsum0]
    exact mul_le_mul_of_nonneg_left (norm_sum_quadraticChar_eval_le hp3 hf hnsq) (Nat.cast_nonneg H)
  have hne_bound : ‖∑ ξ ∈ Finset.univ.erase (0 : ZMod p),
        indicatorFourierSum I (-ξ) * ∑ x : ZMod p, g x * (ZMod.stdAddChar (ξ * x) : ℂ)‖ ≤
      (∑ ξ ∈ Finset.univ.erase (0 : ZMod p), ‖indicatorFourierSum I₀ ξ‖) *
        ((f.natDegree : ℝ) * Real.sqrt p) := by
    calc ‖∑ ξ ∈ Finset.univ.erase (0 : ZMod p),
            indicatorFourierSum I (-ξ) * ∑ x : ZMod p, g x * (ZMod.stdAddChar (ξ * x) : ℂ)‖
        ≤ ∑ ξ ∈ Finset.univ.erase (0 : ZMod p),
            ‖indicatorFourierSum I (-ξ) * ∑ x : ZMod p, g x * (ZMod.stdAddChar (ξ * x) : ℂ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ ξ ∈ Finset.univ.erase (0 : ZMod p),
            ‖indicatorFourierSum I (-ξ)‖ * ((f.natDegree : ℝ) * Real.sqrt p) := by
          refine Finset.sum_le_sum fun ξ hξ => ?_
          rw [norm_mul]
          have hξ0 : ξ ≠ 0 := Finset.ne_of_mem_erase hξ
          have hw := norm_sum_quadraticChar_eval_mul_stdAddChar_le hp3 hf hnsq ξ
          simp only [hξ0, ↓reduceIte] at hw
          exact mul_le_mul_of_nonneg_left hw (norm_nonneg _)
      _ = (∑ ξ ∈ Finset.univ.erase (0 : ZMod p), ‖indicatorFourierSum I₀ (-ξ)‖) *
            ((f.natDegree : ℝ) * Real.sqrt p) := by
          simp_rw [hnorm_shift, ← Finset.sum_mul]
      _ = (∑ ξ ∈ Finset.univ.erase (0 : ZMod p), ‖indicatorFourierSum I₀ ξ‖) *
            ((f.natDegree : ℝ) * Real.sqrt p) := by
          congr 1
          refine Finset.sum_nbij (fun ξ : ZMod p => -ξ) ?_ ?_ ?_ ?_
          · intro ξ hξ; exact Finset.mem_erase.mpr ⟨neg_ne_zero.mpr (Finset.ne_of_mem_erase hξ), Finset.mem_univ _⟩
          · intro ξ₁ _ ξ₂ _ h; exact neg_inj.mp h
          · intro η hη
            exact ⟨-η, Finset.mem_coe.mpr (Finset.mem_erase.mpr
              ⟨neg_ne_zero.mpr (Finset.ne_of_mem_erase (Finset.mem_coe.mp hη)), Finset.mem_univ _⟩), neg_neg η⟩
          · intro _ _; rfl
  have hmul_p : (p : ℝ) * ‖∑ x ∈ I, g x‖ ≤
      (H : ℝ) * (((f.natDegree - 1 : ℕ) : ℝ) * Real.sqrt p) +
      (2 * (K : ℝ) * (H : ℝ) +
        (2 / Real.pi) * (p : ℝ) * (Real.log ((p / 2 : ℕ) : ℝ) - Real.log (K : ℝ)) +
        (p : ℝ) * (Real.pi / 7)) * ((f.natDegree : ℝ) * Real.sqrt p) := by
    have hnorm_p : (p : ℝ) * ‖∑ x ∈ I, g x‖ = ‖(p : ℂ) * ∑ x ∈ I, g x‖ := by
      rw [norm_mul, Complex.norm_natCast]
    rw [hnorm_p, hinv, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
    have htri := norm_add_le
      (indicatorFourierSum I (-0) * ∑ x : ZMod p, g x * (ZMod.stdAddChar (0 * x) : ℂ))
      (∑ ξ ∈ Finset.univ.erase (0 : ZMod p),
        indicatorFourierSum I (-ξ) * ∑ x : ZMod p, g x * (ZMod.stdAddChar (ξ * x) : ℂ))
    have hL1 := sum_norm_indicatorFourierSum_fin_truncated_le (p := p) (H := H) (K := K) hp3 hHp hK1 hKp
    have hL1_mul := mul_le_mul_of_nonneg_right hL1 (by positivity : (0 : ℝ) ≤ (f.natDegree : ℝ) * Real.sqrt p)
    dsimp only [I₀] at hne_bound
    exact htri.trans (add_le_add h0_bound (hne_bound.trans hL1_mul))
  have hdiv := (le_div_iff₀' hp_pos).mpr hmul_p
  refine hdiv.trans_eq ?_
  field_simp [hp_pos.ne']

/-! ### 2.2 Single-Key `isValidP521X` Predicate, Gram-Matrix Bounds, and Unconditional Exponential Floors -/

/- `isValidP521XNat`, `isValidP521XBool`, `p521SplitSignMatrix` imported from `P521Sweep.Defs`. -/

/-- Full `(2^a) × (2^b)` product grid with the top-right corner `(2^a - 1, 2^b - 1)` removed. -/
@[irreducible] def boxEraseCorner (a b : ℕ) : Finset (Fin (2 ^ a) × Fin (2 ^ b)) :=
  Finset.univ.erase (⟨2 ^ a - 1, Nat.sub_lt (Nat.two_pow_pos a) zero_lt_one⟩,
    ⟨2 ^ b - 1, Nat.sub_lt (Nat.two_pow_pos b) zero_lt_one⟩)

private theorem boxEraseCorner_card (a b : ℕ) : (boxEraseCorner a b).card = 2 ^ (a + b) - 1 := by
  unfold boxEraseCorner
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, ← pow_add]

private theorem boxEraseCorner_mem_iff (a b : ℕ) (q : Fin (2 ^ a) × Fin (2 ^ b)) :
    q ∈ boxEraseCorner a b ↔ q.1.val + 2 ^ a * q.2.val < 2 ^ (a + b) - 1 := by
  unfold boxEraseCorner
  rw [Finset.mem_erase]
  have hu : q.1.val ≤ 2 ^ a - 1 := Nat.le_pred_of_lt q.1.isLt
  have hv : q.2.val ≤ 2 ^ b - 1 := Nat.le_pred_of_lt q.2.isLt
  have hmax : (2 ^ a - 1) + 2 ^ a * (2 ^ b - 1) = 2 ^ (a + b) - 1 := by
    have hpow : 2 ^ a * 2 ^ b = 2 ^ (a + b) := by rw [← pow_add]
    have h1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    have h3 : 1 ≤ 2 ^ (a + b) := Nat.one_le_two_pow
    zify [h1, h2, h3]
    have hpowZ : (2 : ℤ) ^ a * (2 : ℤ) ^ b = (2 : ℤ) ^ (a + b) := by exact_mod_cast hpow
    linarith
  constructor
  · rintro ⟨hne, _⟩
    by_contra hge
    have heq_val : q.1.val + 2 ^ a * q.2.val = 2 ^ (a + b) - 1 := by
      have hle : q.1.val + 2 ^ a * q.2.val ≤ (2 ^ a - 1) + 2 ^ a * (2 ^ b - 1) :=
        Nat.add_le_add hu (Nat.mul_le_mul_left _ hv)
      omega
    have hv_eq : q.2.val = 2 ^ b - 1 := by
      by_contra hvn
      have hv' : q.2.val + 1 ≤ 2 ^ b - 1 := by omega
      have hmul : 2 ^ a * (q.2.val + 1) ≤ 2 ^ a * (2 ^ b - 1) := Nat.mul_le_mul_left _ hv'
      have hu_lt : q.1.val < 2 ^ a := q.1.isLt
      have : q.1.val + 2 ^ a * q.2.val < 2 ^ a * (q.2.val + 1) := by ring_nf; omega
      omega
    have hu_eq : q.1.val = 2 ^ a - 1 := by rw [hv_eq] at heq_val; omega
    exact hne (Prod.ext (Fin.ext hu_eq) (Fin.ext hv_eq))
  · intro hlt
    refine ⟨fun heq => ?_, Finset.mem_univ _⟩
    have h1 : q.1.val = 2 ^ a - 1 := congrArg (fun x => x.1.val) heq
    have h2 : q.2.val = 2 ^ b - 1 := congrArg (fun x => x.2.val) heq
    rw [h1, h2, hmax] at hlt
    omega

/-- The exact valid domain `V ⊆ Fin (2^396) × Fin (2^125)` consisting of all `2^521 - 1 = p521_p`
field inputs `x = u + 2^396 * v < p521_p` (omitting ONLY the single corner `(2^396 - 1, 2^125 - 1)`
where `x = p521_p`). -/
@[irreducible] def p521ValidBox396_125 : Finset (Fin (2 ^ 396) × Fin (2 ^ 125)) :=
  boxEraseCorner 396 125

private theorem p521ValidBox396_125_card : p521ValidBox396_125.card = p521_p := by
  rw [p521ValidBox396_125, boxEraseCorner_card]
  unfold p521_p
  rw [show 396 + 125 = 521 by decide]

private theorem p521ValidBox396_125_mem_iff (q : Fin (2 ^ 396) × Fin (2 ^ 125)) :
    q ∈ p521ValidBox396_125 ↔ q.1.val + 2 ^ 396 * q.2.val < p521_p := by
  rw [p521ValidBox396_125, boxEraseCorner_mem_iff]
  unfold p521_p
  rw [show 396 + 125 = 521 by decide]

private theorem isValidP521XNat_eq_true_iff (x : ℕ) :
    isValidP521XNat x = true ↔
      x < p521_p ∧ ∃ y : ZMod p521_p,
        y ^ 2 = (x : ZMod p521_p) ^ 3 + (-3 : ZMod p521_p) * (x : ZMod p521_p) + (p521_b : ZMod p521_p) := by
  unfold isValidP521XNat
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

private theorem p521_boolSign_eq_neg_quadChar {x : ℕ} (hx : x < p521_p) :
    (boolSign (isValidP521XNat x) : ℝ) =
      -(quadraticChar (ZMod p521_p)
        ((x : ZMod p521_p) ^ 3 + (-3 : ZMod p521_p) * (x : ZMod p521_p) + (p521_b : ZMod p521_p)) : ℝ) := by
  have hz := p521_cubic_ne_zero (x : ZMod p521_p)
  cases h : isValidP521XNat x
  · have hnot : ¬ IsSquare
        ((x : ZMod p521_p) ^ 3 + (-3 : ZMod p521_p) * (x : ZMod p521_p) + (p521_b : ZMod p521_p)) := by
      rintro ⟨y, hy⟩
      have ht := (isValidP521XNat_eq_true_iff x).mpr ⟨hx, y, by rw [sq, ← hy]⟩
      rw [h] at ht; exact Bool.noConfusion ht
    have hq := quadraticChar_neg_one_iff_not_isSquare.mpr hnot
    rw [hq]; norm_num [boolSign]
  · obtain ⟨_, y, hy⟩ := (isValidP521XNat_eq_true_iff x).mp h
    have hsq : IsSquare
        ((x : ZMod p521_p) ^ 3 + (-3 : ZMod p521_p) * (x : ZMod p521_p) + (p521_b : ZMod p521_p)) :=
      ⟨y, by rw [← sq, hy]⟩
    have hq : quadraticChar (ZMod p521_p)
        ((x : ZMod p521_p) ^ 3 + (-3 : ZMod p521_p) * (x : ZMod p521_p) + (p521_b : ZMod p521_p)) = 1 := by
      rw [quadraticChar_apply, quadraticCharFun, ite_eq_right hz, ite_eq_left hsq]
    rw [hq]; norm_num [boolSign]

private theorem p521_pair_quadChar_sum_396_le {s₁ s₂ : ZMod p521_p} (hs : s₁ ≠ s₂) :
    |∑ u : Fin (2 ^ 396),
      (quadraticChar (ZMod p521_p)
        (((u.val : ZMod p521_p) + s₁) ^ 3 + (-3 : ZMod p521_p) * ((u.val : ZMod p521_p) + s₁) +
          (p521_b : ZMod p521_p)) : ℝ) *
      (quadraticChar (ZMod p521_p)
        (((u.val : ZMod p521_p) + s₂) ^ 3 + (-3 : ZMod p521_p) * ((u.val : ZMod p521_p) + s₂) +
          (p521_b : ZMod p521_p)) : ℝ)| ≤
      (1494.9 : ℝ) * (2 : ℝ) ^ (260 : ℕ) := by
  have hp5 : 5 ≤ p521_p := by norm_num [p521_p]
  have hp3 : 3 ≤ p521_p := by omega
  have hH : 2 ^ 396 ≤ p521_p := by norm_num [p521_p]
  have hK1 : 1 ≤ 2 ^ 123 := Nat.one_le_two_pow
  have hKp : 2 ^ 123 ≤ p521_p / 2 := by norm_num [p521_p]
  have hc_ne : s₂ - s₁ ≠ 0 := sub_ne_zero.mpr hs.symm
  obtain ⟨hmon, hdeg, hnsq⟩ := weierstrass_cubic_shift_not_isSquare
    hp5 (-3 : ZMod p521_p) (p521_b : ZMod p521_p) hc_ne
  set f₁ : (ZMod p521_p)[X] :=
    Polynomial.X ^ 3 + Polynomial.C (-3 : ZMod p521_p) * Polynomial.X + Polynomial.C (p521_b : ZMod p521_p)
  set f₂ : (ZMod p521_p)[X] :=
    (Polynomial.X + Polynomial.C (s₂ - s₁)) ^ 3 +
      Polynomial.C (-3 : ZMod p521_p) * (Polynomial.X + Polynomial.C (s₂ - s₁)) +
      Polynomial.C (p521_b : ZMod p521_p)
  have hb := abs_sum_fin_shift_quadraticChar_eval_truncated_le (p := p521_p) (H := 2 ^ 396) (K := 2 ^ 123)
    hp3 hmon hnsq s₁ hH hK1 hKp
  rw [hdeg] at hb
  have heq : ∀ u : Fin (2 ^ 396),
      (quadraticChar (ZMod p521_p) ((f₁ * f₂).eval ((u.val : ZMod p521_p) + s₁)) : ℝ) =
      (quadraticChar (ZMod p521_p)
        (((u.val : ZMod p521_p) + s₁) ^ 3 + (-3 : ZMod p521_p) * ((u.val : ZMod p521_p) + s₁) +
          (p521_b : ZMod p521_p)) : ℝ) *
      (quadraticChar (ZMod p521_p)
        (((u.val : ZMod p521_p) + s₂) ^ 3 + (-3 : ZMod p521_p) * ((u.val : ZMod p521_p) + s₂) +
          (p521_b : ZMod p521_p)) : ℝ) := fun u => by
    have hshift : ((u.val : ZMod p521_p) + s₁) + (s₂ - s₁) = (u.val : ZMod p521_p) + s₂ := by ring
    simp only [f₁, f₂, Polynomial.eval_mul, map_mul, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, Int.cast_mul, hshift]
  simp_rw [heq] at hb
  have hp_pos : (0 : ℝ) < (p521_p : ℝ) := Nat.cast_pos.mpr p521_p_prime.pos
  have hsqrt_le : Real.sqrt (p521_p : ℝ) ≤ (1.4143 : ℝ) * (2 : ℝ) ^ (260 : ℕ) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hp_lt : (p521_p : ℝ) ≤ (2 : ℝ) ^ (521 : ℕ) := by
      have : p521_p ≤ 2 ^ 521 := by norm_num [p521_p]
      exact_mod_cast this
    have h2 : (2 : ℝ) ^ (521 : ℕ) = 2 * ((2 : ℝ) ^ (260 : ℕ)) ^ 2 := by
      rw [← pow_mul, show (521 : ℕ) = 1 + 260 * 2 by decide, pow_add, pow_one]
    have hsq : ((1.4143 : ℝ) * (2 : ℝ) ^ (260 : ℕ)) ^ 2 = (1.4143 ^ 2 : ℝ) * ((2 : ℝ) ^ (260 : ℕ)) ^ 2 := by ring
    rw [hsq]
    have hmul := mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ≤ (1.4143 : ℝ) ^ 2)
      (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ (260 : ℕ)) ^ 2)
    linarith
  have hterm0 : ((2 ^ 396 : ℕ) : ℝ) / (p521_p : ℝ) * ((6 - 1 : ℕ) : ℝ) ≤ (0.0001 : ℝ) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hp_pos]
    have hnat : 5 * 2 ^ 396 * 10000 ≤ p521_p := by norm_num [p521_p]
    have hR : ((5 * 2 ^ 396 * 10000 : ℕ) : ℝ) ≤ (p521_p : ℝ) := by exact_mod_cast hnat
    have h5 : ((6 - 1 : ℕ) : ℝ) = 5 := by norm_num
    rw [h5]; push_cast at hR ⊢; linarith
  have hterm1 : 2 * ((2 ^ 123 : ℕ) : ℝ) * ((2 ^ 396 : ℕ) : ℝ) / (p521_p : ℝ) ≤ (0.5001 : ℝ) := by
    rw [div_le_iff₀ hp_pos]
    have hnat : 2 * 2 ^ 123 * 2 ^ 396 * 10000 ≤ 5001 * p521_p := by norm_num [p521_p]
    have hR : ((2 * 2 ^ 123 * 2 ^ 396 * 10000 : ℕ) : ℝ) ≤ ((5001 * p521_p : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hR ⊢; linarith
  have hlog_diff : Real.log ((p521_p / 2 : ℕ) : ℝ) - Real.log ((2 ^ 123 : ℕ) : ℝ) ≤
      (397 : ℝ) * (0.6931471808 : ℝ) := by
    have hhalf_pos : (0 : ℝ) < ((p521_p / 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by norm_num [p521_p])
    have hhalf_le : ((p521_p / 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (520 : ℕ) := by
      have : p521_p / 2 ≤ 2 ^ 520 := by norm_num [p521_p]
      exact_mod_cast this
    have hlog1 : Real.log ((p521_p / 2 : ℕ) : ℝ) ≤ (520 : ℝ) * Real.log 2 := by
      calc Real.log ((p521_p / 2 : ℕ) : ℝ)
          ≤ Real.log ((2 : ℝ) ^ (520 : ℕ)) := Real.log_le_log hhalf_pos hhalf_le
        _ = (520 : ℝ) * Real.log 2 := Real.log_pow 2 520
    have hlog2 : Real.log ((2 ^ 123 : ℕ) : ℝ) = (123 : ℝ) * Real.log 2 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]; norm_num
    have hln2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    calc Real.log ((p521_p / 2 : ℕ) : ℝ) - Real.log ((2 ^ 123 : ℕ) : ℝ)
        ≤ (520 : ℝ) * Real.log 2 - (123 : ℝ) * Real.log 2 := by rw [hlog2]; linarith only [hlog1]
      _ = (397 : ℝ) * Real.log 2 := by ring
      _ ≤ (397 : ℝ) * (0.6931471808 : ℝ) := by linarith only [hln2]
  have hterm2 : (2 / Real.pi) * (Real.log ((p521_p / 2 : ℕ) : ℝ) - Real.log ((2 ^ 123 : ℕ) : ℝ)) ≤
      (175.19 : ℝ) := by
    have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
    have h2pi : 2 / Real.pi ≤ 2 / 3.1415 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi_lo.le
    have hdiff_nn : 0 ≤ Real.log ((p521_p / 2 : ℕ) : ℝ) - Real.log ((2 ^ 123 : ℕ) : ℝ) := by
      have hle : ((2 ^ 123 : ℕ) : ℝ) ≤ ((p521_p / 2 : ℕ) : ℝ) := by exact_mod_cast hKp
      linarith [Real.log_le_log (by positivity : (0 : ℝ) < ((2 ^ 123 : ℕ) : ℝ)) hle]
    calc (2 / Real.pi) * (Real.log ((p521_p / 2 : ℕ) : ℝ) - Real.log ((2 ^ 123 : ℕ) : ℝ))
        ≤ (2 / 3.1415 : ℝ) * ((397 : ℝ) * (0.6931471808 : ℝ)) :=
          mul_le_mul h2pi hlog_diff hdiff_nn (by norm_num)
      _ ≤ 175.19 := by norm_num
  have hterm3 : Real.pi / 7 ≤ (0.45 : ℝ) := by linarith [Real.pi_lt_d4]
  have hcoef : ((2 ^ 396 : ℕ) : ℝ) / (p521_p : ℝ) * ((6 - 1 : ℕ) : ℝ) +
      (2 * ((2 ^ 123 : ℕ) : ℝ) * ((2 ^ 396 : ℕ) : ℝ) / (p521_p : ℝ) +
        (2 / Real.pi) * (Real.log ((p521_p / 2 : ℕ) : ℝ) - Real.log ((2 ^ 123 : ℕ) : ℝ)) +
        Real.pi / 7) * ((6 : ℕ) : ℝ) ≤ (1056.85 : ℝ) := by
    have h6 : ((6 : ℕ) : ℝ) = 6 := by norm_num
    rw [h6]; linarith
  have hcomb : ((2 ^ 396 : ℕ) : ℝ) / (p521_p : ℝ) * ((6 - 1 : ℕ) : ℝ) * Real.sqrt (p521_p : ℝ) +
      ((2 * ((2 ^ 123 : ℕ) : ℝ) * ((2 ^ 396 : ℕ) : ℝ) / (p521_p : ℝ) +
        (2 / Real.pi) * (Real.log ((p521_p / 2 : ℕ) : ℝ) - Real.log ((2 ^ 123 : ℕ) : ℝ)) +
        Real.pi / 7) * ((6 : ℕ) : ℝ)) * Real.sqrt (p521_p : ℝ) =
      (((2 ^ 396 : ℕ) : ℝ) / (p521_p : ℝ) * ((6 - 1 : ℕ) : ℝ) +
        (2 * ((2 ^ 123 : ℕ) : ℝ) * ((2 ^ 396 : ℕ) : ℝ) / (p521_p : ℝ) +
          (2 / Real.pi) * (Real.log ((p521_p / 2 : ℕ) : ℝ) - Real.log ((2 ^ 123 : ℕ) : ℝ)) +
          Real.pi / 7) * ((6 : ℕ) : ℝ)) * Real.sqrt (p521_p : ℝ) := by ring
  rw [hcomb] at hb
  calc |∑ u : Fin (2 ^ 396),
          (quadraticChar (ZMod p521_p)
            (((u.val : ZMod p521_p) + s₁) ^ 3 + (-3 : ZMod p521_p) * ((u.val : ZMod p521_p) + s₁) +
              (p521_b : ZMod p521_p)) : ℝ) *
          (quadraticChar (ZMod p521_p)
            (((u.val : ZMod p521_p) + s₂) ^ 3 + (-3 : ZMod p521_p) * ((u.val : ZMod p521_p) + s₂) +
              (p521_b : ZMod p521_p)) : ℝ)|
      ≤ (1056.85 : ℝ) * ((1.4143 : ℝ) * (2 : ℝ) ^ (260 : ℕ)) :=
        hb.trans (mul_le_mul hcoef hsqrt_le (Real.sqrt_nonneg _) (by norm_num))
    _ ≤ (1494.9 : ℝ) * (2 : ℝ) ^ (260 : ℕ) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

private lemma sum_ite_eq_const_fin {N : ℕ} (c₀ : Fin N) (val : ℝ) :
    ∑ u : Fin N, (if u = c₀ then val else 0) = val := by
  rw [Finset.sum_ite_eq' Finset.univ, ite_eq_left (Finset.mem_univ _)]

private lemma abs_le_of_abs_sub_le {a b d B : ℝ} (h1 : |a - b| ≤ d) (h2 : |b| ≤ B) :
    |a| ≤ d + B := by
  calc |a| = |(a - b) + b| := by ring_nf
    _ ≤ |a - b| + |b| := abs_add_le _ _
    _ ≤ d + B := add_le_add h1 h2

private theorem hasOpNormLe_of_gram_offdiag_fin {a b : ℕ}
    (M : Matrix (Fin (2 ^ a)) (Fin (2 ^ b)) ℝ) (off : ℝ) (hoff : 0 ≤ off)
    (hdiag : ∀ u v, M u v * M u v ≤ 1)
    (hoff_bd : ∀ v₁ v₂ : Fin (2 ^ b), v₁ ≠ v₂ → |∑ u : Fin (2 ^ a), M u v₁ * M u v₂| ≤ off) :
    HasOpNormLe M (Real.sqrt ((2 : ℝ) ^ a + ((2 ^ b - 1 : ℕ) : ℝ) * off)) := by
  refine hasOpNormLe_of_gram_gershgorin M
    ((2 : ℝ) ^ a) (((2 ^ b - 1 : ℕ) : ℝ) * off) (by positivity) ?_ ?_
  · intro v
    calc ∑ u : Fin (2 ^ a), M u v * M u v
        ≤ ∑ _u : Fin (2 ^ a), (1 : ℝ) := Finset.sum_le_sum fun u _ => hdiag u v
      _ = (2 : ℝ) ^ a := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  · intro v₁
    have hcard : (Finset.univ.erase v₁).card = 2 ^ b - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ v₁), Finset.card_fin]
    calc ∑ v₂ ∈ Finset.univ.erase v₁, |∑ u : Fin (2 ^ a), M u v₁ * M u v₂|
        ≤ ∑ _v₂ ∈ Finset.univ.erase v₁, off :=
          Finset.sum_le_sum fun v₂ hv₂ => hoff_bd v₁ v₂ (Finset.mem_erase.mp hv₂).1.symm
      _ = ((2 ^ b - 1 : ℕ) : ℝ) * off := by rw [Finset.sum_const, hcard, nsmul_eq_mul]

private lemma split_idx_lt_two_pow_add {a b : ℕ} (u : Fin (2 ^ a)) (v : Fin (2 ^ b)) :
    u.val + 2 ^ a * v.val < 2 ^ (a + b) := by
  rw [pow_add]
  have hu := u.isLt
  have hv := v.isLt
  have h1 : 2 ^ a * (v.val + 1) ≤ 2 ^ a * 2 ^ b := Nat.mul_le_mul_left _ hv
  have h2 : 2 ^ a * (v.val + 1) = 2 ^ a * v.val + 2 ^ a := Nat.mul_succ _ _
  omega

private theorem p521_gram_offdiag_total_le {bSplit : ℕ} (hb : bSplit ≤ 125)
    (v₁ v₂ : Fin (2 ^ bSplit)) (hne : v₁ ≠ v₂) :
    |∑ u : Fin (2 ^ 396),
      p521SplitSignMatrix 396 bSplit u v₁ * p521SplitSignMatrix 396 bSplit u v₂| ≤
      (1495 : ℝ) * (2 : ℝ) ^ (260 : ℕ) := by
  classical
  have hpow_le : 2 ^ (396 + bSplit) ≤ 2 ^ 521 := Nat.pow_le_pow_right (by decide) (by omega)
  have hlt_521 : ∀ (u : Fin (2 ^ 396)) (v : Fin (2 ^ bSplit)), u.val + 2 ^ 396 * v.val < 2 ^ 521 :=
    fun u v => (split_idx_lt_two_pow_add u v).trans_le hpow_le
  let s₁ : ZMod p521_p := ((2 ^ 396 * v₁.val : ℕ) : ZMod p521_p)
  let s₂ : ZMod p521_p := ((2 ^ 396 * v₂.val : ℕ) : ZMod p521_p)
  have hs_lt : ∀ v : Fin (2 ^ bSplit), 2 ^ 396 * v.val < p521_p := fun v => by
    have h1 : 2 ^ 396 * v.val ≤ 2 ^ 396 * (2 ^ 125 - 1) := by
      have hv1 : v.val ≤ 2 ^ 125 - 1 := by
        have hvlt := v.isLt
        have hpow : 2 ^ bSplit ≤ 2 ^ 125 := Nat.pow_le_pow_right (by decide) hb
        omega
      exact Nat.mul_le_mul_left _ hv1
    have h2 : 2 ^ 396 * (2 ^ 125 - 1) < p521_p := by norm_num [p521_p]
    exact lt_of_le_of_lt h1 h2
  have hs_ne : s₁ ≠ s₂ := fun heq => by
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (hs_lt v₁), ZMod.val_natCast_of_lt (hs_lt v₂)] at hval
    exact hne (Fin.ext (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos 396) hval))
  let M : Fin (2 ^ 396) → ℝ := fun u =>
    p521SplitSignMatrix 396 bSplit u v₁ * p521SplitSignMatrix 396 bSplit u v₂
  let L : Fin (2 ^ 396) → ℝ := fun u =>
    (quadraticChar (ZMod p521_p)
      (((u.val : ZMod p521_p) + s₁) ^ 3 + (-3 : ZMod p521_p) * ((u.val : ZMod p521_p) + s₁) +
        (p521_b : ZMod p521_p)) : ℝ) *
    (quadraticChar (ZMod p521_p)
      (((u.val : ZMod p521_p) + s₂) ^ 3 + (-3 : ZMod p521_p) * ((u.val : ZMod p521_p) + s₂) +
        (p521_b : ZMod p521_p)) : ℝ)
  let c₀ : Fin (2 ^ 396) := ⟨2 ^ 396 - 1, Nat.sub_lt (Nat.two_pow_pos 396) zero_lt_one⟩
  have hdiff_pt : ∀ u : Fin (2 ^ 396), |M u - L u| ≤ if u = c₀ then (2 : ℝ) else 0 := fun u => by
    have hdecode : ∀ v : Fin (2 ^ bSplit),
        p521SplitSignMatrix 396 bSplit u v = (boolSign (isValidP521XNat (u.val + 2 ^ 396 * v.val)) : ℝ) := fun v => by
      unfold p521SplitSignMatrix boolSignMatrix isValidP521XBool splitLowBits
      simp only [Matrix.of_apply, mul_zero, add_zero]
      rw [decodeNat_encodeNat 521 _ (hlt_521 u v)]
    by_cases hmem : u = c₀
    · simp only [hmem, ↓reduceIte]
      have hM1 : |M c₀| ≤ 1 := by
        dsimp only [M, p521SplitSignMatrix]
        rw [abs_mul, (isSignMatrix_boolSignMatrix _).abs_eq_one,
          (isSignMatrix_boolSignMatrix _).abs_eq_one, mul_one]
      have hL1 : |L c₀| ≤ 1 := by
        dsimp only [L]; rw [abs_mul]
        have hq : ∀ z : ZMod p521_p, |(quadraticChar (ZMod p521_p) z : ℝ)| ≤ 1 := fun z => by
          by_cases hz : z = 0
          · rw [hz, MulChar.map_zero]; norm_num
          · rcases quadraticChar_dichotomy hz with h1 | hm1
            · rw [h1]; norm_num
            · rw [hm1]; norm_num
        exact (mul_le_mul (hq _) (hq _) (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
      calc |M c₀ - L c₀| ≤ |M c₀| + |L c₀| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add hM1 hL1
        _ = 2 := by norm_num
    · simp only [hmem, ↓reduceIte]
      have hu_lt_max : u.val < 2 ^ 396 - 1 := by
        have hu1 := u.isLt
        by_contra hge
        exact hmem (Fin.ext (by dsimp [c₀]; omega))
      have hlt_p : ∀ v : Fin (2 ^ bSplit), u.val + 2 ^ 396 * v.val < p521_p := fun v => by
        have hv1 : v.val ≤ 2 ^ 125 - 1 := by
          have hvlt := v.isLt; have hpow : 2 ^ bSplit ≤ 2 ^ 125 := Nat.pow_le_pow_right (by decide) hb; omega
        have hmul : 2 ^ 396 * v.val ≤ 2 ^ 396 * (2 ^ 125 - 1) := Nat.mul_le_mul_left _ hv1
        have hsum : (2 ^ 396 - 1) + 2 ^ 396 * (2 ^ 125 - 1) = p521_p := by norm_num [p521_p]
        omega
      have hEq : M u = L u := by
        dsimp only [M, L]
        rw [hdecode v₁, hdecode v₂,
          p521_boolSign_eq_neg_quadChar (hlt_p v₁),
          p521_boolSign_eq_neg_quadChar (hlt_p v₂), neg_mul_neg]
        simp [s₁, s₂, Nat.cast_add, Nat.cast_mul]
      rw [hEq, sub_self, abs_zero]
  have hdiff_sum : |∑ u : Fin (2 ^ 396), M u - ∑ u : Fin (2 ^ 396), L u| ≤ 2 := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ u : Fin (2 ^ 396), (M u - L u)|
        ≤ ∑ u : Fin (2 ^ 396), |M u - L u| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ u : Fin (2 ^ 396), (if u = c₀ then (2 : ℝ) else 0) :=
          Finset.sum_le_sum fun u _ => hdiff_pt u
      _ = 2 := sum_ite_eq_const_fin c₀ (2 : ℝ)
  have hweil := p521_pair_quadChar_sum_396_le hs_ne
  have h2_le : (2 : ℝ) ≤ (0.1 : ℝ) * (2 : ℝ) ^ (260 : ℕ) := by
    have h0 : (2 : ℝ) ≤ (0.1 : ℝ) * (2 : ℝ) ^ (5 : ℕ) := by norm_num
    have hpow : (2 : ℝ) ^ (5 : ℕ) ≤ (2 : ℝ) ^ (260 : ℕ) := pow_le_pow_right₀ (by norm_num) (by decide)
    have hmul := mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 0.1)
    linarith only [h0, hmul]
  exact (abs_le_of_abs_sub_le hdiff_sum hweil).trans (by linarith only [h2_le])

private theorem p521_gram_offdiag_partial_le (v₁ v₂ : Fin (2 ^ 125)) (hne : v₁ ≠ v₂) :
    let Mp := partialSignMatrix p521ValidBox396_125
      (fun u v => isValidP521XBool (splitLowBits 396 125 521 0 u v))
    |∑ u : Fin (2 ^ 396), Mp u v₁ * Mp u v₂| ≤ (1495 : ℝ) * (2 : ℝ) ^ (260 : ℕ) := by
  intro Mp
  have hlt_521 : ∀ (u : Fin (2 ^ 396)) (v : Fin (2 ^ 125)), u.val + 2 ^ 396 * v.val < 2 ^ 521 := fun u v => by
    have h1 := split_idx_lt_two_pow_add u v
    rwa [show 396 + 125 = 521 by decide] at h1
  let s₁ : ZMod p521_p := ((2 ^ 396 * v₁.val : ℕ) : ZMod p521_p)
  let s₂ : ZMod p521_p := ((2 ^ 396 * v₂.val : ℕ) : ZMod p521_p)
  have hs_lt : ∀ v : Fin (2 ^ 125), 2 ^ 396 * v.val < p521_p := fun v => by
    have h1 : 2 ^ 396 * v.val ≤ 2 ^ 396 * (2 ^ 125 - 1) := Nat.mul_le_mul_left _ (Nat.le_pred_of_lt v.isLt)
    have h2 : 2 ^ 396 * (2 ^ 125 - 1) < p521_p := by norm_num [p521_p]
    exact lt_of_le_of_lt h1 h2
  have hs_ne : s₁ ≠ s₂ := fun heq => by
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (hs_lt v₁), ZMod.val_natCast_of_lt (hs_lt v₂)] at hval
    exact hne (Fin.ext (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos 396) hval))
  let M : Fin (2 ^ 396) → ℝ := fun u => Mp u v₁ * Mp u v₂
  let L : Fin (2 ^ 396) → ℝ := fun u =>
    (quadraticChar (ZMod p521_p)
      (((u.val : ZMod p521_p) + s₁) ^ 3 + (-3 : ZMod p521_p) * ((u.val : ZMod p521_p) + s₁) +
        (p521_b : ZMod p521_p)) : ℝ) *
    (quadraticChar (ZMod p521_p)
      (((u.val : ZMod p521_p) + s₂) ^ 3 + (-3 : ZMod p521_p) * ((u.val : ZMod p521_p) + s₂) +
        (p521_b : ZMod p521_p)) : ℝ)
  let c₀ : Fin (2 ^ 396) := ⟨2 ^ 396 - 1, Nat.sub_lt (Nat.two_pow_pos 396) zero_lt_one⟩
  have hdiff_pt : ∀ u : Fin (2 ^ 396), |M u - L u| ≤ if u = c₀ then (2 : ℝ) else 0 := fun u => by
    by_cases hmem : u = c₀
    · simp only [hmem, ↓reduceIte]
      have hMp1 : ∀ v : Fin (2 ^ 125), |Mp c₀ v| ≤ 1 := fun v =>
        partialSignMatrix_abs_le_one p521ValidBox396_125 _ c₀ v
      have hM1 : |M c₀| ≤ 1 := by
        dsimp only [M]; rw [abs_mul]
        exact (mul_le_mul (hMp1 v₁) (hMp1 v₂) (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
      have hL1 : |L c₀| ≤ 1 := by
        dsimp only [L]; rw [abs_mul]
        have hq : ∀ z : ZMod p521_p, |(quadraticChar (ZMod p521_p) z : ℝ)| ≤ 1 := fun z => by
          by_cases hz : z = 0
          · rw [hz, MulChar.map_zero]; norm_num
          · rcases quadraticChar_dichotomy hz with h1 | hm1
            · rw [h1]; norm_num
            · rw [hm1]; norm_num
        exact (mul_le_mul (hq _) (hq _) (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
      calc |M c₀ - L c₀| ≤ |M c₀| + |L c₀| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add hM1 hL1
        _ = 2 := by norm_num
    · simp only [hmem, ↓reduceIte]
      have hu_lt_max : u.val < 2 ^ 396 - 1 := by
        have hu1 := u.isLt; by_contra hge; exact hmem (Fin.ext (by dsimp [c₀]; omega))
      have hlt_p : ∀ v : Fin (2 ^ 125), u.val + 2 ^ 396 * v.val < p521_p := fun v => by
        have hv1 : v.val ≤ 2 ^ 125 - 1 := Nat.le_pred_of_lt v.isLt
        have hmul : 2 ^ 396 * v.val ≤ 2 ^ 396 * (2 ^ 125 - 1) := Nat.mul_le_mul_left _ hv1
        have hsum : (2 ^ 396 - 1) + 2 ^ 396 * (2 ^ 125 - 1) = p521_p := by norm_num [p521_p]
        omega
      have hMp_eq : ∀ v : Fin (2 ^ 125), Mp u v = (boolSign (isValidP521XNat (u.val + 2 ^ 396 * v.val)) : ℝ) := fun v => by
        have hin : (u, v) ∈ p521ValidBox396_125 := (p521ValidBox396_125_mem_iff (u, v)).mpr (hlt_p v)
        dsimp only [Mp]
        rw [partialSignMatrix_eq_boolSign_of_mem hin]
        unfold isValidP521XBool splitLowBits
        simp only [mul_zero, add_zero]
        rw [decodeNat_encodeNat 521 _ (hlt_521 u v)]
      have hEq : M u = L u := by
        dsimp only [M, L]
        rw [hMp_eq v₁, hMp_eq v₂,
          p521_boolSign_eq_neg_quadChar (hlt_p v₁),
          p521_boolSign_eq_neg_quadChar (hlt_p v₂), neg_mul_neg]
        simp [s₁, s₂, Nat.cast_add, Nat.cast_mul]
      rw [hEq, sub_self, abs_zero]
  have hdiff_sum : |∑ u : Fin (2 ^ 396), M u - ∑ u : Fin (2 ^ 396), L u| ≤ 2 := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ u : Fin (2 ^ 396), (M u - L u)|
        ≤ ∑ u : Fin (2 ^ 396), |M u - L u| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ u : Fin (2 ^ 396), (if u = c₀ then (2 : ℝ) else 0) :=
          Finset.sum_le_sum fun u _ => hdiff_pt u
      _ = 2 := sum_ite_eq_const_fin c₀ (2 : ℝ)
  have hweil := p521_pair_quadChar_sum_396_le hs_ne
  have h2_le : (2 : ℝ) ≤ (0.1 : ℝ) * (2 : ℝ) ^ (260 : ℕ) := by
    have h0 : (2 : ℝ) ≤ (0.1 : ℝ) * (2 : ℝ) ^ (5 : ℕ) := by norm_num
    have hpow : (2 : ℝ) ^ (5 : ℕ) ≤ (2 : ℝ) ^ (260 : ℕ) := pow_le_pow_right₀ (by norm_num) (by decide)
    have hmul := mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 0.1)
    linarith only [h0, hmul]
  exact (abs_le_of_abs_sub_le hdiff_sum hweil).trans (by linarith only [h2_le])

private theorem stairConst_2pow125_le : stairConst (2 ^ 125) ≤ (56.22 : ℝ) := by
  have h := stairConst_two_pow_sharp (b := 125) (by decide)
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have h4pi : 4 / Real.pi ≤ 4 / 3.1415 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi_lo.le
  have hnn : 0 ≤ (1 : ℝ) + (1 / 2 : ℝ) * ((125 - 1 : ℕ) : ℝ) * Real.log 2 := by
    have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num); positivity
  have hle : (1 : ℝ) + (1 / 2 : ℝ) * ((125 - 1 : ℕ) : ℝ) * Real.log 2 ≤ 1 + 62 * 0.6931471808 := by
    have : ((125 - 1 : ℕ) : ℝ) = 124 := by norm_num
    rw [this]; linarith
  have hprod := mul_le_mul h4pi hle hnn (by norm_num)
  calc stairConst (2 ^ 125)
      ≤ (4 / Real.pi) * (1 + (1 / 2 : ℝ) * ((125 - 1 : ℕ) : ℝ) * Real.log 2) + Real.pi / 14 := h
    _ ≤ (4 / 3.1415 : ℝ) * (1 + 62 * 0.6931471808) + 3.1416 / 14 := by linarith
    _ ≤ 56.22 := by norm_num

/-- Kernel-verified sufficient Muroga upper bound at `s = 32`:
`murogaWeightBound 32 ≤ 86,600,000,000,000,000` (exact integer value `84,658,413,408,151,360`
confirmed independently in `verify_track26.py`). -/
theorem murogaWeightBound_32_le_86600T : murogaWeightBound 32 ≤ 86600000000000000 :=
  murogaWeightBound_le_of_pow_lt (K := 2645575419004730) (by norm_num) (by norm_num)

/-- **Upgrade B9a (Part 1) — Strict Sub-Domain `(396, 124)` (`< 2^520 < p521_p`) Single-Key
`NIST P-521` `signRank` & `UPP` Floors (100% Unconditional, Zero Hypotheses!):**
Every entry `(u, v) ∈ Fin (2^396) × Fin (2^124)` satisfies `u + 2^396 * v < 2^520 < p521_p`:
- **`2 ^ 61 < signRank (p521SplitSignMatrix 396 124)`** (`> 3.94 × 10^{18}`),
- **`62 ≤ P.depth`** for EVERY `UPPProtocol (Fin (2 ^ 396)) (Fin (2 ^ 124))`. -/
theorem p521_unconditional_singleKey_exp_floors_396_124 :
    3940000000000000000 < signRank (p521SplitSignMatrix 396 124) ∧
    2 ^ 61 < signRank (p521SplitSignMatrix 396 124) ∧
    (∀ P : UPPProtocol (Fin (2 ^ 396)) (Fin (2 ^ 124)),
      P.Computes (fun u v => isValidP521XBool (splitLowBits 396 124 521 0 u v)) → 62 ≤ P.depth) := by
  set B : ℝ := Real.sqrt ((2 : ℝ) ^ (396 : ℕ) + ((2 ^ 124 - 1 : ℕ) : ℝ) * ((1495 : ℝ) * (2 : ℝ) ^ (260 : ℕ)))
  have hB : HasOpNormLe (p521SplitSignMatrix 396 124) B :=
    hasOpNormLe_of_gram_offdiag_fin (p521SplitSignMatrix 396 124) ((1495 : ℝ) * (2 : ℝ) ^ (260 : ℕ))
      (by positivity)
      (fun u v => by
        unfold p521SplitSignMatrix
        rw [← sq, (isSignMatrix_boolSignMatrix _).sq_eq_one u v])
      (fun v₁ v₂ hne => p521_gram_offdiag_total_le (by decide) v₁ v₂ hne)
  have hB_le : B ≤ (1.1684 : ℝ) * (2 : ℝ) ^ (198 : ℕ) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hsub : ((2 ^ 124 - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (124 : ℕ) := by exact_mod_cast Nat.sub_le (2 ^ 124) 1
    have hpow1 : (2 : ℝ) ^ (124 : ℕ) * ((1495 : ℝ) * (2 : ℝ) ^ (260 : ℕ)) =
        (1495 : ℝ) * (2 : ℝ) ^ (384 : ℕ) := by
      have : (2 : ℝ) ^ (124 : ℕ) * (2 : ℝ) ^ (260 : ℕ) = (2 : ℝ) ^ (384 : ℕ) := by rw [← pow_add]
      calc (2 : ℝ) ^ (124 : ℕ) * ((1495 : ℝ) * (2 : ℝ) ^ (260 : ℕ))
          = 1495 * ((2 : ℝ) ^ (124 : ℕ) * (2 : ℝ) ^ (260 : ℕ)) := by ring
        _ = 1495 * (2 : ℝ) ^ (384 : ℕ) := by rw [this]
    have hpow2 : (2 : ℝ) ^ (396 : ℕ) = (4096 : ℝ) * (2 : ℝ) ^ (384 : ℕ) := by
      rw [show (396 : ℕ) = 12 + 384 by decide, pow_add]; norm_num
    have hpow3 : ((1.1684 : ℝ) * (2 : ℝ) ^ (198 : ℕ)) ^ 2 = (1.1684 ^ 2 * 4096 : ℝ) * (2 : ℝ) ^ (384 : ℕ) := by
      have : ((2 : ℝ) ^ (198 : ℕ)) ^ 2 = (2 : ℝ) ^ (396 : ℕ) := by rw [← pow_mul]
      calc ((1.1684 : ℝ) * (2 : ℝ) ^ (198 : ℕ)) ^ 2
          = (1.1684 : ℝ) ^ 2 * ((2 : ℝ) ^ (198 : ℕ)) ^ 2 := by ring
        _ = (1.1684 : ℝ) ^ 2 * (4096 * (2 : ℝ) ^ (384 : ℕ)) := by rw [this, hpow2]
        _ = (1.1684 ^ 2 * 4096 : ℝ) * (2 : ℝ) ^ (384 : ℕ) := by ring
    have hmul := mul_le_mul_of_nonneg_right hsub (by positivity : (0 : ℝ) ≤ (1495 : ℝ) * (2 : ℝ) ^ (260 : ℕ))
    rw [hpow3]
    have hcm := mul_le_mul_of_nonneg_right (by norm_num : (4096 + 1495 : ℝ) ≤ (1.1684 ^ 2 * 4096 : ℝ))
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (384 : ℕ))
    calc (2 : ℝ) ^ (396 : ℕ) + ((2 ^ 124 - 1 : ℕ) : ℝ) * ((1495 : ℝ) * (2 : ℝ) ^ (260 : ℕ))
        ≤ (2 : ℝ) ^ (396 : ℕ) + (2 : ℝ) ^ (124 : ℕ) * ((1495 : ℝ) * (2 : ℝ) ^ (260 : ℕ)) := add_le_add le_rfl hmul
      _ = (4096 + 1495 : ℝ) * (2 : ℝ) ^ (384 : ℕ) := by rw [hpow1, hpow2]; ring
      _ ≤ (1.1684 ^ 2 * 4096 : ℝ) * (2 : ℝ) ^ (384 : ℕ) := hcm
  have hcard_eq : (Fintype.card (Fin (2 ^ 396)) : ℝ) * (Fintype.card (Fin (2 ^ 124)) : ℝ) =
      (2 : ℝ) ^ (520 : ℕ) := by
    rw [Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_add]
  have hSR : Real.sqrt ((2 : ℝ) ^ (520 : ℕ)) ≤ (signRank (p521SplitSignMatrix 396 124) : ℝ) * B := by
    have h := forster_signRank_lower_bound_signRank (isSignMatrix_boolSignMatrix _) hB
    rwa [hcard_eq] at h
  have hSR_gt : 3940000000000000000 < signRank (p521SplitSignMatrix 396 124) := by
    by_contra hle
    have hd : (signRank (p521SplitSignMatrix 396 124) : ℝ) ≤ 3940000000000000000 := by
      exact_mod_cast (not_lt.mp hle)
    have h1 : Real.sqrt ((2 : ℝ) ^ (520 : ℕ)) ≤ (3940000000000000000 : ℝ) * ((1.1684 : ℝ) * (2 : ℝ) ^ (198 : ℕ)) :=
      hSR.trans (mul_le_mul hd hB_le (Real.sqrt_nonneg _) (by norm_num))
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rw [Real.sq_sqrt (by positivity)] at hsq
    have hpow : (2 : ℝ) ^ (520 : ℕ) = (2 : ℝ) ^ (124 : ℕ) * ((2 : ℝ) ^ (198 : ℕ)) ^ 2 := by
      rw [← pow_mul, ← pow_add]
    have hnum : (3940000000000000000 * 1.1684 : ℝ) ^ 2 < (2 : ℝ) ^ (124 : ℕ) := by norm_num
    have hcontra : ((3940000000000000000 : ℝ) * ((1.1684 : ℝ) * (2 : ℝ) ^ (198 : ℕ))) ^ 2 <
        (2 : ℝ) ^ (520 : ℕ) := by
      rw [hpow, show ((3940000000000000000 : ℝ) * ((1.1684 : ℝ) * (2 : ℝ) ^ (198 : ℕ))) ^ 2 =
          (3940000000000000000 * 1.1684 : ℝ) ^ 2 * ((2 : ℝ) ^ (198 : ℕ)) ^ 2 by ring]
      exact mul_lt_mul_of_pos_right hnum (by positivity)
    exact not_lt_of_ge hsq hcontra
  have hSR61 : 2 ^ 61 < signRank (p521SplitSignMatrix 396 124) := lt_trans (by norm_num) hSR_gt
  refine ⟨hSR_gt, hSR61, fun P hP => ?_⟩
  have hle := (upp_signRank_le P _ hP).1.trans (upp_signRank_le P _ hP).2
  have hgt : 2 ^ 61 < 2 ^ P.depth := lt_of_lt_of_le hSR61 hle
  have hlt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hgt
  omega

/-- **Upgrade B9a (Part 2 — Flagship) — 100% Unconditional, Zero-Hypothesis Single-Key `NIST P-521`
Circuit Floors on the Full 521-Bit Mersenne Split `(396, 125)`:**
Unconditionally (ZERO unproved primality/order/weight hypotheses; standard Lean foundations only):
1. **`4,950,000,000,000,000,000 < signRank (p521SplitSignMatrix 396 125)`** (**`> 2 ^ 62`**!),
2. **`63 ≤ P.depth`** for EVERY `UPPProtocol (Fin (2 ^ 396)) (Fin (2 ^ 125))`,
3. **`86,600,000,000,000,000 < ∑ j, (wTop j).natAbs`** (**`> 2 ^ 56 > 7.20 × 10^{16}`**,
   `> 2 ^ 55 > 3.60 × 10^{16}`) for EVERY unbounded-weight `THR_W ∘ RealLTF` agreeing with
   `isValidP521XBool` on `∀ x < p521_p` (arbitrary real weights on all bottom `RealLTF` gates!),
4. **`86,600,000,000,000,000 < s`** (**`> 2 ^ 56` arbitrary-real-weight majority voters!**) for EVERY
   `Depth2MajCircuit 521 s`, `TH_t^s ∘ RealLTF`, and `MAJ_s ∘ RealLTF` agreeing on `∀ x < p521_p`! -/
theorem p521_unconditional_singleKey_exp_floors_396_125 :
    (4950000000000000000 < signRank (p521SplitSignMatrix 396 125) ∧
      2 ^ 62 < signRank (p521SplitSignMatrix 396 125)) ∧
    (∀ P : UPPProtocol (Fin (2 ^ 396)) (Fin (2 ^ 125)),
      P.Computes (fun u v => isValidP521XBool (splitLowBits 396 125 521 0 u v)) → 63 ≤ P.depth) ∧
    (∀ (s : ℕ) (g : Fin s → RealLTF 521) (wTop : Fin s → ℤ) (θTop : ℤ),
      (∀ x < p521_p, evalLTF wTop θTop (fun j => (g j).eval (encodeNat 521 x)) =
        isValidP521XBool (encodeNat 521 x)) →
      86600000000000000 < ∑ j : Fin s, (wTop j).natAbs ∧
      2 ^ 56 < ∑ j : Fin s, (wTop j).natAbs ∧
      2 ^ 55 < ∑ j : Fin s, (wTop j).natAbs) ∧
    (∀ (s : ℕ) (C : Depth2MajCircuit 521 s),
      (∀ x < p521_p, C.eval (encodeNat 521 x) = isValidP521XBool (encodeNat 521 x)) →
      86600000000000000 < s ∧ 2 ^ 56 < s ∧ 2 ^ 55 < s) := by
  set B : ℝ := Real.sqrt ((2 : ℝ) ^ (396 : ℕ) + ((2 ^ 125 - 1 : ℕ) : ℝ) * ((1495 : ℝ) * (2 : ℝ) ^ (260 : ℕ)))
  have hB_le : B ≤ (1.3153 : ℝ) * (2 : ℝ) ^ (198 : ℕ) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hsub : ((2 ^ 125 - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (125 : ℕ) := by exact_mod_cast Nat.sub_le (2 ^ 125) 1
    have hpow1 : (2 : ℝ) ^ (125 : ℕ) * ((1495 : ℝ) * (2 : ℝ) ^ (260 : ℕ)) =
        (1495 : ℝ) * (2 : ℝ) ^ (385 : ℕ) := by
      have : (2 : ℝ) ^ (125 : ℕ) * (2 : ℝ) ^ (260 : ℕ) = (2 : ℝ) ^ (385 : ℕ) := by rw [← pow_add]
      calc (2 : ℝ) ^ (125 : ℕ) * ((1495 : ℝ) * (2 : ℝ) ^ (260 : ℕ))
          = 1495 * ((2 : ℝ) ^ (125 : ℕ) * (2 : ℝ) ^ (260 : ℕ)) := by ring
        _ = 1495 * (2 : ℝ) ^ (385 : ℕ) := by rw [this]
    have hpow2 : (2 : ℝ) ^ (396 : ℕ) = (2048 : ℝ) * (2 : ℝ) ^ (385 : ℕ) := by
      rw [show (396 : ℕ) = 11 + 385 by decide, pow_add]; norm_num
    have hpow3 : ((1.3153 : ℝ) * (2 : ℝ) ^ (198 : ℕ)) ^ 2 = (1.3153 ^ 2 * 2048 : ℝ) * (2 : ℝ) ^ (385 : ℕ) := by
      have : ((2 : ℝ) ^ (198 : ℕ)) ^ 2 = (2 : ℝ) ^ (396 : ℕ) := by rw [← pow_mul]
      calc ((1.3153 : ℝ) * (2 : ℝ) ^ (198 : ℕ)) ^ 2
          = (1.3153 : ℝ) ^ 2 * ((2 : ℝ) ^ (198 : ℕ)) ^ 2 := by ring
        _ = (1.3153 : ℝ) ^ 2 * (2048 * (2 : ℝ) ^ (385 : ℕ)) := by rw [this, hpow2]
        _ = (1.3153 ^ 2 * 2048 : ℝ) * (2 : ℝ) ^ (385 : ℕ) := by ring
    have hmul := mul_le_mul_of_nonneg_right hsub (by positivity : (0 : ℝ) ≤ (1495 : ℝ) * (2 : ℝ) ^ (260 : ℕ))
    rw [hpow3]
    have hcm := mul_le_mul_of_nonneg_right (by norm_num : (2048 + 1495 : ℝ) ≤ (1.3153 ^ 2 * 2048 : ℝ))
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (385 : ℕ))
    calc (2 : ℝ) ^ (396 : ℕ) + ((2 ^ 125 - 1 : ℕ) : ℝ) * ((1495 : ℝ) * (2 : ℝ) ^ (260 : ℕ))
        ≤ (2 : ℝ) ^ (396 : ℕ) + (2 : ℝ) ^ (125 : ℕ) * ((1495 : ℝ) * (2 : ℝ) ^ (260 : ℕ)) := add_le_add le_rfl hmul
      _ = (2048 + 1495 : ℝ) * (2 : ℝ) ^ (385 : ℕ) := by rw [hpow1, hpow2]; ring
      _ ≤ (1.3153 ^ 2 * 2048 : ℝ) * (2 : ℝ) ^ (385 : ℕ) := hcm
  have hB_tot : HasOpNormLe (p521SplitSignMatrix 396 125) B :=
    hasOpNormLe_of_gram_offdiag_fin (p521SplitSignMatrix 396 125) ((1495 : ℝ) * (2 : ℝ) ^ (260 : ℕ))
      (by positivity)
      (fun u v => by
        unfold p521SplitSignMatrix
        rw [← sq, (isSignMatrix_boolSignMatrix _).sq_eq_one u v])
      (fun v₁ v₂ hne => p521_gram_offdiag_total_le le_rfl v₁ v₂ hne)
  have hB_part : HasOpNormLe (partialSignMatrix p521ValidBox396_125
      (fun u v => isValidP521XBool (splitLowBits 396 125 521 0 u v))) B :=
    hasOpNormLe_of_gram_offdiag_fin
      (partialSignMatrix p521ValidBox396_125 (fun u v => isValidP521XBool (splitLowBits 396 125 521 0 u v)))
      ((1495 : ℝ) * (2 : ℝ) ^ (260 : ℕ)) (by positivity)
      (fun u v => partialSignMatrix_sq_le_one p521ValidBox396_125 _ u v)
      (fun v₁ v₂ hne => p521_gram_offdiag_partial_le v₁ v₂ hne)
  have hcard_eq : (Fintype.card (Fin (2 ^ 396)) : ℝ) * (Fintype.card (Fin (2 ^ 125)) : ℝ) =
      (2 : ℝ) ^ (521 : ℕ) := by
    rw [Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_add]
  have hSR : Real.sqrt ((2 : ℝ) ^ (521 : ℕ)) ≤ (signRank (p521SplitSignMatrix 396 125) : ℝ) * B := by
    have h := forster_signRank_lower_bound_signRank (isSignMatrix_boolSignMatrix _) hB_tot
    rwa [hcard_eq] at h
  have hSR_gt : 4950000000000000000 < signRank (p521SplitSignMatrix 396 125) := by
    by_contra hle
    have hd : (signRank (p521SplitSignMatrix 396 125) : ℝ) ≤ 4950000000000000000 := by
      exact_mod_cast (not_lt.mp hle)
    have h1 : Real.sqrt ((2 : ℝ) ^ (521 : ℕ)) ≤ (4950000000000000000 : ℝ) * ((1.3153 : ℝ) * (2 : ℝ) ^ (198 : ℕ)) :=
      hSR.trans (mul_le_mul hd hB_le (Real.sqrt_nonneg _) (by norm_num))
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rw [Real.sq_sqrt (by positivity)] at hsq
    have hpow : (2 : ℝ) ^ (521 : ℕ) = (2 : ℝ) ^ (125 : ℕ) * ((2 : ℝ) ^ (198 : ℕ)) ^ 2 := by
      rw [← pow_mul, ← pow_add]
    have hnum : (4950000000000000000 * 1.3153 : ℝ) ^ 2 < (2 : ℝ) ^ (125 : ℕ) := by norm_num
    have hcontra : ((4950000000000000000 : ℝ) * ((1.3153 : ℝ) * (2 : ℝ) ^ (198 : ℕ))) ^ 2 <
        (2 : ℝ) ^ (521 : ℕ) := by
      rw [hpow, show ((4950000000000000000 : ℝ) * ((1.3153 : ℝ) * (2 : ℝ) ^ (198 : ℕ))) ^ 2 =
          (4950000000000000000 * 1.3153 : ℝ) ^ 2 * ((2 : ℝ) ^ (198 : ℕ)) ^ 2 by ring]
      exact mul_lt_mul_of_pos_right hnum (by positivity)
    exact not_lt_of_ge hsq hcontra
  have hSR62 : 2 ^ 62 < signRank (p521SplitSignMatrix 396 125) := lt_trans (by norm_num) hSR_gt
  have hsqrt521 : Real.sqrt ((2 : ℝ) ^ (521 : ℕ)) ≤ (1.41422 : ℝ) * (2 : ℝ) ^ (260 : ℕ) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have h2 : (2 : ℝ) ^ (521 : ℕ) = 2 * ((2 : ℝ) ^ (260 : ℕ)) ^ 2 := by
      rw [← pow_mul, show (521 : ℕ) = 1 + 260 * 2 by decide, pow_add, pow_one]
    have hsq : ((1.41422 : ℝ) * (2 : ℝ) ^ (260 : ℕ)) ^ 2 = (1.41422 ^ 2 : ℝ) * ((2 : ℝ) ^ (260 : ℕ)) ^ 2 := by ring
    rw [h2, hsq]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hp_lo : (1.99999 : ℝ) * (2 : ℝ) ^ (520 : ℕ) ≤ (p521_p : ℝ) := by
    have hnat : 199999 * 2 ^ 520 ≤ 100000 * p521_p := by norm_num [p521_p]
    have hR : ((199999 * 2 ^ 520 : ℕ) : ℝ) ≤ ((100000 * p521_p : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hR; linarith
  have hpow458 : (2 : ℝ) ^ (198 : ℕ) * (2 : ℝ) ^ (260 : ℕ) = (2 : ℝ) ^ (458 : ℕ) := by rw [← pow_add]
  have hpow520 : (2 : ℝ) ^ (520 : ℕ) = (2 : ℝ) ^ (62 : ℕ) * (2 : ℝ) ^ (458 : ℕ) := by rw [← pow_add]
  have hlt_V : B * Real.sqrt ((Fintype.card (Fin (2 ^ 396)) : ℝ) * (Fintype.card (Fin (2 ^ 125)) : ℝ)) <
      (p521ValidBox396_125.card : ℝ) := by
    rw [hcard_eq, p521ValidBox396_125_card]
    have h1 : B * Real.sqrt ((2 : ℝ) ^ (521 : ℕ)) ≤ (1.3153 * 1.41422 : ℝ) * (2 : ℝ) ^ (458 : ℕ) := by
      have hm := mul_le_mul hB_le hsqrt521 (Real.sqrt_nonneg _) (by positivity)
      refine hm.trans_eq ?_
      calc (1.3153 * (2 : ℝ) ^ (198 : ℕ)) * (1.41422 * (2 : ℝ) ^ (260 : ℕ))
          = (1.3153 * 1.41422 : ℝ) * ((2 : ℝ) ^ (198 : ℕ) * (2 : ℝ) ^ (260 : ℕ)) := by ring
        _ = (1.3153 * 1.41422 : ℝ) * (2 : ℝ) ^ (458 : ℕ) := by rw [hpow458]
    have hnum : (1.3153 * 1.41422 : ℝ) < (1.99999 : ℝ) * (2 : ℝ) ^ (62 : ℕ) := by norm_num
    have h2 : (1.3153 * 1.41422 : ℝ) * (2 : ℝ) ^ (458 : ℕ) < (1.99999 : ℝ) * (2 : ℝ) ^ (520 : ℕ) := by
      rw [hpow520, show (1.99999 : ℝ) * ((2 : ℝ) ^ (62 : ℕ) * (2 : ℝ) ^ (458 : ℕ)) =
          ((1.99999 : ℝ) * (2 : ℝ) ^ (62 : ℕ)) * (2 : ℝ) ^ (458 : ℕ) by ring]
      exact mul_lt_mul_of_pos_right hnum (by positivity)
    exact (h1.trans_lt h2).trans_le hp_lo
  have : Nonempty (Fin (2 ^ 125)) := ⟨⟨0, Nat.two_pow_pos 125⟩⟩
  have hW_gt : ∀ W : ℕ,
      (p521ValidBox396_125.card : ℝ) ≤
        (W : ℝ) * (stairConst (2 ^ 125) + 1) * B * Real.sqrt ((2 : ℝ) ^ (521 : ℕ)) →
      86600000000000000 < W := by
    intro W hW
    rw [p521ValidBox396_125_card] at hW
    have hsc : stairConst (2 ^ 125) + 1 ≤ (57.22 : ℝ) := by linarith [stairConst_2pow125_le]
    have hsc_nn : 0 ≤ stairConst (2 ^ 125) + 1 := by linarith [stairConst_nonneg_local (2 ^ 125)]
    by_contra hle
    have hWR : (W : ℝ) ≤ 86600000000000000 := by exact_mod_cast (not_lt.mp hle)
    have h1 : (p521_p : ℝ) ≤
        ((86600000000000000 : ℝ) * 57.22 * 1.3153 * 1.41422) * (2 : ℝ) ^ (458 : ℕ) := by
      have hm1 := mul_le_mul (mul_le_mul hWR hsc hsc_nn (by norm_num)) hB_le (Real.sqrt_nonneg _) (by positivity)
      have hm2 := mul_le_mul hm1 hsqrt521 (Real.sqrt_nonneg _) (by positivity)
      refine hW.trans (hm2.trans_eq ?_)
      calc ((86600000000000000 : ℝ) * 57.22) * (1.3153 * (2 : ℝ) ^ (198 : ℕ)) * (1.41422 * (2 : ℝ) ^ (260 : ℕ))
          = (86600000000000000 * 57.22 * 1.3153 * 1.41422) * ((2 : ℝ) ^ (198 : ℕ) * (2 : ℝ) ^ (260 : ℕ)) := by ring
        _ = (86600000000000000 * 57.22 * 1.3153 * 1.41422) * (2 : ℝ) ^ (458 : ℕ) := by rw [hpow458]
    have hnum : (86600000000000000 : ℝ) * 57.22 * 1.3153 * 1.41422 < (1.99999 : ℝ) * (2 : ℝ) ^ (62 : ℕ) := by
      norm_num
    have hcontra : ((86600000000000000 : ℝ) * 57.22 * 1.3153 * 1.41422) * (2 : ℝ) ^ (458 : ℕ) <
        (1.99999 : ℝ) * (2 : ℝ) ^ (520 : ℕ) := by
      rw [hpow520, show (1.99999 : ℝ) * ((2 : ℝ) ^ (62 : ℕ) * (2 : ℝ) ^ (458 : ℕ)) =
          ((1.99999 : ℝ) * (2 : ℝ) ^ (62 : ℕ)) * (2 : ℝ) ^ (458 : ℕ) by ring]
      exact mul_lt_mul_of_pos_right hnum (by positivity)
    exact not_lt_of_ge hp_lo (h1.trans_lt hcontra)
  refine ⟨⟨hSR_gt, hSR62⟩, ?_, ?_, ?_⟩
  · intro P hP
    have hle := (upp_signRank_le P _ hP).1.trans (upp_signRank_le P _ hP).2
    have hgt : 2 ^ 62 < 2 ^ P.depth := lt_of_lt_of_le hSR62 hle
    have hlt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hgt
    omega
  · intro s g wTop θTop hC
    let T := intTopThrToSeparableLowBits 396 125 0 g wTop θTop
    have hT : ∀ q ∈ p521ValidBox396_125,
        T.eval q.1 q.2 = isValidP521XBool (splitLowBits 396 125 521 0 q.1 q.2) := fun q hq => by
      rw [intTopThrToSeparableLowBits_eval]
      unfold splitLowBits
      simpa only [mul_zero, add_zero] using hC (q.1.val + 2 ^ 396 * q.2.val) ((p521ValidBox396_125_mem_iff q).mp hq)
    have h := partial_thrOfLTF_weightSum_lower_uncond p521ValidBox396_125 T _ hB_part hT hlt_V
    rw [hcard_eq, Fintype.card_fin] at h
    have hgt := hW_gt _ h
    exact ⟨hgt, lt_trans (by norm_num) hgt, lt_trans (by norm_num) hgt⟩
  · intro s C hC
    let M := depth2MajToSeparableLowBits 396 125 0 C
    have hM : ∀ q ∈ p521ValidBox396_125,
        M.toThrOfLTF.eval q.1 q.2 = isValidP521XBool (splitLowBits 396 125 521 0 q.1 q.2) := fun q hq => by
      rw [MajOfLTF.eval_toThrOfLTF, depth2MajToSeparableLowBits_eval]
      unfold splitLowBits
      simpa only [mul_zero, add_zero] using hC (q.1.val + 2 ^ 396 * q.2.val) ((p521ValidBox396_125_mem_iff q).mp hq)
    have h := partial_thrOfLTF_weightSum_lower_uncond p521ValidBox396_125 M.toThrOfLTF _ hB_part hM hlt_V
    rw [hcard_eq, Fintype.card_fin, MajOfLTF.weightSum_toThrOfLTF] at h
    have hgt := hW_gt _ h
    exact ⟨hgt, lt_trans (by norm_num) hgt, lt_trans (by norm_num) hgt⟩

/-- **Upgrade B9a (Part 3 — Standalone `TH_t^s ∘ RealLTF` & Balanced `MAJ_s ∘ RealLTF`):**
Every unbounded-weight `Depth2MajCircuit 521 s`, `TH_t^s ∘ RealLTF`, and `MAJ_s ∘ RealLTF` agreeing
with `isValidP521XBool` on `∀ x < p521_p` requires **`86,600,000,000,000,000 < s`**
(**`> 2 ^ 56 > 7.20 × 10^{16}`** arbitrary-real-weight halfspaces!). -/
theorem p521_isValidP521X_unbounded_majOfLTF_gt_2pow56 :
    (∀ (s : ℕ) (C : Depth2MajCircuit 521 s),
      (∀ x < p521_p, C.eval (encodeNat 521 x) = isValidP521XBool (encodeNat 521 x)) →
      86600000000000000 < s ∧ 2 ^ 56 < s ∧ 2 ^ 55 < s) ∧
    (∀ (s t : ℕ) (g : Fin s → RealLTF 521),
      (∀ x < p521_p, evalThSRealLTF t g (encodeNat 521 x) = isValidP521XBool (encodeNat 521 x)) →
      86600000000000000 < s ∧ 2 ^ 56 < s) ∧
    (∀ (s : ℕ) (g : Fin s → RealLTF 521),
      (∀ x < p521_p, evalMajSRealLTF g (encodeNat 521 x) = isValidP521XBool (encodeNat 521 x)) →
      86600000000000000 < s ∧ 2 ^ 56 < s) := by
  refine ⟨p521_unconditional_singleKey_exp_floors_396_125.2.2.2, fun s t g hC => ?_, fun s g hC => ?_⟩
  · have h := p521_unconditional_singleKey_exp_floors_396_125.2.2.2 s ⟨g, (t : ℤ)⟩ fun x hx => by
      rw [← evalThSRealLTF_eq_depth2Maj]; exact hC x hx
    exact ⟨h.1, h.2.1⟩
  · have h := p521_unconditional_singleKey_exp_floors_396_125.2.2.2 s ⟨g, ((s / 2 + 1 : ℕ) : ℤ)⟩ fun x hx => by
      rw [← evalThSRealLTF_eq_depth2Maj]; exact hC x hx
    exact ⟨h.1, h.2.1⟩

/-- **Upgrade B9a (Part 4) — 100% Unconditional Completely Unrestricted `THR_s ∘ THR`
(`33 ≤ s` Layer-1 Gates, `34 ≤ TC0Circuit.size` Total Gates) on Single-Key `NIST P-521`:**
Wires our unconditional `86,600,000,000,000,000 < ∑ |wTop_j|` weight-sum floor directly into
Hadamard–Muroga integer-weight rounding (`murogaWeightBound 32 = 84,658,413,408,151,360 < 86.6 × 10^{15}`).
ZERO weight restrictions on EITHER layer, ZERO unproved primality/order hypotheses! -/
theorem p521_isValidP521X_unconditional_unrestricted_thrOfThr_ge_33 :
    (∀ (s : ℕ) (C : Depth2ThrCircuit 521 s),
      (∀ x < p521_p, C.eval (encodeNat 521 x) = isValidP521XBool (encodeNat 521 x)) →
      33 ≤ s) ∧
    (∀ (C : TC0Circuit 521 2),
      (∀ x < p521_p, C.eval (encodeNat 521 x) = isValidP521XBool (encodeNat 521 x)) →
      34 ≤ C.size) := by
  have hDepth2 : ∀ (s : ℕ) (C : Depth2ThrCircuit 521 s),
      (∀ x < p521_p, C.eval (encodeNat 521 x) = isValidP521XBool (encodeNat 521 x)) →
      33 ≤ s := by
    intro s C hC
    obtain ⟨wTop, θTop, hsum, hev⟩ := depth2Thr_to_intTop_muroga C
    have hgt : 86600000000000000 < murogaWeightBound s :=
      lt_of_lt_of_le
        ((p521_unconditional_singleKey_exp_floors_396_125.2.2.1 s C.bottom wTop θTop
          fun x hx => (hev (encodeNat 521 x)).trans (hC x hx)).1)
        hsum
    exact succ_le_of_murogaWeightBound_gt hgt murogaWeightBound_32_le_86600T
  refine ⟨hDepth2, fun C hC => ?_⟩
  obtain ⟨D, hDev⟩ := tc0Circuit_depth2_to_depth2Thr C
  have h33 : 33 ≤ C.size - 1 := hDepth2 (C.size - 1) D fun x hx => (hDev _).trans (hC x hx)
  omega

end UpgradeB9aSingleKeyP521


end P521Sweep.Proofs
