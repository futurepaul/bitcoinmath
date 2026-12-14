module

public import P521Sweep.Defs
public import P521Sweep.WeilCharSumEngine
public import P521Sweep.ForsterMurogaEngine

/-!
# Pure-Mathlib4 Weierstrass Shifted-Cubic Weil Helpers, `oddParitySign` DFT `L¹`, & Sharp Dyadic `stairConst`

Minimal extracted helpers required by Track 26:
1. `decodeNat_encodeNat` and `encodeNat_injective_on`.
2. Sharp 1D Pólya–Vinogradov interval Fourier `L¹` bound (`sum_norm_indicatorFourierSum_le_sharp`),
   universal shifted-cubic non-squareness (`weierstrass_cubic_shift_not_isSquare`), 1D AP character-sum
   bounds (`weierstrass_chi_ap_sum_abs_le`, `weierstrass_chi_shift_ap_sum_abs_le`), and the
   unconditional `chiMat` spectral norm bound (`weierstrass_chi_matrix_hasOpNormLe`).
3. Exact `oddParitySign` DFT `L¹` bound `≤ (2/π) ln q + 1` (`oddParitySign_fourier_L1_le`) and
   sharp dyadic staircase constant bound (`stairConst_two_pow_sharp`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

namespace P521Sweep

open scoped BigOperators Matrix Polynomial
open Finset Polynomial
open P521Sweep.WeilCharSumEngine

/-! ## 1. Binary Encoding / Decoding Identities -/

theorem decodeNat_encodeNat (w x : ℕ) (hx : x < 2 ^ w) :
    decodeNat (encodeNat w x) = x := by
  induction w generalizing x with
  | zero =>
    have hx0 : x = 0 := by simpa using hx
    subst hx0; simp [decodeNat]
  | succ w ih =>
    unfold decodeNat encodeNat
    rw [Fin.sum_univ_succ]
    have hlt : x / 2 < 2 ^ w := by rw [pow_succ'] at hx; omega
    have hrec := ih (x / 2) hlt
    unfold decodeNat encodeNat at hrec
    have hshift :
        (∑ i : Fin w, if x.testBit i.succ.val then 2 ^ i.succ.val else 0) =
          2 * (∑ i : Fin w, if (x / 2).testBit i.val then 2 ^ i.val else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have htb : x.testBit (i.val + 1) = (x / 2).testBit i.val := by
        rw [Nat.testBit_div_two]
      simp only [Fin.val_succ, htb, pow_succ']
      split_ifs <;> ring
    rw [hshift, hrec]
    have h0 : x.testBit 0 = (x % 2 == 1) := by
      rw [Nat.testBit_zero]; cases h : x % 2 with
      | zero => simp
      | succ k =>
        have hk : k = 0 := by omega
        subst hk; simp
    simp only [Fin.val_zero, pow_zero, h0]
    cases h : x % 2 with
    | zero => simp; omega
    | succ k =>
      have hk : k = 0 := by omega
      subst hk; simp; omega

theorem encodeNat_injective_on {w x y : ℕ} (hx : x < 2 ^ w) (hy : y < 2 ^ w)
    (h : encodeNat w x = encodeNat w y) : x = y := by
  have := congrArg decodeNat h
  rwa [decodeNat_encodeNat w x hx, decodeNat_encodeNat w y hy] at this



private lemma local_stdAddChar_natCast_eq_exp {m : ℕ} [NeZero m] (a : ℕ) :
    (ZMod.stdAddChar (a : ZMod m) : ℂ) =
      Complex.exp (Complex.I * ((2 * Real.pi * (a : ℝ) / (m : ℝ) : ℝ) : ℂ)) := by
  rw [← Int.cast_natCast a, ZMod.stdAddChar_coe]
  congr 1; push_cast; ring



/-! ## 2. Sharp Pólya–Vinogradov, Shifted-Cubic Non-Squareness, & `chiMat` Spectral Norm -/

private lemma sin_ge_sub_cube_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    t - t ^ 3 / 6 ≤ Real.sin t := by
  have h := Real.abs_sub_sin_le t
  rw [abs_of_nonneg ht, abs_le] at h
  linarith

private lemma inv_sin_le_inv_add_nine_twentieths {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ Real.pi / 2) :
    (Real.sin t)⁻¹ ≤ t⁻¹ + 9 / 20 := by
  have hsin_pos : 0 < Real.sin t :=
    Real.sin_pos_of_pos_of_lt_pi ht0 (lt_of_le_of_lt ht1 (by linarith [Real.pi_pos]))
  have hsin_ge : t - t ^ 3 / 6 ≤ Real.sin t := sin_ge_sub_cube_of_nonneg ht0.le
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  have ht_hi : t ≤ 1.5708 := by linarith
  have hquad : 0 ≤ 9 / 20 - t / 6 - 3 / 40 * t ^ 2 := by nlinarith
  have hprod : t ≤ (1 + 9 / 20 * t) * Real.sin t := by
    have hstep : t ≤ (1 + 9 / 20 * t) * (t - t ^ 3 / 6) := by nlinarith
    have hmul : (1 + 9 / 20 * t) * (t - t ^ 3 / 6) ≤ (1 + 9 / 20 * t) * Real.sin t :=
      mul_le_mul_of_nonneg_left hsin_ge (by positivity)
    exact hstep.trans hmul
  rw [inv_le_iff_one_le_mul₀ hsin_pos]
  have heq : (t⁻¹ + 9 / 20) * Real.sin t = ((1 + 9 / 20 * t) * Real.sin t) / t := by
    field_simp [ht0.ne']
  rw [heq, one_le_div ht0]
  exact hprod

private lemma harmonic_sum_le_one_add_log (M : ℕ) (hM : 1 ≤ M) :
    ∑ m ∈ Finset.Icc 1 M, ((m : ℝ))⁻¹ ≤ 1 + Real.log (M : ℝ) := by
  induction M with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hih := ih hk1
      have hstep : (((k + 1 : ℕ) : ℝ))⁻¹ ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
        have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        rw [← Real.log_div hk1_pos.ne' hk_pos.ne']
        -- `1 - 1 / x ≤ log x` at `x = (k + 1) / k` gives `1 / (k + 1) ≤ log ((k + 1) / k)`!
        have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hk1_pos hk_pos)
        have hrew : 1 - (((k + 1 : ℕ) : ℝ) / (k : ℝ))⁻¹ = (((k + 1 : ℕ) : ℝ))⁻¹ := by
          push_cast; field_simp [hk_pos.ne', hk1_pos.ne']; ring
        rwa [hrew] at hlog
      linarith

/-- **Sharp Pólya–Vinogradov Interval Fourier `L¹` Bound (`≤ (2/π) ln p + 1.2`, complete!):**
For EVERY odd prime `p ≥ 5` and EVERY arithmetic progression `I ⊆ ZMod p` with `|I| ≤ p / 2`:
`(1 / p) * ∑_{ξ : ZMod p} ‖indicatorFourierSum I ξ‖ ≤ (2 / π) * ln p + 6 / 5`! -/
theorem sum_norm_indicatorFourierSum_le_sharp {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {I : Finset (ZMod p)} (hI : IsArithProgression I) (hcard : I.card ≤ p / 2) :
    ((p : ℝ))⁻¹ * ∑ ξ : ZMod p, ‖indicatorFourierSum I ξ‖ ≤
      (2 / Real.pi) * Real.log (p : ℝ) + 6 / 5 := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  let h := (p - 1) / 2
  have hh1 : 1 ≤ h := by omega
  have h2h : 2 * h = p - 1 := by rcases hp_odd with ⟨m, rfl⟩; omega
  -- Split DC (`ξ = 0`) and off-DC (`ξ ≠ 0`).
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p))]
  have hdc : ‖indicatorFourierSum I 0‖ ≤ (p : ℝ) / 2 := by
    unfold indicatorFourierSum
    simp only [zero_mul, AddChar.map_zero_eq_one, Finset.sum_const, nsmul_eq_mul, mul_one,
      Complex.norm_natCast]
    have h2c : (2 : ℝ) * (I.card : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 2 * I.card ≤ p by omega)
    linarith
  -- Bound the off-DC sum via `∑_{m=1}^{p-1} (sin (π m / p))⁻¹ ≤ p * ((2/π) ln p + 7 / 10)`!
  have hoff_sin : ∑ m ∈ Finset.Icc 1 (p - 1), (Real.sin (Real.pi * (m : ℝ) / (p : ℝ)))⁻¹ ≤
      (p : ℝ) * ((2 / Real.pi) * Real.log (p : ℝ) + 7 / 10) := by
    -- Fold `m` and `p - m` using `sin(π (p - m) / p) = sin(π m / p)`!
    have hfold : ∑ m ∈ Finset.Icc 1 (p - 1), (Real.sin (Real.pi * (m : ℝ) / (p : ℝ)))⁻¹ =
        2 * ∑ m ∈ Finset.Icc 1 h, (Real.sin (Real.pi * (m : ℝ) / (p : ℝ)))⁻¹ := by
      have hsplit : Finset.Icc 1 (p - 1) =
          Finset.Icc 1 h ∪ (Finset.Icc 1 h).image (fun m => p - m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
        constructor
        · intro ⟨h1, h2⟩
          by_cases hx : x ≤ h
          · left; exact ⟨h1, hx⟩
          · right; exact ⟨p - x, ⟨by omega, by omega⟩, by omega⟩
        · rintro (⟨h1, h2⟩ | ⟨m, ⟨hm1, hm2⟩, rfl⟩) <;> omega
      have hdisj : Disjoint (Finset.Icc 1 h) ((Finset.Icc 1 h).image (fun m => p - m)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_image.mp hx2 with ⟨m, hm, rfl⟩
        have := Finset.mem_Icc.mp hx1; have := Finset.mem_Icc.mp hm; omega
      have hinj : Set.InjOn (fun m : ℕ => p - m) (Finset.Icc 1 h : Set ℕ) := by
        intro a ha b hb hab
        dsimp only at hab
        have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega
      rw [hsplit, Finset.sum_union hdisj, Finset.sum_image hinj]
      have hsym : ∑ m ∈ Finset.Icc 1 h, (Real.sin (Real.pi * ((p - m : ℕ) : ℝ) / (p : ℝ)))⁻¹ =
          ∑ m ∈ Finset.Icc 1 h, (Real.sin (Real.pi * (m : ℝ) / (p : ℝ)))⁻¹ := by
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm' := Finset.mem_Icc.mp hm
        have hang : Real.pi * ((p - m : ℕ) : ℝ) / (p : ℝ) = Real.pi - Real.pi * (m : ℝ) / (p : ℝ) := by
          rw [Nat.cast_sub (by omega : m ≤ p)]; field_simp [hp_pos.ne']
        rw [hang, Real.sin_pi_sub]
      rw [hsym]; ring
    rw [hfold]
    have hpt : ∀ m ∈ Finset.Icc 1 h,
        (Real.sin (Real.pi * (m : ℝ) / (p : ℝ)))⁻¹ ≤
          ((p : ℝ) / Real.pi) * ((m : ℝ))⁻¹ + 9 / 20 := by
      intro m hm
      have hm' := Finset.mem_Icc.mp hm
      have ht0 : 0 < Real.pi * (m : ℝ) / (p : ℝ) := by
        have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm'.1; positivity
      have ht1 : Real.pi * (m : ℝ) / (p : ℝ) ≤ Real.pi / 2 := by
        have h2m : (2 : ℝ) * (m : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 2 * m ≤ p by omega)
        rw [div_le_div_iff₀ hp_pos (by norm_num : (0 : ℝ) < 2)]; nlinarith [Real.pi_pos]
      have hinv := inv_sin_le_inv_add_nine_twentieths ht0 ht1
      have hrew : (Real.pi * (m : ℝ) / (p : ℝ))⁻¹ = ((p : ℝ) / Real.pi) * ((m : ℝ))⁻¹ := by
        field_simp [hp_pos.ne', Real.pi_pos.ne', (Nat.cast_pos.mpr hm'.1).ne']
      rwa [hrew] at hinv
    have hsum_le : ∑ m ∈ Finset.Icc 1 h, (Real.sin (Real.pi * (m : ℝ) / (p : ℝ)))⁻¹ ≤
        ((p : ℝ) / Real.pi) * (1 + Real.log (h : ℝ)) + (9 / 20) * (h : ℝ) := by
      calc ∑ m ∈ Finset.Icc 1 h, (Real.sin (Real.pi * (m : ℝ) / (p : ℝ)))⁻¹
          ≤ ∑ m ∈ Finset.Icc 1 h, (((p : ℝ) / Real.pi) * ((m : ℝ))⁻¹ + 9 / 20) :=
            Finset.sum_le_sum hpt
        _ = ((p : ℝ) / Real.pi) * (∑ m ∈ Finset.Icc 1 h, ((m : ℝ))⁻¹) + (9 / 20) * (h : ℝ) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc,
              Nat.add_sub_cancel, nsmul_eq_mul]
            ring
        _ ≤ ((p : ℝ) / Real.pi) * (1 + Real.log (h : ℝ)) + (9 / 20) * (h : ℝ) := by
            have := harmonic_sum_le_one_add_log h hh1
            have hpp : 0 ≤ (p : ℝ) / Real.pi := by positivity
            nlinarith
    -- Use `h ≤ p / 2`, so `log h ≤ log p - log 2` and `log 2 > 0.6931` (`Real.log_two_gt_d9`)!
    have hlog_h : Real.log (h : ℝ) ≤ Real.log (p : ℝ) - Real.log 2 := by
      rw [← Real.log_div hp_pos.ne' (by norm_num : (2 : ℝ) ≠ 0)]
      apply Real.log_le_log (Nat.cast_pos.mpr hh1)
      have h2h' : (2 : ℝ) * (h : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 2 * h ≤ p by omega)
      linarith
    have hlog2 : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hpi_gt : (3.14 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
    have hh_le : (2 : ℝ) * (h : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 2 * h ≤ p by omega)
    have h2pi_const : (2 / Real.pi) * (1 - Real.log 2) + 9 / 20 ≤ 7 / 10 := by
      have h1 : 1 - Real.log 2 < 0.307 := by linarith
      have h2 : (2 / Real.pi) * (1 - Real.log 2) ≤ (2 / 3.14) * 0.307 := by
        have hdiv : 2 / Real.pi ≤ 2 / 3.14 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi_gt.le
        have hnn : 0 ≤ 1 - Real.log 2 := by linarith [Real.log_two_lt_d9]
        nlinarith
      linarith
    have hpp : 0 ≤ (p : ℝ) / Real.pi := by positivity
    calc 2 * ∑ m ∈ Finset.Icc 1 h, (Real.sin (Real.pi * (m : ℝ) / (p : ℝ)))⁻¹
        ≤ 2 * (((p : ℝ) / Real.pi) * (1 + Real.log (h : ℝ)) + (9 / 20) * (h : ℝ)) := by linarith
      _ ≤ 2 * (((p : ℝ) / Real.pi) * (1 + (Real.log (p : ℝ) - Real.log 2)) + (9 / 20) * ((p : ℝ) / 2)) := by
            nlinarith
      _ = (p : ℝ) * ((2 / Real.pi) * Real.log (p : ℝ) + ((2 / Real.pi) * (1 - Real.log 2) + 9 / 20)) := by
            ring
      _ ≤ (p : ℝ) * ((2 / Real.pi) * Real.log (p : ℝ) + 7 / 10) := by nlinarith
  -- Now bound `∑_{ξ ≠ 0} ‖indicatorFourierSum I ξ‖ ≤ p * ((2/π) ln p + 7 / 10)` by cases on `I`!
  have hoff : ∑ ξ ∈ Finset.univ.erase (0 : ZMod p), ‖indicatorFourierSum I ξ‖ ≤
      (p : ℝ) * ((2 / Real.pi) * Real.log (p : ℝ) + 7 / 10) := by
    rcases hI with ⟨a, d, L, hI_def⟩
    by_cases hL0 : L = 0
    · subst hL0
      have hI_empty : I = ∅ := by
        ext x; rw [hI_def]; simp
      subst hI_empty
      simp only [indicatorFourierSum_empty, norm_zero, Finset.sum_const_zero]
      have : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ p by omega))
      positivity
    by_cases hd0 : d = 0
    · subst hd0
      have hI_sing : I = {a} := by
        ext x; rw [hI_def, Finset.mem_singleton]
        simp only [smul_zero, add_zero]
        exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨0, Nat.pos_of_ne_zero hL0, h⟩⟩
      subst hI_sing
      have h1 : ∀ ξ : ZMod p, ‖indicatorFourierSum ({a} : Finset (ZMod p)) ξ‖ = 1 := fun ξ => by
        rw [indicatorFourierSum_singleton, ZMod.stdAddChar_apply, Circle.norm_coe]
      simp only [h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
      -- Since `p ≥ 5`, `Real.log p ≥ Real.log 5 > Real.log 4 = 2 * Real.log 2 > 1.38`, so `(2/π) ln p + 0.7 > 1.5 > 1`!
      have hlog5 : (2 : ℝ) * Real.log 2 ≤ Real.log (p : ℝ) := by
        have h4 : (4 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 4 ≤ p by omega)
        calc (2 : ℝ) * Real.log 2 = Real.log (2 ^ 2 : ℝ) := by rw [Real.log_pow]; norm_num
          _ = Real.log (4 : ℝ) := by norm_num
          _ ≤ Real.log (p : ℝ) := Real.log_le_log (by norm_num) h4
      have hpi_lt : Real.pi < 3.15 := by linarith [Real.pi_lt_d4]
      have hlog2 : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hge1 : 1 ≤ (2 / Real.pi) * Real.log (p : ℝ) + 7 / 10 := by
        have hdiv : 2 / 3.15 ≤ 2 / Real.pi :=
          div_le_div_of_nonneg_left (by norm_num) Real.pi_pos hpi_lt.le
        have hlog_ge : (1.38 : ℝ) ≤ Real.log (p : ℝ) := by linarith
        nlinarith
      have hsub : ((p - 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.sub_le p 1
      nlinarith
    -- Non-degenerate arithmetic progression `d ≠ 0`: since `I.card ≤ p / 2 < p`, `L = I.card < p`!
    have hI_r : I = (Finset.range L).image (fun k : ℕ => a + (k : ZMod p) * d) := by
      ext x; rw [hI_def, Finset.mem_image]
      simp only [Finset.mem_range, nsmul_eq_mul]
      exact ⟨fun ⟨k, hk, h⟩ => ⟨k, hk, h.symm⟩, fun ⟨k, hk, h⟩ => ⟨k, hk, h.symm⟩⟩
    have hI_eq : I = (Finset.range I.card).image (fun k : ℕ => a + (k : ZMod p) * d) := by
      have hLp : L < p := by
        by_contra hge; push Not at hge
        have huniv : I = Finset.univ := by
          ext x; simp only [Finset.mem_univ, iff_true, hI_def, nsmul_eq_mul]
          let m : ZMod p := (x - a) * d⁻¹
          refine ⟨m.val, lt_of_lt_of_le m.val_lt hge, ?_⟩
          rw [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hd0, mul_one, add_sub_cancel]
        rw [huniv, Finset.card_univ, ZMod.card] at hcard; omega
      have hinj : Set.InjOn (fun k : ℕ => a + (k : ZMod p) * d) (Finset.range L : Set ℕ) := by
        intro k₁ hk₁ k₂ hk₂ heq
        dsimp only at heq
        have h1 := Finset.mem_range.mp hk₁; have h2 := Finset.mem_range.mp hk₂
        have hmul : ((k₁ : ZMod p) - (k₂ : ZMod p)) * d = 0 := by linear_combination heq
        have hk_eq : (k₁ : ZMod p) = (k₂ : ZMod p) :=
          sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hd0)
        rw [← ZMod.val_natCast_of_lt (lt_trans h1 hLp), ← ZMod.val_natCast_of_lt (lt_trans h2 hLp),
          hk_eq]
      have hcardL : I.card = L := by
        rw [hI_r, Finset.card_image_of_injOn hinj, Finset.card_range]
      rw [hcardL]
      exact hI_r
    have hcp : I.card < p := by omega
    have hinj : Set.InjOn (fun k : ℕ => a + (k : ZMod p) * d) (Finset.range I.card : Set ℕ) := by
      intro k₁ hk₁ k₂ hk₂ heq
      dsimp only at heq
      have h1 := Finset.mem_range.mp hk₁; have h2 := Finset.mem_range.mp hk₂
      have hmul : ((k₁ : ZMod p) - (k₂ : ZMod p)) * d = 0 := by linear_combination heq
      have hk_eq : (k₁ : ZMod p) = (k₂ : ZMod p) :=
        sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hd0)
      rw [← ZMod.val_natCast_of_lt (lt_trans h1 hcp), ← ZMod.val_natCast_of_lt (lt_trans h2 hcp),
        hk_eq]
    have hnorm1 : ∀ x : ZMod p, ‖(ZMod.stdAddChar x : ℂ)‖ = 1 := fun x => by
      rw [ZMod.stdAddChar_apply, Circle.norm_coe]
    have hne0_pt : ∀ ξ : ZMod p, ξ ≠ 0 →
        ‖indicatorFourierSum I ξ‖ ≤ (Real.sin (Real.pi * ((ξ * d).val : ℝ) / (p : ℝ)))⁻¹ := by
      intro ξ hξ
      nth_rw 1 [hI_eq]
      rw [indicatorFourierSum, Finset.sum_image hinj]
      have hfact : ∑ k ∈ Finset.range I.card, (ZMod.stdAddChar (ξ * (a + (k : ZMod p) * d)) : ℂ) =
          (ZMod.stdAddChar (ξ * a) : ℂ) *
            ∑ k ∈ Finset.range I.card, (ZMod.stdAddChar ((ξ * d).val : ZMod p) : ℂ) ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [ZMod.natCast_zmod_val, ← AddChar.map_nsmul_eq_pow, ← AddChar.map_add_eq_mul]
        congr 1; simp only [nsmul_eq_mul]; ring
      rw [hfact, norm_mul, hnorm1, one_mul]
      set m : ℕ := (ξ * d).val
      have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr ((ZMod.val_ne_zero (ξ * d)).mpr (mul_ne_zero hξ hd0))
      have hm_lt : m < p := (ξ * d).val_lt
      have hea_ne : (ZMod.stdAddChar (m : ZMod p) : ℂ) ≠ 1 := fun h1 => by
        rw [← (ZMod.stdAddChar (N := p)).map_zero_eq_one] at h1
        have := Nat.le_of_dvd hm1 ((ZMod.natCast_eq_zero_iff m p).mp (ZMod.injective_stdAddChar h1))
        omega
      have hsin_pos : 0 < Real.sin (Real.pi * (m : ℝ) / (p : ℝ)) := by
        apply Real.sin_pos_of_pos_of_lt_pi
        · have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1; positivity
        · have : (m : ℝ) < (p : ℝ) := Nat.cast_lt.mpr hm_lt
          rw [div_lt_iff₀ hp_pos]; nlinarith [Real.pi_pos]
      have hdenom : ‖(ZMod.stdAddChar (m : ZMod p) : ℂ) - 1‖ = 2 * Real.sin (Real.pi * (m : ℝ) / (p : ℝ)) := by
        rw [local_stdAddChar_natCast_eq_exp m,
          show 2 * Real.pi * (m : ℝ) / (p : ℝ) = 2 * (Real.pi * (m : ℝ) / (p : ℝ)) by ring,
          Complex.norm_exp_I_mul_ofReal_sub_one,
          show 2 * (Real.pi * (m : ℝ) / (p : ℝ)) / 2 = Real.pi * (m : ℝ) / (p : ℝ) by ring,
          Real.norm_of_nonneg (mul_pos zero_lt_two hsin_pos).le]
      rw [geom_sum_eq hea_ne, norm_div, hdenom]
      have hnum : ‖(ZMod.stdAddChar (m : ZMod p) : ℂ) ^ I.card - 1‖ ≤ 2 :=
        (norm_sub_le _ _).trans_eq (by rw [norm_pow, hnorm1, one_pow, norm_one]; norm_num)
      exact (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq (by field_simp [hsin_pos.ne'])
    calc ∑ ξ ∈ Finset.univ.erase (0 : ZMod p), ‖indicatorFourierSum I ξ‖
        ≤ ∑ ξ ∈ Finset.univ.erase (0 : ZMod p), (Real.sin (Real.pi * ((ξ * d).val : ℝ) / (p : ℝ)))⁻¹ :=
          Finset.sum_le_sum fun ξ hξ => hne0_pt ξ (Finset.ne_of_mem_erase hξ)
      _ = ∑ m ∈ Finset.Icc 1 (p - 1), (Real.sin (Real.pi * (m : ℝ) / (p : ℝ)))⁻¹ :=
          Finset.sum_nbij (fun ξ => (ξ * d).val)
            (fun ξ hξ => Finset.mem_Icc.mpr
              ⟨ZMod.val_pos.mpr (mul_ne_zero (Finset.ne_of_mem_erase hξ) hd0),
                by have := (ξ * d).val_lt; omega⟩)
            (fun _ _ _ _ heq => mul_right_cancel₀ hd0 (ZMod.val_injective p heq))
            (fun m hm => by
              simp only [Finset.mem_coe, Finset.mem_Icc] at hm
              refine ⟨(m : ZMod p) * d⁻¹,
                Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun h0 => ?_, Finset.mem_univ _⟩), ?_⟩
              · have hm0 := (mul_eq_zero.mp h0).resolve_right (inv_ne_zero hd0)
                have := ZMod.val_natCast_of_lt (by omega : m < p)
                rw [hm0, ZMod.val_zero] at this; omega
              · dsimp only
                rw [mul_assoc, inv_mul_cancel₀ hd0, mul_one, ZMod.val_natCast_of_lt (by omega)])
            (fun _ _ => rfl)
      _ ≤ (p : ℝ) * ((2 / Real.pi) * Real.log (p : ℝ) + 7 / 10) := hoff_sin
  calc ((p : ℝ))⁻¹ * (‖indicatorFourierSum I 0‖ +
          ∑ ξ ∈ Finset.univ.erase (0 : ZMod p), ‖indicatorFourierSum I ξ‖)
      ≤ ((p : ℝ))⁻¹ * ((p : ℝ) / 2 + (p : ℝ) * ((2 / Real.pi) * Real.log (p : ℝ) + 7 / 10)) :=
        mul_le_mul_of_nonneg_left (add_le_add hdc hoff) (inv_nonneg.mpr hp_pos.le)
    _ = (2 / Real.pi) * Real.log (p : ℝ) + 6 / 5 := by field_simp [hp_pos.ne']; ring



/-- **Universal Shifted-Cubic Non-Squareness over EVERY Prime `p ≥ 5` and ALL `(a, b)` (complete!):**
For EVERY prime `p ≥ 5`, ALL `a_c, b_c : ZMod p` (covering `secp256k1`, `secp384k1`, AND NIST
`P-521` `a = -3` simultaneously!), and EVERY nonzero shift `c ≠ 0 : ZMod p`:
`(X³ + a X + b) * ((X + c)³ + a (X + c) + b)` is monic of degree `6` and NEVER a square! -/
theorem weierstrass_cubic_shift_not_isSquare {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (a_c b_c : ZMod p) {c : ZMod p} (hc : c ≠ 0) :
    let f₁ : (ZMod p)[X] := Polynomial.X ^ 3 + Polynomial.C a_c * Polynomial.X + Polynomial.C b_c
    let f₂ : (ZMod p)[X] :=
      (Polynomial.X + Polynomial.C c) ^ 3 + Polynomial.C a_c * (Polynomial.X + Polynomial.C c) + Polynomial.C b_c
    (f₁ * f₂).Monic ∧ (f₁ * f₂).natDegree = 6 ∧ ¬ IsSquare (f₁ * f₂) := by
  intro f₁ f₂
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) hd; omega
  have h3_ne : (3 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) hd; omega
  obtain ⟨hf₁_mon, hf₁_deg, _⟩ := weierstrass_cubic_not_isSquare a_c b_c
  have hf₂_exp : f₂ = Polynomial.X ^ 3 + Polynomial.C (3 * c) * Polynomial.X ^ 2 +
      Polynomial.C (3 * c ^ 2 + a_c) * Polynomial.X + Polynomial.C (c ^ 3 + a_c * c + b_c) := by
    dsimp only [f₂]
    simp only [map_add, map_mul, map_pow, map_ofNat]
    ring
  have hf₂_low : (Polynomial.C (3 * c) * Polynomial.X ^ 2 +
      Polynomial.C (3 * c ^ 2 + a_c) * Polynomial.X + Polynomial.C (c ^ 3 + a_c * c + b_c) :
      (ZMod p)[X]).natDegree < (Polynomial.X ^ 3 : (ZMod p)[X]).natDegree := by
    rw [Polynomial.natDegree_X_pow]
    have h1 : (Polynomial.C (3 * c) * Polynomial.X ^ 2 : (ZMod p)[X]).natDegree ≤ 2 :=
      Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow])
    have h2 : (Polynomial.C (3 * c ^ 2 + a_c) * Polynomial.X : (ZMod p)[X]).natDegree ≤ 1 :=
      Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X])
    have h3 : (Polynomial.C (c ^ 3 + a_c * c + b_c) : (ZMod p)[X]).natDegree ≤ 0 := by
      rw [Polynomial.natDegree_C]
    have h12 : (Polynomial.C (3 * c) * Polynomial.X ^ 2 +
        Polynomial.C (3 * c ^ 2 + a_c) * Polynomial.X : (ZMod p)[X]).natDegree ≤ 2 :=
      (Polynomial.natDegree_add_le _ _).trans (max_le h1 (by omega))
    exact lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (by omega)
  have hf₂_eq' : f₂ = Polynomial.X ^ 3 + (Polynomial.C (3 * c) * Polynomial.X ^ 2 +
      Polynomial.C (3 * c ^ 2 + a_c) * Polynomial.X + Polynomial.C (c ^ 3 + a_c * c + b_c)) := by
    rw [hf₂_exp]; ring
  have hf₂_deg : f₂.natDegree = 3 := by
    rw [hf₂_eq', Polynomial.natDegree_add_eq_left_of_natDegree_lt hf₂_low, Polynomial.natDegree_X_pow]
  have hf₂_mon : f₂.Monic := by
    rw [hf₂_eq', Polynomial.Monic,
      Polynomial.leadingCoeff_add_of_degree_lt' (Polynomial.degree_lt_degree hf₂_low),
      (Polynomial.monic_X_pow 3).leadingCoeff]
  have hprod_mon : (f₁ * f₂).Monic := hf₁_mon.mul hf₂_mon
  have hprod_deg : (f₁ * f₂).natDegree = 6 := by
    rw [hf₁_mon.natDegree_mul hf₂_mon, hf₁_deg, hf₂_deg]
  refine ⟨hprod_mon, hprod_deg, ?_⟩
  rintro ⟨g, hg⟩
  have hg_ne : g ≠ 0 := fun h0 => by rw [h0, mul_zero] at hg; exact hprod_mon.ne_zero hg
  have hg_deg : g.natDegree = 3 := by
    have hd := congrArg Polynomial.natDegree hg
    rw [hprod_deg, Polynomial.natDegree_mul hg_ne hg_ne] at hd
    omega
  -- Normalize sign of leading coefficient (`g.leadingCoeff ^ 2 = 1`, so `g` or `-g` is monic).
  have hlc_sq : g.leadingCoeff * g.leadingCoeff = 1 := by
    have hlc := congrArg Polynomial.leadingCoeff hg
    rw [hprod_mon.leadingCoeff, Polynomial.leadingCoeff_mul] at hlc
    exact hlc.symm
  have hg_lc : g.leadingCoeff = 1 ∨ g.leadingCoeff = -1 := by
    have hfac : (g.leadingCoeff - 1) * (g.leadingCoeff + 1) = 0 := by linear_combination hlc_sq
    rcases mul_eq_zero.mp hfac with h1 | h2
    · left; linear_combination h1
    · right; linear_combination h2
  -- Replace `g` with monic `h` satisfying `f₁ * f₂ = h * h` and `h.natDegree = 3`.
  obtain ⟨h, hh_sq, hh_mon, hh_deg⟩ :
      ∃ h : (ZMod p)[X], f₁ * f₂ = h * h ∧ h.Monic ∧ h.natDegree = 3 := by
    rcases hg_lc with h1 | h1
    · exact ⟨g, hg, h1, hg_deg⟩
    · refine ⟨-g, by rw [neg_mul_neg]; exact hg, ?_, by rw [Polynomial.natDegree_neg]; exact hg_deg⟩
      rw [Polynomial.Monic, Polynomial.leadingCoeff_neg, h1, neg_neg]
  let r : ZMod p := h.coeff 2
  let s : ZMod p := h.coeff 1
  let t : ZMod p := h.coeff 0
  have hh_form : h = Polynomial.X ^ 3 + Polynomial.C r * Polynomial.X ^ 2 +
      Polynomial.C s * Polynomial.X + Polynomial.C t := by
    ext k
    have hk_gt : ∀ m > 3, h.coeff m = 0 := fun m hm =>
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have h3 : h.coeff 3 = 1 := by rw [← hh_deg]; exact hh_mon.leadingCoeff
    match k with
    | 0 => simp [t]
    | 1 => simp [s]
    | 2 => simp [r]
    | 3 => simp [h3]
    | k + 4 =>
      rw [hk_gt (k + 4) (by omega)]
      simp [Polynomial.coeff_X_pow]
  -- Expand both sides of `f₁ * f₂ = h * h` explicitly and compare coefficients `5, 4, 3, 2, 1, 0`!
  have hlhs_exp : f₁ * f₂ =
      Polynomial.X ^ 6 +
      Polynomial.C (3 * c) * Polynomial.X ^ 5 +
      Polynomial.C (3 * c ^ 2 + 2 * a_c) * Polynomial.X ^ 4 +
      Polynomial.C (c ^ 3 + 4 * a_c * c + 2 * b_c) * Polynomial.X ^ 3 +
      Polynomial.C (3 * a_c * c ^ 2 + a_c ^ 2 + 3 * b_c * c) * Polynomial.X ^ 2 +
      Polynomial.C (a_c * c ^ 3 + a_c ^ 2 * c + 3 * b_c * c ^ 2 + 2 * a_c * b_c) * Polynomial.X +
      Polynomial.C (b_c * (c ^ 3 + a_c * c + b_c)) := by
    rw [hf₂_exp]
    dsimp only [f₁]
    simp only [map_add, map_mul, map_pow, map_ofNat]
    ring
  have hrhs_exp : h * h =
      Polynomial.X ^ 6 +
      Polynomial.C (2 * r) * Polynomial.X ^ 5 +
      Polynomial.C (r ^ 2 + 2 * s) * Polynomial.X ^ 4 +
      Polynomial.C (2 * r * s + 2 * t) * Polynomial.X ^ 3 +
      Polynomial.C (s ^ 2 + 2 * r * t) * Polynomial.X ^ 2 +
      Polynomial.C (2 * s * t) * Polynomial.X +
      Polynomial.C (t ^ 2) := by
    rw [hh_form]
    simp only [map_add, map_mul, map_pow, map_ofNat]
    ring
  rw [hlhs_exp, hrhs_exp] at hh_sq
  have hcoeff_poly : ∀ (p5 p4 p3 p2 p1 p0 : ZMod p),
      let P : (ZMod p)[X] := Polynomial.X ^ 6 + Polynomial.C p5 * Polynomial.X ^ 5 +
        Polynomial.C p4 * Polynomial.X ^ 4 + Polynomial.C p3 * Polynomial.X ^ 3 +
        Polynomial.C p2 * Polynomial.X ^ 2 + Polynomial.C p1 * Polynomial.X + Polynomial.C p0
      P.coeff 5 = p5 ∧ P.coeff 4 = p4 ∧ P.coeff 3 = p3 ∧ P.coeff 2 = p2 ∧ P.coeff 1 = p1 ∧ P.coeff 0 = p0 := by
    intro p5 p4 p3 p2 p1 p0 P
    dsimp only [P]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X_pow,
        Polynomial.coeff_C_mul_X, Polynomial.coeff_C] <;>
      norm_num
  have hcL := hcoeff_poly (3 * c) (3 * c ^ 2 + 2 * a_c) (c ^ 3 + 4 * a_c * c + 2 * b_c)
    (3 * a_c * c ^ 2 + a_c ^ 2 + 3 * b_c * c)
    (a_c * c ^ 3 + a_c ^ 2 * c + 3 * b_c * c ^ 2 + 2 * a_c * b_c) (b_c * (c ^ 3 + a_c * c + b_c))
  have hcR := hcoeff_poly (2 * r) (r ^ 2 + 2 * s) (2 * r * s + 2 * t)
    (s ^ 2 + 2 * r * t) (2 * s * t) (t ^ 2)
  have h5 : 3 * c = 2 * r := by
    have := congrArg (fun P : (ZMod p)[X] => P.coeff 5) hh_sq
    rw [hcL.1, hcR.1] at this; exact this
  have h4 : 3 * c ^ 2 + 2 * a_c = r ^ 2 + 2 * s := by
    have := congrArg (fun P : (ZMod p)[X] => P.coeff 4) hh_sq
    rw [hcL.2.1, hcR.2.1] at this; exact this
  have h3 : c ^ 3 + 4 * a_c * c + 2 * b_c = 2 * r * s + 2 * t := by
    have := congrArg (fun P : (ZMod p)[X] => P.coeff 3) hh_sq
    rw [hcL.2.2.1, hcR.2.2.1] at this; exact this
  have h2 : 3 * a_c * c ^ 2 + a_c ^ 2 + 3 * b_c * c = s ^ 2 + 2 * r * t := by
    have := congrArg (fun P : (ZMod p)[X] => P.coeff 2) hh_sq
    rw [hcL.2.2.2.1, hcR.2.2.2.1] at this; exact this
  have h1 : a_c * c ^ 3 + a_c ^ 2 * c + 3 * b_c * c ^ 2 + 2 * a_c * b_c = 2 * s * t := by
    have := congrArg (fun P : (ZMod p)[X] => P.coeff 1) hh_sq
    rw [hcL.2.2.2.2.1, hcR.2.2.2.2.1] at this; exact this
  have h0 : b_c * (c ^ 3 + a_c * c + b_c) = t ^ 2 := by
    have := congrArg (fun P : (ZMod p)[X] => P.coeff 0) hh_sq
    rw [hcL.2.2.2.2.2, hcR.2.2.2.2.2] at this; exact this
  -- Pure denominator-free elimination in `ZMod p` (`2 ≠ 0, 3 ≠ 0`):
  have hs_eq : 8 * s = 3 * c ^ 2 + 8 * a_c := by
    linear_combination -4 * h4 + (2 * r + 3 * c) * h5
  have ht_eq : 16 * t = -c ^ 3 + 8 * a_c * c + 16 * b_c := by
    linear_combination -8 * h3 + 8 * s * h5 - 3 * c * hs_eq
  have ha_rel : 3 * c ^ 2 * (c ^ 2 + 16 * a_c) = 0 := by
    linear_combination 64 * h2 + (8 * s + 3 * c ^ 2 + 8 * a_c) * hs_eq -
      64 * t * h5 + 12 * c * ht_eq
  have ha_eq : c ^ 2 + 16 * a_c = 0 := by
    have h3c2 : (3 : ZMod p) * c ^ 2 ≠ 0 := mul_ne_zero h3_ne (pow_ne_zero 2 hc)
    exact (mul_eq_zero.mp ha_rel).resolve_left h3c2
  have hb_rel : 2 ^ 6 * 9 * c ^ 2 * b_c = 0 := by
    linear_combination 256 * h1 + 64 * t * hs_eq + 4 * (3 * c ^ 2 + 8 * a_c) * ht_eq -
      12 * c ^ 3 * ha_eq
  have hb_eq : b_c = 0 := by
    have hcoeff : (2 : ZMod p) ^ 6 * 9 * c ^ 2 ≠ 0 := by
      have h9 : (9 : ZMod p) ≠ 0 := by
        have : (9 : ZMod p) = 3 * 3 := by norm_num
        rw [this]; exact mul_ne_zero h3_ne h3_ne
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero 6 h2_ne) h9) (pow_ne_zero 2 hc)
    exact (mul_eq_zero.mp hb_rel).resolve_left hcoeff
  have ht0 : t = 0 := by
    have ht2 : t ^ 2 = 0 := by rw [← h0, hb_eq, zero_mul]
    exact eq_zero_of_pow_eq_zero ht2
  have hc3_rel : 3 * c ^ 3 = 0 := by
    linear_combination -32 * ht0 + 2 * ht_eq + c * ha_eq + 32 * hb_eq
  have hc3 : c ^ 3 = 0 := (mul_eq_zero.mp hc3_rel).resolve_left h3_ne
  exact hc (eq_zero_of_pow_eq_zero hc3)

/-! #### 4D.2 Sharp 1D Pólya–Vinogradov Completion & Unconditional `M_{χ_V}` Spectral Norm -/

/-- **Sharp 1D Pólya–Vinogradov Completion (`≤ M_F * ((2/π) ln p + 6/5)`, complete!):**
For prime `p ≥ 5`, ANY function `F : ZMod p → ℂ` with uniform Fourier bound
`∀ ξ, ‖∑ x, F x * e_p(ξ x)‖ ≤ M_F`, and ANY arithmetic progression `I ⊆ ZMod p` with
`I.card ≤ p / 2`: `‖∑ x ∈ I, F x‖ ≤ M_F * ((2 / π) ln p + 6 / 5)`. -/
theorem norm_sum_arithProgression_le_sharp_pv {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (F : ZMod p → ℂ) {M_F : ℝ} (hMF : 0 ≤ M_F)
    (hFour : ∀ ξ : ZMod p, ‖∑ x : ZMod p, F x * (ZMod.stdAddChar (ξ * x) : ℂ)‖ ≤ M_F)
    {I : Finset (ZMod p)} (hI : IsArithProgression I) (hcard : I.card ≤ p / 2) :
    ‖∑ x ∈ I, F x‖ ≤ M_F * ((2 / Real.pi) * Real.log (p : ℝ) + 6 / 5) := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  -- Exact Fourier completion identity on `ZMod p`:
  have hcomp : ∑ x ∈ I, F x =
      ((p : ℂ))⁻¹ * ∑ ξ : ZMod p,
        (∑ x : ZMod p, F x * (ZMod.stdAddChar (ξ * x) : ℂ)) * indicatorFourierSum I (-ξ) := by
    have hinner : ∑ ξ : ZMod p,
        (∑ x : ZMod p, F x * (ZMod.stdAddChar (ξ * x) : ℂ)) * indicatorFourierSum I (-ξ) =
        ∑ x : ZMod p, ∑ y ∈ I, F x * ∑ ξ : ZMod p, (ZMod.stdAddChar (ξ * (x - y)) : ℂ) := by
      have hexp : ∀ ξ : ZMod p,
          (∑ x : ZMod p, F x * (ZMod.stdAddChar (ξ * x) : ℂ)) * indicatorFourierSum I (-ξ) =
          ∑ x : ZMod p, ∑ y ∈ I, F x * (ZMod.stdAddChar (ξ * (x - y)) : ℂ) := fun ξ => by
        unfold indicatorFourierSum
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        have hch : (ZMod.stdAddChar (ξ * x) : ℂ) * (ZMod.stdAddChar (-ξ * y) : ℂ) =
            (ZMod.stdAddChar (ξ * (x - y)) : ℂ) := by
          rw [← AddChar.map_add_eq_mul]; congr 1; ring
        calc F x * (ZMod.stdAddChar (ξ * x) : ℂ) * (ZMod.stdAddChar (-ξ * y) : ℂ)
            = F x * ((ZMod.stdAddChar (ξ * x) : ℂ) * (ZMod.stdAddChar (-ξ * y) : ℂ)) := by ring
          _ = F x * (ZMod.stdAddChar (ξ * (x - y)) : ℂ) := by rw [hch]
      simp_rw [hexp]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
    rw [hinner]
    have horth : ∀ (x y : ZMod p),
        (∑ ξ : ZMod p, (ZMod.stdAddChar (ξ * (x - y)) : ℂ)) = if x = y then (p : ℂ) else 0 := fun x y => by
      have h := sum_stdAddChar_mul_right (x - y)
      by_cases hxy : x = y
      · simp [hxy]
      · have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
        simp [hxy, hne, h]
    simp_rw [horth]
    have hdiag : ∑ x : ZMod p, ∑ y ∈ I, F x * (if x = y then (p : ℂ) else 0) =
        (p : ℂ) * ∑ y ∈ I, F y := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_eq_single y (fun x _ hxy => by simp [hxy]) (fun h => absurd (Finset.mem_univ y) h)]
      simp [mul_comm]
    rw [hdiag, inv_mul_cancel_left₀ hp_ne]
  rw [hcomp, norm_mul, norm_inv, Complex.norm_natCast]
  have hsum_neg : ∑ ξ : ZMod p, ‖indicatorFourierSum I (-ξ)‖ = ∑ ξ : ZMod p, ‖indicatorFourierSum I ξ‖ :=
    Equiv.sum_comp (Equiv.neg (ZMod p)) (fun ξ => ‖indicatorFourierSum I ξ‖)
  calc (p : ℝ)⁻¹ * ‖∑ ξ : ZMod p,
          (∑ x : ZMod p, F x * (ZMod.stdAddChar (ξ * x) : ℂ)) * indicatorFourierSum I (-ξ)‖
      ≤ (p : ℝ)⁻¹ * ∑ ξ : ZMod p,
          ‖(∑ x : ZMod p, F x * (ZMod.stdAddChar (ξ * x) : ℂ)) * indicatorFourierSum I (-ξ)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (p : ℝ)⁻¹ * ∑ ξ : ZMod p, M_F * ‖indicatorFourierSum I (-ξ)‖ := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ξ _ => ?_) (by positivity)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hFour ξ) (norm_nonneg _)
    _ = M_F * ((p : ℝ)⁻¹ * ∑ ξ : ZMod p, ‖indicatorFourierSum I ξ‖) := by
        rw [← Finset.mul_sum, hsum_neg]; ring
    _ ≤ M_F * ((2 / Real.pi) * Real.log (p : ℝ) + 6 / 5) :=
        mul_le_mul_of_nonneg_left (sum_norm_indicatorFourierSum_le_sharp hp5 hI hcard) hMF

/-- Unconditional sharp incomplete character-sum bound for any short Weierstrass cubic over
any prime `p ≥ 5` and arithmetic progression `I ⊆ ZMod p` with `|I| ≤ p / 2`. -/
theorem weierstrass_chi_ap_sum_abs_le {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (a_c b_c : ZMod p) {I : Finset (ZMod p)} (hI : IsArithProgression I) (hcard : I.card ≤ p / 2) :
    |∑ x ∈ I, (quadraticChar (ZMod p) (x ^ 3 + a_c * x + b_c) : ℝ)| ≤
      3 * Real.sqrt (p : ℝ) * ((2 / Real.pi) * Real.log (p : ℝ) + 6 / 5) := by
  let f : (ZMod p)[X] := Polynomial.X ^ 3 + Polynomial.C a_c * Polynomial.X + Polynomial.C b_c
  obtain ⟨hf_mon, hf_deg, hf_nsq⟩ := weierstrass_cubic_not_isSquare a_c b_c
  have hFour : ∀ ξ : ZMod p,
      ‖∑ x : ZMod p, ((quadraticChar (ZMod p) (x ^ 3 + a_c * x + b_c) : ℝ) : ℂ) *
        (ZMod.stdAddChar (ξ * x) : ℂ)‖ ≤ 3 * Real.sqrt (p : ℝ) := fun ξ => by
    have hw := norm_sum_quadraticChar_eval_mul_stdAddChar_le (by omega : 3 ≤ p) hf_mon hf_nsq ξ
    have hev : ∀ x : ZMod p,
        (Polynomial.X ^ 3 + Polynomial.C a_c * Polynomial.X + Polynomial.C b_c : (ZMod p)[X]).eval x =
        x ^ 3 + a_c * x + b_c := fun x => by
      simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_C]
    simp_rw [hev] at hw
    have hcoeff : ((if ξ = 0 then f.natDegree - 1 else f.natDegree : ℕ) : ℝ) ≤ 3 := by
      rw [hf_deg]; split_ifs <;> norm_num
    have hcast : ∀ x : ZMod p, ((quadraticChar (ZMod p) (x ^ 3 + a_c * x + b_c) : ℝ) : ℂ) =
        (quadraticChar (ZMod p) (x ^ 3 + a_c * x + b_c) : ℂ) := fun _ => by norm_cast
    simp_rw [hcast]
    exact hw.trans (mul_le_mul_of_nonneg_right hcoeff (Real.sqrt_nonneg _))
  have hpv := norm_sum_arithProgression_le_sharp_pv hp5
    (fun x : ZMod p => ((quadraticChar (ZMod p) (x ^ 3 + a_c * x + b_c) : ℝ) : ℂ))
    (by positivity) hFour hI hcard
  have hnorm_eq : ‖∑ x ∈ I, ((quadraticChar (ZMod p) (x ^ 3 + a_c * x + b_c) : ℝ) : ℂ)‖ =
      |∑ x ∈ I, (quadraticChar (ZMod p) (x ^ 3 + a_c * x + b_c) : ℝ)| := by
    rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs]
  rwa [hnorm_eq] at hpv

/-- Unconditional sharp incomplete shifted-product character-sum bound for any short Weierstrass
cubic over any prime `p ≥ 5`, nonzero shift `c ≠ 0`, and arithmetic progression `I` (`|I| ≤ p / 2`). -/
theorem weierstrass_chi_shift_ap_sum_abs_le {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (a_c b_c : ZMod p) {c : ZMod p} (hc : c ≠ 0)
    {I : Finset (ZMod p)} (hI : IsArithProgression I) (hcard : I.card ≤ p / 2) :
    |∑ x ∈ I, (quadraticChar (ZMod p) (x ^ 3 + a_c * x + b_c) : ℝ) *
        (quadraticChar (ZMod p) ((x + c) ^ 3 + a_c * (x + c) + b_c) : ℝ)| ≤
      6 * Real.sqrt (p : ℝ) * ((2 / Real.pi) * Real.log (p : ℝ) + 6 / 5) := by
  let f₁ : (ZMod p)[X] := Polynomial.X ^ 3 + Polynomial.C a_c * Polynomial.X + Polynomial.C b_c
  let f₂ : (ZMod p)[X] :=
    (Polynomial.X + Polynomial.C c) ^ 3 + Polynomial.C a_c * (Polynomial.X + Polynomial.C c) + Polynomial.C b_c
  obtain ⟨hf_mon, hf_deg, hf_nsq⟩ := weierstrass_cubic_shift_not_isSquare hp5 a_c b_c hc
  have hmul_chi : ∀ x : ZMod p,
      (quadraticChar (ZMod p) (x ^ 3 + a_c * x + b_c) : ℝ) *
        (quadraticChar (ZMod p) ((x + c) ^ 3 + a_c * (x + c) + b_c) : ℝ) =
      (quadraticChar (ZMod p) ((f₁ * f₂).eval x) : ℝ) := fun x => by
    have hev : (f₁ * f₂).eval x = (x ^ 3 + a_c * x + b_c) * ((x + c) ^ 3 + a_c * (x + c) + b_c) := by
      simp [f₁, f₂]
    rw [hev, map_mul, Int.cast_mul]
  simp_rw [hmul_chi]
  have hFour : ∀ ξ : ZMod p,
      ‖∑ x : ZMod p, ((quadraticChar (ZMod p) ((f₁ * f₂).eval x) : ℝ) : ℂ) *
        (ZMod.stdAddChar (ξ * x) : ℂ)‖ ≤ 6 * Real.sqrt (p : ℝ) := fun ξ => by
    have hw := norm_sum_quadraticChar_eval_mul_stdAddChar_le (by omega : 3 ≤ p) hf_mon hf_nsq ξ
    have hcoeff : ((if ξ = 0 then (f₁ * f₂).natDegree - 1 else (f₁ * f₂).natDegree : ℕ) : ℝ) ≤ 6 := by
      rw [hf_deg]; split_ifs <;> norm_num
    have hcast : ∀ x : ZMod p, ((quadraticChar (ZMod p) ((f₁ * f₂).eval x) : ℝ) : ℂ) =
        (quadraticChar (ZMod p) ((f₁ * f₂).eval x) : ℂ) := fun _ => by norm_cast
    simp_rw [hcast]
    exact hw.trans (mul_le_mul_of_nonneg_right hcoeff (Real.sqrt_nonneg _))
  have hpv := norm_sum_arithProgression_le_sharp_pv hp5
    (fun x : ZMod p => ((quadraticChar (ZMod p) ((f₁ * f₂).eval x) : ℝ) : ℂ))
    (by positivity) hFour hI hcard
  have hnorm_eq : ‖∑ x ∈ I, ((quadraticChar (ZMod p) ((f₁ * f₂).eval x) : ℝ) : ℂ)‖ =
      |∑ x ∈ I, (quadraticChar (ZMod p) ((f₁ * f₂).eval x) : ℝ)| := by
    rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs]
  rwa [hnorm_eq] at hpv

/-- Bit-split coordinate embedding `boxX p a b u v = (u + v * 2^a : ZMod p)` bijectively mapping
`Fin (2^a) × Fin (2^b)` onto the contiguous interval `[0, 2^(a+b)) ⊂ ZMod p` whenever `2^(a+b) < p`. -/
def boxX (p a b : ℕ) (u : Fin (2 ^ a)) (v : Fin (2 ^ b)) : ZMod p :=
  ((u.val + v.val * 2 ^ a : ℕ) : ZMod p)

/-- The bit-split Weierstrass quadratic-character matrix `M_{χ_V}(u, v) = χ(f(boxX u v))`. -/
noncomputable def chiMat (p : ℕ) [Fact p.Prime] (a_c b_c : ZMod p) (a b : ℕ) :
    Matrix (Fin (2 ^ a)) (Fin (2 ^ b)) ℝ :=
  Matrix.of fun u v =>
    (quadraticChar (ZMod p) ((boxX p a b u v) ^ 3 + a_c * (boxX p a b u v) + b_c) : ℝ)

private lemma boxX_val_lt {p a b : ℕ} (hbound : 2 ^ (a + b) ≤ p)
    (u : Fin (2 ^ a)) (v : Fin (2 ^ b)) : u.val + v.val * 2 ^ a < p := by
  have hu : u.val < 2 ^ a := u.isLt
  have hv : v.val + 1 ≤ 2 ^ b := v.isLt
  have h1 : u.val + v.val * 2 ^ a < (v.val + 1) * 2 ^ a := by nlinarith
  have h2 : (v.val + 1) * 2 ^ a ≤ 2 ^ b * 2 ^ a := Nat.mul_le_mul_right (2 ^ a) hv
  have h3 : 2 ^ b * 2 ^ a = 2 ^ (a + b) := by rw [mul_comm, pow_add]
  omega

private lemma boxX_injective {p a b : ℕ} [NeZero p] (hbound : 2 ^ (a + b) ≤ p) :
    Function.Injective (fun uv : Fin (2 ^ a) × Fin (2 ^ b) => boxX p a b uv.1 uv.2) := by
  intro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ heq
  have hlt1 := boxX_val_lt hbound u₁ v₁
  have hlt2 := boxX_val_lt hbound u₂ v₂
  have hval := congrArg ZMod.val heq
  unfold boxX at hval
  rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hval
  have h2a_pos : 0 < 2 ^ a := Nat.two_pow_pos a
  have hv_eq : v₁.val = v₂.val := by
    have hdiv1 : (u₁.val + v₁.val * 2 ^ a) / 2 ^ a = v₁.val := by
      rw [Nat.add_mul_div_right _ _ h2a_pos, Nat.div_eq_of_lt u₁.isLt, zero_add]
    have hdiv2 : (u₂.val + v₂.val * 2 ^ a) / 2 ^ a = v₂.val := by
      rw [Nat.add_mul_div_right _ _ h2a_pos, Nat.div_eq_of_lt u₂.isLt, zero_add]
    rw [← hdiv1, ← hdiv2, hval]
  have hu_eq : u₁.val = u₂.val := by rw [hv_eq] at hval; omega
  exact Prod.ext (Fin.ext hu_eq) (Fin.ext hv_eq)

private lemma boxX_col_shift {p a b : ℕ} (u : Fin (2 ^ a)) (v₁ v₂ : Fin (2 ^ b)) :
    boxX p a b u v₂ = boxX p a b u v₁ + (((v₂.val : ZMod p) - (v₁.val : ZMod p)) * ((2 ^ a : ℕ) : ZMod p)) := by
  unfold boxX
  push_cast
  ring

private lemma boxX_col_shift_ne_zero {p a b : ℕ} [NeZero p] (hbound : 2 ^ (a + b) ≤ p)
    {v₁ v₂ : Fin (2 ^ b)} (hne : v₁ ≠ v₂) :
    ((v₂.val : ZMod p) - (v₁.val : ZMod p)) * ((2 ^ a : ℕ) : ZMod p) ≠ 0 := by
  intro h0
  have heq : (fun uv : Fin (2 ^ a) × Fin (2 ^ b) => boxX p a b uv.1 uv.2) (⟨0, Nat.two_pow_pos a⟩, v₂) =
      (fun uv : Fin (2 ^ a) × Fin (2 ^ b) => boxX p a b uv.1 uv.2) (⟨0, Nat.two_pow_pos a⟩, v₁) := by
    dsimp only
    rw [boxX_col_shift ⟨0, Nat.two_pow_pos a⟩ v₁ v₂, h0, add_zero]
  have hprod := boxX_injective hbound heq
  exact hne (congrArg Prod.snd hprod).symm

private lemma boxX_col_image_isAP {p a b : ℕ} [Fact p.Prime] (hbound : 2 ^ (a + b) ≤ p)
    (v : Fin (2 ^ b)) :
    let I : Finset (ZMod p) := Finset.univ.image (fun u : Fin (2 ^ a) => boxX p a b u v)
    IsArithProgression I ∧ I.card = 2 ^ a ∧
    Set.InjOn (fun u : Fin (2 ^ a) => boxX p a b u v) ((Finset.univ : Finset (Fin (2 ^ a))) : Set (Fin (2 ^ a))) := by
  intro I
  have hinj : Set.InjOn (fun u : Fin (2 ^ a) => boxX p a b u v)
      ((Finset.univ : Finset (Fin (2 ^ a))) : Set (Fin (2 ^ a))) := by
    intro u₁ _ u₂ _ heq
    have heq' : (fun uv : Fin (2 ^ a) × Fin (2 ^ b) => boxX p a b uv.1 uv.2) (u₁, v) =
        (fun uv : Fin (2 ^ a) × Fin (2 ^ b) => boxX p a b uv.1 uv.2) (u₂, v) := heq
    exact congrArg Prod.fst (boxX_injective hbound heq')
  have hcard : I.card = 2 ^ a := by
    dsimp only [I]
    rw [Finset.card_image_of_injOn hinj, Finset.card_univ, Fintype.card_fin]
  have hAP : IsArithProgression I := by
    refine ⟨((v.val * 2 ^ a : ℕ) : ZMod p), 1, 2 ^ a, fun x => ?_⟩
    simp only [I, Finset.mem_image, Finset.mem_univ, true_and, nsmul_eq_mul, mul_one]
    constructor
    · rintro ⟨u, rfl⟩
      refine ⟨u.val, u.isLt, ?_⟩
      unfold boxX; push_cast; ring
    · rintro ⟨k, hk, rfl⟩
      refine ⟨⟨k, hk⟩, ?_⟩
      unfold boxX; push_cast; ring
  exact ⟨hAP, hcard, hinj⟩

/-- **100% Unconditional Spectral Operator Norm Bound for `M_{χ_V}` (`weierstrass_chi_matrix_hasOpNormLe`,
complete!):**
For EVERY prime `p ≥ 5`, ALL `a_c, b_c : ZMod p`, and ANY bit-split `(a, b)` with `2^(a+b) ≤ p / 2`:
`‖M_{χ_V}‖_{op} ≤ √(2^a + (2^b - 1) * 6 √p * ((2/π) ln p + 6/5))`! -/
theorem weierstrass_chi_matrix_hasOpNormLe {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (a_c b_c : ZMod p) {a b : ℕ} (hbound : 2 ^ (a + b) ≤ p) (h2a_le : 2 ^ a ≤ p / 2) :
    HasOpNormLe (chiMat p a_c b_c a b)
      (Real.sqrt ((2 ^ a : ℝ) + ((2 ^ b : ℝ) - 1) *
        (6 * Real.sqrt (p : ℝ) * ((2 / Real.pi) * Real.log (p : ℝ) + 6 / 5)))) := by
  have hp_le : 2 ^ (a + b) ≤ p := hbound
  have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
  have hBoff_nn : 0 ≤ 6 * Real.sqrt (p : ℝ) * ((2 / Real.pi) * Real.log (p : ℝ) + 6 / 5) := by
    positivity
  have h2b_sub_nn : 0 ≤ (2 ^ b : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (2 ^ b : ℝ) := by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ b)
    linarith
  have hG := hasOpNormLe_of_gram_gershgorin (chiMat p a_c b_c a b)
    (D := (2 ^ a : ℝ))
    (R := ((2 ^ b : ℝ) - 1) * (6 * Real.sqrt (p : ℝ) * ((2 / Real.pi) * Real.log (p : ℝ) + 6 / 5)))
    (by positivity)
    (fun v => by
      have hterm : ∀ u : Fin (2 ^ a), (chiMat p a_c b_c a b u v) ^ 2 ≤ 1 := fun u => by
        simp only [chiMat, Matrix.of_apply]
        by_cases h0 : (boxX p a b u v) ^ 3 + a_c * (boxX p a b u v) + b_c = 0
        · rw [h0, MulChar.map_zero]; norm_num
        · rcases quadraticChar_dichotomy h0 with h | h <;> rw [h] <;> norm_num
      calc ∑ u : Fin (2 ^ a), chiMat p a_c b_c a b u v * chiMat p a_c b_c a b u v
          = ∑ u : Fin (2 ^ a), (chiMat p a_c b_c a b u v) ^ 2 := by simp_rw [sq]
        _ ≤ ∑ _u : Fin (2 ^ a), (1 : ℝ) := Finset.sum_le_sum fun u _ => hterm u
        _ = (2 ^ a : ℝ) := by simp)
    (fun v₁ => by
      have hpt : ∀ v₂ ∈ (Finset.univ : Finset (Fin (2 ^ b))).erase v₁,
          |∑ u : Fin (2 ^ a), chiMat p a_c b_c a b u v₁ * chiMat p a_c b_c a b u v₂| ≤
            6 * Real.sqrt (p : ℝ) * ((2 / Real.pi) * Real.log (p : ℝ) + 6 / 5) := fun v₂ hv₂ => by
        have hne : v₁ ≠ v₂ := (Finset.ne_of_mem_erase hv₂).symm
        let c : ZMod p := ((v₂.val : ZMod p) - (v₁.val : ZMod p)) * ((2 ^ a : ℕ) : ZMod p)
        have hc : c ≠ 0 := boxX_col_shift_ne_zero hp_le hne
        obtain ⟨hAP, hcard, hinj⟩ := boxX_col_image_isAP hp_le v₁
        let I : Finset (ZMod p) := Finset.univ.image (fun u : Fin (2 ^ a) => boxX p a b u v₁)
        have hsum_eq : ∑ u : Fin (2 ^ a), chiMat p a_c b_c a b u v₁ * chiMat p a_c b_c a b u v₂ =
            ∑ x ∈ I, (quadraticChar (ZMod p) (x ^ 3 + a_c * x + b_c) : ℝ) *
              (quadraticChar (ZMod p) ((x + c) ^ 3 + a_c * (x + c) + b_c) : ℝ) := by
          dsimp only [I]
          rw [Finset.sum_image hinj]
          refine Finset.sum_congr rfl fun u _ => ?_
          simp only [chiMat, Matrix.of_apply, boxX_col_shift u v₁ v₂, c]
        rw [hsum_eq]
        exact weierstrass_chi_shift_ap_sum_abs_le hp5 a_c b_c hc hAP (hcard.symm ▸ h2a_le)
      calc ∑ v₂ ∈ (Finset.univ : Finset (Fin (2 ^ b))).erase v₁,
              |∑ u : Fin (2 ^ a), chiMat p a_c b_c a b u v₁ * chiMat p a_c b_c a b u v₂|
          ≤ ∑ _v₂ ∈ (Finset.univ : Finset (Fin (2 ^ b))).erase v₁,
              (6 * Real.sqrt (p : ℝ) * ((2 / Real.pi) * Real.log (p : ℝ) + 6 / 5)) :=
            Finset.sum_le_sum hpt
        _ = (((Finset.univ : Finset (Fin (2 ^ b))).erase v₁).card : ℝ) *
              (6 * Real.sqrt (p : ℝ) * ((2 / Real.pi) * Real.log (p : ℝ) + 6 / 5)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((2 ^ b : ℝ) - 1) *
              (6 * Real.sqrt (p : ℝ) * ((2 / Real.pi) * Real.log (p : ℝ) + 6 / 5)) := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ v₁), Finset.card_univ, Fintype.card_fin,
              Nat.cast_sub (Nat.one_le_two_pow : 1 ≤ 2 ^ b), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one])
  exact hG



/-! ## 3. Exact `oddParitySign` DFT `L¹` Bound & Sharp Dyadic `stairConst` -/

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


end P521Sweep
