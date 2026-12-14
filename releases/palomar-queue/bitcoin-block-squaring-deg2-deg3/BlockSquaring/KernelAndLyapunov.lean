module

public import BlockSquaring.Defs
public import BlockSquaring.WeilCharSumEngine
import Mathlib.Tactic

/-!
# Section 1: Finite-Sum Trapezoidal Reproducing Kernel & 1- and 2-Term Rational Lyapunov Engine

Self-contained pure finite-sum formalization (zero explicit `MeasureTheory` usage) of:
1. Discrete Fejér kernel nonnegativity (`fejerKernel_eq_norm_sq`, zero division by `sin`)
   and shifted trapezoidal reproducing kernel (`trapKernel_reproduces_trigPoly`,
   `trapKernel_reproduces_walshRieszSum`).
2. Zero-aliasing sub-prime `L¹` kernel bound `(A + B) / (A - B)` whenever `A ≤ p`
   (`fejerKernel_prime_L1_eq_one`, `trapKernel_prime_L1_subprime_le`).
3. Generic Ruelle dyadic transfer decimation (`riesz_dyadic_L1_le_of_lyapunov`) and
   exact Bernstein/Putinar rational certificates for the 1-term (`λ₁ = 53/40`) and 2-term
   (`λ₂ = 1323/1000`) Lyapunov weights (`prime_walshRiesz_L1_subprime_1term`,
   `prime_walshRiesz_L1_subprime_2term`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 1024

namespace BlockSquaring.Proofs

open scoped BigOperators Polynomial
open Finset Polynomial BlockSquaring BlockSquaring.WeilCharSumEngine

/-! ### 1.0 Basic `ZMod 2` and `MCAffine` Evaluation Helpers -/

lemma z2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

@[simp] lemma z2_add_self (a : ZMod 2) : a + a = 0 := by
  rcases z2_eq_zero_or_one a with rfl | rfl <;> decide

lemma z2_two_eq_zero : (2 : ZMod 2) = 0 := rfl

lemma z2_eq_iff_add_eq_zero (a b : ZMod 2) : a = b ↔ a + b = 0 := by
  rcases z2_eq_zero_or_one a with rfl | rfl <;> rcases z2_eq_zero_or_one b with rfl | rfl <;> decide

@[simp] lemma z2_neg_eq (a : ZMod 2) : -a = a := by
  rcases z2_eq_zero_or_one a with rfl | rfl <;> decide

@[simp] lemma z2_sub_eq_add (a b : ZMod 2) : a - b = a + b := by
  rw [sub_eq_add_neg, z2_neg_eq]

lemma boolToZ2_xor (a b : Bool) : boolToZ2 (xor a b) = boolToZ2 a + boolToZ2 b := by
  cases a <;> cases b <;> decide

lemma boolToZ2_and (a b : Bool) : boolToZ2 (a && b) = boolToZ2 a * boolToZ2 b := by
  cases a <;> cases b <;> decide

lemma boolToZ2_not (b : Bool) : boolToZ2 (!b) = 1 + boolToZ2 b := by
  cases b <;> decide

@[simp] lemma boolToZ2_z2ToBool (a : ZMod 2) : boolToZ2 (z2ToBool a) = a := by
  rcases z2_eq_zero_or_one a with rfl | rfl <;> decide

@[simp] lemma z2ToBool_boolToZ2 (b : Bool) : z2ToBool (boolToZ2 b) = b := by
  cases b <;> decide

lemma foldl_xor_boolToZ2 {α : Type*} (l : List α) (f : α → Bool) (init : Bool) :
    boolToZ2 (l.foldl (fun acc i => xor acc (f i)) init) =
      boolToZ2 init + (l.map (fun i => boolToZ2 (f i))).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a tl ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, boolToZ2_xor, add_assoc]

lemma mcAffine_eval_z2 {k : ℕ} (L : MCAffine k) (v : Fin k → Bool) :
    boolToZ2 (L.eval v) =
      boolToZ2 L.const + ∑ i : Fin k, boolToZ2 (L.mask i) * boolToZ2 (v i) := by
  unfold MCAffine.eval
  rw [foldl_xor_boolToZ2, ← Fin.sum_univ_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ => boolToZ2_and _ _


/-- Exact 1-term rational Lyapunov weight `w₁(θ) = 1 + (2/7) sin(π θ)` on `[0, 1]`. -/
noncomputable def lyapunovW1 (θ : ℝ) : ℝ :=
  1 + (2 / 7 : ℝ) * Real.sin (Real.pi * θ)

/-- Exact 2-term rational Lyapunov weight `w₂(θ) = 1 + (7/20) sin(π θ) - (7/200) sin²(π θ)`. -/
noncomputable def lyapunovW2 (θ : ℝ) : ℝ :=
  1 + (7 / 20 : ℝ) * Real.sin (Real.pi * θ) - (7 / 200 : ℝ) * (Real.sin (Real.pi * θ)) ^ 2

/-! ### 1.1 Elementary Properties of `eCircle`, `z2SignR`, and `bitDecode` -/

lemma eCircle_zero : eCircle 0 = 1 := by
  simp [eCircle]

lemma eCircle_add (x y : ℝ) : eCircle (x + y) = eCircle x * eCircle y := by
  unfold eCircle
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma eCircle_neg (x : ℝ) : eCircle (-x) = (eCircle x)⁻¹ := by
  unfold eCircle
  rw [← Complex.exp_neg]
  congr 1
  push_cast
  ring

lemma eCircle_sub (x y : ℝ) : eCircle (x - y) = eCircle x * (eCircle y)⁻¹ := by
  rw [sub_eq_add_neg, eCircle_add, eCircle_neg]

lemma eCircle_conj (x : ℝ) : star (eCircle x) = eCircle (-x) := by
  unfold eCircle
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

lemma eCircle_int (n : ℤ) : eCircle (n : ℝ) = 1 := by
  unfold eCircle
  have h : 2 * Real.pi * Complex.I * ((n : ℝ) : ℂ) = (n : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I n

lemma eCircle_nat (n : ℕ) : eCircle (n : ℝ) = 1 := by
  simpa using eCircle_int (n : ℤ)

lemma eCircle_add_int (θ : ℝ) (n : ℤ) : eCircle (θ + n) = eCircle θ := by
  rw [eCircle_add, eCircle_int, mul_one]

lemma eCircle_half : eCircle (1 / 2 : ℝ) = -1 := by
  unfold eCircle
  have h : 2 * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ) = Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_pi_mul_I]

lemma norm_eCircle (θ : ℝ) : ‖eCircle θ‖ = 1 := by
  unfold eCircle
  have h : 2 * Real.pi * Complex.I * (θ : ℂ) = ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma eCircle_mul_nat (k : ℕ) (θ : ℝ) : eCircle ((k : ℝ) * θ) = (eCircle θ) ^ k := by
  induction k with
  | zero => simp [eCircle_zero]
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul, eCircle_add, ih, pow_succ]

lemma eCircle_eq_stdAddChar {N : ℕ} [NeZero N] (k : ℤ) :
    eCircle ((k : ℝ) / (N : ℝ)) = (ZMod.stdAddChar (k : ZMod N) : ℂ) := by
  unfold eCircle
  rw [ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

lemma eCircle_nat_eq_stdAddChar {N : ℕ} [NeZero N] (k : ℕ) :
    eCircle ((k : ℝ) / (N : ℝ)) = (ZMod.stdAddChar (k : ZMod N) : ℂ) := by
  simpa using eCircle_eq_stdAddChar (N := N) (k : ℤ)

lemma sum_eCircle_div_fin {N : ℕ} (hN : 0 < N) (k : ℤ) :
    (∑ t : Fin N, eCircle ((k : ℝ) * ((t.val : ℝ) / (N : ℝ)))) =
      if (N : ℤ) ∣ k then (N : ℂ) else 0 := by
  have : NeZero N := ⟨hN.ne'⟩
  have hterm : ∀ t : Fin N,
      eCircle ((k : ℝ) * ((t.val : ℝ) / (N : ℝ))) =
        (ZMod.stdAddChar ((k : ZMod N) * ((t.val : ℕ) : ZMod N)) : ℂ) := fun t => by
    have h1 : (k : ℝ) * ((t.val : ℝ) / (N : ℝ)) = (((k * (t.val : ℤ) : ℤ) : ℝ) / (N : ℝ)) := by
      push_cast; ring
    rw [h1, eCircle_eq_stdAddChar]
    simp only [Int.cast_mul, Int.cast_natCast]
  simp_rw [hterm]
  let eFinZMod : Fin N ≃ ZMod N :=
    { toFun := fun t => (t.val : ZMod N)
      invFun := fun x => ⟨x.val, x.val_lt⟩
      left_inv := fun t => Fin.ext (ZMod.val_natCast_of_lt t.isLt)
      right_inv := fun x => ZMod.natCast_zmod_val x }
  have heq : (∑ t : Fin N, (ZMod.stdAddChar ((k : ZMod N) * ((t.val : ℕ) : ZMod N)) : ℂ)) =
      ∑ x : ZMod N, (ZMod.stdAddChar ((k : ZMod N) * x) : ℂ) :=
    Fintype.sum_equiv eFinZMod
      (fun t : Fin N => (ZMod.stdAddChar ((k : ZMod N) * ((t.val : ℕ) : ZMod N)) : ℂ))
      (fun x : ZMod N => (ZMod.stdAddChar ((k : ZMod N) * x) : ℂ)) (fun _ => rfl)
  rw [heq, sum_stdAddChar_mul]
  have hiff : (k : ZMod N) = 0 ↔ (N : ℤ) ∣ k := ZMod.intCast_zmod_eq_zero_iff_dvd k N
  by_cases h : (N : ℤ) ∣ k
  · simp only [h, hiff.mpr h, ↓reduceIte]
  · simp only [h, show (k : ZMod N) ≠ 0 from fun h0 => h (hiff.mp h0), ↓reduceIte]

lemma norm_one_add_eCircle (θ : ℝ) :
    ‖(1 : ℂ) + eCircle θ‖ = 2 * |Real.cos (Real.pi * θ)| := by
  have hfac : (1 : ℂ) + eCircle θ =
      eCircle (θ / 2) * ((2 * Real.cos (Real.pi * θ) : ℝ) : ℂ) := by
    have hcos : ((2 * Real.cos (Real.pi * θ) : ℝ) : ℂ) =
        eCircle (θ / 2) + eCircle (-(θ / 2)) := by
      rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos]
      rw [Complex.cos]
      unfold eCircle
      have h1 : 2 * Real.pi * Complex.I * ((θ / 2 : ℝ) : ℂ) = ((Real.pi : ℂ) * (θ : ℂ)) * Complex.I := by
        push_cast; ring
      have h2 : 2 * Real.pi * Complex.I * ((-(θ / 2) : ℝ) : ℂ) = -((Real.pi : ℂ) * (θ : ℂ)) * Complex.I := by
        push_cast; ring
      rw [h1, h2]
      push_cast
      ring
    rw [hcos, mul_add, ← eCircle_add, ← eCircle_add]
    have h1 : θ / 2 + θ / 2 = θ := by ring
    have h2 : θ / 2 + -(θ / 2) = 0 := by ring
    rw [h1, h2, eCircle_zero]
    ring
  rw [hfac, norm_mul, norm_eCircle, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]

lemma norm_one_sub_eCircle (θ : ℝ) :
    ‖(1 : ℂ) - eCircle θ‖ = 2 * |Real.sin (Real.pi * θ)| := by
  have h1 : (1 : ℂ) - eCircle θ = -(eCircle θ - 1) := by ring
  rw [h1, norm_neg]
  have hexp : eCircle θ = Complex.exp (Complex.I * ((2 * Real.pi * θ : ℝ) : ℂ)) := by
    unfold eCircle; congr 1; push_cast; ring
  rw [hexp, Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [show 2 * Real.pi * θ / 2 = Real.pi * θ by ring, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]

lemma z2SignR_zero : z2SignR 0 = 1 := rfl
lemma z2SignR_one : z2SignR 1 = -1 := by
  unfold z2SignR
  have h : (1 : ZMod 2) ≠ 0 := by decide
  simp [h]

lemma z2SignR_add (a b : ZMod 2) : z2SignR (a + b) = z2SignR a * z2SignR b := by
  rcases z2_eq_zero_or_one a with rfl | rfl <;>
  rcases z2_eq_zero_or_one b with rfl | rfl
  · simp [z2SignR_zero]
  · simp [z2SignR_zero, z2SignR_one]
  · simp [z2SignR_zero, z2SignR_one]
  · rw [z2_add_self, z2SignR_zero, z2SignR_one]; norm_num

lemma z2SignR_sq (a : ZMod 2) : (z2SignR a) ^ 2 = 1 := by
  rcases z2_eq_zero_or_one a with rfl | rfl
  · simp [z2SignR_zero]
  · rw [z2SignR_one]; norm_num

lemma abs_z2SignR (a : ZMod 2) : |z2SignR a| = 1 := by
  rcases z2_eq_zero_or_one a with rfl | rfl
  · simp [z2SignR_zero]
  · rw [z2SignR_one]; norm_num

lemma z2SignR_eq_one_or_neg_one (a : ZMod 2) : z2SignR a = 1 ∨ z2SignR a = -1 := by
  rcases z2_eq_zero_or_one a with rfl | rfl
  · left; exact z2SignR_zero
  · right; exact z2SignR_one

lemma bitDecode_lt {m : ℕ} (x : Fin m → Bool) : bitDecode x < 2 ^ m := by
  induction m with
  | zero => simp [bitDecode]
  | succ m ih =>
    unfold bitDecode
    rw [Fin.sum_univ_castSucc]
    have hprev : (∑ i : Fin m, if x i.castSucc then 2 ^ i.castSucc.val else 0) < 2 ^ m :=
      ih (fun i => x i.castSucc)
    have hlast : (if x (Fin.last m) then 2 ^ (Fin.last m).val else 0) ≤ 2 ^ m := by
      split_ifs <;> simp
    rw [pow_succ]
    omega

/-- Little-endian binary encoding of `n : ℕ` into `Fin m → Bool`. -/
def bitEncode (m : ℕ) (n : ℕ) : Fin m → Bool :=
  fun j => decide ((n / 2 ^ j.val) % 2 = 1)

lemma bitDecode_bitEncode {m n : ℕ} (hn : n < 2 ^ m) : bitDecode (bitEncode m n) = n := by
  induction m generalizing n with
  | zero =>
    have hn0 : n = 0 := by simpa using hn
    subst hn0; simp [bitDecode]
  | succ m ih =>
    unfold bitDecode bitEncode
    rw [Fin.sum_univ_castSucc]
    have hlt_lo : n % 2 ^ m < 2 ^ m := Nat.mod_lt n (by positivity)
    have hdiv_lt : n / 2 ^ m < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      simpa [pow_succ, mul_comm] using hn
    have hlow : (∑ i : Fin m, if decide ((n / 2 ^ i.castSucc.val) % 2 = 1) then 2 ^ i.castSucc.val else 0) =
        n % 2 ^ m := by
      have hcongr : ∀ i : Fin m,
          (n / 2 ^ i.val) % 2 = ((n % 2 ^ m) / 2 ^ i.val) % 2 := fun i => by
        have hpow : 2 ^ m = 2 ^ i.val * 2 ^ (m - i.val) := by
          rw [← pow_add]; congr 1; omega
        have h2 : 2 ∣ 2 ^ (m - i.val) := dvd_pow_self 2 (by omega)
        rcases h2 with ⟨q, hq⟩
        have hsplit : n = n % 2 ^ m + 2 ^ i.val * (2 * (q * (n / 2 ^ m))) := by
          calc n = n % 2 ^ m + 2 ^ m * (n / 2 ^ m) := (Nat.mod_add_div n (2 ^ m)).symm
            _ = n % 2 ^ m + (2 ^ i.val * (2 * q)) * (n / 2 ^ m) := by
                congr 2; rw [hpow, hq]
            _ = n % 2 ^ m + 2 ^ i.val * (2 * (q * (n / 2 ^ m))) := by ring
        calc (n / 2 ^ i.val) % 2
            = ((n % 2 ^ m + 2 ^ i.val * (2 * (q * (n / 2 ^ m)))) / 2 ^ i.val) % 2 := by
              rw [← hsplit]
          _ = ((n % 2 ^ m) / 2 ^ i.val + 2 * (q * (n / 2 ^ m))) % 2 := by
              rw [Nat.add_mul_div_left _ _ (by positivity : 0 < 2 ^ i.val)]
          _ = ((n % 2 ^ m) / 2 ^ i.val) % 2 := by
              rw [Nat.add_mul_mod_self_left]
      calc (∑ i : Fin m, if decide ((n / 2 ^ i.castSucc.val) % 2 = 1) then 2 ^ i.castSucc.val else 0)
          = ∑ i : Fin m, if decide (((n % 2 ^ m) / 2 ^ i.val) % 2 = 1) then 2 ^ i.val else 0 :=
            Finset.sum_congr rfl fun i _ => by simp only [Fin.val_castSucc, hcongr i]
        _ = n % 2 ^ m := ih hlt_lo
    have hbit : (if decide ((n / 2 ^ m) % 2 = 1) then 2 ^ m else 0) = 2 ^ m * (n / 2 ^ m) := by
      have h01 : n / 2 ^ m = 0 ∨ n / 2 ^ m = 1 := by
        generalize n / 2 ^ m = d at hdiv_lt ⊢
        omega
      rcases h01 with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hlow]
    simp only [Fin.val_last]
    rw [hbit, Nat.mod_add_div]

lemma bitDecode_injective (m : ℕ) : Function.Injective (bitDecode (m := m)) := by
  induction m with
  | zero =>
    intro x y _; ext i; exact Fin.elim0 i
  | succ m ih =>
    intro x y hxy
    unfold bitDecode at hxy
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hxy
    have hxlo : (∑ i : Fin m, if x i.castSucc then 2 ^ i.val else 0) < 2 ^ m :=
      bitDecode_lt (fun i => x i.castSucc)
    have hylo : (∑ i : Fin m, if y i.castSucc then 2 ^ i.val else 0) < 2 ^ m :=
      bitDecode_lt (fun i => y i.castSucc)
    simp only [Fin.val_last, Fin.val_castSucc] at hxy
    have hlast : x (Fin.last m) = y (Fin.last m) := by
      cases hx : x (Fin.last m) <;> cases hy : y (Fin.last m)
      · rfl
      · simp only [hx, hy, ↓reduceIte, Bool.false_eq_true, add_zero] at hxy; omega
      · simp only [hx, hy, ↓reduceIte, Bool.false_eq_true, add_zero] at hxy; omega
      · rfl
    have hlo_eq : bitDecode (fun i : Fin m => x i.castSucc) =
        bitDecode (fun i : Fin m => y i.castSucc) := by
      rw [hlast] at hxy
      unfold bitDecode
      exact Nat.add_right_cancel hxy
    have hprev := ih hlo_eq
    ext i
    refine Fin.lastCases ?_ ?_ i
    · exact hlast
    · intro j; exact congrFun hprev j

/-- Equivalence between `Fin m → Bool` and `Fin (2 ^ m)` via `bitDecode`. -/
def bitDecodeEquiv (m : ℕ) : (Fin m → Bool) ≃ Fin (2 ^ m) where
  toFun x := ⟨bitDecode x, bitDecode_lt x⟩
  invFun n := bitEncode m n.val
  left_inv x := bitDecode_injective m (bitDecode_bitEncode (bitDecode_lt x))
  right_inv n := Fin.ext (bitDecode_bitEncode n.isLt)

/-- Riesz-product factorization of the binary Walsh sum:
`walshRieszSum a θ = ∏_{j < m} (1 + (-1)^{a_j} e(2^j θ))`. -/
theorem walshRieszSum_eq_prod {m : ℕ} (a : Fin m → Bool) (θ : ℝ) :
    walshRieszSum a θ =
      ∏ j : Fin m, (1 + (z2SignR (boolToZ2 (a j)) : ℂ) * eCircle (((2 ^ j.val : ℕ) : ℝ) * θ)) := by
  induction m with
  | zero =>
    unfold walshRieszSum
    simp [bitInner, bitDecode, z2SignR, eCircle_zero]
  | succ m ih =>
    unfold walshRieszSum
    rw [Fin.prod_univ_castSucc]
    let e : (Fin (m + 1) → Bool) ≃ (Fin m → Bool) × Bool :=
      { toFun := fun x => (fun i => x i.castSucc, x (Fin.last m))
        invFun := fun p => Fin.snoc (α := fun _ => Bool) p.1 p.2
        left_inv := fun x => by
          ext i
          refine Fin.lastCases ?_ ?_ i
          · simp
          · intro j; simp
        right_inv := fun p => by
          ext i
          · simp
          · simp }
    rw [Fintype.sum_equiv e _ (fun p =>
      (z2SignR (bitInner (fun i => a i.castSucc) p.1) : ℂ) *
        eCircle ((bitDecode p.1 : ℝ) * θ) *
      ((z2SignR (boolToZ2 (a (Fin.last m)) * boolToZ2 p.2) : ℂ) *
        eCircle (((if p.2 then 2 ^ m else 0 : ℕ) : ℝ) * θ)))]
    · rw [Fintype.sum_prod_type]
      dsimp only
      have hsplit_mul :
          (∑ x : Fin m → Bool, ∑ y : Bool,
            ((z2SignR (bitInner (fun i => a i.castSucc) x) : ℂ) * eCircle ((bitDecode x : ℝ) * θ)) *
            ((z2SignR (boolToZ2 (a (Fin.last m)) * boolToZ2 y) : ℂ) *
              eCircle (((if y then 2 ^ m else 0 : ℕ) : ℝ) * θ))) =
          (∑ x : Fin m → Bool,
            (z2SignR (bitInner (fun i => a i.castSucc) x) : ℂ) * eCircle ((bitDecode x : ℝ) * θ)) *
          (∑ y : Bool,
            (z2SignR (boolToZ2 (a (Fin.last m)) * boolToZ2 y) : ℂ) *
              eCircle (((if y then 2 ^ m else 0 : ℕ) : ℝ) * θ)) := by
        rw [Finset.sum_mul_sum]
      rw [hsplit_mul]
      have hih : (∑ x : Fin m → Bool,
          (z2SignR (bitInner (fun i => a i.castSucc) x) : ℂ) * eCircle ((bitDecode x : ℝ) * θ)) =
          ∏ j : Fin m, (1 + (z2SignR (boolToZ2 (a j.castSucc)) : ℂ) *
            eCircle (((2 ^ j.castSucc.val : ℕ) : ℝ) * θ)) := ih (fun i => a i.castSucc)
      rw [hih]
      congr 1
      rw [Fintype.sum_bool]
      simp [boolToZ2, z2SignR_zero, eCircle_zero, add_comm]
    · intro x
      have hinner : bitInner a x =
          bitInner (fun i => a i.castSucc) (fun i => x i.castSucc) +
            boolToZ2 (a (Fin.last m)) * boolToZ2 (x (Fin.last m)) := by
        unfold bitInner
        rw [Fin.sum_univ_castSucc]
      have hdec : bitDecode x =
          bitDecode (fun i => x i.castSucc) + if x (Fin.last m) then 2 ^ m else 0 := by
        unfold bitDecode
        rw [Fin.sum_univ_castSucc]
        simp [Fin.val_last]
      rw [hinner, z2SignR_add, Complex.ofReal_mul, hdec, Nat.cast_add, add_mul, eCircle_add]
      dsimp [e]
      ring

/-! ### 1.2 Discrete Fejér Kernel Nonnegativity & Shifted Trapezoidal Reproducing Kernel (`A1.1`) -/

/-- Exact Dirichlet-squared representation of the discrete Fejér kernel:
`fejerKernel R φ = R⁻¹ * ‖∑_{j < R} e(j φ)‖²` (purely real and nonnegative, zero trig division!). -/
theorem fejerKernel_eq_norm_sq {R : ℕ} (hR : 0 < R) (φ : ℝ) :
    fejerKernel R φ =
      ((((R : ℝ)⁻¹ * ‖∑ j ∈ Finset.range R, eCircle ((j : ℝ) * φ)‖ ^ 2) : ℝ) : ℂ) := by
  have hR0 : (R : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hR.ne'
  have hsq : ((‖∑ j ∈ Finset.range R, eCircle ((j : ℝ) * φ)‖ ^ 2 : ℝ) : ℂ) =
      (∑ j ∈ Finset.range R, eCircle ((j : ℝ) * φ)) *
        star (∑ l ∈ Finset.range R, eCircle ((l : ℝ) * φ)) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, hsq, star_sum,
    Finset.sum_mul_sum]
  have hpair : ∑ j ∈ Finset.range R, ∑ l ∈ Finset.range R,
      eCircle ((j : ℝ) * φ) * star (eCircle ((l : ℝ) * φ)) =
      ∑ p ∈ (Finset.range R) ×ˢ (Finset.range R), eCircle (((p.1 : ℤ) - (p.2 : ℤ) : ℝ) * φ) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    rw [eCircle_conj, ← eCircle_add]
    congr 1; push_cast; ring
  rw [hpair]
  have hfiber :
      (∑ p ∈ (Finset.range R) ×ˢ (Finset.range R), eCircle (((p.1 : ℤ) - (p.2 : ℤ) : ℝ) * φ)) =
      ∑ k ∈ Finset.Ioo (-(R : ℤ)) (R : ℤ),
        ∑ _p ∈ ((Finset.range R) ×ˢ (Finset.range R)).filter
            (fun p => (p.1 : ℤ) - (p.2 : ℤ) = k),
          eCircle ((k : ℝ) * φ) := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (s := (Finset.range R) ×ˢ (Finset.range R))
      (t := Finset.Ioo (-(R : ℤ)) (R : ℤ))
      (g := fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ))
      (f := fun p : ℕ × ℕ => eCircle (((p.1 : ℤ) - (p.2 : ℤ) : ℝ) * φ))]
    · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun p hp => ?_
      rw [← Int.cast_sub, (Finset.mem_filter.mp hp).2]
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_range] at hp
      simp only [Finset.mem_Ioo]
      omega
  rw [hfiber, Finset.mul_sum]
  unfold fejerKernel
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (((Finset.range R) ×ˢ (Finset.range R)).filter
      (fun p => (p.1 : ℤ) - (p.2 : ℤ) = k)).card = R - Int.natAbs k := by
    simp only [Finset.mem_Ioo] at hk
    by_cases hk0 : 0 ≤ k
    · lift k to ℕ using hk0
      have hkR : k < R := by omega
      have heq : (((Finset.range R) ×ˢ (Finset.range R)).filter
          (fun p => (p.1 : ℤ) - (p.2 : ℤ) = (k : ℤ))) =
          (Finset.range (R - k)).image (fun l => (l + k, l)) := by
        ext ⟨j, l⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image]
        constructor
        · rintro ⟨⟨hj, hl⟩, hsub⟩
          exact ⟨l, by omega, Prod.ext (by omega) rfl⟩
        · rintro ⟨l', hl', he⟩
          rcases Prod.mk.inj he with ⟨rfl, rfl⟩
          exact ⟨⟨by omega, by omega⟩, by omega⟩
      rw [heq, Finset.card_image_of_injective _ (fun a b h => by simpa using (Prod.mk.inj h).2),
        Finset.card_range, Int.natAbs_natCast]
    · have hk_neg : 0 ≤ -k := by omega
      lift (-k) to ℕ using hk_neg with m hm
      have hmR : m < R := by omega
      have hkm : k = -(m : ℤ) := by omega
      have heq : (((Finset.range R) ×ˢ (Finset.range R)).filter
          (fun p => (p.1 : ℤ) - (p.2 : ℤ) = k)) =
          (Finset.range (R - m)).image (fun j => (j, j + m)) := by
        ext ⟨j, l⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image]
        constructor
        · rintro ⟨⟨hj, hl⟩, hsub⟩
          exact ⟨j, by omega, Prod.ext rfl (by omega)⟩
        · rintro ⟨j', hj', he⟩
          rcases Prod.mk.inj he with ⟨rfl, rfl⟩
          exact ⟨⟨by omega, by omega⟩, by omega⟩
      rw [heq, Finset.card_image_of_injective _ (fun a b h => by simpa using (Prod.mk.inj h).1),
        Finset.card_range, hkm, Int.natAbs_neg, Int.natAbs_natCast]
  rw [hcard]
  have hle : Int.natAbs k ≤ R := by
    simp only [Finset.mem_Ioo] at hk
    omega
  rw [Nat.cast_sub hle, ← mul_assoc]
  congr 1
  push_cast
  field_simp [hR0]

lemma norm_fejerKernel_eq_re {R : ℕ} (hR : 0 < R) (φ : ℝ) :
    ‖fejerKernel R φ‖ = (fejerKernel R φ).re := by
  rw [fejerKernel_eq_norm_sq hR φ, Complex.norm_real, Complex.ofReal_re, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]

/-- Exact Fourier expansion of `trapKernel A B c` on `Ioo (-A) A`. -/
lemma trapKernel_fourier_coeff {A B c : ℕ} (hBA : B < A) (φ : ℝ) :
    trapKernel A B c φ =
      ∑ k ∈ Finset.Ioo (-(A : ℤ)) (A : ℤ),
        ((if Int.natAbs k ≤ B then (1 : ℝ)
          else ((A - Int.natAbs k : ℕ) : ℝ) / ((A - B : ℕ) : ℝ)) : ℂ) *
          eCircle (((k + (c : ℤ) : ℤ) : ℝ) * φ) := by
  have hAB_pos : 0 < A - B := by omega
  have hAB_ne : ((A - B : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hAB_pos.ne'
  have hsub : Finset.Ioo (-(B : ℤ)) (B : ℤ) ⊆ Finset.Ioo (-(A : ℤ)) (A : ℤ) := by
    intro k hk
    simp only [Finset.mem_Ioo] at hk ⊢; omega
  have hB_ext : (B : ℂ) * fejerKernel B φ =
      ∑ k ∈ Finset.Ioo (-(A : ℤ)) (A : ℤ),
        (if Int.natAbs k < B then ((B - Int.natAbs k : ℕ) : ℂ) else 0) * eCircle ((k : ℝ) * φ) := by
    unfold fejerKernel
    rw [Finset.mul_sum, ← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_Ioo] at hk
      have hlt : Int.natAbs k < B := by omega
      have hB_pos : 0 < B := by omega
      have hB_ne : (B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hB_pos.ne'
      rw [ite_eq_left hlt, ← mul_assoc]
      congr 1
      rw [Nat.cast_sub (le_of_lt hlt)]
      push_cast
      field_simp [hB_ne]
    · intro k _ hkB
      have hge : ¬ Int.natAbs k < B := by
        simp only [Finset.mem_Ioo] at hkB; omega
      simp [hge]
  have hA_ext : (A : ℂ) * fejerKernel A φ =
      ∑ k ∈ Finset.Ioo (-(A : ℤ)) (A : ℤ),
        ((A - Int.natAbs k : ℕ) : ℂ) * eCircle ((k : ℝ) * φ) := by
    unfold fejerKernel
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_Ioo] at hk
    have hlt : Int.natAbs k < A := by omega
    have hA_pos : 0 < A := by omega
    have hA_ne : (A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hA_pos.ne'
    rw [← mul_assoc]
    congr 1
    rw [Nat.cast_sub (le_of_lt hlt)]
    push_cast
    field_simp [hA_ne]
  unfold trapKernel
  rw [hA_ext, hB_ext, ← Finset.sum_sub_distrib, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [Finset.mem_Ioo] at hk
  have hltA : Int.natAbs k < A := by omega
  have he : eCircle ((c : ℝ) * φ) * eCircle ((k : ℝ) * φ) =
      eCircle (((k + (c : ℤ) : ℤ) : ℝ) * φ) := by
    rw [← eCircle_add]; congr 1; push_cast; ring
  have hring : eCircle ((c : ℝ) * φ) *
      ((((A - Int.natAbs k : ℕ) : ℂ) * eCircle ((k : ℝ) * φ) -
        (if Int.natAbs k < B then ((B - Int.natAbs k : ℕ) : ℂ) else 0) * eCircle ((k : ℝ) * φ)) /
        ((A - B : ℕ) : ℂ)) =
      ((((A - Int.natAbs k : ℕ) : ℂ) -
        (if Int.natAbs k < B then ((B - Int.natAbs k : ℕ) : ℂ) else 0)) / ((A - B : ℕ) : ℂ)) *
        (eCircle ((c : ℝ) * φ) * eCircle ((k : ℝ) * φ)) := by
    ring
  rw [hring, he]
  congr 1
  by_cases hle : Int.natAbs k ≤ B
  · simp only [hle, ↓reduceIte, Complex.ofReal_one]
    by_cases hltB : Int.natAbs k < B
    · simp only [hltB, ↓reduceIte]
      rw [Nat.cast_sub (le_of_lt hltA), Nat.cast_sub (le_of_lt hltB),
        Nat.cast_sub (le_of_lt hBA)]
      have hne : (A : ℂ) - (B : ℂ) ≠ 0 := by
        rw [← Nat.cast_sub (le_of_lt hBA)]; exact hAB_ne
      field_simp [hne]
      ring
    · have heqB : Int.natAbs k = B := by omega
      simp only [heqB, lt_irrefl, ↓reduceIte, sub_zero, div_self hAB_ne]
  · have hnotlt : ¬ Int.natAbs k < B := by omega
    simp only [hle, hnotlt, ↓reduceIte, sub_zero]
    push_cast; rfl

/-- **[A1.1a] Exact Zero-Aliasing Finite-Grid Reproduction by `trapKernel`:**
For ANY trigonometric polynomial `P(θ) = ∑_{j < N} c_j e(j θ)` of degree `< N` (in particular
`walshRieszSum a` on `N = 2^m`), with `c = N / 2`, `B = N / 2`, `B < A`, and `A + N / 2 ≤ M`
(`N = 2 * B`):
`P(θ) = M⁻¹ ∑_{t : Fin M} P(t / M) * trapKernel A B B (θ - t / M)` identically! -/
theorem trapKernel_reproduces_trigPoly
    {B A M : ℕ} (hBA : B < A) (hAlias : A + B ≤ M) (hM : 0 < M)
    (coeff : Fin (2 * B) → ℂ) (θ : ℝ) :
    (∑ j : Fin (2 * B), coeff j * eCircle ((j.val : ℝ) * θ)) =
      ((M : ℝ) : ℂ)⁻¹ *
        ∑ t : Fin M,
          (∑ j : Fin (2 * B), coeff j * eCircle ((j.val : ℝ) * ((t.val : ℝ) / (M : ℝ)))) *
            trapKernel A B B (θ - (t.val : ℝ) / (M : ℝ)) := by
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  simp_rw [trapKernel_fourier_coeff hBA]
  let w : ℤ → ℂ := fun k =>
    ((if Int.natAbs k ≤ B then (1 : ℝ)
      else ((A - Int.natAbs k : ℕ) : ℝ) / ((A - B : ℕ) : ℝ)) : ℂ)
  have hstep :
      (∑ t : Fin M,
        (∑ j : Fin (2 * B), coeff j * eCircle ((j.val : ℝ) * ((t.val : ℝ) / (M : ℝ)))) *
          (∑ k ∈ Finset.Ioo (-(A : ℤ)) (A : ℤ),
            w k * eCircle (((k + (B : ℤ) : ℤ) : ℝ) * (θ - (t.val : ℝ) / (M : ℝ))))) =
      ∑ j : Fin (2 * B), coeff j *
        ∑ k ∈ Finset.Ioo (-(A : ℤ)) (A : ℤ),
          w k * eCircle (((k + (B : ℤ) : ℤ) : ℝ) * θ) *
            ∑ t : Fin M, eCircle ((((j.val : ℤ) - (k + (B : ℤ)) : ℤ) : ℝ) *
              ((t.val : ℝ) / (M : ℝ))) := by
    trans ∑ t : Fin M, ∑ j : Fin (2 * B), ∑ k ∈ Finset.Ioo (-(A : ℤ)) (A : ℤ),
        coeff j * (w k * eCircle (((k + (B : ℤ) : ℤ) : ℝ) * θ) *
          eCircle ((((j.val : ℤ) - (k + (B : ℤ)) : ℤ) : ℝ) * ((t.val : ℝ) / (M : ℝ))))
    · refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      have he : eCircle ((j.val : ℝ) * ((t.val : ℝ) / (M : ℝ))) *
          eCircle (((k + (B : ℤ) : ℤ) : ℝ) * (θ - (t.val : ℝ) / (M : ℝ))) =
          eCircle (((k + (B : ℤ) : ℤ) : ℝ) * θ) *
          eCircle ((((j.val : ℤ) - (k + (B : ℤ)) : ℤ) : ℝ) * ((t.val : ℝ) / (M : ℝ))) := by
        rw [← eCircle_add, ← eCircle_add]
        congr 1; push_cast; ring
      calc coeff j * eCircle ((j.val : ℝ) * ((t.val : ℝ) / (M : ℝ))) *
            (w k * eCircle (((k + (B : ℤ) : ℤ) : ℝ) * (θ - (t.val : ℝ) / (M : ℝ))))
          = coeff j * (w k * (eCircle ((j.val : ℝ) * ((t.val : ℝ) / (M : ℝ))) *
              eCircle (((k + (B : ℤ) : ℤ) : ℝ) * (θ - (t.val : ℝ) / (M : ℝ))))) := by ring
        _ = coeff j * (w k * eCircle (((k + (B : ℤ) : ℤ) : ℝ) * θ) *
              eCircle ((((j.val : ℤ) - (k + (B : ℤ)) : ℤ) : ℝ) *
                ((t.val : ℝ) / (M : ℝ)))) := by rw [he]; ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.mul_sum, ← Finset.mul_sum]
  rw [hstep]
  simp_rw [sum_eCircle_div_fin hM]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj_mem : ((j.val : ℤ) - (B : ℤ)) ∈ Finset.Ioo (-(A : ℤ)) (A : ℤ) := by
    simp only [Finset.mem_Ioo]; have := j.isLt; omega
  have hsingle : (∑ k ∈ Finset.Ioo (-(A : ℤ)) (A : ℤ),
      w k * eCircle (((k + (B : ℤ) : ℤ) : ℝ) * θ) *
        if (M : ℤ) ∣ (j.val : ℤ) - (k + (B : ℤ)) then (M : ℂ) else 0) =
      (M : ℂ) * eCircle ((j.val : ℝ) * θ) := by
    rw [Finset.sum_eq_single ((j.val : ℤ) - (B : ℤ))]
    · have hzero : (j.val : ℤ) - (((j.val : ℤ) - (B : ℤ)) + (B : ℤ)) = 0 := by ring
      have hdiv : (M : ℤ) ∣ (0 : ℤ) := dvd_zero _
      have habs : Int.natAbs ((j.val : ℤ) - (B : ℤ)) ≤ B := by have := j.isLt; omega
      simp only [hzero, hdiv, ↓reduceIte]
      have hw1 : w ((j.val : ℤ) - (B : ℤ)) = 1 := by simp [w, habs]
      rw [hw1, one_mul]
      have hadd : (((j.val : ℤ) - (B : ℤ) + (B : ℤ) : ℤ) : ℝ) = (j.val : ℝ) := by
        push_cast; ring
      rw [hadd, mul_comm]
    · intro k hk hne
      simp only [Finset.mem_Ioo] at hk
      have hndvd : ¬ (M : ℤ) ∣ (j.val : ℤ) - (k + (B : ℤ)) := by
        intro hdvd
        have hlt_abs : Int.natAbs ((j.val : ℤ) - (k + (B : ℤ))) < M := by
          have := j.isLt; omega
        have hpos : (j.val : ℤ) - (k + (B : ℤ)) ≠ 0 := by omega
        have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hpos) (Int.natCast_dvd.mp hdvd)
        omega
      simp only [hndvd, ↓reduceIte, mul_zero]
    · intro habs; exact absurd hj_mem habs
  rw [hsingle]
  push_cast
  field_simp [hM0]

/-- Corollary: `trapKernel` reproduces `walshRieszSum a` identically on `Fin M` (`m ≥ 1`). -/
theorem trapKernel_reproduces_walshRieszSum
    {m A M : ℕ} (hm : 1 ≤ m) (hBA : 2 ^ (m - 1) < A) (hAlias : A + 2 ^ (m - 1) ≤ M) (hM : 0 < M)
    (a : Fin m → Bool) (θ : ℝ) :
    walshRieszSum a θ =
      ((M : ℝ) : ℂ)⁻¹ *
        ∑ t : Fin M, walshRieszSum a ((t.val : ℝ) / (M : ℝ)) *
          trapKernel A (2 ^ (m - 1)) (2 ^ (m - 1)) (θ - (t.val : ℝ) / (M : ℝ)) := by
  have h2B : 2 * 2 ^ (m - 1) = 2 ^ m := by
    have : m = (m - 1) + 1 := by omega
    conv_rhs => rw [this, pow_succ, mul_comm]
  let coeff : Fin (2 * 2 ^ (m - 1)) → ℂ := fun j =>
    (z2SignR (bitInner a (bitEncode m j.val)) : ℂ)
  have hrew : ∀ φ : ℝ, walshRieszSum a φ =
      ∑ j : Fin (2 * 2 ^ (m - 1)), coeff j * eCircle ((j.val : ℝ) * φ) := fun φ => by
    unfold walshRieszSum
    let eqv : (Fin m → Bool) ≃ Fin (2 * 2 ^ (m - 1)) :=
      (bitDecodeEquiv m).trans (finCongr h2B.symm)
    refine Fintype.sum_equiv eqv _ _ fun x => ?_
    have hval : (eqv x).val = bitDecode x := rfl
    have henc : bitEncode m (bitDecode x) = x := (bitDecodeEquiv m).left_inv x
    simp only [coeff, hval, henc]
  rw [hrew θ]
  simp_rw [hrew]
  exact trapKernel_reproduces_trigPoly hBA hAlias hM coeff θ

/-- Exact sub-prime Fejér `L¹` average (`R ≤ p`): ZERO nonzero multiples of `p` in `(-R, R)`,
so `(1 / p) ∑_{ξ : Fin p} ‖fejerKernel R (ξ / p - φ)‖ = 1` identically! -/
theorem fejerKernel_prime_L1_eq_one
    {p R : ℕ} (hp : 0 < p) (hR : 0 < R) (hRp : R ≤ p) (φ : ℝ) :
    ((p : ℝ)⁻¹) * ∑ ξ : Fin p, ‖fejerKernel R ((ξ.val : ℝ) / (p : ℝ) - φ)‖ = 1 := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hre : (∑ ξ : Fin p, ‖fejerKernel R ((ξ.val : ℝ) / (p : ℝ) - φ)‖) =
      (∑ ξ : Fin p, fejerKernel R ((ξ.val : ℝ) / (p : ℝ) - φ)).re := by
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun ξ _ => norm_fejerKernel_eq_re hR _
  rw [hre]
  have hsum : (∑ ξ : Fin p, fejerKernel R ((ξ.val : ℝ) / (p : ℝ) - φ)) = (p : ℂ) := by
    unfold fejerKernel
    rw [Finset.sum_comm]
    have hinner : ∀ k ∈ Finset.Ioo (-(R : ℤ)) (R : ℤ),
        (∑ ξ : Fin p, ((1 - (Int.natAbs k : ℝ) / (R : ℝ)) : ℂ) *
          eCircle ((k : ℝ) * ((ξ.val : ℝ) / (p : ℝ) - φ))) =
        if k = 0 then (p : ℂ) else 0 := fun k hk => by
      simp only [Finset.mem_Ioo] at hk
      have hfactor : ∀ ξ : Fin p,
          ((1 - (Int.natAbs k : ℝ) / (R : ℝ)) : ℂ) *
            eCircle ((k : ℝ) * ((ξ.val : ℝ) / (p : ℝ) - φ)) =
          (((1 - (Int.natAbs k : ℝ) / (R : ℝ)) : ℂ) * eCircle (-(k : ℝ) * φ)) *
            eCircle ((k : ℝ) * ((ξ.val : ℝ) / (p : ℝ))) := fun ξ => by
        rw [mul_assoc, ← eCircle_add]; congr 2; ring
      simp_rw [hfactor]
      rw [← Finset.mul_sum, sum_eCircle_div_fin hp]
      by_cases hk0 : k = 0
      · subst hk0
        simp [eCircle_zero]
      · have hndvd : ¬ (p : ℤ) ∣ k := by
          intro hdvd
          have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hk0) (Int.natCast_dvd.mp hdvd)
          omega
        simp only [hndvd, hk0, ↓reduceIte, mul_zero]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
    have h0 : (0 : ℤ) ∈ Finset.Ioo (-(R : ℤ)) (R : ℤ) := by
      simp only [Finset.mem_Ioo]; omega
    simp only [h0, ↓reduceIte]
  rw [hsum, Complex.natCast_re]
  field_simp [hp_pos.ne']

/-- Exact sub-prime `L¹` average for `trapKernel A B c` when `B < A ≤ p`:
`(1 / p) ∑_{ξ : Fin p} ‖trapKernel A B c (ξ / p - φ)‖ ≤ (A + B) / (A - B)` (ZERO mod-`p` aliasing!). -/
theorem trapKernel_prime_L1_subprime_le
    {p A B c : ℕ} (hp : 0 < p) (hB : 0 < B) (hBA : B < A) (hAp : A ≤ p) (φ : ℝ) :
    ((p : ℝ)⁻¹) * ∑ ξ : Fin p, ‖trapKernel A B c ((ξ.val : ℝ) / (p : ℝ) - φ)‖ ≤
      ((A : ℝ) + (B : ℝ)) / ((A - B : ℕ) : ℝ) := by
  have hA_pos : 0 < A := lt_trans hB hBA
  have hBp : B ≤ p := le_trans (le_of_lt hBA) hAp
  have hAB_pos : (0 : ℝ) < ((A - B : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpt : ∀ ξ : Fin p,
      ‖trapKernel A B c ((ξ.val : ℝ) / (p : ℝ) - φ)‖ ≤
        ((A : ℝ) * ‖fejerKernel A ((ξ.val : ℝ) / (p : ℝ) - φ)‖ +
         (B : ℝ) * ‖fejerKernel B ((ξ.val : ℝ) / (p : ℝ) - φ)‖) / ((A - B : ℕ) : ℝ) := fun ξ => by
    unfold trapKernel
    rw [norm_mul, norm_eCircle, one_mul, norm_div, Complex.norm_natCast]
    refine div_le_div_of_nonneg_right ?_ hAB_pos.le
    exact (norm_sub_le _ _).trans (by rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast])
  calc ((p : ℝ)⁻¹) * ∑ ξ : Fin p, ‖trapKernel A B c ((ξ.val : ℝ) / (p : ℝ) - φ)‖
      ≤ ((p : ℝ)⁻¹) * ∑ ξ : Fin p,
          ((A : ℝ) * ‖fejerKernel A ((ξ.val : ℝ) / (p : ℝ) - φ)‖ +
           (B : ℝ) * ‖fejerKernel B ((ξ.val : ℝ) / (p : ℝ) - φ)‖) / ((A - B : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ξ _ => hpt ξ) (by positivity)
    _ = ((A : ℝ) * (((p : ℝ)⁻¹) * ∑ ξ : Fin p, ‖fejerKernel A ((ξ.val : ℝ) / (p : ℝ) - φ)‖) +
         (B : ℝ) * (((p : ℝ)⁻¹) * ∑ ξ : Fin p, ‖fejerKernel B ((ξ.val : ℝ) / (p : ℝ) - φ)‖)) /
          ((A - B : ℕ) : ℝ) := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        ring
    _ = ((A : ℝ) + (B : ℝ)) / ((A - B : ℕ) : ℝ) := by
        rw [fejerKernel_prime_L1_eq_one hp hA_pos hAp φ,
            fejerKernel_prime_L1_eq_one hp hB hBp φ, mul_one, mul_one]

/-- Prime-modulus `L¹` norm of `walshRieszSum a` is bounded by `((A + B) / (A - B))` times the
dyadic-grid `L¹` norm on `Fin M` whenever `2^{m-1} < A ≤ p` and `A + 2^{m-1} ≤ M`. -/
theorem prime_walshRiesz_L1_le_of_dyadic
    {m p A M : ℕ} (hm : 1 ≤ m) (hp : 0 < p) (hBA : 2 ^ (m - 1) < A) (hAp : A ≤ p)
    (hAlias : A + 2 ^ (m - 1) ≤ M) (hM : 0 < M) (a : Fin m → Bool) :
    ((p : ℝ)⁻¹) * ∑ ξ : Fin p, ‖walshRieszSum a ((ξ.val : ℝ) / (p : ℝ))‖ ≤
      (((A : ℝ) + ((2 ^ (m - 1) : ℕ) : ℝ)) / ((A - 2 ^ (m - 1) : ℕ) : ℝ)) *
        (((M : ℝ)⁻¹) * ∑ t : Fin M, ‖walshRieszSum a ((t.val : ℝ) / (M : ℝ))‖) := by
  have hB_pos : 0 < 2 ^ (m - 1) := by positivity
  have hrep : ∀ ξ : Fin p,
      ‖walshRieszSum a ((ξ.val : ℝ) / (p : ℝ))‖ ≤
        ((M : ℝ)⁻¹) * ∑ t : Fin M,
          ‖walshRieszSum a ((t.val : ℝ) / (M : ℝ))‖ *
            ‖trapKernel A (2 ^ (m - 1)) (2 ^ (m - 1))
              ((ξ.val : ℝ) / (p : ℝ) - (t.val : ℝ) / (M : ℝ))‖ := fun ξ => by
    rw [trapKernel_reproduces_walshRieszSum hm hBA hAlias hM a ((ξ.val : ℝ) / (p : ℝ)),
      norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg M)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => by rw [norm_mul])
  calc ((p : ℝ)⁻¹) * ∑ ξ : Fin p, ‖walshRieszSum a ((ξ.val : ℝ) / (p : ℝ))‖
      ≤ ((p : ℝ)⁻¹) * ∑ ξ : Fin p, ((M : ℝ)⁻¹) * ∑ t : Fin M,
          ‖walshRieszSum a ((t.val : ℝ) / (M : ℝ))‖ *
            ‖trapKernel A (2 ^ (m - 1)) (2 ^ (m - 1))
              ((ξ.val : ℝ) / (p : ℝ) - (t.val : ℝ) / (M : ℝ))‖ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ξ _ => hrep ξ) (by positivity)
    _ = ((M : ℝ)⁻¹) * ∑ t : Fin M, ‖walshRieszSum a ((t.val : ℝ) / (M : ℝ))‖ *
          (((p : ℝ)⁻¹) * ∑ ξ : Fin p,
            ‖trapKernel A (2 ^ (m - 1)) (2 ^ (m - 1))
              ((ξ.val : ℝ) / (p : ℝ) - (t.val : ℝ) / (M : ℝ))‖) := by
        rw [← Finset.mul_sum, mul_left_comm]
        congr 1
        rw [Finset.sum_comm]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [← Finset.mul_sum, mul_left_comm]
    _ ≤ ((M : ℝ)⁻¹) * ∑ t : Fin M, ‖walshRieszSum a ((t.val : ℝ) / (M : ℝ))‖ *
          (((A : ℝ) + ((2 ^ (m - 1) : ℕ) : ℝ)) / ((A - 2 ^ (m - 1) : ℕ) : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left
          (trapKernel_prime_L1_subprime_le hp hB_pos hBA hAp _) (norm_nonneg _)
    _ = (((A : ℝ) + ((2 ^ (m - 1) : ℕ) : ℝ)) / ((A - 2 ^ (m - 1) : ℕ) : ℝ)) *
          (((M : ℝ)⁻¹) * ∑ t : Fin M, ‖walshRieszSum a ((t.val : ℝ) / (M : ℝ))‖) := by
        rw [← Finset.sum_mul]; ring

/-! ### 1.3 Generic Ruelle Transfer Decimation + 1-Term (`53/40`) & 2-Term (`1323/1000`) Lyapunov -/

/-- Generic 1-step Ruelle decimation on `Fin (q * 2^m)`:
if a weight `w : ℝ → ℝ` satisfies `1 ≤ w θ ≤ Cw` on `[0, 1]` and the transfer inequality
`(|cos(πθ/2)| w(θ/2) + |sin(πθ/2)| w(θ/2 + 1/2) ≤ lam * w(θ))` (and swapped) on `[0, 1]`,
then `(1 / (q * 2^m)) ∑_{t < q * 2^m} ‖walshRieszSum a (t / (q * 2^m))‖ ≤ Cw * lam^m`! -/
theorem riesz_dyadic_L1_le_of_lyapunov
    {w : ℝ → ℝ} {Cw lam : ℝ} (hlam : 0 ≤ lam)
    (hw_lo : ∀ θ, 0 ≤ θ → θ ≤ 1 → 1 ≤ w θ)
    (hw_hi : ∀ θ, 0 ≤ θ → θ ≤ 1 → w θ ≤ Cw)
    (hstep : ∀ θ, 0 ≤ θ → θ ≤ 1 → ∀ ε : Bool,
      (if ε then
        |Real.sin (Real.pi * (θ / 2))| * w (θ / 2) +
        |Real.cos (Real.pi * (θ / 2))| * w (θ / 2 + 1 / 2)
      else
        |Real.cos (Real.pi * (θ / 2))| * w (θ / 2) +
        |Real.sin (Real.pi * (θ / 2))| * w (θ / 2 + 1 / 2)) ≤ lam * w θ)
    {m q : ℕ} (hq : 1 ≤ q) (a : Fin m → Bool) :
    ((q * 2 ^ m : ℕ) : ℝ)⁻¹ *
      ∑ t : Fin (q * 2 ^ m), ‖walshRieszSum a ((t.val : ℝ) / ((q * 2 ^ m : ℕ) : ℝ))‖ ≤
        Cw * lam ^ m := by
  have hweighted : ∀ (m : ℕ) (a : Fin m → Bool),
      ((q * 2 ^ m : ℕ) : ℝ)⁻¹ *
        ∑ t : Fin (q * 2 ^ m),
          w ((t.val : ℝ) / ((q * 2 ^ m : ℕ) : ℝ)) *
            ‖walshRieszSum a ((t.val : ℝ) / ((q * 2 ^ m : ℕ) : ℝ))‖ ≤
        Cw * lam ^ m := by
    intro m
    induction m with
    | zero =>
      intro a
      have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
      have hone : ∀ t : Fin (q * 2 ^ 0),
          ‖walshRieszSum a ((t.val : ℝ) / ((q * 2 ^ 0 : ℕ) : ℝ))‖ = 1 := fun t => by
        rw [walshRieszSum_eq_prod]; simp
      simp_rw [hone, mul_one]
      have hle : ∑ t : Fin (q * 2 ^ 0), w ((t.val : ℝ) / ((q * 2 ^ 0 : ℕ) : ℝ)) ≤
          ∑ _t : Fin (q * 2 ^ 0), Cw := by
        refine Finset.sum_le_sum fun t _ => hw_hi _ (by positivity) ?_
        have hlt : (t.val : ℝ) ≤ ((q * 2 ^ 0 : ℕ) : ℝ) := by exact_mod_cast le_of_lt t.isLt
        exact (div_le_one (by positivity)).mpr hlt
      calc ((q * 2 ^ 0 : ℕ) : ℝ)⁻¹ *
            ∑ t : Fin (q * 2 ^ 0), w ((t.val : ℝ) / ((q * 2 ^ 0 : ℕ) : ℝ))
          ≤ ((q * 2 ^ 0 : ℕ) : ℝ)⁻¹ * ∑ _t : Fin (q * 2 ^ 0), Cw :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = Cw * lam ^ 0 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pow_zero,
              mul_one]
            have hne : ((q * 2 ^ 0 : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp [hne]
    | succ m ih =>
      intro a
      let M0 : ℕ := q * 2 ^ m
      have hM0_pos : 0 < M0 := by positivity
      have hM1 : q * 2 ^ (m + 1) = M0 + M0 := by dsimp [M0]; ring
      let a_tail : Fin m → Bool := fun j => a j.succ
      -- Split sum over Fin (q * 2^(m+1)) into t and t + M0
      let eqv : Fin (q * 2 ^ (m + 1)) ≃ Fin M0 × Bool :=
        { toFun := fun t =>
            if h : t.val < M0 then (⟨t.val, h⟩, false)
            else (⟨t.val - M0, by have := t.isLt; omega⟩, true)
          invFun := fun p =>
            if p.2 then ⟨p.1.val + M0, by have := p.1.isLt; omega⟩
            else ⟨p.1.val, by have := p.1.isLt; omega⟩
          left_inv := fun t => by
            dsimp only
            by_cases h : t.val < M0
            · simp [h]
            · simp only [h, ↓reduceDIte, ↓reduceIte]
              ext; dsimp; omega
          right_inv := fun ⟨u, b⟩ => by
            cases b
            · simp [u.isLt]
            · have hnot : ¬ u.val + M0 < M0 := by omega
              simp [hnot] }
      have hfactor_norm : ∀ (φ : ℝ),
          ‖walshRieszSum a φ‖ =
            (2 * if a 0 then |Real.sin (Real.pi * φ)| else |Real.cos (Real.pi * φ)|) *
              ‖walshRieszSum a_tail (2 * φ)‖ := fun φ => by
        rw [walshRieszSum_eq_prod, walshRieszSum_eq_prod, Fin.prod_univ_succ, norm_mul]
        congr 1
        · simp only [Fin.val_zero, pow_zero, Nat.cast_one, one_mul]
          cases ha0 : a 0
          · simp [boolToZ2, z2SignR_zero, norm_one_add_eCircle]
          · simp only [boolToZ2, z2SignR_one, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul,
              ← sub_eq_add_neg, ↓reduceIte, norm_one_sub_eCircle]
        · congr 1
          refine Finset.prod_congr rfl fun j _ => ?_
          simp only [a_tail, Fin.val_succ, pow_succ, Nat.cast_mul, Nat.cast_ofNat]
          rw [show ((2 ^ j.val : ℕ) : ℝ) * 2 * φ = ((2 ^ j.val : ℕ) : ℝ) * (2 * φ) by ring]
      have hperiod : ∀ (φ : ℝ), ‖walshRieszSum a_tail (2 * (φ + 1 / 2))‖ =
          ‖walshRieszSum a_tail (2 * φ)‖ := fun φ => by
        congr 1
        unfold walshRieszSum
        refine Finset.sum_congr rfl fun x _ => ?_
        congr 1
        have h : (bitDecode x : ℝ) * (2 * (φ + 1 / 2)) =
            (bitDecode x : ℝ) * (2 * φ) + ((bitDecode x : ℤ) : ℝ) := by push_cast; ring
        rw [h, eCircle_add_int]
      have htrig_shift : ∀ (φ : ℝ),
          |Real.sin (Real.pi * (φ + 1 / 2))| = |Real.cos (Real.pi * φ)| ∧
          |Real.cos (Real.pi * (φ + 1 / 2))| = |Real.sin (Real.pi * φ)| := fun φ => by
        constructor
        · rw [show Real.pi * (φ + 1 / 2) = Real.pi * φ + Real.pi / 2 by ring,
            Real.sin_add_pi_div_two]
        · rw [show Real.pi * (φ + 1 / 2) = Real.pi * φ + Real.pi / 2 by ring,
            Real.cos_add_pi_div_two, abs_neg]
      have hpair_sum :
          (∑ t : Fin (q * 2 ^ (m + 1)),
            w ((t.val : ℝ) / ((q * 2 ^ (m + 1) : ℕ) : ℝ)) *
              ‖walshRieszSum a ((t.val : ℝ) / ((q * 2 ^ (m + 1) : ℕ) : ℝ))‖) ≤
          2 * lam * ∑ u : Fin M0,
            w ((u.val : ℝ) / (M0 : ℝ)) * ‖walshRieszSum a_tail ((u.val : ℝ) / (M0 : ℝ))‖ := by
        rw [Fintype.sum_equiv eqv _ (fun p =>
          let θ := ((p.1.val : ℝ) / (M0 : ℝ))
          let φ := if p.2 then θ / 2 + 1 / 2 else θ / 2
          w φ * ‖walshRieszSum a φ‖)]
        · rw [Fintype.sum_prod_type, Finset.mul_sum]
          refine Finset.sum_le_sum fun u _ => ?_
          rw [Fintype.sum_bool]
          simp only [↓reduceIte, Bool.false_eq_true]
          set θ : ℝ := (u.val : ℝ) / (M0 : ℝ)
          have hθ0 : 0 ≤ θ := by positivity
          have hθ1 : θ ≤ 1 := (div_le_one (Nat.cast_pos.mpr hM0_pos)).mpr
            (by exact_mod_cast le_of_lt u.isLt)
          rw [hfactor_norm (θ / 2 + 1 / 2), hfactor_norm (θ / 2), hperiod (θ / 2)]
          rw [show 2 * (θ / 2) = θ by ring]
          rcases htrig_shift (θ / 2) with ⟨hs, hc⟩
          have hst := hstep θ hθ0 hθ1 (a 0)
          cases ha0 : a 0
          · simp only [ha0, Bool.false_eq_true, ↓reduceIte] at hst ⊢
            rw [hc]
            have hfac :
                w (θ / 2 + 1 / 2) * (2 * |Real.sin (Real.pi * (θ / 2))| * ‖walshRieszSum a_tail θ‖) +
                w (θ / 2) * (2 * |Real.cos (Real.pi * (θ / 2))| * ‖walshRieszSum a_tail θ‖) =
                2 * (|Real.cos (Real.pi * (θ / 2))| * w (θ / 2) +
                     |Real.sin (Real.pi * (θ / 2))| * w (θ / 2 + 1 / 2)) *
                  ‖walshRieszSum a_tail θ‖ := by ring
            rw [hfac]
            have hnonneg : 0 ≤ 2 * ‖walshRieszSum a_tail θ‖ := by positivity
            nlinarith
          · simp only [ha0, ↓reduceIte] at hst ⊢
            rw [hs]
            have hfac :
                w (θ / 2 + 1 / 2) * (2 * |Real.cos (Real.pi * (θ / 2))| * ‖walshRieszSum a_tail θ‖) +
                w (θ / 2) * (2 * |Real.sin (Real.pi * (θ / 2))| * ‖walshRieszSum a_tail θ‖) =
                2 * (|Real.sin (Real.pi * (θ / 2))| * w (θ / 2) +
                     |Real.cos (Real.pi * (θ / 2))| * w (θ / 2 + 1 / 2)) *
                  ‖walshRieszSum a_tail θ‖ := by ring
            rw [hfac]
            have hnonneg : 0 ≤ 2 * ‖walshRieszSum a_tail θ‖ := by positivity
            nlinarith
        · intro t
          have hM1_cast : ((q * 2 ^ (m + 1) : ℕ) : ℝ) = 2 * (M0 : ℝ) := by
            rw [hM1, Nat.cast_add]; ring
          dsimp only [eqv]
          by_cases h : t.val < M0
          · simp only [Equiv.coe_fn_mk, h, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
            have heq : (t.val : ℝ) / ((q * 2 ^ (m + 1) : ℕ) : ℝ) =
                ((t.val : ℝ) / (M0 : ℝ)) / 2 := by
              rw [hM1_cast]; ring
            rw [heq]
          · simp only [Equiv.coe_fn_mk, h, ↓reduceDIte, ↓reduceIte]
            have hle : M0 ≤ t.val := le_of_not_gt h
            have heq : (t.val : ℝ) / ((q * 2 ^ (m + 1) : ℕ) : ℝ) =
                (((t.val - M0 : ℕ) : ℝ) / (M0 : ℝ)) / 2 + 1 / 2 := by
              rw [hM1_cast, Nat.cast_sub hle]
              have hM0_ne : (M0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM0_pos.ne'
              field_simp [hM0_ne]; ring
            rw [heq]
      have hM1_cast : ((q * 2 ^ (m + 1) : ℕ) : ℝ) = 2 * (M0 : ℝ) := by
        rw [hM1, Nat.cast_add]; ring
      calc ((q * 2 ^ (m + 1) : ℕ) : ℝ)⁻¹ *
            ∑ t : Fin (q * 2 ^ (m + 1)),
              w ((t.val : ℝ) / ((q * 2 ^ (m + 1) : ℕ) : ℝ)) *
                ‖walshRieszSum a ((t.val : ℝ) / ((q * 2 ^ (m + 1) : ℕ) : ℝ))‖
          ≤ ((q * 2 ^ (m + 1) : ℕ) : ℝ)⁻¹ *
            (2 * lam * ∑ u : Fin M0,
              w ((u.val : ℝ) / (M0 : ℝ)) * ‖walshRieszSum a_tail ((u.val : ℝ) / (M0 : ℝ))‖) :=
            mul_le_mul_of_nonneg_left hpair_sum (by positivity)
        _ = lam * (((M0 : ℝ)⁻¹) * ∑ u : Fin M0,
              w ((u.val : ℝ) / (M0 : ℝ)) * ‖walshRieszSum a_tail ((u.val : ℝ) / (M0 : ℝ))‖) := by
            rw [hM1_cast]; ring
        _ ≤ lam * (Cw * lam ^ m) :=
            mul_le_mul_of_nonneg_left (ih a_tail) hlam
        _ = Cw * lam ^ (m + 1) := by rw [pow_succ]; ring
  calc ((q * 2 ^ m : ℕ) : ℝ)⁻¹ *
        ∑ t : Fin (q * 2 ^ m), ‖walshRieszSum a ((t.val : ℝ) / ((q * 2 ^ m : ℕ) : ℝ))‖
      ≤ ((q * 2 ^ m : ℕ) : ℝ)⁻¹ *
        ∑ t : Fin (q * 2 ^ m),
          w ((t.val : ℝ) / ((q * 2 ^ m : ℕ) : ℝ)) *
            ‖walshRieszSum a ((t.val : ℝ) / ((q * 2 ^ m : ℕ) : ℝ))‖ := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => ?_) (by positivity)
        have h1 : 1 ≤ w ((t.val : ℝ) / ((q * 2 ^ m : ℕ) : ℝ)) :=
          hw_lo _ (by positivity) ((div_le_one (by positivity)).mpr (by exact_mod_cast le_of_lt t.isLt))
        calc ‖walshRieszSum a ((t.val : ℝ) / ((q * 2 ^ m : ℕ) : ℝ))‖
            = 1 * ‖walshRieszSum a ((t.val : ℝ) / ((q * 2 ^ m : ℕ) : ℝ))‖ := (one_mul _).symm
          _ ≤ _ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ ≤ Cw * lam ^ m := hweighted m a

/-- Exact half-angle trigonometric helpers on `θ ∈ [0, 1]`. -/
private lemma half_angle_identities {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    let u := Real.cos (Real.pi * (θ / 2))
    let v := Real.sin (Real.pi * (θ / 2))
    let s := Real.sin (Real.pi * θ)
    0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ s ∧ s ≤ 1 ∧ u ^ 2 + v ^ 2 = 1 ∧ 2 * u * v = s ∧
      (u + v) ^ 2 = 1 + s ∧ Real.sin (Real.pi * (θ / 2 + 1 / 2)) = u := by
  intro u v s
  have hpi0 : 0 ≤ Real.pi * (θ / 2) := by nlinarith [Real.pi_pos]
  have hpi2 : Real.pi * (θ / 2) ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hu : 0 ≤ u := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hpi2⟩
  have hv : 0 ≤ v := Real.sin_nonneg_of_nonneg_of_le_pi hpi0 (by linarith [Real.pi_pos])
  have hs0 : 0 ≤ s := Real.sin_nonneg_of_nonneg_of_le_pi
    (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  have hs1 : s ≤ 1 := Real.sin_le_one _
  have hsq : u ^ 2 + v ^ 2 = 1 := by
    dsimp [u, v]; rw [add_comm]; exact Real.sin_sq_add_cos_sq _
  have h2uv : 2 * u * v = s := by
    dsimp [u, v, s]
    rw [show Real.pi * θ = 2 * (Real.pi * (θ / 2)) by ring, Real.sin_two_mul]
    ring
  have huv_sq : (u + v) ^ 2 = 1 + s := by nlinarith [hsq, h2uv]
  have hsh : Real.sin (Real.pi * (θ / 2 + 1 / 2)) = u := by
    dsimp [u]
    rw [show Real.pi * (θ / 2 + 1 / 2) = Real.pi * (θ / 2) + Real.pi / 2 by ring,
      Real.sin_add_pi_div_two]
  exact ⟨hu, hv, hs0, hs1, hsq, h2uv, huv_sq, hsh⟩

/-- **[A1.2a] Exact 1-Term Rational Lyapunov Step (`w₁(θ) = 1 + (2/7) sin(πθ)`, `λ₁ = 53/40`):**
Proved via the exact negative-discriminant quadratic `(11236 s² - 16708 s + 6281) / 78400 > 0`
(`disc = -3,136,000 < 0`). -/
theorem lyapunov1_transfer_step (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (ε : Bool) :
    (if ε then
      |Real.sin (Real.pi * (θ / 2))| * lyapunovW1 (θ / 2) +
      |Real.cos (Real.pi * (θ / 2))| * lyapunovW1 (θ / 2 + 1 / 2)
    else
      |Real.cos (Real.pi * (θ / 2))| * lyapunovW1 (θ / 2) +
      |Real.sin (Real.pi * (θ / 2))| * lyapunovW1 (θ / 2 + 1 / 2)) ≤
      (53 / 40 : ℝ) * lyapunovW1 θ := by
  obtain ⟨hu, hv, hs0, hs1, hsq, h2uv, huv_sq, hsh⟩ := half_angle_identities hθ0 hθ1
  set u := Real.cos (Real.pi * (θ / 2))
  set v := Real.sin (Real.pi * (θ / 2))
  set s := Real.sin (Real.pi * θ)
  rw [abs_of_nonneg hu, abs_of_nonneg hv]
  unfold lyapunovW1
  rw [hsh]
  have hL1 : (u + v) + (2 / 7 : ℝ) ≤ (53 / 40 : ℝ) * (1 + (2 / 7 : ℝ) * s) := by
    have hrhs_nn : 0 ≤ (53 / 40 : ℝ) * (1 + (2 / 7 : ℝ) * s) - (2 / 7 : ℝ) := by linarith
    have hpoly : 0 ≤ ((53 / 40 : ℝ) * (1 + (2 / 7 : ℝ) * s) - (2 / 7 : ℝ)) ^ 2 - (1 + s) := by
      have hid : ((53 / 40 : ℝ) * (1 + (2 / 7 : ℝ) * s) - (2 / 7 : ℝ)) ^ 2 - (1 + s) =
          (11236 * (s - 16708 / 22472) ^ 2 + 784000 / 11236) / 78400 := by ring
      rw [hid]; positivity
    nlinarith [huv_sq, hu, hv, hrhs_nn, hpoly]
  cases ε
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hL0_eq : u * (1 + 2 / 7 * v) + v * (1 + 2 / 7 * u) = (u + v) + (2 / 7 : ℝ) * s := by
      nlinarith [h2uv]
    rw [hL0_eq]; nlinarith
  · simp only [↓reduceIte]
    have hL1_eq : v * (1 + 2 / 7 * v) + u * (1 + 2 / 7 * u) = (u + v) + (2 / 7 : ℝ) := by
      nlinarith [hsq]
    rw [hL1_eq]; exact hL1

private lemma lyapunov2_P0_nonneg {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 ≤ (264600 + 22610 * s - 9261 * s ^ 2) ^ 2 - (1 + s) * (200000 - 3500 * s) ^ 2 := by
  have h1ms : 0 ≤ 1 - s := by linarith
  have hid : (264600 + 22610 * s - 9261 * s ^ 2) ^ 2 - (1 + s) * (200000 - 3500 * s) ^ 2 =
      30013160000 * (1 - s) ^ 4 +
      93417852000 * s * (1 - s) ^ 3 +
      97172636900 * s ^ 2 * (1 - s) ^ 2 +
      33713325380 * s ^ 3 * (1 - s) +
      31146601 * s ^ 4 := by ring
  rw [hid]
  positivity

private lemma lyapunov2_P1_nonneg {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 ≤ (194600 + 92610 * s - 9261 * s ^ 2) ^ 2 - (1 + s) * (193000 + 3500 * s) ^ 2 := by
  have h16 : 0 ≤ 16 * ((194600 + 92610 * s - 9261 * s ^ 2) ^ 2 -
      (1 + s) * (193000 + 3500 * s) ^ 2) := by
    by_cases hhalf : s ≤ 1 / 2
    · have ha : 0 ≤ 1 - 2 * s := by linarith
      have hb : 0 ≤ 2 * s := by linarith
      have hid : 16 * ((194600 + 92610 * s - 9261 * s ^ 2) ^ 2 -
            (1 + s) * (193000 + 3500 * s) ^ 2) =
          9922560000 * (1 - 2 * s) ^ 4 +
          19240736000 * (2 * s) * (1 - 2 * s) ^ 3 +
          12622771600 * (2 * s) ^ 2 * (1 - 2 * s) ^ 2 +
          3758430360 * (2 * s) ^ 3 * (1 - 2 * s) +
          539600881 * (2 * s) ^ 4 := by ring
      rw [hid]; positivity
    · have ha : 0 ≤ 2 - 2 * s := by linarith
      have hb : 0 ≤ 2 * s - 1 := by linarith
      have hid : 16 * ((194600 + 92610 * s - 9261 * s ^ 2) ^ 2 -
            (1 + s) * (193000 + 3500 * s) ^ 2) =
          539600881 * (2 - 2 * s) ^ 4 +
          558376688 * (2 * s - 1) * (2 - 2 * s) ^ 3 +
          3022610584 * (2 * s - 1) ^ 2 * (2 - 2 * s) ^ 2 +
          3416414272 * (2 * s - 1) ^ 3 * (2 - 2 * s) +
          498345616 * (2 * s - 1) ^ 4 := by ring
      rw [hid]; positivity
  linarith

/-- **[A1.2a+] Exact 2-Term Rational Lyapunov Step (`w₂(θ) = 1 + (7/20) s - (7/200) s²`,
`λ₂ = 1323/1000`):** Proved via exact positive-integer Bernstein certificates on `[0, 1]` (`P₀`)
and `[0, 1/2] ∪ [1/2, 1]` (`P₁`)! -/
theorem lyapunov2_transfer_step (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (ε : Bool) :
    (if ε then
      |Real.sin (Real.pi * (θ / 2))| * lyapunovW2 (θ / 2) +
      |Real.cos (Real.pi * (θ / 2))| * lyapunovW2 (θ / 2 + 1 / 2)
    else
      |Real.cos (Real.pi * (θ / 2))| * lyapunovW2 (θ / 2) +
      |Real.sin (Real.pi * (θ / 2))| * lyapunovW2 (θ / 2 + 1 / 2)) ≤
      (1323 / 1000 : ℝ) * lyapunovW2 θ := by
  obtain ⟨hu, hv, hs0, hs1, hsq, h2uv, huv_sq, hsh⟩ := half_angle_identities hθ0 hθ1
  set u := Real.cos (Real.pi * (θ / 2))
  set v := Real.sin (Real.pi * (θ / 2))
  set s := Real.sin (Real.pi * θ)
  rw [abs_of_nonneg hu, abs_of_nonneg hv]
  unfold lyapunovW2
  rw [hsh]
  cases ε
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hL0_eq :
        u * (1 + 7 / 20 * v - 7 / 200 * v ^ 2) + v * (1 + 7 / 20 * u - 7 / 200 * u ^ 2) =
        (u + v) * (1 - 7 / 400 * s) + (7 / 20 : ℝ) * s := by
      have h : u * v ^ 2 + v * u ^ 2 = (u + v) * (u * v) := by ring
      nlinarith [h, h2uv]
    rw [hL0_eq]
    set X : ℝ := (u + v) * (200000 - 3500 * s)
    set Y : ℝ := 264600 + 22610 * s - 9261 * s ^ 2
    have hX_nn : 0 ≤ X := mul_nonneg (by linarith) (by linarith)
    have hY_nn : 0 ≤ Y := by dsimp [Y]; nlinarith
    have hX_sq : X ^ 2 = (1 + s) * (200000 - 3500 * s) ^ 2 := by
      dsimp [X]; rw [mul_pow, huv_sq]
    have hsq_le : X ^ 2 ≤ Y ^ 2 := by
      rw [hX_sq]; exact sub_nonneg.mp (lyapunov2_P0_nonneg hs0 hs1)
    have hXY : X ≤ Y := by nlinarith only [hX_nn, hY_nn, hsq_le]
    have hscale : (u + v) * (1 - 7 / 400 * s) = X / 200000 := by dsimp [X]; ring
    have hscaleY : (1323 / 1000 : ℝ) * (1 + 7 / 20 * s - 7 / 200 * s ^ 2) - 7 / 20 * s =
        Y / 200000 := by dsimp [Y]; ring
    linarith
  · simp only [↓reduceIte]
    have hL1_eq :
        v * (1 + 7 / 20 * v - 7 / 200 * v ^ 2) + u * (1 + 7 / 20 * u - 7 / 200 * u ^ 2) =
        (u + v) * (193 / 200 + 7 / 400 * s) + (7 / 20 : ℝ) := by
      have h3 : u ^ 3 + v ^ 3 = (u + v) * (u ^ 2 - u * v + v ^ 2) := by ring
      nlinarith [h3, hsq, h2uv]
    rw [hL1_eq]
    set X : ℝ := (u + v) * (193000 + 3500 * s)
    set Y : ℝ := 194600 + 92610 * s - 9261 * s ^ 2
    have hX_nn : 0 ≤ X := mul_nonneg (by linarith) (by linarith)
    have hY_nn : 0 ≤ Y := by dsimp [Y]; nlinarith
    have hX_sq : X ^ 2 = (1 + s) * (193000 + 3500 * s) ^ 2 := by
      dsimp [X]; rw [mul_pow, huv_sq]
    have hsq_le : X ^ 2 ≤ Y ^ 2 := by
      rw [hX_sq]; exact sub_nonneg.mp (lyapunov2_P1_nonneg hs0 hs1)
    have hXY : X ≤ Y := by nlinarith only [hX_nn, hY_nn, hsq_le]
    have hscale : (u + v) * (193 / 200 + 7 / 400 * s) = X / 200000 := by dsimp [X]; ring
    have hscaleY : (1323 / 1000 : ℝ) * (1 + 7 / 20 * s - 7 / 200 * s ^ 2) - 7 / 20 =
        Y / 200000 := by dsimp [Y]; ring
    linarith

/-- 1-term dyadic-grid Walsh–Riesz `L¹` bound (`Cw₁ = 9/7`, `λ₁ = 53/40`) for ALL `q ≥ 1`. -/
theorem walshRiesz_dyadic_L1_le_1term {m q : ℕ} (hq : 1 ≤ q) (a : Fin m → Bool) :
    ((q * 2 ^ m : ℕ) : ℝ)⁻¹ *
      ∑ t : Fin (q * 2 ^ m), ‖walshRieszSum a ((t.val : ℝ) / ((q * 2 ^ m : ℕ) : ℝ))‖ ≤
        (9 / 7 : ℝ) * (53 / 40 : ℝ) ^ m := by
  refine riesz_dyadic_L1_le_of_lyapunov (w := lyapunovW1) (Cw := 9 / 7) (lam := 53 / 40)
    (by norm_num) ?_ ?_ lyapunov1_transfer_step hq a
  · intro θ h0 h1
    unfold lyapunovW1
    have hs : 0 ≤ Real.sin (Real.pi * θ) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    linarith
  · intro θ _ _
    unfold lyapunovW1
    have hs : Real.sin (Real.pi * θ) ≤ 1 := Real.sin_le_one _
    linarith

/-- 2-term dyadic-grid Walsh–Riesz `L¹` bound (`Cw₂ = 263/200`, `λ₂ = 1323/1000`) for ALL `q ≥ 1`. -/
theorem walshRiesz_dyadic_L1_le_2term {m q : ℕ} (hq : 1 ≤ q) (a : Fin m → Bool) :
    ((q * 2 ^ m : ℕ) : ℝ)⁻¹ *
      ∑ t : Fin (q * 2 ^ m), ‖walshRieszSum a ((t.val : ℝ) / ((q * 2 ^ m : ℕ) : ℝ))‖ ≤
        (263 / 200 : ℝ) * (1323 / 1000 : ℝ) ^ m := by
  refine riesz_dyadic_L1_le_of_lyapunov (w := lyapunovW2) (Cw := 263 / 200) (lam := 1323 / 1000)
    (by norm_num) ?_ ?_ lyapunov2_transfer_step hq a
  · intro θ h0 h1
    unfold lyapunovW2
    have hs0 : 0 ≤ Real.sin (Real.pi * θ) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    have hs1 : Real.sin (Real.pi * θ) ≤ 1 := Real.sin_le_one _
    nlinarith
  · intro θ h0 h1
    unfold lyapunovW2
    have hs0 : 0 ≤ Real.sin (Real.pi * θ) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    have hs1 : Real.sin (Real.pi * θ) ≤ 1 := Real.sin_le_one _
    nlinarith

/-- **Sub-Prime 1-Term Prime-Modulus Walsh–Riesz `L¹` Bound (`2^{k + s - 1} ≤ p`, `s ≥ 1`):**
Taking `A = 2^{k + s - 1}` and `M = 2^{k + s} = 2^s * 2^k` eliminates all mod-`p` aliasing, giving
kernel constant `(2^s + 1) / (2^s - 1)`! -/
theorem prime_walshRiesz_L1_subprime_1term
    {k s p : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s) (hAp : 2 ^ (k + s - 1) ≤ p) (a : Fin k → Bool) :
    ((p : ℝ)⁻¹) * ∑ ξ : Fin p, ‖walshRieszSum a ((ξ.val : ℝ) / (p : ℝ))‖ ≤
      (((2 ^ s : ℕ) : ℝ) + 1) / (((2 ^ s : ℕ) : ℝ) - 1) * ((9 / 7 : ℝ) * (53 / 40 : ℝ) ^ k) := by
  have hp_pos : 0 < p := lt_of_lt_of_le (by positivity) hAp
  let A : ℕ := 2 ^ (k + s - 1)
  let B : ℕ := 2 ^ (k - 1)
  let M : ℕ := 2 ^ s * 2 ^ k
  have hBA : B < A := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
  have hAlias : A + B ≤ M := by
    have hA_eq : A = 2 ^ s * B := by
      dsimp [A, B]; rw [← pow_add]; congr 1; omega
    have hM_eq : M = 2 ^ s * (2 * B) := by
      dsimp [M, B]
      have : 2 * 2 ^ (k - 1) = 2 ^ k := by
        have hk' : k = (k - 1) + 1 := by omega
        conv_rhs => rw [hk', pow_succ, mul_comm]
      rw [this]
    have h1 : B ≤ 2 ^ s * B := Nat.le_mul_of_pos_left B (by positivity)
    calc A + B = 2 ^ s * B + B := by rw [hA_eq]
      _ ≤ 2 ^ s * B + 2 ^ s * B := Nat.add_le_add_left h1 _
      _ = 2 ^ s * (2 * B) := by ring
      _ = M := hM_eq.symm
  have hM_pos : 0 < M := by positivity
  have hq : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by decide)
  have hbase := prime_walshRiesz_L1_le_of_dyadic hk hp_pos hBA hAp hAlias hM_pos a
  have hdy := walshRiesz_dyadic_L1_le_1term (m := k) (q := 2 ^ s) hq a
  have hK : (((A : ℝ) + (B : ℝ)) / ((A - B : ℕ) : ℝ)) =
      (((2 ^ s : ℕ) : ℝ) + 1) / (((2 ^ s : ℕ) : ℝ) - 1) := by
    have hA_eq : A = 2 ^ s * B := by dsimp [A, B]; rw [← pow_add]; congr 1; omega
    have hB_pos : (0 : ℝ) < (B : ℝ) := by positivity
    have hsub : ((A - B : ℕ) : ℝ) = ((2 ^ s : ℕ) : ℝ) * (B : ℝ) - (B : ℝ) := by
      rw [Nat.cast_sub (le_of_lt hBA), hA_eq, Nat.cast_mul]
    rw [hsub, hA_eq, Nat.cast_mul]
    have hne : ((2 ^ s : ℕ) : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ ((2 ^ s : ℕ) : ℝ) := by
        exact_mod_cast (show 2 ≤ 2 ^ s by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) hs)
      linarith
    field_simp [hne, hB_pos.ne']
  rw [hK] at hbase
  have hK_nn : 0 ≤ (((2 ^ s : ℕ) : ℝ) + 1) / (((2 ^ s : ℕ) : ℝ) - 1) := by
    have : (2 : ℝ) ≤ ((2 ^ s : ℕ) : ℝ) := by
      exact_mod_cast (show 2 ≤ 2 ^ s from
        le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hs))
    exact div_nonneg (by positivity) (by linarith)
  exact hbase.trans (mul_le_mul_of_nonneg_left hdy hK_nn)

/-- **Sub-Prime 2-Term Prime-Modulus Walsh–Riesz `L¹` Bound (`2^{k + s - 1} ≤ p`, `s ≥ 1`):**
Sharper 2-term Lyapunov (`Cw₂ = 263/200`, `λ₂ = 1323/1000`) with zero mod-`p` aliasing! -/
theorem prime_walshRiesz_L1_subprime_2term
    {k s p : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s) (hAp : 2 ^ (k + s - 1) ≤ p) (a : Fin k → Bool) :
    ((p : ℝ)⁻¹) * ∑ ξ : Fin p, ‖walshRieszSum a ((ξ.val : ℝ) / (p : ℝ))‖ ≤
      (((2 ^ s : ℕ) : ℝ) + 1) / (((2 ^ s : ℕ) : ℝ) - 1) * ((263 / 200 : ℝ) * (1323 / 1000 : ℝ) ^ k) := by
  have hp_pos : 0 < p := lt_of_lt_of_le (by positivity) hAp
  let A : ℕ := 2 ^ (k + s - 1)
  let B : ℕ := 2 ^ (k - 1)
  let M : ℕ := 2 ^ s * 2 ^ k
  have hBA : B < A := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
  have hAlias : A + B ≤ M := by
    have hA_eq : A = 2 ^ s * B := by dsimp [A, B]; rw [← pow_add]; congr 1; omega
    have hM_eq : M = 2 ^ s * (2 * B) := by
      dsimp [M, B]
      have : 2 * 2 ^ (k - 1) = 2 ^ k := by
        have hk' : k = (k - 1) + 1 := by omega
        conv_rhs => rw [hk', pow_succ, mul_comm]
      rw [this]
    have h1 : B ≤ 2 ^ s * B := Nat.le_mul_of_pos_left B (by positivity)
    calc A + B = 2 ^ s * B + B := by rw [hA_eq]
      _ ≤ 2 ^ s * B + 2 ^ s * B := Nat.add_le_add_left h1 _
      _ = 2 ^ s * (2 * B) := by ring
      _ = M := hM_eq.symm
  have hM_pos : 0 < M := by positivity
  have hq : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by decide)
  have hbase := prime_walshRiesz_L1_le_of_dyadic hk hp_pos hBA hAp hAlias hM_pos a
  have hdy := walshRiesz_dyadic_L1_le_2term (m := k) (q := 2 ^ s) hq a
  have hK : (((A : ℝ) + (B : ℝ)) / ((A - B : ℕ) : ℝ)) =
      (((2 ^ s : ℕ) : ℝ) + 1) / (((2 ^ s : ℕ) : ℝ) - 1) := by
    have hA_eq : A = 2 ^ s * B := by dsimp [A, B]; rw [← pow_add]; congr 1; omega
    have hB_pos : (0 : ℝ) < (B : ℝ) := by positivity
    have hsub : ((A - B : ℕ) : ℝ) = ((2 ^ s : ℕ) : ℝ) * (B : ℝ) - (B : ℝ) := by
      rw [Nat.cast_sub (le_of_lt hBA), hA_eq, Nat.cast_mul]
    rw [hsub, hA_eq, Nat.cast_mul]
    have hne : ((2 ^ s : ℕ) : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ ((2 ^ s : ℕ) : ℝ) := by
        exact_mod_cast (show 2 ≤ 2 ^ s from
          le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hs))
      linarith
    field_simp [hne, hB_pos.ne']
  rw [hK] at hbase
  have hK_nn : 0 ≤ (((2 ^ s : ℕ) : ℝ) + 1) / (((2 ^ s : ℕ) : ℝ) - 1) := by
    have : (2 : ℝ) ≤ ((2 ^ s : ℕ) : ℝ) := by
      exact_mod_cast (show 2 ≤ 2 ^ s from
        le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hs))
    exact div_nonneg (by positivity) (by linarith)
  exact hbase.trans (mul_le_mul_of_nonneg_left hdy hK_nn)


end BlockSquaring.Proofs
