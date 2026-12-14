module

public import RhoFloor.WeilCharSumEngine
public import RhoFloor.Secp256k1
public import RhoFloor.BitcoinPQShrincsVsP521Floor
public import RhoFloor.Frontier.Track25

/-!
# Track 34 Frontier Formalization: Block-Squaring Degree-2, Degree-3, & Constant-Degree-`d`
Boolean Polynomial Non-Correlation on Literal Bitcoin `secp256k1` & `NIST P-521`,
Helper ANDs (`h ≥ 7 / 15` Even With Unlimited Free Terminal ANDs), & `NIST P-521`
Shift-Resultant Nonvanishing (via Irreducibility of Its Two Cubic Factors)

Zero-hypothesis, 100% unconditional Lean 4 formalization of Blueprint A Tier A-III (`A3.1`–`A3.3`)
together with a self-contained finite-sum Riesz–Lyapunov & trapezoidal kernel engine (`A1.1`–`A1.2`).
Pure finite-sum proof (zero explicit `MeasureTheory` usage; imports only 6 lightweight `RhoFloor`
modules — `WeilCharSumEngine`, `Secp256k1`, `BitcoinPQShrincsVsP521Floor`, `Track25`, transitively
adding `Primality` — with ZERO heavy Era-2 shards).

## Architecture
1. **Section 1 — Finite-Sum Trapezoidal Reproducing Kernel & 1- and 2-Term Rational Lyapunov Engine:**
   - Discrete Fejér kernel `fejerKernel` via the exact Dirichlet-squared nonnegativity identity
     (zero division by `sin`) and shifted trapezoidal reproducing kernel `trapKernel A B c`.
   - Exact zero-aliasing finite-grid reproduction (`trapKernel_reproduces_trigPoly`) and exact
     prime-modulus `L¹` bound (`trapKernel_prime_L1_subprime_le`, giving exact `(A + B) / (A - B)`
     whenever `A ≤ p` with zero mod-`p` aliasing!).
   - Both the 1-term rational Lyapunov certificate (`w₁(θ) = 1 + (2/7) sin(πθ)`, `λ₁ = 53/40`) and
     the 2-term rational Lyapunov certificate (`w₂(θ) = 1 + (7/20) sin(πθ) - (7/200) sin²(πθ)`,
     `λ₂ = 1323/1000`), proved via exact negative-discriminant / integer Bernstein identities,
     yielding finite-sum prime-modulus Walsh–Riesz `L¹` bounds (`prime_walshRiesz_L1_subprime_1term`,
     `prime_walshRiesz_L1_subprime_2term`).
2. **Section 2 — Universal Shifted-Cubic Non-Squareness & `NIST P-521` / `secp256k1` Global
   Shift-Smoothness:**
   - Universal shift & discriminant Bézout identities (`weierstrass_shift_bezout_universal`,
     `weierstrass_disc_bezout_universal`) and universal 2-shift non-squareness for every prime
     `p ≥ 5` and all `(a, b)`.
   - Fast 521-squaring Frobenius cubic irreducibility engine (`cubicMul521`, `sqPow2521`) certifying
     BOTH `p521_shift_resultant_no_roots` (`(c³ - 9c)² ≠ 27(4 - b²)` via irreducibility of its two
     cubic factors `c³ - 9c ± s₀`) AND `p521_cubic_ne_zero`, yielding `p521_2shift_globally_smooth`.
   - Self-contained `secp256k1` cubic non-residuosity (`-1323`, `-7`) yielding
     `secp256k1_2shift_globally_smooth` and `secp256k1_cubic_ne_zero`.
   - Arbitrary-cardinality squarefree shifted-product non-squareness (`shifted_cubic_finset_prod_not_isSquare`)
     via `AdjoinRoot` + `Polynomial.derivative`.
3. **Section 3 — Block-Squaring Degree-2, Degree-3, & Arbitrary Constant-Degree-`d` Boolean
   Polynomial Non-Correlation:**
   - Exact Boolean degree predicate `HasBoolDegLe d` via iterated discrete derivatives, affine
     characterization (`hasBoolDegLe_one_iff`), and block-difference degree drop
     (`hasBoolDegLe_block_diff`).
   - Universal degree-2 block-squaring correlation theorem (`deg2_block_squaring_corr_le`) for
     every prime `p ≥ 5` and all short Weierstrass cubics.
   - General `d`-step iterated block-squaring theorem (`deg_d_block_squaring_corr_le`) and explicit
     degree-3 two-level specialization (`deg3_block_squaring_corr_le`) on every globally
     shift-smooth cubic (zero shift collisions by dyadic-block disjointness in `[0, p)`).
4. **Section 4 — Literal Bitcoin `secp256k1` & `NIST P-521` Flagship Circuit Floors (`MAJ ∘ Poly₂`,
   `MAJ ∘ Poly₃`, Helper ANDs `h ≥ 7 / 15` With Unlimited Free Terminal ANDs) & Master Capstone:**
   - Correlation-to-size lower bounds for `MAJ ∘ Poly_d` and weighted integer thresholds
     `THR_W ∘ Poly_d`.
   - Concrete `mcCircuitHelperCount` on `Track25.MCCircuit m 1` (counting non-terminal AND gates fed
     into ≥ 1 later AND gate, allowing arbitrarily many free terminal AND gates) and structural
     collapse theorem (`mcCircuit_helper_collapse_deg2` + `helperGateCount_nat_ge_of_deg2_corr`).
   - Zero-hypothesis numerical floors on literal `secp256k1` (`m = 255` half-cube & `m = 256`
     strict full-width) and literal `NIST P-521` (`m = 520` half-cube & `m = 521` strict full-width)
     for both 1-term and 2-term Lyapunov engines, with strongest floors in `track34_master_capstone`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 1024

namespace RhoFloor.Frontier.Track34

open scoped BigOperators Polynomial
open Finset Polynomial
open RhoFloor.WeilCharSumEngine
open RhoFloor.Secp256k1
open RhoFloor.BitcoinPQShrincsVsP521Floor
open RhoFloor.Primality
open RhoFloor.Frontier.Track25

/-! ## Section 1: Self-Contained Finite-Sum Trapezoidal Kernel & 1- and 2-Term Lyapunov Engine -/

section Section1KernelAndLyapunov

/-- Complex unit-circle additive character `e(θ) = exp(2πi θ)`. -/
noncomputable def eCircle (θ : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))

/-- Little-endian natural decoding of an `m`-bit Boolean vector `x : Fin m → Bool`. -/
def bitDecode {m : ℕ} (x : Fin m → Bool) : ℕ :=
  ∑ j : Fin m, if x j then 2 ^ j.val else 0

/-- Binary inner product `⟨a, x⟩ mod 2` for `a, x : Fin m → Bool`. -/
def bitInner {m : ℕ} (a x : Fin m → Bool) : ZMod 2 :=
  ∑ j : Fin m, boolToZ2 (a j) * boolToZ2 (x j)

/-- Real `±1` sign `(-1)^z` for `z : ZMod 2`. -/
def z2SignR (z : ZMod 2) : ℝ :=
  if z = 0 then 1 else -1

/-- Binary Walsh–Riesz exponential sum on `[0, 2^m)`:
`F_a(θ) = ∑_{x ∈ {0,1}^m} (-1)^{⟨a, x⟩} e(x θ)`. -/
noncomputable def walshRieszSum {m : ℕ} (a : Fin m → Bool) (θ : ℝ) : ℂ :=
  ∑ x : Fin m → Bool, (z2SignR (bitInner a x) : ℂ) * eCircle ((bitDecode x : ℝ) * θ)

/-- Discrete Fejér kernel `K_R(φ) = ∑_{|k| < R} (1 - |k| / R) e(k φ)`. -/
noncomputable def fejerKernel (R : ℕ) (φ : ℝ) : ℂ :=
  ∑ k ∈ Finset.Ioo (-(R : ℤ)) (R : ℤ),
    ((1 - (Int.natAbs k : ℝ) / (R : ℝ)) : ℂ) * eCircle ((k : ℝ) * φ)

/-- Shifted trapezoidal (generalized de la Vallée Poussin) reproducing kernel:
`T_{A, B, c}(φ) = e(c φ) · (A K_A(φ) - B K_B(φ)) / (A - B)`. -/
noncomputable def trapKernel (A B c : ℕ) (φ : ℝ) : ℂ :=
  eCircle ((c : ℝ) * φ) *
    (((A : ℂ) * fejerKernel A φ - (B : ℂ) * fejerKernel B φ) / ((A - B : ℕ) : ℂ))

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

end Section1KernelAndLyapunov

/-! ## Section 2: Universal Shifted-Cubic Non-Squareness & `NIST P-521` / `secp256k1` Global Shift-Smoothness -/

section Section2AlgebraAndIrreducibility

/-- **Universal Short-Weierstrass Shift Bézout Identity (All Commutative Rings):**
For every commutative ring `R` and `x, c, a, b : R`:
`c * ((c³ + 3 a c)² + 4 a³ + 27 b²)` lies in the ideal `(x³ + a x + b, (x + c)³ + a (x + c) + b)`. -/
theorem weierstrass_shift_bezout_universal {R : Type*} [CommRing R] (x c a b : R) :
    c * ((c ^ 3 + 3 * a * c) ^ 2 + 4 * a ^ 3 + 27 * b ^ 2) =
      (4 * (c ^ 2 + a) ^ 2 +
        (x - c) * (3 * (2 * (c ^ 2 + a) * x + c ^ 3 + a * c - 3 * b))) *
        (((x + c) ^ 3 + a * (x + c) + b) - (x ^ 3 + a * x + b)) -
      3 * c * (3 * (2 * (c ^ 2 + a) * x + c ^ 3 + a * c - 3 * b)) * (x ^ 3 + a * x + b) := by
  ring

/-- **Universal Short-Weierstrass Discriminant Bézout Identity (All Commutative Rings):**
`4 a³ + 27 b²` lies in the ideal `(x³ + a x + b, 3 x² + a)`. -/
theorem weierstrass_disc_bezout_universal {R : Type*} [CommRing R] (x a b : R) :
    4 * a ^ 3 + 27 * b ^ 2 =
      (4 * a ^ 2 + x * (6 * a * x - 9 * b)) * (3 * x ^ 2 + a) -
      3 * (6 * a * x - 9 * b) * (x ^ 3 + a * x + b) := by
  ring

/-- Helper: shifted short-Weierstrass cubic `(X + s)³ + a (X + s) + b` as a polynomial over `ZMod p`. -/
noncomputable def shiftedWeierstrassPoly {p : ℕ} (a b s : ZMod p) : (ZMod p)[X] :=
  (Polynomial.X + Polynomial.C s) ^ 3 + Polynomial.C a * (Polynomial.X + Polynomial.C s) + Polynomial.C b

lemma shiftedWeierstrassPoly_expand {p : ℕ} (a b s : ZMod p) :
    shiftedWeierstrassPoly a b s =
      Polynomial.X ^ 3 + Polynomial.C (3 * s) * Polynomial.X ^ 2 +
        Polynomial.C (3 * s ^ 2 + a) * Polynomial.X + Polynomial.C (s ^ 3 + a * s + b) := by
  unfold shiftedWeierstrassPoly
  simp only [map_add, map_mul, map_pow, map_ofNat]
  ring

lemma shiftedWeierstrassPoly_monic_deg {p : ℕ} [Fact p.Prime] (a b s : ZMod p) :
    (shiftedWeierstrassPoly a b s).Monic ∧ (shiftedWeierstrassPoly a b s).natDegree = 3 := by
  have hlow : (Polynomial.C (3 * s) * Polynomial.X ^ 2 +
      Polynomial.C (3 * s ^ 2 + a) * Polynomial.X +
      Polynomial.C (s ^ 3 + a * s + b) : (ZMod p)[X]).natDegree <
      (Polynomial.X ^ 3 : (ZMod p)[X]).natDegree := by
    rw [Polynomial.natDegree_X_pow]
    have h1 : (Polynomial.C (3 * s) * Polynomial.X ^ 2 : (ZMod p)[X]).natDegree ≤ 2 :=
      Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow])
    have h2 : (Polynomial.C (3 * s ^ 2 + a) * Polynomial.X : (ZMod p)[X]).natDegree ≤ 1 :=
      Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X])
    have h3 : (Polynomial.C (s ^ 3 + a * s + b) : (ZMod p)[X]).natDegree ≤ 0 := by
      rw [Polynomial.natDegree_C]
    have h12 : (Polynomial.C (3 * s) * Polynomial.X ^ 2 +
        Polynomial.C (3 * s ^ 2 + a) * Polynomial.X : (ZMod p)[X]).natDegree ≤ 2 :=
      (Polynomial.natDegree_add_le _ _).trans (max_le h1 (by omega))
    exact lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (by omega)
  have heq : shiftedWeierstrassPoly a b s =
      Polynomial.X ^ 3 + (Polynomial.C (3 * s) * Polynomial.X ^ 2 +
        Polynomial.C (3 * s ^ 2 + a) * Polynomial.X + Polynomial.C (s ^ 3 + a * s + b)) := by
    rw [shiftedWeierstrassPoly_expand]; ring
  constructor
  · rw [heq, Polynomial.Monic,
      Polynomial.leadingCoeff_add_of_degree_lt' (Polynomial.degree_lt_degree hlow),
      (Polynomial.monic_X_pow 3).leadingCoeff]
  · rw [heq, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlow, Polynomial.natDegree_X_pow]

/-- **[A3.1a] Universal Shifted-Cubic Pair Non-Squareness (`p ≥ 5`, ALL `a, b`, ALL `c ≠ 0`):**
For EVERY prime `p ≥ 5`, ALL `a, b : ZMod p`, and EVERY `c ≠ 0 : ZMod p`, the product
`(X³ + a X + b) * ((X + c)³ + a (X + c) + b)` is monic of degree `6` and NEVER a square! -/
theorem weierstrass_cubic_shift_not_isSquare {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (a b : ZMod p) {c : ZMod p} (hc : c ≠ 0) :
    let f₁ := shiftedWeierstrassPoly a b 0
    let f₂ := shiftedWeierstrassPoly a b c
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
  obtain ⟨hf₁_mon, hf₁_deg⟩ := shiftedWeierstrassPoly_monic_deg a b 0
  obtain ⟨hf₂_mon, hf₂_deg⟩ := shiftedWeierstrassPoly_monic_deg a b c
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
  have hlc_sq : g.leadingCoeff * g.leadingCoeff = 1 := by
    have hlc := congrArg Polynomial.leadingCoeff hg
    rw [hprod_mon.leadingCoeff, Polynomial.leadingCoeff_mul] at hlc
    exact hlc.symm
  have hg_lc : g.leadingCoeff = 1 ∨ g.leadingCoeff = -1 := by
    have hfac : (g.leadingCoeff - 1) * (g.leadingCoeff + 1) = 0 := by linear_combination hlc_sq
    rcases mul_eq_zero.mp hfac with h1 | h2
    · left; linear_combination h1
    · right; linear_combination h2
  -- Replace `g` by a monic square root `h` (`h * h = f₁ * f₂`, `h.natDegree = 3`, `h.Monic`).
  obtain ⟨h, hh_mon, hh_deg, hh_sq⟩ :
      ∃ h : (ZMod p)[X], h.Monic ∧ h.natDegree = 3 ∧ f₁ * f₂ = h * h := by
    rcases hg_lc with h1 | hm1
    · exact ⟨g, h1, hg_deg, hg⟩
    · refine ⟨-g, ?_, ?_, ?_⟩
      · rw [Polynomial.Monic, Polynomial.leadingCoeff_neg, hm1, neg_neg]
      · rw [Polynomial.natDegree_neg, hg_deg]
      · rw [neg_mul_neg, hg]
  set g₀ := h.coeff 0
  set g₁ := h.coeff 1
  set g₂ := h.coeff 2
  have hh_eq : h = Polynomial.X ^ 3 + Polynomial.C g₂ * Polynomial.X ^ 2 +
      Polynomial.C g₁ * Polynomial.X + Polynomial.C g₀ := by
    ext n
    rcases lt_or_ge n 4 with hlt | hge
    · interval_cases n
      · simp [g₀, Polynomial.coeff_X_pow]
      · simp [g₁, Polynomial.coeff_X_pow]
      · simp [g₂, Polynomial.coeff_X_pow]
      · have hc3 : h.coeff 3 = 1 := by
          rw [← hh_deg]; exact hh_mon.leadingCoeff
        simp [hc3, Polynomial.coeff_X_pow]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : h.natDegree < n)]
      have hdeg_rhs : (Polynomial.X ^ 3 + Polynomial.C g₂ * Polynomial.X ^ 2 +
          Polynomial.C g₁ * Polynomial.X + Polynomial.C g₀ : (ZMod p)[X]).natDegree ≤ 3 := by
        have h3 : (Polynomial.X ^ 3 : (ZMod p)[X]).natDegree ≤ 3 := by rw [Polynomial.natDegree_X_pow]
        have h2 : (Polynomial.C g₂ * Polynomial.X ^ 2 : (ZMod p)[X]).natDegree ≤ 2 :=
          Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow])
        have h1 : (Polynomial.C g₁ * Polynomial.X : (ZMod p)[X]).natDegree ≤ 1 :=
          Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X])
        have h0 : (Polynomial.C g₀ : (ZMod p)[X]).natDegree ≤ 0 := by rw [Polynomial.natDegree_C]
        exact (Polynomial.natDegree_add_le _ _).trans (max_le
          ((Polynomial.natDegree_add_le _ _).trans (max_le
            ((Polynomial.natDegree_add_le _ _).trans (max_le h3 (by omega))) (by omega))) (by omega))
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  have hpoly_eq :
      (Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X + Polynomial.C b) *
      (Polynomial.X ^ 3 + Polynomial.C (3 * c) * Polynomial.X ^ 2 +
        Polynomial.C (3 * c ^ 2 + a) * Polynomial.X + Polynomial.C (c ^ 3 + a * c + b)) =
      (Polynomial.X ^ 3 + Polynomial.C g₂ * Polynomial.X ^ 2 +
        Polynomial.C g₁ * Polynomial.X + Polynomial.C g₀) ^ 2 := by
    have hf1 : f₁ = Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X + Polynomial.C b := by
      dsimp only [f₁]; rw [shiftedWeierstrassPoly_expand]; simp
    have hf2 : f₂ = Polynomial.X ^ 3 + Polynomial.C (3 * c) * Polynomial.X ^ 2 +
        Polynomial.C (3 * c ^ 2 + a) * Polynomial.X + Polynomial.C (c ^ 3 + a * c + b) :=
      shiftedWeierstrassPoly_expand a b c
    rw [← hf1, ← hf2, ← hh_eq, sq, hh_sq]
  have hcoeff : ∀ k : ℕ,
      ((Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X + Polynomial.C b) *
        (Polynomial.X ^ 3 + Polynomial.C (3 * c) * Polynomial.X ^ 2 +
          Polynomial.C (3 * c ^ 2 + a) * Polynomial.X + Polynomial.C (c ^ 3 + a * c + b))).coeff k =
      ((Polynomial.X ^ 3 + Polynomial.C g₂ * Polynomial.X ^ 2 +
        Polynomial.C g₁ * Polynomial.X + Polynomial.C g₀) ^ 2).coeff k :=
    fun k => congrArg (fun P => P.coeff k) hpoly_eq
  -- Expand both sides in standard basis and read off coefficients 0..5!
  have hexp_lhs :
      (Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X + Polynomial.C b) *
      (Polynomial.X ^ 3 + Polynomial.C (3 * c) * Polynomial.X ^ 2 +
        Polynomial.C (3 * c ^ 2 + a) * Polynomial.X + Polynomial.C (c ^ 3 + a * c + b)) =
      Polynomial.X ^ 6 +
      Polynomial.C (3 * c) * Polynomial.X ^ 5 +
      Polynomial.C (3 * c ^ 2 + 2 * a) * Polynomial.X ^ 4 +
      Polynomial.C (c ^ 3 + 4 * a * c + 2 * b) * Polynomial.X ^ 3 +
      Polynomial.C (3 * a * c ^ 2 + a ^ 2 + 3 * b * c) * Polynomial.X ^ 2 +
      Polynomial.C (a * c ^ 3 + a ^ 2 * c + 3 * b * c ^ 2 + 2 * a * b) * Polynomial.X +
      Polynomial.C (b * c ^ 3 + a * b * c + b ^ 2) := by
    simp only [map_add, map_mul, map_pow, map_ofNat]; ring
  have hexp_rhs :
      (Polynomial.X ^ 3 + Polynomial.C g₂ * Polynomial.X ^ 2 +
        Polynomial.C g₁ * Polynomial.X + Polynomial.C g₀) ^ 2 =
      Polynomial.X ^ 6 +
      Polynomial.C (2 * g₂) * Polynomial.X ^ 5 +
      Polynomial.C (2 * g₁ + g₂ ^ 2) * Polynomial.X ^ 4 +
      Polynomial.C (2 * g₀ + 2 * g₁ * g₂) * Polynomial.X ^ 3 +
      Polynomial.C (g₁ ^ 2 + 2 * g₂ * g₀) * Polynomial.X ^ 2 +
      Polynomial.C (2 * g₁ * g₀) * Polynomial.X +
      Polynomial.C (g₀ ^ 2) := by
    simp only [map_add, map_mul, map_pow, map_ofNat]; ring
  have hdeg_coeff : ∀ (c5 c4 c3 c2 c1 c0 : ZMod p) (k : ℕ),
      (Polynomial.X ^ 6 + Polynomial.C c5 * Polynomial.X ^ 5 + Polynomial.C c4 * Polynomial.X ^ 4 +
       Polynomial.C c3 * Polynomial.X ^ 3 + Polynomial.C c2 * Polynomial.X ^ 2 +
       Polynomial.C c1 * Polynomial.X + Polynomial.C c0).coeff k =
      (if k = 6 then 1 else 0) + (if k = 5 then c5 else 0) + (if k = 4 then c4 else 0) +
      (if k = 3 then c3 else 0) + (if k = 2 then c2 else 0) + (if k = 1 then c1 else 0) +
      (if k = 0 then c0 else 0) := fun c5 c4 c3 c2 c1 c0 k => by
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
  have hc5 : 3 * c = 2 * g₂ := by
    have h := hcoeff 5; rw [hexp_lhs, hexp_rhs, hdeg_coeff, hdeg_coeff] at h
    simpa using h
  have hc4 : 3 * c ^ 2 + 2 * a = 2 * g₁ + g₂ ^ 2 := by
    have h := hcoeff 4; rw [hexp_lhs, hexp_rhs, hdeg_coeff, hdeg_coeff] at h
    simpa using h
  have hc3 : c ^ 3 + 4 * a * c + 2 * b = 2 * g₀ + 2 * g₁ * g₂ := by
    have h := hcoeff 3; rw [hexp_lhs, hexp_rhs, hdeg_coeff, hdeg_coeff] at h
    simpa using h
  have hc2 : 3 * a * c ^ 2 + a ^ 2 + 3 * b * c = g₁ ^ 2 + 2 * g₂ * g₀ := by
    have h := hcoeff 2; rw [hexp_lhs, hexp_rhs, hdeg_coeff, hdeg_coeff] at h
    simpa using h
  have hc1 : a * c ^ 3 + a ^ 2 * c + 3 * b * c ^ 2 + 2 * a * b = 2 * g₁ * g₀ := by
    have h := hcoeff 1; rw [hexp_lhs, hexp_rhs, hdeg_coeff, hdeg_coeff] at h
    simpa using h
  have hc0 : b * c ^ 3 + a * b * c + b ^ 2 = g₀ ^ 2 := by
    have h := hcoeff 0; rw [hexp_lhs, hexp_rhs, hdeg_coeff, hdeg_coeff] at h
    simpa using h
  have hg1 : 8 * g₁ = 3 * c ^ 2 + 8 * a := by
    linear_combination -4 * hc4 + (2 * g₂ + 3 * c) * hc5
  have hg0 : 16 * g₀ = -c ^ 3 + 8 * a * c + 16 * b := by
    linear_combination -8 * hc3 + 8 * g₁ * hc5 - 3 * c * hg1
  have hrel2 : 3 * c ^ 2 * (c ^ 2 + 16 * a) = 0 := by
    linear_combination 64 * hc2 + (8 * g₁ + 3 * c ^ 2 + 8 * a) * hg1 - 64 * g₀ * hc5 + 12 * c * hg0
  have ha_eq : c ^ 2 + 16 * a = 0 := by
    have h3c2 : (3 : ZMod p) * c ^ 2 ≠ 0 := mul_ne_zero h3_ne (pow_ne_zero 2 hc)
    exact (mul_eq_zero.mp hrel2).resolve_left h3c2
  have hrel1 : 144 * b * c ^ 2 = 0 := by
    linear_combination 64 * hc1 + (16 * g₀) * hg1 + (3 * c ^ 2 + 8 * a) * hg0 - 3 * c ^ 3 * ha_eq
  have hb0 : b = 0 := by
    have h9_ne : (9 : ZMod p) ≠ 0 := by
      rw [show (9 : ZMod p) = 3 * 3 by norm_num]; exact mul_ne_zero h3_ne h3_ne
    have h144_ne : (144 : ZMod p) ≠ 0 := by
      rw [show (144 : ZMod p) = 9 * (2 ^ 4) by norm_num]
      exact mul_ne_zero h9_ne (pow_ne_zero 4 h2_ne)
    have hbc2 : b * c ^ 2 = 0 := by
      have h1 : (144 : ZMod p) * (b * c ^ 2) = 0 := by linear_combination hrel1
      exact (mul_eq_zero.mp h1).resolve_left h144_ne
    exact (mul_eq_zero.mp hbc2).resolve_right (pow_ne_zero 2 hc)
  have hg0_sq : g₀ ^ 2 = 0 := by
    rw [hb0] at hc0
    linear_combination -hc0
  have hg0_zero : g₀ = 0 := eq_zero_of_pow_eq_zero hg0_sq
  have hc3_zero : 3 * c ^ 3 = 0 := by
    linear_combination 2 * hg0 + c * ha_eq + 32 * hb0 - 32 * hg0_zero
  exact hc (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hc3_zero).resolve_left h3_ne))

/-! ### 2.1 Fast 521-Squaring Frobenius Cubic Irreducibility Engine for `NIST P-521` (`A3.2a`) -/

/-- Exact hex literal for `p521_p = 2 ^ 521 - 1` (avoids repeated `2 ^ 521` reduction in kernel). -/
def p521_p_lit : ℕ :=
  0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff

lemma p521_p_eq_lit : p521_p = p521_p_lit := by decide

/-- Exact 521-bit square root `s₀` of `27 (4 - b₅₂₁²) mod p₅₂₁`. -/
def p521_s0 : ℕ :=
  0x1fc9e242970cc0c3bab22fe245289fefd83cfb331d983fbbb4af32493149b304f40a72533dc060fd72a838508f43ffb35de912baedc781780107781305564ebdab8

/-- Pure-`ℕ` multiplication of two triples `(a₀, a₁, a₂)` modulo `c³ = lin · c + const` and `p521_p_lit`. -/
def cubicMul521 (lin const : ℕ) (u v : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let (a0, a1, a2) := u
  let (b0, b1, b2) := v
  let d0 := a0 * b0
  let d1 := a0 * b1 + a1 * b0
  let d2 := a0 * b2 + a1 * b1 + a2 * b0
  let d3 := a1 * b2 + a2 * b1
  let d4 := a2 * b2
  ((d0 + const * d3) % p521_p_lit,
   (d1 + lin * d3 + const * d4) % p521_p_lit,
   (d2 + lin * d4) % p521_p_lit)

/-- Pure-`ℕ` squaring of a triple `(a₀, a₁, a₂)` modulo `c³ = lin · c + const` and `p521_p_lit`. -/
def cubicSq521 (lin const : ℕ) : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ
  | (a0, a1, a2) =>
    let d0 := a0 * a0
    let d1 := 2 * a0 * a1
    let d2 := 2 * a0 * a2 + a1 * a1
    let d3 := 2 * a1 * a2
    let d4 := a2 * a2
    ((d0 + const * d3) % p521_p_lit,
     (d1 + lin * d3 + const * d4) % p521_p_lit,
     (d2 + lin * d4) % p521_p_lit)

/-- Strict `match`-forced `2^k` repeated squarings in the cubic quotient (avoids call-by-name DAG blowup). -/
def sqPow2521 (lin const : ℕ) : ℕ → ℕ × ℕ × ℕ → ℕ × ℕ × ℕ
  | 0, u => cubicSq521 lin const u
  | k + 1, u =>
    match sqPow2521 lin const k u with
    | (a, b, c) => sqPow2521 lin const k (a, b, c)

/-- Evaluation of a triple `(a₀, a₁, a₂)` at `c : ZMod p521_p`. -/
def evalCubic521 (c : ZMod p521_p) (v : ℕ × ℕ × ℕ) : ZMod p521_p :=
  (v.1 : ZMod p521_p) + (v.2.1 : ZMod p521_p) * c + (v.2.2 : ZMod p521_p) * c ^ 2

lemma evalCubic521_mul {lin const : ℕ} {c : ZMod p521_p}
    (hc : c ^ 3 = (lin : ZMod p521_p) * c + (const : ZMod p521_p))
    (u v : ℕ × ℕ × ℕ) :
    evalCubic521 c (cubicMul521 lin const u v) = evalCubic521 c u * evalCubic521 c v := by
  rcases u with ⟨a0, a1, a2⟩
  rcases v with ⟨b0, b1, b2⟩
  unfold evalCubic521 cubicMul521
  rw [← p521_p_eq_lit]
  simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul]
  have hc4 : c ^ 4 = (lin : ZMod p521_p) * c ^ 2 + (const : ZMod p521_p) * c := by
    linear_combination c * hc
  linear_combination
    ((a1 : ZMod p521_p) * (b2 : ZMod p521_p) + (a2 : ZMod p521_p) * (b1 : ZMod p521_p)) * (-hc) +
    ((a2 : ZMod p521_p) * (b2 : ZMod p521_p)) * (-hc4)

lemma evalCubic521_sq {lin const : ℕ} {c : ZMod p521_p}
    (hc : c ^ 3 = (lin : ZMod p521_p) * c + (const : ZMod p521_p))
    (u : ℕ × ℕ × ℕ) :
    evalCubic521 c (cubicSq521 lin const u) = (evalCubic521 c u) ^ 2 := by
  rcases u with ⟨a0, a1, a2⟩
  unfold evalCubic521 cubicSq521
  rw [← p521_p_eq_lit]
  simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  have hc4 : c ^ 4 = (lin : ZMod p521_p) * c ^ 2 + (const : ZMod p521_p) * c := by
    linear_combination c * hc
  linear_combination
    (2 * (a1 : ZMod p521_p) * (a2 : ZMod p521_p)) * (-hc) +
    ((a2 : ZMod p521_p) * (a2 : ZMod p521_p)) * (-hc4)

lemma evalCubic521_sqPow2521 {lin const : ℕ} {c : ZMod p521_p}
    (hc : c ^ 3 = (lin : ZMod p521_p) * c + (const : ZMod p521_p))
    (k : ℕ) (v : ℕ × ℕ × ℕ) :
    evalCubic521 c (sqPow2521 lin const k v) = (evalCubic521 c v) ^ (2 ^ (2 ^ k)) := by
  induction k generalizing v with
  | zero =>
    unfold sqPow2521
    rw [evalCubic521_sq hc, pow_zero, pow_one]
  | succ k ih =>
    unfold sqPow2521
    rcases h : sqPow2521 lin const k v with ⟨a, b, d⟩
    have h1 : evalCubic521 c (a, b, d) = (evalCubic521 c v) ^ (2 ^ (2 ^ k)) := by
      rw [← h]; exact ih v
    rw [ih (a, b, d), h1, ← pow_mul, ← pow_add, pow_succ, mul_two]

private lemma evalCubic521_chain_step {lin const k e : ℕ} {c : ZMod p521_p}
    (hc : c ^ 3 = (lin : ZMod p521_p) * c + (const : ZMod p521_p))
    {u v : ℕ × ℕ × ℕ} (hu : evalCubic521 c u = c ^ (2 ^ e))
    (hstep : sqPow2521 lin const k u = v) :
    evalCubic521 c v = c ^ (2 ^ (e + 2 ^ k)) := by
  rw [← hstep, evalCubic521_sqPow2521 hc k u, hu, ← pow_mul, ← pow_add]

private lemma msub521_one_cast (a : ℕ) :
    ((msub521 a 1 : ℕ) : ZMod p521_p) = (a : ZMod p521_p) - 1 := by
  unfold msub521
  have h1 : 1 % p521_p ≤ p521_p := le_of_lt (Nat.mod_lt 1 p521_p_prime.pos)
  have hle : 1 % p521_p ≤ a % p521_p + p521_p := le_trans h1 (Nat.le_add_left _ _)
  rw [ZMod.natCast_mod, Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_mod, ZMod.natCast_mod,
    ZMod.natCast_self, add_zero, Nat.cast_one]

/-- **Generic Kernel-Verified `NIST P-521` Cubic Irreducibility Criterion (Checkpointed):**
Given `v17` certified to satisfy `evalCubic521 c v17 = c ^ (2 ^ 521)` and an explicit Bézout
inverse `u` with `u * (v17 - c²) ≡ (1, 0, 0)`, `c³ = lin·c + const` has ZERO roots in `ZMod p521_p`! -/
theorem p521_cubic_no_root_of_eval_sq521 {lin const : ℕ} {v17 u : ℕ × ℕ × ℕ}
    (hv521 : ∀ c : ZMod p521_p, c ^ 3 = (lin : ZMod p521_p) * c + (const : ZMod p521_p) →
      evalCubic521 c v17 = c ^ (2 ^ 521))
    (hcheck : cubicMul521 lin const u (v17.1, v17.2.1, msub521 v17.2.2 1) = (1, 0, 0)) :
    ∀ c : ZMod p521_p, c ^ 3 ≠ (lin : ZMod p521_p) * c + (const : ZMod p521_p) := by
  rcases v17 with ⟨a0, a1, a2⟩
  intro c hc
  have hv_sq : evalCubic521 c (a0, a1, a2) = c ^ 2 := by
    rw [hv521 c hc]
    have hexp : 2 ^ 521 = p521_p + 1 := by
      dsimp only [p521_p]
      exact (Nat.sub_add_cancel (Nat.one_le_pow 521 2 (by decide))).symm
    rw [hexp, pow_succ, ZMod.pow_card, sq]
  have hq0 : evalCubic521 c (a0, a1, msub521 a2 1) = 0 := by
    have hsub : evalCubic521 c (a0, a1, msub521 a2 1) = evalCubic521 c (a0, a1, a2) - c ^ 2 := by
      unfold evalCubic521
      rw [msub521_one_cast a2, sub_mul, one_mul, add_sub_assoc]
    rw [hsub, hv_sq, sub_self]
  have h1 : evalCubic521 c (cubicMul521 lin const u (a0, a1, msub521 a2 1)) = 1 := by
    rw [hcheck]
    unfold evalCubic521
    simp only [Nat.cast_one, Nat.cast_zero, zero_mul, add_zero]
  rw [evalCubic521_mul hc, hq0, mul_zero] at h1
  exact zero_ne_one h1

-- 521-squaring checkpoint chain (16 x 32 + 8 + 1 = 521) for P-521 shift resultant `c³ = 9 c + p521_s0`
private def p521Res_v1 : ℕ × ℕ × ℕ := (0x196882bafe5019824ae7611c90c867889050cfbaa10e7b887bb0522ab88f5bd658ad192ca008b7a970884ea6c1dc5b7eb0a0e8340a85ab6a53802e0a286cc491d9d, 0xe3c74d062d54212317454bfffaaa35a2dee50cd840c256c208b07e762153d5990f8df5f8231dd999daebc4f48920309e826eb48005ae3ff52eb7cf93755ae30d76, 0x26f60621162f3731eddcd34f330638bc79d6c06c3790973c8fe3773763b24e3353a08cab59184a809a3f0b325a92e27ba04e688e15ab2b2f5925a7e775af2a58a5)
private def p521Res_v2 : ℕ × ℕ × ℕ := (0x17611750c2024a8f447bcb0c781dc50e15e39c25de95d4fd32ce3d6e0d75f07b41f6c3a1c1a6f709abf7a916acfac7067498c46693169d005ac620f30d962088115, 0x11c097a6e3ea5fe1f8d5e1c14986dce79e918f432858840627f302ffbfff130e2d25e47a5c4f11339979605f423943ccd3bf75404f9bf28267fadd84ebab0252fef, 0x5b84cbbba39827f704c9390b39a541d3de9231aef54cf8382f5550a233e04b46ef6e698dd575d929eb495811a9293529ce72893895e3ab25de6f675871203a46f1)
private def p521Res_v3 : ℕ × ℕ × ℕ := (0x1ecfea487ce68f57e9bb8af1e70aca2f73a4656a4460fb67d2259b2d6dffc2972782e64e0716388ddc21729ba46bd1e41acbb74d7609245c9943da2f3463bb546ca, 0x1da136fd54a1716ecccee0afe629ee3a590621dc4c8624762c1a95e64e941f004cae4ed929dac0dda0b697708c7f064e7f6b9c7d46500e53eb0a6941efd35409c05, 0x2b3563b92abbba1ca556cb237300ae1e584416f4ddff8c7ece71fc7bb4fcdf005dd834c12e6a7021a561766d1453735492f17b31db27a166ce17e76f6f5eb671d8)
private def p521Res_v4 : ℕ × ℕ × ℕ := (0x315472728349032521c99c39dad8d593dd7c667fb278d008eee9fd07d806f5284651fad762f1907fbcc04be007599564c21977f9a972a3c3561df24dc21c9733f1, 0x1778dcfd567543ed475bd4c30521d1493ff2eebdee520a6c5fdeb190127cb003619cd37fe8b6bb0172017cd2964063da3c2f370a37a60d6228a2250960665b32f44, 0x126a54db52ccc2f9f537399572e35fa6886fbc6cee02328d293ff48a4749ffd4f3d8c3179304c34e73ee905e7e98edad9e489365e937dd5c0954ad7c70eeb75cdaf)
private def p521Res_v5 : ℕ × ℕ × ℕ := (0x12c131ed3fdd451ab6739e97f5257be3aa9218f508ce1c3899b21e2725f2c0c126e3293b53fe35245d1a1591e3b3923fc6b2136d740917fc296cba2e020048c89ab, 0x11984b62a480e89687fad42c4551829f82fd59ee379a12e553ed74c3603a00a59a5837819a20dab740e21229497ebd385930a52c653c3cd70403ba28c4c74687df4, 0x2ca91adbbe339e98307751bf0538f956542eb93ac40346fa8f1f590697c0a68ef1ac46bcaf049f1d3cd4e964da3f31bcf113d5157bee3702befe76ce24e2a1bd5b)
private def p521Res_v6 : ℕ × ℕ × ℕ := (0x118cd6197dd3a4b5eafc5e0f8ce70699e6650ff28e62d53a07147f0907675338856f8a669774509ca96e468fef5c71658d48e2b43f06a12d80b2556e0a70c330f13, 0x113b49a65a0961eebbe23f45f69355def4a70af40eb6cf729b3540a5eded2124937aca51ea3417844c30df3ef3faebce0594e10e8cc8ff36b3acba8f0361e9313c0, 0x1f3f1ed54e33249781819a017138d87d1f1743937d944549c787a69bfcb01ccf3139a9b2fc3d70120e5fdc7cd4c9c7d8383a618b38cf157e229cbf0001858e134d5)
private def p521Res_v7 : ℕ × ℕ × ℕ := (0x18bfb2801739dbe2c0f38258a18cd48cdc47da81a411e9527bc4dd908455a8d4f0dea5c3d04cd264819be1b19882cf8f3888c6bba26a968e3fbba1cac42c8fab238, 0x6329e167b6de64755905b60c26b1379966cd059a790219fbeac0c838bc20257bd6657bec794f25d446d84c09225ea00a4989225af85e84c355f501dfdd3d5a4305, 0xf20ef4fe4d4fe0c4f70e768af462c04122b6b9b5237691de1197d9ab3d472ae321f45125838f49c421bc0cb5326fad830f3d9541751862a087b75f9aacf3572ea6)
private def p521Res_v8 : ℕ × ℕ × ℕ := (0x11c2ee13f20045a06faad9849646b2280bd8561b3ff69bbb3cb6b63e2d3069fcd1fe536bfc5b74e4835ab84b14fab671e462263552a7a6c477c05a498c3c95236b, 0x100494ff5e871556c38c81cc648c86618b5deb55e7cb9261fa30a37f58262c0a6d7f609bb2df5417ba64d399c80681c3b43c7fe02978a4b61f33973b2c3d2b15501, 0x497f0679dbbfea34e04640d839434bafe9c82ab4aca88794219a64facb1396d7b390ee49e1cc4b1fa916a6c015af7b89c0be6fbe32225c7fc0948a9215038291d6)
private def p521Res_v9 : ℕ × ℕ × ℕ := (0x58b72d19841e6c0cf6358f4b39ddc8f058b4d7e0e08ad5e52816536d111ab65546426a6235c42db5410672442894249e280aa15c6ea9db6ae8498802167b40a2c7, 0xd923e2b0a5c8815ccb72632c29f9d2d1ca00eee2430f497ecef0fe53ddc328ad2d5aadcbff1b31049fdd85a928a824dd3718264086f8a78d6c1f8af6eebe347b02, 0x14b49157942fc8316b5e04431868eb1db82dd1775c4dd3b08e063a718ab3c3385023f7d393e79acc9b559b5b1f559fddab543ccb408fe04d7f3547e8e5831d339ef)
private def p521Res_v10 : ℕ × ℕ × ℕ := (0xc5457dd9db344fecc6383056c57aaf0c3ea39b73bb899f0ee5df301cc7bb794c5ea1a8b0d06306d2d1f1e026ef8e88d1f60df19adfda3401c7036f881753e38088, 0x117a3994728d3979fd967d59688c30f90d1c21b7940905159a8ca1c903df336376528cd0c00a3ffacc7e9f63887e913c31188d43fa50e983b9695f47c13f5c59c7f, 0x18c54e253f4f7ca685ee256c802a990f1390ec70ffa4762a93f0205069d780f3f406f73ca7f0c2cfe5287e5fd7132a79b68b6f3ee20d16d535eefd839f2a67bb373)
private def p521Res_v11 : ℕ × ℕ × ℕ := (0x3e5f5f35d354128cf6c6aa7ed588e7e135f4cbafa0ee9d9cbac73eb1b48595d595f9c911083b75d9274c554fe8950482a4958545cfd8a0534db8f942f7d1a1916, 0x76f3218dcf170b29c6e19da83de88dd3cb444e42a91894495422316f7e3ca9069fcf91fed840aa82dca3d96b10d1ae3c713f49965d8802b154b29bb4b9cbd00ce0, 0x993ef7996e5f1b633c2c5f158d560699b0a944bcf1e4c9ad3ff2c7e51fa104bf9cfd0f163d84fefdb215303acd4c5701aa6deef2e1cd96e26d04bab211d261438e)
private def p521Res_v12 : ℕ × ℕ × ℕ := (0x18ebef834a1356502d1e0fc05fe613e3043915fb31d10c1587fdcc3ea7a829b9f91a8c0edd90c454a415af14cf4fc1097d911ad9daddd8ed0244a817aa3e66e8ceb, 0x8f6d149b5d9c87a23859404ba7c7211d8da98eab177946a368a37fa2303fa57c9a60711ff789925f2369bf180092c6009fc046dd93d3a413a99f34a1c903b40957, 0x2db9272d5ee1c8fc32f8664483a1f7650823b2486582364add3a63ba2fbbd31c837d2b0483f6a02ff0e4ef1d6faf714c606a4151cd86c4de828113cfb51131e94c)
private def p521Res_v13 : ℕ × ℕ × ℕ := (0xcadfa1a41638dbb35291f664693d7dd46792fb0eb0ca9495cf0c2059824a3670995fbc65d5bb7a8d6f175d531cc481dd8099806d4767a576b20a2c1eca76082572, 0x325905a2bb70cbe7df180a3c5e79c3886ee8ac235c8a77b5a0696f0147b079bfce379bcfa5edee74ec7c97809012d16def410de2df8fefc60aab8e5b3cc6ff9b6a, 0xabac8fad45a4ab0293cc4309e761f438992b5beb218d12cd6706f4ebce2fe3a7009e9ba9e77398b34929c4c601056826ddf83ef46c588362260e9192ad9abf68c7)
private def p521Res_v14 : ℕ × ℕ × ℕ := (0x9ffd99183d16945c301d538533988f9bb7df8e313df6505332321937dd2eb33122de50bb6a8dd0fb239299497989a08166df95100992828208ca4ac94948969279, 0x1891b891bdfec5385417b852ee23b6f099c41e7a6cb676271280c0b185b0f3ff39a6b2a631034993a7a0b5616d01d8e40e306b729ae112f9183bc884128ac750175, 0x13ef06db9cbdfe70b941a53cd744d15becc0c0c56d6fe20270ccd27ce05aefe9def441658bf57bf9c139cbef698d2c1190d8cfcc35d6af5301f7ffecac4b0dee873)
private def p521Res_v15 : ℕ × ℕ × ℕ := (0xc1d5a27c9784a3396bb52cc4095c5f47d616080ca1dc29672cf46f42456ef202f87f027e7057dcfe00d06fd11c2b9aaedbbb42bff25cbc20edf8bbe9e49d6f2d80, 0x114f3f91099ae3c694b29adc937ac6a2a5f4d7df31ca69dfb3aef55627223a6fecfa306030793b1d7b5eca81a2f0cfd6c4cc452e08e16682823ee0eb97b9edfc55e, 0xc056932ba0cf488490d037276c9fdd4b09a575fda3582a93cb0db3e10694651aeef9e3311e7bdab093c079246bf5e8e634c46bef93359930e149b4f94ecd6bcf27)
private def p521Res_v16 : ℕ × ℕ × ℕ := (0x1c1c0b15480ab2895e0a171b8546c891494395232a4100d5886e04a29ed1aaf3ce0284b292cf5ef1e99a4f01e9511b16a53f48a5869a47d9fdb173bdcd85ee9b2, 0xbe6268f476dd2ffe4890f44d87395a48f071fbc3a424f7054f6086b670f0258a787f2c009a2d4952a0beb8e4fee666d19f93d70b9d3e85761f63dd8871c6bc5468, 0x18528063b7cc7d5405e420f201288edc682d49fc743856e1bce1c5bbedb486d711cac4e0e2c016055cc4519525c74bebd8cec835de0af3ddc326a0ee1534a0636bf)
private def p521Res_v17 : ℕ × ℕ × ℕ := (0x18fc24a0a51a1870dba3f0e325f2897ecd86829261ccc3b19a8261ca97e2fb3e6652bfdead0987a1e8952ef5d5555ad0cf0225a65523a49e5a5962818821917fc78, 0x118ffed43f0aba27e16f9879550eb094f7c55ef3fb100e1e01bd6863282238e011a63c49956e839c3fd1ba1568b69b43ab7fe5a92563381c8612ad1f0f66098fead, 0x1680a48fe47ba697db64ad2f79ace915886994e79a5ddf62663f9a5e3c04d62044478ab0387e696503e722d7071c70dd32d4f9b99c7a0f3af0f11a3fbea5126ab40)

-- 521-squaring checkpoint chain (16 x 32 + 8 + 1 = 521) for P-521 curve cubic `x³ = 3 x + (p521_p - p521_b)`
private def p521Cur_v1 : ℕ × ℕ × ℕ := (0x1e2c9b9f78300de9f068de3e313816e44f2fad3944ea69b2392b0e534b9c9953e7c22ab6e19fcd5ec956671a83d008e53ba3931abfeffcbfadb35cf0d350072db6a, 0x92ef70666f14123915afbc47abf305b77aa232bfcb5aa10627cf79bed2ed6a2a141928b819f5a3c69dcf5edaedc26bc294abbde7b9ee9f29d6cea1890d8438e3d0, 0x16d7743a7fc49856d2a17363af634f02fe0e3ae208164227fee92803b4e08c9fd6afe17b73fc439fdbad870b49daabd60aa0962c8184322685e62fc4b0bd6976f57)
private def p521Cur_v2 : ℕ × ℕ × ℕ := (0x374aba5ae64d910b48dd53ec4aeb930f3130811a7ec010acc1b1d233fa9079c343784fc22c4b1c3809ddeb0c517575d9b91fe239ab8c9bff09932744502e91ebda, 0x1cd486d020e2be71b68f01c760049ec3340328afbf92f1227bb6a677333bf257a409ea6892db93c9ad01a1cb11d7424ea6a1facf0863f5e6991b2a9280d4c881907, 0x19eba10d1104f909646beefa9a2c61f9e51553451c7c831cce2980b22a6578cd41638b0eebeb1c19a6c7c8c49bdeaaee1557d410b4cb94506f2d14c24dc05b6f6d6)
private def p521Cur_v3 : ℕ × ℕ × ℕ := (0x163634e74509ecacc19c373dc9284a241f62fa199286cfd4f33248798a5b4d28a25b35cc291a7f100db8121a4f656d682d0ff90e9bf8b262a832a9a23f932c232a5, 0x15db20f518e8bbd17cffd9a419fe4a509419d05a2d61846016b38a25be6f177b9e5ce3214036cc220dd8c4af3e481fa9ced2b4e4a6ed53eaec61bd291e8e053639b, 0x1bec322bfe6897500cbe9ce19846ba36da2089ca3329aa5c48f5b6063eb8e5a1190fd0c69b162c99a01f02597076040da49ccfe7c7d2cee411bf0c225dea8583702)
private def p521Cur_v4 : ℕ × ℕ × ℕ := (0x78450e5b38b41a96766b46265ab4dae8dd93bae3b5319807d585a2459f54b45a5f0c368445e777b5abbd00c4313d945a6794e0e813cf9c28c8a844a361a54965ee, 0x1ac24600b99223aa042f33ce97385f289528691b54f0b1cf81b3153151f91ebe5805582373b24c543bac058c73ad13ce14f170b5661fb61e8ba10b7fa6cd966f426, 0x19c8effc6bd6e86c88f0ac4112a7439b02d91dc4e3ed80c07ed68ad3bd2fec90a69b34a1608c790c9bdba7a5d9a1c1c46717e02c76023bfcf01ceb8582f7611d44)
private def p521Cur_v5 : ℕ × ℕ × ℕ := (0x45fd6a1645da372daee61aa7f73331763ea366a5bf0079e89a21a082f8b781cf9aaf250346d9a0f686ea5bf97cbfb137aa7ecd9a257266eae0c0090b99dbdcb089, 0x1fa90861d03d8fecdc19b23666c2f6e1ec1f333d44fef27591e689b5e40ef4eb1b55423863c70a789669dc268e2d0f3f39770aa420fdeb1e10d6a40429aeccbefa1, 0xdcc816ab181175ff1b37ce13156b47f66c35b4313d5499a51592c00f04b1f5f6ee6c03ef2294e9a01a9d7d1282186049576f125d4ccef925057865ff974442a65a)
private def p521Cur_v6 : ℕ × ℕ × ℕ := (0xf641aeaa11fa7f5d9f81c33ce45f479fca31cfec4cafce9c7715b00d39e9dd0d6c375f635f338c9ae68f8afad1ce237d66254b3e4f591d109f41d09d1ed9808c36, 0x21acd38ca2d031fd98b6f66490864e95c300bfff5f03b10f1dba20826603986ec4ed52a408d5948deaa15b8390db49ef7cbf2b9aeae4a039a7c2d0d9a57c4533f1, 0x99b9673f98d9c13b1012a408fd0f554033852e0be2a5528b54005629dde3ec0e6311d896ce34629ba3d6fcb9c1157d87966273633c7c3d5c79d45bffeced85ee29)
private def p521Cur_v7 : ℕ × ℕ × ℕ := (0x57048fc2080c00f6171229702631b4a2107d40520eaea201c994932f257b01fcde40d84f5bb87a1dc0dc22435762abc03d0f743dc26c215826b62f8e2ef5dd27f2, 0x847907823b05cccb75ee6f9710eca211cc569024f33873544eedae0f4d0015ab3efc1be3fd5fb90c12b5411c96efc46596fc49ff905cabe392f5e59fa4cb7cdf66, 0x19409c419538367ce5f8d972e9cd21f26755ea921dd2aeabcb55473b5feea53efe15b584dcce440a0286321c3450cf6c9ee50980ba470ba24adc13afa163d3e611c)
private def p521Cur_v8 : ℕ × ℕ × ℕ := (0x1d1570e57142f336306e34551f765d4928ae67c7b4e3f078b0d7b4fc029a1e4ed5bd342baf53f5da585a91b243cfb0287941412ab73450b4aeea7eadda3656a1122, 0xaf811d9bd4c7b36f67a717bd7ad96c4946f5658d1fae3e55f900ec61dcdfb4398923ed0dc8d350eb54d355f502bf339e9f1cf00c22bc2e78f44fd0909357723de6, 0x3feb3daed94e1136b74e01c23d25e5cf4440eec6feda9301c310214dd05f78379d680088804f770f9b4f8ad06549c02e79c22f7830d1ea64d63defe1ae60c60547)
private def p521Cur_v9 : ℕ × ℕ × ℕ := (0x19979f85ef39ed557906f87f885c97012117dac7a4654dec23975d473db699aefa1ddd734eba60f4375506387eec11078eab5b220af8307a036944e70505158b6f4, 0xf06b33e025f7d55a11518582c2142f3ceecaa99de7ca837e82fae436a3855a40b85b143ba517f9180b08bf9839d6a581ee9ec5d30c9f1132653e04bcbb6e8a1c50, 0x68193d158654eec3d3360614345bb0d223c6593e26e288acdbd89719bcc54fd0b4fd56a3dfda53b9fcca54d86abc12124a8378902ce48e3de8f08eb89a288aac55)
private def p521Cur_v10 : ℕ × ℕ × ℕ := (0x46ec10a6c582d94e7d3d86a052e9c88dc5e167828683a4634c0b1a88e719ec7898c85d0e75aba3ada3c829fcf514197c0820fda80980d2d68c12df070f417072aa, 0x105243078be481bf5f79ed98748b62420c5f08efa6a1c34f0afd842d96d596a62acdb39a02ab6b2c0791b4e97ccb0d007dc699599287ee1b1a6478d512d8d6f53a8, 0x8a4d9afc6a44fbfade9b4871ea45aaa7b3f3fe9c8dc69d1bf9a1219161d23b7c1584c24729b3f3313917da2874d01af5ef3c2abd6a8f5318481185f02ef8e4c6d)
private def p521Cur_v11 : ℕ × ℕ × ℕ := (0x663ef2aa54289e47d6c6147a2b09b59840f7397d31df10855520ee07e1c57f273812d109bd0be39f7826d3a351805765685b29e42218908e2026394df95013838e, 0x66d0eeefee3269711a406ea3a43513e4231909d237c7132af28c175392c2a38392db5757b6930898fd25cf753d16c4b133b35c95b1efd05e308f163ecc3a033184, 0xed620b432de1fd6b46e1e4fba6a318a206aec1b8c01b61c2fba7c7c26d898ed243b6b8599c7f8ada06a5b52c48ca1d13f0a27cf2aacd81bd3fc0ad576bd575bc65)
private def p521Cur_v12 : ℕ × ℕ × ℕ := (0x1a4db67fbc2096c0cc050dc1f4bff6a8c4683fe307b363ebdb1d632deeed2d5ede8f19850cce3a438dd3f71c84786cee6dbee85cef9ad86bb08cf5d264714d221ee, 0x6ebc1ae7e338f387c577737ac6811fe3132ab8d1cf09eeba4ec36a213405ec0ffff2b2dd16ce25f24ff44589d71c84f0bd73eb2506020bea91873025b63e8bd5aa, 0x119382859796d4f42a46a3c4915f3ac051dbbd18a6cb374c439423fb49779688e862f154c09e1ede424404c4f7602336f919f1b4a5559774863b41cf03f5d5e36b8)
private def p521Cur_v13 : ℕ × ℕ × ℕ := (0xd17198b8511e0123a233d8e4d133efff22cd024741d16e1141226929620d84edde7bec8bb0fef4ba01b4cfb8c7e5287cf44c37dff4aaef084ae55928d33355c441, 0xccc0187919e06d2597bfe59dd65be595a22c93d28702646cf1af4746c4359946310455795979c2a843bd147217a88aea26c7bff1d5ce3a26a815975534bfacd04c, 0x1c0cdcc106335df16c1e1ac1497fbde75ff429eae9289b738906fea3bb764694d026fa25679f72d5098709e4a1ca3c02f8c8134a71c2993f1dad359ec2c91d4042a)
private def p521Cur_v14 : ℕ × ℕ × ℕ := (0x14b1e46441f5399a6e5ba5488005acec3ce5e9ccb3010691308d266094982fe05f49415dfb9709ae39a04c4e58ce39f07ebfe51b5d88210afe4ca52453306b264c, 0xb975c0d90905f0488c8259cf94e919770376a80b850a1c148ef02560a8c3fb7eaed6ea8f3af3b81bb0fca4e0138b628c3f47cdaee164807fb6bf540d9d68ec9cef, 0x1bf8c7712581c6dcc8deda9fdb9031b4702e6a11cc5747af3fd89ffa81e2de83f01b90735cad0a07e202c46c70f04b84a85d6b34f4e6a13f09fd916b9574b21545)
private def p521Cur_v15 : ℕ × ℕ × ℕ := (0x18cbe3a496b871c7e63ec40d911ef8cb59f29e4c720f98e40101cc2ce7b9156c605c636185be9fcd3febf3398016c46555fef391dce0723ac86cd06df9920b7b2cd, 0x17eafd7718936b5c8d54d7c89c9f1f53eb6627fa52ad40c2f8ac7495f2a9f619fbd4120e5a068ede47d27cee7d5f83077d2970460b31f35eabc5becd427d3268cc3, 0x67142ee89ab72ba1b313903c4168668d18a116193f008521d6e829d14a22313dba42b7cd6aae07ea390e4803a82f9f79167b52dd6fafb324bdd1aaa400f3ed12f1)
private def p521Cur_v16 : ℕ × ℕ × ℕ := (0x1c9c34fe8b79f7e21add3d116e534e5d69c46f338992d0cec5aecb53cef4d1bcd3969d42aa307b10796f8e5eea364ebb130ecd4589c1c1c4e20069bae3b8501daea, 0x20533d8f060858d70ce830915c95b7a3a9f89cfdaee5a58ab8a39b65cea61e9c8a8ea7a25e06c0e06def1b273aa62d1ff92bfa93531fe1e5b00cf924bb10e4c5d0, 0x1ccc4f18bf1bb7f67046fb7796eae87129c7d0537d46db160530aeebc76529e408d034bb4eb569d70172659d16af6344131c2a782d69067c18eb057750673853bc5)
private def p521Cur_v17 : ℕ × ℕ × ℕ := (0xb9194b6bf8e9a6bb9b3b0562148b7aba2be25ca8061d0e718033cef433f6bc39d2f315ba2d9835889e19af88618670146d5d1792918d3848ad608f61a8c9f1c81d, 0x4abaa5a6583cc6d7c571035d874c312719d3613faa98e3c88c53197035d45e3df63d2634d6efdc0446eaa41973ff17849034e3b9bdbf3224d1d1d6bc02856c329c, 0x1a3735a4a038b2ca232627d4ef5ba42a2ea0ed1abfcf178c73fe61885e604a1e316867522e933e53bb0f3283bcf3cc7f5c9517436b73963dba94fb84f2b9b071bf0)

/-- Exact hex literal for `p521_p - p521_b`. -/
def p521_neg_b_lit : ℕ :=
  0x1ae6ac1469e71e365e06d65de5f497abf115d258da4664cea0c474b766e710ef61ea9e6c6ae13816c84e9ad3f42c44e40f8ca8c2077c2d3cb0e10bae02b94afc0ff

lemma p521_neg_b_eq_lit : p521_p - p521_b = p521_neg_b_lit := by decide

/-- Exact Bézout inverse witness for `c³ - 9 c - p521_s0` over `𝔽_{p521}`. -/
def p521_res_inv_witness : ℕ × ℕ × ℕ :=
  (0x118d3b6e4531916a9ad94aed60e99785b969becc18c538bf6245886302e10f0623e6f10694458a1913489d07c48c8e22355eda273b5401e3178a34aadc858e11078,
   0x9afcc8c40a383c02892bdb79acc00cd9dead03e4b6381bd7e11dd59dff9743fd16ec7065190ff2fd444fc221b77ec6adeb7f16792ac2d01832168f77d03c1c3855,
   0x1608495fc88976364655e2d204fd7d2c77238c801dc00a8b8c5204a92ad2b3caca426a23168304a16d370290203d27a33a3f99d158c278b446ec00226f2c7e362e5)

/-- Exact Bézout inverse witness for `x³ - 3 x + p521_b` over `𝔽_{p521}`. -/
def p521_curve_inv_witness : ℕ × ℕ × ℕ :=
  (0x41da558fb650db4d18dc5d7412f86bd3bd6d91cf6a7cae118841242f4c982da3b78ee3aac9d445a26bcc7da1cb434b5506aeb08884db7244a32010381712268a87,
   0x124521c5a63d25338751ea837916053183423f151d92bf4710ef90df9f8ccdf063f99af3ab0f0bd1843a16afc69f16b49b9890c324999f97e8e4650532aea382f92,
   0xd52bfd00dadf71d35ee334e212072c89bb604be53c3e688717380577fe155e89013641d00ade50078c5997628acabb4fb7fdae4c404e342b94baf480beea9ca7f4)

private lemma p521Res_eval_v17 (c : ZMod p521_p) (hc : c ^ 3 = 9 * c + (p521_s0 : ZMod p521_p)) :
    evalCubic521 c p521Res_v17 = c ^ (2 ^ 521) := by
  have hc' : c ^ 3 = ((9 : ℕ) : ZMod p521_p) * c + (p521_s0 : ZMod p521_p) := by simpa using hc
  have h0 : evalCubic521 c (0, 1, 0) = c ^ (2 ^ 0) := by simp [evalCubic521]
  have h1 := evalCubic521_chain_step hc' h0 (k := 5) (v := p521Res_v1) (by decide)
  have h2 := evalCubic521_chain_step hc' h1 (k := 5) (v := p521Res_v2) (by decide)
  have h3 := evalCubic521_chain_step hc' h2 (k := 5) (v := p521Res_v3) (by decide)
  have h4 := evalCubic521_chain_step hc' h3 (k := 5) (v := p521Res_v4) (by decide)
  have h5 := evalCubic521_chain_step hc' h4 (k := 5) (v := p521Res_v5) (by decide)
  have h6 := evalCubic521_chain_step hc' h5 (k := 5) (v := p521Res_v6) (by decide)
  have h7 := evalCubic521_chain_step hc' h6 (k := 5) (v := p521Res_v7) (by decide)
  have h8 := evalCubic521_chain_step hc' h7 (k := 5) (v := p521Res_v8) (by decide)
  have h9 := evalCubic521_chain_step hc' h8 (k := 5) (v := p521Res_v9) (by decide)
  have h10 := evalCubic521_chain_step hc' h9 (k := 5) (v := p521Res_v10) (by decide)
  have h11 := evalCubic521_chain_step hc' h10 (k := 5) (v := p521Res_v11) (by decide)
  have h12 := evalCubic521_chain_step hc' h11 (k := 5) (v := p521Res_v12) (by decide)
  have h13 := evalCubic521_chain_step hc' h12 (k := 5) (v := p521Res_v13) (by decide)
  have h14 := evalCubic521_chain_step hc' h13 (k := 5) (v := p521Res_v14) (by decide)
  have h15 := evalCubic521_chain_step hc' h14 (k := 5) (v := p521Res_v15) (by decide)
  have h16 := evalCubic521_chain_step hc' h15 (k := 5) (v := p521Res_v16) (by decide)
  have h16a := evalCubic521_chain_step hc' h16 (k := 3) (v := sqPow2521 9 p521_s0 3 p521Res_v16) rfl
  have h17 := evalCubic521_chain_step hc' h16a (k := 0) (v := p521Res_v17) (by decide)
  have hexp : 0 + 2 ^ 5 + 2 ^ 5 + 2 ^ 5 + 2 ^ 5 + 2 ^ 5 + 2 ^ 5 + 2 ^ 5 + 2 ^ 5 +
      2 ^ 5 + 2 ^ 5 + 2 ^ 5 + 2 ^ 5 + 2 ^ 5 + 2 ^ 5 + 2 ^ 5 + 2 ^ 5 + 2 ^ 3 + 2 ^ 0 = 521 := by
    decide
  rwa [hexp] at h17

private lemma p521Cur_eval_v17 (c : ZMod p521_p)
    (hc : c ^ 3 = ((3 : ℕ) : ZMod p521_p) * c + (p521_neg_b_lit : ZMod p521_p)) :
    evalCubic521 c p521Cur_v17 = c ^ (2 ^ 521) := by
  have h0 : evalCubic521 c (0, 1, 0) = c ^ (2 ^ 0) := by simp [evalCubic521]
  have h1 := evalCubic521_chain_step hc h0 (k := 5) (v := p521Cur_v1) (by decide)
  have h2 := evalCubic521_chain_step hc h1 (k := 5) (v := p521Cur_v2) (by decide)
  have h3 := evalCubic521_chain_step hc h2 (k := 5) (v := p521Cur_v3) (by decide)
  have h4 := evalCubic521_chain_step hc h3 (k := 5) (v := p521Cur_v4) (by decide)
  have h5 := evalCubic521_chain_step hc h4 (k := 5) (v := p521Cur_v5) (by decide)
  have h6 := evalCubic521_chain_step hc h5 (k := 5) (v := p521Cur_v6) (by decide)
  have h7 := evalCubic521_chain_step hc h6 (k := 5) (v := p521Cur_v7) (by decide)
  have h8 := evalCubic521_chain_step hc h7 (k := 5) (v := p521Cur_v8) (by decide)
  have h9 := evalCubic521_chain_step hc h8 (k := 5) (v := p521Cur_v9) (by decide)
  have h10 := evalCubic521_chain_step hc h9 (k := 5) (v := p521Cur_v10) (by decide)
  have h11 := evalCubic521_chain_step hc h10 (k := 5) (v := p521Cur_v11) (by decide)
  have h12 := evalCubic521_chain_step hc h11 (k := 5) (v := p521Cur_v12) (by decide)
  have h13 := evalCubic521_chain_step hc h12 (k := 5) (v := p521Cur_v13) (by decide)
  have h14 := evalCubic521_chain_step hc h13 (k := 5) (v := p521Cur_v14) (by decide)
  have h15 := evalCubic521_chain_step hc h14 (k := 5) (v := p521Cur_v15) (by decide)
  have h16 := evalCubic521_chain_step hc h15 (k := 5) (v := p521Cur_v16) (by decide)
  have h16a := evalCubic521_chain_step hc h16 (k := 3)
    (v := sqPow2521 3 p521_neg_b_lit 3 p521Cur_v16) rfl
  have h17 := evalCubic521_chain_step hc h16a (k := 0) (v := p521Cur_v17) (by decide)
  have hexp : 0 + 2 ^ 5 + 2 ^ 5 + 2 ^ 5 + 2 ^ 5 + 2 ^ 5 + 2 ^ 5 + 2 ^ 5 + 2 ^ 5 +
      2 ^ 5 + 2 ^ 5 + 2 ^ 5 + 2 ^ 5 + 2 ^ 5 + 2 ^ 5 + 2 ^ 5 + 2 ^ 5 + 2 ^ 3 + 2 ^ 0 = 521 := by
    decide
  rwa [hexp] at h17

/-- **[A3.2a — KERNEL-VERIFIED!] `NIST P-521` Shift-Resultant Non-Vanishing:**
For EVERY `c : ZMod p521_p`, `(c³ - 9 c)² ≠ 27 (4 - b₅₂₁²)` (equivalently
`c³ - 9 c ± s₀` is irreducible over `𝔽_{p521}`)! -/
theorem p521_shift_resultant_no_roots (c : ZMod p521_p) :
    (c ^ 3 - 9 * c) ^ 2 ≠ 27 * (4 - (p521_b : ZMod p521_p) ^ 2) := by
  have hs0_sq : (p521_s0 : ZMod p521_p) ^ 2 = 27 * (4 - (p521_b : ZMod p521_p) ^ 2) := by
    have hmod : (p521_s0 * p521_s0 + 27 * (p521_b * p521_b)) % p521_p = 108 % p521_p := by decide
    have hcast : ((p521_s0 * p521_s0 + 27 * (p521_b * p521_b) : ℕ) : ZMod p521_p) =
        ((108 : ℕ) : ZMod p521_p) := by
      rw [← ZMod.natCast_mod _ p521_p, ← ZMod.natCast_mod 108 p521_p, hmod]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hcast
    linear_combination hcast
  have hno_root : ∀ d : ZMod p521_p, d ^ 3 ≠ 9 * d + (p521_s0 : ZMod p521_p) :=
    p521_cubic_no_root_of_eval_sq521 (lin := 9) (const := p521_s0)
      (v17 := p521Res_v17) (u := p521_res_inv_witness)
      (fun d hd => p521Res_eval_v17 d (by simpa using hd)) (by decide)
  intro heq
  rw [← hs0_sq] at heq
  have hfac : (c ^ 3 - 9 * c - (p521_s0 : ZMod p521_p)) *
      (c ^ 3 - 9 * c + (p521_s0 : ZMod p521_p)) = 0 := by linear_combination heq
  rcases mul_eq_zero.mp hfac with h1 | h2
  · exact hno_root c (by linear_combination h1)
  · exact hno_root (-c) (by linear_combination -h2)

/-- **Kernel-Verified Non-Vanishing of `NIST P-521` Curve Cubic (`0` 2-Torsion in `𝔽_{p521}`):**
For EVERY `x : ZMod p521_p`, `x³ - 3 x + b₅₂₁ ≠ 0`. -/
theorem p521_cubic_ne_zero (x : ZMod p521_p) :
    x ^ 3 + (-3 : ZMod p521_p) * x + (p521_b : ZMod p521_p) ≠ 0 := by
  have hno_root : ∀ d : ZMod p521_p, d ^ 3 ≠ 3 * d + (p521_neg_b_lit : ZMod p521_p) :=
    p521_cubic_no_root_of_eval_sq521 (lin := 3) (const := p521_neg_b_lit)
      (v17 := p521Cur_v17) (u := p521_curve_inv_witness)
      (fun d hd => p521Cur_eval_v17 d (by simpa using hd)) (by decide)
  have hneg_b : (p521_neg_b_lit : ZMod p521_p) = -(p521_b : ZMod p521_p) := by
    rw [← p521_neg_b_eq_lit]
    have hle : p521_b ≤ p521_p := by decide
    rw [Nat.cast_sub hle, ZMod.natCast_self, zero_sub]
  intro h0
  apply hno_root x
  rw [hneg_b]
  linear_combination h0

/-- **`NIST P-521` Global 2-Shift Smoothness Over Every Field `K` of Characteristic `p521_p`:**
Exact `P-521` peer to `secp256k1_2shift_globally_smooth`! For EVERY nonzero `c : ZMod p521_p` and
EVERY field `K` with `[CharP K p521_p]`, `H(x)` and `H(x + c)` share NO root in `K` and `H(x)` has
NO repeated root in `K`. -/
theorem p521_2shift_globally_smooth
    {K : Type*} [Field K] [CharP K p521_p]
    {c : ZMod p521_p} (hc : c ≠ 0) :
    let φ : ZMod p521_p →+* K := ZMod.castHom (dvd_refl p521_p) K
    let cK : K := φ c
    let bK : K := φ (p521_b : ZMod p521_p)
    (∀ x : K, ¬ (x ^ 3 + (-3 : K) * x + bK = 0 ∧ (x + cK) ^ 3 + (-3 : K) * (x + cK) + bK = 0)) ∧
    (∀ x : K, ¬ (x ^ 3 + (-3 : K) * x + bK = 0 ∧ 3 * x ^ 2 + (-3 : K) = 0)) := by
  intro φ cK bK
  have hφ_ne : ∀ z : ZMod p521_p, z ≠ 0 → φ z ≠ 0 := fun z hz h0 =>
    hz (φ.injective (h0.trans (map_zero φ).symm))
  constructor
  · intro x ⟨hx1, hx2⟩
    have hres_ne : c * ((c ^ 3 + 3 * (-3 : ZMod p521_p) * c) ^ 2 +
        4 * (-3 : ZMod p521_p) ^ 3 + 27 * (p521_b : ZMod p521_p) ^ 2) ≠ 0 := by
      refine mul_ne_zero hc fun h0 => p521_shift_resultant_no_roots c ?_
      linear_combination h0
    have hK_ne : cK * ((cK ^ 3 + 3 * (-3 : K) * cK) ^ 2 +
        4 * (-3 : K) ^ 3 + 27 * bK ^ 2) ≠ 0 := by
      have hmap : φ (c * ((c ^ 3 + 3 * (-3 : ZMod p521_p) * c) ^ 2 +
          4 * (-3 : ZMod p521_p) ^ 3 + 27 * (p521_b : ZMod p521_p) ^ 2)) =
          cK * ((cK ^ 3 + 3 * (-3 : K) * cK) ^ 2 + 4 * (-3 : K) ^ 3 + 27 * bK ^ 2) := by
        simp only [cK, bK, map_mul, map_add, map_pow, map_neg, map_ofNat]
      rw [← hmap]; exact hφ_ne _ hres_ne
    have hbez := weierstrass_shift_bezout_universal x cK (-3 : K) bK
    rw [hx1, hx2] at hbez
    simp only [sub_zero, mul_zero] at hbez
    exact hK_ne hbez
  · intro x ⟨hx1, hx2⟩
    have hdisc_ne : 4 * (-3 : ZMod p521_p) ^ 3 + 27 * (p521_b : ZMod p521_p) ^ 2 ≠ 0 := by
      intro h0
      apply p521_curve_Δ_ne_zero
      change -16 * (4 * (-3 : ZMod p521_p) ^ 3 + 27 * (p521_b : ZMod p521_p) ^ 2) = 0
      rw [h0, mul_zero]
    have hdiscK_ne : 4 * (-3 : K) ^ 3 + 27 * bK ^ 2 ≠ 0 := by
      have hmap : φ (4 * (-3 : ZMod p521_p) ^ 3 + 27 * (p521_b : ZMod p521_p) ^ 2) =
          4 * (-3 : K) ^ 3 + 27 * bK ^ 2 := by
        simp only [bK, map_add, map_mul, map_pow, map_neg, map_ofNat]
      rw [← hmap]; exact hφ_ne _ hdisc_ne
    have hbez := weierstrass_disc_bezout_universal x (-3 : K) bK
    rw [hx1, hx2] at hbez
    simp only [mul_zero, sub_zero] at hbez
    exact hdiscK_ne hbez

/-! ### 2.2 Self-Contained `secp256k1` Global Shift-Smoothness & Non-Vanishing (Zero `Track22` Import!) -/

/-- One binary-exponentiation transition `(base, acc, e) ↦ (base² mod m, acc · base^(e%2) mod m, e/2)`. -/
def powMod1 (m : ℕ) : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ
  | (base, acc, e) =>
    if e = 0 then (base, acc, 0)
    else
      let acc' := if e % 2 = 0 then acc else (acc * base) % m
      ((base * base) % m, acc', e / 2)

/-- Strict `match`-forced `2^k`-step binary exponentiation (no call-by-name DAG blowup). -/
def powModPow2 (m : ℕ) : ℕ → ℕ × ℕ × ℕ → ℕ × ℕ × ℕ
  | 0, st => powMod1 m st
  | k + 1, st =>
    match powModPow2 m k st with
    | (b, a, e) => powModPow2 m k (b, a, e)

private lemma powMod1_inv (m : ℕ) (st : ℕ × ℕ × ℕ) :
    let st' := powMod1 m st
    ((st'.2.1 : ℕ) : ZMod m) * ((st'.1 : ℕ) : ZMod m) ^ st'.2.2 =
      ((st.2.1 : ℕ) : ZMod m) * ((st.1 : ℕ) : ZMod m) ^ st.2.2 := by
  rcases st with ⟨base, acc, e⟩
  dsimp only [powMod1]
  by_cases he : e = 0
  · subst he; simp
  · simp only [he, ↓reduceIte]
    by_cases hpar : e % 2 = 0
    · simp only [hpar, ↓reduceIte, ZMod.natCast_mod, Nat.cast_mul]
      rw [← sq, ← pow_mul]
      congr 2; omega
    · simp only [hpar, ↓reduceIte, ZMod.natCast_mod, Nat.cast_mul]
      rw [← sq, ← pow_mul, mul_assoc, ← pow_succ']
      congr 2; omega

private lemma powModPow2_inv (m k : ℕ) (st : ℕ × ℕ × ℕ) :
    let st' := powModPow2 m k st
    ((st'.2.1 : ℕ) : ZMod m) * ((st'.1 : ℕ) : ZMod m) ^ st'.2.2 =
      ((st.2.1 : ℕ) : ZMod m) * ((st.1 : ℕ) : ZMod m) ^ st.2.2 := by
  induction k generalizing st with
  | zero => exact powMod1_inv m st
  | succ k ih =>
    dsimp only [powModPow2]
    rcases h : powModPow2 m k st with ⟨b, a, e⟩
    have h1 : ((a : ℕ) : ZMod m) * ((b : ℕ) : ZMod m) ^ e =
        ((st.2.1 : ℕ) : ZMod m) * ((st.1 : ℕ) : ZMod m) ^ st.2.2 := by
      have h' := ih st
      rwa [h] at h'
    exact (ih (b, a, e)).trans h1

private lemma powMod_chain_step {m : ℕ} {a : ℕ} {s1 s2 : ℕ × ℕ × ℕ}
    (h1 : ((s1.2.1 : ℕ) : ZMod m) * ((s1.1 : ℕ) : ZMod m) ^ s1.2.2 =
      (a : ZMod m) ^ ((m - 1) / 3))
    (hstep : powModPow2 m 5 s1 = s2) :
    ((s2.2.1 : ℕ) : ZMod m) * ((s2.1 : ℕ) : ZMod m) ^ s2.2.2 =
      (a : ZMod m) ^ ((m - 1) / 3) := by
  rw [← hstep]
  exact (powModPow2_inv m 5 s1).trans h1

private def secpRes_s1 : ℕ × ℕ × ℕ := (0x9e60121489260c3b3b606adc9400da9b88ddf202391aabfc878559bb6bef9c6, 0x8d5ea2f6153752c85f53f373e7d776507ba6543ac65f7c51a3019f53d4ff64dd, 0x55555555555555555555555555555555555555555555555555555554)
private def secpRes_s2 : ℕ × ℕ × ℕ := (0x7cca91a5a8257fab11e4d8538672c8c1be251a7cf32b66a93274e0a6ecac8815, 0xf1559734dfd8c5fe9b679b47fde7d2239bb45f624fb2cced707f538892db31b6, 0x555555555555555555555555555555555555555555555555)
private def secpRes_s3 : ℕ × ℕ × ℕ := (0xdd42680fbea1b72568e06681cf37b429c171f7445fdb748d1a63409bc5013b49, 0x50cc40f347266ff58cbb1a74b703e046b10fbdc238756199f898aad014beb271, 0x5555555555555555555555555555555555555555)
private def secpRes_s4 : ℕ × ℕ × ℕ := (0x235d426a87d8f0a9befa9948ebdb5a6d7131e43104459edc689921633069a4ee, 0x445d73bfd9e07b863e2031356d6b26ba452cb41628b28717a3243ebb1be72f9e, 0x55555555555555555555555555555555)
private def secpRes_s5 : ℕ × ℕ × ℕ := (0x40f8eaa4f2cee946813035713711ab8ec33870b7448e6c38020ada7c68ca7c11, 0x42f677172b74fcccb7407b975f1089631ad133a98dfbc47046076f21793a7396, 0x555555555555555555555555)
private def secpRes_s6 : ℕ × ℕ × ℕ := (0x89ec9cc3fe0b3aefeab4a9a27150975bb9cffd2e2b1790780bf1d291395de709, 0x7096b6236db3ff018b3b9e0eeed81b9694cc38165ac9240d79ca7093d25554ea, 0x5555555555555555)
private def secpRes_s7 : ℕ × ℕ × ℕ := (0xaab281474a090ef96913e99412c31cc1975ac850a05d377a8205b44bd5e12563, 0xdd8a359d4a7c5ff330cfe1137d9876b196ce7f309cb8de4c8e8c909a32ec8618, 0x55555555)
private def secpRes_s8 : ℕ × ℕ × ℕ := (0xb984f52609fd3fd205c2b56d40336872df63144fdb18d81633ad65dc285c5618, 0x851695d49a83f8ef919bb86153cbcb16630fb68aed0a766a3ec693d68e6afa40, 0x0)

private def secpCur_s1 : ℕ × ℕ × ℕ := (0x9b219e5b668f0a4f7701a7781cf67038aa406b7920dcb5550c2f5f82569864e5, 0x4f656e6bf7b648634f0f5046d75517319373724b2b316049ead79e839afe7bde, 0x55555555555555555555555555555555555555555555555555555554)
private def secpCur_s2 : ℕ × ℕ × ℕ := (0xa9c20bcda94044b9bb289a2bd90ec16234337fd3086b94adf28c5b61fad3334b, 0x1a9dbcb799c404e3bc5f421a5593e4dd9f7deb19b090ebe9b9b3d3424dbc7b04, 0x555555555555555555555555555555555555555555555555)
private def secpCur_s3 : ℕ × ℕ × ℕ := (0x1104fa5573ad2aa9e093242afdf5d17363e4c0cd9ba0d04761535987c26c86ce, 0x8f71ab2b6c9c5e8cbfc5f32fdd7e7f87090e86aba33855707d7ee14649884101, 0x5555555555555555555555555555555555555555)
private def secpCur_s4 : ℕ × ℕ × ℕ := (0xc0e3c0f07321b62bb7149efa3675ba1f25211a73edc85876a778ac6ecc438b49, 0xbbd0ccfb25895f0d0a343dbecd1d3fa0dad4516810ad39af69af1dd553e3de9, 0x55555555555555555555555555555555)
private def secpCur_s5 : ℕ × ℕ × ℕ := (0xca44e7ecb8a2b44546703b0765476865fe73414742bc70d0be788656d99d8fd4, 0xc247455445af447929a55d0d0b19c56f94aaf38b7df5276e4dbb87b78c4a0799, 0x555555555555555555555555)
private def secpCur_s6 : ℕ × ℕ × ℕ := (0xbc10b3d956b14c69c8ca64636192af7d0e7104ff0a6ae03f848e1e6d75e04388, 0x855dc46c33490104d84b34e93c154f3d379b5f8fd798a6d1b688e8c09559541e, 0x5555555555555555)
private def secpCur_s7 : ℕ × ℕ × ℕ := (0xa7accb4f2c280886eac9d1165735303794cb717894ee592ff62d312008055b9a, 0x80d09ef5fd8db323501d8b812d26d138e113f39755897b3cd00ff77f0f0b7a78, 0x55555555)
private def secpCur_s8 : ℕ × ℕ × ℕ := (0x7af9284f3e7479be8837c920ed49c9c526ae518628a9764d75fb9346ed10620e, 0x7ae96a2b657c07106e64479eac3434e99cf0497512f58995c1396c28719501ee, 0x0)

/-- Helper: cubic non-residuosity over `ZMod Secp256k1.p` from an evaluated `(p-1)/3` power. -/
private lemma secp256k1_not_cube_of_eval {a r : ℕ} (ha_pos : 0 < a) (ha_lt : a < Secp256k1.p)
    (heval : (r : ZMod Secp256k1.p) = (a : ZMod Secp256k1.p) ^ ((Secp256k1.p - 1) / 3))
    (hne1 : r ≠ 1) (hlt : r < Secp256k1.p) :
    ∀ u : ZMod Secp256k1.p, u ^ 3 ≠ (a : ZMod Secp256k1.p) := by
  intro u hu
  have hu0 : u ≠ 0 := by
    intro h0; subst h0
    simp only [zero_pow (by decide : 3 ≠ 0)] at hu
    have hd := Nat.le_of_dvd ha_pos ((ZMod.natCast_eq_zero_iff a Secp256k1.p).mp hu.symm)
    omega
  have h3div : 3 * ((Secp256k1.p - 1) / 3) = Secp256k1.p - 1 := by decide
  have h1 : (a : ZMod Secp256k1.p) ^ ((Secp256k1.p - 1) / 3) = 1 := by
    rw [← hu, ← pow_mul, h3div]
    exact ZMod.pow_card_sub_one_eq_one hu0
  rw [h1] at heval
  have hval := congrArg ZMod.val heval
  rw [ZMod.val_natCast_of_lt hlt, ZMod.val_one] at hval
  exact hne1 hval

/-- Kernel-verified cubic non-residuosity of `-1323` on Bitcoin `secp256k1`:
`c⁶ + 27 · 7² ≠ 0` for EVERY `c : ZMod Secp256k1.p`. -/
theorem secp256k1_shift_resultant_no_roots (c : ZMod Secp256k1.p) :
    c ^ 6 + 27 * (7 : ZMod Secp256k1.p) ^ 2 ≠ 0 := by
  let s0 : ℕ × ℕ × ℕ := ((Secp256k1.p - 1323) % Secp256k1.p, 1, (Secp256k1.p - 1) / 3)
  have h0 : ((s0.2.1 : ℕ) : ZMod Secp256k1.p) *
      ((s0.1 : ℕ) : ZMod Secp256k1.p) ^ s0.2.2 =
      ((Secp256k1.p - 1323 : ℕ) : ZMod Secp256k1.p) ^ ((Secp256k1.p - 1) / 3) := by
    dsimp [s0]; simp
  have h1 := powMod_chain_step (m := Secp256k1.p) (s1 := s0) (s2 := secpRes_s1) h0 (by decide)
  have h2 := powMod_chain_step (m := Secp256k1.p) (s1 := secpRes_s1) (s2 := secpRes_s2) h1 (by decide)
  have h3 := powMod_chain_step (m := Secp256k1.p) (s1 := secpRes_s2) (s2 := secpRes_s3) h2 (by decide)
  have h4 := powMod_chain_step (m := Secp256k1.p) (s1 := secpRes_s3) (s2 := secpRes_s4) h3 (by decide)
  have h5 := powMod_chain_step (m := Secp256k1.p) (s1 := secpRes_s4) (s2 := secpRes_s5) h4 (by decide)
  have h6 := powMod_chain_step (m := Secp256k1.p) (s1 := secpRes_s5) (s2 := secpRes_s6) h5 (by decide)
  have h7 := powMod_chain_step (m := Secp256k1.p) (s1 := secpRes_s6) (s2 := secpRes_s7) h6 (by decide)
  have h8 := powMod_chain_step (m := Secp256k1.p) (s1 := secpRes_s7) (s2 := secpRes_s8) h7 (by decide)
  have heval : (secpRes_s8.2.1 : ZMod Secp256k1.p) =
      ((Secp256k1.p - 1323 : ℕ) : ZMod Secp256k1.p) ^ ((Secp256k1.p - 1) / 3) := by
    simpa [secpRes_s8] using h8
  have hnot := secp256k1_not_cube_of_eval (a := Secp256k1.p - 1323) (r := secpRes_s8.2.1)
    (by decide) (by decide) heval (by decide) (by decide) (c ^ 2)
  have hcast : ((Secp256k1.p - 1323 : ℕ) : ZMod Secp256k1.p) = -(1323 : ZMod Secp256k1.p) := by
    rw [Nat.cast_sub (by decide : 1323 ≤ Secp256k1.p), ZMod.natCast_self, Nat.cast_ofNat, zero_sub]
  rw [hcast] at hnot
  intro hc
  apply hnot
  linear_combination hc

/-- Kernel-verified non-vanishing of `x³ + 7` on Bitcoin `secp256k1` (`0` 2-torsion in `𝔽_p`). -/
theorem secp256k1_cubic_ne_zero (x : ZMod Secp256k1.p) :
    x ^ 3 + (7 : ZMod Secp256k1.p) ≠ 0 := by
  let s0 : ℕ × ℕ × ℕ := ((Secp256k1.p - 7) % Secp256k1.p, 1, (Secp256k1.p - 1) / 3)
  have h0 : ((s0.2.1 : ℕ) : ZMod Secp256k1.p) *
      ((s0.1 : ℕ) : ZMod Secp256k1.p) ^ s0.2.2 =
      ((Secp256k1.p - 7 : ℕ) : ZMod Secp256k1.p) ^ ((Secp256k1.p - 1) / 3) := by
    dsimp [s0]; simp
  have h1 := powMod_chain_step (m := Secp256k1.p) (s1 := s0) (s2 := secpCur_s1) h0 (by decide)
  have h2 := powMod_chain_step (m := Secp256k1.p) (s1 := secpCur_s1) (s2 := secpCur_s2) h1 (by decide)
  have h3 := powMod_chain_step (m := Secp256k1.p) (s1 := secpCur_s2) (s2 := secpCur_s3) h2 (by decide)
  have h4 := powMod_chain_step (m := Secp256k1.p) (s1 := secpCur_s3) (s2 := secpCur_s4) h3 (by decide)
  have h5 := powMod_chain_step (m := Secp256k1.p) (s1 := secpCur_s4) (s2 := secpCur_s5) h4 (by decide)
  have h6 := powMod_chain_step (m := Secp256k1.p) (s1 := secpCur_s5) (s2 := secpCur_s6) h5 (by decide)
  have h7 := powMod_chain_step (m := Secp256k1.p) (s1 := secpCur_s6) (s2 := secpCur_s7) h6 (by decide)
  have h8 := powMod_chain_step (m := Secp256k1.p) (s1 := secpCur_s7) (s2 := secpCur_s8) h7 (by decide)
  have heval : (secpCur_s8.2.1 : ZMod Secp256k1.p) =
      ((Secp256k1.p - 7 : ℕ) : ZMod Secp256k1.p) ^ ((Secp256k1.p - 1) / 3) := by
    simpa [secpCur_s8] using h8
  have hnot := secp256k1_not_cube_of_eval (a := Secp256k1.p - 7) (r := secpCur_s8.2.1)
    (by decide) (by decide) heval (by decide) (by decide) x
  have hcast : ((Secp256k1.p - 7 : ℕ) : ZMod Secp256k1.p) = -(7 : ZMod Secp256k1.p) := by
    rw [Nat.cast_sub (by decide : 7 ≤ Secp256k1.p), ZMod.natCast_self, Nat.cast_ofNat, zero_sub]
  rw [hcast] at hnot
  intro hx
  exact hnot (by linear_combination hx)

/-- **Bitcoin `secp256k1` Global 2-Shift Smoothness Over Every Field `K` of Characteristic `Secp256k1.p`:**
Self-contained zero-`Track22`-import version matching `p521_2shift_globally_smooth`! -/
theorem secp256k1_2shift_globally_smooth
    {K : Type*} [Field K] [CharP K Secp256k1.p]
    {c : ZMod Secp256k1.p} (hc : c ≠ 0) :
    let φ : ZMod Secp256k1.p →+* K := ZMod.castHom (dvd_refl Secp256k1.p) K
    let cK : K := φ c
    (∀ x : K, ¬ (x ^ 3 + (0 : K) * x + (7 : K) = 0 ∧ (x + cK) ^ 3 + (0 : K) * (x + cK) + (7 : K) = 0)) ∧
    (∀ x : K, ¬ (x ^ 3 + (0 : K) * x + (7 : K) = 0 ∧ 3 * x ^ 2 + (0 : K) = 0)) := by
  intro φ cK
  have hφ_ne : ∀ z : ZMod Secp256k1.p, z ≠ 0 → φ z ≠ 0 := fun z hz h0 =>
    hz (φ.injective (h0.trans (map_zero φ).symm))
  constructor
  · intro x ⟨hx1, hx2⟩
    have hres_ne : c * ((c ^ 3 + 3 * (0 : ZMod Secp256k1.p) * c) ^ 2 +
        4 * (0 : ZMod Secp256k1.p) ^ 3 + 27 * (7 : ZMod Secp256k1.p) ^ 2) ≠ 0 := by
      refine mul_ne_zero hc fun h0 => secp256k1_shift_resultant_no_roots c ?_
      linear_combination h0
    have hK_ne : cK * ((cK ^ 3 + 3 * (0 : K) * cK) ^ 2 + 4 * (0 : K) ^ 3 + 27 * (7 : K) ^ 2) ≠ 0 := by
      have hmap : φ (c * ((c ^ 3 + 3 * (0 : ZMod Secp256k1.p) * c) ^ 2 +
          4 * (0 : ZMod Secp256k1.p) ^ 3 + 27 * (7 : ZMod Secp256k1.p) ^ 2)) =
          cK * ((cK ^ 3 + 3 * (0 : K) * cK) ^ 2 + 4 * (0 : K) ^ 3 + 27 * (7 : K) ^ 2) := by
        simp only [cK, map_mul, map_add, map_pow, map_zero, map_ofNat]
      rw [← hmap]; exact hφ_ne _ hres_ne
    have hbez := weierstrass_shift_bezout_universal x cK (0 : K) (7 : K)
    rw [hx1, hx2] at hbez
    exact hK_ne (by linear_combination hbez)
  · intro x ⟨hx1, hx2⟩
    have hdisc_ne : (1323 : ZMod Secp256k1.p) ≠ 0 := by
      intro h0
      have hd := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 1323 Secp256k1.p).mp
        (by exact_mod_cast h0))
      have hlt : 1323 < Secp256k1.p := by decide
      omega
    have hdiscK_ne : 4 * (0 : K) ^ 3 + 27 * (7 : K) ^ 2 ≠ 0 := by
      have hmap : φ (1323 : ZMod Secp256k1.p) = 4 * (0 : K) ^ 3 + 27 * (7 : K) ^ 2 := by
        rw [map_ofNat]; norm_num
      rw [← hmap]; exact hφ_ne _ hdisc_ne
    have hbez := weierstrass_disc_bezout_universal x (0 : K) (7 : K)
    rw [hx1, hx2, mul_zero, mul_zero, sub_zero] at hbez
    exact hdiscK_ne hbez

/-! ### 2.3 Arbitrary-Cardinality Shifted-Product Non-Squareness via `AdjoinRoot` -/

/-- A short Weierstrass cubic `X³ + a X + b` over `ZMod p` is **globally shift-smooth** if over
every field extension `K` of `ZMod p`, `H` has no repeated roots and `H(X)` and `H(X + c)` share
no common roots for every `c ≠ 0` in `ZMod p`. -/
def GloballyShiftSmooth {p : ℕ} [Fact p.Prime] (a b : ZMod p) : Prop :=
  ∀ (K : Type) [Field K] [CharP K p],
    let φ : ZMod p →+* K := ZMod.castHom (dvd_refl p) K
    (∀ c : ZMod p, c ≠ 0 → ∀ x : K,
      ¬ (x ^ 3 + φ a * x + φ b = 0 ∧ (x + φ c) ^ 3 + φ a * (x + φ c) + φ b = 0)) ∧
    (∀ x : K, ¬ (x ^ 3 + φ a * x + φ b = 0 ∧ 3 * x ^ 2 + φ a = 0))

theorem p521_globallyShiftSmooth :
    GloballyShiftSmooth (p := p521_p) (-3 : ZMod p521_p) (p521_b : ZMod p521_p) := by
  intro K _ _
  have hmap_a : ZMod.castHom (dvd_refl p521_p) K (-3 : ZMod p521_p) = (-3 : K) := by
    rw [map_neg, map_ofNat]
  refine ⟨fun c hc x => ?_, fun x => ?_⟩
  · rw [hmap_a]; exact (p521_2shift_globally_smooth (K := K) hc).1 x
  · rw [hmap_a]
    have h := (p521_2shift_globally_smooth (K := K) (c := 1) one_ne_zero).2 x
    exact h

theorem secp256k1_globallyShiftSmooth :
    GloballyShiftSmooth (p := Secp256k1.p) (0 : ZMod Secp256k1.p) (7 : ZMod Secp256k1.p) := by
  intro K _ _
  have hmap_a : ZMod.castHom (dvd_refl Secp256k1.p) K (0 : ZMod Secp256k1.p) = (0 : K) :=
    map_zero _
  have hmap_b : ZMod.castHom (dvd_refl Secp256k1.p) K (7 : ZMod Secp256k1.p) = (7 : K) :=
    map_ofNat _ 7
  refine ⟨fun c hc x => ?_, fun x => ?_⟩
  · rw [hmap_a, hmap_b]; exact (secp256k1_2shift_globally_smooth (K := K) hc).1 x
  · rw [hmap_a, hmap_b]
    exact (secp256k1_2shift_globally_smooth (K := K) (c := 1) one_ne_zero).2 x

/-- **Arbitrary-Cardinality Shifted-Cubic Product Non-Squareness (0-`AlgebraicClosure`, Pure `AdjoinRoot`):**
For ANY prime `p`, ANY globally shift-smooth cubic `X³ + a X + b` over `ZMod p`, and ANY **nonempty**
finite set of shifts `S : Finset (ZMod p)`, `P_S(X) = ∏_{s ∈ S} H(X + s)` is monic of degree
`3 * S.card` and **NEVER a square** in `(ZMod p)[X]`! -/
theorem shifted_cubic_finset_prod_not_isSquare {p : ℕ} [Fact p.Prime]
    {a b : ZMod p} (hsmooth : GloballyShiftSmooth a b)
    {S : Finset (ZMod p)} (hS : S.Nonempty) :
    let P : (ZMod p)[X] := ∏ s ∈ S, shiftedWeierstrassPoly a b s
    P.Monic ∧ P.natDegree = 3 * S.card ∧ ¬ IsSquare P := by
  intro P
  have hmon : P.Monic :=
    Polynomial.monic_prod_of_monic S _ fun s _ => (shiftedWeierstrassPoly_monic_deg a b s).1
  have hdeg : P.natDegree = 3 * S.card := by
    dsimp only [P]
    rw [Polynomial.natDegree_prod_of_monic S _ fun s _ => (shiftedWeierstrassPoly_monic_deg a b s).1]
    simp only [fun s => (shiftedWeierstrassPoly_monic_deg a b s).2, Finset.sum_const, smul_eq_mul,
      mul_comm]
  refine ⟨hmon, hdeg, ?_⟩
  rintro ⟨g, hg⟩
  obtain ⟨s₀, hs₀⟩ := hS
  let Hs₀ := shiftedWeierstrassPoly a b s₀
  have hHs₀_deg : 0 < Hs₀.degree := by
    rw [Polynomial.degree_eq_natDegree (shiftedWeierstrassPoly_monic_deg a b s₀).1.ne_zero,
      (shiftedWeierstrassPoly_monic_deg a b s₀).2]
    exact by decide
  obtain ⟨q, hq_irr, hq_dvd⟩ := Polynomial.exists_irreducible_of_degree_pos hHs₀_deg
  have : Fact (Irreducible q) := ⟨hq_irr⟩
  let K := AdjoinRoot q
  let ψ : ZMod p →+* K := AdjoinRoot.of q
  have hchar : CharP K p := by
    have hinj : Function.Injective ψ := ψ.injective
    exact (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
      (by rw [← map_natCast ψ, ZMod.natCast_self, map_zero])
  have hφ_eq : ZMod.castHom (dvd_refl p) K = ψ := Subsingleton.elim _ _
  let r : K := AdjoinRoot.root q
  have hHs₀_dvd_P : Hs₀ ∣ P := Finset.dvd_prod_of_mem _ hs₀
  have hq_dvd_P : q ∣ P := dvd_trans hq_dvd hHs₀_dvd_P
  have hq_dvd_g : q ∣ g := by
    rw [hg] at hq_dvd_P
    rcases hq_irr.prime.dvd_or_dvd hq_dvd_P with h | h <;> exact h
  have hr_Hs₀ : Polynomial.eval₂ ψ r Hs₀ = 0 := by
    rcases hq_dvd with ⟨u, hu⟩
    rw [hu, Polynomial.eval₂_mul, AdjoinRoot.eval₂_root, zero_mul]
  have hr_g : Polynomial.eval₂ ψ r g = 0 := by
    rcases hq_dvd_g with ⟨u, hu⟩
    rw [hu, Polynomial.eval₂_mul, AdjoinRoot.eval₂_root, zero_mul]
  have hderiv_zero : Polynomial.eval₂ ψ r P.derivative = 0 := by
    rw [hg, Polynomial.derivative_mul, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_mul, hr_g, zero_mul, mul_zero, add_zero]
  let Q : (ZMod p)[X] := ∏ s ∈ S.erase s₀, shiftedWeierstrassPoly a b s
  have hP_split : P = Hs₀ * Q := (Finset.mul_prod_erase S _ hs₀).symm
  have hprod_deriv : Polynomial.eval₂ ψ r P.derivative =
      Polynomial.eval₂ ψ r Hs₀.derivative * Polynomial.eval₂ ψ r Q := by
    rw [hP_split, Polynomial.derivative_mul, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_mul, hr_Hs₀, zero_mul, add_zero]
  rw [hderiv_zero] at hprod_deriv
  have heval_shift : ∀ s : ZMod p,
      Polynomial.eval₂ ψ r (shiftedWeierstrassPoly a b s) =
        (r + ψ s) ^ 3 + ψ a * (r + ψ s) + ψ b := fun s => by
    unfold shiftedWeierstrassPoly
    simp [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_C,
      Polynomial.eval₂_X]
  have hderiv_shift :
      Polynomial.eval₂ ψ r Hs₀.derivative = 3 * (r + ψ s₀) ^ 2 + ψ a := by
    have hd : Hs₀.derivative =
        3 * (Polynomial.X + Polynomial.C s₀) ^ 2 + Polynomial.C a := by
      dsimp only [Hs₀, shiftedWeierstrassPoly]
      rw [Polynomial.derivative_add, Polynomial.derivative_add, Polynomial.derivative_pow,
        Polynomial.derivative_C_mul, Polynomial.derivative_add, Polynomial.derivative_X,
        Polynomial.derivative_C, add_zero, mul_one, Polynomial.derivative_C, add_zero]
      simp only [Nat.cast_ofNat, map_ofNat, Nat.reduceSub, mul_one]
    rw [hd]
    simp [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_C,
      Polynomial.eval₂_X]
  have hroot0 : (r + ψ s₀) ^ 3 + ψ a * (r + ψ s₀) + ψ b = 0 := by
    simpa [Hs₀, heval_shift s₀] using hr_Hs₀
  rcases mul_eq_zero.mp hprod_deriv.symm with hd0 | hQ0
  · rw [hderiv_shift] at hd0
    have hsm := (hsmooth K).2 (r + ψ s₀)
    rw [hφ_eq] at hsm
    exact hsm ⟨hroot0, hd0⟩
  · dsimp only [Q] at hQ0
    change Polynomial.eval₂RingHom ψ r (∏ s ∈ S.erase s₀, shiftedWeierstrassPoly a b s) = 0 at hQ0
    rw [map_prod] at hQ0
    obtain ⟨s₁, hs₁_mem, hs₁_zero⟩ := Finset.prod_eq_zero_iff.mp hQ0
    rcases Finset.mem_erase.mp hs₁_mem with ⟨hs₁_ne, _⟩
    change Polynomial.eval₂ ψ r (shiftedWeierstrassPoly a b s₁) = 0 at hs₁_zero
    rw [heval_shift s₁] at hs₁_zero
    have hc_ne : s₁ - s₀ ≠ 0 := sub_ne_zero.mpr hs₁_ne
    have hshift_eq : (r + ψ s₀) + ψ (s₁ - s₀) = r + ψ s₁ := by
      rw [map_sub]; ring
    have hsm := (hsmooth K).1 (s₁ - s₀) hc_ne (r + ψ s₀)
    rw [hφ_eq, hshift_eq] at hsm
    exact hsm ⟨hroot0, hs₁_zero⟩

end Section2AlgebraAndIrreducibility

/-! ## Section 3: Block-Squaring Degree-2, Degree-3, & Constant-Degree-`d` Boolean Correlation -/

section Section3BlockSquaring

/-- Exact Boolean polynomial degree `≤ d` predicate on `(Fin m → Bool) → ZMod 2` via
iterated discrete derivatives (`HasBoolDegLe 0` = constant, `HasBoolDegLe 1` = affine, etc.). -/
def HasBoolDegLe {m : ℕ} : ℕ → ((Fin m → Bool) → ZMod 2) → Prop
  | 0, f => ∃ c : ZMod 2, ∀ x, f x = c
  | d + 1, f => ∀ h : Fin m → Bool,
      HasBoolDegLe d (fun x => f (fun i => xor (x i) (h i)) + f x)

lemma hasBoolDegLe_const {m : ℕ} (d : ℕ) (c : ZMod 2) :
    HasBoolDegLe (m := m) d (fun _ => c) := by
  induction d generalizing c with
  | zero => exact ⟨c, fun _ => rfl⟩
  | succ d ih =>
    intro h
    have h0 : (fun _ : Fin m → Bool => c + c) = (fun _ => 0) := by
      funext _; exact z2_add_self c
    rw [h0]
    exact ih 0

lemma hasBoolDegLe_succ {m d : ℕ} {f : (Fin m → Bool) → ZMod 2} (hf : HasBoolDegLe d f) :
    HasBoolDegLe (d + 1) f := by
  induction d generalizing f with
  | zero =>
    rcases hf with ⟨c, hc⟩
    intro h
    refine ⟨0, fun x => ?_⟩
    dsimp only
    rw [hc, hc, z2_add_self]
  | succ d ih =>
    intro h
    exact ih (hf h)

lemma hasBoolDegLe_mono {m d₁ d₂ : ℕ} (hle : d₁ ≤ d₂) {f : (Fin m → Bool) → ZMod 2}
    (hf : HasBoolDegLe d₁ f) : HasBoolDegLe d₂ f := by
  induction hle with
  | refl => exact hf
  | step _ ih => exact hasBoolDegLe_succ ih

lemma hasBoolDegLe_add {m d : ℕ} {f g : (Fin m → Bool) → ZMod 2}
    (hf : HasBoolDegLe d f) (hg : HasBoolDegLe d g) :
    HasBoolDegLe d (fun x => f x + g x) := by
  induction d generalizing f g with
  | zero =>
    rcases hf with ⟨c₁, hc₁⟩
    rcases hg with ⟨c₂, hc₂⟩
    exact ⟨c₁ + c₂, fun x => by dsimp only; rw [hc₁, hc₂]⟩
  | succ d ih =>
    intro h
    have heq : (fun x => (f (fun i => xor (x i) (h i)) + g (fun i => xor (x i) (h i))) +
        (f x + g x)) =
        (fun x => (f (fun i => xor (x i) (h i)) + f x) +
          (g (fun i => xor (x i) (h i)) + g x)) := by
      funext x; ring
    rw [heq]
    exact ih (hf h) (hg h)

lemma hasBoolDegLe_sum {m d : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → (Fin m → Bool) → ZMod 2) (hF : ∀ i ∈ s, HasBoolDegLe d (F i)) :
    HasBoolDegLe d (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using hasBoolDegLe_const (m := m) d 0
  | @insert a s ha ih =>
    have heq : (fun x => ∑ i ∈ insert a s, F i x) = fun x => F a x + ∑ i ∈ s, F i x := by
      funext x; exact Finset.sum_insert ha
    rw [heq]
    exact hasBoolDegLe_add (hF a (Finset.mem_insert_self a s))
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

lemma bitInner_xor_right {m : ℕ} (a x h : Fin m → Bool) :
    bitInner a (fun i => xor (x i) (h i)) = bitInner a x + bitInner a h := by
  unfold bitInner
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [boolToZ2_xor, mul_add]

lemma hasBoolDegLe_affine {m : ℕ} (a : Fin m → Bool) (b : ZMod 2) :
    HasBoolDegLe 1 (fun x => bitInner a x + b) := by
  intro h
  refine ⟨bitInner a h, fun x => ?_⟩
  dsimp only
  rw [bitInner_xor_right]
  have h1 : bitInner a x + bitInner a h + b + (bitInner a x + b) =
      (bitInner a x + bitInner a x) + (b + b) + bitInner a h := by ring
  rw [h1, z2_add_self, z2_add_self, zero_add, zero_add]

lemma hasBoolDegLe_mul_affine {m : ℕ} (a₁ a₂ : Fin m → Bool) (b₁ b₂ : ZMod 2) :
    HasBoolDegLe 2 (fun x => (bitInner a₁ x + b₁) * (bitInner a₂ x + b₂)) := by
  intro h
  have heq : (fun x => (bitInner a₁ (fun i => xor (x i) (h i)) + b₁) *
        (bitInner a₂ (fun i => xor (x i) (h i)) + b₂) +
        (bitInner a₁ x + b₁) * (bitInner a₂ x + b₂)) =
      fun x =>
        bitInner (fun i => (z2ToBool (bitInner a₂ h) && a₁ i) ^^ (z2ToBool (bitInner a₁ h) && a₂ i)) x +
        (bitInner a₁ h * bitInner a₂ h + bitInner a₁ h * b₂ + b₁ * bitInner a₂ h) := by
    funext x
    rw [bitInner_xor_right, bitInner_xor_right]
    have hlhs : (bitInner a₁ x + bitInner a₁ h + b₁) * (bitInner a₂ x + bitInner a₂ h + b₂) +
        (bitInner a₁ x + b₁) * (bitInner a₂ x + b₂) =
        bitInner a₂ h * bitInner a₁ x + bitInner a₁ h * bitInner a₂ x +
        (bitInner a₁ h * bitInner a₂ h + bitInner a₁ h * b₂ + b₁ * bitInner a₂ h) := by
      have hdup : (bitInner a₁ x + b₁) * (bitInner a₂ x + b₂) +
          (bitInner a₁ x + b₁) * (bitInner a₂ x + b₂) = 0 := z2_add_self _
      linear_combination hdup
    rw [hlhs]
    congr 1
    unfold bitInner
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [boolToZ2_xor, boolToZ2_and, boolToZ2_and, boolToZ2_z2ToBool, boolToZ2_z2ToBool]
    ring
  rw [heq]
  exact hasBoolDegLe_affine _ _

/-- Exact characterization of degree-`≤ 1` Boolean functions: affine functions `⟨a, x⟩ + b`. -/
theorem hasBoolDegLe_one_iff {m : ℕ} (f : (Fin m → Bool) → ZMod 2) :
    HasBoolDegLe 1 f ↔ ∃ (a : Fin m → Bool) (b : ZMod 2), ∀ x, f x = bitInner a x + b := by
  constructor
  · intro hf
    let z0 : Fin m → Bool := fun _ => false
    let b : ZMod 2 := f z0
    let e : Fin m → (Fin m → Bool) := fun i j => decide (j = i)
    let a : Fin m → Bool := fun i => z2ToBool (f (e i) + b)
    refine ⟨a, b, ?_⟩
    have hstep : ∀ (x : Fin m → Bool) (i : Fin m),
        f (fun j => xor (x j) (e i j)) + f x = boolToZ2 (a i) := fun x i => by
      obtain ⟨c, hc⟩ := hf (e i)
      have h1 := hc x
      have h2 := hc z0
      dsimp only at h1 h2
      have hz : (fun j => xor (z0 j) (e i j)) = e i := by
        funext j; simp [z0]
      rw [hz] at h2
      rw [h1, ← h2]
      simp [a, b, boolToZ2_z2ToBool]
    have hind : ∀ S : Finset (Fin m),
        f (fun j => decide (j ∈ S)) = (∑ i ∈ S, boolToZ2 (a i)) + b := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        simp [z0, b]
      | @insert k S hk ih =>
        have hxor : (fun j => decide (j ∈ insert k S)) =
            (fun j => xor (decide (j ∈ S)) (e k j)) := by
          funext j
          by_cases hjk : j = k
          · subst hjk; simp [e, hk]
          · simp [e, hjk]
        rw [hxor]
        have hs := hstep (fun j => decide (j ∈ S)) k
        rw [Finset.sum_insert hk]
        have hself : f (fun j => decide (j ∈ S)) + f (fun j => decide (j ∈ S)) = 0 := z2_add_self _
        linear_combination hs + ih - hself
    intro x
    let S : Finset (Fin m) := Finset.univ.filter (fun i => x i = true)
    have hx_eq : x = (fun j => decide (j ∈ S)) := by
      funext j; simp [S]
    rw [hx_eq, hind S]
    congr 1
    unfold bitInner
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => x i = true)]
    have hzero : (∑ i ∈ Finset.univ.filter (fun i => ¬ x i = true),
        boolToZ2 (a i) * boolToZ2 (decide (i ∈ S))) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hni : i ∉ S := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp [S, hi]
      simp [hni, boolToZ2]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hiS : i ∈ S := hi
    simp [hiS, boolToZ2]
  · rintro ⟨a, b, hab⟩
    have hf : f = fun x => bitInner a x + b := funext hab
    rw [hf]
    exact hasBoolDegLe_affine a b

/-! ### 3.1 Dyadic Block Split (`x = 2^r v + u`) & Exact Block-Difference Degree Drop -/

/-- Concatenate high `k` bits `v` and low `r` bits `u` into `Fin (k + r) → Bool`, representing
`2^r * bitDecode v + bitDecode u`. -/
def joinBits {k r : ℕ} (v : Fin k → Bool) (u : Fin r → Bool) : Fin (k + r) → Bool :=
  fun i =>
    if h : i.val < r then u ⟨i.val, h⟩
    else v ⟨i.val - r, by have := i.isLt; omega⟩

/-- Bijection between `(Fin k → Bool) × (Fin r → Bool)` and `Fin (k + r) → Bool`. -/
def joinBitsEquiv (k r : ℕ) : (Fin k → Bool) × (Fin r → Bool) ≃ (Fin (k + r) → Bool) where
  toFun p := joinBits p.1 p.2
  invFun x := (fun i => x ⟨i.val + r, by omega⟩, fun j => x ⟨j.val, by omega⟩)
  left_inv p := by
    refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · dsimp [joinBits]
      have h : ¬ (i.val + r < r) := by omega
      simp only [h, ↓reduceDIte]
      exact congrArg p.1 (Fin.ext (by dsimp; omega))
    · dsimp [joinBits]
      simp [j.isLt]
  right_inv x := by
    ext i
    dsimp [joinBits]
    by_cases h : i.val < r
    · simp only [h, ↓reduceDIte]
    · simp only [h, ↓reduceDIte]
      exact congrArg x (Fin.ext (by dsimp; omega))

lemma joinBits_xor {k r : ℕ} (v hv : Fin k → Bool) (u hu : Fin r → Bool) :
    joinBits (fun i => xor (v i) (hv i)) (fun j => xor (u j) (hu j)) =
      fun i => xor (joinBits v u i) (joinBits hv hu i) := by
  funext i
  dsimp [joinBits]
  split_ifs <;> rfl

lemma bitDecode_joinBits {k r : ℕ} (v : Fin k → Bool) (u : Fin r → Bool) :
    bitDecode (joinBits v u) = 2 ^ r * bitDecode v + bitDecode u := by
  unfold bitDecode
  let e : Fin r ⊕ Fin k ≃ Fin (k + r) :=
    { toFun := fun s => match s with
        | Sum.inl j => ⟨j.val, by omega⟩
        | Sum.inr i => ⟨i.val + r, by omega⟩
      invFun := fun l =>
        if h : l.val < r then Sum.inl ⟨l.val, h⟩
        else Sum.inr ⟨l.val - r, by omega⟩
      left_inv := fun s => by
        cases s with
        | inl j => simp [j.isLt]
        | inr i =>
          have h : ¬ (i.val + r < r) := by omega
          simp only [h, ↓reduceDIte]; congr 1; ext; dsimp; omega
      right_inv := fun l => by
        by_cases h : l.val < r
        · simp [h]
        · simp only [h, ↓reduceDIte]; ext; dsimp; omega }
  rw [← Fintype.sum_equiv e (fun s => if joinBits v u (e s) then 2 ^ (e s).val else 0)
      (fun l => if joinBits v u l then 2 ^ l.val else 0) (fun _ => rfl)]
  rw [Fintype.sum_sum_type, add_comm]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hnot : ¬ (i.val + r < r) := by omega
    have hsub : i.val + r - r = i.val := by omega
    simp only [e, Equiv.coe_fn_mk, joinBits, hnot, ↓reduceDIte, hsub]
    cases v i
    · simp
    · simp only [↓reduceIte, pow_add, mul_comm]
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp [e, joinBits, j.isLt]

/-- **Block-Difference Degree Drop (Arbitrary Degree `d`):**
If `q` has degree `≤ d + 1` on `k + r` bits, then for EVERY fixed low-block pair `(u, u')`,
`v ↦ q(v, u) + q(v, u')` has degree `≤ d` on `k` bits! -/
theorem hasBoolDegLe_block_diff {k r d : ℕ} {q : (Fin (k + r) → Bool) → ZMod 2}
    (hq : HasBoolDegLe (d + 1) q) (u u' : Fin r → Bool) :
    HasBoolDegLe d (fun v : Fin k → Bool => q (joinBits v u) + q (joinBits v u')) := by
  have hrestrict : ∀ (d : ℕ) (g : (Fin (k + r) → Bool) → ZMod 2),
      HasBoolDegLe d g → HasBoolDegLe d (fun v : Fin k → Bool => g (joinBits v u')) := by
    intro d
    induction d with
    | zero =>
      intro g ⟨c, hc⟩
      exact ⟨c, fun v => hc (joinBits v u')⟩
    | succ d ih =>
      intro g hg hv
      have hsub := ih (fun x => g (fun i => xor (x i) (joinBits hv (fun _ => false) i)) + g x)
        (hg (joinBits hv (fun _ => false)))
      have heq : (fun v : Fin k → Bool =>
          g (joinBits (fun i => xor (v i) (hv i)) u') + g (joinBits v u')) =
          (fun v : Fin k → Bool =>
            g (fun i => xor (joinBits v u' i) (joinBits hv (fun _ => false) i)) +
              g (joinBits v u')) := by
        funext v
        have hxor := joinBits_xor v hv u' (fun _ => false)
        simp only [Bool.xor_false] at hxor
        rw [hxor]
      rw [heq]
      exact hsub
  let h : Fin (k + r) → Bool := joinBits (fun _ => false) (fun j => xor (u' j) (u j))
  have hdiff := hrestrict d _ (hq h)
  have heq : (fun v : Fin k → Bool => q (joinBits v u) + q (joinBits v u')) =
      (fun v : Fin k → Bool => q (fun i => xor (joinBits v u' i) (h i)) + q (joinBits v u')) := by
    funext v
    have hxor : (fun i => xor (joinBits v u' i) (h i)) = joinBits v u := by
      dsimp only [h]
      rw [← joinBits_xor]
      congr 1
      · funext i; simp
      · funext j; cases u' j <;> cases u j <;> decide
    rw [hxor]
  rw [heq]
  exact hdiff

/-! ### 3.2 Unified Affine Shifted-Product Weil + Riesz–Lyapunov Engine -/

/-- **Unified Affine Shifted-Cubic Product Correlation Bound (`d = 1` Base Case):**
For ANY odd prime `p ≥ 3`, ANY `k ≥ 1` with `2^k < p`, ANY nonzero scaling `a_scale : ZMod p`,
ANY nonempty shift set `T : Finset (ZMod p)` whose product `P_T = ∏_{s ∈ T} H(X + s)` is monic
of degree `3 * T.card` and not a square, ANY affine Boolean function `q` (`HasBoolDegLe 1 q`),
and ANY prime-modulus `L¹` bound `L1_bound` on `walshRieszSum`:
`(2^k)⁻¹ |∑_v (∏_{s ∈ T} χ₂(H(a_scale * v + s))) (-1)^{q(v)}| ≤ 3 |T| √p · L1_bound · (2^k)⁻¹`. -/
theorem affine_shifted_cubic_prod_corr_le
    {p k : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    (a_c b_c a_scale : ZMod p) (ha_scale : a_scale ≠ 0)
    (T : Finset (ZMod p))
    (hP_mon : (∏ s ∈ T, shiftedWeierstrassPoly a_c b_c s).Monic)
    (hP_deg : (∏ s ∈ T, shiftedWeierstrassPoly a_c b_c s).natDegree = 3 * T.card)
    (hP_nsq : ¬ IsSquare (∏ s ∈ T, shiftedWeierstrassPoly a_c b_c s))
    {L1_bound : ℝ}
    (hL1 : ∀ mask : Fin k → Bool,
      ((p : ℝ)⁻¹) * ∑ ξ : Fin p, ‖walshRieszSum mask ((ξ.val : ℝ) / (p : ℝ))‖ ≤ L1_bound)
    (q : (Fin k → Bool) → ZMod 2) (hq : HasBoolDegLe 1 q) :
    ((2 ^ k : ℕ) : ℝ)⁻¹ *
      |∑ v : Fin k → Bool,
        (∏ s ∈ T, (quadraticChar (ZMod p)
          ((a_scale * (bitDecode v : ZMod p) + s) ^ 3 +
            a_c * (a_scale * (bitDecode v : ZMod p) + s) + b_c) : ℝ)) *
        z2SignR (q v)| ≤
      ((3 * T.card : ℕ) : ℝ) * Real.sqrt (p : ℝ) * L1_bound * ((2 ^ k : ℕ) : ℝ)⁻¹ := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero p := ⟨hp_pos.ne'⟩
  obtain ⟨mask, c₀, hq_aff⟩ := (hasBoolDegLe_one_iff q).mp hq
  let P : (ZMod p)[X] := ∏ s ∈ T, shiftedWeierstrassPoly a_c b_c s
  have hprod_eval : ∀ z : ZMod p,
      (∏ s ∈ T, (quadraticChar (ZMod p) ((z + s) ^ 3 + a_c * (z + s) + b_c) : ℝ)) =
      (quadraticChar (ZMod p) (P.eval z) : ℝ) := fun z => by
    have h1 : P.eval z = ∏ s ∈ T, ((z + s) ^ 3 + a_c * (z + s) + b_c) := by
      dsimp only [P]
      rw [Polynomial.eval_prod]
      refine Finset.prod_congr rfl fun s _ => ?_
      simp [shiftedWeierstrassPoly]
    rw [h1, map_prod]
    push_cast; rfl
  have hsign : ∀ v : Fin k → Bool, z2SignR (q v) = z2SignR c₀ * z2SignR (bitInner mask v) :=
    fun v => by rw [hq_aff v, z2SignR_add, mul_comm]
  have habs_pull :
      |∑ v : Fin k → Bool,
        (∏ s ∈ T, (quadraticChar (ZMod p)
          ((a_scale * (bitDecode v : ZMod p) + s) ^ 3 +
            a_c * (a_scale * (bitDecode v : ZMod p) + s) + b_c) : ℝ)) *
        z2SignR (q v)| =
      ‖∑ v : Fin k → Bool,
        (quadraticChar (ZMod p) (P.eval (a_scale * (bitDecode v : ZMod p))) : ℂ) *
        (z2SignR (bitInner mask v) : ℂ)‖ := by
    simp_rw [hprod_eval, hsign]
    have hfac : (∑ v : Fin k → Bool,
        (quadraticChar (ZMod p) (P.eval (a_scale * (bitDecode v : ZMod p))) : ℝ) *
          (z2SignR c₀ * z2SignR (bitInner mask v))) =
        z2SignR c₀ * ∑ v : Fin k → Bool,
          (quadraticChar (ZMod p) (P.eval (a_scale * (bitDecode v : ZMod p))) : ℝ) *
            z2SignR (bitInner mask v) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
    rw [hfac, abs_mul, abs_z2SignR, one_mul]
    rw [show (∑ v : Fin k → Bool,
        (quadraticChar (ZMod p) (P.eval (a_scale * (bitDecode v : ZMod p))) : ℂ) *
          (z2SignR (bitInner mask v) : ℂ)) =
        ((∑ v : Fin k → Bool,
          (quadraticChar (ZMod p) (P.eval (a_scale * (bitDecode v : ZMod p))) : ℝ) *
            z2SignR (bitInner mask v) : ℝ) : ℂ) by
      push_cast; rfl, Complex.norm_real, Real.norm_eq_abs]
  -- Fourier completion over ZMod p:
  have hfourier :
      (∑ v : Fin k → Bool,
        (quadraticChar (ZMod p) (P.eval (a_scale * (bitDecode v : ZMod p))) : ℂ) *
          (z2SignR (bitInner mask v) : ℂ)) =
      ((p : ℂ)⁻¹) * ∑ ξ : ZMod p,
        (∑ y : ZMod p, (quadraticChar (ZMod p) (P.eval (a_scale * y)) : ℂ) *
          (ZMod.stdAddChar (ξ * y) : ℂ)) *
        (∑ v : Fin k → Bool, (z2SignR (bitInner mask v) : ℂ) *
          (ZMod.stdAddChar ((-ξ) * (bitDecode v : ZMod p)) : ℂ)) := by
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pos.ne'
    have hinner_id : ∀ v : Fin k → Bool,
        (quadraticChar (ZMod p) (P.eval (a_scale * (bitDecode v : ZMod p))) : ℂ) =
        ((p : ℂ)⁻¹) * ∑ ξ : ZMod p, ∑ y : ZMod p,
          (quadraticChar (ZMod p) (P.eval (a_scale * y)) : ℂ) *
            (ZMod.stdAddChar (ξ * y) : ℂ) *
            (ZMod.stdAddChar ((-ξ) * (bitDecode v : ZMod p)) : ℂ) := fun v => by
      rw [Finset.sum_comm]
      have hsum_y : ∀ y : ZMod p,
          (∑ ξ : ZMod p, (quadraticChar (ZMod p) (P.eval (a_scale * y)) : ℂ) *
            (ZMod.stdAddChar (ξ * y) : ℂ) *
            (ZMod.stdAddChar ((-ξ) * (bitDecode v : ZMod p)) : ℂ)) =
          (quadraticChar (ZMod p) (P.eval (a_scale * y)) : ℂ) *
            if y - (bitDecode v : ZMod p) = 0 then (p : ℂ) else 0 := fun y => by
        have hcomb : ∀ ξ : ZMod p,
            (quadraticChar (ZMod p) (P.eval (a_scale * y)) : ℂ) *
              (ZMod.stdAddChar (ξ * y) : ℂ) *
              (ZMod.stdAddChar ((-ξ) * (bitDecode v : ZMod p)) : ℂ) =
            (quadraticChar (ZMod p) (P.eval (a_scale * y)) : ℂ) *
              (ZMod.stdAddChar ((y - (bitDecode v : ZMod p)) * ξ) : ℂ) := fun ξ => by
          rw [mul_assoc]
          congr 1
          rw [← AddChar.map_add_eq_mul]
          congr 1; ring
        simp_rw [hcomb, ← Finset.mul_sum, sum_stdAddChar_mul]
      simp_rw [hsum_y]
      rw [Finset.sum_eq_single (bitDecode v : ZMod p)]
      · simp only [sub_self, ↓reduceIte]
        field_simp [hp0]
      · intro y _ hne
        have hsub : y - (bitDecode v : ZMod p) ≠ 0 := sub_ne_zero.mpr hne
        simp [hsub]
      · intro habs; exact absurd (Finset.mem_univ _) habs
    conv_lhs =>
      arg 2; ext v
      rw [hinner_id v]
    have hpull : ∀ v : Fin k → Bool,
        ((p : ℂ)⁻¹ * ∑ ξ : ZMod p, ∑ y : ZMod p,
          (quadraticChar (ZMod p) (P.eval (a_scale * y)) : ℂ) *
            (ZMod.stdAddChar (ξ * y) : ℂ) *
            (ZMod.stdAddChar ((-ξ) * (bitDecode v : ZMod p)) : ℂ)) *
          (z2SignR (bitInner mask v) : ℂ) =
        (p : ℂ)⁻¹ * ∑ ξ : ZMod p,
          (∑ y : ZMod p,
            (quadraticChar (ZMod p) (P.eval (a_scale * y)) : ℂ) *
              (ZMod.stdAddChar (ξ * y) : ℂ)) *
          ((z2SignR (bitInner mask v) : ℂ) *
            (ZMod.stdAddChar ((-ξ) * (bitDecode v : ZMod p)) : ℂ)) := fun v => by
      rw [mul_assoc]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => by ring
    simp_rw [hpull]
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [← Finset.mul_sum]
  -- Bound the Weil factor for every `ξ : ZMod p` by `(3 * T.card) * √p`!
  have hweil : ∀ ξ : ZMod p,
      ‖∑ y : ZMod p, (quadraticChar (ZMod p) (P.eval (a_scale * y)) : ℂ) *
        (ZMod.stdAddChar (ξ * y) : ℂ)‖ ≤ ((3 * T.card : ℕ) : ℝ) * Real.sqrt (p : ℝ) := fun ξ => by
    have hchg : (∑ y : ZMod p, (quadraticChar (ZMod p) (P.eval (a_scale * y)) : ℂ) *
          (ZMod.stdAddChar (ξ * y) : ℂ)) =
        ∑ z : ZMod p, (quadraticChar (ZMod p) (P.eval z) : ℂ) *
          (ZMod.stdAddChar ((ξ * a_scale⁻¹) * z) : ℂ) := by
      refine Fintype.sum_equiv (Equiv.mulLeft₀ a_scale ha_scale) _ _ fun y => ?_
      simp only [Equiv.mulLeft₀_apply]
      congr 2
      rw [mul_assoc, inv_mul_cancel_left₀ ha_scale]
    rw [hchg]
    have hw := norm_sum_quadraticChar_eval_mul_stdAddChar_le hp3 hP_mon hP_nsq (ξ * a_scale⁻¹)
    rw [hP_deg] at hw
    refine hw.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    split_ifs
    · exact_mod_cast Nat.sub_le (3 * T.card) 1
    · exact le_rfl
  -- Identify the Walsh factor with `walshRieszSum mask ((-ξ).val / p)`!
  have hwalsh : ∀ ξ : ZMod p,
      (∑ v : Fin k → Bool, (z2SignR (bitInner mask v) : ℂ) *
        (ZMod.stdAddChar ((-ξ) * (bitDecode v : ZMod p)) : ℂ)) =
      walshRieszSum mask (((-ξ).val : ℝ) / (p : ℝ)) := fun ξ => by
    unfold walshRieszSum
    refine Finset.sum_congr rfl fun v _ => ?_
    congr 1
    have hmul : (bitDecode v : ℝ) * (((-ξ).val : ℝ) / (p : ℝ)) =
        (((((-ξ).val * bitDecode v : ℕ) : ℝ) / (p : ℝ))) := by push_cast; ring
    rw [hmul, eCircle_nat_eq_stdAddChar]
    congr 1
    simp
  -- Combine via triangle inequality and `hL1`!
  have hnorm_le :
      ‖∑ v : Fin k → Bool,
        (quadraticChar (ZMod p) (P.eval (a_scale * (bitDecode v : ZMod p))) : ℂ) *
          (z2SignR (bitInner mask v) : ℂ)‖ ≤
      ((3 * T.card : ℕ) : ℝ) * Real.sqrt (p : ℝ) * L1_bound := by
    rw [hfourier, norm_mul, norm_inv, Complex.norm_natCast]
    calc ((p : ℝ)⁻¹) *
          ‖∑ ξ : ZMod p,
            (∑ y : ZMod p, (quadraticChar (ZMod p) (P.eval (a_scale * y)) : ℂ) *
              (ZMod.stdAddChar (ξ * y) : ℂ)) *
            (∑ v : Fin k → Bool, (z2SignR (bitInner mask v) : ℂ) *
              (ZMod.stdAddChar ((-ξ) * (bitDecode v : ZMod p)) : ℂ))‖
        ≤ ((p : ℝ)⁻¹) * ∑ ξ : ZMod p,
            ‖∑ y : ZMod p, (quadraticChar (ZMod p) (P.eval (a_scale * y)) : ℂ) *
              (ZMod.stdAddChar (ξ * y) : ℂ)‖ *
            ‖walshRieszSum mask (((-ξ).val : ℝ) / (p : ℝ))‖ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun ξ _ => by
            rw [norm_mul, hwalsh ξ])
      _ ≤ ((p : ℝ)⁻¹) * ∑ ξ : ZMod p,
            (((3 * T.card : ℕ) : ℝ) * Real.sqrt (p : ℝ)) *
              ‖walshRieszSum mask (((-ξ).val : ℝ) / (p : ℝ))‖ := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ξ _ => ?_) (by positivity)
          exact mul_le_mul_of_nonneg_right (hweil ξ) (norm_nonneg _)
      _ = (((3 * T.card : ℕ) : ℝ) * Real.sqrt (p : ℝ)) *
            (((p : ℝ)⁻¹) * ∑ ξ : Fin p, ‖walshRieszSum mask ((ξ.val : ℝ) / (p : ℝ))‖) := by
          rw [← Finset.mul_sum, mul_left_comm]
          congr 2
          let eNeg : ZMod p ≃ Fin p :=
            { toFun := fun ξ => ⟨(-ξ).val, (-ξ).val_lt⟩
              invFun := fun t => -((t.val : ℕ) : ZMod p)
              left_inv := fun ξ => by simp
              right_inv := fun t => Fin.ext (by simp [ZMod.val_natCast_of_lt t.isLt]) }
          exact Fintype.sum_equiv eNeg _ _ (fun _ => rfl)
      _ ≤ ((3 * T.card : ℕ) : ℝ) * Real.sqrt (p : ℝ) * L1_bound :=
          mul_le_mul_of_nonneg_left (hL1 mask) (by positivity)
  rw [habs_pull]
  have h1 := mul_le_mul_of_nonneg_right hnorm_le (by positivity : (0 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ)⁻¹)
  linarith

/-! ### 3.3 One-Step Block-Squaring Cauchy–Schwarz Reduction & Universal Deg-2 / Deg-3 / Deg-`d` Theorems -/

/-- **One-Step Block-Squaring Cauchy–Schwarz Lemma:**
Splitting `x = (v, u) ∈ {0,1}^k × {0,1}^r`, squaring the average correlation separates the
`2^r` diagonal pairs (`≤ 2^{-r}`) from the off-diagonal pairs (`u ≠ u'`, bounded by `ε_off`). -/
theorem block_squaring_step {k r : ℕ}
    (F : (Fin (k + r) → Bool) → ℝ) (hF : ∀ x, |F x| ≤ 1)
    (q : (Fin (k + r) → Bool) → ZMod 2)
    {ε_off : ℝ} (hε : 0 ≤ ε_off)
    (hoff : ∀ u u' : Fin r → Bool, u ≠ u' →
      ((2 ^ k : ℕ) : ℝ)⁻¹ *
        |∑ v : Fin k → Bool,
          F (joinBits v u) * F (joinBits v u') *
            z2SignR (q (joinBits v u) + q (joinBits v u'))| ≤ ε_off) :
    (((2 ^ (k + r) : ℕ) : ℝ)⁻¹ *
      |∑ x : Fin (k + r) → Bool, F x * z2SignR (q x)|) ^ 2 ≤
      ((2 ^ r : ℕ) : ℝ)⁻¹ + ε_off := by
  have hsplit : (∑ x : Fin (k + r) → Bool, F x * z2SignR (q x)) =
      ∑ v : Fin k → Bool, ∑ u : Fin r → Bool, F (joinBits v u) * z2SignR (q (joinBits v u)) := by
    rw [← Fintype.sum_equiv (joinBitsEquiv k r)
      (fun p => F (joinBits p.1 p.2) * z2SignR (q (joinBits p.1 p.2)))
      (fun x => F x * z2SignR (q x)) (fun _ => rfl), Fintype.sum_prod_type]
  have hcs : (∑ x : Fin (k + r) → Bool, F x * z2SignR (q x)) ^ 2 ≤
      ((2 ^ k : ℕ) : ℝ) * ∑ v : Fin k → Bool,
        (∑ u : Fin r → Bool, F (joinBits v u) * z2SignR (q (joinBits v u))) ^ 2 := by
    rw [hsplit]
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun v : Fin k → Bool =>
        ∑ u : Fin r → Bool, F (joinBits v u) * z2SignR (q (joinBits v u)))
    simpa [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] using h
  have hexpand :
      (∑ v : Fin k → Bool,
        (∑ u : Fin r → Bool, F (joinBits v u) * z2SignR (q (joinBits v u))) ^ 2) =
      ∑ u : Fin r → Bool, ∑ u' : Fin r → Bool, ∑ v : Fin k → Bool,
        F (joinBits v u) * F (joinBits v u') * z2SignR (q (joinBits v u) + q (joinBits v u')) := by
    have h1 : ∀ v : Fin k → Bool,
        (∑ u : Fin r → Bool, F (joinBits v u) * z2SignR (q (joinBits v u))) ^ 2 =
        ∑ u : Fin r → Bool, ∑ u' : Fin r → Bool,
          F (joinBits v u) * F (joinBits v u') * z2SignR (q (joinBits v u) + q (joinBits v u')) :=
      fun v => by
        rw [sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ => ?_
        rw [z2SignR_add]; ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
  have hbound_pairs :
      (∑ u : Fin r → Bool, ∑ u' : Fin r → Bool,
        ∑ v : Fin k → Bool,
          F (joinBits v u) * F (joinBits v u') * z2SignR (q (joinBits v u) + q (joinBits v u'))) ≤
      ((2 ^ r : ℕ) : ℝ) * ((2 ^ k : ℕ) : ℝ) +
        ((2 ^ r : ℕ) : ℝ) * ((2 ^ r : ℕ) : ℝ) * (((2 ^ k : ℕ) : ℝ) * ε_off) := by
    have hpt : ∀ u u' : Fin r → Bool,
        (∑ v : Fin k → Bool,
          F (joinBits v u) * F (joinBits v u') * z2SignR (q (joinBits v u) + q (joinBits v u'))) ≤
        (if u = u' then ((2 ^ k : ℕ) : ℝ) else 0) + ((2 ^ k : ℕ) : ℝ) * ε_off := fun u u' => by
      by_cases hu : u = u'
      · subst hu
        simp only [↓reduceIte]
        have hdiag : (∑ v : Fin k → Bool,
            F (joinBits v u) * F (joinBits v u) * z2SignR (q (joinBits v u) + q (joinBits v u))) ≤
            ((2 ^ k : ℕ) : ℝ) := by
          calc (∑ v : Fin k → Bool,
                F (joinBits v u) * F (joinBits v u) * z2SignR (q (joinBits v u) + q (joinBits v u)))
              ≤ ∑ _v : Fin k → Bool, (1 : ℝ) := by
                refine Finset.sum_le_sum fun v _ => ?_
                rw [z2_add_self, z2SignR_zero, mul_one, ← sq]
                have hfv := hF (joinBits v u)
                rw [← sq_abs]
                nlinarith [abs_nonneg (F (joinBits v u))]
            _ = ((2 ^ k : ℕ) : ℝ) := by
                simp [Fintype.card_fin, Fintype.card_bool]
        have hnn : 0 ≤ ((2 ^ k : ℕ) : ℝ) * ε_off := by positivity
        linarith
      · simp only [hu, ↓reduceIte, zero_add]
        have ho := hoff u u' hu
        have hpos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
        have habs : |∑ v : Fin k → Bool,
            F (joinBits v u) * F (joinBits v u') * z2SignR (q (joinBits v u) + q (joinBits v u'))| ≤
            ((2 ^ k : ℕ) : ℝ) * ε_off := by
          have := mul_le_mul_of_nonneg_left ho hpos.le
          rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at this
        exact (le_abs_self _).trans habs
    calc (∑ u : Fin r → Bool, ∑ u' : Fin r → Bool,
            ∑ v : Fin k → Bool,
              F (joinBits v u) * F (joinBits v u') * z2SignR (q (joinBits v u) + q (joinBits v u')))
        ≤ ∑ u : Fin r → Bool, ∑ u' : Fin r → Bool,
            ((if u = u' then ((2 ^ k : ℕ) : ℝ) else 0) + ((2 ^ k : ℕ) : ℝ) * ε_off) :=
          Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun u' _ => hpt u u'
      _ = ((2 ^ r : ℕ) : ℝ) * ((2 ^ k : ℕ) : ℝ) +
            ((2 ^ r : ℕ) : ℝ) * ((2 ^ r : ℕ) : ℝ) * (((2 ^ k : ℕ) : ℝ) * ε_off) := by
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
            Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
          ring
  have h2kr : ((2 ^ (k + r) : ℕ) : ℝ) = ((2 ^ k : ℕ) : ℝ) * ((2 ^ r : ℕ) : ℝ) := by
    rw [pow_add, Nat.cast_mul]
  have h2k_ne : ((2 ^ k : ℕ) : ℝ) ≠ 0 := by positivity
  have h2r_ne : ((2 ^ r : ℕ) : ℝ) ≠ 0 := by positivity
  rw [mul_pow, sq_abs]
  calc (((2 ^ (k + r) : ℕ) : ℝ)⁻¹) ^ 2 * (∑ x : Fin (k + r) → Bool, F x * z2SignR (q x)) ^ 2
      ≤ (((2 ^ (k + r) : ℕ) : ℝ)⁻¹) ^ 2 *
          (((2 ^ k : ℕ) : ℝ) *
            (((2 ^ r : ℕ) : ℝ) * ((2 ^ k : ℕ) : ℝ) +
              ((2 ^ r : ℕ) : ℝ) * ((2 ^ r : ℕ) : ℝ) * (((2 ^ k : ℕ) : ℝ) * ε_off))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact hcs.trans (by rw [hexpand]; exact mul_le_mul_of_nonneg_left hbound_pairs (by positivity))
    _ = ((2 ^ r : ℕ) : ℝ)⁻¹ + ε_off := by
        rw [h2kr]; field_simp [h2k_ne, h2r_ne]

lemma abs_quadraticChar_le_one {p : ℕ} [Fact p.Prime] (x : ZMod p) :
    |(quadraticChar (ZMod p) x : ℝ)| ≤ 1 := by
  rw [quadraticChar_apply]
  unfold quadraticCharFun
  split_ifs <;> norm_num

lemma abs_prod_le_one {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ S, |f i| ≤ 1) : |∏ i ∈ S, f i| ≤ 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, abs_mul]
    have h1 : |f a| ≤ 1 := hf a (Finset.mem_insert_self a s)
    have h2 : |∏ i ∈ s, f i| ≤ 1 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    nlinarith [abs_nonneg (f a), abs_nonneg (∏ i ∈ s, f i)]

/-- **[A3.1b] Universal Block-Squaring Degree-2 Boolean Correlation Theorem (`p ≥ 5`, ALL `a, b`):**
Holds for EVERY prime `p ≥ 5`, EVERY short Weierstrass cubic `X³ + a X + b` (ZERO global
shift-smoothness hypothesis needed!), EVERY `k, r` with `2^r ≤ p`, and EVERY
degree-`≤ 2` Boolean polynomial `q`:
`(|E_x[χ₂(H(x)) (-1)^{q(x)}]|)² ≤ 2^{-r} + 6 √p · L1_bound · 2^{-k}`! -/
theorem deg2_block_squaring_corr_le
    {p k r : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (hrp : 2 ^ r ≤ p)
    (a_c b_c : ZMod p)
    {L1_bound : ℝ} (hL1_nn : 0 ≤ L1_bound)
    (hL1 : ∀ mask : Fin k → Bool,
      ((p : ℝ)⁻¹) * ∑ ξ : Fin p, ‖walshRieszSum mask ((ξ.val : ℝ) / (p : ℝ))‖ ≤ L1_bound)
    (q : (Fin (k + r) → Bool) → ZMod 2) (hq : HasBoolDegLe 2 q) :
    (((2 ^ (k + r) : ℕ) : ℝ)⁻¹ *
      |∑ x : Fin (k + r) → Bool,
        (quadraticChar (ZMod p) ((bitDecode x : ZMod p) ^ 3 + a_c * (bitDecode x : ZMod p) + b_c) : ℝ) *
        z2SignR (q x)|) ^ 2 ≤
      ((2 ^ r : ℕ) : ℝ)⁻¹ + 6 * Real.sqrt (p : ℝ) * L1_bound * ((2 ^ k : ℕ) : ℝ)⁻¹ := by
  have hp3 : 3 ≤ p := by omega
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) hd; omega
  have h2r_ne : ((2 ^ r : ℕ) : ZMod p) ≠ 0 := by
    rw [Nat.cast_pow, Nat.cast_ofNat]; exact pow_ne_zero r h2_ne
  refine block_squaring_step
    (F := fun x : Fin (k + r) → Bool =>
      (quadraticChar (ZMod p) ((bitDecode x : ZMod p) ^ 3 + a_c * (bitDecode x : ZMod p) + b_c) : ℝ))
    (fun x => abs_quadraticChar_le_one _)
    q (by positivity) ?_
  intro u u' hne
  have hu_ne_zmod : (bitDecode u : ZMod p) ≠ (bitDecode u' : ZMod p) := by
    intro heq
    have hlt1 : bitDecode u < p := lt_of_lt_of_le (bitDecode_lt u) hrp
    have hlt2 : bitDecode u' < p := lt_of_lt_of_le (bitDecode_lt u') hrp
    have hnat : bitDecode u = bitDecode u' := by
      have hv := congrArg ZMod.val heq
      rwa [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
    exact hne (bitDecode_injective r hnat)
  let c : ZMod p := (bitDecode u' : ZMod p) - (bitDecode u : ZMod p)
  have hc_ne : c ≠ 0 := sub_ne_zero.mpr hu_ne_zmod.symm
  let T : Finset (ZMod p) := {(bitDecode u : ZMod p), (bitDecode u' : ZMod p)}
  have hT_card : T.card = 2 := Finset.card_pair hu_ne_zmod
  have hPT_eq : (∏ s ∈ T, shiftedWeierstrassPoly a_c b_c s) =
      shiftedWeierstrassPoly a_c b_c (bitDecode u : ZMod p) *
        shiftedWeierstrassPoly a_c b_c (bitDecode u' : ZMod p) := by
    dsimp only [T]
    rw [Finset.prod_pair hu_ne_zmod]
  -- Reduce `shiftedWeierstrassPoly u * shiftedWeierstrassPoly u'` to `0` and `c` via `X ↦ X + u`!
  obtain ⟨h0c_mon, h0c_deg, h0c_nsq⟩ := weierstrass_cubic_shift_not_isSquare hp5 a_c b_c hc_ne
  have hcomp : ∀ s : ZMod p,
      (shiftedWeierstrassPoly a_c b_c s).comp (Polynomial.X + Polynomial.C (bitDecode u : ZMod p)) =
        shiftedWeierstrassPoly a_c b_c (s + (bitDecode u : ZMod p)) := fun s => by
    unfold shiftedWeierstrassPoly
    simp [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Polynomial.C_comp, add_assoc, add_comm]
  have hP_comp : (shiftedWeierstrassPoly a_c b_c 0 * shiftedWeierstrassPoly a_c b_c c).comp
      (Polynomial.X + Polynomial.C (bitDecode u : ZMod p)) =
      ∏ s ∈ T, shiftedWeierstrassPoly a_c b_c s := by
    rw [Polynomial.mul_comp, hcomp 0, hcomp c, zero_add, hPT_eq]
    have hcu : c + (bitDecode u : ZMod p) = (bitDecode u' : ZMod p) := by dsimp [c]; ring
    rw [hcu]
  have hP_mon : (∏ s ∈ T, shiftedWeierstrassPoly a_c b_c s).Monic := by
    rw [hPT_eq]
    exact (shiftedWeierstrassPoly_monic_deg a_c b_c _).1.mul (shiftedWeierstrassPoly_monic_deg a_c b_c _).1
  have hP_deg : (∏ s ∈ T, shiftedWeierstrassPoly a_c b_c s).natDegree = 3 * T.card := by
    rw [hPT_eq, hT_card,
      (shiftedWeierstrassPoly_monic_deg a_c b_c _).1.natDegree_mul
        (shiftedWeierstrassPoly_monic_deg a_c b_c _).1,
      (shiftedWeierstrassPoly_monic_deg a_c b_c _).2,
      (shiftedWeierstrassPoly_monic_deg a_c b_c _).2]
  have hP_nsq : ¬ IsSquare (∏ s ∈ T, shiftedWeierstrassPoly a_c b_c s) := by
    rintro ⟨g, hg⟩
    apply h0c_nsq
    refine ⟨g.comp (Polynomial.X - Polynomial.C (bitDecode u : ZMod p)), ?_⟩
    have hinv : (∏ s ∈ T, shiftedWeierstrassPoly a_c b_c s).comp
        (Polynomial.X - Polynomial.C (bitDecode u : ZMod p)) =
        shiftedWeierstrassPoly a_c b_c 0 * shiftedWeierstrassPoly a_c b_c c := by
      rw [← hP_comp, Polynomial.comp_assoc]
      have hX : (Polynomial.X + Polynomial.C (bitDecode u : ZMod p)).comp
          (Polynomial.X - Polynomial.C (bitDecode u : ZMod p)) = Polynomial.X := by
        simp [Polynomial.add_comp, Polynomial.X_comp]
      rw [hX, Polynomial.comp_X]
    rw [← hinv, hg, Polynomial.mul_comp]
  have hq_aff : HasBoolDegLe 1 (fun v : Fin k → Bool => q (joinBits v u) + q (joinBits v u')) :=
    hasBoolDegLe_block_diff hq u u'
  have hbase := affine_shifted_cubic_prod_corr_le hp3 a_c b_c ((2 ^ r : ℕ) : ZMod p) h2r_ne
    T hP_mon hP_deg hP_nsq hL1 _ hq_aff
  have hsum_eq :
      (∑ v : Fin k → Bool,
        (quadraticChar (ZMod p)
          ((bitDecode (joinBits v u) : ZMod p) ^ 3 + a_c * (bitDecode (joinBits v u) : ZMod p) + b_c) : ℝ) *
        (quadraticChar (ZMod p)
          ((bitDecode (joinBits v u') : ZMod p) ^ 3 + a_c * (bitDecode (joinBits v u') : ZMod p) + b_c) : ℝ) *
        z2SignR (q (joinBits v u) + q (joinBits v u'))) =
      ∑ v : Fin k → Bool,
        (∏ s ∈ T, (quadraticChar (ZMod p)
          ((((2 ^ r : ℕ) : ZMod p) * (bitDecode v : ZMod p) + s) ^ 3 +
            a_c * (((2 ^ r : ℕ) : ZMod p) * (bitDecode v : ZMod p) + s) + b_c) : ℝ)) *
        z2SignR (q (joinBits v u) + q (joinBits v u')) := by
    refine Finset.sum_congr rfl fun v _ => ?_
    congr 1
    dsimp only [T]
    rw [Finset.prod_pair hu_ne_zmod, bitDecode_joinBits, bitDecode_joinBits]
    simp only [Nat.cast_add, Nat.cast_mul]
  rw [hsum_eq]
  simpa [hT_card] using hbase

/-- Recursive correlation upper bound produced by `rs.length` nested block-squaring steps with
block widths `rs : List ℕ` above a base affine error `base`. -/
noncomputable def iterBlockBound (base : ℝ) : List ℕ → ℝ
  | [] => base
  | r :: rest => Real.sqrt (((2 ^ r : ℕ) : ℝ)⁻¹ + iterBlockBound base rest)

lemma iterBlockBound_nonneg {base : ℝ} (hb : 0 ≤ base) (rs : List ℕ) :
    0 ≤ iterBlockBound base rs := by
  cases rs with
  | nil => exact hb
  | cons _ _ => exact Real.sqrt_nonneg _

/-- **[A3.2 — GENERAL CONSTANT DEGREE `d`] Arbitrary-Degree Iterated Block-Squaring Correlation Theorem:**
On ANY globally shift-smooth cubic `X³ + a X + b` over `ZMod p` (including literal Bitcoin `secp256k1`
AND literal `NIST P-521`!), for ANY sequence of block widths `rs : List ℕ` (degree `d = rs.length + 1`),
ANY `k` with `2^k < p`, and ANY `R` with `2^(R + rs.sum) ≤ p` and shift set `S ⊆ [0, 2^R)`:
EVERY degree-`≤ rs.length + 1` Boolean polynomial `q` satisfies
`(|E_x[(∏_{s ∈ S} χ₂(H(2^R x + s))) (-1)^{q(x)}]|) ≤ iterBlockBound (3 |S| 2^{d-1} √p L1_bound / 2^k) rs`!
Zero shift collisions occur at any depth because dyadic blocks `[0, 2^R) + 2^R u` are pairwise disjoint in `[0, p)`! -/
theorem deg_d_block_squaring_corr_le
    {p k : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    {a_c b_c : ZMod p} (hsmooth : GloballyShiftSmooth a_c b_c)
    {L1_bound : ℝ} (hL1_nn : 0 ≤ L1_bound)
    (hL1 : ∀ mask : Fin k → Bool,
      ((p : ℝ)⁻¹) * ∑ ξ : Fin p, ‖walshRieszSum mask ((ξ.val : ℝ) / (p : ℝ))‖ ≤ L1_bound) :
    ∀ (rs : List ℕ) (R : ℕ) (S : Finset ℕ),
      S.Nonempty → (∀ s ∈ S, s < 2 ^ R) → 2 ^ (R + rs.sum) ≤ p →
      ∀ (q : (Fin (k + rs.sum) → Bool) → ZMod 2), HasBoolDegLe (rs.length + 1) q →
        ((2 ^ (k + rs.sum) : ℕ) : ℝ)⁻¹ *
          |∑ x : Fin (k + rs.sum) → Bool,
            (∏ s ∈ S, (quadraticChar (ZMod p)
              ((((2 ^ R : ℕ) : ZMod p) * (bitDecode x : ZMod p) + (s : ZMod p)) ^ 3 +
                a_c * (((2 ^ R : ℕ) : ZMod p) * (bitDecode x : ZMod p) + (s : ZMod p)) + b_c) : ℝ)) *
            z2SignR (q x)| ≤
          iterBlockBound
            (((3 * S.card * 2 ^ rs.length : ℕ) : ℝ) * Real.sqrt (p : ℝ) * L1_bound * ((2 ^ k : ℕ) : ℝ)⁻¹)
            rs := by
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) hd; omega
  intro rs
  induction rs with
  | nil =>
    intro R S hSne hSlt hRp q hq
    simp only [List.sum_nil, add_zero, List.length_nil, pow_zero, mul_one, iterBlockBound] at hRp hq ⊢
    let castZ : ℕ → ZMod p := fun s => (s : ZMod p)
    have hinj : Set.InjOn castZ (S : Set ℕ) := by
      intro s₁ hs₁ s₂ hs₂ heq
      have h1 : s₁ < p := lt_of_lt_of_le (hSlt s₁ hs₁) hRp
      have h2 : s₂ < p := lt_of_lt_of_le (hSlt s₂ hs₂) hRp
      have hv := congrArg ZMod.val heq
      dsimp only [castZ] at hv
      rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
    let T : Finset (ZMod p) := S.image castZ
    have hTne : T.Nonempty := hSne.image castZ
    have hTcard : T.card = S.card := Finset.card_image_of_injOn hinj
    obtain ⟨hP_mon, hP_deg, hP_nsq⟩ := shifted_cubic_finset_prod_not_isSquare hsmooth hTne
    have h2R_ne : ((2 ^ R : ℕ) : ZMod p) ≠ 0 := by
      rw [Nat.cast_pow, Nat.cast_ofNat]; exact pow_ne_zero R h2_ne
    have hbase := affine_shifted_cubic_prod_corr_le hp3 a_c b_c ((2 ^ R : ℕ) : ZMod p) h2R_ne
      T hP_mon hP_deg hP_nsq hL1 q hq
    have hrew : ∀ x : Fin k → Bool,
        (∏ s ∈ S, (quadraticChar (ZMod p)
          ((((2 ^ R : ℕ) : ZMod p) * (bitDecode x : ZMod p) + (s : ZMod p)) ^ 3 +
            a_c * (((2 ^ R : ℕ) : ZMod p) * (bitDecode x : ZMod p) + (s : ZMod p)) + b_c) : ℝ)) =
        ∏ s ∈ T, (quadraticChar (ZMod p)
          ((((2 ^ R : ℕ) : ZMod p) * (bitDecode x : ZMod p) + s) ^ 3 +
            a_c * (((2 ^ R : ℕ) : ZMod p) * (bitDecode x : ZMod p) + s) + b_c) : ℝ) := fun x =>
      (Finset.prod_image (f := fun z : ZMod p =>
        (quadraticChar (ZMod p)
          ((((2 ^ R : ℕ) : ZMod p) * (bitDecode x : ZMod p) + z) ^ 3 +
            a_c * (((2 ^ R : ℕ) : ZMod p) * (bitDecode x : ZMod p) + z) + b_c) : ℝ))
        (fun s₁ hs₁ s₂ hs₂ heq => hinj hs₁ hs₂ heq)).symm
    simp_rw [hrew]
    rw [hTcard] at hbase
    exact hbase
  | cons r rest ih =>
    intro R S hSne hSlt hRp q hq
    have hsum_eq : k + (r :: rest).sum = (k + rest.sum) + r := by
      simp [List.sum_cons]; omega
    let castFin : (Fin ((k + rest.sum) + r) → Bool) ≃ (Fin (k + (r :: rest).sum) → Bool) :=
      Equiv.arrowCongr (finCongr hsum_eq.symm) (Equiv.refl Bool)
    have hbit_cast : ∀ x : Fin ((k + rest.sum) + r) → Bool,
        bitDecode (castFin x) = bitDecode x := fun x => by
      unfold bitDecode
      refine Fintype.sum_equiv (finCongr hsum_eq) _ _ fun i => ?_
      rfl
    let q' : (Fin ((k + rest.sum) + r) → Bool) → ZMod 2 := fun x => q (castFin x)
    have hq' : HasBoolDegLe (rest.length + 1 + 1) q' := by
      have htrans : ∀ (d : ℕ) (f : (Fin (k + (r :: rest).sum) → Bool) → ZMod 2),
          HasBoolDegLe d f → HasBoolDegLe d (fun x => f (castFin x)) := by
        intro d
        induction d with
        | zero => intro f ⟨c, hc⟩; exact ⟨c, fun x => hc (castFin x)⟩
        | succ d ihd =>
          intro f hf h
          have heq : (fun x => f (castFin (fun i => xor (x i) (h i))) + f (castFin x)) =
              (fun x => f (fun j => xor (castFin x j) (castFin h j)) + f (castFin x)) := by
            funext x; congr 2
          rw [heq]
          exact ihd _ (hf (castFin h))
      exact htrans (rest.length + 1 + 1) q (by simpa [List.length_cons] using hq)
    let F : (Fin ((k + rest.sum) + r) → Bool) → ℝ := fun x =>
      ∏ s ∈ S, (quadraticChar (ZMod p)
        ((((2 ^ R : ℕ) : ZMod p) * (bitDecode x : ZMod p) + (s : ZMod p)) ^ 3 +
          a_c * (((2 ^ R : ℕ) : ZMod p) * (bitDecode x : ZMod p) + (s : ZMod p)) + b_c) : ℝ)
    have hF_le : ∀ x, |F x| ≤ 1 := fun x =>
      abs_prod_le_one S _ fun _ _ => abs_quadraticChar_le_one _
    let baseErr : ℝ :=
      ((3 * S.card * 2 ^ (r :: rest).length : ℕ) : ℝ) * Real.sqrt (p : ℝ) * L1_bound * ((2 ^ k : ℕ) : ℝ)⁻¹
    have hbase_nn : 0 ≤ baseErr := by positivity
    have hstep := block_squaring_step F hF_le q' (iterBlockBound_nonneg hbase_nn rest) ?_
    · have hsum_cast :
          (∑ x : Fin (k + (r :: rest).sum) → Bool,
            (∏ s ∈ S, (quadraticChar (ZMod p)
              ((((2 ^ R : ℕ) : ZMod p) * (bitDecode x : ZMod p) + (s : ZMod p)) ^ 3 +
                a_c * (((2 ^ R : ℕ) : ZMod p) * (bitDecode x : ZMod p) + (s : ZMod p)) + b_c) : ℝ)) *
            z2SignR (q x)) =
          ∑ x : Fin ((k + rest.sum) + r) → Bool, F x * z2SignR (q' x) := by
        refine (Fintype.sum_equiv castFin _ _ fun x => ?_).symm
        dsimp only [F, q']
        rw [hbit_cast x]
      rw [hsum_cast, hsum_eq]
      dsimp only [iterBlockBound]
      have hlhs_nn : 0 ≤ ((2 ^ ((k + rest.sum) + r) : ℕ) : ℝ)⁻¹ *
          |∑ x : Fin ((k + rest.sum) + r) → Bool, F x * z2SignR (q' x)| := by positivity
      exact Real.le_sqrt_of_sq_le hstep
    · intro u u' hne
      let S₁ : Finset ℕ := S.image (fun s => s + 2 ^ R * bitDecode u)
      let S₂ : Finset ℕ := S.image (fun s => s + 2 ^ R * bitDecode u')
      let S' : Finset ℕ := S₁ ∪ S₂
      have hdisj : Disjoint S₁ S₂ := by
        rw [Finset.disjoint_left]
        intro a ha₁ ha₂
        rcases Finset.mem_image.mp ha₁ with ⟨s₁, hs₁, rfl⟩
        rcases Finset.mem_image.mp ha₂ with ⟨s₂, hs₂, heq⟩
        have hlt1 : s₁ < 2 ^ R := hSlt s₁ hs₁
        have hlt2 : s₂ < 2 ^ R := hSlt s₂ hs₂
        have hdiv1 : (s₁ + 2 ^ R * bitDecode u) / 2 ^ R = bitDecode u := by
          rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlt1, zero_add]
        have hdiv2 : (s₂ + 2 ^ R * bitDecode u') / 2 ^ R = bitDecode u' := by
          rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlt2, zero_add]
        have hu_eq : bitDecode u = bitDecode u' := by rw [← hdiv1, ← heq, hdiv2]
        exact hne (bitDecode_injective r hu_eq)
      have hS'ne : S'.Nonempty := (hSne.image _).mono Finset.subset_union_left
      have hS'card : S'.card = 2 * S.card := by
        dsimp only [S', S₁, S₂]
        rw [Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ (fun a b h => by omega),
          Finset.card_image_of_injective _ (fun a b h => by omega)]
        omega
      have hS'lt : ∀ s' ∈ S', s' < 2 ^ (R + r) := by
        intro s' hs'
        rw [pow_add]
        rcases Finset.mem_union.mp hs' with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨s, hs, rfl⟩
          have hs_lt := hSlt s hs
          have hu_lt := bitDecode_lt u
          nlinarith
        · rcases Finset.mem_image.mp h2 with ⟨s, hs, rfl⟩
          have hs_lt := hSlt s hs
          have hu_lt := bitDecode_lt u'
          nlinarith
      have hR'p : 2 ^ ((R + r) + rest.sum) ≤ p := by
        have : (R + r) + rest.sum = R + (r :: rest).sum := by simp [List.sum_cons]; omega
        rwa [this]
      have hq_diff : HasBoolDegLe (rest.length + 1)
          (fun v : Fin (k + rest.sum) → Bool => q' (joinBits v u) + q' (joinBits v u')) :=
        hasBoolDegLe_block_diff hq' u u'
      have hih := ih (R + r) S' hS'ne hS'lt hR'p _ hq_diff
      have hprod_eq : ∀ v : Fin (k + rest.sum) → Bool,
          F (joinBits v u) * F (joinBits v u') =
          ∏ s' ∈ S', (quadraticChar (ZMod p)
            ((((2 ^ (R + r) : ℕ) : ZMod p) * (bitDecode v : ZMod p) + (s' : ZMod p)) ^ 3 +
              a_c * (((2 ^ (R + r) : ℕ) : ZMod p) * (bitDecode v : ZMod p) + (s' : ZMod p)) + b_c) : ℝ) := by
        intro v
        dsimp only [F, S']
        rw [Finset.prod_union hdisj]
        congr 1
        · dsimp only [S₁]
          rw [Finset.prod_image (fun a _ b _ h => by omega)]
          refine Finset.prod_congr rfl fun s _ => ?_
          rw [bitDecode_joinBits]
          have harg : ((2 ^ R : ℕ) : ZMod p) * ((2 ^ r * bitDecode v + bitDecode u : ℕ) : ZMod p) + (s : ZMod p) =
              ((2 ^ (R + r) : ℕ) : ZMod p) * (bitDecode v : ZMod p) + ((s + 2 ^ R * bitDecode u : ℕ) : ZMod p) := by
            simp only [Nat.cast_add, Nat.cast_mul, pow_add]; ring
          rw [harg]
        · dsimp only [S₂]
          rw [Finset.prod_image (fun a _ b _ h => by omega)]
          refine Finset.prod_congr rfl fun s _ => ?_
          rw [bitDecode_joinBits]
          have harg : ((2 ^ R : ℕ) : ZMod p) * ((2 ^ r * bitDecode v + bitDecode u' : ℕ) : ZMod p) + (s : ZMod p) =
              ((2 ^ (R + r) : ℕ) : ZMod p) * (bitDecode v : ZMod p) + ((s + 2 ^ R * bitDecode u' : ℕ) : ZMod p) := by
            simp only [Nat.cast_add, Nat.cast_mul, pow_add]; ring
          rw [harg]
      simp_rw [hprod_eq]
      have hcard_eq : 3 * S'.card * 2 ^ rest.length = 3 * S.card * 2 ^ (r :: rest).length := by
        rw [hS'card, List.length_cons, pow_succ]; ring
      simpa [baseErr, hcard_eq] using hih

/-- **[A3.2b] Explicit Degree-3 Two-Level Block-Squaring Correlation Theorem:**
Specialization of `deg_d_block_squaring_corr_le` to `rs = [r₁, r₂]` (`S = {0}`, `R = 0`):
on ANY globally shift-smooth cubic (`secp256k1` OR `NIST P-521`), for EVERY degree-`≤ 3` Boolean
polynomial `q` on `k + r₂ + r₁` bits (`2^k < p`, `2^{r₁ + r₂} ≤ p`):
`(|E_x[χ₂(H(x)) (-1)^{q(x)}]|)² ≤ 2^{-r₁} + √(2^{-r₂} + 12 √p · L1_bound · 2^{-k})`! -/
theorem deg3_block_squaring_corr_le
    {p k r₁ r₂ : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (hrp : 2 ^ (r₁ + r₂) ≤ p)
    {a_c b_c : ZMod p} (hsmooth : GloballyShiftSmooth a_c b_c)
    {L1_bound : ℝ} (hL1_nn : 0 ≤ L1_bound)
    (hL1 : ∀ mask : Fin k → Bool,
      ((p : ℝ)⁻¹) * ∑ ξ : Fin p, ‖walshRieszSum mask ((ξ.val : ℝ) / (p : ℝ))‖ ≤ L1_bound)
    (q : (Fin (k + (r₁ + r₂)) → Bool) → ZMod 2) (hq : HasBoolDegLe 3 q) :
    (((2 ^ (k + (r₁ + r₂)) : ℕ) : ℝ)⁻¹ *
      |∑ x : Fin (k + (r₁ + r₂)) → Bool,
        (quadraticChar (ZMod p) ((bitDecode x : ZMod p) ^ 3 + a_c * (bitDecode x : ZMod p) + b_c) : ℝ) *
        z2SignR (q x)|) ^ 2 ≤
      ((2 ^ r₁ : ℕ) : ℝ)⁻¹ +
        Real.sqrt (((2 ^ r₂ : ℕ) : ℝ)⁻¹ + 12 * Real.sqrt (p : ℝ) * L1_bound * ((2 ^ k : ℕ) : ℝ)⁻¹) := by
  have hsum : ([r₁, r₂] : List ℕ).sum = r₁ + r₂ := by simp
  have hksum : k + ([r₁, r₂] : List ℕ).sum = k + (r₁ + r₂) := by rw [hsum]
  have h0 : 0 + ([r₁, r₂] : List ℕ).sum = r₁ + r₂ := by simp
  have h := deg_d_block_squaring_corr_le hp3 hsmooth hL1_nn hL1 [r₁, r₂] 0 {0}
    (Finset.singleton_nonempty 0) (fun s hs => by simp at hs; subst hs; norm_num)
    (by rwa [h0]) (fun x => q (x ∘ finCongr hksum.symm)) ?_
  · have hrew :
        (∑ x : Fin (k + ([r₁, r₂] : List ℕ).sum) → Bool,
          (∏ s ∈ ({0} : Finset ℕ), (quadraticChar (ZMod p)
            ((((2 ^ 0 : ℕ) : ZMod p) * (bitDecode x : ZMod p) + (s : ZMod p)) ^ 3 +
              a_c * (((2 ^ 0 : ℕ) : ZMod p) * (bitDecode x : ZMod p) + (s : ZMod p)) + b_c) : ℝ)) *
          z2SignR (q (x ∘ finCongr hksum.symm))) =
        ∑ x : Fin (k + (r₁ + r₂)) → Bool,
          (quadraticChar (ZMod p) ((bitDecode x : ZMod p) ^ 3 + a_c * (bitDecode x : ZMod p) + b_c) : ℝ) *
          z2SignR (q x) := by
      let eqv : (Fin (k + ([r₁, r₂] : List ℕ).sum) → Bool) ≃ (Fin (k + (r₁ + r₂)) → Bool) :=
        Equiv.arrowCongr (finCongr hksum) (Equiv.refl Bool)
      refine Fintype.sum_equiv eqv _ _ fun x => ?_
      have hbd : bitDecode (eqv x) = bitDecode x := by
        unfold bitDecode
        refine (Fintype.sum_equiv (finCongr hksum) _ _ fun i => ?_).symm
        rfl
      have hqx : eqv x = x ∘ finCongr hksum.symm := rfl
      rw [hbd, hqx]
      simp
    rw [hrew, hsum] at h
    dsimp only [iterBlockBound] at h
    have h12 : ((3 * ({0} : Finset ℕ).card * 2 ^ ([r₁, r₂] : List ℕ).length : ℕ) : ℝ) = 12 := by
      norm_num
    rw [h12] at h
    have hnn : 0 ≤ ((2 ^ r₁ : ℕ) : ℝ)⁻¹ +
        Real.sqrt (((2 ^ r₂ : ℕ) : ℝ)⁻¹ + 12 * Real.sqrt (p : ℝ) * L1_bound * ((2 ^ k : ℕ) : ℝ)⁻¹) := by
      positivity
    calc (((2 ^ (k + (r₁ + r₂)) : ℕ) : ℝ)⁻¹ *
          |∑ x : Fin (k + (r₁ + r₂)) → Bool,
            (quadraticChar (ZMod p) ((bitDecode x : ZMod p) ^ 3 + a_c * (bitDecode x : ZMod p) + b_c) : ℝ) *
            z2SignR (q x)|) ^ 2
        ≤ (Real.sqrt (((2 ^ r₁ : ℕ) : ℝ)⁻¹ +
            Real.sqrt (((2 ^ r₂ : ℕ) : ℝ)⁻¹ + 12 * Real.sqrt (p : ℝ) * L1_bound * ((2 ^ k : ℕ) : ℝ)⁻¹))) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h 2
      _ = _ := Real.sq_sqrt hnn
  · have htrans : ∀ (d : ℕ) (f : (Fin (k + (r₁ + r₂)) → Bool) → ZMod 2),
        HasBoolDegLe d f → HasBoolDegLe d (fun x : Fin (k + ([r₁, r₂] : List ℕ).sum) → Bool =>
          f (x ∘ finCongr hksum.symm)) := by
      intro d
      induction d with
      | zero => intro f ⟨c, hc⟩; exact ⟨c, fun x => hc _⟩
      | succ d ihd =>
        intro f hf h
        exact ihd _ (hf (h ∘ finCongr hksum.symm))
    exact htrans 3 q hq

end Section3BlockSquaring

/-! ## Section 4: Literal Bitcoin `secp256k1` & `NIST P-521` Flagship Circuit Floors & Capstone -/

section Section4FlagshipFloors

/-! ### 4.1 Correlation-to-Size Lower Bounds (`MAJ ∘ Poly_d` & `THR_W ∘ Poly_d`) -/

/-- Sign map `Bool → {1, -1} ⊂ ℝ`: `true ↦ 1`, `false ↦ -1`. -/
def boolSign (b : Bool) : ℝ := if b then 1 else -1

/-- Integer sign map `ZMod 2 → {1, -1} ⊂ ℤ`: `0 ↦ 1`, `1 ↦ -1`. -/
def z2SignZ (a : ZMod 2) : ℤ := if a = 0 then 1 else -1

lemma z2SignZ_cast (a : ZMod 2) : (z2SignZ a : ℝ) = z2SignR a := by
  rcases z2_eq_zero_or_one a with rfl | rfl <;> norm_num [z2SignZ, z2SignR]

lemma boolSign_eq_one_or_neg_one (b : Bool) : boolSign b = 1 ∨ boolSign b = -1 := by
  cases b <;> simp [boolSign]

lemma abs_boolSign (b : Bool) : |boolSign b| = 1 := by
  cases b <;> norm_num [boolSign]

lemma boolSign_eq_z2SignR (b : Bool) : boolSign b = z2SignR (1 + boolToZ2 b) := by
  cases b
  · simp [boolSign, boolToZ2, z2SignR]
  · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    simp [boolSign, boolToZ2, h11, z2SignR]

/-- Boolean quadratic-residue indicator via `quadraticChar` (avoids `Fintype` existential search
on 256- and 521-bit prime fields!). -/
noncomputable def isQRBool {p : ℕ} [Fact p.Prime] (u : ZMod p) : Bool :=
  if quadraticChar (ZMod p) u = 1 then true else false

lemma isQRBool_eq_true_iff {p : ℕ} [Fact p.Prime] {u : ZMod p} (hu : u ≠ 0) :
    isQRBool u = true ↔ IsSquare u := by
  unfold isQRBool
  rw [quadraticChar_apply]
  unfold quadraticCharFun
  simp only [hu, ↓reduceIte]
  by_cases hsq : IsSquare u <;> simp [hsq]

lemma boolSign_isQRBool_eq_quadraticChar {p : ℕ} [Fact p.Prime] {u : ZMod p} (hu : u ≠ 0) :
    boolSign (isQRBool u) = (quadraticChar (ZMod p) u : ℝ) := by
  unfold isQRBool boolSign
  rw [quadraticChar_apply]
  unfold quadraticCharFun
  simp only [hu, ↓reduceIte]
  by_cases hsq : IsSquare u <;> simp [hsq]

/-- A `±1`-valued target `target : (Fin m → Bool) → ℝ` is computed by a weight-`≤ W` integer
linear threshold gate over degree-`≤ d` `GF(2)` polynomials (`THR_W ∘ Poly_d`). -/
def ComputedByIntThresholdOfPolyDeg {m : ℕ} (d W : ℕ) (target : (Fin m → Bool) → ℝ) : Prop :=
  ∃ (s : ℕ) (w : Fin s → ℤ) (polys : Fin s → (Fin m → Bool) → ZMod 2),
    (∀ i, HasBoolDegLe d (polys i)) ∧
    (∑ i : Fin s, (w i).natAbs) ≤ W ∧
    ∀ x : Fin m → Bool, 0 < target x * ∑ i : Fin s, (w i : ℝ) * z2SignR (polys i x)

/-- A `±1`-valued target is computed by an unweighted majority gate of fan-in `s` over
degree-`≤ d` `GF(2)` polynomials (`MAJ_s ∘ Poly_d`; negations are absorbed into `+ 1`). -/
def ComputedByMajOfPolyDeg {m : ℕ} (d s : ℕ) (target : (Fin m → Bool) → ℝ) : Prop :=
  ∃ (polys : Fin s → (Fin m → Bool) → ZMod 2),
    (∀ i, HasBoolDegLe d (polys i)) ∧
    ∀ x : Fin m → Bool, 0 < target x * ∑ i : Fin s, z2SignR (polys i x)

lemma computedByMajOfPolyDeg_imp_intThreshold {m d s : ℕ} {target : (Fin m → Bool) → ℝ}
    (h : ComputedByMajOfPolyDeg d s target) :
    ComputedByIntThresholdOfPolyDeg d s target := by
  rcases h with ⟨polys, hdeg, hpos⟩
  refine ⟨s, fun _ => 1, polys, hdeg, ?_, ?_⟩
  · simp
  · intro x
    simpa using hpos x

/-- **Correlation-to-Weight Lower Bound (`THR_W ∘ Poly_d`):**
If every degree-`≤ d` Boolean polynomial correlates with a `±1` target `target` by at most `ε`,
then any weight-`≤ W` integer threshold gate over degree-`≤ d` polynomials computing `target`
satisfies `1 ≤ W * ε`. -/
theorem intThreshold_polyDeg_ge_of_corr {m d W : ℕ} {target : (Fin m → Bool) → ℝ}
    (htarget : ∀ x, target x = 1 ∨ target x = -1)
    {ε : ℝ} (hε_nn : 0 ≤ ε)
    (hcorr : ∀ q : (Fin m → Bool) → ZMod 2, HasBoolDegLe d q →
      ((2 ^ m : ℕ) : ℝ)⁻¹ * |∑ x : Fin m → Bool, target x * z2SignR (q x)| ≤ ε)
    (hcomp : ComputedByIntThresholdOfPolyDeg d W target) :
    (1 : ℝ) ≤ (W : ℝ) * ε := by
  rcases hcomp with ⟨s, w, polys, hdeg, hW, hpos⟩
  have hge1 : ∀ x : Fin m → Bool,
      (1 : ℝ) ≤ target x * ∑ i : Fin s, (w i : ℝ) * z2SignR (polys i x) := fun x => by
    let tZ : ℤ := if target x = 1 then 1 else -1
    have htZ : (tZ : ℝ) = target x := by
      rcases htarget x with hx | hx
      · simp [tZ, hx]
      · dsimp only [tZ]; rw [hx]; norm_num
    let SZ : ℤ := tZ * ∑ i : Fin s, w i * z2SignZ (polys i x)
    have hSZ_cast : (SZ : ℝ) = target x * ∑ i : Fin s, (w i : ℝ) * z2SignR (polys i x) := by
      dsimp only [SZ]
      push_cast
      rw [htZ]
      congr 1
      refine Finset.sum_congr rfl fun i _ => by rw [z2SignZ_cast]
    have hSZ_pos : (0 : ℤ) < SZ := by
      have : ((0 : ℤ) : ℝ) < (SZ : ℝ) := by rw [Int.cast_zero, hSZ_cast]; exact hpos x
      exact Int.cast_lt.mp this
    have hSZ_ge : (1 : ℤ) ≤ SZ := by omega
    calc (1 : ℝ) = ((1 : ℤ) : ℝ) := by norm_num
      _ ≤ (SZ : ℝ) := Int.cast_le.mpr hSZ_ge
      _ = _ := hSZ_cast
  have h2m_pos : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
  have havg1 : (1 : ℝ) ≤ ((2 ^ m : ℕ) : ℝ)⁻¹ *
      ∑ x : Fin m → Bool, target x * ∑ i : Fin s, (w i : ℝ) * z2SignR (polys i x) := by
    calc (1 : ℝ) = ((2 ^ m : ℕ) : ℝ)⁻¹ * ∑ _x : Fin m → Bool, (1 : ℝ) := by
          simp [Fintype.card_fin, Fintype.card_bool]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hge1 x) (by positivity)
  have hswap : ((2 ^ m : ℕ) : ℝ)⁻¹ *
      ∑ x : Fin m → Bool, target x * ∑ i : Fin s, (w i : ℝ) * z2SignR (polys i x) =
      ∑ i : Fin s, (w i : ℝ) *
        (((2 ^ m : ℕ) : ℝ)⁻¹ * ∑ x : Fin m → Bool, target x * z2SignR (polys i x)) := by
    have h1 : ∀ x : Fin m → Bool,
        target x * ∑ i : Fin s, (w i : ℝ) * z2SignR (polys i x) =
        ∑ i : Fin s, (w i : ℝ) * (target x * z2SignR (polys i x)) := fun x => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    simp_rw [h1]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by
      rw [← Finset.mul_sum]; ring
  calc (1 : ℝ) ≤ ∑ i : Fin s, (w i : ℝ) *
        (((2 ^ m : ℕ) : ℝ)⁻¹ * ∑ x : Fin m → Bool, target x * z2SignR (polys i x)) := by
        rwa [← hswap]
    _ ≤ ∑ i : Fin s, ((w i).natAbs : ℝ) * ε := by
        refine Finset.sum_le_sum fun i _ => ?_
        have habs_w : |(w i : ℝ)| = ((w i).natAbs : ℝ) := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        have hci := hcorr (polys i) (hdeg i)
        calc (w i : ℝ) * (((2 ^ m : ℕ) : ℝ)⁻¹ * ∑ x : Fin m → Bool, target x * z2SignR (polys i x))
            ≤ |(w i : ℝ) * (((2 ^ m : ℕ) : ℝ)⁻¹ * ∑ x : Fin m → Bool, target x * z2SignR (polys i x))| :=
              le_abs_self _
          _ = |(w i : ℝ)| * (((2 ^ m : ℕ) : ℝ)⁻¹ * |∑ x : Fin m → Bool, target x * z2SignR (polys i x)|) := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((2 ^ m : ℕ) : ℝ)⁻¹)]
          _ ≤ ((w i).natAbs : ℝ) * ε := by
              rw [habs_w]
              exact mul_le_mul_of_nonneg_left hci (by positivity)
    _ = ((∑ i : Fin s, (w i).natAbs : ℕ) : ℝ) * ε := by
        rw [← Finset.sum_mul, Nat.cast_sum]
    _ ≤ (W : ℝ) * ε := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hW) hε_nn

/-- Strict integer lower bound: if every `deg ≤ d` correlation is `< N⁻¹`, then `W ≥ N + 1`. -/
theorem intThreshold_polyDeg_nat_ge {m d W N : ℕ} {target : (Fin m → Bool) → ℝ}
    (htarget : ∀ x, target x = 1 ∨ target x = -1)
    (hN : 0 < N)
    (hcorr : ∀ q : (Fin m → Bool) → ZMod 2, HasBoolDegLe d q →
      ((2 ^ m : ℕ) : ℝ)⁻¹ * |∑ x : Fin m → Bool, target x * z2SignR (q x)| < (N : ℝ)⁻¹)
    (hcomp : ComputedByIntThresholdOfPolyDeg d W target) :
    N + 1 ≤ W := by
  by_contra hlt
  have hWN : W ≤ N := by omega
  rcases hcomp with ⟨s, w, polys, hdeg, hW, hpos⟩
  have hcomp' : ComputedByIntThresholdOfPolyDeg d W target := ⟨s, w, polys, hdeg, hW, hpos⟩
  -- Wait: on the finite set `Fin s`, the max of correlations is strictly `< N⁻¹`!
  by_cases hs : s = 0
  · subst hs
    have hx := hpos (fun _ => false)
    simp at hx
  · have hne : (Finset.univ : Finset (Fin s)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hs⟩⟩
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ
      (fun i : Fin s => ((2 ^ m : ℕ) : ℝ)⁻¹ * |∑ x : Fin m → Bool, target x * z2SignR (polys i x)|)
      hne
    let ε₀ : ℝ := ((2 ^ m : ℕ) : ℝ)⁻¹ * |∑ x : Fin m → Bool, target x * z2SignR (polys i₀ x)|
    have hε₀_lt : ε₀ < (N : ℝ)⁻¹ := hcorr (polys i₀) (hdeg i₀)
    -- Apply the exact proof restricted to `polys` (bound every `i` by `ε₀`):
    have hge1 : ∀ x : Fin m → Bool,
        (1 : ℝ) ≤ target x * ∑ i : Fin s, (w i : ℝ) * z2SignR (polys i x) := fun x => by
      let tZ : ℤ := if target x = 1 then 1 else -1
      have htZ : (tZ : ℝ) = target x := by
        rcases htarget x with hx | hx
        · simp [tZ, hx]
        · dsimp only [tZ]; rw [hx]; norm_num
      let SZ : ℤ := tZ * ∑ i : Fin s, w i * z2SignZ (polys i x)
      have hSZ_cast : (SZ : ℝ) = target x * ∑ i : Fin s, (w i : ℝ) * z2SignR (polys i x) := by
        dsimp only [SZ]; push_cast; rw [htZ]
        congr 1; refine Finset.sum_congr rfl fun i _ => by rw [z2SignZ_cast]
      have hSZ_pos : (0 : ℤ) < SZ :=
        (Int.cast_lt (R := ℝ)).mp (by rw [Int.cast_zero, hSZ_cast]; exact hpos x)
      have hSZ_ge : (1 : ℤ) ≤ SZ := by omega
      calc (1 : ℝ) = ((1 : ℤ) : ℝ) := by norm_num
        _ ≤ (SZ : ℝ) := Int.cast_le.mpr hSZ_ge
        _ = _ := hSZ_cast
    have h2m_pos : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
    have h1le : (1 : ℝ) ≤ (W : ℝ) * ε₀ := by
      have havg1 : (1 : ℝ) ≤ ((2 ^ m : ℕ) : ℝ)⁻¹ *
          ∑ x : Fin m → Bool, target x * ∑ i : Fin s, (w i : ℝ) * z2SignR (polys i x) := by
        calc (1 : ℝ) = ((2 ^ m : ℕ) : ℝ)⁻¹ * ∑ _x : Fin m → Bool, (1 : ℝ) := by
              simp [Fintype.card_fin, Fintype.card_bool]
          _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hge1 x) (by positivity)
      have hswap : ((2 ^ m : ℕ) : ℝ)⁻¹ *
          ∑ x : Fin m → Bool, target x * ∑ i : Fin s, (w i : ℝ) * z2SignR (polys i x) =
          ∑ i : Fin s, (w i : ℝ) *
            (((2 ^ m : ℕ) : ℝ)⁻¹ * ∑ x : Fin m → Bool, target x * z2SignR (polys i x)) := by
        have h1 : ∀ x : Fin m → Bool,
            target x * ∑ i : Fin s, (w i : ℝ) * z2SignR (polys i x) =
            ∑ i : Fin s, (w i : ℝ) * (target x * z2SignR (polys i x)) := fun x => by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        simp_rw [h1]; rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum]; ring
      calc (1 : ℝ) ≤ ∑ i : Fin s, (w i : ℝ) *
            (((2 ^ m : ℕ) : ℝ)⁻¹ * ∑ x : Fin m → Bool, target x * z2SignR (polys i x)) := by
            rwa [← hswap]
        _ ≤ ∑ i : Fin s, ((w i).natAbs : ℝ) * ε₀ := by
            refine Finset.sum_le_sum fun i _ => ?_
            have habs_w : |(w i : ℝ)| = ((w i).natAbs : ℝ) := by
              rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
            calc (w i : ℝ) * (((2 ^ m : ℕ) : ℝ)⁻¹ * ∑ x : Fin m → Bool, target x * z2SignR (polys i x))
                ≤ |(w i : ℝ) * (((2 ^ m : ℕ) : ℝ)⁻¹ * ∑ x : Fin m → Bool, target x * z2SignR (polys i x))| :=
                  le_abs_self _
              _ = |(w i : ℝ)| * (((2 ^ m : ℕ) : ℝ)⁻¹ * |∑ x : Fin m → Bool, target x * z2SignR (polys i x)|) := by
                  rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((2 ^ m : ℕ) : ℝ)⁻¹)]
              _ ≤ ((w i).natAbs : ℝ) * ε₀ := by
                  rw [habs_w]; exact mul_le_mul_of_nonneg_left (hi₀ i (Finset.mem_univ i)) (by positivity)
        _ = ((∑ i : Fin s, (w i).natAbs : ℕ) : ℝ) * ε₀ := by
            rw [← Finset.sum_mul, Nat.cast_sum]
        _ ≤ (W : ℝ) * ε₀ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hW) (by positivity)
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hbound : (W : ℝ) * ε₀ < 1 := by
      calc (W : ℝ) * ε₀ ≤ (N : ℝ) * ε₀ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hWN) (by positivity)
        _ < (N : ℝ) * (N : ℝ)⁻¹ := mul_lt_mul_of_pos_left hε₀_lt hN_pos
        _ = 1 := mul_inv_cancel₀ hN_pos.ne'
    linarith

theorem majOfPolyDeg_nat_ge {m d s N : ℕ} {target : (Fin m → Bool) → ℝ}
    (htarget : ∀ x, target x = 1 ∨ target x = -1)
    (hN : 0 < N)
    (hcorr : ∀ q : (Fin m → Bool) → ZMod 2, HasBoolDegLe d q →
      ((2 ^ m : ℕ) : ℝ)⁻¹ * |∑ x : Fin m → Bool, target x * z2SignR (q x)| < (N : ℝ)⁻¹)
    (hcomp : ComputedByMajOfPolyDeg d s target) :
    N + 1 ≤ s :=
  intThreshold_polyDeg_nat_ge htarget hN hcorr (computedByMajOfPolyDeg_imp_intThreshold hcomp)

/-! ### 4.2 Concrete Helper-AND Gate Count & Structural Collapse on `Track25.MCCircuit` (`A3.3`) -/

/-- `true` iff wire index `w` is read by the left or right affine input of at least one AND gate
in `P : MCProgram m g`. Because gate `k` only accesses wires `< m + k`, gate `j`'s output wire
`m + j` is read iff some strictly later AND gate `k > j` consumes it (i.e., gate `j` is a
non-terminal "helper" AND gate rather than a terminal AND gate). -/
def mcWireReadByGate {m : ℕ} : {g : ℕ} → MCProgram m g → ℕ → Bool
  | 0, .nil, _ => false
  | k + 1, .snoc prev gate, w =>
      mcWireReadByGate prev w ||
      if h : w < m + k then
        gate.left.mask ⟨w, h⟩ || gate.right.mask ⟨w, h⟩
      else false

/-- Number of non-terminal ("helper") AND gates in `P : MCProgram m g` — i.e., AND gates whose
output wire feeds into at least one later AND gate. Terminal AND gates (feeding only into the
final XOR output) contribute `0` to this count and may be arbitrarily numerous! -/
def mcProgramHelperCount {m g : ℕ} (P : MCProgram m g) : ℕ :=
  (Finset.univ.filter fun j : Fin g => mcWireReadByGate P (m + j.val) = true).card

/-- Number of non-terminal ("helper") AND gates in an arbitrary-depth `Track25.MCCircuit`. -/
def mcCircuitHelperCount {m r : ℕ} (C : MCCircuit m r) : ℕ :=
  mcProgramHelperCount C.prog

/-- Predicate certifying that every gate in `Q : MCProgram m k` reads only primary inputs `< m`
and earlier gate wires `m + j` marked by `isHelper j = true`. -/
def ValidHelperMask {m : ℕ} (isHelper : ℕ → Bool) : {k : ℕ} → MCProgram m k → Prop
  | 0, .nil => True
  | k + 1, .snoc prev gate =>
      ValidHelperMask isHelper prev ∧
      ∀ j : Fin k,
        (gate.left.mask ⟨m + j.val, by omega⟩ = true ∨
         gate.right.mask ⟨m + j.val, by omega⟩ = true) →
        isHelper j.val = true

lemma validHelperMask_mono {m : ℕ} {isH₁ isH₂ : ℕ → Bool}
    (hmono : ∀ j, isH₁ j = true → isH₂ j = true) :
    ∀ {k : ℕ} (Q : MCProgram m k), ValidHelperMask isH₁ Q → ValidHelperMask isH₂ Q
  | 0, .nil, _ => trivial
  | _ + 1, .snoc prev _, h =>
      ⟨validHelperMask_mono hmono prev h.1, fun j hj => hmono j.val (h.2 j hj)⟩

lemma validHelperMask_of_wireReadByGate {m : ℕ} :
    ∀ {g : ℕ} (P : MCProgram m g), ValidHelperMask (fun j => mcWireReadByGate P (m + j)) P
  | 0, .nil => trivial
  | k + 1, .snoc prev gate => by
    refine ⟨?_, ?_⟩
    · refine validHelperMask_mono (fun j hj => ?_) prev (validHelperMask_of_wireReadByGate prev)
      simp [mcWireReadByGate, hj]
    · intro j hj
      have hlt : m + j.val < m + k := by omega
      simp only [mcWireReadByGate, hlt, ↓reduceDIte]
      rcases hj with hL | hR
      · simp [hL]
      · simp [hR]

/-- Affine subspace of `{0,1}^m` cut out by a list of `𝔽₂`-affine linear equations `⟨a, x⟩ + b = 0`. -/
def affSubspace {m : ℕ} (eqs : List ((Fin m → Bool) × ZMod 2)) : Finset (Fin m → Bool) :=
  Finset.univ.filter fun x => ∀ e ∈ eqs, bitInner e.1 x + e.2 = 0

lemma affSubspace_cons_subset {m : ℕ} (e : (Fin m → Bool) × ZMod 2)
    (eqs : List ((Fin m → Bool) × ZMod 2)) :
    affSubspace (e :: eqs) ⊆ affSubspace eqs := by
  intro x hx
  simp only [affSubspace, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons] at hx ⊢
  intro e' he'
  exact hx e' (Or.inr he')

/-- Exact halving of an affine subspace when appending a non-constant affine equation. -/
lemma card_affSubspace_cons {m : ℕ} (a : Fin m → Bool) (b : ZMod 2)
    (eqs : List ((Fin m → Bool) × ZMod 2))
    {x₀ x₁ : Fin m → Bool} (hx₀ : x₀ ∈ affSubspace eqs) (hx₁ : x₁ ∈ affSubspace eqs)
    (hne : bitInner a x₀ + b ≠ bitInner a x₁ + b) :
    2 * (affSubspace ((a, b) :: eqs)).card = (affSubspace eqs).card := by
  let d : Fin m → Bool := fun i => xor (x₀ i) (x₁ i)
  have hd_eqs : ∀ e ∈ eqs, bitInner e.1 d = 0 := fun e he => by
    have h0 : bitInner e.1 x₀ + e.2 = 0 :=
      (Finset.mem_filter.mp hx₀).2 e he
    have h1 : bitInner e.1 x₁ + e.2 = 0 :=
      (Finset.mem_filter.mp hx₁).2 e he
    have hd_eq : bitInner e.1 d = bitInner e.1 x₀ + bitInner e.1 x₁ := bitInner_xor_right e.1 x₀ x₁
    rw [hd_eq]
    have h2 : e.2 + e.2 = 0 := z2_add_self e.2
    linear_combination h0 + h1 - h2
  have hd_a : bitInner a d = 1 := by
    have hd_eq : bitInner a d = bitInner a x₀ + bitInner a x₁ := bitInner_xor_right a x₀ x₁
    rcases z2_eq_zero_or_one (bitInner a x₀ + b) with h0 | h0 <;>
    rcases z2_eq_zero_or_one (bitInner a x₁ + b) with h1 | h1
    · exact absurd (h0.trans h1.symm) hne
    · rw [hd_eq]; have hb : b + b = 0 := z2_add_self b; linear_combination h0 + h1 - hb
    · rw [hd_eq]; have hb : b + b = 0 := z2_add_self b; linear_combination h0 + h1 - hb
    · exact absurd (h0.trans h1.symm) hne
  let V0 : Finset (Fin m → Bool) := (affSubspace eqs).filter fun x => bitInner a x + b = 0
  let V1 : Finset (Fin m → Bool) := (affSubspace eqs).filter fun x => bitInner a x + b ≠ 0
  have hV0_eq : V0 = affSubspace ((a, b) :: eqs) := by
    ext x
    simp only [V0, affSubspace, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons]
    constructor
    · rintro ⟨h1, h2⟩ e (rfl | he)
      · exact h2
      · exact h1 e he
    · intro h
      exact ⟨fun e he => h e (Or.inr he), h (a, b) (Or.inl rfl)⟩
  have hpart : V0.card + V1.card = (affSubspace eqs).card := by
    dsimp only [V0, V1]
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    have h1 : ∀ x : Fin m → Bool,
        (if bitInner a x + b = 0 then (1 : ℕ) else 0) +
        (if bitInner a x + b ≠ 0 then (1 : ℕ) else 0) = 1 := fun x => by
      by_cases hx : bitInner a x + b = 0 <;> simp [hx]
    simp_rw [h1]
    simp
  have hcard_eq : V0.card = V1.card := by
    refine Finset.card_bij (fun x _ => fun i => xor (x i) (d i)) ?_ ?_ ?_
    · intro x hx
      simp only [V0, V1, affSubspace, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      refine ⟨fun e he => ?_, ?_⟩
      · rw [bitInner_xor_right, hd_eqs e he, add_zero]; exact hx.1 e he
      · rw [bitInner_xor_right, hd_a]
        have hsum : bitInner a x + 1 + b = (bitInner a x + b) + 1 := by ring
        rw [hsum, hx.2, zero_add]; decide
    · intro x₁ _ x₂ _ h
      funext i
      have hi : xor (x₁ i) (d i) = xor (x₂ i) (d i) := congrFun h i
      revert hi
      cases x₁ i <;> cases x₂ i <;> cases d i <;> decide
    · intro y hy
      refine ⟨fun i => xor (y i) (d i), ?_, ?_⟩
      · simp only [V0, V1, affSubspace, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        refine ⟨fun e he => ?_, ?_⟩
        · rw [bitInner_xor_right, hd_eqs e he, add_zero]; exact hy.1 e he
        · rw [bitInner_xor_right, hd_a]
          rcases z2_eq_zero_or_one (bitInner a y + b) with h0 | h1
          · exact absurd h0 hy.2
          · have hsum : bitInner a y + 1 + b = (bitInner a y + b) + 1 := by ring
            rw [hsum, h1]; decide
      · funext i; dsimp only; cases y i <;> cases d i <;> rfl
  rw [← hV0_eq]; omega

/-- Exact Fourier expansion of the indicator of `affSubspace eqs` into `2^{eqs.length}` affine characters. -/
lemma affSubspace_indicator_expand {m : ℕ} (eqs : List ((Fin m → Bool) × ZMod 2))
    (x : Fin m → Bool) :
    ((2 ^ eqs.length : ℕ) : ℝ) * (if x ∈ affSubspace eqs then (1 : ℝ) else 0) =
      ∑ c : Fin eqs.length → Bool,
        z2SignR (∑ i : Fin eqs.length,
          boolToZ2 (c i) * (bitInner (eqs.get i).1 x + (eqs.get i).2)) := by
  induction eqs with
  | nil =>
    have hx : x ∈ affSubspace ([] : List ((Fin m → Bool) × ZMod 2)) := by
      simp [affSubspace]
    simp [hx, z2SignR_zero]
  | cons e tl ih =>
    let eqv : (Bool × (Fin tl.length → Bool)) ≃ (Fin (e :: tl).length → Bool) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun c => (c 0, fun i => c i.succ)
        left_inv := fun ⟨b, f⟩ => by simp
        right_inv := fun c => by funext i; refine Fin.cases ?_ ?_ i <;> simp }
    have hrhs :
        (∑ c : Fin (e :: tl).length → Bool,
          z2SignR (∑ i : Fin (e :: tl).length,
            boolToZ2 (c i) * (bitInner ((e :: tl).get i).1 x + ((e :: tl).get i).2))) =
        (1 + z2SignR (bitInner e.1 x + e.2)) *
          ∑ c' : Fin tl.length → Bool,
            z2SignR (∑ i : Fin tl.length,
              boolToZ2 (c' i) * (bitInner (tl.get i).1 x + (tl.get i).2)) := by
      rw [← Fintype.sum_equiv eqv _ _ (fun _ => rfl), Fintype.sum_prod_type, Fintype.sum_bool]
      have hterm : ∀ (b : Bool) (c' : Fin tl.length → Bool),
          z2SignR (∑ i : Fin (e :: tl).length,
            boolToZ2 (eqv (b, c') i) * (bitInner ((e :: tl).get i).1 x + ((e :: tl).get i).2)) =
          z2SignR (boolToZ2 b * (bitInner e.1 x + e.2)) *
            z2SignR (∑ i : Fin tl.length,
              boolToZ2 (c' i) * (bitInner (tl.get i).1 x + (tl.get i).2)) := fun b c' => by
        rw [← z2SignR_add]
        congr 1
        exact Fin.sum_univ_succ (fun i : Fin (tl.length + 1) =>
          boolToZ2 (eqv (b, c') i) * (bitInner ((e :: tl).get i).1 x + ((e :: tl).get i).2))
      simp_rw [hterm]
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← add_mul]
      congr 1
      simp only [boolToZ2, one_mul, zero_mul, z2SignR_zero, add_comm]
    rw [hrhs, ← ih]
    have hmem : x ∈ affSubspace (e :: tl) ↔ bitInner e.1 x + e.2 = 0 ∧ x ∈ affSubspace tl := by
      simp only [affSubspace, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons]
      constructor
      · intro h; exact ⟨h e (Or.inl rfl), fun e' he' => h e' (Or.inr he')⟩
      · rintro ⟨h0, htl⟩ e' (rfl | he')
        · exact h0
        · exact htl e' he'
    rcases z2_eq_zero_or_one (bitInner e.1 x + e.2) with he0 | he1
    · have hiff : x ∈ affSubspace (e :: tl) ↔ x ∈ affSubspace tl := by
        rw [hmem]; exact and_iff_right he0
      simp only [hiff, he0, z2SignR_zero, List.length_cons, pow_succ, Nat.cast_mul, Nat.cast_ofNat]
      ring
    · have hnot : x ∉ affSubspace (e :: tl) := by
        rw [hmem]; rintro ⟨h0, _⟩; rw [he1] at h0; exact one_ne_zero h0
      have hsign : z2SignR (1 : ZMod 2) = -1 := by norm_num [z2SignR]
      simp [hnot, he1, hsign]

lemma card_filter_fin_succ (p : ℕ → Bool) (k : ℕ) :
    (Finset.univ.filter fun j : Fin (k + 1) => p j.val = true).card =
      (Finset.univ.filter fun j : Fin k => p j.val = true).card +
        if p k = true then 1 else 0 := by
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  rfl

/-- **Structural Helper-AND Collapse Theorem (`MCProgram`):**
In ANY straight-line `AND/XOR/1` program `Q : MCProgram m k` whose gate inputs satisfy
`ValidHelperMask isHelper Q`, fixing at most `h` affine equations (`eqs.length ≤ h`, where `h` is
the number of helper gates `j < k` with `isHelper j = true`) preserves exact codimension
`2^{eqs.length} * |V| = 2^m`, collapses EVERY primary input and EVERY helper gate to an affine
form (`HasBoolDegLe 1`) on `V = affSubspace eqs`, and collapses EVERY wire (including arbitrarily
many terminal AND gates!) to a degree-`≤ 2` polynomial (`HasBoolDegLe 2`) on `V`! -/
theorem mcProgram_helper_collapse {m : ℕ} (isHelper : ℕ → Bool) :
    ∀ {k : ℕ} (Q : MCProgram m k), ValidHelperMask isHelper Q →
      ∃ (eqs : List ((Fin m → Bool) × ZMod 2))
        (affWire : Fin (m + k) → (Fin m → Bool) → ZMod 2)
        (deg2Wire : Fin (m + k) → (Fin m → Bool) → ZMod 2),
        eqs.length ≤ (Finset.univ.filter fun j : Fin k => isHelper j.val = true).card ∧
        2 ^ eqs.length * (affSubspace eqs).card = 2 ^ m ∧
        (∀ w : Fin (m + k), w.val < m ∨ isHelper (w.val - m) = true →
          HasBoolDegLe 1 (affWire w) ∧
          ∀ x ∈ affSubspace eqs, boolToZ2 (Q.evalWires x w) = affWire w x) ∧
        (∀ w : Fin (m + k),
          HasBoolDegLe 2 (deg2Wire w) ∧
          ∀ x ∈ affSubspace eqs, boolToZ2 (Q.evalWires x w) = deg2Wire w x)
  | 0, .nil, _ => by
    let wireF : Fin (m + 0) → (Fin m → Bool) → ZMod 2 := fun w x =>
      bitInner (fun i : Fin m => decide (i = Fin.cast (Nat.add_zero m) w)) x + 0
    have hwire_eval : ∀ (w : Fin (m + 0)) (x : Fin m → Bool),
        boolToZ2 (MCProgram.nil.evalWires x w) = wireF w x := fun w x => by
      dsimp only [wireF, MCProgram.evalWires, bitInner]
      have hz0 : ∀ z : ZMod 2, z + 0 = z := add_zero
      rw [hz0, Finset.sum_eq_single (Fin.cast (Nat.add_zero m) w)]
      · simp [boolToZ2]
      · intro i _ hne
        have hdec : decide (i = Fin.cast (Nat.add_zero m) w) = false := decide_eq_false hne
        rw [hdec]; simp [boolToZ2]
      · intro habs; exact absurd (Finset.mem_univ _) habs
    have hcard : (affSubspace ([] : List ((Fin m → Bool) × ZMod 2))).card = 2 ^ m := by
      have : affSubspace ([] : List ((Fin m → Bool) × ZMod 2)) = Finset.univ := by
        ext x; simp [affSubspace]
      rw [this, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    refine ⟨[], wireF, wireF, by simp, by simp [hcard], ?_, ?_⟩
    · intro w _
      exact ⟨hasBoolDegLe_affine _ 0, fun x _ => hwire_eval w x⟩
    · intro w
      exact ⟨hasBoolDegLe_succ (hasBoolDegLe_affine _ 0), fun x _ => hwire_eval w x⟩
  | k + 1, .snoc prev gate, ⟨hprev_mask, hgate_mask⟩ => by
    obtain ⟨eqs, affPrev, deg2Prev, hlen, hcard, haff, hdeg2⟩ :=
      mcProgram_helper_collapse isHelper prev hprev_mask
    -- Both affine inputs `gate.left` and `gate.right` collapse to affine functions `fL`, `fR` on `affSubspace eqs`!
    let S_L : Finset (Fin (m + k)) := Finset.univ.filter fun w => gate.left.mask w = true
    let S_R : Finset (Fin (m + k)) := Finset.univ.filter fun w => gate.right.mask w = true
    let fL : (Fin m → Bool) → ZMod 2 := fun x =>
      boolToZ2 gate.left.const + ∑ w ∈ S_L, affPrev w x
    let fR : (Fin m → Bool) → ZMod 2 := fun x =>
      boolToZ2 gate.right.const + ∑ w ∈ S_R, affPrev w x
    have hL_valid : ∀ w ∈ S_L, w.val < m ∨ isHelper (w.val - m) = true := fun w hw => by
      have hmask : gate.left.mask w = true := (Finset.mem_filter.mp hw).2
      by_cases hlt : w.val < m
      · exact Or.inl hlt
      · right
        let j : Fin k := ⟨w.val - m, by omega⟩
        have hw_eq : (⟨m + j.val, by omega⟩ : Fin (m + k)) = w := Fin.ext (by dsimp [j]; omega)
        rw [← hw_eq] at hmask
        exact hgate_mask j (Or.inl hmask)
    have hR_valid : ∀ w ∈ S_R, w.val < m ∨ isHelper (w.val - m) = true := fun w hw => by
      have hmask : gate.right.mask w = true := (Finset.mem_filter.mp hw).2
      by_cases hlt : w.val < m
      · exact Or.inl hlt
      · right
        let j : Fin k := ⟨w.val - m, by omega⟩
        have hw_eq : (⟨m + j.val, by omega⟩ : Fin (m + k)) = w := Fin.ext (by dsimp [j]; omega)
        rw [← hw_eq] at hmask
        exact hgate_mask j (Or.inr hmask)
    have hfL_deg1 : HasBoolDegLe 1 fL :=
      hasBoolDegLe_add (hasBoolDegLe_const 1 _)
        (hasBoolDegLe_sum S_L affPrev fun w hw => (haff w (hL_valid w hw)).1)
    have hfR_deg1 : HasBoolDegLe 1 fR :=
      hasBoolDegLe_add (hasBoolDegLe_const 1 _)
        (hasBoolDegLe_sum S_R affPrev fun w hw => (haff w (hR_valid w hw)).1)
    have hfL_eval : ∀ x ∈ affSubspace eqs,
        boolToZ2 (gate.left.eval (prev.evalWires x)) = fL x := fun x hx => by
      rw [mcAffine_eval_z2]
      dsimp only [fL]
      congr 1
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun w => gate.left.mask w = true)]
      have h0 : ∑ w ∈ Finset.univ.filter (fun w => ¬ gate.left.mask w = true),
          boolToZ2 (gate.left.mask w) * boolToZ2 (prev.evalWires x w) = 0 := by
        refine Finset.sum_eq_zero fun w hw => ?_
        have hfalse : gate.left.mask w = false :=
          Bool.eq_false_iff.mpr (Finset.mem_filter.mp hw).2
        simp [hfalse, boolToZ2]
      rw [h0, add_zero]
      refine Finset.sum_congr rfl fun w hw => ?_
      have htrue : gate.left.mask w = true := (Finset.mem_filter.mp hw).2
      rw [htrue, (haff w (hL_valid w hw)).2 x hx]
      simp [boolToZ2]
    have hfR_eval : ∀ x ∈ affSubspace eqs,
        boolToZ2 (gate.right.eval (prev.evalWires x)) = fR x := fun x hx => by
      rw [mcAffine_eval_z2]
      dsimp only [fR]
      congr 1
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun w => gate.right.mask w = true)]
      have h0 : ∑ w ∈ Finset.univ.filter (fun w => ¬ gate.right.mask w = true),
          boolToZ2 (gate.right.mask w) * boolToZ2 (prev.evalWires x w) = 0 := by
        refine Finset.sum_eq_zero fun w hw => ?_
        have hfalse : gate.right.mask w = false :=
          Bool.eq_false_iff.mpr (Finset.mem_filter.mp hw).2
        simp [hfalse, boolToZ2]
      rw [h0, add_zero]
      refine Finset.sum_congr rfl fun w hw => ?_
      have htrue : gate.right.mask w = true := (Finset.mem_filter.mp hw).2
      rw [htrue, (haff w (hR_valid w hw)).2 x hx]
      simp [boolToZ2]
    obtain ⟨aL, bL, haL⟩ := (hasBoolDegLe_one_iff fL).mp hfL_deg1
    obtain ⟨aR, bR, haR⟩ := (hasBoolDegLe_one_iff fR).mp hfR_deg1
    have hprod_deg2 : HasBoolDegLe 2 (fun x => fL x * fR x) := by
      have heq : (fun x => fL x * fR x) =
          fun x => (bitInner aL x + bL) * (bitInner aR x + bR) := funext fun x => by
        rw [haL x, haR x]
      rw [heq]
      exact hasBoolDegLe_mul_affine aL aR bL bR
    -- Helper lemma for evaluating `.snoc prev gate` wires:
    have heval_lt : ∀ (x : Fin m → Bool) (w : Fin (m + (k + 1))) (hw : w.val < m + k),
        (MCProgram.snoc prev gate).evalWires x w = prev.evalWires x ⟨w.val, hw⟩ := fun x w hw => by
      have hw_eq : w = Fin.castSucc ⟨w.val, hw⟩ := Fin.ext rfl
      conv_lhs => rw [hw_eq]
      exact Fin.snoc_castSucc (α := fun _ => Bool)
        (gate.left.eval (prev.evalWires x) && gate.right.eval (prev.evalWires x))
        (prev.evalWires x) ⟨w.val, hw⟩
    have heval_last : ∀ (x : Fin m → Bool) (w : Fin (m + (k + 1))) (hw : ¬ w.val < m + k),
        boolToZ2 ((MCProgram.snoc prev gate).evalWires x w) =
          boolToZ2 (gate.left.eval (prev.evalWires x)) *
          boolToZ2 (gate.right.eval (prev.evalWires x)) := fun x w hw => by
      have hw_eq : w = Fin.last (m + k) := Fin.ext (by have := w.isLt; dsimp [Fin.last]; omega)
      rw [hw_eq]
      change boolToZ2 (Fin.snoc (α := fun _ => Bool) (prev.evalWires x)
        (gate.left.eval (prev.evalWires x) && gate.right.eval (prev.evalWires x)) (Fin.last (m + k))) = _
      rw [Fin.snoc_last, boolToZ2_and]
    have hcount := card_filter_fin_succ isHelper k
    by_cases hisH : isHelper k = true
    · -- Helper gate `k`: either `fL` is non-constant on `V` (cut by 1 equation so `fL = 0`),
      -- or `fL` is constant `c` on `V` (keep `eqs`, output = `c * fR` which is affine!).
      by_cases hnc : ∃ x₀ ∈ affSubspace eqs, ∃ x₁ ∈ affSubspace eqs, fL x₀ ≠ fL x₁
      · rcases hnc with ⟨x₀, hx₀, x₁, hx₁, hne⟩
        let eqs' : List ((Fin m → Bool) × ZMod 2) := (aL, bL) :: eqs
        have hsub : affSubspace eqs' ⊆ affSubspace eqs := affSubspace_cons_subset (aL, bL) eqs
        have hhalf : 2 * (affSubspace eqs').card = (affSubspace eqs).card :=
          card_affSubspace_cons aL bL eqs hx₀ hx₁ (by rwa [← haL x₀, ← haL x₁])
        have hcard' : 2 ^ eqs'.length * (affSubspace eqs').card = 2 ^ m := by
          dsimp only [eqs']
          rw [List.length_cons, pow_succ, mul_assoc, hhalf, hcard]
        have hlen' : eqs'.length ≤ (Finset.univ.filter fun j : Fin (k + 1) => isHelper j.val = true).card := by
          dsimp only [eqs']; simp only [List.length_cons, hcount, hisH, ↓reduceIte]; omega
        let affW : Fin (m + (k + 1)) → (Fin m → Bool) → ZMod 2 := fun w =>
          if h : w.val < m + k then affPrev ⟨w.val, h⟩ else fun _ => 0
        let deg2W : Fin (m + (k + 1)) → (Fin m → Bool) → ZMod 2 := fun w =>
          if h : w.val < m + k then deg2Prev ⟨w.val, h⟩ else fun _ => 0
        refine ⟨eqs', affW, deg2W, hlen', hcard', ?_, ?_⟩
        · intro w hw
          by_cases hlt : w.val < m + k
          · simp only [affW, hlt, ↓reduceDIte]
            have hvw : (⟨w.val, hlt⟩ : Fin (m + k)).val < m ∨
                isHelper ((⟨w.val, hlt⟩ : Fin (m + k)).val - m) = true := hw
            exact ⟨(haff _ hvw).1, fun x hx => by
              rw [heval_lt x w hlt]; exact (haff _ hvw).2 x (hsub hx)⟩
          · simp only [affW, hlt, ↓reduceDIte]
            refine ⟨hasBoolDegLe_const 1 0, fun x hx => ?_⟩
            rw [heval_last x w hlt, hfL_eval x (hsub hx), hfR_eval x (hsub hx), haL x]
            have h0 : bitInner aL x + bL = 0 :=
              (Finset.mem_filter.mp hx).2 (aL, bL) (List.mem_cons_self ..)
            rw [h0, zero_mul]
        · intro w
          by_cases hlt : w.val < m + k
          · simp only [deg2W, hlt, ↓reduceDIte]
            exact ⟨(hdeg2 ⟨w.val, hlt⟩).1, fun x hx => by
              rw [heval_lt x w hlt]; exact (hdeg2 ⟨w.val, hlt⟩).2 x (hsub hx)⟩
          · simp only [deg2W, hlt, ↓reduceDIte]
            refine ⟨hasBoolDegLe_const 2 0, fun x hx => ?_⟩
            rw [heval_last x w hlt, hfL_eval x (hsub hx), hfR_eval x (hsub hx), haL x]
            have h0 : bitInner aL x + bL = 0 :=
              (Finset.mem_filter.mp hx).2 (aL, bL) (List.mem_cons_self ..)
            rw [h0, zero_mul]
      · -- `fL` is constant on `affSubspace eqs`! No equation needed!
        push Not at hnc
        have hVne : (affSubspace eqs).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hempty
          rw [hempty, Finset.card_empty, mul_zero] at hcard
          exact (by positivity : (0 : ℕ) < 2 ^ m).ne hcard
        obtain ⟨x₀, hx₀⟩ := hVne
        let c : ZMod 2 := fL x₀
        have hc_const : ∀ x ∈ affSubspace eqs, fL x = c := fun x hx => hnc x hx x₀ hx₀
        let gOut : (Fin m → Bool) → ZMod 2 := fun x => c * fR x
        have hgOut_deg1 : HasBoolDegLe 1 gOut := by
          rcases z2_eq_zero_or_one c with hc0 | hc1
          · have : gOut = fun _ => 0 := funext fun x => by dsimp [gOut]; rw [hc0, zero_mul]
            rw [this]; exact hasBoolDegLe_const 1 0
          · have : gOut = fR := funext fun x => by dsimp [gOut]; rw [hc1, one_mul]
            rw [this]; exact hfR_deg1
        have hlen' : eqs.length ≤ (Finset.univ.filter fun j : Fin (k + 1) => isHelper j.val = true).card := by
          rw [hcount]; omega
        let affW : Fin (m + (k + 1)) → (Fin m → Bool) → ZMod 2 := fun w =>
          if h : w.val < m + k then affPrev ⟨w.val, h⟩ else gOut
        let deg2W : Fin (m + (k + 1)) → (Fin m → Bool) → ZMod 2 := fun w =>
          if h : w.val < m + k then deg2Prev ⟨w.val, h⟩ else gOut
        refine ⟨eqs, affW, deg2W, hlen', hcard, ?_, ?_⟩
        · intro w hw
          by_cases hlt : w.val < m + k
          · simp only [affW, hlt, ↓reduceDIte]
            exact ⟨(haff ⟨w.val, hlt⟩ hw).1, fun x hx => by
              rw [heval_lt x w hlt]; exact (haff ⟨w.val, hlt⟩ hw).2 x hx⟩
          · simp only [affW, hlt, ↓reduceDIte]
            refine ⟨hgOut_deg1, fun x hx => ?_⟩
            rw [heval_last x w hlt, hfL_eval x hx, hfR_eval x hx, hc_const x hx]
        · intro w
          by_cases hlt : w.val < m + k
          · simp only [deg2W, hlt, ↓reduceDIte]
            exact ⟨(hdeg2 ⟨w.val, hlt⟩).1, fun x hx => by
              rw [heval_lt x w hlt]; exact (hdeg2 ⟨w.val, hlt⟩).2 x hx⟩
          · simp only [deg2W, hlt, ↓reduceDIte]
            refine ⟨hasBoolDegLe_succ hgOut_deg1, fun x hx => ?_⟩
            rw [heval_last x w hlt, hfL_eval x hx, hfR_eval x hx, hc_const x hx]
    · -- Terminal gate `k` (`isHelper k = false`): ZERO equations added! Output has `HasBoolDegLe 2`!
      have hlen' : eqs.length ≤ (Finset.univ.filter fun j : Fin (k + 1) => isHelper j.val = true).card := by
        rw [hcount]; omega
      let affW : Fin (m + (k + 1)) → (Fin m → Bool) → ZMod 2 := fun w =>
        if h : w.val < m + k then affPrev ⟨w.val, h⟩ else fun _ => 0
      let deg2W : Fin (m + (k + 1)) → (Fin m → Bool) → ZMod 2 := fun w =>
        if h : w.val < m + k then deg2Prev ⟨w.val, h⟩ else fun x => fL x * fR x
      refine ⟨eqs, affW, deg2W, hlen', hcard, ?_, ?_⟩
      · intro w hw
        by_cases hlt : w.val < m + k
        · simp only [affW, hlt, ↓reduceDIte]
          exact ⟨(haff ⟨w.val, hlt⟩ hw).1, fun x hx => by
            rw [heval_lt x w hlt]; exact (haff ⟨w.val, hlt⟩ hw).2 x hx⟩
        · exfalso
          have hval : w.val = m + k := by have := w.isLt; omega
          rcases hw with h1 | h2
          · omega
          · have hsub : w.val - m = k := by omega
            rw [hsub] at h2
            exact hisH h2
      · intro w
        by_cases hlt : w.val < m + k
        · simp only [deg2W, hlt, ↓reduceDIte]
          exact ⟨(hdeg2 ⟨w.val, hlt⟩).1, fun x hx => by
            rw [heval_lt x w hlt]; exact (hdeg2 ⟨w.val, hlt⟩).2 x hx⟩
        · simp only [deg2W, hlt, ↓reduceDIte]
          refine ⟨hprod_deg2, fun x hx => ?_⟩
          rw [heval_last x w hlt, hfL_eval x hx, hfR_eval x hx]

/-- **Circuit-Level Helper-AND Collapse to Degree 2 (`A3.3` Structural Core):**
Every single-output `MCCircuit m 1` with `h = mcCircuitHelperCount C` non-terminal AND gates (and
ARBITRARILY MANY free terminal AND gates!) collapses on a codimension-`≤ h` affine subspace `V`
to a single degree-`≤ 2` Boolean polynomial `q`! -/
theorem mcCircuit_helper_collapse_deg2 {m : ℕ} (C : MCCircuit m 1) :
    ∃ (eqs : List ((Fin m → Bool) × ZMod 2)) (q : (Fin m → Bool) → ZMod 2),
      eqs.length ≤ mcCircuitHelperCount C ∧
      2 ^ eqs.length * (affSubspace eqs).card = 2 ^ m ∧
      HasBoolDegLe 2 q ∧
      ∀ x ∈ affSubspace eqs, boolSign (C.eval x 0) = z2SignR (q x) := by
  obtain ⟨eqs, _, deg2Wire, hlen, hcard, _, hdeg2⟩ :=
    mcProgram_helper_collapse (fun j => mcWireReadByGate C.prog (m + j)) C.prog
      (validHelperMask_of_wireReadByGate C.prog)
  let out : MCAffine (m + C.mcSize) := C.outputs 0
  let Sout : Finset (Fin (m + C.mcSize)) := Finset.univ.filter fun w => out.mask w = true
  let q : (Fin m → Bool) → ZMod 2 := fun x =>
    1 + (boolToZ2 out.const + ∑ w ∈ Sout, deg2Wire w x)
  have hq_deg2 : HasBoolDegLe 2 q :=
    hasBoolDegLe_add (hasBoolDegLe_const 2 1)
      (hasBoolDegLe_add (hasBoolDegLe_const 2 _)
        (hasBoolDegLe_sum Sout deg2Wire fun w _ => (hdeg2 w).1))
  refine ⟨eqs, q, hlen, hcard, hq_deg2, fun x hx => ?_⟩
  rw [boolSign_eq_z2SignR]
  congr 1
  dsimp only [MCCircuit.eval, out, q]
  rw [mcAffine_eval_z2]
  congr 2
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun w => out.mask w = true)]
  have h0 : ∑ w ∈ Finset.univ.filter (fun w => ¬ out.mask w = true),
      boolToZ2 (out.mask w) * boolToZ2 (C.prog.evalWires x w) = 0 := by
    refine Finset.sum_eq_zero fun w hw => ?_
    have hf : out.mask w = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hw).2
    simp [hf, boolToZ2]
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun w hw => ?_
  have ht : out.mask w = true := (Finset.mem_filter.mp hw).2
  rw [ht, (hdeg2 w).2 x hx]
  simp [boolToZ2]

/-- **[A3.3] Degree-2 Non-Correlation Implies Helper-AND Lower Bound (With Unlimited Free Terminal ANDs):**
If a Boolean predicate `F : (Fin m → Bool) → Bool` has correlation `< 2^{-h₀}` against EVERY
degree-`≤ 2` Boolean polynomial, then ANY arbitrary-depth `MCCircuit m 1` computing `F` (even
with UNLIMITED free terminal AND gates!) MUST use at least `h₀ + 1` helper (non-terminal) AND gates! -/
theorem helperGateCount_nat_ge_of_deg2_corr {m h₀ : ℕ} (F : (Fin m → Bool) → Bool)
    (hcorr : ∀ q : (Fin m → Bool) → ZMod 2, HasBoolDegLe 2 q →
      ((2 ^ m : ℕ) : ℝ)⁻¹ * |∑ x : Fin m → Bool, boolSign (F x) * z2SignR (q x)| <
        ((2 ^ h₀ : ℕ) : ℝ)⁻¹)
    (C : MCCircuit m 1) (hC : C.computes fun x _ => F x) :
    h₀ + 1 ≤ mcCircuitHelperCount C := by
  obtain ⟨eqs, q, hlen, hcard, hq_deg2, hq_eq⟩ := mcCircuit_helper_collapse_deg2 C
  -- Sum `(2^|eqs| * 1_V(x)) * boolSign (F x) * z2SignR (q x)` over all `x : Fin m → Bool`!
  have hagree : ∀ x ∈ affSubspace eqs, boolSign (F x) * z2SignR (q x) = 1 := fun x hx => by
    have hFx : C.eval x 0 = F x := congrFun (hC x) 0
    rw [← hFx, hq_eq x hx, ← sq]
    rcases z2_eq_zero_or_one (q x) with hq0 | hq1
    · norm_num [hq0, z2SignR]
    · norm_num [hq1, z2SignR]
  have hlhs_eq :
      ((2 ^ m : ℕ) : ℝ)⁻¹ * ∑ x : Fin m → Bool,
        (((2 ^ eqs.length : ℕ) : ℝ) * (if x ∈ affSubspace eqs then (1 : ℝ) else 0)) *
          (boolSign (F x) * z2SignR (q x)) = 1 := by
    have hpt : ∀ x : Fin m → Bool,
        (((2 ^ eqs.length : ℕ) : ℝ) * (if x ∈ affSubspace eqs then (1 : ℝ) else 0)) *
          (boolSign (F x) * z2SignR (q x)) =
        if x ∈ affSubspace eqs then ((2 ^ eqs.length : ℕ) : ℝ) else 0 := fun x => by
      by_cases hx : x ∈ affSubspace eqs
      · simp [hx, hagree x hx]
      · simp [hx]
    simp_rw [hpt]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hfilt : (Finset.univ.filter fun x : Fin m → Bool => x ∈ affSubspace eqs) = affSubspace eqs := by
      ext x; simp
    rw [hfilt, mul_comm ((affSubspace eqs).card : ℝ), ← Nat.cast_mul, hcard]
    have h2m_ne : ((2 ^ m : ℕ) : ℝ) ≠ 0 := by positivity
    exact inv_mul_cancel₀ h2m_ne
  -- Expand LHS using `affSubspace_indicator_expand` into `2^{eqs.length}` degree-`≤ 2` correlations!
  have hexpand :
      ((2 ^ m : ℕ) : ℝ)⁻¹ * ∑ x : Fin m → Bool,
        (((2 ^ eqs.length : ℕ) : ℝ) * (if x ∈ affSubspace eqs then (1 : ℝ) else 0)) *
          (boolSign (F x) * z2SignR (q x)) =
      ∑ c : Fin eqs.length → Bool,
        ((2 ^ m : ℕ) : ℝ)⁻¹ * ∑ x : Fin m → Bool,
          boolSign (F x) *
            z2SignR (q x + ∑ i : Fin eqs.length,
              boolToZ2 (c i) * (bitInner (eqs.get i).1 x + (eqs.get i).2)) := by
    simp_rw [affSubspace_indicator_expand]
    have h1 : ∀ x : Fin m → Bool,
        (∑ c : Fin eqs.length → Bool,
          z2SignR (∑ i : Fin eqs.length,
            boolToZ2 (c i) * (bitInner (eqs.get i).1 x + (eqs.get i).2))) *
          (boolSign (F x) * z2SignR (q x)) =
        ∑ c : Fin eqs.length → Bool,
          boolSign (F x) *
            z2SignR (q x + ∑ i : Fin eqs.length,
              boolToZ2 (c i) * (bitInner (eqs.get i).1 x + (eqs.get i).2)) := fun x => by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [z2SignR_add]; ring
    simp_rw [h1]
    rw [Finset.sum_comm, Finset.mul_sum]
  have hdeg2_c : ∀ c : Fin eqs.length → Bool,
      HasBoolDegLe 2 (fun x =>
        q x + ∑ i : Fin eqs.length,
          boolToZ2 (c i) * (bitInner (eqs.get i).1 x + (eqs.get i).2)) := fun c => by
    refine hasBoolDegLe_add hq_deg2 (hasBoolDegLe_succ (hasBoolDegLe_sum Finset.univ _ fun i _ => ?_))
    cases c i
    · have : (fun x : Fin m → Bool => boolToZ2 false * (bitInner (eqs.get i).1 x + (eqs.get i).2)) =
          fun _ => 0 := funext fun _ => by simp [boolToZ2]
      rw [this]; exact hasBoolDegLe_const 1 0
    · have : (fun x : Fin m → Bool => boolToZ2 true * (bitInner (eqs.get i).1 x + (eqs.get i).2)) =
          fun x => bitInner (eqs.get i).1 x + (eqs.get i).2 := funext fun _ => by simp [boolToZ2]
      rw [this]; exact hasBoolDegLe_affine _ _
  have h1_lt : (1 : ℝ) < ((2 ^ eqs.length : ℕ) : ℝ) * ((2 ^ h₀ : ℕ) : ℝ)⁻¹ := by
    calc (1 : ℝ) = ∑ c : Fin eqs.length → Bool,
          ((2 ^ m : ℕ) : ℝ)⁻¹ * ∑ x : Fin m → Bool,
            boolSign (F x) *
              z2SignR (q x + ∑ i : Fin eqs.length,
                boolToZ2 (c i) * (bitInner (eqs.get i).1 x + (eqs.get i).2)) :=
          (hlhs_eq.symm.trans hexpand)
      _ ≤ ∑ c : Fin eqs.length → Bool,
          ((2 ^ m : ℕ) : ℝ)⁻¹ * |∑ x : Fin m → Bool,
            boolSign (F x) *
              z2SignR (q x + ∑ i : Fin eqs.length,
                boolToZ2 (c i) * (bitInner (eqs.get i).1 x + (eqs.get i).2))| := by
          refine Finset.sum_le_sum fun c _ =>
            mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
      _ < ∑ _c : Fin eqs.length → Bool, ((2 ^ h₀ : ℕ) : ℝ)⁻¹ := by
          refine Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨fun _ => false⟩)
            fun c _ => hcorr _ (hdeg2_c c)
      _ = ((2 ^ eqs.length : ℕ) : ℝ) * ((2 ^ h₀ : ℕ) : ℝ)⁻¹ := by
          simp [Fintype.card_fin, Fintype.card_bool]
  have h2h_pos : (0 : ℝ) < ((2 ^ h₀ : ℕ) : ℝ) := by positivity
  have hlt_pow : ((2 ^ h₀ : ℕ) : ℝ) < ((2 ^ eqs.length : ℕ) : ℝ) := by
    have := mul_lt_mul_of_pos_right h1_lt h2h_pos
    rwa [one_mul, mul_assoc, inv_mul_cancel₀ h2h_pos.ne', mul_one] at this
  have hlt_nat : 2 ^ h₀ < 2 ^ eqs.length := Nat.cast_lt.mp hlt_pow
  have hlt_len : h₀ < eqs.length := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt_nat
  omega

/-! ### 4.3 Small-Power Rational Arithmetic Engine & Tail Adjustment (Zero Big Expansions!) -/

lemma lt_of_sq_lt_sq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 < y ^ 2) : x < y := by
  nlinarith

lemma add_sqrt_lt_of_inner_lt {a inner lim : ℝ} (hdiff : 0 < lim ^ 2 - a)
    (h : inner < (lim ^ 2 - a) ^ 2) :
    a + Real.sqrt inner < lim ^ 2 := by
  have hsq : Real.sqrt inner < lim ^ 2 - a := (Real.sqrt_lt' hdiff).mpr h
  linarith

lemma pow_53_80_32 : (53 / 80 : ℝ) ^ 32 ≤ ((2 ^ 19 : ℕ) : ℝ)⁻¹ := by
  have hnat : 53 ^ 32 * 2 ^ 19 ≤ 80 ^ 32 := by decide
  have hR : (53 : ℝ) ^ 32 * ((2 ^ 19 : ℕ) : ℝ) ≤ (80 : ℝ) ^ 32 := by exact_mod_cast hnat
  rw [div_pow]
  have hpos1 : (0 : ℝ) < (80 : ℝ) ^ 32 := by positivity
  have hpos2 : (0 : ℝ) < ((2 ^ 19 : ℕ) : ℝ) := by positivity
  rw [div_le_iff₀ hpos1, ← mul_le_mul_iff_right₀ hpos2]
  calc ((2 ^ 19 : ℕ) : ℝ) * (53 : ℝ) ^ 32 = (53 : ℝ) ^ 32 * ((2 ^ 19 : ℕ) : ℝ) := by ring
    _ ≤ (80 : ℝ) ^ 32 := hR
    _ = ((2 ^ 19 : ℕ) : ℝ) * (((2 ^ 19 : ℕ) : ℝ)⁻¹ * (80 : ℝ) ^ 32) := by
        field_simp [hpos2.ne']

lemma pow_53_80_10 : (53 / 80 : ℝ) ^ 10 ≤ (1628889 / 100000000 : ℝ) := by norm_num

lemma pow_1323_2000_52 : (1323 / 2000 : ℝ) ^ 52 ≤ ((2 ^ 31 : ℕ) : ℝ)⁻¹ := by
  have hnat : 1323 ^ 52 * 2 ^ 31 ≤ 2000 ^ 52 := by decide
  have hR : (1323 : ℝ) ^ 52 * ((2 ^ 31 : ℕ) : ℝ) ≤ (2000 : ℝ) ^ 52 := by exact_mod_cast hnat
  rw [div_pow]
  have hpos1 : (0 : ℝ) < (2000 : ℝ) ^ 52 := by positivity
  have hpos2 : (0 : ℝ) < ((2 ^ 31 : ℕ) : ℝ) := by positivity
  rw [div_le_iff₀ hpos1, ← mul_le_mul_iff_right₀ hpos2]
  calc ((2 ^ 31 : ℕ) : ℝ) * (1323 : ℝ) ^ 52 = (1323 : ℝ) ^ 52 * ((2 ^ 31 : ℕ) : ℝ) := by ring
    _ ≤ (2000 : ℝ) ^ 52 := hR
    _ = ((2 ^ 31 : ℕ) : ℝ) * (((2 ^ 31 : ℕ) : ℝ)⁻¹ * (2000 : ℝ) ^ 52) := by
        field_simp [hpos2.ne']

lemma pow_1323_2000_10 : (1323 / 2000 : ℝ) ^ 10 ≤ (1604348 / 100000000 : ℝ) := by norm_num

lemma pow_le_of_two_blocks {b : ℝ} {e s : ℕ} (hb : 0 ≤ b)
    (hblock : b ^ e ≤ ((2 ^ s : ℕ) : ℝ)⁻¹)
    {p10 : ℝ} (hp10 : b ^ 10 ≤ p10) (q q10 r10 : ℕ) :
    b ^ (e * q + (10 * q10 + r10)) ≤
      ((2 ^ (s * q) : ℕ) : ℝ)⁻¹ * (p10 ^ q10 * b ^ r10) := by
  rw [pow_add, pow_add, pow_mul, pow_mul]
  refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · calc (b ^ e) ^ q ≤ (((2 ^ s : ℕ) : ℝ)⁻¹) ^ q := pow_le_pow_left₀ (pow_nonneg hb e) hblock q
      _ = ((2 ^ (s * q) : ℕ) : ℝ)⁻¹ := by rw [inv_pow, ← Nat.cast_pow, pow_mul]
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (pow_nonneg hb 10) hp10 q10)
      (pow_nonneg hb r10)

lemma pow2_mul_inv_pow2_le (a b : ℕ) (h : a ≤ b) :
    ((2 ^ a : ℕ) : ℝ) * ((2 ^ b : ℕ) : ℝ)⁻¹ = ((2 ^ (b - a) : ℕ) : ℝ)⁻¹ := by
  have hb : b = a + (b - a) := by omega
  have ha : ((2 ^ a : ℕ) : ℝ) ≠ 0 := by positivity
  have hd : ((2 ^ (b - a) : ℕ) : ℝ) ≠ 0 := by positivity
  conv_lhs => rw [hb, pow_add, Nat.cast_mul]
  field_simp [ha, hd]

lemma pow2_mul_inv_pow2_ge (a b : ℕ) (h : b ≤ a) :
    ((2 ^ a : ℕ) : ℝ) * ((2 ^ b : ℕ) : ℝ)⁻¹ = ((2 ^ (a - b) : ℕ) : ℝ) := by
  have ha : a = b + (a - b) := by omega
  have hb : ((2 ^ b : ℕ) : ℝ) ≠ 0 := by positivity
  conv_lhs => rw [ha, pow_add, Nat.cast_mul]
  field_simp [hb]

/-- Symbolic cancellation `c * sq * (K * (Cw * lam^k)) * (2^k)⁻¹ ≤ c * K * Cw * sc * (2^{sp2} * (2^{sq2})⁻¹) * rem`:
keeps all large exponents strictly opaque so `ring` NEVER expands any big power! -/
lemma numeric_off_diag_le {c sq K Cw lam sc rem : ℝ} {k sp2 sq2 : ℕ}
    (hc : 0 ≤ c) (hK : 0 ≤ K) (hCw : 0 ≤ Cw) (hlam : 0 ≤ lam) (hsc : 0 ≤ sc)
    (hsq : sq ≤ sc * ((2 ^ sp2 : ℕ) : ℝ))
    (hpow : (lam / 2) ^ k ≤ ((2 ^ sq2 : ℕ) : ℝ)⁻¹ * rem) :
    c * sq * (K * (Cw * lam ^ k)) * ((2 ^ k : ℕ) : ℝ)⁻¹ ≤
      c * K * Cw * sc * (((2 ^ sp2 : ℕ) : ℝ) * ((2 ^ sq2 : ℕ) : ℝ)⁻¹) * rem := by
  have h2k : lam ^ k * ((2 ^ k : ℕ) : ℝ)⁻¹ = (lam / 2) ^ k := by
    rw [div_pow, Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv]
  have h1 : c * sq * (K * (Cw * lam ^ k)) * ((2 ^ k : ℕ) : ℝ)⁻¹ =
      (c * K * Cw) * (sq * (lam / 2) ^ k) := by
    rw [← h2k]; ring
  have h2 : sq * (lam / 2) ^ k ≤ (sc * ((2 ^ sp2 : ℕ) : ℝ)) * (((2 ^ sq2 : ℕ) : ℝ)⁻¹ * rem) :=
    mul_le_mul hsq hpow (by positivity) (by positivity)
  have h3 : (c * K * Cw) * (sq * (lam / 2) ^ k) ≤
      (c * K * Cw) * ((sc * ((2 ^ sp2 : ℕ) : ℝ)) * (((2 ^ sq2 : ℕ) : ℝ)⁻¹ * rem)) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  rw [h1]
  exact h3.trans_eq (by ring)

lemma secp256k1_255_le_p : 2 ^ 255 ≤ Secp256k1.p := by decide

lemma p521_520_le_p : 2 ^ 520 ≤ p521_p := by
  have h1 : 1 ≤ 2 ^ 520 := Nat.one_le_pow 520 2 (by decide)
  have h2 : 2 ^ 521 = 2 * 2 ^ 520 := by rw [pow_succ']
  change 2 ^ 520 ≤ 2 ^ 521 - 1
  omega

lemma sqrt_secp256k1_p_le : Real.sqrt (Secp256k1.p : ℝ) ≤ (1 : ℝ) * ((2 ^ 128 : ℕ) : ℝ) := by
  rw [one_mul]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hp : Secp256k1.p ≤ (2 ^ 128) ^ 2 := by decide
  exact_mod_cast hp

lemma sqrt_p521_p_le : Real.sqrt (p521_p : ℝ) ≤ (1415 / 1000 : ℝ) * ((2 ^ 260 : ℕ) : ℝ) := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hp_nat : p521_p ≤ 2 * (2 ^ 260) ^ 2 := by
    change 2 ^ 521 - 1 ≤ 2 * (2 ^ 260) ^ 2
    rw [← pow_mul, ← pow_succ']
    exact Nat.sub_le _ _
  have hp_R : (p521_p : ℝ) ≤ 2 * ((2 ^ 260 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hp_nat
  have hsq : (0 : ℝ) ≤ ((2 ^ 260 : ℕ) : ℝ) ^ 2 := by positivity
  have h2 : (2 : ℝ) ≤ (1415 / 1000 : ℝ) ^ 2 := by norm_num
  rw [mul_pow]
  exact hp_R.trans (mul_le_mul_of_nonneg_right h2 hsq)

/-- Triangle-inequality tail adjustment for comparing two `±1`-bounded functions agreeing outside
at most `T` inputs in `{0,1}^m`. -/
lemma corr_le_of_tail_card {m T : ℕ} (f g : (Fin m → Bool) → ℝ)
    (hf : ∀ x, |f x| ≤ 1) (hg : ∀ x, |g x| ≤ 1)
    (htail : (Finset.univ.filter fun x : Fin m → Bool => f x ≠ g x).card ≤ T)
    (q : (Fin m → Bool) → ZMod 2) :
    ((2 ^ m : ℕ) : ℝ)⁻¹ * |∑ x : Fin m → Bool, f x * z2SignR (q x)| ≤
      ((2 ^ m : ℕ) : ℝ)⁻¹ * |∑ x : Fin m → Bool, g x * z2SignR (q x)| +
        ((2 * T : ℕ) : ℝ) * ((2 ^ m : ℕ) : ℝ)⁻¹ := by
  have hsplit : (∑ x : Fin m → Bool, f x * z2SignR (q x)) =
      (∑ x : Fin m → Bool, g x * z2SignR (q x)) +
      ∑ x : Fin m → Bool, (f x - g x) * z2SignR (q x) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => by ring
  have hdiff_le : |∑ x : Fin m → Bool, (f x - g x) * z2SignR (q x)| ≤ ((2 * T : ℕ) : ℝ) := by
    calc |∑ x : Fin m → Bool, (f x - g x) * z2SignR (q x)|
        ≤ ∑ x : Fin m → Bool, |(f x - g x) * z2SignR (q x)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x : Fin m → Bool, if f x ≠ g x then (2 : ℝ) else 0 := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [abs_mul, abs_z2SignR, mul_one]
          by_cases hfg : f x = g x
          · simp [hfg]
          · simp only [hfg, ne_eq, not_false_eq_true, ↓reduceIte]
            exact (abs_sub (f x) (g x)).trans (by linarith [hf x, hg x])
      _ = ((Finset.univ.filter fun x : Fin m → Bool => f x ≠ g x).card : ℝ) * 2 := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (T : ℝ) * 2 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr htail) (by norm_num)
      _ = ((2 * T : ℕ) : ℝ) := by push_cast; ring
  have htri : |∑ x : Fin m → Bool, f x * z2SignR (q x)| ≤
      |∑ x : Fin m → Bool, g x * z2SignR (q x)| + ((2 * T : ℕ) : ℝ) := by
    rw [hsplit]
    linarith [abs_add_le (∑ x : Fin m → Bool, g x * z2SignR (q x))
      (∑ x : Fin m → Bool, (f x - g x) * z2SignR (q x)), hdiff_le]
  have hmul := mul_le_mul_of_nonneg_left htri (by positivity : (0 : ℝ) ≤ ((2 ^ m : ℕ) : ℝ)⁻¹)
  linarith

/-! ### 4.4 Literal Bitcoin `secp256k1` & `NIST P-521` Validity Predicates & Correlation Floors -/

/-- Literal Bitcoin `secp256k1` `x`-coordinate validity predicate on `m`-bit inputs (mod `Secp256k1.p`):
`true` iff `∃ y : ZMod Secp256k1.p, y² = x³ + 7`. For `m = 255`, every `bitDecode x < 2^255 < p`
is automatically canonical! -/
noncomputable def isValidSecpXMod (m : ℕ) (x : Fin m → Bool) : Bool :=
  isQRBool ((bitDecode x : ZMod Secp256k1.p) ^ 3 + (7 : ZMod Secp256k1.p))

/-- Literal full-width 256-bit Bitcoin `secp256k1` `x`-coordinate validity predicate:
`true` iff `bitDecode x < Secp256k1.p` AND `∃ y : ZMod Secp256k1.p, y² = x³ + 7`. -/
noncomputable def isValidSecpXStrict (x : Fin 256 → Bool) : Bool :=
  decide (bitDecode x < Secp256k1.p) && isValidSecpXMod 256 x

/-- Literal `NIST P-521` `x`-coordinate validity predicate on `m`-bit inputs (mod `p521_p`):
`true` iff `∃ y : ZMod p521_p, y² = x³ - 3x + p521_b`. For `m = 520`, every `bitDecode x < 2^520 < p521_p`
is automatically canonical! -/
noncomputable def isValidP521XMod (m : ℕ) (x : Fin m → Bool) : Bool :=
  isQRBool ((bitDecode x : ZMod p521_p) ^ 3 + (-3 : ZMod p521_p) * (bitDecode x : ZMod p521_p) +
    (p521_b : ZMod p521_p))

/-- Literal full-width 521-bit `NIST P-521` `x`-coordinate validity predicate:
`true` iff `bitDecode x < p521_p` AND `∃ y : ZMod p521_p, y² = x³ - 3x + p521_b`. -/
noncomputable def isValidP521XStrict (x : Fin 521 → Bool) : Bool :=
  decide (bitDecode x < p521_p) && isValidP521XMod 521 x

theorem isValidSecpXMod_eq_true_iff (m : ℕ) (x : Fin m → Bool) :
    isValidSecpXMod m x = true ↔
      IsSquare ((bitDecode x : ZMod Secp256k1.p) ^ 3 + (7 : ZMod Secp256k1.p)) :=
  isQRBool_eq_true_iff (secp256k1_cubic_ne_zero _)

theorem isValidSecpXStrict_eq_true_iff (x : Fin 256 → Bool) :
    isValidSecpXStrict x = true ↔
      bitDecode x < Secp256k1.p ∧
      IsSquare ((bitDecode x : ZMod Secp256k1.p) ^ 3 + (7 : ZMod Secp256k1.p)) := by
  unfold isValidSecpXStrict
  rw [Bool.and_eq_true, decide_eq_true_iff, isValidSecpXMod_eq_true_iff]

theorem isValidP521XMod_eq_true_iff (m : ℕ) (x : Fin m → Bool) :
    isValidP521XMod m x = true ↔
      IsSquare ((bitDecode x : ZMod p521_p) ^ 3 + (-3 : ZMod p521_p) * (bitDecode x : ZMod p521_p) +
        (p521_b : ZMod p521_p)) :=
  isQRBool_eq_true_iff (p521_cubic_ne_zero _)

theorem isValidP521XStrict_eq_true_iff (x : Fin 521 → Bool) :
    isValidP521XStrict x = true ↔
      bitDecode x < p521_p ∧
      IsSquare ((bitDecode x : ZMod p521_p) ^ 3 + (-3 : ZMod p521_p) * (bitDecode x : ZMod p521_p) +
        (p521_b : ZMod p521_p)) := by
  unfold isValidP521XStrict
  rw [Bool.and_eq_true, decide_eq_true_iff, isValidP521XMod_eq_true_iff]

lemma boolSign_isValidSecpXMod (m : ℕ) (x : Fin m → Bool) :
    boolSign (isValidSecpXMod m x) =
      (quadraticChar (ZMod Secp256k1.p)
        ((bitDecode x : ZMod Secp256k1.p) ^ 3 + (0 : ZMod Secp256k1.p) * (bitDecode x : ZMod Secp256k1.p) +
          (7 : ZMod Secp256k1.p)) : ℝ) := by
  have hne : (bitDecode x : ZMod Secp256k1.p) ^ 3 + (7 : ZMod Secp256k1.p) ≠ 0 :=
    secp256k1_cubic_ne_zero _
  unfold isValidSecpXMod
  rw [boolSign_isQRBool_eq_quadraticChar hne]
  simp

lemma boolSign_isValidP521XMod (m : ℕ) (x : Fin m → Bool) :
    boolSign (isValidP521XMod m x) =
      (quadraticChar (ZMod p521_p)
        ((bitDecode x : ZMod p521_p) ^ 3 + (-3 : ZMod p521_p) * (bitDecode x : ZMod p521_p) +
          (p521_b : ZMod p521_p)) : ℝ) := by
  unfold isValidP521XMod
  exact boolSign_isQRBool_eq_quadraticChar (p521_cubic_ne_zero _)

/-- Generic canonical-range tail count: restricting `P : (Fin m → Bool) → Bool` by
`bitDecode x < p` changes at most `2^m - p` inputs. -/
lemma strict_tail_card_le {m p T : ℕ} (P : (Fin m → Bool) → Bool) (hT : 2 ^ m - p ≤ T) :
    (Finset.univ.filter fun x : Fin m → Bool =>
      boolSign (decide (bitDecode x < p) && P x) ≠ boolSign (P x)).card ≤ T := by
  have hsub : (Finset.univ.filter fun x : Fin m → Bool =>
      boolSign (decide (bitDecode x < p) && P x) ≠ boolSign (P x)).image bitDecode ⊆
      Finset.Ico p (2 ^ m) := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨x, hx, rfl⟩
    have hne := (Finset.mem_filter.mp hx).2
    have hge : p ≤ bitDecode x := by
      by_contra hlt
      push Not at hlt
      apply hne
      rw [decide_eq_true hlt, Bool.true_and]
    exact Finset.mem_Ico.mpr ⟨hge, bitDecode_lt x⟩
  have hcard_img :
      ((Finset.univ.filter fun x : Fin m → Bool =>
        boolSign (decide (bitDecode x < p) && P x) ≠ boolSign (P x)).image bitDecode).card =
      (Finset.univ.filter fun x : Fin m → Bool =>
        boolSign (decide (bitDecode x < p) && P x) ≠ boolSign (P x)).card :=
    Finset.card_image_of_injective _ (bitDecode_injective m)
  calc (Finset.univ.filter fun x : Fin m → Bool =>
          boolSign (decide (bitDecode x < p) && P x) ≠ boolSign (P x)).card
      = _ := hcard_img.symm
    _ ≤ (Finset.Ico p (2 ^ m)).card := Finset.card_le_card hsub
    _ = 2 ^ m - p := Nat.card_Ico _ _
    _ ≤ T := hT

lemma secp256k1_strict_tail_card :
    (Finset.univ.filter fun x : Fin 256 → Bool =>
      boolSign (isValidSecpXStrict x) ≠ boolSign (isValidSecpXMod 256 x)).card ≤ 2 ^ 33 :=
  strict_tail_card_le (isValidSecpXMod 256) (by decide)

lemma p521_strict_tail_card :
    (Finset.univ.filter fun x : Fin 521 → Bool =>
      boolSign (isValidP521XStrict x) ≠ boolSign (isValidP521XMod 521 x)).card ≤ 1 := by
  refine strict_tail_card_le (isValidP521XMod 521) ?_
  have h1 : 1 ≤ 2 ^ 521 := Nat.one_le_pow 521 2 (by decide)
  change 2 ^ 521 - (2 ^ 521 - 1) ≤ 1
  omega

/-! #### 4.4.1 Master Degree-2 Correlation Floors (`secp256k1` & `NIST P-521`, 1-Term & 2-Term) -/

/-- **Bitcoin `secp256k1` (`m = 255` half-cube, 1-term Lyapunov `λ = 53/40`):**
Every degree-`≤ 2` Boolean polynomial has correlation strictly `< 1/61` (`MAJ ≥ 62`, `h ≥ 6`). -/
theorem secp256k1_deg2_corr_1term_255
    (q : (Fin 255 → Bool) → ZMod 2) (hq : HasBoolDegLe 2 q) :
    ((2 ^ 255 : ℕ) : ℝ)⁻¹ *
      |∑ x : Fin 255 → Bool, boolSign (isValidSecpXMod 255 x) * z2SignR (q x)| < (61 : ℝ)⁻¹ := by
  have hbase := deg2_block_squaring_corr_le (p := Secp256k1.p) (k := 242) (r := 13)
    (by decide) (by decide) (0 : ZMod Secp256k1.p) (7 : ZMod Secp256k1.p)
    (L1_bound := (((2 ^ 14 : ℕ) : ℝ) + 1) / (((2 ^ 14 : ℕ) : ℝ) - 1) * ((9 / 7 : ℝ) * (53 / 40 : ℝ) ^ 242))
    (by positivity)
    (fun mask => prime_walshRiesz_L1_subprime_1term (k := 242) (s := 14) (by decide) (by decide)
      secp256k1_255_le_p mask)
    q hq
  simp_rw [← boolSign_isValidSecpXMod 255] at hbase
  have hpow : ((53 / 40 : ℝ) / 2) ^ 242 ≤
      ((2 ^ 133 : ℕ) : ℝ)⁻¹ * ((1628889 / 100000000 : ℝ) ^ 1 * (53 / 80 : ℝ) ^ 8) := by
    have hdiv : (53 / 40 : ℝ) / 2 = 53 / 80 := by norm_num
    rw [hdiv]
    exact pow_le_of_two_blocks (by norm_num) pow_53_80_32 pow_53_80_10 7 1 8
  have hoff := numeric_off_diag_le (c := 6) (sq := Real.sqrt (Secp256k1.p : ℝ))
    (K := (((2 ^ 14 : ℕ) : ℝ) + 1) / (((2 ^ 14 : ℕ) : ℝ) - 1)) (Cw := 9 / 7)
    (lam := 53 / 40) (sc := 1) (k := 242) (sp2 := 128) (sq2 := 133)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    sqrt_secp256k1_p_le hpow
  rw [pow2_mul_inv_pow2_le 128 133 (by decide)] at hoff
  have hnum : ((2 ^ 13 : ℕ) : ℝ)⁻¹ +
      6 * ((((2 ^ 14 : ℕ) : ℝ) + 1) / (((2 ^ 14 : ℕ) : ℝ) - 1)) * (9 / 7 : ℝ) * 1 *
        ((2 ^ 5 : ℕ) : ℝ)⁻¹ * ((1628889 / 100000000 : ℝ) ^ 1 * (53 / 80 : ℝ) ^ 8) <
      ((61 : ℝ)⁻¹) ^ 2 := by norm_num
  exact lt_of_sq_lt_sq (by positivity) (by positivity) (hbase.trans_lt ((add_le_add (le_refl _) hoff).trans_lt hnum))

/-- **Bitcoin `secp256k1` (`m = 255` half-cube, 2-term Lyapunov `λ = 1323/1000`):**
Every degree-`≤ 2` Boolean polynomial has correlation strictly `< 1/68` (`MAJ ≥ 69`, `h ≥ 7`). -/
theorem secp256k1_deg2_corr_2term_255
    (q : (Fin 255 → Bool) → ZMod 2) (hq : HasBoolDegLe 2 q) :
    ((2 ^ 255 : ℕ) : ℝ)⁻¹ *
      |∑ x : Fin 255 → Bool, boolSign (isValidSecpXMod 255 x) * z2SignR (q x)| < (68 : ℝ)⁻¹ := by
  have hbase := deg2_block_squaring_corr_le (p := Secp256k1.p) (k := 241) (r := 14)
    (by decide) (by decide) (0 : ZMod Secp256k1.p) (7 : ZMod Secp256k1.p)
    (L1_bound := (((2 ^ 15 : ℕ) : ℝ) + 1) / (((2 ^ 15 : ℕ) : ℝ) - 1) * ((263 / 200 : ℝ) * (1323 / 1000 : ℝ) ^ 241))
    (by positivity)
    (fun mask => prime_walshRiesz_L1_subprime_2term (k := 241) (s := 15) (by decide) (by decide)
      secp256k1_255_le_p mask)
    q hq
  simp_rw [← boolSign_isValidSecpXMod 255] at hbase
  have hpow : ((1323 / 1000 : ℝ) / 2) ^ 241 ≤
      ((2 ^ 124 : ℕ) : ℝ)⁻¹ * ((1604348 / 100000000 : ℝ) ^ 3 * (1323 / 2000 : ℝ) ^ 3) := by
    have hdiv : (1323 / 1000 : ℝ) / 2 = 1323 / 2000 := by norm_num
    rw [hdiv]
    exact pow_le_of_two_blocks (by norm_num) pow_1323_2000_52 pow_1323_2000_10 4 3 3
  have hoff := numeric_off_diag_le (c := 6) (sq := Real.sqrt (Secp256k1.p : ℝ))
    (K := (((2 ^ 15 : ℕ) : ℝ) + 1) / (((2 ^ 15 : ℕ) : ℝ) - 1)) (Cw := 263 / 200)
    (lam := 1323 / 1000) (sc := 1) (k := 241) (sp2 := 128) (sq2 := 124)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    sqrt_secp256k1_p_le hpow
  rw [pow2_mul_inv_pow2_ge 128 124 (by decide)] at hoff
  have hnum : ((2 ^ 14 : ℕ) : ℝ)⁻¹ +
      6 * ((((2 ^ 15 : ℕ) : ℝ) + 1) / (((2 ^ 15 : ℕ) : ℝ) - 1)) * (263 / 200 : ℝ) * 1 *
        ((2 ^ 4 : ℕ) : ℝ) * ((1604348 / 100000000 : ℝ) ^ 3 * (1323 / 2000 : ℝ) ^ 3) <
      ((68 : ℝ)⁻¹) ^ 2 := by norm_num
  exact lt_of_sq_lt_sq (by positivity) (by positivity) (hbase.trans_lt ((add_le_add (le_refl _) hoff).trans_lt hnum))

/-- **Literal Full-Width 256-Bit Bitcoin `secp256k1` (`isValidSecpXStrict`, 2-term Lyapunov):**
Including the exact canonical-range check `bitDecode x < Secp256k1.p`, every degree-`≤ 2` Boolean
polynomial on 256 bits has correlation strictly `< 1/78` (`MAJ ≥ 79`, `h ≥ 7`)! -/
theorem secp256k1_deg2_corr_2term_256_strict
    (q : (Fin 256 → Bool) → ZMod 2) (hq : HasBoolDegLe 2 q) :
    ((2 ^ 256 : ℕ) : ℝ)⁻¹ *
      |∑ x : Fin 256 → Bool, boolSign (isValidSecpXStrict x) * z2SignR (q x)| < (78 : ℝ)⁻¹ := by
  have hmod := deg2_block_squaring_corr_le (p := Secp256k1.p) (k := 242) (r := 14)
    (by decide) (by decide) (0 : ZMod Secp256k1.p) (7 : ZMod Secp256k1.p)
    (L1_bound := (((2 ^ 14 : ℕ) : ℝ) + 1) / (((2 ^ 14 : ℕ) : ℝ) - 1) * ((263 / 200 : ℝ) * (1323 / 1000 : ℝ) ^ 242))
    (by positivity)
    (fun mask => prime_walshRiesz_L1_subprime_2term (k := 242) (s := 14) (by decide) (by decide)
      secp256k1_255_le_p mask)
    q hq
  simp_rw [← boolSign_isValidSecpXMod 256] at hmod
  have hpow : ((1323 / 1000 : ℝ) / 2) ^ 242 ≤
      ((2 ^ 124 : ℕ) : ℝ)⁻¹ * ((1604348 / 100000000 : ℝ) ^ 3 * (1323 / 2000 : ℝ) ^ 4) := by
    have hdiv : (1323 / 1000 : ℝ) / 2 = 1323 / 2000 := by norm_num
    rw [hdiv]
    exact pow_le_of_two_blocks (by norm_num) pow_1323_2000_52 pow_1323_2000_10 4 3 4
  have hoff := numeric_off_diag_le (c := 6) (sq := Real.sqrt (Secp256k1.p : ℝ))
    (K := (((2 ^ 14 : ℕ) : ℝ) + 1) / (((2 ^ 14 : ℕ) : ℝ) - 1)) (Cw := 263 / 200)
    (lam := 1323 / 1000) (sc := 1) (k := 242) (sp2 := 128) (sq2 := 124)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    sqrt_secp256k1_p_le hpow
  rw [pow2_mul_inv_pow2_ge 128 124 (by decide)] at hoff
  have hnum : ((2 ^ 14 : ℕ) : ℝ)⁻¹ +
      6 * ((((2 ^ 14 : ℕ) : ℝ) + 1) / (((2 ^ 14 : ℕ) : ℝ) - 1)) * (263 / 200 : ℝ) * 1 *
        ((2 ^ 4 : ℕ) : ℝ) * ((1604348 / 100000000 : ℝ) ^ 3 * (1323 / 2000 : ℝ) ^ 4) <
      ((78 : ℝ)⁻¹ - ((2 ^ 40 : ℕ) : ℝ)⁻¹) ^ 2 := by norm_num
  have hmod_lt : ((2 ^ 256 : ℕ) : ℝ)⁻¹ *
      |∑ x : Fin 256 → Bool, boolSign (isValidSecpXMod 256 x) * z2SignR (q x)| <
      (78 : ℝ)⁻¹ - ((2 ^ 40 : ℕ) : ℝ)⁻¹ :=
    lt_of_sq_lt_sq (by positivity) (by norm_num) (hmod.trans_lt ((add_le_add (le_refl _) hoff).trans_lt hnum))
  have htail := corr_le_of_tail_card (fun x => boolSign (isValidSecpXStrict x))
    (fun x => boolSign (isValidSecpXMod 256 x))
    (fun x => by rw [abs_boolSign]) (fun x => by rw [abs_boolSign]) secp256k1_strict_tail_card q
  have htail_le : ((2 * 2 ^ 33 : ℕ) : ℝ) * ((2 ^ 256 : ℕ) : ℝ)⁻¹ ≤ ((2 ^ 40 : ℕ) : ℝ)⁻¹ := by
    have h1 : 2 * 2 ^ 33 = 2 ^ 34 := by norm_num
    rw [h1, pow2_mul_inv_pow2_le 34 256 (by decide)]
    exact inv_anti₀ (by positivity) (Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide) (by decide)))
  linarith

/-- **Literal `NIST P-521` (`m = 520` half-cube, 1-term Lyapunov `λ = 53/40`):**
Every degree-`≤ 2` Boolean polynomial has correlation strictly `< 1/13642` (`MAJ ≥ 13,643`, `h ≥ 14`). -/
theorem p521_deg2_corr_1term_520
    (q : (Fin 520 → Bool) → ZMod 2) (hq : HasBoolDegLe 2 q) :
    ((2 ^ 520 : ℕ) : ℝ)⁻¹ *
      |∑ x : Fin 520 → Bool, boolSign (isValidP521XMod 520 x) * z2SignR (q x)| < (13642 : ℝ)⁻¹ := by
  have h29 : 2 ^ 29 ≤ p521_p :=
    le_trans (Nat.pow_le_pow_right (by decide) (by decide : 29 ≤ 520)) p521_520_le_p
  have hp5 : 5 ≤ p521_p := le_trans (by decide : 5 ≤ 2 ^ 29) h29
  have hbase := deg2_block_squaring_corr_le (p := p521_p) (k := 491) (r := 29)
    hp5 h29 (-3 : ZMod p521_p) (p521_b : ZMod p521_p)
    (L1_bound := (((2 ^ 30 : ℕ) : ℝ) + 1) / (((2 ^ 30 : ℕ) : ℝ) - 1) * ((9 / 7 : ℝ) * (53 / 40 : ℝ) ^ 491))
    (by positivity)
    (fun mask => prime_walshRiesz_L1_subprime_1term (k := 491) (s := 30) (by decide) (by decide)
      p521_520_le_p mask)
    q hq
  simp_rw [← boolSign_isValidP521XMod 520] at hbase
  have hpow : ((53 / 40 : ℝ) / 2) ^ 491 ≤
      ((2 ^ 285 : ℕ) : ℝ)⁻¹ * ((1628889 / 100000000 : ℝ) ^ 1 * (53 / 80 : ℝ) ^ 1) := by
    have hdiv : (53 / 40 : ℝ) / 2 = 53 / 80 := by norm_num
    rw [hdiv]
    exact pow_le_of_two_blocks (by norm_num) pow_53_80_32 pow_53_80_10 15 1 1
  have hoff := numeric_off_diag_le (c := 6) (sq := Real.sqrt (p521_p : ℝ))
    (K := (((2 ^ 30 : ℕ) : ℝ) + 1) / (((2 ^ 30 : ℕ) : ℝ) - 1)) (Cw := 9 / 7)
    (lam := 53 / 40) (sc := 1415 / 1000) (k := 491) (sp2 := 260) (sq2 := 285)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    sqrt_p521_p_le hpow
  rw [pow2_mul_inv_pow2_le 260 285 (by decide)] at hoff
  have hnum : ((2 ^ 29 : ℕ) : ℝ)⁻¹ +
      6 * ((((2 ^ 30 : ℕ) : ℝ) + 1) / (((2 ^ 30 : ℕ) : ℝ) - 1)) * (9 / 7 : ℝ) * (1415 / 1000 : ℝ) *
        ((2 ^ 25 : ℕ) : ℝ)⁻¹ * ((1628889 / 100000000 : ℝ) ^ 1 * (53 / 80 : ℝ) ^ 1) <
      ((13642 : ℝ)⁻¹) ^ 2 := by norm_num
  exact lt_of_sq_lt_sq (by positivity) (by positivity) (hbase.trans_lt ((add_le_add (le_refl _) hoff).trans_lt hnum))

/-- **Literal `NIST P-521` (`m = 520` half-cube, 2-term Lyapunov `λ = 1323/1000`):**
Every degree-`≤ 2` Boolean polynomial has correlation strictly `< 1/17329` (`MAJ ≥ 17,330`, `h ≥ 15`). -/
theorem p521_deg2_corr_2term_520
    (q : (Fin 520 → Bool) → ZMod 2) (hq : HasBoolDegLe 2 q) :
    ((2 ^ 520 : ℕ) : ℝ)⁻¹ *
      |∑ x : Fin 520 → Bool, boolSign (isValidP521XMod 520 x) * z2SignR (q x)| < (17329 : ℝ)⁻¹ := by
  have h30 : 2 ^ 30 ≤ p521_p :=
    le_trans (Nat.pow_le_pow_right (by decide) (by decide : 30 ≤ 520)) p521_520_le_p
  have hp5 : 5 ≤ p521_p := le_trans (by decide : 5 ≤ 2 ^ 30) h30
  have hbase := deg2_block_squaring_corr_le (p := p521_p) (k := 490) (r := 30)
    hp5 h30 (-3 : ZMod p521_p) (p521_b : ZMod p521_p)
    (L1_bound := (((2 ^ 31 : ℕ) : ℝ) + 1) / (((2 ^ 31 : ℕ) : ℝ) - 1) * ((263 / 200 : ℝ) * (1323 / 1000 : ℝ) ^ 490))
    (by positivity)
    (fun mask => prime_walshRiesz_L1_subprime_2term (k := 490) (s := 31) (by decide) (by decide)
      p521_520_le_p mask)
    q hq
  simp_rw [← boolSign_isValidP521XMod 520] at hbase
  have hpow : ((1323 / 1000 : ℝ) / 2) ^ 490 ≤
      ((2 ^ 279 : ℕ) : ℝ)⁻¹ * ((1604348 / 100000000 : ℝ) ^ 2 * (1323 / 2000 : ℝ) ^ 2) := by
    have hdiv : (1323 / 1000 : ℝ) / 2 = 1323 / 2000 := by norm_num
    rw [hdiv]
    exact pow_le_of_two_blocks (by norm_num) pow_1323_2000_52 pow_1323_2000_10 9 2 2
  have hoff := numeric_off_diag_le (c := 6) (sq := Real.sqrt (p521_p : ℝ))
    (K := (((2 ^ 31 : ℕ) : ℝ) + 1) / (((2 ^ 31 : ℕ) : ℝ) - 1)) (Cw := 263 / 200)
    (lam := 1323 / 1000) (sc := 1415 / 1000) (k := 490) (sp2 := 260) (sq2 := 279)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    sqrt_p521_p_le hpow
  rw [pow2_mul_inv_pow2_le 260 279 (by decide)] at hoff
  have hnum : ((2 ^ 30 : ℕ) : ℝ)⁻¹ +
      6 * ((((2 ^ 31 : ℕ) : ℝ) + 1) / (((2 ^ 31 : ℕ) : ℝ) - 1)) * (263 / 200 : ℝ) * (1415 / 1000 : ℝ) *
        ((2 ^ 19 : ℕ) : ℝ)⁻¹ * ((1604348 / 100000000 : ℝ) ^ 2 * (1323 / 2000 : ℝ) ^ 2) <
      ((17329 : ℝ)⁻¹) ^ 2 := by norm_num
  exact lt_of_sq_lt_sq (by positivity) (by positivity) (hbase.trans_lt ((add_le_add (le_refl _) hoff).trans_lt hnum))

/-- **Literal Full-Width 521-Bit `NIST P-521` (`isValidP521XStrict`, 2-term Lyapunov):**
Including the exact canonical-range check `bitDecode x < 2^521 - 1`, every degree-`≤ 2` Boolean
polynomial on 521 bits has correlation strictly `< 1/19928` (`MAJ ≥ 19,929`, `h ≥ 15`)! -/
theorem p521_deg2_corr_2term_521_strict
    (q : (Fin 521 → Bool) → ZMod 2) (hq : HasBoolDegLe 2 q) :
    ((2 ^ 521 : ℕ) : ℝ)⁻¹ *
      |∑ x : Fin 521 → Bool, boolSign (isValidP521XStrict x) * z2SignR (q x)| < (19928 : ℝ)⁻¹ := by
  have h30 : 2 ^ 30 ≤ p521_p :=
    le_trans (Nat.pow_le_pow_right (by decide) (by decide : 30 ≤ 520)) p521_520_le_p
  have hp5 : 5 ≤ p521_p := le_trans (by decide : 5 ≤ 2 ^ 30) h30
  have hmod := deg2_block_squaring_corr_le (p := p521_p) (k := 491) (r := 30)
    hp5 h30 (-3 : ZMod p521_p) (p521_b : ZMod p521_p)
    (L1_bound := (((2 ^ 30 : ℕ) : ℝ) + 1) / (((2 ^ 30 : ℕ) : ℝ) - 1) * ((263 / 200 : ℝ) * (1323 / 1000 : ℝ) ^ 491))
    (by positivity)
    (fun mask => prime_walshRiesz_L1_subprime_2term (k := 491) (s := 30) (by decide) (by decide)
      p521_520_le_p mask)
    q hq
  simp_rw [← boolSign_isValidP521XMod 521] at hmod
  have hpow : ((1323 / 1000 : ℝ) / 2) ^ 491 ≤
      ((2 ^ 279 : ℕ) : ℝ)⁻¹ * ((1604348 / 100000000 : ℝ) ^ 2 * (1323 / 2000 : ℝ) ^ 3) := by
    have hdiv : (1323 / 1000 : ℝ) / 2 = 1323 / 2000 := by norm_num
    rw [hdiv]
    exact pow_le_of_two_blocks (by norm_num) pow_1323_2000_52 pow_1323_2000_10 9 2 3
  have hoff := numeric_off_diag_le (c := 6) (sq := Real.sqrt (p521_p : ℝ))
    (K := (((2 ^ 30 : ℕ) : ℝ) + 1) / (((2 ^ 30 : ℕ) : ℝ) - 1)) (Cw := 263 / 200)
    (lam := 1323 / 1000) (sc := 1415 / 1000) (k := 491) (sp2 := 260) (sq2 := 279)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    sqrt_p521_p_le hpow
  rw [pow2_mul_inv_pow2_le 260 279 (by decide)] at hoff
  have hnum : ((2 ^ 30 : ℕ) : ℝ)⁻¹ +
      6 * ((((2 ^ 30 : ℕ) : ℝ) + 1) / (((2 ^ 30 : ℕ) : ℝ) - 1)) * (263 / 200 : ℝ) * (1415 / 1000 : ℝ) *
        ((2 ^ 19 : ℕ) : ℝ)⁻¹ * ((1604348 / 100000000 : ℝ) ^ 2 * (1323 / 2000 : ℝ) ^ 3) <
      ((19928 : ℝ)⁻¹ - ((2 ^ 40 : ℕ) : ℝ)⁻¹) ^ 2 := by norm_num
  have hmod_lt : ((2 ^ 521 : ℕ) : ℝ)⁻¹ *
      |∑ x : Fin 521 → Bool, boolSign (isValidP521XMod 521 x) * z2SignR (q x)| <
      (19928 : ℝ)⁻¹ - ((2 ^ 40 : ℕ) : ℝ)⁻¹ :=
    lt_of_sq_lt_sq (by positivity) (by norm_num) (hmod.trans_lt ((add_le_add (le_refl _) hoff).trans_lt hnum))
  have htail := corr_le_of_tail_card (fun x => boolSign (isValidP521XStrict x))
    (fun x => boolSign (isValidP521XMod 521 x))
    (fun x => by rw [abs_boolSign]) (fun x => by rw [abs_boolSign]) p521_strict_tail_card q
  have htail_le : ((2 * 1 : ℕ) : ℝ) * ((2 ^ 521 : ℕ) : ℝ)⁻¹ ≤ ((2 ^ 40 : ℕ) : ℝ)⁻¹ := by
    have h1 : 2 * 1 = 2 ^ 1 := rfl
    rw [h1, pow2_mul_inv_pow2_le 1 521 (by decide)]
    exact inv_anti₀ (by positivity) (Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide) (by decide)))
  linarith

/-! #### 4.4.2 Master Degree-3 Correlation Floors (`secp256k1` & `NIST P-521`) -/

/-- **Bitcoin `secp256k1` (`m = 255` half-cube, degree 3):**
Every degree-`≤ 3` Boolean polynomial has correlation strictly `< 1/4` (`MAJ ∘ Poly₃ ≥ 5`). -/
theorem secp256k1_deg3_corr_2term_255
    (q : (Fin 255 → Bool) → ZMod 2) (hq : HasBoolDegLe 3 q) :
    ((2 ^ 255 : ℕ) : ℝ)⁻¹ *
      |∑ x : Fin 255 → Bool, boolSign (isValidSecpXMod 255 x) * z2SignR (q x)| < (4 : ℝ)⁻¹ := by
  have hbase := deg3_block_squaring_corr_le (p := Secp256k1.p) (k := 238) (r₁ := 7) (r₂ := 10)
    (by decide) (by decide) secp256k1_globallyShiftSmooth
    (L1_bound := (((2 ^ 18 : ℕ) : ℝ) + 1) / (((2 ^ 18 : ℕ) : ℝ) - 1) * ((263 / 200 : ℝ) * (1323 / 1000 : ℝ) ^ 238))
    (by positivity)
    (fun mask => prime_walshRiesz_L1_subprime_2term (k := 238) (s := 18) (by decide) (by decide)
      secp256k1_255_le_p mask)
    q hq
  simp_rw [← boolSign_isValidSecpXMod 255] at hbase
  have hpow : ((1323 / 1000 : ℝ) / 2) ^ 238 ≤
      ((2 ^ 124 : ℕ) : ℝ)⁻¹ * ((1604348 / 100000000 : ℝ) ^ 3 * (1323 / 2000 : ℝ) ^ 0) := by
    have hdiv : (1323 / 1000 : ℝ) / 2 = 1323 / 2000 := by norm_num
    rw [hdiv]
    exact pow_le_of_two_blocks (by norm_num) pow_1323_2000_52 pow_1323_2000_10 4 3 0
  have hoff := numeric_off_diag_le (c := 12) (sq := Real.sqrt (Secp256k1.p : ℝ))
    (K := (((2 ^ 18 : ℕ) : ℝ) + 1) / (((2 ^ 18 : ℕ) : ℝ) - 1)) (Cw := 263 / 200)
    (lam := 1323 / 1000) (sc := 1) (k := 238) (sp2 := 128) (sq2 := 124)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    sqrt_secp256k1_p_le hpow
  rw [pow2_mul_inv_pow2_ge 128 124 (by decide)] at hoff
  have hnum : ((2 ^ 10 : ℕ) : ℝ)⁻¹ +
      12 * ((((2 ^ 18 : ℕ) : ℝ) + 1) / (((2 ^ 18 : ℕ) : ℝ) - 1)) * (263 / 200 : ℝ) * 1 *
        ((2 ^ 4 : ℕ) : ℝ) * ((1604348 / 100000000 : ℝ) ^ 3 * (1323 / 2000 : ℝ) ^ 0) <
      (((4 : ℝ)⁻¹) ^ 2 - ((2 ^ 7 : ℕ) : ℝ)⁻¹) ^ 2 := by norm_num
  exact lt_of_sq_lt_sq (by positivity) (by positivity)
    (hbase.trans_lt (add_sqrt_lt_of_inner_lt (by norm_num) ((add_le_add (le_refl _) hoff).trans_lt hnum)))

/-- **Literal Full-Width 256-Bit Bitcoin `secp256k1` (`isValidSecpXStrict`, degree 3):**
Every degree-`≤ 3` Boolean polynomial on 256 bits has correlation strictly `< 1/4` (`MAJ ∘ Poly₃ ≥ 5`). -/
theorem secp256k1_deg3_corr_2term_256_strict
    (q : (Fin 256 → Bool) → ZMod 2) (hq : HasBoolDegLe 3 q) :
    ((2 ^ 256 : ℕ) : ℝ)⁻¹ *
      |∑ x : Fin 256 → Bool, boolSign (isValidSecpXStrict x) * z2SignR (q x)| < (4 : ℝ)⁻¹ := by
  have hmod := deg3_block_squaring_corr_le (p := Secp256k1.p) (k := 238) (r₁ := 7) (r₂ := 11)
    (by decide) (by decide) secp256k1_globallyShiftSmooth
    (L1_bound := (((2 ^ 18 : ℕ) : ℝ) + 1) / (((2 ^ 18 : ℕ) : ℝ) - 1) * ((263 / 200 : ℝ) * (1323 / 1000 : ℝ) ^ 238))
    (by positivity)
    (fun mask => prime_walshRiesz_L1_subprime_2term (k := 238) (s := 18) (by decide) (by decide)
      secp256k1_255_le_p mask)
    q hq
  simp_rw [← boolSign_isValidSecpXMod 256] at hmod
  have hpow : ((1323 / 1000 : ℝ) / 2) ^ 238 ≤
      ((2 ^ 124 : ℕ) : ℝ)⁻¹ * ((1604348 / 100000000 : ℝ) ^ 3 * (1323 / 2000 : ℝ) ^ 0) := by
    have hdiv : (1323 / 1000 : ℝ) / 2 = 1323 / 2000 := by norm_num
    rw [hdiv]
    exact pow_le_of_two_blocks (by norm_num) pow_1323_2000_52 pow_1323_2000_10 4 3 0
  have hoff := numeric_off_diag_le (c := 12) (sq := Real.sqrt (Secp256k1.p : ℝ))
    (K := (((2 ^ 18 : ℕ) : ℝ) + 1) / (((2 ^ 18 : ℕ) : ℝ) - 1)) (Cw := 263 / 200)
    (lam := 1323 / 1000) (sc := 1) (k := 238) (sp2 := 128) (sq2 := 124)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    sqrt_secp256k1_p_le hpow
  rw [pow2_mul_inv_pow2_ge 128 124 (by decide)] at hoff
  have hnum : ((2 ^ 11 : ℕ) : ℝ)⁻¹ +
      12 * ((((2 ^ 18 : ℕ) : ℝ) + 1) / (((2 ^ 18 : ℕ) : ℝ) - 1)) * (263 / 200 : ℝ) * 1 *
        ((2 ^ 4 : ℕ) : ℝ) * ((1604348 / 100000000 : ℝ) ^ 3 * (1323 / 2000 : ℝ) ^ 0) <
      (((4 : ℝ)⁻¹ - ((2 ^ 40 : ℕ) : ℝ)⁻¹) ^ 2 - ((2 ^ 7 : ℕ) : ℝ)⁻¹) ^ 2 := by norm_num
  have hmod_lt : ((2 ^ 256 : ℕ) : ℝ)⁻¹ *
      |∑ x : Fin 256 → Bool, boolSign (isValidSecpXMod 256 x) * z2SignR (q x)| <
      (4 : ℝ)⁻¹ - ((2 ^ 40 : ℕ) : ℝ)⁻¹ :=
    lt_of_sq_lt_sq (by positivity) (by norm_num)
      (hmod.trans_lt (add_sqrt_lt_of_inner_lt (by norm_num) ((add_le_add (le_refl _) hoff).trans_lt hnum)))
  have htail := corr_le_of_tail_card (fun x => boolSign (isValidSecpXStrict x))
    (fun x => boolSign (isValidSecpXMod 256 x))
    (fun x => by rw [abs_boolSign]) (fun x => by rw [abs_boolSign]) secp256k1_strict_tail_card q
  have htail_le : ((2 * 2 ^ 33 : ℕ) : ℝ) * ((2 ^ 256 : ℕ) : ℝ)⁻¹ ≤ ((2 ^ 40 : ℕ) : ℝ)⁻¹ := by
    have h1 : 2 * 2 ^ 33 = 2 ^ 34 := by norm_num
    rw [h1, pow2_mul_inv_pow2_le 34 256 (by decide)]
    exact inv_anti₀ (by positivity) (Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide) (by decide)))
  linarith

/-- **Literal `NIST P-521` (`m = 520` half-cube, degree 3, 1-term Lyapunov):**
Every degree-`≤ 3` Boolean polynomial has correlation strictly `< 1/40` (`MAJ ∘ Poly₃ ≥ 41`). -/
theorem p521_deg3_corr_1term_520
    (q : (Fin 520 → Bool) → ZMod 2) (hq : HasBoolDegLe 3 q) :
    ((2 ^ 520 : ℕ) : ℝ)⁻¹ *
      |∑ x : Fin 520 → Bool, boolSign (isValidP521XMod 520 x) * z2SignR (q x)| < (40 : ℝ)⁻¹ := by
  have h37 : 2 ^ (14 + 23) ≤ p521_p :=
    le_trans (Nat.pow_le_pow_right (by decide) (by decide : 14 + 23 ≤ 520)) p521_520_le_p
  have hp3 : 3 ≤ p521_p := le_trans (by decide : 3 ≤ 2 ^ (14 + 23)) h37
  have hbase := deg3_block_squaring_corr_le (p := p521_p) (k := 483) (r₁ := 14) (r₂ := 23)
    hp3 h37 p521_globallyShiftSmooth
    (L1_bound := (((2 ^ 38 : ℕ) : ℝ) + 1) / (((2 ^ 38 : ℕ) : ℝ) - 1) * ((9 / 7 : ℝ) * (53 / 40 : ℝ) ^ 483))
    (by positivity)
    (fun mask => prime_walshRiesz_L1_subprime_1term (k := 483) (s := 38) (by decide) (by decide)
      p521_520_le_p mask)
    q hq
  simp_rw [← boolSign_isValidP521XMod 520] at hbase
  have hpow : ((53 / 40 : ℝ) / 2) ^ 483 ≤
      ((2 ^ 285 : ℕ) : ℝ)⁻¹ * ((1628889 / 100000000 : ℝ) ^ 0 * (53 / 80 : ℝ) ^ 3) := by
    have hdiv : (53 / 40 : ℝ) / 2 = 53 / 80 := by norm_num
    rw [hdiv]
    exact pow_le_of_two_blocks (by norm_num) pow_53_80_32 pow_53_80_10 15 0 3
  have hoff := numeric_off_diag_le (c := 12) (sq := Real.sqrt (p521_p : ℝ))
    (K := (((2 ^ 38 : ℕ) : ℝ) + 1) / (((2 ^ 38 : ℕ) : ℝ) - 1)) (Cw := 9 / 7)
    (lam := 53 / 40) (sc := 1415 / 1000) (k := 483) (sp2 := 260) (sq2 := 285)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    sqrt_p521_p_le hpow
  rw [pow2_mul_inv_pow2_le 260 285 (by decide)] at hoff
  have hnum : ((2 ^ 23 : ℕ) : ℝ)⁻¹ +
      12 * ((((2 ^ 38 : ℕ) : ℝ) + 1) / (((2 ^ 38 : ℕ) : ℝ) - 1)) * (9 / 7 : ℝ) * (1415 / 1000 : ℝ) *
        ((2 ^ 25 : ℕ) : ℝ)⁻¹ * ((1628889 / 100000000 : ℝ) ^ 0 * (53 / 80 : ℝ) ^ 3) <
      (((40 : ℝ)⁻¹) ^ 2 - ((2 ^ 14 : ℕ) : ℝ)⁻¹) ^ 2 := by norm_num
  exact lt_of_sq_lt_sq (by positivity) (by positivity)
    (hbase.trans_lt (add_sqrt_lt_of_inner_lt (by norm_num) ((add_le_add (le_refl _) hoff).trans_lt hnum)))

/-- **Literal `NIST P-521` (`m = 520` half-cube, degree 3, 2-term Lyapunov):**
Every degree-`≤ 3` Boolean polynomial has correlation strictly `< 1/44` (`MAJ ∘ Poly₃ ≥ 45`). -/
theorem p521_deg3_corr_2term_520
    (q : (Fin 520 → Bool) → ZMod 2) (hq : HasBoolDegLe 3 q) :
    ((2 ^ 520 : ℕ) : ℝ)⁻¹ *
      |∑ x : Fin 520 → Bool, boolSign (isValidP521XMod 520 x) * z2SignR (q x)| < (44 : ℝ)⁻¹ := by
  have h38 : 2 ^ (14 + 24) ≤ p521_p :=
    le_trans (Nat.pow_le_pow_right (by decide) (by decide : 14 + 24 ≤ 520)) p521_520_le_p
  have hp3 : 3 ≤ p521_p := le_trans (by decide : 3 ≤ 2 ^ (14 + 24)) h38
  have hbase := deg3_block_squaring_corr_le (p := p521_p) (k := 482) (r₁ := 14) (r₂ := 24)
    hp3 h38 p521_globallyShiftSmooth
    (L1_bound := (((2 ^ 39 : ℕ) : ℝ) + 1) / (((2 ^ 39 : ℕ) : ℝ) - 1) * ((263 / 200 : ℝ) * (1323 / 1000 : ℝ) ^ 482))
    (by positivity)
    (fun mask => prime_walshRiesz_L1_subprime_2term (k := 482) (s := 39) (by decide) (by decide)
      p521_520_le_p mask)
    q hq
  simp_rw [← boolSign_isValidP521XMod 520] at hbase
  have hpow : ((1323 / 1000 : ℝ) / 2) ^ 482 ≤
      ((2 ^ 279 : ℕ) : ℝ)⁻¹ * ((1604348 / 100000000 : ℝ) ^ 1 * (1323 / 2000 : ℝ) ^ 4) := by
    have hdiv : (1323 / 1000 : ℝ) / 2 = 1323 / 2000 := by norm_num
    rw [hdiv]
    exact pow_le_of_two_blocks (by norm_num) pow_1323_2000_52 pow_1323_2000_10 9 1 4
  have hoff := numeric_off_diag_le (c := 12) (sq := Real.sqrt (p521_p : ℝ))
    (K := (((2 ^ 39 : ℕ) : ℝ) + 1) / (((2 ^ 39 : ℕ) : ℝ) - 1)) (Cw := 263 / 200)
    (lam := 1323 / 1000) (sc := 1415 / 1000) (k := 482) (sp2 := 260) (sq2 := 279)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    sqrt_p521_p_le hpow
  rw [pow2_mul_inv_pow2_le 260 279 (by decide)] at hoff
  have hnum : ((2 ^ 24 : ℕ) : ℝ)⁻¹ +
      12 * ((((2 ^ 39 : ℕ) : ℝ) + 1) / (((2 ^ 39 : ℕ) : ℝ) - 1)) * (263 / 200 : ℝ) * (1415 / 1000 : ℝ) *
        ((2 ^ 19 : ℕ) : ℝ)⁻¹ * ((1604348 / 100000000 : ℝ) ^ 1 * (1323 / 2000 : ℝ) ^ 4) <
      (((44 : ℝ)⁻¹) ^ 2 - ((2 ^ 14 : ℕ) : ℝ)⁻¹) ^ 2 := by norm_num
  exact lt_of_sq_lt_sq (by positivity) (by positivity)
    (hbase.trans_lt (add_sqrt_lt_of_inner_lt (by norm_num) ((add_le_add (le_refl _) hoff).trans_lt hnum)))

/-- **Literal Full-Width 521-Bit `NIST P-521` (`isValidP521XStrict`, degree 3, 2-term Lyapunov):**
Every degree-`≤ 3` Boolean polynomial on 521 bits has correlation strictly `< 1/47` (`MAJ ∘ Poly₃ ≥ 48`)! -/
theorem p521_deg3_corr_2term_521_strict
    (q : (Fin 521 → Bool) → ZMod 2) (hq : HasBoolDegLe 3 q) :
    ((2 ^ 521 : ℕ) : ℝ)⁻¹ *
      |∑ x : Fin 521 → Bool, boolSign (isValidP521XStrict x) * z2SignR (q x)| < (47 : ℝ)⁻¹ := by
  have h38 : 2 ^ (14 + 24) ≤ p521_p :=
    le_trans (Nat.pow_le_pow_right (by decide) (by decide : 14 + 24 ≤ 520)) p521_520_le_p
  have hp3 : 3 ≤ p521_p := le_trans (by decide : 3 ≤ 2 ^ (14 + 24)) h38
  have hmod := deg3_block_squaring_corr_le (p := p521_p) (k := 483) (r₁ := 14) (r₂ := 24)
    hp3 h38 p521_globallyShiftSmooth
    (L1_bound := (((2 ^ 38 : ℕ) : ℝ) + 1) / (((2 ^ 38 : ℕ) : ℝ) - 1) * ((263 / 200 : ℝ) * (1323 / 1000 : ℝ) ^ 483))
    (by positivity)
    (fun mask => prime_walshRiesz_L1_subprime_2term (k := 483) (s := 38) (by decide) (by decide)
      p521_520_le_p mask)
    q hq
  simp_rw [← boolSign_isValidP521XMod 521] at hmod
  have hpow : ((1323 / 1000 : ℝ) / 2) ^ 483 ≤
      ((2 ^ 279 : ℕ) : ℝ)⁻¹ * ((1604348 / 100000000 : ℝ) ^ 1 * (1323 / 2000 : ℝ) ^ 5) := by
    have hdiv : (1323 / 1000 : ℝ) / 2 = 1323 / 2000 := by norm_num
    rw [hdiv]
    exact pow_le_of_two_blocks (by norm_num) pow_1323_2000_52 pow_1323_2000_10 9 1 5
  have hoff := numeric_off_diag_le (c := 12) (sq := Real.sqrt (p521_p : ℝ))
    (K := (((2 ^ 38 : ℕ) : ℝ) + 1) / (((2 ^ 38 : ℕ) : ℝ) - 1)) (Cw := 263 / 200)
    (lam := 1323 / 1000) (sc := 1415 / 1000) (k := 483) (sp2 := 260) (sq2 := 279)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    sqrt_p521_p_le hpow
  rw [pow2_mul_inv_pow2_le 260 279 (by decide)] at hoff
  have hnum : ((2 ^ 24 : ℕ) : ℝ)⁻¹ +
      12 * ((((2 ^ 38 : ℕ) : ℝ) + 1) / (((2 ^ 38 : ℕ) : ℝ) - 1)) * (263 / 200 : ℝ) * (1415 / 1000 : ℝ) *
        ((2 ^ 19 : ℕ) : ℝ)⁻¹ * ((1604348 / 100000000 : ℝ) ^ 1 * (1323 / 2000 : ℝ) ^ 5) <
      (((47 : ℝ)⁻¹ - ((2 ^ 40 : ℕ) : ℝ)⁻¹) ^ 2 - ((2 ^ 14 : ℕ) : ℝ)⁻¹) ^ 2 := by norm_num
  have hmod_lt : ((2 ^ 521 : ℕ) : ℝ)⁻¹ *
      |∑ x : Fin 521 → Bool, boolSign (isValidP521XMod 521 x) * z2SignR (q x)| <
      (47 : ℝ)⁻¹ - ((2 ^ 40 : ℕ) : ℝ)⁻¹ :=
    lt_of_sq_lt_sq (by positivity) (by norm_num)
      (hmod.trans_lt (add_sqrt_lt_of_inner_lt (by norm_num) ((add_le_add (le_refl _) hoff).trans_lt hnum)))
  have htail := corr_le_of_tail_card (fun x => boolSign (isValidP521XStrict x))
    (fun x => boolSign (isValidP521XMod 521 x))
    (fun x => by rw [abs_boolSign]) (fun x => by rw [abs_boolSign]) p521_strict_tail_card q
  have htail_le : ((2 * 1 : ℕ) : ℝ) * ((2 ^ 521 : ℕ) : ℝ)⁻¹ ≤ ((2 ^ 40 : ℕ) : ℝ)⁻¹ := by
    have h1 : 2 * 1 = 2 ^ 1 := rfl
    rw [h1, pow2_mul_inv_pow2_le 1 521 (by decide)]
    exact inv_anti₀ (by positivity) (Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide) (by decide)))
  linarith

/-! ### 4.5 Flagship Circuit Lower Bounds (`MAJ ∘ Poly₂`, `MAJ ∘ Poly₃`, Helper ANDs) & Capstone -/

/-- Literal Bitcoin `secp256k1` (`m = 255` half-cube, 1-term): `THR_W ∘ Poly₂` needs `W ≥ 62`. -/
theorem secp256k1_255_thr_poly2_ge_62 {W : ℕ}
    (h : ComputedByIntThresholdOfPolyDeg 2 W fun x => boolSign (isValidSecpXMod 255 x)) :
    62 ≤ W :=
  intThreshold_polyDeg_nat_ge (fun x => boolSign_eq_one_or_neg_one _) (by decide)
    secp256k1_deg2_corr_1term_255 h

/-- Literal Bitcoin `secp256k1` (`m = 255` half-cube, 2-term): `THR_W ∘ Poly₂` needs `W ≥ 69`. -/
theorem secp256k1_255_thr_poly2_ge_69 {W : ℕ}
    (h : ComputedByIntThresholdOfPolyDeg 2 W fun x => boolSign (isValidSecpXMod 255 x)) :
    69 ≤ W :=
  intThreshold_polyDeg_nat_ge (fun x => boolSign_eq_one_or_neg_one _) (by decide)
    secp256k1_deg2_corr_2term_255 h

/-- Literal Bitcoin `secp256k1` (`m = 255` half-cube, 2-term): `MAJ ∘ Poly₂` needs `s ≥ 69`. -/
theorem secp256k1_255_maj_poly2_ge_69 {s : ℕ}
    (h : ComputedByMajOfPolyDeg 2 s fun x => boolSign (isValidSecpXMod 255 x)) :
    69 ≤ s :=
  secp256k1_255_thr_poly2_ge_69 (computedByMajOfPolyDeg_imp_intThreshold h)

/-- Literal full-width 256-bit Bitcoin `secp256k1` (`isValidSecpXStrict`): `THR_W ∘ Poly₂` needs `W ≥ 79`! -/
theorem secp256k1_256_strict_thr_poly2_ge_79 {W : ℕ}
    (h : ComputedByIntThresholdOfPolyDeg 2 W fun x => boolSign (isValidSecpXStrict x)) :
    79 ≤ W :=
  intThreshold_polyDeg_nat_ge (fun x => boolSign_eq_one_or_neg_one _) (by decide)
    secp256k1_deg2_corr_2term_256_strict h

/-- Literal full-width 256-bit Bitcoin `secp256k1` (`isValidSecpXStrict`): `MAJ ∘ Poly₂` needs `s ≥ 79`! -/
theorem secp256k1_256_strict_maj_poly2_ge_79 {s : ℕ}
    (h : ComputedByMajOfPolyDeg 2 s fun x => boolSign (isValidSecpXStrict x)) :
    79 ≤ s :=
  secp256k1_256_strict_thr_poly2_ge_79 (computedByMajOfPolyDeg_imp_intThreshold h)

/-- Literal Bitcoin `secp256k1` (`m = 255`, 1-term): `h ≥ 6` helper ANDs even with unlimited free terminal ANDs! -/
theorem secp256k1_255_helper_ands_ge_6 (C : MCCircuit 255 1)
    (hC : C.computes fun x _ => isValidSecpXMod 255 x) :
    6 ≤ mcCircuitHelperCount C :=
  helperGateCount_nat_ge_of_deg2_corr (h₀ := 5) (isValidSecpXMod 255)
    (fun q hq => (secp256k1_deg2_corr_1term_255 q hq).trans (by norm_num)) C hC

/-- Literal Bitcoin `secp256k1` (`m = 255`, 2-term): `h ≥ 7` helper ANDs even with unlimited free terminal ANDs! -/
theorem secp256k1_255_helper_ands_ge_7 (C : MCCircuit 255 1)
    (hC : C.computes fun x _ => isValidSecpXMod 255 x) :
    7 ≤ mcCircuitHelperCount C :=
  helperGateCount_nat_ge_of_deg2_corr (h₀ := 6) (isValidSecpXMod 255)
    (fun q hq => (secp256k1_deg2_corr_2term_255 q hq).trans (by norm_num)) C hC

/-- Literal full-width 256-bit Bitcoin `secp256k1` (`isValidSecpXStrict`):
`h ≥ 7` helper ANDs even with unlimited free terminal ANDs! -/
theorem secp256k1_256_strict_helper_ands_ge_7 (C : MCCircuit 256 1)
    (hC : C.computes fun x _ => isValidSecpXStrict x) :
    7 ≤ mcCircuitHelperCount C :=
  helperGateCount_nat_ge_of_deg2_corr (h₀ := 6) isValidSecpXStrict
    (fun q hq => (secp256k1_deg2_corr_2term_256_strict q hq).trans (by norm_num)) C hC

/-- Literal Bitcoin `secp256k1` (`m = 255`): `THR_W ∘ Poly₃` & `MAJ ∘ Poly₃` need `≥ 5`! -/
theorem secp256k1_255_thr_poly3_ge_5 {W : ℕ}
    (h : ComputedByIntThresholdOfPolyDeg 3 W fun x => boolSign (isValidSecpXMod 255 x)) :
    5 ≤ W :=
  intThreshold_polyDeg_nat_ge (fun x => boolSign_eq_one_or_neg_one _) (by decide)
    secp256k1_deg3_corr_2term_255 h

/-- Literal full-width 256-bit Bitcoin `secp256k1` (`isValidSecpXStrict`): `THR_W ∘ Poly₃` & `MAJ ∘ Poly₃` need `≥ 5`! -/
theorem secp256k1_256_strict_thr_poly3_ge_5 {W : ℕ}
    (h : ComputedByIntThresholdOfPolyDeg 3 W fun x => boolSign (isValidSecpXStrict x)) :
    5 ≤ W :=
  intThreshold_polyDeg_nat_ge (fun x => boolSign_eq_one_or_neg_one _) (by decide)
    secp256k1_deg3_corr_2term_256_strict h

/-- Literal `NIST P-521` (`m = 520` half-cube, 1-term): `THR_W ∘ Poly₂` needs `W ≥ 13,643`. -/
theorem p521_520_thr_poly2_ge_13643 {W : ℕ}
    (h : ComputedByIntThresholdOfPolyDeg 2 W fun x => boolSign (isValidP521XMod 520 x)) :
    13643 ≤ W :=
  intThreshold_polyDeg_nat_ge (fun x => boolSign_eq_one_or_neg_one _) (by decide)
    p521_deg2_corr_1term_520 h

/-- Literal `NIST P-521` (`m = 520` half-cube, 2-term): `THR_W ∘ Poly₂` needs `W ≥ 17,330`! -/
theorem p521_520_thr_poly2_ge_17330 {W : ℕ}
    (h : ComputedByIntThresholdOfPolyDeg 2 W fun x => boolSign (isValidP521XMod 520 x)) :
    17330 ≤ W :=
  intThreshold_polyDeg_nat_ge (fun x => boolSign_eq_one_or_neg_one _) (by decide)
    p521_deg2_corr_2term_520 h

/-- Literal `NIST P-521` (`m = 520` half-cube, 2-term): `MAJ ∘ Poly₂` needs `s ≥ 17,330`! -/
theorem p521_520_maj_poly2_ge_17330 {s : ℕ}
    (h : ComputedByMajOfPolyDeg 2 s fun x => boolSign (isValidP521XMod 520 x)) :
    17330 ≤ s :=
  p521_520_thr_poly2_ge_17330 (computedByMajOfPolyDeg_imp_intThreshold h)

/-- Literal full-width 521-bit `NIST P-521` (`isValidP521XStrict`): `THR_W ∘ Poly₂` needs `W ≥ 19,929`! -/
theorem p521_521_strict_thr_poly2_ge_19929 {W : ℕ}
    (h : ComputedByIntThresholdOfPolyDeg 2 W fun x => boolSign (isValidP521XStrict x)) :
    19929 ≤ W :=
  intThreshold_polyDeg_nat_ge (fun x => boolSign_eq_one_or_neg_one _) (by decide)
    p521_deg2_corr_2term_521_strict h

/-- Literal full-width 521-bit `NIST P-521` (`isValidP521XStrict`): `MAJ ∘ Poly₂` needs `s ≥ 19,929`! -/
theorem p521_521_strict_maj_poly2_ge_19929 {s : ℕ}
    (h : ComputedByMajOfPolyDeg 2 s fun x => boolSign (isValidP521XStrict x)) :
    19929 ≤ s :=
  p521_521_strict_thr_poly2_ge_19929 (computedByMajOfPolyDeg_imp_intThreshold h)

/-- Literal `NIST P-521` (`m = 520`, 1-term): `h ≥ 14` helper ANDs even with unlimited free terminal ANDs! -/
theorem p521_520_helper_ands_ge_14 (C : MCCircuit 520 1)
    (hC : C.computes fun x _ => isValidP521XMod 520 x) :
    14 ≤ mcCircuitHelperCount C :=
  helperGateCount_nat_ge_of_deg2_corr (h₀ := 13) (isValidP521XMod 520)
    (fun q hq => (p521_deg2_corr_1term_520 q hq).trans (by norm_num)) C hC

/-- Literal `NIST P-521` (`m = 520`, 2-term): `h ≥ 15` helper ANDs even with unlimited free terminal ANDs! -/
theorem p521_520_helper_ands_ge_15 (C : MCCircuit 520 1)
    (hC : C.computes fun x _ => isValidP521XMod 520 x) :
    15 ≤ mcCircuitHelperCount C :=
  helperGateCount_nat_ge_of_deg2_corr (h₀ := 14) (isValidP521XMod 520)
    (fun q hq => (p521_deg2_corr_2term_520 q hq).trans (by norm_num)) C hC

/-- Literal full-width 521-bit `NIST P-521` (`isValidP521XStrict`):
`h ≥ 15` helper ANDs even with unlimited free terminal ANDs! -/
theorem p521_521_strict_helper_ands_ge_15 (C : MCCircuit 521 1)
    (hC : C.computes fun x _ => isValidP521XStrict x) :
    15 ≤ mcCircuitHelperCount C :=
  helperGateCount_nat_ge_of_deg2_corr (h₀ := 14) isValidP521XStrict
    (fun q hq => (p521_deg2_corr_2term_521_strict q hq).trans (by norm_num)) C hC

/-- Literal `NIST P-521` (`m = 520`, 1-term): `THR_W ∘ Poly₃` & `MAJ ∘ Poly₃` need `≥ 41`! -/
theorem p521_520_thr_poly3_ge_41 {W : ℕ}
    (h : ComputedByIntThresholdOfPolyDeg 3 W fun x => boolSign (isValidP521XMod 520 x)) :
    41 ≤ W :=
  intThreshold_polyDeg_nat_ge (fun x => boolSign_eq_one_or_neg_one _) (by decide)
    p521_deg3_corr_1term_520 h

/-- Literal `NIST P-521` (`m = 520`, 2-term): `THR_W ∘ Poly₃` & `MAJ ∘ Poly₃` need `≥ 45`! -/
theorem p521_520_thr_poly3_ge_45 {W : ℕ}
    (h : ComputedByIntThresholdOfPolyDeg 3 W fun x => boolSign (isValidP521XMod 520 x)) :
    45 ≤ W :=
  intThreshold_polyDeg_nat_ge (fun x => boolSign_eq_one_or_neg_one _) (by decide)
    p521_deg3_corr_2term_520 h

/-- Literal full-width 521-bit `NIST P-521` (`isValidP521XStrict`): `THR_W ∘ Poly₃` & `MAJ ∘ Poly₃` need `≥ 48`! -/
theorem p521_521_strict_thr_poly3_ge_48 {W : ℕ}
    (h : ComputedByIntThresholdOfPolyDeg 3 W fun x => boolSign (isValidP521XStrict x)) :
    48 ≤ W :=
  intThreshold_polyDeg_nat_ge (fun x => boolSign_eq_one_or_neg_one _) (by decide)
    p521_deg3_corr_2term_521_strict h

/-- **Track 34 Master Capstone Theorem (Zero-Hypothesis, Unconditional):**
Bundles the strongest 2-term `THR_W ∘ Poly₂`, `THR_W ∘ Poly₃`, and helper-AND floors together with
both curves' algebraic shift-smoothness and zero-2-torsion theorems (`MAJ ∘ Poly_d` follows directly
from `THR_W` via `computedByMajOfPolyDeg_imp_intThreshold`; raw correlation and 1-term theorems are
proved separately in Sections 3–4):
1. `NIST P-521` & `secp256k1` `GloballyShiftSmooth` (via `c³ - 9c ± s₀` / `-1323`) & zero 2-torsion;
2. Literal Bitcoin `secp256k1` (`m = 255` half-cube & `m = 256` strict full-width):
   - `THR_W ∘ Poly₂ ≥ 69` (`m = 255`) and `≥ 79` (`m = 256` strict),
   - `mcCircuitHelperCount ≥ 7` even with unlimited free terminal AND gates (`m = 255` & `m = 256`),
   - `THR_W ∘ Poly₃ ≥ 5` (`m = 255` & `m = 256` strict);
3. Literal `NIST P-521` (`m = 520` half-cube & `m = 521` strict full-width):
   - `THR_W ∘ Poly₂ ≥ 17,330` (`m = 520`) and `≥ 19,929` (`m = 521` strict),
   - `mcCircuitHelperCount ≥ 15` even with unlimited free terminal AND gates (`m = 520` & `m = 521`),
   - `THR_W ∘ Poly₃ ≥ 45` (`m = 520`) and `≥ 48` (`m = 521` strict). -/
theorem track34_master_capstone :
    GloballyShiftSmooth (p := p521_p) (-3 : ZMod p521_p) (p521_b : ZMod p521_p) ∧
    (∀ x : ZMod p521_p, x ^ 3 + (-3 : ZMod p521_p) * x + (p521_b : ZMod p521_p) ≠ 0) ∧
    GloballyShiftSmooth (p := Secp256k1.p) (0 : ZMod Secp256k1.p) (7 : ZMod Secp256k1.p) ∧
    (∀ x : ZMod Secp256k1.p, x ^ 3 + (7 : ZMod Secp256k1.p) ≠ 0) ∧
    ((∀ W, ComputedByIntThresholdOfPolyDeg 2 W (fun x => boolSign (isValidSecpXMod 255 x)) → 69 ≤ W) ∧
     (∀ W, ComputedByIntThresholdOfPolyDeg 2 W (fun x => boolSign (isValidSecpXStrict x)) → 79 ≤ W) ∧
     (∀ C : MCCircuit 255 1, (C.computes fun x _ => isValidSecpXMod 255 x) → 7 ≤ mcCircuitHelperCount C) ∧
     (∀ C : MCCircuit 256 1, (C.computes fun x _ => isValidSecpXStrict x) → 7 ≤ mcCircuitHelperCount C) ∧
     (∀ W, ComputedByIntThresholdOfPolyDeg 3 W (fun x => boolSign (isValidSecpXMod 255 x)) → 5 ≤ W) ∧
     (∀ W, ComputedByIntThresholdOfPolyDeg 3 W (fun x => boolSign (isValidSecpXStrict x)) → 5 ≤ W)) ∧
    ((∀ W, ComputedByIntThresholdOfPolyDeg 2 W (fun x => boolSign (isValidP521XMod 520 x)) → 17330 ≤ W) ∧
     (∀ W, ComputedByIntThresholdOfPolyDeg 2 W (fun x => boolSign (isValidP521XStrict x)) → 19929 ≤ W) ∧
     (∀ C : MCCircuit 520 1, (C.computes fun x _ => isValidP521XMod 520 x) → 15 ≤ mcCircuitHelperCount C) ∧
     (∀ C : MCCircuit 521 1, (C.computes fun x _ => isValidP521XStrict x) → 15 ≤ mcCircuitHelperCount C) ∧
     (∀ W, ComputedByIntThresholdOfPolyDeg 3 W (fun x => boolSign (isValidP521XMod 520 x)) → 45 ≤ W) ∧
     (∀ W, ComputedByIntThresholdOfPolyDeg 3 W (fun x => boolSign (isValidP521XStrict x)) → 48 ≤ W)) :=
  ⟨p521_globallyShiftSmooth,
   p521_cubic_ne_zero,
   secp256k1_globallyShiftSmooth,
   secp256k1_cubic_ne_zero,
   ⟨fun _ h => secp256k1_255_thr_poly2_ge_69 h,
    fun _ h => secp256k1_256_strict_thr_poly2_ge_79 h,
    secp256k1_255_helper_ands_ge_7,
    secp256k1_256_strict_helper_ands_ge_7,
    fun _ h => secp256k1_255_thr_poly3_ge_5 h,
    fun _ h => secp256k1_256_strict_thr_poly3_ge_5 h⟩,
   ⟨fun _ h => p521_520_thr_poly2_ge_17330 h,
    fun _ h => p521_521_strict_thr_poly2_ge_19929 h,
    p521_520_helper_ands_ge_15,
    p521_521_strict_helper_ands_ge_15,
    fun _ h => p521_520_thr_poly3_ge_45 h,
    fun _ h => p521_521_strict_thr_poly3_ge_48 h⟩⟩

end Section4FlagshipFloors

end RhoFloor.Frontier.Track34
