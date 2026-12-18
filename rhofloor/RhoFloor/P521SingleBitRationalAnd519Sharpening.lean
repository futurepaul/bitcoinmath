module

public import RhoFloor.BitcoinPQShrincsVsP521Floor
public import RhoFloor.P521UnconditionalECPP
public import RhoFloor.P521ArithmeticVPFloor
public import RhoFloor.P521RationalAndDivisionGateFloor
public import RhoFloor.AlgebraicFloor
public import RhoFloor.ArithmeticVPFloor

/-!
# Shield 24: Single-Bit Hard-Core `LSB` Rational/Division-Gate Floors on `NIST P-521` & Unconditional Translation-by-`G` (`n ≤ 6D + 3`) Border Arithmetic Sharpening (`517 → 519` on `P-521`, `252 → 254` on `secp256k1`)

This self-contained, 0-`sorry`, 0-`native_decide` Lean 4 module (strictly within
`[propext, Classical.choice, Quot.sound]`, zero custom axioms, **100% unconditional**)
delivers two major algebraic / arithmetic-circuit breakthroughs:

1. **Section 1 — Single-Bit Hard-Core `LSB` Rational-Function & Division-Gate Floors on Literal
   `NIST P-521` (Lifting `RationalBitFloor.lean`):**
   * Proves `p521_lsb_enc_rat_sharp_bound`: for ANY distinct two-value field encoding
     `c₀ ≠ c₁ ∈ ZMod p521_p`, ANY rational function `P / Q`, and ANY subset `S ⊆ Icc 1 (p521_n - 1)`
     of size `(p521_n - 1) / 2 + E`, **`E ≤ 6 * max P.totalDegree Q.totalDegree`** (and
     **`E ≤ 3 * P.totalDegree`** for pure polynomials `Q = 1`).
   * **Exact single-bit `LSB` on `NIST P-521` (`S = Icc 1 (p521_n - 1)`):**
     - Rational functions & division-gate circuits (`P521RatArithCircuit`):
       **`2 ^ 516 < max P.totalDegree Q.totalDegree`** and **`517 ≤ C.depth`** (`+264` over `secp256k1`!).
     - Pure polynomials: **`2 ^ 517 < P.totalDegree`**.
   * **`1/2 + 2⁻⁶⁴`-correlated `LSB` on `NIST P-521` (`(p521_n - 1) / 2 + 2 ^ 455 ≤ |S|`):**
     - Rational functions & division-gate circuits:
       **`2 ^ 452 < max P.totalDegree Q.totalDegree`** and **`453 ≤ C.depth`** (`+264` over `secp256k1`!).

2. **Section 2 — Unconditional Translation-by-`G` (`n ≤ 6D + 3`) Elementary Polynomial Engine
   over Any Field `K` (`shortWeierstrass_translation_by_G_degree_bound`):**
   * Replaces the doubling map `[2]` (degree 4, constant `24`) with translation `τ_G : P ↦ P + G`
     (an automorphism of `E`, degree 2) via exact pole-order clearing `(X - x_G)^m`, explicit
     point evaluation at `-G = (x_G, -y_G)` (zero function fields or `AdjoinRoot`!), exact
     order-`m` norm cancellation `(X - x_G)^m ∣ ceNorm F` via `VanishesAtG`, and double-root
     counting `(X - x_k)^2 ∣ M` across `k ∈ Icc 2 ((N - 1)/2)`:
     **`N ≤ 6 * P.totalDegree + 3`**!

3. **Section 3 — Headline Sharpened Border Arithmetic-Circuit Floors (`519` on `NIST P-521`,
   `254` on `secp256k1`):**
   * **Literal `NIST P-521` (`p521_exact_ecdlp_border_floor_519`):**
     `2 ^ 518 < P.totalDegree`, hence EVERY straight-line arithmetic program (`ValiantCircuit`)
     computing exact `NIST P-521` ECDLP — even in **border** (Laurent-series / approximate)
     complexity — requires **`519 ≤ mulSize ∧ 519 ≤ mulDepth`** (upgrading `517 → 519`, just
     **1 gate below the compiled `520` degree-method ceiling** `p521_exact_interpolant_degree_ceiling`!).
   * **Bitcoin `secp256k1` (`secp256k1_exact_ecdlp_border_floor_254`):**
     `2 ^ 253 < P.totalDegree`, hence EVERY border `ValiantCircuit` computing exact `secp256k1`
     ECDLP requires **`254 ≤ mulSize ∧ 254 ≤ mulDepth`** (upgrading `252 → 254`!).
   *(Functional agreement at the `n - 1` non-identity points; algebraic model over `𝔽_p`; implies
   nothing about Boolean circuit size.)*
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

namespace RhoFloor.P521SingleBitRationalAnd519Sharpening

open scoped BigOperators Polynomial Classical
open RhoFloor.BitcoinPQShrincsVsP521Floor
open RhoFloor.P521UnconditionalECPP
open RhoFloor.P521ArithmeticVPFloor
open RhoFloor.P521RationalAndDivisionGateFloor

/-! ## Section 1: Single-Bit Hard-Core `LSB` Rational-Function & Division-Gate Floors on `NIST P-521` -/

/-- Canonical two-value field encoding of `k % 2` using distinct `c₀, c₁ ∈ ZMod p521_p`. -/
def p521BitEnc (c₀ c₁ : ZMod p521_p) (k : ℕ) : ZMod p521_p :=
  if k % 2 = 0 then c₀ else c₁

/-- A rational function `P / Q` over `ZMod p521_p` matches `p521BitEnc c₀ c₁ k` at `k • p521_G`. -/
def P521RatMatchesBitEncAt (P Q : MvPolynomial (Fin 2) (ZMod p521_p))
    (c₀ c₁ : ZMod p521_p) (k : ℕ) : Prop :=
  MvPolynomial.eval ![pt521X k, pt521Y k] Q ≠ 0 ∧
  MvPolynomial.eval ![pt521X k, pt521Y k] P / MvPolynomial.eval ![pt521X k, pt521Y k] Q =
    p521BitEnc c₀ c₁ k

section OpaqueCurveReduce

variable {K : Type*} [Field K]

/-- Generic curve cubic `X³ + aX + b` over any field `K`. -/
noncomputable def weierH (a b : K) : K[X] :=
  Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X + Polynomial.C b

theorem weierH_natDegree (a b : K) : (weierH a b).natDegree = 3 := by
  unfold weierH
  have hlow : (Polynomial.C a * Polynomial.X + Polynomial.C b : K[X]).natDegree < 3 := by
    have h1 : (Polynomial.C a * Polynomial.X : K[X]).natDegree ≤ 1 := by
      have := Polynomial.natDegree_mul_le (p := Polynomial.C a) (q := Polynomial.X)
      simp only [Polynomial.natDegree_C, Polynomial.natDegree_X] at this; omega
    have h2 : (Polynomial.C b : K[X]).natDegree ≤ 0 := by simp
    have h3 := Polynomial.natDegree_add_le (Polynomial.C a * Polynomial.X) (Polynomial.C b)
    omega
  have heq : Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X + Polynomial.C b =
      Polynomial.X ^ 3 + (Polynomial.C a * Polynomial.X + Polynomial.C b) := by ring
  rw [heq, Polynomial.natDegree_add_eq_left_of_natDegree_lt
    (by rw [Polynomial.natDegree_X_pow]; exact hlow), Polynomial.natDegree_X_pow]

theorem weierH_ne_zero (a b : K) : weierH a b ≠ 0 := by
  intro h0
  have := weierH_natDegree a b
  rw [h0, Polynomial.natDegree_zero] at this
  omega

theorem eval_weierH (a b x : K) : (weierH a b).eval x = x ^ 3 + a * x + b := by
  simp [weierH]

theorem weier_odd_degree_obstruction_ne_zero (a b : K) {M N : K[X]} {c : K}
    (hN : N ≠ 0) (hc : c ≠ 0) :
    weierH a b * M ^ 2 - Polynomial.C c * N ^ 2 ≠ 0 := by
  intro heq
  have heq' : weierH a b * M ^ 2 = Polynomial.C c * N ^ 2 := sub_eq_zero.mp heq
  have hM : M ≠ 0 := by
    intro hM0
    rw [hM0, zero_pow (by decide), mul_zero] at heq'
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr hc) (pow_ne_zero 2 hN) heq'.symm
  have hdL : (weierH a b * M ^ 2).natDegree = 3 + 2 * M.natDegree := by
    rw [Polynomial.natDegree_mul (weierH_ne_zero a b) (pow_ne_zero 2 hM),
      weierH_natDegree, Polynomial.natDegree_pow]
  have hdR : (Polynomial.C c * N ^ 2).natDegree = 2 * N.natDegree := by
    rw [Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr hc) (pow_ne_zero 2 hN),
      Polynomial.natDegree_C, zero_add, Polynomial.natDegree_pow]
  have hdeg := congrArg Polynomial.natDegree heq'
  rw [hdL, hdR] at hdeg
  omega

theorem weier_curve_norm_ne_zero (a b : K) {M N : K[X]} (hne : M ≠ 0 ∨ N ≠ 0) :
    M ^ 2 - weierH a b * N ^ 2 ≠ 0 := by
  intro heq
  have heq' : M ^ 2 = weierH a b * N ^ 2 := sub_eq_zero.mp heq
  have hN : N ≠ 0 := by
    intro hN0
    rw [hN0, zero_pow (by decide), mul_zero] at heq'
    have hM0 : M = 0 := eq_zero_of_pow_eq_zero heq'
    rcases hne with hM | hN' <;> contradiction
  have hM : M ≠ 0 := by
    intro hM0
    rw [hM0, zero_pow (by decide)] at heq'
    exact mul_ne_zero (weierH_ne_zero a b) (pow_ne_zero 2 hN) heq'.symm
  have hdL : (M ^ 2).natDegree = 2 * M.natDegree := Polynomial.natDegree_pow M 2
  have hdR : (weierH a b * N ^ 2).natDegree = 3 + 2 * N.natDegree := by
    rw [Polynomial.natDegree_mul (weierH_ne_zero a b) (pow_ne_zero 2 hN),
      weierH_natDegree, Polynomial.natDegree_pow]
  have hdeg := congrArg Polynomial.natDegree heq'
  rw [hdL, hdR] at hdeg
  omega

private theorem natDegree_weierReduce_term_le (a b : K) (P : MvPolynomial (Fin 2) K)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ P.support) :
    (Polynomial.C (P.coeff m) * Polynomial.X ^ (m 0) * weierH a b ^ (m 1 / 2)).natDegree ≤
      m 0 + 3 * (m 1 / 2) ∧ m 0 + m 1 ≤ P.totalDegree := by
  have hsum : m 0 + m 1 ≤ P.totalDegree := by
    have h := MvPolynomial.le_totalDegree hm
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h
  have hterm : (Polynomial.C (P.coeff m) * Polynomial.X ^ (m 0) *
      weierH a b ^ (m 1 / 2)).natDegree ≤ m 0 + 3 * (m 1 / 2) := by
    calc (Polynomial.C (P.coeff m) * Polynomial.X ^ (m 0) * weierH a b ^ (m 1 / 2)).natDegree
        ≤ (Polynomial.C (P.coeff m) * Polynomial.X ^ (m 0)).natDegree +
            (weierH a b ^ (m 1 / 2)).natDegree := Polynomial.natDegree_mul_le
      _ ≤ ((Polynomial.C (P.coeff m)).natDegree + (Polynomial.X ^ (m 0) : K[X]).natDegree) +
            (m 1 / 2) * (weierH a b).natDegree :=
          Nat.add_le_add Polynomial.natDegree_mul_le Polynomial.natDegree_pow_le
      _ ≤ (0 + m 0) + (m 1 / 2) * 3 := by
          rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow, weierH_natDegree]
      _ = m 0 + 3 * (m 1 / 2) := by ring
  exact ⟨hterm, hsum⟩

noncomputable def weierReduceA (a b : K) (P : MvPolynomial (Fin 2) K) : K[X] :=
  ∑ m ∈ P.support,
    if m 1 % 2 = 0 then
      Polynomial.C (P.coeff m) * Polynomial.X ^ (m 0) * weierH a b ^ (m 1 / 2)
    else 0

noncomputable def weierReduceB (a b : K) (P : MvPolynomial (Fin 2) K) : K[X] :=
  ∑ m ∈ P.support,
    if m 1 % 2 = 1 then
      Polynomial.C (P.coeff m) * Polynomial.X ^ (m 0) * weierH a b ^ (m 1 / 2)
    else 0

theorem eval_weierReduce (a b : K) (P : MvPolynomial (Fin 2) K) {x y : K}
    (hcurve : y ^ 2 = x ^ 3 + a * x + b) :
    MvPolynomial.eval ![x, y] P = (weierReduceA a b P).eval x + y * (weierReduceB a b P).eval x := by
  rw [MvPolynomial.eval_eq']
  unfold weierReduceA weierReduceB
  have hev : ∀ (f : (Fin 2 →₀ ℕ) → K[X]),
      Polynomial.eval x (∑ m ∈ P.support, f m) = ∑ m ∈ P.support, Polynomial.eval x (f m) :=
    fun f => map_sum (Polynomial.evalRingHom x) f P.support
  rw [hev, hev, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hprod : (∏ i : Fin 2, (![x, y] i) ^ m i) = x ^ m 0 * y ^ m 1 := by
    rw [Fin.prod_univ_two]; rfl
  rw [hprod]
  rcases Nat.mod_two_eq_zero_or_one (m 1) with h0 | h1
  · simp only [h0, ↓reduceIte, zero_ne_one, Polynomial.eval_zero, mul_zero, add_zero,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, eval_weierH]
    rw [← hcurve, ← pow_mul, show 2 * (m 1 / 2) = m 1 by omega]; ring
  · simp only [h1, one_ne_zero, ↓reduceIte, Polynomial.eval_zero, zero_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, eval_weierH]
    rw [← hcurve, ← pow_mul]
    have hexp : y * (y ^ (2 * (m 1 / 2))) = y ^ m 1 := by
      rw [← pow_succ', show 2 * (m 1 / 2) + 1 = m 1 by omega]
    calc P.coeff m * (x ^ m 0 * y ^ m 1)
        = P.coeff m * (x ^ m 0 * (y * y ^ (2 * (m 1 / 2)))) := by rw [hexp]
      _ = y * (P.coeff m * x ^ m 0 * y ^ (2 * (m 1 / 2))) := by ring

theorem two_mul_natDegree_weierReduceA_le (a b : K) (P : MvPolynomial (Fin 2) K) :
    2 * (weierReduceA a b P).natDegree ≤ 3 * P.totalDegree := by
  have hdeg : (weierReduceA a b P).natDegree ≤ 3 * P.totalDegree / 2 :=
    Polynomial.natDegree_sum_le_of_forall_le P.support _ fun m hm => by
      split_ifs with heven
      · obtain ⟨hterm, hsum⟩ := natDegree_weierReduce_term_le a b P hm; omega
      · simp
  omega

theorem two_mul_natDegree_weierReduceB_add_three_le (a b : K) (P : MvPolynomial (Fin 2) K)
    (hB : weierReduceB a b P ≠ 0) :
    2 * (weierReduceB a b P).natDegree + 3 ≤ 3 * P.totalDegree := by
  have hP_pos : 1 ≤ P.totalDegree := by
    by_contra h0
    apply hB; unfold weierReduceB
    refine Finset.sum_eq_zero fun m hm => ?_
    have hsum := (natDegree_weierReduce_term_le a b P hm).2
    have hm1 : m 1 = 0 := by omega
    simp [hm1]
  have hdeg : (weierReduceB a b P).natDegree ≤ (3 * P.totalDegree - 3) / 2 :=
    Polynomial.natDegree_sum_le_of_forall_le P.support _ fun m hm => by
      split_ifs with hodd
      · obtain ⟨hterm, hsum⟩ := natDegree_weierReduce_term_le a b P hm; omega
      · simp
  omega

/-- Generic opaque-field single-bit rational-function degree bound from negation pairs:
if `P / Q` takes opposite values `c₀ ≠ c₁` on each of `pairs.card` negation pairs
`(x_k, ±y_k)` with distinct `x_k`, then
`pairs.card ≤ 3 * Q.totalDegree + 3 * max P.totalDegree Q.totalDegree`! -/
theorem weier_bitEnc_rat_pairs_le (a b c₀ c₁ : K) (hc : c₀ ≠ c₁)
    (P Q : MvPolynomial (Fin 2) K)
    (pairs : Finset ℕ) (ptX ptY : ℕ → K)
    (hinj : Set.InjOn ptX (pairs : Set ℕ))
    (hpair : ∀ k ∈ pairs,
      ptY k ^ 2 = ptX k ^ 3 + a * ptX k + b ∧
      MvPolynomial.eval ![ptX k, ptY k] Q ≠ 0 ∧
      MvPolynomial.eval ![ptX k, -ptY k] Q ≠ 0 ∧
      (MvPolynomial.eval ![ptX k, ptY k] P / MvPolynomial.eval ![ptX k, ptY k] Q -
       MvPolynomial.eval ![ptX k, -ptY k] P / MvPolynomial.eval ![ptX k, -ptY k] Q) ^ 2 =
        (c₁ - c₀) ^ 2) :
    pairs.card ≤ 3 * Q.totalDegree + 3 * max P.totalDegree Q.totalDegree := by
  classical
  by_cases hEmpty : pairs = ∅
  · simp [hEmpty]
  · obtain ⟨k₀, hk₀⟩ := Finset.nonempty_iff_ne_empty.mpr hEmpty
    let A₀ := weierReduceA a b P
    let A₁ := weierReduceB a b P
    let B₀ := weierReduceA a b Q
    let B₁ := weierReduceB a b Q
    let NQ : K[X] := B₀ ^ 2 - weierH a b * B₁ ^ 2
    let M : K[X] := Polynomial.C 2 * (A₁ * B₀ - A₀ * B₁)
    let Φ : K[X] := weierH a b * M ^ 2 - Polynomial.C ((c₁ - c₀) ^ 2) * NQ ^ 2
    have hNQ_ne : NQ ≠ 0 := by
      have hk := hpair k₀ hk₀
      have hQp : MvPolynomial.eval ![ptX k₀, ptY k₀] Q = B₀.eval (ptX k₀) + ptY k₀ * B₁.eval (ptX k₀) :=
        eval_weierReduce a b Q hk.1
      have hQm : MvPolynomial.eval ![ptX k₀, -ptY k₀] Q = B₀.eval (ptX k₀) - ptY k₀ * B₁.eval (ptX k₀) := by
        have hneg : (-ptY k₀) ^ 2 = ptX k₀ ^ 3 + a * ptX k₀ + b := by rw [neg_sq]; exact hk.1
        rw [eval_weierReduce a b Q hneg]; ring
      intro h0
      have hev : NQ.eval (ptX k₀) = 0 := by rw [h0]; simp
      have hprod : NQ.eval (ptX k₀) =
          MvPolynomial.eval ![ptX k₀, ptY k₀] Q * MvPolynomial.eval ![ptX k₀, -ptY k₀] Q := by
        rw [hQp, hQm]
        simp only [NQ, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul, eval_weierH, ← hk.1]
        ring
      rw [hprod] at hev
      exact mul_ne_zero hk.2.1 hk.2.2.1 hev
    have hc2_ne : (c₁ - c₀) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hc.symm)
    have hΦ_ne : Φ ≠ 0 := weier_odd_degree_obstruction_ne_zero a b hNQ_ne hc2_ne
    have hΦ_root : ∀ k ∈ pairs, Φ.eval (ptX k) = 0 := by
      intro k hk
      obtain ⟨hcurve, hQp_ne, hQm_ne, hdiff⟩ := hpair k hk
      have hneg : (-ptY k) ^ 2 = ptX k ^ 3 + a * ptX k + b := by rw [neg_sq]; exact hcurve
      have hPp := eval_weierReduce a b P hcurve
      have hPm := eval_weierReduce a b P hneg
      have hQp := eval_weierReduce a b Q hcurve
      have hQm := eval_weierReduce a b Q hneg
      have hprod : NQ.eval (ptX k) =
          MvPolynomial.eval ![ptX k, ptY k] Q * MvPolynomial.eval ![ptX k, -ptY k] Q := by
        rw [hQp, hQm]
        simp only [NQ, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul, eval_weierH, ← hcurve]
        ring
      have hnum : MvPolynomial.eval ![ptX k, ptY k] P * MvPolynomial.eval ![ptX k, -ptY k] Q -
          MvPolynomial.eval ![ptX k, -ptY k] P * MvPolynomial.eval ![ptX k, ptY k] Q =
          ptY k * M.eval (ptX k) := by
        rw [hPp, hPm, hQp, hQm]
        simp only [M, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub]
        ring
      have hfrac : (MvPolynomial.eval ![ptX k, ptY k] P / MvPolynomial.eval ![ptX k, ptY k] Q -
          MvPolynomial.eval ![ptX k, -ptY k] P / MvPolynomial.eval ![ptX k, -ptY k] Q) *
          NQ.eval (ptX k) = ptY k * M.eval (ptX k) := by
        rw [hprod, ← hnum]
        field_simp [hQp_ne, hQm_ne]
      have hsq := congrArg (· ^ 2) hfrac
      rw [mul_pow, hdiff, mul_pow, hcurve] at hsq
      simp only [Φ, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, eval_weierH]
      linear_combination -hsq
    have hNQ_deg : NQ.natDegree ≤ 3 * Q.totalDegree := by
      have hB0 : (B₀ ^ 2).natDegree ≤ 3 * Q.totalDegree := by
        have h1 := Polynomial.natDegree_pow_le (p := B₀) (n := 2)
        have h2 := two_mul_natDegree_weierReduceA_le a b Q
        dsimp only [B₀] at h1 ⊢; omega
      have hB1 : (weierH a b * B₁ ^ 2).natDegree ≤ 3 * Q.totalDegree := by
        by_cases h0 : B₁ = 0
        · simp [h0]
        · have h1 := Polynomial.natDegree_mul_le (p := weierH a b) (q := B₁ ^ 2)
          have h2 := Polynomial.natDegree_pow_le (p := B₁) (n := 2)
          have h3 := two_mul_natDegree_weierReduceB_add_three_le a b Q h0
          rw [weierH_natDegree] at h1
          dsimp only [B₁] at h1 h2 ⊢; omega
      exact le_trans (Polynomial.natDegree_sub_le _ _) (max_le hB0 hB1)
    have hM_deg : 2 * M.natDegree + 3 ≤ 3 * (P.totalDegree + Q.totalDegree) ∨ M = 0 := by
      by_cases hM0 : M = 0
      · exact Or.inr hM0
      · left
        have h1 : (A₁ * B₀).natDegree * 2 + 3 ≤ 3 * (P.totalDegree + Q.totalDegree) ∨ A₁ * B₀ = 0 := by
          by_cases hA1 : A₁ = 0
          · exact Or.inr (by simp [hA1])
          · left
            have hd := Polynomial.natDegree_mul_le (p := A₁) (q := B₀)
            have hA := two_mul_natDegree_weierReduceB_add_three_le a b P hA1
            have hB := two_mul_natDegree_weierReduceA_le a b Q
            dsimp only [A₁, B₀] at hd ⊢; omega
        have h2 : (A₀ * B₁).natDegree * 2 + 3 ≤ 3 * (P.totalDegree + Q.totalDegree) ∨ A₀ * B₁ = 0 := by
          by_cases hB1 : B₁ = 0
          · exact Or.inr (by simp [hB1])
          · left
            have hd := Polynomial.natDegree_mul_le (p := A₀) (q := B₁)
            have hA := two_mul_natDegree_weierReduceA_le a b P
            have hB := two_mul_natDegree_weierReduceB_add_three_le a b Q hB1
            dsimp only [A₀, B₁] at hd ⊢; omega
        have hC2 : M.natDegree ≤ (A₁ * B₀ - A₀ * B₁).natDegree := by
          have := Polynomial.natDegree_mul_le (p := Polynomial.C (2 : K)) (q := A₁ * B₀ - A₀ * B₁)
          simp only [Polynomial.natDegree_C, zero_add] at this; exact this
        have hsub_ne : A₁ * B₀ - A₀ * B₁ ≠ 0 := fun h0 => hM0 (by simp [M, h0])
        rcases h1 with h1 | h1
        · rcases h2 with h2 | h2
          · have hs := Polynomial.natDegree_sub_le (A₁ * B₀) (A₀ * B₁); omega
          · rw [h2, sub_zero] at hC2; omega
        · rcases h2 with h2 | h2
          · rw [h1, zero_sub, Polynomial.natDegree_neg] at hC2; omega
          · exfalso; exact hsub_ne (by rw [h1, h2, sub_self])
    have hΦ_deg : Φ.natDegree ≤ 3 * Q.totalDegree + 3 * max P.totalDegree Q.totalDegree := by
      have hR : (Polynomial.C ((c₁ - c₀) ^ 2) * NQ ^ 2).natDegree ≤ 6 * Q.totalDegree := by
        have h1 := Polynomial.natDegree_mul_le (p := Polynomial.C ((c₁ - c₀) ^ 2)) (q := NQ ^ 2)
        have h2 := Polynomial.natDegree_pow_le (p := NQ) (n := 2)
        simp only [Polynomial.natDegree_C, zero_add] at h1; omega
      have hL : (weierH a b * M ^ 2).natDegree ≤ 3 * (P.totalDegree + Q.totalDegree) := by
        rcases hM_deg with hM | hM0
        · have h1 := Polynomial.natDegree_mul_le (p := weierH a b) (q := M ^ 2)
          have h2 := Polynomial.natDegree_pow_le (p := M) (n := 2)
          rw [weierH_natDegree] at h1; omega
        · simp [hM0]
      have hsub : Φ.natDegree ≤
          max (weierH a b * M ^ 2).natDegree (Polynomial.C ((c₁ - c₀) ^ 2) * NQ ^ 2).natDegree :=
        Polynomial.natDegree_sub_le _ _
      omega
    have hcard_le : pairs.card ≤ Φ.roots.toFinset.card := by
      rw [← Finset.card_image_of_injOn hinj]
      refine Finset.card_le_card fun x hx => ?_
      rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hΦ_ne).mpr (hΦ_root k hk))
    exact hcard_le.trans ((Multiset.toFinset_card_le Φ.roots).trans
      ((Polynomial.card_roots' Φ).trans hΦ_deg))

end OpaqueCurveReduce

private theorem p521_negation_pair_pigeonhole (S : Finset ℕ) (E : ℕ)
    (hS_sub : S ⊆ Finset.Icc 1 (p521_n - 1))
    (hcard : (p521_n - 1) / 2 + E ≤ S.card) :
    E ≤ ((Finset.Icc 1 ((p521_n - 1) / 2)).filter fun k => k ∈ S ∧ p521_n - k ∈ S).card := by
  have hn_odd : p521_n % 2 = 1 := by decide
  let half := Finset.Icc 1 ((p521_n - 1) / 2)
  let S₁ := half.filter fun k => k ∈ S
  let S₂ := half.filter fun k => p521_n - k ∈ S
  let S_lo := S.filter fun m => m ≤ (p521_n - 1) / 2
  let S_hi := S.filter fun m => (p521_n - 1) / 2 < m
  have hS_split : S.card = S_lo.card + S_hi.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext m
      simp only [S_lo, S_hi, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hm; rcases le_or_gt m ((p521_n - 1) / 2) with hle | hgt
        · exact Or.inl ⟨hm, hle⟩
        · exact Or.inr ⟨hm, hgt⟩
      · rintro (⟨hm, _⟩ | ⟨hm, _⟩) <;> exact hm
    · rw [Finset.disjoint_left]; intro m h1 h2
      simp only [S_lo, S_hi, Finset.mem_filter] at h1 h2; omega
  have hS₁_eq : S₁ = S_lo := by
    ext k; simp only [S₁, S_lo, half, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨_, hle⟩, hkS⟩; exact ⟨hkS, hle⟩
    · rintro ⟨hkS, hle⟩; have hk := Finset.mem_Icc.mp (hS_sub hkS); exact ⟨⟨hk.1, hle⟩, hkS⟩
  have hS₂_card : S₂.card = S_hi.card := by
    refine Finset.card_bij (fun k _ => p521_n - k) ?_ ?_ ?_
    · intro k hk; simp only [S₂, S_hi, half, Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      exact ⟨hk.2, by omega⟩
    · intro k₁ hk₁ k₂ hk₂ heq; simp only [S₂, half, Finset.mem_filter, Finset.mem_Icc] at hk₁ hk₂; omega
    · intro m hm; simp only [S_hi, Finset.mem_filter] at hm
      have hm_icc := Finset.mem_Icc.mp (hS_sub hm.1)
      refine ⟨p521_n - m, ?_, by omega⟩
      simp only [S₂, half, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [show p521_n - (p521_n - m) = m by omega]
      exact hm.1
  have hS_sum : S.card = S₁.card + S₂.card := by rw [hS_split, hS₁_eq, hS₂_card]
  have hpair_eq : S₁ ∩ S₂ = half.filter fun k => k ∈ S ∧ p521_n - k ∈ S := by
    ext k; simp only [S₁, S₂, Finset.mem_inter, Finset.mem_filter]; tauto
  have hunion_sub : S₁ ∪ S₂ ⊆ half := by
    intro k hk; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter] at hk
    rcases hk with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
  have hunion_le : (S₁ ∪ S₂).card ≤ (p521_n - 1) / 2 :=
    (Finset.card_le_card hunion_sub).trans (by simp only [half, Nat.card_Icc]; omega)
  have hie := Finset.card_union_add_card_inter S₁ S₂
  rw [hpair_eq] at hie; dsimp only [half] at hie; omega

/-- **HEADLINE — Sharp Master Single-Bit Rational Advantage Bound on Literal `NIST P-521`:**
For ANY distinct field encodings `c₀ ≠ c₁ ∈ ZMod p521_p`, ANY bivariate rational function `P / Q`,
and ANY subset `S ⊆ Icc 1 (p521_n - 1)` of size `(p521_n - 1) / 2 + E` on which `P / Q` computes
`lsb(k)` encoded as `(c₀, c₁)`:
`E ≤ 3 * Q.totalDegree + 3 * max P.totalDegree Q.totalDegree ≤ 6 * max P.totalDegree Q.totalDegree`! -/
theorem p521_lsb_enc_rat_sharp_bound
    (c₀ c₁ : ZMod p521_p) (hc : c₀ ≠ c₁)
    (P Q : MvPolynomial (Fin 2) (ZMod p521_p))
    (S : Finset ℕ) (E : ℕ)
    (hS_sub : S ⊆ Finset.Icc 1 (p521_n - 1))
    (hcard : (p521_n - 1) / 2 + E ≤ S.card)
    (hmatch : ∀ k ∈ S, P521RatMatchesBitEncAt P Q c₀ c₁ k) :
    E ≤ 3 * Q.totalDegree + 3 * max P.totalDegree Q.totalDegree ∧
    E ≤ 6 * max P.totalDegree Q.totalDegree := by
  have hn_odd : p521_n % 2 = 1 := by decide
  let pairs := (Finset.Icc 1 ((p521_n - 1) / 2)).filter fun k => k ∈ S ∧ p521_n - k ∈ S
  have hE_le : E ≤ pairs.card := p521_negation_pair_pigeonhole S E hS_sub hcard
  have hinj : Set.InjOn pt521X (pairs : Set ℕ) :=
    pt521X_injOn_half.mono fun k hk => Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hk)).1
  have hpair_ok : ∀ k ∈ pairs,
      pt521Y k ^ 2 = pt521X k ^ 3 + (-3 : ZMod p521_p) * pt521X k + (p521_b : ZMod p521_p) ∧
      MvPolynomial.eval ![pt521X k, pt521Y k] Q ≠ 0 ∧
      MvPolynomial.eval ![pt521X k, -pt521Y k] Q ≠ 0 ∧
      (MvPolynomial.eval ![pt521X k, pt521Y k] P / MvPolynomial.eval ![pt521X k, pt521Y k] Q -
       MvPolynomial.eval ![pt521X k, -pt521Y k] P / MvPolynomial.eval ![pt521X k, -pt521Y k] Q) ^ 2 =
        (c₁ - c₀) ^ 2 := by
    intro k hk
    obtain ⟨hk_half, hkS, hnkS⟩ := Finset.mem_filter.mp hk
    obtain ⟨hk1, hk_le⟩ := Finset.mem_Icc.mp hk_half
    have hkn : k < p521_n := by omega
    obtain ⟨_, _, _, hcurve⟩ := pt521_spec hk1 hkn
    obtain ⟨hX_neg, hY_neg⟩ := pt521_neg hk1 hkn
    obtain ⟨hQ1, hR1⟩ := hmatch k hkS
    obtain ⟨hQ2, hR2⟩ := hmatch (p521_n - k) hnkS
    rw [hX_neg, hY_neg] at hQ2 hR2
    refine ⟨by rw [hcurve]; unfold hVal; ring, hQ1, hQ2, ?_⟩
    rw [hR1, hR2]
    unfold p521BitEnc
    rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
    · have hneg1 : (p521_n - k) % 2 = 1 := by omega
      simp only [h0, ↓reduceIte, hneg1, one_ne_zero]; ring
    · have hneg0 : (p521_n - k) % 2 = 0 := by omega
      simp only [h1, one_ne_zero, ↓reduceIte, hneg0]
  have hbound := weier_bitEnc_rat_pairs_le (-3 : ZMod p521_p) (p521_b : ZMod p521_p)
    c₀ c₁ hc P Q pairs pt521X pt521Y hinj hpair_ok
  have h1 : E ≤ 3 * Q.totalDegree + 3 * max P.totalDegree Q.totalDegree := hE_le.trans hbound
  exact ⟨h1, by omega⟩

/-- **HEADLINE — Exact Single-Bit `LSB` Rational-Function & Division-Gate Circuit Floor on Literal
`NIST P-521` (`maxDeg > 2^516`, `depth ≥ 517`, poly `totalDegree > 2^517`):** -/
theorem p521_exact_lsb_rat_and_div_circuit_floor
    (c₀ c₁ : ZMod p521_p) (hc : c₀ ≠ c₁) :
    (∀ P Q : MvPolynomial (Fin 2) (ZMod p521_p),
      (∀ k, 1 ≤ k → k < p521_n → P521RatMatchesBitEncAt P Q c₀ c₁ k) →
      2 ^ 516 < max P.totalDegree Q.totalDegree) ∧
    (∀ P : MvPolynomial (Fin 2) (ZMod p521_p),
      (∀ k, 1 ≤ k → k < p521_n → MvPolynomial.eval ![pt521X k, pt521Y k] P = p521BitEnc c₀ c₁ k) →
      2 ^ 517 < P.totalDegree) ∧
    (∀ C : P521RatArithCircuit,
      (∀ k, 1 ≤ k → k < p521_n → C.evalOpt (pt521X k) (pt521Y k) = some (p521BitEnc c₀ c₁ k)) →
      517 ≤ C.depth) := by
  have hn_ge : 1 ≤ p521_n := by decide
  have hn_odd : p521_n % 2 = 1 := by decide
  have hE_exact : (p521_n - 1) / 2 + (p521_n - 1) / 2 ≤ (Finset.Icc 1 (p521_n - 1)).card := by
    rw [Nat.card_Icc]; omega
  have h516 : 6 * 2 ^ 516 < (p521_n - 1) / 2 := by decide
  have h517 : 3 * 2 ^ 517 < (p521_n - 1) / 2 := by decide
  have hrat : ∀ P Q : MvPolynomial (Fin 2) (ZMod p521_p),
      (∀ k, 1 ≤ k → k < p521_n → P521RatMatchesBitEncAt P Q c₀ c₁ k) →
      2 ^ 516 < max P.totalDegree Q.totalDegree := by
    intro P Q hm
    have h := (p521_lsb_enc_rat_sharp_bound c₀ c₁ hc P Q (Finset.Icc 1 (p521_n - 1))
      ((p521_n - 1) / 2) Finset.Subset.rfl hE_exact fun k hk => by
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
        exact hm k h1 (by omega)).2
    omega
  refine ⟨hrat, ?_, ?_⟩
  · intro P hm
    have h := (p521_lsb_enc_rat_sharp_bound c₀ c₁ hc P 1 (Finset.Icc 1 (p521_n - 1))
      ((p521_n - 1) / 2) Finset.Subset.rfl hE_exact fun k hk => by
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
        refine ⟨by rw [map_one]; exact one_ne_zero, ?_⟩
        rw [map_one, div_one]
        exact hm k h1 (by omega)).1
    rw [MvPolynomial.totalDegree_one, mul_zero, zero_add, max_eq_left (Nat.zero_le _)] at h
    omega
  · intro C hC
    have hmax := hrat C.toRat.1 C.toRat.2 fun k hk1 hkn =>
      C.evalOpt_eq_div (pt521X k) (pt521Y k) (p521BitEnc c₀ c₁ k) (hC k hk1 hkn)
    exact C.depth_ge_of_deg_gt hmax

/-- **HEADLINE — `1/2 + 2⁻⁶⁴`-Correlated Single-Bit `LSB` Rational & Division-Circuit Floor on
Literal `NIST P-521` (`maxDeg > 2^452`, `depth ≥ 453`):** -/
theorem p521_tiny_adv_lsb_rat_and_div_circuit_floor
    (c₀ c₁ : ZMod p521_p) (hc : c₀ ≠ c₁)
    (S : Finset ℕ) (hS_sub : S ⊆ Finset.Icc 1 (p521_n - 1))
    (hcard : (p521_n - 1) / 2 + 2 ^ 455 ≤ S.card) :
    (∀ P Q : MvPolynomial (Fin 2) (ZMod p521_p),
      (∀ k ∈ S, P521RatMatchesBitEncAt P Q c₀ c₁ k) →
      2 ^ 452 < max P.totalDegree Q.totalDegree) ∧
    (∀ C : P521RatArithCircuit,
      (∀ k ∈ S, C.evalOpt (pt521X k) (pt521Y k) = some (p521BitEnc c₀ c₁ k)) →
      453 ≤ C.depth) := by
  have h452 : 6 * 2 ^ 452 < 2 ^ 455 := by decide
  have hrat : ∀ P Q : MvPolynomial (Fin 2) (ZMod p521_p),
      (∀ k ∈ S, P521RatMatchesBitEncAt P Q c₀ c₁ k) →
      2 ^ 452 < max P.totalDegree Q.totalDegree := by
    intro P Q hm
    have h := (p521_lsb_enc_rat_sharp_bound c₀ c₁ hc P Q S (2 ^ 455) hS_sub hcard hm).2
    omega
  refine ⟨hrat, fun C hC => ?_⟩
  have hmax := hrat C.toRat.1 C.toRat.2 fun k hk =>
    C.evalOpt_eq_div (pt521X k) (pt521Y k) (p521BitEnc c₀ c₁ k) (hC k hk)
  exact C.depth_ge_of_deg_gt hmax

/-! ## Section 2: Unconditional Translation-by-`G` (`n ≤ 6D + 3`) Elementary Polynomial Engine -/

section TranslationByGEngine

variable {K : Type*} [Field K]

/-- Coordinate-ring element `u.1 + Y · u.2` modulo `Y² = X³ + aX + b` over any field `K`. -/
abbrev WCurveElem (K : Type*) [Field K] : Type _ := K[X] × K[X]

private noncomputable def wAdd (u v : WCurveElem K) : WCurveElem K := (u.1 + v.1, u.2 + v.2)
private noncomputable def wSub (u v : WCurveElem K) : WCurveElem K := (u.1 - v.1, u.2 - v.2)
private noncomputable def wScale (s : K[X]) (u : WCurveElem K) : WCurveElem K := (s * u.1, s * u.2)
private noncomputable def wMul (a b : K) (u v : WCurveElem K) : WCurveElem K :=
  (u.1 * v.1 + weierH a b * (u.2 * v.2), u.1 * v.2 + u.2 * v.1)
private noncomputable def wPow (a b : K) (u : WCurveElem K) : ℕ → WCurveElem K
  | 0 => (1, 0)
  | k + 1 => wMul a b (wPow a b u k) u
private noncomputable def wNorm (a b : K) (u : WCurveElem K) : K[X] :=
  u.1 ^ 2 - weierH a b * u.2 ^ 2
private def wEval (u : WCurveElem K) (x y : K) : K :=
  u.1.eval x + y * u.2.eval x
private noncomputable def wSum (m : ℕ) (g : ℕ → WCurveElem K) : WCurveElem K :=
  (∑ i ∈ Finset.range m, (g i).1, ∑ i ∈ Finset.range m, (g i).2)

private theorem wMul_comm (a b : K) (u v : WCurveElem K) : wMul a b u v = wMul a b v u := by
  apply Prod.ext <;> dsimp only [wMul] <;> ring

private theorem wMul_assoc (a b : K) (u v w : WCurveElem K) :
    wMul a b (wMul a b u v) w = wMul a b u (wMul a b v w) := by
  apply Prod.ext <;> dsimp only [wMul] <;> ring

private theorem wMul_add (a b : K) (u v w : WCurveElem K) :
    wMul a b u (wAdd v w) = wAdd (wMul a b u v) (wMul a b u w) := by
  apply Prod.ext <;> dsimp only [wMul, wAdd] <;> ring

private theorem wMul_sub (a b : K) (u v w : WCurveElem K) :
    wMul a b u (wSub v w) = wSub (wMul a b u v) (wMul a b u w) := by
  apply Prod.ext <;> dsimp only [wMul, wSub] <;> ring

private theorem wMul_scale (a b : K) (s : K[X]) (u v : WCurveElem K) :
    wMul a b u (wScale s v) = wScale s (wMul a b u v) := by
  apply Prod.ext <;> dsimp only [wMul, wScale] <;> ring

private theorem wPow_add (a b : K) (u : WCurveElem K) (m n : ℕ) :
    wPow a b u (m + n) = wMul a b (wPow a b u m) (wPow a b u n) := by
  induction n with
  | zero => apply Prod.ext <;> simp [wPow, wMul]
  | succ n ih => rw [Nat.add_succ, wPow, wPow, ih, wMul_assoc]

private theorem wNorm_mul (a b : K) (u v : WCurveElem K) :
    wNorm a b (wMul a b u v) = wNorm a b u * wNorm a b v := by
  dsimp only [wNorm, wMul]; ring

private theorem wNorm_pow (a b : K) (u : WCurveElem K) :
    ∀ k : ℕ, wNorm a b (wPow a b u k) = wNorm a b u ^ k
  | 0 => by simp [wPow, wNorm]
  | k + 1 => by rw [wPow, wNorm_mul, wNorm_pow a b u k, pow_succ]

private theorem wEval_add (u v : WCurveElem K) (x y : K) :
    wEval (wAdd u v) x y = wEval u x y + wEval v x y := by
  simp only [wEval, wAdd, Polynomial.eval_add]; ring

private theorem wEval_sub (u v : WCurveElem K) (x y : K) :
    wEval (wSub u v) x y = wEval u x y - wEval v x y := by
  simp only [wEval, wSub, Polynomial.eval_sub]; ring

private theorem wEval_scale (s : K[X]) (u : WCurveElem K) (x y : K) :
    wEval (wScale s u) x y = s.eval x * wEval u x y := by
  simp only [wEval, wScale, Polynomial.eval_mul]; ring

private theorem wEval_mul (a b : K) (u v : WCurveElem K) {x y : K}
    (hcurve : y ^ 2 = x ^ 3 + a * x + b) :
    wEval (wMul a b u v) x y = wEval u x y * wEval v x y := by
  simp only [wEval, wMul, Polynomial.eval_add, Polynomial.eval_mul, eval_weierH, ← hcurve]; ring

private theorem wEval_pow (a b : K) (u : WCurveElem K) {x y : K}
    (hcurve : y ^ 2 = x ^ 3 + a * x + b) :
    ∀ k : ℕ, wEval (wPow a b u k) x y = wEval u x y ^ k
  | 0 => by simp [wPow, wEval]
  | k + 1 => by rw [wPow, wEval_mul a b _ _ hcurve, wEval_pow a b u hcurve k, pow_succ]

private theorem wEval_wSum (m : ℕ) (g : ℕ → WCurveElem K) (x y : K) :
    wEval (wSum m g) x y = ∑ i ∈ Finset.range m, wEval (g i) x y := by
  simp only [wEval, wSum, Polynomial.eval_finsetSum, Finset.mul_sum, ← Finset.sum_add_distrib]

/-- Linear denominator factor `X - xG`. -/
private noncomputable def wLin (xG : K) : K[X] := Polynomial.X - Polynomial.C xG

/-- Exact numerator `num_x` of `x(P + G) = num_x / (X - xG)^2` on `y² = x³ + ax + b`. -/
private noncomputable def shiftXNumG (a b xG yG : K) : WCurveElem K :=
  (Polynomial.C xG * Polynomial.X ^ 2 + Polynomial.C (a + xG ^ 2) * Polynomial.X +
    Polynomial.C (2 * b + a * xG),
   Polynomial.C (-2 * yG))

/-- Exact numerator `num_y` of `y(P + G) = num_y / (X - xG)^3` on `y² = x³ + ax + b`. -/
private noncomputable def shiftYNumG (a b xG yG : K) : WCurveElem K :=
  (Polynomial.C yG * Polynomial.X ^ 3 + Polynomial.C (3 * xG * yG) * Polynomial.X ^ 2 +
    Polynomial.C (3 * a * yG) * Polynomial.X + Polynomial.C (4 * b * yG + a * xG * yG),
   Polynomial.C (-3 * xG ^ 2 - a) * Polynomial.X + Polynomial.C (-xG ^ 3 - 4 * b - 3 * a * xG))

/-- Exact evaluation of `shiftXNumG` at `(x, y)` on `E` gives `(x - xG)^2 * x(P + G)`. -/
private theorem wEval_shiftXNumG {a b xG yG x y : K}
    (hG : yG ^ 2 = xG ^ 3 + a * xG + b) (hP : y ^ 2 = x ^ 3 + a * x + b) (hne : x ≠ xG) :
    let lam := (y - yG) / (x - xG)
    wEval (shiftXNumG a b xG yG) x y = (x - xG) ^ 2 * (lam ^ 2 - x - xG) := by
  intro lam
  have hd : x - xG ≠ 0 := sub_ne_zero.mpr hne
  dsimp only [wEval, shiftXNumG, lam]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C]
  field_simp [hd]
  linear_combination -hP - hG

/-- Exact evaluation of `shiftYNumG` at `(x, y)` on `E` gives `(x - xG)^3 * y(P + G)`. -/
private theorem wEval_shiftYNumG {a b xG yG x y : K}
    (hG : yG ^ 2 = xG ^ 3 + a * xG + b) (hP : y ^ 2 = x ^ 3 + a * x + b) (hne : x ≠ xG) :
    let lam := (y - yG) / (x - xG)
    let x' := lam ^ 2 - x - xG
    wEval (shiftYNumG a b xG yG) x y = (x - xG) ^ 3 * (lam * (xG - x') - yG) := by
  intro lam x'
  have hd : x - xG ≠ 0 := sub_ne_zero.mpr hne
  dsimp only [wEval, shiftYNumG, x', lam]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C]
  field_simp [hd]
  linear_combination (y - 3 * yG) * hP + (3 * y - yG) * hG

/-- Evaluation of `shiftXNumG` at `-G = (xG, -yG)` is `4 * yG ^ 2`. -/
private theorem wEval_shiftXNumG_negG {a b xG yG : K} (hG : yG ^ 2 = xG ^ 3 + a * xG + b) :
    wEval (shiftXNumG a b xG yG) xG (-yG) = 4 * yG ^ 2 := by
  dsimp only [wEval, shiftXNumG]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C]
  linear_combination -2 * hG

/-- Evaluation of `shiftYNumG` at `-G = (xG, -yG)` is `8 * yG ^ 3`. -/
private theorem wEval_shiftYNumG_negG {a b xG yG : K} (hG : yG ^ 2 = xG ^ 3 + a * xG + b) :
    wEval (shiftYNumG a b xG yG) xG (-yG) = 8 * yG ^ 3 := by
  dsimp only [wEval, shiftYNumG]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C]
  linear_combination -8 * yG * hG

/-- Cleared-denominator translation `(X - xG)^m * u(P + G)`. -/
private noncomputable def wLiftShift (a b xG yG : K) (m : ℕ) (u : WCurveElem K) : WCurveElem K :=
  wAdd
    (wSum (u.1.natDegree + 1) fun i =>
      wScale (Polynomial.C (u.1.coeff i) * wLin xG ^ (m - 2 * i))
        (wPow a b (shiftXNumG a b xG yG) i))
    (if u.2 = 0 then (0, 0)
     else wSum (u.2.natDegree + 1) fun j =>
      wScale (Polynomial.C (u.2.coeff j) * wLin xG ^ (m - (2 * j + 3)))
        (wMul a b (shiftYNumG a b xG yG) (wPow a b (shiftXNumG a b xG yG) j)))

private theorem wEval_wLiftShift {a b xG yG x y : K}
    (hG : yG ^ 2 = xG ^ 3 + a * xG + b) (hP : y ^ 2 = x ^ 3 + a * x + b) (hne : x ≠ xG)
    {m : ℕ} {u : WCurveElem K}
    (hmA : 2 * u.1.natDegree ≤ m) (hmB : u.2 ≠ 0 → 2 * u.2.natDegree + 3 ≤ m) :
    let lam := (y - yG) / (x - xG)
    let x' := lam ^ 2 - x - xG
    let y' := lam * (xG - x') - yG
    wEval (wLiftShift a b xG yG m u) x y = (x - xG) ^ m * wEval u x' y' := by
  intro lam x' y'
  have hX := wEval_shiftXNumG hG hP hne
  have hY := wEval_shiftYNumG hG hP hne
  have hlin : (wLin xG).eval x = x - xG := by simp [wLin]
  unfold wLiftShift
  rw [wEval_add, wEval_wSum]
  have hPartA :
      (∑ i ∈ Finset.range (u.1.natDegree + 1),
        wEval (wScale (Polynomial.C (u.1.coeff i) * wLin xG ^ (m - 2 * i))
          (wPow a b (shiftXNumG a b xG yG) i)) x y) =
      (x - xG) ^ m * u.1.eval x' := by
    rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_le : i ≤ u.1.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [wEval_scale, wEval_pow a b _ hP, hX]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, hlin]
    rw [mul_pow, ← pow_mul]
    have hexp : (x - xG) ^ (m - 2 * i) * (x - xG) ^ (2 * i) = (x - xG) ^ m := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    calc u.1.coeff i * (x - xG) ^ (m - 2 * i) * ((x - xG) ^ (2 * i) * x' ^ i)
        = u.1.coeff i * ((x - xG) ^ (m - 2 * i) * (x - xG) ^ (2 * i)) * x' ^ i := by ring
      _ = (x - xG) ^ m * (u.1.coeff i * x' ^ i) := by rw [hexp]; ring
  rw [hPartA]
  by_cases hB0 : u.2 = 0
  · simp only [hB0, ↓reduceIte, wEval, Polynomial.eval_zero, mul_zero, add_zero]
  · simp only [hB0, ↓reduceIte, wEval_wSum]
    have hmB' := hmB hB0
    have hPartB :
        (∑ j ∈ Finset.range (u.2.natDegree + 1),
          wEval (wScale (Polynomial.C (u.2.coeff j) * wLin xG ^ (m - (2 * j + 3)))
            (wMul a b (shiftYNumG a b xG yG) (wPow a b (shiftXNumG a b xG yG) j))) x y) =
        (x - xG) ^ m * (y' * u.2.eval x') := by
      rw [Polynomial.eval_eq_sum_range, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_le : j ≤ u.2.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [wEval_scale, wEval_mul a b _ _ hP, wEval_pow a b _ hP, hY, hX]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, hlin]
      rw [mul_pow, ← pow_mul]
      have hexp : (x - xG) ^ (m - (2 * j + 3)) * ((x - xG) ^ 3 * (x - xG) ^ (2 * j)) =
          (x - xG) ^ m := by
        rw [← pow_add, ← pow_add, show m - (2 * j + 3) + (3 + 2 * j) = m by omega]
      calc u.2.coeff j * (x - xG) ^ (m - (2 * j + 3)) *
            ((x - xG) ^ 3 * y' * ((x - xG) ^ (2 * j) * x' ^ j))
          = u.2.coeff j * y' * ((x - xG) ^ (m - (2 * j + 3)) *
              ((x - xG) ^ 3 * (x - xG) ^ (2 * j))) * x' ^ j := by ring
        _ = (x - xG) ^ m * (y' * (u.2.coeff j * x' ^ j)) := by rw [hexp]; ring
    rw [hPartB]; dsimp only [wEval]; ring

/-- Non-vanishing of `wLiftShift` at `-G = (xG, -yG)` whenever `m = max(2 deg A, 2 deg B + 3) ≥ 1`,
`2 ≠ 0`, `yG ≠ 0`: zero function fields required! -/
private theorem wEval_wLiftShift_negG_ne_zero {a b xG yG : K}
    (hG : yG ^ 2 = xG ^ 3 + a * xG + b) (h2 : (2 : K) ≠ 0) (hyG : yG ≠ 0)
    {u : WCurveElem K} {m : ℕ}
    (hm_pos : 1 ≤ m)
    (hm_eq : m = if u.2 = 0 then 2 * u.1.natDegree else max (2 * u.1.natDegree) (2 * u.2.natDegree + 3)) :
    wEval (wLiftShift a b xG yG m u) xG (-yG) ≠ 0 := by
  have hnegG : (-yG) ^ 2 = xG ^ 3 + a * xG + b := by rw [neg_sq]; exact hG
  have hX := wEval_shiftXNumG_negG hG
  have hY := wEval_shiftYNumG_negG hG
  have hlin0 : (wLin xG).eval xG = 0 := by simp [wLin]
  have h4ne : 4 * yG ^ 2 ≠ 0 := by
    have h4 : (4 : K) = 2 ^ 2 := by norm_num
    rw [h4]; exact mul_ne_zero (pow_ne_zero 2 h2) (pow_ne_zero 2 hyG)
  have h8ne : 8 * yG ^ 3 ≠ 0 := by
    have h8 : (8 : K) = 2 ^ 3 := by norm_num
    rw [h8]; exact mul_ne_zero (pow_ne_zero 3 h2) (pow_ne_zero 3 hyG)
  unfold wLiftShift
  rw [wEval_add, wEval_wSum]
  by_cases hB0 : u.2 = 0
  · simp only [hB0, ↓reduceIte] at hm_eq ⊢
    have hA_ne : u.1 ≠ 0 := by
      intro h0; rw [h0, Polynomial.natDegree_zero] at hm_eq; omega
    have hsumA :
        (∑ i ∈ Finset.range (u.1.natDegree + 1),
          wEval (wScale (Polynomial.C (u.1.coeff i) * wLin xG ^ (m - 2 * i))
            (wPow a b (shiftXNumG a b xG yG) i)) xG (-yG)) =
        u.1.leadingCoeff * (4 * yG ^ 2) ^ u.1.natDegree := by
      rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
      · rw [wEval_scale, wEval_pow a b _ hnegG, hX, hm_eq, Nat.sub_self, pow_zero, mul_one,
          Polynomial.eval_C, Polynomial.leadingCoeff]
      · intro i hi
        have hi_lt : i < u.1.natDegree := Finset.mem_range.mp hi
        rw [wEval_scale, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, hlin0,
          zero_pow (by omega : m - 2 * i ≠ 0), mul_zero, zero_mul]
    rw [hsumA]
    simp only [wEval, Polynomial.eval_zero, mul_zero, add_zero]
    exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hA_ne) (pow_ne_zero _ h4ne)
  · simp only [hB0, ↓reduceIte] at hm_eq ⊢
    rw [wEval_wSum]
    rcases le_or_gt (2 * u.1.natDegree) (2 * u.2.natDegree + 3) with hle | hgt
    · have hm_odd : m = 2 * u.2.natDegree + 3 := by rw [hm_eq]; omega
      have hsumA :
          (∑ i ∈ Finset.range (u.1.natDegree + 1),
            wEval (wScale (Polynomial.C (u.1.coeff i) * wLin xG ^ (m - 2 * i))
              (wPow a b (shiftXNumG a b xG yG) i)) xG (-yG)) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hi_le : i ≤ u.1.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [wEval_scale, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, hlin0,
          zero_pow (by omega : m - 2 * i ≠ 0), mul_zero, zero_mul]
      have hsumB :
          (∑ j ∈ Finset.range (u.2.natDegree + 1),
            wEval (wScale (Polynomial.C (u.2.coeff j) * wLin xG ^ (m - (2 * j + 3)))
              (wMul a b (shiftYNumG a b xG yG) (wPow a b (shiftXNumG a b xG yG) j))) xG (-yG)) =
          u.2.leadingCoeff * (8 * yG ^ 3 * (4 * yG ^ 2) ^ u.2.natDegree) := by
        rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
        · rw [wEval_scale, wEval_mul a b _ _ hnegG, wEval_pow a b _ hnegG, hY, hX, hm_odd,
            Nat.sub_self, pow_zero, mul_one, Polynomial.eval_C, Polynomial.leadingCoeff]
        · intro j hj
          have hj_lt : j < u.2.natDegree := Finset.mem_range.mp hj
          rw [wEval_scale, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, hlin0,
            zero_pow (by omega : m - (2 * j + 3) ≠ 0), mul_zero, zero_mul]
      rw [hsumA, zero_add, hsumB]
      exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hB0)
        (mul_ne_zero h8ne (pow_ne_zero _ h4ne))
    · have hm_even : m = 2 * u.1.natDegree := by rw [hm_eq]; omega
      have hA_ne : u.1 ≠ 0 := by
        intro h0; rw [h0, Polynomial.natDegree_zero] at hgt; omega
      have hsumA :
          (∑ i ∈ Finset.range (u.1.natDegree + 1),
            wEval (wScale (Polynomial.C (u.1.coeff i) * wLin xG ^ (m - 2 * i))
              (wPow a b (shiftXNumG a b xG yG) i)) xG (-yG)) =
          u.1.leadingCoeff * (4 * yG ^ 2) ^ u.1.natDegree := by
        rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
        · rw [wEval_scale, wEval_pow a b _ hnegG, hX, hm_even, Nat.sub_self, pow_zero, mul_one,
            Polynomial.eval_C, Polynomial.leadingCoeff]
        · intro i hi
          have hi_lt : i < u.1.natDegree := Finset.mem_range.mp hi
          rw [wEval_scale, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, hlin0,
            zero_pow (by omega : m - 2 * i ≠ 0), mul_zero, zero_mul]
      have hsumB :
          (∑ j ∈ Finset.range (u.2.natDegree + 1),
            wEval (wScale (Polynomial.C (u.2.coeff j) * wLin xG ^ (m - (2 * j + 3)))
              (wMul a b (shiftYNumG a b xG yG) (wPow a b (shiftXNumG a b xG yG) j))) xG (-yG)) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hj_le : j ≤ u.2.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [wEval_scale, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, hlin0,
          zero_pow (by omega : m - (2 * j + 3) ≠ 0), mul_zero, zero_mul]
      rw [hsumA, hsumB, add_zero]
      exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hA_ne) (pow_ne_zero _ h4ne)

/-! ### Degree Bounds for `wLiftShift` -/

private theorem wLin_natDegree_le (xG : K) : (wLin xG).natDegree ≤ 1 := by
  unfold wLin; exact le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) (by simp))

private theorem wLin_pow_natDegree_le (xG : K) (k : ℕ) : (wLin xG ^ k).natDegree ≤ k :=
  le_trans Polynomial.natDegree_pow_le (by have := wLin_natDegree_le xG; nlinarith)

private theorem natDegree_C_mul_X_pow_le (c : K) (k : ℕ) :
    (Polynomial.C c * Polynomial.X ^ k : K[X]).natDegree ≤ k := by
  have := Polynomial.natDegree_mul_le (p := Polynomial.C c) (q := Polynomial.X ^ k)
  rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow] at this; omega

private theorem natDegree_C_mul_X_le (c : K) :
    (Polynomial.C c * Polynomial.X : K[X]).natDegree ≤ 1 := by
  have := Polynomial.natDegree_mul_le (p := Polynomial.C c) (q := Polynomial.X)
  rw [Polynomial.natDegree_C, Polynomial.natDegree_X] at this; omega

private theorem natDegree_C_mul_wLin_pow_mul_le (c xG : K) (k : ℕ) (q : K[X]) :
    (Polynomial.C c * wLin xG ^ k * q).natDegree ≤ k + q.natDegree := by
  have h1 := Polynomial.natDegree_mul_le (p := Polynomial.C c * wLin xG ^ k) (q := q)
  have h2 := Polynomial.natDegree_mul_le (p := Polynomial.C c) (q := wLin xG ^ k)
  have h3 := wLin_pow_natDegree_le xG k
  simp only [Polynomial.natDegree_C, zero_add] at h2; omega

private theorem shiftXNumG_deg (a b xG yG : K) :
    (shiftXNumG a b xG yG).1.natDegree ≤ 2 ∧ (shiftXNumG a b xG yG).2.natDegree ≤ 0 := by
  refine ⟨?_, by dsimp only [shiftXNumG]; exact (Polynomial.natDegree_C _).le⟩
  dsimp only [shiftXNumG]
  exact le_trans (Polynomial.natDegree_add_le _ _) (max_le
    (le_trans (Polynomial.natDegree_add_le _ _)
      (max_le (natDegree_C_mul_X_pow_le xG 2) (le_trans (natDegree_C_mul_X_le _) (by omega))))
    ((Polynomial.natDegree_C _).le.trans (by omega)))

private theorem shiftYNumG_deg (a b xG yG : K) :
    (shiftYNumG a b xG yG).1.natDegree ≤ 3 ∧ (shiftYNumG a b xG yG).2.natDegree ≤ 1 := by
  dsimp only [shiftYNumG]
  refine ⟨le_trans (Polynomial.natDegree_add_le _ _) (max_le
    (le_trans (Polynomial.natDegree_add_le _ _) (max_le
      (le_trans (Polynomial.natDegree_add_le _ _) (max_le
        (natDegree_C_mul_X_pow_le yG 3) (le_trans (natDegree_C_mul_X_pow_le _ 2) (by omega))))
      (le_trans (natDegree_C_mul_X_le _) (by omega))))
    ((Polynomial.natDegree_C _).le.trans (by omega))),
    le_trans (Polynomial.natDegree_add_le _ _)
      (max_le (natDegree_C_mul_X_le _) ((Polynomial.natDegree_C _).le.trans (by omega)))⟩

private theorem wPow_shiftXNumG_deg (a b xG yG : K) :
    ∀ i : ℕ,
      (wPow a b (shiftXNumG a b xG yG) i).1.natDegree ≤ 2 * i ∧
      ((wPow a b (shiftXNumG a b xG yG) i).2 = 0 ∨
        (wPow a b (shiftXNumG a b xG yG) i).2.natDegree + 2 ≤ 2 * i)
  | 0 => ⟨by simp [wPow], Or.inl rfl⟩
  | i + 1 => by
    obtain ⟨h1, h2⟩ := wPow_shiftXNumG_deg a b xG yG i
    obtain ⟨hx1, hx2⟩ := shiftXNumG_deg a b xG yG
    dsimp only [wPow, wMul]
    constructor
    · have ha : ((wPow a b (shiftXNumG a b xG yG) i).1 * (shiftXNumG a b xG yG).1).natDegree ≤ 2 * i + 2 :=
        le_trans Polynomial.natDegree_mul_le (by omega)
      have hb : (weierH a b * ((wPow a b (shiftXNumG a b xG yG) i).2 * (shiftXNumG a b xG yG).2)).natDegree ≤
          2 * i + 2 := by
        rcases h2 with h0 | hdeg
        · simp [h0]
        · have m1 := Polynomial.natDegree_mul_le (p := weierH a b)
            (q := (wPow a b (shiftXNumG a b xG yG) i).2 * (shiftXNumG a b xG yG).2)
          have m2 := Polynomial.natDegree_mul_le (p := (wPow a b (shiftXNumG a b xG yG) i).2)
            (q := (shiftXNumG a b xG yG).2)
          rw [weierH_natDegree] at m1; omega
      exact le_trans (Polynomial.natDegree_add_le _ _) (max_le ha hb)
    · right
      have ha : ((wPow a b (shiftXNumG a b xG yG) i).1 * (shiftXNumG a b xG yG).2).natDegree ≤ 2 * i :=
        le_trans Polynomial.natDegree_mul_le (by omega)
      have hb : ((wPow a b (shiftXNumG a b xG yG) i).2 * (shiftXNumG a b xG yG).1).natDegree ≤ 2 * i := by
        rcases h2 with h0 | hdeg
        · simp [h0]
        · exact le_trans Polynomial.natDegree_mul_le (by omega)
      have hs := Polynomial.natDegree_add_le
        ((wPow a b (shiftXNumG a b xG yG) i).1 * (shiftXNumG a b xG yG).2)
        ((wPow a b (shiftXNumG a b xG yG) i).2 * (shiftXNumG a b xG yG).1)
      omega

private theorem wMul_shiftY_powX_deg (a b xG yG : K) (j : ℕ) :
    (wMul a b (shiftYNumG a b xG yG) (wPow a b (shiftXNumG a b xG yG) j)).1.natDegree ≤ 2 * j + 3 ∧
    (wMul a b (shiftYNumG a b xG yG) (wPow a b (shiftXNumG a b xG yG) j)).2.natDegree ≤ 2 * j + 1 := by
  obtain ⟨h1, h2⟩ := wPow_shiftXNumG_deg a b xG yG j
  obtain ⟨hy1, hy2⟩ := shiftYNumG_deg a b xG yG
  dsimp only [wMul]
  constructor
  · have ha : ((shiftYNumG a b xG yG).1 * (wPow a b (shiftXNumG a b xG yG) j).1).natDegree ≤ 2 * j + 3 :=
      le_trans Polynomial.natDegree_mul_le (by omega)
    have hb : (weierH a b * ((shiftYNumG a b xG yG).2 * (wPow a b (shiftXNumG a b xG yG) j).2)).natDegree ≤
        2 * j + 3 := by
      rcases h2 with h0 | hdeg
      · simp [h0]
      · have m1 := Polynomial.natDegree_mul_le (p := weierH a b)
          (q := (shiftYNumG a b xG yG).2 * (wPow a b (shiftXNumG a b xG yG) j).2)
        have m2 := Polynomial.natDegree_mul_le (p := (shiftYNumG a b xG yG).2)
          (q := (wPow a b (shiftXNumG a b xG yG) j).2)
        rw [weierH_natDegree] at m1; omega
    exact le_trans (Polynomial.natDegree_add_le _ _) (max_le ha hb)
  · have ha : ((shiftYNumG a b xG yG).1 * (wPow a b (shiftXNumG a b xG yG) j).2).natDegree ≤ 2 * j + 1 := by
      rcases h2 with h0 | hdeg
      · simp [h0]
      · exact le_trans Polynomial.natDegree_mul_le (by omega)
    have hb : ((shiftYNumG a b xG yG).2 * (wPow a b (shiftXNumG a b xG yG) j).1).natDegree ≤ 2 * j + 1 :=
      le_trans Polynomial.natDegree_mul_le (by omega)
    exact le_trans (Polynomial.natDegree_add_le _ _) (max_le ha hb)

private theorem wLiftShift_deg {a b xG yG : K} {m : ℕ} {u : WCurveElem K}
    (hmA : 2 * u.1.natDegree ≤ m) (hmB : u.2 ≠ 0 → 2 * u.2.natDegree + 3 ≤ m) :
    (wLiftShift a b xG yG m u).1.natDegree ≤ m ∧
    ((wLiftShift a b xG yG m u).2 = 0 ∨ (wLiftShift a b xG yG m u).2.natDegree + 2 ≤ m) := by
  unfold wLiftShift wAdd
  have hA1 : (wSum (u.1.natDegree + 1) fun i =>
      wScale (Polynomial.C (u.1.coeff i) * wLin xG ^ (m - 2 * i))
        (wPow a b (shiftXNumG a b xG yG) i)).1.natDegree ≤ m :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => by
      have hi_le : i ≤ u.1.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hpow := (wPow_shiftXNumG_deg a b xG yG i).1
      have hsc := natDegree_C_mul_wLin_pow_mul_le (u.1.coeff i) xG (m - 2 * i)
        (wPow a b (shiftXNumG a b xG yG) i).1
      dsimp only [wScale]; omega
  have hA2 : (wSum (u.1.natDegree + 1) fun i =>
      wScale (Polynomial.C (u.1.coeff i) * wLin xG ^ (m - 2 * i))
        (wPow a b (shiftXNumG a b xG yG) i)).2 = 0 ∨
      (wSum (u.1.natDegree + 1) fun i =>
      wScale (Polynomial.C (u.1.coeff i) * wLin xG ^ (m - 2 * i))
        (wPow a b (shiftXNumG a b xG yG) i)).2.natDegree + 2 ≤ m := by
    by_cases h0 : (wSum (u.1.natDegree + 1) fun i =>
      wScale (Polynomial.C (u.1.coeff i) * wLin xG ^ (m - 2 * i))
        (wPow a b (shiftXNumG a b xG yG) i)).2 = 0
    · exact Or.inl h0
    · right
      have hpos : 2 ≤ m := by
        by_contra hlt; apply h0; dsimp only [wSum]
        refine Finset.sum_eq_zero fun i hi => ?_
        have hi_le : i ≤ u.1.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hi0 : i = 0 := by omega
        subst hi0; simp [wScale, wPow]
      have hle : (wSum (u.1.natDegree + 1) fun i =>
          wScale (Polynomial.C (u.1.coeff i) * wLin xG ^ (m - 2 * i))
            (wPow a b (shiftXNumG a b xG yG) i)).2.natDegree ≤ m - 2 :=
        Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => by
          have hi_le : i ≤ u.1.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rcases (wPow_shiftXNumG_deg a b xG yG i).2 with hz | hdeg
          · simp [wScale, hz]
          · have hsc := natDegree_C_mul_wLin_pow_mul_le (u.1.coeff i) xG (m - 2 * i)
              (wPow a b (shiftXNumG a b xG yG) i).2
            dsimp only [wScale]; omega
      omega
  by_cases hB0 : u.2 = 0
  · simp only [hB0, ↓reduceIte, add_zero]; exact ⟨hA1, hA2⟩
  · simp only [hB0, ↓reduceIte]
    have hmB' := hmB hB0
    have hB1 : (wSum (u.2.natDegree + 1) fun j =>
        wScale (Polynomial.C (u.2.coeff j) * wLin xG ^ (m - (2 * j + 3)))
          (wMul a b (shiftYNumG a b xG yG) (wPow a b (shiftXNumG a b xG yG) j))).1.natDegree ≤ m :=
      Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => by
        have hj_le : j ≤ u.2.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hpow := (wMul_shiftY_powX_deg a b xG yG j).1
        have hsc := natDegree_C_mul_wLin_pow_mul_le (u.2.coeff j) xG (m - (2 * j + 3))
          (wMul a b (shiftYNumG a b xG yG) (wPow a b (shiftXNumG a b xG yG) j)).1
        dsimp only [wScale]; omega
    have hB2 : (wSum (u.2.natDegree + 1) fun j =>
        wScale (Polynomial.C (u.2.coeff j) * wLin xG ^ (m - (2 * j + 3)))
          (wMul a b (shiftYNumG a b xG yG) (wPow a b (shiftXNumG a b xG yG) j))).2.natDegree ≤ m - 2 :=
      Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => by
        have hj_le : j ≤ u.2.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hpow := (wMul_shiftY_powX_deg a b xG yG j).2
        have hsc := natDegree_C_mul_wLin_pow_mul_le (u.2.coeff j) xG (m - (2 * j + 3))
          (wMul a b (shiftYNumG a b xG yG) (wPow a b (shiftXNumG a b xG yG) j)).2
        dsimp only [wScale]; omega
    refine ⟨le_trans (Polynomial.natDegree_add_le _ _) (max_le hA1 hB1), Or.inr ?_⟩
    rcases hA2 with h0 | hdeg
    · rw [h0, zero_add]; omega
    · have hs := Polynomial.natDegree_add_le
        (wSum (u.1.natDegree + 1) fun i =>
          wScale (Polynomial.C (u.1.coeff i) * wLin xG ^ (m - 2 * i))
            (wPow a b (shiftXNumG a b xG yG) i)).2
        (wSum (u.2.natDegree + 1) fun j =>
          wScale (Polynomial.C (u.2.coeff j) * wLin xG ^ (m - (2 * j + 3)))
            (wMul a b (shiftYNumG a b xG yG) (wPow a b (shiftXNumG a b xG yG) j))).2
      omega

/-! ### Exact Order-`m` Vanishing at `+G` and `(X - xG)^m ∣ wNorm` Factorization -/

private def WDivByLinPow (xG : K) (k : ℕ) (u : WCurveElem K) : Prop :=
  wLin xG ^ k ∣ u.1 ∧ wLin xG ^ k ∣ u.2

private def WVanishesAtG (a b xG yG : K) (k : ℕ) (u : WCurveElem K) : Prop :=
  WDivByLinPow xG k (wMul a b (wPow a b (Polynomial.C yG, 1) k) u)

private theorem wDiv_add {xG : K} {k : ℕ} {u v : WCurveElem K}
    (hu : WDivByLinPow xG k u) (hv : WDivByLinPow xG k v) : WDivByLinPow xG k (wAdd u v) :=
  ⟨dvd_add hu.1 hv.1, dvd_add hu.2 hv.2⟩

private theorem wDiv_sub {xG : K} {k : ℕ} {u v : WCurveElem K}
    (hu : WDivByLinPow xG k u) (hv : WDivByLinPow xG k v) : WDivByLinPow xG k (wSub u v) :=
  ⟨dvd_sub hu.1 hv.1, dvd_sub hu.2 hv.2⟩

private theorem wDiv_mul_right {a b xG : K} {k : ℕ} {u v : WCurveElem K}
    (hu : WDivByLinPow xG k u) : WDivByLinPow xG k (wMul a b u v) :=
  ⟨dvd_add (dvd_mul_of_dvd_left hu.1 _) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hu.2 _) _),
   dvd_add (dvd_mul_of_dvd_left hu.1 _) (dvd_mul_of_dvd_left hu.2 _)⟩

private theorem wDiv_mul {a b xG : K} {k₁ k₂ : ℕ} {u v : WCurveElem K}
    (hu : WDivByLinPow xG k₁ u) (hv : WDivByLinPow xG k₂ v) :
    WDivByLinPow xG (k₁ + k₂) (wMul a b u v) := by
  rw [WDivByLinPow, pow_add]
  exact ⟨dvd_add (mul_dvd_mul hu.1 hv.1) (dvd_mul_of_dvd_right (mul_dvd_mul hu.2 hv.2) _),
    dvd_add (mul_dvd_mul hu.1 hv.2) (mul_dvd_mul hu.2 hv.1)⟩

private theorem wVan_zero (a b xG yG : K) (u : WCurveElem K) : WVanishesAtG a b xG yG 0 u := by
  simp [WVanishesAtG, WDivByLinPow]

private theorem wVan_add {a b xG yG : K} {k : ℕ} {u v : WCurveElem K}
    (hu : WVanishesAtG a b xG yG k u) (hv : WVanishesAtG a b xG yG k v) :
    WVanishesAtG a b xG yG k (wAdd u v) := by
  unfold WVanishesAtG at hu hv ⊢; rw [wMul_add]; exact wDiv_add hu hv

private theorem wVan_sub {a b xG yG : K} {k : ℕ} {u v : WCurveElem K}
    (hu : WVanishesAtG a b xG yG k u) (hv : WVanishesAtG a b xG yG k v) :
    WVanishesAtG a b xG yG k (wSub u v) := by
  unfold WVanishesAtG at hu hv ⊢; rw [wMul_sub]; exact wDiv_sub hu hv

private theorem wVan_mul {a b xG yG : K} {k₁ k₂ : ℕ} {u v : WCurveElem K}
    (hu : WVanishesAtG a b xG yG k₁ u) (hv : WVanishesAtG a b xG yG k₂ v) :
    WVanishesAtG a b xG yG (k₁ + k₂) (wMul a b u v) := by
  unfold WVanishesAtG at hu hv ⊢
  have hre : wMul a b (wPow a b (Polynomial.C yG, 1) (k₁ + k₂)) (wMul a b u v) =
      wMul a b (wMul a b (wPow a b (Polynomial.C yG, 1) k₁) u)
               (wMul a b (wPow a b (Polynomial.C yG, 1) k₂) v) := by
    rw [wPow_add, wMul_assoc, ← wMul_assoc a b (wPow a b _ k₂) u v,
      wMul_comm a b (wPow a b _ k₂) u, wMul_assoc a b u (wPow a b _ k₂) v, ← wMul_assoc]
  rw [hre]; exact wDiv_mul hu hv

private theorem wVan_scale_linPow {a b xG yG : K} {k m : ℕ} (s : K[X])
    {u : WCurveElem K} (hu : WVanishesAtG a b xG yG k u) :
    WVanishesAtG a b xG yG (m + k) (wScale (s * wLin xG ^ m) u) := by
  unfold WVanishesAtG at hu ⊢
  rw [wMul_scale, wPow_add, wMul_assoc]
  have hmul : WDivByLinPow xG k (wMul a b (wPow a b (Polynomial.C yG, 1) m)
      (wMul a b (wPow a b (Polynomial.C yG, 1) k) u)) := by
    rw [wMul_comm]; exact wDiv_mul_right hu
  rw [WDivByLinPow, pow_add]; dsimp only [wScale]
  constructor
  · rcases hmul.1 with ⟨q, hq⟩; exact ⟨s * q, by rw [hq]; ring⟩
  · rcases hmul.2 with ⟨q, hq⟩; exact ⟨s * q, by rw [hq]; ring⟩

private theorem wVan_wSum {a b xG yG : K} {k : ℕ} :
    ∀ (m : ℕ) (g : ℕ → WCurveElem K),
      (∀ i ∈ Finset.range m, WVanishesAtG a b xG yG k (g i)) →
      WVanishesAtG a b xG yG k (wSum m g)
  | 0, _, _ => by unfold WVanishesAtG WDivByLinPow wSum; simp [wMul]
  | m + 1, g, hg => by
    have hsplit : wSum (m + 1) g = wAdd (wSum m g) (g m) := by
      apply Prod.ext <;> simp [wSum, wAdd, Finset.sum_range_succ]
    rw [hsplit]
    exact wVan_add
      (wVan_wSum m g fun i hi => hg i (Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega)))
      (hg m (Finset.mem_range.mpr (Nat.lt_succ_self m)))

/-- Universal order-2 vanishing of `shiftXNumG` at `+G` for EVERY short Weierstrass curve
`y² = x³ + ax + b` over EVERY field `K`. -/
private theorem wVan_shiftXNumG {a b xG yG : K} (hG : yG ^ 2 = xG ^ 3 + a * xG + b) :
    WVanishesAtG a b xG yG 2 (shiftXNumG a b xG yG) := by
  have hcG : Polynomial.C yG ^ 2 = Polynomial.C xG ^ 3 + Polynomial.C a * Polynomial.C xG + Polynomial.C b := by
    rw [← map_pow, hG, map_add, map_add, map_mul, map_pow]
  unfold WVanishesAtG WDivByLinPow
  dsimp only [wPow, wMul, shiftXNumG, wLin, weierH]
  constructor
  · refine ⟨Polynomial.C xG * Polynomial.X ^ 3 +
        (Polynomial.C (3 * xG ^ 2) + Polynomial.C a) * Polynomial.X ^ 2 +
        (Polynomial.C (xG ^ 3) - Polynomial.C (2 * b)) * Polynomial.X +
        (Polynomial.C (-2 * b * xG) + Polynomial.C (a * xG ^ 2) + Polynomial.C (a ^ 2)), ?_⟩
    simp only [map_add, map_mul, map_neg, map_pow, map_ofNat]
    linear_combination
      (-4 * Polynomial.X ^ 3 + Polynomial.C xG * Polynomial.X ^ 2 + Polynomial.C xG ^ 2 * Polynomial.X -
        2 * Polynomial.C b - 3 * Polynomial.C a * Polynomial.X + Polynomial.C a * Polynomial.C xG) * hcG
  · refine ⟨Polynomial.C (-2 * yG) * Polynomial.X + Polynomial.C (-2 * xG * yG), ?_⟩
    simp only [map_add, map_mul, map_neg, map_pow, map_ofNat]
    linear_combination (-2 * Polynomial.C yG) * hcG

/-- Universal order-3 vanishing of `shiftYNumG` at `+G` for EVERY short Weierstrass curve
`y² = x³ + ax + b` over EVERY field `K`. -/
private theorem wVan_shiftYNumG {a b xG yG : K} (hG : yG ^ 2 = xG ^ 3 + a * xG + b) :
    WVanishesAtG a b xG yG 3 (shiftYNumG a b xG yG) := by
  have hcG : Polynomial.C yG ^ 2 = Polynomial.C xG ^ 3 + Polynomial.C a * Polynomial.C xG + Polynomial.C b := by
    rw [← map_pow, hG, map_add, map_add, map_mul, map_pow]
  unfold WVanishesAtG WDivByLinPow
  dsimp only [wPow, wMul, shiftYNumG, wLin, weierH]
  constructor
  · refine ⟨Polynomial.C (-3 * xG ^ 2 - a) * Polynomial.X ^ 4 +
        Polynomial.C (-7 * xG ^ 3 - b - 3 * a * xG) * Polynomial.X ^ 3 +
        Polynomial.C (-3 * xG ^ 4 + 6 * b * xG - 3 * a * xG ^ 2 - 2 * a ^ 2) * Polynomial.X ^ 2 +
        Polynomial.C (6 * b * xG ^ 2 - 3 * a * xG ^ 3 - a * b - 3 * a ^ 2 * xG) * Polynomial.X +
        Polynomial.C (-b * xG ^ 3 - 4 * b ^ 2 - a * xG ^ 4 - a * b * xG - 2 * a ^ 2 * xG ^ 2 - a ^ 3), ?_⟩
    simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat]
    linear_combination
      (3 * Polynomial.X ^ 6 + Polynomial.C yG ^ 2 * Polynomial.X ^ 3 + 9 * Polynomial.C xG * Polynomial.X ^ 5 +
        3 * Polynomial.C xG * Polynomial.C yG ^ 2 * Polynomial.X ^ 2 - 9 * Polynomial.C xG ^ 2 * Polynomial.X ^ 4 -
        2 * Polynomial.C xG ^ 3 * Polynomial.X ^ 3 + 3 * Polynomial.C xG ^ 4 * Polynomial.X ^ 2 +
        4 * Polynomial.C b * Polynomial.X ^ 3 + 4 * Polynomial.C b * Polynomial.C yG ^ 2 +
        12 * Polynomial.C b * Polynomial.C xG * Polynomial.X ^ 2 - 9 * Polynomial.C b * Polynomial.C xG ^ 2 * Polynomial.X +
        Polynomial.C b * Polynomial.C xG ^ 3 + 4 * Polynomial.C b ^ 2 + 9 * Polynomial.C a * Polynomial.X ^ 4 +
        3 * Polynomial.C a * Polynomial.C yG ^ 2 * Polynomial.X + 4 * Polynomial.C a * Polynomial.C xG * Polynomial.X ^ 3 +
        Polynomial.C a * Polynomial.C xG * Polynomial.C yG ^ 2 - 6 * Polynomial.C a * Polynomial.C xG ^ 2 * Polynomial.X ^ 2 +
        Polynomial.C a * Polynomial.C xG ^ 4 + 9 * Polynomial.C a * Polynomial.C b * Polynomial.X -
        Polynomial.C a * Polynomial.C b * Polynomial.C xG + 6 * Polynomial.C a ^ 2 * Polynomial.X ^ 2 -
        3 * Polynomial.C a ^ 2 * Polynomial.C xG * Polynomial.X + Polynomial.C a ^ 2 * Polynomial.C xG ^ 2) * hcG
  · refine ⟨Polynomial.C yG * Polynomial.X ^ 3 + Polynomial.C (6 * xG * yG) * Polynomial.X ^ 2 +
        Polynomial.C ((6 * xG ^ 2 + a) * yG) * Polynomial.X +
        Polynomial.C ((xG ^ 3 - 4 * b + a * xG) * yG), ?_⟩
    simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat]
    linear_combination
      (3 * Polynomial.C yG * Polynomial.X ^ 3 + 9 * Polynomial.C xG * Polynomial.C yG * Polynomial.X ^ 2 -
        3 * Polynomial.C xG ^ 2 * Polynomial.C yG * Polynomial.X - Polynomial.C xG ^ 3 * Polynomial.C yG +
        8 * Polynomial.C b * Polynomial.C yG + 8 * Polynomial.C a * Polynomial.C yG * Polynomial.X) * hcG

private theorem wVan_wPow_shiftXNumG {a b xG yG : K} (hG : yG ^ 2 = xG ^ 3 + a * xG + b) :
    ∀ i : ℕ, WVanishesAtG a b xG yG (2 * i) (wPow a b (shiftXNumG a b xG yG) i)
  | 0 => wVan_zero a b xG yG _
  | i + 1 => by
    rw [show 2 * (i + 1) = 2 * i + 2 by omega, wPow]
    exact wVan_mul (wVan_wPow_shiftXNumG hG i) (wVan_shiftXNumG hG)

private theorem wVan_wLiftShift {a b xG yG : K} (hG : yG ^ 2 = xG ^ 3 + a * xG + b)
    {m : ℕ} {u : WCurveElem K}
    (hmA : 2 * u.1.natDegree ≤ m) (hmB : u.2 ≠ 0 → 2 * u.2.natDegree + 3 ≤ m) :
    WVanishesAtG a b xG yG m (wLiftShift a b xG yG m u) := by
  unfold wLiftShift
  refine wVan_add ?_ ?_
  · apply wVan_wSum; intro i hi
    have hi_le : i ≤ u.1.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hEq : m - 2 * i + 2 * i = m := Nat.sub_add_cancel (by omega)
    have hvan := wVan_scale_linPow (Polynomial.C (u.1.coeff i)) (m := m - 2 * i)
      (wVan_wPow_shiftXNumG hG i)
    rwa [hEq] at hvan
  · by_cases hB0 : u.2 = 0
    · simp only [hB0, ↓reduceIte]; unfold WVanishesAtG WDivByLinPow; simp [wMul]
    · have hmB' := hmB hB0
      simp only [hB0, ↓reduceIte]
      apply wVan_wSum; intro j hj
      have hj_le : j ≤ u.2.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hEq : m - (2 * j + 3) + (3 + 2 * j) = m := by omega
      have hvan := wVan_scale_linPow (Polynomial.C (u.2.coeff j)) (m := m - (2 * j + 3))
        (wVan_mul (wVan_shiftYNumG hG) (wVan_wPow_shiftXNumG hG j))
      rwa [hEq] at hvan

/-- Any `u : WCurveElem K` vanishing to order `≥ m` at `+G` on `y² = x³ + ax + b` with
`3 xG² + a ≠ 0` has `(X - xG)^m ∣ wNorm a b u`! -/
private theorem wLin_pow_dvd_wNorm_of_wVanishesAtG {a b xG yG : K}
    (hG : yG ^ 2 = xG ^ 3 + a * xG + b) (hderiv : 3 * xG ^ 2 + a ≠ 0)
    {m : ℕ} {u : WCurveElem K} (hvan : WVanishesAtG a b xG yG m u) :
    wLin xG ^ m ∣ wNorm a b u := by
  have hdvd2m : wLin xG ^ (2 * m) ∣ wNorm a b (wMul a b (wPow a b (Polynomial.C yG, 1) m) u) := by
    unfold WVanishesAtG WDivByLinPow at hvan
    rcases hvan.1 with ⟨q₁, hq₁⟩; rcases hvan.2 with ⟨q₂, hq₂⟩
    refine ⟨q₁ ^ 2 - weierH a b * q₂ ^ 2, ?_⟩
    dsimp only [wNorm]; rw [hq₁, hq₂, two_mul, pow_add]; ring
  rw [wNorm_mul, wNorm_pow] at hdvd2m
  set qG : K[X] := Polynomial.X ^ 2 + Polynomial.C xG * Polynomial.X + Polynomial.C (xG ^ 2 + a)
  have hnorm_psi : wNorm a b (Polynomial.C yG, 1) = -(wLin xG * qG) := by
    dsimp only [wNorm, wLin, qG, weierH]
    have hcG : Polynomial.C yG ^ 2 = Polynomial.C xG ^ 3 + Polynomial.C a * Polynomial.C xG + Polynomial.C b := by
      rw [← map_pow, hG, map_add, map_add, map_mul, map_pow]
    simp only [map_add, map_pow]
    linear_combination hcG
  rw [hnorm_psi, neg_pow, mul_pow] at hdvd2m
  have hlin_ne : wLin xG ≠ 0 := Polynomial.X_sub_C_ne_zero xG
  have hdvd_sign : wLin xG ^ m ∣ (-1 : K[X]) ^ m * qG ^ m * wNorm a b u := by
    have hre : (-1 : K[X]) ^ m * (wLin xG ^ m * qG ^ m) * wNorm a b u =
        wLin xG ^ m * ((-1 : K[X]) ^ m * qG ^ m * wNorm a b u) := by ring
    rw [two_mul, pow_add, hre] at hdvd2m
    exact (mul_dvd_mul_iff_left (pow_ne_zero m hlin_ne)).mp hdvd2m
  have hdvd_q : wLin xG ^ m ∣ qG ^ m * wNorm a b u := by
    have hmul := dvd_mul_of_dvd_right hdvd_sign ((-1 : K[X]) ^ m)
    have hcancel : (-1 : K[X]) ^ m * ((-1 : K[X]) ^ m * qG ^ m * wNorm a b u) =
        qG ^ m * wNorm a b u := by
      calc (-1 : K[X]) ^ m * ((-1 : K[X]) ^ m * qG ^ m * wNorm a b u)
          = ((-1 : K[X]) * (-1)) ^ m * (qG ^ m * wNorm a b u) := by rw [mul_pow]; ring
        _ = qG ^ m * wNorm a b u := by norm_num
    rwa [hcancel] at hmul
  have hcop : IsCoprime (wLin xG) qG := by
    refine ⟨-Polynomial.C (3 * xG ^ 2 + a)⁻¹ * (Polynomial.X + Polynomial.C (2 * xG)),
      Polynomial.C (3 * xG ^ 2 + a)⁻¹, ?_⟩
    have hrem : qG - (Polynomial.X + Polynomial.C (2 * xG)) * wLin xG = Polynomial.C (3 * xG ^ 2 + a) := by
      dsimp only [qG, wLin]
      simp only [map_add, map_mul, map_pow, map_ofNat]; ring
    calc (-Polynomial.C (3 * xG ^ 2 + a)⁻¹ * (Polynomial.X + Polynomial.C (2 * xG))) * wLin xG +
          Polynomial.C (3 * xG ^ 2 + a)⁻¹ * qG
        = Polynomial.C (3 * xG ^ 2 + a)⁻¹ * (qG - (Polynomial.X + Polynomial.C (2 * xG)) * wLin xG) := by ring
      _ = Polynomial.C (3 * xG ^ 2 + a)⁻¹ * Polynomial.C (3 * xG ^ 2 + a) := by rw [hrem]
      _ = Polynomial.C ((3 * xG ^ 2 + a)⁻¹ * (3 * xG ^ 2 + a)) := Polynomial.C_mul.symm
      _ = 1 := by rw [inv_mul_cancel₀ hderiv, map_one]
  exact (hcop.pow).dvd_of_dvd_mul_left hdvd_q

/-- **HEADLINE GENERIC ENGINE — Unconditional Translation-by-`G` Interpolation Floor (`N ≤ 6D + 3`):**
For ANY smooth short Weierstrass curve `y² = x³ + ax + b` over ANY field `K` (`char K ≠ 2`),
ANY odd subgroup order `N ≥ 3`, and ANY bivariate polynomial `P : MvPolynomial (Fin 2) K` matching
the exact discrete log `P(x_k, y_k) = (k : K)` on `1 ≤ k < N`:
**`N ≤ 6 * P.totalDegree + 3`**! -/
theorem shortWeierstrass_translation_by_G_degree_bound (a b : K) (h2 : (2 : K) ≠ 0)
    (N : ℕ) (hN_ge : 3 ≤ N) (hN_odd : N % 2 = 1)
    (ptX ptY : ℕ → K)
    (hspec : ∀ k, 1 ≤ k → k < N → ptY k ≠ 0 ∧ ptY k ^ 2 = ptX k ^ 3 + a * ptX k + b)
    (hneg : ∀ k, 1 ≤ k → k < N → ptX (N - k) = ptX k ∧ ptY (N - k) = -ptY k)
    (hinj : Set.InjOn ptX (Finset.Icc 1 ((N - 1) / 2) : Set ℕ))
    (hderiv : 3 * ptX 1 ^ 2 + a ≠ 0)
    (hadd : ∀ k, 2 ≤ k → k ≤ N - 2 →
      ptX k ≠ ptX 1 ∧
      let lam := (ptY k - ptY 1) / (ptX k - ptX 1)
      ptX (k + 1) = lam ^ 2 - ptX k - ptX 1 ∧
      ptY (k + 1) = lam * (ptX 1 - ptX (k + 1)) - ptY 1)
    (P : MvPolynomial (Fin 2) K)
    (hmatch : ∀ k, 1 ≤ k → k < N → MvPolynomial.eval ![ptX k, ptY k] P = (k : K)) :
    N ≤ 6 * P.totalDegree + 3 := by
  let xG := ptX 1
  let yG := ptY 1
  obtain ⟨hyG_ne, hG_curve⟩ := hspec 1 (by omega) (by omega)
  let u : WCurveElem K := (weierReduceA a b P, weierReduceB a b P)
  let m : ℕ := if u.2 = 0 then 2 * u.1.natDegree else max (2 * u.1.natDegree) (2 * u.2.natDegree + 3)
  have hm_le_3D : m ≤ 3 * P.totalDegree := by
    dsimp only [m, u]
    split_ifs with hB0
    · exact two_mul_natDegree_weierReduceA_le a b P
    · exact max_le (two_mul_natDegree_weierReduceA_le a b P)
        (two_mul_natDegree_weierReduceB_add_three_le a b P hB0)
  have hmA : 2 * u.1.natDegree ≤ m := by dsimp only [m]; split_ifs <;> omega
  have hmB : u.2 ≠ 0 → 2 * u.2.natDegree + 3 ≤ m := by intro h; dsimp only [m]; simp [h]
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hmz : m = 0 := by omega
    have hB0 : u.2 = 0 := by
      by_contra hne; dsimp only [m] at hmz; simp [hne] at hmz
    have hA0 : u.1.natDegree = 0 := by dsimp only [m] at hmz; simp [hB0] at hmz; exact hmz
    have h1 := hmatch 1 (by omega) (by omega)
    have h2m := hmatch 2 (by omega) (by omega)
    rw [eval_weierReduce a b P (hspec 1 (by omega) (by omega)).2] at h1
    rw [eval_weierReduce a b P (hspec 2 (by omega) (by omega)).2] at h2m
    simp only [Nat.cast_one, Nat.cast_ofNat] at h1 h2m
    change u.1.eval (ptX 1) + ptY 1 * u.2.eval (ptX 1) = (1 : K) at h1
    change u.1.eval (ptX 2) + ptY 2 * u.2.eval (ptX 2) = (2 : K) at h2m
    rw [hB0, Polynomial.eval_zero, mul_zero, add_zero] at h1 h2m
    rw [Polynomial.eq_C_of_natDegree_eq_zero hA0, Polynomial.eval_C] at h1 h2m
    have h12 : (1 : K) = (2 : K) := by rw [← h1, h2m]
    have h10 : (1 : K) = 0 := by linear_combination -h12
    exact one_ne_zero h10
  let uPlus1 : WCurveElem K := (u.1 + 1, u.2)
  let F : WCurveElem K := wSub (wLiftShift a b xG yG m u) (wScale (wLin xG ^ m) uPlus1)
  -- 1. Non-vanishing at -G = (xG, -yG), hence `wNorm a b F ≠ 0`!
  have hF_ne_zero : F.1 ≠ 0 ∨ F.2 ≠ 0 := by
    have hval := wEval_wLiftShift_negG_ne_zero hG_curve h2 hyG_ne hm_pos rfl
    have hFeval : wEval F xG (-yG) = wEval (wLiftShift a b xG yG m u) xG (-yG) := by
      dsimp only [F]
      rw [wEval_sub, wEval_scale]
      have hlin0 : (wLin xG).eval xG = 0 := by simp [wLin]
      rw [Polynomial.eval_pow, hlin0, zero_pow (by omega : m ≠ 0), zero_mul, sub_zero]
    rw [← hFeval] at hval
    by_contra hall; push Not at hall
    apply hval; simp [wEval, hall.1, hall.2]
  have hNorm_ne : wNorm a b F ≠ 0 := weier_curve_norm_ne_zero a b hF_ne_zero
  -- 2. Degree bound `natDegree (wNorm a b F) ≤ 3 * m`.
  have hNorm_deg : (wNorm a b F).natDegree ≤ 3 * m := by
    obtain ⟨hL1, hL2⟩ := wLiftShift_deg (a := a) (b := b) (xG := xG) (yG := yG) hmA hmB
    have hF1_deg : 2 * F.1.natDegree ≤ 3 * m := by
      have hS1 : 2 * (wLin xG ^ m * (u.1 + 1)).natDegree ≤ 3 * m := by
        have h1 := Polynomial.natDegree_mul_le (p := wLin xG ^ m) (q := u.1 + 1)
        have h2 := wLin_pow_natDegree_le xG m
        have h3 := Polynomial.natDegree_add_le u.1 (1 : K[X])
        simp only [Polynomial.natDegree_one] at h3; omega
      have hs := Polynomial.natDegree_sub_le (wLiftShift a b xG yG m u).1 (wLin xG ^ m * (u.1 + 1))
      dsimp only [F, wSub, wScale, uPlus1]; omega
    have hF2_deg : F.2 = 0 ∨ 2 * F.2.natDegree + 3 ≤ 3 * m := by
      by_cases h0 : F.2 = 0
      · exact Or.inl h0
      · right
        have hS2 : (wLin xG ^ m * u.2) = 0 ∨ 2 * (wLin xG ^ m * u.2).natDegree + 3 ≤ 3 * m := by
          by_cases hu2 : u.2 = 0
          · exact Or.inl (by simp [hu2])
          · right
            have h1 := Polynomial.natDegree_mul_le (p := wLin xG ^ m) (q := u.2)
            have h2 := wLin_pow_natDegree_le xG m
            have h3 := hmB hu2; omega
        dsimp only [F, wSub, wScale, uPlus1] at h0 ⊢
        rcases hL2 with hL2z | hL2d
        · rcases hS2 with hS2z | hS2d
          · exfalso; exact h0 (by rw [hL2z, hS2z, sub_self])
          · rw [hL2z, zero_sub, Polynomial.natDegree_neg]; exact hS2d
        · rcases hS2 with hS2z | hS2d
          · rw [hS2z, sub_zero]; omega
          · have hs := Polynomial.natDegree_sub_le (wLiftShift a b xG yG m u).2 (wLin xG ^ m * u.2)
            omega
    have h1 : (F.1 ^ 2).natDegree ≤ 3 * m := by
      have := Polynomial.natDegree_pow_le (p := F.1) (n := 2); omega
    have h2 : (weierH a b * F.2 ^ 2).natDegree ≤ 3 * m := by
      rcases hF2_deg with hz | hd
      · simp [hz]
      · have m1 := Polynomial.natDegree_mul_le (p := weierH a b) (q := F.2 ^ 2)
        have m2 := Polynomial.natDegree_pow_le (p := F.2) (n := 2)
        rw [weierH_natDegree] at m1; omega
    exact le_trans (Polynomial.natDegree_sub_le _ _) (max_le h1 h2)
  -- 3. Order-`m` cancellation `(X - xG)^m ∣ wNorm a b F`, yielding `M` with `M.natDegree ≤ 2 * m`.
  have hvanF : WVanishesAtG a b xG yG m F := by
    refine wVan_sub (wVan_wLiftShift hG_curve hmA hmB) ?_
    have hsc := wVan_scale_linPow (a := a) (b := b) (xG := xG) (yG := yG) (k := 0) (m := m)
      (1 : K[X]) (wVan_zero a b xG yG uPlus1)
    simpa [one_mul, add_zero] using hsc
  obtain ⟨M, hM_eq⟩ := wLin_pow_dvd_wNorm_of_wVanishesAtG hG_curve hderiv hvanF
  have hM_ne : M ≠ 0 := fun h0 => hNorm_ne (by rw [hM_eq, h0, mul_zero])
  have hlin_mon : (wLin xG ^ m).Monic := (Polynomial.monic_X_sub_C xG).pow m
  have hM_deg : M.natDegree ≤ 2 * m := by
    have hd := congrArg Polynomial.natDegree hM_eq
    have hlin_deg : (wLin xG ^ m).natDegree = m := by
      dsimp only [wLin]
      rw [(Polynomial.monic_X_sub_C xG).natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    rw [hlin_mon.natDegree_mul' hM_ne, hlin_deg] at hd
    omega
  -- 4. For every `k ∈ Icc 2 ((N - 1) / 2)`, `(X - ptX k)^2 ∣ M`!
  let idx := Finset.Icc 2 ((N - 1) / 2)
  have hF_eval_zero : ∀ k, 2 ≤ k → k ≤ N - 2 → wEval F (ptX k) (ptY k) = 0 := by
    intro k hk2 hkN
    obtain ⟨_, hPk⟩ := hspec k (by omega) (by omega)
    obtain ⟨_, hPk1⟩ := hspec (k + 1) (by omega) (by omega)
    obtain ⟨hx_ne, hx', hy'⟩ := hadd k hk2 hkN
    have hL := wEval_wLiftShift hG_curve hPk hx_ne hmA hmB
    have hlin_eval : (wLin xG ^ m).eval (ptX k) = (ptX k - xG) ^ m := by simp [wLin]
    dsimp only [F]
    rw [wEval_sub, wEval_scale, hlin_eval, hL]
    have hu_k1 : wEval u (ptX (k + 1)) (ptY (k + 1)) = ((k + 1 : ℕ) : K) := by
      have hm1 := hmatch (k + 1) (by omega) (by omega)
      rw [eval_weierReduce a b P hPk1] at hm1; exact hm1
    have hu_k : wEval uPlus1 (ptX k) (ptY k) = (k : K) + 1 := by
      have hm0 := hmatch k (by omega) (by omega)
      rw [eval_weierReduce a b P hPk] at hm0
      dsimp only [wEval, uPlus1] at hm0 ⊢
      simp only [Polynomial.eval_add, Polynomial.eval_one]
      linear_combination hm0
    rw [← hx', ← hy', hu_k1, hu_k, Nat.cast_add, Nat.cast_one, sub_self]
  have hdvd_M : ∀ k ∈ idx, (Polynomial.X - Polynomial.C (ptX k)) ^ 2 ∣ M := by
    intro k hk
    obtain ⟨hk2, hk_le⟩ := Finset.mem_Icc.mp hk
    have hkn : k < N := by omega
    have hnk2 : 2 ≤ N - k := by omega
    have hnkN : N - k ≤ N - 2 := by omega
    have h0_pos := hF_eval_zero k hk2 (by omega)
    have h0_neg := hF_eval_zero (N - k) hnk2 hnkN
    obtain ⟨hXn, hYn⟩ := hneg k (by omega) hkn
    rw [hXn, hYn] at h0_neg
    dsimp only [wEval] at h0_pos h0_neg
    have hF1_0 : F.1.eval (ptX k) = 0 := by
      have h2F1 : 2 * F.1.eval (ptX k) = 0 := by linear_combination h0_pos + h0_neg
      exact (mul_eq_zero.mp h2F1).resolve_left h2
    have hF2_0 : F.2.eval (ptX k) = 0 := by
      have h2yF2 : (2 * ptY k) * F.2.eval (ptX k) = 0 := by linear_combination h0_pos - h0_neg
      exact (mul_eq_zero.mp h2yF2).resolve_left (mul_ne_zero h2 (hspec k (by omega) hkn).1)
    have hd1 : Polynomial.X - Polynomial.C (ptX k) ∣ F.1 := Polynomial.dvd_iff_isRoot.mpr hF1_0
    have hd2 : Polynomial.X - Polynomial.C (ptX k) ∣ F.2 := Polynomial.dvd_iff_isRoot.mpr hF2_0
    have hdNorm : (Polynomial.X - Polynomial.C (ptX k)) ^ 2 ∣ wNorm a b F := by
      rcases hd1 with ⟨q₁, hq₁⟩; rcases hd2 with ⟨q₂, hq₂⟩
      refine ⟨q₁ ^ 2 - weierH a b * q₂ ^ 2, ?_⟩
      dsimp only [wNorm]; rw [hq₁, hq₂]; ring
    rw [hM_eq] at hdNorm
    have hx_ne : ptX k ≠ xG := (hadd k hk2 (by omega)).1
    have hcop_lin : IsCoprime (Polynomial.X - Polynomial.C (ptX k)) (wLin xG) := by
      refine ⟨Polynomial.C (xG - ptX k)⁻¹, -Polynomial.C (xG - ptX k)⁻¹, ?_⟩
      have hne' : xG - ptX k ≠ 0 := sub_ne_zero.mpr hx_ne.symm
      dsimp only [wLin]
      calc Polynomial.C (xG - ptX k)⁻¹ * (Polynomial.X - Polynomial.C (ptX k)) +
            (-Polynomial.C (xG - ptX k)⁻¹) * (Polynomial.X - Polynomial.C xG)
          = Polynomial.C (xG - ptX k)⁻¹ * Polynomial.C (xG - ptX k) := by
              simp only [map_sub]; ring
        _ = Polynomial.C ((xG - ptX k)⁻¹ * (xG - ptX k)) := Polynomial.C_mul.symm
        _ = 1 := by rw [inv_mul_cancel₀ hne', map_one]
    have hcop_pow : IsCoprime ((Polynomial.X - Polynomial.C (ptX k)) ^ 2) (wLin xG ^ m) :=
      (hcop_lin.pow_left : IsCoprime ((Polynomial.X - Polynomial.C (ptX k)) ^ 2) (wLin xG)).pow_right
    exact hcop_pow.dvd_of_dvd_mul_left hdNorm
  -- 5. Product of pairwise-coprime `(X - ptX k)^2` divides `M` ⇒ `2 * idx.card ≤ M.natDegree`.
  have hprod_dvd : (∏ k ∈ idx, (Polynomial.X - Polynomial.C (ptX k)) ^ 2) ∣ M := by
    refine Finset.prod_dvd_of_coprime ?_ hdvd_M
    intro i hi j hj hij
    have hi_icc := Finset.mem_Icc.mp hi
    have hj_icc := Finset.mem_Icc.mp hj
    have hi_half : i ∈ (Finset.Icc 1 ((N - 1) / 2) : Set ℕ) :=
      Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, hi_icc.2⟩)
    have hj_half : j ∈ (Finset.Icc 1 ((N - 1) / 2) : Set ℕ) :=
      Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, hj_icc.2⟩)
    have hx_ne : ptX i ≠ ptX j := fun h => hij (hinj hi_half hj_half h)
    have hcop1 : IsCoprime (Polynomial.X - Polynomial.C (ptX i)) (Polynomial.X - Polynomial.C (ptX j)) := by
      refine ⟨Polynomial.C (ptX j - ptX i)⁻¹, -Polynomial.C (ptX j - ptX i)⁻¹, ?_⟩
      have hne' : ptX j - ptX i ≠ 0 := sub_ne_zero.mpr hx_ne.symm
      calc Polynomial.C (ptX j - ptX i)⁻¹ * (Polynomial.X - Polynomial.C (ptX i)) +
            (-Polynomial.C (ptX j - ptX i)⁻¹) * (Polynomial.X - Polynomial.C (ptX j))
          = Polynomial.C (ptX j - ptX i)⁻¹ * Polynomial.C (ptX j - ptX i) := by
              simp only [map_sub]; ring
        _ = Polynomial.C ((ptX j - ptX i)⁻¹ * (ptX j - ptX i)) := Polynomial.C_mul.symm
        _ = 1 := by rw [inv_mul_cancel₀ hne', map_one]
    exact hcop1.pow
  have hprod_deg : (∏ k ∈ idx, (Polynomial.X - Polynomial.C (ptX k)) ^ 2).natDegree = 2 * idx.card := by
    have hmon : ∀ k ∈ idx, ((Polynomial.X - Polynomial.C (ptX k)) ^ 2).Monic := fun k _ =>
      (Polynomial.monic_X_sub_C (ptX k)).pow 2
    rw [Polynomial.natDegree_prod_of_monic _ _ hmon]
    have hterm : ∀ k ∈ idx, ((Polynomial.X - Polynomial.C (ptX k)) ^ 2).natDegree = 2 := fun k _ => by
      rw [(Polynomial.monic_X_sub_C (ptX k)).natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
  have hdeg_le : 2 * idx.card ≤ M.natDegree := by
    rw [← hprod_deg]
    exact Polynomial.natDegree_le_of_dvd hprod_dvd hM_ne
  have hcard_idx : idx.card = (N - 1) / 2 - 1 := by
    dsimp only [idx]; rw [Nat.card_Icc]; omega
  omega

/-! ### Rational-Function Translation-by-`G` Engine (`N ≤ 6 · max(deg P, deg Q) + 3`) -/

/-- Exact pole order at `O` of a reduced Weierstrass element `u = (A, B)`. -/
private noncomputable def wPoleOrd (u : WCurveElem K) : ℕ :=
  if u.2 = 0 then 2 * u.1.natDegree else max (2 * u.1.natDegree) (2 * u.2.natDegree + 3)

/-- Leading order-`m` coefficient at `O` of `u = (A, B)`. -/
private noncomputable def wTopCoeff (m : ℕ) (u : WCurveElem K) : K :=
  if m % 2 = 0 then u.1.coeff (m / 2) else if 3 ≤ m then u.2.coeff ((m - 3) / 2) else 0

private theorem wTopCoeff_add (m : ℕ) (u v : WCurveElem K) :
    wTopCoeff m (wAdd u v) = wTopCoeff m u + wTopCoeff m v := by
  unfold wTopCoeff wAdd
  split_ifs <;> simp

private theorem wTopCoeff_sub (m : ℕ) (u v : WCurveElem K) :
    wTopCoeff m (wSub u v) = wTopCoeff m u - wTopCoeff m v := by
  unfold wTopCoeff wSub
  split_ifs <;> simp

private theorem wPoleOrd_ne_one (u : WCurveElem K) : wPoleOrd u ≠ 1 := by
  unfold wPoleOrd; split_ifs <;> omega

private theorem wTopCoeff_ne_zero_of_poleOrd {m : ℕ} {u : WCurveElem K}
    (hm : 1 ≤ m) (hord : wPoleOrd u = m) : wTopCoeff m u ≠ 0 := by
  unfold wPoleOrd at hord
  unfold wTopCoeff
  by_cases hB0 : u.2 = 0
  · simp only [hB0, ↓reduceIte] at hord
    have hA_ne : u.1 ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hord; omega
    have hev : m % 2 = 0 := by omega
    have hdiv : m / 2 = u.1.natDegree := by omega
    simp only [hev, ↓reduceIte, hdiv]
    exact Polynomial.leadingCoeff_ne_zero.mpr hA_ne
  · simp only [hB0, ↓reduceIte] at hord
    rcases le_or_gt (2 * u.1.natDegree) (2 * u.2.natDegree + 3) with hle | hgt
    · have hm_eq : m = 2 * u.2.natDegree + 3 := by omega
      have hodd : m % 2 ≠ 0 := by omega
      have hge3 : 3 ≤ m := by omega
      have hdiv : (m - 3) / 2 = u.2.natDegree := by omega
      simp only [hodd, ↓reduceIte, hge3, hdiv]
      exact Polynomial.leadingCoeff_ne_zero.mpr hB0
    · have hm_eq : m = 2 * u.1.natDegree := by omega
      have hA_ne : u.1 ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hgt; omega
      have hev : m % 2 = 0 := by omega
      have hdiv : m / 2 = u.1.natDegree := by omega
      simp only [hev, ↓reduceIte, hdiv]
      exact Polynomial.leadingCoeff_ne_zero.mpr hA_ne

/-- Product top coefficient: when `p.natDegree ≤ dp` and `q.natDegree ≤ dq`,
`(p * q).coeff (dp + dq) = p.coeff dp * q.coeff dq`. -/
private theorem coeff_mul_top {p q : K[X]} {dp dq : ℕ}
    (hp : p.natDegree ≤ dp) (hq : q.natDegree ≤ dq) :
    (p * q).coeff (dp + dq) = p.coeff dp * q.coeff dq := by
  rw [Polynomial.coeff_mul]
  rw [Finset.sum_eq_single (dp, dq)]
  · rintro ⟨a, b⟩ hab hne
    have hsum : a + b = dp + dq := by simpa using hab
    have hlt : dp < a ∨ dq < b := by
      by_contra hnot; push Not at hnot
      exact hne (Prod.ext (by omega) (by omega))
    rcases hlt with ha | hb
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp ha), zero_mul]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq hb), mul_zero]
  · intro hnot
    exfalso; exact hnot (by simp)

private theorem coeff_C_mul_wLin_pow_mul_top (c xG : K) {p : K[X]} {r d : ℕ}
    (hp : p.natDegree ≤ d) :
    (Polynomial.C c * wLin xG ^ r * p).coeff (r + d) = c * p.coeff d := by
  have hlin_deg : (wLin xG ^ r).natDegree = r := by
    dsimp only [wLin]
    rw [(Polynomial.monic_X_sub_C xG).natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  have hlin_coeff : (wLin xG ^ r).coeff r = 1 := by
    have hmon : (wLin xG ^ r).Monic := (Polynomial.monic_X_sub_C xG).pow r
    have hlc := hmon.leadingCoeff
    rwa [Polynomial.leadingCoeff, hlin_deg] at hlc
  rw [mul_assoc, Polynomial.coeff_C_mul]
  rw [coeff_mul_top (le_of_eq hlin_deg) hp, hlin_coeff, one_mul]

private theorem wPow_shiftXNumG_coeff (a b xG yG : K) :
    ∀ i : ℕ, (wPow a b (shiftXNumG a b xG yG) i).1.coeff (2 * i) = xG ^ i
  | 0 => by simp [wPow]
  | i + 1 => by
      rw [wPow]
      dsimp only [wMul]
      rw [Polynomial.coeff_add]
      have hdeg := wPow_shiftXNumG_deg a b xG yG i
      have hs1_deg : (shiftXNumG a b xG yG).1.natDegree ≤ 2 := (shiftXNumG_deg a b xG yG).1
      have hs2_deg : (shiftXNumG a b xG yG).2.natDegree = 0 := by
        dsimp only [shiftXNumG]; exact Polynomial.natDegree_C _
      have hs1_coeff : (shiftXNumG a b xG yG).1.coeff 2 = xG := by
        dsimp only [shiftXNumG]
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_X, Polynomial.coeff_C]
        simp
      have hterm2 : (weierH a b * ((wPow a b (shiftXNumG a b xG yG) i).2 *
          (shiftXNumG a b xG yG).2)).coeff (2 * (i + 1)) = 0 := by
        rcases hdeg.2 with hz | hd2
        · simp [hz]
        · apply Polynomial.coeff_eq_zero_of_natDegree_lt
          have m1 := Polynomial.natDegree_mul_le (p := weierH a b)
            (q := (wPow a b (shiftXNumG a b xG yG) i).2 * (shiftXNumG a b xG yG).2)
          have m2 := Polynomial.natDegree_mul_le
            (p := (wPow a b (shiftXNumG a b xG yG) i).2) (q := (shiftXNumG a b xG yG).2)
          rw [weierH_natDegree] at m1; omega
      have hterm1 : ((wPow a b (shiftXNumG a b xG yG) i).1 *
          (shiftXNumG a b xG yG).1).coeff (2 * (i + 1)) = xG ^ (i + 1) := by
        rw [show 2 * (i + 1) = 2 * i + 2 by ring,
          coeff_mul_top hdeg.1 hs1_deg, wPow_shiftXNumG_coeff a b xG yG i, hs1_coeff, pow_succ]
      rw [hterm1, hterm2, add_zero]

private theorem wMul_shiftY_powX_coeff (a b xG yG : K) (j : ℕ) :
    (wMul a b (shiftYNumG a b xG yG) (wPow a b (shiftXNumG a b xG yG) j)).1.coeff (2 * j + 3) =
      yG * xG ^ j := by
  dsimp only [wMul]
  rw [Polynomial.coeff_add]
  have hdeg := wPow_shiftXNumG_deg a b xG yG j
  have hs1_deg : (shiftYNumG a b xG yG).1.natDegree ≤ 3 := (shiftYNumG_deg a b xG yG).1
  have hs2_deg : (shiftYNumG a b xG yG).2.natDegree ≤ 1 := (shiftYNumG_deg a b xG yG).2
  have hs1_coeff : (shiftYNumG a b xG yG).1.coeff 3 = yG := by
    dsimp only [shiftYNumG]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    simp
  have hterm2 : (weierH a b * ((shiftYNumG a b xG yG).2 *
      (wPow a b (shiftXNumG a b xG yG) j).2)).coeff (2 * j + 3) = 0 := by
    rcases hdeg.2 with hz | hd2
    · simp [hz]
    · apply Polynomial.coeff_eq_zero_of_natDegree_lt
      have m1 := Polynomial.natDegree_mul_le (p := weierH a b)
        (q := (shiftYNumG a b xG yG).2 * (wPow a b (shiftXNumG a b xG yG) j).2)
      have m2 := Polynomial.natDegree_mul_le
        (p := (shiftYNumG a b xG yG).2) (q := (wPow a b (shiftXNumG a b xG yG) j).2)
      rw [weierH_natDegree] at m1; omega
  have hterm1 : ((shiftYNumG a b xG yG).1 *
      (wPow a b (shiftXNumG a b xG yG) j).1).coeff (2 * j + 3) = yG * xG ^ j := by
    rw [show 2 * j + 3 = 3 + 2 * j by ring,
      coeff_mul_top hs1_deg hdeg.1, hs1_coeff, wPow_shiftXNumG_coeff a b xG yG j]
  rw [hterm1, hterm2, add_zero]

/-- Exact top-degree coefficient at `O` of `wLiftShift`: `(wLiftShift m u).1.coeff m = wEval u xG yG`. -/
private theorem wLiftShift_coeff_m {a b xG yG : K} {m : ℕ} {u : WCurveElem K}
    (hmA : 2 * u.1.natDegree ≤ m) (hmB : u.2 ≠ 0 → 2 * u.2.natDegree + 3 ≤ m) :
    (wLiftShift a b xG yG m u).1.coeff m = wEval u xG yG := by
  unfold wLiftShift wAdd wSum wScale wEval
  rw [Polynomial.coeff_add]
  have hsum_coeff : ∀ (r : ℕ) (f : ℕ → K[X]),
      (∑ i ∈ Finset.range r, f i).coeff m = ∑ i ∈ Finset.range r, (f i).coeff m :=
    fun r f => map_sum (Polynomial.lcoeff K m) f (Finset.range r)
  dsimp only
  rw [hsum_coeff]
  have hA : (∑ i ∈ Finset.range (u.1.natDegree + 1),
      (Polynomial.C (u.1.coeff i) * wLin xG ^ (m - 2 * i) *
        (wPow a b (shiftXNumG a b xG yG) i).1).coeff m) = u.1.eval xG := by
    rw [Polynomial.eval_eq_sum_range]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_le : i ≤ u.1.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have htop := coeff_C_mul_wLin_pow_mul_top (u.1.coeff i) xG (r := m - 2 * i) (d := 2 * i)
      (wPow_shiftXNumG_deg a b xG yG i).1
    rw [show m - 2 * i + 2 * i = m by omega, wPow_shiftXNumG_coeff] at htop
    exact htop
  rw [hA]
  by_cases hB0 : u.2 = 0
  · simp [hB0]
  · simp only [hB0, ↓reduceIte]
    rw [hsum_coeff]
    have hmB' := hmB hB0
    have hB : (∑ j ∈ Finset.range (u.2.natDegree + 1),
        (Polynomial.C (u.2.coeff j) * wLin xG ^ (m - (2 * j + 3)) *
          (wMul a b (shiftYNumG a b xG yG) (wPow a b (shiftXNumG a b xG yG) j)).1).coeff m) =
        yG * u.2.eval xG := by
      rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_le : j ≤ u.2.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have htop := coeff_C_mul_wLin_pow_mul_top (u.2.coeff j) xG (r := m - (2 * j + 3))
        (d := 2 * j + 3) (wMul_shiftY_powX_deg a b xG yG j).1
      rw [show m - (2 * j + 3) + (2 * j + 3) = m by omega, wMul_shiftY_powX_coeff] at htop
      rw [htop]; ring
    rw [hB]

/-- Exact evaluation of `wLiftShift m u` at `-G = (xG, -yG)` equals `wTopCoeff m u * (2 * yG) ^ m`. -/
private theorem wEval_wLiftShift_negG_eq {a b xG yG : K}
    (hG : yG ^ 2 = xG ^ 3 + a * xG + b) {m : ℕ} {u : WCurveElem K}
    (hm_pos : 1 ≤ m) (hmA : 2 * u.1.natDegree ≤ m) (hmB : u.2 ≠ 0 → 2 * u.2.natDegree + 3 ≤ m) :
    wEval (wLiftShift a b xG yG m u) xG (-yG) = wTopCoeff m u * (2 * yG) ^ m := by
  have hnegG : (-yG) ^ 2 = xG ^ 3 + a * xG + b := by rw [neg_sq]; exact hG
  have hX := wEval_shiftXNumG_negG hG
  have hY := wEval_shiftYNumG_negG hG
  have hlin0 : (wLin xG).eval xG = 0 := by simp [wLin]
  unfold wLiftShift wTopCoeff
  rw [wEval_add, wEval_wSum]
  by_cases hev : m % 2 = 0
  · simp only [hev, ↓reduceIte]
    have hsumB : wEval (if u.2 = 0 then (0, 0) else wSum (u.2.natDegree + 1) fun j =>
        wScale (Polynomial.C (u.2.coeff j) * wLin xG ^ (m - (2 * j + 3)))
          (wMul a b (shiftYNumG a b xG yG) (wPow a b (shiftXNumG a b xG yG) j))) xG (-yG) = 0 := by
      split_ifs with hB0
      · simp [wEval]
      · have hmB' := hmB hB0
        rw [wEval_wSum]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hj_le : j ≤ u.2.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [wEval_scale, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, hlin0,
          zero_pow (by omega : m - (2 * j + 3) ≠ 0), mul_zero, zero_mul]
    rw [hsumB, add_zero]
    by_cases hle : m / 2 ≤ u.1.natDegree
    · rw [Finset.sum_eq_single (m / 2)]
      · rw [wEval_scale, wEval_pow a b _ hnegG, hX, show m - 2 * (m / 2) = 0 by omega, pow_zero,
          mul_one, Polynomial.eval_C]
        have hpow : (4 * yG ^ 2) ^ (m / 2) = (2 * yG) ^ m := by
          rw [show (4 * yG ^ 2 : K) = (2 * yG) ^ 2 by ring, ← pow_mul, show 2 * (m / 2) = m by omega]
        rw [hpow]
      · intro i hi hne
        have hi_le : i ≤ u.1.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [wEval_scale, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, hlin0,
          zero_pow (by omega : m - 2 * i ≠ 0), mul_zero, zero_mul]
      · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))
    · have h0 : u.1.coeff (m / 2) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [h0, zero_mul]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi_le : i ≤ u.1.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [wEval_scale, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, hlin0,
        zero_pow (by omega : m - 2 * i ≠ 0), mul_zero, zero_mul]
  · simp only [hev, ↓reduceIte]
    have hsumA : (∑ i ∈ Finset.range (u.1.natDegree + 1),
        wEval (wScale (Polynomial.C (u.1.coeff i) * wLin xG ^ (m - 2 * i))
          (wPow a b (shiftXNumG a b xG yG) i)) xG (-yG)) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi_le : i ≤ u.1.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [wEval_scale, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, hlin0,
        zero_pow (by omega : m - 2 * i ≠ 0), mul_zero, zero_mul]
    rw [hsumA, zero_add]
    by_cases hB0 : u.2 = 0
    · simp only [hB0, ↓reduceIte, Polynomial.coeff_zero]
      split_ifs <;> simp [wEval]
    · have hmB' := hmB hB0
      have hge3 : 3 ≤ m := by omega
      simp only [hB0, hge3, ↓reduceIte]
      rw [wEval_wSum]
      by_cases hle : (m - 3) / 2 ≤ u.2.natDegree
      · rw [Finset.sum_eq_single ((m - 3) / 2)]
        · rw [wEval_scale, wEval_mul a b _ _ hnegG, wEval_pow a b _ hnegG, hY, hX,
            show m - (2 * ((m - 3) / 2) + 3) = 0 by omega, pow_zero, mul_one, Polynomial.eval_C]
          have hpow : 8 * yG ^ 3 * (4 * yG ^ 2) ^ ((m - 3) / 2) = (2 * yG) ^ m := by
            rw [show (8 * yG ^ 3 : K) = (2 * yG) ^ 3 by ring,
              show (4 * yG ^ 2 : K) = (2 * yG) ^ 2 by ring, ← pow_mul, ← pow_add,
              show 3 + 2 * ((m - 3) / 2) = m by omega]
          rw [hpow]
        · intro j hj hne
          have hj_le : j ≤ u.2.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [wEval_scale, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, hlin0,
            zero_pow (by omega : m - (2 * j + 3) ≠ 0), mul_zero, zero_mul]
        · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))
      · have h0 : u.2.coeff ((m - 3) / 2) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [h0, zero_mul]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hj_le : j ≤ u.2.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [wEval_scale, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, hlin0,
          zero_pow (by omega : m - (2 * j + 3) ≠ 0), mul_zero, zero_mul]

/-- Multiplicativity of `wTopCoeff` when multiplying a degree-`≤ m` lifted element `L` by `v` of
pole order `≤ m`. -/
private theorem wTopCoeff_mul_lift {a b : K} {m : ℕ} {L v : WCurveElem K}
    (hm2 : 2 ≤ m)
    (hL1 : L.1.natDegree ≤ m) (hL2 : L.2 = 0 ∨ L.2.natDegree + 2 ≤ m)
    (hv1 : 2 * v.1.natDegree ≤ m) (hv2 : v.2 ≠ 0 → 2 * v.2.natDegree + 3 ≤ m) :
    wTopCoeff (3 * m) (wMul a b L v) = L.1.coeff m * wTopCoeff m v := by
  unfold wTopCoeff wMul
  by_cases hev : m % 2 = 0
  · have h3ev : (3 * m) % 2 = 0 := by omega
    simp only [hev, h3ev, ↓reduceIte, Polynomial.coeff_add]
    have hsplit : 3 * m / 2 = m + m / 2 := by omega
    rw [hsplit, coeff_mul_top hL1 (by omega : v.1.natDegree ≤ m / 2)]
    have hzero : (weierH a b * (L.2 * v.2)).coeff (m + m / 2) = 0 := by
      rcases hL2 with hL2z | hL2d
      · simp [hL2z]
      · by_cases hv2z : v.2 = 0
        · simp [hv2z]
        · have hv2d := hv2 hv2z
          apply Polynomial.coeff_eq_zero_of_natDegree_lt
          have m1 := Polynomial.natDegree_mul_le (p := weierH a b) (q := L.2 * v.2)
          have m2 := Polynomial.natDegree_mul_le (p := L.2) (q := v.2)
          rw [weierH_natDegree] at m1; omega
    rw [hzero, add_zero]
  · have h3odd : (3 * m) % 2 ≠ 0 := by omega
    have hm3 : 3 ≤ m := by omega
    have h3m3 : 3 ≤ 3 * m := by omega
    simp only [hev, h3odd, hm3, h3m3, ↓reduceIte, Polynomial.coeff_add]
    have hsplit : (3 * m - 3) / 2 = m + (m - 3) / 2 := by omega
    rw [hsplit]
    have hterm1 : (L.1 * v.2).coeff (m + (m - 3) / 2) = L.1.coeff m * v.2.coeff ((m - 3) / 2) := by
      by_cases hv2z : v.2 = 0
      · simp [hv2z]
      · exact coeff_mul_top hL1 (by have := hv2 hv2z; omega)
    have hterm2 : (L.2 * v.1).coeff (m + (m - 3) / 2) = 0 := by
      rcases hL2 with hL2z | hL2d
      · simp [hL2z]
      · apply Polynomial.coeff_eq_zero_of_natDegree_lt
        have m1 := Polynomial.natDegree_mul_le (p := L.2) (q := v.1)
        omega
    rw [hterm1, hterm2, add_zero]

/-- Pole-order degree bound for `wMul a b L v` when `L` has lifted degree `≤ m` and `v` has
pole order `≤ m`. -/
private theorem wMul_lift_deg {a b : K} {m : ℕ} {L v : WCurveElem K}
    (hL1 : L.1.natDegree ≤ m) (hL2 : L.2 = 0 ∨ L.2.natDegree + 2 ≤ m)
    (hv1 : 2 * v.1.natDegree ≤ m) (hv2 : v.2 ≠ 0 → 2 * v.2.natDegree + 3 ≤ m) :
    2 * (wMul a b L v).1.natDegree ≤ 3 * m ∧
    ((wMul a b L v).2 = 0 ∨ 2 * (wMul a b L v).2.natDegree + 3 ≤ 3 * m) := by
  dsimp only [wMul]
  constructor
  · have ha : 2 * (L.1 * v.1).natDegree ≤ 3 * m := by
      have := Polynomial.natDegree_mul_le (p := L.1) (q := v.1); omega
    have hb : 2 * (weierH a b * (L.2 * v.2)).natDegree ≤ 3 * m := by
      rcases hL2 with hL2z | hL2d
      · simp [hL2z]
      · by_cases hv2z : v.2 = 0
        · simp [hv2z]
        · have hv2d := hv2 hv2z
          have m1 := Polynomial.natDegree_mul_le (p := weierH a b) (q := L.2 * v.2)
          have m2 := Polynomial.natDegree_mul_le (p := L.2) (q := v.2)
          rw [weierH_natDegree] at m1; omega
    have hs := Polynomial.natDegree_add_le (L.1 * v.1) (weierH a b * (L.2 * v.2))
    omega
  · by_cases h0 : L.1 * v.2 + L.2 * v.1 = 0
    · exact Or.inl h0
    · right
      have ha : L.1 * v.2 = 0 ∨ 2 * (L.1 * v.2).natDegree + 3 ≤ 3 * m := by
        by_cases hv2z : v.2 = 0
        · exact Or.inl (by simp [hv2z])
        · right; have hv2d := hv2 hv2z
          have := Polynomial.natDegree_mul_le (p := L.1) (q := v.2); omega
      have hb : L.2 * v.1 = 0 ∨ 2 * (L.2 * v.1).natDegree + 3 ≤ 3 * m := by
        rcases hL2 with hL2z | hL2d
        · exact Or.inl (by simp [hL2z])
        · right; have := Polynomial.natDegree_mul_le (p := L.2) (q := v.1); omega
      rcases ha with haz | had
      · rcases hb with hbz | hbd
        · exfalso; exact h0 (by rw [haz, hbz, add_zero])
        · rw [haz, zero_add]; exact hbd
      · rcases hb with hbz | hbd
        · rw [hbz, add_zero]; exact had
        · have := Polynomial.natDegree_add_le (L.1 * v.2) (L.2 * v.1); omega

/-- **HEADLINE GENERIC ENGINE — Unconditional Rational-Function Translation-by-`G` Interpolation
Floor (`N ≤ 6 · max(deg P, deg Q) + 3`):**
Extends `shortWeierstrass_translation_by_G_degree_bound` to ALL rational functions `P / Q` over
ANY field `K` (`char K ≠ 2`, `(N : K) ≠ 0`), proving **`N ≤ 6 * max P.totalDegree Q.totalDegree + 3`**
with ZERO Strassen graph-degree or algebraic-geometry hypotheses! -/
theorem shortWeierstrass_translation_by_G_rat_degree_bound (a b : K) (h2 : (2 : K) ≠ 0)
    (N : ℕ) (hN_ge : 3 ≤ N) (hN_odd : N % 2 = 1) (hN_ne_zero : (N : K) ≠ 0)
    (ptX ptY : ℕ → K)
    (hspec : ∀ k, 1 ≤ k → k < N → ptY k ≠ 0 ∧ ptY k ^ 2 = ptX k ^ 3 + a * ptX k + b)
    (hneg : ∀ k, 1 ≤ k → k < N → ptX (N - k) = ptX k ∧ ptY (N - k) = -ptY k)
    (hinj : Set.InjOn ptX (Finset.Icc 1 ((N - 1) / 2) : Set ℕ))
    (hderiv : 3 * ptX 1 ^ 2 + a ≠ 0)
    (hadd : ∀ k, 2 ≤ k → k ≤ N - 2 →
      ptX k ≠ ptX 1 ∧
      let lam := (ptY k - ptY 1) / (ptX k - ptX 1)
      ptX (k + 1) = lam ^ 2 - ptX k - ptX 1 ∧
      ptY (k + 1) = lam * (ptX 1 - ptX (k + 1)) - ptY 1)
    (P Q : MvPolynomial (Fin 2) K)
    (hmatch : ∀ k, 1 ≤ k → k < N →
      MvPolynomial.eval ![ptX k, ptY k] Q ≠ 0 ∧
      MvPolynomial.eval ![ptX k, ptY k] P / MvPolynomial.eval ![ptX k, ptY k] Q = (k : K)) :
    N ≤ 6 * max P.totalDegree Q.totalDegree + 3 := by
  let xG := ptX 1
  let yG := ptY 1
  obtain ⟨hyG_ne, hG_curve⟩ := hspec 1 (by omega) (by omega)
  let u : WCurveElem K := (weierReduceA a b P, weierReduceB a b P)
  let v : WCurveElem K := (weierReduceA a b Q, weierReduceB a b Q)
  let m : ℕ := max (wPoleOrd u) (wPoleOrd v)
  have hm_le_3D : m ≤ 3 * max P.totalDegree Q.totalDegree := by
    have hle_u : wPoleOrd u ≤ 3 * P.totalDegree := by
      dsimp only [wPoleOrd, u]
      split_ifs with hB0
      · exact two_mul_natDegree_weierReduceA_le a b P
      · exact max_le (two_mul_natDegree_weierReduceA_le a b P)
          (two_mul_natDegree_weierReduceB_add_three_le a b P hB0)
    have hle_v : wPoleOrd v ≤ 3 * Q.totalDegree := by
      dsimp only [wPoleOrd, v]
      split_ifs with hB0
      · exact two_mul_natDegree_weierReduceA_le a b Q
      · exact max_le (two_mul_natDegree_weierReduceA_le a b Q)
          (two_mul_natDegree_weierReduceB_add_three_le a b Q hB0)
    exact max_le (hle_u.trans (Nat.mul_le_mul_left 3 (le_max_left _ _)))
      (hle_v.trans (Nat.mul_le_mul_left 3 (le_max_right _ _)))
  have huA : 2 * u.1.natDegree ≤ m := by
    have : 2 * u.1.natDegree ≤ wPoleOrd u := by dsimp only [wPoleOrd]; split_ifs <;> omega
    exact this.trans (le_max_left _ _)
  have huB : u.2 ≠ 0 → 2 * u.2.natDegree + 3 ≤ m := fun h => by
    have : 2 * u.2.natDegree + 3 ≤ wPoleOrd u := by dsimp only [wPoleOrd]; simp [h]
    exact this.trans (le_max_left _ _)
  have hvA : 2 * v.1.natDegree ≤ m := by
    have : 2 * v.1.natDegree ≤ wPoleOrd v := by dsimp only [wPoleOrd]; split_ifs <;> omega
    exact this.trans (le_max_right _ _)
  have hvB : v.2 ≠ 0 → 2 * v.2.natDegree + 3 ≤ m := fun h => by
    have : 2 * v.2.natDegree + 3 ≤ wPoleOrd v := by dsimp only [wPoleOrd]; simp [h]
    exact this.trans (le_max_right _ _)
  have hm_ge_2 : 2 ≤ m := by
    have hm_ne_0 : m ≠ 0 := by
      intro hmz
      have hu0 : wPoleOrd u = 0 := by omega
      have hv0 : wPoleOrd v = 0 := by omega
      have hu2 : u.2 = 0 := by by_contra hne; dsimp only [wPoleOrd] at hu0; simp [hne] at hu0
      have hv2 : v.2 = 0 := by by_contra hne; dsimp only [wPoleOrd] at hv0; simp [hne] at hv0
      have hu1 : u.1.natDegree = 0 := by dsimp only [wPoleOrd] at hu0; simp [hu2] at hu0; exact hu0
      have hv1 : v.1.natDegree = 0 := by dsimp only [wPoleOrd] at hv0; simp [hv2] at hv0; exact hv0
      obtain ⟨hQ1, hR1⟩ := hmatch 1 (by omega) (by omega)
      obtain ⟨hQ2, hR2⟩ := hmatch 2 (by omega) (by omega)
      rw [eval_weierReduce a b P (hspec 1 (by omega) (by omega)).2,
        eval_weierReduce a b Q (hspec 1 (by omega) (by omega)).2] at hR1
      rw [eval_weierReduce a b P (hspec 2 (by omega) (by omega)).2,
        eval_weierReduce a b Q (hspec 2 (by omega) (by omega)).2] at hR2
      simp only [Nat.cast_one, Nat.cast_ofNat] at hR1 hR2
      change (u.1.eval (ptX 1) + ptY 1 * u.2.eval (ptX 1)) /
        (v.1.eval (ptX 1) + ptY 1 * v.2.eval (ptX 1)) = (1 : K) at hR1
      change (u.1.eval (ptX 2) + ptY 2 * u.2.eval (ptX 2)) /
        (v.1.eval (ptX 2) + ptY 2 * v.2.eval (ptX 2)) = (2 : K) at hR2
      simp only [hu2, hv2, Polynomial.eval_zero, mul_zero, add_zero] at hR1 hR2
      rw [Polynomial.eq_C_of_natDegree_eq_zero hu1, Polynomial.eq_C_of_natDegree_eq_zero hv1,
        Polynomial.eval_C, Polynomial.eval_C] at hR1 hR2
      have h12 : (1 : K) = (2 : K) := by rw [← hR1, hR2]
      exact one_ne_zero (by linear_combination -h12 : (1 : K) = 0)
    have hm_ne_1 : m ≠ 1 := by
      rcases max_choice (wPoleOrd u) (wPoleOrd v) with h | h
      · dsimp only [m]; rw [h]; exact wPoleOrd_ne_one u
      · dsimp only [m]; rw [h]; exact wPoleOrd_ne_one v
    omega
  have huvA : 2 * (wAdd u v).1.natDegree ≤ m := by
    have := Polynomial.natDegree_add_le u.1 v.1; dsimp only [wAdd]; omega
  have huvB : (wAdd u v).2 ≠ 0 → 2 * (wAdd u v).2.natDegree + 3 ≤ m := fun h => by
    dsimp only [wAdd] at h ⊢
    by_cases hu2 : u.2 = 0
    · rw [hu2, zero_add] at h ⊢; exact hvB h
    · by_cases hv2 : v.2 = 0
      · rw [hv2, add_zero] at h ⊢; exact huB h
      · have := Polynomial.natDegree_add_le u.2 v.2
        have := huB hu2; have := hvB hv2; omega
  let uLift : WCurveElem K := wLiftShift a b xG yG m u
  let vLift : WCurveElem K := wLiftShift a b xG yG m v
  let F : WCurveElem K := wSub (wMul a b uLift v) (wMul a b vLift (wAdd u v))
  have hUL_deg := wLiftShift_deg (a := a) (b := b) (xG := xG) (yG := yG) huA huB
  have hVL_deg := wLiftShift_deg (a := a) (b := b) (xG := xG) (yG := yG) hvA hvB
  -- 1. Non-vanishing of `F` via simultaneous evaluation at `-G` and top coefficient at `O`!
  have hF_ne_zero : F.1 ≠ 0 ∨ F.2 ≠ 0 := by
    by_contra hall; push Not at hall
    have hF_eval_negG : wEval F xG (-yG) = 0 := by simp [wEval, hall.1, hall.2]
    have hF_top : wTopCoeff (3 * m) F = 0 := by unfold wTopCoeff; split_ifs <;> simp [hall.1, hall.2]
    -- At `-G = P_{N-1}`:
    have hneg1 := hneg 1 (by omega) (by omega)
    obtain ⟨hQ_negG_raw, hR_negG_raw⟩ := hmatch (N - 1) (by omega) (by omega)
    have hQ_negG : wEval v xG (-yG) ≠ 0 := by
      rw [eval_weierReduce a b Q (hspec (N - 1) (by omega) (by omega)).2, hneg1.1, hneg1.2] at hQ_negG_raw
      exact hQ_negG_raw
    have hP_negG : wEval u xG (-yG) = ((N - 1 : ℕ) : K) * wEval v xG (-yG) := by
      rw [eval_weierReduce a b P (hspec (N - 1) (by omega) (by omega)).2,
        eval_weierReduce a b Q (hspec (N - 1) (by omega) (by omega)).2, hneg1.1, hneg1.2] at hR_negG_raw
      exact (div_eq_iff hQ_negG).mp hR_negG_raw
    have huv_negG : wEval (wAdd u v) xG (-yG) = (N : K) * wEval v xG (-yG) := by
      rw [wEval_add, hP_negG, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]; ring
    have hnegG_curve : (-yG) ^ 2 = xG ^ 3 + a * xG + b := by rw [neg_sq]; exact hG_curve
    dsimp only [F] at hF_eval_negG
    rw [wEval_sub, wEval_mul a b _ _ hnegG_curve, wEval_mul a b _ _ hnegG_curve, huv_negG,
      wEval_wLiftShift_negG_eq hG_curve (by omega) huA huB,
      wEval_wLiftShift_negG_eq hG_curve (by omega) hvA hvB] at hF_eval_negG
    have hfac_ne : (2 * yG) ^ m * wEval v xG (-yG) ≠ 0 :=
      mul_ne_zero (pow_ne_zero m (mul_ne_zero h2 hyG_ne)) hQ_negG
    have htop_eq : wTopCoeff m u = (N : K) * wTopCoeff m v := by
      have hprod0 : (wTopCoeff m u - (N : K) * wTopCoeff m v) *
          ((2 * yG) ^ m * wEval v xG (-yG)) = 0 := by
        linear_combination hF_eval_negG
      exact sub_eq_zero.mp ((mul_eq_zero.mp hprod0).resolve_right hfac_ne)
    have htop_v_ne : wTopCoeff m v ≠ 0 := by
      have hor : wTopCoeff m u ≠ 0 ∨ wTopCoeff m v ≠ 0 := by
        rcases max_choice (wPoleOrd u) (wPoleOrd v) with hm_u | hm_v
        · exact Or.inl (wTopCoeff_ne_zero_of_poleOrd (by omega) hm_u.symm)
        · exact Or.inr (wTopCoeff_ne_zero_of_poleOrd (by omega) hm_v.symm)
      intro hv0
      rw [hv0, mul_zero] at htop_eq
      rcases hor with hu0 | hv0'
      · exact hu0 htop_eq
      · exact hv0' hv0
    -- At `O` (top coefficient of order `3 * m`):
    obtain ⟨hQ1_raw, hR1_raw⟩ := hmatch 1 (by omega) (by omega)
    have hQ1 : wEval v xG yG ≠ 0 := by
      rw [eval_weierReduce a b Q hG_curve] at hQ1_raw; exact hQ1_raw
    have hP1 : wEval u xG yG = wEval v xG yG := by
      rw [eval_weierReduce a b P hG_curve, eval_weierReduce a b Q hG_curve, Nat.cast_one] at hR1_raw
      change wEval u xG yG / wEval v xG yG = 1 at hR1_raw
      simpa only [one_mul] using (div_eq_iff hQ1).mp hR1_raw
    dsimp only [F] at hF_top
    rw [wTopCoeff_sub,
      wTopCoeff_mul_lift (by omega) hUL_deg.1 hUL_deg.2 hvA hvB,
      wTopCoeff_mul_lift (by omega) hVL_deg.1 hVL_deg.2 huvA huvB,
      wLiftShift_coeff_m huA huB, wLiftShift_coeff_m hvA hvB,
      wTopCoeff_add, hP1, htop_eq] at hF_top
    have hboom : (N : K) * wEval v xG yG * wTopCoeff m v = 0 := by linear_combination -hF_top
    exact mul_ne_zero (mul_ne_zero hN_ne_zero hQ1) htop_v_ne hboom
  have hNorm_ne : wNorm a b F ≠ 0 := weier_curve_norm_ne_zero a b hF_ne_zero
  -- 2. Degree bound `natDegree (wNorm a b F) ≤ 3 * m`.
  have hNorm_deg : (wNorm a b F).natDegree ≤ 3 * m := by
    have h1 := wMul_lift_deg (a := a) (b := b) hUL_deg.1 hUL_deg.2 hvA hvB
    have h2 := wMul_lift_deg (a := a) (b := b) hVL_deg.1 hVL_deg.2 huvA huvB
    have hF1_deg : 2 * F.1.natDegree ≤ 3 * m := by
      have hs := Polynomial.natDegree_sub_le (wMul a b uLift v).1 (wMul a b vLift (wAdd u v)).1
      dsimp only [F, wSub, uLift, vLift] at hs ⊢; omega
    have hF2_deg : F.2 = 0 ∨ 2 * F.2.natDegree + 3 ≤ 3 * m := by
      by_cases h0 : F.2 = 0
      · exact Or.inl h0
      · right
        dsimp only [F, wSub, uLift, vLift] at h0 ⊢
        rcases h1.2 with h1z | h1d
        · rcases h2.2 with h2z | h2d
          · exfalso; exact h0 (by rw [h1z, h2z, sub_self])
          · rw [h1z, zero_sub, Polynomial.natDegree_neg]; exact h2d
        · rcases h2.2 with h2z | h2d
          · rw [h2z, sub_zero]; exact h1d
          · have hs := Polynomial.natDegree_sub_le
              (wMul a b (wLiftShift a b xG yG m u) v).2
              (wMul a b (wLiftShift a b xG yG m v) (wAdd u v)).2
            omega
    have ha : (F.1 ^ 2).natDegree ≤ 3 * m := by
      have := Polynomial.natDegree_pow_le (p := F.1) (n := 2); omega
    have hb : (weierH a b * F.2 ^ 2).natDegree ≤ 3 * m := by
      rcases hF2_deg with hz | hd
      · simp [hz]
      · have m1 := Polynomial.natDegree_mul_le (p := weierH a b) (q := F.2 ^ 2)
        have m2 := Polynomial.natDegree_pow_le (p := F.2) (n := 2)
        rw [weierH_natDegree] at m1; omega
    exact le_trans (Polynomial.natDegree_sub_le _ _) (max_le ha hb)
  -- 3. Order-`m` vanishing at `+G`, yielding `M` with `M.natDegree ≤ 2 * m`.
  have hvanF : WVanishesAtG a b xG yG m F := by
    have hvan1 : WVanishesAtG a b xG yG m (wMul a b uLift v) := by
      simpa using wVan_mul (wVan_wLiftShift hG_curve huA huB) (wVan_zero a b xG yG v)
    have hvan2 : WVanishesAtG a b xG yG m (wMul a b vLift (wAdd u v)) := by
      simpa using wVan_mul (wVan_wLiftShift hG_curve hvA hvB) (wVan_zero a b xG yG (wAdd u v))
    exact wVan_sub hvan1 hvan2
  obtain ⟨M, hM_eq⟩ := wLin_pow_dvd_wNorm_of_wVanishesAtG hG_curve hderiv hvanF
  have hM_ne : M ≠ 0 := fun h0 => hNorm_ne (by rw [hM_eq, h0, mul_zero])
  have hlin_mon : (wLin xG ^ m).Monic := (Polynomial.monic_X_sub_C xG).pow m
  have hM_deg : M.natDegree ≤ 2 * m := by
    have hd := congrArg Polynomial.natDegree hM_eq
    have hlin_deg : (wLin xG ^ m).natDegree = m := by
      dsimp only [wLin]
      rw [(Polynomial.monic_X_sub_C xG).natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    rw [hlin_mon.natDegree_mul' hM_ne, hlin_deg] at hd
    omega
  -- 4. Double roots `(X - ptX k)^2 ∣ M` for all `k ∈ Icc 2 ((N - 1) / 2)`.
  let idx := Finset.Icc 2 ((N - 1) / 2)
  have hF_eval_zero : ∀ k, 2 ≤ k → k ≤ N - 2 → wEval F (ptX k) (ptY k) = 0 := by
    intro k hk2 hkN
    obtain ⟨_, hPk⟩ := hspec k (by omega) (by omega)
    obtain ⟨_, hPk1⟩ := hspec (k + 1) (by omega) (by omega)
    obtain ⟨hx_ne, hx', hy'⟩ := hadd k hk2 hkN
    have hLu := wEval_wLiftShift hG_curve hPk hx_ne huA huB
    have hLv := wEval_wLiftShift hG_curve hPk hx_ne hvA hvB
    dsimp only [F]
    rw [wEval_sub, wEval_mul a b _ _ hPk, wEval_mul a b _ _ hPk, hLu, hLv, ← hx', ← hy', wEval_add]
    obtain ⟨hQk, hRk⟩ := hmatch k (by omega) (by omega)
    obtain ⟨hQk1, hRk1⟩ := hmatch (k + 1) (by omega) (by omega)
    rw [eval_weierReduce a b P hPk, eval_weierReduce a b Q hPk] at hRk
    rw [eval_weierReduce a b Q hPk] at hQk
    rw [eval_weierReduce a b P hPk1, eval_weierReduce a b Q hPk1] at hRk1
    rw [eval_weierReduce a b Q hPk1] at hQk1
    have hPu : wEval u (ptX k) (ptY k) = (k : K) * wEval v (ptX k) (ptY k) :=
      (div_eq_iff hQk).mp hRk
    have hPu1 : wEval u (ptX (k + 1)) (ptY (k + 1)) =
        ((k + 1 : ℕ) : K) * wEval v (ptX (k + 1)) (ptY (k + 1)) :=
      (div_eq_iff hQk1).mp hRk1
    rw [hPu, hPu1, Nat.cast_add, Nat.cast_one]; ring
  have hdvd_M : ∀ k ∈ idx, (Polynomial.X - Polynomial.C (ptX k)) ^ 2 ∣ M := by
    intro k hk
    obtain ⟨hk2, hk_le⟩ := Finset.mem_Icc.mp hk
    have hkn : k < N := by omega
    have h0_pos := hF_eval_zero k hk2 (by omega)
    have h0_neg := hF_eval_zero (N - k) (by omega) (by omega)
    obtain ⟨hXn, hYn⟩ := hneg k (by omega) hkn
    rw [hXn, hYn] at h0_neg
    dsimp only [wEval] at h0_pos h0_neg
    have hF1_0 : F.1.eval (ptX k) = 0 :=
      (mul_eq_zero.mp (by linear_combination h0_pos + h0_neg : 2 * F.1.eval (ptX k) = 0)).resolve_left h2
    have hF2_0 : F.2.eval (ptX k) = 0 :=
      (mul_eq_zero.mp (by linear_combination h0_pos - h0_neg :
        (2 * ptY k) * F.2.eval (ptX k) = 0)).resolve_left
        (mul_ne_zero h2 (hspec k (by omega) hkn).1)
    have hd1 : Polynomial.X - Polynomial.C (ptX k) ∣ F.1 := Polynomial.dvd_iff_isRoot.mpr hF1_0
    have hd2 : Polynomial.X - Polynomial.C (ptX k) ∣ F.2 := Polynomial.dvd_iff_isRoot.mpr hF2_0
    have hdNorm : (Polynomial.X - Polynomial.C (ptX k)) ^ 2 ∣ wNorm a b F := by
      rcases hd1 with ⟨q₁, hq₁⟩; rcases hd2 with ⟨q₂, hq₂⟩
      refine ⟨q₁ ^ 2 - weierH a b * q₂ ^ 2, ?_⟩
      dsimp only [wNorm]; rw [hq₁, hq₂]; ring
    rw [hM_eq] at hdNorm
    have hx_ne : ptX k ≠ xG := (hadd k hk2 (by omega)).1
    have hcop_lin : IsCoprime (Polynomial.X - Polynomial.C (ptX k)) (wLin xG) := by
      refine ⟨Polynomial.C (xG - ptX k)⁻¹, -Polynomial.C (xG - ptX k)⁻¹, ?_⟩
      have hne' : xG - ptX k ≠ 0 := sub_ne_zero.mpr hx_ne.symm
      dsimp only [wLin]
      calc Polynomial.C (xG - ptX k)⁻¹ * (Polynomial.X - Polynomial.C (ptX k)) +
            (-Polynomial.C (xG - ptX k)⁻¹) * (Polynomial.X - Polynomial.C xG)
          = Polynomial.C (xG - ptX k)⁻¹ * Polynomial.C (xG - ptX k) := by simp only [map_sub]; ring
        _ = Polynomial.C ((xG - ptX k)⁻¹ * (xG - ptX k)) := Polynomial.C_mul.symm
        _ = 1 := by rw [inv_mul_cancel₀ hne', map_one]
    exact ((hcop_lin.pow_left : IsCoprime ((Polynomial.X - Polynomial.C (ptX k)) ^ 2) (wLin xG)).pow_right).dvd_of_dvd_mul_left hdNorm
  have hprod_dvd : (∏ k ∈ idx, (Polynomial.X - Polynomial.C (ptX k)) ^ 2) ∣ M := by
    refine Finset.prod_dvd_of_coprime ?_ hdvd_M
    intro i hi j hj hij
    have hi_icc := Finset.mem_Icc.mp hi
    have hj_icc := Finset.mem_Icc.mp hj
    have hx_ne : ptX i ≠ ptX j := fun h => hij (hinj
      (Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, hi_icc.2⟩))
      (Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, hj_icc.2⟩)) h)
    have hcop1 : IsCoprime (Polynomial.X - Polynomial.C (ptX i)) (Polynomial.X - Polynomial.C (ptX j)) := by
      refine ⟨Polynomial.C (ptX j - ptX i)⁻¹, -Polynomial.C (ptX j - ptX i)⁻¹, ?_⟩
      have hne' : ptX j - ptX i ≠ 0 := sub_ne_zero.mpr hx_ne.symm
      calc Polynomial.C (ptX j - ptX i)⁻¹ * (Polynomial.X - Polynomial.C (ptX i)) +
            (-Polynomial.C (ptX j - ptX i)⁻¹) * (Polynomial.X - Polynomial.C (ptX j))
          = Polynomial.C (ptX j - ptX i)⁻¹ * Polynomial.C (ptX j - ptX i) := by simp only [map_sub]; ring
        _ = Polynomial.C ((ptX j - ptX i)⁻¹ * (ptX j - ptX i)) := Polynomial.C_mul.symm
        _ = 1 := by rw [inv_mul_cancel₀ hne', map_one]
    exact hcop1.pow
  have hprod_deg : (∏ k ∈ idx, (Polynomial.X - Polynomial.C (ptX k)) ^ 2).natDegree = 2 * idx.card := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun k _ => (Polynomial.monic_X_sub_C (ptX k)).pow 2]
    have hterm : ∀ k ∈ idx, ((Polynomial.X - Polynomial.C (ptX k)) ^ 2).natDegree = 2 := fun k _ => by
      rw [(Polynomial.monic_X_sub_C (ptX k)).natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
  have hdeg_le : 2 * idx.card ≤ M.natDegree := by
    rw [← hprod_deg]; exact Polynomial.natDegree_le_of_dvd hprod_dvd hM_ne
  have hcard_idx : idx.card = (N - 1) / 2 - 1 := by dsimp only [idx]; rw [Nat.card_Icc]; omega
  omega

end TranslationByGEngine

/-! ## Section 3: Headline Sharpened Border Arithmetic-Circuit Floors (`519` on `P-521`, `254` on `secp256k1`) -/

private theorem weierstrass_add_distinct_x_coords {K : Type*} [Field K] [DecidableEq K]
    (W : WeierstrassCurve.Affine K) (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0)
    {x₁ y₁ x₂ y₂ : K} (h₁ : W.Nonsingular x₁ y₁) (h₂ : W.Nonsingular x₂ y₂) (hx : x₁ ≠ x₂) :
    let lam := (y₁ - y₂) / (x₁ - x₂)
    let x₃ := lam ^ 2 - x₁ - x₂
    let y₃ := lam * (x₂ - x₃) - y₂
    ∃ h₃ : W.Nonsingular x₃ y₃,
      WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ + WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ =
        WeierstrassCurve.Affine.Point.some x₃ y₃ h₃ := by
  intro lam x₃ y₃
  have hadd := WeierstrassCurve.Affine.Point.add_of_X_ne (h₁ := h₁) (h₂ := h₂) hx
  have hsl : W.slope x₁ x₂ y₁ y₂ = lam := WeierstrassCurve.Affine.slope_of_X_ne hx
  have hx₃ : W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂) = x₃ := by
    rw [hsl, WeierstrassCurve.Affine.addX, ha₁, ha₂]; dsimp only [x₃]; ring
  have hy₃ : W.addY x₁ x₂ y₁ (W.slope x₁ x₂ y₁ y₂) = y₃ := by
    rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.negAddY,
      ha₁, ha₃, hsl, WeierstrassCurve.Affine.addX, ha₁, ha₂]
    have hd : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
    dsimp only [y₃, x₃, lam]
    field_simp [hd]
    ring
  have hns₃ : W.Nonsingular x₃ y₃ := by
    rw [← hx₃, ← hy₃]
    exact W.nonsingular_add h₁ h₂ (fun h => hx h.1)
  refine ⟨hns₃, ?_⟩
  rw [hadd]
  simp only [WeierstrassCurve.Affine.Point.some.injEq]
  exact ⟨hx₃, hy₃⟩

private theorem natCast_ne_zero_of_lt_mod {c p : ℕ} (hc0 : 0 < c) (hlt : c < p) :
    (c : ZMod p) ≠ 0 := by
  intro h0
  have hle : p ≤ c := Nat.le_of_dvd hc0 ((ZMod.natCast_eq_zero_iff c p).mp h0)
  omega

/-- Shared helper: derives the coordinate addition equations for `(k + 1) • G = k • G + 1 • G`
for `2 ≤ k ≤ N - 2` on any short Weierstrass curve with odd order `N` and half-range `x`-injectivity. -/
private theorem shortWeierstrass_add_G_coords {F : Type*} [Field F] [DecidableEq F]
    (W : WeierstrassCurve.Affine F) (ha1 : W.a₁ = 0) (ha2 : W.a₂ = 0) (ha3 : W.a₃ = 0)
    (G : W.Point) (N : ℕ) (hN_odd : N % 2 = 1) (hN_gt : 3 ≤ N)
    (ptX ptY : ℕ → F)
    (hspec : ∀ {k}, 1 ≤ k → k < N →
      ∃ hns : W.Nonsingular (ptX k) (ptY k), k • G = .some (ptX k) (ptY k) hns)
    (hnegX : ∀ {k}, 1 ≤ k → k < N → ptX (N - k) = ptX k)
    (hinj : Set.InjOn ptX (Finset.Icc 1 ((N - 1) / 2) : Set ℕ)) :
    ∀ k, 2 ≤ k → k ≤ N - 2 →
      ptX k ≠ ptX 1 ∧
      let lam := (ptY k - ptY 1) / (ptX k - ptX 1)
      ptX (k + 1) = lam ^ 2 - ptX k - ptX 1 ∧
      ptY (k + 1) = lam * (ptX 1 - ptX (k + 1)) - ptY 1 := by
  intro k hk2 hkN
  have hkn : k < N := by omega
  have hx_ne : ptX k ≠ ptX 1 := by
    intro hEq
    rcases le_or_gt k ((N - 1) / 2) with hle | hgt
    · have h1 := hinj (Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, hle⟩))
        (Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) hEq
      omega
    · have h1 := hinj (Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
        (Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
        ((hnegX (by omega) hkn).trans hEq)
      omega
  obtain ⟨hns_k, hP_k⟩ := hspec (by omega) hkn
  obtain ⟨hns_1, hP_1⟩ := hspec (by omega) (by omega : 1 < N)
  obtain ⟨hns_k1, hP_k1⟩ := hspec (k := k + 1) (by omega) (by omega)
  obtain ⟨_, hsum⟩ := weierstrass_add_distinct_x_coords W ha1 ha2 ha3 hns_k hns_1 hx_ne
  have hk1_eq : (k + 1) • G = k • G + 1 • G := add_nsmul G k 1
  rw [hP_k1, hP_k, hP_1, hsum] at hk1_eq
  obtain ⟨hx_out, hy_out⟩ := (WeierstrassCurve.Affine.Point.some.injEq _ _ _ _ _ _).mp hk1_eq
  refine ⟨hx_ne, hx_out, ?_⟩
  rw [hx_out]; exact hy_out

/-- **HEADLINE — Unconditional Translation-by-`G` Interpolation Bound on Literal `NIST P-521`:**
`p521_n ≤ 6 * P.totalDegree + 3` (`4×` tighter than the doubling-based `24D + 31`!),
yielding **`2 ^ 518 < P.totalDegree`**! -/
theorem p521_exact_ecdlp_degree_sharp_6D (P : MvPolynomial (Fin 2) (ZMod p521_p))
    (hmatch : ∀ k, 1 ≤ k → k < p521_n → MvPolynomial.eval ![pt521X k, pt521Y k] P = (k : ZMod p521_p)) :
    p521_n ≤ 6 * P.totalDegree + 3 ∧ 2 ^ 518 < P.totalDegree := by
  have h2ne : (2 : ZMod p521_p) ≠ 0 := natCast_ne_zero_of_lt_mod (by decide) (by decide)
  have h3ne : (3 : ZMod p521_p) ≠ 0 := natCast_ne_zero_of_lt_mod (by decide) (by decide)
  have hpt1X : pt521X 1 = (p521_Gx : ZMod p521_p) := by
    unfold pt521X; rw [one_nsmul]; rfl
  have hderiv : 3 * pt521X 1 ^ 2 + (-3 : ZMod p521_p) ≠ 0 := by
    rw [hpt1X, show 3 * (p521_Gx : ZMod p521_p) ^ 2 + (-3 : ZMod p521_p) =
      3 * ((p521_Gx : ZMod p521_p) - 1) * ((p521_Gx : ZMod p521_p) + 1) by ring]
    have hm1 : (p521_Gx : ZMod p521_p) - 1 ≠ 0 := by
      intro h0
      have hval := congrArg ZMod.val (sub_eq_zero.mp h0)
      rw [ZMod.val_natCast_of_lt (by decide : p521_Gx < p521_p), ZMod.val_one] at hval
      exact (by decide : p521_Gx ≠ 1) hval
    have hp1 : (p521_Gx : ZMod p521_p) + 1 ≠ 0 := by
      intro h0
      have hval := congrArg ZMod.val (show ((p521_Gx + 1 : ℕ) : ZMod p521_p) = 0 by push_cast; exact h0)
      rw [ZMod.val_natCast_of_lt (by decide : p521_Gx + 1 < p521_p), ZMod.val_zero] at hval
      exact (by decide : p521_Gx + 1 ≠ 0) hval
    exact mul_ne_zero (mul_ne_zero h3ne hm1) hp1
  have hadd := shortWeierstrass_add_G_coords p521_affCurve rfl rfl rfl p521_G p521_n
    (by decide) (by decide) pt521X pt521Y
    (fun hk1 hkn => let ⟨hns, hP, _, _⟩ := pt521_spec hk1 hkn; ⟨hns, hP⟩)
    (fun hk1 hkn => (pt521_neg hk1 hkn).1) pt521X_injOn_half
  have hbound := shortWeierstrass_translation_by_G_degree_bound
    (-3 : ZMod p521_p) (p521_b : ZMod p521_p) h2ne
    p521_n (by decide) (by decide) pt521X pt521Y
    (fun k hk1 hkn => by
      obtain ⟨_, _, hy, hcurve⟩ := pt521_spec hk1 hkn
      exact ⟨hy, by rw [hcurve]; unfold hVal; ring⟩)
    (fun k hk1 hkn => pt521_neg hk1 hkn)
    pt521X_injOn_half hderiv hadd P hmatch
  have h518 : 6 * 2 ^ 518 + 3 < p521_n := by decide
  exact ⟨hbound, by omega⟩

/-- **HEADLINE — Unconditional `519` Border Arithmetic-Circuit (`ValiantCircuit`) Floor on Literal
`NIST P-521` (1 Gate Below the Compiled `520` Method Ceiling!):**
Upgrades `P521ArithmeticVPFloor.p521_exact_ecdlp_border_floor` from **`517 → 519`**:
EVERY unrestricted straight-line arithmetic program (`ValiantCircuit`) computing exact `NIST P-521`
ECDLP — even in **border** (Laurent-series) complexity — requires **`519 ≤ c.mulSize`** and
**`519 ≤ c.mulDepth`**!
*(Functional agreement at the `n - 1` non-identity points; algebraic model over `𝔽_{p521}`; implies
nothing about Boolean circuit size.)* -/
theorem p521_exact_ecdlp_border_floor_519
    {f : MvPolynomial (Fin 2) (ZMod p521_p)}
    {c : ArithmeticVPFloor.ValiantCircuit (LaurentSeries (ZMod p521_p)) (Fin 2)}
    (h : ArithmeticVPFloor.BorderOutput f c.toPoly)
    (hf : ∀ k : ℕ, 1 ≤ k → k < p521_n → P521PolyMatchesAt f k) :
    519 ≤ c.mulSize ∧ 519 ≤ c.mulDepth := by
  have hd : 2 ^ 518 < f.totalDegree := (p521_exact_ecdlp_degree_sharp_6D f hf).2
  have hs := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (lt_of_lt_of_le hd (h.totalDegree_le.trans c.totalDegree_le_two_pow_mulSize))
  have hdp := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (lt_of_lt_of_le hd (h.totalDegree_le.trans c.totalDegree_le_two_pow_mulDepth))
  exact ⟨by omega, by omega⟩

/-- **BONUS HEADLINE — Unconditional Translation-by-`G` Sharpening on Bitcoin `secp256k1`
(`252 → 254` Border `ValiantCircuit` Floor!):** -/
theorem secp256k1_exact_ecdlp_border_floor_254
    {f : MvPolynomial (Fin 2) (ZMod Secp256k1.p)}
    {c : ArithmeticVPFloor.ValiantCircuit (LaurentSeries (ZMod Secp256k1.p)) (Fin 2)}
    (h : ArithmeticVPFloor.BorderOutput f c.toPoly)
    (hf : ∀ k : ℕ, 1 ≤ k → k < Secp256k1.n →
      MvPolynomial.eval ![AlgebraicFloor.ptX k, AlgebraicFloor.ptY k] f = (k : ZMod Secp256k1.p)) :
    254 ≤ c.mulSize ∧ 254 ≤ c.mulDepth := by
  have h2ne : (2 : ZMod Secp256k1.p) ≠ 0 := natCast_ne_zero_of_lt_mod (by decide) (by decide)
  have h3ne : (3 : ZMod Secp256k1.p) ≠ 0 := natCast_ne_zero_of_lt_mod (by decide) (by decide)
  have hpt1X : AlgebraicFloor.ptX 1 = (Secp256k1.Gx : ZMod Secp256k1.p) := by
    unfold AlgebraicFloor.ptX; rw [one_nsmul]; rfl
  have hderiv : 3 * AlgebraicFloor.ptX 1 ^ 2 + (0 : ZMod Secp256k1.p) ≠ 0 := by
    rw [hpt1X, add_zero]
    exact mul_ne_zero h3ne (pow_ne_zero 2 (natCast_ne_zero_of_lt_mod (by decide) (by decide)))
  have hadd := shortWeierstrass_add_G_coords Secp256k1.affCurve rfl rfl rfl Secp256k1.G Secp256k1.n
    (by decide) (by decide) AlgebraicFloor.ptX AlgebraicFloor.ptY
    (fun hk1 hkn => let ⟨hns, hP, _, _⟩ := AlgebraicFloor.pt_spec hk1 hkn; ⟨hns, hP⟩)
    (fun hk1 hkn => (AlgebraicFloor.pt_neg hk1 hkn).1) AlgebraicFloor.ptX_injOn_half
  have hbound := shortWeierstrass_translation_by_G_degree_bound
    (0 : ZMod Secp256k1.p) (7 : ZMod Secp256k1.p) h2ne
    Secp256k1.n (by decide) (by decide) AlgebraicFloor.ptX AlgebraicFloor.ptY
    (fun k hk1 hkn => by
      obtain ⟨_, _, hy, hcurve⟩ := AlgebraicFloor.pt_spec hk1 hkn
      exact ⟨hy, by rw [hcurve]; simp⟩)
    (fun k hk1 hkn => AlgebraicFloor.pt_neg hk1 hkn)
    AlgebraicFloor.ptX_injOn_half hderiv hadd f hf
  have h253_num : 6 * 2 ^ 253 + 3 < Secp256k1.n := by decide
  have hd : 2 ^ 253 < f.totalDegree := by omega
  have h1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (lt_of_lt_of_le hd (h.totalDegree_le.trans c.totalDegree_le_two_pow_mulSize))
  have h2 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (lt_of_lt_of_le hd (h.totalDegree_le.trans c.totalDegree_le_two_pow_mulDepth))
  exact ⟨by omega, by omega⟩

/-- **UNCONDITIONAL RATIONAL & DIVISION-GATE SHARPENING ON LITERAL `NIST P-521` (`516 → 519`!):**
Every rational function `P / Q` computing exact `NIST P-521` ECDLP satisfies
`p521_n ≤ 6 * max P.totalDegree Q.totalDegree + 3` and `2 ^ 518 < max P.totalDegree Q.totalDegree`,
and EVERY unrestricted division-gate arithmetic circuit `C : P521RatArithCircuit` requires
**`519 ≤ C.depth`** — upgrading Shield 18 (`516`) unconditionally to `519` (1 gate below the `520`
degree ceiling, zero Strassen graph-degree hypotheses!). -/
theorem p521_exact_rat_arith_depth_ge_519 :
    (∀ P Q : MvPolynomial (Fin 2) (ZMod p521_p),
      (∀ k, 1 ≤ k → k < p521_n →
        MvPolynomial.eval ![pt521X k, pt521Y k] Q ≠ 0 ∧
        MvPolynomial.eval ![pt521X k, pt521Y k] P / MvPolynomial.eval ![pt521X k, pt521Y k] Q =
          (k : ZMod p521_p)) →
      p521_n ≤ 6 * max P.totalDegree Q.totalDegree + 3 ∧
      2 ^ 518 < max P.totalDegree Q.totalDegree) ∧
    (∀ C : P521RatArithCircuit,
      (∀ k, 1 ≤ k → k < p521_n → C.evalOpt (pt521X k) (pt521Y k) = some (k : ZMod p521_p)) →
      519 ≤ C.depth) := by
  have h2ne : (2 : ZMod p521_p) ≠ 0 := natCast_ne_zero_of_lt_mod (by decide) (by decide)
  have hNne : (p521_n : ZMod p521_p) ≠ 0 := natCast_ne_zero_of_lt_mod (by decide) (by decide)
  have hpt1X : pt521X 1 = (p521_Gx : ZMod p521_p) := by unfold pt521X; rw [one_nsmul]; rfl
  have hderiv : 3 * pt521X 1 ^ 2 + (-3 : ZMod p521_p) ≠ 0 := by
    rw [hpt1X]
    have hval : (3 * p521_Gx ^ 2 - 3 : ℕ) % p521_p ≠ 0 := by decide
    intro h0; apply hval
    have hge : 3 ≤ 3 * p521_Gx ^ 2 := by unfold p521_Gx; norm_num
    have hcast : ((3 * p521_Gx ^ 2 - 3 : ℕ) : ZMod p521_p) = 0 := by
      rw [Nat.cast_sub hge, Nat.cast_mul, Nat.cast_pow]; linear_combination h0
    exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp hcast)
  have hadd := shortWeierstrass_add_G_coords p521_affCurve rfl rfl rfl p521_G p521_n
    (by decide) (by decide) pt521X pt521Y
    (fun hk1 hkn => let ⟨hns, hP, _, _⟩ := pt521_spec hk1 hkn; ⟨hns, hP⟩)
    (fun hk1 hkn => (pt521_neg hk1 hkn).1) pt521X_injOn_half
  have h518 : 6 * 2 ^ 518 + 3 < p521_n := by decide
  have hrat : ∀ P Q : MvPolynomial (Fin 2) (ZMod p521_p),
      (∀ k, 1 ≤ k → k < p521_n →
        MvPolynomial.eval ![pt521X k, pt521Y k] Q ≠ 0 ∧
        MvPolynomial.eval ![pt521X k, pt521Y k] P / MvPolynomial.eval ![pt521X k, pt521Y k] Q =
          (k : ZMod p521_p)) →
      p521_n ≤ 6 * max P.totalDegree Q.totalDegree + 3 ∧
      2 ^ 518 < max P.totalDegree Q.totalDegree := by
    intro P Q hm
    have hb := shortWeierstrass_translation_by_G_rat_degree_bound
      (-3 : ZMod p521_p) (p521_b : ZMod p521_p) h2ne p521_n (by decide) (by decide) hNne
      pt521X pt521Y
      (fun k hk1 hkn => by
        obtain ⟨_, _, hy, hcurve⟩ := pt521_spec hk1 hkn
        exact ⟨hy, by rw [hcurve]; unfold hVal; ring⟩)
      (fun k hk1 hkn => pt521_neg hk1 hkn)
      pt521X_injOn_half hderiv hadd P Q hm
    exact ⟨hb, by omega⟩
  refine ⟨hrat, fun C hC => ?_⟩
  have hdeg := (hrat C.toRat.1 C.toRat.2 fun k hk1 hkn =>
    C.evalOpt_eq_div (pt521X k) (pt521Y k) (k : ZMod p521_p) (hC k hk1 hkn)).2
  exact C.depth_ge_of_deg_gt hdeg

/-- **BONUS — Unconditional Rational & Division-Gate Sharpening on Bitcoin `secp256k1` (`251 → 254`!):** -/
theorem secp256k1_exact_rat_arith_depth_ge_254 :
    (∀ P Q : MvPolynomial (Fin 2) (ZMod Secp256k1.p),
      (∀ k, 1 ≤ k → k < Secp256k1.n →
        MvPolynomial.eval ![AlgebraicFloor.ptX k, AlgebraicFloor.ptY k] Q ≠ 0 ∧
        MvPolynomial.eval ![AlgebraicFloor.ptX k, AlgebraicFloor.ptY k] P /
          MvPolynomial.eval ![AlgebraicFloor.ptX k, AlgebraicFloor.ptY k] Q =
            (k : ZMod Secp256k1.p)) →
      Secp256k1.n ≤ 6 * max P.totalDegree Q.totalDegree + 3 ∧
      2 ^ 253 < max P.totalDegree Q.totalDegree) ∧
    (∀ C : RatArithCircuitG (ZMod Secp256k1.p),
      (∀ k, 1 ≤ k → k < Secp256k1.n →
        C.evalOpt (AlgebraicFloor.ptX k) (AlgebraicFloor.ptY k) = some (k : ZMod Secp256k1.p)) →
      254 ≤ C.depth) := by
  have h2ne : (2 : ZMod Secp256k1.p) ≠ 0 := natCast_ne_zero_of_lt_mod (by decide) (by decide)
  have h3ne : (3 : ZMod Secp256k1.p) ≠ 0 := natCast_ne_zero_of_lt_mod (by decide) (by decide)
  have hNne : (Secp256k1.n : ZMod Secp256k1.p) ≠ 0 := natCast_ne_zero_of_lt_mod (by decide) (by decide)
  have hpt1X : AlgebraicFloor.ptX 1 = (Secp256k1.Gx : ZMod Secp256k1.p) := by
    unfold AlgebraicFloor.ptX; rw [one_nsmul]; rfl
  have hderiv : 3 * AlgebraicFloor.ptX 1 ^ 2 + (0 : ZMod Secp256k1.p) ≠ 0 := by
    rw [hpt1X, add_zero]
    exact mul_ne_zero h3ne (pow_ne_zero 2 (natCast_ne_zero_of_lt_mod (by decide) (by decide)))
  have hadd := shortWeierstrass_add_G_coords Secp256k1.affCurve rfl rfl rfl Secp256k1.G Secp256k1.n
    (by decide) (by decide) AlgebraicFloor.ptX AlgebraicFloor.ptY
    (fun hk1 hkn => let ⟨hns, hP, _, _⟩ := AlgebraicFloor.pt_spec hk1 hkn; ⟨hns, hP⟩)
    (fun hk1 hkn => (AlgebraicFloor.pt_neg hk1 hkn).1) AlgebraicFloor.ptX_injOn_half
  have h253 : 6 * 2 ^ 253 + 3 < Secp256k1.n := by decide
  have hrat : ∀ P Q : MvPolynomial (Fin 2) (ZMod Secp256k1.p),
      (∀ k, 1 ≤ k → k < Secp256k1.n →
        MvPolynomial.eval ![AlgebraicFloor.ptX k, AlgebraicFloor.ptY k] Q ≠ 0 ∧
        MvPolynomial.eval ![AlgebraicFloor.ptX k, AlgebraicFloor.ptY k] P /
          MvPolynomial.eval ![AlgebraicFloor.ptX k, AlgebraicFloor.ptY k] Q =
            (k : ZMod Secp256k1.p)) →
      Secp256k1.n ≤ 6 * max P.totalDegree Q.totalDegree + 3 ∧
      2 ^ 253 < max P.totalDegree Q.totalDegree := by
    intro P Q hm
    have hb := shortWeierstrass_translation_by_G_rat_degree_bound
      (0 : ZMod Secp256k1.p) (7 : ZMod Secp256k1.p) h2ne Secp256k1.n (by decide) (by decide) hNne
      AlgebraicFloor.ptX AlgebraicFloor.ptY
      (fun k hk1 hkn => by
        obtain ⟨_, _, hy, hcurve⟩ := AlgebraicFloor.pt_spec hk1 hkn
        exact ⟨hy, by rw [hcurve]; simp⟩)
      (fun k hk1 hkn => AlgebraicFloor.pt_neg hk1 hkn)
      AlgebraicFloor.ptX_injOn_half hderiv hadd P Q hm
    exact ⟨hb, by omega⟩
  refine ⟨hrat, fun C hC => ?_⟩
  have hdeg := (hrat C.toRat.1 C.toRat.2 fun k hk1 hkn =>
    C.evalOpt_eq_div (AlgebraicFloor.ptX k) (AlgebraicFloor.ptY k) (k : ZMod Secp256k1.p)
      (hC k hk1 hkn)).2
  exact C.depth_ge_of_deg_gt hdeg

/-! ## Section 4: Master Shield 24 Suite Bundle -/

/-- Unified `Prop` bundle for **Shield 24** (Single-Bit Hard-Core `LSB` Rational & Division-Gate
Circuit Floors on `NIST P-521`, Unconditional Translation-by-`G` `519` Border Arithmetic &
Unrestricted Division-Gate Floors on `NIST P-521`, and `254` on `secp256k1`). -/
def P521Shield24Suite : Prop :=
  (∀ (c₀ c₁ : ZMod p521_p), c₀ ≠ c₁ →
    (∀ P Q : MvPolynomial (Fin 2) (ZMod p521_p),
      (∀ k, 1 ≤ k → k < p521_n → P521RatMatchesBitEncAt P Q c₀ c₁ k) →
      2 ^ 516 < max P.totalDegree Q.totalDegree) ∧
    (∀ P : MvPolynomial (Fin 2) (ZMod p521_p),
      (∀ k, 1 ≤ k → k < p521_n → MvPolynomial.eval ![pt521X k, pt521Y k] P = p521BitEnc c₀ c₁ k) →
      2 ^ 517 < P.totalDegree) ∧
    (∀ C : P521RatArithCircuit,
      (∀ k, 1 ≤ k → k < p521_n → C.evalOpt (pt521X k) (pt521Y k) = some (p521BitEnc c₀ c₁ k)) →
      517 ≤ C.depth)) ∧
  (∀ (c₀ c₁ : ZMod p521_p), c₀ ≠ c₁ →
    ∀ (S : Finset ℕ), S ⊆ Finset.Icc 1 (p521_n - 1) →
      (p521_n - 1) / 2 + 2 ^ 455 ≤ S.card →
      (∀ P Q : MvPolynomial (Fin 2) (ZMod p521_p),
        (∀ k ∈ S, P521RatMatchesBitEncAt P Q c₀ c₁ k) →
        2 ^ 452 < max P.totalDegree Q.totalDegree) ∧
      (∀ C : P521RatArithCircuit,
        (∀ k ∈ S, C.evalOpt (pt521X k) (pt521Y k) = some (p521BitEnc c₀ c₁ k)) →
        453 ≤ C.depth)) ∧
  (∀ P : MvPolynomial (Fin 2) (ZMod p521_p),
    (∀ k, 1 ≤ k → k < p521_n → MvPolynomial.eval ![pt521X k, pt521Y k] P = (k : ZMod p521_p)) →
    p521_n ≤ 6 * P.totalDegree + 3 ∧ 2 ^ 518 < P.totalDegree) ∧
  (∀ {f : MvPolynomial (Fin 2) (ZMod p521_p)}
     {c : ArithmeticVPFloor.ValiantCircuit (LaurentSeries (ZMod p521_p)) (Fin 2)},
    ArithmeticVPFloor.BorderOutput f c.toPoly →
    (∀ k : ℕ, 1 ≤ k → k < p521_n → P521PolyMatchesAt f k) →
    519 ≤ c.mulSize ∧ 519 ≤ c.mulDepth) ∧
  (∀ {f : MvPolynomial (Fin 2) (ZMod Secp256k1.p)}
     {c : ArithmeticVPFloor.ValiantCircuit (LaurentSeries (ZMod Secp256k1.p)) (Fin 2)},
    ArithmeticVPFloor.BorderOutput f c.toPoly →
    (∀ k : ℕ, 1 ≤ k → k < Secp256k1.n →
      MvPolynomial.eval ![AlgebraicFloor.ptX k, AlgebraicFloor.ptY k] f = (k : ZMod Secp256k1.p)) →
    254 ≤ c.mulSize ∧ 254 ≤ c.mulDepth) ∧
  (∀ C : P521RatArithCircuit,
    (∀ k, 1 ≤ k → k < p521_n → C.evalOpt (pt521X k) (pt521Y k) = some (k : ZMod p521_p)) →
    519 ≤ C.depth) ∧
  (∀ C : RatArithCircuitG (ZMod Secp256k1.p),
    (∀ k, 1 ≤ k → k < Secp256k1.n →
      C.evalOpt (AlgebraicFloor.ptX k) (AlgebraicFloor.ptY k) = some (k : ZMod Secp256k1.p)) →
    254 ≤ C.depth)

/-- **Master Theorem for Shield 24 (`0 sorry`, `0 native_decide`, standard 3 axioms):** -/
theorem p521_shield24_suite : P521Shield24Suite :=
  ⟨fun c₀ c₁ hc => p521_exact_lsb_rat_and_div_circuit_floor c₀ c₁ hc,
   fun c₀ c₁ hc S hS hcard => p521_tiny_adv_lsb_rat_and_div_circuit_floor c₀ c₁ hc S hS hcard,
   p521_exact_ecdlp_degree_sharp_6D,
   fun h hf => p521_exact_ecdlp_border_floor_519 h hf,
   fun h hf => secp256k1_exact_ecdlp_border_floor_254 h hf,
   p521_exact_rat_arith_depth_ge_519.2,
   secp256k1_exact_rat_arith_depth_ge_254.2⟩

end RhoFloor.P521SingleBitRationalAnd519Sharpening
