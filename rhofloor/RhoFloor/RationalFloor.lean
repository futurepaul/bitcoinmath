module

public import RhoFloor.AlgebraicFloor

/-!
# Rational-Function & Arbitrary-Accuracy Algebraic Floors on `secp256k1`

This module pushes our unconditional, non-generic algebraic lower bounds on Bitcoin's `secp256k1`
(`RhoFloor.AlgebraicFloor`) in **two major directions**, both with **zero `sorry`s**:

1. **Full Rational Functions `P(X, Y) / Q(X, Y)` & Arithmetic Circuits WITH Division (`/`) Gates:**
   Using a 3-line odd-vs-even degree obstruction (`odd_degree_obstruction_ne_zero`: `3 + 2a ≠ 2b`
   for `(X³ + 7) M² = c N²`) together with conjugate rationalization on `y² = x³ + 7`, we rule out
   not only polynomials (`+`, `-`, `*`) but **arbitrary rational functions and field-division
   circuits** over `𝔽_p`:
   * **Exact (`secp256k1_exact_rat_degree_gt_2pow250`, `secp256k1_exact_rat_arith_depth_ge_251`):**
     Every rational function `P / Q` computing exact `secp256k1` ECDLP has
     `max P.totalDegree Q.totalDegree > 2 ^ 250`, forcing every fan-in-2 arithmetic circuit
     *with division gates* (`RatArithCircuit`) to have **`depth ≥ 251`**.
   * **`9/10`-Approximate (`secp256k1_partial_rat_degree_gt_2pow247`,
     `secp256k1_partial_rat_arith_depth_ge_248`):** Even allowing errors or division-by-zero on up
     to `1/10` of the curve still requires **`maxDeg > 2 ^ 247`** and **`depth ≥ 248`**.

2. **Full Lange–Winterhof Arbitrary-Subset Polynomial Floor (`Ω(M² / n)` — down to `50%` and below!):**
   Using a pigeonhole shift `k ↦ k + r` on any subset `S ⊆ {1, ..., n - 1}` of size `M = |S|` and
   exact pole-order parity at `(x_R, -y_R)` (`2 * deg A ≠ 2 * deg B + 3`), we shatter the `7/8`
   threshold of `AlgebraicFloor`:
   * **General subset (`secp256k1_lange_winterhof_poly_bound`):** Any polynomial matching `secp256k1`
     ECDLP on `M ≥ 2` distinct non-zero points satisfies
     `M * (M - 1) ≤ 2 * (n - 1) * (24 * P.totalDegree + 38)`.
   * **`50%`-Accurate (`secp256k1_half_poly_degree_gt_2pow246`,
     `secp256k1_half_arith_depth_ge_247`):** Matching even **half** of Bitcoin's keys (`Pr ≥ 1/2`)
     forces polynomial **`totalDegree > 2 ^ 246`** and arithmetic circuit **`depth ≥ 247`**!
-/

@[expose] public section

namespace RhoFloor.RationalFloor

open RhoFloor.Secp256k1
open RhoFloor.AlgebraicFloor
open scoped Polynomial

/-! ## 1. The 3-Line Odd-vs-Even Degree Obstruction on `y² = x³ + 7` -/

/-- The `secp256k1` curve RHS polynomial `X³ + 7 ∈ 𝔽_p[X]`. -/
noncomputable def hP : (ZMod p)[X] := Polynomial.X ^ 3 + Polynomial.C 7
private noncomputable def fP : (ZMod p)[X] := Polynomial.X ^ 4 - Polynomial.C 56 * Polynomial.X
private noncomputable def gP : (ZMod p)[X] := Polynomial.C 4 * hP
private noncomputable def uP : (ZMod p)[X] :=
  Polynomial.X ^ 6 + Polynomial.C 140 * Polynomial.X ^ 3 - Polynomial.C 392
private noncomputable def vP : (ZMod p)[X] := Polynomial.C 8 * hP ^ 2

private theorem two_ne_zero : (2 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  have hgt : 2 < p := by decide
  omega

private theorem hP_natDegree : hP.natDegree = 3 := by
  unfold hP
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt] <;> simp

private theorem hP_ne_zero : hP ≠ 0 := by
  intro h
  have := congrArg Polynomial.natDegree h
  rw [hP_natDegree, Polynomial.natDegree_zero] at this
  omega

private theorem fP_natDegree_le : fP.natDegree ≤ 4 := by
  unfold fP
  refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) ?_)
  exact le_trans Polynomial.natDegree_mul_le (by simp)

private theorem gP_natDegree_le : gP.natDegree ≤ 3 := by
  unfold gP
  exact le_trans Polynomial.natDegree_mul_le (by simp [hP_natDegree])

private theorem uP_natDegree_le : uP.natDegree ≤ 6 := by
  unfold uP
  refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ (by simp))
  refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
  exact le_trans Polynomial.natDegree_mul_le (by simp)

private theorem vP_natDegree_le : vP.natDegree ≤ 6 := by
  unfold vP
  refine le_trans Polynomial.natDegree_mul_le ?_
  calc (Polynomial.C (8 : ZMod p)).natDegree + (hP ^ 2).natDegree
      ≤ 0 + 2 * hP.natDegree := Nat.add_le_add (by simp) Polynomial.natDegree_pow_le
    _ = 6 := by rw [hP_natDegree]

/-- **3-Line Odd-vs-Even Degree Obstruction Theorem:**
In `𝔽_p[X]`, for any `M, N ∈ 𝔽_p[X]` with `N ≠ 0` and any `c ∈ 𝔽_pˣ`, the polynomial
`(X³ + 7) * M² - c * N²` is **never identically zero** (because LHS has odd degree `3 + 2 deg M`
while RHS has even degree `2 deg N`). -/
theorem odd_degree_obstruction_ne_zero {M N : (ZMod p)[X]} {c : ZMod p}
    (hN : N ≠ 0) (hc : c ≠ 0) :
    hP * M ^ 2 - Polynomial.C c * N ^ 2 ≠ 0 := by
  intro h0
  have hEq : hP * M ^ 2 = Polynomial.C c * N ^ 2 := sub_eq_zero.mp h0
  have hRHS_ne : Polynomial.C c * N ^ 2 ≠ 0 :=
    mul_ne_zero (Polynomial.C_ne_zero.mpr hc) (pow_ne_zero 2 hN)
  have hM_ne : M ≠ 0 := by
    intro hM0
    rw [hM0, zero_pow (by decide), mul_zero] at hEq
    exact hRHS_ne hEq.symm
  have hdeg := congrArg Polynomial.natDegree hEq
  rw [Polynomial.natDegree_mul hP_ne_zero (pow_ne_zero 2 hM_ne),
    Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr hc) (pow_ne_zero 2 hN),
    hP_natDegree, Polynomial.natDegree_C, Polynomial.natDegree_pow, Polynomial.natDegree_pow] at hdeg
  omega

/-- Companion norm non-vanishing lemma: if `L₀ ≠ 0` or `L₁ ≠ 0`, then
`L₀² - (X³ + 7) * L₁² ≠ 0` in `𝔽_p[X]`. -/
theorem curve_norm_ne_zero {L₀ L₁ : (ZMod p)[X]} (h : L₀ ≠ 0 ∨ L₁ ≠ 0) :
    L₀ ^ 2 - hP * L₁ ^ 2 ≠ 0 := by
  by_cases hL₁ : L₁ = 0
  · rcases h with hL₀ | hL₁'
    · subst hL₁
      simpa using pow_ne_zero 2 hL₀
    · exact absurd hL₁ hL₁'
  · intro h0
    have hEq : L₀ ^ 2 = hP * L₁ ^ 2 := sub_eq_zero.mp h0
    have hRHS_ne : hP * L₁ ^ 2 ≠ 0 := mul_ne_zero hP_ne_zero (pow_ne_zero 2 hL₁)
    have hL₀ : L₀ ≠ 0 := by
      intro h0'
      rw [h0', zero_pow (by decide)] at hEq
      exact hRHS_ne hEq.symm
    have hdeg := congrArg Polynomial.natDegree hEq
    rw [Polynomial.natDegree_mul hP_ne_zero (pow_ne_zero 2 hL₁),
      hP_natDegree, Polynomial.natDegree_pow, Polynomial.natDegree_pow] at hdeg
    omega

/-! ## 2. Full Rational Functions `P(X, Y) / Q(X, Y)` on `secp256k1` -/

/-- Fixed-degree homogenization `homDeg e R = ∑_{i=0}^e (R.coeff i) f^i g^(e-i)` clearing
denominators from `R(f(X) / g(X))` whenever `R.natDegree ≤ e`. -/
private noncomputable def homDeg (e : ℕ) (R : (ZMod p)[X]) : (ZMod p)[X] :=
  ∑ i ∈ Finset.range (e + 1), Polynomial.C (R.coeff i) * fP ^ i * gP ^ (e - i)

private theorem eval_homDeg {e : ℕ} {R : (ZMod p)[X]} (hR : R.natDegree ≤ e)
    (x : ZMod p) (hg : gP.eval x ≠ 0) :
    (homDeg e R).eval x = gP.eval x ^ e * R.eval (fP.eval x / gP.eval x) := by
  rw [homDeg, Polynomial.eval_finsetSum]
  have hsum : R.eval (fP.eval x / gP.eval x) =
      ∑ i ∈ Finset.range (e + 1), R.coeff i * (fP.eval x / gP.eval x) ^ i := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hR)]
  rw [hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, div_pow]
  have hpow : gP.eval x ^ e = gP.eval x ^ (e - i) * gP.eval x ^ i := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  rw [hpow]
  have hgi : gP.eval x ^ i ≠ 0 := pow_ne_zero i hg
  field_simp [hgi]

private theorem natDegree_sum_le {ι : Type*} (s : Finset ι)
    (f : ι → (ZMod p)[X]) (B : ℕ) (h : ∀ i ∈ s, (f i).natDegree ≤ B) :
    (∑ i ∈ s, f i).natDegree ≤ B := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (Polynomial.natDegree_add_le _ _)
      (max_le (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

private theorem natDegree_homDeg_le (e : ℕ) (R : (ZMod p)[X]) :
    (homDeg e R).natDegree ≤ 4 * e := by
  apply natDegree_sum_le
  intro i hi
  rw [Finset.mem_range] at hi
  calc (Polynomial.C (R.coeff i) * fP ^ i * gP ^ (e - i)).natDegree
      ≤ (Polynomial.C (R.coeff i) * fP ^ i).natDegree + (gP ^ (e - i)).natDegree :=
        Polynomial.natDegree_mul_le
    _ ≤ ((Polynomial.C (R.coeff i)).natDegree + (fP ^ i).natDegree) + (e - i) * gP.natDegree :=
        Nat.add_le_add Polynomial.natDegree_mul_le Polynomial.natDegree_pow_le
    _ ≤ (0 + i * fP.natDegree) + (e - i) * gP.natDegree := by
        simp only [Polynomial.natDegree_C]
        exact Nat.add_le_add_right (Nat.add_le_add_left Polynomial.natDegree_pow_le 0) _
    _ ≤ (0 + i * 4) + (e - i) * 3 :=
        Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left i fP_natDegree_le) 0)
          (Nat.mul_le_mul_left _ gP_natDegree_le)
    _ ≤ 4 * e := by omega

/-- A rational function `(P, Q)` over `𝔽_p[X, Y]` matches `secp256k1` ECDLP at scalar `k`:
`Q(ptX k, ptY k) ≠ 0` and `P(ptX k, ptY k) / Q(ptX k, ptY k) = k mod p`. -/
def RatMatchesAt (P Q : MvPolynomial (Fin 2) (ZMod p)) (k : ℕ) : Prop :=
  MvPolynomial.eval ![ptX k, ptY k] Q ≠ 0 ∧
  MvPolynomial.eval ![ptX k, ptY k] P / MvPolynomial.eval ![ptX k, ptY k] Q = (k : ZMod p)

/-- **Master Rational-Function Scrambling Bound on `secp256k1`:**
If `P / Q` matches `secp256k1` ECDLP at `k`, `n - k`, `2 * k`, and has non-zero denominator `Q`
at `n - 2 * k` for every `k ∈ T ⊆ {1, ..., (n - 1) / 2}`, then
`T.card ≤ 30 * max P.totalDegree Q.totalDegree + 45`. -/
theorem secp256k1_rat_degree_of_goodSet (P Q : MvPolynomial (Fin 2) (ZMod p))
    (T : Finset ℕ) (hT_sub : T ⊆ Finset.Icc 1 ((n - 1) / 2))
    (hmatch : ∀ k ∈ T, RatMatchesAt P Q k ∧ RatMatchesAt P Q (n - k) ∧
      RatMatchesAt P Q (2 * k) ∧ MvPolynomial.eval ![ptX (n - 2 * k), ptY (n - 2 * k)] Q ≠ 0) :
    T.card ≤ 30 * max P.totalDegree Q.totalDegree + 45 := by
  have hn_odd : n % 2 = 1 := by decide
  set D := max P.totalDegree Q.totalDegree
  have hPD : P.totalDegree ≤ D := le_max_left _ _
  have hQD : Q.totalDegree ≤ D := le_max_right _ _
  set A₁ := reduceA P
  set B₁ := reduceB P
  set A₂ := reduceA Q
  set B₂ := reduceB Q
  have hA₁ : 2 * A₁.natDegree ≤ 3 * D := le_trans (two_mul_natDegree_reduceA_le P) (by omega)
  have hB₁ : 2 * B₁.natDegree ≤ 3 * D := le_trans (two_mul_natDegree_reduceB_le P) (by omega)
  have hA₂ : 2 * A₂.natDegree ≤ 3 * D := le_trans (two_mul_natDegree_reduceA_le Q) (by omega)
  have hB₂ : 2 * B₂.natDegree ≤ 3 * D := le_trans (two_mul_natDegree_reduceB_le Q) (by omega)
  -- Rationalize denominator: `P/Q = (At + y * Bt) / C` on `y² = x³ + 7`.
  set At : (ZMod p)[X] := A₁ * A₂ - hP * B₁ * B₂
  set Bt : (ZMod p)[X] := B₁ * A₂ - A₁ * B₂
  set C : (ZMod p)[X] := A₂ ^ 2 - hP * B₂ ^ 2
  have hAt_deg : At.natDegree ≤ 3 * D + 3 := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · have := Polynomial.natDegree_mul_le (p := A₁) (q := A₂); omega
    · have h1 := Polynomial.natDegree_mul_le (p := hP * B₁) (q := B₂)
      have h2 := Polynomial.natDegree_mul_le (p := hP) (q := B₁)
      rw [hP_natDegree] at h2; omega
  have hBt_deg : Bt.natDegree ≤ 3 * D := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · have := Polynomial.natDegree_mul_le (p := B₁) (q := A₂); omega
    · have := Polynomial.natDegree_mul_le (p := A₁) (q := B₂); omega
  have hC_deg : C.natDegree ≤ 3 * D + 3 := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · have := Polynomial.natDegree_pow_le (p := A₂) (n := 2); omega
    · have h1 := Polynomial.natDegree_mul_le (p := hP) (q := B₂ ^ 2)
      have h2 := Polynomial.natDegree_pow_le (p := B₂) (n := 2)
      rw [hP_natDegree] at h1; omega
  -- Helper: on any `k` with `1 ≤ k < n`, `C.eval (ptX k) = Q(kG) * Q((n-k)G)`.
  have hC_eval : ∀ {k : ℕ}, 1 ≤ k → k < n →
      C.eval (ptX k) =
        MvPolynomial.eval ![ptX k, ptY k] Q * MvPolynomial.eval ![ptX (n - k), ptY (n - k)] Q := by
    intro k hk1 hkn
    obtain ⟨_, _, _, hcurve⟩ := pt_spec hk1 hkn
    have hneg := pt_neg hk1 hkn
    rw [eval_reduce_eq Q hcurve, hneg.1, hneg.2,
      eval_reduce_eq Q (by rw [neg_sq]; exact hcurve)]
    simp only [C, hP, A₂, B₂, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    linear_combination (reduceB Q).eval (ptX k) ^ 2 * hcurve
  -- Helper: if `Q(kG) ≠ 0` and `Q((n-k)G) ≠ 0`, then `C(ptX k) ≠ 0` and
  -- `P(kG) / Q(kG) = (At(ptX k) + ptY k * Bt(ptX k)) / C(ptX k)`.
  have hrat_eval : ∀ {k : ℕ}, 1 ≤ k → k < n →
      MvPolynomial.eval ![ptX k, ptY k] Q ≠ 0 →
      MvPolynomial.eval ![ptX (n - k), ptY (n - k)] Q ≠ 0 →
      C.eval (ptX k) ≠ 0 ∧
      MvPolynomial.eval ![ptX k, ptY k] P / MvPolynomial.eval ![ptX k, ptY k] Q =
        (At.eval (ptX k) + ptY k * Bt.eval (ptX k)) / C.eval (ptX k) := by
    intro k hk1 hkn hQ1 hQ2
    have hCne : C.eval (ptX k) ≠ 0 := by rw [hC_eval hk1 hkn]; exact mul_ne_zero hQ1 hQ2
    refine ⟨hCne, ?_⟩
    obtain ⟨_, _, _, hcurve⟩ := pt_spec hk1 hkn
    have hneg := pt_neg hk1 hkn
    rw [div_eq_div_iff hQ1 hCne, hC_eval hk1 hkn]
    rw [eval_reduce_eq P hcurve, eval_reduce_eq Q hcurve, hneg.1, hneg.2,
      eval_reduce_eq Q (by rw [neg_sq]; exact hcurve)]
    simp only [At, Bt, hP, A₁, B₁, A₂, B₂, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    linear_combination -(reduceB P).eval (ptX k) * (reduceB Q).eval (ptX k) *
      ((reduceA Q).eval (ptX k) + ptY k * (reduceB Q).eval (ptX k)) * hcurve
  -- Image `Z := T.image ptX` has exact size `T.card`.
  let Z : Finset (ZMod p) := T.image ptX
  have hZcard : Z.card = T.card :=
    Finset.card_image_of_injOn (ptX_injOn_half.mono (by exact_mod_cast hT_sub))
  -- Step 1: On every `k ∈ T`, `(C 2 * At - C n * C).eval (ptX k) = 0`.
  have hNegPoly : ∀ k ∈ T, (Polynomial.C 2 * At - Polynomial.C (n : ZMod p) * C).eval (ptX k) = 0 := by
    intro k hk
    have hk_icc := Finset.mem_Icc.mp (hT_sub hk)
    have hkn : k < n := by omega
    have h1 := (hmatch k hk).1
    have h2 := (hmatch k hk).2.1
    have hneg := pt_neg hk_icc.1 hkn
    have hrat1 := hrat_eval hk_icc.1 hkn h1.1 h2.1
    have hrat2 := hrat_eval (k := n - k) (by omega) (by omega) h2.1
      (by rw [Nat.sub_sub_self (le_of_lt hkn)]; exact h1.1)
    have hm1 : (At.eval (ptX k) + ptY k * Bt.eval (ptX k)) / C.eval (ptX k) = (k : ZMod p) :=
      hrat1.2.symm.trans h1.2
    have hm2 : (At.eval (ptX k) + -ptY k * Bt.eval (ptX k)) / C.eval (ptX k) = ((n - k : ℕ) : ZMod p) := by
      have htmp := hrat2.2.symm.trans h2.2
      rwa [hneg.1, hneg.2] at htmp
    have hsum : (k : ZMod p) + ((n - k : ℕ) : ZMod p) = (n : ZMod p) := by
      rw [← Nat.cast_add, Nat.add_sub_of_le (le_of_lt hkn)]
    have hm1' : At.eval (ptX k) + ptY k * Bt.eval (ptX k) = (k : ZMod p) * C.eval (ptX k) :=
      (div_eq_iff hrat1.1).mp hm1
    have hm2' : At.eval (ptX k) + -ptY k * Bt.eval (ptX k) = ((n - k : ℕ) : ZMod p) * C.eval (ptX k) :=
      (div_eq_iff hrat1.1).mp hm2
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
    linear_combination hm1' + hm2' + C.eval (ptX k) * hsum
  -- Case split: is `2 * At - n * C` non-zero, or identically zero?
  by_cases hZero : Polynomial.C 2 * At - Polynomial.C (n : ZMod p) * C = 0
  · -- Subcase 1: `2 * At = n * C`, so `At / C = n / 2` wherever `C ≠ 0`.
    by_cases hT_empty : T = ∅
    · rw [hT_empty, Finset.card_empty]; omega
    · have hAt_eq : ∀ x : ZMod p, At.eval x = ((n : ZMod p) / 2) * C.eval x := by
        intro x
        have h0 := congrArg (Polynomial.eval x) hZero
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_zero] at h0
        have h2 := two_ne_zero
        apply mul_right_cancel₀ h2
        rw [mul_assoc, mul_comm (C.eval x) 2, ← mul_assoc, div_mul_cancel₀ _ h2]
        linear_combination h0
      -- Homogenize `Bt` and `C` to common degree `e := 3 * D + 3`.
      set e := 3 * D + 3
      set Bh := homDeg e Bt
      set Ch := homDeg e C
      set M : (ZMod p)[X] := uP * Bh * C - Polynomial.C 2 * vP * Ch * Bt
      set N : (ZMod p)[X] := vP * Ch * C
      set F : (ZMod p)[X] := hP * M ^ 2 - Polynomial.C (((n : ZMod p) / 2) ^ 2) * N ^ 2
      -- First prove `N ≠ 0` by evaluating at any `k₀ ∈ T`!
      have hN_ne : N ≠ 0 := by
        obtain ⟨k₀, hk₀⟩ := Finset.nonempty_iff_ne_empty.mpr hT_empty
        have hk₀_icc := Finset.mem_Icc.mp (hT_sub hk₀)
        have h2kn : 2 * k₀ < n := by omega
        obtain ⟨_, _, hy, hcurve⟩ := pt_spec hk₀_icc.1 (by omega)
        have hdbl := pt_double hk₀_icc.1 h2kn
        have h2 := two_ne_zero
        have hg_ne : gP.eval (ptX k₀) ≠ 0 := by
          simp only [gP, hP, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
            Polynomial.eval_pow, Polynomial.eval_X, ← hcurve]
          exact mul_ne_zero (show (2 : ZMod p) * 2 ≠ 0 from mul_ne_zero h2 h2) (pow_ne_zero 2 hy)
        have hv_ne : vP.eval (ptX k₀) ≠ 0 := by
          simp only [vP, hP, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
            Polynomial.eval_add, Polynomial.eval_X, ← hcurve]
          exact mul_ne_zero (show (2 : ZMod p) ^ 3 ≠ 0 from pow_ne_zero 3 h2)
            (pow_ne_zero 2 (pow_ne_zero 2 hy))
        have hC1_ne : C.eval (ptX k₀) ≠ 0 := by
          rw [hC_eval hk₀_icc.1 (by omega)]
          exact mul_ne_zero (hmatch k₀ hk₀).1.1 (hmatch k₀ hk₀).2.1.1
        have hC2_ne : C.eval (ptX (2 * k₀)) ≠ 0 := by
          rw [hC_eval (k := 2 * k₀) (by omega) h2kn]
          exact mul_ne_zero (hmatch k₀ hk₀).2.2.1.1 (hmatch k₀ hk₀).2.2.2
        have hx2_eq : ptX (2 * k₀) = fP.eval (ptX k₀) / gP.eval (ptX k₀) := by
          rw [hdbl.1]; simp [fP, gP, hP]
        have hCh_ne : Ch.eval (ptX k₀) ≠ 0 := by
          rw [eval_homDeg hC_deg (ptX k₀) hg_ne, ← hx2_eq]
          exact mul_ne_zero (pow_ne_zero e hg_ne) hC2_ne
        intro hN0
        have hval0 := congrArg (Polynomial.eval (ptX k₀)) hN0
        simp only [N, Polynomial.eval_mul, Polynomial.eval_zero] at hval0
        exact mul_ne_zero (mul_ne_zero hv_ne hCh_ne) hC1_ne hval0
      -- By our 3-line odd-vs-even degree obstruction, `F ≠ 0`!
      have hc_ne : ((n : ZMod p) / 2) ^ 2 ≠ 0 :=
        pow_ne_zero 2 (div_ne_zero n_ne_zero_mod_p two_ne_zero)
      have hF_ne : F ≠ 0 := odd_degree_obstruction_ne_zero hN_ne hc_ne
      -- Show `F` vanishes at `ptX k` for every `k ∈ T`!
      have hF_root : ∀ z ∈ Z, z ∈ F.roots := by
        intro z hz
        rw [Finset.mem_image] at hz
        rcases hz with ⟨k, hk, rfl⟩
        rw [Polynomial.mem_roots hF_ne, Polynomial.IsRoot.def]
        have hk_icc := Finset.mem_Icc.mp (hT_sub hk)
        have h2kn : 2 * k < n := by omega
        obtain ⟨_, _, hy, hcurve⟩ := pt_spec hk_icc.1 (by omega)
        have hdbl := pt_double hk_icc.1 h2kn
        have hrat1 := hrat_eval hk_icc.1 (by omega) (hmatch k hk).1.1 (hmatch k hk).2.1.1
        have hrat2 := hrat_eval (k := 2 * k) (by omega) h2kn (hmatch k hk).2.2.1.1 (hmatch k hk).2.2.2
        have hm1 : (n : ZMod p) / 2 + ptY k * Bt.eval (ptX k) / C.eval (ptX k) = (k : ZMod p) := by
          have h := hrat1.2.symm.trans (hmatch k hk).1.2
          rw [hAt_eq (ptX k), add_div, mul_div_cancel_right₀ _ hrat1.1] at h
          exact h
        have hm2 : (n : ZMod p) / 2 + ptY (2 * k) * Bt.eval (ptX (2 * k)) / C.eval (ptX (2 * k)) =
            2 * (k : ZMod p) := by
          have h := hrat2.2.symm.trans (hmatch k hk).2.2.1.2
          rw [hAt_eq (ptX (2 * k)), add_div, mul_div_cancel_right₀ _ hrat2.1] at h
          simpa only [Nat.cast_mul, Nat.cast_ofNat] using h
        have hdiff : ptY (2 * k) * Bt.eval (ptX (2 * k)) / C.eval (ptX (2 * k)) -
            2 * (ptY k * Bt.eval (ptX k) / C.eval (ptX k)) = (n : ZMod p) / 2 := by
          linear_combination hm2 - 2 * hm1
        set x := ptX k
        set y := ptY k
        have h2 := two_ne_zero
        have hh_eval : hP.eval x = x ^ 3 + 7 := by simp [hP]
        have hg_ne : gP.eval x ≠ 0 := by
          simp only [gP, hP, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
            Polynomial.eval_pow, Polynomial.eval_X, ← hcurve]
          exact mul_ne_zero (show (2 : ZMod p) * 2 ≠ 0 from mul_ne_zero h2 h2) (pow_ne_zero 2 hy)
        have hv_ne : vP.eval x ≠ 0 := by
          simp only [vP, hP, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
            Polynomial.eval_add, Polynomial.eval_X, ← hcurve]
          exact mul_ne_zero (show (2 : ZMod p) ^ 3 ≠ 0 from pow_ne_zero 3 h2)
            (pow_ne_zero 2 (pow_ne_zero 2 hy))
        have hx2_eq : ptX (2 * k) = fP.eval x / gP.eval x := by rw [hdbl.1]; simp [fP, gP, hP]
        have hy2_eq : ptY (2 * k) = y * (uP.eval x / vP.eval x) := by rw [hdbl.2]; simp [uP, vP, hP]
        have hBh_eval : Bh.eval x = gP.eval x ^ e * Bt.eval (ptX (2 * k)) := by
          rw [hx2_eq]; exact eval_homDeg (by omega) x hg_ne
        have hCh_eval : Ch.eval x = gP.eval x ^ e * C.eval (ptX (2 * k)) := by
          rw [hx2_eq]; exact eval_homDeg hC_deg x hg_ne
        have hMy : y * M.eval x = ((n : ZMod p) / 2) * N.eval x := by
          simp only [M, N, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
            hBh_eval, hCh_eval]
          rw [hy2_eq] at hdiff
          have hC1 := hrat1.1
          have hC2 := hrat2.1
          have hmul := congrArg (· * (vP.eval x * (gP.eval x ^ e * C.eval (ptX (2 * k))) * C.eval x)) hdiff
          have hlhs : (y * (uP.eval x / vP.eval x) * Bt.eval (ptX (2 * k)) / C.eval (ptX (2 * k)) -
              2 * (y * Bt.eval x / C.eval x)) *
              (vP.eval x * (gP.eval x ^ e * C.eval (ptX (2 * k))) * C.eval x) =
            y * (uP.eval x * (gP.eval x ^ e * Bt.eval (ptX (2 * k))) * C.eval x -
              2 * vP.eval x * (gP.eval x ^ e * C.eval (ptX (2 * k))) * Bt.eval x) := by
            field_simp [hv_ne, hC1, hC2]
          rw [hlhs] at hmul
          linear_combination hmul
        -- Square `hMy` using `y ^ 2 = hP.eval x`!
        simp only [F, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow]
        have hsq := congrArg (· ^ 2) hMy
        have hy2_h : y ^ 2 = hP.eval x := by rw [hh_eval]; exact hcurve
        linear_combination hsq - M.eval x ^ 2 * hy2_h
      -- Degree of `F`: `deg M ≤ 5e + 6`, `deg N ≤ 5e + 6`, `deg F ≤ 10e + 15 = 30D + 45`!
      have hM_deg : M.natDegree ≤ 5 * e + 6 := by
        dsimp only [M]
        refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
        · have h1 := Polynomial.natDegree_mul_le (p := uP * Bh) (q := C)
          have h2 := Polynomial.natDegree_mul_le (p := uP) (q := Bh)
          have h3 := uP_natDegree_le
          have h4 : Bh.natDegree ≤ 4 * e := natDegree_homDeg_le e Bt
          omega
        · have h1 := Polynomial.natDegree_mul_le (p := Polynomial.C 2 * vP * Ch) (q := Bt)
          have h2 := Polynomial.natDegree_mul_le (p := Polynomial.C 2 * vP) (q := Ch)
          have h3 := Polynomial.natDegree_mul_le (p := Polynomial.C (2 : ZMod p)) (q := vP)
          have h4 := vP_natDegree_le
          have h5 : Ch.natDegree ≤ 4 * e := natDegree_homDeg_le e C
          simp only [Polynomial.natDegree_C] at h3
          omega
      have hN_deg : N.natDegree ≤ 5 * e + 6 := by
        dsimp only [N]
        have h1 := Polynomial.natDegree_mul_le (p := vP * Ch) (q := C)
        have h2 := Polynomial.natDegree_mul_le (p := vP) (q := Ch)
        have h3 := vP_natDegree_le
        have h4 : Ch.natDegree ≤ 4 * e := natDegree_homDeg_le e C
        omega
      have hF_deg : F.natDegree ≤ 30 * D + 45 := by
        refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
        · have h1 := Polynomial.natDegree_mul_le (p := hP) (q := M ^ 2)
          have h2 := Polynomial.natDegree_pow_le (p := M) (n := 2)
          rw [hP_natDegree] at h1
          omega
        · have h1 := Polynomial.natDegree_mul_le (p := Polynomial.C (((n : ZMod p) / 2) ^ 2)) (q := N ^ 2)
          have h2 := Polynomial.natDegree_pow_le (p := N) (n := 2)
          simp only [Polynomial.natDegree_C] at h1
          omega
      have hcard_le : Z.card ≤ F.natDegree :=
        Polynomial.card_le_degree_of_subset_roots fun z hz => hF_root z hz
      rw [hZcard] at hcard_le
      omega
  · -- Subcase 2: `2 * At - n * C ≠ 0`, degree `≤ 3 * D + 3`!
    have hroot : ∀ z ∈ Z, z ∈ (Polynomial.C 2 * At - Polynomial.C (n : ZMod p) * C).roots := by
      intro z hz
      rw [Finset.mem_image] at hz
      rcases hz with ⟨k, hk, rfl⟩
      rw [Polynomial.mem_roots hZero, Polynomial.IsRoot.def]
      exact hNegPoly k hk
    have hcard_le : Z.card ≤ (Polynomial.C 2 * At - Polynomial.C (n : ZMod p) * C).natDegree :=
      Polynomial.card_le_degree_of_subset_roots fun z hz => hroot z hz
    have hdeg_le : (Polynomial.C 2 * At - Polynomial.C (n : ZMod p) * C).natDegree ≤ 3 * D + 3 := by
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
      · have := Polynomial.natDegree_mul_le (p := Polynomial.C (2 : ZMod p)) (q := At)
        simp only [Polynomial.natDegree_C] at this; omega
      · have := Polynomial.natDegree_mul_le (p := Polynomial.C (n : ZMod p)) (q := C)
        simp only [Polynomial.natDegree_C] at this; omega
    rw [hZcard] at hcard_le
    omega

/-- **Unconditional Exact Rational-Function Degree Floor on `secp256k1`:**
Every rational function `P(X, Y) / Q(X, Y)` over `𝔽_p` computing exact `secp256k1` ECDLP on all
non-zero points of `⟨G⟩` satisfies `n ≤ 60 * max P.totalDegree Q.totalDegree + 91`. -/
theorem secp256k1_exact_rat_degree_ge (P Q : MvPolynomial (Fin 2) (ZMod p))
    (hPQ : ∀ k : ℕ, 1 ≤ k → k < n → RatMatchesAt P Q k) :
    n ≤ 60 * max P.totalDegree Q.totalDegree + 91 := by
  have hn_odd : n % 2 = 1 := by decide
  have hcard : (Finset.Icc 1 ((n - 1) / 2)).card = (n - 1) / 2 := by
    rw [Nat.card_Icc]; omega
  have h := secp256k1_rat_degree_of_goodSet P Q (Finset.Icc 1 ((n - 1) / 2)) (Finset.Subset.refl _)
    (fun k hk => by
      rw [Finset.mem_Icc] at hk
      exact ⟨hPQ k hk.1 (by omega), hPQ (n - k) (by omega) (by omega),
        hPQ (2 * k) (by omega) (by omega), (hPQ (n - 2 * k) (by omega) (by omega)).1⟩)
  rw [hcard] at h
  omega

/-- Concrete corollary: every rational function computing exact `secp256k1` ECDLP has
**`max P.totalDegree Q.totalDegree > 2 ^ 250`**. -/
theorem secp256k1_exact_rat_degree_gt_2pow250 (P Q : MvPolynomial (Fin 2) (ZMod p))
    (hPQ : ∀ k : ℕ, 1 ≤ k → k < n → RatMatchesAt P Q k) :
    2 ^ 250 < max P.totalDegree Q.totalDegree := by
  have h := secp256k1_exact_rat_degree_ge P Q hPQ
  have hbound : 60 * 2 ^ 250 + 91 < n := by decide
  omega

/-- **Partial Rational-Function Degree Floor (`≥ 9/10` of `secp256k1`):**
Even allowing `P / Q` to fail or divide by zero on up to `1/10` of non-zero points of `⟨G⟩`,
`max P.totalDegree Q.totalDegree > 2 ^ 247`. -/
theorem secp256k1_partial_rat_degree_ge (P Q : MvPolynomial (Fin 2) (ZMod p))
    (happrox : 10 * (open Classical in
      ((Finset.Icc 1 (n - 1)).filter fun k => ¬ RatMatchesAt P Q k).card) ≤ n - 1) :
    n ≤ 300 * max P.totalDegree Q.totalDegree + 460 := by
  classical
  have hn_odd : n % 2 = 1 := by decide
  let half := Finset.Icc 1 ((n - 1) / 2)
  let bad := (Finset.Icc 1 (n - 1)).filter fun k => ¬ RatMatchesAt P Q k
  have hbad_bound : 10 * bad.card ≤ n - 1 := by simpa only [bad] using happrox
  let bad1 := half.filter fun k => ¬ RatMatchesAt P Q k
  let bad2 := half.filter fun k => ¬ RatMatchesAt P Q (n - k)
  let bad3 := half.filter fun k => ¬ RatMatchesAt P Q (2 * k)
  let bad4 := half.filter fun k => ¬ RatMatchesAt P Q (n - 2 * k)
  let T := half \ (bad1 ∪ bad2 ∪ bad3 ∪ bad4)
  have hb1 : bad1.card ≤ bad.card := Finset.card_le_card (fun k hk => by
    simp only [bad1, bad, half, Finset.mem_filter, Finset.mem_Icc] at hk ⊢
    exact ⟨⟨hk.1.1, by omega⟩, hk.2⟩)
  have hb2 : bad2.card ≤ bad.card := by
    refine Finset.card_le_card_of_injOn (fun k => n - k) ?_ ?_
    · intro k hk
      simp only [bad2, bad, half, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      exact ⟨⟨by omega, by omega⟩, hk.2⟩
    · intro k₁ hk₁ k₂ hk₂ heq
      dsimp only at heq
      simp only [bad2, half, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hk₁ hk₂
      omega
  have hb3 : bad3.card ≤ bad.card := by
    refine Finset.card_le_card_of_injOn (fun k => 2 * k) ?_ ?_
    · intro k hk
      simp only [bad3, bad, half, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      exact ⟨⟨by omega, by omega⟩, hk.2⟩
    · intro k₁ _ k₂ _ heq; dsimp only at heq; omega
  have hb4 : bad4.card ≤ bad.card := by
    refine Finset.card_le_card_of_injOn (fun k => n - 2 * k) ?_ ?_
    · intro k hk
      simp only [bad4, bad, half, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      exact ⟨⟨by omega, by omega⟩, hk.2⟩
    · intro k₁ hk₁ k₂ hk₂ heq
      dsimp only at heq
      simp only [bad4, half, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hk₁ hk₂
      omega
  have hbad_union : (bad1 ∪ bad2 ∪ bad3 ∪ bad4).card ≤ 4 * bad.card := by
    calc (bad1 ∪ bad2 ∪ bad3 ∪ bad4).card
        ≤ (bad1 ∪ bad2 ∪ bad3).card + bad4.card := Finset.card_union_le _ _
      _ ≤ (bad1 ∪ bad2).card + bad3.card + bad4.card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ bad1.card + bad2.card + bad3.card + bad4.card :=
          Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
      _ ≤ 4 * bad.card := by omega
  have hhalf_card : half.card = (n - 1) / 2 := by simp only [half, Nat.card_Icc]; omega
  have hT_card : half.card - (bad1 ∪ bad2 ∪ bad3 ∪ bad4).card ≤ T.card :=
    Finset.le_card_sdiff _ _
  have hmatch : ∀ k ∈ T, RatMatchesAt P Q k ∧ RatMatchesAt P Q (n - k) ∧
      RatMatchesAt P Q (2 * k) ∧ MvPolynomial.eval ![ptX (n - 2 * k), ptY (n - 2 * k)] Q ≠ 0 := by
    intro k hk
    simp only [T, bad1, bad2, bad3, bad4, Finset.mem_sdiff, Finset.mem_union,
      Finset.mem_filter] at hk
    rcases hk with ⟨hk_half, hnot⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_contra h; exact hnot (Or.inl (Or.inl (Or.inl ⟨hk_half, h⟩)))
    · by_contra h; exact hnot (Or.inl (Or.inl (Or.inr ⟨hk_half, h⟩)))
    · by_contra h; exact hnot (Or.inl (Or.inr ⟨hk_half, h⟩))
    · have h4 : RatMatchesAt P Q (n - 2 * k) := by
        by_contra h; exact hnot (Or.inr ⟨hk_half, h⟩)
      exact h4.1
  have hdeg := secp256k1_rat_degree_of_goodSet P Q T Finset.sdiff_subset hmatch
  omega

theorem secp256k1_partial_rat_degree_gt_2pow247 (P Q : MvPolynomial (Fin 2) (ZMod p))
    (happrox : 10 * (open Classical in
      ((Finset.Icc 1 (n - 1)).filter fun k => ¬ RatMatchesAt P Q k).card) ≤ n - 1) :
    2 ^ 247 < max P.totalDegree Q.totalDegree := by
  have h := secp256k1_partial_rat_degree_ge P Q happrox
  have hbound : 300 * 2 ^ 247 + 460 < n := by decide
  omega

/-! ## 3. Arithmetic Circuits WITH Field Division (`/`) Gates over `𝔽_p` -/

/-- A fan-in-2 arithmetic circuit over `𝔽_p` equipped with **full field division (`/`) gates** in
addition to `+`, `-`, `*`, and field constants. -/
inductive RatArithCircuit : Type where
  | const (c : ZMod p) : RatArithCircuit
  | varX : RatArithCircuit
  | varY : RatArithCircuit
  | add (l r : RatArithCircuit) : RatArithCircuit
  | sub (l r : RatArithCircuit) : RatArithCircuit
  | mul (l r : RatArithCircuit) : RatArithCircuit
  | div (l r : RatArithCircuit) : RatArithCircuit

/-- Algebraic depth of a `RatArithCircuit`. -/
def RatArithCircuit.depth : RatArithCircuit → ℕ
  | .const _ => 0
  | .varX => 0
  | .varY => 0
  | .add l r => max l.depth r.depth + 1
  | .sub l r => max l.depth r.depth + 1
  | .mul l r => max l.depth r.depth + 1
  | .div l r => max l.depth r.depth + 1

/-- Exact semantics of a `RatArithCircuit` returning `none` if any division gate encounters `0`. -/
def RatArithCircuit.evalOpt (x y : ZMod p) : RatArithCircuit → Option (ZMod p)
  | .const c => some c
  | .varX => some x
  | .varY => some y
  | .add l r =>
      match l.evalOpt x y, r.evalOpt x y with
      | some a, some b => some (a + b)
      | _, _ => none
  | .sub l r =>
      match l.evalOpt x y, r.evalOpt x y with
      | some a, some b => some (a - b)
      | _, _ => none
  | .mul l r =>
      match l.evalOpt x y, r.evalOpt x y with
      | some a, some b => some (a * b)
      | _, _ => none
  | .div l r =>
      match l.evalOpt x y, r.evalOpt x y with
      | some a, some b => if b = 0 then none else some (a / b)
      | _, _ => none

/-- Strassen division-elimination translation: compiles any `RatArithCircuit` into a formal pair
`(num, den)` of bivariate polynomials over `𝔽_p`. -/
noncomputable def RatArithCircuit.toRat :
    RatArithCircuit → MvPolynomial (Fin 2) (ZMod p) × MvPolynomial (Fin 2) (ZMod p)
  | .const c => (MvPolynomial.C c, 1)
  | .varX => (MvPolynomial.X 0, 1)
  | .varY => (MvPolynomial.X 1, 1)
  | .add l r =>
      let (p₁, q₁) := l.toRat
      let (p₂, q₂) := r.toRat
      (p₁ * q₂ + p₂ * q₁, q₁ * q₂)
  | .sub l r =>
      let (p₁, q₁) := l.toRat
      let (p₂, q₂) := r.toRat
      (p₁ * q₂ - p₂ * q₁, q₁ * q₂)
  | .mul l r =>
      let (p₁, q₁) := l.toRat
      let (p₂, q₂) := r.toRat
      (p₁ * p₂, q₁ * q₂)
  | .div l r =>
      let (p₁, q₁) := l.toRat
      let (p₂, q₂) := r.toRat
      (p₁ * q₂, q₁ * p₂)

/-- Every depth-`d` `RatArithCircuit` compiles to a rational function `P / Q` with
`max P.totalDegree Q.totalDegree ≤ 2 ^ d`. -/
theorem RatArithCircuit.maxDegree_le_two_pow_depth (C : RatArithCircuit) :
    max C.toRat.1.totalDegree C.toRat.2.totalDegree ≤ 2 ^ C.depth := by
  induction C with
  | const c => simp [toRat, depth]
  | varX => simp [toRat, depth]
  | varY => simp [toRat, depth]
  | add l r ihl ihr =>
    dsimp only [toRat, depth]
    have hl1 : l.toRat.1.totalDegree ≤ 2 ^ max l.depth r.depth :=
      le_trans (le_trans (le_max_left _ _) ihl) (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
    have hl2 : l.toRat.2.totalDegree ≤ 2 ^ max l.depth r.depth :=
      le_trans (le_trans (le_max_right _ _) ihl) (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
    have hr1 : r.toRat.1.totalDegree ≤ 2 ^ max l.depth r.depth :=
      le_trans (le_trans (le_max_left _ _) ihr) (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
    have hr2 : r.toRat.2.totalDegree ≤ 2 ^ max l.depth r.depth :=
      le_trans (le_trans (le_max_right _ _) ihr) (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
    have h2pow : 2 ^ max l.depth r.depth + 2 ^ max l.depth r.depth = 2 ^ (max l.depth r.depth + 1) := by
      rw [pow_succ']; ring
    refine max_le ?_ ?_
    · refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
      · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by omega)
      · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by omega)
    · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by omega)
  | sub l r ihl ihr =>
    dsimp only [toRat, depth]
    have hl1 : l.toRat.1.totalDegree ≤ 2 ^ max l.depth r.depth :=
      le_trans (le_trans (le_max_left _ _) ihl) (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
    have hl2 : l.toRat.2.totalDegree ≤ 2 ^ max l.depth r.depth :=
      le_trans (le_trans (le_max_right _ _) ihl) (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
    have hr1 : r.toRat.1.totalDegree ≤ 2 ^ max l.depth r.depth :=
      le_trans (le_trans (le_max_left _ _) ihr) (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
    have hr2 : r.toRat.2.totalDegree ≤ 2 ^ max l.depth r.depth :=
      le_trans (le_trans (le_max_right _ _) ihr) (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
    have h2pow : 2 ^ max l.depth r.depth + 2 ^ max l.depth r.depth = 2 ^ (max l.depth r.depth + 1) := by
      rw [pow_succ']; ring
    refine max_le ?_ ?_
    · refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le ?_ ?_)
      · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by omega)
      · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by omega)
    · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by omega)
  | mul l r ihl ihr =>
    dsimp only [toRat, depth]
    have hl1 : l.toRat.1.totalDegree ≤ 2 ^ max l.depth r.depth :=
      le_trans (le_trans (le_max_left _ _) ihl) (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
    have hl2 : l.toRat.2.totalDegree ≤ 2 ^ max l.depth r.depth :=
      le_trans (le_trans (le_max_right _ _) ihl) (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
    have hr1 : r.toRat.1.totalDegree ≤ 2 ^ max l.depth r.depth :=
      le_trans (le_trans (le_max_left _ _) ihr) (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
    have hr2 : r.toRat.2.totalDegree ≤ 2 ^ max l.depth r.depth :=
      le_trans (le_trans (le_max_right _ _) ihr) (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
    have h2pow : 2 ^ max l.depth r.depth + 2 ^ max l.depth r.depth = 2 ^ (max l.depth r.depth + 1) := by
      rw [pow_succ']; ring
    refine max_le ?_ ?_
    · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by omega)
    · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by omega)
  | div l r ihl ihr =>
    dsimp only [toRat, depth]
    have hl1 : l.toRat.1.totalDegree ≤ 2 ^ max l.depth r.depth :=
      le_trans (le_trans (le_max_left _ _) ihl) (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
    have hl2 : l.toRat.2.totalDegree ≤ 2 ^ max l.depth r.depth :=
      le_trans (le_trans (le_max_right _ _) ihl) (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
    have hr1 : r.toRat.1.totalDegree ≤ 2 ^ max l.depth r.depth :=
      le_trans (le_trans (le_max_left _ _) ihr) (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
    have hr2 : r.toRat.2.totalDegree ≤ 2 ^ max l.depth r.depth :=
      le_trans (le_trans (le_max_right _ _) ihr) (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
    have h2pow : 2 ^ max l.depth r.depth + 2 ^ max l.depth r.depth = 2 ^ (max l.depth r.depth + 1) := by
      rw [pow_succ']; ring
    refine max_le ?_ ?_
    · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by omega)
    · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by omega)

/-- Correctness of Strassen division elimination: whenever `C.evalOpt x y = some val`, the
denominator `C.toRat.2` is non-zero at `(x, y)` and `val = num / den`. -/
theorem RatArithCircuit.evalOpt_eq_div (C : RatArithCircuit) (x y val : ZMod p)
    (h : C.evalOpt x y = some val) :
    MvPolynomial.eval ![x, y] C.toRat.2 ≠ 0 ∧
    MvPolynomial.eval ![x, y] C.toRat.1 / MvPolynomial.eval ![x, y] C.toRat.2 = val := by
  induction C generalizing val with
  | const c =>
    simp only [evalOpt, Option.some.injEq] at h
    subst h; simp [toRat]
  | varX =>
    simp only [evalOpt, Option.some.injEq] at h
    subst h; simp [toRat]
  | varY =>
    simp only [evalOpt, Option.some.injEq] at h
    subst h; simp [toRat]
  | add l r ihl ihr =>
    dsimp only [evalOpt] at h
    cases hl : l.evalOpt x y <;> cases hr : r.evalOpt x y <;> simp [hl, hr] at h
    rename_i a b
    obtain ⟨hq1, hdiv1⟩ := ihl a hl
    obtain ⟨hq2, hdiv2⟩ := ihr b hr
    subst h
    simp only [toRat, map_add, map_mul]
    refine ⟨mul_ne_zero hq1 hq2, ?_⟩
    rw [← hdiv1, ← hdiv2]; field_simp [hq1, hq2]
  | sub l r ihl ihr =>
    dsimp only [evalOpt] at h
    cases hl : l.evalOpt x y <;> cases hr : r.evalOpt x y <;> simp [hl, hr] at h
    rename_i a b
    obtain ⟨hq1, hdiv1⟩ := ihl a hl
    obtain ⟨hq2, hdiv2⟩ := ihr b hr
    subst h
    simp only [toRat, map_sub, map_mul]
    refine ⟨mul_ne_zero hq1 hq2, ?_⟩
    rw [← hdiv1, ← hdiv2]; field_simp [hq1, hq2]
  | mul l r ihl ihr =>
    dsimp only [evalOpt] at h
    cases hl : l.evalOpt x y <;> cases hr : r.evalOpt x y <;> simp [hl, hr] at h
    rename_i a b
    obtain ⟨hq1, hdiv1⟩ := ihl a hl
    obtain ⟨hq2, hdiv2⟩ := ihr b hr
    subst h
    simp only [toRat, map_mul]
    refine ⟨mul_ne_zero hq1 hq2, ?_⟩
    rw [← hdiv1, ← hdiv2]; field_simp [hq1, hq2]
  | div l r ihl ihr =>
    dsimp only [evalOpt] at h
    cases hl : l.evalOpt x y <;> cases hr : r.evalOpt x y <;> simp [hl, hr] at h
    rename_i a b
    rcases h with ⟨hb0, rfl⟩
    obtain ⟨hq1, hdiv1⟩ := ihl a hl
    obtain ⟨hq2, hdiv2⟩ := ihr b hr
    have hp2_ne : MvPolynomial.eval ![x, y] r.toRat.1 ≠ 0 := by
      intro hp0
      rw [hp0, zero_div] at hdiv2
      exact hb0 hdiv2.symm
    simp only [toRat, map_mul]
    refine ⟨mul_ne_zero hq1 hp2_ne, ?_⟩
    rw [← hdiv1, ← hdiv2]; field_simp [hq1, hq2, hp2_ne]

/-- **Unconditional Arithmetic-With-Division Depth Floor on Bitcoin's `secp256k1` (Exact):**
Every fan-in-2 arithmetic circuit over `𝔽_p` — **even allowing arbitrary field-division `/`
gates** — computing exact `secp256k1` ECDLP must have **`depth ≥ 251`**. -/
theorem secp256k1_exact_rat_arith_depth_ge_251 (C : RatArithCircuit)
    (hC : ∀ k : ℕ, 1 ≤ k → k < n → C.evalOpt (ptX k) (ptY k) = some (k : ZMod p)) :
    251 ≤ C.depth := by
  have hPQ : ∀ k : ℕ, 1 ≤ k → k < n → RatMatchesAt C.toRat.1 C.toRat.2 k := fun k hk1 hkn =>
    C.evalOpt_eq_div (ptX k) (ptY k) (k : ZMod p) (hC k hk1 hkn)
  have hgt := secp256k1_exact_rat_degree_gt_2pow250 C.toRat.1 C.toRat.2 hPQ
  have hle := C.maxDegree_le_two_pow_depth
  by_contra hlt
  push Not at hlt
  have hpow : 2 ^ C.depth ≤ 2 ^ 250 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- **Unconditional Arithmetic-With-Division Depth Floor (`9/10`-Approximate):**
Even allowing errors or division-by-zero on up to `1/10` of non-zero points of `secp256k1`,
any `RatArithCircuit` requires **`depth ≥ 248`**. -/
theorem secp256k1_partial_rat_arith_depth_ge_248 (C : RatArithCircuit)
    (happrox : 10 * (open Classical in
      ((Finset.Icc 1 (n - 1)).filter fun k =>
        C.evalOpt (ptX k) (ptY k) ≠ some (k : ZMod p)).card) ≤ n - 1) :
    248 ≤ C.depth := by
  have hsub : (open Classical in
      ((Finset.Icc 1 (n - 1)).filter fun k => ¬ RatMatchesAt C.toRat.1 C.toRat.2 k).card) ≤
      (open Classical in
      ((Finset.Icc 1 (n - 1)).filter fun k =>
        C.evalOpt (ptX k) (ptY k) ≠ some (k : ZMod p)).card) := by
    classical
    apply Finset.card_le_card
    intro k hk
    rw [Finset.mem_filter] at hk ⊢
    refine ⟨hk.1, fun heq => hk.2 (C.evalOpt_eq_div _ _ _ heq)⟩
  have hgt := secp256k1_partial_rat_degree_gt_2pow247 C.toRat.1 C.toRat.2
    (le_trans (Nat.mul_le_mul_left 10 hsub) happrox)
  have hle := C.maxDegree_le_two_pow_depth
  by_contra hlt
  push Not at hlt
  have hpow : 2 ^ C.depth ≤ 2 ^ 247 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-! ## 4. Full Lange–Winterhof Arbitrary-Subset Polynomial Floor (`Ω(M² / n)` — `50%` & Below!) -/

/-- Exact chord addition formula on `y² = x³ + 7` for `k • G + r • G = (k + r) • G` whenever
`ptX k ≠ ptX r`. -/
private theorem pt_add_coords {k r : ℕ} (hk1 : 1 ≤ k) (hr1 : 1 ≤ r) (hkr : k + r < n)
    (hxne : ptX k ≠ ptX r) :
    let x := ptX k
    let y := ptY k
    let xR := ptX r
    let yR := ptY r
    ptX (k + r) = (xR * x ^ 2 + xR ^ 2 * x + 14 - 2 * yR * y) / (x - xR) ^ 2 ∧
    ptY (k + r) =
      ((y - yR) * (x * (x - xR) ^ 2 - (xR * x ^ 2 + xR ^ 2 * x + 14 - 2 * yR * y)) -
        y * (x - xR) ^ 3) / (x - xR) ^ 3 := by
  intro x y xR yR
  obtain ⟨hns_k, hPk, _, hck⟩ := pt_spec hk1 (by omega)
  obtain ⟨hns_r, hPr, _, hcr⟩ := pt_spec hr1 (by omega)
  obtain ⟨hns_kr, hPkr, _, _⟩ := pt_spec (k := k + r) (by omega) hkr
  have hadd : (k + r) • G = k • G + r • G := add_nsmul G k r
  rw [hPkr, hPk, hPr, WeierstrassCurve.Affine.Point.add_of_X_ne hxne] at hadd
  have hinj := (WeierstrassCurve.Affine.Point.some.injEq _ _ _ _ _ _).mp hadd
  have hdx : x - xR ≠ 0 := sub_ne_zero.mpr hxne
  have hsl : affCurve.slope x xR y yR = (y - yR) / (x - xR) :=
    WeierstrassCurve.Affine.slope_of_X_ne hxne
  have hx' : ptX (k + r) = (xR * x ^ 2 + xR ^ 2 * x + 14 - 2 * yR * y) / (x - xR) ^ 2 := by
    rw [hinj.1, WeierstrassCurve.Affine.addX, hsl]
    change ((y - yR) / (x - xR)) ^ 2 + 0 * ((y - yR) / (x - xR)) - 0 - x - xR = _
    apply mul_right_cancel₀ (pow_ne_zero 2 hdx)
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hdx)]
    have hsq : ((y - yR) / (x - xR)) ^ 2 * (x - xR) ^ 2 = (y - yR) ^ 2 := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hdx)]
    linear_combination hsq + hck + hcr
  have hy' : ptY (k + r) =
      ((y - yR) * (x * (x - xR) ^ 2 - (xR * x ^ 2 + xR ^ 2 * x + 14 - 2 * yR * y)) -
        y * (x - xR) ^ 3) / (x - xR) ^ 3 := by
    rw [hinj.2, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
      WeierstrassCurve.Affine.negAddY, hsl]
    change -((y - yR) / (x - xR) * (affCurve.addX x xR ((y - yR) / (x - xR)) - x) + y) -
      0 * affCurve.addX x xR ((y - yR) / (x - xR)) - 0 = _
    have haddX_eq : affCurve.addX x xR ((y - yR) / (x - xR)) =
        (xR * x ^ 2 + xR ^ 2 * x + 14 - 2 * yR * y) / (x - xR) ^ 2 := by
      rw [← hsl, ← hinj.1]; exact hx'
    rw [haddX_eq]
    apply mul_right_cancel₀ (pow_ne_zero 3 hdx)
    rw [div_mul_cancel₀ _ (pow_ne_zero 3 hdx)]
    have h1 : (y - yR) / (x - xR) * (x - xR) = y - yR := div_mul_cancel₀ _ hdx
    have h2 : (xR * x ^ 2 + xR ^ 2 * x + 14 - 2 * yR * y) / (x - xR) ^ 2 * (x - xR) ^ 2 =
        xR * x ^ 2 + xR ^ 2 * x + 14 - 2 * yR * y := div_mul_cancel₀ _ (pow_ne_zero 2 hdx)
    have hprod : (y - yR) / (x - xR) *
        ((xR * x ^ 2 + xR ^ 2 * x + 14 - 2 * yR * y) / (x - xR) ^ 2 - x) * (x - xR) ^ 3 =
        (y - yR) * ((xR * x ^ 2 + xR ^ 2 * x + 14 - 2 * yR * y) - x * (x - xR) ^ 2) := by
      calc (y - yR) / (x - xR) *
            ((xR * x ^ 2 + xR ^ 2 * x + 14 - 2 * yR * y) / (x - xR) ^ 2 - x) * (x - xR) ^ 3
          = ((y - yR) / (x - xR) * (x - xR)) *
              (((xR * x ^ 2 + xR ^ 2 * x + 14 - 2 * yR * y) / (x - xR) ^ 2 * (x - xR) ^ 2) -
                x * (x - xR) ^ 2) := by ring
        _ = (y - yR) * ((xR * x ^ 2 + xR ^ 2 * x + 14 - 2 * yR * y) - x * (x - xR) ^ 2) := by
            rw [h1, h2]
    linear_combination -hprod
  exact ⟨hx', hy'⟩

/-- Curve-ring pair `(a, b)` representing `a(X) + Y * b(X)` modulo `Y² = X³ + 7`. -/
private abbrev CurveElem : Type := (ZMod p)[X] × (ZMod p)[X]

private noncomputable def ceAdd (u v : CurveElem) : CurveElem := (u.1 + v.1, u.2 + v.2)
private noncomputable def ceSub (u v : CurveElem) : CurveElem := (u.1 - v.1, u.2 - v.2)
private noncomputable def ceMul (u v : CurveElem) : CurveElem :=
  (u.1 * v.1 + hP * u.2 * v.2, u.1 * v.2 + u.2 * v.1)
private noncomputable def ceScale (s : (ZMod p)[X]) (u : CurveElem) : CurveElem := (s * u.1, s * u.2)
private noncomputable def cePow (u : CurveElem) : ℕ → CurveElem
  | 0 => (1, 0)
  | i + 1 => ceMul (cePow u i) u

private noncomputable def ceEval (u : CurveElem) (x y : ZMod p) : ZMod p :=
  u.1.eval x + y * u.2.eval x

private theorem ceEval_add (u v : CurveElem) (x y : ZMod p) :
    ceEval (ceAdd u v) x y = ceEval u x y + ceEval v x y := by
  simp only [ceEval, ceAdd, Polynomial.eval_add]; ring

private theorem ceEval_sub (u v : CurveElem) (x y : ZMod p) :
    ceEval (ceSub u v) x y = ceEval u x y - ceEval v x y := by
  simp only [ceEval, ceSub, Polynomial.eval_sub]; ring

private theorem ceEval_scale (s : (ZMod p)[X]) (u : CurveElem) (x y : ZMod p) :
    ceEval (ceScale s u) x y = s.eval x * ceEval u x y := by
  simp only [ceEval, ceScale, Polynomial.eval_mul]; ring

private theorem ceEval_mul (u v : CurveElem) {x y : ZMod p} (hcurve : y ^ 2 = x ^ 3 + 7) :
    ceEval (ceMul u v) x y = ceEval u x y * ceEval v x y := by
  simp only [ceEval, ceMul, hP, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C]
  linear_combination -(u.2.eval x * v.2.eval x) * hcurve

private theorem ceEval_pow (u : CurveElem) {x y : ZMod p} (hcurve : y ^ 2 = x ^ 3 + 7) :
    ∀ i : ℕ, ceEval (cePow u i) x y = (ceEval u x y) ^ i
  | 0 => by simp [cePow, ceEval]
  | i + 1 => by
      rw [cePow, ceEval_mul _ _ hcurve, ceEval_pow u hcurve i, pow_succ]

/-- Exact degree invariant for `cePow (px, qx)` (`px.natDegree ≤ 2`, `qx.natDegree = 0`):
`u.1.natDegree ≤ 2 * i` and `(u.2 = 0 ∨ u.2.natDegree + 1 ≤ 2 * i)`. -/
private theorem cePow_deg_exact {px qx : (ZMod p)[X]} (hpx : px.natDegree ≤ 2) (hqx : qx.natDegree = 0) :
    ∀ i : ℕ,
      (cePow (px, qx) i).1.natDegree ≤ 2 * i ∧
      ((cePow (px, qx) i).2 = 0 ∨ (cePow (px, qx) i).2.natDegree + 1 ≤ 2 * i)
  | 0 => by simp [cePow]
  | i + 1 => by
      rcases cePow_deg_exact hpx hqx i with ⟨h1, h2⟩
      dsimp only [cePow, ceMul]
      constructor
      · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
        · have := Polynomial.natDegree_mul_le (p := (cePow (px, qx) i).1) (q := px); omega
        · rcases h2 with h20 | h2d
          · simp [h20]
          · have hm1 := Polynomial.natDegree_mul_le (p := hP * (cePow (px, qx) i).2) (q := qx)
            have hm2 := Polynomial.natDegree_mul_le (p := hP) (q := (cePow (px, qx) i).2)
            rw [hP_natDegree] at hm2; omega
      · right
        refine Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ?_ ?_))
        · have := Polynomial.natDegree_mul_le (p := (cePow (px, qx) i).1) (q := qx); omega
        · rcases h2 with h20 | h2d
          · simp [h20]
          · have := Polynomial.natDegree_mul_le (p := (cePow (px, qx) i).2) (q := px); omega

/-- **Lange–Winterhof Arbitrary-Subset Polynomial Bound on `secp256k1` (`Ω(M² / n)`):**
For *any* bivariate polynomial `P ∈ 𝔽_p[X, Y]` matching `secp256k1` ECDLP on a subset
`S ⊆ {1, ..., n - 1}` of size `M = S.card ≥ 2`:
`M * (M - 1) ≤ 2 * (n - 1) * (24 * P.totalDegree + 38)`. -/
theorem secp256k1_lange_winterhof_poly_bound (P : MvPolynomial (Fin 2) (ZMod p))
    (S : Finset ℕ) (hS_sub : S ⊆ Finset.Icc 1 (n - 1))
    (hS_match : ∀ k ∈ S, PolyMatchesAt P k)
    (hM : 2 ≤ S.card) :
    S.card * (S.card - 1) ≤ 2 * (n - 1) * (24 * P.totalDegree + 38) := by
  classical
  -- Step 1: Pigeonhole over strictly ordered pairs `(k₁, k₂) ∈ S × S` with `k₁ < k₂`
  -- to find a shift `r ∈ Icc 1 (n - 1)` maximizing `T_r = {k ∈ S | k + r ∈ S}`.
  let pairs := (S ×ˢ S).filter fun q => q.1 < q.2
  have hpairs_card : 2 * pairs.card = S.card * (S.card - 1) := by
    let sw := (S ×ˢ S).filter fun q => q.2 < q.1
    let diag := (S ×ˢ S).filter fun q => q.1 = q.2
    have hsw : sw.card = pairs.card := by
      refine Finset.card_bij (fun q _ => (q.2, q.1)) ?_ ?_ ?_
      · intro ⟨a, b⟩ h
        simp only [sw, pairs, Finset.mem_filter, Finset.mem_product] at h ⊢
        exact ⟨⟨h.1.2, h.1.1⟩, h.2⟩
      · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
        cases h; rfl
      · intro ⟨a, b⟩ h
        simp only [sw, pairs, Finset.mem_filter, Finset.mem_product] at h ⊢
        exact ⟨(b, a), ⟨⟨h.1.2, h.1.1⟩, h.2⟩, rfl⟩
    have hdiag : diag.card = S.card := by
      refine Finset.card_bij (fun q _ => q.1) ?_ ?_ ?_
      · intro ⟨a, b⟩ h; simp only [diag, Finset.mem_filter, Finset.mem_product] at h; exact h.1.1
      · intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ h
        simp only [diag, Finset.mem_filter] at h₁ h₂
        dsimp only at h
        exact Prod.ext h (h₁.2.symm.trans (h.trans h₂.2))
      · intro a ha
        exact ⟨(a, a), by simp [diag, ha], rfl⟩
    have hunion : pairs ∪ sw ∪ diag = S ×ˢ S := by
      ext ⟨a, b⟩
      simp only [pairs, sw, diag, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro h
        rcases lt_trichotomy a b with h1 | h2 | h3
        · exact Or.inl (Or.inl ⟨h, h1⟩)
        · exact Or.inr ⟨h, h2⟩
        · exact Or.inl (Or.inr ⟨h, h3⟩)
    have hdisj1 : Disjoint pairs sw := by
      rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2
      simp only [pairs, sw, Finset.mem_filter] at h1 h2; omega
    have hdisj2 : Disjoint (pairs ∪ sw) diag := by
      rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2
      simp only [pairs, sw, diag, Finset.mem_union, Finset.mem_filter] at h1 h2
      rcases h1 with h1 | h1 <;> omega
    have htot := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
      hsw, hdiag, Finset.card_product] at htot
    have : S.card * S.card = S.card * (S.card - 1) + S.card := by
      cases hc : S.card with
      | zero => simp
      | succ m => simp only [Nat.add_sub_cancel]; ring
    omega
  let Tr : ℕ → Finset ℕ := fun r => S.filter fun k => k + r ∈ S
  have hpart : pairs.card = ∑ r ∈ Finset.Icc 1 (n - 1), (Tr r).card := by
    have hbij : pairs = (Finset.Icc 1 (n - 1)).biUnion fun r =>
        (Tr r).image fun k => (k, k + r) := by
      ext ⟨a, b⟩
      simp only [pairs, Tr, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
        Finset.mem_Icc, Finset.mem_image]
      constructor
      · rintro ⟨⟨ha, hb⟩, hab⟩
        have ha_i := Finset.mem_Icc.mp (hS_sub ha)
        have hb_i := Finset.mem_Icc.mp (hS_sub hb)
        refine ⟨b - a, ⟨by omega, by omega⟩, a, ⟨ha, by rwa [Nat.add_sub_of_le (le_of_lt hab)]⟩, ?_⟩
        exact Prod.ext rfl (Nat.add_sub_of_le (le_of_lt hab))
      · rintro ⟨r, ⟨hr1, _⟩, k, ⟨hk, hkr⟩, hEq⟩
        rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        exact ⟨⟨hk, hkr⟩, by omega⟩
    rw [hbij, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.card_image_of_injective]
      intro k₁ k₂ h; exact (Prod.mk.inj h).1
    · intro r₁ _ r₂ _ hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro ⟨a, b⟩ h1 h2
      simp only [Finset.mem_image] at h1 h2
      rcases h1 with ⟨k₁, _, h1⟩
      rcases h2 with ⟨k₂, _, h2⟩
      have ha : k₁ = k₂ := (Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm
      have hb : k₁ + r₁ = k₂ + r₂ := (Prod.mk.inj h1).2.trans (Prod.mk.inj h2).2.symm
      omega
  have hIcc_ne : (Finset.Icc 1 (n - 1)).Nonempty := by
    refine ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, ?_⟩⟩
    have : 2 < n := by decide
    omega
  obtain ⟨r, hr_mem, hr_max⟩ := Finset.exists_max_image (Finset.Icc 1 (n - 1))
    (fun r => (Tr r).card) hIcc_ne
  have hr_card_bound : pairs.card ≤ (n - 1) * (Tr r).card := by
    rw [hpart]
    calc ∑ r' ∈ Finset.Icc 1 (n - 1), (Tr r').card
        ≤ ∑ _r' ∈ Finset.Icc 1 (n - 1), (Tr r).card := Finset.sum_le_sum hr_max
      _ = (Finset.Icc 1 (n - 1)).card * (Tr r).card := by
          rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
      _ = (n - 1) * (Tr r).card := by rw [Nat.card_Icc]; simp
  -- Enough to prove `(Tr r).card ≤ 24 * P.totalDegree + 38`!
  suffices hTr_bound : (Tr r).card ≤ 24 * P.totalDegree + 38 by
    calc S.card * (S.card - 1)
        = 2 * pairs.card := hpairs_card.symm
      _ ≤ 2 * ((n - 1) * (Tr r).card) := Nat.mul_le_mul_left 2 hr_card_bound
      _ ≤ 2 * ((n - 1) * (24 * P.totalDegree + 38)) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (n - 1) hTr_bound)
      _ = 2 * (n - 1) * (24 * P.totalDegree + 38) := by ring
  -- Step 2: Reduce `P(X, Y) = A(X) + Y * B(X)` and rule out constant `P`.
  set A := reduceA P
  set B := reduceB P
  have hA_deg : 2 * A.natDegree ≤ 3 * P.totalDegree := two_mul_natDegree_reduceA_le P
  have hB_deg : 2 * B.natDegree ≤ 3 * P.totalDegree := two_mul_natDegree_reduceB_le P
  by_cases hconst : A.natDegree = 0 ∧ B = 0
  · -- A constant polynomial can match at most 1 scalar in `Icc 1 (n - 1)` (since `n < p`), contradicting `2 ≤ S.card`!
    exfalso
    obtain ⟨k₁, hk₁, k₂, hk₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    have h1i := Finset.mem_Icc.mp (hS_sub hk₁)
    have h2i := Finset.mem_Icc.mp (hS_sub hk₂)
    obtain ⟨_, _, _, hc1⟩ := pt_spec h1i.1 (by omega)
    obtain ⟨_, _, _, hc2⟩ := pt_spec h2i.1 (by omega)
    have hm1 : A.eval (ptX k₁) = (k₁ : ZMod p) := by
      have h := hS_match k₁ hk₁
      unfold PolyMatchesAt at h
      rw [eval_reduce_eq P hc1] at h
      simpa [A, B, hconst.2] using h
    have hm2 : A.eval (ptX k₂) = (k₂ : ZMod p) := by
      have h := hS_match k₂ hk₂
      unfold PolyMatchesAt at h
      rw [eval_reduce_eq P hc2] at h
      simpa [A, B, hconst.2] using h
    have hAeq : A = Polynomial.C (A.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hconst.1
    have hkeq : (k₁ : ZMod p) = (k₂ : ZMod p) := by
      rw [← hm1, ← hm2, hAeq]; simp
    have hlt1 : k₁ < p := lt_trans (by omega : k₁ < n) (by decide : n < p)
    have hlt2 : k₂ < p := lt_trans (by omega : k₂ < n) (by decide : n < p)
    have hval := congrArg ZMod.val hkeq
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hval
    exact hne hval
  · -- Step 3: Non-constant `P`: construct shift-obstruction `L₀ + Y L₁` at `R = r • G`.
    have hr_icc := Finset.mem_Icc.mp hr_mem
    obtain ⟨_, _, hyR, hcR⟩ := pt_spec hr_icc.1 (by omega)
    set xR := ptX r
    set yR := ptY r
    set linR : (ZMod p)[X] := Polynomial.X - Polynomial.C xR
    set px : (ZMod p)[X] :=
      Polynomial.C xR * Polynomial.X ^ 2 + Polynomial.C (xR ^ 2) * Polynomial.X + Polynomial.C 14
    set qx : (ZMod p)[X] := Polynomial.C (-2 * yR)
    set xNum : CurveElem := (px, qx)
    -- `yNum = (Y - yR) * (X * (X - xR)² - xNum) - Y * (X - xR)³` in `CurveElem`!
    set yNum : CurveElem :=
      ceSub
        (ceMul (-Polynomial.C yR, 1) (ceSub (Polynomial.X * linR ^ 2, 0) xNum))
        (0, linR ^ 3)
    set E : ℕ := if B = 0 then 2 * A.natDegree else max (2 * A.natDegree) (2 * B.natDegree + 3)
    have hE_ge2 : 2 ≤ E := by
      dsimp only [E]
      split_ifs with hB0
      · have : A.natDegree ≠ 0 := fun h0 => hconst ⟨h0, hB0⟩
        omega
      · omega
    have hE_geA : 2 * A.natDegree ≤ E := by dsimp only [E]; split_ifs <;> omega
    have hE_geB : B ≠ 0 → 2 * B.natDegree + 3 ≤ E := fun hB => by
      dsimp only [E]; simp only [hB, ↓reduceIte]; exact le_max_right _ _
    -- Build `Lc = (X - xR)^E * (A(x') + y' B(x') - A(X) - Y B(X) - r)` in `CurveElem` via explicit
    -- `Finset.sum`s so `Polynomial.eval_finsetSum` and `natDegree_sum_le` apply directly.
    let termBase : CurveElem :=
      ceScale (linR ^ E) (A + Polynomial.C (r : ZMod p), B)
    let sumCE : ∀ (m : ℕ), (ℕ → CurveElem) → CurveElem := fun m g =>
      (∑ i ∈ Finset.range m, (g i).1, ∑ i ∈ Finset.range m, (g i).2)
    have hsumCE_eval : ∀ (m : ℕ) (g : ℕ → CurveElem) (x y : ZMod p),
        ceEval (sumCE m g) x y = ∑ i ∈ Finset.range m, ceEval (g i) x y := by
      intro m g x y
      simp only [sumCE, ceEval, Polynomial.eval_finsetSum, Finset.mul_sum, ← Finset.sum_add_distrib]
    let tA : CurveElem := sumCE (A.natDegree + 1) fun i =>
      ceScale (Polynomial.C (A.coeff i) * linR ^ (E - 2 * i)) (cePow xNum i)
    let tB : CurveElem :=
      if B = 0 then (0, 0)
      else sumCE (B.natDegree + 1) fun i =>
        ceScale (Polynomial.C (B.coeff i) * linR ^ (E - (2 * i + 3)))
          (ceMul yNum (cePow xNum i))
    let Lc : CurveElem := ceSub (ceAdd tA tB) termBase
    -- Verify `ceEval xNum xR (-yR) = 4 * yR^2` and `ceEval yNum xR (-yR) = 8 * yR^3`!
    have hcR_neg : (-yR) ^ 2 = xR ^ 3 + 7 := by rw [neg_sq]; exact hcR
    have hxNum_pole : ceEval xNum xR (-yR) = 4 * yR ^ 2 := by
      simp only [xNum, px, qx, ceEval, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      linear_combination -2 * hcR
    have hyNum_pole : ceEval yNum xR (-yR) = 8 * yR ^ 3 := by
      rw [ceEval_sub, ceEval_mul _ _ hcR_neg, ceEval_sub, hxNum_pole]
      simp only [ceEval, linR, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero,
        Polynomial.eval_one, sub_self]
      ring
    -- Evaluate `ceEval Lc xR (-yR) ≠ 0` by parity `2 * A.natDegree ≠ 2 * B.natDegree + 3`!
    have h2 := two_ne_zero
    have h4y2_ne : (4 : ZMod p) * yR ^ 2 ≠ 0 :=
      mul_ne_zero (show (2 : ZMod p) * 2 ≠ 0 from mul_ne_zero h2 h2) (pow_ne_zero 2 hyR)
    have h8y3_ne : (8 : ZMod p) * yR ^ 3 ≠ 0 :=
      mul_ne_zero (show (2 : ZMod p) ^ 3 ≠ 0 from pow_ne_zero 3 h2) (pow_ne_zero 3 hyR)
    have hlinR0 : linR.eval xR = 0 := by simp [linR]
    have htermBase0 : ceEval termBase xR (-yR) = 0 := by
      rw [ceEval_scale, Polynomial.eval_pow, hlinR0, zero_pow (by omega), zero_mul]
    have hLc_pole_ne : ceEval Lc xR (-yR) ≠ 0 := by
      rw [ceEval_sub, ceEval_add, htermBase0, sub_zero]
      -- Compute `ceEval tA xR (-yR)`:
      have htA_val : ceEval tA xR (-yR) =
          if E = 2 * A.natDegree then A.leadingCoeff * (4 * yR ^ 2) ^ A.natDegree else 0 := by
        rw [hsumCE_eval, Finset.sum_range_succ]
        have hinit : ∑ i ∈ Finset.range A.natDegree,
            ceEval (ceScale (Polynomial.C (A.coeff i) * linR ^ (E - 2 * i)) (cePow xNum i)) xR (-yR) = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          rw [Finset.mem_range] at hi
          rw [ceEval_scale, Polynomial.eval_mul, Polynomial.eval_pow, hlinR0,
            zero_pow (by omega), mul_zero, zero_mul]
        rw [hinit, zero_add, ceEval_scale, ceEval_pow xNum hcR_neg, hxNum_pole,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, hlinR0,
          ← Polynomial.leadingCoeff]
        split_ifs with hE
        · rw [hE, Nat.sub_self, pow_zero, mul_one]
        · rw [zero_pow (by omega), mul_zero, zero_mul]
      by_cases hB0 : B = 0
      · have hE_eq : E = 2 * A.natDegree := by simp [E, hB0]
        have hA_ne : A ≠ 0 := fun hA0 => hconst ⟨by simp [hA0], hB0⟩
        have htB0 : ceEval tB xR (-yR) = 0 := by simp [tB, hB0, ceEval]
        rw [htA_val, htB0, add_zero]
        simp only [hE_eq, ↓reduceIte]
        exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hA_ne) (pow_ne_zero _ h4y2_ne)
      · have htB_val : ceEval tB xR (-yR) =
            if E = 2 * B.natDegree + 3 then
              B.leadingCoeff * (8 * yR ^ 3 * (4 * yR ^ 2) ^ B.natDegree)
            else 0 := by
          simp only [tB, hB0, ↓reduceIte]
          rw [hsumCE_eval, Finset.sum_range_succ]
          have hinit : ∑ i ∈ Finset.range B.natDegree,
              ceEval (ceScale (Polynomial.C (B.coeff i) * linR ^ (E - (2 * i + 3)))
                (ceMul yNum (cePow xNum i))) xR (-yR) = 0 := by
            refine Finset.sum_eq_zero fun i hi => ?_
            rw [Finset.mem_range] at hi
            have := hE_geB hB0
            rw [ceEval_scale, Polynomial.eval_mul, Polynomial.eval_pow, hlinR0,
              zero_pow (by omega), mul_zero, zero_mul]
          rw [hinit, zero_add, ceEval_scale, ceEval_mul _ _ hcR_neg, ceEval_pow xNum hcR_neg,
            hxNum_pole, hyNum_pole, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
            hlinR0, ← Polynomial.leadingCoeff]
          have := hE_geB hB0
          split_ifs with hE
          · rw [hE, Nat.sub_self, pow_zero, mul_one]
          · rw [zero_pow (by omega), mul_zero, zero_mul]
        rw [htA_val, htB_val]
        by_cases hgt : 2 * A.natDegree > 2 * B.natDegree + 3
        · have hE_eq : E = 2 * A.natDegree := by
            dsimp only [E]; simp only [hB0, ↓reduceIte]; omega
          have hne : 2 * A.natDegree ≠ 2 * B.natDegree + 3 := by omega
          have hA_ne : A ≠ 0 := by intro h0; simp [h0] at hgt
          simp only [hE_eq, hne, ↓reduceIte, add_zero]
          exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hA_ne) (pow_ne_zero _ h4y2_ne)
        · have hE_eq : E = 2 * B.natDegree + 3 := by
            dsimp only [E]; simp only [hB0, ↓reduceIte]; omega
          have hne : 2 * B.natDegree + 3 ≠ 2 * A.natDegree := by omega
          simp only [hE_eq, hne, ↓reduceIte, zero_add]
          exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hB0)
            (mul_ne_zero h8y3_ne (pow_ne_zero _ h4y2_ne))
    -- Therefore `(Lc.1, Lc.2) ≠ (0, 0)`, hence `GP := Lc.1^2 - hP * Lc.2^2 ≠ 0`!
    have hLc_ne : Lc.1 ≠ 0 ∨ Lc.2 ≠ 0 := by
      by_contra hboth
      push Not at hboth
      apply hLc_pole_ne
      simp [ceEval, hboth.1, hboth.2]
    set GP : (ZMod p)[X] := Lc.1 ^ 2 - hP * Lc.2 ^ 2
    have hGP_ne : GP ≠ 0 := curve_norm_ne_zero hLc_ne
    -- Step 4: Prove `GP.eval (ptX k) = 0` for every `k ∈ Tr r` with `ptX k ≠ xR`!
    let TrClean := (Tr r).filter fun k => ptX k ≠ xR
    have hGP_root : ∀ k ∈ TrClean, GP.eval (ptX k) = 0 := by
      intro k hk
      simp only [TrClean, Tr, Finset.mem_filter] at hk
      rcases hk with ⟨⟨hkS, hkrS⟩, hxne⟩
      have hk_i := Finset.mem_Icc.mp (hS_sub hkS)
      have hkr_i := Finset.mem_Icc.mp (hS_sub hkrS)
      obtain ⟨_, _, _, hck⟩ := pt_spec hk_i.1 (by omega)
      obtain ⟨_, _, _, hckr⟩ := pt_spec (k := k + r) (by omega) (by omega)
      have hadd := pt_add_coords hk_i.1 hr_icc.1 (by omega) hxne
      have hdx : ptX k - xR ≠ 0 := sub_ne_zero.mpr hxne
      have hlin_eval : linR.eval (ptX k) = ptX k - xR := by simp [linR]
      have hx'_eq : ptX (k + r) = ceEval xNum (ptX k) (ptY k) / (ptX k - xR) ^ 2 := by
        rw [hadd.1]; simp only [xNum, px, qx, ceEval, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]; ring
      have hy'_eq : ptY (k + r) = ceEval yNum (ptX k) (ptY k) / (ptX k - xR) ^ 3 := by
        rw [hadd.2]
        congr 1
        rw [ceEval_sub, ceEval_mul _ _ hck, ceEval_sub]
        simp only [xNum, px, qx, linR, ceEval, Polynomial.eval_add, Polynomial.eval_sub,
          Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_zero, Polynomial.eval_one]
        ring
      have htA_eval : ceEval tA (ptX k) (ptY k) =
          (ptX k - xR) ^ E * A.eval (ptX (k + r)) := by
        rw [hsumCE_eval, Polynomial.eval_eq_sum_range, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi
        rw [ceEval_scale, ceEval_pow xNum hck, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, hlin_eval, hx'_eq, div_pow, ← pow_mul]
        have hpow : (ptX k - xR) ^ E = (ptX k - xR) ^ (E - 2 * i) * (ptX k - xR) ^ (2 * i) := by
          rw [← pow_add, Nat.sub_add_cancel (by omega)]
        rw [hpow]
        have hne_p : (ptX k - xR) ^ (2 * i) ≠ 0 := pow_ne_zero _ hdx
        field_simp [hne_p]
      have htB_eval : ceEval tB (ptX k) (ptY k) =
          (ptX k - xR) ^ E * (ptY (k + r) * B.eval (ptX (k + r))) := by
        by_cases hB0 : B = 0
        · simp [tB, hB0, ceEval]
        · simp only [tB, hB0, ↓reduceIte]
          rw [hsumCE_eval, Polynomial.eval_eq_sum_range, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.mem_range] at hi
          have := hE_geB hB0
          rw [ceEval_scale, ceEval_mul _ _ hck, ceEval_pow xNum hck, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_pow, hlin_eval, hx'_eq, hy'_eq, div_pow, ← pow_mul]
          have hpow : (ptX k - xR) ^ E =
              (ptX k - xR) ^ (E - (2 * i + 3)) * ((ptX k - xR) ^ 3 * (ptX k - xR) ^ (2 * i)) := by
            rw [← pow_add, ← pow_add]
            congr 1; omega
          rw [hpow]
          have hne3 : (ptX k - xR) ^ 3 ≠ 0 := pow_ne_zero 3 hdx
          have hne2i : (ptX k - xR) ^ (2 * i) ≠ 0 := pow_ne_zero _ hdx
          field_simp [hne3, hne2i]
      have hm1 : A.eval (ptX k) + ptY k * B.eval (ptX k) = (k : ZMod p) := by
        rw [← eval_reduce_eq P hck]; exact hS_match k hkS
      have hm2 : A.eval (ptX (k + r)) + ptY (k + r) * B.eval (ptX (k + r)) =
          ((k + r : ℕ) : ZMod p) := by
        rw [← eval_reduce_eq P hckr]; exact hS_match (k + r) hkrS
      have hLc0 : ceEval Lc (ptX k) (ptY k) = 0 := by
        rw [ceEval_sub, ceEval_add, htA_eval, htB_eval, ceEval_scale, Polynomial.eval_pow, hlin_eval]
        simp only [ceEval, Polynomial.eval_add, Polynomial.eval_C]
        rw [Nat.cast_add] at hm2
        linear_combination (ptX k - xR) ^ E * (hm2 - hm1)
      simp only [GP, hP, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      unfold ceEval at hLc0
      linear_combination (Lc.1.eval (ptX k) - ptY k * Lc.2.eval (ptX k)) * hLc0 +
        Lc.2.eval (ptX k) ^ 2 * hck
    -- Step 5: Bound `GP.natDegree ≤ 12 * P.totalDegree + 15`!
    have hlinR_deg : linR.natDegree ≤ 1 := by
      unfold linR
      exact le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) (by simp))
    have hlinR_pow : ∀ m : ℕ, (linR ^ m).natDegree ≤ m := fun m =>
      le_trans Polynomial.natDegree_pow_le (by simpa using Nat.mul_le_mul_left m hlinR_deg)
    have hpx_deg : px.natDegree ≤ 2 := by
      unfold px
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp))
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · exact le_trans Polynomial.natDegree_mul_le (by simp)
      · exact le_trans Polynomial.natDegree_mul_le (by simp)
    have hqx_deg : qx.natDegree = 0 := by dsimp only [qx]; exact Polynomial.natDegree_C _
    have hyNum_deg : yNum.1.natDegree ≤ 3 ∧ yNum.2.natDegree ≤ 3 := by
      dsimp only [yNum, ceSub, ceMul, xNum]
      constructor
      · refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ (by simp))
        refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
        · have h1 := Polynomial.natDegree_mul_le (p := -Polynomial.C yR)
            (q := Polynomial.X * linR ^ 2 - px)
          have h2 : (Polynomial.X * linR ^ 2 - px).natDegree ≤ 3 := by
            refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ (by omega))
            have hm := Polynomial.natDegree_mul_le (p := (Polynomial.X : (ZMod p)[X])) (q := linR ^ 2)
            have hp := hlinR_pow 2
            simp only [Polynomial.natDegree_X] at hm; omega
          simp only [Polynomial.natDegree_neg, Polynomial.natDegree_C] at h1; omega
        · rw [mul_one, zero_sub]
          have h1 := Polynomial.natDegree_mul_le (p := hP) (q := -qx)
          rw [hP_natDegree, Polynomial.natDegree_neg, hqx_deg] at h1
          omega
      · refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
        · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
          · rw [zero_sub]
            have h1 := Polynomial.natDegree_mul_le (p := -Polynomial.C yR) (q := -qx)
            rw [Polynomial.natDegree_neg, Polynomial.natDegree_neg,
              Polynomial.natDegree_C, hqx_deg] at h1
            omega
          · have h1 := Polynomial.natDegree_mul_le (p := (1 : (ZMod p)[X]))
              (q := Polynomial.X * linR ^ 2 - px)
            have h2 : (Polynomial.X * linR ^ 2 - px).natDegree ≤ 3 := by
              refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ (by omega))
              have hm := Polynomial.natDegree_mul_le (p := (Polynomial.X : (ZMod p)[X])) (q := linR ^ 2)
              have hp := hlinR_pow 2
              simp only [Polynomial.natDegree_X] at hm; omega
            simp only [Polynomial.natDegree_one] at h1; omega
        · exact hlinR_pow 3
    have hE_le : E ≤ 3 * P.totalDegree + 3 := by
      dsimp only [E]; split_ifs <;> omega
    have htA_deg : tA.1.natDegree ≤ E ∧ tA.2.natDegree ≤ E := by
      constructor
      · apply natDegree_sum_le; intro i hi; rw [Finset.mem_range] at hi
        dsimp only [ceScale, xNum]
        have h1 := (cePow_deg_exact hpx_deg hqx_deg i).1
        have hm1 := Polynomial.natDegree_mul_le
          (p := Polynomial.C (A.coeff i) * linR ^ (E - 2 * i)) (q := (cePow (px, qx) i).1)
        have hm2 := Polynomial.natDegree_mul_le (p := Polynomial.C (A.coeff i)) (q := linR ^ (E - 2 * i))
        have hp := hlinR_pow (E - 2 * i)
        simp only [Polynomial.natDegree_C] at hm2; omega
      · apply natDegree_sum_le; intro i hi; rw [Finset.mem_range] at hi
        dsimp only [ceScale, xNum]
        have h2 := (cePow_deg_exact hpx_deg hqx_deg i).2
        have hm1 := Polynomial.natDegree_mul_le
          (p := Polynomial.C (A.coeff i) * linR ^ (E - 2 * i)) (q := (cePow (px, qx) i).2)
        have hm2 := Polynomial.natDegree_mul_le (p := Polynomial.C (A.coeff i)) (q := linR ^ (E - 2 * i))
        have hp := hlinR_pow (E - 2 * i)
        simp only [Polynomial.natDegree_C] at hm2
        rcases h2 with h20 | h2d
        · rw [h20, mul_zero, Polynomial.natDegree_zero]; omega
        · omega
    have htB_deg : tB.1.natDegree ≤ E + 3 ∧ tB.2.natDegree ≤ E + 3 := by
      by_cases hB0 : B = 0
      · simp [tB, hB0]
      · have hEB := hE_geB hB0
        simp only [tB, hB0, ↓reduceIte]
        constructor
        · apply natDegree_sum_le; intro i hi; rw [Finset.mem_range] at hi
          dsimp only [ceScale, xNum]
          rcases cePow_deg_exact hpx_deg hqx_deg i with ⟨h1, h2⟩
          have hmul_deg : (ceMul yNum (cePow (px, qx) i)).1.natDegree ≤ 2 * i + 6 := by
            dsimp only [ceMul]
            refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
            · have := Polynomial.natDegree_mul_le (p := yNum.1) (q := (cePow (px, qx) i).1); omega
            · rcases h2 with h20 | h2d
              · rw [h20, mul_zero, Polynomial.natDegree_zero]; omega
              · have ha := Polynomial.natDegree_mul_le (p := hP * yNum.2) (q := (cePow (px, qx) i).2)
                have hb := Polynomial.natDegree_mul_le (p := hP) (q := yNum.2)
                rw [hP_natDegree] at hb; omega
          have hm1 := Polynomial.natDegree_mul_le
            (p := Polynomial.C (B.coeff i) * linR ^ (E - (2 * i + 3)))
            (q := (ceMul yNum (cePow (px, qx) i)).1)
          have hm2 := Polynomial.natDegree_mul_le (p := Polynomial.C (B.coeff i))
            (q := linR ^ (E - (2 * i + 3)))
          have hp := hlinR_pow (E - (2 * i + 3))
          simp only [Polynomial.natDegree_C] at hm2; omega
        · apply natDegree_sum_le; intro i hi; rw [Finset.mem_range] at hi
          dsimp only [ceScale, xNum]
          rcases cePow_deg_exact hpx_deg hqx_deg i with ⟨h1, h2⟩
          have hmul_deg : (ceMul yNum (cePow (px, qx) i)).2.natDegree ≤ 2 * i + 3 := by
            dsimp only [ceMul]
            refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
            · rcases h2 with h20 | h2d
              · rw [h20, mul_zero, Polynomial.natDegree_zero]; omega
              · have := Polynomial.natDegree_mul_le (p := yNum.1) (q := (cePow (px, qx) i).2); omega
            · have := Polynomial.natDegree_mul_le (p := yNum.2) (q := (cePow (px, qx) i).1); omega
          have hm1 := Polynomial.natDegree_mul_le
            (p := Polynomial.C (B.coeff i) * linR ^ (E - (2 * i + 3)))
            (q := (ceMul yNum (cePow (px, qx) i)).2)
          have hm2 := Polynomial.natDegree_mul_le (p := Polynomial.C (B.coeff i))
            (q := linR ^ (E - (2 * i + 3)))
          have hp := hlinR_pow (E - (2 * i + 3))
          simp only [Polynomial.natDegree_C] at hm2; omega
    have hBase_deg : termBase.1.natDegree ≤ E + A.natDegree ∧ termBase.2.natDegree ≤ E + B.natDegree := by
      dsimp only [termBase, ceScale]
      constructor
      · have h1 := Polynomial.natDegree_mul_le (p := linR ^ E) (q := A + Polynomial.C (r : ZMod p))
        have h2 := hlinR_pow E
        have h3 := Polynomial.natDegree_add_le A (Polynomial.C (r : ZMod p))
        simp only [Polynomial.natDegree_C] at h3; omega
      · have h1 := Polynomial.natDegree_mul_le (p := linR ^ E) (q := B)
        have h2 := hlinR_pow E; omega
    have hLc_deg : Lc.1.natDegree ≤ 6 * P.totalDegree + 6 ∧ Lc.2.natDegree ≤ 6 * P.totalDegree + 6 := by
      dsimp only [Lc, ceSub, ceAdd]
      constructor
      · have h1 := Polynomial.natDegree_sub_le (tA.1 + tB.1) termBase.1
        have h2 := Polynomial.natDegree_add_le tA.1 tB.1
        omega
      · have h1 := Polynomial.natDegree_sub_le (tA.2 + tB.2) termBase.2
        have h2 := Polynomial.natDegree_add_le tA.2 tB.2
        omega
    have hGP_deg : GP.natDegree ≤ 12 * P.totalDegree + 15 := by
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
      · have := Polynomial.natDegree_pow_le (p := Lc.1) (n := 2); omega
      · have h1 := Polynomial.natDegree_mul_le (p := hP) (q := Lc.2 ^ 2)
        have h2 := Polynomial.natDegree_pow_le (p := Lc.2) (n := 2)
        rw [hP_natDegree] at h1; omega
    -- Step 6: Each `X`-coordinate corresponds to at most 2 scalars `k ∈ Icc 1 (n - 1)`,
    -- and at most 2 scalars in `Tr r` have `ptX k = xR` (namely `r` and `n - r`)!
    have hclean_card : (Tr r).card ≤ TrClean.card + 2 := by
      have hbad_sub : ((Tr r).filter fun k => ptX k = xR) ⊆ {r, n - r} := by
        intro k hk
        simp only [Tr, Finset.mem_filter] at hk
        have hk_i := Finset.mem_Icc.mp (hS_sub hk.1.1)
        obtain ⟨hns_k, hPk, _, _⟩ := pt_spec hk_i.1 (by omega)
        obtain ⟨hns_r, hPr, _, _⟩ := pt_spec hr_icc.1 (by omega)
        have hiff := (WeierstrassCurve.Affine.Point.X_eq_iff (h₁ := hns_k) (h₂ := hns_r)).mp hk.2
        rw [← hPk, ← hPr] at hiff
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hiff with heq | hneg
        · left
          have hsub : (k : ZMod n) • gen = (r : ZMod n) • gen := by
            ext
            rw [zmod_smul_gen_val, zmod_smul_gen_val, ZMod.val_natCast, ZMod.val_natCast,
              Nat.mod_eq_of_lt (by omega : k < n), Nat.mod_eq_of_lt (by omega : r < n)]
            exact heq
          have hz := congrArg ZMod.val (smul_gen_bijective.1 hsub)
          rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : k < n),
            Nat.mod_eq_of_lt (by omega : r < n)] at hz
        · right
          have hsum : (k + r) • G = 0 := by rw [add_nsmul, hneg, neg_add_cancel]
          have hsub : ((k + r : ℕ) : ZMod n) • gen = 0 := by
            ext
            rw [zmod_smul_gen_val, ZMod.val_natCast]
            have hmod : ((k + r) % n) • G = (k + r) • G := by
              conv_rhs => rw [← Nat.div_add_mod (k + r) n, mul_comm n ((k + r) / n)]
              rw [add_nsmul, mul_nsmul', n_nsmul_G, nsmul_zero, zero_add]
            rw [hmod, hsum]; rfl
          have hdvd : n ∣ k + r := (ZMod.natCast_eq_zero_iff (k + r) n).mp
            (smul_gen_bijective.1 (hsub.trans (zero_smul (ZMod n) gen).symm))
          rcases hdvd with ⟨q, hq⟩
          have hq1 : q = 1 := by
            by_cases hq0 : q = 0
            · subst hq0; omega
            · by_cases hq2 : 2 ≤ q
              · have := Nat.mul_le_mul_left n hq2; omega
              · omega
          subst hq1; omega
      have hbad_le : ((Tr r).filter fun k => ptX k = xR).card ≤ 2 :=
        le_trans (Finset.card_le_card hbad_sub) (by
          calc ({r, n - r} : Finset ℕ).card ≤ ({n - r} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
            _ = 2 := by simp)
      have hsplit : (Tr r).card = TrClean.card + ((Tr r).filter fun k => ptX k = xR).card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext k; simp only [TrClean, Finset.mem_union, Finset.mem_filter]
          by_cases h : ptX k = xR <;> simp [h]
        · rw [Finset.disjoint_left]; intro k h1 h2
          simp only [TrClean, Finset.mem_filter] at h1 h2; exact h1.2 h2.2
      omega
    -- Map `TrClean` to `Zc := TrClean.image ptX`: at most 2 elements per fiber (`k` and `n - k`).
    let Zc : Finset (ZMod p) := TrClean.image ptX
    have hZc_card : TrClean.card ≤ 2 * Zc.card := by
      have hpart_fib : TrClean = Zc.biUnion fun z => TrClean.filter fun k => ptX k = z := by
        ext k; simp only [Zc, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
        exact ⟨fun hk => ⟨ptX k, ⟨k, hk, rfl⟩, hk, rfl⟩, fun ⟨_, _, hk, _⟩ => hk⟩
      have hfib_le : ∀ z ∈ Zc, (TrClean.filter fun k => ptX k = z).card ≤ 2 := by
        intro z hz
        rw [Finset.mem_image] at hz
        rcases hz with ⟨k₀, hk₀, rfl⟩
        have hk₀S : k₀ ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp hk₀).1).1
        have hk₀_i := Finset.mem_Icc.mp (hS_sub hk₀S)
        have hsub : (TrClean.filter fun k => ptX k = ptX k₀) ⊆ {k₀, n - k₀} := by
          intro k hk
          simp only [Finset.mem_filter] at hk
          have hkS : k ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp hk.1).1).1
          have hk_i := Finset.mem_Icc.mp (hS_sub hkS)
          obtain ⟨hns_k, hPk, _, _⟩ := pt_spec hk_i.1 (by omega)
          obtain ⟨hns_0, hP0, _, _⟩ := pt_spec hk₀_i.1 (by omega)
          have hiff := (WeierstrassCurve.Affine.Point.X_eq_iff (h₁ := hns_k) (h₂ := hns_0)).mp hk.2
          rw [← hPk, ← hP0] at hiff
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases hiff with heq | hneg
          · left
            have hsub : (k : ZMod n) • gen = (k₀ : ZMod n) • gen := by
              ext
              rw [zmod_smul_gen_val, zmod_smul_gen_val, ZMod.val_natCast, ZMod.val_natCast,
                Nat.mod_eq_of_lt (by omega : k < n), Nat.mod_eq_of_lt (by omega : k₀ < n)]
              exact heq
            have hz := congrArg ZMod.val (smul_gen_bijective.1 hsub)
            rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : k < n),
              Nat.mod_eq_of_lt (by omega : k₀ < n)] at hz
          · right
            have hsum : (k + k₀) • G = 0 := by rw [add_nsmul, hneg, neg_add_cancel]
            have hsub : ((k + k₀ : ℕ) : ZMod n) • gen = 0 := by
              ext
              rw [zmod_smul_gen_val, ZMod.val_natCast]
              have hmod : ((k + k₀) % n) • G = (k + k₀) • G := by
                conv_rhs => rw [← Nat.div_add_mod (k + k₀) n, mul_comm n ((k + k₀) / n)]
                rw [add_nsmul, mul_nsmul', n_nsmul_G, nsmul_zero, zero_add]
              rw [hmod, hsum]; rfl
            have hdvd : n ∣ k + k₀ := (ZMod.natCast_eq_zero_iff (k + k₀) n).mp
              (smul_gen_bijective.1 (hsub.trans (zero_smul (ZMod n) gen).symm))
            rcases hdvd with ⟨q, hq⟩
            have hq1 : q = 1 := by
              by_cases hq0 : q = 0
              · subst hq0; omega
              · by_cases hq2 : 2 ≤ q
                · have := Nat.mul_le_mul_left n hq2; omega
                · omega
            subst hq1; omega
        exact le_trans (Finset.card_le_card hsub) (by
          calc ({k₀, n - k₀} : Finset ℕ).card ≤ ({n - k₀} : Finset ℕ).card + 1 :=
                Finset.card_insert_le _ _
            _ = 2 := by simp)
      calc TrClean.card
          = (Zc.biUnion fun z => TrClean.filter fun k => ptX k = z).card := by rw [← hpart_fib]
        _ ≤ ∑ z ∈ Zc, (TrClean.filter fun k => ptX k = z).card := Finset.card_biUnion_le
        _ ≤ ∑ _z ∈ Zc, 2 := Finset.sum_le_sum hfib_le
        _ = 2 * Zc.card := by rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_comm]
    have hZc_roots : ∀ z ∈ Zc, z ∈ GP.roots := by
      intro z hz
      rw [Finset.mem_image] at hz
      rcases hz with ⟨k, hk, rfl⟩
      rw [Polynomial.mem_roots hGP_ne, Polynomial.IsRoot.def]
      exact hGP_root k hk
    have hZc_le : Zc.card ≤ GP.natDegree :=
      Polynomial.card_le_degree_of_subset_roots fun z hz => hZc_roots z hz
    omega

/-- **Unconditional `50%`-Accurate Polynomial Degree Floor on Bitcoin's `secp256k1`:**
Every bivariate polynomial `P ∈ 𝔽_p[X, Y]` matching `secp256k1` ECDLP on at least **half** of all
non-zero keys (`2 * |S| ≥ n - 1`) must have **`totalDegree > 2 ^ 246`**! -/
theorem secp256k1_half_poly_degree_gt_2pow246 (P : MvPolynomial (Fin 2) (ZMod p))
    (S : Finset ℕ) (hS_sub : S ⊆ Finset.Icc 1 (n - 1))
    (hS_match : ∀ k ∈ S, PolyMatchesAt P k)
    (hhalf : n - 1 ≤ 2 * S.card) :
    2 ^ 246 < P.totalDegree := by
  have hn_big : 10 ≤ n := by decide
  have hM : 2 ≤ S.card := by omega
  have hbound := secp256k1_lange_winterhof_poly_bound P S hS_sub hS_match hM
  by_contra hle
  push Not at hle
  have hsmall : 24 * P.totalDegree + 38 ≤ 24 * 2 ^ 246 + 38 := by omega
  have hrhs : S.card * (S.card - 1) ≤ 2 * (n - 1) * (24 * 2 ^ 246 + 38) :=
    le_trans hbound (Nat.mul_le_mul_left _ hsmall)
  have hS_ge : (n - 1) / 2 ≤ S.card := by omega
  have hS_pred : (n - 1) / 2 - 1 ≤ S.card - 1 := by omega
  have hlhs : ((n - 1) / 2) * ((n - 1) / 2 - 1) ≤ S.card * (S.card - 1) :=
    Nat.mul_le_mul hS_ge hS_pred
  have hcontra : 2 * (n - 1) * (24 * 2 ^ 246 + 38) < ((n - 1) / 2) * ((n - 1) / 2 - 1) := by
    decide
  omega

/-- **Unconditional `50%`-Accurate Arithmetic Circuit Depth Floor on Bitcoin's `secp256k1`:**
Every fan-in-2 arithmetic circuit over `𝔽_p` (`+`, `-`, `*`, constants) matching even **half** of
Bitcoin's keys (`Pr ≥ 1/2`) must have **`depth ≥ 247`**. -/
theorem secp256k1_half_arith_depth_ge_247 (C : ArithCircuit)
    (S : Finset ℕ) (hS_sub : S ⊆ Finset.Icc 1 (n - 1))
    (hS_match : ∀ k ∈ S, C.eval (ptX k) (ptY k) = (k : ZMod p))
    (hhalf : n - 1 ≤ 2 * S.card) :
    247 ≤ C.depth := by
  have hpoly : ∀ k ∈ S, PolyMatchesAt C.toPoly k := fun k hk => by
    unfold PolyMatchesAt; rw [← C.eval_eq_toPoly]; exact hS_match k hk
  have hgt := secp256k1_half_poly_degree_gt_2pow246 C.toPoly S hS_sub hpoly hhalf
  have hle := C.totalDegree_le_two_pow_depth
  by_contra hlt
  push Not at hlt
  have hpow : 2 ^ C.depth ≤ 2 ^ 246 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

end RhoFloor.RationalFloor
