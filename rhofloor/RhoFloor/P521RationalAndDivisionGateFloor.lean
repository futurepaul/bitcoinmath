module

public import RhoFloor.BitcoinPQShrincsVsP521Floor
public import RhoFloor.P521UnconditionalECPP
public import RhoFloor.P521ArithmeticVPFloor

/-!
# Unconditional Rational-Function (`P / Q`) & Division-Gate Arithmetic Circuit Floors on Literal `NIST P-521`

This self-contained, 0-`sorry`, 0-`native_decide` Lean 4 module (all headline theorems strictly
within `[propext, Classical.choice, Quot.sound]`, zero custom axioms, **100% unconditional**)
lifts `RhoFloor.RationalFloor` from `secp256k1` to **literal `NIST P-521`** (`y² = x³ - 3x + b`
over `𝔽_{p521}`, `p521_p = 2^521 - 1`):

1. **General `a = -3` Short-Weierstrass Rational-Function Scrambling Theorem (`shortWeierstrass_aNeg3_rat_degree_of_goodSet`):**
   Proved over an arbitrary field `K` with `char K ≠ 2` for any curve `y² = x³ - 3x + b` with
   non-anomalous odd subgroup order `N` (`(N : K) ≠ 0`).
2. **Exact & Partial Rational-Function Degree Floors on Literal `NIST P-521`:**
   * `p521_exact_rat_degree_ge` / `p521_exact_rat_degree_gt_2pow515`:
     `p521_n ≤ 60 * max P.totalDegree Q.totalDegree + 91`, hence
     **`2 ^ 515 < max P.totalDegree Q.totalDegree`** (`+265` bits over `secp256k1`'s `2^250`).
   * `p521_partial_rat_degree_ge` / `p521_partial_rat_degree_gt_2pow512`:
     even `9/10`-agreement forces **`2 ^ 512 < max P.totalDegree Q.totalDegree`** (`+265` bits over
     `secp256k1`'s `2^247`).
3. **Unconditional Arithmetic Circuits WITH Unrestricted Division (`/`) Gates (`P521RatArithCircuit`):**
   * `p521_exact_rat_arith_depth_ge_516`: EVERY fan-in-2 arithmetic circuit over `𝔽_{p521}` with
     `+`, `-`, `*`, and full field division (`/`) gates computing exact `NIST P-521` ECDLP has
     **`516 ≤ C.depth`** (`+265` over `secp256k1`'s `251`).
   * `p521_partial_rat_arith_depth_ge_513`: even `9/10`-approximate computation requires
     **`513 ≤ C.depth`** (`+265` over `secp256k1`'s `248`).
   *(Algebraic model over `𝔽_{p521}`; implies nothing about Boolean circuit size.)*
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

namespace RhoFloor.P521RationalAndDivisionGateFloor

open scoped Polynomial
open RhoFloor.BitcoinPQShrincsVsP521Floor
open RhoFloor.P521UnconditionalECPP
open RhoFloor.P521ArithmeticVPFloor

/-! ## Section 1: Opaque-Field `a = -3` Short-Weierstrass Rational-Function Scrambling Engine -/

section GenericField

variable {K : Type*} [Field K]

/-- **General `a = -3` Short-Weierstrass Rational-Function Scrambling Theorem:**
Proved cleanly over an arbitrary field `K` (`2 ≠ 0`, `N` odd, `(N : K) ≠ 0`). -/
theorem shortWeierstrass_aNeg3_rat_degree_of_goodSet [DecidableEq K]
    (b : K) (N : ℕ) (h2 : (2 : K) ≠ 0) (hN_odd : N % 2 = 1) (hN_ne : (N : K) ≠ 0)
    (ptX ptY : ℕ → K)
    (hspec : ∀ {k : ℕ}, 1 ≤ k → k < N → ptY k ≠ 0 ∧ ptY k ^ 2 = ptX k ^ 3 - 3 * ptX k + b)
    (hneg : ∀ {k : ℕ}, 1 ≤ k → k < N → ptX (N - k) = ptX k ∧ ptY (N - k) = -ptY k)
    (hdbl : ∀ {k : ℕ}, 1 ≤ k → 2 * k < N →
      ptX (2 * k) = (fPolyG b).eval (ptX k) / (gPolyG b).eval (ptX k) ∧
      ptY (2 * k) = ptY k * ((uPolyG b).eval (ptX k) / (vPolyG b).eval (ptX k)))
    (hinj : Set.InjOn ptX (Finset.Icc 1 ((N - 1) / 2) : Set ℕ))
    (P Q : MvPolynomial (Fin 2) K)
    (T : Finset ℕ) (hT_sub : T ⊆ Finset.Icc 1 ((N - 1) / 2))
    (hmatch : ∀ k ∈ T,
      (MvPolynomial.eval ![ptX k, ptY k] Q ≠ 0 ∧
        MvPolynomial.eval ![ptX k, ptY k] P / MvPolynomial.eval ![ptX k, ptY k] Q = (k : K)) ∧
      (MvPolynomial.eval ![ptX (N - k), ptY (N - k)] Q ≠ 0 ∧
        MvPolynomial.eval ![ptX (N - k), ptY (N - k)] P /
          MvPolynomial.eval ![ptX (N - k), ptY (N - k)] Q = ((N - k : ℕ) : K)) ∧
      (MvPolynomial.eval ![ptX (2 * k), ptY (2 * k)] Q ≠ 0 ∧
        MvPolynomial.eval ![ptX (2 * k), ptY (2 * k)] P /
          MvPolynomial.eval ![ptX (2 * k), ptY (2 * k)] Q = ((2 * k : ℕ) : K)) ∧
      MvPolynomial.eval ![ptX (N - 2 * k), ptY (N - 2 * k)] Q ≠ 0) :
    T.card ≤ 30 * max P.totalDegree Q.totalDegree + 45 := by
  set D := max P.totalDegree Q.totalDegree
  have hPD : P.totalDegree ≤ D := le_max_left _ _
  have hQD : Q.totalDegree ≤ D := le_max_right _ _
  set A₁ := reduceAG b P
  set B₁ := reduceBG b P
  set A₂ := reduceAG b Q
  set B₂ := reduceBG b Q
  have hA₁ : 2 * A₁.natDegree ≤ 3 * D := le_trans (two_mul_natDegree_reduceAG_le b P) (by omega)
  have hB₁ : 2 * B₁.natDegree ≤ 3 * D := le_trans (two_mul_natDegree_reduceBG_le b P) (by omega)
  have hA₂ : 2 * A₂.natDegree ≤ 3 * D := le_trans (two_mul_natDegree_reduceAG_le b Q) (by omega)
  have hB₂ : 2 * B₂.natDegree ≤ 3 * D := le_trans (two_mul_natDegree_reduceBG_le b Q) (by omega)
  set At : K[X] := A₁ * A₂ - hPolyG b * B₁ * B₂
  set Bt : K[X] := B₁ * A₂ - A₁ * B₂
  set C : K[X] := A₂ ^ 2 - hPolyG b * B₂ ^ 2
  have hAt_deg : At.natDegree ≤ 3 * D + 3 := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · have := Polynomial.natDegree_mul_le (p := A₁) (q := A₂); omega
    · have h1 := Polynomial.natDegree_mul_le (p := hPolyG b * B₁) (q := B₂)
      have h2 := Polynomial.natDegree_mul_le (p := hPolyG b) (q := B₁)
      rw [hPolyG_natDegree] at h2; omega
  have hBt_deg : Bt.natDegree ≤ 3 * D := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · have := Polynomial.natDegree_mul_le (p := B₁) (q := A₂); omega
    · have := Polynomial.natDegree_mul_le (p := A₁) (q := B₂); omega
  have hC_deg : C.natDegree ≤ 3 * D + 3 := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · have := Polynomial.natDegree_pow_le (p := A₂) (n := 2); omega
    · have h1 := Polynomial.natDegree_mul_le (p := hPolyG b) (q := B₂ ^ 2)
      have h2 := Polynomial.natDegree_pow_le (p := B₂) (n := 2)
      rw [hPolyG_natDegree] at h1; omega
  have hh_eval : ∀ x : K, (hPolyG b).eval x = x ^ 3 - 3 * x + b := fun x => by simp [hPolyG]
  have hC_eval : ∀ {k : ℕ}, 1 ≤ k → k < N →
      C.eval (ptX k) =
        MvPolynomial.eval ![ptX k, ptY k] Q * MvPolynomial.eval ![ptX (N - k), ptY (N - k)] Q := by
    intro k hk1 hkn
    have hcurve := (hspec hk1 hkn).2
    have hnegk := hneg hk1 hkn
    rw [eval_reduceG_eq b Q hcurve, hnegk.1, hnegk.2,
      eval_reduceG_eq b Q (by rw [neg_sq]; exact hcurve)]
    simp only [C, A₂, B₂, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, hh_eval]
    linear_combination (reduceBG b Q).eval (ptX k) ^ 2 * hcurve
  have hrat_eval : ∀ {k : ℕ}, 1 ≤ k → k < N →
      MvPolynomial.eval ![ptX k, ptY k] Q ≠ 0 →
      MvPolynomial.eval ![ptX (N - k), ptY (N - k)] Q ≠ 0 →
      C.eval (ptX k) ≠ 0 ∧
      MvPolynomial.eval ![ptX k, ptY k] P / MvPolynomial.eval ![ptX k, ptY k] Q =
        (At.eval (ptX k) + ptY k * Bt.eval (ptX k)) / C.eval (ptX k) := by
    intro k hk1 hkn hQ1 hQ2
    have hCne : C.eval (ptX k) ≠ 0 := by rw [hC_eval hk1 hkn]; exact mul_ne_zero hQ1 hQ2
    refine ⟨hCne, ?_⟩
    have hcurve := (hspec hk1 hkn).2
    have hnegk := hneg hk1 hkn
    rw [div_eq_div_iff hQ1 hCne, hC_eval hk1 hkn]
    rw [eval_reduceG_eq b P hcurve, eval_reduceG_eq b Q hcurve, hnegk.1, hnegk.2,
      eval_reduceG_eq b Q (by rw [neg_sq]; exact hcurve)]
    simp only [At, Bt, A₁, B₁, A₂, B₂, Polynomial.eval_sub, Polynomial.eval_mul, hh_eval]
    linear_combination -(reduceBG b P).eval (ptX k) * (reduceBG b Q).eval (ptX k) *
      ((reduceAG b Q).eval (ptX k) + ptY k * (reduceBG b Q).eval (ptX k)) * hcurve
  let Z : Finset K := T.image ptX
  have hZcard : Z.card = T.card :=
    Finset.card_image_of_injOn (hinj.mono (by exact_mod_cast hT_sub))
  have hNegPoly : ∀ k ∈ T, (Polynomial.C (2 : K) * At - Polynomial.C (N : K) * C).eval (ptX k) = 0 := by
    intro k hk
    have hk_icc := Finset.mem_Icc.mp (hT_sub hk)
    have hkn : k < N := by omega
    have h1 := (hmatch k hk).1
    have h2 := (hmatch k hk).2.1
    have hnegk := hneg hk_icc.1 hkn
    have hrat1 := hrat_eval hk_icc.1 hkn h1.1 h2.1
    have hrat2 := hrat_eval (k := N - k) (by omega) (by omega) h2.1
      (by rw [Nat.sub_sub_self (le_of_lt hkn)]; exact h1.1)
    have hm1 : (At.eval (ptX k) + ptY k * Bt.eval (ptX k)) / C.eval (ptX k) = (k : K) :=
      hrat1.2.symm.trans h1.2
    have hm2 : (At.eval (ptX k) + -ptY k * Bt.eval (ptX k)) / C.eval (ptX k) = ((N - k : ℕ) : K) := by
      have htmp := hrat2.2.symm.trans h2.2
      rwa [hnegk.1, hnegk.2] at htmp
    have hsum : (k : K) + ((N - k : ℕ) : K) = (N : K) := by
      rw [← Nat.cast_add, Nat.add_sub_of_le (le_of_lt hkn)]
    have hm1' : At.eval (ptX k) + ptY k * Bt.eval (ptX k) = (k : K) * C.eval (ptX k) :=
      (div_eq_iff hrat1.1).mp hm1
    have hm2' : At.eval (ptX k) + -ptY k * Bt.eval (ptX k) = ((N - k : ℕ) : K) * C.eval (ptX k) :=
      (div_eq_iff hrat1.1).mp hm2
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
    linear_combination hm1' + hm2' + C.eval (ptX k) * hsum
  have h4ne : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by ring
    rw [this]; exact mul_ne_zero h2 h2
  have h8ne : (8 : K) ≠ 0 := by
    have : (8 : K) = 2 * 4 := by ring
    rw [this]; exact mul_ne_zero h2 h4ne
  by_cases hZero : Polynomial.C (2 : K) * At - Polynomial.C (N : K) * C = 0
  · by_cases hT_empty : T = ∅
    · rw [hT_empty, Finset.card_empty]; omega
    · have hAt_eq : ∀ x : K, At.eval x = ((N : K) / 2) * C.eval x := by
        intro x
        have h0 := congrArg (Polynomial.eval x) hZero
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_zero] at h0
        apply mul_right_cancel₀ h2
        rw [mul_assoc, mul_comm (C.eval x) 2, ← mul_assoc, div_mul_cancel₀ _ h2]
        linear_combination h0
      set e := 3 * D + 3
      set Bh := homDegG b e Bt
      set Ch := homDegG b e C
      set M : K[X] := uPolyG b * Bh * C - Polynomial.C (2 : K) * vPolyG b * Ch * Bt
      set Np : K[X] := vPolyG b * Ch * C
      set F : K[X] := hPolyG b * M ^ 2 - Polynomial.C (((N : K) / 2) ^ 2) * Np ^ 2
      have hNp_ne : Np ≠ 0 := by
        obtain ⟨k₀, hk₀⟩ := Finset.nonempty_iff_ne_empty.mpr hT_empty
        have hk₀_icc := Finset.mem_Icc.mp (hT_sub hk₀)
        have h2kn : 2 * k₀ < N := by omega
        obtain ⟨hy, hcurve⟩ := hspec hk₀_icc.1 (by omega)
        have hdbl0 := hdbl hk₀_icc.1 h2kn
        have hg_ne : (gPolyG b).eval (ptX k₀) ≠ 0 := by
          simp only [gPolyG, Polynomial.eval_mul, Polynomial.eval_C, hh_eval, ← hcurve]
          exact mul_ne_zero h4ne (pow_ne_zero 2 hy)
        have hv_ne : (vPolyG b).eval (ptX k₀) ≠ 0 := by
          simp only [vPolyG, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, hh_eval, ← hcurve]
          exact mul_ne_zero h8ne (pow_ne_zero 2 (pow_ne_zero 2 hy))
        have hC1_ne : C.eval (ptX k₀) ≠ 0 := by
          rw [hC_eval hk₀_icc.1 (by omega)]
          exact mul_ne_zero (hmatch k₀ hk₀).1.1 (hmatch k₀ hk₀).2.1.1
        have hC2_ne : C.eval (ptX (2 * k₀)) ≠ 0 := by
          rw [hC_eval (k := 2 * k₀) (by omega) h2kn]
          exact mul_ne_zero (hmatch k₀ hk₀).2.2.1.1 (hmatch k₀ hk₀).2.2.2
        have hCh_ne : Ch.eval (ptX k₀) ≠ 0 := by
          rw [eval_homDegG b hC_deg (ptX k₀) hg_ne, ← hdbl0.1]
          exact mul_ne_zero (pow_ne_zero e hg_ne) hC2_ne
        intro hN0
        have hval0 := congrArg (Polynomial.eval (ptX k₀)) hN0
        simp only [Np, Polynomial.eval_mul, Polynomial.eval_zero] at hval0
        exact mul_ne_zero (mul_ne_zero hv_ne hCh_ne) hC1_ne hval0
      have hc_ne : ((N : K) / 2) ^ 2 ≠ 0 := pow_ne_zero 2 (div_ne_zero hN_ne h2)
      have hF_ne : F ≠ 0 := odd_degree_obstruction_ne_zero_G b hNp_ne hc_ne
      have hF_root : ∀ z ∈ Z, z ∈ F.roots := by
        intro z hz
        rw [Finset.mem_image] at hz
        rcases hz with ⟨k, hk, rfl⟩
        rw [Polynomial.mem_roots hF_ne, Polynomial.IsRoot.def]
        have hk_icc := Finset.mem_Icc.mp (hT_sub hk)
        have h2kn : 2 * k < N := by omega
        obtain ⟨hy, hcurve⟩ := hspec hk_icc.1 (by omega)
        have hdblk := hdbl hk_icc.1 h2kn
        have hrat1 := hrat_eval hk_icc.1 (by omega) (hmatch k hk).1.1 (hmatch k hk).2.1.1
        have hrat2 := hrat_eval (k := 2 * k) (by omega) h2kn (hmatch k hk).2.2.1.1 (hmatch k hk).2.2.2
        have hm1 : (N : K) / 2 + ptY k * Bt.eval (ptX k) / C.eval (ptX k) = (k : K) := by
          have h := hrat1.2.symm.trans (hmatch k hk).1.2
          rw [hAt_eq (ptX k), add_div, mul_div_cancel_right₀ _ hrat1.1] at h
          exact h
        have hm2 : (N : K) / 2 + ptY (2 * k) * Bt.eval (ptX (2 * k)) / C.eval (ptX (2 * k)) =
            2 * (k : K) := by
          have h := hrat2.2.symm.trans (hmatch k hk).2.2.1.2
          rw [hAt_eq (ptX (2 * k)), add_div, mul_div_cancel_right₀ _ hrat2.1] at h
          simpa only [Nat.cast_mul, Nat.cast_ofNat] using h
        have hdiff : ptY (2 * k) * Bt.eval (ptX (2 * k)) / C.eval (ptX (2 * k)) -
            2 * (ptY k * Bt.eval (ptX k) / C.eval (ptX k)) = (N : K) / 2 := by
          linear_combination hm2 - 2 * hm1
        set x := ptX k
        set y := ptY k
        have hg_ne : (gPolyG b).eval x ≠ 0 := by
          simp only [gPolyG, Polynomial.eval_mul, Polynomial.eval_C, hh_eval, ← hcurve]
          exact mul_ne_zero h4ne (pow_ne_zero 2 hy)
        have hv_ne : (vPolyG b).eval x ≠ 0 := by
          simp only [vPolyG, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, hh_eval, ← hcurve]
          exact mul_ne_zero h8ne (pow_ne_zero 2 (pow_ne_zero 2 hy))
        have hBh_eval : Bh.eval x = (gPolyG b).eval x ^ e * Bt.eval (ptX (2 * k)) := by
          rw [hdblk.1]; exact eval_homDegG b (by omega) x hg_ne
        have hCh_eval : Ch.eval x = (gPolyG b).eval x ^ e * C.eval (ptX (2 * k)) := by
          rw [hdblk.1]; exact eval_homDegG b hC_deg x hg_ne
        have hMy : y * M.eval x = ((N : K) / 2) * Np.eval x := by
          simp only [M, Np, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
            hBh_eval, hCh_eval]
          rw [hdblk.2] at hdiff
          have hC1 := hrat1.1
          have hC2 := hrat2.1
          have hmul := congrArg
            (· * ((vPolyG b).eval x * ((gPolyG b).eval x ^ e * C.eval (ptX (2 * k))) * C.eval x)) hdiff
          have hlhs : (y * ((uPolyG b).eval x / (vPolyG b).eval x) * Bt.eval (ptX (2 * k)) /
              C.eval (ptX (2 * k)) - 2 * (y * Bt.eval x / C.eval x)) *
              ((vPolyG b).eval x * ((gPolyG b).eval x ^ e * C.eval (ptX (2 * k))) * C.eval x) =
            y * ((uPolyG b).eval x * ((gPolyG b).eval x ^ e * Bt.eval (ptX (2 * k))) * C.eval x -
              2 * (vPolyG b).eval x * ((gPolyG b).eval x ^ e * C.eval (ptX (2 * k))) * Bt.eval x) := by
            field_simp [hv_ne, hC1, hC2]
          rw [hlhs] at hmul
          linear_combination hmul
        simp only [F, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          hh_eval]
        have hsq := congrArg (· ^ 2) hMy
        linear_combination hsq - M.eval x ^ 2 * hcurve
      have hM_deg : M.natDegree ≤ 5 * e + 6 := by
        dsimp only [M]
        refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
        · have h1 := Polynomial.natDegree_mul_le (p := uPolyG b * Bh) (q := C)
          have h2 := Polynomial.natDegree_mul_le (p := uPolyG b) (q := Bh)
          have h3 := uPolyG_natDegree_le b
          have h4 : Bh.natDegree ≤ 4 * e := natDegree_homDegG_le b e Bt
          omega
        · have h1 := Polynomial.natDegree_mul_le (p := Polynomial.C (2 : K) * vPolyG b * Ch) (q := Bt)
          have h2 := Polynomial.natDegree_mul_le (p := Polynomial.C (2 : K) * vPolyG b) (q := Ch)
          have h3 := Polynomial.natDegree_mul_le (p := Polynomial.C (2 : K)) (q := vPolyG b)
          have h4 := vPolyG_natDegree_le b
          have h5 : Ch.natDegree ≤ 4 * e := natDegree_homDegG_le b e C
          simp only [Polynomial.natDegree_C] at h3
          omega
      have hNp_deg : Np.natDegree ≤ 5 * e + 6 := by
        dsimp only [Np]
        have h1 := Polynomial.natDegree_mul_le (p := vPolyG b * Ch) (q := C)
        have h2 := Polynomial.natDegree_mul_le (p := vPolyG b) (q := Ch)
        have h3 := vPolyG_natDegree_le b
        have h4 : Ch.natDegree ≤ 4 * e := natDegree_homDegG_le b e C
        omega
      have hF_deg : F.natDegree ≤ 30 * D + 45 := by
        refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
        · have h1 := Polynomial.natDegree_mul_le (p := hPolyG b) (q := M ^ 2)
          have h2 := Polynomial.natDegree_pow_le (p := M) (n := 2)
          rw [hPolyG_natDegree] at h1
          omega
        · have h1 := Polynomial.natDegree_mul_le (p := Polynomial.C (((N : K) / 2) ^ 2)) (q := Np ^ 2)
          have h2 := Polynomial.natDegree_pow_le (p := Np) (n := 2)
          simp only [Polynomial.natDegree_C] at h1
          omega
      have hcard_le : Z.card ≤ F.natDegree :=
        Polynomial.card_le_degree_of_subset_roots fun z hz => hF_root z hz
      rw [hZcard] at hcard_le
      omega
  · have hroot : ∀ z ∈ Z, z ∈ (Polynomial.C (2 : K) * At - Polynomial.C (N : K) * C).roots := by
      intro z hz
      rw [Finset.mem_image] at hz
      rcases hz with ⟨k, hk, rfl⟩
      rw [Polynomial.mem_roots hZero, Polynomial.IsRoot.def]
      exact hNegPoly k hk
    have hcard_le : Z.card ≤ (Polynomial.C (2 : K) * At - Polynomial.C (N : K) * C).natDegree :=
      Polynomial.card_le_degree_of_subset_roots fun z hz => hroot z hz
    have hdeg_le : (Polynomial.C (2 : K) * At - Polynomial.C (N : K) * C).natDegree ≤ 3 * D + 3 := by
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
      · have := Polynomial.natDegree_mul_le (p := Polynomial.C (2 : K)) (q := At)
        simp only [Polynomial.natDegree_C] at this; omega
      · have := Polynomial.natDegree_mul_le (p := Polynomial.C (N : K)) (q := C)
        simp only [Polynomial.natDegree_C] at this; omega
    rw [hZcard] at hcard_le
    omega

/-! ## Section 2: General Fan-In-2 Arithmetic Circuits WITH Full Division (`/`) Gates -/

/-- Fan-in-2 arithmetic circuit over a field `K` with `+`, `-`, `*`, and **unrestricted division (`/`)**. -/
inductive RatArithCircuitG (K : Type*) : Type _ where
  | const (c : K) : RatArithCircuitG K
  | varX : RatArithCircuitG K
  | varY : RatArithCircuitG K
  | add (l r : RatArithCircuitG K) : RatArithCircuitG K
  | sub (l r : RatArithCircuitG K) : RatArithCircuitG K
  | mul (l r : RatArithCircuitG K) : RatArithCircuitG K
  | div (l r : RatArithCircuitG K) : RatArithCircuitG K

def RatArithCircuitG.depth : RatArithCircuitG K → ℕ
  | .const _ => 0
  | .varX => 0
  | .varY => 0
  | .add l r => max l.depth r.depth + 1
  | .sub l r => max l.depth r.depth + 1
  | .mul l r => max l.depth r.depth + 1
  | .div l r => max l.depth r.depth + 1

def RatArithCircuitG.evalOpt [DecidableEq K] (x y : K) : RatArithCircuitG K → Option K
  | .const c => some c
  | .varX => some x
  | .varY => some y
  | .add l r => match l.evalOpt x y, r.evalOpt x y with | some a, some b => some (a + b) | _, _ => none
  | .sub l r => match l.evalOpt x y, r.evalOpt x y with | some a, some b => some (a - b) | _, _ => none
  | .mul l r => match l.evalOpt x y, r.evalOpt x y with | some a, some b => some (a * b) | _, _ => none
  | .div l r =>
      match l.evalOpt x y, r.evalOpt x y with
      | some a, some b => if b = 0 then none else some (a / b)
      | _, _ => none

noncomputable def RatArithCircuitG.toRat :
    RatArithCircuitG K → MvPolynomial (Fin 2) K × MvPolynomial (Fin 2) K
  | .const c => (MvPolynomial.C c, 1)
  | .varX => (MvPolynomial.X 0, 1)
  | .varY => (MvPolynomial.X 1, 1)
  | .add l r => let (p₁, q₁) := l.toRat; let (p₂, q₂) := r.toRat; (p₁ * q₂ + p₂ * q₁, q₁ * q₂)
  | .sub l r => let (p₁, q₁) := l.toRat; let (p₂, q₂) := r.toRat; (p₁ * q₂ - p₂ * q₁, q₁ * q₂)
  | .mul l r => let (p₁, q₁) := l.toRat; let (p₂, q₂) := r.toRat; (p₁ * p₂, q₁ * q₂)
  | .div l r => let (p₁, q₁) := l.toRat; let (p₂, q₂) := r.toRat; (p₁ * q₂, q₁ * p₂)

theorem RatArithCircuitG.maxDegree_le_two_pow_depth (C : RatArithCircuitG K) :
    max C.toRat.1.totalDegree C.toRat.2.totalDegree ≤ 2 ^ C.depth := by
  induction C with
  | const c => simp [toRat, depth]
  | varX => simp [toRat, depth]
  | varY => simp [toRat, depth]
  | add l r ihl ihr =>
    dsimp only [toRat, depth]
    have hl : max l.toRat.1.totalDegree l.toRat.2.totalDegree ≤ 2 ^ max l.depth r.depth :=
      le_trans ihl (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
    have hr : max r.toRat.1.totalDegree r.toRat.2.totalDegree ≤ 2 ^ max l.depth r.depth :=
      le_trans ihr (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
    have hpow : 2 ^ (max l.depth r.depth + 1) = 2 ^ max l.depth r.depth + 2 ^ max l.depth r.depth := by
      rw [pow_succ]; omega
    rw [hpow]
    refine max_le ?_ ?_
    · refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
      · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by omega)
      · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by omega)
    · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by omega)
  | sub l r ihl ihr =>
    dsimp only [toRat, depth]
    have hl : max l.toRat.1.totalDegree l.toRat.2.totalDegree ≤ 2 ^ max l.depth r.depth :=
      le_trans ihl (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
    have hr : max r.toRat.1.totalDegree r.toRat.2.totalDegree ≤ 2 ^ max l.depth r.depth :=
      le_trans ihr (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
    have hpow : 2 ^ (max l.depth r.depth + 1) = 2 ^ max l.depth r.depth + 2 ^ max l.depth r.depth := by
      rw [pow_succ]; omega
    rw [hpow]
    refine max_le ?_ ?_
    · refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le ?_ ?_)
      · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by omega)
      · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by omega)
    · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by omega)
  | mul l r ihl ihr =>
    dsimp only [toRat, depth]
    have hl : max l.toRat.1.totalDegree l.toRat.2.totalDegree ≤ 2 ^ max l.depth r.depth :=
      le_trans ihl (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
    have hr : max r.toRat.1.totalDegree r.toRat.2.totalDegree ≤ 2 ^ max l.depth r.depth :=
      le_trans ihr (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
    have hpow : 2 ^ (max l.depth r.depth + 1) = 2 ^ max l.depth r.depth + 2 ^ max l.depth r.depth := by
      rw [pow_succ]; omega
    rw [hpow]
    exact max_le (le_trans (MvPolynomial.totalDegree_mul _ _) (by omega))
      (le_trans (MvPolynomial.totalDegree_mul _ _) (by omega))
  | div l r ihl ihr =>
    dsimp only [toRat, depth]
    have hl : max l.toRat.1.totalDegree l.toRat.2.totalDegree ≤ 2 ^ max l.depth r.depth :=
      le_trans ihl (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
    have hr : max r.toRat.1.totalDegree r.toRat.2.totalDegree ≤ 2 ^ max l.depth r.depth :=
      le_trans ihr (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
    have hpow : 2 ^ (max l.depth r.depth + 1) = 2 ^ max l.depth r.depth + 2 ^ max l.depth r.depth := by
      rw [pow_succ]; omega
    rw [hpow]
    exact max_le (le_trans (MvPolynomial.totalDegree_mul _ _) (by omega))
      (le_trans (MvPolynomial.totalDegree_mul _ _) (by omega))

theorem RatArithCircuitG.evalOpt_eq_div [DecidableEq K] (C : RatArithCircuitG K) (x y val : K)
    (h : C.evalOpt x y = some val) :
    MvPolynomial.eval ![x, y] C.toRat.2 ≠ 0 ∧
    MvPolynomial.eval ![x, y] C.toRat.1 / MvPolynomial.eval ![x, y] C.toRat.2 = val := by
  induction C generalizing val with
  | const c => simp only [evalOpt, Option.some.injEq] at h; subst h; simp [toRat]
  | varX => simp only [evalOpt, Option.some.injEq] at h; subst h; simp [toRat]
  | varY => simp only [evalOpt, Option.some.injEq] at h; subst h; simp [toRat]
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
      intro hp0; rw [hp0, zero_div] at hdiv2; exact hb0 hdiv2.symm
    simp only [toRat, map_mul]
    refine ⟨mul_ne_zero hq1 hp2_ne, ?_⟩
    rw [← hdiv1, ← hdiv2]; field_simp [hq1, hq2, hp2_ne]

def RatMatchesAtG (ptX ptY : ℕ → K) (P Q : MvPolynomial (Fin 2) K) (k : ℕ) : Prop :=
  MvPolynomial.eval ![ptX k, ptY k] Q ≠ 0 ∧
  MvPolynomial.eval ![ptX k, ptY k] P / MvPolynomial.eval ![ptX k, ptY k] Q = (k : K)

theorem RatArithCircuitG.filter_card_le_evalOpt [DecidableEq K] (C : RatArithCircuitG K)
    (N : ℕ) (ptX ptY : ℕ → K) :
    (open Classical in
      ((Finset.Icc 1 (N - 1)).filter fun k =>
        ¬ RatMatchesAtG ptX ptY C.toRat.1 C.toRat.2 k).card) ≤
    (open Classical in
      ((Finset.Icc 1 (N - 1)).filter fun k =>
        C.evalOpt (ptX k) (ptY k) ≠ some (k : K)).card) := by
  classical
  apply Finset.card_le_card
  intro k hk
  rw [Finset.mem_filter] at hk ⊢
  exact ⟨hk.1, fun heq => hk.2 (C.evalOpt_eq_div (ptX k) (ptY k) (k : K) heq)⟩

theorem RatArithCircuitG.depth_ge_of_deg_gt (C : RatArithCircuitG K) {m : ℕ}
    (hgt : 2 ^ m < max C.toRat.1.totalDegree C.toRat.2.totalDegree) :
    m + 1 ≤ C.depth := by
  have hle := C.maxDegree_le_two_pow_depth
  by_contra hlt
  push Not at hlt
  have hpow : 2 ^ C.depth ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
  omega

end GenericField

/-! ## Section 3: Literal `NIST P-521` Instantiation (`516` Exact / `513` Partial Depth Floors) -/

/-- Specialization of `RatArithCircuitG` to literal `𝔽_{p521}`. -/
abbrev P521RatArithCircuit := RatArithCircuitG (ZMod p521_p)

/-- A rational function `(P, Q)` over `𝔽_{p521}[X, Y]` matches `NIST P-521` ECDLP at scalar `k`. -/
abbrev P521RatMatchesAt (P Q : MvPolynomial (Fin 2) (ZMod p521_p)) (k : ℕ) : Prop :=
  RatMatchesAtG pt521X pt521Y P Q k

private theorem p521_two_ne_zero : (2 : ZMod p521_p) ≠ 0 := by decide

private theorem p521_double_poly_eval {k : ℕ} (hk1 : 1 ≤ k) (h2kn : 2 * k < p521_n) :
    pt521X (2 * k) =
      (fPolyG (p521_b : ZMod p521_p)).eval (pt521X k) /
        (gPolyG (p521_b : ZMod p521_p)).eval (pt521X k) ∧
    pt521Y (2 * k) =
      pt521Y k * ((uPolyG (p521_b : ZMod p521_p)).eval (pt521X k) /
        (vPolyG (p521_b : ZMod p521_p)).eval (pt521X k)) := by
  have hdbl := pt521_double hk1 h2kn
  rw [eval_fPolyG, eval_gPolyG, eval_uPolyG, eval_vPolyG]
  exact hdbl

/-- **Master Rational-Function Scrambling Bound on Literal `NIST P-521`:** -/
theorem p521_rat_degree_of_goodSet (P Q : MvPolynomial (Fin 2) (ZMod p521_p))
    (T : Finset ℕ) (hT_sub : T ⊆ Finset.Icc 1 ((p521_n - 1) / 2))
    (hmatch : ∀ k ∈ T, P521RatMatchesAt P Q k ∧ P521RatMatchesAt P Q (p521_n - k) ∧
      P521RatMatchesAt P Q (2 * k) ∧
      MvPolynomial.eval ![pt521X (p521_n - 2 * k), pt521Y (p521_n - 2 * k)] Q ≠ 0) :
    T.card ≤ 30 * max P.totalDegree Q.totalDegree + 45 :=
  shortWeierstrass_aNeg3_rat_degree_of_goodSet
    (p521_b : ZMod p521_p) p521_n p521_two_ne_zero (by decide) p521_n_ne_zero_mod_p
    pt521X pt521Y
    (fun hk1 hkn => let ⟨_, _, hy, hcurve⟩ := pt521_spec hk1 hkn; ⟨hy, hcurve⟩)
    (fun hk1 hkn => pt521_neg hk1 hkn)
    (fun hk1 h2kn => p521_double_poly_eval hk1 h2kn)
    pt521X_injOn_half P Q T hT_sub hmatch

/-- **Unconditional Exact Rational-Function Degree Floor on Literal `NIST P-521`:** -/
theorem p521_exact_rat_degree_ge (P Q : MvPolynomial (Fin 2) (ZMod p521_p))
    (hPQ : ∀ k : ℕ, 1 ≤ k → k < p521_n → P521RatMatchesAt P Q k) :
    p521_n ≤ 60 * max P.totalDegree Q.totalDegree + 91 := by
  have hn_odd : p521_n % 2 = 1 := by decide
  let T := Finset.Icc 1 ((p521_n - 1) / 2)
  have hT_card : T.card = (p521_n - 1) / 2 := by simp [T, Nat.card_Icc]
  have hmatch : ∀ k ∈ T, P521RatMatchesAt P Q k ∧ P521RatMatchesAt P Q (p521_n - k) ∧
      P521RatMatchesAt P Q (2 * k) ∧
      MvPolynomial.eval ![pt521X (p521_n - 2 * k), pt521Y (p521_n - 2 * k)] Q ≠ 0 := by
    intro k hk
    have hk_icc := Finset.mem_Icc.mp hk
    exact ⟨hPQ k hk_icc.1 (by omega),
           hPQ (p521_n - k) (by omega) (by omega),
           hPQ (2 * k) (by omega) (by omega),
           (hPQ (p521_n - 2 * k) (by omega) (by omega)).1⟩
  have hdeg := p521_rat_degree_of_goodSet P Q T (Finset.Subset.refl T) hmatch
  omega

theorem p521_exact_rat_degree_gt_2pow515 (P Q : MvPolynomial (Fin 2) (ZMod p521_p))
    (hPQ : ∀ k : ℕ, 1 ≤ k → k < p521_n → P521RatMatchesAt P Q k) :
    2 ^ 515 < max P.totalDegree Q.totalDegree := by
  have h := p521_exact_rat_degree_ge P Q hPQ
  have hbound : 60 * 2 ^ 515 + 91 < p521_n := by unfold p521_n; norm_num
  omega

/-- **Unconditional Partial (`9/10`-Approximate) Rational-Function Degree Floor on Literal `NIST P-521`:** -/
theorem p521_partial_rat_degree_ge (P Q : MvPolynomial (Fin 2) (ZMod p521_p))
    (happrox : 10 * (open Classical in
      ((Finset.Icc 1 (p521_n - 1)).filter fun k => ¬ P521RatMatchesAt P Q k).card) ≤ p521_n - 1) :
    p521_n ≤ 300 * max P.totalDegree Q.totalDegree + 455 := by
  classical
  have hn_odd : p521_n % 2 = 1 := by decide
  let half := Finset.Icc 1 ((p521_n - 1) / 2)
  let full := Finset.Icc 1 (p521_n - 1)
  let bad := full.filter fun k => ¬ P521RatMatchesAt P Q k
  let bad1 := half.filter fun k => ¬ P521RatMatchesAt P Q k
  let bad2 := half.filter fun k => ¬ P521RatMatchesAt P Q (p521_n - k)
  let bad3 := half.filter fun k => ¬ P521RatMatchesAt P Q (2 * k)
  let bad4 := half.filter fun k => ¬ P521RatMatchesAt P Q (p521_n - 2 * k)
  let T := half \ (bad1 ∪ bad2 ∪ bad3 ∪ bad4)
  have hhalf_card : half.card = (p521_n - 1) / 2 := by simp [half, Nat.card_Icc]
  have hbad1_le : bad1.card ≤ bad.card := Finset.card_le_card (by
    intro k hk
    simp only [bad1, bad, half, full, Finset.mem_filter, Finset.mem_Icc] at hk ⊢
    exact ⟨⟨hk.1.1, by omega⟩, hk.2⟩)
  have hbad2_le : bad2.card ≤ bad.card := by
    have hinj : Set.InjOn (fun k => p521_n - k) (bad2 : Set ℕ) := by
      intro a ha b hb hab; dsimp only at hab
      simp only [Finset.mem_coe, bad2, half, Finset.mem_filter, Finset.mem_Icc] at ha hb; omega
    have hsub : bad2.image (fun k => p521_n - k) ⊆ bad := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
      simp only [bad2, half, Finset.mem_filter, Finset.mem_Icc] at hk
      simp only [bad, full, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, hk.2⟩
    calc bad2.card = (bad2.image (fun k => p521_n - k)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ bad.card := Finset.card_le_card hsub
  have hbad3_le : bad3.card ≤ bad.card := by
    have hinj : Set.InjOn (fun k => 2 * k) (bad3 : Set ℕ) := by
      intro a _ b _ hab; dsimp only at hab; omega
    have hsub : bad3.image (fun k => 2 * k) ⊆ bad := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
      simp only [bad3, half, Finset.mem_filter, Finset.mem_Icc] at hk
      simp only [bad, full, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, hk.2⟩
    calc bad3.card = (bad3.image (fun k => 2 * k)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ bad.card := Finset.card_le_card hsub
  have hbad4_le : bad4.card ≤ bad.card := by
    have hinj : Set.InjOn (fun k => p521_n - 2 * k) (bad4 : Set ℕ) := by
      intro a ha b hb hab; dsimp only at hab
      simp only [Finset.mem_coe, bad4, half, Finset.mem_filter, Finset.mem_Icc] at ha hb; omega
    have hsub : bad4.image (fun k => p521_n - 2 * k) ⊆ bad := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
      simp only [bad4, half, Finset.mem_filter, Finset.mem_Icc] at hk
      simp only [bad, full, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, hk.2⟩
    calc bad4.card = (bad4.image (fun k => p521_n - 2 * k)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ bad.card := Finset.card_le_card hsub
  have hunion : (bad1 ∪ bad2 ∪ bad3 ∪ bad4).card ≤ 4 * bad.card := by
    have h12 := Finset.card_union_le bad1 bad2
    have h123 := Finset.card_union_le (bad1 ∪ bad2) bad3
    have h1234 := Finset.card_union_le (bad1 ∪ bad2 ∪ bad3) bad4
    omega
  have hT_card : half.card - (bad1 ∪ bad2 ∪ bad3 ∪ bad4).card ≤ T.card := Finset.le_card_sdiff _ _
  have hmatch : ∀ k ∈ T, P521RatMatchesAt P Q k ∧ P521RatMatchesAt P Q (p521_n - k) ∧
      P521RatMatchesAt P Q (2 * k) ∧
      MvPolynomial.eval ![pt521X (p521_n - 2 * k), pt521Y (p521_n - 2 * k)] Q ≠ 0 := by
    intro k hk
    simp only [T, bad1, bad2, bad3, bad4, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter] at hk
    rcases hk with ⟨hk_half, hnot⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_contra h; exact hnot (Or.inl (Or.inl (Or.inl ⟨hk_half, h⟩)))
    · by_contra h; exact hnot (Or.inl (Or.inl (Or.inr ⟨hk_half, h⟩)))
    · by_contra h; exact hnot (Or.inl (Or.inr ⟨hk_half, h⟩))
    · have h4 : P521RatMatchesAt P Q (p521_n - 2 * k) := by
        by_contra h; exact hnot (Or.inr ⟨hk_half, h⟩)
      exact h4.1
  have hdeg := p521_rat_degree_of_goodSet P Q T Finset.sdiff_subset hmatch
  have hbad_le : 10 * bad.card ≤ p521_n - 1 := by simpa only [bad, full] using happrox
  omega

theorem p521_partial_rat_degree_gt_2pow512 (P Q : MvPolynomial (Fin 2) (ZMod p521_p))
    (happrox : 10 * (open Classical in
      ((Finset.Icc 1 (p521_n - 1)).filter fun k => ¬ P521RatMatchesAt P Q k).card) ≤ p521_n - 1) :
    2 ^ 512 < max P.totalDegree Q.totalDegree := by
  have h := p521_partial_rat_degree_ge P Q happrox
  have hbound : 300 * 2 ^ 512 + 455 < p521_n := by unfold p521_n; norm_num
  omega

/-- **HEADLINE — Unconditional Arithmetic-With-Division Depth Floor on Literal `NIST P-521` (Exact):**
Every fan-in-2 arithmetic circuit over `𝔽_{p521}` with unrestricted division (`/`) gates computing
exact `NIST P-521` ECDLP requires **`516 ≤ C.depth`**. -/
theorem p521_exact_rat_arith_depth_ge_516 (C : P521RatArithCircuit)
    (hC : ∀ k : ℕ, 1 ≤ k → k < p521_n → C.evalOpt (pt521X k) (pt521Y k) = some (k : ZMod p521_p)) :
    516 ≤ C.depth :=
  C.depth_ge_of_deg_gt <|
    p521_exact_rat_degree_gt_2pow515 C.toRat.1 C.toRat.2 fun k hk1 hkn =>
      C.evalOpt_eq_div (pt521X k) (pt521Y k) (k : ZMod p521_p) (hC k hk1 hkn)

/-- **HEADLINE — Unconditional Arithmetic-With-Division Depth Floor (`9/10`-Approximate):**
Even allowing errors or division-by-zero on up to `1/10` of nonzero points of `NIST P-521`,
any `P521RatArithCircuit` requires **`513 ≤ C.depth`**. -/
theorem p521_partial_rat_arith_depth_ge_513 (C : P521RatArithCircuit)
    (happrox : 10 * (open Classical in
      ((Finset.Icc 1 (p521_n - 1)).filter fun k =>
        C.evalOpt (pt521X k) (pt521Y k) ≠ some (k : ZMod p521_p)).card) ≤ p521_n - 1) :
    513 ≤ C.depth :=
  C.depth_ge_of_deg_gt <|
    p521_partial_rat_degree_gt_2pow512 C.toRat.1 C.toRat.2 <|
      Nat.le_trans (Nat.mul_le_mul_left 10 (C.filter_card_le_evalOpt p521_n pt521X pt521Y)) happrox

end RhoFloor.P521RationalAndDivisionGateFloor
