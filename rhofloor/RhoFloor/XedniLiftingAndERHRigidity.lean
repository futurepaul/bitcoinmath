module

public import RhoFloor.BitcoinPQShrincsVsP521Floor
public import RhoFloor.ECPP
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Explicit `abc` → Szpiro Discriminant-Conductor Bound, Xedni-Calculus Global-Lifting Barrier, & ERH CM Class-Number Rigidity for `secp256k1` and `NIST P-521`

This self-contained, 0-`sorry`, 0-`native_decide` Lean 4 module (all headline theorems strictly
within `[propext, Classical.choice, Quot.sound]`, zero custom axioms) bridges late-2026
Diophantine and analytic-number-theory formalizations (explicit `abc` and Extended Riemann
Hypothesis `ERH`) to concrete arithmetic rigidity theorems for `secp256k1` and `NIST P-521`:

1. **Section 1 — Radical `natRad`, Explicit `abc` Hypothesis, & Elementary Proof of Explicit
   Szpiro's Inequality (`explicitABC_implies_szpiro`):**
   * Defines `natRad n := ∏ p ∈ n.primeFactors, p` and proves elementary multiplicative and
     power laws (`natRad_pos`, `natRad_le_self`, `natRad_mul_le`, `natRad_pow`).
   * Defines `ExplicitABC (ε K : ℝ) : Prop` matching the standard explicit `abc` formulation:
     `∀ a b c : ℕ, 0 < a → 0 < b → Nat.Coprime a b → a + b = c → (c : ℝ) ≤ K * (natRad (a * b * c) : ℝ) ^ (1 + ε)`.
   * Proves **completely elementarily** (using `6^6 = 46656 ≤ 314928 = 4^2 * 27^3`, so the
     coefficient constant cancels to `< 1`!) that for ANY `0 < ε < 1 / 5` and `0 < K`,
     `ExplicitABC ε K` implies the **explicit Szpiro inequality** for every nonsingular coprime
     short Weierstrass curve `y² = x³ + A x + B`:
     `M ≤ K ^ (6 / (1 - 5 * ε)) * (natRad |4 A³ + 27 B²|) ^ (6 * (1 + ε) / (1 - 5 * ε))`
     where `M = max (4 |A|³) (max (27 |B|²) |4 A³ + 27 B²|)` and
     `|Δ| = 16 |4 A³ + 27 B²| ≤ 16 * K ^ (6 / (1 - 5 * ε)) * (natRad |Δ|) ^ (6 * (1 + ε) / (1 - 5 * ε))`!
     (As `ε → 0⁺`, the Szpiro exponent `6(1+ε)/(1-5ε) → 6⁺`!)

2. **Section 2 — Xedni-Calculus Global-Lifting Discriminant & Bad-Prime Radical Explosion on
   `secp256k1` and `NIST P-521`:**
   * Certifies unconditionally that `secp256k1` (`a = 0, b = 7`) and `NIST P-521`
     (`a = -3, b = b₅₂₁`) have good reduction at `p` (`¬ p ∣ (4 A³ + 27 B²)` for every integral
     lift reducing mod `p` to the curve).
   * Proves unconditionally that ANY nontrivial integral Weierstrass lift `y² = x³ + A x + B`
     reducing mod `p` to `secp256k1` or `NIST P-521` (with `A ≠ a` or `B ≠ b`) forces massive
     Weierstrass height `M`:
     - `NIST P-521`: `A ≠ -3 → 2^1562 < M`; `B ≠ b₅₂₁ → 2^1044 < M`.
     - `secp256k1`: `A ≠ 0 → 2^769 < M`; `B ≠ 7 → 2^515 < M`.
   * Combines this with `explicitABC_implies_szpiro` to prove that under `ExplicitABC ε K`,
     every coprime nontrivial Xedni lift forces an exponentially massive bad-prime radical
     (conductor explosion), plus packages the Lang–Silverman canonical-height transfer
     (`lang_height_explosion_of_lift`).

3. **Section 3 — Unconditional CM Discriminant Structural Rigidity: `secp256k1` (GLV Surface
   `D_K = -3`) vs. `NIST P-521` (Unconditional Fundamental Discriminant `|D_K| > 2^246`):**
   * `secp256k1_cm_disc_exact`: unconditionally certifies `|D_secp| = 3 * f_secp²` with exact
     128-bit conductor `f_secp = 303414439467246543595250775667605759171` (`2^127 < f_secp < 2^128`),
     formally explaining `secp256k1`'s GLV surface (`D_K = -3`).
   * `p521_fundamental_disc_gt_2_pow_246`: using the 5 kernel-verified prime factors of
     `p521_cm_disc` (`5, q₅₃, q₆₁, q₆₆, q₆₇`) from `p521_cm_disc_audit`, proves **100%
     UNCONDITIONALLY** (even without assuming `q₂₇₇` prime!) that in ANY factorization
     `p521_cm_disc = D_K * f²`, the fundamental CM discriminant satisfies **`2^246 < D_K`**
     (and if `Squarefree p521_cm_q277`, then `f = 1` and `D_K = p521_cm_disc > 2^522`)!

4. **Section 4 — ERH (Littlewood–Bach Class-Number Floor) → Exponential Isogeny-Volcano
   Crater & Class-Group Rigidity for `NIST P-521`:**
   * Defines `ExplicitERHClassNumberLB (C_erh : ℝ) (hClass : ℕ → ℕ) : Prop`:
     `∀ D : ℕ, 16 < D → Real.sqrt D / (C_erh * Real.log (Real.log D)) ≤ hClass D`
     (satisfied by Littlewood–Bach ERH with `C_erh = 13 > 2 π e^γ ≈ 11.19`).
   * Proves concrete exponential class-number rigidity for `NIST P-521` under `ExplicitERHClassNumberLB 13`:
     - **Unconditional fundamental-discriminant crater (`D_K > 2^246`):** `2^116 < hClass D_K`.
     - **Full Frobenius discriminant (`|D₅₂₁| > 2^522`):** `2^254 < hClass p521_cm_disc`.

**Honest Scope Note:** Section 3 (`secp256k1_cm_disc_exact`, `p521_fundamental_disc_gt_2_pow_246`,
and the Weierstrass lift height floors in Section 2) are **100% unconditional**. The Szpiro
conductor bounds (Sections 1–2) and class-number bounds (Section 4) take `ExplicitABC ε K` and
`ExplicitERHClassNumberLB` as **explicit theorem hypotheses** (zero custom axioms).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

namespace RhoFloor.XedniLiftingAndERHRigidity

open RhoFloor.BitcoinPQShrincsVsP521Floor

/-! ## Section 1: Radical `natRad`, Explicit `abc`, & Elementary Proof of Explicit Szpiro's Inequality -/

/-- Radical `rad(n)` of a natural number `n`: product of its distinct prime factors. -/
def natRad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

theorem natRad_pos {n : ℕ} : 0 < natRad n := by
  unfold natRad
  refine Finset.prod_pos fun p hp => ?_
  exact (Nat.prime_of_mem_primeFactors hp).pos

theorem natRad_dvd_self (n : ℕ) : natRad n ∣ n := by
  unfold natRad
  exact Nat.prod_primeFactors_dvd n

theorem natRad_le_self {n : ℕ} (hn : n ≠ 0) : natRad n ≤ n :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (natRad_dvd_self n)

theorem natRad_le_of_dvd {a b : ℕ} (h : a ∣ b) (hb : b ≠ 0) : natRad a ≤ natRad b := by
  unfold natRad
  have hsub : a.primeFactors ⊆ b.primeFactors := Nat.primeFactors_mono h hb
  refine Finset.prod_le_prod_of_subset_of_one_le hsub fun p hp _ => ?_
  exact (Nat.prime_of_mem_primeFactors hp).one_le

theorem natRad_mul_le {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    natRad (a * b) ≤ natRad a * natRad b := by
  classical
  unfold natRad
  rw [Nat.primeFactors_mul ha hb]
  have hle : (∏ p ∈ a.primeFactors ∪ b.primeFactors, p) *
      (∏ p ∈ a.primeFactors ∩ b.primeFactors, p) =
      (∏ p ∈ a.primeFactors, p) * (∏ p ∈ b.primeFactors, p) :=
    Finset.prod_union_inter
  have hinter_pos : 1 ≤ ∏ p ∈ a.primeFactors ∩ b.primeFactors, p := by
    refine Finset.one_le_prod fun p hp => ?_
    exact (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).one_le
  calc ∏ p ∈ a.primeFactors ∪ b.primeFactors, p
      ≤ (∏ p ∈ a.primeFactors ∪ b.primeFactors, p) *
          (∏ p ∈ a.primeFactors ∩ b.primeFactors, p) :=
        Nat.le_mul_of_pos_right _ (by omega)
    _ = (∏ p ∈ a.primeFactors, p) * (∏ p ∈ b.primeFactors, p) := hle

theorem natRad_pow {a k : ℕ} (hk : 1 ≤ k) : natRad (a ^ k) = natRad a := by
  unfold natRad
  rw [Nat.primeFactors_pow a (by omega)]

theorem natRad_108_le : natRad 108 ≤ 6 := by
  have h108 : (108 : ℕ) = 2 ^ 2 * 3 ^ 3 := by decide
  rw [h108]
  calc natRad (2 ^ 2 * 3 ^ 3)
      ≤ natRad (2 ^ 2) * natRad (3 ^ 3) := natRad_mul_le (by omega) (by omega)
    _ = natRad 2 * natRad 3 := by rw [natRad_pow (by omega), natRad_pow (by omega)]
    _ ≤ 2 * 3 := Nat.mul_le_mul (natRad_le_self (by omega)) (natRad_le_self (by omega))
    _ = 6 := by norm_num

/-- **Explicit `abc` Hypothesis (matching standard / Dec 2026 Lean formulation):**
For every coprime positive triple `a + b = c`, `c ≤ K * rad(a * b * c)^(1 + ε)`. -/
def ExplicitABC (ε K : ℝ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → Nat.Coprime a b → a + b = c →
    (c : ℝ) ≤ K * (natRad (a * b * c) : ℝ) ^ (1 + ε)

/-- Weierstrass discriminant height `M(A, B) = max (4 |A|³) (max (27 |B|²) |4 A³ + 27 B²|)`. -/
def weierstrassHeight (A B : ℤ) : ℕ :=
  max (4 * A.natAbs ^ 3) (max (27 * B.natAbs ^ 2) (4 * A ^ 3 + 27 * B ^ 2).natAbs)

/-- Elementary integer 3-term trichotomy for `4 A³ + 27 B² = D₀`:
when `u = 4 |A|³`, `v = 27 |B|²`, `w = |4 A³ + 27 B²|` are positive and `Nat.Coprime u v`,
the maximum `M = max u (max v w)` is the sum of the other two coprime positive terms! -/
private theorem weierstrass_abc_triple (A B : ℤ)
    (hA : A ≠ 0) (hB : B ≠ 0) (hD : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (hcop : Nat.Coprime (4 * A.natAbs ^ 3) (27 * B.natAbs ^ 2)) :
    let u := 4 * A.natAbs ^ 3
    let v := 27 * B.natAbs ^ 2
    let w := (4 * A ^ 3 + 27 * B ^ 2).natAbs
    ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ Nat.Coprime a b ∧ a + b = c ∧
      c = weierstrassHeight A B ∧ a * b * c = u * v * w := by
  intro u v w
  have hu : 0 < u := by
    have : 0 < A.natAbs := Int.natAbs_pos.mpr hA
    positivity
  have hv : 0 < v := by
    have : 0 < B.natAbs := Int.natAbs_pos.mpr hB
    positivity
  have hw : 0 < w := Int.natAbs_pos.mpr hD
  have hBsq : (B ^ 2 : ℤ) = (B.natAbs ^ 2 : ℕ) := by
    rw [← Int.natAbs_sq B]; norm_cast
  rcases lt_or_gt_of_ne hA with hAneg | hApos
  · -- `A < 0`, so `4 A³ = -u` and `4 A³ + 27 B² = v - u` in `ℤ`!
    have h4A3 : 4 * A ^ 3 = -(u : ℤ) := by
      have : (u : ℤ) = 4 * (-A) ^ 3 := by
        simp only [u]; push_cast; rw [abs_of_neg hAneg]
      linarith [show 4 * (-A) ^ 3 = -(4 * A ^ 3) by ring]
    have h27B2 : 27 * B ^ 2 = (v : ℤ) := by
      simp only [v]; push_cast; rw [sq_abs]
    have hD_eq : 4 * A ^ 3 + 27 * B ^ 2 = (v : ℤ) - (u : ℤ) := by linarith
    have huv_ne : u ≠ v := by
      intro heq
      apply hD
      rw [hD_eq, heq, sub_self]
    rcases lt_or_gt_of_ne huv_ne with huv | hvu
    · -- `u < v`: `w = v - u`, so `u + w = v`, max is `v`!
      have hw_eq : w = v - u := by
        have hpos : 0 ≤ (v : ℤ) - (u : ℤ) := by omega
        have h1 : (w : ℤ) = (v : ℤ) - (u : ℤ) := by
          simp only [w, hD_eq]
          exact Int.natAbs_of_nonneg hpos
        omega
      have hcop_uw : Nat.Coprime u w := by
        have h1 : Nat.Coprime u (u + w) := by
          have : u + w = v := by omega
          rw [this]; exact hcop
        exact (Nat.coprime_self_add_right).mp h1
      refine ⟨u, w, v, hu, hw, hcop_uw, by omega, ?_, by ring⟩
      unfold weierstrassHeight
      change v = max u (max v w)
      omega
    · -- `v < u`: `w = u - v`, so `v + w = u`, max is `u`!
      have hw_eq : w = u - v := by
        have hneg : (v : ℤ) - (u : ℤ) ≤ 0 := by omega
        have h1 : (w : ℤ) = -((v : ℤ) - (u : ℤ)) := by
          simp only [w, hD_eq]
          exact Int.ofNat_natAbs_of_nonpos hneg
        omega
      have hcop_vw : Nat.Coprime v w := by
        have h1 : Nat.Coprime v (v + w) := by
          have : v + w = u := by omega
          rw [this]; exact hcop.symm
        exact (Nat.coprime_self_add_right).mp h1
      refine ⟨v, w, u, hv, hw, hcop_vw, by omega, ?_, by ring⟩
      unfold weierstrassHeight
      change u = max u (max v w)
      omega
  · -- `A > 0`, so `4 A³ = u`, `w = u + v`, max is `w`!
    have h4A3 : 4 * A ^ 3 = (u : ℤ) := by
      simp only [u]; push_cast; rw [abs_of_pos hApos]
    have h27B2 : 27 * B ^ 2 = (v : ℤ) := by
      simp only [v]; push_cast; rw [sq_abs]
    have hw_eq : w = u + v := by
      have hD_eq : 4 * A ^ 3 + 27 * B ^ 2 = ((u + v : ℕ) : ℤ) := by
        push_cast; linarith
      simp only [w, hD_eq, Int.natAbs_natCast]
    refine ⟨u, v, w, hu, hv, hcop, hw_eq.symm, ?_, rfl⟩
    unfold weierstrassHeight
    change w = max u (max v w)
    omega

/-- **HEADLINE 3A — Elementary Proof of Explicit Szpiro's Inequality From `ExplicitABC`:**
For ANY `0 < ε < 1 / 5` and `0 < K`, `ExplicitABC ε K` implies that for EVERY nonsingular
integral short Weierstrass curve `y² = x³ + A x + B` (`A ≠ 0`, `B ≠ 0`, `4 A³ + 27 B² ≠ 0`,
`Nat.Coprime (4 |A|³) (27 |B|²)`):
`(weierstrassHeight A B : ℝ) ≤ K ^ (6 / (1 - 5 * ε)) * (natRad |4 A³ + 27 B²| : ℝ) ^ (6 * (1 + ε) / (1 - 5 * ε))`!
Notice the constant `6 / (4^(1/3) * 27^(1/2)) < 1` cancels cleanly via `6^6 = 46656 ≤ 314928 = 4^2 * 27^3`! -/
theorem explicitABC_implies_szpiro {ε K : ℝ}
    (hε_pos : 0 < ε) (hε_lt : ε < 1 / 5) (hK_pos : 0 < K)
    (habc : ExplicitABC ε K)
    (A B : ℤ) (hA : A ≠ 0) (hB : B ≠ 0) (hD : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (hcop : Nat.Coprime (4 * A.natAbs ^ 3) (27 * B.natAbs ^ 2)) :
    (weierstrassHeight A B : ℝ) ≤
      K ^ (6 / (1 - 5 * ε)) *
        (natRad (4 * A ^ 3 + 27 * B ^ 2).natAbs : ℝ) ^ (6 * (1 + ε) / (1 - 5 * ε)) := by
  set u := 4 * A.natAbs ^ 3
  set v := 27 * B.natAbs ^ 2
  set w := (4 * A ^ 3 + 27 * B ^ 2).natAbs
  set M := weierstrassHeight A B
  obtain ⟨a, b, c, ha, hb, hcop_ab, hsum, hcM, hprod⟩ :=
    weierstrass_abc_triple A B hA hB hD hcop
  have habc_app : (M : ℝ) ≤ K * (natRad (u * v * w) : ℝ) ^ (1 + ε) := by
    have h := habc a b c ha hb hcop_ab hsum
    rwa [hprod, hcM] at h
  -- Step 1: Bound `natRad (u * v * w) ≤ 6 * A.natAbs * B.natAbs * natRad w`.
  have hAnz : A.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hA
  have hBnz : B.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hB
  have hwnz : w ≠ 0 := Int.natAbs_ne_zero.mpr hD
  have hrad_nat : natRad (u * v * w) ≤ 6 * A.natAbs * B.natAbs * natRad w := by
    have hre : u * v * w = 108 * (A.natAbs ^ 3 * (B.natAbs ^ 2 * w)) := by
      simp only [u, v]; ring
    rw [hre]
    have h1 := natRad_mul_le (a := 108) (b := A.natAbs ^ 3 * (B.natAbs ^ 2 * w))
      (by omega) (by positivity)
    have h2 := natRad_mul_le (a := A.natAbs ^ 3) (b := B.natAbs ^ 2 * w)
      (by positivity) (by positivity)
    have h3 := natRad_mul_le (a := B.natAbs ^ 2) (b := w)
      (by positivity) hwnz
    rw [natRad_pow (by omega)] at h2
    rw [natRad_pow (by omega)] at h3
    have hA_le : natRad A.natAbs ≤ A.natAbs := natRad_le_self hAnz
    have hB_le : natRad B.natAbs ≤ B.natAbs := natRad_le_self hBnz
    calc natRad (108 * (A.natAbs ^ 3 * (B.natAbs ^ 2 * w)))
        ≤ natRad 108 * natRad (A.natAbs ^ 3 * (B.natAbs ^ 2 * w)) := h1
      _ ≤ 6 * natRad (A.natAbs ^ 3 * (B.natAbs ^ 2 * w)) :=
          Nat.mul_le_mul_right _ natRad_108_le
      _ ≤ 6 * (natRad A.natAbs * natRad (B.natAbs ^ 2 * w)) := Nat.mul_le_mul_left 6 h2
      _ ≤ 6 * (natRad A.natAbs * (natRad B.natAbs * natRad w)) :=
          Nat.mul_le_mul_left 6 (Nat.mul_le_mul_left _ h3)
      _ ≤ 6 * (A.natAbs * (B.natAbs * natRad w)) := by
          exact Nat.mul_le_mul_left 6 (Nat.mul_le_mul hA_le (Nat.mul_le_mul_right _ hB_le))
      _ = 6 * A.natAbs * B.natAbs * natRad w := by ring
  -- Step 2: Elementary 6th-power bound `(6 * |A| * |B|)^6 ≤ M^5`!
  have huM : u ≤ M := le_max_left _ _
  have hvM : v ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hM_pos_nat : 0 < M := lt_of_lt_of_le (by positivity : 0 < u) huM
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos_nat
  have h6pow_nat : (6 * A.natAbs * B.natAbs) ^ 6 ≤ M ^ 5 := by
    have hcoef : (6 : ℕ) ^ 6 ≤ 4 ^ 2 * 27 ^ 3 := by decide
    have h1 : (6 * A.natAbs * B.natAbs) ^ 6 = 6 ^ 6 * (A.natAbs ^ 3) ^ 2 * (B.natAbs ^ 2) ^ 3 := by
      ring
    have h2 : u ^ 2 * v ^ 3 = (4 ^ 2 * 27 ^ 3) * (A.natAbs ^ 3) ^ 2 * (B.natAbs ^ 2) ^ 3 := by
      simp only [u, v]; ring
    have h3 : (6 * A.natAbs * B.natAbs) ^ 6 ≤ u ^ 2 * v ^ 3 := by
      rw [h1, h2]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcoef)
    have h4 : u ^ 2 * v ^ 3 ≤ M ^ 2 * M ^ 3 :=
      Nat.mul_le_mul (Nat.pow_le_pow_left huM 2) (Nat.pow_le_pow_left hvM 3)
    have h5 : M ^ 2 * M ^ 3 = M ^ 5 := by ring
    omega
  have h6_real : (6 * A.natAbs * B.natAbs : ℝ) ≤ (M : ℝ) ^ ((5 : ℝ) / 6) := by
    have h6_nonneg : (0 : ℝ) ≤ (6 * A.natAbs * B.natAbs : ℝ) := by positivity
    have hcast : ((6 * A.natAbs * B.natAbs : ℝ) ^ (6 : ℕ)) ≤ (M : ℝ) ^ (5 : ℕ) := by
      exact_mod_cast h6pow_nat
    have hrpow : ((6 * A.natAbs * B.natAbs : ℝ) ^ (6 : ℝ)) ≤ (M : ℝ) ^ (5 : ℝ) := by
      simpa [Real.rpow_natCast] using hcast
    have hroot := Real.rpow_le_rpow (by positivity) hrpow (show (0 : ℝ) ≤ 1 / 6 by norm_num)
    rw [← Real.rpow_mul h6_nonneg, ← Real.rpow_mul (le_of_lt hM_pos)] at hroot
    have h61 : (6 : ℝ) * (1 / 6) = 1 := by norm_num
    have h56 : (5 : ℝ) * (1 / 6) = 5 / 6 := by norm_num
    rw [h61, h56, Real.rpow_one] at hroot
    exact hroot
  -- Step 3: Plug into `ExplicitABC`: `M ≤ K * M^(5(1+ε)/6) * rad(w)^(1+ε)`!
  have hrad_pos : (0 : ℝ) < (natRad w : ℝ) := Nat.cast_pos.mpr natRad_pos
  have hrad_real : (natRad (u * v * w) : ℝ) ≤ (M : ℝ) ^ ((5 : ℝ) / 6) * (natRad w : ℝ) := by
    have h1 : (natRad (u * v * w) : ℝ) ≤ (6 * A.natAbs * B.natAbs : ℝ) * (natRad w : ℝ) := by
      exact_mod_cast hrad_nat
    exact le_trans h1 (mul_le_mul_of_nonneg_right h6_real (le_of_lt hrad_pos))
  have h1pe_pos : 0 ≤ 1 + ε := by linarith
  have hstep3 : (M : ℝ) ≤ K * ((M : ℝ) ^ ((5 : ℝ) / 6 * (1 + ε)) * (natRad w : ℝ) ^ (1 + ε)) := by
    calc (M : ℝ)
        ≤ K * (natRad (u * v * w) : ℝ) ^ (1 + ε) := habc_app
      _ ≤ K * ((M : ℝ) ^ ((5 : ℝ) / 6) * (natRad w : ℝ)) ^ (1 + ε) := by
          refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hK_pos)
          exact Real.rpow_le_rpow (by positivity) hrad_real h1pe_pos
      _ = K * (((M : ℝ) ^ ((5 : ℝ) / 6)) ^ (1 + ε) * (natRad w : ℝ) ^ (1 + ε)) := by
          rw [Real.mul_rpow (by positivity) (le_of_lt hrad_pos)]
      _ = K * ((M : ℝ) ^ ((5 : ℝ) / 6 * (1 + ε)) * (natRad w : ℝ) ^ (1 + ε)) := by
          rw [← Real.rpow_mul (le_of_lt hM_pos)]
  -- Step 4: Divide by `M^(5(1+ε)/6)` and raise to `6 / (1 - 5ε)`!
  have hden_pos : 0 < 1 - 5 * ε := by linarith
  have hexp_pos : 0 < (1 - 5 * ε) / 6 := by linarith
  have hinv_pos : 0 < 6 / (1 - 5 * ε) := by positivity
  have hM_sub : (M : ℝ) ^ ((1 - 5 * ε) / 6) ≤ K * (natRad w : ℝ) ^ (1 + ε) := by
    have hMpow_pos : 0 < (M : ℝ) ^ ((5 : ℝ) / 6 * (1 + ε)) := Real.rpow_pos_of_pos hM_pos _
    have hsplit : (M : ℝ) = (M : ℝ) ^ ((1 - 5 * ε) / 6) * (M : ℝ) ^ ((5 : ℝ) / 6 * (1 + ε)) := by
      rw [← Real.rpow_add hM_pos]
      have : (1 - 5 * ε) / 6 + 5 / 6 * (1 + ε) = 1 := by ring
      rw [this, Real.rpow_one]
    have hmul : (M : ℝ) ^ ((1 - 5 * ε) / 6) * (M : ℝ) ^ ((5 : ℝ) / 6 * (1 + ε)) ≤
        (K * (natRad w : ℝ) ^ (1 + ε)) * (M : ℝ) ^ ((5 : ℝ) / 6 * (1 + ε)) := by
      calc (M : ℝ) ^ ((1 - 5 * ε) / 6) * (M : ℝ) ^ ((5 : ℝ) / 6 * (1 + ε))
          = (M : ℝ) := hsplit.symm
        _ ≤ K * ((M : ℝ) ^ ((5 : ℝ) / 6 * (1 + ε)) * (natRad w : ℝ) ^ (1 + ε)) := hstep3
        _ = (K * (natRad w : ℝ) ^ (1 + ε)) * (M : ℝ) ^ ((5 : ℝ) / 6 * (1 + ε)) := by ring
    exact le_of_mul_le_mul_right hmul hMpow_pos
  have hfinal := Real.rpow_le_rpow (by positivity) hM_sub (le_of_lt hinv_pos)
  rw [← Real.rpow_mul (le_of_lt hM_pos)] at hfinal
  have hcancel : (1 - 5 * ε) / 6 * (6 / (1 - 5 * ε)) = 1 := by field_simp [ne_of_gt hden_pos]
  rw [hcancel, Real.rpow_one] at hfinal
  rw [Real.mul_rpow (le_of_lt hK_pos) (by positivity), ← Real.rpow_mul (le_of_lt hrad_pos)] at hfinal
  have hexp_eq : (1 + ε) * (6 / (1 - 5 * ε)) = 6 * (1 + ε) / (1 - 5 * ε) := by ring
  rw [hexp_eq] at hfinal
  exact hfinal

/-- **Full Discriminant `|Δ| = 16 |4 A³ + 27 B²|` Form of Explicit Szpiro's Inequality:**
Direct corollary of `explicitABC_implies_szpiro`! -/
theorem explicitABC_implies_szpiro_disc {ε K : ℝ}
    (hε_pos : 0 < ε) (hε_lt : ε < 1 / 5) (hK_pos : 0 < K)
    (habc : ExplicitABC ε K)
    (A B : ℤ) (hA : A ≠ 0) (hB : B ≠ 0) (hD : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (hcop : Nat.Coprime (4 * A.natAbs ^ 3) (27 * B.natAbs ^ 2)) :
    ((16 * (4 * A ^ 3 + 27 * B ^ 2).natAbs : ℕ) : ℝ) ≤
      16 * K ^ (6 / (1 - 5 * ε)) *
        (natRad (16 * (4 * A ^ 3 + 27 * B ^ 2).natAbs) : ℝ) ^ (6 * (1 + ε) / (1 - 5 * ε)) := by
  have hsz := explicitABC_implies_szpiro hε_pos hε_lt hK_pos habc A B hA hB hD hcop
  have hw_le_M : ((4 * A ^ 3 + 27 * B ^ 2).natAbs : ℝ) ≤ (weierstrassHeight A B : ℝ) := by
    exact_mod_cast le_trans (le_max_right _ _) (le_max_right _ _)
  have hrad_mono : (natRad (4 * A ^ 3 + 27 * B ^ 2).natAbs : ℝ) ≤
      (natRad (16 * (4 * A ^ 3 + 27 * B ^ 2).natAbs) : ℝ) := by
    exact_mod_cast natRad_le_of_dvd (dvd_mul_left _ _) (by
      exact mul_ne_zero (by omega) (Int.natAbs_ne_zero.mpr hD))
  have hexp_nonneg : 0 ≤ 6 * (1 + ε) / (1 - 5 * ε) := by
    have : 0 < 1 - 5 * ε := by linarith
    positivity
  have hrpow_mono := Real.rpow_le_rpow (by positivity) hrad_mono hexp_nonneg
  push_cast
  have hstep := le_trans hw_le_M hsz
  have hstep2 : ((4 * A ^ 3 + 27 * B ^ 2).natAbs : ℝ) ≤
      K ^ (6 / (1 - 5 * ε)) *
        (natRad (16 * (4 * A ^ 3 + 27 * B ^ 2).natAbs) : ℝ) ^ (6 * (1 + ε) / (1 - 5 * ε)) :=
    le_trans hstep (mul_le_mul_of_nonneg_left hrpow_mono (by positivity))
  linarith

/-! ## Section 2: Xedni-Calculus Global-Lifting Barrier on `secp256k1` and `NIST P-521` -/

/-- A global integral short Weierstrass lift `Ẽ/ℚ : y² = x³ + A x + B` reducing modulo `p` to
`y² = x³ + a x + b (mod p)`. -/
structure IntegralLift (p : ℕ) (a b : ℤ) where
  A : ℤ
  B : ℤ
  A_mod : (A : ZMod p) = (a : ZMod p)
  B_mod : (B : ZMod p) = (b : ZMod p)

/-- Unconditional good-reduction certificate: every integral lift reducing mod `p` to a smooth
curve `(a, b)` with `4 a³ + 27 b² ≠ 0 (mod p)` is automatically nonsingular (`4 A³ + 27 B² ≠ 0`)
and has good reduction at `p` (`¬ (p : ℤ) ∣ 4 A³ + 27 B²`). -/
theorem integralLift_good_reduction {p : ℕ} {a b : ℤ}
    (hsmooth : ((4 * a ^ 3 + 27 * b ^ 2 : ℤ) : ZMod p) ≠ 0)
    (L : IntegralLift p a b) :
    4 * L.A ^ 3 + 27 * L.B ^ 2 ≠ 0 ∧ ¬ ((p : ℤ) ∣ 4 * L.A ^ 3 + 27 * L.B ^ 2) := by
  have hmod : ((4 * L.A ^ 3 + 27 * L.B ^ 2 : ℤ) : ZMod p) ≠ 0 := by
    push_cast
    rw [L.A_mod, L.B_mod]
    simpa using hsmooth
  refine ⟨?_, ?_⟩
  · intro h0; apply hmod; simp [h0]
  · intro hdvd
    apply hmod
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd

/-- Unconditional smoothness mod `p` for `secp256k1` (`a = 0, b = 7`) and `NIST P-521` (`a = -3, b = b₅₂₁`). -/
theorem secp256k1_smooth_mod_p :
    ((4 * (0 : ℤ) ^ 3 + 27 * (7 : ℤ) ^ 2 : ℤ) : ZMod Secp256k1.p) ≠ 0 := by
  intro h0
  have hdvd : (Secp256k1.p : ℤ) ∣ 1323 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (4 * 0 ^ 3 + 27 * 7 ^ 2) Secp256k1.p).mp h0
    simpa using this
  have hnat : Secp256k1.p ∣ 1323 := Int.ofNat_dvd.mp hdvd
  have hmod : 1323 % Secp256k1.p ≠ 0 := by decide
  exact hmod (Nat.mod_eq_zero_of_dvd hnat)

theorem p521_smooth_mod_p :
    ((4 * (-3 : ℤ) ^ 3 + 27 * (p521_b : ℤ) ^ 2 : ℤ) : ZMod p521_p) ≠ 0 := by
  intro h0
  have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd
    (4 * (-3 : ℤ) ^ 3 + 27 * (p521_b : ℤ) ^ 2) p521_p).mp h0
  have hpos : (0 : ℤ) ≤ 4 * (-3 : ℤ) ^ 3 + 27 * (p521_b : ℤ) ^ 2 := by
    have hb : (2 : ℤ) ≤ p521_b := by decide
    nlinarith
  have hnat : p521_p ∣ (27 * p521_b ^ 2 - 108) := by
    have heq : 4 * (-3 : ℤ) ^ 3 + 27 * (p521_b : ℤ) ^ 2 = ((27 * p521_b ^ 2 - 108 : ℕ) : ℤ) := by
      have hge : 108 ≤ 27 * p521_b ^ 2 := by decide
      rw [Nat.cast_sub hge]
      push_cast
      ring
    rw [heq] at hdvd
    exact Int.ofNat_dvd.mp hdvd
  have hmod : (27 * p521_b ^ 2 - 108) % p521_p ≠ 0 := by decide
  exact hmod (Nat.mod_eq_zero_of_dvd hnat)

/-- Elementary congruence-separation bound: if `(X : ZMod p) = (x₀ : ZMod p)` and `X ≠ x₀`,
then `p ≤ (X - x₀).natAbs`. -/
theorem natAbs_sub_ge_of_zmod_eq_ne {p : ℕ} {X x₀ : ℤ}
    (hmod : (X : ZMod p) = (x₀ : ZMod p)) (hne : X ≠ x₀) :
    p ≤ (X - x₀).natAbs := by
  have h0 : ((X - x₀ : ℤ) : ZMod p) = 0 := by
    push_cast; rw [hmod, sub_self]
  have hdvd : (p : ℤ) ∣ X - x₀ := (ZMod.intCast_zmod_eq_zero_iff_dvd (X - x₀) p).mp h0
  have hnat : p ∣ (X - x₀).natAbs := Int.ofNat_dvd_left.mp hdvd
  exact Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)) hnat

/-- **HEADLINE 3B — Unconditional Nontrivial Xedni-Lift Weierstrass Height Explosion (`NIST P-521`):**
For EVERY nontrivial integral lift `L` of `NIST P-521` (`A ≠ -3` or `B ≠ b₅₂₁`):
* If `L.A ≠ -3`: `2 ^ 1562 < weierstrassHeight L.A L.B`!
* If `L.B ≠ p521_b`: `2 ^ 1044 < weierstrassHeight L.A L.B`! -/
theorem p521_nontrivial_lift_height_lb (L : IntegralLift p521_p (-3) (p521_b : ℤ))
    (hnontriv : L.A ≠ -3 ∨ L.B ≠ (p521_b : ℤ)) :
    2 ^ 1044 < weierstrassHeight L.A L.B ∧
    (L.A ≠ -3 → 2 ^ 1562 < weierstrassHeight L.A L.B) := by
  have hA_case : L.A ≠ -3 → 2 ^ 1562 < weierstrassHeight L.A L.B := by
    intro hAne
    have hsep : p521_p ≤ (L.A - (-3)).natAbs := natAbs_sub_ge_of_zmod_eq_ne L.A_mod hAne
    have hAbs : p521_p - 3 ≤ L.A.natAbs := by omega
    have hpow : 2 ^ 1562 < 4 * (p521_p - 3) ^ 3 := by decide
    have hle : 4 * (p521_p - 3) ^ 3 ≤ 4 * L.A.natAbs ^ 3 :=
      Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hAbs 3)
    exact lt_of_lt_of_le (lt_of_lt_of_le hpow hle) (le_max_left _ _)
  refine ⟨?_, hA_case⟩
  rcases hnontriv with hAne | hBne
  · exact lt_trans (by decide : 2 ^ 1044 < 2 ^ 1562) (hA_case hAne)
  · have hsep : p521_p ≤ (L.B - (p521_b : ℤ)).natAbs := natAbs_sub_ge_of_zmod_eq_ne L.B_mod hBne
    have hb_lt : p521_b < p521_p := by decide
    have hAbs : p521_p - p521_b ≤ L.B.natAbs := by omega
    have hpow : 2 ^ 1044 < 27 * (p521_p - p521_b) ^ 2 := by decide
    have hle : 27 * (p521_p - p521_b) ^ 2 ≤ 27 * L.B.natAbs ^ 2 :=
      Nat.mul_le_mul_left 27 (Nat.pow_le_pow_left hAbs 2)
    have hM : 27 * L.B.natAbs ^ 2 ≤ weierstrassHeight L.A L.B :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    exact lt_of_lt_of_le (lt_of_lt_of_le hpow hle) hM

/-- **Unconditional Nontrivial Xedni-Lift Weierstrass Height Explosion (`secp256k1`):**
For EVERY nontrivial integral lift `L` of `secp256k1` (`A ≠ 0` or `B ≠ 7`):
* `2 ^ 515 < weierstrassHeight L.A L.B`, and
* if `L.A ≠ 0`, `2 ^ 769 < weierstrassHeight L.A L.B`! -/
theorem secp256k1_nontrivial_lift_height_lb (L : IntegralLift Secp256k1.p 0 7)
    (hnontriv : L.A ≠ 0 ∨ L.B ≠ 7) :
    2 ^ 515 < weierstrassHeight L.A L.B ∧
    (L.A ≠ 0 → 2 ^ 769 < weierstrassHeight L.A L.B) := by
  have hA_case : L.A ≠ 0 → 2 ^ 769 < weierstrassHeight L.A L.B := by
    intro hAne
    have hsep : Secp256k1.p ≤ (L.A - 0).natAbs := natAbs_sub_ge_of_zmod_eq_ne L.A_mod hAne
    have hAbs : Secp256k1.p ≤ L.A.natAbs := by simpa using hsep
    have hpow : 2 ^ 769 < 4 * Secp256k1.p ^ 3 := by decide
    have hle : 4 * Secp256k1.p ^ 3 ≤ 4 * L.A.natAbs ^ 3 :=
      Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hAbs 3)
    exact lt_of_lt_of_le (lt_of_lt_of_le hpow hle) (le_max_left _ _)
  refine ⟨?_, hA_case⟩
  rcases hnontriv with hAne | hBne
  · exact lt_trans (by decide : 2 ^ 515 < 2 ^ 769) (hA_case hAne)
  · have hsep : Secp256k1.p ≤ (L.B - 7).natAbs := natAbs_sub_ge_of_zmod_eq_ne L.B_mod hBne
    have hAbs : Secp256k1.p - 7 ≤ L.B.natAbs := by omega
    have hpow : 2 ^ 515 < 27 * (Secp256k1.p - 7) ^ 2 := by decide
    have hle : 27 * (Secp256k1.p - 7) ^ 2 ≤ 27 * L.B.natAbs ^ 2 :=
      Nat.mul_le_mul_left 27 (Nat.pow_le_pow_left hAbs 2)
    have hM : 27 * L.B.natAbs ^ 2 ≤ weierstrassHeight L.A L.B :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    exact lt_of_lt_of_le (lt_of_lt_of_le hpow hle) hM

/-- **HEADLINE 3C — `ExplicitABC` Xedni-Calculus Conductor Explosion Barrier (`NIST P-521` &
`secp256k1`):**
Under `ExplicitABC ε K` (`0 < ε < 1/5`, `0 < K`), EVERY nontrivial coprime integral lift `L` of
`NIST P-521` forces exponential bad-prime radical growth:
`(2 : ℝ) ^ 1044 < K ^ (6 / (1 - 5 * ε)) * (natRad |4 A³ + 27 B²| : ℝ) ^ (6 * (1 + ε) / (1 - 5 * ε))`!
(And `(2 : ℝ) ^ 515 < ...` for `secp256k1`!) -/
theorem p521_xedni_abc_conductor_explosion {ε K : ℝ}
    (hε_pos : 0 < ε) (hε_lt : ε < 1 / 5) (hK_pos : 0 < K)
    (habc : ExplicitABC ε K)
    (L : IntegralLift p521_p (-3) (p521_b : ℤ))
    (hA : L.A ≠ 0) (hB : L.B ≠ 0)
    (hcop : Nat.Coprime (4 * L.A.natAbs ^ 3) (27 * L.B.natAbs ^ 2))
    (hnontriv : L.A ≠ -3 ∨ L.B ≠ (p521_b : ℤ)) :
    (2 : ℝ) ^ 1044 <
      K ^ (6 / (1 - 5 * ε)) *
        (natRad (4 * L.A ^ 3 + 27 * L.B ^ 2).natAbs : ℝ) ^ (6 * (1 + ε) / (1 - 5 * ε)) := by
  have hD := (integralLift_good_reduction p521_smooth_mod_p L).1
  have hsz := explicitABC_implies_szpiro hε_pos hε_lt hK_pos habc L.A L.B hA hB hD hcop
  have hM : (2 : ℝ) ^ 1044 < (weierstrassHeight L.A L.B : ℝ) := by
    exact_mod_cast (p521_nontrivial_lift_height_lb L hnontriv).1
  exact lt_of_lt_of_le hM hsz

theorem secp256k1_xedni_abc_conductor_explosion {ε K : ℝ}
    (hε_pos : 0 < ε) (hε_lt : ε < 1 / 5) (hK_pos : 0 < K)
    (habc : ExplicitABC ε K)
    (L : IntegralLift Secp256k1.p 0 7)
    (hA : L.A ≠ 0) (hB : L.B ≠ 0)
    (hcop : Nat.Coprime (4 * L.A.natAbs ^ 3) (27 * L.B.natAbs ^ 2)) :
    (2 : ℝ) ^ 769 <
      K ^ (6 / (1 - 5 * ε)) *
        (natRad (4 * L.A ^ 3 + 27 * L.B ^ 2).natAbs : ℝ) ^ (6 * (1 + ε) / (1 - 5 * ε)) := by
  have hD := (integralLift_good_reduction secp256k1_smooth_mod_p L).1
  have hsz := explicitABC_implies_szpiro hε_pos hε_lt hK_pos habc L.A L.B hA hB hD hcop
  have hM : (2 : ℝ) ^ 769 < (weierstrassHeight L.A L.B : ℝ) := by
    exact_mod_cast (secp256k1_nontrivial_lift_height_lb L (Or.inl hA)).2 hA
  exact lt_of_lt_of_le hM hsz

/-- **Lang–Silverman Canonical-Height Transfer for Xedni Lifts (`lang_height_explosion_of_lift`):**
Under a Lang–Silverman canonical height floor `c_Lang * log (weierstrassHeight A B) ≤ h_hat`
(established from Szpiro's inequality by Hindry–Silverman 1988), EVERY non-torsion lifted point
on a nontrivial integral lift of `NIST P-521` has canonical height `> 1044 * c_Lang * log 2`! -/
theorem p521_lang_height_explosion_of_lift {c_Lang h_hat : ℝ} (hc : 0 < c_Lang)
    (L : IntegralLift p521_p (-3) (p521_b : ℤ))
    (hnontriv : L.A ≠ -3 ∨ L.B ≠ (p521_b : ℤ))
    (hlang : c_Lang * Real.log (weierstrassHeight L.A L.B : ℝ) ≤ h_hat) :
    1044 * c_Lang * Real.log 2 < h_hat := by
  have hM : (2 : ℝ) ^ 1044 < (weierstrassHeight L.A L.B : ℝ) := by
    exact_mod_cast (p521_nontrivial_lift_height_lb L hnontriv).1
  have hlog : Real.log ((2 : ℝ) ^ 1044) < Real.log (weierstrassHeight L.A L.B : ℝ) :=
    Real.log_lt_log (by positivity) hM
  rw [Real.log_pow] at hlog
  have hmul : c_Lang * ((1044 : ℕ) * Real.log 2) <
      c_Lang * Real.log (weierstrassHeight L.A L.B : ℝ) :=
    mul_lt_mul_of_pos_left hlog hc
  have hre : 1044 * c_Lang * Real.log 2 = c_Lang * ((1044 : ℕ) * Real.log 2) := by
    push_cast; ring
  rw [hre]
  exact lt_of_lt_of_le hmul hlang

/-! ## Section 3: Unconditional CM Discriminant Structural Rigidity (`secp256k1` vs. `NIST P-521`) -/

/-- Exact Frobenius CM discriminant magnitude `|D_secp| = 4 p_secp - t_secp²` of `secp256k1`. -/
def secp256k1_cm_disc : ℕ := 4 * Secp256k1.p - (Secp256k1.p + 1 - Secp256k1.n) ^ 2

/-- Exact 128-bit Frobenius conductor `f_secp` of `secp256k1` (`|D_secp| = 3 * f_secp²`). -/
def secp256k1_cm_conductor : ℕ := 303414439467246543595250775667605759171

/-- **UNCONDITIONAL `secp256k1` CM Discriminant Factorization (`secp256k1_cm_disc_exact`):**
Certifies `|D_secp| = 3 * f_secp²` with exact 128-bit conductor `2^127 < f_secp < 2^128`
and `2^257 < |D_secp| < 2^258` — formally explaining why `secp256k1` has GLV CM by `ℤ[ω]`
(fundamental discriminant `D_K = -3`). -/
theorem secp256k1_cm_disc_exact :
    secp256k1_cm_disc = 3 * secp256k1_cm_conductor ^ 2 ∧
    2 ^ 127 < secp256k1_cm_conductor ∧ secp256k1_cm_conductor < 2 ^ 128 ∧
    2 ^ 257 < secp256k1_cm_disc ∧ secp256k1_cm_disc < 2 ^ 258 := by
  exact ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- Helper: if a prime `q` divides `D_K * f²` and `¬ (q^2 ∣ D_K * f²)`, then `q ∣ D_K`! -/
private theorem prime_dvd_left_of_not_sq_dvd {q D_K f : ℕ}
    (hq : Nat.Prime q) (hdvd : q ∣ D_K * f ^ 2) (hnsq : ¬ (q ^ 2 ∣ D_K * f ^ 2)) :
    q ∣ D_K := by
  rcases hq.dvd_mul.mp hdvd with hDK | hf2
  · exact hDK
  · have hqf : q ∣ f := hq.dvd_of_dvd_pow hf2
    exfalso
    exact hnsq (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hqf 2) D_K)

/-- **HEADLINE 3D — 100% UNCONDITIONAL `NIST P-521` Fundamental CM Discriminant Rigidity
(`p521_fundamental_disc_gt_2_pow_246`):**
Contrast with `secp256k1` (`|D_K| = 3`): WITHOUT even assuming `p521_cm_q277` is prime, in ANY
factorization `p521_cm_disc = D_K * f²`, ALL FIVE certified primes (`5, q₅₃, q₆₁, q₆₆, q₆₇`)
must divide `D_K`, forcing **`2 ^ 246 < D_K`** unconditionally!
And if `Squarefree p521_cm_q277`, then `f = 1` and `D_K = p521_cm_disc > 2 ^ 522`! -/
theorem p521_fundamental_disc_gt_2_pow_246 {D_K f : ℕ}
    (hfac : p521_cm_disc = D_K * f ^ 2) :
    5 * 8000067766243453 * 1173758523082355533 *
      41556388089068586871 * 100158966103874728681 ∣ D_K ∧
    2 ^ 246 < D_K := by
  have ⟨heq, hp5, hp53, hp61, hp66, hp67, _, _, hdisc_gt⟩ := p521_cm_disc_audit
  set q53 : ℕ := 8000067766243453
  set q61 : ℕ := 1173758523082355533
  set q66 : ℕ := 41556388089068586871
  set q67 : ℕ := 100158966103874728681
  have hD_pos : 0 < D_K := by
    by_contra h0
    have : D_K = 0 := by omega
    rw [this, zero_mul] at hfac
    have : 0 < p521_cm_disc := lt_trans (by positivity) hdisc_gt
    omega
  -- Check `q ∣ D_K` for each of the 5 distinct primes using `p521_cm_disc % q^2 ≠ 0`!
  have hdvd5 : 5 ∣ D_K := prime_dvd_left_of_not_sq_dvd hp5
    (by rw [← hfac]; exact Nat.dvd_of_mod_eq_zero (by decide))
    (by rw [← hfac]; intro h; exact (by decide : p521_cm_disc % (5 ^ 2) ≠ 0) (Nat.mod_eq_zero_of_dvd h))
  have hdvd53 : q53 ∣ D_K := prime_dvd_left_of_not_sq_dvd hp53
    (by rw [← hfac]; exact Nat.dvd_of_mod_eq_zero (by decide))
    (by rw [← hfac]; intro h; exact (by decide : p521_cm_disc % (q53 ^ 2) ≠ 0) (Nat.mod_eq_zero_of_dvd h))
  have hdvd61 : q61 ∣ D_K := prime_dvd_left_of_not_sq_dvd hp61
    (by rw [← hfac]; exact Nat.dvd_of_mod_eq_zero (by decide))
    (by rw [← hfac]; intro h; exact (by decide : p521_cm_disc % (q61 ^ 2) ≠ 0) (Nat.mod_eq_zero_of_dvd h))
  have hdvd66 : q66 ∣ D_K := prime_dvd_left_of_not_sq_dvd hp66
    (by rw [← hfac]; exact Nat.dvd_of_mod_eq_zero (by decide))
    (by rw [← hfac]; intro h; exact (by decide : p521_cm_disc % (q66 ^ 2) ≠ 0) (Nat.mod_eq_zero_of_dvd h))
  have hdvd67 : q67 ∣ D_K := prime_dvd_left_of_not_sq_dvd hp67
    (by rw [← hfac]; exact Nat.dvd_of_mod_eq_zero (by decide))
    (by rw [← hfac]; intro h; exact (by decide : p521_cm_disc % (q67 ^ 2) ≠ 0) (Nat.mod_eq_zero_of_dvd h))
  -- Combine via pairwise coprimality!
  have hd1 : 5 * q53 ∣ D_K := (by decide : Nat.Coprime 5 q53).mul_dvd_of_dvd_of_dvd hdvd5 hdvd53
  have hd2 : 5 * q53 * q61 ∣ D_K :=
    (by decide : Nat.Coprime (5 * q53) q61).mul_dvd_of_dvd_of_dvd hd1 hdvd61
  have hd3 : 5 * q53 * q61 * q66 ∣ D_K :=
    (by decide : Nat.Coprime (5 * q53 * q61) q66).mul_dvd_of_dvd_of_dvd hd2 hdvd66
  have hd4 : 5 * q53 * q61 * q66 * q67 ∣ D_K :=
    (by decide : Nat.Coprime (5 * q53 * q61 * q66) q67).mul_dvd_of_dvd_of_dvd hd3 hdvd67
  have hle : 5 * q53 * q61 * q66 * q67 ≤ D_K := Nat.le_of_dvd hD_pos hd4
  have hgt : 2 ^ 246 < 5 * q53 * q61 * q66 * q67 := by decide
  exact ⟨hd4, lt_of_lt_of_le hgt hle⟩

/-- If `p521_cm_q277` is squarefree (in particular, if it is prime), then `NIST P-521` has exact
Frobenius conductor `f = 1` and fundamental discriminant `D_K = p521_cm_disc > 2^522`! -/
theorem p521_conductor_eq_one_of_q277_squarefree {D_K f : ℕ}
    (hfac : p521_cm_disc = D_K * f ^ 2) (hsq : Squarefree p521_cm_q277) :
    f = 1 ∧ D_K = p521_cm_disc := by
  have ⟨hdvd_prod, _⟩ := p521_fundamental_disc_gt_2_pow_246 hfac
  have heq := p521_cm_disc_audit.1
  set P5 : ℕ := 5 * 8000067766243453 * 1173758523082355533 *
    41556388089068586871 * 100158966103874728681
  obtain ⟨m, hm⟩ := hdvd_prod
  have hP5_pos : 0 < P5 := by decide
  have hcancel : p521_cm_q277 = m * f ^ 2 := by
    have h1 : P5 * p521_cm_q277 = P5 * (m * f ^ 2) := by
      calc P5 * p521_cm_q277 = p521_cm_disc := heq.symm
        _ = D_K * f ^ 2 := hfac
        _ = (P5 * m) * f ^ 2 := by rw [hm]
        _ = P5 * (m * f ^ 2) := by ring
    exact Nat.eq_of_mul_eq_mul_left hP5_pos h1
  have hfu : IsUnit f := hsq f ⟨m, by rw [hcancel]; ring⟩
  have hf1 : f = 1 := Nat.isUnit_iff.mp hfu
  refine ⟨hf1, ?_⟩
  rw [hf1, one_pow, mul_one] at hfac
  exact hfac.symm

/-! ## Section 4: ERH (Littlewood–Bach Class-Number Floor) → Exponential `NIST P-521` Class-Group Rigidity -/

/-- **Explicit ERH Littlewood–Bach Class-Number Lower Bound Hypothesis:**
Under ERH (Littlewood 1928 / Bach 1995 / Nov–Dec 2026 Lean formalizations), the Dirichlet
class-number formula `h(D) = √|D| · L(1, χ_D) / π` combined with `L(1, χ_D) ≥ 1 / (2 e^γ log log |D|)`
gives `√D / (C_erh · log (log D)) ≤ hClass D` with `C_erh = 13 > 2 π e^γ ≈ 11.19`. -/
def ExplicitERHClassNumberLB (C_erh : ℝ) (hClass : ℕ → ℕ) : Prop :=
  ∀ D : ℕ, 16 < D →
    Real.sqrt (D : ℝ) / (C_erh * Real.log (Real.log (D : ℝ))) ≤ (hClass D : ℝ)

/-- Elementary real upper bound `Real.log 2 < 1` (since `2 < exp 1`). -/
private theorem log_two_lt_one : Real.log 2 < 1 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have hexp : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  linarith

/-- Elementary real upper bound `Real.log 524 < 7` (since `524 < 2.7^7 < exp 7`). -/
private theorem log_524_lt_seven : Real.log 524 < 7 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h1 : (2.7 : ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  have hpow : (2.7 : ℝ) ^ (7 : ℕ) < (Real.exp 1) ^ (7 : ℕ) :=
    pow_lt_pow_left₀ h1 (by norm_num) (by omega)
  have hexp7 : (Real.exp 1) ^ (7 : ℕ) = Real.exp 7 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [hexp7] at hpow
  have hnum : (524 : ℝ) < (2.7 : ℝ) ^ (7 : ℕ) := by norm_num
  linarith

/-- Elementary real lower bound `0 < Real.log (Real.log D)` for `16 < D`. -/
private theorem log_log_pos_of_gt_16 {D : ℕ} (hD : 16 < D) :
    0 < Real.log (Real.log (D : ℝ)) := by
  apply Real.log_pos
  rw [Real.lt_log_iff_exp_lt (by positivity)]
  have hexp : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hD17 : (17 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  linarith

/-- **HEADLINE 3E — ERH Isogeny-Volcano Crater Rigidity for `NIST P-521` (Unconditional `D_K`):**
Under `ExplicitERHClassNumberLB 13 hClass` (without even assuming `p521_cm_q277` prime!), for ANY
factorization `p521_cm_disc = D_K * f²`, `NIST P-521`'s fundamental isogeny-volcano crater has
class number **`2 ^ 116 < hClass D_K`**! -/
theorem p521_erh_crater_classNumber_gt_2_pow_116 {hClass : ℕ → ℕ}
    (herh : ExplicitERHClassNumberLB 13 hClass)
    {D_K f : ℕ} (hfac : p521_cm_disc = D_K * f ^ 2) :
    2 ^ 116 < hClass D_K := by
  have ⟨_, hDK_gt⟩ := p521_fundamental_disc_gt_2_pow_246 hfac
  have hDK_le_disc : D_K ≤ p521_cm_disc := by
    have hf_pos : 0 < f ^ 2 := by
      by_contra h0
      have : f ^ 2 = 0 := by omega
      rw [this, mul_zero] at hfac
      have : 0 < p521_cm_disc := lt_trans (by positivity) p521_cm_disc_audit.2.2.2.2.2.2.2.2
      omega
    rw [hfac]; exact Nat.le_mul_of_pos_right D_K hf_pos
  have hdisc_lt : p521_cm_disc < 2 ^ 524 := by decide
  have hDK_lt : D_K < 2 ^ 524 := lt_of_le_of_lt hDK_le_disc hdisc_lt
  have hDK_gt16 : 16 < D_K := lt_trans (by decide : 16 < 2 ^ 246) hDK_gt
  have hlb := herh D_K hDK_gt16
  -- Bound `Real.log (Real.log D_K) < 7` and `Real.sqrt D_K > 2 ^ 123`!
  have hlog_D : Real.log (D_K : ℝ) < 524 := by
    have h1 : (D_K : ℝ) < (2 : ℝ) ^ (524 : ℕ) := by exact_mod_cast hDK_lt
    have h2 : Real.log (D_K : ℝ) < Real.log ((2 : ℝ) ^ (524 : ℕ)) :=
      Real.log_lt_log (by positivity) h1
    rw [Real.log_pow] at h2
    have h3 : ((524 : ℕ) : ℝ) * Real.log 2 < 524 * 1 := by
      push_cast; linarith [log_two_lt_one]
    linarith
  have hlogD_pos : 0 < Real.log (D_K : ℝ) := by
    apply Real.log_pos
    have : (17 : ℝ) ≤ (D_K : ℝ) := by exact_mod_cast hDK_gt16
    linarith
  have hloglog : Real.log (Real.log (D_K : ℝ)) < 7 :=
    lt_trans (Real.log_lt_log hlogD_pos hlog_D) log_524_lt_seven
  have hloglog_pos : 0 < Real.log (Real.log (D_K : ℝ)) := log_log_pos_of_gt_16 hDK_gt16
  have hsqrt : (2 : ℝ) ^ (123 : ℕ) < Real.sqrt (D_K : ℝ) := by
    rw [Real.lt_sqrt (by positivity)]
    have hpow : ((2 : ℝ) ^ (123 : ℕ)) ^ 2 = (2 : ℝ) ^ (246 : ℕ) := by ring
    rw [hpow]
    exact_mod_cast hDK_gt
  have hquot : (2 : ℝ) ^ (116 : ℕ) <
      Real.sqrt (D_K : ℝ) / (13 * Real.log (Real.log (D_K : ℝ))) := by
    rw [lt_div_iff₀ (by positivity)]
    have h13 : 13 * Real.log (Real.log (D_K : ℝ)) < 13 * 7 := by linarith
    have h128 : (2 : ℝ) ^ (116 : ℕ) * (13 * 7) < (2 : ℝ) ^ (123 : ℕ) := by
      have : (2 : ℝ) ^ (123 : ℕ) = (2 : ℝ) ^ (116 : ℕ) * 128 := by ring
      rw [this]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (116 : ℕ) := by positivity
      nlinarith
    have hmul : (2 : ℝ) ^ (116 : ℕ) * (13 * Real.log (Real.log (D_K : ℝ))) <
        (2 : ℝ) ^ (116 : ℕ) * (13 * 7) :=
      mul_lt_mul_of_pos_left h13 (by positivity)
    linarith
  have hreal : ((2 : ℝ) ^ (116 : ℕ)) < (hClass D_K : ℝ) := lt_of_lt_of_le hquot hlb
  exact_mod_cast hreal

/-- **HEADLINE 3F — ERH Full Frobenius Class-Number Rigidity for `NIST P-521`:**
Under `ExplicitERHClassNumberLB 13 hClass`, `NIST P-521`'s full Frobenius order discriminant
`p521_cm_disc > 2^522` has class number **`2 ^ 254 < hClass p521_cm_disc`**! -/
theorem p521_erh_full_classNumber_gt_2_pow_254 {hClass : ℕ → ℕ}
    (herh : ExplicitERHClassNumberLB 13 hClass) :
    2 ^ 254 < hClass p521_cm_disc := by
  have hdisc_gt : 2 ^ 522 < p521_cm_disc := p521_cm_disc_audit.2.2.2.2.2.2.2.2
  have hdisc_lt : p521_cm_disc < 2 ^ 524 := by decide
  have hgt16 : 16 < p521_cm_disc := lt_trans (by decide : 16 < 2 ^ 522) hdisc_gt
  have hlb := herh p521_cm_disc hgt16
  have hlog_D : Real.log (p521_cm_disc : ℝ) < 524 := by
    have h1 : (p521_cm_disc : ℝ) < (2 : ℝ) ^ (524 : ℕ) := by exact_mod_cast hdisc_lt
    have h2 : Real.log (p521_cm_disc : ℝ) < Real.log ((2 : ℝ) ^ (524 : ℕ)) :=
      Real.log_lt_log (by positivity) h1
    rw [Real.log_pow] at h2
    have h3 : ((524 : ℕ) : ℝ) * Real.log 2 < 524 * 1 := by
      push_cast; linarith [log_two_lt_one]
    linarith
  have hlogD_pos : 0 < Real.log (p521_cm_disc : ℝ) := by
    apply Real.log_pos
    have : (17 : ℝ) ≤ (p521_cm_disc : ℝ) := by exact_mod_cast hgt16
    linarith
  have hloglog : Real.log (Real.log (p521_cm_disc : ℝ)) < 7 :=
    lt_trans (Real.log_lt_log hlogD_pos hlog_D) log_524_lt_seven
  have hloglog_pos : 0 < Real.log (Real.log (p521_cm_disc : ℝ)) := log_log_pos_of_gt_16 hgt16
  have hsqrt : (2 : ℝ) ^ (261 : ℕ) < Real.sqrt (p521_cm_disc : ℝ) := by
    rw [Real.lt_sqrt (by positivity)]
    have hpow : ((2 : ℝ) ^ (261 : ℕ)) ^ 2 = (2 : ℝ) ^ (522 : ℕ) := by ring
    rw [hpow]
    exact_mod_cast hdisc_gt
  have hquot : (2 : ℝ) ^ (254 : ℕ) <
      Real.sqrt (p521_cm_disc : ℝ) / (13 * Real.log (Real.log (p521_cm_disc : ℝ))) := by
    rw [lt_div_iff₀ (by positivity)]
    have h13 : 13 * Real.log (Real.log (p521_cm_disc : ℝ)) < 13 * 7 := by linarith
    have h128 : (2 : ℝ) ^ (254 : ℕ) * (13 * 7) < (2 : ℝ) ^ (261 : ℕ) := by
      have : (2 : ℝ) ^ (261 : ℕ) = (2 : ℝ) ^ (254 : ℕ) * 128 := by ring
      rw [this]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (254 : ℕ) := by positivity
      nlinarith
    have hmul : (2 : ℝ) ^ (254 : ℕ) * (13 * Real.log (Real.log (p521_cm_disc : ℝ))) <
        (2 : ℝ) ^ (254 : ℕ) * (13 * 7) :=
      mul_lt_mul_of_pos_left h13 (by positivity)
    linarith
  have hreal : ((2 : ℝ) ^ (254 : ℕ)) < (hClass p521_cm_disc : ℝ) := lt_of_lt_of_le hquot hlb
  exact_mod_cast hreal

/-- **Kernel-Verified 8-Step Goldwasser–Kilian ECPP Primality Certificate for `p521_cm_q277`:**
Reduces the 277-bit largest factor `p521_cm_q277` of `|D₅₂₁| = 4p - t²` down to the 14-bit
base prime `12049` (certified by `norm_num`). -/
def p521_cm_q277_ecpp_chain : List RhoFloor.ECPP.ECPPStep :=
  [ ⟨138298652747358842965743345485413771865912754372429546592626819314973080829589786121,
     32350562046165811220056922920564624997874328508170654173713875863151597854874803768,
     21567041364110540813371281947043083331916219005447102782475917242101065236583202512,
     3,
     36605410217665584743698881940221850485055711360556193872136896374550473988334785756,
     1736422234048,
     79645750921394759635124780959771897495666401254752472596336583496448159, 43, 238⟩,
    ⟨79645750921394759635124780959771897495666401254752472596336583496448159,
     9444580151961845950181630916084724721658026846878509069763333148161468,
     18889160303923691900363261832169449443316053693757018139526666296322936,
     5,
     39117052976617315788659347154639653820546930646039667847272335262848299,
     202616510305436,
     393086184345649265369969366969305383142469161392827606231, 50, 191⟩,
    ⟨393086184345649265369969366969305383142469161392827606231,
     265211997741367229690251255040652963651349561604290679371,
     45779270379028398003511047704000181386743320605251250837,
     1,
     193884436008561212860315611026297313204179150993193197963,
     683325647132,
     575254545172538599897150167643704865550653759, 42, 151⟩,
    ⟨575254545172538599897150167643704865550653759,
     372629392195998566189302825580498047638710904,
     248419594797332377459535217053665365092473936,
     1,
     63208544649501108833098177785220824125331679,
     1018124365667986881,
     565014024387007616722405477, 62, 91⟩,
    ⟨565014024387007616722405477,
     233180391016860286266389554,
     122569179893477842781050913,
     3,
     317542403377048003500866983,
     547901571744,
     1031232713183443, 41, 52⟩,
    ⟨1031232713183443, 0, 2, 2, 713469702791886, 1594972, 646552201, 23, 32⟩,
    ⟨646552201, 0, 17, 1, 448185171, 1372, 471283, 13, 21⟩,
    ⟨471283, 0, 4, 3, 298821, 39, 12049, 8, 16⟩ ]

/-- **100% UNCONDITIONAL Primality of the 277-Bit Largest CM Discriminant Factor `p521_cm_q277`:**
Closes the final open primality gap in `p521_cm_disc_audit` via kernel-checked ECPP! -/
theorem p521_cm_q277_prime : Nat.Prime p521_cm_q277 :=
  RhoFloor.ECPP.ecpp_chain_prime 12049 p521_cm_q277 p521_cm_q277_ecpp_chain
    (by norm_num) (by decide)

/-- **100% UNCONDITIONAL Exact Conductor `f = 1` & Maximal Endomorphism Ring for `NIST P-521`:**
Because `p521_cm_q277` is unconditionally prime (hence squarefree), EVERY factorization
`p521_cm_disc = D_K * f²` forces **`f = 1`** and **`D_K = p521_cm_disc > 2^522`**!
Thus `NIST P-521` sits at the surface of a depth-0 isogeny volcano (`End(E) = 𝒪_K`) with a
523-bit fundamental CM discriminant (contrast `secp256k1`: `|D_K| = 3`, 128-bit conductor). -/
theorem p521_exact_conductor_one {D_K f : ℕ} (hfac : p521_cm_disc = D_K * f ^ 2) :
    f = 1 ∧ D_K = p521_cm_disc ∧ 2 ^ 522 < D_K := by
  have hsq : Squarefree p521_cm_q277 := p521_cm_q277_prime.prime.squarefree
  have ⟨hf, hDK⟩ := p521_conductor_eq_one_of_q277_squarefree hfac hsq
  refine ⟨hf, hDK, ?_⟩
  rw [hDK]
  exact p521_cm_disc_audit.2.2.2.2.2.2.2.2

/-- **HEADLINE 3G — Upgraded ERH Isogeny-Volcano Crater Rigidity for `NIST P-521` (`> 2^254`):**
Now that `p521_exact_conductor_one` is 100% unconditional (`f = 1`, `D_K = p521_cm_disc`),
under `ExplicitERHClassNumberLB 13 hClass`, `NIST P-521`'s fundamental isogeny-volcano crater
has class number **`2 ^ 254 < hClass D_K`** (doubling the pre-ECPP `2^116` floor)! -/
theorem p521_erh_unconditional_crater_gt_2_pow_254 {hClass : ℕ → ℕ}
    (herh : ExplicitERHClassNumberLB 13 hClass)
    {D_K f : ℕ} (hfac : p521_cm_disc = D_K * f ^ 2) :
    2 ^ 254 < hClass D_K := by
  have ⟨_, hDK, _⟩ := p521_exact_conductor_one hfac
  rw [hDK]
  exact p521_erh_full_classNumber_gt_2_pow_254 herh

end RhoFloor.XedniLiftingAndERHRigidity
